// This file is part of Notepad4.
// See License.txt for details about distribution and modification.
//! Lexer for Groovy, Gradle.

#include <cassert>
#include <cstring>

#include <string>
#include <string_view>
#include <vector>

#include "ILexer.h"
#include "Scintilla.h"
#include "SciLexer.h"

#include "WordList.h"
#include "LexAccessor.h"
#include "Accessor.h"
#include "StyleContext.h"
#include "LexCharacterSet.h"
#include "LexerModule.h"

using namespace Lexilla;

namespace {

template<int valueBit, int maxStateCount, int countBit, int baseStyle>
int PackLineState(const std::vector<int>& states) noexcept {
	size_t index = states.size();
	const int backCount = std::min(static_cast<int>(index), maxStateCount);
	int lineState = 0;
	int count = backCount;
	while (count != 0) {
		--count;
		--index;
		int state = states[index];
		if (state) {
			state -= baseStyle;
		}
		lineState = (lineState << valueBit) | state;
	}
	lineState = (lineState << countBit) | backCount;
	return lineState;
}

template<int valueBit, int maxStateCount, int countBit, int baseStyle>
void UnpackLineState(int lineState, std::vector<int>& states) {
	constexpr int valueMask = (1 << valueBit) - 1;
	constexpr int countMask = (1 << countBit) - 1;
	int count = lineState & countMask;
	lineState >>= countBit;
	count = std::min(count, maxStateCount);
	while (count != 0) {
		int state = lineState & valueMask;
		if (state) {
			state += baseStyle;
		}
		states.push_back(state);
		lineState >>= valueBit;
		--count;
	}
}

enum {
	DefaultNestedStateValueBit = 3,
	DefaultMaxNestedStateCount = 4,
	DefaultNestedStateCountBit = 3,
	DefaultNestedStateBaseStyle = 10,
};

inline int PackLineState(const std::vector<int>& states) noexcept {
	return PackLineState<DefaultNestedStateValueBit, DefaultMaxNestedStateCount, DefaultNestedStateCountBit, DefaultNestedStateBaseStyle>(states);
}

inline void UnpackLineState(int lineState, std::vector<int>& states) {
	UnpackLineState<DefaultNestedStateValueBit, DefaultMaxNestedStateCount, DefaultNestedStateCountBit, DefaultNestedStateBaseStyle>(lineState, states);
}

template <typename T>
inline T TryGetFront(std::vector<T>& states, T value = {}) noexcept {
	return states.empty() ? value : states.front();
}

template <typename T>
inline T TryGetBack(std::vector<T>& states, T value = {}) noexcept {
	return states.empty() ? value : states.back();
}

template <typename T>
inline T TryTakeAndPop(std::vector<T>& states, T value = {}) {
	if (!states.empty()) {
		value = states.back();
		states.pop_back();
	}
	return value;
}

template <typename T>
inline void TryPopBack(std::vector<T>& states) {
	if (!states.empty()) {
		states.pop_back();
	}
}

template <typename T>
inline T TakeAndPop(std::vector<T>& states) {
	const T value = states.back();
	states.pop_back();
	return value;
}

template <typename T>
inline T TryPopAndPeek(std::vector<T>& states, T value = {}) {
	if (!states.empty()) {
		states.pop_back();
		if (!states.empty()) {
			value = states.back();
		}
	}
	return value;
}


template <typename... Args>
inline bool StrEqualsAny(const char* s, Args... args) noexcept {
	return ((std::strcmp(s, args) == 0) || ...);
}

inline bool StrEqual(const char* a, const char* b) noexcept {
	return std::strcmp(a, b) == 0;
}

inline bool StrStartsWith(const char* s, const char* prefix) noexcept {
	return std::strncmp(s, prefix, std::strlen(prefix)) == 0;
}

constexpr bool IsAlpha(int ch) noexcept {
	return IsAlphaNumeric(ch) && !IsADigit(ch);
}

constexpr bool IsIdentifierStart(int ch) noexcept {
	return IsAlpha(ch) || ch == '_' || ch >= 0x80;
}

constexpr bool IsIdentifierChar(int ch) noexcept {
	return IsAlphaNumeric(ch) || ch == '_' || ch >= 0x80;
}

constexpr bool IsWhiteSpace(int ch) noexcept {
	return ch == ' ' || ch == '\t' || ch == '\n' || ch == '\r' || ch == '\f' || ch == '\v';
}



constexpr bool IsNumberContinueEx(int chPrev, int ch, int chNext) noexcept {
	return ((ch == '+' || ch == '-') && (chPrev == 'e' || chPrev == 'E' || chPrev == 'p' || chPrev == 'P'))
		|| (ch == '.' && chNext != '.');
}

constexpr bool IsDecimalNumberEx(int chPrev, int ch, int chNext) noexcept {
	return IsIdentifierChar(ch) || IsNumberContinueEx(chPrev, ch, chNext);
}

constexpr bool IsEOLChar(int ch) noexcept {
	return ch == '\r' || ch == '\n';
}

constexpr bool IsNumberStartEx(int chPrev, int ch, int chNext) noexcept {
	return IsADigit(ch) || (chPrev != '.' && ch == '.' && IsADigit(chNext));
}

constexpr bool IsCommentTagPrev(int chPrev) noexcept {
	return chPrev <= 32 || AnyOf(chPrev, '/', '*', '!');
}

constexpr bool IsJumpLabelPrevASI(int chPrev) noexcept {
	// TODO: automatic semicolon insertion
	return chPrev == ';' || chPrev == '{' || chPrev == '}' || chPrev == ')' || chPrev == ']';
}

void BacktrackToStart(LexAccessor &styler, int stateMask, Sci_PositionU &startPos, Sci_Position &lengthDoc, int &initStyle) noexcept {
	const Sci_Position currentLine = styler.GetLine(startPos);
	if (currentLine != 0) {
		Sci_Position line = currentLine;
		if (stateMask < 0) { // always backtrack one line
			const uint8_t empty = (static_cast<uint32_t>(stateMask) >> 8) & 0xff;
			stateMask &= 0xff;
			line -= 1;
			// fix backtrack for LineStateBlockEndLine, skip previous empty line
			if (line != 0) {
				const int lineState = styler.GetLineState(line);
				// printf("  lineState[%zd]: %d / %d, mask: %d / %d\n", line, lineState, styler.GetLineState(line - 1), stateMask, empty);
				if ((lineState & empty) != 0) {
					line -= 1;
				}
			}
		}
		while (line != 0) {
			const Sci_Position prev = line - 1;
			const int lineState = styler.GetLineState(prev);
			if ((lineState & stateMask) != 0) {
				line = prev;
			} else {
				break;
			}
		}
		// printf("  backtrack: %zd => %zd, lineState: %d / %d, %d\n", currentLine, line, styler.GetLineState(line), styler.GetLineState(line - 1), stateMask);
		if (line != currentLine) {
			const Sci_PositionU endPos = startPos + lengthDoc;
			if (line == 0) {
				startPos = 0;
				initStyle = 0;
			} else {
				startPos = styler.LineStart(line);
				initStyle = styler.StyleIndexAt(startPos - 1);
			}
			lengthDoc = endPos - startPos;
		}
	}
}

Sci_PositionU LookbackNonWhite(LexAccessor &styler, Sci_PositionU startPos, unsigned maxSpaceStyle, int &chPrevNonWhite, int &stylePrevNonWhite) noexcept {
	const unsigned startStyle = maxSpaceStyle >> 8;
	maxSpaceStyle &= 0xff;
	do {
		--startPos;
		const unsigned style = styler.StyleIndexAt(startPos);
		if (style > maxSpaceStyle) {
			stylePrevNonWhite = style;
			chPrevNonWhite = static_cast<unsigned char>(styler[startPos]);
			break;
		}
		if (style < startStyle) {
			break;
		}
	} while (startPos != 0);
	return startPos;
}

Sci_PositionU CheckBraceOnNextLine(LexAccessor &styler, Sci_Position line, int operatorStyle, int maxSpaceStyle, int ignoreStyle = 0) noexcept {
	// check brace on next line
	Sci_Position startPos = styler.LineStart(line + 1);
	Sci_Position bracePos = startPos;
	char ch;
	while (IsASpaceOrTab(ch = styler[bracePos])) {
		++bracePos;
	}
	if (ch != '{') {
		return 0;
	}

	int style = styler.StyleIndexAt(bracePos);
	if (style != operatorStyle) {
		return 0;
	}

	// check current line
	Sci_Position endPos = startPos - 1;
	startPos = styler.LineStart(line);

	// ignore current line, e.g. current line is preprocessor.
	if (ignoreStyle) {
		while (startPos < endPos) {
			style = styler.StyleIndexAt(startPos);
			if (style > maxSpaceStyle) {
				break;
			}
			++startPos;
		}
		if (style == ignoreStyle) {
			return 0;
		}
	}

	while (endPos >= startPos) {
		style = styler.StyleIndexAt(endPos);
		if (style > maxSpaceStyle) {
			break;
		}
		--endPos;
	}
	if (endPos < startPos) {
		// current line is empty or comment
		return 0;
	}
	if (style == operatorStyle) {
		ch = styler[endPos];
		/*
		function(param)
			{ body }

		if (expr)
			{ body }
		else
			{ body }

		switch (expr)
			{ body }

		class name<T>
			{ body }

		var name =
			{ body }
		var name = new type[]
			{ body }

		case constant:
			{ body }

		ActionScript:
			function name(param:*):*
				{ body }
		C++:
			[lambda-capture]
				{ body }
		C#:
			=> { lambda }
		Java:
			-> { lambda }
		Objective-C:
			^{ block }
		Rust:
			fn name() -> optional?
				{ body }
		Scala:
			class name[T]
				{ body }
		*/
		if (!AnyOf(ch, ')', '>', '=', ':', ']', '^', '?', '*')) {
			return 0;
		}
	}

	/*
		class name
			{ body }

		try
			{ body }
		catch (exception)
			{ body }
	*/
	return bracePos;
}

constexpr bool IsTaskMarkerPrev(int chPrev) noexcept {
        return chPrev <= 32 || AnyOf(chPrev, '/', '*', '!', '#');
    }

constexpr bool IsTaskMarkerStart(int visibleChars, int visibleCharsBefore, int chPrev, int ch, int chNext) noexcept {
        return (visibleChars == 0 || (visibleChars <= visibleCharsBefore + 3 && IsTaskMarkerPrev(chPrev)))
            && IsUpperCase(ch) && IsUpperCase(chNext);
    }

bool HighlightTaskMarker(StyleContext& sc, int& visibleChars, int visibleCharsBefore, int markerStyle) {

        if (IsTaskMarkerStart(visibleChars, visibleCharsBefore, sc.chPrev, sc.ch, sc.chNext)) {
            Sci_PositionU pos = sc.currentPos + 2;
            int ch;
            while (IsUpperCase(ch = sc.GetRelativeCharacter(pos))) {
                ++pos;
            }

            bool marker = false;
            const int len = static_cast<int>(pos - sc.currentPos);
            if (ch == ':' || ch == '(') {
                // highlight first uppercase word after comment characters as task marker.
                marker = true;
            }
            else if (ch <= 32 && len >= 3 && len < 16 && AnyOf(sc.ch, 'T', 'F', 'N', 'X')) {
                char s[8];
                sc.GetCurrent(s, sizeof(s));
                marker = StrEqualsAny(s, "BUG", "FIXME", "HACK", "NOTE", "TBD", "TODO", "XXX")
                    || StrStartsWith(s, "NOLINT"); // clang-tidy: NOLINT, NOLINTNEXTLINE
            }

            visibleChars += len;
            const int state = sc.state;
            sc.SetState(markerStyle);
            sc.Forward(len);
            if (marker) {
                sc.SetState(state);
            }
            else {
                sc.ChangeState(state);
            }
            return true;
        }
        return false;
    }

constexpr bool IsHtmlTagStart(int ch) noexcept {
	return IsAlpha(ch);
}

constexpr bool IsHtmlTagChar(int ch) noexcept {
	return IsAlphaNumeric(ch) || ch == '-' || ch == ':';
}

constexpr bool IsHtmlAttrStart(int ch) noexcept {
	return IsIdentifierStart(ch) || ch == ':';
}

constexpr bool IsHtmlAttrChar(int ch) noexcept {
	return IsIdentifierChar(ch) || ch == ':' || ch == '.' || ch == '-';
}

constexpr bool IsHtmlInvalidAttrChar(int ch) noexcept {
	// characters not allowed in unquoted attribute value
	return ch <= 32 || AnyOf(ch, '"', '\'', '\\', '`', '=', '<', '>');
}

inline bool IsHtmlCommentDelimiter(StyleContext &sc) noexcept {
	if (sc.Match('<', '!') || sc.Match('-', '-')) {
		const int chNext = sc.GetRelative(2);
		if (sc.ch != '<') {
			return chNext == '>';
		}
		if (chNext == '-' ){
			return sc.GetRelative(3) == '-';
		}
	}
	return false;
}

constexpr bool IsJsIdentifierStart(int ch) noexcept {
	return IsIdentifierStart(ch) || ch == '$'
		|| ch == '#'; // ECMAScript 2021 private field and method
}

constexpr bool IsJsIdentifierChar(int ch) noexcept {
	return IsIdentifierChar(ch) || ch == '$';
}

inline int GetDocNextChar(StyleContext& sc, bool ignoreCurrent = false) noexcept {
	if (!ignoreCurrent && !IsWhiteSpace(sc.ch)) {
		return sc.ch;
	}
	if (!IsWhiteSpace(sc.chNext)) {
		return sc.chNext;
	}
	for (Sci_PositionU pos = sc.currentPos + 2;; pos++) {
		const unsigned char chPos = static_cast<unsigned char>(sc.GetRelative(pos - sc.currentPos));
		if (!IsWhiteSpace(chPos)) {
			return chPos;
		}
	}
}

inline int GetLineNextChar(StyleContext& sc) noexcept {
	if (!IsWhiteSpace(sc.ch)) {
		return sc.ch;
	}
	if (sc.currentPos + 1 == static_cast<Sci_PositionU>(sc.lineStartNext)) {
		return '\0';
	}
	if (!IsWhiteSpace(sc.chNext)) {
		return sc.chNext;
	}
	const Sci_PositionU lineStartNext = static_cast<Sci_PositionU>(sc.lineStartNext);
	for (Sci_PositionU pos = sc.currentPos + 2; pos < lineStartNext; pos++) {
		const unsigned char chPos = static_cast<unsigned char>(sc.GetRelative(pos - sc.currentPos));
		if (!IsWhiteSpace(chPos)) {
			return chPos;
		}
	}
	return '\0';
}


// https://tc39.es/ecma262/#prod-StringLiteral


struct EscapeSequence {
	int outerState = SCE_GROOVY_DEFAULT;
	int digitsLeft = 0;

	// highlight any character as escape sequence.
	bool resetEscapeState(int state, int chNext) noexcept {
		if (state == SCE_GROOVY_DOLLAR_SLASHY || (state == SCE_GROOVY_SLASHY_STRING && chNext != '/') || IsEOLChar(chNext)) {
			return false;
		}
		outerState = state;
		digitsLeft = 1;
		if (chNext == 'u') {
			digitsLeft = 5;
		}
		return true;
	}
	bool atEscapeEnd(int ch) noexcept {
		--digitsLeft;
		return digitsLeft <= 0 || !IsAHeXDigit(ch);
	}
};

enum {
	GroovyLineStateMaskLineComment = 1, // line comment
	GroovyLineStateMaskImport = 1 << 1, // import
};

//KeywordIndex++Autogenerated -- start of section automatically generated
enum {
	KeywordIndex_Keyword = 0,
	KeywordIndex_Type = 1,
	KeywordIndex_Class = 3,
	KeywordIndex_Interface = 4,
	KeywordIndex_Enumeration = 5,
	KeywordIndex_Constant = 6,
	MaxKeywordSize = 24,
};
//KeywordIndex--Autogenerated -- end of section automatically generated

enum class DocTagState {
	None,
	At,				// @param x
	InlineAt,		// {@link package.class#member label}
	TagOpen,		// <tag>
	TagClose,		// </tag>
};

enum class KeywordType {
	None = SCE_GROOVY_DEFAULT,
	Annotation = SCE_GROOVY_ANNOTATION,
	Class = SCE_GROOVY_CLASS,
	Interface = SCE_GROOVY_INTERFACE,
	Trait = SCE_GROOVY_TRAIT,
	Enum = SCE_GROOVY_ENUM,
	Return = 0x40,
	While = 0x41,
};

static_assert(DefaultNestedStateBaseStyle + 1 == SCE_GROOVY_STRING_DQ);
static_assert(DefaultNestedStateBaseStyle + 2 == SCE_GROOVY_TRIPLE_STRING_DQ);
static_assert(DefaultNestedStateBaseStyle + 3 == SCE_GROOVY_SLASHY_STRING);
static_assert(DefaultNestedStateBaseStyle + 4 == SCE_GROOVY_DOLLAR_SLASHY);

constexpr bool IsGroovyIdentifierStart(int ch) noexcept {
	return IsIdentifierStart(ch) || ch == '$';
}

constexpr bool IsGroovyIdentifierChar(int ch) noexcept {
	return IsIdentifierChar(ch);
}

constexpr bool IsInterpolatedString(int state) noexcept {
	return state < SCE_GROOVY_STRING_SQ;
}

constexpr int GetStringQuote(int state) noexcept {
	return (state < SCE_GROOVY_STRING_SQ) ? '\"' : '\'';
}

constexpr bool IsTripleString(int state) noexcept {
	if constexpr (SCE_GROOVY_TRIPLE_STRING_DQ & 1) {
		return state & true;
	} else {
		return (state & 1) == 0;
	}
}

constexpr bool IsSpaceEquiv(int state) noexcept {
	return state <= SCE_GROOVY_TASKMARKER;
}

constexpr bool FollowExpression(int chPrevNonWhite, int stylePrevNonWhite) noexcept {
	return chPrevNonWhite == ')' || chPrevNonWhite == ']'
		|| (stylePrevNonWhite >= SCE_GROOVY_OPERATOR_PF && stylePrevNonWhite <= SCE_GROOVY_NUMBER)
		|| IsGroovyIdentifierChar(chPrevNonWhite);
}

constexpr bool IsSlashyStringStart(int chPrevNonWhite, int stylePrevNonWhite) noexcept {
	// TODO: avoid colouring remaining document on typing `/` for line/block comment.
	return stylePrevNonWhite == SCE_GROOVY_WORD || !FollowExpression(chPrevNonWhite, stylePrevNonWhite);
}

void ColouriseGroovyDoc(Sci_PositionU startPos, Sci_Position lengthDoc, int initStyle, WordList *keywordLists[], Accessor &styler) {
	int lineStateLineType = 0;

	KeywordType kwType = KeywordType::None;
	int chBeforeIdentifier = 0;

	std::vector<int> nestedState; // string interpolation "${}"
	int bracketCount = 0; // for () and []

	int visibleChars = 0;
	int chBefore = 0;
	int visibleCharsBefore = 0;
	int chPrevNonWhite = 0;
	int stylePrevNonWhite = SCE_GROOVY_DEFAULT;
	DocTagState docTagState = DocTagState::None;
	EscapeSequence escSeq;

	StyleContext sc(startPos, lengthDoc, initStyle, styler);
	if (sc.currentLine > 0) {
		int lineState = styler.GetLineState(sc.currentLine - 1);
		/*
		2: lineStateLineType
		3: nestedState count
		3*4: nestedState
		*/
		bracketCount = (lineState >> 2) & 0x3f;
		lineState >>= 8;
		if (lineState) {
			UnpackLineState(lineState, nestedState);
		}
	}
	if (startPos == 0) {
		if (sc.Match('#', '!')) {
			// Shell Shebang at beginning of file
			sc.SetState(SCE_GROOVY_COMMENTLINE);
			sc.Forward();
			lineStateLineType = GroovyLineStateMaskLineComment;
		}
	} else if (IsSpaceEquiv(initStyle)) {
		// look back for better slashy string colouring
		LookbackNonWhite(styler, startPos, SCE_GROOVY_TASKMARKER, chPrevNonWhite, stylePrevNonWhite);
	}

	while (sc.More()) {
		switch (sc.state) {
		case SCE_GROOVY_OPERATOR:
		case SCE_GROOVY_OPERATOR2:
		case SCE_GROOVY_OPERATOR_PF:
			sc.SetState(SCE_GROOVY_DEFAULT);
			break;

		case SCE_GROOVY_NUMBER:
			if (!IsDecimalNumberEx(sc.chPrev, sc.ch, sc.chNext)) {
				sc.SetState(SCE_GROOVY_DEFAULT);
			}
			break;

		case SCE_GROOVY_IDENTIFIER:
		case SCE_GROOVY_ANNOTATION:
		case SCE_GROOVY_ATTRIBUTE_AT:
			if (!IsGroovyIdentifierChar(sc.ch)) {
				if (sc.state == SCE_GROOVY_ANNOTATION) {
					if (sc.ch == '.') {
						sc.SetState(SCE_GROOVY_OPERATOR);
						sc.ForwardSetState(SCE_GROOVY_ANNOTATION);
						continue;
					}
				} else if (sc.state == SCE_GROOVY_IDENTIFIER) {
					char s[MaxKeywordSize];
					sc.GetCurrent(s, sizeof(s));
					if (s[0] == '@') {
						if (StrEqual(s, "@interface")) {
							sc.ChangeState(SCE_GROOVY_WORD);
							kwType = KeywordType::Annotation;
						} else {
							sc.ChangeState(SCE_GROOVY_ANNOTATION);
							continue;
						}
					} else if (keywordLists[KeywordIndex_Keyword]->InList(s)) {
						const bool demoted = chBefore == '.' || chBefore == '&';
						sc.ChangeState(demoted ? SCE_GROOVY_WORD_DEMOTED : SCE_GROOVY_WORD);
						if (!demoted) {
							if (StrEqual(s, "import")) {
								if (visibleChars == sc.LengthCurrent()) {
									lineStateLineType = GroovyLineStateMaskImport;
								}
							} else if (StrEqualsAny(s, "class", "new", "extends", "instanceof", "throws", "as")) {
								kwType = KeywordType::Class;
							} else if (StrEqualsAny(s, "interface", "implements")) {
								kwType = KeywordType::Interface;
							} else if (StrEqual(s, "trait")) {
								kwType = KeywordType::Trait;
							} else if (StrEqual(s, "enum")) {
								kwType = KeywordType::Enum;
							} else if (StrEqualsAny(s, "return", "else")) {
								kwType = KeywordType::Return;
							} else if (StrEqualsAny(s, "if", "while")) {
								// to avoid treating following code as type cast:
								// if (identifier) expression, while (identifier) expression
								kwType = KeywordType::While;
							}
							if (kwType > KeywordType::None && kwType < KeywordType::Return) {
								const int chNext = GetDocNextChar(sc);
								if (!IsGroovyIdentifierStart(chNext)) {
									kwType = KeywordType::None;
								}
							}
						}
					} else if (keywordLists[KeywordIndex_Type]->InList(s)) {
						sc.ChangeState(SCE_GROOVY_WORD2);
					} else if (keywordLists[KeywordIndex_Class]->InList(s)) {
						sc.ChangeState(SCE_GROOVY_CLASS);
					} else if (keywordLists[KeywordIndex_Interface]->InList(s)) {
						sc.ChangeState(SCE_GROOVY_INTERFACE);
					} else if (keywordLists[KeywordIndex_Enumeration]->InList(s)) {
						sc.ChangeState(SCE_GROOVY_ENUM);
					} else if (keywordLists[KeywordIndex_Constant]->InList(s)) {
						sc.ChangeState(SCE_GROOVY_CONSTANT);
					} else if (escSeq.outerState == SCE_GROOVY_DEFAULT && sc.ch == ':') {
						if (sc.chNext == ':') {
							// type::method
							sc.ChangeState(SCE_GROOVY_CLASS);
						} else if (bracketCount == 0 && nestedState.empty() && !AnyOf(chBefore, ',', '{', '(') && visibleChars == sc.LengthCurrent()) {
							const int chNext = GetDocNextChar(sc, true);
							if (IsADigit(chNext) || chNext == '\'' || chNext == '\"') {
								sc.ChangeState(SCE_GROOVY_PROPERTY);
							} else {
								sc.ChangeState(SCE_GROOVY_LABEL);
							}
						} else {
							sc.ChangeState(SCE_GROOVY_PROPERTY);
						}
					} else if (escSeq.outerState == SCE_GROOVY_DEFAULT && sc.ch != '.') {
						if (kwType > KeywordType::None && kwType < KeywordType::Return) {
							sc.ChangeState(static_cast<int>(kwType));
						} else {
							const int chNext = GetDocNextChar(sc, sc.ch == ')');
							if (sc.ch == ')') {
								if (chBeforeIdentifier == '(' && (chNext == '(' || (kwType != KeywordType::While && IsGroovyIdentifierChar(chNext)))) {
									// (type)(expression)
									// (type)expression, (type)++identifier, (type)--identifier
									sc.ChangeState(SCE_GROOVY_CLASS);
								}
							} else if (chNext == '(' || IsADigit(chNext) || chNext == '\'' || chNext == '"') {
								// property value
								// method parameter
								if (chNext == '(' && kwType != KeywordType::Return && (IsGroovyIdentifierChar(chBefore) || chBefore == ']')) {
									// type method()
									// type[] method()
									// type<type> method()
									sc.ChangeState(SCE_GROOVY_FUNCTION_DEFINITION);
								} else {
									sc.ChangeState(SCE_GROOVY_FUNCTION);
								}
							} else if (sc.Match('[', ']') || sc.Match('.', '&')
								|| (sc.ch == '<' && (sc.chNext == '>' || sc.chNext == '?'))
								|| (chBeforeIdentifier == '<' && (chNext == '>' || chNext == '<'))) {
								// type[] identifier
								// type.&method
								// type<>, type<?>, type<? super T>
								// type<type>
								// type<type<type>>
								// type<type, type>
								// class type implements interface, interface {}
								sc.ChangeState(SCE_GROOVY_CLASS);
							} else if (IsGroovyIdentifierStart(chNext)) {
								// type identifier
								// method parameter
								sc.ChangeState(IsLowerCase(s[0]) ? SCE_GROOVY_FUNCTION : SCE_GROOVY_CLASS);
							} else if (chNext == '{' && IsLowerCase(s[0])) {
								// block {}
								sc.ChangeState(SCE_GROOVY_ACTION);
							}
						}
					}
					stylePrevNonWhite = sc.state;
					if (sc.state != SCE_GROOVY_WORD && sc.ch != '.') {
						kwType = KeywordType::None;
					}
					if (escSeq.outerState != SCE_GROOVY_DEFAULT) {
						if (sc.ch == '.' && sc.chNext != '$' && IsGroovyIdentifierStart(sc.chNext)) {
							sc.SetState(SCE_GROOVY_OPERATOR2);
							sc.ForwardSetState(SCE_GROOVY_IDENTIFIER);
						} else {
							sc.SetState(escSeq.outerState);
						}
						continue;
					}
				}
				sc.SetState(SCE_GROOVY_DEFAULT);
			}
			break;

		case SCE_GROOVY_COMMENTLINE:
		case SCE_GROOVY_COMMENTBLOCK:
		case SCE_GROOVY_COMMENTBLOCKDOC:
			if (sc.atLineStart && (sc.state == SCE_GROOVY_COMMENTLINE)) {
				sc.SetState(SCE_GROOVY_DEFAULT);
				break;
			}
			switch (docTagState) {
			case DocTagState::At:
				docTagState = DocTagState::None;
				break;
			case DocTagState::InlineAt:
				if (sc.ch == '}') {
					docTagState = DocTagState::None;
					sc.SetState(SCE_GROOVY_COMMENTTAGAT);
					sc.ForwardSetState(SCE_GROOVY_COMMENTBLOCKDOC);
				}
				break;
			case DocTagState::TagOpen:
			case DocTagState::TagClose:
				if (sc.Match('/', '>') || sc.ch == '>') {
					docTagState = DocTagState::None;
					sc.SetState(SCE_GROOVY_COMMENTTAGHTML);
					sc.Forward((sc.ch == '/') ? 2 : 1);
					sc.SetState(SCE_GROOVY_COMMENTBLOCKDOC);
				}
				break;
			default:
				break;
			}
			if ((sc.state == SCE_GROOVY_COMMENTBLOCK || sc.state == SCE_GROOVY_COMMENTBLOCKDOC) && sc.Match('*', '/')) {
				sc.Forward();
				sc.ForwardSetState(SCE_GROOVY_DEFAULT);
				break;
			}
			if (docTagState == DocTagState::None && sc.state == SCE_GROOVY_COMMENTBLOCKDOC) {
				if (sc.ch == '@' && IsAlpha(sc.chNext) && IsCommentTagPrev(sc.chPrev)) {
					docTagState = DocTagState::At;
					sc.SetState(SCE_GROOVY_COMMENTTAGAT);
				} else if (sc.Match('{', '@') && IsAlpha(sc.GetRelative(2))) {
					docTagState = DocTagState::InlineAt;
					sc.SetState(SCE_GROOVY_COMMENTTAGAT);
					sc.Forward();
				} else if (sc.ch == '<') {
					if (IsAlpha(sc.chNext)) {
						docTagState = DocTagState::TagOpen;
						sc.SetState(SCE_GROOVY_COMMENTTAGHTML);
					} else if (sc.chNext == '/' && IsAlpha(sc.GetRelative(2))) {
						docTagState = DocTagState::TagClose;
						sc.SetState(SCE_GROOVY_COMMENTTAGHTML);
						sc.Forward();
					}
				}
			}
			if (docTagState == DocTagState::None && HighlightTaskMarker(sc, visibleChars, visibleCharsBefore, SCE_GROOVY_TASKMARKER)) {
				continue;
			}
			break;

		case SCE_GROOVY_COMMENTTAGAT:
		case SCE_GROOVY_COMMENTTAGHTML:
			if (!(IsIdentifierChar(sc.ch) || sc.ch == '-' || sc.ch == ':')) {
				sc.SetState(SCE_GROOVY_COMMENTBLOCKDOC);
				continue;
			}
			break;

		case SCE_GROOVY_STRING_SQ:
		case SCE_GROOVY_TRIPLE_STRING_SQ:
		case SCE_GROOVY_STRING_DQ:
		case SCE_GROOVY_TRIPLE_STRING_DQ:
		case SCE_GROOVY_SLASHY_STRING:
		case SCE_GROOVY_DOLLAR_SLASHY:
			if (sc.atLineStart && (sc.state == SCE_GROOVY_STRING_SQ || sc.state == SCE_GROOVY_STRING_DQ)) {
				sc.SetState(SCE_GROOVY_DEFAULT);
			} else if (sc.ch == '\\') {
				if (escSeq.resetEscapeState(sc.state, sc.chNext)) {
					sc.SetState(SCE_GROOVY_ESCAPECHAR);
					sc.Forward();
				}
			} else if (sc.ch == '$' && IsInterpolatedString(sc.state)) {
				escSeq.outerState = sc.state;
				sc.SetState(SCE_GROOVY_OPERATOR2);
				sc.Forward();
				if ((sc.ch == '$' || sc.ch == '/') && escSeq.outerState == SCE_GROOVY_DOLLAR_SLASHY) {
					escSeq.digitsLeft = 1;
					sc.ChangeState(SCE_GROOVY_ESCAPECHAR);
				} else if (sc.ch == '{') {
					nestedState.push_back(escSeq.outerState);
				} else if (sc.ch != '$' && IsGroovyIdentifierStart(sc.ch)) {
					chBefore = '.'; // demoted
					sc.SetState(SCE_GROOVY_IDENTIFIER);
				} else { // error
					sc.SetState(escSeq.outerState);
					continue;
				}
			} else if (sc.state == SCE_GROOVY_SLASHY_STRING || sc.state == SCE_GROOVY_DOLLAR_SLASHY) {
				if (sc.ch == '/' && (sc.state != SCE_GROOVY_DOLLAR_SLASHY || sc.chNext == '$')) {
					if (sc.state == SCE_GROOVY_DOLLAR_SLASHY) {
						sc.Forward();
					}
					sc.ForwardSetState(SCE_GROOVY_DEFAULT);
				}
			} else if (sc.ch == GetStringQuote(sc.state) && (!IsTripleString(sc.state) || (sc.chNext == sc.ch))) {
				if (IsTripleString(sc.state)) {
					sc.Forward(2);
				}
				sc.ForwardSetState(SCE_GROOVY_DEFAULT);
			}
			break;

		case SCE_GROOVY_ESCAPECHAR:
			if (escSeq.atEscapeEnd(sc.ch)) {
				sc.SetState(escSeq.outerState);
				continue;
			}
			break;
		}

		if (sc.state == SCE_GROOVY_DEFAULT) {
			if (sc.ch == '/') {
				if (sc.chNext == '/') {
					visibleCharsBefore = visibleChars;
					sc.SetState(SCE_GROOVY_COMMENTLINE);
					if (visibleChars == 0) {
						lineStateLineType = GroovyLineStateMaskLineComment;
					}
				} else if (sc.chNext == '*') {
					visibleCharsBefore = visibleChars;
					docTagState = DocTagState::None;
					sc.SetState(SCE_GROOVY_COMMENTBLOCK);
					sc.Forward(2);
					if (sc.ch == '*' && sc.chNext != '*') {
						sc.ChangeState(SCE_GROOVY_COMMENTBLOCKDOC);
					}
					continue;
				} else {
					if (IsSlashyStringStart(chPrevNonWhite, stylePrevNonWhite)) {
						sc.SetState(SCE_GROOVY_SLASHY_STRING);
					} else {
						sc.SetState(SCE_GROOVY_OPERATOR);
					}
				}
			} else if (sc.ch == '\'' || sc.ch == '\"') {
				sc.SetState((sc.ch == '\'') ? SCE_GROOVY_STRING_SQ : SCE_GROOVY_STRING_DQ);
				if ((sc.chNext == sc.ch)) {
					static_assert(SCE_GROOVY_TRIPLE_STRING_SQ - SCE_GROOVY_STRING_SQ == SCE_GROOVY_TRIPLE_STRING_DQ - SCE_GROOVY_STRING_DQ);
					sc.ChangeState(sc.state + SCE_GROOVY_TRIPLE_STRING_SQ - SCE_GROOVY_STRING_SQ);
					sc.Forward(2);
				}
			} else if (sc.Match('$' && sc.GetRelative(2) == '/')) {
				sc.SetState(SCE_GROOVY_DOLLAR_SLASHY);
				sc.Forward();
			} else if (sc.ch == '+' || sc.ch == '-') {
				sc.SetState(SCE_GROOVY_OPERATOR);
				if (sc.ch == sc.chNext) {
					sc.ChangeState(SCE_GROOVY_OPERATOR_PF);
					sc.Forward();
				}
			} else if (IsADigit(sc.ch)) {
				sc.SetState(SCE_GROOVY_NUMBER);
			} else if (IsGroovyIdentifierStart(sc.ch)) {
				escSeq.outerState = SCE_GROOVY_DEFAULT;
				chBefore = (stylePrevNonWhite == SCE_GROOVY_FUNCTION) ? 0 : chPrevNonWhite;
				if (chPrevNonWhite != '.') {
					chBeforeIdentifier = chPrevNonWhite;
				}
				sc.SetState(SCE_GROOVY_IDENTIFIER);
			} else if (sc.ch == '@' && IsGroovyIdentifierStart(sc.chNext)) {
				const int state = (sc.chPrev == '.') ? SCE_GROOVY_ATTRIBUTE_AT
						: ((sc.chNext == 'i') ? SCE_GROOVY_IDENTIFIER : SCE_GROOVY_ANNOTATION);
				sc.SetState(state);
			} else if (IsAGraphic(sc.ch)) {
				sc.SetState(SCE_GROOVY_OPERATOR);
				if (!nestedState.empty()) {
					sc.ChangeState(SCE_GROOVY_OPERATOR2);
					if (sc.ch == '{') {
						nestedState.push_back(SCE_GROOVY_DEFAULT);
					} else if (sc.ch == '}') {
						const int outerState = TakeAndPop(nestedState);
						sc.ForwardSetState(outerState);
						continue;
					}
				} else {
					if (sc.ch == '[' || sc.ch == '(') {
						++bracketCount;
					} else if (sc.ch == ']' || sc.ch == ')') {
						if (bracketCount > 0) {
							--bracketCount;
						}
					}
				}
			}
		}

		if (!isspacechar(sc.ch)) {
			visibleChars++;
			if (!IsSpaceEquiv(sc.state)) {
				chPrevNonWhite = sc.ch;
				stylePrevNonWhite = sc.state;
			}
		}
		if (sc.atLineEnd) {
			int lineState = lineStateLineType | (bracketCount << 2);
			if (!nestedState.empty()) {
				lineState |= PackLineState(nestedState) << 8;
			}
			styler.SetLineState(sc.currentLine, lineState);
			lineStateLineType = 0;
			visibleChars = 0;
			visibleCharsBefore = 0;
			docTagState = DocTagState::None;
			kwType = KeywordType::None;
		}
		sc.Forward();
	}

	sc.Complete();
}

struct FoldLineState {
	int lineComment;
	int packageImport;
	constexpr explicit FoldLineState(int lineState) noexcept:
		lineComment(lineState & GroovyLineStateMaskLineComment),
		packageImport((lineState >> 1) & 1) {
	}
};

void FoldGroovyDoc(Sci_PositionU startPos, Sci_Position lengthDoc, int initStyle, WordList *keywordLists[], Accessor &styler) {
	if (!styler.GetPropertyInt("fold")) {
		return;
	}
	const Sci_PositionU endPos = startPos + lengthDoc;
	Sci_Position lineCurrent = styler.GetLine(startPos);
	FoldLineState foldPrev(0);
	int levelCurrent = SC_FOLDLEVELBASE;
	if (lineCurrent > 0) {
		levelCurrent = styler.LevelAt(lineCurrent - 1) >> 16;
		foldPrev = FoldLineState(styler.GetLineState(lineCurrent - 1));
		const Sci_PositionU bracePos = CheckBraceOnNextLine(styler, lineCurrent - 1, SCE_GROOVY_OPERATOR, SCE_GROOVY_TASKMARKER);
		if (bracePos) {
			startPos = bracePos + 1; // skip the brace
		}
	}

	int levelNext = levelCurrent;
	FoldLineState foldCurrent(styler.GetLineState(lineCurrent));
	Sci_PositionU lineStartNext = styler.LineStart(lineCurrent + 1);

	int styleNext = styler.StyleIndexAt(startPos);
	int style = initStyle;
	int visibleChars = 0;

	while (startPos < endPos) {
		const int stylePrev = style;
		style = styleNext;
		styleNext = styler.StyleIndexAt(++startPos);

		switch (style) {
		case SCE_GROOVY_COMMENTBLOCK:
		case SCE_GROOVY_COMMENTBLOCKDOC:
		case SCE_GROOVY_TRIPLE_STRING_SQ:
		case SCE_GROOVY_TRIPLE_STRING_DQ:
		case SCE_GROOVY_SLASHY_STRING:
		case SCE_GROOVY_DOLLAR_SLASHY:
			if (style != stylePrev) {
				levelNext++;
			}
			if (style != styleNext) {
				levelNext--;
			}
			break;

		case SCE_GROOVY_OPERATOR:
		case SCE_GROOVY_OPERATOR2: {
			const char ch = styler[startPos - 1];
			if (ch == '{' || ch == '[' || ch == '(') {
				levelNext++;
			} else if (ch == '}' || ch == ']' || ch == ')') {
				levelNext--;
			}
		} break;
		}

		if (visibleChars == 0 && !IsSpaceEquiv(style)) {
			++visibleChars;
		}
		if (startPos == lineStartNext) {
			const FoldLineState foldNext(styler.GetLineState(lineCurrent + 1));
			levelNext = std::max(levelNext, SC_FOLDLEVELBASE);
			if (foldCurrent.lineComment) {
				levelNext += foldNext.lineComment - foldPrev.lineComment;
			} else if (foldCurrent.packageImport) {
				levelNext += foldNext.packageImport - foldPrev.packageImport;
			} else if (visibleChars) {
				const Sci_PositionU bracePos = CheckBraceOnNextLine(styler, lineCurrent, SCE_GROOVY_OPERATOR, SCE_GROOVY_TASKMARKER);
				if (bracePos) {
					levelNext++;
					startPos = bracePos + 1; // skip the brace
					style = SCE_GROOVY_OPERATOR;
					styleNext = styler.StyleIndexAt(startPos);
				}
			}

			const int levelUse = levelCurrent;
			int lev = levelUse | (levelNext << 16);
			if (levelUse < levelNext) {
				lev |= SC_FOLDLEVELHEADERFLAG;
			}
			styler.SetLevel(lineCurrent, lev);

			lineCurrent++;
			lineStartNext = styler.LineStart(lineCurrent + 1);
			levelCurrent = levelNext;
			foldPrev = foldCurrent;
			foldCurrent = foldNext;
			visibleChars = 0;
		}
	}
}

}

extern const 
const char * const groovyWordListDesc[] = {
	"Keywords",
	"Types",
	"Reserved",
	"Classes",
	"Interfaces",
	"Enumerations",
	"Constants",
	nullptr
};

LexicalClass groovyLexicalClasses[] = {
	// Lexer GROOVY SCLEX_GROOVY SCE_GROOVY_:
	0, "SCE_GROOVY_DEFAULT", "default", "White space",
	1, "SCE_GROOVY_COMMENTLINE", "comment line", "Line comment",
	2, "SCE_GROOVY_COMMENTLINEDOC", "comment line documentation", "Doc line comment",
	3, "SCE_GROOVY_COMMENTBLOCK", "comment", "Block comment",
	4, "SCE_GROOVY_COMMENTBLOCKDOC", "comment documentation", "Doc block comment",
	5, "SCE_GROOVY_COMMENTTAGAT", "comment documentation keyword", "Doc comment @tag",
	6, "SCE_GROOVY_COMMENTTAGHTML", "comment documentation", "Doc comment HTML tag",
	7, "SCE_GROOVY_TASKMARKER", "comment taskmarker", "Task marker",
	8, "SCE_GROOVY_OPERATOR", "operator", "Operator",
	9, "SCE_GROOVY_OPERATOR2", "operator", "Secondary operator",
	10, "SCE_GROOVY_OPERATOR_PF", "operator", "Postfix operator",
	11, "SCE_GROOVY_STRING_DQ", "literal string", "Double quoted string",
	12, "SCE_GROOVY_TRIPLE_STRING_DQ", "literal string multiline", "Triple double quoted string",
	13, "SCE_GROOVY_SLASHY_STRING", "literal string multiline", "Slashy string",
	14, "SCE_GROOVY_DOLLAR_SLASHY", "literal string multiline", "Dollar slashy string",
	15, "SCE_GROOVY_STRING_SQ", "literal string", "Single quoted string",
	16, "SCE_GROOVY_TRIPLE_STRING_SQ", "literal string multiline", "Triple single quoted string",
	17, "SCE_GROOVY_ESCAPECHAR", "literal string escapesequence", "Escape sequence",
	18, "SCE_GROOVY_IDENTIFIER", "identifier", "Identifier",
	19, "SCE_GROOVY_ANNOTATION", "meta.annotation", "Annotation",
	20, "SCE_GROOVY_ATTRIBUTE_AT", "meta.attribute", "Attribute at",
	21, "SCE_GROOVY_NUMBER", "literal numeric", "Number",
	22, "SCE_GROOVY_WORD", "keyword", "Keywords",
	23, "SCE_GROOVY_WORD_DEMOTED", "identifier", "Demoted keyword",
	24, "SCE_GROOVY_WORD2", "keyword", "Secondary keywords",
	25, "SCE_GROOVY_ACTION", "entity.name.function", "Action/method name",
	26, "SCE_GROOVY_PROPERTY", "variable.other.member", "Property",
	27, "SCE_GROOVY_CLASS", "entity.name.type.class", "Class name",
	28, "SCE_GROOVY_INTERFACE", "entity.name.type.interface", "Interface name",
	29, "SCE_GROOVY_TRAIT", "entity.name.type.trait", "Trait name",
	30, "SCE_GROOVY_ENUM", "entity.name.type.enum", "Enum name",
	31, "SCE_GROOVY_CONSTANT", "constant.language", "Constant",
	40, "SCE_GROOVY_FUNCTION", "entity.name.function", "Function name",
	41, "SCE_GROOVY_FUNCTION_DEFINITION", "entity.name.function", "Function definition name",
	42, "SCE_GROOVY_LABEL", "label", "Label",
};

extern const LexerModule lmGroovy(SCLEX_GROOVY, ColouriseGroovyDoc, "groovy", FoldGroovyDoc,
                                   groovyWordListDesc, groovyLexicalClasses, Sci::size(groovyLexicalClasses));
