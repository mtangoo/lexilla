// This file is part of Notepad4.
// See License.txt for details about distribution and modification.
//! Lexer for JavaScript, JScript, TypeScript, ActionScript.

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
	int outerState = SCE_JS_DEFAULT;
	int digitsLeft = 0;
	bool brace = false;

	// highlight any character as escape sequence.
	void resetEscapeState(int state, int chNext) noexcept {
		outerState = state;
		digitsLeft = (chNext == 'x')? 3 : ((chNext == 'u') ? 5 : 1);
		brace = false;
	}
	bool atEscapeEnd(int ch) noexcept {
		--digitsLeft;
		return digitsLeft <= 0 || !IsAHeXDigit(ch);
	}
};

struct InterpolatedStringState {
	int state;
	int braceCount;
	int jsxTagLevel; // nested JSX tag in expression
};

enum {
	JsLineStateMaskLineComment = 1,		// line comment
	JsLineStateMaskImport = (1 << 1),	// import

	JsLineStateStringInterpolation = 1 << 3,
	JsLineStateLineContinuation = 1 << 4,

	JsOptionEnableJSX = 1,
	JsOptionTypeScript = 2,
};

//KeywordIndex++Autogenerated -- start of section automatically generated
enum {
	KeywordIndex_Keyword = 0,
	KeywordIndex_FutureReservedWord = 1,
	KeywordIndex_Type = 1,
	KeywordIndex_Directive = 2,
	KeywordIndex_Class = 3,
	KeywordIndex_Interface = 4,
	KeywordIndex_Enumeration = 5,
	KeywordIndex_Constant = 6,
	KeywordIndex_Decorator = 7,
	KeywordIndex_Metadata = 7,
	MaxKeywordSize = 24,
};
//KeywordIndex--Autogenerated -- end of section automatically generated

enum class KeywordType {
	None = SCE_JS_DEFAULT,
	Function = SCE_JS_FUNCTION_DEFINITION,
	Class = SCE_JS_CLASS,
	Interface = SCE_JS_INTERFACE,
	Enum = SCE_JS_ENUM,
	Label = SCE_JS_LABEL,
	Return = 0x40,
};

enum class DocTagState {
	None,
	At,				/// @param x
	InlineAt,		/// {@link https://tsdoc.org/}
	XmlOpen,		/// <reference path="" />
	XmlClose,		/// </param>, No this (C# like) style
};

inline bool IsJsIdentifierStartNext(StyleContext &sc) noexcept {
	return IsJsIdentifierStart(sc.chNext) || (sc.chNext == '\\' && sc.GetRelative(2) == 'u');
}

constexpr bool IsSpaceEquiv(int state) noexcept {
	return state <= SCE_JS_TASKMARKER;
}

constexpr int GetStringQuote(int state) noexcept {
	if (state == SCE_JS_TEMPLATELITERAL) {
		return '`';
	}
	if constexpr (SCE_JS_STRING_SQ & 1) {
		return (state & 1) ? '\'' : '\"';
	} else {
		return (state & 1) ? '\"' : '\'';
	}
}

constexpr bool FollowExpression(int chPrevNonWhite, int stylePrevNonWhite) noexcept {
	return stylePrevNonWhite >= SCE_JS_IDENTIFIER
		|| (stylePrevNonWhite >= SCE_JS_NUMBER && stylePrevNonWhite <= SCE_JS_OPERATOR_PF)
		|| chPrevNonWhite == ')' || chPrevNonWhite == ']';
}

constexpr bool IsRegexStart(int chPrevNonWhite, int stylePrevNonWhite) noexcept {
	return stylePrevNonWhite == SCE_JS_WORD || !FollowExpression(chPrevNonWhite, stylePrevNonWhite);
}

inline bool IsJsxTagStart(StyleContext &sc, int chPrevNonWhite, int stylePrevNonWhite) noexcept {
	// https://facebook.github.io/jsx/
	// https://react.dev/learn/writing-markup-with-jsx
	// https://reactjs.org/docs/jsx-in-depth.html
	return (stylePrevNonWhite == SCE_JSX_TAG || IsRegexStart(chPrevNonWhite, stylePrevNonWhite))
		&& (IsJsIdentifierStartNext(sc) || sc.chNext == '>' || sc.chNext == '{');
}

void ColouriseJsDoc(Sci_PositionU startPos, Sci_Position lengthDoc, int initStyle, WordList *keywordLists[], Accessor &styler) {
	int lineStateLineType = 0;
	int lineContinuation = 0;
	bool insideRegexCharacterClass = false; // inside regex character class []

	KeywordType kwType = KeywordType::None;
	int chBeforeIdentifier = 0;

	int jsxTagLevel = 0;
	std::vector<InterpolatedStringState> nestedState; // string interpolation `${}`

	// JSX syntax conflicts with TypeScript type assert.
	// https://www.typescriptlang.org/docs/handbook/jsx.html
	const int option = styler.GetPropertyInt("lexer.lang");

	int visibleChars = 0;
	int visibleCharsBefore = 0;
	int chBefore = 0;
	int chPrevNonWhite = 0;
	int stylePrevNonWhite = SCE_JS_DEFAULT;
	DocTagState docTagState = DocTagState::None;
	EscapeSequence escSeq;

	if (startPos != 0) {
		// backtrack to the line starts JSX or interpolation for better coloring on typing.
		BacktrackToStart(styler, JsLineStateStringInterpolation, startPos, lengthDoc, initStyle);
	}

	StyleContext sc(startPos, lengthDoc, initStyle, styler);
	if (sc.currentLine > 0) {
		const int lineState = styler.GetLineState(sc.currentLine - 1);
		/*
		2: lineStateLineType
		1: JsLineStateStringInterpolation
		1: lineContinuation
		: jsxTagLevel
		*/
		lineContinuation = lineState & JsLineStateLineContinuation;
		jsxTagLevel = lineState >> 4;
	}
	if (startPos == 0) {
		if (sc.Match('#', '!')) {
			// Shell Shebang at beginning of file
			sc.SetState(SCE_JS_COMMENTLINE);
			sc.Forward();
			lineStateLineType = JsLineStateMaskLineComment;
		}
	} else if (IsSpaceEquiv(initStyle)) {
		// look back for better regex colouring
		LookbackNonWhite(styler, startPos, SCE_JS_TASKMARKER, chPrevNonWhite, stylePrevNonWhite);
	}

	while (sc.More()) {
		switch (sc.state) {
		case SCE_JS_OPERATOR:
		case SCE_JS_OPERATOR2:
		case SCE_JS_OPERATOR_PF:
			sc.SetState(SCE_JS_DEFAULT);
			break;

		case SCE_JS_NUMBER:
			if (!IsDecimalNumberEx(sc.chPrev, sc.ch, sc.chNext)) {
				sc.SetState(SCE_JS_DEFAULT);
			}
			break;

		case SCE_JS_IDENTIFIER:
		case SCE_JSX_TAG:
		case SCE_JSX_ATTRIBUTE:
		case SCE_JSX_ATTRIBUTE_AT:
		case SCE_JS_DECORATOR:
			if ((sc.ch == '.' && !(sc.state == SCE_JS_IDENTIFIER || sc.state == SCE_JSX_ATTRIBUTE_AT))
				|| (sc.ch == ':' && (sc.state == SCE_JSX_TAG || sc.state == SCE_JSX_ATTRIBUTE))) {
				const int state = sc.state;
				sc.SetState(SCE_JS_OPERATOR2);
				sc.ForwardSetState(state);
			}
			if (!IsJsIdentifierChar(sc.ch) && !sc.Match('\\', 'u') && !(sc.ch == '-' && (sc.state == SCE_JSX_TAG || sc.state == SCE_JSX_ATTRIBUTE))) {
				if (sc.state == SCE_JS_IDENTIFIER) {
					char s[MaxKeywordSize];
					sc.GetCurrent(s, sizeof(s));
					if (keywordLists[KeywordIndex_Directive]->InList(s)) {
						sc.ChangeState(SCE_JS_DIRECTIVE);
						if (StrEqualsAny(s, "import", "require")) {
							lineStateLineType = JsLineStateMaskImport;
						}
					} else if (keywordLists[KeywordIndex_Keyword]->InList(s)) {
						sc.ChangeState(SCE_JS_WORD);
						if (chBefore == '.') {
							sc.ChangeState(SCE_JS_WORD2);
						} else if (StrEqualsAny(s, "class", "extends","new", "type", "as", "is")) {
							kwType = KeywordType::Class;
						} else if (StrEqual(s, "function")) {
							kwType = KeywordType::Function;
						} else if (StrEqualsAny(s, "interface", "implements")) {
							kwType = KeywordType::Interface;
						} else if (StrEqual(s, "enum")) {
							kwType = KeywordType::Enum;
						} else if (StrEqualsAny(s, "break", "continue")) {
							kwType = KeywordType::Label;
						} else if (StrEqualsAny(s, "return", "await", "yield", "else")) {
							kwType = KeywordType::Return;
						}
						if (chBefore == '.' || (kwType > KeywordType::None && kwType < KeywordType::Return)) {
							const int chNext = GetLineNextChar(sc);
							if (!(IsJsIdentifierStart(chNext) || chNext == '\\')) {
								kwType = KeywordType::None;
								if (chBefore == '.' && chNext == '(') {
									sc.ChangeState(SCE_JS_FUNCTION);
								}
							}
						}
					} else if (keywordLists[KeywordIndex_FutureReservedWord]->InList(s)) {
						sc.ChangeState(SCE_JS_WORD2);
					} else if (keywordLists[KeywordIndex_Class]->InList(s)) {
						sc.ChangeState(SCE_JS_CLASS);
					} else if (keywordLists[KeywordIndex_Interface]->InList(s)) {
						sc.ChangeState(SCE_JS_INTERFACE);
					} else if (keywordLists[KeywordIndex_Enumeration]->InList(s)) {
						sc.ChangeState(SCE_JS_ENUM);
					} else if (keywordLists[KeywordIndex_Constant]->InList(s)) {
						sc.ChangeState(SCE_JS_CONSTANT);
					} else if (sc.ch == ':' || sc.Match('?', ':')) {
						if (AnyOf(chBefore, ',', '{', 'c', 'd', 'e') || (chBefore == ';' && (option & JsOptionTypeScript) != 0)) {
							// JavaScript: { property: value, }
							// TypeScript: { [public | protected | private] property?: type; }
							sc.ChangeState(SCE_JS_KEY);
						} else if (sc.ch == ':' && IsJumpLabelPrevASI(chBefore)) {
							sc.ChangeState(SCE_JS_LABEL);
						}
					} else if (sc.ch != '.') {
						if (kwType > KeywordType::None && kwType < KeywordType::Return) {
							sc.ChangeState(static_cast<int>(kwType));
						} else {
							const int chNext = GetDocNextChar(sc, sc.ch == '?');
							if (chNext == '(' && sc.ch != '?') {
								if (kwType != KeywordType::Return && (IsIdentifierChar(chBefore) || chBefore == ']')) {
									sc.ChangeState(SCE_JS_FUNCTION_DEFINITION);
								} else {
									sc.ChangeState(SCE_JS_FUNCTION);
								}
							} else if (sc.Match('[', ']')
								|| (chBeforeIdentifier == '<' && (chNext == '>' || chNext == '<'))) {
								// type[]
								// type<type>
								// type<type?>
								// type<type<type>>
								// type<type, type>
								// class type implements interface, interface {}
								sc.ChangeState(SCE_JS_CLASS);
							}
						}
					}
					stylePrevNonWhite = sc.state;
					if (sc.state != SCE_JS_WORD && sc.ch != '.') {
						kwType = KeywordType::None;
					}
				}
				sc.SetState((sc.state == SCE_JSX_TAG || sc.state == SCE_JSX_ATTRIBUTE) ? SCE_JSX_OTHER : SCE_JS_DEFAULT);
				continue;
			}
			break;

		case SCE_JS_STRING_SQ:
		case SCE_JS_STRING_DQ:
		case SCE_JSX_STRING_SQ:
		case SCE_JSX_STRING_DQ:
		case SCE_JS_TEMPLATELITERAL:
			if (sc.atLineStart && sc.state != SCE_JS_TEMPLATELITERAL) {
				if (lineContinuation) {
					lineContinuation = 0;
				} else {
					sc.SetState((sc.state == SCE_JSX_STRING_SQ || sc.state == SCE_JSX_STRING_DQ) ? SCE_JSX_OTHER : SCE_JS_DEFAULT);
					continue;
				}
			}
			if (sc.ch == '\\') {
				if (IsEOLChar(sc.chNext)) {
					if (sc.state != SCE_JS_TEMPLATELITERAL) {
						lineContinuation = JsLineStateLineContinuation;
					}
				} else {
					escSeq.resetEscapeState(sc.state, sc.chNext);
					sc.SetState(SCE_JS_ESCAPECHAR);
					sc.Forward();
					if (sc.Match('u', '{')) {
						escSeq.brace = true;
						escSeq.digitsLeft = 9; // Unicode code point
						sc.Forward();
					}
				}
			} else if (sc.ch == GetStringQuote(sc.state)) {
				sc.Forward();
				if ((sc.state == SCE_JS_STRING_SQ || sc.state == SCE_JS_STRING_DQ) && (chBefore == ',' || chBefore == '{')) {
					// json key
					const int chNext = GetLineNextChar(sc);
					if (chNext == ':') {
						sc.ChangeState(SCE_JS_KEY);
					}
				}
				sc.SetState((sc.state == SCE_JSX_STRING_SQ || sc.state == SCE_JSX_STRING_DQ) ? SCE_JSX_OTHER : SCE_JS_DEFAULT);
				continue;
			} else if (sc.state == SCE_JS_TEMPLATELITERAL && sc.Match('$', '{')) {
				nestedState.push_back({sc.state, 1, jsxTagLevel});
				sc.SetState(SCE_JS_OPERATOR2);
				sc.Forward();
			}
			break;

		case SCE_JS_ESCAPECHAR:
			if (escSeq.atEscapeEnd(sc.ch)) {
				if (escSeq.brace && sc.ch == '}') {
					sc.Forward();
				}
				sc.SetState(escSeq.outerState);
				continue;
			}
			break;

		case SCE_JS_REGEX:
			if (sc.atLineStart) {
				sc.SetState(SCE_JS_DEFAULT);
			} else if (sc.ch == '\\') {
				sc.Forward();
			} else if (sc.ch == '[' || sc.ch == ']') {
				insideRegexCharacterClass = sc.ch == '[';
			} else if (sc.ch == '/' && !insideRegexCharacterClass) {
				sc.Forward();
				// regex flags
				while (IsLowerCase(sc.ch)) {
					sc.Forward();
				}
				sc.SetState(SCE_JS_DEFAULT);
			}
			break;

		case SCE_JS_COMMENTLINE:
		case SCE_JS_COMMENTLINEDOC:
		case SCE_JS_COMMENTBLOCK:
		case SCE_JS_COMMENTBLOCKDOC:
			if (sc.atLineStart && (sc.state == SCE_JS_COMMENTLINE || sc.state == SCE_JS_COMMENTLINEDOC)) {
				sc.SetState(SCE_JS_DEFAULT);
				break;
			}
			switch (docTagState) {
			case DocTagState::At:
				docTagState = DocTagState::None;
				break;
			case DocTagState::InlineAt:
				if (sc.ch == '}') {
					docTagState = DocTagState::None;
					sc.SetState(SCE_JS_COMMENTTAGAT);
					sc.ForwardSetState(SCE_JS_COMMENTBLOCKDOC);
				}
				break;
			case DocTagState::XmlOpen:
			case DocTagState::XmlClose:
				if (sc.Match('/', '>') || sc.ch == '>') {
					docTagState = DocTagState::None;
					sc.SetState(SCE_JS_COMMENTTAGXML);
					sc.Forward((sc.ch == '/') ? 2 : 1);
					sc.SetState(SCE_JS_COMMENTLINEDOC);
				}
				break;
			default:
				break;
			}
			if ((sc.state == SCE_JS_COMMENTBLOCK || sc.state == SCE_JS_COMMENTBLOCKDOC) && sc.Match('*', '/')) {
				sc.Forward();
				sc.ForwardSetState(SCE_JS_DEFAULT);
				break;
			}
			if (docTagState == DocTagState::None) {
				if (sc.ch == '@' && IsLowerCase(sc.chNext) && IsCommentTagPrev(sc.chPrev)) {
					docTagState = DocTagState::At;
					escSeq.outerState = sc.state;
					sc.SetState(SCE_JS_COMMENTTAGAT);
				} else if (sc.state == SCE_JS_COMMENTBLOCKDOC && sc.Match('{', '@') && IsLowerCase(sc.GetRelative(2))) {
					docTagState = DocTagState::InlineAt;
					escSeq.outerState = sc.state;
					sc.SetState(SCE_JS_COMMENTTAGAT);
					sc.Forward();
				} else if (sc.state == SCE_JS_COMMENTLINEDOC && sc.ch == '<') {
					if (IsLowerCase(sc.chNext)) {
						docTagState = DocTagState::XmlOpen;
						escSeq.outerState = sc.state;
						sc.SetState(SCE_JS_COMMENTTAGXML);
					} else if (sc.chNext == '/' && IsLowerCase(sc.GetRelative(2))) {
						docTagState = DocTagState::XmlClose;
						escSeq.outerState = sc.state;
						sc.SetState(SCE_JS_COMMENTTAGXML);
						sc.Forward();
					}
				} else if (HighlightTaskMarker(sc, visibleChars, visibleCharsBefore, SCE_JS_TASKMARKER)) {
					continue;
				}
			}
			break;

		case SCE_JS_COMMENTTAGAT:
		case SCE_JS_COMMENTTAGXML:
			if (!(IsIdentifierChar(sc.ch) || sc.ch == '-')) {
				sc.SetState(escSeq.outerState);
				continue;
			}
			break;

		case SCE_JSX_TEXT:
		case SCE_JSX_OTHER:
			if (sc.ch == '>' || sc.Match('/', '>')) {
				sc.SetState(SCE_JSX_TAG);
				if (sc.ch == '/') {
					// self closing <tag />
					--jsxTagLevel;
					sc.Forward();
				}
				chPrevNonWhite = '>';
				stylePrevNonWhite = SCE_JSX_TAG;
				sc.ForwardSetState((jsxTagLevel == 0) ? SCE_JS_DEFAULT : SCE_JSX_TEXT);
				continue;
			} else if (sc.ch == '=' && (sc.state == SCE_JSX_OTHER)) {
				sc.SetState(SCE_JS_OPERATOR2);
				sc.ForwardSetState(SCE_JSX_OTHER);
				continue;
			} else if ((sc.ch == '\'' || sc.ch == '\"') && (sc.state == SCE_JSX_OTHER)) {
				chBefore = 0;
				sc.SetState((sc.ch == '\'') ? SCE_JSX_STRING_SQ : SCE_JSX_STRING_DQ);
			} else if ((sc.state == SCE_JSX_OTHER) && (IsJsIdentifierStart(sc.ch) || sc.Match('\\', 'u'))) {
				sc.SetState(SCE_JSX_ATTRIBUTE);
			} else if (sc.ch == '{') {
				nestedState.push_back({sc.state, 1, jsxTagLevel});
				jsxTagLevel = 0;
				sc.SetState(SCE_JS_OPERATOR2);
			} else if (sc.Match('<', '/')) {
				--jsxTagLevel;
				sc.SetState(SCE_JSX_TAG);
				sc.Forward();
			} else if (sc.ch == '<') {
				++jsxTagLevel;
				sc.SetState(SCE_JSX_TAG);
			}
			break;
		}

		if (sc.state == SCE_JS_DEFAULT) {
			if (sc.ch == '/') {
				if (sc.chNext == '/' || sc.chNext == '*') {
					docTagState = DocTagState::None;
					visibleCharsBefore = visibleChars;
					const int chNext = sc.chNext;
					sc.SetState((chNext == '/') ? SCE_JS_COMMENTLINE : SCE_JS_COMMENTBLOCK);
					sc.Forward(2);
					if (sc.ch == '!' || (sc.ch == chNext && sc.chNext != chNext)) {
						static_assert(SCE_JS_COMMENTLINEDOC - SCE_JS_COMMENTLINE == SCE_JS_COMMENTBLOCKDOC - SCE_JS_COMMENTBLOCK);
						sc.ChangeState(sc.state + SCE_JS_COMMENTLINEDOC - SCE_JS_COMMENTLINE);
					}
					if (chNext == '/') {
						if (visibleChars == 0) {
							lineStateLineType = JsLineStateMaskLineComment;
						}
					}
					continue;
				}
				if (!IsEOLChar(sc.chNext) && IsRegexStart(chPrevNonWhite, stylePrevNonWhite)) {
					insideRegexCharacterClass = false;
					sc.SetState(SCE_JS_REGEX);
				} else {
					sc.SetState(SCE_JS_OPERATOR);
				}
			}
			else if (sc.ch == '\'' || sc.ch == '\"') {
				chBefore = chPrevNonWhite;
				sc.SetState((sc.ch == '\'') ? SCE_JS_STRING_SQ : SCE_JS_STRING_DQ);
			} else if (sc.ch == '`') {
				sc.SetState(SCE_JS_TEMPLATELITERAL);
			} else if (IsNumberStartEx(sc.chPrev, sc.ch, sc.chNext)) {
				sc.SetState(SCE_JS_NUMBER);
			} else if (sc.ch == '@' && IsJsIdentifierStartNext(sc)) {
				sc.SetState((sc.chPrev == '.') ? SCE_JSX_ATTRIBUTE_AT : SCE_JS_DECORATOR);
			} else if (IsJsIdentifierStart(sc.ch) || sc.Match('\\', 'u')) {
				chBefore = chPrevNonWhite;
				if (chPrevNonWhite != '.') {
					chBeforeIdentifier = chPrevNonWhite;
				}
				sc.SetState(SCE_JS_IDENTIFIER);
			}
			else if (sc.ch == '+' || sc.ch == '-') {
				sc.SetState(SCE_JS_OPERATOR);
				if (sc.ch == sc.chNext) {
					// highlight ++ and -- as different style to simplify regex detection.
					sc.ChangeState(SCE_JS_OPERATOR_PF);
					sc.Forward();
				}
			} else if (sc.ch == '<' && (option & JsOptionEnableJSX) != 0) {
				// <tag></tag>
				if (sc.chNext == '/') {
					--jsxTagLevel;
					sc.SetState(SCE_JSX_TAG);
					sc.Forward();
				} else if (IsJsxTagStart(sc, chPrevNonWhite, stylePrevNonWhite)) {
					++jsxTagLevel;
					sc.SetState(SCE_JSX_TAG);
				} else {
					sc.SetState(SCE_JS_OPERATOR);
				}
			} else if (IsAGraphic(sc.ch)) {
				const bool interpolating = !nestedState.empty();
				sc.SetState(interpolating ? SCE_JS_OPERATOR2 : SCE_JS_OPERATOR);
				if (interpolating && (sc.ch == '{' || sc.ch == '}')) {
					InterpolatedStringState &state = nestedState.back();
					state.braceCount += ('{' + '}')/2 - sc.ch;
					if (state.braceCount <= 0) {
						escSeq.outerState = state.state;
						jsxTagLevel = state.jsxTagLevel;
						nestedState.pop_back();
						sc.ForwardSetState(escSeq.outerState);
						continue;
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
			int lineState = lineContinuation | lineStateLineType | (jsxTagLevel << 4);
			if (!nestedState.empty()) {
				lineState |= JsLineStateStringInterpolation;
			}
			styler.SetLineState(sc.currentLine, lineState);
			lineStateLineType = 0;
			visibleChars = 0;
			visibleCharsBefore = 0;
			kwType = KeywordType::None;
			docTagState = DocTagState::None;
		}
		sc.Forward();
	}

	sc.Complete();
}

struct FoldLineState {
	int lineComment;
	int packageImport;
	int lineContinuation;
	constexpr explicit FoldLineState(int lineState) noexcept:
		lineComment(lineState & JsLineStateMaskLineComment),
		packageImport((lineState >> 1) & 1),
		lineContinuation((lineState >> 4) & 1) {
	}
};

void FoldJsDoc(Sci_PositionU startPos, Sci_Position lengthDoc, int initStyle, WordList *keywordLists[], Accessor &styler) {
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
		const Sci_PositionU bracePos = CheckBraceOnNextLine(styler, lineCurrent - 1, SCE_JS_OPERATOR, SCE_JS_TASKMARKER);
		if (bracePos) {
			startPos = bracePos + 1; // skip the brace
		}
	}

	int levelNext = levelCurrent;
	FoldLineState foldCurrent(styler.GetLineState(lineCurrent));
	Sci_PositionU lineStartNext = styler.LineStart(lineCurrent + 1);

	char chNext = styler[startPos];
	int styleNext = styler.StyleIndexAt(startPos);
	int style = initStyle;
	int visibleChars = 0;

	while (startPos < endPos) {
		const char ch = chNext;
		const int stylePrev = style;
		style = styleNext;
		chNext = styler[++startPos];
		styleNext = styler.StyleIndexAt(startPos);

		switch (style) {
		case SCE_JS_COMMENTBLOCK:
		case SCE_JS_COMMENTBLOCKDOC:
		case SCE_JS_TEMPLATELITERAL:
			if (style != stylePrev) {
				levelNext++;
			}
			if (style != styleNext) {
				levelNext--;
			}
			break;

		case SCE_JS_OPERATOR:
		case SCE_JS_OPERATOR2:
			if (ch == '{' || ch == '[' || ch == '(') {
				levelNext++;
			} else if (ch == '}' || ch == ']' || ch == ')') {
				levelNext--;
			}
			break;

		case SCE_JSX_TAG:
			if (ch == '<') {
				if (chNext == '/') {
					levelNext--;
					startPos++;
					chNext = styler[startPos];
					styleNext = styler.StyleIndexAt(startPos);
				} else {
					levelNext++;
				}
			} else if (ch == '/' && chNext == '>') {
				levelNext--;
			}
			break;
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
			} else if (foldCurrent.lineContinuation | foldPrev.lineContinuation) {
				levelNext += foldCurrent.lineContinuation - foldPrev.lineContinuation;
			} else if (visibleChars) {
				const Sci_PositionU bracePos = CheckBraceOnNextLine(styler, lineCurrent, SCE_JS_OPERATOR, SCE_JS_TASKMARKER);
				if (bracePos) {
					levelNext++;
					startPos = bracePos + 1; // skip the brace
					style = SCE_JS_OPERATOR;
					chNext = styler[startPos];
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
const char * const jsWordListDesc[] = {
	"Keywords",
	"Future reserved words",
	"Directives",
	"Classes",
	"Interfaces",
	"Enumerations",
	"Constants",
	"Decorators",
	nullptr
};

LexicalClass jsLexicalClasses[] = {
	// Lexer JAVASCRIPT SCLEX_JAVASCRIPT SCE_JS_:
	0, "SCE_JS_DEFAULT", "default", "White space",
	1, "SCE_JS_COMMENTLINE", "comment line", "Line comment",
	2, "SCE_JS_COMMENTLINEDOC", "comment line documentation", "Doc line comment",
	3, "SCE_JS_COMMENTBLOCK", "comment", "Block comment",
	4, "SCE_JS_COMMENTBLOCKDOC", "comment documentation", "Doc block comment",
	5, "SCE_JS_HTMLCOMMENT", "comment", "HTML comment",
	6, "SCE_JS_COMMENTTAGAT", "comment documentation keyword", "Doc comment @tag",
	7, "SCE_JS_COMMENTTAGXML", "comment documentation keyword", "Doc comment XML tag",
	8, "SCE_JS_TASKMARKER", "comment taskmarker", "Task marker",
	9, "SCE_JS_NUMBER", "literal numeric", "Number",
	11, "SCE_JSX_OTHER", "default", "JSX other",
	12, "SCE_JSX_TEXT", "default", "JSX text",
	13, "SCE_JS_TEMPLATELITERAL", "literal string multiline", "Template literal",
	14, "SCE_JS_REGEX", "literal regex", "Regular expression",
	15, "SCE_JS_STRING_SQ", "literal string", "Single quoted string",
	16, "SCE_JS_STRING_DQ", "literal string", "Double quoted string",
	17, "SCE_JSX_STRING_SQ", "literal string", "JSX single quoted attribute string",
	18, "SCE_JSX_STRING_DQ", "literal string", "JSX double quoted attribute string",
	19, "SCE_JS_ESCAPECHAR", "literal string escapesequence", "Escape sequence",
	20, "SCE_JS_OPERATOR_PF", "operator", "Operator",
	21, "SCE_JS_OPERATOR", "operator", "Operator",
	22, "SCE_JS_OPERATOR2", "operator", "Secondary operator",
	23, "SCE_JS_IDENTIFIER", "identifier", "Identifier",
	24, "SCE_JSX_TAG", "tag", "JSX tag name",
	25, "SCE_JSX_ATTRIBUTE", "variable.attribute", "JSX attribute",
	26, "SCE_JSX_ATTRIBUTE_AT", "variable.attribute", "JSX attribute",
	27, "SCE_JS_DECORATOR", "meta.annotation", "Decorator",
	28, "SCE_JS_FUNCTION_DEFINITION", "entity.name.function", "Function definition name",
	29, "SCE_JS_FUNCTION", "entity.name.function", "Function name",
	30, "SCE_JS_WORD", "keyword", "Keywords",
	31, "SCE_JS_WORD2", "keyword", "Secondary keywords",
	40, "SCE_JS_DIRECTIVE", "keyword.control", "Directive",
	41, "SCE_JS_CLASS", "entity.name.type.class", "Class name",
	42, "SCE_JS_INTERFACE", "entity.name.type.interface", "Interface name",
	43, "SCE_JS_ENUM", "entity.name.type.enum", "Enum name",
	44, "SCE_JS_CONSTANT", "constant.language", "Constant",
	45, "SCE_JS_KEY", "key", "Object key",
	46, "SCE_JS_LABEL", "label", "Label",
};

extern const LexerModule lmJavaScript(SCLEX_JAVASCRIPT, ColouriseJsDoc, "javascript", FoldJsDoc,
                                          jsWordListDesc, jsLexicalClasses, Sci::size(jsLexicalClasses));
