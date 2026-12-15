// Groovy example
package com.example.app

import groovy.transform.CompileStatic

/**
 * Doc comment for Calculator.
 */
@CompileStatic
class Calculator {
    private String name
    static final int VERSION = 42

    @Deprecated
    int compute(List<Integer> values) {
        int total = 0
        values.eachWithIndex { value, index ->
            total += value * index
        }
        return [total, 0].max()
    }

    String getLabel() {
        return "calc:${name}"
    }

    def slashy = /pattern \d+/
    def dollarSlashy = $/dollar ${name} slashy/$
    def quoted = 'single'
    def triple = """
        multi
        line
        """
}

trait Greeter {
    String greet()
}

enum Color { RED, GREEN, BLUE }

def calc = new Calculator(name: 'demo')
def prices = [1, 2, 3]
println "${calc.label} total=${calc.compute(prices)}"
