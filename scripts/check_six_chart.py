#!/usr/bin/env python3
"""Read the actual integer sextic lifts from Lean and check them independently."""

import json
from math import comb
from pathlib import Path
import re
from sympy import Rational as R

from check_six_triangle import require, univariate, coefficients, homogeneous


def recover():
    src = Path(__file__).resolve().parents[1] / 'FormalResearch/Quantum/PackedChart.lean'
    lines = src.read_text().split('def chart (')[1].split('def chartX')[0].splitlines()
    rows = []
    for line in lines:
        match = re.fullmatch(r'  \| (\d) => (.+)', line)
        if not match:
            continue
        row = [0]*7
        require(int(match[1]) == len(rows), 'row index')
        for term in match[2].replace('-', '+-').strip('+').split('+'):
            val, *powers = term.split('*')
            symbols = dict()
            for item in powers:
                power = item.split('^')
                require(power[0] in ('u', 'w') and power[0] not in symbols, 'variable')
                symbols[power[0]] = int(power[1]) if len(power) == 2 else 1
            require(sum(symbols.values()) == 6, 'degree')
            i = symbols.get('u', 0)
            scale = comb(6, i)
            require(int(val) % scale == 0, 'Bernstein divisibility')
            row[i] += int(val)//scale
        rows.append(row)
    require(len(rows) == 9, 'row count')
    return rows


if __name__ == '__main__':
    data = json.loads(Path(__file__).with_name('six_triangle.json').read_text())
    data['Q'] = recover()
    univariate(data, eps=R(1, 1500000))
    homogeneous(data, coefficients(data), degree=6, charge=1000)
