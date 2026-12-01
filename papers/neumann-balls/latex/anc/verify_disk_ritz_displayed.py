#!/usr/bin/env python3
"""Exact audit of the displayed disk Rayleigh--Ritz calculations in S.2.

The matrices are reconstructed from the formula

    B_ij = 1 / (p_i + p_j + 2),
    A_ij = (p_i p_j + m^2) / (p_i + p_j),
    p_i = m + 2 i,

with A_00 = 0 in the exceptional m = i = j = 0 case.  Every acceptance
decision uses exact SymPy rationals; no Bessel zero is evaluated.
"""

from __future__ import annotations

import sympy as sp


if not __debug__:
    raise SystemExit(
        "Refusing optimized Python: exact assertions must remain enabled."
    )


def ritz_matrices(m: int, dimension: int) -> tuple[sp.Matrix, sp.Matrix]:
    powers = [m + 2 * index for index in range(dimension)]

    def form_entry(i: int, j: int) -> sp.Rational:
        denominator = powers[i] + powers[j]
        if denominator == 0:
            return sp.Rational(0)
        return sp.Rational(powers[i] * powers[j] + m * m, denominator)

    form = sp.Matrix(
        dimension,
        dimension,
        lambda i, j: form_entry(i, j),
    )
    mass = sp.Matrix(
        dimension,
        dimension,
        lambda i, j: sp.Rational(1, powers[i] + powers[j] + 2),
    )
    return form, mass


def require_positive_definite(matrix: sp.Matrix) -> None:
    for size in range(1, matrix.rows + 1):
        assert matrix[:size, :size].det() > 0


def main() -> None:
    spectral_parameter = sp.symbols("lambda")

    form_0, mass_0 = ritz_matrices(0, 3)
    determinant_0 = sp.factor(
        (form_0 - spectral_parameter * mass_0).det()
    )
    expected_0 = (
        -spectral_parameter
        * (spectral_parameter**2 - 144 * spectral_parameter + 1920)
        / 17280
    )
    assert sp.expand(determinant_0 - expected_0) == 0
    require_positive_definite(mass_0)

    # The smaller nonzero root is 72 - 8 sqrt(51).  These rational square
    # comparisons prove exactly that it lies below 20.
    assert sp.Rational(13, 2) ** 2 < 51 < 9**2
    assert 72 - 8 * sp.Rational(13, 2) == 20

    form_1, mass_1 = ritz_matrices(1, 3)
    determinant_1_at_32 = (form_1 - 32 * mass_1).det()
    assert determinant_1_at_32 == sp.Rational(29, 675)
    assert mass_1.det() == sp.Rational(1, 345600)
    require_positive_definite(mass_1)
    assert form_1[0, 0] / mass_1[0, 0] == 4 < 32

    form_4, mass_4 = ritz_matrices(4, 2)
    determinant_4 = sp.factor(
        (form_4 - spectral_parameter * mass_4).det()
    )
    expected_4 = (
        spectral_parameter**2 - 264 * spectral_parameter + 6720
    ) / 5040
    assert sp.expand(determinant_4 - expected_4) == 0
    require_positive_definite(mass_4)

    # The smaller root is 132 - 4 sqrt(669).  The displayed rational square
    # bounds prove simultaneously that it is positive and below 32.
    assert 25**2 < 669 < 33**2
    assert 132 - 4 * 33 == 0
    assert 132 - 4 * 25 == 32

    # The three one-dimensional trials quoted before S.2 are exact as well.
    assert tuple(2 * m * (m + 1) for m in (1, 2, 3)) == (4, 12, 24)

    print(
        "PASS: reconstructed S.2 disk Ritz matrices, both displayed "
        "determinant polynomials, the lambda=32 determinant, all Gram "
        "signs, and the exact root comparisons."
    )


if __name__ == "__main__":
    main()
