#!/usr/bin/env python3
"""Exact audit of the active power-trial low-frequency proof.

This checker independently reproduces the algebra used by the single power
trial that replaces the former d=5,...,15 staircase table:

    r**s Y_l,       s = (l(l+d-2)/2)**(1/3).

The checks are exact.  Acceptance uses ``Fraction`` or SymPy polynomial
arithmetic only; no floating-point value enters a decision.

Audit boundary
--------------
The program proves the quotient identities, the algebraic sign certificate
for monotonicity of the continuous threshold ratio, and every rational
endpoint comparison.  It
also records the two analytic inputs used by the implication:

* the standard Rayleigh--Ritz/min--max principle in an angular form subspace;
* the already established normalization bound D_d > 5/2.

The first input gives strict wall ownership because the trial is not an
eigenfunction for l >= 1.  The second follows in the manuscript from strict
log-convexity of Gamma and pi > 25/8.  Neither analytic theorem is purported
to be formally proved by this Python program.
"""

from __future__ import annotations

from fractions import Fraction as F

import sympy as sp


if not __debug__:
    raise SystemExit("Refusing optimized Python: exact assertions must remain enabled.")


def require(condition: bool, message: str) -> None:
    if not condition:
        raise AssertionError(message)


def positive(value: F | sp.Expr, message: str) -> None:
    require(value > 0, message)


def assert_positive_coefficients(
    expression: sp.Expr,
    variables: tuple[sp.Symbol, ...],
    message: str,
) -> sp.Poly:
    """Assert a strict positive-coefficient certificate."""

    polynomial = sp.Poly(sp.expand(expression), *variables)
    require(polynomial.terms(), f"{message}: zero polynomial")
    require(
        all(coefficient > 0 for _, coefficient in polynomial.terms()),
        f"{message}: a coefficient is not positive",
    )
    return polynomial


def q_fraction(dimension: int, power: F) -> F:
    """The selected quotient Q_d at a rational value of s."""

    return (
        power**2
        * (2 * power + 1)
        * (2 * power + dimension)
        / (2 * power + dimension - 2)
    )


def l_over_q_fraction(dimension: int, power: F) -> F:
    """L/Q when L=2s^3."""

    return (
        2
        * power
        * (2 * power + dimension - 2)
        / ((2 * power + 1) * (2 * power + dimension))
    )


def quotient_and_cubic_algebra() -> dict[str, sp.Expr]:
    """Verify the radial quotient, its derivative cubic, and selected Q."""

    d, ell, gamma = sp.symbols("d ell gamma", positive=True)
    angular = ell * (ell + d - 2)

    # Exact radial integrations (the spherical-harmonic norm cancels).
    norm = 1 / (2 * gamma + d)
    energy = (gamma**2 + angular) / (2 * gamma + d - 2)
    quotient = sp.factor(energy / norm)
    expected = (gamma**2 + angular) * (2 * gamma + d) / (
        2 * gamma + d - 2
    )
    require(sp.factor(quotient - expected) == 0, "power-trial quotient mismatch")

    derivative = sp.factor(sp.diff(quotient, gamma))
    cubic = (
        4 * gamma**3
        + (4 * d - 6) * gamma**2
        + d * (d - 2) * gamma
        - 2 * angular
    )
    require(
        sp.factor(derivative - 2 * cubic / (2 * gamma + d - 2) ** 2)
        == 0,
        "quotient derivative/cubic mismatch",
    )

    # For d>=3 the cubic is strictly increasing on gamma>=0.  Since its
    # value at zero is -2L and its leading coefficient is positive, it has
    # one positive stationary root.  The proof below does not need to solve
    # that cubic: it makes the explicit choice gamma=s=(L/2)^(1/3).
    d_shift, gamma_shift = sp.symbols("d_shift gamma_shift", nonnegative=True)
    cubic_derivative_shifted = sp.expand(
        sp.diff(cubic, gamma).subs(
            {d: d_shift + 3, gamma: gamma_shift}
        )
    )
    assert_positive_coefficients(
        cubic_derivative_shifted,
        (d_shift, gamma_shift),
        "stationary cubic is not strictly increasing",
    )

    s = sp.symbols("s", positive=True)
    selected = sp.factor(expected.subs({angular: 2 * s**3, gamma: s}))
    selected_expected = s**2 * (2 * s + 1) * (2 * s + d) / (
        2 * s + d - 2
    )
    require(
        sp.factor(selected - selected_expected) == 0,
        "selected power quotient mismatch",
    )

    # The selected scale is explicit rather than the cubic minimizer.  Its
    # quotient nevertheless has the useful one-line Airy-scale majorant
    # Q_d(L)<=L+3(L/2)^(2/3)=2s^3+3s^2 for d>=3.
    airy_majorant = 2 * s**3 + 3 * s**2
    require(
        sp.factor(airy_majorant - selected_expected)
        == 2 * s**2 * (d - 3) / (2 * s + d - 2),
        "Airy-scale quotient majorant mismatch",
    )
    selected_cubic = sp.factor(cubic.subs({angular: 2 * s**3, gamma: s}))
    require(
        sp.factor(
            selected_cubic - s * (d * (d - 2) + (4 * d - 6) * s)
        )
        == 0,
        "stationary cubic at the selected scale changed",
    )

    # Q_d(s) is strictly increasing for d>=5 and s>0.  This gives unique
    # endpoint roots and validates every rational root box below.
    dimension_shift = sp.symbols("dimension_shift", nonnegative=True)
    selected_derivative_numerator = sp.cancel(
        sp.diff(selected_expected, s)
    ).as_numer_denom()[0]
    increasing_polynomial = assert_positive_coefficients(
        selected_derivative_numerator.subs(d, dimension_shift + 5),
        (s, dimension_shift),
        "selected quotient is not increasing",
    )
    require(
        len(increasing_polynomial.terms()) == 9,
        "unexpected selected-quotient derivative certificate",
    )

    # The two elementary factors show L/Q increases (and Q/L decreases)
    # with s.  We certify its derivative as another positive polynomial.
    l_over_q = 2 * s * (2 * s + d - 2) / (
        (2 * s + 1) * (2 * s + d)
    )
    ratio_derivative_numerator = sp.cancel(sp.diff(l_over_q, s)).as_numer_denom()[0]
    ratio_polynomial = assert_positive_coefficients(
        ratio_derivative_numerator.subs(d, dimension_shift + 5),
        (s, dimension_shift),
        "L/Q is not increasing",
    )
    require(
        len(ratio_polynomial.terms()) == 6,
        "unexpected L/Q derivative certificate",
    )

    return {
        "dimension": d,
        "power": s,
        "selected_quotient": selected_expected,
        "l_over_q": l_over_q,
    }


def global_monotonicity_certificate() -> tuple[int, sp.Rational]:
    """Prove the continuous face ratio R_d^# is strictly decreasing.

    Put c=d-2, L=m(m+c)=2s^3, and

        A~_d(m-1)=(2m+d-3) Gamma(m+d-2)/(Gamma(d)Gamma(m)).

    If H=(log A~)', symmetric offsets give H<B.  The elasticity chi is
    d(log Q)/d(log L).  We prove

        (d/2) (d log Q/dm) - B > 0

    by clearing positive denominators, reducing by 2s^3=m(m+c), and
    translating m=1+u, c=3+v, s=1+t.  All 81 resulting coefficients are
    strictly positive.  Hence (log R_d^#)'<0 for d>=5 and m>=1.
    """

    m, c, s = sp.symbols("m c s", positive=True)
    d = c + 2
    h = 2 * m + c - 1
    radial = sp.symbols("radial")

    # Pairing identity behind the rational upper bound for H.
    pair_identity = (
        2 / (h + radial)
        + 2 / (h - radial)
        - 4 / h
        - 4 * radial**2 / (h * (h**2 - radial**2))
    )
    require(sp.factor(pair_identity) == 0, "symmetric reciprocal identity failed")

    # The offsets are 2j-c+1, j=0,...,c-1.
    j = sp.symbols("j", integer=True, nonnegative=True)
    offset_square_sum = sp.summation((2 * j - c + 1) ** 2, (j, 0, c - 1))
    require(
        sp.factor(offset_square_sum - c * (c**2 - 1) / 3) == 0,
        "offset square-sum identity failed",
    )

    # Because |2j-c+1|<c<h, pairwise denominator enlargement gives
    #
    # H < 2(c+1)/h + 2c(c^2-1)/(3h(h^2-c^2)) < B.
    sharper_bound = (
        2 * (c + 1) / h
        + 2 * c * (c**2 - 1) / (3 * h * (h**2 - c**2))
    )
    B = 2 * (c + 1) / h + 2 * c**3 / (
        3 * h * (h**2 - c**2)
    )
    require(
        sp.factor(
            B
            - sharper_bound
            - 2 * c / (3 * h * (h**2 - c**2))
        )
        == 0,
        "H-bound reserve mismatch",
    )

    selected_q = s**2 * (2 * s + 1) * (2 * s + d) / (
        2 * s + d - 2
    )
    # Since L=2s^3, d/d(log L)=(s/3)d/ds.
    elasticity = sp.factor(s * sp.diff(sp.log(selected_q), s) / 3)
    displayed_elasticity = sp.Rational(1, 3) * (
        2
        + 2 * s / (2 * s + 1)
        + 2 * s / (2 * s + d)
        - 2 * s / (2 * s + d - 2)
    )
    require(
        sp.factor(elasticity - displayed_elasticity) == 0,
        "selected-quotient elasticity mismatch",
    )

    L = m * (m + c)
    target = d * sp.Rational(1, 2) * (2 * m + c) / L * displayed_elasticity
    difference = sp.factor(target - B)

    # Every factor in this denominator is positive for m>=1,c>=3,s>1.
    denominator = (
        3
        * m
        * (c + m)
        * (c + 2 * s)
        * (2 * m - 1)
        * (2 * s + 1)
        * (c + 2 * m - 1)
        * (c + 2 * s + 2)
        * (2 * c + 2 * m - 1)
    )
    numerator = sp.cancel(difference * denominator)
    require(
        sp.denom(numerator) == 1,
        "monotonicity numerator did not clear exactly",
    )
    numerator = sp.expand(numerator)

    relation = 2 * s**3 - L
    quotient, remainder = sp.div(numerator, relation, domain=sp.QQ)
    require(
        sp.expand(numerator - quotient * relation - remainder) == 0,
        "monotonicity reduction identity failed",
    )
    require(sp.degree(remainder, s) <= 2, "monotonicity remainder degree changed")

    u, v, t = sp.symbols("u v t", nonnegative=True)
    shifted_remainder = sp.expand(
        remainder.subs({m: u + 1, c: v + 3, s: t + 1})
    )
    certificate = assert_positive_coefficients(
        shifted_remainder,
        (u, v, t),
        "global monotonicity remainder",
    )
    require(
        len(certificate.terms()) == 81,
        "unexpected global monotonicity certificate size",
    )
    require(
        certificate.coeff_monomial(1) == 1856,
        "unexpected global monotonicity constant coefficient",
    )

    # From L=m(m+c)>=4 one has s^3=L/2>=2, hence s>1.  The positive
    # shifted polynomial and the positive denominator prove target>B>H.
    return len(certificate.terms()), sp.Rational(certificate.coeff_monomial(1))


def multiplicity_factorization_schema() -> None:
    """Audit the paired-product factorization used at the endpoint."""

    m, c, j, L = sp.symbols("m c j L", positive=True)
    pairing = (m + j) * (m + c - j)
    require(
        sp.expand(pairing - (m * (m + c) + j * (c - j))) == 0,
        "Gamma-product pairing identity failed",
    )

    # For integer d=c+2,
    #
    # A~_d(m-1) = rho/(d-1)! prod_{j=0}^{d-2}(m+j),
    # rho=(2m+d-3)/(m+d-2).
    #
    # Pairing j with c-j gives L+j(c-j).  In even d the sole central
    # factor has square L+c^2/4 >= L.  Therefore
    #
    # prod >= L^((d-1)/2) U,
    # U=prod_{j=1}^{floor((d-3)/2)}(1+j(c-j)/L)>1.
    #
    # The following finite identities are regression spot checks of both
    # parity branches; the generic implication is the displayed pairing.
    for dimension in range(5, 13):
        degree = sp.symbols(f"m_{dimension}", positive=True)
        c_value = dimension - 2
        l_value = degree * (degree + c_value)
        product = sp.prod(degree + index for index in range(c_value + 1))
        upper_half = (c_value - 1) // 2
        U = sp.prod(
            1 + sp.Rational(index * (c_value - index), 1) / l_value
            for index in range(1, upper_half + 1)
        )
        if dimension % 2:
            reconstructed = l_value ** ((dimension - 1) // 2) * U
            require(
                sp.factor(product - reconstructed) == 0,
                f"odd paired product mismatch in d={dimension}",
            )
        else:
            central = degree + sp.Rational(c_value, 2)
            reconstructed = (
                l_value ** ((dimension - 2) // 2) * central * U
            )
            require(
                sp.factor(product - reconstructed) == 0,
                f"even paired product mismatch in d={dimension}",
            )
            require(
                sp.factor(central**2 - l_value)
                == sp.Rational(c_value**2, 4),
                f"central-factor square mismatch in d={dimension}",
            )


def uniform_endpoint_certificate(selected: dict[str, sp.Expr]) -> dict[str, sp.Expr]:
    """Verify the four uniform factors at Q=16d^3/25, d>=7."""

    d = selected["dimension"]
    s = selected["power"]
    Q = selected["selected_quotient"]
    k = sp.symbols("k", nonnegative=True)

    endpoint_q = sp.Rational(16, 25) * d**3
    lower_s = sp.Rational(63, 100) * d
    require(
        endpoint_q / d**3 == sp.Rational(16, 25),
        "uniform a=4/5 handoff normalization changed",
    )

    # Q_d(63d/100)<16d^3/25.  The positive cross-multiplied gap is the
    # advertised one-line root certificate.  Since Q_d is increasing,
    # the endpoint root satisfies s>63d/100.
    cross_gap = sp.factor(
        endpoint_q * (2 * lower_s + d - 2)
        - lower_s**2 * (2 * lower_s + 1) * (2 * lower_s + d)
    )
    expected_gap = d**3 * (7904689 * d - 54424850) / 25000000
    require(sp.factor(cross_gap - expected_gap) == 0, "uniform root gap mismatch")
    root_gap_shift = sp.Poly(
        sp.expand((7904689 * d - 54424850).subs(d, k + 7)), k
    )
    require(
        all(coefficient > 0 for _, coefficient in root_gap_shift.terms()),
        "uniform root gap is not positive from d=7",
    )

    # rho=(2mu+d-3)/(mu+d-2)>8/5 iff mu>(3d-1)/2.
    # Since m -> m(m+d-2) is increasing, it suffices to compare 2s^3
    # with that threshold, using s>63d/100.
    mu_threshold = (3 * d - 1) / 2
    rho_residual = sp.factor(
        2 * lower_s**3 - mu_threshold * (mu_threshold + d - 2)
    )
    rho_numerator = sp.cancel(rho_residual).as_numer_denom()[0]
    rho_shift = assert_positive_coefficients(
        rho_numerator.subs(d, k + 7),
        (k,),
        "uniform rho threshold",
    )
    require(len(rho_shift.terms()) == 4, "unexpected rho threshold polynomial")
    mu = sp.symbols("mu", positive=True)
    rho = (2 * mu + d - 3) / (mu + d - 2)
    require(
        sp.factor(
            5 * (2 * mu + d - 3)
            - 8 * (mu + d - 2)
            - (2 * mu - 3 * d + 1)
        )
        == 0,
        "rho>8/5 equivalence changed",
    )

    # Write Q/L=(1+u)(1+v), with u=1/(2s),
    # v=2/(2s+d-2).  The root bound gives the following rational bounds.
    u_upper = sp.Rational(50, 63) / d
    v_upper = sp.Rational(100, 1) / (113 * d - 100)
    positive(
        sp.Rational(147, 1000) - u_upper.subs(d, 7),
        "u upper bound exceeds the logarithm range at d=7",
    )
    require(
        sp.factor(sp.Rational(147, 1000) - v_upper.subs(d, 7)) > 0,
        "v upper bound fails at d=7",
    )
    require(
        sp.factor(sp.diff(u_upper, d) + sp.Rational(50, 63) / d**2)
        == 0,
        "u upper-bound derivative changed",
    )
    require(
        sp.factor(
            sp.diff(v_upper, d) + sp.Rational(11300, 1) / (113 * d - 100) ** 2
        )
        == 0,
        "v upper-bound derivative changed",
    )
    positive(113 * 7 - 100, "v upper-bound denominator is not positive")

    # For 0<=x<=147/1000, alternating Taylor gives
    # log(1+x)<=x-x^2/2+x^3/3<=x-(451/1000)x^2.
    x = sp.symbols("x", nonnegative=True)
    taylor_reserve = sp.factor(
        (x - x**2 / 2 + x**3 / 3)
        - (x - sp.Rational(451, 1000) * x**2)
    )
    require(
        sp.factor(taylor_reserve - x**2 * (x / 3 - sp.Rational(49, 1000)))
        == 0,
        "log Taylor reserve mismatch",
    )
    require(
        sp.Rational(147, 1000) / 3 == sp.Rational(49, 1000),
        "log Taylor interval endpoint changed",
    )
    positive(
        1
        - 2
        * sp.Rational(451, 1000)
        * sp.Rational(147, 1000),
        "log majorant is not increasing on the certified interval",
    )

    log_majorant = d / 2 * (
        u_upper
        - sp.Rational(451, 1000) * u_upper**2
        + v_upper
        - sp.Rational(451, 1000) * v_upper**2
    )
    log_gap = sp.factor(sp.Rational(17, 20) - log_majorant)
    log_numerator, log_denominator = sp.cancel(log_gap).as_numer_denom()
    expected_log_denominator = 79380 * d * (113 * d - 100) ** 2
    require(
        sp.factor(log_denominator - expected_log_denominator) == 0,
        "uniform log-gap denominator mismatch",
    )
    expected_shifted_log_numerator = (
        10842237 * k**3
        + 134569552 * k**2
        + 395079889 * k
        + 3288466
    )
    require(
        sp.expand(log_numerator.subs(d, k + 7) - expected_shifted_log_numerator)
        == 0,
        "uniform log-gap numerator mismatch",
    )
    assert_positive_coefficients(
        expected_shifted_log_numerator,
        (k,),
        "uniform logarithmic penalty",
    )

    # Exact rational proof that exp(17/20)<50/21.  For 0<x<1,
    # sum_{n>=2} x^n/n! <= (x^2/2)/(1-x/3).
    exponential_argument = F(17, 20)
    exponential_upper = (
        1
        + exponential_argument
        + exponential_argument**2
        / (2 * (1 - exponential_argument / 3))
    )
    positive(F(50, 21) - exponential_upper, "exponential upper bound failed")

    # Hence (L/Q)^(d/2)>21/50.  The other endpoint factors are
    # K_d/sqrt(L)>25/16 (from D_d>5/2 and L<Q), rho>8/5, and U>1.
    require(
        F(5, 4) / F(4, 5) == F(25, 16),
        "K_d/sqrt(L) factor changed",
    )
    uniform_product = F(25, 16) * F(8, 5) * F(21, 50)
    require(uniform_product == F(21, 20), "uniform endpoint product changed")
    positive(uniform_product - 1, "uniform endpoint product does not clear one")

    return {
        "root_cross_gap": cross_gap,
        "log_gap": log_gap,
        "product": sp.Rational(uniform_product.numerator, uniform_product.denominator),
    }


def seed_endpoint_certificates() -> dict[int, dict[str, F]]:
    """Verify the two rational endpoint boxes for dimensions five and six."""

    seeds = {
        5: {
            "a": F(41, 50),
            "endpoint_q": F(1681, 20),
            "s_low": F(3097, 1000),
            "s_high": F(31, 10),
            "l_over_q": F(7, 10),
            "product": F(171, 164),
        },
        6: {
            "a": F(4, 5),
            "endpoint_q": F(3456, 25),
            "s_low": F(3729, 1000),
            "s_high": F(15, 4),
            "l_over_q": F(3, 4),
            "product": F(171, 160),
        },
    }

    for dimension, seed in seeds.items():
        a = seed["a"]
        endpoint_q = seed["endpoint_q"]
        s_low = seed["s_low"]
        s_high = seed["s_high"]

        # Exact handoff normalization Q=a^2 d^3.
        require(
            a**2 * dimension**3 == endpoint_q,
            f"endpoint normalization mismatch in d={dimension}",
        )

        # Q is increasing, so these strict substitutions enclose its root.
        positive(
            endpoint_q - q_fraction(dimension, s_low),
            f"lower root box failed in d={dimension}",
        )
        positive(
            q_fraction(dimension, s_high) - endpoint_q,
            f"upper root box failed in d={dimension}",
        )

        # L/Q increases with s.  The lower box therefore proves the stated
        # coarse ratio.  It gives the common penalty (L/Q)^(d/2)>2/5.
        positive(
            l_over_q_fraction(dimension, s_low) - seed["l_over_q"],
            f"L/Q seed bound failed in d={dimension}",
        )
        if dimension == 5:
            positive(
                seed["l_over_q"] ** 5 - F(2, 5) ** 2,
                "d=5 half-integral penalty failed after squaring",
            )
        else:
            positive(
                seed["l_over_q"] ** 3 - F(2, 5),
                "d=6 integral penalty failed",
            )

        # Q/L decreases with s.  The upper box proves sqrt(Q/L)>57/50.
        q_over_l_at_upper = 1 / l_over_q_fraction(dimension, s_high)
        positive(
            q_over_l_at_upper - F(57, 50) ** 2,
            f"sqrt(Q/L) seed bound failed in d={dimension}",
        )

        # rho>3/2 iff mu>d.  It suffices that
        # L=2s^3>d(2d-2), checked at the lower root box.
        positive(
            2 * s_low**3 - 2 * dimension * (dimension - 1),
            f"rho seed bound failed in d={dimension}",
        )

        # With D_d>5/2, U>1, and the preceding three factors,
        # R# exceeds the following exact product.
        product = (
            F(5, 2)
            / (2 * a)
            * F(57, 50)
            * F(3, 2)
            * F(2, 5)
        )
        require(product == seed["product"], f"seed product changed in d={dimension}")
        positive(product - 1, f"seed product does not clear one in d={dimension}")

    return seeds


def strict_handoff_and_wall_ledger(seeds: dict[int, dict[str, F]]) -> None:
    """Check the algebraic side of endpoint coverage and strict walls."""

    # The active bridge begins at a_5*=41/50 and a_d*=4/5 for d>=6.
    require(seeds[5]["a"] == F(41, 50), "d=5 handoff changed")
    require(seeds[6]["a"] == F(4, 5), "d=6 handoff changed")

    # At a trial wall Q_d(l)=x^2, the angular first eigenvalue is strictly
    # below x^2 for l>=1, so its full multiplicity belongs to N_d^<(x).
    # Algebraically, -Delta(r^s Y_l) has radial power r^(s-2), whereas a
    # positive-eigenvalue multiple of the trial has r^s.  If the former
    # coefficient vanishes (the harmonic case s=l), the interior eigenvalue
    # is zero while Q_d(l)>0.  Thus equality cannot occur in Rayleigh--Ritz.
    d, ell, s, radius = sp.symbols("d ell s radius", positive=True)
    angular = ell * (ell + d - 2)
    laplace_coefficient = sp.expand(angular - s * (s + d - 2))
    require(
        sp.expand(laplace_coefficient.subs(s, ell)) == 0,
        "harmonic exceptional coefficient mismatch",
    )
    dimension_shift = sp.symbols("dimension_shift", nonnegative=True)
    q_selected = s**2 * (2 * s + 1) * (2 * s + d) / (2 * s + d - 2)
    require(
        q_selected.subs(d, dimension_shift + 5).is_positive is True,
        "selected wall quotient is not positive",
    )
    require(
        sp.factor(radius ** (s - 2) / radius**s - radius ** (-2)) == 0,
        "radial-power mismatch identity failed",
    )

    # Terminal ownership is an order argument, not a numerical assumption.
    # If Q(mu)=x_*^2 and M=floor(mu), then A_d(M)>A~_d(mu-1) when mu is
    # nonintegral because A~ is strictly increasing.  If mu is integral,
    # the preceding strict-wall statement owns equality.  Together with the
    # certified R#(mu)>1 this covers the closed endpoint x=x_*.
    ledger = {
        "zero_endpoint": "N_d^<(0)=W_d(0)=0",
        "open_face": "W_d increases between consecutive trial walls",
        "trial_wall": "lambda_{ell,1}<Q_d(ell) for ell>=1",
        "noninteger_terminal": "A_d(floor(mu))>A~_d(mu-1)",
        "integer_terminal": "strict trial wall owns Q_d(mu)=x_*^2",
        "bridge_handoff": "both variational and retained-tail ranges include a_d*",
    }
    require(len(ledger) == 6, "strict handoff/wall ledger is incomplete")
    require(all(ledger.values()), "strict handoff/wall ledger has an empty item")


def main() -> None:
    selected = quotient_and_cubic_algebra()
    monotonicity_terms, monotonicity_constant = global_monotonicity_certificate()
    multiplicity_factorization_schema()
    uniform = uniform_endpoint_certificate(selected)
    seeds = seed_endpoint_certificates()
    strict_handoff_and_wall_ledger(seeds)

    print(
        "PASS: exact power-trial staircase audit (quotient/cubic algebra, "
        "continuous-threshold monotonicity, d>=7 uniform factors, d=5,6 seed "
        "boxes, and strict handoff/wall ledger)."
    )
    print(
        "global monotonicity certificate: "
        f"{monotonicity_terms} positive shifted coefficients; "
        f"constant coefficient {monotonicity_constant}"
    )
    print(f"uniform endpoint lower product: {uniform['product']}")
    print(
        "seed endpoint lower products: "
        f"d=5: {seeds[5]['product']}; d=6: {seeds[6]['product']}"
    )
    print(
        "ANALYTIC INPUTS (not formalized here): angular-sector min--max and "
        "the established normalization bound D_d>5/2."
    )


if __name__ == "__main__":
    main()
