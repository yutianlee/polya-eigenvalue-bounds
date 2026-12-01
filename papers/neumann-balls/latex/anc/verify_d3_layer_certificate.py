"""Fail-closed exact audit of the analytic d=3 finite-layer bridge.

The certificate replaces the former 19-row phase table on 5 <= x <= 14.
Writing

    a = x/(3*sqrt(3)),        t = a**(-1/3),

the normalized phase lower bound used in the proof is

    P_{3,M}(t)
      = D_3 t^3 sum_{n=1}^M
          (1 - alpha_n t^2/3 - e_3 t^3)^2,

where D_3 = pi*sqrt(3)/2 and e_3 = 1/(6*sqrt(3)).
For three consecutive a-bands, the proof bounds P_{3,M}-1 from below by
a rational polynomial Q_M.  Convexity of H_M=Q_M'/t^2 and a short endpoint
ledger prove Q_M>0.  This script independently audits those displayed
rational comparisons.  Every acceptance decision uses Fraction arithmetic
only.  The older Bernstein routines remain below as a noncritical
cross-check, but are not used by ``verify()``.
"""

from fractions import Fraction as F
from math import comb


if not __debug__:
    raise SystemExit("Refusing optimized Python: exact assertions must remain enabled.")


Interval = tuple[F, F]
Polynomial = list[Interval]


def iadd(x: Interval, y: Interval) -> Interval:
    return (x[0] + y[0], x[1] + y[1])


def ineg(x: Interval) -> Interval:
    return (-x[1], -x[0])


def imul(x: Interval, y: Interval) -> Interval:
    products = (
        x[0] * y[0],
        x[0] * y[1],
        x[1] * y[0],
        x[1] * y[1],
    )
    return (min(products), max(products))


def iscale(x: Interval, q: F) -> Interval:
    return imul(x, (q, q))


def trim(p: Polynomial) -> Polynomial:
    while len(p) > 1 and p[-1] == (F(0), F(0)):
        p.pop()
    return p


def padd(p: Polynomial, q: Polynomial) -> Polynomial:
    size = max(len(p), len(q))
    result = [(F(0), F(0)) for _ in range(size)]
    for index in range(size):
        left = p[index] if index < len(p) else (F(0), F(0))
        right = q[index] if index < len(q) else (F(0), F(0))
        result[index] = iadd(left, right)
    return trim(result)


def pmul(p: Polynomial, q: Polynomial) -> Polynomial:
    result = [(F(0), F(0)) for _ in range(len(p) + len(q) - 1)]
    for i, left in enumerate(p):
        for j, right in enumerate(q):
            result[i + j] = iadd(result[i + j], imul(left, right))
    return trim(result)


def pshift(p: Polynomial, places: int) -> Polynomial:
    return [(F(0), F(0))] * places + p


def bernstein_on_interval(
    polynomial: Polynomial,
    left: F,
    right: F,
    degree: int,
) -> list[Interval]:
    """Convert interval power coefficients to Bernstein coefficients."""

    assert left < right
    assert degree >= len(polynomial) - 1
    polynomial = polynomial + [
        (F(0), F(0)) for _ in range(degree + 1 - len(polynomial))
    ]
    width = right - left

    # First substitute t = left + width*s.
    power = [(F(0), F(0)) for _ in range(degree + 1)]
    for j in range(degree + 1):
        for k in range(j, degree + 1):
            factor = F(comb(k, j)) * left ** (k - j) * width**j
            power[j] = iadd(power[j], iscale(polynomial[k], factor))

    # Then use s^j = sum_{i=j}^degree C(i,j)/C(degree,j) B_i(s).
    coefficients = []
    for i in range(degree + 1):
        value = (F(0), F(0))
        for j in range(i + 1):
            value = iadd(
                value,
                iscale(power[j], F(comb(i, j), comb(degree, j))),
            )
        assert value[0] <= value[1]
        coefficients.append(value)
    return coefficients


def alternating_arctan_sum(x: F, last_index: int) -> F:
    return sum(
        (-1 if index % 2 else 1) * x ** (2 * index + 1) / (2 * index + 1)
        for index in range(last_index + 1)
    )


# Coarse constant boxes printed in the proof.  They contain the true
# constants strictly; this is checked below rather than assumed.
PI_LOWER = F(333, 106)
PI_UPPER = F(3141593, 10**6)
SQRT3 = (F(433, 250), F(1733, 1000))
E = (F(500, 5199), F(125, 1299))
D = (
    PI_LOWER * SQRT3[0] / 2,
    PI_UPPER * SQRT3[1] / 2,
)
ALPHA = [
    None,
    (F(8853, 10**4), F(8854, 10**4)),
    (F(25887, 10**4), F(25888, 10**4)),
    (F(38305, 10**4), F(38307, 10**4)),
    (F(48947, 10**4), F(48949, 10**4)),
]


# (M, left a-endpoint label, right a-endpoint label, rational t-box).
# The two radical a-endpoints are handled separately in verify_t_boxes().
A0 = "5/(3*sqrt(3))"
A1 = "14/(3*sqrt(3))"
BANDS = (
    (2, A0, F(17, 10), (F(8378, 10**4), F(10130, 10**4))),
    (3, F(17, 10), F(23, 10), (F(7575, 10**4), F(8379, 10**4))),
    (4, F(23, 10), A1, (F(7186, 10**4), F(7576, 10**4))),
)


# The manuscript displays integers N_i satisfying
#       10^5 * lower(B_i) >= N_i > 0.
EXPECTED_COARSE_LOWERS = {
    2: (4773, 5401, 5591, 5363, 4765, 3872, 2798, 1699, 790, 344),
    3: (4707, 4943, 5095, 5173, 5189, 5156, 5091, 5014, 4948, 4920),
    4: (4290, 4340, 4380, 4412, 4439, 4464, 4490, 4520, 4559, 4611),
}


LAYER_POSITIVITY_MARGINS = {
    2: F(1, 100),
    3: F(1, 25),
    4: F(1, 50),
}


def alpha_cube(pi_bound: F, layer: int) -> F:
    return F(9 * (4 * layer - 3) ** 2, 128) * pi_bound**2


def phase_polynomial(layers: int) -> Polynomial:
    """Return an interval-power polynomial enclosing P_{3,M}(t)-1."""

    sum_of_squares: Polynomial = [(F(0), F(0))]
    for layer in range(1, layers + 1):
        alpha_over_three = (
            ALPHA[layer][0] / 3,
            ALPHA[layer][1] / 3,
        )
        radial_factor = [
            (F(1), F(1)),
            (F(0), F(0)),
            ineg(alpha_over_three),
            ineg(E),
        ]
        sum_of_squares = padd(
            sum_of_squares,
            pmul(radial_factor, radial_factor),
        )

    result = pmul(pshift(sum_of_squares, 3), [D])
    result[0] = iadd(result[0], (F(-1), F(-1)))
    assert len(result) - 1 == 9
    return result


def verify_pi_and_constant_boxes() -> None:
    # The alternating-series remainder has the sign of the first omitted
    # term.  Machin's identity is pi = 16 atan(1/5) - 4 atan(1/239).
    atan5_lower = alternating_arctan_sum(F(1, 5), 3)
    atan5_upper = alternating_arctan_sum(F(1, 5), 4)
    atan239_lower = alternating_arctan_sum(F(1, 239), 3)
    atan239_upper = alternating_arctan_sum(F(1, 239), 4)
    machin_lower = 16 * atan5_lower - 4 * atan239_upper
    machin_upper = 16 * atan5_upper - 4 * atan239_lower
    assert machin_lower > PI_LOWER
    assert machin_upper < PI_UPPER

    assert SQRT3[0] > 0
    assert SQRT3[0] ** 2 < 3 < SQRT3[1] ** 2
    assert E[0] == 1 / (6 * SQRT3[1])
    assert E[1] == 1 / (6 * SQRT3[0])

    # Monotonicity of multiplication and reciprocal on positive numbers
    # gives the e_3 and D_3 boxes from the already checked pi/sqrt boxes.
    assert 0 < E[0] < E[1]
    assert 0 < D[0] < D[1]

    for layer in range(1, 5):
        assert ALPHA[layer][0] ** 3 < alpha_cube(PI_LOWER, layer)
        assert ALPHA[layer][1] ** 3 > alpha_cube(PI_UPPER, layer)

    print("PASS: exact Machin, sqrt(3), e_3, D_3, and alpha_n enclosures.")


def verify_t_boxes() -> None:
    # The three a-bands are consecutive and cover exactly
    # [5/(3 sqrt(3)), 14/(3 sqrt(3))], hence x in [5,14].
    assert BANDS[0][1] == A0
    assert BANDS[0][2] == BANDS[1][1]
    assert BANDS[1][2] == BANDS[2][1]
    assert BANDS[2][2] == A1

    t2_left, t2_right = BANDS[0][3]
    t3_left, t3_right = BANDS[1][3]
    t4_left, t4_right = BANDS[2][3]

    # Rational endpoints: t=a^{-1/3}.  Each comparison is cubed.
    assert t2_left**3 < F(10, 17)
    assert t3_right**3 > F(10, 17)
    assert t3_left**3 < F(10, 23)
    assert t4_right**3 > F(10, 23)

    # Radical endpoints.  Since all terms are positive, squaring the
    # desired cubed comparisons is equivalent and removes sqrt(3).
    assert t2_right**6 > F(27, 25)
    assert t4_left**6 < F(27, 196)

    for layers, _left_a, _right_a, (left_t, right_t) in BANDS:
        assert 0 < left_t < right_t
        for layer in range(1, layers + 1):
            assert ALPHA[layer][1] <= ALPHA[layers][1]
        worst_radial_factor = (
            1
            - ALPHA[layers][1] * right_t**2 / 3
            - E[1] * right_t**3
        )
        assert worst_radial_factor > LAYER_POSITIVITY_MARGINS[layers]

    print("PASS: exact t-box inclusions, contiguous coverage, and layer positivity.")


def verify_bernstein_certificate() -> None:
    for layers, _left_a, _right_a, (left_t, right_t) in BANDS:
        polynomial = phase_polynomial(layers)
        coefficients = bernstein_on_interval(
            polynomial,
            left_t,
            right_t,
            degree=9,
        )
        expected = EXPECTED_COARSE_LOWERS[layers]
        assert len(coefficients) == len(expected) == 10
        for index, (coefficient, displayed_integer) in enumerate(
            zip(coefficients, expected)
        ):
            assert displayed_integer > 0
            assert 10**5 * coefficient[0] >= displayed_integer, (
                f"M={layers}, Bernstein coefficient {index}: "
                "displayed lower integer is not certified"
            )
        print(
            f"PASS: M={layers} degree-9 Bernstein lower vector "
            f"({len(coefficients)} positive coefficients)."
        )


CALCULUS_COEFFICIENTS = {
    # A, B, C, D, E, F in
    # Q=-1+A*t^3-B*t^5-C*t^6+D*t^7+E*t^8+F*t^9.
    2: (
        F(5441, 1000),
        F(1261, 200),
        F(10479, 10**4),
        F(11313, 5000),
        F(6059, 10**4),
        F(503, 10**4),
    ),
    3: (
        F(5101, 625),
        F(132569, 10**4),
        F(7859, 5000),
        F(66979, 10**4),
        F(12741, 10**4),
        F(377, 5000),
    ),
    4: (
        F(108821, 10**4),
        F(110701, 5000),
        F(20957, 10**4),
        F(697, 50),
        F(10639, 5000),
        F(503, 5000),
    ),
}


def evaluate(coefficients: list[F], x: F) -> F:
    return sum(value * x**power for power, value in enumerate(coefficients))


def derivative(coefficients: list[F]) -> list[F]:
    return [
        (power + 1) * coefficients[power + 1]
        for power in range(len(coefficients) - 1)
    ]


def q_polynomial(layers: int) -> list[F]:
    a, b, c, d, e, f = CALCULUS_COEFFICIENTS[layers]
    return [-F(1), F(0), F(0), a, F(0), -b, -c, d, e, f]


def h_polynomial(layers: int) -> list[F]:
    a, b, c, d, e, f = CALCULUS_COEFFICIENTS[layers]
    return [3 * a, F(0), -5 * b, -6 * c, 7 * d, 8 * e, 9 * f]


def verify_calculus_certificate() -> None:
    for layers, _left_a, _right_a, (left_t, right_t) in BANDS:
        q = q_polynomial(layers)
        h = h_polynomial(layers)
        h_prime = derivative(h)

        # The displayed Q_M is coefficientwise below the already audited
        # outward interval polynomial for P_{3,M}-1.
        interval_polynomial = phase_polynomial(layers)
        assert len(q) == len(interval_polynomial) == 10
        assert all(
            q_coefficient <= interval_coefficient[0]
            for q_coefficient, interval_coefficient in zip(
                q, interval_polynomial
            )
        )

        a, b, c, d, e, f = CALCULUS_COEFFICIENTS[layers]
        curvature_lower = (
            -10 * b
            - 36 * c * right_t
            + 84 * d * left_t**2
            + 160 * e * left_t**3
            + 270 * f * left_t**4
        )

        if layers == 2:
            assert curvature_lower > 95
            assert evaluate(q, left_t) > F(47, 1000)
            assert evaluate(q, right_t) > F(3, 1000)
            assert evaluate(h, left_t) > F(9, 20)
            assert evaluate(h, right_t) < -F(11, 50)
            assert evaluate(h_prime, left_t) < -15
            assert evaluate(h_prime, right_t) > 11
        elif layers == 3:
            assert curvature_lower > 238
            assert evaluate(q, left_t) > F(47, 1000)
            assert evaluate(q, right_t) > F(49, 1000)
            assert evaluate(h, left_t) > F(9, 20)
            assert evaluate(h, right_t) < -F(1, 25)
            assert evaluate(h_prime, left_t) < -17
            assert evaluate(h_prime, right_t) > 6
        else:
            tangent_point = F(37, 50)
            assert curvature_lower > 459
            assert evaluate(q, left_t) > F(21, 500)
            assert evaluate(q, right_t) > F(23, 500)
            tangent_slope = evaluate(h_prime, tangent_point)
            assert tangent_slope > F(2, 5)
            assert (
                evaluate(h, tangent_point)
                + tangent_slope * (left_t - tangent_point)
                > F(1, 10)
            )

        print(
            f"PASS analytic d=3 M={layers}: coefficient domination, "
            "strict convexity/tangent signs, and positive endpoint reserve."
        )


def verify() -> None:
    verify_pi_and_constant_boxes()
    verify_t_boxes()
    verify_calculus_certificate()
    print("PASS: complete analytic d=3 finite-layer audit on 5 <= x <= 14.")


if __name__ == "__main__":
    verify()
