"""Exact audit of the uniform unweighted bridge for every d >= 7.

The checker works on the compact variables

    t = a**(-1/3),  epsilon = d**(-1/2),  delta = epsilon**2.

It verifies the enlarged tilted-profile bounds, one correlated remainder
bound for each radial sum, and the four independent endpoint families.  A
bivariate Taylor model with rational coefficients is used throughout.  Its
polynomial variables range over [-1,1]; every discarded monomial and every
analytic Taylor remainder is transferred to an outward rational interval.
Floating-point values are printed only as diagnostics.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from math import factorial


if not __debug__:
    raise SystemExit("Refusing optimized Python: exact assertions must remain enabled.")


Interval = tuple[F, F]
Monomial = tuple[int, int]
DEGREE = 6


def iadd(left: Interval, right: Interval) -> Interval:
    return left[0] + right[0], left[1] + right[1]


def ineg(value: Interval) -> Interval:
    return -value[1], -value[0]


def imul(left: Interval, right: Interval) -> Interval:
    values = (
        left[0] * right[0],
        left[0] * right[1],
        left[1] * right[0],
        left[1] * right[1],
    )
    return min(values), max(values)


def iscale(scalar: F, value: Interval) -> Interval:
    return imul((scalar, scalar), value)


def absmax(value: Interval) -> F:
    return max(abs(value[0]), abs(value[1]))


@dataclass(frozen=True)
class TM:
    polynomial: dict[Monomial, F]
    error: Interval = (F(0), F(0))

    @staticmethod
    def constant(value: F | int) -> "TM":
        return TM({(0, 0): F(value)})

    @staticmethod
    def interval(lower: F, upper: F) -> "TM":
        assert lower <= upper
        midpoint = (lower + upper) / 2
        return TM({(0, 0): midpoint}, (lower - midpoint, upper - midpoint))

    @staticmethod
    def variable(axis: int) -> "TM":
        assert axis in (0, 1)
        return TM({(1, 0) if axis == 0 else (0, 1): F(1)})

    def coefficient(self, exponent: Monomial) -> F:
        return self.polynomial.get(exponent, F(0))

    def polynomial_range(self) -> Interval:
        center = self.coefficient((0, 0))
        tail = sum(
            abs(coefficient)
            for exponent, coefficient in self.polynomial.items()
            if exponent != (0, 0)
        )
        return center - tail, center + tail

    def range(self) -> Interval:
        return iadd(self.polynomial_range(), self.error)

    def with_error(self, extra: Interval) -> "TM":
        return TM(self.polynomial, iadd(self.error, extra))

    def __neg__(self) -> "TM":
        return TM(
            {exponent: -coefficient for exponent, coefficient in self.polynomial.items()},
            ineg(self.error),
        )

    def __add__(self, other: "TM | F | int") -> "TM":
        if not isinstance(other, TM):
            other = TM.constant(F(other))
        result = dict(self.polynomial)
        for exponent, coefficient in other.polynomial.items():
            result[exponent] = result.get(exponent, F(0)) + coefficient
            if result[exponent] == 0:
                del result[exponent]
        return TM(result, iadd(self.error, other.error))

    __radd__ = __add__

    def __sub__(self, other: "TM | F | int") -> "TM":
        return self + (-other if isinstance(other, TM) else -F(other))

    def __rsub__(self, other: "F | int") -> "TM":
        return TM.constant(F(other)) - self

    def __mul__(self, other: "TM | F | int") -> "TM":
        if not isinstance(other, TM):
            scalar = F(other)
            return TM(
                {
                    exponent: scalar * coefficient
                    for exponent, coefficient in self.polynomial.items()
                },
                iscale(scalar, self.error),
            )

        result: dict[Monomial, F] = {}
        discarded = F(0)
        for (i, j), left in self.polynomial.items():
            for (k, ell), right in other.polynomial.items():
                coefficient = left * right
                exponent = (i + k, j + ell)
                if exponent[0] <= DEGREE and exponent[1] <= DEGREE:
                    result[exponent] = result.get(exponent, F(0)) + coefficient
                else:
                    discarded += abs(coefficient)

        error = (-discarded, discarded)
        error = iadd(error, imul(self.polynomial_range(), other.error))
        error = iadd(error, imul(other.polynomial_range(), self.error))
        error = iadd(error, imul(self.error, other.error))
        return TM(result, error)

    __rmul__ = __mul__

    def __truediv__(self, scalar: F | int) -> "TM":
        rational = F(scalar)
        assert rational != 0
        return self * (1 / rational)

    def power(self, exponent: int) -> "TM":
        assert exponent >= 0
        result = TM.constant(1)
        base = self
        power = exponent
        while power:
            if power & 1:
                result = result * base
            power >>= 1
            if power:
                base = base * base
        return result


def exp_upper(value: F, degree: int = 40) -> F:
    assert 0 <= value < degree + 2
    terms = [value**index / factorial(index) for index in range(degree + 2)]
    partial = sum(terms[: degree + 1], F(0))
    first_omitted = terms[degree + 1]
    ratio = value / (degree + 2)
    return partial + first_omitted / (1 - ratio)


def exp_point_interval(value: F, degree: int = 40) -> Interval:
    partial = sum(value**index / factorial(index) for index in range(degree + 1))
    remainder = (
        exp_upper(abs(value))
        * abs(value) ** (degree + 1)
        / factorial(degree + 1)
    )
    return partial - remainder, partial + remainder


def exponential(value: TM, degree: int = 10) -> TM:
    lower, upper = value.range()
    center = (lower + upper) / 2
    reduced = value - center
    radius = absmax(reduced.range())

    result = TM.constant(1)
    power = TM.constant(1)
    for index in range(1, degree + 1):
        power = power * reduced
        result = result + power / factorial(index)

    center_exp = TM.interval(*exp_point_interval(center))
    remainder = (
        exp_upper(radius)
        * radius ** (degree + 1)
        / factorial(degree + 1)
    )
    upper_center_exp = center_exp.range()[1]
    return (center_exp * result).with_error(
        (-upper_center_exp * remainder, upper_center_exp * remainder)
    )


def phi(value: TM, degree: int = 10) -> TM:
    radius = absmax(value.range())
    result = TM.constant(1)
    power = TM.constant(1)
    for index in range(1, degree + 1):
        power = power * value
        result = result + power / factorial(index + 1)
    remainder = (
        exp_upper(radius)
        * radius ** (degree + 1)
        / factorial(degree + 2)
    )
    return result.with_error((-remainder, remainder))


def eta(c: int, s: TM, delta: TM, degree: int = 10) -> TM:
    """Continuous eta_c with an exact one-sided logarithmic tail."""

    u = delta * s
    u_range = u.range()
    s_range = s.range()
    delta_range = delta.range()
    assert u_range[1] < 1
    assert s_range[0] > 0
    assert c * delta_range[1] < 1

    term = s * s
    series = term / 2
    for index in range(3, degree + 1):
        term = term * u
        series = series + term / index
    result = c * s - (1 - c * delta) * series
    tail = (
        s_range[1] ** 2
        * u_range[1] ** (degree - 1)
        / ((degree + 1) * (1 - u_range[1]))
    )
    return result.with_error((-tail, F(0)))


def beta_log_factor(delta: TM, degree: int = 10) -> TM:
    """Continuous ell(delta)=delta^(-1) log prod_(j=1)^3(1-j delta)."""

    delta_upper = delta.range()[1]
    assert 3 * delta_upper < 1
    series = TM.constant(0)
    tail = F(0)
    for j in (1, 2, 3):
        term = TM.constant(j)
        series = series + term
        for index in range(2, degree + 1):
            term = term * j * delta
            series = series + term / index
        ratio = j * delta_upper
        tail += F(j) * ratio**degree / ((degree + 1) * (1 - ratio))
    return (-series).with_error((-tail, F(0)))


def affine_variable(lower: F, upper: F, axis: int) -> TM:
    coordinate = TM.variable(axis)
    return (lower + upper) / 2 + (upper - lower) * coordinate / 2


PI_LOWER = F(3141592, 10**6)
PI_UPPER = F(355, 113)
EPSILON_MAX = F(189, 500)
GAMMA_FACTOR_LOWER = F(125331, 50000)

ALPHA = {
    1: (F(885341, 10**6), F(885342, 10**6)),
    2: (F(2588753, 10**6), F(2588755, 10**6)),
    3: (F(3830649, 10**6), F(3830650, 10**6)),
    4: (F(4894852, 10**6), F(4894854, 10**6)),
}

T_BANDS = {
    2: (F(9687, 10000), F(10773, 10000)),
    3: (F(4189, 5000), F(1211, 1250)),
    4: (F(921, 1250), F(8379, 10000)),
}

A_BANDS = {
    2: (F(4, 5), F(11, 10)),
    3: (F(11, 10), F(17, 10)),
    4: (F(17, 10), F(5, 2)),
}

ENDPOINT_T = {
    F(4, 5): (F(2693, 2500), F(10773, 10000)),
    F(11, 10): (F(9687, 10000), F(1211, 1250)),
    F(17, 10): (F(4189, 5000), F(8379, 10000)),
    F(5, 2): (F(921, 1250), F(7369, 10000)),
}


def set_degree(degree: int) -> None:
    global DEGREE
    DEGREE = degree


def verify_rational_enclosures() -> None:
    # The sharper Machin bounds proved in the constants appendix are
    # 3141592/10^6 < pi < 3141593/10^6.
    assert PI_LOWER < PI_UPPER < F(3141593, 10**6)
    assert EPSILON_MAX**2 > F(1, 7)
    assert GAMMA_FACTOR_LOWER**2 < 2 * PI_LOWER

    for layer, (lower, upper) in ALPHA.items():
        scale = F(9 * (4 * layer - 3) ** 2, 128)
        assert lower**3 < scale * PI_LOWER**2
        assert scale * PI_UPPER**2 < upper**3

    for layers, (t_lower, t_upper) in T_BANDS.items():
        a_left, a_right = A_BANDS[layers]
        assert t_lower**3 < 1 / a_right
        assert t_upper**3 > 1 / a_left

    for endpoint, (t_lower, t_upper) in ENDPOINT_T.items():
        assert t_lower**3 < 1 / endpoint < t_upper**3

    # The retained terms are positive on their assigned intervals.
    for layers, (_, t_upper) in T_BANDS.items():
        assert ALPHA[layers][1] * t_upper**2 < F(18, 5)
    assert EPSILON_MAX / (2 * F(4, 5)) < F(1, 4)
    assert F(25, 96) ** 2 > F(25, 384)
    assert F(25, 96) < F(9, 20)


def profile_models(
    layers: int,
    t_lower: F,
    t_upper: F,
    epsilon_lower: F = F(0),
    epsilon_upper: F = EPSILON_MAX,
    degree: int = 6,
) -> tuple[TM, TM, TM, TM]:
    set_degree(degree)
    t = affine_variable(t_lower, t_upper, 0)
    epsilon = affine_variable(epsilon_lower, epsilon_upper, 1)
    t2 = t * t
    t3 = t2 * t
    x = t3 * epsilon / 2
    q = t.power(6) / 24

    c0 = TM.constant(0)
    c1 = TM.constant(0)
    c2 = TM.constant(0)
    theta_c0 = TM.constant(0)
    for layer in range(1, layers + 1):
        z = TM.interval(*ALPHA[layer]) * t2
        w = F(2, 3) * z
        v = F(4, 9) * z
        weight = exponential(-z) * t3
        a10 = (w - 1).power(2) - v
        a30 = (w - 3).power(2) - v
        c0 = c0 + weight * (a10 - q * a30)
        c1 = c1 + weight * ((2 * w - 3) - q * (2 * w - 7))
        c2 = c2 + weight * (1 - q)

        def third_multiplier(m: int) -> TM:
            first = w - m
            return first.power(3) - F(4, 3) * z * first + F(8, 27) * z

        theta_c0 = theta_c0 + weight * (
            third_multiplier(1) - q * third_multiplier(3)
        )

    profile = exponential(-x) * (c0 + c1 * x + c2 * x * x)
    tilt_derivative = (c1 - c0) + (2 * c2 - c1) * x - c2 * x * x
    return profile, theta_c0, tilt_derivative, c0


def verify_profiles() -> None:
    # M=2 is bounded directly on two overlapping t-intervals.
    m2_boxes = (
        (F(9687, 10000), F(10001, 10000)),
        (F(9999, 10000), F(10773, 10000)),
    )
    for t_lower, t_upper in m2_boxes:
        profile = profile_models(2, t_lower, t_upper)[0]
        upper = profile.range()[1]
        assert upper < -F(1, 5)
        print(
            f"profile M=2, t=[{t_lower},{t_upper}]: "
            f"upper ~{float(upper):.9f} < -1/5"
        )

    # For M=3,4 the untilted profile increases with a, while the common
    # tilt decreases it.  It is therefore enough to check the right endpoint.
    data = (
        (3, F(1, 8), -F(13, 100), F(17, 10), -F(21, 200)),
        (4, F(7, 100), -F(37, 100), F(5, 2), -F(17, 250)),
    )
    for layers, theta_target, tilt_target, endpoint, profile_target in data:
        t_lower, t_upper = T_BANDS[layers]
        _, theta_c0, tilt_derivative, _ = profile_models(
            layers, t_lower, t_upper
        )
        theta_lower = theta_c0.range()[0]
        tilt_upper = tilt_derivative.range()[1]
        assert theta_lower > theta_target
        assert tilt_upper < tilt_target

        endpoint_t = ENDPOINT_T[endpoint]
        endpoint_c0 = profile_models(
            layers,
            endpoint_t[0],
            endpoint_t[1],
            F(0),
            F(0),
        )[3]
        endpoint_upper = endpoint_c0.range()[1]
        assert endpoint_upper < profile_target
        print(
            f"profile M={layers}: Theta C0 > {theta_target}, "
            f"tilt derivative < {tilt_target}, "
            f"C0({endpoint}) < {profile_target}"
        )


def remainder_model(
    layers: int,
    t_lower: F,
    t_upper: F,
    epsilon_lower: F,
    epsilon_upper: F,
    degree: int,
) -> TM:
    set_degree(degree)
    t = affine_variable(t_lower, t_upper, 0)
    epsilon = affine_variable(epsilon_lower, epsilon_upper, 1)
    delta = epsilon * epsilon
    t2 = t * t
    t3 = t2 * t
    ell = beta_log_factor(delta)
    total = TM.constant(0)

    for layer in range(1, layers + 1):
        alpha = TM.interval(*ALPHA[layer])
        z = alpha * t2
        x = t3 * epsilon / 2
        s = z + x
        w = F(2, 3) * z + x
        v = F(4, 9) * z + x
        radius = 1 - delta * s
        radius_inverse = reciprocal(radius)
        radius_inverse_squared = radius_inverse * radius_inverse
        q_values: list[TM] = []

        for m, c, include_beta in ((1, 1, False), (3, 3, True)):
            a0 = (w - m) * (w - m) - v
            correction = (
                -(2 * m * w + v) * (s - c) * radius_inverse
                + w
                * w
                * (
                    2 * s
                    - (2 * c + 1)
                    + delta * (c * (c + 1) - s * s)
                )
                * radius_inverse_squared
            )
            lam = eta(c, s, delta) + (ell if include_beta else 0)
            y = delta * lam
            q_values.append(
                lam * phi(y) * a0 + exponential(y) * correction
            )

        layer_value = exponential(-s) * (
            t3 * q_values[0] - t3.power(3) * q_values[1] / 24
        )
        total = total + layer_value

    return total


def reciprocal(value: TM, degree: int = 10) -> TM:
    lower, upper = value.range()
    assert 0 < lower <= upper
    center = (lower + upper) / 2
    reduced = value / center - 1
    radius = absmax(reduced.range())
    assert radius < 1

    result = TM.constant(1)
    power = TM.constant(1)
    for index in range(1, degree + 1):
        power = power * reduced
        result = result + (-1) ** index * power
    remainder = radius ** (degree + 1) / (1 - radius)
    return (result / center).with_error(
        (-remainder / center, remainder / center)
    )


def verify_remainders() -> None:
    # A box is (M, t-left, t-right, eps-left, eps-right, degree, target).
    boxes = (
        (2, F(9687, 10000), F(10773, 10000), F(0), EPSILON_MAX, 6, F(1)),
        (3, F(4189, 5000), F(9035, 10000), F(0), EPSILON_MAX, 6, F(1, 2)),
        (3, F(9034, 10000), F(1211, 1250), F(0), F(1, 5), 6, F(1, 2)),
        (
            3,
            F(9034, 10000),
            F(1211, 1250),
            F(1, 5),
            EPSILON_MAX,
            6,
            F(1, 2),
        ),
        (4, F(921, 1250), F(4037, 5000), F(0), EPSILON_MAX, 6, F(1, 3)),
        (4, F(8073, 10000), F(8379, 10000), F(0), EPSILON_MAX, 8, F(1, 3)),
    )
    for layers, t_lower, t_upper, e_lower, e_upper, degree, target in boxes:
        model = remainder_model(
            layers, t_lower, t_upper, e_lower, e_upper, degree
        )
        upper = model.range()[1]
        assert upper < target
        print(
            f"remainder M={layers}, t=[{t_lower},{t_upper}], "
            f"eps=[{e_lower},{e_upper}], degree={degree}: "
            f"upper ~{float(upper):.9f} < {target}; "
            f"bits={upper.numerator.bit_length()}/{upper.denominator.bit_length()}"
        )


def endpoint_model(
    layers: int,
    a: F,
    epsilon_lower: F,
    epsilon_upper: F,
    degree: int = 8,
) -> TM:
    set_degree(degree)
    epsilon = affine_variable(epsilon_lower, epsilon_upper, 0)
    delta = epsilon * epsilon
    one = TM.constant(1)
    beta = (one - delta) * (one - 2 * delta) * (one - 3 * delta) / 24
    t = TM.interval(*ENDPOINT_T[a])
    t2 = t * t
    total = TM.constant(0)

    for layer in range(1, layers + 1):
        z = TM.interval(*ALPHA[layer]) * t2
        s = z + epsilon / (2 * a)
        common = exponential(-s)
        r_d_minus_1 = common * exponential(delta * eta(1, s, delta))
        r_d_minus_3 = common * exponential(delta * eta(3, s, delta))
        total = total + r_d_minus_1 / a - beta * r_d_minus_3 / a**3

    # sqrt(1+y) >= 1+y/2-y^2/8 for 0<=y<8; here y=delta/2.
    dimension_lower = GAMMA_FACTOR_LOWER * (
        one + delta / 4 - delta * delta / 32
    )
    return dimension_lower * total


def verify_endpoints() -> None:
    boxes = (
        (2, F(4, 5), F(0), F(1, 5), F(21, 20)),
        (2, F(4, 5), F(1, 5), EPSILON_MAX, F(101, 100)),
        (2, F(11, 10), F(0), EPSILON_MAX, F(101, 100)),
        (3, F(17, 10), F(0), EPSILON_MAX, F(103, 100)),
        (4, F(5, 2), F(0), EPSILON_MAX, F(101, 100)),
    )
    for layers, a, e_lower, e_upper, target in boxes:
        lower = endpoint_model(layers, a, e_lower, e_upper).range()[0]
        assert lower > target
        print(
            f"endpoint M={layers}, a={a}, eps=[{e_lower},{e_upper}]: "
            f"lower ~{float(lower):.9f} > {target}; "
            f"bits={lower.numerator.bit_length()}/{lower.denominator.bit_length()}"
        )


def main() -> None:
    verify_rational_enclosures()
    verify_profiles()
    verify_remainders()
    verify_endpoints()
    print("PASS: exact uniform unweighted bridge for every integer d>=7.")


if __name__ == "__main__":
    main()
