(* Independent Wolfram Language replay of the uniform unweighted d >= 7 bridge.
   All proof decisions below use exact rational arithmetic.  Machine-number
   approximations are emitted only as human-readable diagnostics. *)

$HistoryLength = 0;
startedAt = AbsoluteTime[];

fail[message_String] := (
  Print["FAIL: " <> message];
  Exit[1]
);

assert[condition_, message_String] :=
  If[TrueQ[condition], Null, fail[message]];

(* Closed rational intervals. *)
iAdd[left_List, right_List] := left + right;
iNeg[{lower_, upper_}] := {-upper, -lower};
iMul[{leftLower_, leftUpper_}, {rightLower_, rightUpper_}] := Module[
  {products},
  products = {
    leftLower rightLower,
    leftLower rightUpper,
    leftUpper rightLower,
    leftUpper rightUpper
  };
  {Min[products], Max[products]}
];
iScale[scalar_, interval_List] := iMul[{scalar, scalar}, interval];
iAbsMax[{lower_, upper_}] := Max[Abs[lower], Abs[upper]];

(*
  Dense bivariate Taylor models.

  tm[p,e] represents p[xi,zeta] + e for xi,zeta in [-1,1].  The
  coefficient matrix p[[i+1,j+1]] belongs to xi^i zeta^j.  Products are
  formed by exact two-dimensional convolution.  Coefficients beyond the
  rectangular degree cap are collected first and then enclosed by their
  l1 norm; this is a rigorous (and independently implemented) version of
  the discarded-monomial accounting used by the claim-map checker.
*)
$TaylorDegree = 6;

setTaylorDegree[degree_Integer?NonNegative] :=
  ($TaylorDegree = degree);

zeroPolynomial[] := ConstantArray[0, {$TaylorDegree + 1, $TaylorDegree + 1}];

tmConstant[value_] := Module[{polynomial = zeroPolynomial[]},
  polynomial[[1, 1]] = value;
  tm[polynomial, {0, 0}]
];

tmInterval[lower_, upper_] := Module[{midpoint, polynomial},
  assert[lower <= upper, "ordered interval constructor"];
  midpoint = (lower + upper)/2;
  polynomial = zeroPolynomial[];
  polynomial[[1, 1]] = midpoint;
  tm[polynomial, {lower - midpoint, upper - midpoint}]
];

tmVariable[axis_Integer] := Module[{polynomial = zeroPolynomial[]},
  assert[MemberQ[{0, 1}, axis], "Taylor variable axis"];
  If[axis == 0, polynomial[[2, 1]] = 1, polynomial[[1, 2]] = 1];
  tm[polynomial, {0, 0}]
];

tmPolynomialRange[value_tm] := Module[{polynomial, center, tail},
  polynomial = value[[1]];
  center = polynomial[[1, 1]];
  tail = Total[Abs[Flatten[polynomial]]] - Abs[center];
  {center - tail, center + tail}
];

tmRange[value_tm] := iAdd[tmPolynomialRange[value], value[[2]]];

tmWithError[value_tm, extra_List] :=
  tm[value[[1]], iAdd[value[[2]], extra]];

tmAdd[left_tm, right_tm] :=
  tm[left[[1]] + right[[1]], iAdd[left[[2]], right[[2]]]];

tmScale[value_tm, scalar_] :=
  tm[scalar value[[1]], iScale[scalar, value[[2]]]];

tmMultiply[left_tm, right_tm] := Module[
  {full, kept, keptNorm, discarded, error, size},
  size = $TaylorDegree + 1;
  full = ListConvolve[
    left[[1]],
    right[[1]],
    {{1, 1}, {-1, -1}},
    0
  ];
  kept = Take[full, size, size];
  keptNorm = Total[Abs[Flatten[kept]]];
  discarded = Total[Abs[Flatten[full]]] - keptNorm;
  error = {-discarded, discarded};
  error = iAdd[error, iMul[tmPolynomialRange[left], right[[2]]]];
  error = iAdd[error, iMul[tmPolynomialRange[right], left[[2]]]];
  error = iAdd[error, iMul[left[[2]], right[[2]]]];
  tm[kept, error]
];

tmPower[value_tm, exponent_Integer?NonNegative] := Module[
  {result, base, remaining},
  result = tmConstant[1];
  base = value;
  remaining = exponent;
  While[remaining > 0,
    If[OddQ[remaining], result = tmMultiply[result, base]];
    remaining = Quotient[remaining, 2];
    If[remaining > 0, base = tmMultiply[base, base]]
  ];
  result
];

tmPromote[value_tm] := value;
tmPromote[value_?NumberQ] := tmConstant[value];

tmMultiplyBy[current_tm, next_tm] := tmMultiply[current, next];
tmMultiplyBy[current_tm, next_?NumberQ] := tmScale[current, next];

(* Arithmetic notation is confined to exact scalar/Taylor-model expressions. *)
tm /: HoldPattern[Plus[first_tm, rest__]] :=
  Fold[tmAdd, first, tmPromote /@ {rest}];
tm /: HoldPattern[Times[first_tm, rest__]] :=
  Fold[tmMultiplyBy, first, {rest}];
tm /: HoldPattern[Power[value_tm, exponent_Integer?NonNegative]] :=
  tmPower[value, exponent];

tmAffineVariable[lower_, upper_, axis_Integer] :=
  (lower + upper)/2 + (upper - lower) tmVariable[axis]/2;

(* Exact analytic Taylor enclosures. *)
expUpper[value_, degree_Integer : 40] := Module[
  {partial, firstOmitted, ratio},
  assert[0 <= value < degree + 2, "exp upper-series radius"];
  partial = 1 + Sum[value^index/Factorial[index], {index, 1, degree}];
  firstOmitted = value^(degree + 1)/Factorial[degree + 1];
  ratio = value/(degree + 2);
  partial + firstOmitted/(1 - ratio)
];

expPointInterval[value_, degree_Integer : 40] := Module[
  {partial, remainder},
  partial = 1 + Sum[value^index/Factorial[index], {index, 1, degree}];
  remainder =
    expUpper[Abs[value]] Abs[value]^(degree + 1)/Factorial[degree + 1];
  {partial - remainder, partial + remainder}
];

tmExponential[value_tm, degree_Integer : 10] := Module[
  {bounds, center, reduced, radius, series, power, centerBounds,
   centerExponential, remainder, centerUpper},
  bounds = tmRange[value];
  center = Total[bounds]/2;
  reduced = value - center;
  radius = iAbsMax[tmRange[reduced]];
  series = tmConstant[1];
  power = tmConstant[1];
  Do[
    power = power reduced;
    series = series + power/Factorial[index],
    {index, 1, degree}
  ];
  centerBounds = expPointInterval[center];
  centerExponential = tmInterval[centerBounds[[1]], centerBounds[[2]]];
  remainder =
    expUpper[radius] radius^(degree + 1)/Factorial[degree + 1];
  centerUpper = tmRange[centerExponential][[2]];
  tmWithError[
    centerExponential series,
    {-centerUpper remainder, centerUpper remainder}
  ]
];

tmPhi[value_tm, degree_Integer : 10] := Module[
  {radius, series, power, remainder},
  radius = iAbsMax[tmRange[value]];
  series = tmConstant[1];
  power = tmConstant[1];
  Do[
    power = power value;
    series = series + power/Factorial[index + 1],
    {index, 1, degree}
  ];
  remainder =
    expUpper[radius] radius^(degree + 1)/Factorial[degree + 2];
  tmWithError[series, {-remainder, remainder}]
];

tmEta[c_Integer, s_tm, delta_tm, degree_Integer : 10] := Module[
  {u, uBounds, sBounds, deltaBounds, term, series, result, tail},
  u = delta s;
  uBounds = tmRange[u];
  sBounds = tmRange[s];
  deltaBounds = tmRange[delta];
  assert[uBounds[[2]] < 1, "eta logarithmic radius"];
  assert[sBounds[[1]] > 0, "eta positive s"];
  assert[c deltaBounds[[2]] < 1, "eta positive prefactor"];
  term = s^2;
  series = term/2;
  Do[
    term = term u;
    series = series + term/index,
    {index, 3, degree}
  ];
  result = c s - (1 - c delta) series;
  tail =
    sBounds[[2]]^2 uBounds[[2]]^(degree - 1)/
      ((degree + 1) (1 - uBounds[[2]]));
  tmWithError[result, {-tail, 0}]
];

tmBetaLogFactor[delta_tm, degree_Integer : 10] := Module[
  {deltaUpper, series, tail, term, ratio},
  deltaUpper = tmRange[delta][[2]];
  assert[3 deltaUpper < 1, "beta logarithmic radius"];
  series = tmConstant[0];
  tail = 0;
  Do[
    term = tmConstant[j];
    series = series + term;
    Do[
      term = term j delta;
      series = series + term/index,
      {index, 2, degree}
    ];
    ratio = j deltaUpper;
    tail = tail + j ratio^degree/((degree + 1) (1 - ratio)),
    {j, {1, 2, 3}}
  ];
  tmWithError[-series, {-tail, 0}]
];

tmReciprocal[value_tm, degree_Integer : 10] := Module[
  {bounds, center, reduced, radius, series, power, remainder},
  bounds = tmRange[value];
  assert[0 < bounds[[1]] <= bounds[[2]], "positive reciprocal interval"];
  center = Total[bounds]/2;
  reduced = value/center - 1;
  radius = iAbsMax[tmRange[reduced]];
  assert[radius < 1, "reciprocal geometric radius"];
  series = tmConstant[1];
  power = tmConstant[1];
  Do[
    power = power reduced;
    series = series + (-1)^index power,
    {index, 1, degree}
  ];
  remainder = radius^(degree + 1)/(1 - radius);
  tmWithError[series/center, {-remainder/center, remainder/center}]
];

(* Exact rational input data. *)
piLower = 3141592/10^6;
piUpper = 355/113;
epsilonMax = 189/500;
gammaFactorLower = 125331/50000;

alphaBounds = <|
  1 -> {885341/10^6, 885342/10^6},
  2 -> {2588753/10^6, 2588755/10^6},
  3 -> {3830649/10^6, 3830650/10^6},
  4 -> {4894852/10^6, 4894854/10^6}
|>;

tBands = <|
  2 -> {9687/10000, 10773/10000},
  3 -> {4189/5000, 1211/1250},
  4 -> {921/1250, 8379/10000}
|>;

aBands = <|
  2 -> {4/5, 11/10},
  3 -> {11/10, 17/10},
  4 -> {17/10, 5/2}
|>;

endpointTBands = <|
  4/5 -> {2693/2500, 10773/10000},
  11/10 -> {9687/10000, 1211/1250},
  17/10 -> {4189/5000, 8379/10000},
  5/2 -> {921/1250, 7369/10000}
|>;

rationalBitSize[value_] :=
  ToString[IntegerLength[Abs[Numerator[value]], 2]] <> "/" <>
    ToString[IntegerLength[Denominator[value], 2]];

verifyRationalEnclosures[] := Module[
  {count = 0, scale, tBand, aBand, endpointBand},
  assert[333/106 < piLower < piUpper, "pi enclosure"];
  count += 1;
  assert[epsilonMax^2 > 1/7, "epsilon covers every d >= 7"];
  count += 1;
  assert[gammaFactorLower^2 < 2 piLower, "gamma-factor lower bound"];
  count += 1;
  Do[
    scale = 9 (4 layer - 3)^2/128;
    assert[
      Lookup[alphaBounds, layer][[1]]^3 < scale piLower^2,
      "alpha lower cube, layer " <> ToString[layer]
    ];
    assert[
      scale piUpper^2 < Lookup[alphaBounds, layer][[2]]^3,
      "alpha upper cube, layer " <> ToString[layer]
    ];
    count += 2,
    {layer, 1, 4}
  ];
  Do[
    tBand = Lookup[tBands, layers];
    aBand = Lookup[aBands, layers];
    assert[tBand[[1]]^3 < 1/aBand[[2]], "lower transformed t band"];
    assert[tBand[[2]]^3 > 1/aBand[[1]], "upper transformed t band"];
    count += 2,
    {layers, {2, 3, 4}}
  ];
  Do[
    endpointBand = Lookup[endpointTBands, endpoint];
    assert[
      endpointBand[[1]]^3 < 1/endpoint < endpointBand[[2]]^3,
      "endpoint transformed t band"
    ];
    count += 1,
    {endpoint, Keys[endpointTBands]}
  ];
  Do[
    tBand = Lookup[tBands, layers];
    assert[
      Lookup[alphaBounds, layers][[2]] tBand[[2]]^2 < 18/5,
      "positive retained term, M=" <> ToString[layers]
    ];
    count += 1,
    {layers, {2, 3, 4}}
  ];
  assert[epsilonMax/(2 (4/5)) < 1/4, "endpoint shift cap"];
  assert[(25/96)^2 > 25/384, "beta activation square"];
  assert[25/96 < 9/20, "retained radial comparison"];
  count += 3;
  Print["PASS rational enclosure ledger: ", count, " exact inequalities."]
];

verifyTaylorCore[] := Module[{x, y, cubic},
  setTaylorDegree[2];
  x = tmVariable[0];
  y = tmVariable[1];
  assert[tmRange[(2 + x) (3 - y)] === {0, 12}, "Taylor product range"];
  cubic = x^3;
  assert[tmRange[cubic] === {-1, 1}, "Taylor discarded-tail enclosure"];
  assert[tmRange[x - x] === {0, 0}, "Taylor exact cancellation"];
  Print["PASS independent dense rational Taylor-model core."]
];

profileModels[
  layers_Integer,
  tLower_,
  tUpper_,
  epsilonLower_ : 0,
  epsilonUpper_ : epsilonMax,
  degree_Integer : 6
] := Module[
  {t, epsilon, t2, t3, x, q, c0, c1, c2, thetaC0, alpha,
   z, w, v, weight, first1, first3, a10, a30, third1, third3,
   profile, tiltDerivative},
  setTaylorDegree[degree];
  t = tmAffineVariable[tLower, tUpper, 0];
  epsilon = tmAffineVariable[epsilonLower, epsilonUpper, 1];
  t2 = t t;
  t3 = t2 t;
  x = t3 epsilon/2;
  q = t^6/24;
  c0 = tmConstant[0];
  c1 = tmConstant[0];
  c2 = tmConstant[0];
  thetaC0 = tmConstant[0];
  Do[
    alpha = Lookup[alphaBounds, layer];
    z = tmInterval[alpha[[1]], alpha[[2]]] t2;
    w = (2/3) z;
    v = (4/9) z;
    weight = tmExponential[-z] t3;
    first1 = w - 1;
    first3 = w - 3;
    a10 = first1^2 - v;
    a30 = first3^2 - v;
    c0 = c0 + weight (a10 - q a30);
    c1 = c1 + weight ((2 w - 3) - q (2 w - 7));
    c2 = c2 + weight (1 - q);
    third1 = first1^3 - (4/3) z first1 + (8/27) z;
    third3 = first3^3 - (4/3) z first3 + (8/27) z;
    thetaC0 = thetaC0 + weight (third1 - q third3),
    {layer, 1, layers}
  ];
  profile = tmExponential[-x] (c0 + c1 x + c2 x^2);
  tiltDerivative = (c1 - c0) + (2 c2 - c1) x - c2 x^2;
  {profile, thetaC0, tiltDerivative, c0}
];

verifyProfiles[] := Module[
  {m2Boxes, models, upper, profileData, tBand, thetaLower, tiltUpper,
   endpoint, endpointT, endpointUpper},
  m2Boxes = {
    {9687/10000, 10001/10000},
    {9999/10000, 10773/10000}
  };
  Do[
    models = profileModels[2, box[[1]], box[[2]]];
    upper = tmRange[models[[1]]][[2]];
    assert[upper < -1/5, "M=2 profile box " <> ToString[box, InputForm]];
    Print[
      "PASS profile M=2, t=", box,
      ": exact upper < -1/5; upper ~= ", N[upper, 10]
    ],
    {box, m2Boxes}
  ];
  profileData = {
    {3, 1/8, -13/100, 17/10, -21/200},
    {4, 7/100, -37/100, 5/2, -17/250}
  };
  Do[
    tBand = Lookup[tBands, row[[1]]];
    models = profileModels[row[[1]], tBand[[1]], tBand[[2]]];
    thetaLower = tmRange[models[[2]]][[1]];
    tiltUpper = tmRange[models[[3]]][[2]];
    assert[
      thetaLower > row[[2]],
      "theta profile M=" <> ToString[row[[1]]]
    ];
    assert[
      tiltUpper < row[[3]],
      "tilt derivative M=" <> ToString[row[[1]]]
    ];
    endpoint = row[[4]];
    endpointT = Lookup[endpointTBands, endpoint];
    endpointUpper = tmRange[
      profileModels[
        row[[1]], endpointT[[1]], endpointT[[2]], 0, 0
      ][[4]]
    ][[2]];
    assert[
      endpointUpper < row[[5]],
      "untilted endpoint profile M=" <> ToString[row[[1]]]
    ];
    Print[
      "PASS profile M=", row[[1]],
      ": exact theta lower > ", row[[2]],
      ", tilt upper < ", row[[3]],
      ", endpoint upper < ", row[[5]],
      "; diagnostics = ",
      N[{thetaLower, tiltUpper, endpointUpper}, 10]
    ],
    {row, profileData}
  ]
];

remainderModel[
  layers_Integer,
  tLower_,
  tUpper_,
  epsilonLower_,
  epsilonUpper_,
  degree_Integer
] := Module[
  {t, epsilon, delta, t2, t3, ell, total, alpha, z, x, s, w, v,
   radius, radiusInverse, radiusInverseSquared, qValues, m, cLocal,
   includeBeta, a0, correction, lambda, y, qValue, layerValue},
  setTaylorDegree[degree];
  t = tmAffineVariable[tLower, tUpper, 0];
  epsilon = tmAffineVariable[epsilonLower, epsilonUpper, 1];
  delta = epsilon epsilon;
  t2 = t t;
  t3 = t2 t;
  ell = tmBetaLogFactor[delta];
  total = tmConstant[0];
  Do[
    alpha = Lookup[alphaBounds, layer];
    z = tmInterval[alpha[[1]], alpha[[2]]] t2;
    x = t3 epsilon/2;
    s = z + x;
    w = (2/3) z + x;
    v = (4/9) z + x;
    radius = 1 - delta s;
    radiusInverse = tmReciprocal[radius];
    radiusInverseSquared = radiusInverse radiusInverse;
    qValues = {};
    Do[
      m = specification[[1]];
      cLocal = specification[[2]];
      includeBeta = specification[[3]];
      a0 = (w - m)^2 - v;
      correction =
        -(2 m w + v) (s - cLocal) radiusInverse
        + w^2 (
          2 s - (2 cLocal + 1)
          + delta (cLocal (cLocal + 1) - s^2)
        ) radiusInverseSquared;
      lambda = tmEta[cLocal, s, delta]
        + If[TrueQ[includeBeta], ell, 0];
      y = delta lambda;
      qValue = lambda tmPhi[y] a0 + tmExponential[y] correction;
      qValues = Append[qValues, qValue],
      {specification, {{1, 1, False}, {3, 3, True}}}
    ];
    layerValue = tmExponential[-s] (
      t3 qValues[[1]] - t3^3 qValues[[2]]/24
    );
    total = total + layerValue,
    {layer, 1, layers}
  ];
  total
];

verifyRemainders[] := Module[{boxes, model, upper},
  (* Each row is {M,t-left,t-right,epsilon-left,epsilon-right,degree,target}. *)
  boxes = {
    {2, 9687/10000, 10773/10000, 0, epsilonMax, 6, 1},
    {3, 4189/5000, 9035/10000, 0, epsilonMax, 6, 1/2},
    {3, 9034/10000, 1211/1250, 0, 1/5, 6, 1/2},
    {3, 9034/10000, 1211/1250, 1/5, epsilonMax, 6, 1/2},
    {4, 921/1250, 4037/5000, 0, epsilonMax, 6, 1/3},
    {4, 8073/10000, 8379/10000, 0, epsilonMax, 8, 1/3}
  };
  Do[
    model = remainderModel[
      row[[1]], row[[2]], row[[3]], row[[4]], row[[5]], row[[6]]
    ];
    upper = tmRange[model][[2]];
    assert[
      upper < row[[7]],
      "remainder box " <> ToString[Take[row, 6], InputForm]
    ];
    Print[
      "PASS remainder M=", row[[1]],
      ", t=", row[[{2, 3}]],
      ", epsilon=", row[[{4, 5}]],
      ", degree=", row[[6]],
      ": exact upper < ", row[[7]],
      "; upper ~= ", N[upper, 10],
      "; bits=", rationalBitSize[upper]
    ],
    {row, boxes}
  ]
];

endpointModel[
  layers_Integer,
  a_,
  epsilonLower_,
  epsilonUpper_,
  degree_Integer : 8
] := Module[
  {epsilon, delta, one, beta, tBounds, t, t2, total, alpha, z, s,
   common, radialDMinus1, radialDMinus3, dimensionLower},
  setTaylorDegree[degree];
  epsilon = tmAffineVariable[epsilonLower, epsilonUpper, 0];
  delta = epsilon epsilon;
  one = tmConstant[1];
  beta = (one - delta) (one - 2 delta) (one - 3 delta)/24;
  tBounds = Lookup[endpointTBands, a];
  t = tmInterval[tBounds[[1]], tBounds[[2]]];
  t2 = t t;
  total = tmConstant[0];
  Do[
    alpha = Lookup[alphaBounds, layer];
    z = tmInterval[alpha[[1]], alpha[[2]]] t2;
    s = z + epsilon/(2 a);
    common = tmExponential[-s];
    radialDMinus1 = common tmExponential[delta tmEta[1, s, delta]];
    radialDMinus3 = common tmExponential[delta tmEta[3, s, delta]];
    total = total + radialDMinus1/a - beta radialDMinus3/a^3,
    {layer, 1, layers}
  ];
  dimensionLower = gammaFactorLower (
    one + delta/4 - delta^2/32
  );
  dimensionLower total
];

verifyEndpoints[] := Module[{boxes, lower},
  boxes = {
    {2, 4/5, 0, 1/5, 21/20},
    {2, 4/5, 1/5, epsilonMax, 101/100},
    {2, 11/10, 0, epsilonMax, 101/100},
    {3, 17/10, 0, epsilonMax, 103/100},
    {4, 5/2, 0, epsilonMax, 101/100}
  };
  Do[
    lower = tmRange[endpointModel[
      row[[1]], row[[2]], row[[3]], row[[4]]
    ]][[1]];
    assert[
      lower > row[[5]],
      "endpoint box " <> ToString[Take[row, 4], InputForm]
    ];
    Print[
      "PASS endpoint M=", row[[1]],
      ", a=", row[[2]],
      ", epsilon=", row[[{3, 4}]],
      ": exact lower > ", row[[5]],
      "; lower ~= ", N[lower, 10],
      "; bits=", rationalBitSize[lower]
    ],
    {row, boxes}
  ]
];

verifyRationalEnclosures[];
verifyTaylorCore[];
verifyProfiles[];
verifyRemainders[];
verifyEndpoints[];

elapsedSeconds = N[AbsoluteTime[] - startedAt, 8];
Print[
  "PASS independent uniform unweighted bridge replay: all exact claims; ",
  "runtime_seconds=", elapsedSeconds
];
Exit[0];
