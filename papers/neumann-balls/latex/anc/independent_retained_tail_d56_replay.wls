(* Independent exact Wolfram replay of the retained-tail bridge for d=5,6. *)

ClearAll["Global`*"];

fail[message_String] := (
  Print["FAIL: " <> message];
  Exit[1]
);
assert[condition_, message_String] :=
  If[TrueQ[condition], Null, fail[message]];

(* Symbolic logarithmic-curvature identity used by every cell. *)
d1 = -m + (1 - c delta) w/r;
thetaD1 = (1 - c delta) (-v r - delta w^2)/r^2;
curvatureFromLogDerivative = Together[d1^2 + thetaD1];
curvatureFactor = (
  m^2
  - (1 - c delta) (2 m w + v)/r
  + (1 - c delta) (1 - (c + 1) delta) w^2/r^2
);
assert[
  PossibleZeroQ[Together[curvatureFromLogDerivative - curvatureFactor]],
  "symbolic curvature identity"
];

weights[2] = {1, 1};
weights[3] = {1, 1, 1/2};
weights[4] = {1, 1, 1/2, 2};
assert[
  Take[weights[3], 2] === weights[2]
    && Take[weights[4], 3] === weights[3],
  "nested retained weights"
];

piLower = 333/106;
piUpper = 355/113;
piSharpLower = 3141592/10^6;

alphaBox = <|
  1 -> {8853/10^4, 8854/10^4},
  2 -> {25887/10^4, 25888/10^4},
  3 -> {38305/10^4, 38307/10^4},
  4 -> {48947/10^4, 48949/10^4}
|>;
alphaEndpointUpper = <|
  1 -> 885342/10^6,
  2 -> 2588755/10^6,
  3 -> 3830650/10^6,
  4 -> 4894854/10^6
|>;
eBox = <|
  5 -> {4472/10^5, 4473/10^5},
  6 -> {3402/10^5, 3403/10^5}
|>;
eEndpointUpper = <|
  5 -> 4472136/10^8,
  6 -> 3402070/10^8
|>;
beta = <|5 -> 1/125, 6 -> 5/432|>;
dimensionLower = <|5 -> 26342/10000, 6 -> 26127/10000|>;

(* d, M, t-left, t-right, a-left, a-right. *)
bands = {
  {5, 2, 121/125, 1069/1000, 41/50, 11/10},
  {5, 3, 837/1000, 970/1000, 11/10, 17/10},
  {5, 4, 736/1000, 839/1000, 17/10, 5/2},
  {6, 2, 121/125, 1078/1000, 4/5, 11/10},
  {6, 3, 837/1000, 970/1000, 11/10, 17/10},
  {6, 4, 736/1000, 839/1000, 17/10, 5/2}
};
tau = <|
  4/5 -> 1077218/10^6,
  41/50 -> 1068388/10^6,
  11/10 -> 968730/10^6,
  17/10 -> 837884/10^6,
  5/2 -> 736807/10^6
|>;

Do[
  scale = 9 (4 layer - 3)^2/128;
  assert[
    alphaBox[[Key[layer], 1]]^3 < scale piLower^2,
    "alpha lower box " <> ToString[layer]
  ];
  assert[
    scale piUpper^2 < alphaBox[[Key[layer], 2]]^3,
    "alpha upper box " <> ToString[layer]
  ];
  assert[
    scale piUpper^2 < alphaEndpointUpper[[Key[layer]]]^3,
    "endpoint alpha upper box " <> ToString[layer]
  ],
  {layer, 1, 4}
];
Do[
  exactSquare = 1/(4 dimension^3);
  assert[
    eBox[[Key[dimension], 1]]^2 < exactSquare
      && exactSquare < eBox[[Key[dimension], 2]]^2,
    "e box d=" <> ToString[dimension]
  ];
  assert[
    exactSquare < eEndpointUpper[[Key[dimension]]]^2,
    "endpoint e upper box d=" <> ToString[dimension]
  ],
  {dimension, {5, 6}}
];
Do[
  assert[endpoint tau[[Key[endpoint]]]^3 > 1,
    "cube-root box a=" <> ToString[endpoint]],
  {endpoint, Keys[tau]}
];
Do[
  assert[row[[6]] row[[3]]^3 < 1, "physical t-left containment"];
  assert[row[[5]] row[[4]]^3 > 1, "physical t-right containment"],
  {row, bands}
];

(* Activation of every retained term on its assigned interval. *)
Do[
  assert[
    alphaEndpointUpper[[Key[item[[1]]]]]
      tau[[Key[item[[2]]]]]^2 < 18/5,
    "activation z bound M=" <> ToString[item[[1]]]
  ],
  {item, {{2, 4/5}, {3, 11/10}, {4, 17/10}}}
];
assert[1/(4 (4/5)^2 5) < (7/25)^2, "radial shift activation"];
Do[
  aLeft = SelectFirst[bands, #[[1]] == dimension && #[[2]] == 2 &][[5]];
  assert[
    beta[[Key[dimension]]]/aLeft^2 < (7/50)^2,
    "beta activation d=" <> ToString[dimension]
  ],
  {dimension, {5, 6}}
];

weightedMajorant[d_Integer, layers_Integer] := Module[
  {polynomial = 0, addFamily, powerSum, scalar, lower, upper,
   exponent, betaLocal},
  betaLocal = beta[[Key[d]]];
  powerSum[power_Integer, endpoint_Integer] := Sum[
    weights[layers][[layer]]
      (alphaBox[[Key[layer], endpoint]]/d)^power,
    {layer, 1, layers}
  ];
  addFamily[radialPower_Integer, shift_Integer, prefactor_] := Do[
    scalar = prefactor (-1)^totalPower
      Binomial[radialPower, totalPower]
      Binomial[totalPower, alphaPower];
    lower = eBox[[Key[d], 1]]^(totalPower - alphaPower)
      powerSum[alphaPower, 1];
    upper = eBox[[Key[d], 2]]^(totalPower - alphaPower)
      powerSum[alphaPower, 2];
    exponent = shift + 3 totalPower - alphaPower;
    polynomial += scalar If[scalar > 0, upper, lower] t^exponent,
    {totalPower, 0, radialPower},
    {alphaPower, 0, totalPower}
  ];
  addFamily[d - 1, 3, 1];
  addFamily[d - 3, 9, -betaLocal];
  Expand[Sum[
    exponent^2/9 Coefficient[polynomial, t, exponent] t^exponent,
    {exponent, 0, 3 d}
  ]]
];

curvatureRecord[row_List] := Module[
  {midpoint, halfWidth, coefficients, center, tail},
  midpoint = (row[[3]] + row[[4]])/2;
  halfWidth = (row[[4]] - row[[3]])/2;
  coefficients = CoefficientList[
    Expand[weightedMajorant[row[[1]], row[[2]]] /.
      t -> midpoint + halfWidth xi],
    xi
  ];
  center = First[coefficients];
  tail = Total[Abs[Rest[coefficients]]];
  {row[[1]], row[[2]], center, tail, center + tail}
];

curvatureData = curvatureRecord /@ bands;
assert[Length[curvatureData] == 6, "six curvature cells"];
q0Max = Max[curvatureData[[All, 3]]];
tailMax = Max[curvatureData[[All, 4]]];
capMax = Max[curvatureData[[All, 5]]];
assert[q0Max < -69/1000, "centered constant ledger"];
assert[tailMax < 51/1000, "centered tail ledger"];
assert[capMax < -9/500, "weighted curvature cap"];
assert[
  curvatureData[[3, 3]] == q0Max
    && curvatureData[[3, 4]] == tailMax
    && curvatureData[[3, 5]] == capMax,
  "curvature extrema occur at d=5,M=4"
];
Print[
  "PASS d=5,6 curvature: q0 max=", q0Max,
  "; R max=", tailMax, "; cap max=", capMax, "."
];

sqrtUpper = <|5 -> 223607/100000, 6 -> 244949/100000|>;
assert[
  (15/8) piLower/sqrtUpper[[Key[5]]] > dimensionLower[[Key[5]]],
  "dimension-five prefactor lower bound"
];
assert[
  (32/5)/sqrtUpper[[Key[6]]] > dimensionLower[[Key[6]]],
  "dimension-six prefactor lower bound"
];

radiusLower[d_Integer, layer_Integer, a_] := (
  1
  - alphaEndpointUpper[[Key[layer]]] tau[[Key[a]]]^2/d
  - eEndpointUpper[[Key[d]]]/a
);
endpointLower[d_Integer, layers_Integer, a_] := Module[
  {q = beta[[Key[d]]]/a^2},
  dimensionLower[[Key[d]]]/a Sum[
    weights[layers][[layer]] radiusLower[d, layer, a]^(d - 3)
      (radiusLower[d, layer, a]^2 - q),
    {layer, 1, layers}
  ]
];

allEndpointCases = {
  {5, 2, 41/50}, {5, 2, 11/10},
  {5, 3, 11/10}, {5, 3, 17/10},
  {5, 4, 17/10}, {5, 4, 5/2},
  {6, 2, 4/5}, {6, 2, 11/10},
  {6, 3, 11/10}, {6, 3, 17/10},
  {6, 4, 17/10}, {6, 4, 5/2}
};
independentEndpointCases = {
  {5, 2, 41/50, 201/200},
  {5, 2, 11/10, 21/20},
  {5, 3, 17/10, 26/25},
  {5, 4, 5/2, 26/25},
  {6, 2, 4/5, 101/100},
  {6, 2, 11/10, 21/20},
  {6, 3, 17/10, 103/100},
  {6, 4, 5/2, 26/25}
};

Do[
  qLocal = beta[[Key[row[[1]]]]]/row[[3]]^2;
  Do[
    radius = radiusLower[row[[1]], layer, row[[3]]];
    assert[
      radius > 6/25 && qLocal < 1/50 && radius^2 > qLocal,
      "active endpoint radius " <> ToString[{row[[1]], row[[2]], row[[3]], layer}, InputForm]
    ],
    {layer, 1, row[[2]]}
  ];
  assert[
    endpointLower[row[[1]], row[[2]], row[[3]]] > 1,
    "positive endpoint " <> ToString[row, InputForm]
  ],
  {row, allEndpointCases}
];
Do[
  assert[
    endpointLower[row[[1]], row[[2]], row[[3]]] > row[[4]],
    "displayed endpoint target " <> ToString[Take[row, 3], InputForm]
  ],
  {row, independentEndpointCases}
];
Do[
  qLocal = beta[[Key[dimension]]]/junction[[2]]^2;
  radius = radiusLower[dimension, junction[[1]], junction[[2]]];
  assert[
    radius^(dimension - 3) (radius^2 - qLocal) > 0,
    "positive inherited join " <> ToString[{dimension, junction}, InputForm]
  ],
  {dimension, {5, 6}},
  {junction, {{3, 11/10}, {4, 17/10}}}
];

endpointValues = endpointLower[#[[1]], #[[2]], #[[3]]] & /@ allEndpointCases;
assert[Length[endpointValues] == 12, "twelve endpoint values"];
assert[
  First[endpointValues] == Min[endpointValues]
    && First[endpointValues] > 201/200,
  "smallest endpoint is d=5,M=2,a=41/50"
];

displayedRadii = {7433/10000, 443/1250};
assert[
  radiusLower[5, 1, 41/50] > displayedRadii[[1]]
    && radiusLower[5, 2, 41/50] > displayedRadii[[2]],
  "binding displayed radii"
];
displayedQ = 20/1681;
displayedValue = (26342/10000) (50/41) Total[
  #^2 (#^2 - displayedQ) & /@ displayedRadii
];
assert[displayedValue > 201/200, "binding displayed endpoint substitution"];
Print[
  "PASS d=5,6 endpoints: 12 values, 8 independent targets, 4 inherited joins; ",
  "minimum=", Min[endpointValues], "."
];

(* The retained-tail estimate cannot begin at a=4/5 in dimension five. *)
tExceptionalLower = 1077217/10^6;
eExceptionalLower = 4472135/10^8;
alphaExceptionalLower = {
  885341/10^6,
  2588753/10^6,
  3830649/10^6
};
assert[tExceptionalLower^3 < 5/4, "exceptional t lower box"];
assert[eExceptionalLower^2 < 1/(4 5^3), "exceptional e lower box"];
Do[
  scale = 9 (4 layer - 3)^2/128;
  assert[
    alphaExceptionalLower[[layer]]^3 < scale piSharpLower^2,
    "exceptional alpha lower box " <> ToString[layer]
  ],
  {layer, 1, 3}
];
dimensionUpper = 32929/12500;
assert[
  (15 piUpper 12500)^2 < 5 (8 32929)^2,
  "exceptional dimension prefactor upper bound"
];
exceptionalRadii = Table[
  1 - alphaExceptionalLower[[layer]] tExceptionalLower^2/5
    - eExceptionalLower tExceptionalLower^3,
  {layer, 1, 3}
];
assert[exceptionalRadii[[1]] < 73863/10^5, "exceptional first radius"];
assert[exceptionalRadii[[2]] < 34331/10^5, "exceptional second radius"];
assert[
  exceptionalRadii[[3]] < 1/10 && (1/10)^2 < 1/80,
  "exceptional inactive third radius"
];
exceptionalUpper = dimensionUpper (5/4) Total[
  #^2 (#^2 - 1/80) & /@ {73863/10^5, 34331/10^5}
];
assert[
  exceptionalUpper
    == 499285525784791015502089/500000000000000000000000,
  "exceptional exact upper residual"
];
assert[exceptionalUpper < 999/1000, "exceptional upper target"];
Print[
  "PASS exceptional d=5,a=4/5: ", exceptionalUpper,
  " < 999/1000."
];

Print["PASS: independent retained-tail d=5,6 Wolfram replay."];
