import OMAReductions.R_oeis_a352628_R1

-- The four witness coordinates are packed with respective place values 1, 16, 256, 1024.
private def packedWitnesses : Array Nat := #[
  0, 256, 1024, 272, 1040, 1041, 1280, 1281, 1296, 288, 1056, 1057, 1298, 290, 1312,
  1313, 512, 513, 528, 304, 1072, 1073, 530, 306, 544, 545, 1060, 531, 546, 1075,
  1536, 1537, 2048, 320, 2064, 2065, 2050, 322, 1568, 1569, 2080, 2081, 1570, 2067, 2082,
  2304, 2305, 2320, 1584, 1585, 2096, 336, 1104, 2336, 2337, 338, 1360, 1361, 325, 2099,
  1362, 1107, 1600, 2352, 2112, 2113, 592, 593, 2114, 2340, 594, 1603, 96, 352, 1120,
  1121, 98, 2368, 1376, 1377, 1616, 768, 2128, 784, 785, 770, 2130, 786, 608, 800,
  801, 2131, 610, 802, 1380, 2384, 2560, 2561, 2576, 816, 1136, 1137, 1632, 1633, 2592,
  2593, 1634, 2579, 2594, 1139, 1792, 1793, 1808, 832, 2608, 2609, 1810, 2400, 1824, 1825,
  2596, 2402, 1826, 2611, 821, 1141, 2403, 1827, 1840, 384, 2160, 848, 849, 386, 1408,
  1409, 1142, 1843, 1410, 2163, 851, 2376, 1856, 2416, 640, 641, 2640, 2641, 642, 838,
  2642, 1859, 2419, 864, 865, 2643, 853, 866, 1664, 1665, 1872, 1873, 3072, 400, 3088,
  3089, 3074, 402, 2656, 2657, 3104, 3105, 2658, 2432, 2433, 1293, 1876, 2434, 656, 880,
  3120, 3121, 1888, 1889, 3122, 1877, 1890, 659, 883, 3123, 3328, 3329, 3344, 3345, 3136,
  3137, 3346, 2348, 3360, 3361, 160
]

private def witnessMatches (i : Nat) : Prop :=
  let w := packedWitnesses[i]!
  i = (w % 16) ^ 2 + 2 * (w / 16 % 16) ^ 2 + (w / 256 % 4) ^ 4 +
    2 * (w / 1024) ^ 4 + 3 * (w / 256 % 4) ^ 2 * (w / 1024) ^ 2

private instance (i : Nat) : Decidable (witnessMatches i) := by
  unfold witnessMatches
  infer_instance

set_option maxRecDepth 10000 in
private theorem witness_check :
    ((List.finRange 201).all (fun i => decide (witnessMatches i.val))) = true := by
  decide

theorem OMA.solution : OMA.R_oeis_a352628_R1.H1 := by
  intro n hn
  let i : Fin 201 := ⟨n, by omega⟩
  have h := of_decide_eq_true ((List.all_eq_true.mp witness_check) i (List.mem_finRange i))
  let w := packedWitnesses[n]!
  exact ⟨w % 16, w / 16 % 16, w / 256 % 4, w / 1024, h⟩
