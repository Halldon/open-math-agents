import OMAReductions.R_oeis_a154417_R1

-- Inline this lemma after the target's required import.
-- Validate consecutive witness blocks independently and reuse the lemma to recover each witness.
private theorem witness_of_checked_block {α : Type} (witnesses : List α)
    (valid : ℕ → α → Bool) (first n : ℕ)
    (checked : (witnesses.zipIdx first).all (fun entry => valid entry.2 entry.1) = true)
    (lower : first ≤ n) (upper : n < first + witnesses.length) :
    ∃ witness, valid n witness = true := by
  have index_lt : n - first < witnesses.length := by omega
  let witness := witnesses[n - first]
  have present : (witness, n) ∈ witnesses.zipIdx first :=
    List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨lower, List.getElem?_eq_getElem index_lt⟩
  exact ⟨witness, List.all_eq_true.mp checked (witness, n) present⟩

private def valid (n : ℕ) (w : ℕ × ℕ × ℕ) : Bool :=
  let (p, s, t) := w
  decide (p.Prime ∧ p % 2 = 1 ∧ 0 < s ∧ 0 < t ∧
    p + Nat.fib s + Nat.fib (3 * t) / 2 = n)

-- Witnesses for 5 through 54, in order.
private def block0 : List (ℕ × ℕ × ℕ) :=
  [(3, 1, 1), (3, 3, 1), (5, 1, 1), (5, 3, 1), (7, 1, 1), (7, 3, 1), (7, 4, 1), (7, 1, 2),
   (11, 1, 1), (11, 3, 1), (13, 1, 1), (13, 3, 1), (13, 4, 1), (13, 1, 2), (17, 1, 1), (17, 3, 1),
   (19, 1, 1), (19, 3, 1), (19, 4, 1), (19, 1, 2), (23, 1, 1), (23, 3, 1), (23, 4, 1), (23, 1, 2),
   (23, 5, 1), (23, 4, 2), (29, 1, 1), (29, 3, 1), (31, 1, 1), (31, 3, 1), (31, 4, 1), (31, 1, 2),
   (31, 5, 1), (31, 4, 2), (37, 1, 1), (37, 3, 1), (37, 4, 1), (37, 1, 2), (41, 1, 1), (41, 3, 1),
   (43, 1, 1), (43, 3, 1), (43, 4, 1), (43, 1, 2), (47, 1, 1), (47, 3, 1), (47, 4, 1), (47, 1, 2),
   (47, 5, 1), (47, 4, 2)]

set_option maxRecDepth 2500 in
private theorem checked0 : (block0.zipIdx 5).all (fun entry => valid entry.2 entry.1) = true := by
  decide +kernel

-- Witnesses for 55 through 104, in order.
private def block1 : List (ℕ × ℕ × ℕ) :=
  [(53, 1, 1), (53, 3, 1), (53, 4, 1), (53, 1, 2), (53, 5, 1), (53, 4, 2), (59, 1, 1), (59, 3, 1),
   (61, 1, 1), (61, 3, 1), (61, 4, 1), (61, 1, 2), (61, 5, 1), (61, 4, 2), (67, 1, 1), (67, 3, 1),
   (67, 4, 1), (67, 1, 2), (71, 1, 1), (71, 3, 1), (73, 1, 1), (73, 3, 1), (73, 4, 1), (73, 1, 2),
   (73, 5, 1), (73, 4, 2), (79, 1, 1), (79, 3, 1), (79, 4, 1), (79, 1, 2), (83, 1, 1), (83, 3, 1),
   (83, 4, 1), (83, 1, 2), (83, 5, 1), (83, 4, 2), (89, 1, 1), (89, 3, 1), (89, 4, 1), (89, 1, 2),
   (89, 5, 1), (89, 4, 2), (83, 7, 1), (89, 5, 2), (97, 1, 1), (97, 3, 1), (97, 4, 1), (97, 1, 2),
   (101, 1, 1), (101, 3, 1)]

set_option maxRecDepth 2500 in
private theorem checked1 : (block1.zipIdx 55).all (fun entry => valid entry.2 entry.1) = true := by
  decide +kernel

-- Witnesses for 105 through 154, in order.
private def block2 : List (ℕ × ℕ × ℕ) :=
  [(103, 1, 1), (103, 3, 1), (103, 4, 1), (103, 1, 2), (107, 1, 1), (107, 3, 1), (109, 1, 1), (109, 3, 1),
   (109, 4, 1), (109, 1, 2), (113, 1, 1), (113, 3, 1), (113, 4, 1), (113, 1, 2), (113, 5, 1), (113, 4, 2),
   (109, 6, 2), (113, 5, 2), (109, 7, 1), (107, 7, 2), (113, 6, 2), (109, 7, 2), (113, 7, 1), (103, 8, 2),
   (127, 1, 1), (127, 3, 1), (127, 4, 1), (127, 1, 2), (131, 1, 1), (131, 3, 1), (131, 4, 1), (131, 1, 2),
   (131, 5, 1), (131, 4, 2), (137, 1, 1), (137, 3, 1), (139, 1, 1), (139, 3, 1), (139, 4, 1), (139, 1, 2),
   (139, 5, 1), (139, 4, 2), (127, 4, 3), (139, 5, 2), (137, 6, 2), (131, 3, 3), (149, 1, 1), (149, 3, 1),
   (151, 1, 1), (151, 3, 1)]

set_option maxRecDepth 2500 in
private theorem checked2 : (block2.zipIdx 105).all (fun entry => valid entry.2 entry.1) = true := by
  decide +kernel

-- Witnesses for 155 through 204, in order.
private def block3 : List (ℕ × ℕ × ℕ) :=
  [(151, 4, 1), (151, 1, 2), (151, 5, 1), (151, 4, 2), (157, 1, 1), (157, 3, 1), (157, 4, 1), (157, 1, 2),
   (157, 5, 1), (157, 4, 2), (163, 1, 1), (163, 3, 1), (163, 4, 1), (163, 1, 2), (167, 1, 1), (167, 3, 1),
   (167, 4, 1), (167, 1, 2), (167, 5, 1), (167, 4, 2), (173, 1, 1), (173, 3, 1), (173, 4, 1), (173, 1, 2),
   (173, 5, 1), (173, 4, 2), (179, 1, 1), (179, 3, 1), (181, 1, 1), (181, 3, 1), (181, 4, 1), (181, 1, 2),
   (181, 5, 1), (181, 4, 2), (167, 8, 1), (181, 5, 2), (179, 6, 2), (167, 8, 2), (191, 1, 1), (191, 3, 1),
   (193, 1, 1), (193, 3, 1), (193, 4, 1), (193, 1, 2), (197, 1, 1), (197, 3, 1), (199, 1, 1), (199, 3, 1),
   (199, 4, 1), (199, 1, 2)]

set_option maxRecDepth 2500 in
private theorem checked3 : (block3.zipIdx 155).all (fun entry => valid entry.2 entry.1) = true := by
  decide +kernel

-- Witnesses for 205 through 254, in order.
private def block4 : List (ℕ × ℕ × ℕ) :=
  [(199, 5, 1), (199, 4, 2), (193, 7, 1), (199, 5, 2), (197, 6, 2), (193, 7, 2), (199, 6, 2), (193, 3, 3),
   (211, 1, 1), (211, 3, 1), (211, 4, 1), (211, 1, 2), (211, 5, 1), (211, 4, 2), (197, 8, 1), (211, 5, 2),
   (199, 8, 1), (197, 8, 2), (211, 6, 2), (199, 8, 2), (223, 1, 1), (223, 3, 1), (223, 4, 1), (223, 1, 2),
   (227, 1, 1), (227, 3, 1), (229, 1, 1), (229, 3, 1), (229, 4, 1), (229, 1, 2), (233, 1, 1), (233, 3, 1),
   (233, 4, 1), (233, 1, 2), (233, 5, 1), (233, 4, 2), (239, 1, 1), (239, 3, 1), (241, 1, 1), (241, 3, 1),
   (241, 4, 1), (241, 1, 2), (241, 5, 1), (241, 4, 2), (227, 8, 1), (241, 5, 2), (239, 6, 2), (227, 8, 2),
   (251, 1, 1), (251, 3, 1)]

set_option maxRecDepth 2500 in
private theorem checked4 : (block4.zipIdx 205).all (fun entry => valid entry.2 entry.1) = true := by
  decide +kernel

-- Witnesses for 255 through 300, in order.
private def block5 : List (ℕ × ℕ × ℕ) :=
  [(251, 4, 1), (251, 1, 2), (251, 5, 1), (251, 4, 2), (257, 1, 1), (257, 3, 1), (257, 4, 1), (257, 1, 2),
   (257, 5, 1), (257, 4, 2), (263, 1, 1), (263, 3, 1), (263, 4, 1), (263, 1, 2), (263, 5, 1), (263, 4, 2),
   (269, 1, 1), (269, 3, 1), (271, 1, 1), (271, 3, 1), (271, 4, 1), (271, 1, 2), (271, 5, 1), (271, 4, 2),
   (277, 1, 1), (277, 3, 1), (277, 4, 1), (277, 1, 2), (281, 1, 1), (281, 3, 1), (283, 1, 1), (283, 3, 1),
   (283, 4, 1), (283, 1, 2), (283, 5, 1), (283, 4, 2), (277, 7, 1), (283, 5, 2), (281, 6, 2), (277, 7, 2),
   (293, 1, 1), (293, 3, 1), (293, 4, 1), (293, 1, 2), (293, 5, 1), (293, 4, 2)]

set_option maxRecDepth 2500 in
private theorem checked5 : (block5.zipIdx 255).all (fun entry => valid entry.2 entry.1) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a154417_R1.H1 := by
  intro n hn h5
  have witness : ∃ w, valid n w = true := by
    by_cases h0 : n < 55
    · exact witness_of_checked_block block0 valid 5 n checked0 (by omega) (by
        change n < 55
        omega)
    ·
      by_cases h1 : n < 105
      · exact witness_of_checked_block block1 valid 55 n checked1 (by omega) (by
          change n < 105
          omega)
      ·
        by_cases h2 : n < 155
        · exact witness_of_checked_block block2 valid 105 n checked2 (by omega) (by
            change n < 155
            omega)
        ·
          by_cases h3 : n < 205
          · exact witness_of_checked_block block3 valid 155 n checked3 (by omega) (by
              change n < 205
              omega)
          ·
            by_cases h4 : n < 255
            · exact witness_of_checked_block block4 valid 205 n checked4 (by omega) (by
                change n < 255
                omega)
            ·
              exact witness_of_checked_block block5 valid 255 n checked5 (by omega) (by
                change n < 301
                omega)
  obtain ⟨⟨p, s, t⟩, hcheck⟩ := witness
  change decide (p.Prime ∧ p % 2 = 1 ∧ 0 < s ∧ 0 < t ∧
    p + Nat.fib s + Nat.fib (3 * t) / 2 = n) = true at hcheck
  obtain ⟨hp, ho, hs, ht, heq⟩ := of_decide_eq_true hcheck
  exact ⟨p, s, t, hp, Nat.odd_iff.mpr ho, hs, ht, heq⟩
