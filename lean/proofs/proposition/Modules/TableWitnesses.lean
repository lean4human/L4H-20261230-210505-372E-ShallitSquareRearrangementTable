/-
Original full finite Shallit table draft by wanghuan-520, topic issue2,
https://github.com/lean4human/L4H-20261230-210505-372E-ShallitSquareRearrangementTable/issues/2
CC BY4.0. Original witnesses attributed to Jeffrey Shallit, Robert Israel
and Chai Wah Wu in OEIS A337252 revision49. Adaptation and real local
verification: Codex gpt-6.1-sol root,2026-12-31. The exact admitted target
and all quantifiers are retained; compiler budgets stay at defaults.
-/
import Target

namespace ShallitWitnesses

/-- Each row is the exponent, the root printed in OEIS A337252 revision 49,
    and the exponent of the largest power of two below the root. -/
def table : List (Nat × Nat × Nat) := [
  (8, 25, 4),
  (10, 49, 5),
  (12, 98, 6),
  (14, 178, 7),
  (20, 1028, 10),
  (26, 8291, 13),
  (28, 19112, 14),
  (30, 33472, 15),
  (32, 51473, 15),
  (34, 105583, 16),
  (36, 129914, 16),
  (38, 640132, 19),
  (40, 1081319, 20),
  (42, 1007243, 19),
  (44, 3187271, 21),
  (46, 4058042, 21),
  (48, 10285408, 23),
  (50, 32039417, 24),
  (52, 44795066, 25),
  (54, 100241288, 26),
  (56, 142847044, 27),
  (58, 318068365, 28),
  (60, 1000562716, 29),
  (62, 1000709692, 29),
  (64, 3164169028, 31),
  (66, 4498215974, 32),
  (68, 10061077457, 33),
  (70, 31624545442, 34),
  (72, 34960642066, 35),
  (74, 100786105136, 36),
  (76, 105467328383, 36),
  (78, 316579648042, 38),
  (80, 1000556206526, 39),
  (82, 1001129296612, 39),
  (84, 3179799285956, 41),
  (86, 3333501503458, 41),
  (88, 10000006273742, 43),
  (90, 31624717039768, 44),
  (92, 31640399136637, 44),
  (94, 100001179435324, 46),
  (96, 100609261981363, 46),
  (98, 316227945405958, 48),
  (100, 1000000068136465, 49),
  (102, 1000000012839623, 49),
  (104, 3162279442052185, 51),
  (106, 3162295238497457, 51),
  (108, 10006109951303125, 53),
  (110, 31622778376826465, 54),
  (112, 31626290060004883, 54),
  (114, 100005555418898327, 56),
  (116, 100061093137010524, 56),
  (118, 316229698532373214, 58),
  (120, 1000000611139735223, 59),
  (122, 1005540208662183694, 59),
  (124, 3179814811220058566, 61),
  (126, 9994442844707576056, 63),
  (128, 31605185913938432804, 64),
  (130, 31799720491491676612, 64),
  (132, 99999944438762188450, 66),
  (134, 316052017518707374894, 68),
  (136, 100055595656929586657, 66),
  (138, 316227783779026656472, 68),
  (140, 3162277642424057210351, 71),
  (142, 1000056109592630240914, 69),
  (144, 3162279417006463372135, 71),
  (146, 3162279434557126331437, 71),
  (148, 10005559566228010636663, 73),
  (150, 99999999444438629490484, 76)]

private def validRow (row : Nat × Nat × Nat) : Bool :=
  let (n, t, j) := row
  decide ((2 : Nat)^j < t ∧ t < 2^(j+1) ∧
    (Nat.digits 10 (2^n)).Perm (Nat.digits 10 (t^2)))

private theorem not_power_two {t j : Nat} (lo : 2^j < t) (hi : t < 2^(j+1)) :
    ¬ ∃ i : Nat, t = 2^i := by
  rintro ⟨i, rfl⟩
  by_cases h : i ≤ j
  · exact (not_le_of_gt lo) (Nat.pow_le_pow_right (by decide) h)
  · have h' : j + 1 ≤ i := Nat.lt_of_not_ge h
    exact (not_le_of_gt hi) (Nat.pow_le_pow_right (by decide) h')

private theorem checked0 : validRow (8, 25, 4) = true := by
  decide

private theorem checked1 : validRow (10, 49, 5) = true := by
  decide

private theorem checked2 : validRow (12, 98, 6) = true := by
  decide

private theorem checked3 : validRow (14, 178, 7) = true := by
  decide

private theorem checked4 : validRow (20, 1028, 10) = true := by
  decide

private theorem checked5 : validRow (26, 8291, 13) = true := by
  decide

private theorem checked6 : validRow (28, 19112, 14) = true := by
  decide

private theorem checked7 : validRow (30, 33472, 15) = true := by
  decide

private theorem checked8 : validRow (32, 51473, 15) = true := by
  decide

private theorem checked9 : validRow (34, 105583, 16) = true := by
  decide

private theorem checked10 : validRow (36, 129914, 16) = true := by
  decide

private theorem checked11 : validRow (38, 640132, 19) = true := by
  decide

private theorem checked12 : validRow (40, 1081319, 20) = true := by
  decide

private theorem checked13 : validRow (42, 1007243, 19) = true := by
  decide

private theorem checked14 : validRow (44, 3187271, 21) = true := by
  decide

private theorem checked15 : validRow (46, 4058042, 21) = true := by
  decide

private theorem checked16 : validRow (48, 10285408, 23) = true := by
  decide

private theorem checked17 : validRow (50, 32039417, 24) = true := by
  decide

private theorem checked18 : validRow (52, 44795066, 25) = true := by
  decide

private theorem checked19 : validRow (54, 100241288, 26) = true := by
  decide

private theorem checked20 : validRow (56, 142847044, 27) = true := by
  decide

private theorem checked21 : validRow (58, 318068365, 28) = true := by
  decide

private theorem checked22 : validRow (60, 1000562716, 29) = true := by
  decide

private theorem checked23 : validRow (62, 1000709692, 29) = true := by
  decide

private theorem checked24 : validRow (64, 3164169028, 31) = true := by
  decide

private theorem checked25 : validRow (66, 4498215974, 32) = true := by
  decide

private theorem checked26 : validRow (68, 10061077457, 33) = true := by
  decide

private theorem checked27 : validRow (70, 31624545442, 34) = true := by
  decide

private theorem checked28 : validRow (72, 34960642066, 35) = true := by
  decide

private theorem checked29 : validRow (74, 100786105136, 36) = true := by
  decide

private theorem checked30 : validRow (76, 105467328383, 36) = true := by
  decide

private theorem checked31 : validRow (78, 316579648042, 38) = true := by
  decide

private theorem checked32 : validRow (80, 1000556206526, 39) = true := by
  decide

private theorem checked33 : validRow (82, 1001129296612, 39) = true := by
  decide

private theorem checked34 : validRow (84, 3179799285956, 41) = true := by
  decide

private theorem checked35 : validRow (86, 3333501503458, 41) = true := by
  decide

private theorem checked36 : validRow (88, 10000006273742, 43) = true := by
  decide

private theorem checked37 : validRow (90, 31624717039768, 44) = true := by
  decide

private theorem checked38 : validRow (92, 31640399136637, 44) = true := by
  decide

private theorem checked39 : validRow (94, 100001179435324, 46) = true := by
  decide

private theorem checked40 : validRow (96, 100609261981363, 46) = true := by
  decide

private theorem checked41 : validRow (98, 316227945405958, 48) = true := by
  decide

private theorem checked42 : validRow (100, 1000000068136465, 49) = true := by
  decide

private theorem checked43 : validRow (102, 1000000012839623, 49) = true := by
  decide

private theorem checked44 : validRow (104, 3162279442052185, 51) = true := by
  decide

private theorem checked45 : validRow (106, 3162295238497457, 51) = true := by
  decide

private theorem checked46 : validRow (108, 10006109951303125, 53) = true := by
  decide

private theorem checked47 : validRow (110, 31622778376826465, 54) = true := by
  decide

private theorem checked48 : validRow (112, 31626290060004883, 54) = true := by
  decide

private theorem checked49 : validRow (114, 100005555418898327, 56) = true := by
  decide

private theorem checked50 : validRow (116, 100061093137010524, 56) = true := by
  decide

private theorem checked51 : validRow (118, 316229698532373214, 58) = true := by
  decide

private theorem checked52 : validRow (120, 1000000611139735223, 59) = true := by
  decide

private theorem checked53 : validRow (122, 1005540208662183694, 59) = true := by
  decide

private theorem checked54 : validRow (124, 3179814811220058566, 61) = true := by
  decide

private theorem checked55 : validRow (126, 9994442844707576056, 63) = true := by
  decide

private theorem checked56 : validRow (128, 31605185913938432804, 64) = true := by
  decide

private theorem checked57 : validRow (130, 31799720491491676612, 64) = true := by
  decide

private theorem checked58 : validRow (132, 99999944438762188450, 66) = true := by
  decide

private theorem checked59 : validRow (134, 316052017518707374894, 68) = true := by
  decide

private theorem checked60 : validRow (136, 100055595656929586657, 66) = true := by
  decide

private theorem checked61 : validRow (138, 316227783779026656472, 68) = true := by
  decide

private theorem checked62 : validRow (140, 3162277642424057210351, 71) = true := by
  decide

private theorem checked63 : validRow (142, 1000056109592630240914, 69) = true := by
  decide

private theorem checked64 : validRow (144, 3162279417006463372135, 71) = true := by
  decide

private theorem checked65 : validRow (146, 3162279434557126331437, 71) = true := by
  decide

private theorem checked66 : validRow (148, 10005559566228010636663, 73) = true := by
  decide

private theorem checked67 : validRow (150, 99999999444438629490484, 76) = true := by
  decide

private theorem verified : table.all validRow = true := by
  simp only [table, List.all_cons, List.all_nil, checked0, checked1, checked2, checked3, checked4, checked5, checked6, checked7, checked8, checked9, checked10, checked11, checked12, checked13, checked14, checked15, checked16, checked17, checked18, checked19, checked20, checked21, checked22, checked23, checked24, checked25, checked26, checked27, checked28, checked29, checked30, checked31, checked32, checked33, checked34, checked35, checked36, checked37, checked38, checked39, checked40, checked41, checked42, checked43, checked44, checked45, checked46, checked47, checked48, checked49, checked50, checked51, checked52, checked53, checked54, checked55, checked56, checked57, checked58, checked59, checked60, checked61, checked62, checked63, checked64, checked65, checked66, checked67, Bool.true_and]

private theorem exponents_eq : table.map Prod.fst = shallitExponents := rfl

/-- Every listed exponent has a positive non-power-of-two root whose square
    has exactly the decimal digit multiset in the frozen target. -/
theorem admissible_of_mem {n : Nat} (hn : n ∈ shallitExponents) : shallitSquare n := by
  rw [← exponents_eq] at hn
  obtain ⟨⟨m,t,j⟩, hrow, rfl⟩ := List.mem_map.mp hn
  have hcheck := List.all_eq_true.mp verified _ hrow
  have hvalid : (2 : Nat)^j < t ∧ t < 2^(j+1) ∧
      (Nat.digits 10 (2^m)).Perm (Nat.digits 10 (t^2)) := of_decide_eq_true hcheck
  exact ⟨t, Nat.zero_lt_of_lt hvalid.1, not_power_two hvalid.1 hvalid.2.1, hvalid.2.2⟩

end ShallitWitnesses

