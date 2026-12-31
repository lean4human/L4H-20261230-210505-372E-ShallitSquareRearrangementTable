/-
Original finite Shallit draft by wanghuan-520, topic issue 2, CC BY 4.0.
Original source: Jeffrey Shallit, Robert Israel and Chai Wah Wu,
OEIS A337252 revision 49. Adaptation of the eight negative cases into
100-root checks and real local verification: Codex gpt-6.1-sol,
codex/root/balanced_prefreeze, 2026-12-31. Compiler budgets are defaults.
-/
import MissingBlocks

namespace ShallitMissingEven

theorem fromTen {P : ℕ → Prop} {a : ℕ}
    (h0 : P (a + 0))
    (h1 : P (a + 1))
    (h2 : P (a + 2))
    (h3 : P (a + 3))
    (h4 : P (a + 4))
    (h5 : P (a + 5))
    (h6 : P (a + 6))
    (h7 : P (a + 7))
    (h8 : P (a + 8))
    (h9 : P (a + 9))
    (i : Fin 10) : P (a + i.val) := by
  rcases i with ⟨i, hi⟩
  have split : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases split with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9

theorem checks0_group00 (i : Fin 1) :
    checkedBlock 0 ((0 + i.val) * 100) = true := by
  rcases i with ⟨i, hi⟩
  have hz : i = 0 := by omega
  subst i
  exact block0_00

theorem checks2_group00 (i : Fin 1) :
    checkedBlock 2 ((0 + i.val) * 100) = true := by
  rcases i with ⟨i, hi⟩
  have hz : i = 0 := by omega
  subst i
  exact block2_00

theorem checks4_group00 (i : Fin 1) :
    checkedBlock 4 ((0 + i.val) * 100) = true := by
  rcases i with ⟨i, hi⟩
  have hz : i = 0 := by omega
  subst i
  exact block4_00

theorem checks6_group00 (i : Fin 1) :
    checkedBlock 6 ((0 + i.val) * 100) = true := by
  rcases i with ⟨i, hi⟩
  have hz : i = 0 := by omega
  subst i
  exact block6_00

theorem checks16_group00 (i : Fin 4) :
    checkedBlock 16 ((0 + i.val) * 100) = true := by
  rcases i with ⟨i, hi⟩
  have split : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases split with rfl | rfl | rfl | rfl
  · conv_lhs => arg 2; change 0
    exact block16_00
  · conv_lhs => arg 2; change 100
    exact block16_01
  · conv_lhs => arg 2; change 200
    exact block16_02
  · conv_lhs => arg 2; change 300
    exact block16_03

theorem checks18_group00 (i : Fin 10) :
    checkedBlock 18 ((0 + i.val) * 100) = true := by
  rcases i with ⟨i, hi⟩
  have split : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases split with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · conv_lhs => arg 2; change 0
    exact block18_00
  · conv_lhs => arg 2; change 100
    exact block18_01
  · conv_lhs => arg 2; change 200
    exact block18_02
  · conv_lhs => arg 2; change 300
    exact block18_03
  · conv_lhs => arg 2; change 400
    exact block18_04
  · conv_lhs => arg 2; change 500
    exact block18_05
  · conv_lhs => arg 2; change 600
    exact block18_06
  · conv_lhs => arg 2; change 700
    exact block18_07
  · conv_lhs => arg 2; change 800
    exact block18_08
  · conv_lhs => arg 2; change 900
    exact block18_09

theorem checks22_group00 (i : Fin 10) :
    checkedBlock 22 ((0 + i.val) * 100) = true := by
  rcases i with ⟨i, hi⟩
  have split : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases split with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · conv_lhs => arg 2; change 0
    exact block22_00
  · conv_lhs => arg 2; change 100
    exact block22_01
  · conv_lhs => arg 2; change 200
    exact block22_02
  · conv_lhs => arg 2; change 300
    exact block22_03
  · conv_lhs => arg 2; change 400
    exact block22_04
  · conv_lhs => arg 2; change 500
    exact block22_05
  · conv_lhs => arg 2; change 600
    exact block22_06
  · conv_lhs => arg 2; change 700
    exact block22_07
  · conv_lhs => arg 2; change 800
    exact block22_08
  · conv_lhs => arg 2; change 900
    exact block22_09

theorem checks22_group01 (i : Fin 10) :
    checkedBlock 22 ((10 + i.val) * 100) = true := by
  rcases i with ⟨i, hi⟩
  have split : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases split with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · conv_lhs => arg 2; change 1000
    exact block22_10
  · conv_lhs => arg 2; change 1100
    exact block22_11
  · conv_lhs => arg 2; change 1200
    exact block22_12
  · conv_lhs => arg 2; change 1300
    exact block22_13
  · conv_lhs => arg 2; change 1400
    exact block22_14
  · conv_lhs => arg 2; change 1500
    exact block22_15
  · conv_lhs => arg 2; change 1600
    exact block22_16
  · conv_lhs => arg 2; change 1700
    exact block22_17
  · conv_lhs => arg 2; change 1800
    exact block22_18
  · conv_lhs => arg 2; change 1900
    exact block22_19

theorem checks22_group02 (i : Fin 10) :
    checkedBlock 22 ((20 + i.val) * 100) = true := by
  rcases i with ⟨i, hi⟩
  have split : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases split with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · conv_lhs => arg 2; change 2000
    exact block22_20
  · conv_lhs => arg 2; change 2100
    exact block22_21
  · conv_lhs => arg 2; change 2200
    exact block22_22
  · conv_lhs => arg 2; change 2300
    exact block22_23
  · conv_lhs => arg 2; change 2400
    exact block22_24
  · conv_lhs => arg 2; change 2500
    exact block22_25
  · conv_lhs => arg 2; change 2600
    exact block22_26
  · conv_lhs => arg 2; change 2700
    exact block22_27
  · conv_lhs => arg 2; change 2800
    exact block22_28
  · conv_lhs => arg 2; change 2900
    exact block22_29

theorem checks22_group03 (i : Fin 2) :
    checkedBlock 22 ((30 + i.val) * 100) = true := by
  rcases i with ⟨i, hi⟩
  have split : i = 0 ∨ i = 1 := by omega
  rcases split with rfl | rfl
  · conv_lhs => arg 2; change 3000
    exact block22_30
  · conv_lhs => arg 2; change 3100
    exact block22_31

theorem checks24_group00 (i : Fin 10) :
    checkedBlock 24 ((0 + i.val) * 100) = true := by
  rcases i with ⟨i, hi⟩
  have split : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases split with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · conv_lhs => arg 2; change 0
    exact block24_00
  · conv_lhs => arg 2; change 100
    exact block24_01
  · conv_lhs => arg 2; change 200
    exact block24_02
  · conv_lhs => arg 2; change 300
    exact block24_03
  · conv_lhs => arg 2; change 400
    exact block24_04
  · conv_lhs => arg 2; change 500
    exact block24_05
  · conv_lhs => arg 2; change 600
    exact block24_06
  · conv_lhs => arg 2; change 700
    exact block24_07
  · conv_lhs => arg 2; change 800
    exact block24_08
  · conv_lhs => arg 2; change 900
    exact block24_09

theorem checks24_group01 (i : Fin 10) :
    checkedBlock 24 ((10 + i.val) * 100) = true := by
  rcases i with ⟨i, hi⟩
  have split : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases split with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · conv_lhs => arg 2; change 1000
    exact block24_10
  · conv_lhs => arg 2; change 1100
    exact block24_11
  · conv_lhs => arg 2; change 1200
    exact block24_12
  · conv_lhs => arg 2; change 1300
    exact block24_13
  · conv_lhs => arg 2; change 1400
    exact block24_14
  · conv_lhs => arg 2; change 1500
    exact block24_15
  · conv_lhs => arg 2; change 1600
    exact block24_16
  · conv_lhs => arg 2; change 1700
    exact block24_17
  · conv_lhs => arg 2; change 1800
    exact block24_18
  · conv_lhs => arg 2; change 1900
    exact block24_19

theorem checks24_group02 (i : Fin 10) :
    checkedBlock 24 ((20 + i.val) * 100) = true := by
  rcases i with ⟨i, hi⟩
  have split : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases split with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · conv_lhs => arg 2; change 2000
    exact block24_20
  · conv_lhs => arg 2; change 2100
    exact block24_21
  · conv_lhs => arg 2; change 2200
    exact block24_22
  · conv_lhs => arg 2; change 2300
    exact block24_23
  · conv_lhs => arg 2; change 2400
    exact block24_24
  · conv_lhs => arg 2; change 2500
    exact block24_25
  · conv_lhs => arg 2; change 2600
    exact block24_26
  · conv_lhs => arg 2; change 2700
    exact block24_27
  · conv_lhs => arg 2; change 2800
    exact block24_28
  · conv_lhs => arg 2; change 2900
    exact block24_29

theorem checks24_group03 (i : Fin 10) :
    checkedBlock 24 ((30 + i.val) * 100) = true := by
  rcases i with ⟨i, hi⟩
  have split : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases split with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · conv_lhs => arg 2; change 3000
    exact block24_30
  · conv_lhs => arg 2; change 3100
    exact block24_31
  · conv_lhs => arg 2; change 3200
    exact block24_32
  · conv_lhs => arg 2; change 3300
    exact block24_33
  · conv_lhs => arg 2; change 3400
    exact block24_34
  · conv_lhs => arg 2; change 3500
    exact block24_35
  · conv_lhs => arg 2; change 3600
    exact block24_36
  · conv_lhs => arg 2; change 3700
    exact block24_37
  · conv_lhs => arg 2; change 3800
    exact block24_38
  · conv_lhs => arg 2; change 3900
    exact block24_39

theorem checks24_group04 (i : Fin 10) :
    checkedBlock 24 ((40 + i.val) * 100) = true := by
  rcases i with ⟨i, hi⟩
  have split : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases split with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · conv_lhs => arg 2; change 4000
    exact block24_40
  · conv_lhs => arg 2; change 4100
    exact block24_41
  · conv_lhs => arg 2; change 4200
    exact block24_42
  · conv_lhs => arg 2; change 4300
    exact block24_43
  · conv_lhs => arg 2; change 4400
    exact block24_44
  · conv_lhs => arg 2; change 4500
    exact block24_45
  · conv_lhs => arg 2; change 4600
    exact block24_46
  · conv_lhs => arg 2; change 4700
    exact block24_47
  · conv_lhs => arg 2; change 4800
    exact block24_48
  · conv_lhs => arg 2; change 4900
    exact block24_49

theorem checks24_group05 (i : Fin 10) :
    checkedBlock 24 ((50 + i.val) * 100) = true := by
  rcases i with ⟨i, hi⟩
  have split : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases split with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · conv_lhs => arg 2; change 5000
    exact block24_50
  · conv_lhs => arg 2; change 5100
    exact block24_51
  · conv_lhs => arg 2; change 5200
    exact block24_52
  · conv_lhs => arg 2; change 5300
    exact block24_53
  · conv_lhs => arg 2; change 5400
    exact block24_54
  · conv_lhs => arg 2; change 5500
    exact block24_55
  · conv_lhs => arg 2; change 5600
    exact block24_56
  · conv_lhs => arg 2; change 5700
    exact block24_57
  · conv_lhs => arg 2; change 5800
    exact block24_58
  · conv_lhs => arg 2; change 5900
    exact block24_59

theorem checks24_group06 (i : Fin 10) :
    checkedBlock 24 ((60 + i.val) * 100) = true := by
  rcases i with ⟨i, hi⟩
  have split : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases split with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · conv_lhs => arg 2; change 6000
    exact block24_60
  · conv_lhs => arg 2; change 6100
    exact block24_61
  · conv_lhs => arg 2; change 6200
    exact block24_62
  · conv_lhs => arg 2; change 6300
    exact block24_63
  · conv_lhs => arg 2; change 6400
    exact block24_64
  · conv_lhs => arg 2; change 6500
    exact block24_65
  · conv_lhs => arg 2; change 6600
    exact block24_66
  · conv_lhs => arg 2; change 6700
    exact block24_67
  · conv_lhs => arg 2; change 6800
    exact block24_68
  · conv_lhs => arg 2; change 6900
    exact block24_69

theorem checks24_group07 (i : Fin 10) :
    checkedBlock 24 ((70 + i.val) * 100) = true := by
  rcases i with ⟨i, hi⟩
  have split : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases split with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · conv_lhs => arg 2; change 7000
    exact block24_70
  · conv_lhs => arg 2; change 7100
    exact block24_71
  · conv_lhs => arg 2; change 7200
    exact block24_72
  · conv_lhs => arg 2; change 7300
    exact block24_73
  · conv_lhs => arg 2; change 7400
    exact block24_74
  · conv_lhs => arg 2; change 7500
    exact block24_75
  · conv_lhs => arg 2; change 7600
    exact block24_76
  · conv_lhs => arg 2; change 7700
    exact block24_77
  · conv_lhs => arg 2; change 7800
    exact block24_78
  · conv_lhs => arg 2; change 7900
    exact block24_79

theorem checks24_group08 (i : Fin 10) :
    checkedBlock 24 ((80 + i.val) * 100) = true :=
  fromTen (P := fun j => checkedBlock 24 (j * 100) = true) (a := 80)
    block24_80 block24_81 block24_82 block24_83 block24_84 block24_85 block24_86 block24_87 block24_88 block24_89 i

theorem checks24_group09 (i : Fin 10) :
    checkedBlock 24 ((90 + i.val) * 100) = true :=
  fromTen (P := fun j => checkedBlock 24 (j * 100) = true) (a := 90)
    block24_90 block24_91 block24_92 block24_93 block24_94 block24_95 block24_96 block24_97 block24_98 block24_99 i

theorem checks0 (i : Fin 1) :
    checkedBlock 0 (i.val * 100) = true := by
  simpa only [Nat.zero_add] using checks0_group00 i

theorem excluded0 : ¬ shallitSquare 0 :=
  excluded_of_blocks (digits := 1) (blocks := 1)
    (by decide) (by decide) checks0

theorem checks2 (i : Fin 1) :
    checkedBlock 2 (i.val * 100) = true := by
  simpa only [Nat.zero_add] using checks2_group00 i

theorem excluded2 : ¬ shallitSquare 2 :=
  excluded_of_blocks (digits := 1) (blocks := 1)
    (by decide) (by decide) checks2

theorem checks4 (i : Fin 1) :
    checkedBlock 4 (i.val * 100) = true := by
  simpa only [Nat.zero_add] using checks4_group00 i

theorem excluded4 : ¬ shallitSquare 4 :=
  excluded_of_blocks (digits := 2) (blocks := 1)
    (by decide) (by decide) checks4

theorem checks6 (i : Fin 1) :
    checkedBlock 6 (i.val * 100) = true := by
  simpa only [Nat.zero_add] using checks6_group00 i

theorem excluded6 : ¬ shallitSquare 6 :=
  excluded_of_blocks (digits := 2) (blocks := 1)
    (by decide) (by decide) checks6

theorem checks16 (i : Fin 4) :
    checkedBlock 16 (i.val * 100) = true := by
  simpa only [Nat.zero_add] using checks16_group00 i

theorem excluded16 : ¬ shallitSquare 16 :=
  excluded_of_blocks (digits := 5) (blocks := 4)
    (by decide) (by decide) checks16

theorem checks18 (i : Fin 10) :
    checkedBlock 18 (i.val * 100) = true := by
  simpa only [Nat.zero_add] using checks18_group00 i

theorem excluded18 : ¬ shallitSquare 18 :=
  excluded_of_blocks (digits := 6) (blocks := 10)
    (by decide) (by decide) checks18

theorem checks22 (i : Fin 32) :
    checkedBlock 22 (i.val * 100) = true := by
  rcases i with ⟨i, hi⟩
  have split : 0 ≤ i ∧ i < 10 ∨ 10 ≤ i ∧ i < 20 ∨ 20 ≤ i ∧ i < 30 ∨ 30 ≤ i ∧ i < 32 := by omega
  rcases split with h0 | h1 | h2 | h3
  · have idx : i - 0 < 10 := by omega
    have h := checks22_group00 ⟨i - 0, idx⟩
    change checkedBlock 22 ((0 + (i - 0)) * 100) = true at h
    simpa only [show 0 + (i - 0) = i by omega] using h
  · have idx : i - 10 < 10 := by omega
    have h := checks22_group01 ⟨i - 10, idx⟩
    change checkedBlock 22 ((10 + (i - 10)) * 100) = true at h
    simpa only [show 10 + (i - 10) = i by omega] using h
  · have idx : i - 20 < 10 := by omega
    have h := checks22_group02 ⟨i - 20, idx⟩
    change checkedBlock 22 ((20 + (i - 20)) * 100) = true at h
    simpa only [show 20 + (i - 20) = i by omega] using h
  · have idx : i - 30 < 2 := by omega
    have h := checks22_group03 ⟨i - 30, idx⟩
    change checkedBlock 22 ((30 + (i - 30)) * 100) = true at h
    simpa only [show 30 + (i - 30) = i by omega] using h

theorem excluded22 : ¬ shallitSquare 22 :=
  excluded_of_blocks (digits := 7) (blocks := 32)
    (by decide) (by decide) checks22

theorem checks24 (i : Fin 100) :
    checkedBlock 24 (i.val * 100) = true := by
  rcases i with ⟨i, hi⟩
  have split : 0 ≤ i ∧ i < 10 ∨ 10 ≤ i ∧ i < 20 ∨ 20 ≤ i ∧ i < 30 ∨ 30 ≤ i ∧ i < 40 ∨ 40 ≤ i ∧ i < 50 ∨ 50 ≤ i ∧ i < 60 ∨ 60 ≤ i ∧ i < 70 ∨ 70 ≤ i ∧ i < 80 ∨ 80 ≤ i ∧ i < 90 ∨ 90 ≤ i ∧ i < 100 := by omega
  rcases split with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · have idx : i - 0 < 10 := by omega
    have h := checks24_group00 ⟨i - 0, idx⟩
    change checkedBlock 24 ((0 + (i - 0)) * 100) = true at h
    simpa only [show 0 + (i - 0) = i by omega] using h
  · have idx : i - 10 < 10 := by omega
    have h := checks24_group01 ⟨i - 10, idx⟩
    change checkedBlock 24 ((10 + (i - 10)) * 100) = true at h
    simpa only [show 10 + (i - 10) = i by omega] using h
  · have idx : i - 20 < 10 := by omega
    have h := checks24_group02 ⟨i - 20, idx⟩
    change checkedBlock 24 ((20 + (i - 20)) * 100) = true at h
    simpa only [show 20 + (i - 20) = i by omega] using h
  · have idx : i - 30 < 10 := by omega
    have h := checks24_group03 ⟨i - 30, idx⟩
    change checkedBlock 24 ((30 + (i - 30)) * 100) = true at h
    simpa only [show 30 + (i - 30) = i by omega] using h
  · have idx : i - 40 < 10 := by omega
    have h := checks24_group04 ⟨i - 40, idx⟩
    change checkedBlock 24 ((40 + (i - 40)) * 100) = true at h
    simpa only [show 40 + (i - 40) = i by omega] using h
  · have idx : i - 50 < 10 := by omega
    have h := checks24_group05 ⟨i - 50, idx⟩
    change checkedBlock 24 ((50 + (i - 50)) * 100) = true at h
    simpa only [show 50 + (i - 50) = i by omega] using h
  · have idx : i - 60 < 10 := by omega
    have h := checks24_group06 ⟨i - 60, idx⟩
    change checkedBlock 24 ((60 + (i - 60)) * 100) = true at h
    simpa only [show 60 + (i - 60) = i by omega] using h
  · have idx : i - 70 < 10 := by omega
    have h := checks24_group07 ⟨i - 70, idx⟩
    change checkedBlock 24 ((70 + (i - 70)) * 100) = true at h
    simpa only [show 70 + (i - 70) = i by omega] using h
  · have idx : i - 80 < 10 := by omega
    have h := checks24_group08 ⟨i - 80, idx⟩
    change checkedBlock 24 ((80 + (i - 80)) * 100) = true at h
    simpa only [show 80 + (i - 80) = i by omega] using h
  · have idx : i - 90 < 10 := by omega
    have h := checks24_group09 ⟨i - 90, idx⟩
    change checkedBlock 24 ((90 + (i - 90)) * 100) = true at h
    simpa only [show 90 + (i - 90) = i by omega] using h

theorem excluded24 : ¬ shallitSquare 24 :=
  excluded_of_blocks (digits := 8) (blocks := 100)
    (by decide) (by decide) checks24

theorem excluded_of_mem {n : ℕ}
    (hn : n ∈ [0, 2, 4, 6, 16, 18, 22, 24]) : ¬ shallitSquare n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded0
  · exact excluded2
  · exact excluded4
  · exact excluded6
  · exact excluded16
  · exact excluded18
  · exact excluded22
  · exact excluded24

end ShallitMissingEven
