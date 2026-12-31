/-
Original full finite Shallit table draft by wanghuan-520, topic issue2,
https://github.com/lean4human/L4H-20261230-210505-372E-ShallitSquareRearrangementTable/issues/2
CC BY4.0. Original witnesses attributed to Jeffrey Shallit, Robert Israel
and Chai Wah Wu in OEIS A337252 revision49. Adaptation and real local
verification: Codex gpt-6.1-sol root,2026-12-31. The exact admitted target
and all quantifiers are retained; compiler budgets stay at defaults.
-/
import Target
import Mathlib.Data.Nat.Digits.Div


theorem ShallitEven.sumEq {l l' : List Nat} (h : l.Perm l') : l.sum = l'.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem ShallitEven.squareModThree : ∀ t : Nat, t ^ 2 % 3 ≠ 2 := by
  intro t
  rw [Nat.pow_mod]
  have ht : t % 3 < 3 := Nat.mod_lt _ (by decide)
  have ht' : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases ht' with h | h | h <;> rw [h] <;> decide

theorem ShallitEven.oddPower (k : Nat) : (2 : Nat) ^ (2 * k + 1) % 3 = 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2*k+1)+2 by omega, Nat.pow_add, Nat.mul_mod, ih]

theorem ShallitEven.evenOfResidues {n t : Nat} (h : (2 : Nat)^n % 3 = t^2 % 3) : 2 ∣ n := by
  by_cases he : n % 2 = 0
  · exact Nat.dvd_of_mod_eq_zero he
  · have hn : n = 2 * (n/2) + 1 := by omega
    have hpow := ShallitEven.oddPower (n/2)
    rw [← hn] at hpow
    exact False.elim (ShallitEven.squareModThree t (h.symm.trans hpow))

theorem ShallitEven.admissible_even (n : ℕ) (h : shallitSquare n) : 2 ∣ n := by
  rcases h with ⟨t, _, _, hperm⟩
  apply ShallitEven.evenOfResidues (t := t)
  have hsum := ShallitEven.sumEq hperm
  have h1 := Nat.modEq_three_digits_sum (2 ^ n)
  have h2 := Nat.modEq_three_digits_sum (t ^ 2)
  change 2 ^ n % 3 = (Nat.digits 10 (2 ^ n)).sum % 3 at h1
  change t ^ 2 % 3 = (Nat.digits 10 (t ^ 2)).sum % 3 at h2
  rw [h1, h2, hsum]

