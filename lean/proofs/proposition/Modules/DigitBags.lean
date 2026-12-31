/-
Original full finite Shallit table draft by wanghuan-520, topic issue2,
https://github.com/lean4human/L4H-20261230-210505-372E-ShallitSquareRearrangementTable/issues/2
CC BY4.0. Original witnesses attributed to Jeffrey Shallit, Robert Israel
and Chai Wah Wu in OEIS A337252 revision49. Adaptation and real local
verification: Codex gpt-6.1-sol root,2026-12-31. The exact admitted target
and all quantifiers are retained; compiler budgets stay at defaults.
-/
import Target

namespace ShallitMissingEven

def bag (n : ℕ) : ℕ :=
  ((Nat.digits 10 n).map (fun d => 16 ^ d)).sum

theorem sum_eq_of_perm {xs ys : List ℕ} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap x y l => exact Nat.add_left_comm y x l.sum
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem bag_eq_of_perm {x y : ℕ}
    (h : List.Perm (Nat.digits 10 x) (Nat.digits 10 y)) : bag x = bag y :=
  sum_eq_of_perm (h.map (fun d => 16 ^ d))

def checkedBlock (n start : ℕ) : Bool :=
  (List.range' start 100).all fun t => decide (bag (t ^ 2) = bag (2 ^ n) → t = 2 ^ (n / 2))

theorem root_eq_of_blocks {n blocks t : ℕ}
    (checks : ∀ i : Fin blocks, checkedBlock n (i.val * 100) = true)
    (bound : t < blocks * 100) (same : bag (t ^ 2) = bag (2 ^ n)) :
    t = 2 ^ (n / 2) := by
  have quotient : t / 100 < blocks := by omega
  let i : Fin blocks := ⟨t / 100, quotient⟩
  have member : t ∈ List.range' (i.val * 100) 100 := by
    apply List.mem_range'.mpr
    refine ⟨t % 100, Nat.mod_lt t (by decide), ?_⟩
    change t = (t / 100) * 100 + 1 * (t % 100)
    have identity := Nat.mod_add_div t 100
    omega
  have check := List.all_eq_true.mp (checks i) t member
  exact (of_decide_eq_true check) same

theorem excluded_of_blocks {n digits blocks : ℕ}
    (hlen : (Nat.digits 10 (2 ^ n)).length = digits)
    (hbound : 10 ^ digits ≤ (blocks * 100) ^ 2)
    (checks : ∀ i : Fin blocks, checkedBlock n (i.val * 100) = true) :
    ¬ shallitSquare n := by
  rintro ⟨t, _positive, notPower, perm⟩
  have squareBound : t ^ 2 < 10 ^ digits := by
    have raw := Nat.lt_base_pow_length_digits (b := 10) (m := t ^ 2) (by decide)
    rwa [← perm.length_eq, hlen] at raw
  have bound : t < blocks * 100 := by
    by_contra contrary
    have ge : blocks * 100 ≤ t := by omega
    exact (not_lt_of_ge (hbound.trans (Nat.pow_le_pow_left ge 2)) squareBound)
  have only := root_eq_of_blocks checks bound (bag_eq_of_perm perm).symm
  exact notPower ⟨n / 2, only⟩

end ShallitMissingEven

