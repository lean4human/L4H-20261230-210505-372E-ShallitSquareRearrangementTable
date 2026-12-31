/-
Finite coverage split for the exact admitted Shallit exponent table.
Adapted from wanghuan-520's CC BY4.0 topic issue2 draft by
Codex gpt-6.1-sol root,2026-12-31. This proves only the exact list
partition used by the complete finite target, with default budgets.
-/
import Target

namespace ShallitCoverage

theorem listed_or_excluded (n : Fin 151) :
    2 ∣ n.val → n.val ∈ shallitExponents ∨
      n.val ∈ ([0, 2, 4, 6, 16, 18, 22, 24] : List ℕ) := by
  have table : ∀ i : Fin 151, 2 ∣ i.val → i.val ∈ shallitExponents ∨
      i.val ∈ ([0, 2, 4, 6, 16, 18, 22, 24] : List ℕ) := by
    decide +kernel
  exact table n

end ShallitCoverage

