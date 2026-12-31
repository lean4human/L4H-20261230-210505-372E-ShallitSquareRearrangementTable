/-
Complete frozen finite classification from the CC BY4.0 draft posted by
wanghuan-520 in this topic's issue2. Original OEIS witnesses are due to
Jeffrey Shallit, Robert Israel and Chai Wah Wu. Codex gpt-6.1-sol root
adapted the default-budget checks and connected the exact target;
balanced_prefreeze supplied the partitioned negative certificates.
-/
import Target
import TableParity
import TableWitnesses
import TableCoverage
import MissingEven

theorem wishpool_solution : wishpool_target_prop := by
  intro n bound
  constructor
  · intro witness
    have even := ShallitEven.admissible_even n witness
    rcases ShallitCoverage.listed_or_excluded ⟨n, by omega⟩ even with listed | missing
    · exact listed
    · exact False.elim (ShallitMissingEven.excluded_of_mem missing witness)
  · exact ShallitWitnesses.admissible_of_mem
