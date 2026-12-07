/- NEGATIVE PROBE (must FAIL the audit): a planted sorry in a validity-style claim.
   Expected: `lean` reports "declaration uses sorry" and `#print axioms` lists sorryAx,
   so tools/check_axioms.py exits non-zero. -/
import StatKit.PermValidity
open StatKit.PermValidity
theorem planted_bad_validity : (1 : ℚ) = 2 := by sorry
#print axioms planted_bad_validity
-- Also a genuinely false claim (no invariance, wrong direction) must be rejected by the kernel:
-- theorem bogus : ∀ (P : Bool → ℚ), ∑ x, P x ≤ 0 := by intro P; simp
