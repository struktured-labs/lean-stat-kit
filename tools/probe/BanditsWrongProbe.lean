/- NEGATIVE PROBE (must FAIL to compile): wrong bandit / online-learning claims.
   True: pseudo-regret is nonnegative when `N ≥ 0`; Hoeffding's lemma has variance proxy `s²/8`
   (on `Bern(1/2)` at `s = 4`, `log((1 + e⁴)/2) ≈ 3.33 > 2 + 16/16`); the UCB1 cap is `4c/Δ²`
   (attained up to rounding, e.g. `c = 1, Δ = 1, n = 4`); Hedge has positive regret on
   adversarial losses; the tuned `K = 2, T = 4` bound `√(2 log 2) ≈ 1.18` exceeds 1.
   Each claim below is intentionally false. -/
import StatKit.Bandits
open StatKit.InformationTheory StatKit.Bandits

/-- Negative pseudo-regret with nonnegative pull counts (false: `regret_nonneg`). -/
theorem wrong_negative_regret {K : ℕ} {μ N : Fin K → ℝ} {aStar : Fin K} {T : ℝ}
    (hN : ∀ a, 0 ≤ N a) (hT : ∑ a, N a = T) (h : ∀ a, μ a ≤ μ aStar) :
    T * μ aStar - ∑ a, N a * μ a < 0 := by
  have := regret_nonneg hN hT h
  linarith

/-- Hoeffding with `s²/16` on `Bern(1/2)`, `s = 4` (false: `log((1+e⁴)/2) > 3`). -/
theorem wrong_hoeffding_sixteen :
    Real.log (∑ a, (![1 / 2, 1 / 2] : Fin 2 → ℝ) a * Real.exp (4 * (![0, 1] : Fin 2 → ℝ) a)) ≤
      4 * (∑ a, (![1 / 2, 1 / 2] : Fin 2 → ℝ) a * (![0, 1] : Fin 2 → ℝ) a) + 4 ^ 2 / 16 := by
  have := hoeffding_mgf (p := ![1 / 2, 1 / 2]) (f := ![0, 1])
    ⟨fun a => by fin_cases a <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩
    (fun a => by fin_cases a <;> norm_num) 4
  simp only [Fin.sum_univ_two] at this ⊢
  norm_num at this ⊢
  linarith

/-- UCB cap `c/Δ²` instead of `4c/Δ²` (false: `c = 1, Δ = 1, n = 4` meets every hypothesis). -/
theorem wrong_ucb_cap {c n nS muHat muHatS mu muS : ℝ} (hc : 0 ≤ c) (hn : 0 < n)
    (hgap : 0 < muS - mu)
    (hidx : muHatS + ucbRadius c nS ≤ muHat + ucbRadius c n)
    (ha : |muHat - mu| ≤ ucbRadius c n) (hs : |muHatS - muS| ≤ ucbRadius c nS) :
    n ≤ c / (muS - mu) ^ 2 := by
  have := ucb_pull_cap hc hn hgap hidx ha hs
  have : 0 ≤ c / (muS - mu) ^ 2 := by positivity
  linarith

/-- Hedge never has positive regret (false: `K = 2, T = 1`, losses `(1, 0)`, uniform first round
gives expected loss `1/2` vs `0` for arm 1). -/
theorem wrong_hedge_no_regret {K T : ℕ} [NeZero K] {ℓ : Fin T → Fin K → ℝ}
    (hℓ : ∀ t a, 0 ≤ ℓ t a ∧ ℓ t a ≤ 1) {η : ℝ} (hη : 0 < η) (aStar : Fin K) :
    ∑ t : Fin T, (∑ a, hedgeProb ℓ η t a * ℓ t a) - ∑ t : Fin T, ℓ t aStar ≤ 0 := by
  have := hedge_regret hℓ hη aStar
  have : 0 ≤ Real.log K / η + η * T / 8 := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne K)
    have := Real.log_nonneg this
    positivity
  linarith

/-- Tuned 2-arm, 4-round Hedge bound below 1 (false: `2 log 2 ≈ 1.386 > 1`). -/
theorem wrong_hedge_numeric : Real.sqrt (2 * Real.log 2) < 1 := by
  have := ex_hedge_two_arms_numeric
  have := Real.log_two_gt_d9
  rw [Real.sqrt_lt' (by norm_num)]
  linarith
