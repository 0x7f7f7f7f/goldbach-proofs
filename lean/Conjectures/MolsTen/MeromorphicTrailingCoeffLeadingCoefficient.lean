import Mathlib
open scoped Classical
open Filter
open scoped Topology

theorem Conjectures.MolsTen.MeromorphicTrailingCoeffLeadingCoefficient : ∀ (𝕜 : Type) [NontriviallyNormedField 𝕜] [CharZero 𝕜] [CompleteSpace 𝕜] (f : 𝕜 → 𝕜) (x : 𝕜) (n : ℕ), (AnalyticAt 𝕜 f x → analyticOrderAt f x = n → meromorphicTrailingCoeffAt f x = iteratedDeriv n f x / n.factorial) ∧ (MeromorphicAt f x → meromorphicOrderAt f x = n → Filter.Tendsto (fun z => f z / (z - x) ^ n) (nhdsWithin x {x}ᶜ) (nhds (meromorphicTrailingCoeffAt f x))) := by
  intro 𝕜 _ _ _ f x n
  have hderiv : ∀ (g : 𝕜 → 𝕜) (m : ℕ), AnalyticAt 𝕜 g x →
      Filter.EventuallyEq (nhds x) f (fun z => (z - x) ^ m • g z) →
      iteratedDeriv m f x = (m.factorial : 𝕜) • g x := by
    intro g m hg h
    induction m generalizing f g with
    | zero => simpa using h.eq_of_nhds
    | succ m ih =>
      have ha : AnalyticAt 𝕜 (fun z => (z - x) • deriv g z + (m.succ : 𝕜) • g z) x :=
        ((analyticAt_id.sub analyticAt_const).smul hg.deriv).add (AnalyticAt.const_smul (c := (m.succ : 𝕜)) hg)
      have he : deriv f =ᶠ[𝓝 x] fun z =>
          (z - x) ^ m • ((z - x) • deriv g z + (m.succ : 𝕜) • g z) := by
        filter_upwards [hg.eventually_analyticAt, h.eventually_nhds] with z hz he
        have hd := (((hasDerivAt_id z).sub_const x).pow m.succ).smul hz.differentiableAt.hasDerivAt
        rw [(hd.congr_of_eventuallyEq he).deriv]
        simp only [Pi.pow_apply, id_eq, pow_succ, Nat.succ_sub_one, mul_one, smul_add, smul_smul,
          mul_comm (m.succ : 𝕜)]
      rw [iteratedDeriv_succ', ih _ _ ha he, sub_self, zero_smul, zero_add, smul_smul,
        Nat.factorial_succ, Nat.cast_mul, mul_comm]
  constructor
  · intro hf hn
    have hmain : iteratedDeriv n f x = (n.factorial : 𝕜) • meromorphicTrailingCoeffAt f x := by
      obtain ⟨g, hg, h0, h⟩ := hf.analyticOrderAt_eq_natCast.mp hn
      rw [hg.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE (n := n) h0
        (by simpa only [Filter.EventuallyEq, zpow_natCast] using h.filter_mono nhdsWithin_le_nhds)]
      exact hderiv g n hg h
    rw [hmain, smul_eq_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]
  · intro hf hn
    refine hf.tendsto_nhds_meromorphicTrailingCoeffAt.congr fun z => ?_
    simp only [hn, WithTop.untop₀_natCast, Pi.smul_apply', Pi.inv_apply, Pi.pow_apply, zpow_neg,
      zpow_natCast, smul_eq_mul, div_eq_inv_mul]
