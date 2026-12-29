import Mathlib

/-!
Generalizes the scaling and connected continuation in our local
DividerRank.lean to continuous statistics separating power vectors.
The reading ease statistic is a special case.
-/

open Filter Topology
namespace Flesch

theorem scaled {f : ℂ → ℂ} {z : ℂ} {n : ℕ} {g : ℂ → ℂ}
    (h : f =ᶠ[𝓝 z] fun w => (w-z)^n * g w) (hg : ContinuousAt g z)
    (c : ℝ) (hc : 0 < c) :
    Tendsto (fun r : ℝ => ‖f (z + ↑(c*r))‖ / r^n)
      (𝓝[>] 0) (𝓝 (c^n * ‖g z‖)) := by
  have lim : Tendsto (fun r : ℝ => z + ↑(c*r)) (𝓝[>] 0) (𝓝 z) := by
    have cont : Continuous (fun r : ℝ => z + ↑(c*r)) := by fun_prop
    simpa using (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  apply ((hg.tendsto.comp lim).norm.const_mul (c^n)).congr'
  filter_upwards [lim.eventually h, self_mem_nhdsWithin] with r hr hp
  change 0 < r at hp
  change c^n * ‖g (z + ↑(c*r))‖ = _
  rw [hr, norm_mul, norm_pow, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos hc hp), mul_pow]
  field_simp


/-- Positive two-scale norm ratios cancel both the local unit and the step. -/
theorem ratio {f : ℂ → ℂ} {z : ℂ} {n : ℕ} {g : ℂ → ℂ}
    (h : f =ᶠ[𝓝 z] fun w => (w-z)^n * g w) (hg : ContinuousAt g z) (h0 : g z ≠ 0)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun r : ℝ => ‖f (z + ↑(a*r))‖ / ‖f (z + ↑(b*r))‖)
      (𝓝[>] 0) (𝓝 ((a/b)^n)) := by
  have hn := norm_ne_zero_iff.mpr h0
  have hl := (scaled h hg a ha).div (scaled h hg b hb) (mul_ne_zero (pow_ne_zero n hb.ne') hn)
  rw [mul_div_mul_right _ _ hn, ← div_pow] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  exact div_div_div_cancel_right₀ (pow_ne_zero n hr.ne') _ _

/-- A continuous statistic of any family of ratios recovers the order if it
separates their power vectors. This includes finite affine combinations with
arbitrary signs. Continuity is needed only at the power vectors. -/
theorem order {ι : Type*} {f : ℂ → ℂ} {z : ℂ} {k : ℕ}
    (hf : AnalyticAt ℂ f z) (hn : ∀ᶠ w in 𝓝[≠] z, f w ≠ 0)
    (a b : ι → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (score : (ι → ℝ) → ℝ)
    (hc : ∀ n : ℕ, ContinuousAt score (fun i => (a i / b i)^n))
    (hs : Function.Injective (fun n : ℕ => score (fun i => (a i / b i)^n)))
    (hl : Tendsto (fun r : ℝ => score (fun i =>
      ‖f (z + ↑(a i*r))‖ / ‖f (z + ↑(b i*r))‖)) (𝓝[>] 0)
      (𝓝 (score (fun i => (a i / b i)^k)))) :
    meromorphicOrderAt f z = (k : ℤ) := by
  have htop : analyticOrderAt f z ≠ ⊤ := by
    intro h
    obtain ⟨w, hw, hw'⟩ := (hn.and
      ((analyticOrderAt_eq_top.mp h).filter_mono nhdsWithin_le_nhds)).exists
    exact hw hw'
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp htop
  obtain ⟨g, hg, h0, h⟩ := hf.analyticOrderAt_eq_natCast.mp hm.symm
  have ht : Tendsto (fun r : ℝ => fun i =>
      ‖f (z + ↑(a i*r))‖ / ‖f (z + ↑(b i*r))‖)
      (𝓝[>] 0) (𝓝 (fun i => (a i / b i)^m)) :=
    tendsto_pi_nhds.mpr fun i => ratio h hg.continuousAt h0 _ _ (ha i) (hb i)
  have he : m = k := hs (tendsto_nhds_unique ((hc m).tendsto.comp ht) hl)
  rw [hf.meromorphicOrderAt_eq, ← hm, he]
  simp

theorem adjacent {f : ℂ → ℂ} {z : ℂ} {k : ℕ}
    (hf : AnalyticAt ℂ f z) (hn : ∀ᶠ w in 𝓝[≠] z, f w ≠ 0)
    (score : ℝ → ℝ → ℝ)
    (hc : Continuous (fun x : Bool → ℝ => score (x false) (x true)))
    (hs : Function.Injective (fun n : ℕ => score (2^n) ((3/2)^n)))
    (hl : Tendsto (fun r : ℝ => score
      (‖f (z + ↑(2*r))‖ / ‖f (z + ↑r)‖)
      (‖f (z + ↑(3*r))‖ / ‖f (z + ↑(2*r))‖))
      (𝓝[>] 0) (𝓝 (score (2^k) ((3/2)^k)))) :
    meromorphicOrderAt f z = (k : ℤ) := by
  refine order hf hn (fun i : Bool => if i then 3 else 2)
    (fun i => if i then 2 else 1) (by intro i; cases i <;> norm_num)
    (by intro i; cases i <;> norm_num) (fun x => score (x false) (x true))
    (fun _ => hc.continuousAt) ?_ ?_
  · simpa using hs
  · simpa using hl

/-- Agreement of punctured germs propagates along a connected subset.
There is no requirement that the subset have interior. -/
theorem propagate {F G : ℂ → ℂ} {U : Set ℂ} (c : IsPreconnected U)
    (hF : MeromorphicOn F U) (hG : MeromorphicOn G U)
    {x y : ℂ} (hx : x ∈ U) (hy : y ∈ U) (q : F =ᶠ[𝓝[≠] x] G) :
    F =ᶠ[𝓝[≠] y] G := by
  have z : meromorphicOrderAt (F-G) x = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr (q.mono fun _ he => sub_eq_zero.mpr he)
  exact (meromorphicOrderAt_eq_top_iff.mp
    ((hF.sub hG).meromorphicOrderAt_eq_top_of_isPreconnected c hx hy z)).mono
    (fun _ he => sub_eq_zero.mp he)

end Flesch

theorem Conjectures.CenterManuscripts.RankWeakFromConnectedFleschReadingEaseLimit : (((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ s : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, L s ≠ 0) ∧ AnalyticAt ℂ L 1 ∧ Filter.Tendsto (fun r : ℝ => (206835 : ℝ) / 1000 - (1015 : ℝ) / 1000 * (‖L (1 + ((2 * r : ℝ) : ℂ))‖ / ‖L (1 + ((r : ℝ) : ℂ))‖) - (846 : ℝ) / 10 * (‖L (1 + ((3 * r : ℝ) : ℂ))‖ / ‖L (1 + ((2 * r : ℝ) : ℂ))‖)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ((206835 : ℝ) / 1000 - (1015 : ℝ) / 1000 * (2 : ℝ) ^ (Module.finrank ℤ E.toAffine.Point) - (846 : ℝ) / 10 * ((3 : ℝ) / 2) ^ (Module.finrank ℤ E.toAffine.Point))) ∧ ∃ L' : ℂ → ℂ, Meromorphic L' ∧ ∀ s : ℂ, 3 / 2 < s.re → L' s = E.LSeries s) → ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point)) := by
  intro hp E _
  obtain ⟨L, U, ho, hc, h1, ⟨z, hz, hr⟩, hL, eq, hn, ha, hlim, G, hG, he⟩ := hp E
  refine ⟨G, ⟨hG, he⟩, ?_⟩
  have eq' : G =ᶠ[𝓝[≠] z] L := by
    have reach : ∀ᶠ s : ℂ in 𝓝 z, 3/2 < s.re :=
      Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hr)
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [ho.mem_nhds hz, reach] with s hs hs'
    exact (he s hs').trans (eq s hs hs').symm
  rw [meromorphicOrderAt_congr (Flesch.propagate hc hG.meromorphicOn hL hz h1 eq')]
  refine Flesch.adjacent ha hn (fun x y => 206835/1000 - 1015/1000*x - 846/10*y)
    (by fun_prop) ?_ hlim
  have hm : StrictAnti (fun n : ℕ =>
      (206835 : ℝ)/1000 - 1015/1000 * 2^n - 846/10 * (3/2)^n) := by
    intro m n h
    have h2 := pow_lt_pow_right₀ (show (1 : ℝ) < 2 by norm_num) h
    have h3 := pow_lt_pow_right₀ (show (1 : ℝ) < 3/2 by norm_num) h
    dsimp
    linarith
  exact hm.injective
