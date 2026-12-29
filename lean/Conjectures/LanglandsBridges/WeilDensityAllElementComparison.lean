import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.CharP.Algebra
import Conjectures.LanglandsBridges.WeilDensityAllElementComparison.Expansion

/- 刘济豪，liuxiv:2612.0205v1，定理 6.7，第 129 至 131 页。由密度一的好位比较推出每一韦伊元上的不变量相等和所有惯性核相等。 -/

section
noncomputable section
namespace WeilDensityComparison
open Filter
open scoped Topology Classical

variable {W G S : Type} [Group W] [Group G] [TopologicalSpace G]

abbrev atOne := nhdsWithin (1 : ℝ) (Set.Ioi 1)
def weight (q : ℕ) (d : S → ℕ) (t : ℝ) (v : S) := (q : ℝ) ^ (-(d v : ℝ) * t)
def lg (t : ℝ) := Real.log ((t - 1)⁻¹)
def series (q : ℕ) (d : S → ℕ) (T : Set S) (t : ℝ) :=
  ∑' v : S, if v ∈ T then weight q d t v else 0

theorem tendsto_lg : Tendsto lg atOne atTop := by
  have h : Tendsto (fun t : ℝ => t - 1) atOne (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have ht : Tendsto (fun t : ℝ => t) atOne (𝓝 1) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa only [sub_self] using ht.sub (tendsto_const_nhds (x := (1 : ℝ)))
    · have h₁ : ∀ᶠ t in atOne, 1 < t := eventually_mem_nhdsWithin
      exact h₁.mono fun _ ht => Set.mem_Ioi.mpr (sub_pos.mpr ht)
  exact Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h)

theorem weight_nonneg (q : ℕ) (d : S → ℕ) (t : ℝ) (v : S) :
    0 ≤ weight q d t v := Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem restricted_summable {q : ℕ} {d : S → ℕ} {t : ℝ}
    (h : Summable (weight q d t)) (T : Set S) :
    Summable (fun v : S => if v ∈ T then weight q d t v else 0) := by
  refine Summable.of_nonneg_of_le (fun v => ?_) (fun v => ?_) h
  · exact ite_nonneg (weight_nonneg q d t v) le_rfl
  · split
    · exact le_rfl
    · exact weight_nonneg q d t v

theorem series_le {q : ℕ} {d : S → ℕ} {T B : Set S} {N : ℕ}
    (hq : 1 < q) (hsum : ∀ t : ℝ, 1 < t → Summable (weight q d t))
    (hsmall : ∀ v ∈ T, v ∈ B → d v < N) {t : ℝ} (ht : 1 < t) :
    series q d T t ≤ series q d Bᶜ t +
      (q : ℝ) ^ (2 * (N : ℝ)) * ∑' v : S, weight q d 2 v := by
  let K := (q : ℝ) ^ (2 * (N : ℝ))
  have hK : 0 ≤ K := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
  have h₂ := hsum 2 one_lt_two
  have hb := restricted_summable (hsum t ht) Bᶜ
  unfold series
  rw [← h₂.tsum_mul_left K, ← hb.tsum_add (h₂.mul_left K)]
  apply Summable.tsum_le_tsum _ (restricted_summable (hsum t ht) T) (hb.add (h₂.mul_left K))
  intro v
  have hk : 0 ≤ K * weight q d 2 v := mul_nonneg hK (weight_nonneg _ _ _ _)
  by_cases hv : v ∈ T
  · rw [ite_eq_left hv]
    by_cases h : v ∈ B
    · rw [ite_eq_right (show v ∉ Bᶜ from fun h' => h' h), zero_add]
      have hn : (d v : ℝ) < N := by exact_mod_cast hsmall v hv h
      unfold K weight
      rw [← Real.rpow_add (zero_lt_one.trans hq')]
      apply Real.rpow_le_rpow_of_exponent_le hq'.le
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (d v)) (zero_lt_one.trans ht).le]
    · rw [ite_eq_left (show v ∈ Bᶜ from h)]
      exact le_add_of_nonneg_right hk
  · rw [ite_eq_right hv]
    apply add_nonneg _ hk
    split
    · exact weight_nonneg q d t v
    · exact le_rfl

theorem dense_degrees (q : ℕ) (i : W →* G) (d : S → ℕ) (φ : S → W) (B : Set S)
    (hq : 1 < q) (hsum : ∀ t : ℝ, 1 < t → Summable (weight q d t))
    (hcheb : ∀ O : Set G, IsOpen O → O.Nonempty →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in atOne,
        c * lg t ≤ series q d {v | ∃ w : W, i (w * φ v * w⁻¹) ∈ O} t)
    (hB : Tendsto (fun t => series q d Bᶜ t / lg t) atOne (𝓝 0))
    (O : Set G) (hO : IsOpen O) (ho : O.Nonempty) (N : ℕ) :
    ∃ v ∈ B, ∃ w : W, i (w * φ v * w⁻¹) ∈ O ∧ N ≤ d v := by
  obtain ⟨c, hc, hfreq⟩ := hcheb O hO ho
  let T := {v | ∃ w : W, i (w * φ v * w⁻¹) ∈ O}
  let L := (q : ℝ) ^ (2 * (N : ℝ)) * ∑' v : S, weight q d 2 v
  have hlim : Tendsto (fun t => series q d Bᶜ t / lg t + L / lg t) atOne (𝓝 0) := by
    simpa only [add_zero] using hB.add ((tendsto_const_nhds (x := L)).div_atTop tendsto_lg)
  have ht : ∀ᶠ t in atOne, 1 < t := eventually_mem_nhdsWithin
  obtain ⟨t, h₁, h₂, h₃, h₄⟩ := (ht.and ((tendsto_lg.eventually (eventually_gt_atTop 0)).and
    (hfreq.and (hlim.eventually (gt_mem_nhds hc))))).exists
  change series q d Bᶜ t / lg t + L / lg t < c at h₄
  rw [← add_div, div_lt_iff₀ h₂] at h₄
  by_contra h
  have hsmall : ∀ v ∈ T, v ∈ B → d v < N := by
    rintro v ⟨w, hw⟩ hv
    exact lt_of_not_ge fun he => h ⟨v, hv, w, hw, he⟩
  exact (not_lt_of_ge (h₃.trans (series_le hq hsum hsmall h₁))) h₄

end WeilDensityComparison
end
end

set_option maxHeartbeats 1000000 in
theorem Conjectures.LanglandsBridges.WeilDensityAllElementComparison : (by
  classical
  exact
    ∀ (l n q : ℕ) [Fact l.Prime] (k : Type) [NormedField k]
      [NormedAlgebra (Padic l) k] [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k]
      (W G S : Type) [Group W] [Group G] [TopologicalSpace W] [TopologicalSpace G]
      [IsTopologicalGroup W] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
      (i : W →* G) (deg : W →* Multiplicative ℤ) (d : S → ℕ)
      (φ : S → W) (I : S → Subgroup W) (U V B : Set S),
      let M := Matrix (Fin n) (Fin n) k
      let atOne := nhdsWithin (1 : ℝ) (Set.Ioi 1)
      let weight := fun (t : ℝ) (v : S) => (q : ℝ) ^ (-(d v : ℝ) * t)
      let log := fun t : ℝ => Real.log ((t-1)⁻¹)
      let series := fun (T : Set S) (t : ℝ) =>
        ∑' v : S, if v ∈ T then weight t v else 0
      (0 < n → 1 < q → ¬ l ∣ q → Continuous i → Function.Injective i →
       DenseRange i → Function.Surjective deg →
       IsOpen (deg.ker : Set W) → IsCompact (deg.ker : Set W) →
       (∀ (A : Type) [Group A] [Finite A] (f : W →* A),
         (IsOpen (f.ker : Set W) → ∃ h : G →* A, IsOpen (h.ker : Set G) ∧
            ∀ w, h (i w) = f w)) →
       (∀ v, 0 < d v ∧ deg (φ v) = Multiplicative.ofAdd (d v : ℤ)) →
       (∀ t : ℝ, (1 < t → Summable (weight t))) →
       (∀ O : Set G, (IsOpen O → O.Nonempty →
         ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in atOne,
           c * log t ≤ series {v | ∃ w : W, i (w * φ v * w⁻¹) ∈ O} t)) →
       B ⊆ U ∩ V →
       Filter.Tendsto (fun t => series Bᶜ t / log t) atOne (nhds 0) →
       ∀ (H : Subgroup Mˣ) (a b : W →* Mˣ),
         let reg := fun (f : MvPolynomial (Fin n × Fin n) k) (x : Mˣ) =>
           MvPolynomial.eval (fun j => x.val j.1 j.2) f
         let agree := fun w : W =>
           ∀ f : MvPolynomial (Fin n × Fin n) k,
             ((∀ (h : ↥H) (x : Mˣ), reg f (h.val * x * h.val⁻¹) = reg f x) →
              reg f (a w) = reg f (b w))
         let stable := fun (r : W →* Mˣ) (T : Submodule k (Fin n → k)) =>
           ∀ w v, (v ∈ T → (r w).val.mulVec v ∈ T)
         let label := fun (r : W →* Mˣ) (L : Set S) =>
           (∀ i j, Continuous (fun w => (r w).val i j)) ∧
           (∃ K : Subalgebra (Padic l) k, FiniteDimensional (Padic l) ↥K ∧
             ∀ w i j, (r w).val i j ∈ K) ∧
           (∀ T, (stable r T → ∃ P, stable r P ∧ IsCompl T P)) ∧
           (∀ w g, (w ∈ H ↔ r g * w * (r g)⁻¹ ∈ H)) ∧
           (∀ v ∈ L, I v ≤ r.ker)
         (label a U → label b V → (∀ w, a w * (b w)⁻¹ ∈ H) →
          (∀ v ∈ B, agree (φ v)) →
          (∀ w, agree w) ∧ (∀ v ∈ U ∩ V, agree (φ v)) ∧
          a.ker = b.ker ∧ (∀ v : S, I v ⊓ a.ker = I v ⊓ b.ker)))) := by
  classical
  intro l n q _ k _ _ _ _ W G S _ _ _ _ _ _ _ _ i deg d φ I U V B
    M atOne weight log series _hn hq _hlq _hi _hinj hdense hsur ho hk hlift
    hφ hsum hcheb _hsub hB H a b reg agree stable label ha hb hab hagree
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap (Padic l) k).injective
  obtain ⟨z,hz⟩ := hsur (Multiplicative.ofAdd (1 : ℤ))
  have hz1 : WeilDensityComparison.degree deg z = 1 := by rw [WeilDensityComparison.degree,hz]; rfl
  have hpow : WeilDensityComparison.PowerExtension k i deg := WeilDensityComparison.power_extension (l := l) i hdense hlift deg ho
  have hpoly (r : W →* Mˣ) (L : Set S) (hr : label r L)
      (F : MvPolynomial (Fin n × Fin n) k) :
      WeilDensityComparison.Expansion i deg (fun w => reg F (r w)) := by
    exact WeilDensityComparison.expansion_eval (i := i) (d := deg) (fun (w : W) (j : Fin n × Fin n) => (r w).val j.1 j.2) F (fun j =>
      WeilDensityComparison.all_entries (n := n) (l := l) i hdense hlift deg ho hk z hz1 r hr.1 hr.2.2.1 j.1 j.2)
  have hall (w : W) : WeilDensityComparison.agree (n := n) H a b w := by
    intro F hF
    apply sub_eq_zero.mp
    refine ((hpoly a U ha F).sub (hpoly b V hb F)).vanish hpow ?_ w
    intro O hO ho' N
    obtain ⟨v,hv,g,hg,hle⟩ := WeilDensityComparison.dense_degrees q i d φ B hq hsum hcheb hB O hO ho' N
    refine ⟨g * φ v * g⁻¹,hg,?_,sub_eq_zero.mpr
      (WeilDensityComparison.agree_conj H a b ha.2.2.2.1 hab g (φ v) (hagree v hv) F hF)⟩
    have he : deg (g * φ v * g⁻¹) = deg (φ v) := by
      rw [map_mul, map_mul, map_inv, mul_comm (deg g), mul_inv_cancel_right]
    rw [WeilDensityComparison.degree, he, (hφ v).2]
    exact Int.ofNat_le.mpr hle
  have hker := WeilDensityComparison.kernel_eq (n := n) a b ha.2.2.1 hb.2.2.1 (fun w => WeilDensityComparison.agree_trace H a b w (hall w))
  exact ⟨hall, fun v _ => hall (φ v), hker, fun v => by rw [hker]⟩
