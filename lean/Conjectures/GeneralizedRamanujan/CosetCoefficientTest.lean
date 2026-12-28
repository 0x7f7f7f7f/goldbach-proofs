import Mathlib
import Conjectures.GeneralizedRamanujan.DiagonalCoefficientTest

section

namespace DG
open ResearchSupport.Defs.Ramanujan

theorem subgroup {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : G →* Module.End ℂ V)
    (H : Subgroup G) (ho : IsOpen (H : Set G)) (hk : IsCompact (H : Set G))
    (hs : ∀ x, SmoothVector π x) (x : V) (c : G ⧸ Subgroup.center G → ℝ)
    (hd : Descends π x x c) : ∃ K : Subgroup (G ⧸ Subgroup.center G),
    IsOpen (K : Set (G ⧸ Subgroup.center G)) ∧ IsCompact (K : Set (G ⧸ Subgroup.center G)) ∧
    ∀ g, ∀ k ∈ K, c (g*k) = c g := by
  let L : Subgroup G :=
    { carrier := {g | g ∈ H ∧ π g x = x}
      one_mem' := ⟨H.one_mem,by simp⟩
      mul_mem' := by
        intro g h hg hh
        exact ⟨H.mul_mem hg.1 hh.1, by rw [map_mul,mul_apply_eq_comp,hh.2,hg.2]⟩
      inv_mem' := by
        intro g hg
        refine ⟨H.inv_mem hg.1,?_⟩
        calc π g⁻¹ x = π g⁻¹ (π g x) := by rw [hg.2]
             _ = x := by rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel]; simp }
  have hl : IsOpen (L : Set G) := ho.inter (hs x)
  have hkl := hk.of_isClosed_subset (L.isClosed_of_isOpen hl) (fun _ h => h.1)
  let q := QuotientGroup.mk' (Subgroup.center G)
  have hq : Continuous q := QuotientGroup.continuous_mk
  have hqo : IsOpenMap q := QuotientGroup.isOpenMap_coe
  refine ⟨L.map q,hqo _ hl,hkl.image hq,?_⟩
  intro g k hk'
  obtain ⟨t,rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨a,ha,rfl⟩ := hk'
  change c (QuotientGroup.mk t * QuotientGroup.mk a) = c (QuotientGroup.mk t)
  rw [← QuotientGroup.mk_mul, hd, hd, map_mul,mul_apply_eq_comp,ha.2]

end DG
end

section

namespace DG
open MeasureTheory Set

theorem coset {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [LocallyCompactSpace Q] [SecondCountableTopology Q] [MeasurableSpace Q] [BorelSpace Q]
    (K : Subgroup Q) (ho : IsOpen (K : Set Q)) (hk : IsCompact (K : Set Q))
    (c : Q → ℝ) (hc : Continuous c) (he : ∀ g, ∀ k ∈ K, c (g*k) = c g)
    (μ : Measure Q) [μ.IsHaarMeasure] [μ.InnerRegular] (p : ℝ) (hp : 0 < p) :
    MemLp c (ENNReal.ofReal p) μ ↔ ∃ C : ENNReal, C < ⊤ ∧ ∀ S : Finset (Q ⧸ K),
      ∑ q ∈ S, eNorm (c (Quotient.out q)) ^ p ≤ C := by
  classical
  let D := fun q : Q ⧸ K => {x : Q | (x : Q ⧸ K) = q}
  have hpre (q : Q ⧸ K) : D q = (fun x => q.out⁻¹ * x) ⁻¹' (K : Set Q) := by
    ext x
    change ((x : Q ⧸ K) = q) ↔ q.out⁻¹ * x ∈ K
    rw [← QuotientGroup.eq, show (q.out : Q ⧸ K) = q from q.out_eq, eq_comm]
  have hop (q) : IsOpen (D q) := by
    rw [hpre]
    exact ho.preimage (continuous_const.mul continuous_id)
  have hd : Pairwise (Function.onFun Disjoint D) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (Eq.trans (Eq.symm hi) hj)
  have : Countable (Q ⧸ K) := hd.countable_of_isOpen_disjoint hop fun q => ⟨q.out,q.out_eq⟩
  have hu : (⋃ q, D q) = univ :=
    univ_subset_iff.mp fun x _ => mem_iUnion.mpr ⟨(x : Q ⧸ K),rfl⟩
  have hmk : 0 < μ (K : Set Q) := ho.measure_pos μ ⟨1,K.one_mem⟩
  have hm : μ (K : Set Q) < ⊤ := hk.measure_lt_top
  let f := fun x => eNorm (c x) ^ p
  have hfix (q : Q ⧸ K) : (∫⁻ x in D q, f x ∂μ) = f q.out * μ (K : Set Q) := by
    have hcq : Set.EqOn f (fun _ => f q.out) (D q) := by
      intro x hx
      rw [hpre] at hx
      have hh := he q.out (q.out⁻¹ * x) hx
      rw [mul_inv_cancel_left] at hh
      simp only [f,hh]
    rw [setLIntegral_congr_fun (hop q).measurableSet hcq, setLIntegral_const, hpre,
      measure_preimage_mul]
  have hsum : (∫⁻ x, f x ∂μ) = (∑' q : Q ⧸ K, f q.out) * μ (K : Set Q) := by
    have hh := lintegral_iUnion (μ:=μ) (s:=D) (fun i => (hop i).measurableSet) hd f
    rw [hu,Measure.restrict_univ] at hh
    rw [hh,← ENNReal.tsum_mul_right]
    exact tsum_congr hfix
  rw [memLp_iff,eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hc.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  change (∫⁻ x, f x ∂μ) < ⊤ ↔ _
  rw [hsum, tsum_eq_iSup_sum]
  constructor
  · intro h
    refine ⟨⨆ S : Finset (Q ⧸ K), ∑ q ∈ S, f q.out, ?_, fun S => le_iSup
      (fun T : Finset (Q ⧸ K) => ∑ q ∈ T, f q.out) S⟩
    exact (ENNReal.mul_lt_mul_iff_left hmk.ne' hm.ne).mp (by rw [ENNReal.top_mul hmk.ne']; exact h)
  · rintro ⟨C,hC,hS⟩
    exact ENNReal.mul_lt_top ((iSup_le hS).trans_lt hC) hm

end DG
end

theorem Conjectures.GeneralizedRamanujan.CosetCoefficientTest : (by
  classical
  exact ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace (G ⧸ Subgroup.center G)] [SecondCountableTopology (G ⧸ Subgroup.center G)]
    (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : G →* Module.End ℂ V)
    (H : Subgroup G), IsOpen (H : Set G) → IsCompact (H : Set G) →
    ResearchSupport.Defs.Ramanujan.SmoothIrreducible π → (∀ x, ResearchSupport.Defs.Ramanujan.SmoothVector π x) → ResearchSupport.Defs.Ramanujan.IsUnitaryAction π →
    ResearchSupport.Defs.Ramanujan.HasUnitaryCenter π → ∀ x : V, x ≠ 0 →
    ∃ (K : Subgroup (G ⧸ Subgroup.center G)) (c : G ⧸ Subgroup.center G → ℝ),
      IsOpen (K : Set (G ⧸ Subgroup.center G)) ∧ IsCompact (K : Set (G ⧸ Subgroup.center G)) ∧ ResearchSupport.Defs.Ramanujan.Descends π x x c ∧
      (∀ g, ∀ k ∈ K, c (g*k) = c g) ∧
      letI : MeasurableSpace (G ⧸ Subgroup.center G) := borel _
      ∀ (μ : MeasureTheory.Measure (G ⧸ Subgroup.center G)) [μ.IsHaarMeasure] [μ.InnerRegular],
        (ResearchSupport.Defs.Ramanujan.CoefficientBound π μ ↔ (∀ ε : ℝ, 0 < ε →
          ∃ C : ENNReal, C < ⊤ ∧ ∀ S : Finset ((G ⧸ Subgroup.center G) ⧸ K),
            ∑ q ∈ S, eNorm (c (Quotient.out q)) ^ (2+ε) ≤ C))) := by
  classical
  intro G _ _ _ _ _ V _ _ π H ho hk hir hs hu hc x hx
  let Q := G ⧸ Subgroup.center G
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  obtain ⟨c,hd,hc'⟩ := DG.coeff π hs hc x x
  obtain ⟨K,hko,hkk,hinv⟩ := DG.subgroup π H ho hk hs x c hd
  refine ⟨K,c,hko,hkk,hd,hinv,?_⟩
  intro μ _ _
  rw [Conjectures.GeneralizedRamanujan.DiagonalCoefficientTest G V π hir hs hu hc μ x hx]
  constructor
  · rintro ⟨c',hd',hm⟩ ε hε
    have eq : c' = c := by
      funext t
      obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective t
      exact (hd' g).trans (hd g).symm
    subst c'
    exact (DG.coset K hko hkk c hc' hinv μ (2+ε) (by positivity)).mp (hm ε hε)
  · intro h
    exact ⟨c,hd,fun ε hε => (DG.coset K hko hkk c hc' hinv μ (2+ε) (by positivity)).mpr (h ε hε)⟩
