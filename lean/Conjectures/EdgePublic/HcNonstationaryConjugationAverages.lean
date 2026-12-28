import Mathlib

open Matrix Filter
namespace EH47
variable {F : Type*} [NontriviallyNormedField F] {a : ℕ}

lemma cyc (A Z E : Matrix (Fin a) (Fin a) F) : trace ((A*Z-Z*A)*E)=trace (A*(Z*E-E*Z)) := by
  rw [sub_mul, mul_sub, trace_sub, trace_sub, ← mul_assoc, ← mul_assoc,
      trace_mul_cycle A E Z]

set_option maxHeartbeats 800000 in
lemma deriv (A Z E : Matrix (Fin a) (Fin a) F) (d : F) (sq : A*A=d • A) :
    HasDerivAt (fun t:F => trace ((1+t • A)*Z*(1+t • A)⁻¹*E))
      (trace ((A*Z-Z*A)*E)) 0 := by
  let u := fun t : F => t / (1+t*d)
  have ht := hasDerivAt_id' (0:F)
  have hd := (hasDerivAt_const (0:F) (1:F)).add (ht.mul_const d)
  have hu : HasDerivAt u 1 0 := by
    simpa [u] using! ht.div hd (by simp)
  have he := ((hasDerivAt_const (0:F) (trace (Z*E))).add
    (ht.mul_const (trace (A*Z*E)))).sub
      ((hu.mul_const (trace (Z*A*E))).add ((ht.mul hu).mul_const (trace (A*Z*A*E))))
  rw [sub_mul, trace_sub]
  apply HasDerivAt.congr_of_eventuallyEq (f := fun t =>
    trace (Z*E) + t*trace (A*Z*E) - (u t*trace (Z*A*E) + t*u t*trace (A*Z*A*E)))
    (by simpa [u] using! he)
  filter_upwards [hd.continuousAt.eventually_ne (show (1:F)+0*d ≠ 0 by simp)] with t h
  change 1+t*d ≠ 0 at h
  have hi : (1+t • A)⁻¹ = 1-u t • A := by
    apply Matrix.inv_eq_right_inv
    rw [mul_sub, mul_one, add_mul, one_mul, smul_mul_assoc, mul_smul_comm, sq,
      smul_smul, smul_smul, ← add_smul, show u t+t*u t*d=t by dsimp [u]; field_simp, add_sub_cancel_right]
  rw [hi]
  simp only [add_mul, mul_sub, sub_mul, one_mul, mul_one, smul_mul_assoc,
    mul_smul_comm, trace_sub, trace_add, trace_smul, smul_eq_mul]
  ring

lemma axis (Z E : Matrix (Fin a) (Fin a) F) (h : Z*E ≠ E*Z) :
    ∃ i j : Fin a, let A := single i j (1:F)
                   trace ((A*Z-Z*A)*E) ≠ 0 ∧
                   HasDerivAt (fun t:F => trace ((1+t • A)*Z*(1+t • A)⁻¹*E))
                     (trace ((A*Z-Z*A)*E)) 0 := by
  obtain ⟨j,i,hji⟩ : ∃ j i, (Z*E) j i ≠ (E*Z) j i := by
    by_contra! he
    exact h (Matrix.ext he)
  refine ⟨i,j,?_,deriv _ _ _ (if j=i then 1 else 0) ?_⟩
  · simpa [cyc, trace_single_mul, sub_eq_zero] using hji
  · by_cases e : j=i
    · subst j
      simp [single_mul_single_same]
    · simp [e, single_mul_single_of_ne _ _ _ _ e]
theorem first : (by
  classical
  exact (∀ (F:Type*) [NontriviallyNormedField F] (a:ℕ),
 let M := Matrix (Fin a) (Fin a) F
 (∀ A Z E:M, Matrix.trace ((A*Z-Z*A)*E)=Matrix.trace (A*(Z*E-E*Z))) ∧
 ∀ Z E:M, Z*E≠E*Z → ∃ A:M,
 Matrix.trace ((A*Z-Z*A)*E)≠0 ∧
 HasDerivAt (fun t:F => Matrix.trace ((1+t • A)*Z*(1+t • A)⁻¹*E))
   (Matrix.trace ((A*Z-Z*A)*E)) 0)) := by
  intro F _ a
  refine ⟨cyc, ?_⟩
  intro Z E h
  obtain ⟨i,j,hij⟩ := axis Z E h
  exact ⟨_,hij⟩
end EH47
-- Adapted from results/EHC-009/Proof.lean (dec89cfc), generalized universes.
open MeasureTheory Metric TopologicalSpace Filter
-- Adapted from Conjectures.EdgePublic.HcVanishingAndConstantTorusDirection.
namespace EH47Aux
variable {T : Type*} [NormedAddCommGroup T] [CompactSpace T]
  [MeasurableSpace T] [BorelSpace T] (m : Measure T) [IsProbabilityMeasure m]
  [m.IsAddHaarMeasure]

omit [MeasurableSpace T] [BorelSpace T] in
lemma onto (φ : T → T) (h : Isometry φ) : Function.Surjective φ := by
  intro x
  have hc : IsClosed (Set.range φ) := (isCompact_range h.continuous).isClosed
  apply hc.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨y, _, a, ha, hy⟩ := isCompact_univ.tendsto_subseq
    (x := fun n : ℕ => φ^[n] x) (fun _ => Set.mem_univ _)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq ε he
  have hh : dist (φ^[a N] x) (φ^[a (N+1)] x) < ε :=
    hN N le_rfl (N+1) (Nat.le_succ _)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_lt (ha (Nat.lt_succ_self N))
  have hi (n : ℕ) : Isometry (φ^[n]) := by
    induction n with
    | zero => exact isometry_id
    | succ n ih => exact ih.comp h
  rw [hk, Nat.add_assoc, Function.iterate_add_apply, (hi _).dist_eq,
    Function.iterate_succ_apply'] at hh
  exact ⟨_, ⟨_,rfl⟩, hh⟩

variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  {ι : T →+ L} (hi : Isometry ι) (hrange : Set.range ι = {t : L | ‖t‖ ≤ 1})

omit [CompactSpace T] [MeasurableSpace T] [BorelSpace T] in
include hi hrange in
lemma straighten (l : L) (R : T → L) (q : ℝ) (hl : l ≠ 0) (hz : R 0 = 0)
    (hq : q < 1) (hR : ∀ t y, ‖R t - R y‖ ≤ q * ‖l‖ * dist t y) :
    ∃ φ : T → T, Isometry φ ∧ ∀ t, l * ι (φ t) = l * ι t + R t := by
  have hb (t y : T) : ‖R t / l - R y / l‖ ≤ q * dist t y := by
    rw [← sub_div, norm_div, div_le_iff₀ (norm_pos_iff.mpr hl), mul_right_comm]
    exact hR t y
  have he (t : T) : ∃ z, ι z = ι t + R t / l := by
    change ι t + R t / l ∈ Set.range ι
    rw [hrange]
    have ht : ‖ι t‖ ≤ 1 := show ι t ∈ {a : L | ‖a‖ ≤ 1} from
      hrange ▸ (Set.mem_range_self t : ι t ∈ Set.range ι)
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ht ?_)
    have h := hb t 0
    rw [hz, zero_div, sub_zero, ← hi.dist_eq, map_zero, dist_zero_right] at h
    exact h.trans ((mul_le_of_le_one_left (norm_nonneg _) hq.le).trans ht)
  choose φ hp using he
  refine ⟨φ, isometry_iff_dist_eq.mpr ?_, fun t => ?_⟩
  · intro t y
    by_cases h : t = y
    · simp [h]
    have hlt := (hb t y).trans_lt (mul_lt_of_lt_one_left (dist_pos.mpr h) hq)
    let a := ι t - ι y
    let b := R t / l - R y / l
    have ha : ‖a‖ = dist t y := by rw [← hi.dist_eq, dist_eq_norm]
    have hb' : ‖b‖ < ‖a‖ := ha.symm ▸ hlt
    rw [← hi.dist_eq (φ t), hp, hp, dist_eq_norm, add_sub_add_comm]
    change ‖a + b‖ = dist t y
    apply le_antisymm
    · exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha.le hlt.le)
    · have hh := IsUltrametricDist.norm_add_le_max (a+b) (-b)
      rw [add_neg_cancel_right, norm_neg] at hh
      exact ha.ge.trans ((le_max_iff.mp hh).resolve_right hb'.not_ge)
  · rw [hp,mul_add,mul_div_cancel₀ _ hl]

include hi hrange in
omit [MeasurableSpace T] [BorelSpace T] in
lemma imageBall (f : L → L) (l : L) (hl : l ≠ 0)
    (est : ∀ t z : L, ‖t‖ ≤ 1 → ‖z‖ ≤ 1 →
      ‖f t - f z - (t-z)*l‖ ≤ 1/2 * ‖l‖ * ‖t-z‖) :
    (∀ t z : L, ‖t‖ ≤ 1 → ‖z‖ ≤ 1 → ‖f t-f z‖ = ‖l‖*‖t-z‖) ∧
    (∀ y : L, ‖y-f 0‖ ≤ ‖l‖ → ∃ t : L, ‖t‖ ≤ 1 ∧ f t=y) := by
  have bd (t : T) : ‖ι t‖ ≤ 1 := by
    change ι t ∈ {x : L | ‖x‖ ≤ 1}
    rw [← hrange]
    exact Set.mem_range_self _
  let R := fun t : T => f (ι t) - f 0 - l * ι t
  obtain ⟨φ,hφ,e⟩ := straighten hi hrange l R (1/2) hl (by simp [R]) (by norm_num)
    (by
      intro t z
      rw [← hi.dist_eq, dist_eq_norm, show R t - R z = f (ι t)-f (ι z)-(ι t-ι z)*l by
        dsimp [R]; ring]
      exact est _ _ (bd t) (bd z))
  have eq (t : T) : f (ι t) = f 0 + l * ι (φ t) := by
    rw [e]; dsimp [R]; ring
  constructor
  · intro t z ht hz
    obtain ⟨t,rfl⟩ := (show t ∈ Set.range ι by rw [hrange]; exact ht)
    obtain ⟨z,rfl⟩ := (show z ∈ Set.range ι by rw [hrange]; exact hz)
    rw [eq, eq, add_sub_add_left_eq_sub, ← mul_sub, norm_mul, ← dist_eq_norm,
      hi.dist_eq, hφ.dist_eq, ← hi.dist_eq t z, dist_eq_norm]
  · intro y hy
    have hm : (y-f 0)/l ∈ Set.range ι := by
      rw [hrange, Set.mem_ofPred_eq, norm_div, div_le_iff₀ (norm_pos_iff.mpr hl), one_mul]
      exact hy
    obtain ⟨x,hx⟩ := hm
    obtain ⟨t,rfl⟩ := onto φ hφ x
    exact ⟨_,bd t,by rw [eq,hx,mul_div_cancel₀ _ hl]; ring⟩
def unitBall (F : Type*) [NontriviallyNormedField F] [IsUltrametricDist F] :
    AddSubgroup F := by
  refine ⟨⟨⟨{x | ‖x‖ ≤ 1}, ?_⟩, ?_⟩, ?_⟩
  · exact fun hx hy => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  · simp
  · intro x hx; change ‖-x‖ ≤ 1; rw [norm_neg]; exact hx

lemma scaled [ProperSpace L] (g : L → L) (p l : L) (hp : p ≠ 0) (hl : l ≠ 0)
    (est : ∀ t z : L, ‖t‖ ≤ ‖p‖ → ‖z‖ ≤ ‖p‖ →
      ‖g t - g z - (t-z)*l‖ ≤ 1/2 * ‖l‖ * ‖t-z‖) :
    (∀ t z : L, ‖t‖ ≤ 1 → ‖z‖ ≤ 1 →
       ‖g (p*t)-g (p*z)‖ = ‖p*l‖*‖t-z‖) ∧
    (∀ y : L, ‖y-g 0‖ ≤ ‖p*l‖ → ∃ t : L, ‖t‖ ≤ 1 ∧ g (p*t)=y) := by
  have hc : IsCompact (unitBall L : Set L) := by
    rw [show (unitBall L : Set L) = closedBall (0:L) 1 by
      ext x; change ‖x‖ ≤ 1 ↔ _; simp [mem_closedBall]]
    exact isCompact_closedBall _ _
  let : CompactSpace (unitBall L) := isCompact_iff_compactSpace.mp hc
  have hi : Isometry (unitBall L).subtype := fun _ _ => rfl
  have hr : Set.range (unitBall L).subtype = {x : L | ‖x‖ ≤ 1} := by
    ext x
    exact ⟨by rintro ⟨y,rfl⟩; exact y.property, fun h => ⟨⟨x,h⟩,rfl⟩⟩
  have bd (x : L) (hx : ‖x‖ ≤ 1) : ‖p*x‖ ≤ ‖p‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hx
  have h := imageBall hi hr (fun t => g (p*t)) (p*l) (mul_ne_zero hp hl) (by
    intro t z ht hz
    have e := est _ _ (bd t ht) (bd z hz)
    rw [← mul_sub, norm_mul] at e
    rw [show (t-z)*(p*l)=p*(t-z)*l by ring, norm_mul p l]
    exact e.trans_eq (by ring))
  simpa only [mul_zero] using h

end EH47Aux

open Matrix Filter MeasureTheory Metric Topology
open scoped Matrix.Norms.Operator
namespace EH47
lemma estimate2 {F E : Type*} [NontriviallyNormedField F] [CompleteSpace F]
    [NormedAddCommGroup E] [NormedSpace F E] [FiniteDimensional F E]
    (f : F × E → F) (x : E) (l : F) (hl : l ≠ 0)
    (q : ℝ) (hq : 0 < q) (ha : AnalyticAt F f (0,x)) (hd : HasDerivAt (fun t => f (t,x)) l 0) :
    ∃ S ∈ nhds (0:F), ∃ P ∈ nhds x, ∀ z ∈ P, ∀ t ∈ S, ∀ u ∈ S,
      ‖f (t,z) - f (u,z) - (t-u)*l‖ ≤ q * ‖l‖ * ‖t-u‖ := by
  let := FiniteDimensional.completeSpace F E
  let D := fderiv F f (0,x)
  have hD : HasStrictFDerivAt f D (0,x) := ha.hasStrictFDerivAt
  have he : D (1,0) = l :=
    (hD.hasFDerivAt.comp_hasDerivAt (0:F)
      ((hasDerivAt_id' (0:F)).prodMk (hasDerivAt_const (0:F) x))).unique hd
  have hp : 0 < ‖l‖ := norm_pos_iff.mpr hl
  let c : NNReal := ⟨q * ‖l‖, by positivity⟩
  obtain ⟨s,hs,h⟩ := hD.approximates_deriv_on_nhds (c := c)
    (Or.inr (show (0:ℝ) < q * ‖l‖ by positivity))
  obtain ⟨S,hS,P,hP,hsub⟩ := mem_nhds_prod_iff.mp hs
  refine ⟨S,hS,P,hP,fun z hz t ht u hu => ?_⟩
  have hh := h (t,z) (hsub ⟨ht,hz⟩) (u,z) (hsub ⟨hu,hz⟩)
  have eq : D (t-u,0) = (t-u)*l := by
    rw [show (t-u,(0:E)) = (t-u) • ((1:F),(0:E)) by simp, map_smul, he, smul_eq_mul]
  rw [show (t,z) - (u,z) = (t-u,0) by simp, eq, Prod.norm_def] at hh
  simp only [norm_zero, max_eq_left (norm_nonneg _)] at hh
  exact hh



variable {F : Type*} [NontriviallyNormedField F] [CompleteSpace F] {a : ℕ}
lemma finite_inv (F : Type*) [NontriviallyNormedField F] [CompleteSpace F]
    {A : Type*} [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A] (z : Aˣ) :
    AnalyticAt F Ring.inverse (z:A) := by
  let := FiniteDimensional.completeSpace F A
  exact analyticAt_inverse _
lemma open_val (F : Type*) [NontriviallyNormedField F] [CompleteSpace F]
    (A : Type*) [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A] :
    IsOpenEmbedding (Units.val : Aˣ → A) := by
  let := FiniteDimensional.completeSpace F A
  exact Units.isOpenEmbedding_val
abbrev Mat (a : ℕ) (F : Type*) := Matrix (Fin a) (Fin a) F
noncomputable def ph (A Z X W : Mat a F) (t : F) :=
  trace ((1+(W+t • A))*Z*(1+(W+t • A))⁻¹*X)
set_option maxHeartbeats 1000000 in
lemma estimate' (A Z X : Mat a F) (l : F) (hl : l ≠ 0)
    (q : ℝ) (hq : 0 < q) (hd : HasDerivAt (ph A Z X 0) l 0) :
    ∃ S ∈ nhds (0:F), ∃ U ∈ nhds Z, ∃ V ∈ nhds X, ∃ B ∈ nhds (0:Mat a F),
      ∀ z ∈ U, ∀ x ∈ V, ∀ w ∈ B, ∀ t ∈ S, ∀ u ∈ S,
      ‖ph A z x w t - ph A z x w u - (t-u)*l‖ ≤ q * ‖l‖ * ‖t-u‖ := by
  let M := Mat a F
  let p : F × M × M × M := (0,Z,X,0)
  let g := fun y : F × M × M × M => (1:M) + (y.2.2.2 + y.1 • A)
  have t : AnalyticAt F (fun y => y.1) p := (ContinuousLinearMap.fst F F (M × M × M)).analyticAt _
  have s := (ContinuousLinearMap.snd F F (M × M × M)).analyticAt p
  have z := ((ContinuousLinearMap.fst F M (M × M)).analyticAt _).comp s
  have s' := ((ContinuousLinearMap.snd F M (M × M)).analyticAt _).comp s
  have x := ((ContinuousLinearMap.fst F M M).analyticAt _).comp s'
  have w := ((ContinuousLinearMap.snd F M M).analyticAt _).comp s'
  have ga : AnalyticAt F g p := (analyticAt_const (v := (1:M))).add
    (w.add (t.smul (analyticAt_const (v := A))))
  have ia : AnalyticAt F Ring.inverse (g p) := by
    rw [show g p = ↑(1:Mˣ) by simp [g,p]]
    exact finite_inv F (1:Mˣ)
  let tr := (traceLinearMap (Fin a) F F).toContinuousLinearMap
  have ha : AnalyticAt F (fun y : F × M × M × M => ph A y.2.1 y.2.2.1 y.2.2.2 y.1) p := by
    simp only [ph, Matrix.nonsing_inv_eq_ringInverse]
    exact (tr.analyticAt _).comp (((ga.mul z).mul (ia.comp ga)).mul x)
  obtain ⟨S,hS,T,hT,hs⟩ := estimate2 _ (Z,X,(0:M)) l hl q hq ha hd
  obtain ⟨U,hU,P,hP,h1⟩ := mem_nhds_prod_iff.mp hT
  obtain ⟨V,hV,B,hB,h2⟩ := mem_nhds_prod_iff.mp hP
  exact ⟨S,hS,U,hU,V,hV,B,hB,fun z hz y hy w hw => hs (z,y,w) (h1 ⟨hz,h2 ⟨hy,hw⟩⟩)⟩
end EH47
open Matrix Filter MeasureTheory Metric Topology
namespace EH47
variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
  [ProperSpace F] [CompleteSpace F] {a : ℕ}
def ballM (a : ℕ) (F : Type*) [NontriviallyNormedField F] :
    Set (Matrix (Fin a) (Fin a) F) := {w | ∀ i j, ‖w i j‖ ≤ 1}
omit [CompleteSpace F] in
lemma ballprop : IsOpen (ballM a F) ∧ IsCompact (ballM a F) := by
  let V := Fin a → Fin a → F
  have e : ballM a F = (closedBall (0:V) 1 : Set V) := by
    change {w : Fin a → Fin a → F | ∀ i j, ‖w i j‖ ≤ 1} = closedBall (0:Fin a → Fin a → F) 1
    ext w
    simp only [Set.mem_ofPred_eq,mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  rw [e]
  exact ⟨IsUltrametricDist.isOpen_closedBall (0:V) one_ne_zero,isCompact_closedBall (0:V) _⟩
open scoped Matrix.Norms.Operator
omit [ProperSpace F] [CompleteSpace F] in
lemma bmul {x y : (Matrix (Fin a) (Fin a) F)} (hx : x ∈ ballM a F) (hy : y ∈ ballM a F) :
    x*y ∈ ballM a F := by
  intro i j
  rw [Matrix.mul_apply]
  suffices ∀ s : Finset (Fin a), ‖∑ k ∈ s, x i k * y k j‖ ≤ 1 from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s h ih =>
    rw [Finset.sum_insert h]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ih)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hy k j)).trans (hx i k)

omit [CompleteSpace F] in
lemma smallM {V : Set (Matrix (Fin a) (Fin a) F)} (hV : V ∈ nhds (0:(Matrix (Fin a) (Fin a) F))) :
    ∀ᶠ p : F in 𝓝 0, ∀ w ∈ ballM a F, p • w ∈ V := by
  let U := interior V
  have ou : IsOpen U := isOpen_interior
  have zU := mem_interior_iff_mem_nhds.mpr hV
  have sub : U ⊆ V := interior_subset
  obtain ⟨S,T,hS,_,h0,inc,h⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0:F))) (ballprop (F:=F) (a:=a)).2
    (ou.preimage (show Continuous (fun z : F × (Matrix (Fin a) (Fin a) F) => z.1 • z.2) from continuous_fst.smul continuous_snd))
    (by rintro ⟨_,w⟩ ⟨rfl,_⟩; simpa using zU)
  filter_upwards [hS.mem_nhds (h0 (Set.mem_singleton _))] with p hp w hw
  exact sub (h (show (p,w) ∈ _ from ⟨hp,inc hw⟩))

lemma subgroup {V : Set (Matrix (Fin a) (Fin a) F)ˣ} (hV : V ∈ nhds (1:(Matrix (Fin a) (Fin a) F)ˣ)) :
    ∀ᶠ p : F in 𝓝 0, p ≠ 0 →
      ∃ H : Subgroup (Matrix (Fin a) (Fin a) F)ˣ, IsOpen (H:Set (Matrix (Fin a) (Fin a) F)ˣ) ∧ IsCompact (H:Set (Matrix (Fin a) (Fin a) F)ˣ) ∧
       (H:Set (Matrix (Fin a) (Fin a) F)ˣ) ⊆ V ∧
       (∀ g:(Matrix (Fin a) (Fin a) F)ˣ, g ∈ H ↔ ∃ w ∈ ballM a F, (g:(Matrix (Fin a) (Fin a) F)) = 1 + p • w) ∧
       ∀ w ∈ ballM a F, ∃ g ∈ H, (g:(Matrix (Fin a) (Fin a) F)) = 1 + p • w := by
  have ho := (ballprop (F:=F) (a:=a)).1
  have h1 : (1:(Matrix (Fin a) (Fin a) F)) ∈ ballM a F := by
    intro i j
    by_cases e : i=j <;> simp [Matrix.one_apply,e]
  have Hv : V ∩ {g:(Matrix (Fin a) (Fin a) F)ˣ | (g:(Matrix (Fin a) (Fin a) F)) ∈ ballM a F ∧ (↑g⁻¹:(Matrix (Fin a) (Fin a) F)) ∈ ballM a F} ∈ nhds (1:(Matrix (Fin a) (Fin a) F)ˣ) := by
    refine inter_mem hV (IsOpen.mem_nhds ?_ ?_)
    · exact (ho.preimage Units.continuous_val).inter (ho.preimage (Units.continuous_val.comp continuous_inv))
    · simpa using And.intro h1 h1
  have he := open_val F (Matrix (Fin a) (Fin a) F)
  have ht := he.isOpenMap.image_mem_nhds Hv
  have ha : Continuous (fun x : (Matrix (Fin a) (Fin a) F) => 1+x) := continuous_const.add continuous_id
  filter_upwards [smallM (ha.continuousAt.preimage_mem_nhds
    (show _ ∈ 𝓝 ((1:(Matrix (Fin a) (Fin a) F))+0) by rw [add_zero];exact ht))] with p hp pn
  let S := {g:(Matrix (Fin a) (Fin a) F)ˣ | ∃ w ∈ ballM a F, (g:(Matrix (Fin a) (Fin a) F)) = 1+p • w}
  have good (g : (Matrix (Fin a) (Fin a) F)ˣ) (hg : g ∈ S) : g ∈ V ∧ (g:(Matrix (Fin a) (Fin a) F)) ∈ ballM a F ∧ (↑g⁻¹:(Matrix (Fin a) (Fin a) F)) ∈ ballM a F := by
    obtain ⟨w,hw,e⟩ := hg
    obtain ⟨v,hv,h⟩ := hp w hw
    rw [show g=v from Units.ext (e.trans h.symm)];exact hv
  let H : Subgroup (Matrix (Fin a) (Fin a) F)ˣ := {
    carrier := S
    one_mem' := ⟨0,fun i j => by simp,by simp⟩
    mul_mem' := by
      intro g h hg hh
      obtain ⟨x,hx,ex⟩ := hg
      obtain ⟨y,hy,ey⟩ := hh
      refine ⟨y+x*(h:(Matrix (Fin a) (Fin a) F)),fun i j =>
        (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le (hy i j) (bmul hx (good h ⟨y,hy,ey⟩).2.1 i j)),?_⟩
      rw [Units.val_mul,ex,add_mul,one_mul,smul_mul_assoc,smul_add,← add_assoc,← ey]
    inv_mem' := by
      intro g hg
      obtain ⟨x,hx,ex⟩ := hg
      refine ⟨-(x*(↑g⁻¹:(Matrix (Fin a) (Fin a) F))),fun i j => ?_,?_⟩
      · change ‖-((x*(↑g⁻¹:(Matrix (Fin a) (Fin a) F))) i j)‖ ≤ 1;rw [norm_neg]; exact bmul hx (good g ⟨x,hx,ex⟩).2.2 i j
      · have eq := g.val_inv
        rw [ex,add_mul,one_mul,smul_mul_assoc] at eq
        rw [smul_neg,← sub_eq_add_neg]
        exact eq_sub_iff_add_eq.mpr eq }
  have eq : Units.val '' (H:Set (Matrix (Fin a) (Fin a) F)ˣ) = (fun x:(Matrix (Fin a) (Fin a) F) => 1+p • x) '' ballM a F := by
    ext z
    constructor
    · rintro ⟨g,⟨w,hw,e⟩,rfl⟩; exact ⟨w,hw,e.symm⟩
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨g,_,e⟩ := hp w hw
      exact ⟨g,⟨w,hw,e⟩,e⟩
  refine ⟨H,?_,he.isEmbedding.isCompact_iff.mpr ?_,fun g h => (good g h).1,fun _ => Iff.rfl,?_⟩
  · have h := (isOpenMap_add_left (1:(Matrix (Fin a) (Fin a) F))).comp (isOpenMap_smul₀ pn (α:=(Matrix (Fin a) (Fin a) F)))
    have ht : IsOpen (Units.val '' (H:Set (Matrix (Fin a) (Fin a) F)ˣ)) := by rw [eq]; exact h _ ho
    simpa only [Set.preimage_image_eq _ Units.val_injective] using ht.preimage Units.continuous_val
  · rw [eq]; exact ballprop.2.image (by fun_prop)
  · intro w hw
    obtain ⟨g,_,e⟩ := hp w hw
    exact ⟨g,⟨w,hw,e⟩,e⟩
end EH47

open Matrix Filter MeasureTheory Metric Topology
namespace EH47
variable {F : Type*} [NontriviallyNormedField F] {a : ℕ}
def ad (g : (Matrix (Fin a) (Fin a) F)ˣ) (z : (Matrix (Fin a) (Fin a) F)) := (g:(Matrix (Fin a) (Fin a) F))*z*(↑g⁻¹:(Matrix (Fin a) (Fin a) F))
lemma ad_cont : Continuous (fun p : (Matrix (Fin a) (Fin a) F)ˣ × (Matrix (Fin a) (Fin a) F) => ad p.1 p.2) := by
  unfold ad
  exact ((Units.continuous_val.comp continuous_fst).mul continuous_snd).mul
    (Units.continuous_val.comp continuous_fst.inv)
lemma ad_mul (g h : (Matrix (Fin a) (Fin a) F)ˣ) (z : (Matrix (Fin a) (Fin a) F)) : ad (g*h) z = ad g (ad h z) := by
  simp [ad,mul_assoc]
@[simp] lemma ad_one (z : (Matrix (Fin a) (Fin a) F)) : ad 1 z = z := by simp [ad]

lemma tube {U : Set (Matrix (Fin a) (Fin a) F)} (ho : IsOpen U) {K : Set (Matrix (Fin a) (Fin a) F)} (hk : IsCompact K) (sub : K ⊆ U) :
    ∀ᶠ g : (Matrix (Fin a) (Fin a) F)ˣ in 𝓝 1, ∀ z ∈ K, ad g z ∈ U := by
  obtain ⟨S,T,hS,_,h1,hT,h⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (1:(Matrix (Fin a) (Fin a) F)ˣ))) hk (ho.preimage ad_cont)
    (by rintro ⟨g,z⟩ ⟨hg,hz⟩; change g=1 at hg; change ad g z ∈ U; simpa [hg] using sub hz)
  filter_upwards [hS.mem_nhds (h1 (Set.mem_singleton _))] with g hg z hz
  exact h (show (g,z) ∈ _ from ⟨hg,hT hz⟩)

set_option maxHeartbeats 2000000 in
lemma stable (b : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ) (hc : HasCompactSupport (b:(Matrix (Fin a) (Fin a) F) → ℂ)) :
    ∀ᶠ g : (Matrix (Fin a) (Fin a) F)ˣ in 𝓝 1, ∀ z, b (ad g z) = b z := by
  let K := tsupport (b:(Matrix (Fin a) (Fin a) F) → ℂ)
  let U := {p : (Matrix (Fin a) (Fin a) F)ˣ × (Matrix (Fin a) (Fin a) F) | b (ad p.1 p.2) = b p.2}
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    filter_upwards [ad_cont.continuousAt.eventually (b.isLocallyConstant.eventually_eq (ad p.1 p.2)),
      continuous_snd.continuousAt.eventually (b.isLocallyConstant.eventually_eq p.2)]
      with q hq eq
    exact hq.trans ((show b (ad p.1 p.2) = b p.2 from hp).trans eq.symm)
  obtain ⟨S,T,hS,_,h1,hT,h⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (1:(Matrix (Fin a) (Fin a) F)ˣ))) (show IsCompact K from hc) ho
    (by rintro ⟨g,z⟩ ⟨hg,_⟩; change g=1 at hg; change b (ad g z) = b z; simp [hg])
  have ev : ∀ᶠ g : (Matrix (Fin a) (Fin a) F)ˣ in 𝓝 1, g ∈ S := hS.mem_nhds (h1 (Set.mem_singleton _))
  filter_upwards [ev, (continuous_inv.tendsto (1:(Matrix (Fin a) (Fin a) F)ˣ)).eventually (by simpa using ev :
    ∀ᶠ g in 𝓝 ((1:(Matrix (Fin a) (Fin a) F)ˣ)⁻¹), g ∈ S)] with g hg hi z
  by_cases hz : z ∈ K
  · exact h (show (g,z) ∈ _ from ⟨hg,hT hz⟩)
  by_cases hu : ad g z ∈ K
  · have e : b (ad g⁻¹ (ad g z)) = b (ad g z) := h (show (g⁻¹,ad g z) ∈ _ from ⟨hi,hT hu⟩)
    simpa [← ad_mul] using e.symm
  exact (image_eq_zero_of_notMem_tsupport hu).trans (image_eq_zero_of_notMem_tsupport hz).symm

lemma finiteAvg {G X : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] (μ : Measure G) (H : Set G) (hk : IsCompact H) (ho : IsOpen H)
    (hm : 0 < μ H) (f : G → LocallyConstant X ℂ) (hf : IsLocallyConstant f)
    (W : LocallyConstant X ℂ →ₗ[ℂ] ℂ) (z : ℂ) (hw : ∀ g, W (f g) = z)
    (hz : ∀ x, (∫ g in H, f g x ∂μ) = 0) (hn : μ H ≠ ⊤) : z = 0 := by
  classical
  let : IsFiniteMeasure (μ.restrict H) := ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hn⟩
  let : CompactSpace H := isCompact_iff_compactSpace.mp hk
  have hr : (f '' H).Finite := by
    rw [← Set.range_domRestrict]
    exact (hf.comp_continuous continuous_subtype_val).range_finite
  let s := hr.toFinset
  let A := fun y => {g | f g = y}
  let c := fun y => (((μ.restrict H) (A y)).toReal : ℂ)
  have formula (p : LocallyConstant X ℂ → ℂ) :
      (∫ g in H, p (f g) ∂μ) = ∑ y ∈ s, c y * p y := by
    have ha (y) : MeasurableSet (A y) := (hf.isOpen_fiber y).measurableSet
    have eq : ∀ᵐ g ∂μ.restrict H, p (f g) =
        ∑ y ∈ s, (A y).indicator (fun _ => p y) g := by
      filter_upwards [ae_restrict_mem ho.measurableSet] with g hg
      have mem : f g ∈ s := hr.mem_toFinset.mpr ⟨g,hg,rfl⟩
      rw [Finset.sum_eq_single_of_mem (f g) mem]
      · exact (Set.indicator_of_mem (show g ∈ A (f g) from rfl) (fun _ => p (f g))).symm
      · exact fun y _ hy => Set.indicator_of_notMem (show g ∉ A y from Ne.symm hy) _
    rw [integral_congr_ae eq, integral_finsetSum s (fun y _ =>
      (integrable_const _).indicator (ha y))]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_indicator (ha y),setIntegral_const]
    simp [c,Measure.real,Complex.real_smul]
  have e : ∑ y ∈ s, c y • y = 0 := by
    apply LocallyConstant.ext
    intro x
    let ev : LocallyConstant X ℂ →ₗ[ℂ] ℂ := ⟨⟨fun f => f x, fun _ _ => rfl⟩,fun _ _ => rfl⟩
    change ev (∑ y ∈ s, c y • y) = 0
    rw [map_sum]
    simp only [map_smul,smul_eq_mul]
    exact (formula (fun y => y x)).symm.trans (hz x)
  have eq := congrArg W e
  rw [map_sum,map_zero] at eq
  simp only [map_smul, smul_eq_mul] at eq
  have hv := (formula W).trans eq
  simp only [hw, setIntegral_const, Complex.real_smul, mul_eq_zero] at hv
  exact hv.resolve_left (by simp [Measure.real, ENNReal.toReal_pos hm.ne' hn |>.ne'])
end EH47
open Matrix Filter MeasureTheory Metric Topology
namespace EH47
-- EHC-120 compact-open refinement, adapted to arbitrary universes.
lemma parts :
    (∀ (X I:Type*) [TopologicalSpace X] [T2Space X]
      (K:Set X) (B:I → Set X), IsCompact K → IsOpen K →
      (∀ i, IsOpen (B i) ∧ IsCompact (B i)) → K⊆⋃ i, B i →
      ∃ (n:ℕ) (P:Fin n → Set X), (⋃ i, P i)=K ∧
        (∀ i, IsCompact (P i) ∧ IsOpen (P i) ∧ ∃ j, P i⊆B j) ∧
        ∀ i j, i≠j → Disjoint (P i) (P j)) := by
  · intro X I _ _ K B hk ho hb hc
    obtain ⟨s, hs⟩ := hk.elim_finite_subcover B (fun i => (hb i).1) hc
    let e := (Fintype.equivFin ↥s).symm
    let C := fun i => K ∩ B (e i).val
    have hC : ∀ i, IsClopen (C i) := fun i =>
      ⟨hk.isClosed.inter (hb (e i).val).2.isClosed, ho.inter (hb (e i).val).1⟩
    have hsup : ∀ t : Finset (Fin (Fintype.card ↥s)), IsClopen (t.sup C) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simpa using (isClopen_empty : IsClopen (∅ : Set X))
      | @insert i t hi ih =>
        rw [Finset.sup_insert]
        exact (hC i).union ih
    refine ⟨_, disjointed C, ?_, ?_, fun _ _ h => disjoint_disjointed C h⟩
    · rw [iUnion_disjointed]
      refine Set.Subset.antisymm (Set.iUnion_subset fun i => Set.inter_subset_left) ?_
      intro x hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hs hx)
      obtain ⟨hj', hxj⟩ := Set.mem_iUnion.mp hj
      obtain ⟨i, hi⟩ := e.surjective ⟨j, hj'⟩
      exact Set.mem_iUnion.mpr ⟨i, hx, by rw [hi]; exact hxj⟩
    · intro i
      rw [disjointed_apply]
      have h := (hC i).inter (hsup (Finset.Iio i)).compl
      exact ⟨hk.of_isClosed_subset h.1 (fun _ hx => hx.1.1), h.2, (e i).val, fun _ hx => hx.1.2⟩
-- Adapted from EHC-009
lemma box (F : Type*) [NontriviallyNormedField F] [ProperSpace F] [IsUltrametricDist F]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace F E] [FiniteDimensional F E]
    {x : E} {s : Set E} (hs : s ∈ nhds x) :
    ∃ U : Set E, IsOpen U ∧ IsCompact U ∧ x ∈ U ∧ U ⊆ s := by
  let e := (Module.finBasis F E).equivFunL.toHomeomorph
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp
    (e.symm.continuous.continuousAt.preimage_mem_nhds (show s ∈ nhds (e.symm (e x)) by simpa))
  refine ⟨_, e.symm.isOpenMap _ (IsUltrametricDist.isOpen_closedBall (e x) hr.ne'),
    (isCompact_closedBall _ _).image e.symm.continuous, ⟨_,mem_closedBall_self hr.le,e.symm_apply_apply x⟩,
    Set.image_subset_iff.mpr h⟩

variable {F : Type*} [NontriviallyNormedField F]

lemma shift {ψ : F → ℂ} (hs : IsLocallyConstant ψ) (hm : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (w : F) (hw : w ≠ 0) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 1/2 ∧ ∀ (l : F), l ≠ 0 →
    ∀ (c : F), c ≠ 0 → ∀ (g : F → F),
      (let t := w*c/l
       ‖g t - g 0 - t*l‖ ≤ q * ‖l‖ * ‖t‖) →
       ψ (c⁻¹ * g (w*c/l)) = ψ w * ψ (c⁻¹*g 0) := by
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp (hs.eventually_eq w)
  let q := min (1/2:ℝ) (r/‖w‖)
  have wp := norm_pos_iff.mpr hw
  refine ⟨q,by unfold q; positivity,min_le_left _ _,?_⟩
  intro l hl c hc g hg
  let t := w*c/l
  have e : c⁻¹*(g t - g 0) ∈ closedBall w r := by
    rw [mem_closedBall,dist_eq_norm,show c⁻¹*(g t-g 0)-w=c⁻¹*(g t-g 0-t*l) by unfold t;field_simp,
      norm_mul,norm_inv]
    refine (mul_le_mul_of_nonneg_left hg (by positivity)).trans ?_
    have hc' := norm_pos_iff.mpr hc
    have hl' := norm_pos_iff.mpr hl
    rw [norm_div,norm_mul, show ‖c‖⁻¹*(q*‖l‖*(‖w‖*‖c‖/‖l‖))=q*‖w‖ by field_simp]
    exact (le_div_iff₀ wp).mp (min_le_right _ _)
  rw [← (show ψ (c⁻¹*(g t-g 0)) = ψ w from h e), ← hm, mul_sub, sub_add_cancel]

lemma shiftIntegral {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (H : Subgroup G)
    (ho : MeasurableSet (H : Set G)) (f : G → ℂ) (k : G) (hk : k ∈ H)
    (z : ℂ) (hz : z ≠ 1) (eq : ∀ g ∈ H, f (k*g)=z*f g) :
    (∫ g in (H:Set G), f g ∂μ) = 0 := by
  let a := (H:Set G).indicator f
  have h := integral_mul_left_eq_self (μ := μ) a k
  have he (g : G) : a (k*g) = z * a g := by
    by_cases hg : g ∈ H
    · rw [show a (k*g) = f (k*g) from Set.indicator_of_mem (H.mul_mem hk hg) _,
        show a g=f g from Set.indicator_of_mem hg _,eq g hg]
    · have hg' : k*g ∉ H := fun hb => hg ((H.mul_mem_cancel_left hk).mp hb)
      simp [a,Set.indicator_of_notMem,hg,hg']
  simp_rw [he] at h
  rw [integral_const_mul] at h
  rw [← integral_indicator ho]
  exact (mul_eq_zero.mp (show (z-1)*(∫ g,a g ∂μ)=0 by rw [sub_mul,h,one_mul,sub_self])).resolve_left
    (sub_ne_zero.mpr hz)
end EH47
open Matrix Filter MeasureTheory Metric Topology
namespace EH47
variable {F : Type*} [NontriviallyNormedField F] {a : ℕ}
set_option maxHeartbeats 2000000 in
lemma kill [MeasurableSpace (Matrix (Fin a) (Fin a) F)ˣ] [BorelSpace (Matrix (Fin a) (Fin a) F)ˣ]
    (μ : Measure (Matrix (Fin a) (Fin a) F)ˣ) [μ.IsHaarMeasure] (H : Subgroup (Matrix (Fin a) (Fin a) F)ˣ)
    (ho : IsOpen (H : Set (Matrix (Fin a) (Fin a) F)ˣ)) (hk : IsCompact (H : Set (Matrix (Fin a) (Fin a) F)ˣ))
    (b d : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ) (hb : HasCompactSupport (b:(Matrix (Fin a) (Fin a) F) → ℂ))
    (hst : ∀ g ∈ H, ∀ Z, b (ad g Z) = b Z)
    (hz : ∀ Z ∈ tsupport (b:(Matrix (Fin a) (Fin a) F) → ℂ), (∫ g in (H:Set (Matrix (Fin a) (Fin a) F)ˣ), d (ad g Z) ∂μ) = 0)
    (pull : (Matrix (Fin a) (Fin a) F)ˣ → LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ →ₗ[ℂ] LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ)
    (hp : ∀ g f Z, pull g f Z=f (ad g Z))
    (W : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ →ₗ[ℂ] ℂ)
    (hw : ∀ g (f : LocallyConstant (Matrix (Fin a) (Fin a) F) ℂ), HasCompactSupport (f:(Matrix (Fin a) (Fin a) F) → ℂ) → W (pull g f)=W f) :
    W (b*d) = 0 := by
  have ht : HasCompactSupport ((b*d):(Matrix (Fin a) (Fin a) F) → ℂ) := by
    apply HasCompactSupport.of_support_subset_isCompact (show IsCompact _ from hb)
    intro x hx
    apply subset_tsupport
    show b x ≠ 0
    intro h
    apply hx
    change b x * d x = 0
    rw [h,zero_mul]
  have hl : IsLocallyConstant (fun g => pull g (b*d)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have he : Tendsto (fun u : (Matrix (Fin a) (Fin a) F)ˣ => u*g⁻¹) (𝓝 g) (𝓝 1) := by
      simpa using (continuous_id.mul_const g⁻¹).tendsto g
    filter_upwards [he.eventually (stable (b*d) ht)] with u hu
    apply LocallyConstant.ext
    intro z
    rw [hp,hp]
    have e := hu (ad g z)
    rw [← ad_mul,inv_mul_cancel_right] at e
    exact e
  refine finiteAvg μ _ hk ho (ho.measure_pos μ ⟨1,H.one_mem⟩) _ hl W _ (fun g => hw g _ ht) ?_
    hk.measure_lt_top.ne
  intro z
  have eq : ∀ᵐ g ∂μ.restrict (H:Set (Matrix (Fin a) (Fin a) F)ˣ), pull g (b*d) z = b z * d (ad g z) := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with g hg
    rw [hp]
    change b (ad g z) * d (ad g z) = _
    rw [hst g hg]
  rw [integral_congr_ae eq,integral_const_mul]
  by_cases h : z ∈ tsupport (b:(Matrix (Fin a) (Fin a) F) → ℂ)
  · rw [hz z h,mul_zero]
  · rw [show b z=0 from image_eq_zero_of_notMem_tsupport h,zero_mul]
end EH47

open Matrix Filter MeasureTheory Metric Topology EH47
open scoped Matrix.Norms.Operator
set_option maxHeartbeats 10000000 in
theorem Conjectures.EdgePublic.HcNonstationaryConjugationAverages : (by
  classical
  exact ((∀ (F:Type*) [NontriviallyNormedField F] (a:ℕ),
 let M := Matrix (Fin a) (Fin a) F
 (∀ A Z E:M, Matrix.trace ((A*Z-Z*A)*E)=Matrix.trace (A*(Z*E-E*Z))) ∧
 ∀ Z E:M, Z*E≠E*Z → ∃ A:M,
 Matrix.trace ((A*Z-Z*A)*E)≠0 ∧
 HasDerivAt (fun t:F => Matrix.trace ((1+t • A)*Z*(1+t • A)⁻¹*E))
   (Matrix.trace ((A*Z-Z*A)*E)) 0) ∧
(∀ (F:Type*) [NontriviallyNormedField F] [IsUltrametricDist F]
 [ProperSpace F] [CompleteSpace F] [SecondCountableTopology F]
 [MeasurableSpace F] [BorelSpace F] (a:ℕ) (π:F),
 0<‖π‖ → ‖π‖<1 →
 (∀ x:F, x≠0 → ∃ k:ℤ, ‖x‖=‖π‖^k) →
 let M := Matrix (Fin a) (Fin a) F
 letI : MeasurableSpace Mˣ := borel Mˣ
 let LC := LocallyConstant M ℂ
 let phase := fun (Z X v:M) (s:ℕ) =>
   Matrix.trace ((1+π^s • v)*Z*(1+π^s • v)⁻¹*X)
 let replace := fun (v:M) (o:Fin a × Fin a) (t:F) =>
   fun i l => if (i,l)=o then t else v i l
 ∀ (ψ:F → ℂ) (χ:M → LC) (pull:Mˣ → LC →ₗ[ℂ] LC),
 IsLocallyConstant ψ → ψ 0=1 → (∀ x y, ψ (x+y)=ψ x*ψ y) →
 (∀ x, ‖ψ x‖=1) → (∃ x, ψ x≠1) →
 (∀ X Z, χ X Z=ψ (Matrix.trace (Z*X))) →
 (∀ g f Z, pull g f Z=f ((g:M)*Z*(↑g⁻¹:M))) →
 ∀ (b:LC) (E:M), HasCompactSupport (b:M → ℂ) → E≠0 → E^a=0 →
 (∀ Z∈tsupport (b:M → ℂ), Z*E≠E*Z) →
 ∃ (s:ℕ) (H:Subgroup Mˣ) (O:Set M)
   (u v:ℕ) (K:Fin u → Set M) (Q:Fin v → Set M)
   (center:Fin v → M) (rad:Fin v → Fin a → Fin a → ℝ)
   (axis:Fin u → Fin v → Fin a × Fin a) (R:Fin u → Fin v → ℝ),
 0<s ∧ IsOpen (H:Set Mˣ) ∧ IsCompact (H:Set Mˣ) ∧
 (∀ g:Mˣ, g∈H ↔ ∃ w:M, (∀ i l, ‖w i l‖≤1) ∧ (g:M)=1+π^s • w) ∧
 (∀ g∈H, ∀ Z, b ((g:M)*Z*(↑g⁻¹:M))=b Z) ∧
 IsOpen O ∧ E∈O ∧
 (∀ k, IsCompact (K k) ∧ IsOpen (K k)) ∧
 (∀ k l, k≠l → Disjoint (K k) (K l)) ∧
 (⋃ k,K k)=tsupport (b:M → ℂ) ∧
 (∀ j, Q j={w:M | ∀ i l, ‖w i l-center j i l‖≤rad j i l}) ∧
 (∀ j i l, 0<rad j i l) ∧
 (∀ j, IsCompact (Q j) ∧ IsOpen (Q j)) ∧
 (∀ j l, j≠l → Disjoint (Q j) (Q l)) ∧
 (⋃ j,Q j)={w:M | ∀ i l, ‖w i l‖≤1} ∧
 (∀ k j, 0<R k j ∧ ∀ Z∈K k, ∀ X∈O, ∀ w∈Q j,
   let o := axis k j
   let c := center j o.1 o.2
   let r := rad j o.1 o.2
   let f := fun t:F => phase Z X (replace w o t) s
   (∀ t z:F, ‖t-c‖≤r → ‖z-c‖≤r →
     ‖f t-f z‖=(R k j/r)*‖t-z‖) ∧
   (∀ y:F, ‖y-f c‖≤R k j → ∃ t:F, ‖t-c‖≤r ∧ f t=y)) ∧
 ∀ (μ:MeasureTheory.Measure Mˣ) [μ.IsHaarMeasure],
 (∃ ε:ℝ, 0<ε ∧ ∀ X∈O, ∀ c:F, 0<‖c‖ → ‖c‖<ε →
   ∀ Z∈tsupport (b:M → ℂ),
     (∫ g in (H:Set Mˣ), ψ (Matrix.trace ((g:M)*Z*(↑g⁻¹:M)*(c⁻¹ • X))) ∂μ)=0) ∧
 ∀ (X:ℕ → M) (c:ℕ → Fˣ),
 Filter.Tendsto (fun j => ‖(c j:F)‖) Filter.atTop (nhds 0) →
 Filter.Tendsto (fun j => (c j:F) • X j) Filter.atTop (nhds E) →
 ∃ J:ℕ, ∀ j≥J, ∀ W:LC →ₗ[ℂ] ℂ,
 (∀ g (f:LC), HasCompactSupport (f:M → ℂ) → W (pull g f)=W f) →
 W (b*χ (X j))=0))) := by
  classical
  refine ⟨EH47.first,?_⟩
  intro F _ _ _ _ _ _ _ a π hπ hp _ M LC phase replace ψ χ pull hc h0 hm _ hn hχ hpu b E hb _ _ ne
  let : MeasurableSpace Mˣ := borel Mˣ
  let : BorelSpace Mˣ := ⟨rfl⟩
  obtain ⟨w,hw⟩ := hn
  have wn : w ≠ 0 := by rintro rfl; exact hw h0
  obtain ⟨q,hq,hq2,sh⟩ := shift hc hm w wn
  let D := tsupport (b:M → ℂ)
  have ok : IsOpen D := by
    have h : IsClosed (Function.support (b:M → ℂ)) :=
      (b.isLocallyConstant.isOpen_fiber 0).isClosed_compl
    change IsOpen (closure _)
    rw [h.closure_eq]
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    filter_upwards [b.isLocallyConstant.eventually_eq z] with y hy
    change b y ≠ 0
    exact fun h => hz (hy.symm.trans h)
  let A := fun o : Fin a × Fin a => Matrix.single o.1 o.2 (1:F)
  have loc (z : D) : ∃ (U V : Set M) (o : Fin a × Fin a) (l : F),
      IsOpen U ∧ IsCompact U ∧ z.val ∈ U ∧ IsOpen V ∧ E ∈ V ∧ l ≠ 0 ∧
      ∀ᶠ p : F in 𝓝 0, ∀ Z ∈ U, ∀ X ∈ V, ∀ B ∈ ballM a F,
      ∀ t u : F, ‖t‖ ≤ ‖p‖ → ‖u‖ ≤ ‖p‖ →
      ‖ph (A o) Z X (p • B) t - ph (A o) Z X (p • B) u - (t-u)*l‖ ≤ q * ‖l‖ * ‖t-u‖ := by
    obtain ⟨i,j,hl,hd⟩ := EH47.axis z.val E (ne _ z.property)
    obtain ⟨S,hs,U,hu,V,hv,B,hb',est⟩ :=
      estimate' (A (i,j)) z.val E _ hl q hq (by unfold ph; simp only [zero_add]; exact hd)
    obtain ⟨U',ou,cu,zu,su⟩ := box F hu
    obtain ⟨V',ov,_,ev,sv⟩ := box F hv
    obtain ⟨r,hr,rs⟩ := nhds_basis_closedBall.mem_iff.mp hs
    refine ⟨U',V',(i,j),_,ou,cu,zu,ov,ev,hl,?_⟩
    filter_upwards [smallM hb',closedBall_mem_nhds (0:F) hr] with p hbp hpr Z hz X hx W hw t u ht ha
    rw [mem_closedBall,dist_zero_right] at hpr
    exact est Z (su hz) X (sv hx) _ (hbp W hw) t (rs (by simpa using ht.trans hpr))
      u (rs (by simpa using ha.trans hpr))
  choose U V o l prop using loc
  obtain ⟨n,K,cover,pk,dk⟩ := parts M D D U hb ok (fun i => ⟨(prop i).1,(prop i).2.1⟩)
    (fun z hz => Set.mem_iUnion.mpr ⟨⟨z,hz⟩,(prop ⟨z,hz⟩).2.2.1⟩)
  choose j hj using fun k => (pk k).2.2
  let O := ⋂ k, V (j k)
  have oo : IsOpen O := isOpen_iInter_of_finite fun k => (prop (j k)).2.2.2.1
  have oe : E ∈ O := Set.mem_iInter.mpr fun k => (prop (j k)).2.2.2.2.1
  have ln (k) := (prop (j k)).2.2.2.2.2.1
  have gt : ∀ᶠ g : Mˣ in 𝓝 1, (∀ Z,b (ad g Z) = b Z) ∧
      ∀ k, ∀ Z ∈ K k, ad g Z ∈ U (j k) :=
    (stable b hb).and (eventually_all.mpr fun k => tube (prop _).1 (pk k).1 (hj k))
  have st := subgroup (V := {g : Mˣ | (∀ Z,b (ad g Z) = b Z) ∧
      ∀ k, ∀ Z ∈ K k, ad g Z ∈ U (j k)}) gt
  have tp := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp
  obtain ⟨s,sp,hg,hs⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((tp.eventually st).and (eventually_all.mpr fun k => tp.eventually (prop (j k)).2.2.2.2.2.2))).exists
  let p := π^s
  have pn : p ≠ 0 := pow_ne_zero _ (norm_pos_iff.mp hπ)
  obtain ⟨H,oh,ch,good,hH,full⟩ := hg pn
  refine ⟨s,H,O,n,1,K,fun _ => ballM a F, fun _ => 0, fun _ _ _ => 1,
    fun k _ => o (j k),fun k _ => ‖p*l (j k)‖,sp,oh,ch,hH,fun g hg => (good hg).1,oo,oe,
    fun k => ⟨(pk k).1,(pk k).2.1⟩,dk,cover,?_,fun _ _ _ => zero_lt_one,
    fun _ => ballprop.symm,fun i j h => False.elim (h (Subsingleton.elim i j)),?_,?_,?_⟩
  · intro i
    ext v
    change (∀ i j, ‖v i j‖ ≤ 1) ↔ (∀ i j, ‖v i j-(0 : F)‖ ≤ 1)
    simp only [sub_zero]
  · apply Set.Subset.antisymm
    · exact Set.iUnion_subset fun _ => Set.Subset.rfl
    · intro z hz
      exact Set.mem_iUnion.mpr ⟨0,hz⟩
  · intro k _
    refine ⟨norm_pos_iff.mpr (mul_ne_zero pn (ln k)),?_⟩
    intro Z hz X hx B hB
    let i := o (j k)
    let W : M := replace B i 0
    have hw' : W ∈ ballM a F := by
      intro r t
      change ‖if (r,t)=i then (0:F) else B r t‖ ≤ 1
      split
      · simp
      · exact hB r t
    have eq (t : F) : phase Z X (replace B i t) s = ph (A i) Z X (p • W) (p*t) := by
      have e : p • (show M from replace B i t) = p • W + (p*t) • A i := by
        ext r u
        have ax : A i r u = if (r,u)=i then (1:F) else 0 := by
          simp [A,Matrix.single_apply, Prod.ext_iff,eq_comm]
        rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply,ax]
        by_cases h : (r,u)=i <;> simp [W,replace,h]
      change trace ((1+p • (show M from replace B i t))*Z*(1+p • (show M from replace B i t))⁻¹*X) = _
      rw [e];rfl
    have est := hs k Z (hj k hz) X (Set.mem_iInter.mp hx k) W hw'
    have he := EH47Aux.scaled (ph (A i) Z X (p • W)) p _ pn (ln k) (by
      intro t u ht hu
      exact (est _ _ ht hu).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hq2 (norm_nonneg _)) (norm_nonneg _)))
    change (∀ t z:F, ‖t-0‖≤1 → ‖z-0‖≤1 →
        ‖phase Z X (replace B i t) s-phase Z X (replace B i z) s‖=(‖p*l (j k)‖/1)*‖t-z‖) ∧
      (∀ y:F, ‖y-phase Z X (replace B i 0) s‖≤‖p*l (j k)‖ → ∃ t:F, ‖t-0‖≤1 ∧ phase Z X (replace B i t) s=y)
    simpa only [sub_zero,div_one,eq,mul_zero] using he
  intro μ _
  have he : ∀ᶠ c : F in 𝓝 0, ∀ k, ‖w*c/l (j k)‖ ≤ ‖p‖ := by
    refine eventually_all.mpr fun k => ?_
    have ht : Continuous (fun c:F => w*c/l (j k)) := by fun_prop
    filter_upwards [(ht.tendsto 0).eventually
      (show ∀ᶠ t in 𝓝 (w*0/l (j k)), ‖t‖ ≤ ‖p‖ by
        rw [mul_zero,zero_div];simpa [mem_closedBall] using
          (show ∀ᶠ t in 𝓝 (0:F), t ∈ closedBall (0:F) ‖p‖ from closedBall_mem_nhds _ (norm_pos_iff.mpr pn)))]
      with c hc
    exact hc
  obtain ⟨ε,hε,e⟩ := Metric.mem_nhds_iff.mp he
  have vanish (X : M) (hx : X ∈ O) (c : F) (hc : 0 < ‖c‖) (hc' : ‖c‖<ε)
      (Z : M) (hz : Z ∈ D) :
      (∫ g in (H:Set Mˣ), ψ (trace (ad g Z * (c⁻¹ • X))) ∂μ)=0 := by
    rw [← cover] at hz
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hz
    let i := o (j k)
    let t := w*c/l (j k)
    have ht : ‖t‖ ≤ ‖p‖ := e (show c ∈ Metric.ball (0:F) ε by simpa using hc') k
    have hB : (t/p) • A i ∈ ballM a F := by
      intro u v
      have h : ‖t/p‖ ≤ 1 := by rw [norm_div, div_le_one (norm_pos_iff.mpr pn)]; exact ht
      rw [Matrix.smul_apply]
      by_cases e : i.1 = u ∧ i.2 = v <;> simp [A,Matrix.single_apply,e]
      simpa using h
    obtain ⟨g,hg,eg⟩ := full _ hB
    change (g:M)=1+p • ((t/p) • A i) at eg
    rw [smul_smul,mul_div_cancel₀ _ pn] at eg
    refine shiftIntegral μ H oh.measurableSet _ g hg (ψ w) hw ?_
    intro u hu
    have eu := (good hu).2 k Z hk
    have es := hs k (ad u Z) eu X (Set.mem_iInter.mp hx k) 0 (fun i j => by simp) t 0 ht (by simp)
    rw [smul_zero,sub_zero] at es
    have eq := sh _ (ln k) c (norm_pos_iff.mp hc) (ph (A i) (ad u Z) X 0) es
    have inv : (↑g⁻¹:M)=(g:M)⁻¹ := (Matrix.inv_eq_right_inv g.val_inv).symm
    rw [show ad (g*u) Z = ad g (ad u Z) from EH47.ad_mul g u Z]
    simp only [mul_smul_comm,trace_smul,smul_eq_mul]
    change ψ (c⁻¹ * trace ((g:M)*ad u Z*(↑g⁻¹:M)*X))=_
    rw [inv,eg]
    simpa only [ph,zero_add,zero_smul,add_zero,inv_one,one_mul,mul_one,t] using eq
  refine ⟨⟨ε,hε,vanish⟩,?_⟩
  intro X c h1 h2
  obtain ⟨J,hJ⟩ := eventually_atTop.1 ((h1.eventually (gt_mem_nhds hε)).and
    (h2.eventually (oo.eventually_mem oe)))
  refine ⟨J,fun n hn W hw => ?_⟩
  refine kill μ H oh ch b (χ (X n)) hb (fun g hg => (good hg).1) ?_ pull hpu W hw
  intro Z hz
  simp_rw [hχ]
  have h := vanish _ (hJ n hn).2 _ (norm_pos_iff.mpr (c n).ne_zero) (hJ n hn).1 Z hz
  simpa only [inv_smul_smul₀ (c n).ne_zero] using h
