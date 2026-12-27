import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup087PdSplit

section zPdCohomology

/- Adapted from Cohomology.lean, F3bgcWeilTwoFullModulusMoment by @zhengjieji,
   Goldbach 5827b4f858 (Apache-2.0). Generalized to arbitrary odd primes. -/
open FullMoment

namespace DSWBlock.Phase.Forms
variable [BasePrime]
open TgfqtLongProof.EvalSum Dwork Finset DSWBlock.Phase.Germ
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {r l : Radius} {T R : Finset I}
    {W : J → Index I} {b : J → K} {e : Order I} {d : ℕ}

abbrev BanachForms (I : Type) [Fintype I] (r : Radius) (d : ℕ) :=
  Coh.graded (space (weights I r)) d

abbrev Raw (I : Type) (d : ℕ) := Level I d → Index I → K

def raw (I : Type) [Fintype I] (r : Radius) (d : ℕ) : BanachForms I r d →ₗ[K] Raw I d where
  toFun x := fun s i => x s i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma raw_injective : Function.Injective (raw I r d) :=
  fun _ _ h => funext fun s => WeightedC0.ext fun i => congrFun (congrFun h s) i

lemma raw_inclusion (hl : l.r ≤ r.r) (x : BanachForms I r d) :
    raw I l d (inclusion I hl d x) = raw I r d x := rfl

omit [BasePrime] in
lemma common_radius (l r : Radius) : ∃ q : Radius, q.r ≤ l.r ∧ q.r ≤ r.r := by
  rcases le_total l.r r.r with h|h
  · exact ⟨l,le_rfl,h⟩
  · exact ⟨r,h,le_rfl⟩

def collect (B : ∀ r : Radius, Submodule K (BanachForms I r d))
    (h : ∀ {r l : Radius} (hl : l.r ≤ r.r) ⦃x⦄, x ∈ B r → inclusion I hl d x ∈ B l) :
    Submodule K (Raw I d) where
  carrier := {x | ∃ r, ∃ y ∈ B r, raw I r d y = x}; add_mem' := by
    rintro _ _ ⟨r,x,hx,rfl⟩ ⟨l,y,hy,rfl⟩
    obtain ⟨q,hq,hq'⟩ := common_radius r l
    refine ⟨q,_,(B q).add_mem (h hq hx) (h hq' hy),?_⟩
    rw [map_add,raw_inclusion,raw_inclusion]
  zero_mem' := ⟨⟨2, by norm_num⟩,0,Submodule.zero_mem _,map_zero _⟩
  smul_mem' := by
    rintro c _ ⟨r,x,hx,rfl⟩
    exact ⟨r,_,(B r).smul_mem c hx,map_smul _ _ _⟩

lemma stable_kernel (hl : l.r ≤ r.r) {x : BanachForms I r d}
    (hx : x ∈ LinearMap.ker (diff r T R b W e d)) :
    inclusion I hl d x ∈ LinearMap.ker (diff l T R b W e d) := by
  rw [LinearMap.mem_ker] at hx ⊢
  rw [← diff_natural,hx,map_zero]

lemma stable_boundary (hl : l.r ≤ r.r) {x : BanachForms I r d}
    (hx : x ∈ Coh.boundaries (diff r T R b W e) d) :
    inclusion I hl d x ∈ Coh.boundaries (diff l T R b W e) d := by
  cases d with
  | zero =>
    rw [Coh.boundaries, Submodule.mem_bot] at hx ⊢
    rw [hx,map_zero]
  | succ d =>
    obtain ⟨y,rfl⟩ := hx
    exact ⟨inclusion I hl d y,(diff_natural hl T R b W e d y).symm⟩

def daggerCycles (T R : Finset I) (b : J → K) (W : J → Index I) (e : Order I) (d : ℕ) :
    Submodule K (Raw I d) :=
  collect (fun r => LinearMap.ker (diff r T R b W e d)) (fun hl _ => stable_kernel hl)

def daggerBoundaries (T R : Finset I) (b : J → K) (W : J → Index I) (e : Order I) (d : ℕ) :
    Submodule K (Raw I d) :=
  collect (fun r => Coh.boundaries (diff r T R b W e) d) (fun hl _ => stable_boundary hl)

lemma dagger_contains (T R : Finset I) (b : J → K) (W : J → Index I) (e : Order I) (d : ℕ) :
    daggerBoundaries T R b W e d ≤ daggerCycles T R b W e d := by
  rintro x ⟨r,y,hy,rfl⟩
  exact ⟨r,y,Coh.boundary_le (diff_squared r T R b W e) d hy,rfl⟩

lemma daggerBoundary_iff (x : BanachForms I r d) :
    raw I r d x ∈ daggerBoundaries T R b W e d ↔ DaggerBoundary r T R b W e d x := by
  constructor
  · rintro ⟨l,y,hy,he⟩
    obtain ⟨q,hq,hq'⟩ := common_radius r l
    have he' : inclusion I hq d x = inclusion I hq' d y := by
      apply raw_injective
      rw [raw_inclusion,raw_inclusion,he]
    exact ⟨q,hq,he'.symm ▸ stable_boundary hq' hy⟩
  · rintro ⟨l,hl,hx⟩
    exact ⟨l,_,hx,raw_inclusion hl x⟩

abbrev daggerH (T R : Finset I) (b : J → K) (W : J → Index I) (e : Order I) (d : ℕ) :=
  daggerCycles T R b W e d ⧸ LinearMap.range (Submodule.inclusion (dagger_contains T R b W e d))

def daggerClass (T R : Finset I) (b : J → K) (W : J → Index I) (e : Order I) (d : ℕ) :
    daggerCycles T R b W e d →ₗ[K] daggerH T R b W e d :=
  (LinearMap.range (Submodule.inclusion (dagger_contains T R b W e d))).mkQ

lemma daggerClass_zero (x : daggerCycles T R b W e d) :
    daggerClass T R b W e d x = 0 ↔ x.val ∈ daggerBoundaries T R b W e d := by
  rw [daggerClass,← LinearMap.mem_ker,Submodule.ker_mkQ]
  constructor
  · rintro ⟨y,rfl⟩
    exact y.property
  · intro hx
    exact ⟨⟨x.val,hx⟩,rfl⟩

section Injection
variable {U : FredFamily (weights I r)} {S : Finset K} {k : ℕ}

abbrev simultaneousD (hc : Compatible U T R b W e) (S : Finset K) (k : ℕ) :=
  fun z : ↥S => spectralDiff hc z.val k

abbrev simultaneousSquared (hc : Compatible U T R b W e) (S : Finset K) (k : ℕ) :=
  fun z : ↥S => spectral_squared hc z.val k

def gatherCycle (hc : Compatible U T R b W e) (S : Finset K) (k d : ℕ) :
    Coh.simultaneousCycles (simultaneousD hc S k) d →ₗ[K] daggerCycles T R b W e d := by
  let pre := LinearMap.pi (fun z : ↥S => (LinearMap.ker (spectralDiff hc z.val k d)).subtype.comp
    (LinearMap.proj (φ := fun z : ↥S => LinearMap.ker (spectralDiff hc z.val k d)) z))
  refine ((raw I r d).comp ((gather U S k d).comp pre)).codRestrict _ ?_
  intro x
  refine ⟨r,gather U S k d (pre x),?_,rfl⟩
  rw [LinearMap.mem_ker]
  have h0 : (fun z : ↥S => restrictD hc.commutes z.val k d (pre x z)) = 0 :=
    funext fun z => (x z).property
  rw [diff,gather_natural hc.commutes,h0,map_zero]

def gatherClass (hc : Compatible U T R b W e) (S : Finset K) (k d : ℕ) :
    Coh.simultaneousCycles (simultaneousD hc S k) d →ₗ[K] daggerH T R b W e d :=
  (daggerClass T R b W e d).comp (gatherCycle hc S k d)

lemma gatherClass_zero (hc : Compatible U T R b W e)
    (x : Coh.simultaneousCycles (simultaneousD hc S k) d) :
    gatherClass hc S k d x = 0 ↔
      DaggerBoundary r T R b W e d (gather U S k d (fun z => (x z).val)) := by
  rw [gatherClass,LinearMap.comp_apply,daggerClass_zero]
  exact daggerBoundary_iff (gather U S k d (fun z => (x z).val))

lemma gather_boundaries (hc : Compatible U T R b W e)
    (x : ∀ z : ↥S, spectralWedge U z.val k d)
    (hx : ∀ z, x z ∈ Coh.boundaries (spectralDiff hc z.val k) d) :
    gather U S k d x ∈ Coh.boundaries (diff r T R b W e) d := by
  cases d with
  | zero =>
    simp only [Coh.boundaries,Submodule.mem_bot] at hx ⊢
    rw [show x = 0 from funext hx,map_zero]
  | succ d =>
    change ∀ z, ∃ y, restrictD hc.commutes z.val k d y = x z at hx
    choose y hy using hx
    refine ⟨gather U S k d y,?_⟩
    rw [diff,gather_natural hc.commutes,funext hy]

lemma classMap_ker_le (hc : Compatible U T R b W e) (S : Finset K) (k d : ℕ) :
    LinearMap.ker (Coh.classMap (simultaneousSquared hc S k) d) ≤
      LinearMap.ker (gatherClass hc S k d) := by
  intro x hx
  have hm := (Coh.classMap_zero (simultaneousSquared hc S k) d x).mp hx
  exact (gatherClass_zero hc x).mpr
    ⟨r,le_rfl,stable_boundary le_rfl (gather_boundaries hc (fun z => (x z).val) hm)⟩

def cohomologyMap (hc : Compatible U T R b W e) (S : Finset K) (k d : ℕ) :
    Coh.simultaneousH (simultaneousSquared hc S k) d →ₗ[K] daggerH T R b W e d :=
  LinearMap.liftOfSurjective (Coh.classMap_surj (simultaneousSquared hc S k) d)
    ⟨gatherClass hc S k d,classMap_ker_le hc S k d⟩

lemma cohomologyMap_apply (hc : Compatible U T R b W e)
    (x : Coh.simultaneousCycles (simultaneousD hc S k) d) :
    cohomologyMap hc S k d (Coh.classMap (simultaneousSquared hc S k) d x) =
      gatherClass hc S k d x :=
  LinearMap.equivOfSurjective_apply _ (classMap_ker_le hc S k d)

theorem cohomologyMap_injective (hc : Compatible U T R b W e) (hg : Gains U)
    {Q : ↥S → FredFamily (weights I r)} (g : ∀ z : ↥S, Splits U (Q z) z.val k)
    (d : ℕ) : Function.Injective (cohomologyMap hc S k d) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v
  obtain ⟨x,rfl⟩ := Coh.classMap_surj (simultaneousSquared hc S k) d v
  rw [cohomologyMap_apply,gatherClass_zero,Coh.classMap_zero]
  exact spectral_injective hc hg g d (fun z => (x z).val)


lemma cohomology_dim_bound (hc : Compatible U T R b W e) (hg : Gains U)
    {Q : ↥S → FredFamily (weights I r)} (g : ∀ z : ↥S, Splits U (Q z) z.val k)
    (d : ℕ) (hfd : ∀ z ∈ S, ∀ t, FiniteDimensional K (genEigenspace (U t) z k))
    [FiniteDimensional K (daggerH T R b W e d)] :
    (∑ z : ↥S, Coh.hdim (spectralDiff hc z.val k) d) ≤
      Module.finrank K (daggerH T R b W e d) := by
  have hfin (z : ↥S) (n : ℕ) : FiniteDimensional K (spectralWedge U z.val k n) := by
    have ht := hfd z.val z.property
    exact inferInstance
  have hx := LinearMap.finrank_le_finrank_of_injective (cohomologyMap_injective hc hg g d)
  rw [Coh.simultaneous_dim] at hx
  exact hx

lemma spectral_exact (hc : Compatible U T R b W e) (hg : Gains U)
    {z : K} {P : FredFamily (weights I r)} (hs : Splits U P z k)
    (d : ℕ) (he : daggerCycles T R b W e d ≤ daggerBoundaries T R b W e d) :
    Coh.ExactAt (spectralDiff hc z k) d := by
  intro x hx
  have hx' : raw I r d (toSpace U z k d x) ∈ daggerCycles T R b W e d := by
    refine ⟨r,toSpace U z k d x,?_,rfl⟩
    rw [LinearMap.mem_ker,← spectral_natural hc,hx,map_zero]
  obtain ⟨l,hl,hx''⟩ := (daggerBoundary_iff _).mp (he hx')
  obtain ⟨n,hn⟩ := hc.cross_boundary hg hl d _ hx''
  cases d with
  | zero =>
    rw [Coh.boundaries,Submodule.mem_bot] at hn ⊢
    rw [← pullBack_self hs n 0 x,hn,map_zero]
  | succ d =>
    obtain ⟨y,hy⟩ := hn
    refine ⟨pullBack hs n d y,?_⟩
    rw [spectralDiff,← pullBack_natural,hy,pullBack_self]

end Injection

end
end DSWBlock.Phase.Forms

end zPdCohomology

section zPdRaw

/- Adapted from Dagger, Cohomology, F3bgcWeilTwoFullModulusMoment by @zhengjieji,
   Goldbach 5827b4f858 (Apache-2.0). Generalized to arbitrary odd primes. -/
open FullMoment
noncomputable section
open scoped Classical
variable [DSWBlock.Phase.BasePrime]
namespace DSWBlock.Phase.Affine
open Dwork Filter Topology
abbrev K := ℂ_[pz]
variable {I : Type} {d : I → ℕ} {f g : I → K}

def OC (d : I → ℕ) (f : I → K) : Prop :=
  ∃ ρ C : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 ≤ C ∧ ∀ i, ‖f i‖ ≤ C * ρ^(d i)

lemma OC.of_weighted {R : ℝ} (hR : 1 < R)
    (x : WeightedC0 pz I (fun i => ⟨R^(d i), pow_pos (by linarith : 0 < R) _⟩)) :
    OC d x := by
  have hR' : 0 < R := by linarith
  refine ⟨R⁻¹, ‖x‖, by positivity, inv_lt_one_of_one_lt₀ hR, norm_nonneg _, fun i => ?_⟩
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact WeightedC0.term_le_norm x i

lemma OC.to_weighted (hf : OC d f) (hd : Tendsto d cofinite atTop) :
    ∃ R : ℝ, ∃ hR : 1 < R,
      ∃ x : WeightedC0 pz I (fun i => ⟨R^(d i), pow_pos (by linarith : 0 < R) _⟩),
        ∀ i, x i = f i := by
  obtain ⟨ρ,C,hρ,hρ1,hC,hf⟩ := hf
  obtain ⟨R,hR,hRρ⟩ := exists_between ((one_lt_inv₀ hρ).mpr hρ1)
  have hR' : 0 < R := by linarith
  have hρR : ρ * R < 1 := by
    rw [mul_comm]
    rw [← one_div] at hRρ
    exact (lt_div_iff₀ hρ).mp hRρ
  refine ⟨R,hR,⟨f,?_⟩,fun _ => rfl⟩
  have he := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hρR).comp hd).const_mul C
  rw [mul_zero] at he
  refine squeeze_zero (fun i => by dsimp; positivity) ?_ he
  intro i
  change ‖f i‖ * R^(d i) ≤ C * (ρ * R)^(d i)
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hf i) (by positivity)

lemma OC.add (hf : OC d f) (hg : OC d g) : OC d (fun i => f i + g i) := by
  obtain ⟨ρ,C,hρ,hρ1,hC,hf⟩ := hf
  obtain ⟨σ,D,hσ,hσ1,hD,hg⟩ := hg
  refine ⟨max ρ σ,C+D,lt_max_of_lt_left hρ,max_lt hρ1 hσ1,by positivity,fun i => ?_⟩
  rw [add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((hf i).trans ?_) ((hg i).trans ?_))
  · gcongr
    exact le_max_left _ _
  · gcongr
    exact le_max_right _ _

lemma OC.neg (hf : OC d f) : OC d (fun i => -f i) := by
  obtain ⟨ρ,C,hρ,hρ1,hC,hf⟩ := hf
  exact ⟨ρ,C,hρ,hρ1,hC,fun i => by rw [norm_neg]; exact hf i⟩

lemma OC.sub (hf : OC d f) (hg : OC d g) : OC d (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

omit [BasePrime] in
lemma shrink_exp {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) {L : ℕ} (hL : 0 < L) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ σ^L = ρ := by
  refine ⟨ρ^((L:ℝ)⁻¹), by positivity, Real.rpow_lt_one hρ.le hρ1 (by positivity), ?_⟩
  rw [← Real.rpow_mul_natCast hρ.le,inv_mul_cancel₀ (by positivity),Real.rpow_one]

lemma OC.dilate {J : Type} {e : J → ℕ} {f : I → K} (hf : OC d f)
    (u : J → I) {M : ℕ} (hM : 0 < M) (h : ∀ z, e z ≤ M*d (u z)) :
    OC e (fun z => f (u z)) := by
  obtain ⟨ρ,C,hρ,hρ1,hC,hf⟩ := hf
  obtain ⟨σ,hσ,hσ1,he⟩ := shrink_exp hρ hρ1 hM
  refine ⟨σ,C,hσ,hσ1,hC,fun z => (hf _).trans ?_⟩
  rw [← he,← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hσ.le hσ1.le (h z)) hC

lemma OC.zero (e : I → ℕ) : OC e 0 := by
  refine ⟨1/2,0,by norm_num,by norm_num,le_rfl,fun i => ?_⟩
  simp

end DSWBlock.Phase.Affine
namespace DSWBlock.Phase.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset DSWBlock.Phase.Germ
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {r l : Radius} {d : ℕ}

def OCForms (I : Type) [Fintype I] (d : ℕ) (x : Raw I d) :=
  ∀ s, Affine.OC total (x s)

lemma weighted_OC (x : TSeries pz I r) : Affine.OC total (fun u => x u) := by
  have h : Affine.OC (fun u : Index I => pz * total u) (fun u => x u) :=
    Affine.OC.of_weighted r.hi x
  exact h.dilate (fun u => u) (M := 1) (by decide) (fun u => by simpa using Nat.le_mul_of_pos_left (total u) pprime.pos)

lemma exists_series {f : Index I → K} (hf : Affine.OC total f) :
    ∃ r : Radius, ∃ x : TSeries pz I r, ∀ u, x u = f u := by
  have h : Affine.OC (fun u : Index I => pz * total u) f :=
    hf.dilate (fun u => u) (M := pz) pprime.pos (fun _ => le_rfl)
  have hd : Filter.Tendsto (fun u : Index I => pz * total u) Filter.cofinite Filter.atTop := by
    refine Filter.tendsto_atTop.mpr fun n => ?_
    filter_upwards [Filter.tendsto_atTop.mp (total_tendsto I) n] with u hu
    exact hu.trans (Nat.le_mul_of_pos_left _ pprime.pos)
  obtain ⟨R,hR,x,hx⟩ := h.to_weighted hd
  exact ⟨⟨R,hR⟩,x,hx⟩

lemma finite_radius {A : Type} [Fintype A] (f : A → Radius) :
    ∃ r : Radius, ∀ a, r.r ≤ (f a).r := by
  suffices ∀ s : Finset A, ∃ r : Radius, ∀ a ∈ s, r.r ≤ (f a).r by
    obtain ⟨r,hr⟩ := this univ
    exact ⟨r,fun a => hr a (mem_univ a)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨⟨2,by norm_num⟩,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨r,hr⟩ := ih
    obtain ⟨l,hl,hl'⟩ := common_radius (f a) r
    refine ⟨l,fun b hb => ?_⟩
    rcases mem_insert.mp hb with rfl|hb
    · exact hl
    · exact hl'.trans (hr b hb)

lemma oc_forms_iff (x : Raw I d) :
    OCForms I d x ↔ ∃ r : Radius, ∃ y : BanachForms I r d, raw I r d y = x := by
  constructor
  · intro hx
    choose r y hy using fun s => exists_series (hx s)
    obtain ⟨l,hl⟩ := finite_radius r
    exact ⟨l,fun s => Narrow.includeMap pz I (hl s) (y s),funext fun s => funext (hy s)⟩
  · rintro ⟨r,y,rfl⟩ s
    exact weighted_OC (y s)

def ocSubspace (I : Type) [Fintype I] (d : ℕ) : Submodule K (Raw I d) :=
  collect (fun _ => ⊤) (fun _ _ _ => Submodule.mem_top)

lemma mem_ocSubspace (x : Raw I d) : x ∈ ocSubspace I d ↔ OCForms I d x := by
  rw [oc_forms_iff]
  constructor
  · rintro ⟨r,y,_,rfl⟩
    exact ⟨r,y,rfl⟩
  · rintro ⟨r,y,rfl⟩
    exact ⟨r,y,Submodule.mem_top,rfl⟩

abbrev PowerSeriesCoeffs (I : Type) := Index I → K

def rawMov (m : Index I) : Module.End K (PowerSeriesCoeffs I) where
  toFun f u := if m ≤ u then f (u - m) else 0
  map_add' f g := by
    funext u
    by_cases h : m ≤ u <;> simp [h]
  map_smul' c f := by
    funext u
    by_cases h : m ≤ u <;> simp [h]

def rawShift (T : Finset I) (i : I) : Module.End K (PowerSeriesCoeffs I) where
  toFun f u := ((u i : K) + half pz T i) * f u
  map_add' f g := by funext u; simp [mul_add]
  map_smul' c f := by funext u; simp [mul_left_comm]

def rawPlain (T : Finset I) (b : J → K) (W : J → Index I) (i : I) :
    Module.End K (PowerSeriesCoeffs I) :=
  rawShift T i + ∑ j, ((W j i : K) * (dworkGamma pz * b j)) • rawMov (W j)

def rawDown (i : I) : Module.End K (PowerSeriesCoeffs I) where
  toFun f u := f (u + coord i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rawMixed (T R : Finset I) (b : J → K) (W : J → Index I) (i : I) :
    Module.End K (PowerSeriesCoeffs I) :=
  if i ∈ R then rawPlain T b W i
  else if i ∈ T then rawPlain T b W i else (rawDown i).comp (rawPlain T b W i)

def rawCoeff (T R : Finset I) (b : J → K) (W : J → Index I) (e : Order I)
    (U S : Finset I) : Module.End K (PowerSeriesCoeffs I) :=
  ∑ i, if i ∉ S ∧ U = insert i S then sign e S i • rawMixed T R b W i else 0

def rawDiff (T R : Finset I) (b : J → K) (W : J → Index I) (e : Order I) (d : ℕ) :
    Raw I d →ₗ[K] Raw I (d+1) :=
  matrixD (A := fun _ : Finset I => PowerSeriesCoeffs I) (rawCoeff T R b W e) d

lemma rawPlain_apply (T : Finset I) (b : J → K) (W : J → Index I) (i : I)
    (f : PowerSeriesCoeffs I) (u : Index I) :
    rawPlain T b W i f u =
      ((u i : K) + half pz T i) * f u +
        ∑ j, (W j i : K) * (dworkGamma pz * b j) * (if W j ≤ u then f (u - W j) else 0) := by
  rw [rawPlain,LinearMap.add_apply,LinearMap.sum_apply,Pi.add_apply,Finset.sum_apply]
  rfl

lemma rawMov_compat (m : Index I) (x : TSeries pz I r) (u : Index I) :
    mov pz r m x u = rawMov m (fun z => x z) u := by
  rw [apply_eq_tsum_matrixEntry]
  have he (j : Index I) : matrixEntry (mov pz r m) u j =
      if u = j + m then 1 else 0 := by
    change mov pz r m (basic pz r j) u = _
    rw [mov_basic,basic,WeightedC0.single_apply]
  change _ = if m ≤ u then x (u - m) else 0
  by_cases h : m ≤ u
  · rw [ite_eq_left h,tsum_eq_single (u-m),he,tsub_add_cancel_of_le h,ite_eq_left rfl,one_mul]
    intro j hj
    have hn : u ≠ j + m := fun hu => hj (by rw [hu,add_tsub_cancel_right])
    rw [he,ite_eq_right hn,zero_mul]
  rw [ite_eq_right h]
  refine Eq.trans (tsum_congr (g := fun _ => 0) ?_) (by simp)
  intro j
  have hn : u ≠ j + m := fun hu => h (by rw [hu]; exact le_add_self)
  rw [he,ite_eq_right hn,zero_mul]

lemma rawShift_compat (T : Finset I) (i : I) (x : TSeries pz I r) (u : Index I) :
    shiftE pz r T i x u = rawShift T i (fun z => x z) u := by
  have he (j : Index I) : matrixEntry (E pz r i) u j =
      (j i : K) * (if u = j then 1 else 0) := by
    change E pz r i (basic pz r j) u = _
    rw [E_basic,basic,WeightedC0.smul_apply,WeightedC0.single_apply]
  rw [shiftE,add_apply,WeightedC0.add_apply,apply_eq_tsum_matrixEntry,tsum_eq_single u,
    he,ite_eq_left rfl,mul_one,smul_apply,one_apply_eq_self,WeightedC0.smul_apply]
  · change _ = ((u i : K) + half pz T i) * x u
    rw [add_mul]
  · intro j hj
    rw [he,ite_eq_right (Ne.symm hj),mul_zero,zero_mul]

lemma rawPlain_compat (T : Finset I) (b : J → K) (W : J → Index I) (i : I)
    (x : TSeries pz I r) (u : Index I) :
    plain r T b W i x u = rawPlain T b W i (fun z => x z) u := by
  rw [plain,rawPlain,add_apply,WeightedC0.add_apply,LinearMap.add_apply,Pi.add_apply,
    rawShift_compat,linearFamilySum_apply,LinearMap.sum_apply,Finset.sum_apply]
  congr 1
  have hs (f : J → TSeries pz I r) : (∑ j, f j) u = ∑ j, f j u :=
    map_sum (WeightedC0.coordCLM (p := pz) (w := rad pz r) u) _ _
  rw [hs]
  refine sum_congr rfl fun j _ => ?_
  rw [point,smul_apply,WeightedC0.smul_apply,smul_apply,WeightedC0.smul_apply,
    LinearMap.smul_apply,Pi.smul_apply,rawMov_compat,smul_eq_mul]
  simp only [mul_assoc]

lemma rawMixed_compat (T R : Finset I) (b : J → K) (W : J → Index I) (i : I)
    (x : TSeries pz I r) (u : Index I) :
    mixed r T R b W i x u = rawMixed T R b W i (fun z => x z) u := by
  rw [mixed,rawMixed]
  split
  · exact rawPlain_compat T b W i x u
  rw [simple]
  split
  · exact rawPlain_compat T b W i x u
  next hi =>
    have he : mov pz r (coord i) (down pz r i (plain r T b W i x)) = plain r T b W i x :=
      DFunLike.congr_fun (keep_plain b W r hi) x
    have hz := congrArg (fun y : TSeries pz I r => y (u + coord i)) he
    rw [rawMov_compat,rawPlain_compat] at hz
    change (if coord i ≤ u + coord i then down pz r i (plain r T b W i x) (u + coord i - coord i) else 0) = _ at hz
    rw [ite_eq_left le_add_self,add_tsub_cancel_right] at hz
    exact hz

lemma rawCoeff_compat (T R : Finset I) (b : J → K) (W : J → Index I) (e : Order I)
    (U S : Finset I) (x : TSeries pz I r) (u : Index I) :
    coeff r T R b W e U S x u = rawCoeff T R b W e U S (fun z => x z) u := by
  rw [coeff,rawCoeff,linearFamilySum_apply,WeightedC0.sum_apply,LinearMap.sum_apply,Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  split
  · rw [smul_apply,WeightedC0.smul_apply,LinearMap.smul_apply,Pi.smul_apply,rawMixed_compat]
    rfl
  · rfl

def rawSeries (I : Type) [Fintype I] (r : Radius) :
    TSeries pz I r →ₗ[K] PowerSeriesCoeffs I where
  toFun x := fun z => x z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma rawDiff_compat (T R : Finset I) (b : J → K) (W : J → Index I) (e : Order I)
    (x : BanachForms I r d) :
    raw I r (d+1) (diff r T R b W e d x) = rawDiff T R b W e d (raw I r d x) :=
  matrix_natural (M := entries r T R b W e) (N := rawCoeff T R b W e)
    (B := fun _ : Finset I => PowerSeriesCoeffs I)
    (fun _ => rawSeries I r) (fun U S v => funext (rawCoeff_compat T R b W e U S v)) d x

variable {T R : Finset I} {b : J → K} {W : J → Index I} {e : Order I}

lemma rawDiff_OC {x : Raw I d} (hx : OCForms I d x) :
    OCForms I (d+1) (rawDiff T R b W e d x) := by
  obtain ⟨r,y,rfl⟩ := (oc_forms_iff _).mp hx
  exact (oc_forms_iff _).mpr ⟨r,_,rawDiff_compat _ _ _ _ _ y⟩

lemma rawDiff_squared {x : Raw I d} (hx : OCForms I d x) :
    rawDiff T R b W e (d+1) (rawDiff T R b W e d x) = 0 := by
  obtain ⟨r,y,rfl⟩ := (oc_forms_iff _).mp hx
  rw [← rawDiff_compat,← rawDiff_compat,diff_squared r T R b W e d,map_zero]

theorem daggerCycles_iff (x : Raw I d) :
    x ∈ daggerCycles T R b W e d ↔ OCForms I d x ∧ rawDiff T R b W e d x = 0 := by
  constructor
  · rintro ⟨r,y,hy,rfl⟩
    refine ⟨(oc_forms_iff _).mpr ⟨r,y,rfl⟩,?_⟩
    rw [← rawDiff_compat,LinearMap.mem_ker.mp hy,map_zero]
  · rintro ⟨hx,h⟩
    obtain ⟨r,y,rfl⟩ := (oc_forms_iff _).mp hx
    refine ⟨r,y,LinearMap.mem_ker.mpr ?_,rfl⟩
    apply raw_injective
    rw [rawDiff_compat,h,map_zero]

theorem daggerBoundaries_succ_iff (x : Raw I (d+1)) :
    x ∈ daggerBoundaries T R b W e (d+1) ↔
      ∃ y : Raw I d, OCForms I d y ∧ rawDiff T R b W e d y = x := by
  constructor
  · rintro ⟨r,y,⟨z,rfl⟩,rfl⟩
    exact ⟨raw I r d z,(oc_forms_iff _).mpr ⟨r,z,rfl⟩,(rawDiff_compat T R b W e z).symm⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨r,z,rfl⟩ := (oc_forms_iff _).mp hy
    exact ⟨r,_,⟨z,rfl⟩,rawDiff_compat _ _ _ _ _ z⟩

theorem daggerBoundaries_zero :
    daggerBoundaries T R b W e 0 = ⊥ := by
  refine bot_unique ?_
  rintro x ⟨r,y,hy,rfl⟩
  have hz : y = 0 := by simpa only [Coh.boundaries,Submodule.mem_bot] using hy
  rw [hz,map_zero]
  exact Submodule.zero_mem _

end
end DSWBlock.Phase.Forms

end

end zPdRaw
