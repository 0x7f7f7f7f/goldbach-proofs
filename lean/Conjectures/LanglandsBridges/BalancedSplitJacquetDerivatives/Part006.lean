import Mathlib
import Conjectures.LanglandsBridges.CosetCoinvariantModulus
import Conjectures.LanglandsBridges.BalancedSplitJacquetDerivatives.Part005

section
noncomputable section
namespace Jac65.PS
open MeasureTheory Filter Topology ValuativeRel
open scoped Classical
variable {K : Type} [Field K] {n : ℕ}

theorem gen_inv (p : Mat K (n+1)) (hp : IsPar 1 p) (g : Mat K (n+1)) (i : Fin (n+1)) :
    (p*g)⁻¹ i 0 = g⁻¹ i 0 * p⁻¹ 0 0 := by
  rw [Matrix.mul_inv_rev,Matrix.mul_apply,Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  intro j _ hj
  rw [hp.inv.2 j 0 (by simpa using Fin.pos_of_ne_zero hj),mul_zero]

theorem gen_column (H : Mat K n) (y : Vec K n) (hh : H.det ≠ 0) :
    ∀ i, (opCell H y)⁻¹ i 0 = (Fin.snoc (-y) (1:K) : Vec K (n+1)) i := by
  let v := (Fin.snoc (-y) (1:K) : Vec K (n+1))
  have h : (opCell H y).mulVec v = Pi.single 0 1 := by
    funext i
    rw [Matrix.mulVec,dotProduct,Fin.sum_univ_castSucc]
    induction i using Fin.succAboveCases (0 : Fin (n+1)) with
    | x => simp [opCell,cell_hit,v]
    | p i =>
      simp only [opCell,cell_miss]
      simp [v,Matrix.mulVec,dotProduct]
  have hh' : (opCell H y).det ≠ 0 := (cell_det _ _ _).mpr hh
  have he := congrArg (opCell H y)⁻¹.mulVec h
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hh'),
    Matrix.one_mulVec] at he
  intro i
  simpa [Matrix.mulVec,dotProduct,Pi.single_apply] using (congrFun he i).symm

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {r : K → ℝ} {χ : Fin (n+1) → K → ℂ}
  {f : F K (n+1)}

theorem gen_cont_inv {g : Mat K (n+1)} (hg : g.det ≠ 0) :
    ContinuousAt Inv.inv g := by
  apply continuousAt_matrix_inv
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ hg

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
theorem gen_nonzero (hf : f ∈ space r χ) (p : Mat K (n+1)) (hp : IsPar 1 p) (g : Mat K (n+1)) :
    f (p*g) = 0 ↔ f g = 0 := by
  have hs : induced r χ 1 f := hf
  constructor
  · intro h
    have he := hs.mult p⁻¹ (p*g) hp.inv
    rwa [h,mul_zero,← mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp.1),
      one_mul] at he
  · intro h
    rw [hs.mult p g hp,h,mul_zero]

def genCut {Y : Type} (c : Mat K (n+1) → Y) (f : F K (n+1)) (i : Y) : F K (n+1) :=
  fun g => if c g = i then f g else 0

theorem gen_partition {Y : Type} (c : Mat K (n+1) → Y) (hf : f ∈ space r χ)
    (hi : ∀ p, IsPar 1 p → ∀ g, g.det ≠ 0 → c (p*g) = c g)
    (hl : ∀ g : Mat K (n+1), g.det ≠ 0 → ∀ᶠ x in 𝓝 g, c x = c g) :
    (∀ i, genCut c f i ∈ space r χ) ∧ ∃ s : Finset Y, f = ∑ i ∈ s, genCut c f i := by
  obtain ⟨D,hD,hd,hcover⟩ := flag_compact K (n+1)
  have h : ∀ᶠ u in 𝓝 (1 : Mat K (n+1)), ∀ g ∈ D, c (g*u) = c g := by
    apply hD.eventually_forall_of_forall_eventually
    intro g hg
    have ht : Tendsto (fun x : Mat K (n+1) × Mat K (n+1) => x.2 * x.1)
        (𝓝 (1,g)) (𝓝 g) := by
      simpa using! (continuous_snd.mul continuous_fst).tendsto ((1 : Mat K (n+1)),g)
    filter_upwards [ht.eventually (hl _ (hd g hg)),(continuous_snd.tendsto
      ((1 : Mat K (n+1)),g)).eventually (hl _ (hd g hg))] with x h1 h2
    exact h1.trans h2.symm
  constructor
  · intro i
    refine ⟨fun g hg => by simp [genCut,hf.1 g hg],?_,?_⟩
    · have hd' : ∀ᶠ u in 𝓝 (1 : Mat K (n+1)), u.det ≠ 0 :=
        (continuous_id.matrix_det.continuousAt.eventually_ne (by simp))
      filter_upwards [h,hd',hf.2.1] with u hu hdu hf'
      intro g
      by_cases hg : g.det = 0
      · simp [genCut,hf',hf.1 g hg]
      obtain ⟨p,hp,hg'⟩ := hcover g hg
      have he := hu _ hg'
      rw [mul_assoc,hi _ hp _ (by rw [Matrix.det_mul]; exact mul_ne_zero hg hdu),hi _ hp _ hg] at he
      simp [genCut,he,hf']
    · intro p g hp hp'
      by_cases hg : g.det = 0
      · simp [genCut,hf.2.2 p g hp hp',hf.1 g hg]
      simp [genCut,hi _ ⟨hp,hp'⟩ _ hg,hf.2.2 p g hp hp',mul_ite]
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  have hfin : IsLocallyConstant (fun g : D => c g.val) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    exact fun g => (continuous_subtype_val.tendsto g).eventually (hl g (hd g g.property))
  let s := hfin.range_finite.toFinset
  refine ⟨s,?_⟩
  funext g
  rw [Finset.sum_apply]
  by_cases hg : g.det = 0
  · simp [genCut,hf.1 g hg]
  obtain ⟨p,hp,hg'⟩ := hcover g hg
  have hmem : c g ∈ s := (hfin.range_finite.mem_toFinset).mpr ⟨⟨_,hg'⟩,hi _ hp _ hg⟩
  simp [genCut,hmem]


end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory Filter Topology ValuativeRel
open scoped Classical

variable {K : Type} [Field K] {n : ℕ}

private def genY (g : Mat K (n+1)) : Vec K n :=
  fun i => -(g⁻¹ i.castSucc 0) / g⁻¹ (Fin.last n) 0

private theorem genY_cell (H : Mat K n) (hh : H.det ≠ 0) (y : Vec K n) :
    genY (opCell H y) = y := by
  funext i
  simp [genY,gen_column _ _ hh]

private theorem genY_par (p : Mat K (n+1)) (hp : IsPar 1 p) (g : Mat K (n+1)) :
    genY (p*g) = genY g := by
  funext i
  rw [genY,genY,gen_inv p hp,gen_inv p hp,← neg_mul,
    mul_div_mul_right _ _ (par_diag_ne hp.inv 0)]

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {r : K → ℝ} {χ : Fin (n+1) → K → ℂ}
  {f : F K (n+1)}

private theorem genY_cont (hf : f ∈ stage r χ 1) (g : Mat K (n+1))
    (hg : g.det ≠ 0) (hne : f g ≠ 0) : ContinuousAt genY g := by
  obtain ⟨j,H,t,p,hH,hp,he,_,hj⟩ := orbit g hg
  have hz : j = 0 := by
    by_contra hh
    exact hne (he.symm ▸ ((gen_nonzero hf.1 p hp _).mpr
      (hf.2 j (Fin.pos_of_ne_zero hh) H hH t)))
  subst j
  have hx (i : Fin (n+1)) : ContinuousAt (fun u : Mat K (n+1) => u⁻¹ i 0) g :=
    (continuous_id.matrix_elem i 0).continuousAt.comp (gen_cont_inv hg)
  exact continuousAt_pi.mpr fun i => (hx i.castSucc).neg.div (hx _) hj




variable [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

theorem decompose (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K)
    (hu : IsOpen U) (hc : IsCompact U) (hn : U.Nonempty)
    (χ : Fin (n+1) → K → ℂ) (hχ : Chars χ)
    (f : F K (n+1)) (hf : f ∈ stage (absK μ U) χ 1) :
    f ∈ Submodule.span ℂ {g : F K (n+1) | g ∈ stage (absK μ U) χ 1 ∧
      ∃ (v : Vec K n) (r : (ValueGroupWithZero K)ˣ),
        ∀ H : Mat K n, H.det ≠ 0 → ∀ y : Vec K n,
          g (opCell H y) = if y - v ∈ Boxes.ball n r then g (opCell H v) else 0} := by
  have ht : Tendsto (fun v : Vec K n => unip v) (𝓝 0) (𝓝 1) := by
    simpa only [ker_unip_zero] using ker_cont.tendsto (0 : Vec K n)
  obtain ⟨s,hs⟩ := Boxes.ball_basis (ht.eventually hf.1.2.1)
  let L := Boxes.ball (K := K) n s
  let c (g : Mat K (n+1)) : Vec K n ⧸ L :=
    if f g = 0 then 0 else QuotientAddGroup.mk (genY g)
  have hi (p) (hp : IsPar 1 p) (g : Mat K (n+1)) (_hg : g.det ≠ 0) : c (p*g) = c g := by
    simp only [c,gen_nonzero hf.1 p hp,genY_par p hp]
  have hl (g : Mat K (n+1)) (hg : g.det ≠ 0) : ∀ᶠ x in 𝓝 g, c x = c g := by
    have he := (show induced (absK μ U) χ 1 f from hf.1).near g hg
    by_cases hfg : f g = 0
    · filter_upwards [he] with x hx
      simp [c,hx,hfg]
    have ht' : Tendsto (fun x => genY x - genY g) (𝓝 g) (𝓝 0) := by
      simpa only [sub_self] using (genY_cont hf g hg hfg).tendsto.sub
        (tendsto_const_nhds (x := genY g))
    filter_upwards [he,ht'.eventually ((Boxes.ball_top n s).2.mem_nhds L.zero_mem)] with x hx hy
    simp only [c,hx,ite_eq_right hfg]
    exact QuotientAddGroup.eq_iff_sub_mem.mpr hy
  obtain ⟨hm,t,hf'⟩ := gen_partition c hf.1 hi hl
  rw [hf']
  apply Submodule.sum_mem
  intro i _
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk_surjective i
  apply Submodule.subset_span
  refine ⟨⟨hm _,fun j hj H hH u => by simp [genCut,hf.2 j hj H hH u]⟩,v,s,?_⟩
  intro H hH y
  have hcut (x : Vec K n) : genCut c f (QuotientAddGroup.mk v) (opCell H x) =
      if x - v ∈ L then f (opCell H x) else 0 := by
    by_cases hfx : f (opCell H x) = 0
    · simp [genCut,hfx]
    simp only [genCut,c,ite_eq_right hfx,genY_cell H hH,QuotientAddGroup.eq_iff_sub_mem]
  rw [hcut,hcut,sub_self,ite_eq_left L.zero_mem]
  by_cases hy : y-v ∈ L
  · rw [ite_eq_left hy,ite_eq_left hy]
    have he := op_trans μ U hu hc hn χ hχ hf.1 H v (y-v)
    rw [add_sub_cancel,hs hy] at he
    exact he.symm
  rw [ite_eq_right hy,ite_eq_right hy]

end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory ValuativeRel
open scoped Classical

theorem open_recover {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K] {n : ℕ}
    (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K)
    (hu : IsOpen U) (hc : IsCompact U) (hn : U.Nonempty)
    (χ : Fin (n+1) → K → ℂ) (hχ : Chars χ)
    (A : Submodule ℂ (F K (n+1))) (hi : Rinv A) (ha : A ≤ space (absK μ U) χ)
    (h : space (absK μ U) χ ≤ A ⊔ udiff (absK μ U) χ) :
    stage (absK μ U) χ 1 ≤ A := by
  intro f hf
  refine (Submodule.span_le.mpr ?_) (decompose μ U hu hc hn χ hχ f hf)
  rintro g ⟨hg,v,r,he⟩
  exact op_piece μ U hu hc hn χ hχ A hi ha h g hg v r he

end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory Filter
open scoped Classical Topology
variable {K : Type} [Field K] {n N : ℕ}

open ValuativeRel

def changeLast (i : Fin (n+1)) : Mat K (n+1) :=
  Matrix.of fun u v => if Equiv.swap i (Fin.last n) u = v then 1 else 0

lemma changeLast_mul (i : Fin (n+1)) (g : Mat K (n+1)) (u v : Fin (n+1)) :
    ((changeLast i : Mat K (n+1)) * g) u v = g (Equiv.swap i (Fin.last n) u) v := by
  simp [changeLast,Matrix.mul_apply,ite_mul]

lemma changeLast_sq (K : Type) [Field K] (i : Fin (n+1)) :
    (changeLast i : Mat K (n+1)) * changeLast i = 1 := by
  ext u v
  rw [changeLast_mul]
  simp [changeLast,Matrix.one_apply]

lemma changeLast_det (K : Type) [Field K] (i : Fin (n+1)) :
    (changeLast i : Mat K (n+1)).det ≠ 0 :=
  left_ne_zero_of_mul_eq_one (b := (changeLast i : Mat K (n+1)).det) (by rw [← Matrix.det_mul,changeLast_sq,Matrix.det_one])

lemma changeLast_zero (i j : Fin (n+1)) (hj : 1 ≤ j.val) (H : Mat K n) (hH : H.det ≠ 0)
    (t : Fiber K j) : (cell j H t * (changeLast i : Mat K (n+1)))⁻¹ i 0 = 0 := by
  have he : (changeLast i : Mat K (n+1))⁻¹ = changeLast i := by
    exact Matrix.inv_eq_left_inv (changeLast_sq K i)
  rw [Matrix.mul_inv_rev,he,changeLast_mul,Equiv.swap_apply_left]
  have hd := (cell_det j H t).mpr hH
  have hh := congrArg (fun m : Mat K (n+1) => m j 0)
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd))
  simpa [Matrix.mul_apply,Fin.sum_univ_castSucc,cell_hit,Matrix.one_apply,
    show j ≠ 0 by intro h; subst j; simp at hj] using hh

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {r : K → ℝ} {χ : Fin (n+1) → K → ℂ}

def maxRows (g : Mat K (n+1)) :=
  {i : Fin (n+1) | ∀ j, valuation K (g⁻¹ j 0) ≤ valuation K (g⁻¹ i 0)}

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
lemma firstColumn (g : Mat K (n+1)) (hg : g.det ≠ 0) : ∃ i, g⁻¹ i 0 ≠ 0 := by
  by_contra! h
  have hh := congrArg (fun m : Mat K (n+1) => m 0 0)
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg))
  simp [Matrix.mul_apply,h] at hh

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
lemma maxRows_nonempty (g : Mat K (n+1)) : (maxRows g).Nonempty := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => valuation K (g⁻¹ j 0))
    (Finset.univ_nonempty)
  exact ⟨i,fun j => hi _ (Finset.mem_univ _)⟩

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
lemma maxRows_ne {g : Mat K (n+1)} (hg : g.det ≠ 0) {i : Fin (n+1)} (hi : i ∈ maxRows g) :
    g⁻¹ i 0 ≠ 0 := by
  obtain ⟨l,hl⟩ := firstColumn g hg
  intro h
  have hh := hi l
  simp [h,hl] at hh

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
lemma maxRows_left (p : Mat K (n+1)) (hp : IsPar 1 p) (g : Mat K (n+1)) (_hg : g.det ≠ 0) :
    maxRows (p*g) = maxRows g := by
  have hd : p⁻¹ 0 0 ≠ 0 := by
    simpa [block,get] using block_ne (.inl ⟨rfl,rfl⟩) hp.inv (0 : Fin (n+1))
  have hpos : 0 < valuation K (p⁻¹ 0 0) := by simp [zero_lt_iff,hd]
  ext i
  simp only [maxRows,Set.mem_ofPred_eq,gen_inv p hp,map_mul,mul_le_mul_iff_left₀ hpos]

lemma maxRows_stable (g : Mat K (n+1)) (hg : g.det ≠ 0) :
    ∀ᶠ x in 𝓝 g, maxRows x = maxRows g := by
  obtain ⟨l,hl⟩ := maxRows_nonempty g
  have hne := maxRows_ne hg hl
  let b := valuation K (g⁻¹ l 0)
  have hb : b ≠ 0 := by simp [b,hne]
  have ha (i : Fin (n+1)) : ∀ᶠ x in 𝓝 g,
      (i ∈ maxRows g → valuation K (x⁻¹ i 0) = b) ∧
      (i ∉ maxRows g → valuation K (x⁻¹ i 0) < b) := by
    have ht : Tendsto (fun x : Mat K (n+1) => x⁻¹ i 0) (𝓝 g) (𝓝 (g⁻¹ i 0)) :=
      ((continuous_id.matrix_elem i 0).continuousAt.comp (gen_cont_inv hg)).tendsto
    by_cases hi : g⁻¹ i 0 = 0
    · rw [hi] at ht
      filter_upwards [ht.eventually ((IsValuativeTopology.hasBasis_nhds_zero' K).mem_of_mem hb)]
        with x hx
      exact ⟨fun h => False.elim (maxRows_ne hg h hi),fun _ => hx⟩
    have ho := (valuation K).isOpen_sphere (r := (valuation K).restrict (g⁻¹ i 0))
      (by simp [hi])
    filter_upwards [ht.eventually (ho.mem_nhds (show g⁻¹ i 0 ∈ _ from rfl))] with x hx
    change (valuation K).restrict (x⁻¹ i 0) = (valuation K).restrict (g⁻¹ i 0) at hx
    have he := le_antisymm ((valuation K).restrict_le_iff.mp hx.le)
      ((valuation K).restrict_le_iff.mp hx.ge)
    rw [he]
    exact ⟨fun hm => le_antisymm (hl i) (hm l), fun hm =>
      lt_of_not_ge fun h => hm fun j => (hl j).trans h⟩
  filter_upwards [eventually_all.mpr ha] with x hx
  ext i
  constructor
  · intro hi
    by_contra hn
    exact ((hx i).2 hn).not_ge ((hx l).1 hl ▸ hi l)
  · intro hi j
    rw [(hx i).1 hi]
    by_cases hj : j ∈ maxRows g
    · exact ((hx j).1 hj).le
    exact ((hx j).2 hj).le

theorem generate (A : Submodule ℂ (F K (n+1))) (hi : Rinv A) (h : stage r χ 1 ≤ A) :
    space r χ ≤ A := by
  intro f hf
  obtain ⟨hp,S,hs⟩ := gen_partition maxRows hf maxRows_left maxRows_stable
  rw [hs]
  apply Submodule.sum_mem
  intro C _
  by_cases hC : C.Nonempty
  · obtain ⟨i,hiC⟩ := hC
    have hd := changeLast_det K i
    have hw : rt (changeLast i) (genCut maxRows f C) ∈ stage r χ 1 := by
      refine ⟨rt_mem _ hd (hp C),?_⟩
      intro j hj H hH t
      change genCut maxRows f C (cell j H t * changeLast i) = 0
      unfold genCut
      apply ite_eq_right
      intro he
      have hg : (cell j H t * (changeLast i : Mat K (n+1))).det ≠ 0 := by
        rw [Matrix.det_mul]
        exact mul_ne_zero ((cell_det _ _ _).mpr hH) hd
      exact maxRows_ne hg (he.symm ▸ hiC) (changeLast_zero i j hj H hH t)
    have hm : rt (changeLast i) (rt (changeLast i) (genCut maxRows f C)) ∈ A :=
      hi _ hd _ (h hw)
    rw [←rt_mul,changeLast_sq] at hm
    simpa [rt] using hm
  have hz : genCut maxRows f C = 0 := by
    funext g
    exact ite_eq_right (fun he : maxRows g = C => hC (he ▸ maxRows_nonempty g))
  rw [hz]
  exact A.zero_mem


end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory Filter
open scoped Classical Topology
variable {K : Type} [Field K] {n N : ℕ}

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
variable (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K)
  (hu : IsOpen U) (hc : IsCompact U) (hn : U.Nonempty)

include hu hc hn

theorem simple (hs : ∀ N, Swaps (absK μ U) N)
    (N : ℕ) (χ : Fin N → K → ℂ) (hχ : Chars χ) (hirr : irr (absK μ U) χ) :
    Simple (absK μ U) χ := by
  refine simple_ind μ U hu hc hn hs ?_ N χ hχ hirr
  intro n ψ hψ A hi ha h
  exact generate A hi (open_recover μ U hu hc hn ψ hψ A hi ha h)


end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open Matrix
variable {K : Type} [Field K] {N : ℕ} {i j : Fin N}

def perm2 (K : Type) [Field K] (i j : Fin N) : Mat K N :=
  Matrix.of fun u v => if Equiv.swap i j u = v then 1 else 0

def weyl2 (i j : Fin N) (x : K) := perm2 K i j * transvection i j x

lemma perm2L (i j : Fin N) (p : Mat K N) (u v : Fin N) :
    (perm2 K i j * p) u v = p (Equiv.swap i j u) v := by
  simp [perm2,Matrix.mul_apply,ite_mul]

lemma perm2R (i j : Fin N) (p : Mat K N) (u v : Fin N) :
    (p * perm2 K i j) u v = p u (Equiv.swap i j v) := by
  have h (k : Fin N) : Equiv.swap i j k = v ↔ k = Equiv.swap i j v :=
    (Equiv.swap i j).eq_symm_apply.symm
  simp [perm2,Matrix.mul_apply,h,mul_ite]

lemma perm2_sq (i j : Fin N) : perm2 K i j * perm2 K i j = 1 := by
  ext u v
  rw [perm2L]
  simp [perm2,Matrix.one_apply]

lemma weyl_det (hij : i ≠ j) (x : K) : (weyl2 i j x).det ≠ 0 := by
  have h := congrArg Matrix.det (perm2_sq (K := K) i j)
  rw [det_mul,det_one] at h
  rw [weyl2,det_mul,det_transvection_of_ne _ _ hij,mul_one]
  exact left_ne_zero_of_mul_eq_one h

lemma trL (i j : Fin N) (x : K) (p : Mat K N) (u v : Fin N) :
    (transvection i j x * p) u v = p u v + if i = u then x * p j v else 0 := by
  by_cases h : i = u
  · subst u; simp [transvection,Matrix.add_mul]
  simp [transvection,Matrix.add_mul,h,Matrix.single_mul_apply_of_ne _ _ _ _ _ (Ne.symm h)]

lemma trR (i j : Fin N) (x : K) (p : Mat K N) (u v : Fin N) :
    (p * transvection i j x) u v = p u v + if j = v then p u i * x else 0 := by
  by_cases h : j = v
  · subst v; simp [transvection,Matrix.mul_add]
  simp [transvection,Matrix.mul_add,h,Matrix.mul_single_apply_of_ne _ _ _ _ _ (Ne.symm h)]

lemma tr_conj (i j : Fin N) (x : K) :
    transvection j i x * perm2 K i j = perm2 K i j * transvection i j x := by
  ext u v
  rw [trL,trR]
  by_cases h : j = u <;> by_cases k : j = v
  · simp [← h,← k,perm2]
  · subst u
    simp [k,perm2]
  · subst v
    have e : Equiv.swap i j u ≠ i := by
      intro hu
      have := congrArg (Equiv.swap i j) hu
      simp at this
      exact h this.symm
    simp [h,perm2,e]
  · simp [h,k]

def diag2 (i j : Fin N) (s t : K) (u : Fin N) := if u=i then s else if u=j then t else 1

def factor2 (i j : Fin N) (x : K) : Mat K N :=
  diagonal (diag2 i j (-x⁻¹) x) + single i j 1

lemma weyl_factor (hij : i ≠ j) {x : K} (hx : x ≠ 0) :
    weyl2 i j x = factor2 i j x * transvection j i x⁻¹ := by
  ext u v
  rw [weyl2,trR,trR]
  by_cases h : u=i
  · subst u
    by_cases k : v=i
    · subst v
      simp [perm2,factor2,diag2,hij,hij.symm]
    simp [perm2,factor2,Matrix.single_apply,hij.symm,Ne.symm k]
  by_cases l : u=j
  · subst u
    by_cases k : v=i
    · subst v
      simp [perm2,factor2,diag2,hij,hij.symm,hx]
    simp [perm2,factor2,diag2,hij,hij.symm,Ne.symm k,Matrix.diagonal_apply]
  simp [perm2,factor2,diag2,Equiv.swap_apply_of_ne_of_ne h l,h,l,
    Ne.symm h,Matrix.diagonal_apply]

lemma factor_par (hij : i.val+1 = j.val) {x : K} (hx : x ≠ 0) :
    IsPar 1 (factor2 i j x) ∧ ∀ u, factor2 i j x u u = diag2 i j (-x⁻¹) x u := by
  have hn : i ≠ j := by omega
  have hd (u : Fin N) : factor2 i j x u u = diag2 i j (-x⁻¹) x u := by
    simp [factor2,Matrix.single_apply]
    grind
  have ht : (factor2 i j x).IsUpperTriangular := by
    intro u v h
    change v < u at h
    simp [factor2,Matrix.single_apply,ne_of_gt h]
    omega
  refine ⟨⟨?_,fun u v h => ht (by simpa using h : v < u)⟩,hd⟩
  rw [det_of_isUpperTriangular ht]
  apply Finset.prod_ne_zero_iff.mpr
  intro u _
  rw [hd,diag2]
  split_ifs <;> simp [hx]

lemma weyl_product (hij : i ≠ j) {x : K} (hx : x ≠ 0) (y : K) :
    weyl2 i j x * weyl2 i j y = factor2 i j x * weyl2 i j (x⁻¹+y) := by
  rw [weyl_factor hij hx,weyl2,weyl2,Matrix.mul_assoc,← Matrix.mul_assoc (transvection j i x⁻¹),
    tr_conj,Matrix.mul_assoc (perm2 K i j),transvection_mul_transvection_same (i := i) (j := j) hij]

lemma swap_tri (hij : i.val+1 = j.val) {p : Mat K N} (hp : IsPar 1 p) (hz : p i j = 0) :
    IsPar 1 (perm2 K i j * p * perm2 K i j) := by
  constructor
  · have hd := congrArg Matrix.det (perm2_sq (K := K) i j)
    rw [det_mul,det_one] at hd
    have hn := left_ne_zero_of_mul_eq_one hd
    rw [det_mul,det_mul]
    exact mul_ne_zero (mul_ne_zero hn hp.1) hn
  intro u v h
  rw [perm2R,perm2L]
  by_cases hu : u=i
  · subst u
    rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    exact hp.2 _ _ (by omega)
  by_cases hv : v=j
  · subst v
    rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    exact hp.2 _ _ (by omega)
  by_cases hu' : u=j
  · subst u
    rw [Equiv.swap_apply_right]
    by_cases hv' : v=i
    · rw [hv',Equiv.swap_apply_left,hz]
    rw [Equiv.swap_apply_of_ne_of_ne hv' hv]
    exact hp.2 _ _ (by omega)
  rw [Equiv.swap_apply_of_ne_of_ne hu hu']
  by_cases hv' : v=i
  · rw [hv',Equiv.swap_apply_left]
    exact hp.2 _ _ (by omega)
  rw [Equiv.swap_apply_of_ne_of_ne hv' hv]
  exact hp.2 _ _ h

lemma weyl_push (hij : i.val+1 = j.val) {p : Mat K N} (hp : IsPar 1 p) (x : K) :
    ∃ q : Mat K N, IsPar 1 q ∧ (∀ u, q u u = p (Equiv.swap i j u) (Equiv.swap i j u)) ∧
      weyl2 i j x * p = q * weyl2 i j (x * (p j j / p i i) + p i j / p i i) := by
  have hn : i ≠ j := by omega
  have hd : p i i ≠ 0 := by simpa [block,get] using block_ne (Or.inl ⟨rfl,rfl⟩) hp i
  have ht (a : K) : IsPar 1 (transvection i j a) := by
    refine ⟨(det_transvection_of_ne i j hn a).trans_ne one_ne_zero,?_⟩
    intro u v h
    have huv : u ≠ v := by omega
    simp [transvection,Matrix.one_apply,huv,Matrix.single_apply]
    omega
  let z := x * (p j j / p i i) + p i j / p i i
  let A := transvection i j x * p * transvection i j (-z)
  have hz : A i j = 0 := by
    unfold A
    rw [trR,trL,trL]
    simp only [hp.2 j i (by omega),mul_zero,add_zero,ite_true,↓reduceIte]
    unfold z
    field_simp
    ring
  have hdg (u : Fin N) : A u u = p u u := by
    unfold A
    rw [trR,trL,trL]
    by_cases h : i = u
    · subst u
      simp [hn.symm,hp.2 j i (by omega)]
    by_cases h' : j = u
    · subst u
      simp [hn,hp.2 j i (by omega)]
    simp [h,h']
  refine ⟨_,swap_tri hij (((ht x).mul hp).mul (ht (-z))) hz,?_,?_⟩
  · intro u; rw [perm2R,perm2L]; exact hdg _
  change weyl2 i j x * p = perm2 K i j * A * perm2 K i j * (perm2 K i j * transvection i j z)
  rw [← Matrix.mul_assoc,Matrix.mul_assoc _ (perm2 K i j) (perm2 K i j),perm2_sq,Matrix.mul_one,
    Matrix.mul_assoc,show A = transvection i j x * p * transvection i j (-z) from rfl,
    Matrix.mul_assoc _ (transvection i j (-z)),transvection_mul_transvection_same (i := i) (j := j) hn]
  simp [weyl2,Matrix.mul_assoc]
end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory Filter Topology ValuativeRel
open scoped Classical

def unitBall (K : Type) [Field K] [ValuativeRel K] := {x | valuation K x ≤ 1}
def smallBall (K : Type) [Field K] [ValuativeRel K] := {x | valuation K x < 1}
def unitTail {K : Type} [Field K] [ValuativeRel K] (γ : K → ℂ) :=
  fun x => if x ∈ smallBall K then 0 else γ x

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]

theorem unitBall_compact : IsCompact (unitBall K) :=
  IsNonarchimedeanLocalField.isCompact_closedBall K 1

theorem unitBall_open : IsOpen (unitBall K) := by
  apply ((valuation K).leAddSubgroup 1).isOpen_of_mem_nhds
  refine (IsValuativeTopology.hasBasis_nhds_zero' K).mem_iff.mpr ⟨1,one_ne_zero,?_⟩
  exact fun x hx => (show valuation K x < 1 from hx).le

theorem smallBall_open : IsOpen (smallBall K) := by
  apply ((valuation K).ltAddSubgroup 1).isOpen_of_mem_nhds
  exact (IsValuativeTopology.hasBasis_nhds_zero' K).mem_iff.mpr ⟨1,one_ne_zero,Set.Subset.rfl⟩

theorem smallBall_compact : IsCompact (smallBall K) :=
  (unitBall_compact K).of_isClosed_subset
    (((valuation K).ltAddSubgroup 1).isClosed_of_isOpen (smallBall_open K))
    (fun x hx => (show valuation K x < 1 from hx).le)

variable {K} {γ : K → ℂ}

theorem RegChar.unitTail_fn (hγ : RegChar γ) : TailFn γ (unitTail γ) := by
  constructor
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : x ∈ smallBall K
    · filter_upwards [(smallBall_open K).mem_nhds hx] with y hy
      simp [unitTail,hx,hy]
    have hx0 : x ≠ 0 := by
      intro h
      apply hx
      simp [smallBall,h]
    have ht : Tendsto (fun y => y / x) (𝓝 x) (𝓝 1) := by
      simpa only [div_self hx0] using
        (show Continuous (fun y : K => y / x) from continuous_id.div_const x).tendsto x
    filter_upwards [(smallBall_compact K).isClosed.isOpen_compl.mem_nhds hx,
      ht.eventually hγ.lc,eventually_ne_nhds hx0] with y hy he hy0
    have h := hγ.mul (y / x) x (div_ne_zero hy0 hx0) hx0
    rw [div_mul_cancel₀ _ hx0,he,one_mul] at h
    simp [unitTail,hx,show y ∉ smallBall K from hy,h]
  refine ⟨1,?_⟩
  filter_upwards [(smallBall_compact K).compl_mem_cocompact] with x hx
  simp [unitTail,show x ∉ smallBall K from hx]

variable [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K) (hu : IsOpen U)
    (huc : IsCompact U) (hun : U.Nonempty)

omit [SecondCountableTopology K] [BorelSpace K] in
theorem unitBall_ne : (μ.real (unitBall K) : ℂ) ≠ 0 := by
  have h : (unitBall K).Nonempty := ⟨0,by simp [unitBall]⟩
  exact Complex.ofReal_ne_zero.mpr
    (ENNReal.toReal_pos ((unitBall_open K).measure_pos μ h).ne'
      (unitBall_compact K).measure_lt_top.ne).ne'

include hu huc hun

theorem abs_unit {u : K} (hv : valuation K u = 1) : absK μ U u = 1 := by
  have hu0 : u ≠ 0 := fun he => by simp [he] at hv
  have hi : (fun x => u*x) '' unitBall K = unitBall K := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      simpa [unitBall,map_mul,hv] using hz
    intro hx
    refine ⟨x/u,?_,mul_div_cancel₀ _ hu0⟩
    simpa [unitBall,map_div₀,hv] using hx
  have h : (unitBall K).Nonempty := ⟨0,by simp [unitBall]⟩
  have he : absK μ U u = absK μ (unitBall K) u :=
    (Osc61.absK_eq μ U hu huc hun hu0).trans
      (Osc61.absK_eq μ _ (unitBall_open K) (unitBall_compact K) h hu0).symm
  rw [he,absK,hi]
  exact div_self (Complex.ofReal_ne_zero.mp (unitBall_ne μ))

theorem reg_ramified {a : K} (hγ : RegChar γ) (ha : a ≠ 0)
    (hn : ¬ ∀ u, valuation K u = 1 → γ u = 1) :
    reg μ (absK μ U) γ a (unitTail γ) = 0 := by
  push Not at hn
  obtain ⟨u,hv,hu'⟩ := hn
  have hu0 : u ≠ 0 := fun he => by simp [he] at hv
  have he : (fun x => unitTail γ (u*x)) = (fun x => γ u * unitTail γ x) := by
    funext x
    by_cases hx : x = 0
    · simp [unitTail,smallBall,hx]
    simp only [unitTail,smallBall,Set.mem_ofPred_eq,map_mul,hv,one_mul,hγ.mul u x hu0 hx]
    by_cases h : valuation K x < 1 <;> simp [h]
  have hs := reg_scale μ U hu huc hun hγ ha hγ.unitTail_fn hu0
  rw [he,reg_smul μ hγ ha hγ.unitTail_fn,abs_unit μ U hu huc hun hv,Complex.ofReal_one,inv_one] at hs
  exact (mul_eq_zero.mp ((sub_mul _ _ _).trans (sub_eq_zero.mpr hs))).resolve_left
    (sub_ne_zero.mpr hu')

end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open Matrix MeasureTheory Filter Topology
open scoped Classical
variable {K : Type} [Field K] {N : ℕ} {i j : Fin N}

def rootWt (r : K → ℝ) (χ : Fin N → K → ℂ) (i : Fin N) (x : K) :=
  χ i x * sqR r x ^ ((N:ℤ) - 1 - 2 * (i.val:ℤ))

def rootChar (r : K → ℝ) (χ : Fin N → K → ℂ) (i j : Fin N) (x : K) :=
  χ j x / χ i x * (r x:ℂ)⁻¹

lemma mult_pair (r : K → ℝ) (χ : Fin N → K → ℂ) (hij : i ≠ j) (p : Mat K N) :
    multiplier r χ 1 p =
      ((∏ u ∈ (Finset.univ.erase i).erase j, rootWt r χ u (p u u)) *
        rootWt r χ j (p j j)) * rootWt r χ i (p i i) := by
  rw [Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩),
    Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  simp [multiplier,rootWt,sqR,block,get]

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K)
  (hu : IsOpen U) (hc : IsCompact U) (hn : U.Nonempty)
  {χ : Fin N → K → ℂ} (hχ : Chars χ)
include hu hc hn

lemma root_gap (hij : i.val+1=j.val) {x : K} (hx : x ≠ 0) :
    sqR (absK μ U) x ^ ((N:ℤ) - 1 - 2 * (i.val:ℤ)) =
      sqR (absK μ U) x ^ ((N:ℤ) - 1 - 2 * (j.val:ℤ)) * (absK μ U x:ℂ) := by
  rw [show (N:ℤ)-1-2*(i.val:ℤ) = (N:ℤ)-1-2*(j.val:ℤ)+2 by omega,
    zpow_add₀ (img_ne μ U hu hc hn hx),img_sq μ U hu hc hn hx,zpow_ofNat]

lemma root_abs_div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    (absK μ U (x / y) : ℂ) = (absK μ U x:ℂ) / (absK μ U y:ℂ) := by
  rw [eq_div_iff (show (absK μ U y:ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr (Osc61.absK_pos μ U hu hc hn hy).ne'),
    ← Complex.ofReal_mul]
  have h : absK μ U (x/y*y) = absK μ U (x/y) * absK μ U y :=
    Osc61.absK_mul μ U hu hc hn (div_ne_zero hx hy) hy
  rw [← h,div_mul_cancel₀ _ hy]

lemma root_mult_swap (χ : Fin N → K → ℂ) (hij : i.val+1=j.val)
    {p q : Mat K N} (hp : IsPar 1 p)
    (he : ∀ u, q u u = p (Equiv.swap i j u) (Equiv.swap i j u)) :
    multiplier (absK μ U) χ 1 q * (absK μ U (p j j / p i i):ℂ)⁻¹ =
      multiplier (absK μ U) (χ ∘ Equiv.swap i j) 1 p := by
  have hij' : i ≠ j := by omega
  have hp' (u : Fin N) : p u u ≠ 0 := by simpa [block,get] using block_ne (Or.inl ⟨rfl,rfl⟩) hp u
  have ho : (∏ u ∈ (Finset.univ.erase i).erase j, rootWt (absK μ U) χ u (q u u)) =
      ∏ u ∈ (Finset.univ.erase i).erase j, rootWt (absK μ U) (χ ∘ Equiv.swap i j) u (p u u) := by
    apply Finset.prod_congr rfl
    intro u h
    have hj := Finset.ne_of_mem_erase h
    have hi := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h)
    simp only [he u,rootWt,Function.comp_apply,Equiv.swap_apply_of_ne_of_ne hi hj]
  rw [mult_pair _ _ hij',mult_pair _ _ hij',ho,he i,he j,
    root_abs_div μ U hu hc hn (hp' j) (hp' i)]
  simp only [rootWt,Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,
    root_gap μ U hu hc hn hij (hp' i),root_gap μ U hu hc hn hij (hp' j)]
  have hi : (absK μ U (p i i):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Osc61.absK_pos μ U hu hc hn (hp' i)).ne'
  have hj : (absK μ U (p j j):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Osc61.absK_pos μ U hu hc hn (hp' j)).ne'
  rw [inv_div]
  field_simp

include hχ

lemma root_reg (i j : Fin N) : RegChar (rootChar (absK μ U) χ i j) := by
  constructor
  · intro x y hx hy
    have e : absK μ U (x*y) = absK μ U x * absK μ U y := Osc61.absK_mul μ U hu hc hn hx hy
    unfold rootChar
    rw [(hχ i).2.2.1 _ _ hx hy,(hχ j).2.2.1 _ _ hx hy,e,Complex.ofReal_mul,
      mul_inv, mul_div_mul_comm]
    ring
  filter_upwards [(hχ i).2.2.2,(hχ j).2.2.2,Osc64.abs_fix μ U hu hc hn] with x hi hj hx
  simp [rootChar,hi,hj,show absK μ U x = 1 from hx]

lemma root_dual (i j : Fin N) (x : K) (hx : x ≠ 0) :
    rootChar (absK μ U) χ i j x * rootChar (absK μ U) χ j i x = ((absK μ U x:ℂ)⁻¹)^2 := by
  have hi := (hχ i).2.1 x hx
  have hj := (hχ j).2.1 x hx
  unfold rootChar
  rw [mul_mul_mul_comm,div_mul_div_cancel₀ hi,div_self hj,one_mul,sq]

lemma root_distinct {a : K} (ha : a ≠ 0) (hd : χ i a ≠ χ j a) :
    rootChar (absK μ U) χ i j a ≠ (absK μ U a:ℂ)⁻¹ := by
  intro h
  have ne := inv_ne_zero (Complex.ofReal_ne_zero.mpr (Osc61.absK_pos μ U hu hc hn ha).ne')
  exact hd (div_eq_one_iff_eq ((hχ i).2.1 _ ha) |>.mp
    (mul_right_cancel₀ ne (h.trans (one_mul _).symm))).symm

omit hu hc hn [ValuativeRel K] [IsNonarchimedeanLocalField K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] in
lemma root_generic (r : K → ℝ) (h : irr r χ) (i j : Fin N) :
    ∃ x, x ≠ 0 ∧ rootChar r χ i j x ≠ 1 := by
  obtain ⟨x,hx,he⟩ := h j i
  refine ⟨x,hx,fun ht => he ?_⟩
  have hy : χ j x / χ i x = (r x:ℂ) := (div_eq_one_iff_eq
    (show (r x:ℂ) ≠ 0 from fun h0 => by simp [rootChar,h0] at ht)).mp
      (by rw [div_eq_mul_inv]; exact ht)
  exact (div_eq_iff ((hχ i).2.1 x hx)).mp hy

lemma rootWt_mul (i : Fin N) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    rootWt (absK μ U) χ i (x*y) = rootWt (absK μ U) χ i x * rootWt (absK μ U) χ i y := by
  unfold rootWt
  rw [(hχ i).2.2.1 x y hx hy,img_mul μ U hu hc hn hx hy,mul_zpow,mul_mul_mul_comm]

lemma rootWt_ne (i : Fin N) {x : K} (hx : x ≠ 0) :
    rootWt (absK μ U) χ i x ≠ 0 :=
  mul_ne_zero ((hχ i).2.1 x hx) (zpow_ne_zero _ (img_ne μ U hu hc hn hx))

lemma rootWt_one (i : Fin N) : rootWt (absK μ U) χ i 1 = 1 := by
  simp [rootWt,(hχ i).1,img_one μ U hu hc hn]

lemma root_factor (hij : i.val+1=j.val) {x : K} (hx : x ≠ 0) :
    multiplier (absK μ U) χ 1 (factor2 i j x) =
      rootWt (absK μ U) χ i (-1) * rootChar (absK μ U) χ i j x := by
  have he := (factor_par hij hx).2
  have hne : i ≠ j := by omega
  rw [mult_pair _ _ hne,Finset.prod_eq_one]
  · rw [one_mul,he j,he i,diag2,if_neg hne.symm,if_pos rfl,diag2,if_pos rfl,
      show -x⁻¹ = (-1:K)*x⁻¹ by simp,rootWt_mul μ U hu hc hn hχ i (neg_ne_zero.mpr one_ne_zero) (inv_ne_zero hx)]
    have hi : rootWt (absK μ U) χ i x⁻¹ = (rootWt (absK μ U) χ i x)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← rootWt_mul μ U hu hc hn hχ i (inv_ne_zero hx) hx,inv_mul_cancel₀ hx,rootWt_one μ U hu hc hn hχ]
    rw [hi,mul_left_comm]
    congr 1
    unfold rootWt rootChar
    rw [root_gap μ U hu hc hn hij hx,mul_inv,mul_inv,div_eq_mul_inv]
    have hs := zpow_ne_zero ((N:ℤ) - 1 - 2 * (j.val:ℤ)) (img_ne μ U hu hc hn hx)
    conv_lhs => rw [mul_mul_mul_comm]
    field_simp
  intro u h
  have huj := Finset.ne_of_mem_erase h
  have hui := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h)
  rw [he,diag2,if_neg hui,if_neg huj,rootWt_one μ U hu hc hn hχ]

end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open Matrix MeasureTheory Filter Topology
open scoped Classical
variable {K : Type} [Field K] {N : ℕ} {i j : Fin N}
variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

def rootLine (i j : Fin N) (f : F K N) (g : Mat K N) (x : K) := f (weyl2 i j x * g)

def intertwine (μ : Measure K) (r : K → ℝ) (γ : K → ℂ) (a : K)
    (i j : Fin N) (f : F K N) (g : Mat K N) : ℂ :=
  reg μ r γ a (rootLine i j f g)

omit [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] in
lemma tr_cont (i j : Fin N) : Continuous (fun x : K => transvection i j x) := by
  apply continuous_matrix
  intro u v
  simp only [transvection,Matrix.add_apply,Matrix.single_apply]
  split_ifs <;> first | exact continuous_const | exact continuous_const.add continuous_id

variable (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K)
  (hu : IsOpen U) (hc : IsCompact U) (hn : U.Nonempty)
  {χ : Fin N → K → ℂ} (hχ : Chars χ)
  (hij : i.val+1 = j.val)
  {a : K} (ha : a ≠ 0) (hd : χ i a ≠ χ j a)
  {f : F K N} (hf : f ∈ space (absK μ U) χ)

include hu hc hn hχ hij hf

lemma rootLine_spec (g : Mat K N) :
    IsLocallyConstant (rootLine i j f g) ∧
    ∀ᶠ x in cocompact K, rootLine i j f g x =
      (rootWt (absK μ U) χ i (-1) * f g) * rootChar (absK μ U) χ i j x := by
  have hi : induced (absK μ U) χ 1 f := hf
  by_cases hg : g.det = 0
  · have h0 (x : K) : rootLine i j f g x = 0 :=
      hf.1 _ (by rw [det_mul,hg,mul_zero])
    rw [funext h0]
    exact ⟨by rw [IsLocallyConstant.iff_eventually_eq]; exact fun _ => Eventually.of_forall fun _ => rfl,Eventually.of_forall fun x => by simp [hf.1 g hg]⟩
  constructor
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hw : Continuous (fun y : K => weyl2 i j y * g) :=
      (continuous_const.mul (tr_cont i j)).mul continuous_const
    exact (hw.tendsto x).eventually (hi.near _ (by
      rw [det_mul]; exact mul_ne_zero (weyl_det (by omega) _) hg))
  have ht : Tendsto (fun x : K => transvection j i x⁻¹ * g) (cocompact K) (𝓝 g) := by
    simpa using (((tr_cont j i).tendsto 0).comp (tail_inv_zero K)).mul
      (tendsto_const_nhds (x := g))
  filter_upwards [tail_ne_zero K,ht.eventually (hi.near g hg)] with x hx he
  rw [rootLine,weyl_factor (by omega) hx,Matrix.mul_assoc,hi.mult _ _ (factor_par hij hx).1,
    root_factor μ U hu hc hn hχ hij hx,he,mul_right_comm]

lemma rootLine_tail (g : Mat K N) :
    TailFn (rootChar (absK μ U) χ i j) (rootLine i j f g) := by
  obtain ⟨hl,ht⟩ := rootLine_spec μ U hu hc hn hχ hij hf g
  exact ⟨hl,_,ht⟩

include ha hd

lemma intertwine_mem :
    intertwine μ (absK μ U) (rootChar (absK μ U) χ i j) a i j f ∈
      space (absK μ U) (χ ∘ Equiv.swap i j) := by
  have hγ := root_reg μ U hu hc hn hχ i j
  have hγa := root_distinct μ U hu hc hn hχ ha hd
  refine ⟨?_,?_,?_⟩
  · intro g hg
    have hz : rootLine i j f g = fun _ => 0 := funext fun _ =>
      hf.1 _ (by rw [det_mul,hg,mul_zero])
    simp [intertwine,hz,reg]
  · filter_upwards [hf.2.1] with u hu'
    intro g
    unfold intertwine
    congr 1
    funext x
    rw [rootLine,rootLine,← Matrix.mul_assoc,hu']
  intro p g hp ht
  have hp' : IsPar 1 p := ⟨hp,ht⟩
  have hi : induced (absK μ U) χ 1 f := hf
  let b := p j j / p i i
  let t := p i j / p i i
  have hdg (u : Fin N) : p u u ≠ 0 := by simpa [block,get] using block_ne (Or.inl ⟨rfl,rfl⟩) hp' u
  have hb : b ≠ 0 := div_ne_zero (hdg j) (hdg i)
  let α := multiplier (absK μ U) (χ ∘ Equiv.swap i j) 1 p
  have he : rootLine i j f (p*g) =
      fun x => (α * (absK μ U b:ℂ)) * rootLine i j f g (b*x+t) := by
    funext x
    obtain ⟨q,hq,hq',eq⟩ := weyl_push hij hp' x
    have hm : multiplier (absK μ U) χ 1 q = α * (absK μ U b:ℂ) := by
      apply (div_eq_iff (show (absK μ U b:ℂ) ≠ 0 from
        Complex.ofReal_ne_zero.mpr (Osc61.absK_pos μ U hu hc hn hb).ne')).mp
      rw [div_eq_mul_inv]
      exact root_mult_swap μ U hu hc hn χ hij hp' hq'
    rw [rootLine,← Matrix.mul_assoc,eq,Matrix.mul_assoc,hi.mult q _ hq,hm,rootLine,mul_comm b x]
  change reg μ (absK μ U) _ a (rootLine i j f (p*g)) =
    α * reg μ (absK μ U) (rootChar (absK μ U) χ i j) a (rootLine i j f g)
  have hf' := rootLine_tail μ U hu hc hn hχ hij hf g
  have hs := hf'.shift hγ t
  rw [he,reg_smul μ hγ ha (hs.scale hγ hb),reg_scale μ U hu hc hn hγ ha hs hb,
    reg_shift μ U hu hc hn hγ ha hγa hf' t]
  have hn' : (absK μ U b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Osc61.absK_pos μ U hu hc hn hb).ne'
  rw [← mul_assoc, mul_inv_cancel_right₀ hn']

omit hf hd in
lemma intertwine_extend : ∃ T : Module.End ℂ (F K N), ∀ f ∈ space (absK μ U) χ,
    T f = intertwine μ (absK μ U) (rootChar (absK μ U) χ i j) a i j f := by
  have hγ := root_reg μ U hu hc hn hχ i j
  let S := space (absK μ U) χ
  let L : S →ₗ[ℂ] F K N :=
    { toFun := fun f => intertwine μ (absK μ U) (rootChar (absK μ U) χ i j) a i j f.val
      map_add' := fun f g => funext fun x =>
        reg_add μ hγ ha (rootLine_tail μ U hu hc hn hχ hij f.property x)
          (rootLine_tail μ U hu hc hn hχ hij g.property x)
      map_smul' := fun c f => funext fun x =>
        reg_smul μ hγ ha (rootLine_tail μ U hu hc hn hχ hij f.property x) c }
  obtain ⟨T,hT⟩ := L.exists_extend
  exact ⟨T,fun f hf => DFunLike.congr_fun hT (⟨f,hf⟩ : S)⟩

end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory Filter Topology ValuativeRel
open scoped Classical

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {γ F G : K → ℂ} {a : K}

lemma reg_inner_patch (hγ : RegChar γ) (hF : TailFn γ F) (y : K) :
    ∃ A : K → ℂ, TailFn γ A ∧ ∀ x, x ≠ 0 → A x = γ x * F (x⁻¹+y) := by
  obtain ⟨c,hc⟩ := (hF.shift hγ y).2
  let A : K → ℂ := fun x => if x = 0 then c else γ x * F (x⁻¹+y)
  refine ⟨A,⟨?_,F y,?_⟩, fun x hx => ite_eq_right hx⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : x = 0
    · subst x
      obtain ⟨T,hT,ht⟩ := mem_cocompact.mp hc
      have hv : ∀ᶠ z in 𝓝 (0:K), ∀ w ∈ T, z*w ≠ 1 := by
        apply hT.eventually_forall_of_forall_eventually
        intro w _
        exact ((continuous_fst.mul continuous_snd).tendsto (0,w)).eventually
          (eventually_ne_nhds (by simp))
      filter_upwards [hv] with z hz
      by_cases he : z = 0
      · simp [he]
      have ht' : z⁻¹ ∉ T := fun h => hz _ h (mul_inv_cancel₀ he)
      have heq : F (z⁻¹+y) = c * γ z⁻¹ := ht ht'
      simp only [A,he,↓reduceIte,heq,mul_left_comm (γ z) c,← hγ.mul _ _ he (inv_ne_zero he),
        mul_inv_cancel₀ he,hγ.lc.self_of_nhds,mul_one]
    have ht : Tendsto (fun z => z/x) (𝓝 x) (𝓝 (1 : K)) := by
      simpa only [div_self hx] using
        (show Continuous (fun z : K => z/x) from continuous_id.div_const x).tendsto x
    have hu : Tendsto (fun z => z⁻¹+y) (𝓝 x) (𝓝 (x⁻¹+y)) :=
      (continuousAt_inv₀ hx).tendsto.add tendsto_const_nhds
    filter_upwards [ht.eventually hγ.lc,hu.eventually (hF.1.eventually_eq _),
      eventually_ne_nhds hx] with z hz hv hn
    have h := hγ.mul (z/x) x (div_ne_zero hn hx) hx
    rw [div_mul_cancel₀ _ hx,hz,one_mul] at h
    simp only [A,hx,hn,↓reduceIte,h,hv]
  · have ht : Tendsto (fun z : K => z⁻¹ + y) (cocompact K) (𝓝 y) := by
      simpa using (tail_inv_zero K).add (tendsto_const_nhds (x := y))
    filter_upwards [ht.eventually (hF.1.eventually_eq _),tail_ne_zero K] with z hz hn
    simp only [A,hn,↓reduceIte,hz,mul_comm]

variable [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure] {r : K → ℝ}

def H (μ : Measure K) (r : K → ℝ) (γ : K → ℂ) (a : K) (F : K → ℂ) (y : K) :=
  reg μ r γ a (fun x => γ x * F (x⁻¹+y))

omit [SecondCountableTopology K] in
lemma reg_ignore_zero (ha : a ≠ 0) (h : ∀ x, x ≠ 0 → F x = G x) :
    reg μ r γ a F = reg μ r γ a G := by
  have hK : (𝓝[≠] (0 : K)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot,
      mem_closure_iff_nhds_basis (IsValuativeTopology.hasBasis_nhds_zero' K)]
    intro r hr
    obtain ⟨u,rfl⟩ := valuation_surjective r
    obtain ⟨v,hv,hv'⟩ := Valuation.IsNontrivial.exists_lt_one (v := valuation K)
    refine ⟨u*v,mul_ne_zero (fun h => hr (by simp [h])) hv,?_⟩
    change valuation K (u*v) < valuation K u
    rw [map_mul]
    exact (mul_lt_mul_of_pos_left hv' (pos_iff_ne_zero.mpr hr)).trans_eq (mul_one _)
  unfold reg
  congr 1
  apply integral_congr_ae
  filter_upwards [μ.ae_ne 0] with x hx
  rw [h _ hx,h _ (mul_ne_zero ha hx)]

omit [SecondCountableTopology K] in
theorem H_add (hγ : RegChar γ) (ha : a ≠ 0) (hF : TailFn γ F) (hG : TailFn γ G) :
    H μ r γ a (F+G) = H μ r γ a F + H μ r γ a G := by
  funext y
  obtain ⟨A,hA,h⟩ := reg_inner_patch hγ hF y
  obtain ⟨B,hB,k⟩ := reg_inner_patch hγ hG y
  rw [Pi.add_apply,H,H,H,← reg_ignore_zero μ ha h,← reg_ignore_zero μ ha k,
    ← reg_add μ hγ ha hA hB]
  exact reg_ignore_zero μ ha fun x hx => by simp [h x hx,k x hx,mul_add]

omit [SecondCountableTopology K] in
theorem H_smul (hγ : RegChar γ) (ha : a ≠ 0) (hF : TailFn γ F) (c : ℂ) :
    H μ r γ a (c • F) = c • H μ r γ a F := by
  funext y
  obtain ⟨A,hA,h⟩ := reg_inner_patch hγ hF y
  rw [Pi.smul_apply,smul_eq_mul,H,H,← reg_ignore_zero μ ha h,
    ← reg_smul μ hγ ha hA]
  exact reg_ignore_zero μ ha fun x hx => by simp [h x hx,mul_left_comm c]

end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory Matrix Filter Topology
open scoped Classical
variable {K : Type} [Field K] {N : ℕ} {i j : Fin N}
variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K)
  (hu : IsOpen U) (hc : IsCompact U) (hn : U.Nonempty)
  {χ : Fin N → K → ℂ} (hχ : Chars χ)
  (hij : i.val+1 = j.val)
  {a : K} (ha : a ≠ 0) (hd : χ i a ≠ χ j a)

lemma root_sflip (r : K → ℝ) (χ : Fin N → K → ℂ) (i j : Fin N) :
    rootChar r (χ ∘ Equiv.swap i j) i j = rootChar r χ j i := by
  funext x
  simp [rootChar]

include hu hc hn hχ hij ha

lemma root_H_eq {f : F K N} (hf : f ∈ space (absK μ U) χ) (g : Mat K N) :
    rootLine i j (intertwine μ (absK μ U) (rootChar (absK μ U) χ i j) a i j f) g =
      fun y => rootWt (absK μ U) χ i (-1) *
        H μ (absK μ U) (rootChar (absK μ U) χ i j) a (rootLine i j f g) y := by
  have hγ := root_reg μ U hu hc hn hχ i j
  have hF := rootLine_tail μ U hu hc hn hχ hij hf g
  funext y
  obtain ⟨A,hA,he⟩ := reg_inner_patch hγ hF y
  unfold H
  rw [← reg_ignore_zero μ ha he,← reg_smul μ hγ ha hA]
  unfold rootLine intertwine
  apply reg_ignore_zero μ ha
  intro x hx
  have hi : induced (absK μ U) χ 1 f := hf
  rw [rootLine,← Matrix.mul_assoc,weyl_product (by omega) hx,Matrix.mul_assoc,
    hi.mult _ _ (factor_par hij hx).1,root_factor μ U hu hc hn hχ hij hx,he _ hx,mul_assoc]
  rfl

include hd

lemma root_H_tail {f : F K N} (hf : f ∈ space (absK μ U) χ) (g : Mat K N) :
    TailFn (rootChar (absK μ U) χ j i)
      (H μ (absK μ U) (rootChar (absK μ U) χ i j) a (rootLine i j f g)) := by
  have hm := intertwine_mem μ U hu hc hn hχ hij ha hd hf
  have hc' : Chars (χ ∘ Equiv.swap i j) := fun k => hχ _
  have hl := rootLine_tail μ U hu hc hn hc' hij hm g
  rw [root_sflip,root_H_eq μ U hu hc hn hχ hij ha hf] at hl
  have hn' := rootWt_ne μ U hu hc hn hχ i (neg_ne_zero.mpr one_ne_zero)
  simpa only [inv_mul_cancel_left₀ hn'] using
    hl.smul (rootWt (absK μ U) χ i (-1))⁻¹

lemma twice_scalar
    (hs : ∃ c : ℂ, c ≠ 0 ∧ ∀ P : K → ℂ, IsLocallyConstant P → ∀ z : ℂ,
      (∀ᶠ x in cocompact K, P x = z * rootChar (absK μ U) χ i j x) →
      TailFn (rootChar (absK μ U) χ j i)
        (H μ (absK μ U) (rootChar (absK μ U) χ i j) a P) →
      reg μ (absK μ U) (rootChar (absK μ U) χ j i) a
        (H μ (absK μ U) (rootChar (absK μ U) χ i j) a P) = c * z) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ f ∈ space (absK μ U) χ,
      intertwine μ (absK μ U) (rootChar (absK μ U) χ j i) a i j
        (intertwine μ (absK μ U) (rootChar (absK μ U) χ i j) a i j f) = c • f := by
  obtain ⟨c,hc',hs'⟩ := hs
  let α := rootWt (absK μ U) χ i (-1)
  have hα : α ≠ 0 := rootWt_ne μ U hu hc hn hχ i (neg_ne_zero.mpr one_ne_zero)
  refine ⟨α*c*α,mul_ne_zero (mul_ne_zero hα hc') hα,?_⟩
  intro f hf
  funext g
  have hh := root_H_tail μ U hu hc hn hχ hij ha hd hf g
  obtain ⟨hl,ht⟩ := rootLine_spec μ U hu hc hn hχ hij hf g
  rw [intertwine,root_H_eq μ U hu hc hn hχ hij ha hf g,
    reg_smul μ (root_reg μ U hu hc hn hχ j i) ha hh,hs' _ hl _ ht hh,
    Pi.smul_apply,smul_eq_mul,mul_assoc,mul_assoc]
end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory Filter Topology ValuativeRel
open scoped Classical

variable {K : Type} [Field K] [ValuativeRel K] {γ : K → ℂ} {x y z : K}

def condBall (γ : K → ℂ) : Set K :=
  {y | valuation K y < 1 ∧ ∀ x ∈ unitBall K, γ (1+x*y) = 1}

theorem condBall_subset (γ : K → ℂ) : condBall γ ⊆ smallBall K := fun _ h => h.1

theorem condBall_unit (hx : x ∈ unitBall K) (hy : y ∈ smallBall K) :
    valuation K (1+x*y) = 1 := by
  rw [(valuation K).map_add_eq_of_lt_left, map_one]
  rw [map_one,map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hx) hy

theorem condBall_eq (hh : ∀ x : K, valuation K x = 1 → γ x = 1) :
    condBall γ = smallBall K :=
  Set.Subset.antisymm (condBall_subset _) fun _ hy => ⟨hy,fun _ hx => hh _ (condBall_unit hx hy)⟩

private theorem condBall_le (hz : z ≠ 0) (hy : valuation K y ≤ valuation K z)
    (hc : z ∈ condBall γ) : y ∈ condBall γ := by
  refine ⟨lt_of_le_of_lt hy hc.1,fun x hx => ?_⟩
  have hr : x*y/z ∈ unitBall K := by
    change valuation K (x*y/z) ≤ 1
    rw [map_div₀,div_le_one₀ (by simp [zero_lt_iff,hz]),map_mul]
    exact le_trans (mul_le_of_le_one_left zero_le hx) hy
  simpa only [div_mul_cancel₀ _ hz] using hc.2 _ hr

variable [TopologicalSpace K] [IsNonarchimedeanLocalField K]

omit [IsNonarchimedeanLocalField K] in
theorem condBall_zero (hγ : RegChar γ) : (0:K) ∈ condBall γ := by
  have h1 : γ 1 = 1 := hγ.lc.self_of_nhds
  simp [condBall,h1]

private theorem condBall_nhds (hγ : RegChar γ) : condBall γ ∈ 𝓝 (0:K) := by
  have ht : Tendsto (fun y : K => 1+y) (𝓝 0) (𝓝 1) := by
    simpa only [add_zero] using (show Continuous (fun y : K => 1+y) from continuous_const.add continuous_id).tendsto 0
  obtain ⟨r,hr,hs⟩ := (IsValuativeTopology.hasBasis_nhds_zero' K).mem_iff.mp (ht.eventually hγ.lc)
  have hb := (IsValuativeTopology.hasBasis_nhds_zero' K).mem_of_mem hr
  filter_upwards [hb,(smallBall_open K).mem_nhds (show (0:K) ∈ smallBall K by simp [smallBall])]
    with y hy hy'
  refine ⟨hy',fun x hx => hs (show valuation K (x*y) < r from ?_)⟩
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hx) hy

private theorem condBall_loc (hz : z ≠ 0) :
    ∀ᶠ y in 𝓝 z, y ∈ condBall γ ↔ z ∈ condBall γ := by
  have hopen := (valuation K).isOpen_sphere (r := (valuation K).restrict z) (by simp [hz])
  filter_upwards [hopen.mem_nhds (show z ∈ _ from rfl)] with y hy
  change (valuation K).restrict y = (valuation K).restrict z at hy
  have he : valuation K y = valuation K z :=
    le_antisymm ((valuation K).restrict_le_iff.mp hy.le) ((valuation K).restrict_le_iff.mp hy.ge)
  have hy' : y ≠ 0 := by intro hy'; have h := he.symm; simp [hy',hz] at h
  exact ⟨condBall_le hy' he.ge,condBall_le hz he.le⟩

theorem condBall_open (hγ : RegChar γ) : IsOpen (condBall γ) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  by_cases h : z = 0
  · exact h.symm ▸ condBall_nhds hγ
  filter_upwards [condBall_loc (γ := γ) h] with y hy
  exact hy.mpr hz

theorem condBall_compact (hγ : RegChar γ) : IsCompact (condBall γ) := by
  refine (smallBall_compact K).of_isClosed_subset ?_ (condBall_subset _)
  rw [← isOpen_compl_iff]
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  have h : z ≠ 0 := fun he => hz (he.symm ▸ condBall_zero hγ)
  filter_upwards [condBall_loc (γ := γ) h] with y hy
  exact mt hy.mp hz

variable [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
variable (μ : Measure K) [μ.IsAddHaarMeasure]

theorem unitBall_affine (hx : x ∈ unitBall K) (hz : valuation K z = 1) (f : K → ℂ) :
    (∫ u in unitBall K, f (z*u+x) ∂μ) = ∫ u in unitBall K, f u ∂μ := by
  have hn : (unitBall K).Nonempty := ⟨x,hx⟩
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have ha : absK μ (unitBall K) z = 1 :=
    abs_unit μ _ (unitBall_open K) (unitBall_compact K) hn hz
  have hm (u : K) : z*u+x ∈ unitBall K ↔ u ∈ unitBall K := by
    let L := (valuation K).leAddSubgroup 1
    have he : z*u ∈ unitBall K ↔ u ∈ unitBall K := by simp [unitBall,map_mul,hz]
    rw [← he]
    exact ⟨fun h => by simpa using (show z*u+x-x ∈ unitBall K from L.sub_mem h hx),
      fun h => L.add_mem h hx⟩
  let F := (unitBall K).indicator f
  have he := haar_scale μ _ (unitBall_open K) (unitBall_compact K) hn hz0 (fun u => F (u+x))
  rw [ha,Complex.ofReal_one,inv_one,one_mul,integral_add_right_eq_self] at he
  rw [← integral_indicator (unitBall_open K).measurableSet,
    ← integral_indicator (unitBall_open K).measurableSet]
  refine Eq.trans ?_ he
  congr 1
  funext u
  simp only [F,Set.indicator,hm]

theorem condBall_integral (hγ : RegChar γ) {y : K} (hy : y ∈ smallBall K) :
    (∫ x in unitBall K, γ (1+x*y) ∂μ) =
      if y ∈ condBall γ then (μ.real (unitBall K) : ℂ) else 0 := by
  have hm := (unitBall_open K).measurableSet
  by_cases h : y ∈ condBall γ
  · rw [ite_eq_left h]
    calc
      _ = ∫ _ in unitBall K, (1:ℂ) ∂μ := setIntegral_congr_fun hm (fun x hx => h.2 x hx)
      _ = _ := by rw [setIntegral_const,Complex.real_smul,mul_one]
  rw [ite_eq_right h]
  have he : ¬ ∀ x ∈ unitBall K, γ (1+x*y) = 1 := fun he => h ⟨hy,he⟩
  push Not at he
  obtain ⟨x,hx,hne⟩ := he
  have hz := condBall_unit hx hy
  have hi :
      γ (1+x*y) * (∫ u in unitBall K, γ (1+u*y) ∂μ) =
        (∫ u in unitBall K, γ (1+u*y) ∂μ) := by
    rw [← integral_const_mul]
    refine Eq.trans ?_ (unitBall_affine μ hx hz (fun u => γ (1+u*y)))
    apply setIntegral_congr_fun hm
    intro u hu
    have hu' := condBall_unit hu hy
    have hn : 1+x*y ≠ 0 := fun h => by simp [h] at hz
    have hn' : 1+u*y ≠ 0 := fun h => by simp [h] at hu'
    dsimp only
    rw [← hγ.mul _ _ hn hn']
    congr 1
    ring
  exact (mul_eq_zero.mp ((sub_mul _ _ _).trans (by rw [one_mul,hi,sub_self]))).resolve_left
    (sub_ne_zero.mpr hne)

end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory Filter Topology ValuativeRel
open scoped Classical

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {γ δ : K → ℂ} {a π : K}

open WithZero in
private theorem get_pi (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    ∃ π : K, π ≠ 0 ∧ (∀ x : K, π*x ∈ smallBall K ↔ x ∈ unitBall K) ∧
      ∀ x : K, x ≠ 0 → ∃ n : ℤ, valuation K x = valuation K (π^n) := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  obtain ⟨π,hπ⟩ := valuation_surjective (e.symm (exp (-1)))
  have hp : e (valuation K π) = exp (-1) := by rw [hπ,e.apply_symm_apply]
  have hn : π ≠ 0 := by intro he; simp [he] at hp; exact exp_ne_zero hp.symm
  refine ⟨π,hn,?_,?_⟩
  · intro x
    by_cases hx : x = 0
    · simp [smallBall,unitBall,hx]
    have hx' : e (valuation K x) ≠ 0 := by simp [hx]
    change valuation K (π*x) < 1 ↔ valuation K x ≤ 1
    rw [← e.strictMono.lt_iff_lt,← e.strictMono.le_iff_le,map_mul,map_mul,hp,map_one,← exp_log hx',
      ← exp_add,exp_lt_one_iff,exp_le_one_iff]
    omega
  intro x hx
  have hx' : e (valuation K x) ≠ 0 := by simp [hx]
  refine ⟨-log (e (valuation K x)),e.injective ?_⟩
  change e (valuation K x) = e (valuation K (π ^ (-log (e (valuation K x)))))
  rw [map_zpow₀,map_zpow₀,hp,← exp_zsmul,zsmul_eq_mul,Int.cast_id,neg_mul_neg,mul_one,exp_log hx']

omit [IsNonarchimedeanLocalField K] in
private theorem pi_ne (hγ : RegChar γ) (hunit : ∀ u, valuation K u = 1 → γ u = 1)
    (hγn : ∃ x, x ≠ 0 ∧ γ x ≠ 1) (hp : π ≠ 0)
    (hpow : ∀ x : K, x ≠ 0 → ∃ n : ℤ, valuation K x = valuation K (π^n)) :
    γ π ≠ 1 := by
  intro he
  have h (n : ℤ) : γ (π^n) = 1 := by
    induction n using Int.induction_on with
    | zero => rw [zpow_zero,hunit _ (map_one _)]
    | succ i ih =>
      rw [zpow_add₀ hp,zpow_one,hγ.mul _ _ (zpow_ne_zero _ hp) hp,ih,he,mul_one]
    | pred i ih =>
      have hs : (π ^ (-(i:ℤ)-1))*π = π ^ (-(i:ℤ)) := by
        rw [← zpow_add_one₀ hp,sub_add_cancel]
      rw [← hs,hγ.mul _ _ (zpow_ne_zero _ hp) hp,he,mul_one] at ih
      exact ih
  obtain ⟨x,hx,hx'⟩ := hγn
  obtain ⟨n,hn⟩ := hpow x hx
  have hu : valuation K (x / π^n) = 1 := by
    rw [map_div₀,hn,div_self ((map_ne_zero (valuation K)).mpr (zpow_ne_zero _ hp))]
  have hm := hγ.mul (x / π^n) (π^n) (div_ne_zero hx (zpow_ne_zero _ hp)) (zpow_ne_zero _ hp)
  rw [div_mul_cancel₀ _ (zpow_ne_zero _ hp), hunit _ hu,h n,mul_one] at hm
  exact hx' hm

private theorem alg_aux (Q G H O M X Y : ℂ) (hGH : G*H = Q^2) (hOM : O = Q*M)
    (hX : (Q-G)*X = -G*(O-M)) (hY : (Q-H)*Y = -H*(O-M))
    (hg : G ≠ 1) (hh : H ≠ 1) (ho : O ≠ 0) : O*M + X*Y ≠ 0 := by
  have he : (Q-G)*(Q-H)*(O*M + X*Y) = (G-1)*(H-1)*O^2 := by
    rw [mul_add, mul_mul_mul_comm (Q-G) (Q-H) X Y,hX,hY,hOM]
    calc
      _ = (G-1)*(H-1)*(Q*M)^2 + (G*H-Q^2)*(1-Q)*M^2 := by ring
      _ = _ := by rw [hGH,sub_self,zero_mul,zero_mul,add_zero]
  intro hz
  rw [hz,mul_zero] at he
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hg) (sub_ne_zero.mpr hh)) (pow_ne_zero _ ho) he.symm

variable [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K) (hu : IsOpen U)
    (huc : IsCompact U) (hun : U.Nonempty)

include hu huc hun

private theorem ball_ratio (hp : π ≠ 0) (hpi : ∀ x, π*x ∈ smallBall K ↔ x ∈ unitBall K) :
    (μ.real (unitBall K) : ℂ) = (absK μ U π : ℂ)⁻¹ * (μ.real (smallBall K) : ℂ) := by
  let O := unitBall K
  let m := smallBall K
  have h := haar_scale μ U hu huc hun hp (m.indicator (fun _ => (1 : ℂ)))
  have hi : (fun x => m.indicator (fun _ => (1 : ℂ)) (π*x)) = O.indicator (fun _ => 1) := by
    funext x
    by_cases hx : x ∈ O
    · rw [Set.indicator_of_mem hx,Set.indicator_of_mem ((hpi x).mpr hx)]
    rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem (mt (hpi x).mp hx)]
  rw [hi,integral_indicator (unitBall_open K).measurableSet,
    integral_indicator (smallBall_open K).measurableSet,setIntegral_const,setIntegral_const,
    Complex.real_smul,Complex.real_smul,mul_one,mul_one] at h
  exact h

private theorem unram_eq (hγ : RegChar γ) (ha : a ≠ 0) (hγa : γ a ≠ (absK μ U a : ℂ)⁻¹)
    (hunit : ∀ u, valuation K u = 1 → γ u = 1)
    (hp : π ≠ 0) (hpi : ∀ x, π*x ∈ smallBall K ↔ x ∈ unitBall K) :
    ((absK μ U π : ℂ)⁻¹ - γ π) * reg μ (absK μ U) γ a (unitTail γ) =
      -γ π * ((μ.real (unitBall K) : ℂ) - (μ.real (smallBall K) : ℂ)) := by
  let S := unitBall K \ smallBall K
  let f := S.indicator (fun _ => (1 : ℂ))
  have ho : IsOpen S := (unitBall_open K).sdiff (smallBall_compact K).isClosed
  have hc : IsCompact S := (unitBall_compact K).inter_right (smallBall_open K).isClosed_compl
  have hl : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : x ∈ S
    · filter_upwards [ho.mem_nhds hx] with y hy
      unfold f; rw [Set.indicator_of_mem hx,Set.indicator_of_mem hy]
    filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hx] with y hy
    unfold f; rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem hy]
  have hf : HasCompactSupport f :=
    HasCompactSupport.intro hc (fun _ hx => Set.indicator_of_notMem hx _)
  have hm : smallBall K ⊆ unitBall K := fun x hx => (show valuation K x < 1 from hx).le
  have hi : reg μ (absK μ U) γ a f =
      (μ.real (unitBall K) : ℂ) - (μ.real (smallBall K) : ℂ) := by
    rw [reg_compact μ U hu huc hun ha hγa hl hf]
    unfold f
    rw [integral_indicator ho.measurableSet,setIntegral_const,Complex.real_smul,mul_one,
      measureReal_sdiff hm (smallBall_open K).measurableSet (unitBall_compact K).measure_lt_top.ne,
      Complex.ofReal_sub]
  have he : (fun x => unitTail γ (π*x)) =
      (fun x => γ π * unitTail γ x + -γ π * f x) := by
    funext x
    by_cases hx : x ∈ unitBall K
    · have hx' := (hpi x).mpr hx
      by_cases hxm : x ∈ smallBall K
      · have hs : x ∉ S := fun h => h.2 hxm
        simp [unitTail,hx',hxm,f,hs]
      have hs : x ∈ S := ⟨hx,hxm⟩
      have h1 := hunit x (le_antisymm hx (not_lt.mp hxm))
      simp [unitTail,hx',hxm,f,hs,h1]
    have hx' := mt (hpi x).mp hx
    have hxm := mt (@hm x) hx
    have hs : x ∉ S := fun h => hx h.1
    have hx0 : x ≠ 0 := by rintro rfl; simp [unitBall] at hx
    simp [unitTail,hx',hxm,f,hs,hγ.mul π x hp hx0]
  have hs := reg_scale μ U hu huc hun hγ ha hγ.unitTail_fn hp
  have ht : TailFn γ f := tail_compact hl hf
  rw [he,reg_add μ hγ ha (hγ.unitTail_fn.smul _) (ht.smul _),
    reg_smul μ hγ ha hγ.unitTail_fn,reg_smul μ hγ ha ht,hi] at hs
  rw [sub_mul,← hs,add_sub_cancel_left]

theorem reg_unit (hγ : RegChar γ) (hδ : RegChar δ) (ha : a ≠ 0)
    (hγa : γ a ≠ (absK μ U a : ℂ)⁻¹) (hδa : δ a ≠ (absK μ U a : ℂ)⁻¹)
    (hmul : ∀ x, x ≠ 0 → γ x * δ x = ((absK μ U x : ℂ)⁻¹)^2)
    (hγn : ∃ x, x ≠ 0 ∧ γ x ≠ 1) (hδn : ∃ x, x ≠ 0 ∧ δ x ≠ 1)
    {v : ℂ} (hv : v ≠ 0) (hv' : (∀ u, valuation K u = 1 → γ u = 1) →
        v = (μ.real (smallBall K) : ℂ)) :
    (μ.real (unitBall K) : ℂ) * v +
      reg μ (absK μ U) γ a (unitTail γ) * reg μ (absK μ U) δ a (unitTail δ) ≠ 0 := by
  by_cases hunit : ∀ u, valuation K u = 1 → γ u = 1
  · have hunit' : ∀ u, valuation K u = 1 → δ u = 1 := by
      intro u hu'
      have hu0 : u ≠ 0 := by rintro rfl; simp at hu'
      have ht := hmul u hu0
      rwa [hunit u hu',one_mul,abs_unit μ U hu huc hun hu',Complex.ofReal_one,inv_one,one_pow] at ht
    obtain ⟨π,hp,hpi,hpow⟩ := get_pi K
    rw [hv' hunit]
    exact alg_aux _ _ _ _ _ _ _ (hmul π hp) (ball_ratio μ U hu huc hun hp hpi)
      (unram_eq μ U hu huc hun hγ ha hγa hunit hp hpi)
      (unram_eq μ U hu huc hun hδ ha hδa hunit' hp hpi)
      (pi_ne hγ hunit hγn hp hpow) (pi_ne hδ hunit' hδn hp hpow) (unitBall_ne μ)
  rw [reg_ramified μ U hu huc hun hγ ha hunit,zero_mul,add_zero]
  exact mul_ne_zero (unitBall_ne μ) hv

end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory Filter Topology ValuativeRel
open scoped Classical
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {γ δ : K → ℂ} {a x y : K}

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private lemma outer_arg (hx : x ≠ 0) (hy : 1 ≤ valuation K y) :
    x⁻¹ + y ∈ smallBall K ↔ y^2 * (x + y⁻¹) ∈ smallBall K := by
  have hy0 := (valuation K).pos_iff.mp (zero_lt_one.trans_le hy)
  have hx0 := (valuation K).pos_iff.mpr hx
  have e : y^2 * (x + y⁻¹) = x*y*(x⁻¹ + y) := by field_simp; ring
  rw [e]
  simp only [smallBall,Set.mem_ofPred_eq,map_mul]
  rcases lt_trichotomy (valuation K x * valuation K y) 1 with h|h|h
  · have h' : valuation K y < (valuation K x)⁻¹ := by
      apply lt_of_mul_lt_mul_left _ hx0.le
      rw [mul_inv_cancel₀ hx0.ne']; exact h
    have hxy : valuation K y < valuation K x⁻¹ := by rw [map_inv₀]; exact h'
    rw [(valuation K).map_add_eq_of_lt_left hxy,map_inv₀,mul_right_comm,
      mul_inv_cancel₀ hx0.ne',one_mul]
    exact iff_of_false (not_lt.mpr (hy.trans h'.le)) (not_lt.mpr hy)
  · rw [h,one_mul]
  · have h' : valuation K x⁻¹ < valuation K y := by
      rw [map_inv₀,inv_lt_iff_one_lt_mul₀ hx0]
      rwa [mul_comm]
    rw [(valuation K).map_add_eq_of_lt_right h']
    exact iff_of_false (not_lt.mpr hy) (not_lt.mpr (one_le_mul_of_one_le_of_one_le h.le hy))

omit [IsNonarchimedeanLocalField K] in
private lemma arg_big (hγ : RegChar γ) (hx : x ≠ 0) (hy : 1 ≤ valuation K y) :
    γ x * unitTail γ (x⁻¹+y) = (γ y)⁻¹ * unitTail γ (y^2*(x+y⁻¹)) := by
  have hy0 := (valuation K).pos_iff.mp (zero_lt_one.trans_le hy)
  have hγy : γ y ≠ 0 := by
    have h := hγ.mul y y⁻¹ hy0 (inv_ne_zero hy0)
    rw [mul_inv_cancel₀ hy0,hγ.lc.self_of_nhds] at h
    exact left_ne_zero_of_mul (h.symm ▸ one_ne_zero)
  by_cases hs : x⁻¹+y ∈ smallBall K
  · simp [unitTail,hs,(outer_arg hx hy).mp hs]
  have hn : x⁻¹+y ≠ 0 := by intro h; apply hs; simp [h,smallBall]
  simp only [unitTail,ite_eq_right hs,ite_eq_right (mt (outer_arg hx hy).mpr hs)]
  rw [show y^2*(x+y⁻¹) = y*(x*(x⁻¹+y)) by field_simp; ring,
    hγ.mul _ _ hy0 (mul_ne_zero hx hn),hγ.mul _ _ hx hn,inv_mul_cancel_left₀ hγy]

omit [IsNonarchimedeanLocalField K] in
private lemma arg_small (hγ : RegChar γ) (hx : x ≠ 0) (hy : y ∈ smallBall K) :
    γ x * unitTail γ (x⁻¹+y) =
      (unitBall K).indicator (fun u => γ (1+u*y)) x := by
  change valuation K y < 1 at hy
  have hx0 := (valuation K).pos_iff.mpr hx
  by_cases hu : x ∈ unitBall K
  · have he : 1 ≤ valuation K x⁻¹ := by rw [map_inv₀]; exact (one_le_inv₀ hx0).mpr hu
    have hn : 1 ≤ valuation K (x⁻¹+y) := by
      rw [(valuation K).map_add_eq_of_lt_left (hy.trans_le he)]; exact he
    have hne := (valuation K).pos_iff.mp (zero_lt_one.trans_le hn)
    have hout : x⁻¹+y ∉ smallBall K := not_lt.mpr hn
    rw [Set.indicator_of_mem hu,unitTail,ite_eq_right hout,← hγ.mul _ _ hx hne,
      mul_add,mul_inv_cancel₀ hx]
  have hl : valuation K x⁻¹ < 1 := by
    rw [map_inv₀,inv_lt_one₀ hx0]
    exact lt_of_not_ge hu
  have hmem : x⁻¹+y ∈ smallBall K := (valuation K).map_add_lt hl hy
  rw [Set.indicator_of_notMem hu,unitTail,ite_eq_left hmem,mul_zero]

variable [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K)
  (hu : IsOpen U) (huc : IsCompact U) (hun : U.Nonempty)

omit [SecondCountableTopology K] in
private lemma reg_congr_ne {F G : K → ℂ} (ha : a ≠ 0) (h : ∀ x, x ≠ 0 → F x = G x) :
    reg μ (absK μ U) γ a F = reg μ (absK μ U) γ a G := by
  have hK : (𝓝[≠] (0 : K)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot,
      mem_closure_iff_nhds_basis (IsValuativeTopology.hasBasis_nhds_zero' K)]
    intro r hr
    obtain ⟨u, rfl⟩ := ValuativeRel.valuation_surjective r
    obtain ⟨v, hv, hv'⟩ := Valuation.IsNontrivial.exists_lt_one (v := valuation K)
    refine ⟨u*v, mul_ne_zero (fun h => hr (by simp [h])) hv, ?_⟩
    change valuation K (u*v) < valuation K u
    rw [map_mul]
    exact (mul_lt_mul_of_pos_left hv' (pos_iff_ne_zero.mpr hr)).trans_eq (mul_one _)
  unfold reg
  congr 1
  apply integral_congr_ae
  filter_upwards [μ.ae_ne 0] with x hx
  rw [h _ hx,h _ (mul_ne_zero ha hx)]

omit [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] in
private lemma reg_ind {F : K → ℂ} {S : Set K} (ho : IsOpen S) (hc : IsCompact S)
    (hf : IsLocallyConstant F) :
    IsLocallyConstant (S.indicator F) ∧ HasCompactSupport (S.indicator F) := by
  constructor
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    by_cases hy : y ∈ S
    · filter_upwards [ho.mem_nhds hy,hf.eventually_eq y] with z hz he
      rw [Set.indicator_of_mem hz,Set.indicator_of_mem hy,he]
    filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hy] with z hz
    rw [Set.indicator_of_notMem hz,Set.indicator_of_notMem hy]
  rw [hasCompactSupport_iff_eventuallyEq,coclosedCompact_eq_cocompact]
  filter_upwards [hc.compl_mem_cocompact] with z hz
  exact Set.indicator_of_notMem hz _

include hu huc hun

private lemma test_small (hγ : RegChar γ) (ha : a ≠ 0)
    (hγa : γ a ≠ (absK μ U a : ℂ)⁻¹) (hy : y ∈ smallBall K) :
    reg μ (absK μ U) γ a (fun x => γ x * unitTail γ (x⁻¹+y)) =
      if y ∈ condBall γ then (μ.real (unitBall K) : ℂ) else 0 := by
  have he : (unitBall K).indicator (fun x => γ (1+x*y)) =
      (unitBall K).indicator (fun x => unitTail γ (1+x*y)) := by
    funext x
    by_cases hx : x ∈ unitBall K
    · have hn : 1+x*y ∉ smallBall K := not_lt.mpr (condBall_unit hx hy).ge
      rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx,unitTail,ite_eq_right hn]
    rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem hx]
  have hf := reg_ind (unitBall_open K) (unitBall_compact K)
    (hγ.unitTail_fn.1.comp_continuous
      (show Continuous (fun x : K => 1+x*y) from continuous_const.add (continuous_id.mul continuous_const)))
  simp only [Function.comp_def] at hf
  rw [reg_congr_ne μ U (G := (unitBall K).indicator (fun x => γ (1+x*y))) ha (fun x hx => arg_small hγ hx hy),he,
    reg_compact μ U hu huc hun ha hγa hf.1 hf.2,← he,integral_indicator (unitBall_open K).measurableSet,
    condBall_integral μ hγ hy]

private lemma test_big (hγ : RegChar γ) (ha : a ≠ 0)
    (hγa : γ a ≠ (absK μ U a : ℂ)⁻¹)
    (hmul : ∀ x, x ≠ 0 → γ x * δ x = ((absK μ U x : ℂ)⁻¹)^2)
    (hy : 1 ≤ valuation K y) :
    reg μ (absK μ U) γ a (fun x => γ x * unitTail γ (x⁻¹+y)) =
      reg μ (absK μ U) γ a (unitTail γ) * δ y := by
  have hy0 := (valuation K).pos_iff.mp (zero_lt_one.trans_le hy)
  have hy2 := pow_ne_zero 2 hy0
  have hf := hγ.unitTail_fn.scale hγ hy2
  have hγy : γ y ≠ 0 := by
    have h := hγ.mul y y⁻¹ hy0 (inv_ne_zero hy0)
    rw [mul_inv_cancel₀ hy0,hγ.lc.self_of_nhds] at h
    exact left_ne_zero_of_mul (h.symm ▸ one_ne_zero)
  have hsq : (absK μ U (y^2) : ℂ)⁻¹ = γ y * δ y := by
    rw [hmul y hy0,pow_two,pow_two,show absK μ U (y*y) = absK μ U y * absK μ U y from
      Osc61.absK_mul μ U hu huc hun hy0 hy0,
      Complex.ofReal_mul,mul_inv]
  rw [reg_congr_ne μ U ha (fun x hx => arg_big hγ hx hy),
    reg_smul μ hγ ha (hf.shift hγ y⁻¹),reg_shift μ U hu huc hun hγ ha hγa hf y⁻¹,
    reg_scale μ U hu huc hun hγ ha hγ.unitTail_fn hy2,hsq,← mul_assoc,inv_mul_cancel_left₀ hγy,mul_comm]

theorem reg_test_eval (hγ : RegChar γ) (hδ : RegChar δ) (ha : a ≠ 0)
    (hγa : γ a ≠ (absK μ U a : ℂ)⁻¹) (hδa : δ a ≠ (absK μ U a : ℂ)⁻¹)
    (hmul : ∀ x, x ≠ 0 → γ x * δ x = ((absK μ U x : ℂ)⁻¹)^2) :
    TailFn δ (fun y => reg μ (absK μ U) γ a (fun x => γ x * unitTail γ (x⁻¹ + y))) ∧
    reg μ (absK μ U) δ a (fun y => reg μ (absK μ U) γ a (fun x => γ x * unitTail γ (x⁻¹ + y))) =
      (μ.real (unitBall K) : ℂ) * (μ.real (condBall γ) : ℂ) +
        reg μ (absK μ U) γ a (unitTail γ) * reg μ (absK μ U) δ a (unitTail δ) := by
  let J := (condBall γ).indicator (fun _ => (μ.real (unitBall K) : ℂ))
  let D := reg μ (absK μ U) γ a (unitTail γ)
  have he : (fun y => reg μ (absK μ U) γ a (fun x => γ x * unitTail γ (x⁻¹+y))) =
      (fun y => J y + D * unitTail δ y) := by
    funext y
    by_cases hy : y ∈ smallBall K
    · rw [test_small μ U hu huc hun hγ ha hγa hy]
      simp [J,Set.indicator,unitTail,hy]
    rw [test_big μ U hu huc hun hγ ha hγa hmul (le_of_not_gt hy)]
    simp [J,D,unitTail,hy,mt (condBall_subset γ (a := y)) hy]
  have hj : IsLocallyConstant J ∧ HasCompactSupport J :=
    reg_ind (condBall_open hγ) (condBall_compact hγ) (by
      rw [IsLocallyConstant.iff_eventually_eq]; exact fun _ => Eventually.of_forall fun _ => rfl)
  have hjt : TailFn δ J := tail_compact hj.1 hj.2
  have hJT : reg μ (absK μ U) δ a J =
      (μ.real (unitBall K) : ℂ) * (μ.real (condBall γ) : ℂ) := by
    rw [reg_compact μ U hu huc hun ha hδa hj.1 hj.2]
    unfold J
    rw [integral_indicator_const _ (condBall_open hγ).measurableSet,Complex.real_smul,mul_comm]
  rw [he]
  refine ⟨hjt.add (hδ.unitTail_fn.smul D),?_⟩
  rw [reg_add μ hδ ha hjt (hδ.unitTail_fn.smul D),hJT,reg_smul μ hδ ha hδ.unitTail_fn]

theorem reg_test (hγ : RegChar γ) (hδ : RegChar δ) (ha : a ≠ 0)
    (hγa : γ a ≠ (absK μ U a : ℂ)⁻¹) (hδa : δ a ≠ (absK μ U a : ℂ)⁻¹)
    (hmul : ∀ x, x ≠ 0 → γ x * δ x = ((absK μ U x : ℂ)⁻¹)^2)
    (hγn : ∃ x, x ≠ 0 ∧ γ x ≠ 1) (hδn : ∃ x, x ≠ 0 ∧ δ x ≠ 1) :
    TailFn δ (fun y => reg μ (absK μ U) γ a (fun x => γ x * unitTail γ (x⁻¹ + y))) ∧
    reg μ (absK μ U) δ a (fun y => reg μ (absK μ U) γ a (fun x => γ x * unitTail γ (x⁻¹ + y))) ≠ 0 := by
  obtain ⟨ht,he⟩ := reg_test_eval μ U hu huc hun hγ hδ ha hγa hδa hmul
  refine ⟨ht,?_⟩
  rw [he]
  apply reg_unit μ U hu huc hun hγ hδ ha hγa hδa hmul hγn hδn
  · exact Complex.ofReal_ne_zero.mpr
      (ENNReal.toReal_pos ((condBall_open hγ).measure_pos μ ⟨0,condBall_zero hγ⟩).ne'
        (condBall_compact hγ).measure_lt_top.ne).ne'
  · intro hh
    rw [condBall_eq hh]

end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory Filter Topology ValuativeRel
open scoped Classical

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]

private theorem mean_ball (T : Set K) (hc : IsCompact T) :
    ∃ L : AddSubgroup K, IsCompact (L : Set K) ∧ IsOpen (L : Set K) ∧ T ⊆ L := by
  let B (r : ValueGroupWithZero K) := (valuation K).leAddSubgroup (1 ⊔ r)
  have ho (r) : IsOpen (B r : Set K) := by
    apply (B r).isOpen_of_mem_nhds (g := 0)
    exact mem_of_superset ((unitBall_open K).mem_nhds (show (0:K) ∈ unitBall K by simp [unitBall]))
      (fun _ hx => (show valuation K _ ≤ 1 from hx).trans le_sup_left)
  have hm {r s} (h : r ≤ s) : (B r : Set K) ⊆ B s :=
    fun _ hx => (show valuation K _ ≤ 1 ⊔ r from hx).trans (sup_le_sup_left h 1)
  have hv : T ⊆ ⋃ r, (B r : Set K) :=
    fun x _ => Set.mem_iUnion.mpr ⟨valuation K x,show valuation K x ≤ 1 ⊔ valuation K x from le_sup_right⟩
  obtain ⟨r,hr⟩ := hc.elim_directed_cover (fun r => (B r : Set K)) ho hv
    (fun r s => ⟨r ⊔ s,hm le_sup_left,hm le_sup_right⟩)
  exact ⟨B r,IsNonarchimedeanLocalField.isCompact_closedBall K _,ho r,hr⟩

private theorem mean_lc {f : K → ℂ} (hl : IsLocallyConstant f)
    {L : AddSubgroup K} (hc : IsCompact (L : Set K)) (ho : IsOpen (L : Set K))
    (hz : ∀ x ∉ L, f x = 0) :
    IsLocallyConstant (fun t : K => fun x => f (x+t)) := by
  have h : ∀ᶠ t in 𝓝 (0 : K), ∀ x ∈ (L : Set K), f (x+t) = f x := by
    apply hc.eventually_forall_of_forall_eventually
    intro x _
    have ht : Tendsto (fun p : K × K => p.2 + p.1) (𝓝 (0,x)) (𝓝 x) := by
      simpa using (show Continuous (fun p : K × K => p.2 + p.1) from continuous_snd.add continuous_fst).tendsto ((0 : K),x)
    filter_upwards [ht.eventually (hl.eventually_eq x),
      (continuous_snd.tendsto ((0 : K),x)).eventually (hl.eventually_eq x)] with p hp h'
    exact hp.trans h'.symm
  rw [IsLocallyConstant.iff_eventually_eq]
  intro t
  have ht : Tendsto (fun s => s-t) (𝓝 t) (𝓝 0) := by
    simpa using (show Continuous (fun s : K => s-t) from continuous_id.sub continuous_const).tendsto t
  filter_upwards [ht.eventually h,ht.eventually (ho.mem_nhds L.zero_mem)] with s hs hL
  funext x
  rw [show x+s = x+t+(s-t) by abel]
  by_cases hx : x+t ∈ L
  · exact hs _ hx
  · rw [hz _ hx,hz _ (fun he => hx (by simpa only [add_sub_cancel_right] using L.sub_mem he hL))]




variable [MeasurableSpace K] [BorelSpace K]

theorem mean_zero (μ : Measure K) [μ.IsAddHaarMeasure] (D : Submodule ℂ (K → ℂ))
    {F : K → ℂ} (hl : IsLocallyConstant F) (hc : HasCompactSupport F)
    (hint : (∫ x, F x ∂μ) = 0) (ht : ∀ t : K, (fun x => F (x+t)) - F ∈ D) : F ∈ D := by
  obtain ⟨L,hL,ho,hs⟩ := mean_ball _ hc.isCompact
  have hz (x : K) (hx : x ∉ L) : F x = 0 :=
    not_ne_iff.mp fun hn => hx (hs (subset_tsupport F hn))
  have : CompactSpace L := isCompact_iff_compactSpace.mp hL
  let r (t : K) (x : K) := F (x+t)
  have hfin : (Set.range (fun t : L => r t.val)).Finite :=
    ((mean_lc hl hL ho hz).comp_continuous continuous_subtype_val).range_finite
  let S := hfin.toFinset
  have hS (g : K → ℂ) : g ∈ S ↔ ∃ t ∈ L, r t = g := by
    simp only [S,Set.Finite.mem_toFinset,Set.mem_range,Subtype.exists]
    constructor <;> rintro ⟨t,ht,h⟩ <;> exact ⟨t,ht,h⟩
  let T (x : K) := ∑ g ∈ S, g x
  have hT (x : K) (hx : x ∈ L) : T x = T 0 := by
    refine Finset.sum_bij (fun g _ y => g (y+x)) ?_ ?_ ?_ (fun g _ => by simp)
    · intro g hg
      obtain ⟨t,ht,rfl⟩ := (hS g).mp hg
      exact (hS _).mpr ⟨x+t,L.add_mem hx ht,by simp [r,add_assoc]⟩
    · intro g _ i _ he
      funext y
      simpa using congrFun he (y-x)
    · intro g hg
      obtain ⟨t,ht,rfl⟩ := (hS g).mp hg
      refine ⟨r (t-x),(hS _).mpr ⟨_,L.sub_mem ht hx,rfl⟩,?_⟩
      funext y
      simp [r,add_assoc]
  have hT' (x : K) (hx : x ∉ L) : T x = 0 := by
    refine Finset.sum_eq_zero fun g hg => ?_
    obtain ⟨t,ht,rfl⟩ := (hS g).mp hg
    exact hz _ (fun h => hx (by simpa using L.sub_mem h ht))
  have hi : ∀ g ∈ S, Integrable g μ := by
    intro g hg
    obtain ⟨t,ht,rfl⟩ := (hS g).mp hg
    apply (hl.continuous.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
    exact HasCompactSupport.intro hL fun x hx => hz _ (fun h => hx (by simpa using L.sub_mem h ht))
  have h0 : (∫ x, T x ∂μ) = 0 := by
    unfold T
    rw [integral_finsetSum S hi]
    refine Finset.sum_eq_zero fun g hg => ?_
    obtain ⟨t,_,rfl⟩ := (hS g).mp hg
    exact (integral_add_right_eq_self F t).trans hint
  have hT0 : T 0 = 0 := by
    have he : T = (L : Set K).indicator (fun _ => T 0) := by
      funext x
      by_cases hx : x ∈ L
      · exact (hT x hx).trans (Set.indicator_of_mem hx (fun _ => T 0)).symm
      · exact (hT' x hx).trans (Set.indicator_of_notMem hx (fun _ => T 0)).symm
    have hp : μ.real L ≠ 0 := (ENNReal.toReal_pos
      (ho.measure_pos μ ⟨_,L.zero_mem⟩).ne' hL.measure_lt_top.ne).ne'
    rw [he,integral_indicator_const _ ho.measurableSet] at h0
    exact (smul_eq_zero.mp h0).resolve_left hp
  have ht' : (∑ g ∈ S, g) = 0 := by
    funext x
    rw [Finset.sum_apply]
    by_cases hx : x ∈ L
    · exact (hT x hx).trans hT0
    · exact hT' x hx
  have hm : ∑ g ∈ S, (g-F) ∈ D := by
    refine D.sum_mem fun g hg => ?_
    obtain ⟨t,_,rfl⟩ := (hS g).mp hg
    exact ht t
  rw [Finset.sum_sub_distrib,ht',zero_sub,Finset.sum_const,← Nat.cast_smul_eq_nsmul ℂ] at hm
  have hs' : S.Nonempty := ⟨r 0,(hS _).mpr ⟨_,L.zero_mem,rfl⟩⟩
  have hn : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hs'.card_ne_zero
  simpa [inv_smul_smul₀ hn] using D.smul_mem (S.card : ℂ)⁻¹ (D.neg_mem hm)

end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory Filter Topology
open scoped Classical
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure] {γ δ F G : K → ℂ} {a b : K} {r : K → ℝ}

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [SecondCountableTopology K] [BorelSpace K] [μ.IsAddHaarMeasure] in
theorem H_translate (t : K) :
    H μ r γ a (fun x => F (x+t)) = fun x => H μ r γ a F (x+t) := by
  funext y
  simp only [H,add_assoc]

namespace CompAux
omit [Field K] [ValuativeRel K] [IsNonarchimedeanLocalField K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] in
lemma tail_smul (hf : TailFn γ F) (c : ℂ) : TailFn γ (c • F) := hf.smul c

omit [Field K] [ValuativeRel K] [IsNonarchimedeanLocalField K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] in
lemma tail_sub (hf : TailFn γ F) (hg : TailFn γ G) : TailFn γ (F-G) := by
  have he : F-G = fun x => F x + (-1:ℂ)*G x := by
    funext x; simp [sub_eq_add_neg]
  rw [he]
  exact hf.add (hg.smul _)

omit [SecondCountableTopology K] in
lemma reg_sub (hγ : RegChar γ) (ha : a ≠ 0) (hf : TailFn γ F) (hg : TailFn γ G) :
    reg μ r γ a (F-G) = reg μ r γ a F - reg μ r γ a G := by
  have he : F-G = fun x => F x + (-1:ℂ)*G x := by
    funext x; simp [sub_eq_add_neg]
  rw [he,reg_add μ hγ ha hf (hg.smul _),reg_smul μ hγ ha hg]
  simp [sub_eq_add_neg]

omit [SecondCountableTopology K] in
lemma H_sub (hγ : RegChar γ) (ha : a ≠ 0) (hF : TailFn γ F) (hG : TailFn γ G) :
    H μ r γ a (F-G) = H μ r γ a F - H μ r γ a G := by
  rw [show F-G = F + (-1:ℂ) • G by simp [sub_eq_add_neg],
    H_add μ hγ ha hF (tail_smul hG _),H_smul μ hγ ha hG]
  simp [sub_eq_add_neg]

def kernel (r : K → ℝ) (γ δ : K → ℂ) (a : K) (hγ : RegChar γ)
    (hδ : RegChar δ) (ha : a ≠ 0) : Submodule ℂ (K → ℂ) := {
  carrier := {f | TailFn γ f ∧ TailFn δ (H μ r γ a f) ∧ reg μ r δ a (H μ r γ a f) = 0}
  zero_mem' := by
    have hz : H μ r γ a 0 = 0 := by funext; simp [H,reg]
    rw [Set.mem_ofPred_eq,hz]
    exact ⟨tail_compact IsLocallyConstant.zero HasCompactSupport.zero,
      tail_compact IsLocallyConstant.zero HasCompactSupport.zero,by simp [reg]⟩, add_mem' := by
    rintro f g ⟨hf,hf',hf''⟩ ⟨hg,hg',hg''⟩
    rw [Set.mem_ofPred_eq,H_add μ hγ ha hf hg]
    refine ⟨hf.add hg,hf'.add hg',?_⟩
    exact (reg_add μ hδ ha hf' hg').trans (by rw [hf'',hg'',add_zero])
  smul_mem' := by
    rintro c f ⟨hf,hf',hf''⟩
    rw [Set.mem_ofPred_eq,H_smul μ hγ ha hf]
    refine ⟨hf.smul c,hf'.smul c,?_⟩
    exact (reg_smul μ hδ ha hf' c).trans (by rw [hf'',mul_zero])
}

end CompAux

variable (U : Set K) (hu : IsOpen U) (huc : IsCompact U) (hun : U.Nonempty)
include hu huc hun

theorem H_dilate (hγ : RegChar γ) (ha : a ≠ 0) (hF : TailFn γ F) (hb : b ≠ 0) :
    H μ (absK μ U) γ a (fun x => F (b*x)) =
      fun y => (γ b * absK μ U b) * H μ (absK μ U) γ a F (b*y) := by
  funext y
  obtain ⟨A,hA,h⟩ := reg_inner_patch hγ (hF.scale hγ hb) y
  obtain ⟨B,hB,k⟩ := reg_inner_patch hγ hF (b*y)
  have he : reg μ (absK μ U) γ a (fun x => A (b*x)) =
      reg μ (absK μ U) γ a (fun x => γ b * B x) := by
    apply reg_ignore_zero μ ha
    intro x hx
    rw [h _ (mul_ne_zero hb hx),k _ hx,hγ.mul _ _ hb hx,mul_assoc, mul_add,
      mul_inv_rev,mul_left_comm b _ b⁻¹,mul_inv_cancel₀ hb,mul_one]
  rw [reg_scale μ U hu huc hun hγ ha hA hb,reg_smul μ hγ ha hB] at he
  rw [H,H,← reg_ignore_zero μ ha h,← reg_ignore_zero μ ha k]
  have hne : (absK μ U b : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Osc61.absK_pos μ U hu huc hun hb).ne'
  have hh := congrArg ((absK μ U b : ℂ) * ·) he
  simp only [← mul_assoc,mul_inv_cancel₀ hne,one_mul] at hh
  exact hh.trans (by ring)

theorem reg_comp_zero (hγ : RegChar γ) (hδ : RegChar δ) (ha : a ≠ 0)
    (hγa : γ a ≠ (absK μ U a : ℂ)⁻¹) (hδa : δ a ≠ (absK μ U a : ℂ)⁻¹)
    (hl : IsLocallyConstant F) (hc : HasCompactSupport F)
    (htail : TailFn δ (H μ (absK μ U) γ a F)) :
    reg μ (absK μ U) δ a (H μ (absK μ U) γ a F) = 0 := by
  let q : ℂ := absK μ U a
  have hq : q ≠ 0 := Complex.ofReal_ne_zero.mpr (Osc61.absK_pos μ U hu huc hun ha).ne'
  let Fa := fun x => F (a*x)
  let G := Fa - q⁻¹ • F
  have hf : TailFn γ F := tail_compact hl hc
  have hfa : TailFn γ Fa := hf.scale hγ ha
  have hg : TailFn γ G := CompAux.tail_sub hfa (hf.smul q⁻¹)
  have hca : HasCompactSupport Fa := by
    rw [hasCompactSupport_iff_eventuallyEq,coclosedCompact_eq_cocompact] at hc ⊢
    exact hc.comp_tendsto (tail_mul ha)
  have hcg : HasCompactSupport G := by
    apply hca.sub
    rw [hasCompactSupport_iff_eventuallyEq] at hc ⊢
    filter_upwards [hc] with x hx
    simp only [Pi.smul_apply,hx,Pi.zero_apply,smul_zero]
  have hzero : (∫ x, G x ∂μ) = 0 := by
    have hi := hl.continuous.integrable_of_hasCompactSupport hc (μ := μ)
    have hia := hfa.1.continuous.integrable_of_hasCompactSupport hca (μ := μ)
    change (∫ x, Fa x - q⁻¹ * F x ∂μ) = 0
    rw [integral_sub hia (hi.const_mul _),integral_const_mul,sub_eq_zero]
    exact haar_scale μ U hu huc hun ha F
  have hscale : H μ (absK μ U) γ a Fa =
      fun y => (γ a * q) * H μ (absK μ U) γ a F (a*y) :=
    H_dilate μ U hu huc hun hγ ha hf ha
  have hta : TailFn δ (H μ (absK μ U) γ a Fa) := by
    rw [hscale]
    exact (htail.scale hδ ha).smul _
  have htg : TailFn δ (H μ (absK μ U) γ a G) := by
    unfold G
    rw [CompAux.H_sub μ hγ ha hfa (CompAux.tail_smul hf _),H_smul μ hγ ha hf]
    exact CompAux.tail_sub hta (CompAux.tail_smul htail _)
  let D := CompAux.kernel μ (absK μ U) γ δ a hγ hδ ha
  have hmem (t : K) : (fun x => G (x+t)) - G ∈ D := by
    have hgt := hg.shift hγ t
    refine ⟨CompAux.tail_sub hgt hg,?_⟩
    rw [CompAux.H_sub μ hγ ha hgt hg,H_translate]
    refine ⟨CompAux.tail_sub (htg.shift hδ t) htg,?_⟩
    rw [CompAux.reg_sub μ hδ ha (htg.shift hδ t) htg,reg_shift μ U hu huc hun hδ ha hδa htg,
      sub_self]
  have hge : reg μ (absK μ U) δ a (H μ (absK μ U) γ a G) = 0 :=
    (mean_zero μ D hg.1 hcg hzero hmem).2.2
  unfold G at hge
  have hsm : reg μ (absK μ U) δ a (q⁻¹ • H μ (absK μ U) γ a F) =
      q⁻¹ * reg μ (absK μ U) δ a (H μ (absK μ U) γ a F) :=
    reg_smul μ hδ ha htail _
  rw [CompAux.H_sub μ hγ ha hfa (CompAux.tail_smul hf _),H_smul μ hγ ha hf,
    CompAux.reg_sub μ hδ ha hta (CompAux.tail_smul htail _),hsm,
    hscale,reg_smul μ hδ ha (htail.scale hδ ha),
    reg_scale μ U hu huc hun hδ ha htail ha] at hge
  change γ a * q * (q⁻¹ * _) - _ = 0 at hge
  rw [← mul_assoc,mul_assoc (γ a),mul_inv_cancel₀ hq,mul_one,← sub_mul] at hge
  exact (mul_eq_zero.mp hge).resolve_left (sub_ne_zero.mpr hγa)

end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory Filter Topology ValuativeRel
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {γ δ : K → ℂ} {a : K}
    [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K)
    (hu : IsOpen U) (huc : IsCompact U) (hun : U.Nonempty)

omit [SecondCountableTopology K] in
private lemma scalar_of_linear (hγ : RegChar γ) (hδ : RegChar δ) (ha : a ≠ 0)
    (T : (K → ℂ) → K → ℂ)
    (ht : TailFn δ (T (unitTail γ)))
    (hne : reg μ (absK μ U) δ a (T (unitTail γ)) ≠ 0)
    (hadd : ∀ {F G}, TailFn γ F → TailFn γ G → T (F + G) = T F + T G)
    (hsm : ∀ {F}, TailFn γ F → ∀ c : ℂ, T (c • F) = c • T F)
    (hz : ∀ {F}, IsLocallyConstant F → HasCompactSupport F →
      TailFn δ (T F) → reg μ (absK μ U) δ a (T F) = 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ F : K → ℂ, IsLocallyConstant F → ∀ z : ℂ,
      (∀ᶠ x in cocompact K, F x = z * γ x) → TailFn δ (T F) →
      reg μ (absK μ U) δ a (T F) = c * z := by
  refine ⟨_,hne,?_⟩
  intro F hl z htail hT
  let G := F + (-z) • unitTail γ
  have hF : TailFn γ F := ⟨hl,z,htail⟩
  have hgl : IsLocallyConstant G := (hF.add (hγ.unitTail_fn.smul (-z))).1
  have hgc : HasCompactSupport G := by
    rw [hasCompactSupport_iff_eventuallyEq,coclosedCompact_eq_cocompact]
    filter_upwards [htail,(smallBall_compact K).compl_mem_cocompact] with x hx hxb
    simp [G,hx,unitTail,show x ∉ smallBall K from hxb]
  have he : T G = fun x => T F x + (-z) * T (unitTail γ) x := by
    unfold G
    rw [hadd (G := (-z) • unitTail γ) hF (hγ.unitTail_fn.smul (-z)),hsm hγ.unitTail_fn]
    rfl
  have hg : TailFn δ (T G) := he.symm ▸ hT.add (ht.smul (-z))
  have hzero := hz hgl hgc hg
  rw [he,reg_add μ hδ ha hT (ht.smul (-z)),reg_smul μ hδ ha ht,neg_mul,← sub_eq_add_neg] at hzero
  exact (sub_eq_zero.mp hzero).trans (mul_comm _ _)

include hu huc hun
theorem reg_scalar (hγ : RegChar γ) (hδ : RegChar δ) (ha : a ≠ 0)
    (hγa : γ a ≠ (absK μ U a : ℂ)⁻¹) (hδa : δ a ≠ (absK μ U a : ℂ)⁻¹)
    (hmul : ∀ x, x ≠ 0 → γ x * δ x = ((absK μ U x : ℂ)⁻¹)^2)
    (hγn : ∃ x, x ≠ 0 ∧ γ x ≠ 1) (hδn : ∃ x, x ≠ 0 ∧ δ x ≠ 1) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ F : K → ℂ, IsLocallyConstant F → ∀ z : ℂ,
      (∀ᶠ x in cocompact K, F x = z * γ x) → TailFn δ (H μ (absK μ U) γ a F) →
      reg μ (absK μ U) δ a (H μ (absK μ U) γ a F) = c * z := by
  obtain ⟨ht,hne⟩ := reg_test μ U hu huc hun hγ hδ ha hγa hδa hmul hγn hδn
  refine scalar_of_linear μ U hγ hδ ha (H μ (absK μ U) γ a) ht hne ?_ ?_ ?_
  · exact fun hF hG => H_add μ (r := absK μ U) hγ ha hF hG
  · exact fun hF c => H_smul μ (r := absK μ U) hγ ha hF c
  · exact fun hl hc htail => reg_comp_zero μ U hu huc hun hγ hδ ha hγa hδa hl hc htail

end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory Filter
open scoped Classical
variable {K : Type} [Field K] {N : ℕ} {i j : Fin N}
variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K)
  (hu : IsOpen U) (hc : IsCompact U) (hn : U.Nonempty)
include hu hc hn

lemma root_composite {χ : Fin N → K → ℂ} (hχ : Chars χ) (hirr : irr (absK μ U) χ)
    (hij : i.val+1 = j.val) {a : K} (ha : a ≠ 0) (hd : χ i a ≠ χ j a) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ f ∈ space (absK μ U) χ,
      intertwine μ (absK μ U) (rootChar (absK μ U) χ j i) a i j
        (intertwine μ (absK μ U) (rootChar (absK μ U) χ i j) a i j f) = c • f := by
  apply twice_scalar μ U hu hc hn hχ hij ha hd
  exact reg_scalar μ U hu hc hn
    (root_reg μ U hu hc hn hχ i j) (root_reg μ U hu hc hn hχ j i) ha
    (root_distinct μ U hu hc hn hχ ha hd) (root_distinct μ U hu hc hn hχ ha hd.symm)
    (root_dual μ U hu hc hn hχ i j)
    (root_generic hχ (absK μ U) hirr i j) (root_generic hχ (absK μ U) hirr j i)

theorem swaps (N : ℕ) : Swaps (absK μ U) N := by
  intro χ hχ hirr i j hij
  by_cases he : ∀ a, a ≠ 0 → χ i a = χ j a
  · exact Or.inl he
  right
  push Not at he
  obtain ⟨a,ha,hd⟩ := he
  let χ' := χ ∘ Equiv.swap i j
  have hc' : Chars χ' := fun k => hχ _
  have hr' : irr (absK μ U) χ' := fun k l => hirr _ _
  have hd' : χ' i a ≠ χ' j a := by simpa [χ'] using hd.symm
  have hχ' : χ' ∘ Equiv.swap i j = χ := by funext k; simp [χ']
  obtain ⟨T,hT⟩ := intertwine_extend μ U hu hc hn hχ hij ha
  obtain ⟨c,hc₀,hcT⟩ := root_composite μ U hu hc hn hχ hirr hij ha hd
  obtain ⟨d,hd₀,hdT⟩ := root_composite μ U hu hc hn hc' hr' hij ha hd'
  have he₁ : rootChar (absK μ U) χ' i j = rootChar (absK μ U) χ j i :=
    root_sflip _ _ _ _
  have he₂ : rootChar (absK μ U) χ' j i = rootChar (absK μ U) χ i j := by
    funext x
    simp [rootChar,χ']
  rw [he₁,he₂] at hdT
  refine ⟨T,le_antisymm ?_ ?_,?_,?_⟩
  · apply Submodule.map_le_iff_le_comap.mpr
    intro f hf
    change T f ∈ space _ _
    rw [hT f hf]
    exact intertwine_mem μ U hu hc hn hχ hij ha hd hf
  · intro f hf
    let f' := d⁻¹ • f
    have hf' : f' ∈ space (absK μ U) χ' := Submodule.smul_mem _ _ hf
    have hg := intertwine_mem μ U hu hc hn hc' hij ha hd' hf'
    rw [he₁,hχ'] at hg
    exact ⟨_,hg,(hT _ hg).trans ((hdT f' hf').trans (smul_inv_smul₀ hd₀ f))⟩
  · intro f hf g hg h
    have hc' := congrArg (fun P : F K N => c⁻¹ • P) ((hcT f hf).symm.trans
      ((congrArg (intertwine μ (absK μ U) (rootChar (absK μ U) χ j i) a i j)
        ((hT _ hf).symm.trans (h.trans (hT _ hg)))).trans (hcT g hg)))
    simpa only [inv_smul_smul₀ hc₀] using hc'
  intro g hg f hf
  rw [hT _ (rt_mem g hg hf),hT f hf]
  funext x
  change reg _ _ _ _ (rootLine i j (rt g f) x) =
    reg μ (absK μ U) (rootChar (absK μ U) χ i j) a (rootLine i j f (x*g))
  congr 1
  funext y
  simp [rootLine,rt,Matrix.mul_assoc]

end Jac65.PS
end
end
