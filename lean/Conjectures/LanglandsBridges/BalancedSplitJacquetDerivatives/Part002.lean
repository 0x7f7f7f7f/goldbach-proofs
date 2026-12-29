import Mathlib
import Conjectures.LanglandsBridges.CosetCoinvariantModulus
import Conjectures.LanglandsBridges.BalancedSplitJacquetDerivatives.Part001

section
noncomputable section
namespace Jac65
open MeasureTheory Matrix
open scoped NNReal ENNReal

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [SecondCountableTopology K]
  [MeasurableSpace K] [BorelSpace K] {n : ℕ}

private lemma char_invol (e : Vec K n ≃ₜ+ Vec K n) (he : ∀ x, e (e x) = x) :
    addEquivAddHaarChar e = 1 := by
  have h : e.trans e = ContinuousAddEquiv.refl _ := ContinuousAddEquiv.ext he
  have hm : addEquivAddHaarChar e * addEquivAddHaarChar e = 1 := by
    rw [← addEquivAddHaarChar_trans, h, addEquivAddHaarChar_refl]
  apply NNReal.coe_injective
  apply (mul_self_inj_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)).mp
  rw [← NNReal.coe_mul, hm, NNReal.coe_one, one_mul]

private lemma shear_char (i j : Fin n) (hij : i ≠ j) (c : K)
    (e : Vec K n ≃ₜ+ Vec K n) (he : ∀ x, e x = (transvection i j c).mulVec x) :
    addEquivAddHaarChar e = 1 := by
  let f : Vec K n → Vec K n := fun x l => if l = i then -x l else x l
  have hc : Continuous f := by
    apply continuous_pi
    intro l
    by_cases h : l = i
    · simpa [f,h] using (continuous_apply (A := fun _ : Fin n => K) l).neg
    · simpa [f,h] using (continuous_apply (A := fun _ : Fin n => K) l)
  have hf (x : Vec K n) : f (f x) = x := by
    funext l
    by_cases h : l = i <;> simp [f,h]
  let F : Vec K n ≃ₜ+ Vec K n :=
    { toFun := f
      invFun := f
      left_inv := hf
      right_inv := hf
      map_add' := by
        intro x y
        funext l
        by_cases h : l = i <;> simp [f,h,add_comm]
      continuous_toFun := hc
      continuous_invFun := hc }
  have he' (x : Vec K n) (l : Fin n) : e x l = x l + (if l = i then c * x j else 0) := by
    simp [he, transvection, add_mulVec, single_mulVec, Function.update_apply]
  have hcomp (x : Vec K n) : (e.trans F) ((e.trans F) x) = x := by
    change f (e (f (e x))) = x
    funext l
    by_cases h : l = i <;> simp [f,h,he',hij.symm]
  have ht := char_invol (e.trans F) hcomp
  rwa [addEquivAddHaarChar_trans, char_invol F hf, mul_one] at ht

private lemma prod_scale (w : Fin n → K) (hw : ∀ i, w i ≠ 0) (s : Finset (Fin n)) :
    (Osc61.nScale (∏ i ∈ s, w i) : ℝ≥0∞) = ∏ i ∈ s, (Osc61.nScale (w i) : ℝ≥0∞) := by
  induction s using Finset.induction_on with
  | empty => simp [Osc61.nScale_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Osc61.nScale_mul (hw i)
      (Finset.prod_ne_zero_iff.mpr fun j _ => hw j), ENNReal.coe_mul, ih]

private lemma diagonal_char (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K) (hu : IsOpen U)
    (hc : IsCompact U) (hn : U.Nonempty) (w : Fin n → K) (hd : (diagonal w).det ≠ 0)
    (e : Vec K n ≃ₜ+ Vec K n) (he : ∀ x, e x = (diagonal w).mulVec x) :
    addEquivAddHaarChar e = Osc61.nScale (diagonal w).det := by
  rw [det_diagonal] at hd ⊢
  have hw (i) := Finset.prod_ne_zero_iff.mp hd i (Finset.mem_univ i)
  let f (i : Fin n) := ContinuousAddEquiv.mulLeft (Units.mk0 (w i) (hw i))
  let ν : Measure (Vec K n) := Measure.pi fun _ => μ
  have hν : ν.IsAddHaarMeasure := by unfold ν; infer_instance
  let S : Set (Vec K n) := Set.univ.pi fun _ => U
  have h1 : IsOpen S := isOpen_set_pi Set.finite_univ (fun _ _ => hu)
  have h2 : IsCompact S := isCompact_univ_pi (fun _ => hc)
  have h3 : S.Nonempty := ⟨fun _ => hn.choose, Set.mem_univ_pi.mpr fun _ => hn.choose_spec⟩
  have hp : e ⁻¹' S = Set.univ.pi (fun i => f i ⁻¹' U) := by
    ext x
    simp only [S, Set.mem_preimage, Set.mem_univ_pi, he, mulVec_diagonal]
    rfl
  apply ENNReal.coe_injective
  have hne : 0 < ν (e ⁻¹' S) := (h1.preimage e.continuous).measure_pos ν (h3.preimage e.surjective)
  have hlt : ν (e ⁻¹' S) < ⊤ := (e.toHomeomorph.isCompact_preimage.mpr h2).measure_lt_top
  apply (ENNReal.mul_left_inj hne.ne' hlt.ne).mp
  have hreg : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
  have hνe := addEquivAddHaarChar_smul_preimage ν (X := S) e
  rw [Measure.nnreal_smul_coe_apply] at hνe
  rw [hνe, hp]
  unfold ν S
  rw [Measure.pi_pi, Measure.pi_pi, prod_scale w hw, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Osc61.nScale_eq (hw i)]
  exact (addEquivAddHaarChar_smul_preimage μ (X := U) (f i)).symm

def opEquiv (d : Mat K n) (hd : d.det ≠ 0) : Vec K n ≃ₜ+ Vec K n where
  toFun := d.mulVec
  invFun := d⁻¹.mulVec
  left_inv x := by
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), one_mulVec]
  right_inv x := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), one_mulVec]
  map_add' := d.mulVec_add
  continuous_toFun := continuous_const.matrix_mulVec continuous_id
  continuous_invFun := continuous_const.matrix_mulVec continuous_id

theorem matrix_abs (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K)
    (hu : IsOpen U) (hc : IsCompact U) (hn : U.Nonempty)
    (d : Mat K n) (hd : d.det ≠ 0) (e : Vec K n ≃ₜ+ Vec K n) (he : ∀ x, e x = d.mulVec x) :
    (addEquivAddHaarChar e : ℝ) = absK μ U d.det := by
  change _ = Osc61.absK μ U d.det
  rw [Osc61.absK_eq μ U hu hc hn hd]
  congr 1
  revert e
  apply diagonal_transvection_induction_of_det_ne_zero
    (fun m : Mat K n => ∀ e : Vec K n ≃ₜ+ Vec K n, (∀ x, e x = m.mulVec x) →
      addEquivAddHaarChar e = Osc61.nScale m.det) d hd
  · exact diagonal_char μ U hu hc hn
  · intro t e he
    rw [t.det, Osc61.nScale_one]
    exact shear_char t.i t.j t.hij t.c e he
  · intro a b ha hb ha' hb' e he
    have eq : e = (opEquiv b hb).trans (opEquiv a ha) := by
      apply ContinuousAddEquiv.ext
      intro x
      change e x = a.mulVec (b.mulVec x)
      rw [he, mulVec_mulVec]
    rw [eq, addEquivAddHaarChar_trans, hb' _ (fun _ => rfl), ha' _ (fun _ => rfl),
      det_mul, Osc61.nScale_mul ha hb, mul_comm]

end Jac65
end
end


section
namespace Jac65
open MeasureTheory

theorem int_general {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K) (hu : IsOpen U) (hc : IsCompact U)
    (hn : U.Nonempty) (m : ℕ) (E : Type) [AddCommGroup E] [Module ℂ E] :
    ∃ T : (Vec K m → E) →ₗ[ℂ] E,
      (∀ v, ∃ f, (IsLocallyConstant f ∧ HasCompactSupport f) ∧ T f = v) ∧
      (∀ f, (IsLocallyConstant f ∧ HasCompactSupport f) → (T f = 0 ↔
        f ∈ Submodule.span ℂ {h : Vec K m → E | ∃ g, (IsLocallyConstant g ∧ HasCompactSupport g) ∧
          ∃ a, h = fun x => g (x+a) - g x})) ∧
      ∀ (d : Mat K m) (u : E ≃ₗ[ℂ] E) (f : Vec K m → E), d.det ≠ 0 →
        (IsLocallyConstant f ∧ HasCompactSupport f) →
        T (fun x => u (f (d.mulVec x))) = (absK μ U d.det : ℂ)⁻¹ • u (T f) := by
  obtain ⟨L,hL,-⟩ := box (K := K) (n := m) (T := Set.univ) Filter.univ_mem
  obtain ⟨T,hT,hker,he⟩ := Osc64.int_build E L hL
  simp only [mem_boxes] at hT hker he
  refine ⟨T,hT,hker,?_⟩
  intro d u f hd hf
  let e := opEquiv d hd
  have h := he e.symm u f hf
  rw [addEquivAddHaarChar_symm, NNReal.coe_inv, Complex.ofReal_inv,
    matrix_abs μ U hu hc hn d hd e (fun _ => rfl)] at h
  exact h

end Jac65
end


section
namespace Jac65
open scoped Classical
open Function

private theorem cutCompact {X : Type} [TopologicalSpace X] (S : Subring (X → ℂ))
    (hl : ∀ φ ∈ S, IsLocallyConstant φ) (U T : Set X) (ht : IsCompact T)
    (h : ∀ x ∈ T, ∃ φ ∈ S, (∀ y ∈ U, φ y = 1) ∧ φ x = 0) :
    ∃ φ ∈ S, (∀ y ∈ U, φ y = 1) ∧ ∀ x ∈ T, φ x = 0 := by
  choose! φ hφ hu hz using h
  let C (x : X) := {y | φ x y = 0}
  obtain ⟨s,hs,hcov⟩ := ht.elim_nhds_subcover C
    (fun x hx => ((hl _ (hφ x hx)).isOpen_fiber 0).mem_nhds (hz x hx))
  refine ⟨∏ x ∈ s, φ x, S.prod_mem (fun x hx => hφ x (hs x hx)), ?_, ?_⟩
  · intro y hy
    rw [Finset.prod_apply]
    exact Finset.prod_eq_one (fun x hx => hu x (hs x hx) y hy)
  intro x hx
  obtain ⟨z,hz,hzx⟩ : ∃ z ∈ s, x ∈ C z := by
    simpa only [Set.mem_iUnion, exists_prop] using hcov hx
  rw [Finset.prod_apply]
  exact Finset.prod_eq_zero hz hzx

private theorem separateCompact {X : Type} [TopologicalSpace X] (S : Subring (X → ℂ))
    (hl : ∀ φ ∈ S, IsLocallyConstant φ) (U T : Set X) (hu : IsCompact U) (ht : IsCompact T)
    (h : ∀ x ∈ U, ∀ y ∈ T, ∃ φ ∈ S, φ x = 1 ∧ φ y = 0) :
    ∃ φ ∈ S, (∀ x ∈ U, φ x = 1) ∧ ∀ y ∈ T, φ y = 0 := by
  have hh : ∀ x ∈ U, ∃ φ ∈ S, (∀ y ∈ T, φ y = 1) ∧ φ x = 0 := by
    intro x hx
    have h' : ∀ y ∈ T, ∃ φ ∈ S, (∀ z ∈ ({x} : Set X), φ z = 1) ∧ φ y = 0 := by
      intro y hy
      simpa only [Set.mem_singleton_iff, forall_eq] using h x hx y hy
    obtain ⟨φ,hφ,hx',hy⟩ := cutCompact S hl {x} T ht h'
    refine ⟨1-φ,S.sub_mem S.one_mem hφ,?_,?_⟩
    · intro y hyt
      simp [hy y hyt]
    simp [hx' x rfl]
  obtain ⟨φ,hφ,h1,h0⟩ := cutCompact S hl T U hu hh
  refine ⟨1-φ,S.sub_mem S.one_mem hφ,?_,?_⟩
  · intro x hx
    simp [h0 x hx]
  intro y hy
  simp [h1 y hy]

set_option maxHeartbeats 700000 in
theorem dense {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    {m : ℕ} {ψ : K → ℂ} {E : Type} [AddCommGroup E] [Module ℂ E]
    (h : Char ψ) (R : Submodule ℂ (Vec K m → E))
    (hR : ∀ f ∈ R, IsLocallyConstant f ∧ HasCompactSupport f)
    (he : ∀ x v, ∃ f ∈ R, f x = v)
    (hm : ∀ f ∈ R, ∀ t : Vec K m, (fun x => ψ (x ⬝ᵥ t) • f x) ∈ R) :
    ∀ f : Vec K m → E, (IsLocallyConstant f ∧ HasCompactSupport f) → f ∈ R := by
  let S : Subring (Vec K m → ℂ) := {
    carrier := {φ | IsLocallyConstant φ ∧ ∀ g ∈ R, (fun x => φ x • g x) ∈ R}
    zero_mem' := ⟨IsLocallyConstant.zero, fun _ _ => by simp only [Pi.zero_apply,zero_smul]; exact R.zero_mem⟩
    one_mem' := ⟨IsLocallyConstant.one, fun _ hg => by simpa using hg⟩, add_mem' := by
      intro φ θ hφ hθ
      refine ⟨hφ.1.add hθ.1, fun g hg => ?_⟩
      simp only [Pi.add_apply,add_smul]
      exact R.add_mem (hφ.2 g hg) (hθ.2 g hg)
    neg_mem' := by
      intro φ hφ
      refine ⟨hφ.1.neg, fun g hg => ?_⟩
      simp only [Pi.neg_apply,neg_smul]
      exact R.neg_mem (hφ.2 g hg)
    mul_mem' := by
      intro φ θ hφ hθ
      refine ⟨hφ.1.mul hθ.1, fun g hg => ?_⟩
      simp only [Pi.mul_apply,mul_smul]
      exact hφ.2 _ (hθ.2 g hg)
  }
  have hc (z : ℂ) : (fun _ => z) ∈ S :=
    ⟨IsLocallyConstant.const z,fun g hg => R.smul_mem z hg⟩
  have hs (x y : Vec K m) (hxy : x ≠ y) : ∃ φ ∈ S, φ x = 1 ∧ φ y = 0 := by
    obtain ⟨t,ht⟩ := h.sep hxy
    let φ (z : Vec K m) := ψ (z ⬝ᵥ t)
    have hm' : φ ∈ S := ⟨h.lc.comp_continuous (continuous_id.dotProduct continuous_const),
      fun g hg => hm g hg t⟩
    refine ⟨(φ - fun _ => φ y) * (fun _ => (φ x - φ y)⁻¹),
      S.mul_mem (S.sub_mem hm' (hc _)) (hc _),?_,?_⟩
    · simp only [Pi.mul_apply,Pi.sub_apply]
      apply mul_inv_cancel₀
      exact sub_ne_zero.mpr ht
    simp
  intro f hf
  choose g hg heq using fun x => he x (f x)
  have ha := atoms f hf (fun x => {y | g x y = g x x})
    (fun x => (hR _ (hg x)).1.eventually_eq x)
  refine Submodule.span_le.mpr ?_ ha
  rintro _ ⟨x,_,L,hL,hgL,rfl⟩
  let U := {y | y-x ∈ L}
  have hu : IsCompact U := by
    have he' : U = (fun z => z+x) '' (L : Set (Vec K m)) := by
      ext z
      exact ⟨fun hz => ⟨z-x,hz,sub_add_cancel z x⟩,by
        rintro ⟨a,ha,rfl⟩
        simpa [U] using ha⟩
    rw [he']
    exact hL.1.image (continuous_id.add continuous_const)
  have ho : IsOpen U := hL.2.preimage (continuous_id.sub continuous_const)
  have ht := (hR _ (hg x)).2.isCompact.inter_right ho.isClosed_compl
  obtain ⟨φ,hφ,h1,h0⟩ := separateCompact S (fun _ hθ => hθ.1) U _ hu ht
    (fun a ha b hb => hs a b (fun e => hb.2 (e ▸ ha)))
  have hmem := hφ.2 _ (hg x)
  change (fun y => if y - x ∈ L then f x else 0) ∈ R
  convert hmem using 1
  funext y
  by_cases hy : y-x ∈ L
  · have hgy : g x y = g x x := (hgL y hy).1
    rw [ite_eq_left hy, h1 y hy,one_smul,hgy,heq x]
  rw [ite_eq_right hy]
  by_cases hy' : g x y = 0
  · rw [hy', smul_zero]
  rw [h0 y ⟨subset_tsupport _ hy',hy⟩,zero_smul]

end Jac65
end


section
noncomputable section
namespace Jac65
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module ℂ V]
  {m N : ℕ}

def StepStrong (ψ : K → ℂ) (m N : ℕ) (c : ℕ → K)
    (ρ : Mat K (m+N) → Module.End ℂ V) (l : ℕ)
    [TopologicalSpace K] :=
  ∃ (P : Submodule ℂ V) (a b : Vec K m → Module.End ℂ V),
    Action P a ∧ Action P b ∧
    jac ψ m c ρ l = suppRel P a ∧ jac ψ m c ρ (l+1) = suppRel P b ∧
    (∀ y x v, P.mkQ (b y (a x v)) =
      ψ (c l * (y ⬝ᵥ x)) • P.mkQ (a x (b y v))) ∧
    ∀ g : Mat K m, g.det ≠ 0 →
      (∃ F : (V ⧸ jac ψ m c ρ l) ≃ₗ[ℂ] (V ⧸ jac ψ m c ρ l),
        ∀ v, F ((jac ψ m c ρ l).mkQ v) = (jac ψ m c ρ l).mkQ (ρ (lift N g) v)) ∧
      (∀ y v, b y (ρ (lift N g) v) = ρ (lift N g) (b (g.transpose.mulVec y) v))

end Jac65
end
end


section
noncomputable section
namespace Jac65
open MeasureTheory Filter Topology

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [SecondCountableTopology K] [MeasurableSpace K]
  [BorelSpace K] {m : ℕ} {ψ : K → ℂ}
  {V : Type} [AddCommGroup V] [Module ℂ V]
  {P J : Submodule ℂ V} {a b : Vec K m → Module.End ℂ V}

def orbit (J : Submodule ℂ V) (b : Vec K m → Module.End ℂ V) :
    V →ₗ[ℂ] Vec K m → (V ⧸ J) :=
  LinearMap.pi (fun y => J.mkQ.comp (b y))

theorem orbit_app (y : Vec K m) (v : V) : orbit J b v y = J.mkQ (b y v) := rfl

theorem orbit_shift (hb : Action P b) (x : Vec K m) (v : V) :
    orbit J b (b x v) = fun y => orbit J b v (y+x) := by
  funext y
  rw [orbit_app,orbit_app,hb.add,mul_apply_eq_comp]

theorem map_rel (v : V) (x : Vec K m) (hJ : J = suppRel P a) :
    J.mkQ (a x v) = J.mkQ v := by
  rw [← sub_eq_zero,←map_sub]
  apply (Submodule.Quotient.mk_eq_zero J).mpr
  rw [hJ]
  exact le_sup_right (a := P) (b := dif a (fun _ => 1))
    (Submodule.subset_span ⟨x,v,by simp⟩)

structure Weyl (ψ : K → ℂ) (P J : Submodule ℂ V) (a b : Vec K m → Module.End ℂ V) : Prop where
  ch : Char ψ
  ha : Action P a
  hb : Action P b
  eq : J = suppRel P a
  comm : ∀ y x v, P.mkQ (b y (a x v)) = ψ (y ⬝ᵥ x) • P.mkQ (a x (b y v))

namespace Weyl
variable (hw : Weyl ψ P J a b)
include hw

theorem formula (x y : Vec K m) (v : V) :
    orbit J b (a x v) y = ψ (y ⬝ᵥ x) • orbit J b v y := by
  have h := hw.comm y x v
  rw [← map_smul, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply] at h
  have hp := (Submodule.Quotient.mk_eq_zero P).mp h
  have hj : P ≤ J := hw.eq.symm ▸ le_sup_left
  have he := (Submodule.Quotient.mk_eq_zero J).mpr (hj hp)
  change J.mkQ (b y (a x v) - ψ (y ⬝ᵥ x) • a x (b y v)) = 0 at he
  rw [map_sub,map_smul,map_rel _ _ hw.eq,sub_eq_zero] at he
  exact he

theorem ker : LinearMap.ker (orbit J b) = P := by
  apply le_antisymm
  · intro v hv
    apply spectrum hw.ch hw.ha
    intro t
    let X := P ⊔ dif a (fun x => ψ (t ⬝ᵥ x))
    have hle : P ≤ X := le_sup_left
    have hu (u : V) (hu : u ∈ J) : b (-t) u ∈ X := by
      rw [hw.eq] at hu
      obtain ⟨p,hp,w,hrel,rfl⟩ := Submodule.mem_sup.mp hu
      rw [map_add]
      apply X.add_mem (hle (hw.hb.stab _ p hp))
      clear hv hu
      induction hrel using Submodule.span_induction with
      | zero => rw [map_zero]; exact X.zero_mem
      | add x y _ _ hx hy => rw [map_add]; exact X.add_mem hx hy
      | smul c x _ hx => rw [map_smul]; exact X.smul_mem c hx
      | mem v hv =>
        obtain ⟨x,z,rfl⟩ := hv
        rw [one_smul,map_sub]
        have h := hw.comm (-t) x z
        rw [← map_smul,← sub_eq_zero,← map_sub,Submodule.mkQ_apply] at h
        have h1 := hle ((Submodule.Quotient.mk_eq_zero P).mp h)
        have h2 : a x (b (-t) z) - ψ (t ⬝ᵥ x) • b (-t) z ∈ X :=
          (show dif a (fun w => ψ (t ⬝ᵥ w)) ≤ X from le_sup_right)
            (Submodule.subset_span ⟨x, b (-t) z,rfl⟩)
        have h3 := X.add_mem h1 (X.smul_mem (ψ ((-t) ⬝ᵥ x)) h2)
        rwa [smul_sub,smul_smul,←hw.ch.add,neg_dotProduct,neg_add_cancel,hw.ch.zero,
          one_smul,sub_add_sub_cancel] at h3
    have he : b t v ∈ J := (Submodule.Quotient.mk_eq_zero J).mp
      (show J.mkQ (b t v) = 0 from congrFun (LinearMap.mem_ker.mp hv) t)
    have hh := hu _ he
    rwa [← mul_apply_eq_comp,← hw.hb.add,neg_add_cancel,hw.hb.zero,one_apply_eq_self] at hh
  intro v hv
  apply LinearMap.mem_ker.mpr
  funext y
  exact (Submodule.Quotient.mk_eq_zero J).mpr
    ((show P ≤ J by rw [hw.eq]; exact le_sup_left) (hw.hb.stab _ v hv))

theorem space (v : V) : IsLocallyConstant (orbit J b v) ∧ HasCompactSupport (orbit J b v) := by
  refine ⟨(hw.hb.lc v).comp J.mkQ,?_⟩
  obtain ⟨D,hD,-,hs⟩ := large hw.ch (0 : Vec K m) (S := {x | a x v = v}) (hw.ha.fix v)
  apply HasCompactSupport.intro hD.1
  intro y hy
  obtain ⟨x,hx,hxy⟩ := hs y hy
  have h := hw.formula x y v
  rw [show a x v = v from hx] at h
  exact (smul_eq_zero.mp (show (ψ (y ⬝ᵥ x) - 1) • orbit J b v y = 0 by
    rw [sub_smul,one_smul,←h,sub_self])).resolve_left (sub_ne_zero.mpr hxy)

theorem onto (f : Vec K m → (V ⧸ J)) (hf : IsLocallyConstant f ∧ HasCompactSupport f) :
    ∃ v, orbit J b v = f := by
  apply dense hw.ch (LinearMap.range (orbit J b)) _ _ _ f hf
  · rintro _ ⟨v,rfl⟩
    exact hw.space v
  · intro x y
    obtain ⟨v,rfl⟩ := J.mkQ_surjective y
    refine ⟨orbit J b (b (-x) v), ⟨_,rfl⟩,?_⟩
    rw [orbit_shift hw.hb]
    dsimp only
    rw [add_neg_cancel,orbit_app,hw.hb.zero, one_apply_eq_self]
  · rintro _ ⟨v,rfl⟩ x
    exact ⟨a x v,funext (fun y => hw.formula x y v)⟩

end Weyl
end Jac65
end
end


section
noncomputable section
namespace Jac65
open MeasureTheory Filter Topology
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [SecondCountableTopology K] [MeasurableSpace K]
  [BorelSpace K] {m N : ℕ} {ψ : K → ℂ}
  {V : Type} [AddCommGroup V] [Module ℂ V]
  {P J : Submodule ℂ V} {a b : Vec K m → Module.End ℂ V}

def shifts (X E : Type) [AddCommGroup X] [TopologicalSpace X] [AddCommGroup E] [Module ℂ E] :=
  Submodule.span ℂ {h : X → E | ∃ g, (IsLocallyConstant g ∧ HasCompactSupport g) ∧
    ∃ a, h = fun x => g (x+a) - g x}

theorem Weyl.int_ker (hw : Weyl ψ P J a b)
    (T : (Vec K m → (V ⧸ J)) →ₗ[ℂ] (V ⧸ J))
    (ht : ∀ f, (IsLocallyConstant f ∧ HasCompactSupport f) →
      (T f = 0 ↔ f ∈ shifts (Vec K m) (V ⧸ J))) :
    LinearMap.ker (T.comp (orbit J b)) = suppRel P b := by
  have hpre : shifts (Vec K m) (V ⧸ J) ≤ (suppRel P b).map (orbit J b) := by
    apply Submodule.span_le.mpr
    rintro f ⟨g,hg,x,rfl⟩
    obtain ⟨v,rfl⟩ := hw.onto g hg
    refine ⟨b x v - v,?_,?_⟩
    · apply (show dif b (fun _ => 1) ≤ suppRel P b from le_sup_right)
      exact Submodule.subset_span ⟨x,v,by simp⟩
    rw [map_sub,orbit_shift hw.hb]
    rfl
  apply le_antisymm
  · intro v hv
    obtain ⟨w,hw',he⟩ := hpre ((ht _ (hw.space v)).mp (LinearMap.mem_ker.mp hv))
    have hsub : v-w ∈ P := by
      rw [← hw.ker,LinearMap.mem_ker,map_sub,he,sub_self]
    exact (sub_add_cancel v w) ▸
      (suppRel P b).add_mem ((show P ≤ suppRel P b from le_sup_left) hsub) hw'
  refine sup_le ?_ ?_
  · rw [← hw.ker]
    intro v hv
    rw [LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.mem_ker.mp hv,map_zero]
  apply Submodule.span_le.mpr
  rintro v ⟨x,w,rfl⟩
  change T (orbit J b (b x w - (1:ℂ) • w)) = 0
  apply (ht _ (hw.space _)).mpr
  rw [one_smul,map_sub,orbit_shift hw.hb]
  exact Submodule.subset_span ⟨_,hw.space w,x,rfl⟩

theorem exchange (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K)
    (hu : IsOpen U) (hc : IsCompact U) (hn : U.Nonempty)
    (hψ : Char ψ) (c : ℕ → K) (ρ : Mat K (m+N) → Module.End ℂ V) (l : ℕ)
    (hl : c l ≠ 0) (hstep : StepStrong ψ m N c ρ l) :
    ∃ e : (V ⧸ jac ψ m c ρ (l+1)) ≃ₗ[ℂ] (V ⧸ jac ψ m c ρ l),
      ∀ g : Mat K m, ∀ v w : V, g.det ≠ 0 →
        e ((jac ψ m c ρ (l+1)).mkQ v) = (jac ψ m c ρ l).mkQ w →
        e ((jac ψ m c ρ (l+1)).mkQ (ρ (lift N g) v)) =
          (absK μ U g.det : ℂ)⁻¹ • (jac ψ m c ρ l).mkQ (ρ (lift N g) w) := by
  obtain ⟨P,a,b,ha,hb,hJ,hR,hcomm,hg⟩ := hstep
  let J := jac ψ m c ρ l
  let R := jac ψ m c ρ (l+1)
  have hw : Weyl (fun x => ψ (c l * x)) P J a b := ⟨hψ.times hl,ha,hb,hJ,hcomm⟩
  obtain ⟨T,hs,ht,he⟩ := int_general μ U hu hc hn m (V ⧸ J)
  let S := T.comp (orbit J b)
  have hk : R = LinearMap.ker S := hR.trans (hw.int_ker T ht).symm
  have sur : Function.Surjective S := by
    intro z
    obtain ⟨f,hf,rfl⟩ := hs z
    obtain ⟨v,rfl⟩ := hw.onto f hf
    exact ⟨v,rfl⟩
  let e := (Submodule.quotEquivOfEq R _ hk).trans (S.quotKerEquivOfSurjective sur)
  have hq (v) : e (R.mkQ v) = T (orbit J b v) := by
    unfold e
    rw [LinearEquiv.trans_apply, Submodule.mkQ_apply, Submodule.quotEquivOfEq_mk,
      LinearMap.quotKerEquivOfSurjective_apply_mk]
    rfl
  refine ⟨e,?_⟩
  intro g v w hdet heq
  obtain ⟨⟨F,hF⟩,hcov⟩ := hg g hdet
  have hfun : orbit J b (ρ (lift N g) v) =
      fun y => F (orbit J b v (g.transpose.mulVec y)) := by
    funext y
    rw [orbit_app,hcov,orbit_app,hF]
  change e (R.mkQ v) = J.mkQ w at heq
  rw [hq] at heq
  change e (R.mkQ _) = _
  rw [hq,hfun,he g.transpose F _ (by rwa [Matrix.det_transpose]) (hw.space v),
    Matrix.det_transpose,heq,hF]

end Jac65
end
end


section
noncomputable section
namespace Jac65
variable {K : Type} [Field K] {m N : ℕ}

theorem vec_ind (P : Vec K m → Prop) (hz : P 0) (hs : ∀ (u:Fin m) (t:K), P (Pi.single u t))
    (ha : ∀ x y, P x → P y → P (x+y)) (x : Vec K m) : P x := by
  simpa only [Finset.univ_sum_single] using
    (Finset.sum_induction (s := Finset.univ) (fun i => Pi.single i (x i)) P ha hz (fun i _ => hs i _))

theorem row_zero (i : Fin (m+N)) : row i (0 : Vec K m) = 1 := by
  ext
  simp [row]

theorem col_zero (i : Fin (m+N)) : col i (0 : Vec K m) = 1 := by
  rw [col,row_zero,Matrix.transpose_one]

theorem row_single (i : Fin (m+N)) (u:Fin m) (t:K) :
    row i (Pi.single u t) = shear i (Fin.castAdd N u) t := by
  ext a b
  simp only [row,shear,Matrix.add_apply,Matrix.of_apply,Pi.single_apply]
  split_ifs <;> simp_all [Fin.ext_iff]

theorem col_single (i : Fin (m+N)) (u:Fin m) (t:K) :
    col i (Pi.single u t) = shear (Fin.castAdd N u) i t := by
  rw [col,row_single]
  ext a b
  simp [shear,and_comm,Matrix.one_apply,eq_comm]

namespace StepAux
def Nrow (i : Fin (m+N)) (x : Vec K m) : Mat K (m+N) :=
  Matrix.of (fun u v => if u = i then (if h : v.val < m then x ⟨v.val,h⟩ else 0) else 0)

theorem Nrow_mul (i : Fin (m+N)) (hi : m ≤ i.val) (x y : Vec K m) :
    Nrow i x * Nrow i y = 0 := by
  ext a b
  rw [Matrix.mul_apply,Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : k = i
  · subst k
    simp [Nrow, not_lt.mpr hi]
  simp [Nrow,h]
end StepAux
open StepAux

theorem row_add (i : Fin (m+N)) (hi : m ≤ i.val) (x y : Vec K m) :
    row i (x+y) = row i x * row i y := by
  have h : Nrow i (x+y) = Nrow i x + Nrow i y := by
    ext a b
    simp only [Nrow,Matrix.of_apply,Matrix.add_apply,Pi.add_apply]
    split_ifs <;> simp
  change 1 + Nrow i (x+y) = (1 + Nrow i x) * (1 + Nrow i y)
  rw [h,add_mul,mul_add,mul_add,Nrow_mul i hi,one_mul,mul_one,one_mul,add_zero]
  ac_rfl

theorem col_add (i : Fin (m+N)) (hi : m ≤ i.val) (x y : Vec K m) :
    col i (x+y) = col i x * col i y := by
  rw [add_comm x y, col, row_add i hi, Matrix.transpose_mul]
  rfl

theorem row_det (i : Fin (m+N)) (hi : m ≤ i.val) (x : Vec K m) :
    (row i x).det ≠ 0 := by
  have h := congrArg Matrix.det (row_add i hi x (-x))
  rw [add_neg_cancel,row_zero,Matrix.det_one,Matrix.det_mul] at h
  intro he
  rw [he,zero_mul] at h
  exact one_ne_zero h

theorem col_det (i : Fin (m+N)) (hi : m ≤ i.val) (x : Vec K m) :
    (col i x).det ≠ 0 := by
  rw [col, Matrix.det_transpose]
  exact row_det i hi x

variable [TopologicalSpace K] [IsTopologicalRing K]

theorem row_cont (i : Fin (m+N)) : Continuous (fun x : Vec K m => row i x) := by
  apply continuous_matrix
  intro a b
  simp only [row,Matrix.of_apply,Matrix.add_apply]
  split_ifs <;> first | exact continuous_const | exact continuous_const.add (continuous_apply _)

theorem col_cont (i : Fin (m+N)) : Continuous (fun x : Vec K m => col i x) :=
  (row_cont i).matrix_transpose

end Jac65
end
end


section
noncomputable section
namespace Jac65.StepAux
variable {K : Type} [Field K] {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem sh (i j : Fin n) (a : K) : shear i j a = 1 + Matrix.single i j a := by
  ext x y
  simp only [shear,Matrix.add_apply,Matrix.of_apply,Matrix.single_apply]
  exact congrArg (_ + ·) (if_congr ⟨fun h => ⟨h.1.symm,h.2.symm⟩, fun h => ⟨h.1.symm,h.2.symm⟩⟩ rfl rfl)

theorem shdet (i j : Fin n) (h : i ≠ j) (a : K) : (shear i j a).det ≠ 0 := by
  rw [sh]
  exact (Matrix.det_transvection_of_ne i j h a).trans_ne one_ne_zero

theorem comm (i j u v : Fin n) (h : j ≠ u) (h' : v ≠ i) (a b : K) :
    shear i j a * shear u v b = shear u v b * shear i j a := by
  simp only [sh, add_mul, mul_add, one_mul, mul_one, Matrix.single_mul_single_of_ne _ _ _ _ h,
    Matrix.single_mul_single_of_ne _ _ _ _ h', add_zero]
  ac_rfl

theorem chain (i j k : Fin n) (_h : i ≠ j) (h' : j ≠ k) (hk : i ≠ k) (a b : K) :
    shear i j a * shear j k b = shear i k (a*b) * (shear j k b * shear i j a) := by
  simp only [sh, add_mul, mul_add, one_mul, mul_one, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne _ _ _ _ h'.symm, Matrix.single_mul_single_of_ne _ _ _ _ hk.symm, add_zero]
  simp only [add_assoc,add_comm,add_left_comm]

variable [TopologicalSpace K]

theorem rho2 (ρ : Mat K n → Module.End ℂ V) (hρ : Smooth ρ)
    (X Y : Mat K n) (hx : X.det ≠ 0) (hy : Y.det ≠ 0) (z : V) :
    ρ X (ρ Y z) = ρ (X*Y) z := by rw [hρ.mul X Y hx hy, mul_apply_eq_comp]

theorem chain_rho (ρ : Mat K n → Module.End ℂ V) (hρ : Smooth ρ)
    (i j k : Fin n) (h : i ≠ j) (h' : j ≠ k) (hk : i ≠ k) (a b : K) (z : V) :
    ρ (shear i j a) (ρ (shear j k b) z) =
      ρ (shear i k (a*b)) (ρ (shear j k b) (ρ (shear i j a) z)) := by
  have hA := shdet i j h a
  have hB := shdet j k h' b
  rw [rho2 ρ hρ _ _ hA hB, chain i j k h h' hk, rho2 ρ hρ _ _ hB hA,
      rho2 ρ hρ _ _ (shdet i k hk _) (by rw [Matrix.det_mul]; exact mul_ne_zero hB hA)]

theorem shear_stab (ψ : K → ℂ) (hψ : Char ψ) (ρ : Mat K n → Module.End ℂ V)
    (hρ : Smooth ρ) (P : ℕ → ℕ → Prop) (w : ℕ → ℕ → K)
    (i j : Fin n) (hij : i ≠ j) (a : K) (hord : ∀ u v : Fin n, P u.val v.val → u ≠ v)
    (h₁ : ∀ v : Fin n, P j.val v.val → i ≠ v ∧ P i.val v.val ∧ w i.val v.val = 0)
    (h₂ : ∀ u : Fin n, P u.val i.val → u ≠ j ∧ P u.val j.val ∧ w u.val j.val = 0)
    (z : V) (hz : z ∈ rel ψ ρ P w) : ρ (shear i j a) z ∈ rel ψ ρ P w := by
  let T := rel ψ ρ P w
  have clean (u v : Fin n) (h : P u.val v.val) (hw : w u.val v.val = 0) (t : K) (z : V) :
      T.mkQ (ρ (shear u v t) z) = T.mkQ z := by
    apply (Submodule.Quotient.eq T).mpr
    apply Submodule.subset_span
    exact ⟨u,v,t,z,h, by rw [hw,zero_mul,hψ.zero,one_smul]⟩
  induction hz using Submodule.span_induction with
  | zero => rw [map_zero]; exact T.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact T.add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact T.smul_mem r hx
  | mem z hz =>
    obtain ⟨u,v,b,x,huv,rfl⟩ := hz
    have hn := hord u v huv
    rw [map_sub,map_smul]
    apply (Submodule.Quotient.eq T).mp
    have he : T.mkQ (ρ (shear i j a) (ρ (shear u v b) x)) =
        T.mkQ (ρ (shear u v b) (ρ (shear i j a) x)) := by
      by_cases hj : j = u
      · subst u
        obtain ⟨hiv,hp,hw⟩ := h₁ v huv
        rw [chain_rho ρ hρ i j v hij hn hiv, clean i v hp hw]
      by_cases hi : i = v
      · subst v
        obtain ⟨huj,hp,hw⟩ := h₂ u huv
        rw [chain_rho ρ hρ u i j hn hij huj, clean u j hp hw]
      rw [rho2 ρ hρ _ _ (shdet i j hij _) (shdet u v hn _),
        rho2 ρ hρ _ _ (shdet u v hn _) (shdet i j hij _), comm i j u v hj (Ne.symm hi)]
    apply he.trans
    apply (Submodule.Quotient.eq T).mpr
    exact Submodule.subset_span ⟨u,v,b,ρ (shear i j a) x,huv,rfl⟩


variable {m N : ℕ}

omit [TopologicalSpace K] in
theorem weyl (i j : Fin (m+N)) (hj : m ≤ j.val) (hne : i ≠ j) (y x : Vec K m) :
    row i y * col j x = shear i j (y ⬝ᵥ x) * (col j x * row i y) := by
  let R := Nrow i y
  let C := (Nrow j x).transpose
  have hRC : R * C = Matrix.single i j (y ⬝ᵥ x) := by
    ext a b
    rw [Matrix.mul_apply,Matrix.single_apply]
    by_cases ha : a = i
    · subst a
      by_cases hb : b = j
      · subst b
        rw [Fin.sum_univ_add]
        simp [R,C,Nrow,dotProduct,show ∀ t : Fin N, ¬ m + t.val < m by intro t; omega]
      simp [R,C,Nrow,hb,Ne.symm hb]
    simp [R,C,Nrow,ha,Ne.symm ha]
  have hCR : C * R = 0 := by
    ext a b
    rw [Matrix.mul_apply,Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases h : k = i
    · subst k
      simp [C,Nrow,hne]
    simp [R,Nrow,h]
  have hCC : C * C = 0 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_zero] using
      congrArg Matrix.transpose (Nrow_mul j hj x x)
  have h1 : col j x = 1+C := by
    change (1 + Nrow j x).transpose = _
    rw [Matrix.transpose_add,Matrix.transpose_one]
  rw [h1, sh, ← hRC]
  change (1 + R) * (1 + C) = (1 + R*C) * ((1+C) * (1+R))
  have hRC' : (R*C) * C = 0 := by rw [mul_assoc,hCC,mul_zero]
  have hRC'' : (R*C) * R = 0 := by rw [mul_assoc,hCR,mul_zero]
  simp only [add_mul,mul_add,mul_one,one_mul,hCR,hRC',hRC'',add_zero]
  simp only [add_assoc,add_comm,add_left_comm]

end Jac65.StepAux
end
end


section
noncomputable section
namespace Jac65.StepAux
variable {K : Type} [Field K] [TopologicalSpace K]
  {m n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem adjoin (ψ : K → ℂ) (hψ : Char ψ) (ρ : Mat K n → Module.End ℂ V)
    (hρ : Smooth ρ) (P Q : ℕ → ℕ → Prop) (w : ℕ → ℕ → K)
    (g : Vec K m → Mat K n) (i j : Fin m → Fin n)
    (hzero : g 0 = 1) (hdet : ∀ x, (g x).det ≠ 0) (hadd : ∀ x y, g (x+y) = g x * g y)
    (hcont : Continuous g) (hsg : ∀ u t, g (Pi.single u t) = shear (i u) (j u) t)
    (hord : ∀ u v : Fin n, P u.val v.val → u ≠ v)
    (hnew : ∀ u, i u ≠ j u ∧ Q (i u).val (j u).val ∧ w (i u).val (j u).val = 0)
    (hsub : ∀ u v, P u v → Q u v)
    (hrest : ∀ a b : Fin n, Q a.val b.val → P a.val b.val ∨ ∃ u, a = i u ∧ b = j u)
    (h₁ : ∀ t (v : Fin n), P (j t).val v.val →
      i t ≠ v ∧ P (i t).val v.val ∧ w (i t).val v.val = 0)
    (h₂ : ∀ t (u : Fin n), P u.val (i t).val →
      u ≠ j t ∧ P u.val (j t).val ∧ w u.val (j t).val = 0) :
    Action (rel ψ ρ P w) (fun x => ρ (g x)) ∧
    rel ψ ρ Q w = suppRel (rel ψ ρ P w) (fun x => ρ (g x)) := by
  have h0 : ρ (g 0) = 1 := by rw [hzero,hρ.one]
  have ha (x y : Vec K m) : ρ (g (x+y)) = ρ (g x) * ρ (g y) := by
    rw [hadd,hρ.mul _ _ (hdet x) (hdet y)]
  have hd (x : Vec K m) (z : V) : ρ (g x) z - z ∈ rel ψ ρ Q w := by
    induction x using vec_ind generalizing z with
    | hz => simp [h0]
    | hs u t =>
      rw [hsg]
      apply Submodule.subset_span
      exact ⟨_,_,t,z,(hnew u).2.1,by rw [(hnew u).2.2,zero_mul,hψ.zero,one_smul]⟩
    | ha x y hx hy =>
      rw [ha,mul_apply_eq_comp]
      simpa only [sub_add_sub_cancel] using (rel ψ ρ Q w).add_mem (hx (ρ (g y) z)) (hy z)
  constructor
  · refine ⟨h0,ha,?_,?_⟩
    · intro z
      have h : Filter.Tendsto g (nhds 0) (nhds 1) := hzero ▸ hcont.tendsto 0
      exact h.eventually (hρ.fix z)
    · intro x z hz
      induction x using vec_ind generalizing z with
      | hz => simpa [h0] using hz
      | hs u t =>
        rw [hsg]
        exact shear_stab ψ hψ ρ hρ P w _ _ (hnew u).1 t hord (h₁ u) (h₂ u) z hz
      | ha x y hx hy =>
        rw [ha,mul_apply_eq_comp]
        exact hx _ (hy _ hz)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,b,t,z,hq,rfl⟩
    rcases hrest a b hq with hp | ⟨u,rfl,rfl⟩
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨a,b,t,z,hp,rfl⟩)
    apply Submodule.mem_sup_right
    apply Submodule.subset_span
    exact ⟨Pi.single u t,z,by simp only [hsg,(hnew u).2.2,zero_mul,hψ.zero]⟩
  · refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨a,b,t,z,hp,rfl⟩
      exact Submodule.subset_span ⟨a,b,t,z,hsub _ _ hp,rfl⟩
    · rintro _ ⟨x,z,rfl⟩
      change ρ (g x) z - (1:ℂ) • z ∈ rel ψ ρ Q w
      rw [one_smul]
      exact hd x z

def common (m l i j : ℕ) :=
  (m ≤ i ∧ i < j) ∨ (m ≤ i ∧ i < m+l ∧ j < m) ∨ (i < m ∧ m+l+2 ≤ j)
def weight (m : ℕ) (c : ℕ → K) (i j : ℕ) := if m ≤ i ∧ i+1 = j then c (i-m) else 0
def side (m l i j : ℕ) :=
  (m ≤ i ∧ i < j) ∨ (m ≤ i ∧ i < m+l ∧ j < m) ∨ (i < m ∧ m+l+1 ≤ j)

end Jac65.StepAux
end
end


section
noncomputable section
namespace Jac65
variable {K : Type} [Field K] [TopologicalSpace K] {m N : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V]

namespace GLAux
omit [TopologicalSpace K] in
lemma det_ne (i j : Fin (m+N)) (h : i ≠ j) (t : K) : (shear i j t).det ≠ 0 := by
  have hs : shear i j t = Matrix.transvection i j t := by
    ext u v
    simp [shear,Matrix.transvection,Matrix.single_apply,eq_comm]
  rw [hs,Matrix.det_transvection_of_ne _ _ h]
  exact one_ne_zero

omit [TopologicalSpace K] in
lemma tail (g : Mat K m) (i j : Fin (m+N)) (hi : m ≤ i.val) (hj : m ≤ j.val) (t : K) :
    lift N g * shear i j t = shear i j t * lift N g := by
  unfold shear
  rw [mul_add,add_mul,one_mul,mul_one]
  congr 1
  ext u v
  simp only [Matrix.mul_apply,Matrix.of_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
      Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [lift_right _ _ hi,lift_low _ hj]
    by_cases hu : u = i <;> by_cases hv : v = j <;> simp [hu,hv,Ne.symm]
  · intro k _ hk; simp [hk]
  intro k _ hk; simp [hk]

lemma fixed_vec (ρ : Mat K (m+N) → Module.End ℂ V) (hρ : Smooth ρ)
    (J : Submodule ℂ V) (T : Vec K m → Mat K (m+N)) (h0 : T 0 = 1)
    (ha : ∀ x y, T (x+y) = T x * T y) (hd : ∀ x, (T x).det ≠ 0)
    (hs : ∀ i t v, ρ (T (Pi.single i t)) v - v ∈ J) (x : Vec K m) (v : V) :
    ρ (T x) v - v ∈ J := by
  revert v
  apply vec_ind (P := fun y => ∀ v, ρ (T y) v - v ∈ J)
  · intro v; simp [h0,hρ.one]
  · exact hs
  intro a b h₁ h₂ v
  rw [ha,hρ.mul _ _ (hd a) (hd b),mul_apply_eq_comp]
  simpa only [sub_add_sub_cancel] using J.add_mem (h₁ (ρ (T b) v)) (h₂ v)

omit [TopologicalSpace K] in
lemma gl_row' (g : Mat K m) (hg : g.det ≠ 0) (i : Fin (m+N)) (hi : m ≤ i.val)
    (x : Vec K m) :
    lift N g * row i x = row i ((g⁻¹).transpose.mulVec x) * lift N g := by
  rw [gl_row _ _ hi,Matrix.mulVec_mulVec,← Matrix.transpose_mul,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg),Matrix.transpose_one,Matrix.one_mulVec]
end GLAux

theorem stabilizes_jac (ψ : K → ℂ) (hψ : Char ψ) (c : ℕ → K)
    (ρ : Mat K (m+N) → Module.End ℂ V) (hρ : Smooth ρ) (l : ℕ)
    (g : Mat K m) (hg : g.det ≠ 0) :
    jac ψ m c ρ l ≤ (jac ψ m c ρ l).comap (ρ (lift N g)) := by
  let J := jac ψ m c ρ l
  have relmem (i j : Fin (m+N)) (t : K) (v : V)
      (h : (m ≤ i.val ∧ i.val < j.val) ∨
          (m ≤ i.val ∧ i.val < m+l ∧ j.val < m) ∨ (i.val < m ∧ m+l+1 ≤ j.val)) :
      ρ (shear i j t) v - ψ ((if m ≤ i.val ∧ i.val+1 = j.val then c (i.val-m) else 0) * t) • v ∈ J :=
    Submodule.subset_span ⟨i,j,t,v,h,rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,t,v,h,rfl⟩
  let z := ψ ((if m ≤ i.val ∧ i.val+1 = j.val then c (i.val-m) else 0) * t)
  change ρ (lift N g) (ρ (shear i j t) v - z • v) ∈ J
  have hs := GLAux.det_ne i j (by omega) t
  rw [map_sub,map_smul,← mul_apply_eq_comp,← hρ.mul _ _ (lift_det N hg) hs]
  rcases h with ⟨hi,hij⟩|⟨hi,hil,hj⟩|⟨hi,hj⟩
  · rw [GLAux.tail _ _ _ hi (by omega),hρ.mul _ _ hs (lift_det N hg),mul_apply_eq_comp]
    exact relmem i j t _ (.inl ⟨hi,hij⟩)
  · let u : Fin m := ⟨j.val,hj⟩
    have he : shear i j t = row i (Pi.single u t) := (row_single i u t).symm
    have hz : z = 1 := by simp [z,show i.val+1 ≠ j.val by omega,hψ.zero]
    rw [he,GLAux.gl_row' g hg _ hi,hρ.mul _ _ (row_det _ hi _) (lift_det N hg),
      mul_apply_eq_comp,hz,one_smul]
    refine GLAux.fixed_vec ρ hρ J (row i) (row_zero _) (row_add _ hi) (row_det _ hi) ?_ _ _
    intro b t w
    rw [row_single]
    have hh := relmem i (b.castAdd N) t w (.inr (.inl ⟨hi,hil,b.isLt⟩))
    simpa [show i.val+1 ≠ b.val by omega,hψ.zero] using hh
  · have hj' : m ≤ j.val := by omega
    let u : Fin m := ⟨i.val,hi⟩
    have he : shear i j t = col j (Pi.single u t) := (col_single j u t).symm
    have hz : z = 1 := by simp [z,hi.not_ge,hψ.zero]
    rw [he,gl_col _ _ hj',hρ.mul _ _ (col_det _ hj' _) (lift_det N hg),
      mul_apply_eq_comp,hz,one_smul]
    refine GLAux.fixed_vec ρ hρ J (col j) (col_zero _) (col_add _ hj') (col_det _ hj') ?_ _ _
    intro b t w
    rw [col_single]
    have hh := relmem (b.castAdd N) j t w (.inr (.inr ⟨b.isLt,hj⟩))
    simpa [b.isLt.not_ge,hψ.zero] using hh

theorem stabilizes_jac_zero (ψ : K → ℂ) (hψ : Char ψ)
    (ρ : Mat K (m+N) → Module.End ℂ V) (hρ : Smooth ρ) (g : Mat K m) (hg : g.det ≠ 0)
    (v : V) (hv : v ∈ jac ψ m (fun _ => 1) ρ 0) :
    ρ (lift N g) v ∈ jac ψ m (fun _ => 1) ρ 0 :=
  stabilizes_jac ψ hψ (fun _ => 1) ρ hρ 0 g hg hv


theorem gl_step (ψ : K → ℂ) (hψ : Char ψ) (m N : ℕ) (c : ℕ → K)
    (ρ : Mat K (m+N) → Module.End ℂ V) (hρ : Smooth ρ) (l : ℕ)
    (i : Fin (m+N)) (hi : m ≤ i.val) (g : Mat K m) (hg : g.det ≠ 0) :
    (∃ F : (V ⧸ jac ψ m c ρ l) ≃ₗ[ℂ] (V ⧸ jac ψ m c ρ l),
      ∀ v, F ((jac ψ m c ρ l).mkQ v) = (jac ψ m c ρ l).mkQ (ρ (lift N g) v)) ∧
    (∀ y v, ρ (row i y) (ρ (lift N g) v) =
      ρ (lift N g) (ρ (row i (g.transpose.mulVec y)) v)) := by
  constructor
  · let J := jac ψ m c ρ l
    let F (u : Mat K m) (hu : u.det ≠ 0) :=
      J.mapQ J (ρ (lift N u)) (stabilizes_jac ψ hψ c ρ hρ l u hu)
    have hF (u : Mat K m) (hu : u.det ≠ 0) (v : V) :
        F u hu (J.mkQ v) = J.mkQ (ρ (lift N u) v) := rfl
    have back (u t : Mat K m) (hu : u.det ≠ 0) (ht : t.det ≠ 0) (h : u*t = 1) :
        Function.LeftInverse (F u hu) (F t ht) := by
      intro w
      obtain ⟨v,rfl⟩ := J.mkQ_surjective w
      rw [hF t ht,hF u hu,← mul_apply_eq_comp,← hρ.mul _ _ (lift_det N hu) (lift_det N ht),
        ← lift_mul,h,lift_one,hρ.one]
      rfl
    have hinv : (g⁻¹).det ≠ 0 := by
      rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv]; exact inv_ne_zero hg
    let e : (V ⧸ J) ≃ₗ[ℂ] (V ⧸ J) :=
      { F g hg with
        invFun := F g⁻¹ hinv
        left_inv := back _ _ hinv hg (Matrix.nonsing_inv_mul g (isUnit_iff_ne_zero.mpr hg))
        right_inv := back _ _ hg hinv (Matrix.mul_nonsing_inv g (isUnit_iff_ne_zero.mpr hg)) }
    exact ⟨e,hF g hg⟩
  · intro y v
    rw [← mul_apply_eq_comp,← hρ.mul _ _ (row_det i hi y) (lift_det N hg),gl_row _ i hi,
      hρ.mul _ _ (lift_det N hg) (row_det _ hi _),mul_apply_eq_comp]

end Jac65
end
end


section
noncomputable section
namespace Jac65
open StepAux
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {V : Type} [AddCommGroup V] [Module ℂ V]

theorem matrix_step_strong (ψ : K → ℂ) (hψ : Char ψ) (m N : ℕ) (c : ℕ → K)
    (ρ : Mat K (m+N) → Module.End ℂ V) (hρ : Smooth ρ) (l : ℕ) (hl : l+1 < N) :
    StepStrong ψ m N c ρ l := by
  let i : Fin (m+N) := ⟨m+l,by omega⟩
  let j : Fin (m+N) := ⟨m+l+1,by omega⟩
  have hi : m ≤ i.val := by simp [i]
  have hj : m ≤ j.val := by simp only [j]; omega
  have hn : i ≠ j := by simp [i,j]
  let P := rel ψ ρ (common m l) (weight m c)
  let A := fun x : Vec K m => ρ (col j x)
  let B := fun y : Vec K m => ρ (row i y)
  have ho (u v : Fin (m+N)) (h : common m l u.val v.val) : u ≠ v := by
    unfold common at h
    omega
  have ha : Action P A ∧ jac ψ m c ρ l = suppRel P A := by
    refine adjoin ψ hψ ρ hρ (common m l) (side m l) (weight m c) (col j)
      (Fin.castAdd N) (fun _ => j) (col_zero j) (col_det j hj) (col_add j hj)
      (col_cont j) (col_single j) ho ?_ ?_ ?_ ?_ ?_
    · intro t
      simp only [ne_eq, Fin.ext_iff, side, weight, j, Fin.val_castAdd]
      rw [ite_eq_right (by omega)]
      exact ⟨by omega,by omega,rfl⟩
    · unfold common side; intros; omega
    · intro u v h
      by_cases h' : common m l u.val v.val
      · exact Or.inl h'
      unfold common at h'
      unfold side at h
      exact Or.inr ⟨⟨u.val, by omega⟩,rfl,Fin.ext (by simp only [j]; omega)⟩
    · intro t v h
      simp only [ne_eq,Fin.ext_iff,common,weight,j,Fin.val_castAdd] at h ⊢
      rw [ite_eq_right (by omega)]
      exact ⟨by omega,by omega,rfl⟩
    · intro t u h
      simp only [ne_eq,Fin.ext_iff,common,weight,j,Fin.val_castAdd] at h ⊢
      rw [ite_eq_right (by omega)]
      exact ⟨by omega,by omega,rfl⟩
  have hb : Action P B ∧ jac ψ m c ρ (l+1) = suppRel P B := by
    refine adjoin ψ hψ ρ hρ (common m l) (side m (l+1)) (weight m c) (row i)
      (fun _ => i) (Fin.castAdd N) (row_zero i) (row_det i hi) (row_add i hi)
      (row_cont i) (row_single i) ho ?_ ?_ ?_ ?_ ?_
    · intro t
      simp only [ne_eq, Fin.ext_iff, side, weight, i, Fin.val_castAdd]
      rw [ite_eq_right (by omega)]
      exact ⟨by omega,by omega,rfl⟩
    · unfold common side; intros; omega
    · intro u v h
      by_cases h' : common m l u.val v.val
      · exact Or.inl h'
      unfold common at h'
      unfold side at h
      exact Or.inr ⟨⟨v.val, by omega⟩,Fin.ext (by simp only [i]; omega),rfl⟩
    · intro t v h
      simp only [ne_eq,Fin.ext_iff,common,weight,i,Fin.val_castAdd] at h ⊢
      rw [ite_eq_right (by omega)]
      exact ⟨by omega,by omega,rfl⟩
    · intro t u h
      simp only [ne_eq,Fin.ext_iff,common,weight,i,Fin.val_castAdd] at h ⊢
      rw [ite_eq_right (by omega)]
      exact ⟨by omega,by omega,rfl⟩
  refine ⟨P,A,B,ha.1,hb.1,ha.2,hb.2,?_,gl_step ψ hψ m N c ρ hρ l i hi⟩
  intro y x v
  have hq (t : K) (z : V) : P.mkQ (ρ (shear i j t) z) = ψ (c l * t) • P.mkQ z := by
    rw [← map_smul]
    apply (Submodule.Quotient.eq P).mpr
    apply Submodule.subset_span
    refine ⟨i,j,t,z,Or.inl ⟨hi,by simp [i,j]⟩,?_⟩
    simp [weight,i,j]
  unfold A B
  rw [rho2 ρ hρ _ _ (row_det i hi y) (col_det j hj x), weyl i j hj hn,
    hρ.mul _ _ (shdet i j hn _) (by rw [Matrix.det_mul]; exact mul_ne_zero (col_det j hj x) (row_det i hi y)),
    mul_apply_eq_comp, hq, rho2 ρ hρ _ _ (col_det j hj x) (row_det i hi y)]

end Jac65
end
end


section
noncomputable section
namespace Jac65
open Matrix
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module ℂ V] {m N n : ℕ}

lemma high_basis (t : Vec K m) (ht : t ≠ 0) (i : Fin m) :
    ∃ g : Mat K m, g.det ≠ 0 ∧ ∀ x, t ⬝ᵥ g.mulVec x = x i := by
  let w : Vec K m := Pi.single i 1
  have hw : w ≠ 0 := by
    intro h
    have he := congrFun h i
    simp [w] at he
  let a := LinearEquiv.toSpanNonzeroSingleton K (Vec K m) t ht
  let b := LinearEquiv.toSpanNonzeroSingleton K (Vec K m) w hw
  obtain ⟨f,hf⟩ := Submodule.exists_linearEquiv_restrict_eq (a.symm.trans b)
  have he : f t = w := by
    have h := hf (a 1)
    rw [LinearEquiv.trans_apply, a.symm_apply_apply] at h
    simpa only [a,b,LinearEquiv.toSpanNonzeroSingleton_one] using h.symm
  let A : Mat K m := LinearMap.toMatrix' f.toLinearMap
  have ha (x) : A.mulVec x = f x := LinearMap.toMatrix'_mulVec f.toLinearMap x
  refine ⟨A.transpose, ?_, ?_⟩
  · rw [det_transpose]
    refine ((A.isUnit_iff_isUnit_det).mp (mulVec_surjective_iff_isUnit.mp ?_)).ne_zero
    exact fun x => ⟨f.symm x, (ha _).trans (f.apply_symm_apply _)⟩
  · intro x
    rw [dotProduct_mulVec, vecMul_transpose, ha, he]
    exact single_one_dotProduct i x

def highP (ψ : K → ℂ) (ρ : Mat K n → Module.End ℂ V) (k : ℕ) :=
  rel ψ ρ (fun i j => i < j ∧ k < j) (fun i j => if i+1 = j then 1 else 0)

variable (ψ : K → ℂ) (ρ : Mat K n → Module.End ℂ V)

lemma highP_jac (k : ℕ) : highP ψ ρ k = jac ψ k (fun _ => 1) ρ 0 := by
  unfold highP jac rel
  congr 1
  ext v
  constructor
  · rintro ⟨i,j,a,u,⟨hij,hk⟩,rfl⟩
    refine ⟨i,j,a,u,by omega,?_⟩
    simp only [show k ≤ i.val ∧ i.val + 1 = j.val ↔ i.val + 1 = j.val from by omega]
  · rintro ⟨i,j,a,u,h,rfl⟩
    refine ⟨i,j,a,u,by omega,?_⟩
    simp only [show k ≤ i.val ∧ i.val + 1 = j.val ↔ i.val + 1 = j.val from by omega]

lemma highP_der (k : ℕ) : highP ψ ρ (n-k) ≤ der ψ ρ k := by
  apply Submodule.span_le.mpr
  rintro v ⟨i,j,a,u,⟨hij,hk⟩,rfl⟩
  apply Submodule.subset_span
  exact ⟨i,j,a,u,⟨hij,hk.le⟩,by simp only [hk,true_and]⟩

lemma highP_top (hh : high ψ N ρ) (hn : N < n) : highP ψ ρ 0 = ⊤ := by
  apply top_unique
  rw [← hh n hn le_rfl]
  apply Submodule.span_le.mpr
  rintro v ⟨i,j,a,u,⟨hij,_⟩,rfl⟩
  have h0 : 0 < j.val := by omega
  apply Submodule.subset_span
  exact ⟨i,j,a,u,⟨hij,h0⟩,by simp only [Nat.sub_self,h0,true_and]⟩

lemma highP_shear {k : ℕ} (i j : Fin n) (a : K) (u : V) (hi : i.val < j.val)
    (hj : k < j.val) :
    ρ (shear i j a) u - ψ ((if i.val+1 = j.val then 1 else 0) * a) • u ∈ highP ψ ρ k :=
  Submodule.subset_span ⟨i,j,a,u,⟨hi,hj⟩,rfl⟩

end Jac65
end
end


section
noncomputable section
namespace Jac65
open Matrix
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module ℂ V] {m N n : ℕ}

lemma high_tr (i j : Fin n) (a : K) : shear i j a = Matrix.transvection i j a := by
  ext u v
  simp [shear, transvection, Matrix.single_apply, eq_comm]

lemma high_det (i j : Fin n) (hne : i ≠ j) (a : K) : (shear i j a).det ≠ 0 := by
  rw [high_tr, Matrix.det_transvection_of_ne i j hne]
  exact one_ne_zero

lemma high_exchange (i j k l : Fin n) (a t : K) (hne : l ≠ i) (h : j ≠ k) :
    shear i j a * shear k l t = shear k l t * shear i j a := by
  simp [high_tr, transvection, Matrix.mul_add, Matrix.add_mul, hne, h]
  ac_rfl

lemma high_cross (i j l : Fin n) (a t : K) (hne : l ≠ i) :
    shear i j a * shear j l t = shear j l t * (shear i l (a*t) * shear i j a) := by
  simp [high_tr, transvection, Matrix.mul_add, Matrix.add_mul, hne,add_comm,add_left_comm,add_assoc]

variable [TopologicalSpace K] (ψ : K → ℂ) (hψ : Char ψ)
  {ρ : Mat K n → Module.End ℂ V} (hρ : Smooth ρ)

include hψ hρ in
lemma high_stab (i j : Fin n) (a : K) (hij : i.val < j.val)
    (v : V) (hv : v ∈ highP ψ ρ j.val) :
    ρ (shear i j a) v ∈ highP ψ ρ j.val := by
  have hA := high_det i j (Fin.ne_of_lt hij) a
  induction hv using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add v w _ _ ih ik => rw [map_add]; exact Submodule.add_mem _ ih ik
  | smul c v _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih
  | mem v h =>
    obtain ⟨k,l,t,u,⟨hkl,hjl⟩,rfl⟩ := h
    have hB := high_det k l (Fin.ne_of_lt hkl) t
    have hil : i.val < l.val := by omega
    have hli : l ≠ i := (Fin.ne_of_lt hil).symm
    rw [map_sub,map_smul,← mul_apply_eq_comp,← hρ.mul _ _ hA hB]
    by_cases he : j = k
    · subst k
      have hC := high_det i l hli.symm (a*t)
      have hc : (shear i l (a*t) * shear i j a).det ≠ 0 := by
        rw [det_mul]; exact mul_ne_zero hC hA
      rw [high_cross i j l a t hli,hρ.mul _ _ hB hc,hρ.mul _ _ hC hA,
        mul_apply_eq_comp, mul_apply_eq_comp]
      have h₁ := highP_shear ψ ρ j l t (ρ (shear i l (a*t)) (ρ (shear i j a) u)) hkl hjl
      have h₂ := highP_shear ψ ρ i l (a*t) (ρ (shear i j a) u) hil hjl
      rw [ite_eq_right (show ¬ i.val+1 = l.val by omega),zero_mul,hψ.zero,one_smul] at h₂
      have h₃ := (highP ψ ρ j.val).smul_mem (ψ ((if j.val+1 = l.val then 1 else 0) * t)) h₂
      rw [smul_sub] at h₃
      simpa only [sub_add_sub_cancel] using (highP ψ ρ j.val).add_mem h₁ h₃
    rw [high_exchange i j k l a t hli he,hρ.mul _ _ hB hA,mul_apply_eq_comp]
    exact highP_shear ψ ρ k l t _ hkl hjl

variable [IsTopologicalRing K]
include hψ in
lemma high_action {ρ : Mat K (m+N) → Module.End ℂ V} (hρ : Smooth ρ)
    (j : Fin (m+N)) (hj : j.val = m) :
    Action (highP ψ ρ m) (fun x : Vec K m => ρ (col j x)) := by
  have hdet := col_det (K := K) j hj.ge
  have ha (x y : Vec K m) : ρ (col j (x+y)) = ρ (col j x) * ρ (col j y) := by
    rw [col_add j hj.ge, hρ.mul _ _ (hdet x) (hdet y)]
  refine ⟨by rw [col_zero,hρ.one], ha, ?_, ?_⟩
  · intro v
    have hc : Filter.Tendsto (fun x : Vec K m => col j x) (nhds 0) (nhds 1) := by
      simpa only [col_zero] using (col_cont j).tendsto (0 : Vec K m)
    exact hc.eventually (hρ.fix v)
  · intro x
    apply vec_ind (fun y => ∀ v, v ∈ highP ψ ρ m → ρ (col j y) v ∈ highP ψ ρ m)
    · intro v hv
      rw [col_zero,hρ.one]
      exact hv
    · intro i t v hv
      rw [col_single]
      have h := high_stab ψ hψ hρ (Fin.castAdd N i) j t (by simp [hj]) v
      rw [hj] at h
      exact h hv
    intro y z hy hz v hv
    rw [ha, mul_apply_eq_comp]
    exact hy _ (hz v hv)

end Jac65
end
end


section
noncomputable section
namespace Jac65
open Matrix
variable {K : Type} [Field K] [TopologicalSpace K]
  {V : Type} [AddCommGroup V] [Module ℂ V] {m N n : ℕ}

lemma high_all (ψ : K → ℂ) (hψ : Char ψ)
    (ρ : Mat K (m+N) → Module.End ℂ V) (hρ : Smooth ρ)
    (hm : 1 ≤ m) (j : Fin (m+N)) (hj : j.val = m)
    (hp : highP ψ ρ (m-1) = ⊤) :
    AllChar ψ m (fun x => ρ (col j x)) (highP ψ ρ m) := by
  intro t ht
  let k : Fin m := ⟨m-1,by omega⟩
  obtain ⟨g,hg,hg'⟩ := high_basis t ht k
  let Q := highP ψ ρ m ⊔ dif (fun x : Vec K m => ρ (col j x)) (fun x => ψ (t ⬝ᵥ x))
  let A := lift N g
  have hA : A.det ≠ 0 := lift_det N hg
  have hs : highP ψ ρ (m-1) ≤ Q.comap (ρ A) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,l,a,u,⟨hil,hl⟩,rfl⟩
    change ρ A (ρ (shear i l a) u - ψ ((if i.val+1=l.val then 1 else 0) * a) • u) ∈ Q
    by_cases h : m < l.val
    · suffices ρ A (ρ (shear i l a) u - ψ ((if i.val+1=l.val then 1 else 0) * a) • u) ∈
          highP ψ ρ m from (show highP ψ ρ m ≤ Q from le_sup_left) this
      rw [highP_jac]
      apply stabilizes_jac_zero ψ hψ ρ hρ g hg
      rw [← highP_jac]
      exact highP_shear ψ ρ i l a u hil h
    have he : l = j := Fin.ext (by omega)
    subst l
    let p : Fin m := ⟨i.val,by omega⟩
    let x : Vec K m := Pi.single p a
    have hx : shear i j a = col j x := (col_single j p a).symm
    have hw : (if i.val+1 = j.val then (1:K) else 0) * a = x k := by
      have hki : k = p ↔ i.val+1 = j.val := by
        rw [Fin.ext_iff]
        change m-1 = i.val ↔ _
        omega
      simp [x,Pi.single_apply,hki,ite_mul]
    rw [hx,hw, map_sub,map_smul, ← mul_apply_eq_comp, ← hρ.mul _ _ hA (col_det _ hj.ge x)]
    have hmul : A * col j x = col j (g.mulVec x) * A := gl_col g j hj.ge x
    rw [hmul, hρ.mul _ _ (col_det _ hj.ge _) hA, mul_apply_eq_comp, ← hg' x]
    apply (show dif (fun y : Vec K m => ρ (col j y)) (fun y => ψ (t ⬝ᵥ y)) ≤ Q from le_sup_right)
    exact Submodule.subset_span ⟨g.mulVec x, ρ A u, rfl⟩
  rw [hp] at hs
  apply top_unique
  intro v _
  have hi : A⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv]; exact inv_ne_zero hA
  have h : ρ A (ρ A⁻¹ v) ∈ Q := hs (show ρ A⁻¹ v ∈ (⊤ : Submodule ℂ V) from Submodule.mem_top)
  rw [← mul_apply_eq_comp, ← hρ.mul _ _ hA hi, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA),
    hρ.one] at h
  exact h

variable [IsTopologicalRing K]

lemma high_step (ψ : K → ℂ) (hψ : Char ψ) (ρ : Mat K n → Module.End ℂ V) (hρ : Smooth ρ)
    (hd : Detect K V ψ) {m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (hp : highP ψ ρ (m-1) = ⊤) : highP ψ ρ m = der ψ ρ (n-m) := by
  obtain ⟨N,rfl⟩ := Nat.exists_eq_add_of_le hmn.le
  let j : Fin (m+N) := ⟨m,hmn⟩
  have hj : j.val = m := rfl
  have h0 := hd m _ _ (high_action ψ hψ hρ j hj) (high_all ψ hψ ρ hρ hm j hj hp)
  apply le_antisymm
  · have h := highP_der ψ ρ (m+N-m)
    rwa [Nat.sub_sub_self hmn.le] at h
  apply Submodule.span_le.mpr
  rintro _ ⟨i,l,a,u,⟨hil,hl⟩,rfl⟩
  simp only [Nat.sub_sub_self hmn.le] at hl ⊢
  rcases hl.eq_or_lt with he | he
  · have hlj : l = j := Fin.ext (by omega)
    subst l
    simp only [hj, lt_self_iff_false, false_and, ↓reduceIte,zero_mul,hψ.zero]
    rw [← h0]
    apply (show dif (fun y : Vec K m => ρ (col j y)) (fun _ => 1) ≤
      suppRel (highP ψ ρ m) (fun y : Vec K m => ρ (col j y)) from le_sup_right)
    let p : Fin m := ⟨i.val,by omega⟩
    apply Submodule.subset_span
    exact ⟨Pi.single p a,u,by dsimp only; rw [col_single]; rfl⟩
  simp only [he,true_and]
  exact highP_shear ψ ρ i l a u hil he

end Jac65
end
end


section
noncomputable section
namespace Jac65
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {V : Type} [AddCommGroup V] [Module ℂ V]

theorem matrix_high_one (ψ : K → ℂ) (hψ : Char ψ) (m N : ℕ)
    (ρ : Mat K (m+N) → Module.End ℂ V) (hρ : Smooth ρ) (hm : 1 ≤ m) (hN : 2 ≤ N)
    (hd : Detect K V ψ) (hh : high ψ N ρ) : BaseCase ψ m N (fun _ => 1) ρ := by
  have hp (k : ℕ) (hk : k < m) : highP ψ ρ k = ⊤ := by
    induction k with
    | zero => exact highP_top ψ ρ hh (by omega)
    | succ k ih =>
      rw [high_step ψ hψ ρ hρ hd (m := k+1) (by omega) (by omega) (ih (by omega))]
      exact hh _ (by omega) (by omega)
  have he : jac ψ m (fun _ => 1) ρ 0 = der ψ ρ N := by
    rw [← highP_jac, high_step ψ hψ ρ hρ hd hm (by omega) (hp _ (by omega))]
    rw [Nat.add_sub_cancel_left]
  constructor
  · intro i j a v hi hj
    apply (Submodule.Quotient.eq _).mpr
    rw [he]
    apply Submodule.subset_span
    refine ⟨i,j,a,v,⟨by omega,by omega⟩,?_⟩
    simp [hj,hψ.zero]
  refine ⟨Submodule.quotEquivOfEq _ _ he, ?_⟩
  intro g v w hg hvw
  rw [Submodule.mkQ_apply,Submodule.quotEquivOfEq_mk,Submodule.mkQ_apply,
    Submodule.Quotient.eq,← he] at hvw
  rw [Submodule.mkQ_apply,Submodule.quotEquivOfEq_mk,Submodule.mkQ_apply,
    Submodule.Quotient.eq,← he,← map_sub]
  exact stabilizes_jac_zero ψ hψ ρ hρ g hg _ hvw

end Jac65
end
end


section
noncomputable section
namespace Jac65
open scoped Classical
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module ℂ V]
    {m N n : ℕ}

private lemma rs_weights (m N : ℕ) (c : ℕ → K) (hc : ∀ i, i+1 < N → c i ≠ 0) :
    ∃ w : Vec K (m+N), (∀ i, w i ≠ 0) ∧ (∀ i, i.val < m → w i = 1) ∧
      ∀ i j, m ≤ i.val → i.val + 1 = j.val → w i / w j = c (i.val-m) := by
  let u (i : Fin (m+N)) := ∏ k ∈ Finset.range (i.val-m), c k
  have hne (i) : u i ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    exact hc k (by have := Finset.mem_range.mp hk; omega)
  refine ⟨fun i => (u i)⁻¹,fun i => inv_ne_zero (hne i),?_,?_⟩
  · intro i hi
    simp [u,Nat.sub_eq_zero_of_le hi.le]
  · intro i j hi hij
    have e : u j = u i * c (i.val-m) := by
      unfold u
      rw [show j.val-m = i.val-m+1 by omega, Finset.prod_range_succ]
    change (u i)⁻¹ / (u j)⁻¹ = _
    rw [e,div_eq_mul_inv,inv_inv,← mul_assoc,inv_mul_cancel₀ (hne i),one_mul]

private lemma rs_shear_det {i j : Fin n} (hne : i ≠ j) (z : K) :
    (shear i j z).det ≠ 0 := by
  have e : shear i j z = Matrix.transvection i j z := by
    ext x y
    simp only [shear,Matrix.transvection,Matrix.add_apply,Matrix.of_apply,Matrix.single_apply]
    simp [eq_comm]
  rw [e,Matrix.det_transvection_of_ne i j hne]
  exact one_ne_zero

private lemma rs_shear (w : Vec K n) (hw : ∀ i, w i ≠ 0) (i j : Fin n) (z : K) :
    Matrix.diagonal w * shear i j z = shear i j (w i / w j * z) * Matrix.diagonal w := by
  rw [shear,shear,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul]
  congr 1
  ext x y
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply,Matrix.of_apply]
  split
  · next h =>
      obtain ⟨rfl,rfl⟩ := h
      field_simp [hw]
  · simp

private lemma rs_lift (w : Vec K (m+N)) (hw : ∀ i, i.val < m → w i = 1) (g : Mat K m) :
    Matrix.diagonal w * lift N g = lift N g * Matrix.diagonal w := by
  ext i j
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases hi : i.val < m
  · by_cases hj : j.val < m
    · rw [hw i hi,hw j hj,one_mul,mul_one]
    · simp [lift,hi,hj]
  · by_cases he : i = j
    · subst j; exact mul_comm _ _
    · simp [lift,hi,he]

variable [TopologicalSpace K] {ρ : Mat K n → Module.End ℂ V}

private lemma rs_equiv (hρ : Smooth ρ) {d : Mat K n} (hd : d.det ≠ 0) :
    ∃ e : V ≃ₗ[ℂ] V, ∀ v, e v = ρ d v := by
  have hu := isUnit_iff_ne_zero.mpr hd
  have hi : (d⁻¹).det ≠ 0 := by
    intro e
    have h := d.det_nonsing_inv_mul_det hu
    rw [e,zero_mul] at h
    exact zero_ne_one h
  have h1 : ρ d * ρ d⁻¹ = 1 := by rw [← hρ.mul _ _ hd hi, Matrix.mul_nonsing_inv d hu,hρ.one]
  have h2 : ρ d⁻¹ * ρ d = 1 := by rw [← hρ.mul _ _ hi hd, Matrix.nonsing_inv_mul d hu,hρ.one]
  exact ⟨⟨ρ d,ρ d⁻¹,fun x => DFunLike.congr_fun h2 x,fun x => DFunLike.congr_fun h1 x⟩,fun _ => rfl⟩

omit [TopologicalSpace K] in
private lemma rs_rel (ψ : K → ℂ) (P : ℕ → ℕ → Prop) (p q : ℕ → ℕ → K)
    (w : Vec K n) (hw : ∀ i, w i ≠ 0) (e : V ≃ₗ[ℂ] V)
    (hP : ∀ i j : Fin n, P i.val j.val → i ≠ j)
    (hs : ∀ (i j : Fin n) (z : K) (v : V), i ≠ j →
      e (ρ (shear i j z) v) = ρ (shear i j (w i / w j * z)) (e v))
    (hpq : ∀ i j : Fin n, p i.val j.val = q i.val j.val * (w i / w j)) :
    (rel ψ ρ P p).map e.toLinearMap = rel ψ ρ P q := by
  have hf (i j : Fin n) (z : K) (v : V) (hne : i ≠ j) :
      e (ρ (shear i j z) v - ψ (p i.val j.val * z) • v) =
      ρ (shear i j (w i / w j * z)) (e v) - ψ (q i.val j.val * (w i / w j * z)) • (e v) := by
    rw [map_sub,map_smul,hs i j z v hne,hpq i j,mul_assoc]
  unfold rel
  rw [Submodule.map_span]
  congr 1
  ext u
  constructor
  · rintro ⟨_,⟨i,j,z,v,hij,rfl⟩,rfl⟩
    exact ⟨i,j,w i / w j * z,e v,hij,hf _ _ _ _ (hP _ _ hij)⟩
  · rintro ⟨i,j,z,v,hij,rfl⟩
    let y := z / (w i / w j)
    refine ⟨_,⟨i,j,y,e.symm v,hij,rfl⟩,?_⟩
    exact (hf i j y (e.symm v) (hP _ _ hij)).trans (by
      rw [e.apply_symm_apply,show w i / w j * y = z from
        mul_div_cancel₀ _ (div_ne_zero (hw i) (hw j))])

theorem base_rescale (ψ : K → ℂ) (_hψ : Char ψ) (m N : ℕ) (c : ℕ → K)
    (ρ : Mat K (m+N) → Module.End ℂ V) (hρ : Smooth ρ)
    (_hm : 1 ≤ m) (_hN : 2 ≤ N) (hc : ∀ i, i+1 < N → c i ≠ 0)
    (hb : BaseCase ψ m N (fun _ => 1) ρ) : BaseCase ψ m N c ρ := by
  obtain ⟨w,hw,hw1,hstep⟩ := rs_weights m N c hc
  let d := Matrix.diagonal w
  have hd : d.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hw i)
  obtain ⟨e,he⟩ := rs_equiv hρ hd
  have hs (i j : Fin (m+N)) (z : K) (v : V) (hne : i ≠ j) :
      e (ρ (shear i j z) v) = ρ (shear i j (w i / w j * z)) (e v) := by
    rw [he,he,← mul_apply_eq_comp,← mul_apply_eq_comp,
        ← hρ.mul _ _ hd (rs_shear_det hne z),
        ← hρ.mul _ _ (rs_shear_det hne _) hd]
    rw [show d * shear i j z = _ from rs_shear w hw i j z]
  have hl (g : Mat K m) (hg : g.det ≠ 0) (v : V) :
      e (ρ (lift N g) v) = ρ (lift N g) (e v) := by
    rw [he,he,← mul_apply_eq_comp,← mul_apply_eq_comp,
        ← hρ.mul _ _ hd (lift_det N hg),← hρ.mul _ _ (lift_det N hg) hd]
    rw [show d * lift N g = _ from rs_lift w hw1 g]
  have hmap : (jac ψ m c ρ 0).map e.toLinearMap = jac ψ m (fun _ => 1) ρ 0 := by
    apply rs_rel ψ _ _ _ w hw e _ hs
    · intro i j
      split
      · next h => rw [one_mul,hstep i j h.1 h.2]
      · rw [zero_mul]
    · intro i j hij; omega
  let F := Submodule.Quotient.equiv _ _ e hmap
  have hF (v : V) : F ((jac ψ m c ρ 0).mkQ v) =
      (jac ψ m (fun _ => 1) ρ 0).mkQ (e v) := rfl
  obtain ⟨ha,E,hE⟩ := hb
  constructor
  · intro i j z v hi hj
    apply F.injective
    rw [hF,hF,hs _ _ _ _ (by omega)]
    exact ha _ _ _ _ hi hj
  · refine ⟨F.trans E,?_⟩
    intro g v u hg hv
    rw [LinearEquiv.trans_apply,hF] at hv
    rw [LinearEquiv.trans_apply,hF,hl g hg]
    exact hE _ _ _ hg hv

end Jac65
end
end


section
noncomputable section
namespace Jac65
open MeasureTheory

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [SecondCountableTopology K] [MeasurableSpace K]
  [BorelSpace K] {V : Type} [AddCommGroup V] [Module ℂ V]

theorem first (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K)
    (hu : IsOpen U) (huc : IsCompact U) (hun : U.Nonempty)
    (ψ : K → ℂ) (hψ : Char ψ) (m N : ℕ) (c : ℕ → K)
    (ρ : Mat K (m+N) → Module.End ℂ V) (hρ : Smooth ρ)
    (hm : 1 ≤ m) (hN : 2 ≤ N) (hc : ∀ i, i+1 < N → c i ≠ 0)
    (hh : high ψ N ρ) :
    (∀ (i j : Fin (m+N)) (a : K) (v : V), i.val < m → j.val = m →
      (jac ψ m c ρ 0).mkQ (ρ (shear i j a) v) = (jac ψ m c ρ 0).mkQ v) ∧
    ∀ l : ℕ, l < N →
      ∃ e : (V ⧸ jac ψ m c ρ l) ≃ₗ[ℂ] (V ⧸ der ψ ρ N),
        ∀ (g : Mat K m) (v w : V), g.det ≠ 0 →
          e ((jac ψ m c ρ l).mkQ v) = (der ψ ρ N).mkQ w →
          e ((jac ψ m c ρ l).mkQ (ρ (lift N g) v)) =
            ((absK μ U g.det : ℂ) ^ l)⁻¹ • (der ψ ρ N).mkQ (ρ (lift N g) w) := by
  have hb := base_rescale ψ hψ m N c ρ hρ hm hN hc
    (matrix_high_one ψ hψ m N ρ hρ hm hN (detect V hψ) hh)
  refine ⟨hb.1,?_⟩
  intro l hl
  induction l with
  | zero =>
    obtain ⟨e,he⟩ := hb.2
    exact ⟨e,fun g v w hg hv => by rw [pow_zero,inv_one,one_smul]; exact he g v w hg hv⟩
  | succ l ih =>
    obtain ⟨e,he⟩ := ih (by omega)
    obtain ⟨f,hf⟩ := exchange μ U hu huc hun hψ c ρ l (hc l hl)
      (matrix_step_strong ψ hψ m N c ρ hρ l hl)
    refine ⟨f.trans e,?_⟩
    intro g v w hg hv
    obtain ⟨z,hz⟩ := (jac ψ m c ρ l).mkQ_surjective (f ((jac ψ m c ρ (l+1)).mkQ v))
    rw [LinearEquiv.trans_apply,←hz] at hv
    rw [LinearEquiv.trans_apply,hf g v z hg hz.symm,map_smul,he g z w hg hv,
      smul_smul,pow_succ,mul_inv_rev]

end Jac65
end
end


section
noncomputable section
namespace Jac65
open MeasureTheory
variable {K : Type} [Field K] [TopologicalSpace K] {V : Type} [AddCommGroup V] [Module ℂ V]
  {N n : ℕ}

theorem model_upgrade {r : K → ℝ} {χ : Fin N → K → ℂ} {ρ : Mat K n → Module.End ℂ V}
    {ι : Mat K N → Mat K n} {P : Submodule ℂ V} {tw : Mat K N → ℂ} {full : Prop}
    (hm : model r χ ρ 1 ι P tw full) (ht : ∀ g, g.det ≠ 0 → tw g ≠ 0)
    (hi : irr r χ → PS.Simple r χ) :
    model r χ ρ 1 ι P tw (full ∨ (irr r χ ∧ P ≠ ⊤)) := by
  obtain ⟨A,L,ha,hs,he,hf⟩ := hm
  refine ⟨A,L,ha,hs,he,?_⟩
  rintro (h|⟨hirr,hP⟩)
  · exact hf h
  have hne : ¬ A ≤ LinearMap.ker L := by
    intro h
    apply hP
    apply Submodule.eq_top_iff'.mpr
    intro v
    obtain ⟨f,hf,hv⟩ := hs v
    exact (Submodule.Quotient.mk_eq_zero P).mp (hv.symm.trans (h hf))
  have hr : Rinv A := by
    intro g hg f h
    obtain ⟨v,hv⟩ := P.mkQ_surjective (L f)
    exact (he g f v hg h hv.symm).1
  have hle : A ≤ PS.space r χ := fun f h => ha f h
  have hh := hi hirr A (fun h => hne (by rw [h]; exact bot_le)) hr hle
  refine ⟨fun f h => hh (show f ∈ PS.space r χ from h),?_⟩
  have hker : Rinv (A ⊓ LinearMap.ker L) := by
    intro g hg f h
    refine ⟨hr g hg f h.1,?_⟩
    have hv : L f = P.mkQ 0 := (show L f = 0 from h.2).trans (map_zero _).symm
    have hz := (he g f 0 hg h.1 hv).2
    rw [map_zero,map_zero] at hz
    exact (smul_eq_zero.mp hz).resolve_left (ht _ hg)
  have heq : A ⊓ LinearMap.ker L = ⊥ := by
    by_contra hn
    exact hne ((hle.trans (hi hirr _ hn hker (inf_le_left.trans hle))).trans inf_le_right)
  intro x hx y hy hxy
  have hxy' : x-y ∈ A ⊓ LinearMap.ker L :=
    ⟨A.sub_mem hx hy,show L (x-y) = 0 by rw [map_sub,hxy,sub_self]⟩
  rw [heq, Submodule.mem_bot] at hxy'
  exact sub_eq_zero.mp hxy'

theorem balance_eq (N : ℕ) (x : ℝ) (hx : 0 < x) :
    ((x : ℂ)^(N/2))⁻¹ * (Real.sqrt x : ℂ)^((N : ℤ)-1) =
      if Even N then (Real.sqrt x : ℂ)⁻¹ else 1 := by
  let z : ℂ := Real.sqrt x
  have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hx).ne'
  have hx' : (x : ℂ)^(N/2) = z^(2 * ((N/2 : ℕ) : ℤ)) := by
    rw [zpow_mul,zpow_natCast]
    have h2 : z^(2 : ℤ) = (x : ℂ) := by
      rw [zpow_ofNat]
      exact (Complex.ofReal_pow _ _).symm.trans (congrArg Complex.ofReal (Real.sq_sqrt hx.le))
    rw [h2]
  rw [hx',←zpow_neg,←zpow_add₀ hz]
  split
  · next h =>
    rw [Nat.even_iff] at h
    rw [show -(2 * ((N/2 : ℕ) : ℤ)) + ((N : ℤ)-1) = -1 by omega,zpow_neg_one]
  · next h =>
    rw [Nat.even_iff] at h
    rw [show -(2 * ((N/2 : ℕ) : ℤ)) + ((N : ℤ)-1) = 0 by omega,zpow_zero]

variable [ValuativeRel K] [IsNonarchimedeanLocalField K] [SecondCountableTopology K]
  [MeasurableSpace K] [BorelSpace K]

theorem second (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K)
    (hu : IsOpen U) (huc : IsCompact U) (hun : U.Nonempty)
    (ψ : K → ℂ) (hψ : Char ψ) (N : ℕ) (c : ℕ → K)
    (ρ : Mat K (N+N) → Module.End ℂ V) (hρ : Smooth ρ)
    (hN : 2 ≤ N) (hc : ∀ i, i+1 < N → c i ≠ 0)
    (χ : Fin N → K → ℂ)
    (ht : TopDerivative (absK μ U) ψ N χ)
    (hi : irr (absK μ U) χ → PS.Simple (absK μ U) χ)
    (full : Prop) (hm : model (absK μ U) χ ρ 2 id ⊥ (fun _ => 1) full) :
    high ψ N ρ ∧
    model (absK μ U) χ ρ 1 (lift N) (jac ψ N c ρ (N/2))
      (fun g => if Even N then (Real.sqrt (absK μ U g.det) : ℂ)⁻¹ else 1)
      (full ∨ (irr (absK μ U) χ ∧ jac ψ N c ρ (N/2) ≠ ⊤)) := by
  have hr (x : K) (hx : x ≠ 0) : 0 < absK μ U x := Osc61.absK_pos μ U hu huc hun hx
  obtain ⟨hh,A,L,ha,hs,he,hf⟩ := model_der ψ hψ (absK μ U) hr χ ρ full hm ht
  obtain ⟨e,hE⟩ := (first μ U hu huc hun ψ hψ N N c ρ hρ (by omega) hN hc hh).2 (N/2)
    (by omega)
  refine ⟨hh,model_upgrade ?_ ?_ hi⟩
  · refine ⟨A,e.symm.toLinearMap.comp L,ha,?_,?_,?_⟩
    · intro v
      obtain ⟨w,hw⟩ := (der ψ ρ N).mkQ_surjective (e ((jac ψ N c ρ (N/2)).mkQ v))
      obtain ⟨f,hf,h⟩ := hs w
      refine ⟨f,hf,?_⟩
      rw [LinearMap.comp_apply,LinearEquiv.coe_coe,h,hw,e.symm_apply_apply]
    · intro g f v hg h hv
      obtain ⟨w,hw⟩ := (der ψ ρ N).mkQ_surjective (L f)
      obtain ⟨hx,hg'⟩ := he g f w hg h hw.symm
      refine ⟨hx,e.injective ?_⟩
      have hv' : e ((jac ψ N c ρ (N/2)).mkQ v) = (der ψ ρ N).mkQ w := by
        rw [←hv,LinearMap.comp_apply,LinearEquiv.coe_coe,e.apply_symm_apply,hw]
      rw [map_smul,LinearMap.comp_apply,LinearEquiv.coe_coe,e.apply_symm_apply,
        hE g v w hg hv',←hg',smul_smul,twist,balance_eq N _ (hr _ hg)]
    · exact fun h => ⟨(hf h).1,fun _ hx _ hy hxy => (hf h).2 hx hy (e.symm.injective hxy)⟩
  · intro g hg
    split
    · exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hr _ hg)).ne')
    exact one_ne_zero

end Jac65
end
end


section
noncomputable section
namespace Jac65
open Matrix
variable {K : Type} [Field K] {n N : ℕ}

def masked (g : Mat K n) (q j : ℕ) : Mat K n :=
  Matrix.of fun u v : Fin n => if 2*q ≤ u.val ∧ v.val < j then g u v else 0

def profile (g : Mat K n) (q j : ℕ) := (masked g q j).rank

def pvCol (g : Mat K n) (q : ℕ) (i : Fin n) : Vec K n :=
  fun u => if 2*q ≤ u.val then g u i else 0

def pivot (g : Mat K n) (i : Fin n) : ℕ :=
  ((Finset.range (n/2)).filter (fun q => profile g q i.val < profile g q (i.val+1))).sup id

lemma masked_col (g : Mat K n) (q j : ℕ) (i : Fin n) :
    (masked g q j).col i = if i.val < j then pvCol g q i else 0 := by
  funext k
  by_cases h : i.val < j <;> simp [masked,Matrix.col,pvCol,h]

lemma pv_range (g : Mat K n) (q : ℕ) (i : Fin n) :
    (masked g q (i.val+1)).mulVecLin.range =
      (masked g q i.val).mulVecLin.range ⊔ Submodule.span K {pvCol g q i} := by
  simp only [Matrix.range_mulVecLin]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    rw [masked_col]
    split
    · next h =>
      by_cases hj : j = i
      · subst j
        exact (show Submodule.span K {pvCol g q i} ≤ _ from le_sup_right)
          (Submodule.subset_span (Set.mem_singleton _))
      apply (show Submodule.span K (Set.range (masked g q i.val).col) ≤ _ from le_sup_left)
      apply Submodule.subset_span
      exact ⟨j,by rw [masked_col, ite_eq_left (show j.val < i.val by omega)]⟩
    exact Submodule.zero_mem _
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      rw [masked_col]
      split
      · next h =>
        exact Submodule.subset_span ⟨j,by rw [masked_col,ite_eq_left (show j.val < i.val+1 by omega)]⟩
      exact Submodule.zero_mem _
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨i,by rw [masked_col,ite_eq_left (Nat.lt_succ_self _)]⟩

lemma pv_rank (g : Mat K n) (q : ℕ) (i : Fin n) :
    (profile g q i.val < profile g q (i.val+1) ↔
      pvCol g q i ∉ (masked g q i.val).mulVecLin.range) ∧
    (profile g q (i.val+1) = profile g q i.val ∨
      profile g q (i.val+1) = profile g q i.val + 1) := by
  unfold profile Matrix.rank
  rw [pv_range]
  by_cases h : pvCol g q i ∈ (masked g q i.val).mulVecLin.range
  · rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr h)]
    simp [h]
  rw [Submodule.finrank_sup_span_singleton h]
  simp [h]

def pvTrunc (j : ℕ) (x : Vec K n) : Vec K n := fun k => if k.val < j then x k else 0

lemma masked_apply (g : Mat K n) (q j : ℕ) (x : Vec K n) (k : Fin n) :
    (masked g q j).mulVec x k = if 2*q ≤ k.val then g.mulVec (pvTrunc j x) k else 0 := by
  by_cases h : 2*q ≤ k.val
  · simp [Matrix.mulVec,dotProduct,masked,h,pvTrunc,ite_mul,mul_ite]
  simp [Matrix.mulVec,dotProduct,masked,h]

lemma pv_mono (g : Mat K n) {p q : ℕ} (hpq : p ≤ q) (i : Fin n)
    (hq : profile g q i.val < profile g q (i.val+1)) :
    profile g p i.val < profile g p (i.val+1) := by
  rw [(pv_rank _ _ _).1] at hq ⊢
  rintro ⟨x,hx⟩
  apply hq
  refine ⟨x,?_⟩
  funext k
  have he := congrFun hx k
  simp only [mulVecLin_apply,masked_apply,pvCol] at he ⊢
  by_cases h : 2*q ≤ k.val
  · simpa only [h, show 2*p ≤ k.val by omega,↓reduceIte] using he
  simp [h]

lemma pv_zero {g : Mat K n} (hg : g.det ≠ 0) (i : Fin n) :
    profile g 0 i.val < profile g 0 (i.val+1) := by
  rw [(pv_rank _ _ _).1]
  rintro ⟨x,hx⟩
  have he : g.mulVec (pvTrunc i.val x) = g.mulVec (Pi.single i 1) := by
    rw [mulVec_single_one]
    funext k
    simpa [masked_apply,pvCol,Matrix.col] using congrFun hx k
  have h := (Matrix.mulVec_injective_iff_isUnit.mpr
    (g.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hg))) he
  have h' := congrFun h i
  simp [pvTrunc] at h'

lemma pivot_lt (g : Mat K (N+N)) (i : Fin (N+N)) : pivot g i < N := by
  have hi := i.isLt
  unfold pivot
  refine (Finset.sup_lt_iff (show (⊥ : ℕ) < N by change 0 < N; omega)).mpr ?_
  intro q h
  have hq := Finset.mem_range.mp (Finset.mem_filter.mp h).1
  change q < N
  omega

lemma pv_iff {g : Mat K (N+N)} (hg : g.det ≠ 0) (i : Fin (N+N)) (q : ℕ) :
    profile g q i.val < profile g q (i.val+1) ↔ q ≤ pivot g i := by
  have hi := i.isLt
  let S := (Finset.range ((N+N)/2)).filter
    (fun r => profile g r i.val < profile g r (i.val+1))
  constructor
  · intro h
    have hq : q < N := by
      by_contra! hn
      apply (pv_rank g q i).1.mp h
      have hz : pvCol g q i = 0 := by
        funext j
        exact ite_eq_right (show ¬2*q ≤ j.val by omega)
      rw [hz]; exact Submodule.zero_mem _
    exact Finset.le_sup (f := id) (show q ∈ S from
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩)
  intro h
  have hn : S.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),pv_zero hg i⟩⟩
  obtain ⟨p,hp,he⟩ := Finset.exists_mem_eq_sup S hn id
  change pivot g i = p at he
  rw [he] at h
  exact pv_mono g h i (Finset.mem_filter.mp hp).2

lemma profile_step {g : Mat K (N+N)} (hg : g.det ≠ 0) (i : Fin (N+N)) (q : ℕ) :
    profile g q (i.val+1) = profile g q i.val + if q ≤ pivot g i then 1 else 0 := by
  have h := (pv_rank g q i).2
  have hp := pv_iff hg i q
  split <;> omega

def GoodOrb (N s : ℕ) (g : Mat K (N+N)) :=
  s = N ∧ ∀ q j : ℕ, N ≤ j → profile g q j = (N-q)+min (j-N) (N-q)

end Jac65
end
end


section
noncomputable section
namespace Jac65
open Filter Topology

variable {K : Type} [Field K] {l N : ℕ}

def level (s : ℕ) (g : Mat K l) : ℕ :=
  ∑ ij : Fin (l+1) × Fin (l+1), profile g ij.1.val (l-s+ij.2.val)

def midlevel (N : ℕ) : ℕ :=
  ∑ ij : Fin (N+N+1) × Fin (N+N+1), ((N-ij.1.val) + min ij.2.val (N-ij.1.val))

lemma level_eq {s : ℕ} {g h : Mat K l}
    (he : ∀ q j, l-s ≤ j → profile g q j = profile h q j) :
    level s g = level s h :=
  Finset.sum_congr rfl fun ij _ => he _ _ (by omega)

lemma good_level {g : Mat K (N+N)} (hg : GoodOrb N N g) :
    level N g = midlevel N := by
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [show N + N - N = N by omega, hg.2 _ _ (by omega)]
  simp

lemma level_bound (s : ℕ) (g : Mat K l) : level s g ≤ (l+1)*(l+1)*l := by
  calc
    _ ≤ ∑ _ : Fin (l+1) × Fin (l+1), l :=
      Finset.sum_le_sum fun ij _ => by simpa [profile] using (masked g ij.1.val (l-s+ij.2.val)).rank_le_card_width
    _ = _ := by simp

lemma profile_trim (g : Mat K l) (s q j : ℕ) (hj : l-s ≤ j) :
    profile g q j = profile g (min q l) (l-s + min (j-(l-s)) l) := by
  unfold profile
  congr 1
  ext i k
  exact if_congr (by omega) rfl rfl

variable [TopologicalSpace K]

def ProfileLSC (K : Type) [Field K] [TopologicalSpace K] (l : ℕ) : Prop :=
  ∀ (g : Mat K l) (q j : ℕ), ∀ᶠ x in 𝓝 g, profile g q j ≤ profile x q j

lemma near_level (hls : ProfileLSC K l) (s : ℕ) (g : Mat K l) :
    ∀ᶠ x in 𝓝 g, level s g ≤ level s x ∧
      (level s x ≤ level s g → ∀ q j, l-s ≤ j → profile x q j = profile g q j) := by
  have hall : ∀ᶠ x in 𝓝 g, ∀ ij : Fin (l+1) × Fin (l+1),
      profile g ij.1.val (l-s+ij.2.val) ≤ profile x ij.1.val (l-s+ij.2.val) :=
    eventually_all.mpr fun ij => hls g _ _
  filter_upwards [hall] with x hx
  refine ⟨Finset.sum_le_sum fun ij _ => hx ij, ?_⟩
  intro hl q j hj
  rw [profile_trim x s q j hj,profile_trim g s q j hj]
  let ij : Fin (l+1) × Fin (l+1) :=
    (⟨min q l, by omega⟩,⟨min (j-(l-s)) l,by omega⟩)
  have hm := hx ij
  exact (hm.eq_or_lt.resolve_right fun h =>
    hl.not_gt (Finset.sum_lt_sum (fun i _ => hx i) ⟨ij,Finset.mem_univ _,h⟩)).symm

def IndSpace (r : K → ℝ) (χ : Fin N → K → ℂ) (b l : ℕ) :
    Submodule ℂ (Mat K l → ℂ) := {
  carrier := {f | induced r χ b f}
  zero_mem' := ⟨fun _ _ => rfl,Eventually.of_forall fun _ _ => rfl,by intros; simp⟩, add_mem' := by
    intro f g hf hg
    refine ⟨fun x hx => ?_, ?_, ?_⟩
    · simp [hf.1 x hx,hg.1 x hx]
    · filter_upwards [hf.2.1,hg.2.1] with u hu hv x
      simp [hu,hv]
    intro p x hp h
    simp only [Pi.add_apply,hf.2.2 p x hp h,hg.2.2 p x hp h,mul_add]
  smul_mem' := by
    intro c f hf
    refine ⟨fun x hx => ?_, ?_, ?_⟩
    · simp [hf.1 x hx]
    · filter_upwards [hf.2.1] with u hu x
      simp [hu]
    intro p x hp h
    simp only [Pi.smul_apply,hf.2.2 p x hp h,smul_eq_mul,mul_left_comm c]
}

lemma induced.mult {r : K → ℝ} {χ : Fin N → K → ℂ} {b : ℕ} {f : Mat K l → ℂ}
    (hf : induced r χ b f) (p x : Mat K l) (hp : IsPar b p) :
    f (p*x) = multiplier r χ b p * f x := hf.2.2 p x hp.1 hp.2

variable [IsTopologicalRing K]

lemma induced.near {r : K → ℝ} {χ : Fin N → K → ℂ} {b : ℕ} {f : Mat K l → ℂ}
    (hf : induced r χ b f) (x : Mat K l) (hx : x.det ≠ 0) :
    ∀ᶠ g in 𝓝 x, f g = f x := by
  have h : Tendsto (fun g => x⁻¹ * g) (𝓝 x) (𝓝 1) := by
    simpa only [Pi.mul_apply,id_eq,mul_one, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hx)] using!
      (continuous_const.mul continuous_id : Continuous (fun g => x⁻¹ * g)).tendsto x
  filter_upwards [h.eventually hf.2.1] with g hg
  simpa only [← mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hx),one_mul]
    using hg x

lemma ind_right (r : K → ℝ) (χ : Fin N → K → ℂ) (b l : ℕ) :
    Rinv (IndSpace r χ b l) := by
  intro g hg f hf
  refine ⟨fun x hx => hf.1 _ (by rw [Matrix.det_mul,hx,zero_mul]), ?_, ?_⟩
  · have h : Tendsto (fun u => g⁻¹ * u * g) (𝓝 1) (𝓝 1) := by
      simpa only [Pi.mul_apply,id_eq,mul_one, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg)] using!
        ((continuous_const.mul continuous_id).mul continuous_const :
          Continuous (fun u => g⁻¹ * u * g)).tendsto 1
    filter_upwards [h.eventually hf.2.1] with u hu x
    simpa only [← mul_assoc,mul_assoc x g g⁻¹,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg),mul_one] using hu (x*g)
  intro p x hp h
  simpa only [mul_assoc] using hf.2.2 p (x*g) hp h

end Jac65
end
end


section
noncomputable section
namespace Jac65
open Matrix
variable {K : Type} [Field K] {n : ℕ}

theorem IsPar.mul {b : ℕ} {p r : Mat K n} (hp : IsPar b p) (hr : IsPar b r) :
    IsPar b (p*r) := by
  have h1 : p.BlockTriangular (fun i => i.val / b) := fun {_ _} h => hp.2 _ _ h
  have h2 : r.BlockTriangular (fun i => i.val / b) := fun {_ _} h => hr.2 _ _ h
  exact ⟨by rw [det_mul]; exact mul_ne_zero hp.1 hr.1,fun _ _ h => h1.mul h2 h⟩

theorem IsPar.inv {b : ℕ} {p : Mat K n} (hp : IsPar b p) : IsPar b p⁻¹ := by
  let : Invertible p := (p.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hp.1)).invertible
  have h1 : p.BlockTriangular (fun i => i.val / b) := fun {_ _} h => hp.2 _ _ h
  exact ⟨by rw [det_nonsing_inv,Ring.inverse_eq_inv]; exact inv_ne_zero hp.1,
    fun _ _ h => blockTriangular_inv_of_blockTriangular h1 h⟩

theorem profile_par_le (p g : Mat K n) (hp : IsPar 2 p) (q j : ℕ) :
    profile (p*g) q j ≤ profile g q j := by
  let r := Matrix.of fun i k : Fin n => if 2*q ≤ i.val then p i k else 0
  have he : masked (p*g) q j = r * masked g q j := by
    ext i k
    rw [masked,of_apply,Matrix.mul_apply,Matrix.mul_apply]
    split
    next h =>
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : 2*q ≤ t.val
      · simp [r,masked,h.1,h.2,ht]
      have hz := hp.2 i t (by omega)
      simp [r,hz]
    next h =>
      symm
      apply Finset.sum_eq_zero
      intro t _
      by_cases hi : 2*q ≤ i.val
      · simp [masked,show ¬ k.val < j by omega]
      simp [r,hi]
  unfold profile
  rw [he]
  exact rank_mul_le_right _ _

theorem profile_par (p g : Mat K n) (hp : IsPar 2 p) (q j : ℕ) :
    profile (p*g) q j = profile g q j := by
  refine le_antisymm (profile_par_le p g hp q j) ?_
  have h := profile_par_le p⁻¹ (p*g) hp.inv q j
  rwa [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp.1),one_mul] at h

theorem profile_upper_le (g u : Mat K n) (hu : u.IsUpperTriangular) (q j : ℕ) :
    profile (g*u) q j ≤ profile g q j := by
  let r := Matrix.of fun i k : Fin n => if k.val < j then u i k else 0
  have he : masked (g*u) q j = masked g q j * r := by
    ext i k
    rw [masked,of_apply,Matrix.mul_apply,Matrix.mul_apply]
    split
    next h =>
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : t.val < j
      · simp [r,masked,h.1,h.2,ht]
      have hz : u t k = 0 := hu (show k < t by omega)
      simp [r,hz]
    next h =>
      symm
      apply Finset.sum_eq_zero
      intro t _
      by_cases hk : k.val < j
      · simp [masked,show ¬2*q ≤ i.val by omega]
      simp [r,hk]
  unfold profile
  rw [he]
  exact rank_mul_le_left _ _

theorem profile_uni (g u : Mat K n) (s q j : ℕ) (hu : Uni s u) (_hj : n-s ≤ j) :
    profile (g*u) q j = profile g q j := by
  have ht : u.IsUpperTriangular := by
    intro i k h
    change k < i at h
    rw [hu i k (by omega),ite_eq_right h.ne']
  have hd : u.det ≠ 0 := by
    rw [det_of_isUpperTriangular ht]
    simp [fun i => hu i i (by omega)]
  let : Invertible u := (u.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd)).invertible
  refine le_antisymm (profile_upper_le g u ht q j) ?_
  have h := profile_upper_le (g*u) u⁻¹ (blockTriangular_inv_of_blockTriangular ht) q j
  rwa [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),mul_one] at h

end Jac65
end
end


section
noncomputable section
namespace Jac65.Flags
open Matrix
variable {K : Type} [Field K] {l : ℕ}

def factor (g : Mat K l) (a t i : Fin l) : K :=
  if i < a then -(g i t / g a t) else if i = a then (g a t)⁻¹ - 1 else 0

def pivot (g : Mat K l) (a t : Fin l) : Mat K l :=
  1 + Matrix.of (fun i j => if j = a then factor g a t i else 0)

theorem pivot_upper (g : Mat K l) (a t : Fin l) : (pivot g a t).IsUpperTriangular := by
  intro i j h
  change j < i at h
  simp only [pivot, Matrix.add_apply, Matrix.one_apply, ite_eq_right h.ne', Matrix.of_apply, zero_add]
  split
  · next hj => subst j; simp [factor,h.not_gt,h.ne']
  rfl

theorem pivot_det (g : Mat K l) (a t : Fin l) (hne : g a t ≠ 0) : (pivot g a t).det ≠ 0 := by
  rw [Matrix.det_of_isUpperTriangular (pivot_upper g a t)]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  by_cases h : i = a
  · subst i
    simp [pivot,factor,hne]
  simp [pivot,h]

theorem pivot_mul (g : Mat K l) (a t i j : Fin l) :
    (pivot g a t * g) i j = g i j + factor g a t i * g a j := by
  rw [pivot,add_mul,one_mul,Matrix.add_apply,Matrix.mul_apply]
  simp [ite_mul]

theorem pivot_at (g : Mat K l) (a t j : Fin l) :
    (pivot g a t * g) a j = g a j / g a t := by
  rw [pivot_mul]
  simp only [factor,lt_self_iff_false,ite_false,ite_true,sub_mul,one_mul,div_eq_mul_inv]
  rw [mul_comm (g a j),add_sub_cancel]

theorem pivot_before (g : Mat K l) (a t i : Fin l) (hi : i < a) (hne : g a t ≠ 0) :
    (pivot g a t * g) i t = 0 := by
  rw [pivot_mul]
  simp [factor,hi,div_mul_cancel₀ _ hne]

theorem pivot_after (g : Mat K l) (a t i j : Fin l) (hi : a < i) :
    (pivot g a t * g) i j = g i j := by
  simp [pivot_mul,factor,hi.not_gt,hi.ne']

def goodRow (g : Mat K l) (i : Fin l) := ∃ t, g i t = 1 ∧ ∀ j, j < i → g j t = 0

theorem good_det (g : Mat K l) (h : ∀ i, goodRow g i) : g.det ≠ 0 := by
  classical
  intro he
  obtain ⟨v,hv,h0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr he
  let s := Finset.univ.filter (fun i => v i ≠ 0)
  have hn : s.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let i := s.max' hn
  have hi := (Finset.mem_filter.mp (s.max'_mem hn)).2
  obtain ⟨t,ht,ht'⟩ := h i
  have hz := congrFun h0 t
  change (∑ j, v j * g j t) = 0 at hz
  rw [Finset.sum_eq_single i,ht,mul_one] at hz
  · exact hi hz
  · intro j _ hj
    by_cases hvj : v j = 0
    · rw [hvj,zero_mul]
    have hji : j ≤ i := Finset.le_max' s j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hvj⟩)
    rw [ht' j (lt_of_le_of_ne hji hj),mul_zero]
  simp

variable [ValuativeRel K]
open ValuativeRel

theorem reduction (g : Mat K l) (hg : g.det ≠ 0) (k : ℕ) (hk : k ≤ l) :
    ∃ p : Mat K l, p.det ≠ 0 ∧ p.IsUpperTriangular ∧
      ∀ i : Fin l, k ≤ i.val → goodRow (p*g) i ∧ ∀ j, valuation K ((p*g) i j) ≤ 1 := by
  classical
  induction hk using Nat.decreasingInduction with
  | self =>
    refine ⟨1,by simp, ?_, fun i hi => (i.isLt.not_ge hi).elim⟩
    intro i j h
    change j < i at h
    simp [h.ne']
  | of_succ k hk ih =>
    obtain ⟨p,hp,hup,hrows⟩ := ih
    let a : Fin l := ⟨k,hk⟩
    let u := p*g
    let v := valuation K
    obtain ⟨t,_,ht⟩ := Finset.exists_max_image Finset.univ (fun j => v (u a j))
      ⟨a,Finset.mem_univ _⟩
    have ht0 : u a t ≠ 0 := by
      intro hz
      have hd : u.det ≠ 0 := by rw [show u = p*g from rfl,Matrix.det_mul]; exact mul_ne_zero hp hg
      apply hd
      apply Matrix.det_eq_zero_of_row_eq_zero a
      intro j
      have hj := ht j (Finset.mem_univ _)
      rw [hz,map_zero] at hj
      exact (map_eq_zero v).mp (le_antisymm hj zero_le)
    refine ⟨pivot u a t * p,?_,(pivot_upper u a t).mul hup,?_⟩
    · rw [Matrix.det_mul]
      exact mul_ne_zero (pivot_det u a t ht0) hp
    rw [mul_assoc]
    intro i hi
    change goodRow (pivot u a t * u) i ∧ ∀ j, v ((pivot u a t * u) i j) ≤ 1
    rcases (show a ≤ i from hi).eq_or_lt with he|hlt
    · subst i
      refine ⟨⟨t,?_,fun j hj => pivot_before u a t j hj ht0⟩,fun j => ?_⟩
      · rw [pivot_at,div_self ht0]
      rw [pivot_at,map_div₀]
      exact div_le_one_of_le₀ (ht j (Finset.mem_univ _)) zero_le
    obtain ⟨⟨z,hz,hz'⟩,hb⟩ := hrows i hlt
    refine ⟨⟨z,?_,?_⟩,?_⟩
    · rw [pivot_after u a t i z hlt]
      exact hz
    · intro j hj
      rw [pivot_mul,show u j z = 0 from hz' j hj,show u a z = 0 from hz' a hlt,mul_zero,zero_add]
    intro j
    rw [pivot_after u a t i j hlt]
    exact hb j

end Jac65.Flags
end
end


section
namespace Jac65
open Flags ValuativeRel

theorem flag_compact (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (l : ℕ) :
    ∃ D : Set (Mat K l), IsCompact D ∧ (∀ g ∈ D, g.det ≠ 0) ∧
      ∀ g : Mat K l, g.det ≠ 0 → ∃ p : Mat K l, IsPar 1 p ∧ p*g ∈ D := by
  let T : Set (Mat K l) := ⋂ i : Fin l, ⋃ t : Fin l,
    {g | g i t = 1} ∩ (⋂ j : Fin l, ⋂ (_ : j < i), {g | g j t = 0})
  have ht : IsClosed T := by
    apply isClosed_iInter
    intro i
    apply isClosed_iUnion_of_finite
    intro t
    exact (isClosed_eq (continuous_id.matrix_elem i t) continuous_const).inter
      (isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq (continuous_id.matrix_elem j t) continuous_const)
  have ht' (g : Mat K l) : g ∈ T ↔ ∀ i, goodRow g i := by
    simp only [T,Set.mem_iInter,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq,goodRow]
  have hc := (IsNonarchimedeanLocalField.isCompact_closedBall K 1).matrix
    (m := Fin l) (n := Fin l)
  refine ⟨_,hc.inter_right ht,fun g hg => good_det g ((ht' g).mp hg.2),?_⟩
  intro g hg
  obtain ⟨p,hp,hup,h⟩ := reduction g hg 0 (Nat.zero_le l)
  refine ⟨p,⟨hp,?_⟩,fun i j => (h i (Nat.zero_le _)).2 j,
    (ht' _).mpr (fun i => (h i (Nat.zero_le _)).1)⟩
  intro i j hij
  simp only [Nat.div_one] at hij
  exact hup (show j < i from hij)

end Jac65
end


section
noncomputable section
namespace Jac65
open Filter Topology
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {N : ℕ} {ψ : K → ℂ}

def BadLocal (ψ : K → ℂ) (N s : ℕ) :=
  ∀ g : Mat K (N+N), g.det ≠ 0 → ¬ GoodOrb N s g →
    ∃ T : Set (Mat K (N+N)), IsCompact T ∧
      ∀ᶠ x in 𝓝 g, x.det ≠ 0 → (∀ q j : ℕ, N+N-s ≤ j → profile x q j = profile g q j) →
      ∃ u ∈ T, Uni s u ∧ uchar ψ s u ≠ 1 ∧
        ∃ p : Mat K (N+N), IsPar 2 p ∧ (∀ i : Fin N, block 2 p i = 1) ∧ x*u = p*x

def CanAvg (ψ : K → ℂ) (l s : ℕ) :=
  ∀ (T : Set (Mat K l)), IsCompact T → ∀ A : Submodule ℂ (Mat K l → ℂ),
    Rinv A → ∀ f ∈ A, (∀ᶠ u in 𝓝 (1 : Mat K l), ∀ g, f (g*u) = f g) →
    ∃ y ∈ A, y - f ∈ relDer ψ s (A : Set (Mat K l → ℂ)) ∧
      (y, (1:ℂ)) ∈ Submodule.span ℂ {p : (Mat K l → ℂ) × ℂ |
        ∃ u, Uni s u ∧ (∀ x, y (x*u) = uchar ψ s u * y x) ∧
          p = ((fun x => (uchar ψ s u)⁻¹ * f (x*u)),1)} ∧
      ∀ u ∈ T, Uni s u → ∀ x, y (x*u) = uchar ψ s u * y x

variable {s k : ℕ} {r : K → ℝ} {χ : Fin N → K → ℂ} {f : Mat K (N+N) → ℂ}

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
lemma good_mul {g u : Mat K (N+N)} (hg : GoodOrb N s g) (hu : Uni s u) :
    GoodOrb N s (g*u) := by
  refine ⟨hg.1,fun q j hj => ?_⟩
  rw [profile_uni _ _ _ _ _ hu (by rw [hg.1]; omega),hg.2 q j hj]

lemma bad_compact (hb : BadLocal ψ N s) (hls : ProfileLSC K (N+N))
    (D : Set (Mat K (N+N))) (hD : IsCompact D) (hi : ∀ g ∈ D, g.det ≠ 0)
    (hf : induced r χ 2 f)
    (hl : ∀ g, level s g < k → f g = 0)
    (hc : ∀ g, GoodOrb N s g → level s g = k → f g = 0) :
    ∃ T : Set (Mat K (N+N)), IsCompact T ∧
      ∀ x ∈ D, level s x = k → f x ≠ 0 →
      ∃ u ∈ T, Uni s u ∧ uchar ψ s u ≠ 1 ∧
        ∃ p : Mat K (N+N), IsPar 2 p ∧ (∀ i : Fin N, block 2 p i = 1) ∧ x*u = p*x := by
  let prop (T : Set (Mat K (N+N))) (x : Mat K (N+N)) :=
    x.det ≠ 0 → level s x = k → f x ≠ 0 →
      ∃ u ∈ T, Uni s u ∧ uchar ψ s u ≠ 1 ∧
        ∃ p : Mat K (N+N), IsPar 2 p ∧ (∀ i : Fin N, block 2 p i = 1) ∧ x*u = p*x
  have aux : ∃ T, IsCompact T ∧ ∀ x ∈ D, prop T x := by
    apply hD.induction_on (p := fun F => ∃ T, IsCompact T ∧ ∀ x ∈ F, prop T x)
    · exact ⟨∅,isCompact_empty,by simp⟩
    · rintro F G h ⟨T,hT,hp⟩
      exact ⟨T,hT,fun x hx => hp x (h hx)⟩
    · rintro F G ⟨A,hA,ha⟩ ⟨B,hB,hb'⟩
      refine ⟨A ∪ B,hA.union hB,?_⟩
      rintro x (h|h) h₁ h₂ h₃
      · obtain ⟨u,hu,t⟩ := ha x h h₁ h₂ h₃
        exact ⟨u,Or.inl hu,t⟩
      · obtain ⟨u,hu,t⟩ := hb' x h h₁ h₂ h₃
        exact ⟨u,Or.inr hu,t⟩
    intro g hg
    by_cases hz : f g = 0
    · refine ⟨_,mem_nhdsWithin_of_mem_nhds (hf.near _ (hi g hg)),∅,isCompact_empty,?_⟩
      intro x hx _ _ hn
      exact (hn (hx.trans hz)).elim
    have hn := near_level hls s g
    by_cases hk : level s g = k
    · obtain ⟨T,hT,ht⟩ := hb g (hi g hg) (fun gg => hz (hc g gg hk))
      refine ⟨_,mem_nhdsWithin_of_mem_nhds (hn.and ht),T,hT,?_⟩
      intro x hx hx' he _
      exact hx.2 hx' (hx.1.2 (by omega))
    refine ⟨_,mem_nhdsWithin_of_mem_nhds hn,∅,isCompact_empty,?_⟩
    intro x hx _ he _
    exact (hz (hl g (lt_of_le_of_ne (hx.1.trans he.le) hk))).elim
  obtain ⟨T,hT,ht⟩ := aux
  exact ⟨T,hT,fun x hx => ht _ hx (hi _ hx)⟩

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
lemma avg_witness {l : ℕ} {f y : Mat K l → ℂ}
    (h : (y, (1:ℂ)) ∈ Submodule.span ℂ {p : (Mat K l → ℂ) × ℂ |
        ∃ u, Uni s u ∧ (∀ x, y (x*u) = uchar ψ s u * y x) ∧
          p = ((fun x => (uchar ψ s u)⁻¹ * f (x*u)),1)})
    (x : Mat K l) (hx : y x ≠ 0) : ∃ u, Uni s u ∧ f (x*u) ≠ 0 ∧ y (x*u) ≠ 0 := by
  by_contra hn
  apply hx
  change (y,(1:ℂ)).1 x = 0
  generalize hp : (y,(1:ℂ)) = z at h ⊢
  clear hp
  induction h using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨u,hu,he,rfl⟩ := hp
    change (uchar ψ s u)⁻¹ * f (x*u) = 0
    by_cases hz : uchar ψ s u = 0
    · rw [hz,inv_zero,zero_mul]
    rw [show f (x*u) = 0 from by
      by_contra hf
      exact hn ⟨u,hu,hf,by rw [he]; exact mul_ne_zero hz hx⟩,mul_zero]
  | zero => rfl
  | add a b _ _ ha hb => simp [ha,hb]
  | smul c a _ ha => simp [ha]

lemma bad_step (hb : BadLocal ψ N s) (hls : ProfileLSC K (N+N))
    (hav : CanAvg ψ (N+N) s) (hr : r 1 = 1) (hχ : Chars χ)
    (hf : induced r χ 2 f) (hl : ∀ g, level s g < k → f g = 0)
    (hc : ∀ g, GoodOrb N s g → level s g ≤ k → f g = 0) :
    ∃ y, induced r χ 2 y ∧ y - f ∈ relDer ψ s {z | induced r χ 2 z} ∧
      (∀ g, level s g ≤ k → y g = 0) ∧
      (∀ g, GoodOrb N s g → y g ≠ 0 → ∃ u, Uni s u ∧ f (g*u) ≠ 0) := by
  obtain ⟨D,hD,hi,hcov⟩ := flag_compact K (N+N)
  obtain ⟨T,hT,ht⟩ := bad_compact hb hls D hD hi hf hl (fun g hg h => hc g hg h.le)
  obtain ⟨y,hy,hm,hspan,he⟩ := hav T hT (IndSpace r χ 2 (N+N)) (ind_right r χ 2 (N+N)) f hf hf.2.1
  change induced r χ 2 y at hy
  refine ⟨y,hy,hm,?_,?_⟩
  · intro g hg
    by_contra h
    obtain ⟨v,hv,hf',hy'⟩ := avg_witness hspan _ h
    have hn : (g*v).det ≠ 0 := fun h => hy' (hy.1 _ h)
    have heq : level s (g*v) = k :=
      le_antisymm ((level_eq (fun q j hj => profile_uni g v s q j hv hj)).le.trans hg)
        (not_lt.mp fun h => hf' (hl _ h))
    obtain ⟨p,hp,hp'⟩ := hcov _ hn
    have hp2 : IsPar 2 p := by
      refine ⟨hp.1,fun i j hij => hp.2 i j ?_⟩
      omega
    have hlev : level s (p*(g*v)) = k :=
      (level_eq fun q j _ => profile_par p (g*v) hp2 q j).trans heq
    have hnz (t : Mat K (N+N) → ℂ) (ht : induced r χ 2 t) (ht' : t (g*v) ≠ 0) :
        t (p*(g*v)) ≠ 0 := by
      intro hz
      have h₁ := ht.mult _ (p*(g*v)) hp2.inv
      rw [← mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp.1),
        one_mul,hz,mul_zero] at h₁
      exact ht' h₁
    obtain ⟨u,hu,hU,hne,a,ha,ha',ha''⟩ := ht _ hp' hlev (hnz f hf hf')
    have hmul : multiplier r χ 2 a = 1 := by
      apply Finset.prod_eq_one
      intro i _
      simp [ha',hr,(hχ i).1]
    have hq := he u hu hU (p*(g*v))
    rw [ha'',hy.mult _ _ ha,hmul,one_mul] at hq
    exact hne (mul_right_cancel₀ (hnz y hy hy') (hq.symm.trans (one_mul _).symm))
  · intro g _ hg
    obtain ⟨u,hu,h',_⟩ := avg_witness hspan _ hg
    exact ⟨u,hu,h'⟩

end Jac65
end
end


section
noncomputable section
namespace Jac65
open Matrix
variable {K : Type} [Field K] {n N s : ℕ}

lemma profile_end {g : Mat K n} (hg : g.det ≠ 0) (q j : ℕ) (hj : n ≤ j) :
    profile g q j = n - 2*q := by
  classical
  let d : Fin n → K := fun i => if 2*q ≤ i.val then 1 else 0
  have hm : masked g q j = diagonal d * g := by
    ext i l
    rw [diagonal_mul]
    simp [masked,d,show l.val < j from lt_of_lt_of_le l.isLt hj,ite_mul]
  have hr : (diagonal d * g).rank = (diagonal d).rank := by
    apply le_antisymm (rank_mul_le_left _ _)
    have h := rank_mul_le_left (diagonal d * g) (g⁻¹)
    rwa [Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg),Matrix.mul_one] at h
  rw [profile,hm,hr,rank_diagonal]
  let e : {i : Fin n // d i ≠ 0} ≃ Fin (n - 2*q) := {
    toFun := fun i => ⟨i.val.val - 2*q, by
      have h := i.2
      have hi : 2*q ≤ i.val.val := by by_contra h'; simp [d,h'] at h
      omega⟩
    invFun := fun i => ⟨⟨2*q+i.val,by omega⟩, by simp [d]⟩
    left_inv := by
      intro i
      have h := i.2
      have hi : 2*q ≤ i.val.val := by by_contra h'; simp [d,h'] at h
      exact Subtype.ext (Fin.ext (Nat.add_sub_of_le hi))
    right_inv := fun i => Fin.ext (Nat.add_sub_cancel_left _ _) }
  rw [Fintype.card_congr e,Fintype.card_fin]

lemma pv_bad {g : Mat K (N+N)} (hg : g.det ≠ 0) (hs : N ≤ s) (hs' : s ≤ N+N)
    (hb : ¬GoodOrb N s g) :
    ∃ i j : Fin (N+N), N+N-s ≤ i.val ∧ i.val+1 = j.val ∧ pivot g i ≤ pivot g j := by
  by_contra! h
  apply hb
  by_cases hN : N = 0
  · refine ⟨by omega, fun q j hj => ?_⟩
    rw [profile_end hg q j (by omega)]
    omega
  let a : Fin (N+N) := ⟨N+N-s,by omega⟩
  let b : Fin (N+N) := ⟨N+N-1,by omega⟩
  have ha : a.val = N+N-s := rfl
  have hb' : b.val = N+N-1 := rfl
  have hanti (i j : Fin (N+N)) (hi : N+N-s ≤ i.val) (hij : i.val ≤ j.val) :
      j.val + pivot g j ≤ i.val + pivot g i := by
    generalize hd : j.val - i.val = d
    induction d generalizing j with
    | zero => rw [show j=i from Fin.ext (by omega)]
    | succ d ih =>
      let k : Fin (N+N) := ⟨j.val-1,by omega⟩
      have hk : k.val = j.val-1 := rfl
      have h1 := h k j (by omega) (by omega)
      have h2 := ih k (by omega) (by omega)
      omega
  have h1 := hanti a b (by omega) (by omega)
  have h2 := pivot_lt g a
  have he : s = N := by omega
  refine ⟨he,?_⟩
  intro q j hj
  generalize hd : N+N-j = d
  induction d generalizing j with
  | zero => rw [profile_end hg q j (by omega)]; omega
  | succ d ih =>
    let i : Fin (N+N) := ⟨j,by omega⟩
    have hi : i.val = j := rfl
    have h3 := hanti a i (by omega) (by omega)
    have h4 := hanti i b (by omega) (by omega)
    have h5 := ih (j+1) (by omega) (by omega)
    have h6 := profile_step hg i q
    rw [hi] at h6
    split at h6 <;> omega

end Jac65
end
end
