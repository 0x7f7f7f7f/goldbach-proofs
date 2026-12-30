import Mathlib

noncomputable section
namespace HeckSplit
open Matrix
def deep (ℓ : ℕ) [Fact ℓ.Prime] (u : Padic ℓ) : Prop :=
    ‖u-1‖ ≤ ‖(ℓ : Padic ℓ)‖ ^ (if ℓ = 2 then 2 else 1 : ℕ)
def Main1 : Prop := (∀ (ℓ : ℕ) [Fact ℓ.Prime] (u : Padic ℓ), deep ℓ u →
    (∀ m : ℕ, 0 < m → ‖u^m-1‖ = ‖u-1‖ * ‖(m : Padic ℓ)‖) ∧
    (IsOfFinOrder u → u = 1))
def Main2 : Prop := (∀ (q : ℕ), 1 < q → ∀ n : ℕ,
    let I := Fin n; let M := Matrix I I ℂ; let V := I → ℂ;
    let c := (q : ℂ);
    ∀ X Y T : M, IsUnit X → IsUnit Y → X*Y = Y*X →
      (T+1) * (T - c • (1 : M)) = 0 → T*X*T = c • Y →
      (∀ z : ℂ, (X - z • Y).det = 0 → ‖z‖ = 1) →
      let J := T * (X - Y) + (c-1) • Y;
      let stable := fun U : Submodule ℂ V =>
        ∀ v ∈ U, X.mulVec v ∈ U ∧ Y.mulVec v ∈ U ∧ T.mulVec v ∈ U;
      J*X = Y*J ∧ J*Y = X*J ∧
      J^2 = (c • X - Y) * (c • Y - X) ∧ IsUnit J ∧
      ∀ U W : Submodule ℂ V, stable U → stable W → U < W →
        (∃ v ∈ W, T.mulVec v + v ∉ U) ∧ (∃ v ∈ W, T.mulVec v - c • v ∉ U))
def Tiny (q : ℕ) : Prop :=
    let c := (q : ℂ);
    let X := Matrix.diagonal ![c,1]; let Y := Matrix.diagonal ![1,c];
    let T := !![(-1 : ℂ),1;0,c];
    let D := if q=13 then 2 else 4; let a := (q : Padic 2);
    let A : Matrix (Fin D) (Fin D) (Padic 2) :=
      Matrix.diagonal (fun i => if i.val = 0 then a else if i.val+1 = D then a⁻¹ else 1);
    (∀ i j, ‖(A-1) i j‖ ≤ ‖(2 : Padic 2)‖^2) ∧
    deep 2 a ∧ deep 2 a⁻¹ ∧ (∀ m : ℤ, a^m = 1 → m = 0) ∧
    (T+1) * (T - c • 1) = 0 ∧ T*X*T = c • Y ∧
    ((X - c • Y).det = 0 ∧ (X - c⁻¹ • Y).det = 0 ∧ ‖c‖ ≠ 1) ∧
    (∃ v, v ≠ 0 ∧ T.mulVec v = -v ∧ X.mulVec v = c • v ∧ Y.mulVec v = v) ∧
    (¬ ∃ v, v ≠ 0 ∧ T.mulVec v = c • v ∧ X.mulVec v = v ∧ Y.mulVec v = c • v)
def Ste (q : ℕ) [Fact q.Prime] : Prop :=
    let c := (q : ℂ);
    let k := ZMod q; let V := Fin 2 → k;
    let G := Matrix.GeneralLinearGroup (Fin 2) k;
    let St := fun f : V → ℂ => f 0 = 0 ∧
      (∀ a : kˣ, ∀ v, f (a.val • v) = f v) ∧ (∑ v, f v) = 0;
    let fix := fun (f : V → ℂ) (g : G) => ∀ v, f (g.val.mulVec v) = f v;
    (∀ f, St f → (∀ g, fix f g) → f = 0) ∧
    (∃ f, St f ∧ f ≠ 0 ∧ (∀ g : G, g.val 1 0 = 0 → fix f g) ∧
      ∀ h, St h → (∀ g : G, g.val 1 0 = 0 → fix h g) → ∃ z : ℂ, h = z • f) ∧
    (∀ f, St f → f ≠ 0 → ∀ h, St h →
      h ∈ Submodule.span ℂ (Set.range fun g : G => fun v => f (g.val.mulVec v))) ∧
    (∀ f, St f → ∀ v : V, v ≠ 0 →
      (∑ w : V, @ite ℂ (v 0 * w 1 ≠ v 1 * w 0) (Classical.propDecidable _) (f w) 0) =
        -(c-1) * f v)
def Ser (q : ℕ) [Fact q.Prime] : Prop :=
    let k := ZMod q; let V := Fin 2 → k;
    let St := fun f : V → ℂ => f 0 = 0 ∧
      (∀ a : kˣ, ∀ v, f (a.val • v) = f v) ∧ (∑ v, f v) = 0;
    let R := PowerSeries k; let K := Matrix.GeneralLinearGroup (Fin 2) R;
    let W := Fin 2 → R; let r : R →+* k := PowerSeries.constantCoeff;
    let red := fun v : W => r ∘ v; let pr := fun v => red v ≠ 0;
    let fixK (F : W → ℂ) (g : K) : Prop :=
      ∃ z : ℂ, ∀ v, pr v → F (g.val.mulVec v) = F v + z;
    (∀ F : W → ℂ,
      (∀ u : Rˣ, ∀ v, pr v → F (u.val • v) = F v) →
      (∃ m : ℕ, 0 < m ∧ ∀ v w, pr v → pr w →
        (∀ i, (PowerSeries.X : R)^m ∣ v i - w i) → F v = F w) →
      ((∀ g : K, g.val.map r = 1 → fixK F g) ↔
        ∃! f, St f ∧ ∃ z : ℂ, ∀ v, pr v → F v = f (red v) + z) ∧
      ((∀ g : K, fixK F g) ↔ ∃ z, ∀ v, pr v → F v = z))

section Steinberg
variable {q : ℕ} [Fact q.Prime]
abbrev VV (q : ℕ) := Fin 2 → ZMod q
abbrev GG (q : ℕ) := Matrix.GeneralLinearGroup (Fin 2) (ZMod q)
def ST (f : VV q → ℂ) := f 0 = 0 ∧
    (∀ a : (ZMod q)ˣ, ∀ v, f (a.val • v) = f v) ∧ (∑ v, f v) = 0
def fstV (q : ℕ) : VV q := ![1,0]
def psi (q : ℕ) (v : VV q) : ℂ :=
  if v = 0 then 0 else if v 1 = 0 then (q : ℂ) else -1


theorem nzVec (v : VV q) (h : v ≠ 0) (h₁ : v 0 = 0) : v 1 ≠ 0 := by
  intro h₂
  apply h
  ext i
  fin_cases i <;> assumption

theorem moveE (v : VV q) (h : v ≠ 0) : ∃ g : GG q, g.val *ᵥ fstV q = v := by
  by_cases h₀ : v 0 = 0
  · refine ⟨GeneralLinearGroup.mkOfDetNeZero !![v 0,1;v 1,0] ?_,?_⟩
    · simp [det_fin_two,nzVec v h h₀]
    · change !![v 0,1;v 1,0] *ᵥ fstV q = v
      ext i; fin_cases i <;> simp [fstV]
  · refine ⟨GeneralLinearGroup.mkOfDetNeZero !![v 0,0;v 1,1] ?_,?_⟩
    · simp [det_fin_two,h₀]
    · change !![v 0,0;v 1,1] *ᵥ fstV q = v
      ext i; fin_cases i <;> simp [fstV]

def mv (g : GG q) : Equiv.Perm (VV q) :=
  { toFun := (g.val.mulVec)
    invFun := g.inv.mulVec
    left_inv := by intro x; rw [mulVec_mulVec, g.inv_val, one_mulVec]
    right_inv := by intro x; rw [mulVec_mulVec, g.val_inv, one_mulVec] }

theorem moveST {f : VV q → ℂ} (hf : ST f) (g : GG q) :
    ST (fun v => f (g.val *ᵥ v)) :=
  ⟨by simp [hf.1],fun a v => by simp only [mulVec_smul, hf.2.1],
    (Equiv.sum_comp (mv g) f).trans hf.2.2⟩

theorem sumConst (q : ℕ) [Fact q.Prime] (z : ℂ) :
    (∑ a : ZMod q, if a = 0 then 0 else z) = ((q:ℂ)-1)*z := by
  have e (a : ZMod q) : (if a = 0 then 0 else z) = z - (if a = 0 then z else 0) := by
    split <;> simp
  simp only [e,Finset.sum_sub_distrib]
  simp [ZMod.card, sub_mul]

theorem valZero {f : VV q → ℂ} (hf : ST f) (x : ZMod q) :
    f ![x,0] = if x = 0 then 0 else f (fstV q) := by
  split
  · subst x
    convert hf.1 using 2
    ext i; fin_cases i <;> rfl
  · rename_i hn
    rw [← hf.2.1 (Units.mk0 x hn) (fstV q)]
    congr 1
    ext i; fin_cases i <;> simp [fstV]

theorem sumChart {f : VV q → ℂ} (hf : ST f) :
    (∑ a : ZMod q, f ![a,1]) = -f (fstV q) := by
  let S := ∑ a : ZMod q, f ![a,1]
  have hh (y : ZMod q) (hy : y ≠ 0) : (∑ x : ZMod q, f ![x,y]) = S := by
    refine Fintype.sum_equiv (Equiv.mulRight₀ y hy).symm _ _ ?_
    intro x
    rw [← hf.2.1 (Units.mk0 y hy) ![_,1]]
    congr 1
    change ![x,y] = y • ![x * y⁻¹,1]
    ext i
    fin_cases i <;> simp
    rw [mul_left_comm, mul_inv_cancel₀ hy, mul_one]
  have sum2 : (∑ v, f v) = ∑ y : ZMod q, ∑ x : ZMod q, f ![x,y] := by
    rw [← Fintype.sum_prod_type' (fun y x : ZMod q => f ![x,y])]
    exact (Equiv.sum_comp ((Equiv.prodComm _ _).trans (finTwoArrowEquiv _).symm) f).symm
  have gg (y : ZMod q) : (∑ x : ZMod q, f ![x,y]) =
      (if y = 0 then ((q:ℂ)-1)*f (fstV q) else 0) + (if y = 0 then 0 else S) := by
    by_cases e : y=0
    · subst y; simp only [valZero hf, sumConst, ite_true, add_zero]
    · simp [e,hh y e]
  rw [hf.2.2] at sum2
  simp only [gg, Finset.sum_add_distrib,sumConst] at sum2
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at sum2
  have hq : (q:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Fact.out : q.Prime).ne_one)
  apply mul_left_cancel₀ hq
  change ((q:ℂ)-1)*S = _
  rw [mul_neg]
  linear_combination -sum2


def shear (a : ZMod q) : GG q :=
  GeneralLinearGroup.mkOfDetNeZero !![1,a;0,1] (by simp [det_fin_two])
theorem shear_eq (a : ZMod q) (v : VV q) :
    (shear a).val *ᵥ v = ![v 0 + a * v 1,v 1] := by
  change !![1,a;0,1] *ᵥ v = _
  simp; exact ⟨rfl,rfl⟩

theorem avgPsi {f : VV q → ℂ} (hf : ST f) (v : VV q) :
    (∑ a : ZMod q, f ((shear a).val *ᵥ v)) = f (fstV q) * psi q v := by
  by_cases hv : v = 0
  · subst v; simp [hf.1,psi]
  simp only [psi, ite_eq_right hv, shear_eq]
  split
  · rename_i h₁
    have h₀ : v 0 ≠ 0 := fun he => nzVec v hv he h₁
    simp [h₁,valZero hf,h₀,ZMod.card,mul_comm]
  · rename_i h₁
    rw [mul_neg_one, ← sumChart hf]
    refine Fintype.sum_equiv (Equiv.addLeft (v 0 * (v 1)⁻¹)) _ _ ?_
    intro x
    rw [← hf.2.1 (Units.mk0 (v 1) h₁) ![_,1]]
    congr 1
    change ![v 0+x*v 1,v 1] = v 1 • ![v 0*(v 1)⁻¹+x,1]
    ext i
    fin_cases i <;> simp
    rw [mul_add, mul_left_comm, mul_inv_cancel₀ h₁, mul_one,mul_comm (v 1)]

theorem equivMV_ne (g : GG q) (v : VV q) : g.val *ᵥ v = 0 ↔ v = 0 := by
  rw [← (mv g).injective.eq_iff (a := v) (b := 0)]
  change _ ↔ g.val *ᵥ v = g.val *ᵥ 0
  rw [mulVec_zero]

theorem psiSt (q : ℕ) [Fact q.Prime] : ST (psi q) := by
  refine ⟨by simp [psi],?_,?_⟩
  · intro a v
    simp [psi]
  · have hh : (∑ v : VV q, psi q v) = ∑ y : ZMod q, ∑ x : ZMod q, psi q ![x,y] := by
      rw [← Fintype.sum_prod_type' (fun y x : ZMod q => psi q ![x,y])]
      exact (Equiv.sum_comp ((Equiv.prodComm _ _).trans (finTwoArrowEquiv _).symm) _).symm
    have zero (x y : ZMod q) : (![x,y] : VV q) = 0 ↔ x = 0 ∧ y = 0 := by
      simp [funext_iff, Fin.forall_fin_two]
    have val (y : ZMod q) : (∑ x : ZMod q, psi q ![x,y]) =
        (if y = 0 then ((q:ℂ)-1) * q else 0) + (if y = 0 then 0 else -(q:ℂ)) := by
      by_cases hy : y = 0
      · subst y
        simp [psi,zero,sumConst]
      · simp [psi,zero,hy,ZMod.card]
    rw [hh]
    simp only [val,Finset.sum_add_distrib,sumConst]
    simp


def orbit (f : VV q → ℂ) := Submodule.span ℂ (Set.range fun g : GG q =>
  fun v : VV q => f (g.val *ᵥ v))
theorem psiMem {f : VV q → ℂ} (hf : ST f) (hne : f ≠ 0) (a : GG q) :
    (fun v => psi q (a.val *ᵥ v)) ∈ orbit f := by
  obtain ⟨v,hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨g, hg⟩ := moveE v (fun e => hv (e.symm ▸ hf.1))
  have hsum : (∑ t : ZMod q, fun v : VV q =>
      f ((g * shear t * a).val *ᵥ v)) ∈ orbit f :=
    Submodule.sum_mem _ fun t _ => Submodule.subset_span ⟨g*shear t*a,rfl⟩
  have hsmul := (orbit f).smul_mem (f v)⁻¹ hsum
  convert hsmul using 1
  funext w
  rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  have hh := avgPsi (moveST hf g) (a.val *ᵥ w)
  simp only [mulVec_mulVec,hg] at hh
  simp only [Units.val_mul,mul_assoc]
  rw [hh,← mul_assoc,inv_mul_cancel₀ hv,one_mul]

theorem chooseLine (v : VV q) (h : v ≠ 0) : ∃ g : GG q, ∀ w : VV q,
    (g.val *ᵥ w) 1 = w 0 * v 1 - w 1 * v 0 := by
  by_cases hv : v 0 = 0
  · refine ⟨GeneralLinearGroup.mkOfDetNeZero !![0,1;v 1,-v 0] ?_,?_⟩
    · simp [det_fin_two,nzVec v h hv]
    · intro w
      change (!![0,1;v 1,-v 0] *ᵥ w) 1 = _
      simp only [mulVec,dotProduct,Fin.sum_univ_two]
      change v 1 * w 0 + -v 0 * w 1 = _
      ring
  · refine ⟨GeneralLinearGroup.mkOfDetNeZero !![1,0;v 1,-v 0] ?_,?_⟩
    · simp [det_fin_two,hv]
    · intro w
      change (!![1,0;v 1,-v 0] *ᵥ w) 1 = _
      simp only [mulVec,dotProduct,Fin.sum_univ_two]
      change v 1 * w 0 + -v 0 * w 1 = _
      ring

theorem steSpan
    (calcD : ∀ {f : VV q → ℂ}, ST f → ∀ v : VV q, v ≠ 0 →
      (∑ w : VV q, @ite ℂ (v 0 * w 1 ≠ v 1 * w 0) (Classical.propDecidable _) (f w) 0) =
        -((q:ℂ)-1)*f v)
    (f : VV q → ℂ) (hf : ST f) (hne : f ≠ 0) (h : VV q → ℂ) (hh : ST h) : h ∈ orbit f := by
  classical
  let R := fun v w : VV q => if w = 0 then (0:ℂ) else
    (q:ℂ)*h v - ((q:ℂ)+1)*(@ite ℂ (w 0 * v 1 ≠ w 1 * v 0)
      (Classical.propDecidable _) (h v) 0)
  have hR (v : VV q) : R v ∈ orbit f := by
    by_cases hv : v = 0
    · subst v
      have h0 : R 0 = 0 := by ext w; simp [R,hh.1]
      rw [h0]; exact (orbit f).zero_mem
    obtain ⟨g,hg⟩ := chooseLine v hv
    convert (orbit f).smul_mem (h v) (psiMem hf hne g) using 1
    funext w
    simp only [Pi.smul_apply,smul_eq_mul,R,psi,equivMV_ne,hg,sub_eq_zero]
    by_cases hw : w = 0
    · simp [hw]
    by_cases he : w 0 * v 1 = w 1 * v 0
    · simp [hw,he,mul_comm]
    · simp [hw,he]; ring
  have hev : (∑ v, R v) = (((q:ℂ)+1)*((q:ℂ)-1)) • h := by
    funext w
    rw [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    by_cases hw : w = 0
    · simp [hw,R,hh.1]
    simp only [R,ite_eq_right hw,Finset.sum_sub_distrib,← Finset.mul_sum,hh.2.2,calcD hh w hw]
    ring
  have hq : (q:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Fact.out : q.Prime).ne_one)
  have hq' : (q:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
  have hM : (∑ v, R v) ∈ orbit f := Submodule.sum_mem _ fun v _ => hR v
  rw [hev] at hM
  simpa only [inv_smul_smul₀ (mul_ne_zero hq' hq)] using
    (orbit f).smul_mem (((q:ℂ)+1)*((q:ℂ)-1))⁻¹ hM

theorem avFixed : (∀ f : VV q → ℂ, ST f → (∀ g : GG q, ∀ v, f (g.val *ᵥ v) = f v) → f = 0) ∧
    (∃ f : VV q → ℂ, ST f ∧ f ≠ 0 ∧
      (∀ g : GG q, g.val 1 0 = 0 → ∀ v, f (g.val *ᵥ v) = f v) ∧
      ∀ h, ST h → (∀ g : GG q, g.val 1 0 = 0 → ∀ v, h (g.val *ᵥ v) = h v) →
        ∃ z : ℂ, h = z • f) := by
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  constructor
  · intro f hf hi
    have h (v : VV q) (hv : v ≠ 0) : f v = f (fstV q) := by
      obtain ⟨g,hg⟩ := moveE v hv
      exact hg ▸ hi g (fstV q)
    have hs := sumChart hf
    have ha (x : ZMod q) : f ![x,1] = f (fstV q) :=
      h _ (by simp [funext_iff, Fin.forall_fin_two])
    simp only [ha,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] at hs
    have hh : f (fstV q) = 0 := by
      apply (mul_eq_zero.mp (show ((q:ℂ)+1) * f (fstV q) = 0 by
        rw [add_mul,one_mul,hs,neg_add_cancel])).resolve_left
      exact_mod_cast Nat.succ_ne_zero q
    funext v
    by_cases hv : v = 0
    · subst v
      exact hf.1
    exact (h v hv).trans hh
  refine ⟨psi q,psiSt q,?_,?_,?_⟩
  · intro e
    have he := congrFun e (fstV q)
    simp [psi,fstV,funext_iff,Fin.forall_fin_two,hq] at he
  · intro g hg v
    have hd := ((Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit).ne_zero
    rw [det_fin_two,hg,mul_zero,sub_zero] at hd
    have hn := right_ne_zero_of_mul hd
    have he : (g.val *ᵥ v) 1 = g.val 1 1 * v 1 := by
      simp [mulVec,dotProduct,Fin.sum_univ_two,hg]
    simp only [psi,equivMV_ne,he,mul_eq_zero,hn,false_or]
  · intro h hh hi
    refine ⟨(q : ℂ)⁻¹ * h (fstV q),?_⟩
    funext v
    have he := avgPsi hh v
    have hs (a : ZMod q) := hi (shear a) (by rfl) v
    simp only [hs,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] at he
    rw [Pi.smul_apply,smul_eq_mul,mul_assoc,← he,inv_mul_cancel_left₀ hq]

theorem ocDet {f : VV q → ℂ} (hf : ST f) (v : VV q) (hv : v ≠ 0) :
    (∑ w : VV q, @ite ℂ (v 0 * w 1 ≠ v 1 * w 0) (Classical.propDecidable _) (f w) 0) =
      -((q:ℂ)-1) * f v := by
  obtain ⟨g, hg⟩ := moveE v hv
  let H (w : VV q) :=
    @ite ℂ (v 0 * w 1 ≠ v 1 * w 0) (Classical.propDecidable _) (f w) 0
  let F (w : VV q) := f (g.val *ᵥ w)
  have hF : ST F := moveST hf g
  have hdet : g.val.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit g)).ne_zero
  have he (w : VV q) :
      v 0 * (g.val *ᵥ w) 1 - v 1 * (g.val *ᵥ w) 0 = g.val.det * w 1 := by
    rw [← hg]
    simp [fstV, Matrix.mulVec_fin_two, Matrix.det_fin_two]
    ring
  have hh (w : VV q) : H (g.val *ᵥ w) = F w - (if w 1 = 0 then F w else 0) := by
    have hiff : v 0 * (g.val *ᵥ w) 1 = v 1 * (g.val *ᵥ w) 0 ↔ w 1 = 0 := by
      rw [← sub_eq_zero, he, mul_eq_zero, or_iff_right hdet]
    unfold H F
    by_cases hw : w 1 = 0
    · rw [ite_eq_right (not_not.mpr (hiff.mpr hw)), ite_eq_left hw, sub_self]
    · rw [ite_eq_left (mt hiff.mp hw), ite_eq_right hw, sub_zero]
  let G (w : VV q) := if w 1 = 0 then F w else 0
  have hsum : (∑ w, G w) = ((q:ℂ)-1) * f v := by
    have h2 : (∑ w, G w) = ∑ y : ZMod q, ∑ x : ZMod q, G ![x,y] := by
      rw [← Fintype.sum_prod_type' (fun y x : ZMod q => G ![x,y])]
      exact (Equiv.sum_comp ((Equiv.prodComm _ _).trans (finTwoArrowEquiv _).symm) G).symm
    have h3 (y : ZMod q) : (∑ x : ZMod q, G ![x,y]) =
        if y = 0 then ((q:ℂ)-1) * f v else 0 := by
      by_cases hy : y = 0
      · subst y
        have ht : F (fstV q) = f v := congrArg f hg
        simp [G, valZero hF, ht, sumConst]
      · simp [G, hy]
    rw [h2]
    simp [h3]
  calc
    (∑ w, H w) = ∑ w, H (g.val *ᵥ w) := (Equiv.sum_comp (mv g) H).symm
    _ = ∑ w, (F w - G w) := Finset.sum_congr rfl fun w _ => hh w
    _ = _ := by rw [Finset.sum_sub_distrib, hF.2.2, hsum, zero_sub, neg_mul]

end Steinberg

section avMatrix
variable {n : ℕ}

lemma avRel (c : ℂ) (hc : c ≠ 0) (X Y T : Matrix (Fin n) (Fin n) ℂ)
    (ht : (T+1) * (T - c • (1 : Matrix (Fin n) (Fin n) ℂ)) = 0) (hx : T*X*T = c • Y) :
    T*T = (c-1) • T + c • (1 : Matrix (Fin n) (Fin n) ℂ) ∧
    T*X = Y*T - (c-1) • Y ∧ T*Y = X*T + (c-1) • Y := by
  have h : T*T = (c-1) • T + c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [add_mul, mul_sub, mul_smul_comm, mul_one, one_mul] at ht
    rw [sub_smul,one_smul,sub_add_eq_add_sub]
    exact sub_eq_zero.mp (by rw [← ht]; abel)
  refine ⟨h,?_,?_⟩
  · apply (smul_right_inj hc).mp
    calc
      c • (T*X) = T*X*(T*T - (c-1) • T) := by
        rw [h,add_sub_cancel_left,mul_smul_comm,mul_one]
      _ = _ := by
        rw [mul_sub, ← mul_assoc, hx, mul_smul_comm, hx, smul_mul_assoc]
        module
  · apply (smul_right_inj hc).mp
    calc
      c • (T*Y) = (T*T*X)*T := by rw [mul_assoc T T X, mul_assoc, hx, mul_smul_comm]
      _ = _ := by
        rw [h, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, add_mul, smul_mul_assoc,
          smul_mul_assoc, hx]
        module

lemma avSquare (c : ℂ) (X Y T J : Matrix (Fin n) (Fin n) ℂ) (hc : X*Y = Y*X)
    (h : T*T = (c-1) • T + c • (1 : Matrix (Fin n) (Fin n) ℂ))
    (hx : T*X = Y*T - (c-1) • Y) (hy : T*Y = X*T + (c-1) • Y)
    (hj : J = T*(X-Y) + (c-1) • Y) :
    J*X = Y*J ∧ J*Y = X*J ∧ J^2 = (c • X - Y) * (c • Y - X) ∧
    J = T*X-X*T := by
  have j1 : J = T*X-X*T := by rw [hj,mul_sub,hy]; abel
  have j2 : J = (Y-X)*T-(c-1) • Y := by rw [j1,hx,sub_mul]; abel
  have jx : J*X = Y*J := by
    have e : (X-Y)*X = X*(X-Y) := by rw [sub_mul,mul_sub,hc]
    rw [hj,add_mul,mul_assoc,e,← mul_assoc,hx,sub_mul,mul_add,← mul_assoc,
      smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_sub Y X Y]
    module
  have jy : J*Y = X*J := by
    have e : (X-Y)*Y = Y*(X-Y) := by rw [sub_mul,mul_sub,hc]
    rw [hj,add_mul,mul_assoc,e,← mul_assoc,hy,add_mul,mul_add,← mul_assoc,
      smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_sub Y X Y,hc]
    module
  have jt : J*T = c • (Y-X) - (c-1) • (X*T) := by
    rw [j2,sub_mul,mul_assoc,h,mul_add,mul_smul_comm,mul_smul_comm,mul_one,smul_mul_assoc,
      sub_mul]
    module
  refine ⟨jx,jy,?_,j1⟩
  calc
    J^2 = J*(T*(X-Y) + (c-1) • Y) := by rw [← hj,pow_two]
    _ = c • ((Y-X)*(X-Y)) + ((c-1)^2) • (X*Y) := by
      rw [mul_add,← mul_assoc,jt,sub_mul,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
        jy,hj,mul_add,mul_smul_comm,mul_assoc]
      module
    _ = _ := by
      simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,hc]
      module

lemma avExclude (X T J : Matrix (Fin n) (Fin n) ℂ) (hj : J = T*X-X*T) (hu : IsUnit J)
    (U W : Submodule ℂ (Fin n → ℂ)) (h : U < W)
    (hU : ∀ v ∈ U, X.mulVec v ∈ U) (hW : ∀ v ∈ W, X.mulVec v ∈ W) (z : ℂ) :
    ∃ v ∈ W, T.mulVec v - z • v ∉ U := by
  by_contra! hb
  have he (v : Fin n → ℂ) (hv : v ∈ W) : J.mulVec v ∈ U := by
    have e := U.sub_mem (hb _ (hW v hv)) (hU _ (hb _ hv))
    rw [mulVec_sub,mulVec_smul,sub_sub_sub_cancel_right,mulVec_mulVec,mulVec_mulVec] at e
    rwa [hj,sub_mulVec]
  let g := (J.mulVecLin.comp W.subtype).codRestrict U (fun v => he v.val v.property)
  have hg : Function.Injective g := fun _ _ e =>
    Subtype.ext (Matrix.mulVec_injective_of_isUnit hu (congrArg Subtype.val e))
  exact (Submodule.finrank_lt_finrank_of_lt h).not_ge
    (LinearMap.finrank_le_finrank_of_injective hg)

theorem avMain : Main2 := by
  intro q hq n I M V c X Y T _ _ hxy ht hx hnorm J stable
  have hc : c ≠ 0 := by
    change (q : ℂ) ≠ 0
    exact_mod_cast (by omega : q ≠ 0)
  have hcn : ‖c‖ ≠ 1 := by
    change ‖(q : ℂ)‖ ≠ 1
    rw [Complex.norm_natCast]
    exact_mod_cast hq.ne'
  obtain ⟨h,h1,h2⟩ := avRel c hc X Y T ht hx
  obtain ⟨jx,jy,js,jd⟩ := avSquare c X Y T J hxy h h1 h2 rfl
  have hu : IsUnit J := by
    apply (isUnit_pow_iff (by decide : 2 ≠ 0)).mp
    rw [js]
    apply IsUnit.mul
    · rw [show c • X - Y = c • (X-c⁻¹ • Y) by rw [smul_sub,smul_inv_smul₀ hc],
        Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_smul]
      apply mul_ne_zero (pow_ne_zero _ hc)
      intro he
      have hy := hnorm c⁻¹ he
      rw [norm_inv,inv_eq_one] at hy
      exact hcn hy
    · rw [← neg_sub]
      exact IsUnit.neg ((Matrix.isUnit_iff_isUnit_det _).mpr
        (isUnit_iff_ne_zero.mpr (mt (hnorm c) hcn)))
  refine ⟨jx,jy,js,hu,?_⟩
  intro U W hU hW hlt
  have e := avExclude X T J jd hu U W hlt
    (fun v hv => (hU v hv).1) (fun v hv => (hW v hv).1)
  refine ⟨?_,e c⟩
  simpa only [neg_smul,one_smul,sub_neg_eq_add] using e (-1)

end avMatrix

section

variable {k : Type} [Field k]
abbrev ocV (k : Type) := Fin 2 → k
abbrev ocW (k : Type) := Fin 2 → PowerSeries k
abbrev ocG (k : Type) [Field k] := Matrix.GeneralLinearGroup (Fin 2) (PowerSeries k)

def ocRed (v : ocW k) : ocV k := PowerSeries.constantCoeff ∘ v

def ocLift (a : ocV k) : ocW k := PowerSeries.C ∘ a

theorem ocLiftRed (a : ocV k) : ocRed (ocLift a) = a := by
  funext i
  exact PowerSeries.constantCoeff_C _

theorem ocComp (a b : ocV k) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ x : ocV k, x ≠ 0 ∧ a 0 * x 1 - x 0 * a 1 ≠ 0 ∧ b 0 * x 1 - x 0 * b 1 ≠ 0 := by
  have h₀ : (![1,0] : ocV k) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have h₁ : (![0,1] : ocV k) ≠ 0 := fun h => one_ne_zero (congrFun h 1)
  have h₂ : (![1,1] : ocV k) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hne (v : ocV k) (hv : v ≠ 0) (h0 : v 0 = 0) : v 1 ≠ 0 := by
    intro h1
    apply hv
    funext i
    fin_cases i
    · exact h0
    · exact h1
  by_cases ha0 : a 0 = 0
  · have ha1 := hne a ha ha0
    by_cases hb1 : b 1 = 0
    · have hb0 : b 0 ≠ 0 := fun h => hne b hb h hb1
      exact ⟨![1,1], h₂, by simp [ha0, ha1], by simp [hb0, hb1]⟩
    · exact ⟨![1,0], h₀, by simp [ha1], by simp [hb1]⟩
  · by_cases hb0 : b 0 = 0
    · have hb1 := hne b hb hb0
      by_cases ha1 : a 1 = 0
      · exact ⟨![1,1], h₂, by simp [ha0, ha1], by simp [hb0, hb1]⟩
      · exact ⟨![1,0], h₀, by simp [ha1], by simp [hb1]⟩
    · exact ⟨![0,1], h₁, by simp [ha0], by simp [hb0]⟩

def ocCols (v w : ocW k) : Matrix (Fin 2) (Fin 2) (PowerSeries k) :=
  Matrix.of fun i j => if j = 0 then v i else w i

theorem ocColsUnit (v : ocW k) (x : ocV k)
    (h : ocRed v 0 * x 1 - x 0 * ocRed v 1 ≠ 0) : IsUnit (ocCols v (ocLift x)) := by
  rw [Matrix.isUnit_iff_isUnit_det, PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
  simpa [ocCols, det_fin_two, ocLift, ocRed] using h

theorem ocBridge (v w : ocW k) (hv : ocRed v ≠ 0) (hw : ocRed w ≠ 0) :
    ∃ (g : ocG k) (u : ocW k), ocRed u ≠ 0 ∧ g.val.mulVec u = u ∧
      g.val.mulVec v = w ∧ (ocRed v = ocRed w → g.val.map PowerSeries.constantCoeff = 1) := by
  obtain ⟨x, hx, ha, hb⟩ := ocComp _ _ hv hw
  let u := ocLift x
  have hu : ocRed u ≠ 0 := by rwa [show ocRed u = x from ocLiftRed x]
  have hA : IsUnit (ocCols v u) := ocColsUnit v x ha
  have hB : IsUnit (ocCols w u) := ocColsUnit w x hb
  let g : ocG k := hB.unit * hA.unit⁻¹
  have hg : g.val * ocCols v u = ocCols w u := by
    change hB.unit.val * (hA.unit⁻¹).val * hA.unit.val = hB.unit.val
    rw [mul_assoc, Units.inv_mul, mul_one]
  refine ⟨g, u, hu, ?_, ?_, ?_⟩
  · funext i
    have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) (PowerSeries k) => M i 1) hg
    simpa [mulVec, dotProduct, Matrix.mul_apply, ocCols] using he
  · funext i
    have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) (PowerSeries k) => M i 0) hg
    simpa [mulVec, dotProduct, Matrix.mul_apply, ocCols] using he
  · intro he
    let r := (PowerSeries.constantCoeff (R := k)).mapMatrix (m := Fin 2)
    have hr : r (ocCols v u) = r (ocCols w u) := by
      ext i j
      have hh : PowerSeries.constantCoeff (v i) = PowerSeries.constantCoeff (w i) := congrFun he i
      by_cases h : j = 0
      · simp [r, ocCols, h, hh]
      · simp [r, ocCols, h]
    change r g.val = 1
    apply (hA.map r).mul_right_cancel
    rw [← map_mul, hg, one_mul, hr]

theorem ocRedMul (g : ocG k) (v : ocW k) :
    ocRed (g.val.mulVec v) = (g.val.map PowerSeries.constantCoeff).mulVec (ocRed v) := by
  funext i
  exact RingHom.map_mulVec _ _ _ i

theorem ocPr (g : ocG k) (v : ocW k) (hv : ocRed v ≠ 0) : ocRed (g.val.mulVec v) ≠ 0 := by
  rw [ocRedMul]
  have hu : IsUnit (g.val.map PowerSeries.constantCoeff) :=
    (Units.isUnit g).map (PowerSeries.constantCoeff (R := k)).mapMatrix
  intro h
  exact hv (Matrix.mulVec_injective_of_isUnit hu (h.trans (Matrix.mulVec_zero _).symm))

theorem ocEq (F : ocW k → ℂ) (v w : ocW k) (hv : ocRed v ≠ 0) (hw : ocRed w ≠ 0)
    (hf : ∀ g : ocG k, (ocRed v = ocRed w → g.val.map PowerSeries.constantCoeff = 1) →
      ∃ z : ℂ, ∀ y, ocRed y ≠ 0 → F (g.val.mulVec y) = F y + z) :
    F v = F w := by
  obtain ⟨g, u, hu, hgu, hgv, hgr⟩ := ocBridge v w hv hw
  obtain ⟨z, hz⟩ := hf g hgr
  have hh := hz u hu
  rw [hgu] at hh
  have h0 : z = 0 := add_left_cancel (hh.symm.trans (add_zero _).symm)
  simpa only [hgv, h0, add_zero] using (hz v hv).symm

theorem ocNormalize [Fintype k] [DecidableEq k] (H : ocV k → ℂ)
    (hH : ∀ a : kˣ, ∀ v, H (a.val • v) = H v) :
    ∃! f : ocV k → ℂ, (f 0 = 0 ∧ (∀ a : kˣ, ∀ v, f (a.val • v) = f v) ∧ (∑ v, f v) = 0) ∧
      ∃ z : ℂ, ∀ v, v ≠ 0 → H v = f v + z := by
  let A : Finset (ocV k) := Finset.univ.erase 0
  have hA (v : ocV k) : v ∈ A ↔ v ≠ 0 := by simp [A]
  have hpos : A.Nonempty := ⟨1, (hA 1).mpr one_ne_zero⟩
  have hne : (A.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.card_pos.ne'
  let z := (∑ v ∈ A, H v) / A.card
  let f (v : ocV k) := if v = 0 then (0 : ℂ) else H v - z
  have h0 : f 0 = 0 := by simp [f]
  have hval (v : ocV k) (hv : v ≠ 0) : f v = H v - z := by simp [f, hv]
  refine ⟨f, ⟨⟨h0, ?_, ?_⟩, z, fun v hv => by rw [hval v hv, sub_add_cancel]⟩, ?_⟩
  · intro a v
    simp [f, hH, a.ne_zero]
  · rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0), h0, zero_add]
    change (∑ v ∈ A, f v) = 0
    rw [Finset.sum_congr rfl (show ∀ v ∈ A, f v = H v - z from fun v hv =>
      hval _ ((hA _).mp hv)), Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    unfold z
    rw [mul_div_cancel₀ _ hne, sub_self]
  · rintro g ⟨⟨hg0, _, hsum⟩, z', hz'⟩
    have hz : z = z' := by
      have hag : (∑ v ∈ A, g v) = 0 := by
        simp [A, Finset.sum_erase_eq_sub (Finset.mem_univ (0 : ocV k)), hg0, hsum]
      apply (div_eq_iff hne).mpr
      rw [Finset.sum_congr rfl (show ∀ v ∈ A, H v = g v + z' from fun v hv =>
        hz' _ ((hA _).mp hv)), Finset.sum_add_distrib, hag, zero_add, Finset.sum_const,
        nsmul_eq_mul, mul_comm]
    funext v
    by_cases h : v = 0
    · rw [h, hg0, h0]
    · rw [hval v h, hz' v h, hz, add_sub_cancel_right]

theorem ocSer (q : ℕ) [Fact q.Prime] : Ser q := by
  unfold Ser
  intro k V St R K W r red pr fixK F hu _
  have hl (a : V) (ha : a ≠ 0) : pr (ocLift a) := by
    change ocRed (ocLift a) ≠ 0
    rwa [ocLiftRed]
  have hred (v : W) : ocRed v = red v := rfl
  constructor
  · constructor
    · intro h
      let H (a : V) := F (ocLift a)
      have hH (a : kˣ) (v : V) : H (a.val • v) = H v := by
        by_cases hv : v = 0
        · rw [hv, smul_zero]
        let b := Units.map (PowerSeries.C (R := k)).toMonoidHom a
        have he : ocLift (a.val • v) = b.val • ocLift v := by
          funext i
          exact map_mul PowerSeries.C _ _
        unfold H
        rw [he, hu b _ (hl v hv)]
      have hf (v : W) (hv : pr v) : F v = H (red v) := by
        apply ocEq F v (ocLift (red v)) hv (hl _ hv)
        exact fun g hg => h g (hg (by rw [ocLiftRed, hred]))
      obtain ⟨f, ⟨hst, z, hz⟩, huniq⟩ := ocNormalize H hH
      refine ⟨f, ⟨hst, z, fun v hv => (hf v hv).trans (hz _ hv)⟩, ?_⟩
      rintro g ⟨hg, z', hz'⟩
      refine huniq g ⟨hg, z', ?_⟩
      intro v hv
      have he : red (ocLift v) = v := ocLiftRed v
      exact (hz' (ocLift v) (hl v hv)).trans (by rw [he])
    · rintro ⟨f, ⟨_, z, hz⟩, _⟩ g hg
      refine ⟨0, fun v hv => ?_⟩
      have he : red (g.val.mulVec v) = red v := by
        change ocRed (g.val.mulVec v) = ocRed v
        rw [ocRedMul, show g.val.map PowerSeries.constantCoeff = 1 from hg, Matrix.one_mulVec]
      rw [hz _ (ocPr g v hv), he, hz v hv, add_zero]
  · constructor
    · intro h
      let v : V := 1
      have hv : pr (ocLift v) := hl v one_ne_zero
      exact ⟨F (ocLift v), fun w hw => ocEq F w (ocLift v) hw hv (fun g _ => h g)⟩
    · rintro ⟨z, hz⟩ g
      refine ⟨0, fun v hv => ?_⟩
      rw [hz _ (ocPr g v hv), hz _ hv, add_zero]

end

section
variable {p : ℕ} [Fact p.Prime]

theorem wsTaylor (X : Padic p) (hx : ‖X‖ ≤ 1) (m : ℕ) :
    ∃ Y : Padic p, ‖Y‖ ≤ 1 ∧
      (1 + X)^m = 1 + X * ((m : Padic p) + X * (m.choose 2 + X * Y)) := by
  induction m with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨Y,hy,hY⟩ := ih
    refine ⟨m.choose 2 + (Y + X*Y),?_,?_⟩
    · apply (IsUltrametricDist.norm_add_le_max _ _).trans
      refine max_le (IsUltrametricDist.norm_natCast_le_one _ _) ?_
      apply (IsUltrametricDist.norm_add_le_max _ _).trans
      rw [norm_mul]
      exact max_le hy ((mul_le_of_le_one_right (norm_nonneg _) hy).trans hx)
    · rw [pow_succ,hY,show (m+1).choose 2 = m + m.choose 2 by
         rw [Nat.choose_succ_succ m 1,Nat.choose_one_right]]
      push_cast
      ring

theorem wsStep (u : Padic p) (hu : deep p u) (m : ℕ) (h : ¬ p ∣ m ∨ m = p) :
    ‖u^m-1‖ = ‖u-1‖ * ‖(m : Padic p)‖ := by
  have hp : p.Prime := Fact.out
  have hp1 : ‖(p : Padic p)‖ < 1 := Padic.norm_p_lt_one
  have hp0 : 0 < ‖(p : Padic p)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  let X := u - 1
  have hsq : ‖(p : Padic p)‖ ^ 2 < ‖(p : Padic p)‖ := by
    rw [sq]
    exact mul_lt_of_lt_one_right hp0 hp1
  have hxp : ‖X‖ ≤ ‖(p : Padic p)‖ := by
    apply hu.trans
    split
    · exact hsq.le
    · exact (pow_one _).le
  have hx := hxp.trans_lt hp1
  obtain ⟨Y,hy,hY⟩ := wsTaylor X hx.le m
  have he : u^m - 1 = X * ((m : Padic p) + X * (m.choose 2 + X * Y)) := by
    rwa [show 1+X = u by unfold X; ring,← sub_eq_iff_eq_add'] at hY
  let Z : Padic p := m.choose 2 + X * Y
  have hxy : ‖X*Y‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans_lt hx
  have hz : ‖Z‖ ≤ 1 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (IsUltrametricDist.norm_natCast_le_one _ _) hxy.le)
  have herr : ‖X * Z‖ < ‖(m : Padic p)‖ := by
    rw [norm_mul]
    have hb := mul_le_of_le_one_right (norm_nonneg X) hz
    rcases h with h|heq
    · rw [Padic.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr h)]
      exact hb.trans_lt hx
    · subst m
      by_cases ht : p = 2
      · apply hb.trans_lt
        apply hu.trans_lt
        rw [ite_eq_left ht]
        exact hsq
      · have h2 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm ht)
        have hlt : ‖Z‖ < 1 := (IsUltrametricDist.norm_add_le_max _ _).trans_lt
          (max_lt (Padic.norm_natCast_lt_one_iff.mpr (hp.dvd_choose_self (by decide) h2)) hxy)
        exact (mul_le_mul_of_nonneg_right hxp (norm_nonneg _)).trans_lt
          (mul_lt_of_lt_one_right hp0 hlt)
  rw [he,norm_mul,IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm herr.ne',max_eq_left herr.le]

theorem wsMain : Main1 := by
  intro ℓ inst u hu
  have hp : ℓ.Prime := Fact.out
  have hh : ∀ m : ℕ, 0 < m → ‖u^m-1‖ = ‖u-1‖ * ‖(m : Padic ℓ)‖ := by
    intro m hm
    induction m using Nat.strong_induction_on generalizing u with
    | ind m ih =>
      by_cases hv : ℓ ∣ m
      · obtain ⟨k,rfl⟩ := hv
        have hk : k ≠ 0 := (mul_ne_zero_iff.mp hm.ne').2
        have hlt : k < ℓ*k := by
          simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero hk)
        have hs := wsStep u hu ℓ (Or.inr rfl)
        have hpow : deep ℓ (u^ℓ) := by
          unfold deep
          rw [hs]
          exact (mul_le_of_le_one_right (norm_nonneg _) Padic.norm_p_lt_one.le).trans hu
        rw [pow_mul,ih k hlt _ hpow (Nat.pos_of_ne_zero hk),hs,Nat.cast_mul,norm_mul,mul_assoc]
      · exact wsStep u hu m (Or.inl hv)
  refine ⟨hh,?_⟩
  intro hf
  obtain ⟨m,hm,he⟩ := hf.exists_pow_eq_one
  have hh' := hh m hm
  rw [he,sub_self,norm_zero] at hh'
  exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hh'.symm).resolve_right
    (norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr hm.ne'))))

end

theorem wsTiny (q : ℕ) (h : q = 13 ∨ q = 17) : Tiny q := by
  unfold Tiny
  intro c X Y T D a A
  have ha : ‖a‖ = 1 := by
    apply Padic.norm_natCast_eq_one_iff.mpr
    rcases h with rfl|rfl <;> decide
  have ha' : a ≠ 1 := by
    unfold a
    rcases h with rfl|rfl <;> norm_num
  have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)
  have hc : c ≠ 1 := by
    unfold c
    rcases h with rfl|rfl <;> norm_num
  have hc0 : c ≠ 0 := by
    unfold c
    rcases h with rfl|rfl <;> norm_num
  have hda : deep 2 a := by
    have he : ∃ t : ℕ, a-1 = (2 : Padic 2)^2 * (t : Padic 2) := by
      unfold a
      rcases h with rfl|rfl
      · exact ⟨3,by norm_num⟩
      · exact ⟨4,by norm_num⟩
    obtain ⟨t,ht⟩ := he
    change ‖a-1‖ ≤ ‖(2:Padic 2)‖ ^ 2
    rw [ht,norm_mul,norm_pow]
    exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one _ _)
  have hdi : deep 2 a⁻¹ := by
    unfold deep
    rw [show a⁻¹ - 1 = (1-a) * a⁻¹ by rw [sub_mul,one_mul,mul_inv_cancel₀ ha0],
      norm_mul,norm_sub_rev,norm_inv,ha,inv_one,mul_one]
    exact hda
  refine ⟨?_,hda,hdi,?_,?_,?_,⟨?_,?_,?_⟩,?_,?_⟩
  · intro i j
    by_cases hij : i = j
    · subst j
      rw [Matrix.sub_apply, Matrix.one_apply_eq]
      unfold A
      rw [Matrix.diagonal_apply_eq]
      split
      · exact hda
      · split
        · exact hdi
        · rw [sub_self,norm_zero]
          positivity
    · unfold A
      rw [Matrix.sub_apply,Matrix.diagonal_apply_ne _ hij,Matrix.one_apply_ne hij,
        sub_zero,norm_zero]
      positivity
  · intro m hm
    by_contra hn
    exact ha' ((wsMain 2 a hda).2 (isOfFinOrder_iff_zpow_eq_one.mpr ⟨m,hn,hm⟩))
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [T,Matrix.mul_apply,Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [T,X,Y,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  · simp [X,Y,Matrix.det_fin_two]
  · simp [X,Y,Matrix.det_fin_two,inv_mul_cancel₀ hc0]
  · unfold c
    rw [Complex.norm_natCast]
    rcases h with rfl|rfl <;> norm_num
  · refine ⟨![1,0],?_,?_,?_,?_⟩
    · intro hv
      have h0 := congrFun hv 0
      simp at h0
    · ext i
      fin_cases i <;> simp [T,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    · ext i
      fin_cases i <;> simp [X,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    · ext i
      fin_cases i <;> simp [Y,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  · rintro ⟨v,hv,ht,hx,_⟩
    have h0 := congrFun hx 0
    simp [X,Matrix.mulVec,dotProduct,Fin.sum_univ_two] at h0
    have hz : v 0 = 0 := by
      apply (mul_eq_zero.mp (show (c-1)*v 0 = 0 by rw [sub_mul,one_mul,h0,sub_self])).resolve_left
      exact sub_ne_zero.mpr hc
    have h1 := congrFun ht 0
    simp [T,Matrix.mulVec,dotProduct,Fin.sum_univ_two,hz] at h1
    apply hv
    ext i
    fin_cases i <;> simp [hz,h1]

end HeckSplit
end

theorem Conjectures.Liuxiv.PureHeckeSignExclusion : (let deep (ℓ : ℕ) [Fact ℓ.Prime] (u : Padic ℓ) : Prop :=
    ‖u-1‖ ≤ ‖(ℓ : Padic ℓ)‖ ^ (if ℓ = 2 then 2 else 1 : ℕ);
  (∀ (ℓ : ℕ) [Fact ℓ.Prime] (u : Padic ℓ), deep ℓ u →
    (∀ m : ℕ, 0 < m → ‖u^m-1‖ = ‖u-1‖ * ‖(m : Padic ℓ)‖) ∧
    (IsOfFinOrder u → u = 1)) ∧
  (∀ (q : ℕ), 1 < q → ∀ n : ℕ,
    let I := Fin n; let M := Matrix I I ℂ; let V := I → ℂ;
    let c := (q : ℂ);
    ∀ X Y T : M, IsUnit X → IsUnit Y → X*Y = Y*X →
      (T+1) * (T - c • (1 : M)) = 0 → T*X*T = c • Y →
      (∀ z : ℂ, (X - z • Y).det = 0 → ‖z‖ = 1) →
      let J := T * (X - Y) + (c-1) • Y;
      let stable := fun U : Submodule ℂ V =>
        ∀ v ∈ U, X.mulVec v ∈ U ∧ Y.mulVec v ∈ U ∧ T.mulVec v ∈ U;
      J*X = Y*J ∧ J*Y = X*J ∧
      J^2 = (c • X - Y) * (c • Y - X) ∧ IsUnit J ∧
      ∀ U W : Submodule ℂ V, stable U → stable W → U < W →
        (∃ v ∈ W, T.mulVec v + v ∉ U) ∧ (∃ v ∈ W, T.mulVec v - c • v ∉ U)) ∧
  (∀ (q : ℕ) [Fact q.Prime], (q=13 ∨ q=17) →
    let c := (q : ℂ);
    let X := Matrix.diagonal ![c,1]; let Y := Matrix.diagonal ![1,c];
    let T := !![(-1 : ℂ),1;0,c];
    let D := if q=13 then 2 else 4; let a := (q : Padic 2);
    let A : Matrix (Fin D) (Fin D) (Padic 2) :=
      Matrix.diagonal (fun i => if i.val = 0 then a else if i.val+1 = D then a⁻¹ else 1);
    (∀ i j, ‖(A-1) i j‖ ≤ ‖(2 : Padic 2)‖^2) ∧
    deep 2 a ∧ deep 2 a⁻¹ ∧ (∀ m : ℤ, a^m = 1 → m = 0) ∧
    (T+1) * (T - c • 1) = 0 ∧ T*X*T = c • Y ∧
    ((X - c • Y).det = 0 ∧ (X - c⁻¹ • Y).det = 0 ∧ ‖c‖ ≠ 1) ∧
    (∃ v, v ≠ 0 ∧ T.mulVec v = -v ∧ X.mulVec v = c • v ∧ Y.mulVec v = v) ∧
    (¬ ∃ v, v ≠ 0 ∧ T.mulVec v = c • v ∧ X.mulVec v = v ∧ Y.mulVec v = c • v) ∧
    let k := ZMod q; let V := Fin 2 → k;
    let G := Matrix.GeneralLinearGroup (Fin 2) k;
    let St := fun f : V → ℂ => f 0 = 0 ∧
      (∀ a : kˣ, ∀ v, f (a.val • v) = f v) ∧ (∑ v, f v) = 0;
    let fix := fun (f : V → ℂ) (g : G) => ∀ v, f (g.val.mulVec v) = f v;
    (∀ f, St f → (∀ g, fix f g) → f = 0) ∧
    (∃ f, St f ∧ f ≠ 0 ∧ (∀ g : G, g.val 1 0 = 0 → fix f g) ∧
      ∀ h, St h → (∀ g : G, g.val 1 0 = 0 → fix h g) → ∃ z : ℂ, h = z • f) ∧
    (∀ f, St f → f ≠ 0 → ∀ h, St h →
      h ∈ Submodule.span ℂ (Set.range fun g : G => fun v => f (g.val.mulVec v))) ∧
    (∀ f, St f → ∀ v : V, v ≠ 0 →
      (∑ w : V, @ite ℂ (v 0 * w 1 ≠ v 1 * w 0) (Classical.propDecidable _) (f w) 0) =
        -(c-1) * f v) ∧
    let R := PowerSeries k; let K := Matrix.GeneralLinearGroup (Fin 2) R;
    let W := Fin 2 → R; let r : R →+* k := PowerSeries.constantCoeff;
    let red := fun v : W => r ∘ v; let pr := fun v => red v ≠ 0;
    let fixK (F : W → ℂ) (g : K) : Prop :=
      ∃ z : ℂ, ∀ v, pr v → F (g.val.mulVec v) = F v + z;
    (∀ F : W → ℂ,
      (∀ u : Rˣ, ∀ v, pr v → F (u.val • v) = F v) →
      (∃ m : ℕ, 0 < m ∧ ∀ v w, pr v → pr w →
        (∀ i, (PowerSeries.X : R)^m ∣ v i - w i) → F v = F w) →
      ((∀ g : K, g.val.map r = 1 → fixK F g) ↔
        ∃! f, St f ∧ ∃ z : ℂ, ∀ v, pr v → F v = f (red v) + z) ∧
      ((∀ g : K, fixK F g) ↔ ∃ z, ∀ v, pr v → F v = z)))) := by
  intro deep
  refine ⟨HeckSplit.wsMain,HeckSplit.avMain,?_⟩
  intro q _ h c X Y T D a A
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := HeckSplit.wsTiny q h
  refine ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,?_⟩
  intro k V G St fix
  obtain ⟨h₁,h₂⟩ := HeckSplit.avFixed (q := q)
  exact ⟨h₁,h₂,HeckSplit.steSpan (fun hf => HeckSplit.ocDet hf),
    fun _ hf => HeckSplit.ocDet hf,HeckSplit.ocSer q⟩
