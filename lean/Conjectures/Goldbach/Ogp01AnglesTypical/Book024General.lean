import Conjectures.Goldbach.Ogp01AnglesTypical.Book003Local
import Conjectures.Goldbach.Ogp01AnglesTypical.Book011Series
import Conjectures.Goldbach.Ogp01AnglesTypical.Book017Hecke
import Conjectures.Goldbach.Ogp01AnglesTypical.Book023Adjoint
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- General.Law
section
namespace GLPrime.BaseGeneralLaw
alias mul_inv_revBase := mul_inv_rev
end GLPrime.BaseGeneralLaw
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero Q] [NeZero M]
open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open ModularGroup (T S)
open DM (reduce trans trans_iff trans_eq)
variable {ξ : DirichletCharacter ℂ N} {G H : SL} {f g : ℍ → ℂ}
  {c d₀ a₀ j₀ : ℤ}
open ModularForm
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
def Law (M k : ℕ) (ξ : DirichletCharacter ℂ N) (f : ℍ → ℂ) :=
  ∀ G : SL, label M G = 1 → (N:ℤ) ∣ G 1 0 → f ∣[(k:ℤ)] G = ξ (G 1 1) • f
omit [NeZero M] in
lemma Law.compare (hf : Law M k ξ f) (he : label M G = label M H)
    (hg : (N:ℤ) ∣ G 1 0) (hh : (N:ℤ) ∣ H 1 0) (hd : (H 1 1:ZMod N) = 1) :
    f ∣[(k:ℤ)] G = ξ (G 1 1) • (f ∣[(k:ℤ)] H) := by
  have h₁ : label M (G*H⁻¹) = 1 := by rw [map_mul,he,map_inv,mul_inv_cancel]
  have h₂ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hg
  have h₃ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hh
  have h₄ : (H 0 0:ZMod N) = 1 := by
    have h := congrArg (fun x : ℤ => (x : ZMod N)) (sl2_det_coordinates H)
    simpa only [Int.cast_sub,Int.cast_mul,h₃,hd,mul_one,mul_zero,sub_zero,Int.cast_one] using h
  have h₅ : (N:ℤ) ∣ (G*H⁻¹) 1 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [Matrix.mul_apply,Fin.sum_univ_two,SpecialLinearGroup.SL2_inv_expl,h₂,h₃]
  have h₆ : ((G*H⁻¹) 1 1:ZMod N) = G 1 1 := by
    simp [Matrix.mul_apply,Fin.sum_univ_two,SpecialLinearGroup.SL2_inv_expl,h₂,h₄]
  have heq := congrArg (fun w : ℍ → ℂ => w ∣[(k:ℤ)] H) (hf _ h₁ h₅)
  simpa only [← SlashAction.slash_mul,inv_mul_cancel_right,h₆,SL_smul_slash] using heq
def rep (h : N.Coprime M) (k : ℕ) (f : ℍ → ℂ) (A : Label M) :=
  f ∣[(k:ℤ)] (pick h A)⁻¹
omit [NeZero M] in
lemma Law.rep_slash (hf : Law M k ξ f) (h : N.Coprime M) (A : Label M)
    (hg : (N:ℤ) ∣ G 1 0) :
    rep h k f A ∣[(k:ℤ)] G = ξ (G 1 1) • rep h k f (label M G⁻¹ * A) := by
  let X := (pick h A)⁻¹
  let Y := (pick h (label M G⁻¹ * A))⁻¹
  have hX : label N X = 1 := by unfold X;rw [map_inv,(pick_spec h _).1,inv_one]
  have hY : label N Y = 1 := by unfold Y;rw [map_inv,(pick_spec h _).1,inv_one]
  have he : label M (X*G) = label M Y := by
    unfold X Y
    rw [map_mul,map_inv,map_inv,(pick_spec h _).2,(pick_spec h _).2,map_inv,GLPrime.BaseGeneralLaw.mul_inv_revBase,inv_inv]
  have hXG : label N (X*G) = label N G := by rw [map_mul,hX,one_mul]
  have h₁ (i j : Fin 2) : ((X*G) i j:ZMod N) = G i j :=
    congrArg (fun l : Label N => l.val i j) hXG
  have h₂ : (N:ℤ) ∣ (X*G) 1 0 := by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,h₁,
    ZMod.intCast_zmod_eq_zero_iff_dvd];exact hg
  obtain ⟨hh,hd⟩ := DM.lower_zero _ hY
  rw [rep,← SlashAction.slash_mul]
  change (f ∣[(k:ℤ)] (X*G)) = _
  rw [hf.compare he h₂ hh hd,h₁]
  rfl
omit [NeZero M] in
lemma Law.at_rep (hf : Law M k ξ f) (h : N.Coprime M) (A : Label M) :
    Law M k ξ (rep h k f A) := by
  intro G he hg
  rw [hf.rep_slash h A hg,map_inv,he,inv_one,one_mul]
end GLPrime.Eisen.General
end
end

-- General.Ratio
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero Q] [NeZero M]
open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open ModularGroup (T S)
open DM (reduce trans trans_iff trans_eq)
variable {ξ : DirichletCharacter ℂ N} {G H : SL} {f g : ℍ → ℂ}
  {c d₀ a₀ j₀ : ℤ}
open ModularForm
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
variable (h : Q.Coprime M) (hn : N ∣ Q)
def representative (h : Q.Coprime M) (a : ZMod Q) : ℤ :=
  (M:ℤ) * ((a * ((ZMod.unitOfCoprime M h.symm)⁻¹).val).val:ℤ)
omit [NeZero M] in
lemma representative_val (a : ZMod Q) : (representative h a:ZMod Q) = a := by
  rw [representative,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val,
    mul_left_comm,show (M:ZMod Q) = (ZMod.unitOfCoprime M h.symm).val from rfl,Units.mul_inv,mul_one]
omit [NeZero Q] [NeZero M] in
lemma representative_dvd (a : ZMod Q) : (M:ℤ) ∣ representative h a := dvd_mul_right _ _
omit [NeZero M] in
lemma integral_factor (ha : (a₀:ZMod Q)*d₀*((d₀:ZMod Q)*t-c) = 1)
    (hm : (M:ℤ) ∣ a₀) (h : Q.Coprime M) (hn : N ∣ Q) :
    ∃ Y : SL, Rankin.U ((Q:ℤ)*c,d₀) (a₀/(Q:ℝ)) = mapGL ℝ Y * Rankin.S Q t ∧
      (N:ℤ) ∣ Y 1 0 ∧ (d₀:ZMod Q)*(Y 1 1:ZMod Q) = d₀*(t:ZMod Q)-c ∧
      (reduce M Y).val = !![0,-((ZMod.unitOfCoprime Q h)⁻¹).val;(Q:ZMod M),t] := by
  have hl : (Q:ℤ) ∣ a₀*d₀*(d₀*t-c) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ha,sub_self]
  obtain ⟨j,hj⟩ := hl
  have hd : (B Q a₀ c d₀ t j).det = 1 := by
    simp [B,det_fin_two]
    linear_combination (1-a₀*c*d₀)*hj
  let Y : SL := ⟨_,hd⟩
  have he : mapGL ℝ Y = Rankin.U ((Q:ℤ)*c,d₀) (a₀/(Q:ℝ)) * (Rankin.S Q t)⁻¹ := by
    apply Units.ext
    rw [mapGL_coe_matrix,Rankin.ratio hj]
    rfl
  refine ⟨Y,by rw [he,inv_mul_cancel_right],dvd_mul_of_dvd_left
    (by exact_mod_cast hn : (N:ℤ) ∣ Q) (1-a₀*c*d₀),ratio_residue ha j,?_⟩
  have hu := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mpr hm
  have hj' : (j:ZMod M) = -((ZMod.unitOfCoprime Q h)⁻¹).val := by
    have ht := congrArg (fun x : ℤ => (x:ZMod M)) hj
    simp only [Int.cast_mul,hu,zero_mul,Int.cast_sub,Int.cast_one,zero_sub,Int.cast_natCast] at ht
    have hv : (Q:ZMod M) = (ZMod.unitOfCoprime Q h).val := rfl
    apply (ZMod.unitOfCoprime Q h).isUnit.mul_left_cancel
    rw [← hv,← ht,hv,mul_neg,Units.mul_inv]
  ext i l
  rw [DM.reduce_apply]
  fin_cases i <;> fin_cases l <;> simp [Y,B,hu,hj']
def canonical (h : Q.Coprime M) (t : ℤ) :=
  Rankin.U ((Q:ℤ)*(t-1),1) (representative h 1/(Q:ℝ))
end GLPrime.Eisen.General
end
end

-- General.Local
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero Q] [NeZero M]
open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open ModularGroup (T S)
open DM (reduce trans trans_iff trans_eq)
variable {ξ : DirichletCharacter ℂ N} {G H : SL} {f g : ℍ → ℂ}
  {c d₀ a₀ j₀ : ℤ}
open ModularForm
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
variable (h : Q.Coprime M) (hn : N ∣ Q)
omit [NeZero M] in
lemma Law.cusp_ratio (hf : Law M k ξ f)
    (ha : (a₀:ZMod Q)*d₀*((d₀:ZMod Q)*t-c) = 1)
    (hm : (M:ℤ) ∣ a₀) :
    f ∣[(k:ℤ)] Rankin.U ((Q:ℤ)*c,d₀) (a₀/(Q:ℝ)) =
    (ξ.changeLevel hn ((d₀:ZMod Q)*t-c) * (ξ.changeLevel hn)⁻¹ d₀) •
      (f ∣[(k:ℤ)] canonical h t) := by
  obtain ⟨Y,hY,h₀,h₁,h₂⟩ := integral_factor ha hm h hn
  have hw : (representative h 1:ZMod Q)*(↑(1:ℤ))*((↑(1:ℤ):ZMod Q)*t-(↑(t-1:ℤ))) = 1 := by
    simp [representative_val]
  obtain ⟨X,hX,h₃,h₄,h₅⟩ := integral_factor hw (representative_dvd h 1) h hn
  have hd : (X 1 1:ZMod N) = 1 := by
    have h₅' : (X 1 1:ZMod Q) = 1 := by simpa using h₄
    simpa only [map_intCast,map_one] using congrArg (ZMod.castHom hn (ZMod N)) h₅'
  have he : label M Y = label M X := Subtype.ext (Subtype.ext (h₂.trans h₅.symm))
  have hv := hf.compare he h₀ h₃ hd
  rw [ModularForm.SL_slash,ModularForm.SL_slash] at hv
  change f ∣[(k:ℤ)] mapGL ℝ Y = ξ (Y 1 1) • (f ∣[(k:ℤ)] mapGL ℝ X) at hv
  have hp : ξ (Y 1 1) = ξ.changeLevel hn ((d₀:ZMod Q)*t-c) * (ξ.changeLevel hn)⁻¹ d₀ := by
    have hu : IsUnit ((d₀:ZMod Q)*t-c) := IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans ha)
    rw [← h₁] at hu ⊢
    rw [map_mul,mul_right_comm,← MulChar.mul_apply,mul_inv_cancel,
      MulChar.one_apply (isUnit_of_mul_isUnit_left hu),one_mul,
      lift_unit hn ξ (isUnit_of_mul_isUnit_right hu),map_intCast (ZMod.castHom hn (ZMod N))]
  rw [canonical,hY,hX,SlashAction.slash_mul,hv,SlashAction.slash_mul,ModularForm.smul_slash,
    σ,ite_eq_left (by rw [det_S];exact zero_lt_one),hp]
  rfl
def corePair (h : Q.Coprime M) (k : ℕ) (f g : ℍ → ℂ) (z : ℍ) (t : ZMod Q) :=
  petersson (k:ℤ) f (g ∣[(k:ℤ)] canonical h (t.val:ℤ)) z
def atRow (h : Q.Coprime M) (k : ℕ) (f g : ℍ → ℂ) (z : ℍ) (r : Row) (a : ZMod Q) :=
  petersson (k:ℤ) f (g ∣[(k:ℤ)] Rankin.U r (representative h a/(Q:ℝ))) z
omit [NeZero M] in
lemma Law.row (hg : Law M k ξ g) (α : DirichletCharacter ℂ Q) (f : ℍ → ℂ)
    (hd : IsUnit (d₀:ZMod Q)) (z : ℍ) :
    kernel α (ξ.changeLevel hn) (corePair h k f g z) c d₀ =
    coeffG α * ∑ a, α⁻¹ a * atRow h k f g z ((Q:ℤ)*c,d₀) a := by
  refine kernel_via hd _ _ _ _ _ ?_
  intro a t ha
  have he : (representative h a:ZMod Q)*d₀*((d₀:ZMod Q)*(t.val:ℤ)-c) = 1 := by
    simpa only [representative_val,Int.cast_natCast,ZMod.natCast_zmod_val] using ha
  rw [atRow,corePair,hg.cusp_ratio h hn he (representative_dvd h a)]
  simp only [Int.cast_natCast,ZMod.natCast_zmod_val,petersson,Pi.smul_apply,smul_eq_mul]
  ring
end GLPrime.Eisen.General
end
end

-- General.Pull
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero Q] [NeZero M]
open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open ModularGroup (T S)
open DM (reduce trans trans_iff trans_eq)
variable {ξ : DirichletCharacter ℂ N} {G H : SL} {f g : ℍ → ℂ}
  {c d₀ a₀ j₀ : ℤ}
open ModularForm
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
variable (h : Q.Coprime M) (hn : N ∣ Q)
variable (hN : N.Coprime M)
def hor (h : Q.Coprime M) (k : ℕ) (f g : ℍ → ℂ) (a : ZMod Q) (z : ℍ) :=
  petersson (k:ℤ) f (g ∣[(k:ℤ)] upperRightHom (representative h a/(Q:ℝ))) z
omit [NeZero M] [NeZero Q] in
lemma hor_act (k : ℕ) (f g : ℍ → ℂ) (a : ZMod Q) (G : SL) (z : ℍ) :
    hor h k (f ∣[(k:ℤ)] G⁻¹) (g ∣[(k:ℤ)] G⁻¹) a (G • z) =
      atRow h k f g z (bottom G) a := by
  let x : ℝ := representative h a/(Q:ℝ)
  have he : upperRightHom x * mapGL ℝ G = mapGL ℝ G * Rankin.U (bottom G) x :=
    (conjugate_U G x).symm
  rw [hor,← petersson_slash_SL,← SlashAction.slash_mul,inv_mul_cancel,SlashAction.slash_one,
    ModularForm.SL_slash _ G,← SlashAction.slash_mul]
  change petersson k f ((g ∣[(k:ℤ)] G⁻¹) ∣[(k:ℤ)] (upperRightHom x * mapGL ℝ G)) z = _
  rw [he,SlashAction.slash_mul]
  have hs : (g ∣[(k:ℤ)] G⁻¹) ∣[(k:ℤ)] mapGL ℝ G = g := by
    change (g ∣[(k:ℤ)] G⁻¹) ∣[(k:ℤ)] G = g
    rw [← SlashAction.slash_mul,inv_mul_cancel,SlashAction.slash_one]
  rw [hs]
  rfl
omit [NeZero M] [NeZero Q] in
lemma hor_mul (k : ℕ) (f g : ℍ → ℂ) (a : ZMod Q) (z : ℍ) {u : ℂ} (hu : ‖u‖ = 1) :
    hor h k (u • f) (u • g) a z = hor h k f g a z := by
  rw [hor,hor,ModularForm.smul_slash,σ,ite_eq_left (by simp)]
  have hv : conj u * u = 1 := by rw [Complex.conj_mul',hu,Complex.ofReal_one,one_pow]
  simp only [petersson,Pi.smul_apply,smul_eq_mul,show (ContinuousAlgEquiv.refl ℝ ℂ) u = u from rfl,map_mul]
  linear_combination (conj (f z) * (g ∣[(k:ℤ)] upperRightHom (representative h a/(Q:ℝ))) z *
    (z.im:ℂ)^(k:ℤ)) * hv
omit [NeZero M] [NeZero Q] in
lemma hor_rep (hf : Law M k ξ f) (hg : Law M k ξ g)
    (hd : (N:ℤ) ∣ G 1 0) (A : Label M) (a : ZMod Q) (z : ℍ) :
    atRow h k (rep hN k f A) (rep hN k g A) z (bottom G) a =
      hor h k (rep hN k f (label M G * A)) (rep hN k g (label M G * A)) a (G • z) := by
  have ht : (N:ℤ) ∣ G⁻¹ 1 0 := by simp [SpecialLinearGroup.SL2_inv_expl,hd]
  rw [← hor_act,hf.rep_slash hN A ht,hg.rep_slash hN A ht,inv_inv,
    hor_mul h k _ _ _ _ (OGP.char_unit ξ (sl2_det_coordinates G⁻¹) ht)]
end GLPrime.Eisen.General
end
end

-- General.Input
section
namespace GLPrime.BaseGeneralInput
alias one_zpowBase := one_zpow
end GLPrime.BaseGeneralInput
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero Q] [NeZero M]
open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open ModularGroup (T S)
open DM (reduce trans trans_iff trans_eq)
variable {ξ : DirichletCharacter ℂ N} {G H : SL} {f g : ℍ → ℂ}
  {c d₀ a₀ j₀ : ℤ}
open ModularForm
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
variable (h : Q.Coprime M) (hn : N ∣ Q)
variable (hN : N.Coprime M)
open GLPrime.Registry (weight_sq weight_slash)
open Fold (mag mag_nn)
variable {f₀ g₀ : ℕ → ℂ} {ξ₀ : DirichletCharacter ℂ P} {ξ₁ : DirichletCharacter ℂ L}
structure Input (M k : ℕ) (ξ : DirichletCharacter ℂ N) (f : ℍ → ℂ) : Prop where
  form : ∃ (L : ℕ) (ν : DirichletCharacter ℂ L) (c : ℕ → ℂ), Form L k ν c ∧ waveFun c = f
  law : Law M k ξ f
omit [NeZero Q] [NeZero M] in
lemma norm_pair (k : ℕ) (f g : ℍ → ℂ) (A : GL (Fin 2) ℝ)
    (ha : (A.det:ℝ) = 1) (z : ℍ) :
    ‖petersson k f (g ∣[(k:ℤ)] A) z‖ =
      (‖f z‖ * z.im^((k:ℝ)/2)) * (‖g (A • z)‖ * (A • z).im^((k:ℝ)/2)) := by
  let g' := g ∣[(k:ℤ)] A
  have h := congrArg norm (petersson_slash k g g A z)
  rw [ha,abs_one,Complex.ofReal_one,GLPrime.BaseGeneralInput.one_zpowBase,one_mul,norm_σ,← weight_sq,← weight_sq] at h
  have he : ‖g' z‖ * z.im ^ ((k:ℝ)/2) = ‖g (A • z)‖ * (A • z).im ^ ((k:ℝ)/2) :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp h
  rw [← he,mul_mul_mul_comm,← sq,← Real.rpow_mul_natCast z.im_pos.le,Nat.cast_ofNat,
    div_mul_cancel₀ _ two_ne_zero,Real.rpow_natCast]
  simp [petersson,abs_of_pos z.im_pos,g']
omit [NeZero M] [NeZero Q] in
lemma core_decay (hf : Input M k ξ f) (hg : Input M k ξ g)
    (H : Label M) (t : ZMod Q) :
    Rapid (fun z => corePair h k (rep hN k f H) (rep hN k g H) z t) := by
  obtain ⟨_,_,c,hc,rfl⟩ := hf.form
  obtain ⟨_,_,d,hd,rfl⟩ := hg.form
  intro A
  obtain ⟨a,C,ha,hC,hh⟩ := mag_decay hc ((pick hN H)⁻¹*A)
  obtain ⟨D,hD,he⟩ := hd.bound
  refine ⟨a,C*D,ha,by positivity,fun z => ?_⟩
  dsimp only
  rw [corePair,canonical,norm_pair _ _ _ _ (det_U _ _),rep,rep,weight_slash,weight_slash,
    ← mul_smul,mul_right_comm C]
  refine mul_le_mul (hh z) (he _ (UpperHalfPlane.im_pos _)) (by positivity) (by positivity)
omit [NeZero M] [NeZero Q] in
lemma core_cont (hf : Input M k ξ f) (hg : Input M k ξ g)
    (H : Label M) (t : ZMod Q) :
    Continuous (fun z => corePair h k (rep hN k f H) (rep hN k g H) z t) := by
  obtain ⟨_,_,c,hc,rfl⟩ := hf.form
  obtain ⟨_,_,d,hd,rfl⟩ := hg.form
  unfold corePair rep
  rw [ModularForm.SL_slash,ModularForm.SL_slash,← SlashAction.slash_mul]
  exact petersson_continuous _
    (ModularFormClass.holo (CuspForm.translate hc.cusp _)).continuous
    (ModularFormClass.holo (CuspForm.translate hd.cusp _)).continuous
def test (hf : Input M k ξ f) (hg : Input M k ξ g) : Test Q M where
  K z H t := corePair h k (rep hN k f H) (rep hN k g H) z t
  cont := core_cont h hN hf hg
  decay := core_decay h hN hf hg
end GLPrime.Eisen.General
end
end

-- General.Trace
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero Q] [NeZero M]
open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open ModularGroup (T S)
open DM (reduce trans trans_iff trans_eq)
variable {ξ : DirichletCharacter ℂ N} {G H : SL} {f g : ℍ → ℂ}
  {c d₀ a₀ j₀ : ℤ}
open ModularForm
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
variable (h : Q.Coprime M) (hn : N ∣ Q)
variable (hN : N.Coprime M)
variable (α : DirichletCharacter ℂ Q) (b₀ : Cells M → ℂ)
variable (hf : Input M k ξ f) (hg : Input M k ξ g)
def twistPair (h : Q.Coprime M) (k : ℕ) (f g : ℍ → ℂ) (α : DirichletCharacter ℂ Q) (z : ℍ) :=
  coeffG α * ∑ a : ZMod Q, α⁻¹ a * hor h k f g a z
def trace (h : Q.Coprime M) (hN : N.Coprime M) (k : ℕ) (f g : ℍ → ℂ)
    (α : DirichletCharacter ℂ Q) (b₀ : Cells M → ℂ) (z : ℍ) :=
  ∑ H : Label M, twistPair h k (rep hN k f H) (rep hN k g H) α z * b₀ (lastRow H)
theorem bottom_eq (G : SL) (z : ℍ) :
    value α (ξ.changeLevel hn) b₀ (test h hN hf hg) z (bottom G) =
      Fold.mask (label Q G) * trace h hN k f g α b₀ (G • z) := by
  rw [Fold.mask_label]
  by_cases hG : (Q:ℤ) ∣ G 1 0
  · rw [ite_eq_left hG,one_mul]
    obtain ⟨c,hc⟩ := hG
    rw [bottom,hc,value_eq,block_row,trace,← Equiv.sum_comp (Equiv.mulLeft (label M G))
      (fun H => twistPair h k (rep hN k f H) (rep hN k g H) α (G • z) * b₀ (lastRow H))]
    refine sum_congr rfl fun H _ => ?_
    have hv : (N:ℤ) ∣ G 1 0 :=
      dvd_trans (by exact_mod_cast hn : (N:ℤ) ∣ Q) ⟨c,hc⟩
    have hr : rowMod M (G 1 0,G 1 1) = lastRow (label M G) := rfl
    change kernel α (ξ.changeLevel hn) (corePair h k (rep hN k f H) (rep hN k g H) z)
      c (G 1 1) * _ = _
    rw [(hg.law.at_rep hN H).row h hn _ _ (char_unit_of_dvd ⟨c,hc⟩),← hc,hr,Equiv.coe_mulLeft,
      lastRow_mul,twistPair]
    simp only [← show bottom G = (G 1 0,G 1 1) from rfl,hor_rep h hN hf.law hg.law hv]
  simp [value,bottom,hG]
theorem identity (z : ℍ) :
    value α (ξ.changeLevel hn) b₀ (test h hN hf hg) z (bottom 1) =
      trace h hN k f g α b₀ z := by
  rw [bottom_eq,Fold.mask_label,one_smul,ite_eq_left,one_mul]
  change (Q:ℤ) ∣ (1:Matrix (Fin 2) (Fin 2) ℤ) 1 0
  simp
end GLPrime.Eisen.General
end
end

-- General.Period
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero Q] [NeZero M]
open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open ModularGroup (T S)
open DM (reduce trans trans_iff trans_eq)
variable {ξ : DirichletCharacter ℂ N} {G H : SL} {f g : ℍ → ℂ}
  {c d₀ a₀ j₀ : ℤ}
open ModularForm
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
variable (h : Q.Coprime M) (hn : N ∣ Q)
variable (hN : N.Coprime M)
variable (α : DirichletCharacter ℂ Q) (b₀ : Cells M → ℂ)
variable (hf : Input M k ξ f) (hg : Input M k ξ g)
open Complex MeasureTheory DRMeasure
open Fold (mask Period)
def J (h : Q.Coprime M) (hN : N.Coprime M) (k : ℕ) (f g : ℍ → ℂ)
    (α : DirichletCharacter ℂ Q) (b₀ : Cells M → ℂ) (s : ℂ) (z : ℍ) :=
  (z.im:ℂ)^s * trace h hN k f g α b₀ z
include hn hf hg
lemma trace_block (z : ℍ) :
    trace h hN k f g α b₀ z =
      block α (ξ.changeLevel hn) b₀ ((test h hN hf hg).K z) (rowMod (Q*M) (0,1)) := by
  rw [← identity h hn hN α b₀ hf hg]
  have he : bottom 1 = ((Q:ℤ)*0,1) := by simp [bottom]
  rw [he,value_eq]
lemma trace_cont (s : ℂ) : Continuous (J h hN k f g α b₀ s) := by
  have ht : Continuous (trace h hN k f g α b₀) := by
    rw [show trace h hN k f g α b₀ = _ from funext (trace_block h hn hN α b₀ hf hg)]
    exact block_cont _ _ _ _ _
  have hh : Continuous (fun z : ℍ => (z.im:ℂ)) := continuous_ofReal.comp UpperHalfPlane.continuous_im
  exact (hh.cpow continuous_const (fun z => ofReal_mem_slitPlane.mpr z.im_pos)).mul ht
lemma trace_period (s : ℂ) : Period (J h hN k f g α b₀ s) := by
  intro z
  have he : bottom (DM.trans 1) = bottom 1 := by simp [bottom,DM.trans_eq]
  have hv := bottom_eq h hn hN α b₀ hf hg (DM.trans 1) z
  rw [he,identity,Fold.mask_label,ite_eq_left (by rw [trans_eq];simp),one_mul,DM.trans_z,Int.cast_one] at hv
  rw [J,UpperHalfPlane.vadd_im,← hv]
  rfl
theorem trace_int (hs : 1 < s.re) : IntegrableOn (J h hN k f g α b₀ s) unitHorocycleStrip := by
  obtain ⟨a,C,ha,hC,hv⟩ := block_rapid α (ξ.changeLevel hn) b₀ (test h hN hf hg)
    (rowMod (Q*M) (0,1)) 1
  simp only [one_smul] at hv
  refine strip_estimate measurableSet_strip ?_ (trace_cont h hn hN α b₀ hf hg s) (C := C) ha hs ?_
  · intro z hz
    exact (abs_of_nonneg hz.1).le.trans hz.2.le
  · intro z
    rw [J,norm_mul,norm_cpow_eq_rpow_re_of_pos z.im_pos,mul_left_comm C,
      trace_block h hn hN α b₀ hf hg]
    exact mul_le_mul_of_nonneg_left (hv z) (by positivity)
end GLPrime.Eisen.General
end
end

-- General.Weights
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero Q] [NeZero M]
open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open ModularGroup (T S)
open DM (reduce trans trans_iff trans_eq)
variable {ξ : DirichletCharacter ℂ N} {G H : SL} {f g : ℍ → ℂ}
  {c d₀ a₀ j₀ : ℤ}
open ModularForm
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
variable (h : Q.Coprime M) (hn : N ∣ Q)
variable (hN : N.Coprime M)
variable (α : DirichletCharacter ℂ Q) (b₀ : Cells M → ℂ)
variable (hf : Input M k ξ f) (hg : Input M k ξ g)
open Complex MeasureTheory DRMeasure
open Fold (mask Period)
def rescale (b₀ : Cells M → ℂ) (n : ℕ) (x : Cells M) := b₀ (times (n:ZMod M) x)
def elem (α : DirichletCharacter ℂ Q) (s : ℂ) (n : ℕ) :=
  α (n+1:ℕ)^2 / ((n:ℂ)+1)^(2*s)
def run (α : DirichletCharacter ℂ Q) (b₀ : Cells M → ℂ) (s : ℂ) (x : Cells M) :=
  ∑' n : ℕ, elem α s n * rescale b₀ (n+1) x
omit [NeZero Q] in
lemma run_sum (hs : 1 < s.re) (x : Cells M) :
    Summable (fun n : ℕ => elem α s n * rescale b₀ (n+1) x) := by
  have h : 1 < (2*s).re := by simp; linarith
  have hh : Summable (LSeries.term (fun n : ℕ => (α^2) n) (2*s)) :=
    (α^2).LSeriesSummable_of_one_lt_re h
  have ht : Summable (elem α s) := by
    refine ((summable_nat_add_iff 1).mpr hh).congr fun n => ?_
    rw [elem,LSeries.term_of_ne_zero (Nat.succ_ne_zero n),MulChar.pow_apply' _ two_ne_zero,Nat.cast_succ (R:=ℂ)]
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun x => ‖b₀ x‖) univ_nonempty
  refine Summable.of_norm_bounded (ht.norm.mul_right ‖b₀ a‖) fun n => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (ha _ (mem_univ _)) (norm_nonneg _)
theorem run_trace (k : ℕ) (f g : ℍ → ℂ) (hs : 1 < s.re) (z : ℍ) :
    trace h hN k f g α (run α b₀ s) z =
      ∑' n : ℕ, elem α s n * trace h hN k f g α (rescale b₀ (n+1)) z := by
  let w := fun H => twistPair h k (rep hN k f H) (rep hN k g H) α z
  have ht (H : Label M) : Summable (fun n : ℕ =>
      elem α s n * (w H * rescale b₀ (n+1) (lastRow H))) := by
    simpa only [mul_left_comm (w H)] using (run_sum α b₀ hs (lastRow H)).mul_left (w H)
  unfold trace run
  simp_rw [mul_sum]
  rw [Summable.tsum_finsetSum (fun H _ => ht H)]
  refine sum_congr rfl fun H _ => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun n => mul_left_comm _ _ _
lemma row_pos (G : SL) (z : ℍ) (n : ℕ) :
    value α (ξ.changeLevel hn) b₀ (test h hN hf hg) z ((n:ℤ) • bottom G) =
      α n ^ 2 * (mask (label Q G) * trace h hN k f g α (rescale b₀ n) (G • z)) := by
  rw [content,Int.cast_natCast]
  simp_rw [Int.cast_natCast]
  exact congrArg (α n ^ 2 * ·) (bottom_eq h hn hN α (rescale b₀ n) hf hg G z)
lemma row_both (G : SL) (z : ℍ) (n : ℕ) (b : Bool) :
    value α (ξ.changeLevel hn) b₀ (test h hN hf hg) z (DeltaRankin.signN n b • bottom G) =
      α (n+1:ℕ)^2 * (mask (label Q G) * trace h hN k f g α (rescale b₀ (n+1)) (G • z)) := by
  cases b
  · have he : DeltaRankin.signN n false • bottom G = ((↑(n+1:ℕ):ℤ) • bottom (-G)) := by
      ext <;> simp [DeltaRankin.signN,bottom] <;> ring
    rw [he,row_pos,Fold.mask_label,Fold.mask_label,ModularGroup.SL_neg_smul]
    simp
  exact row_pos h hn hN α b₀ hf hg G z (n+1)
end GLPrime.Eisen.General
end
end

-- General.Unfold
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero Q] [NeZero M]
open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open ModularGroup (T S)
open DM (reduce trans trans_iff trans_eq)
variable {ξ : DirichletCharacter ℂ N} {G H : SL} {f g : ℍ → ℂ}
  {c d₀ a₀ j₀ : ℤ}
open ModularForm
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
variable (h : Q.Coprime M) (hn : N ∣ Q)
variable (hN : N.Coprime M)
variable (α : DirichletCharacter ℂ Q) (b₀ : Cells M → ℂ)
variable (hf : Input M k ξ f) (hg : Input M k ξ g)
open Complex MeasureTheory DRMeasure
open Fold (mask Period)
variable (hb : ZeroAt Q b₀)
theorem pattern (hs : 1 < s.re) :
    Pattern (rows α (ξ.changeLevel hn) b₀ (test h hN hf hg) hb) Q s
      (J h hN k f g α (run α b₀ s) s) := by
  intro G z
  rw [J,run_trace h hN _ _ _ _ _ hs,← tsum_mul_left,← tsum_mul_left,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [Fintype.sum_bool]
  simp only [rows,row_both,elem]
  ring
def full (F : Data (Q*(Q*M))) (ω : ℂ) :=
  completed Q (rows α (ξ.changeLevel hn) b₀ (test h hN hf hg) hb) F ω
theorem unfold_eq {F : Data (Q*(Q*M))} {ω : ℂ}
    (hd : Dual (rows α (ξ.changeLevel hn) b₀ (test h hN hf hg) hb) F ω)
    (hs : 1 < s.re) : full h hn hN α b₀ hf hg hb F ω s =
      arch (Q*(Q*M)) s * ∫ z in unitHorocycleStrip, J h hN k f g α (run α b₀ s) s z :=
  completed_eq hd hs (pattern h hn hN α b₀ hf hg hb hs)
    (trace_cont h hn hN α _ hf hg _) (trace_period h hn hN α _ hf hg _)
    (trace_int h hn hN α _ hf hg hs)
end GLPrime.Eisen.General
end
end

-- Tempered.Space
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.AllLevel
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {M : ℕ} [NeZero M]
open ZMod (stdAddChar)
open scoped Matrix
variable {u v : ZMod M}
variable {g h : (ZMod M)ˣ} {χ ψ : DirichletCharacter ℂ M}
def takeStrand (k : ℕ) (u : ZMod M) : principal M k →ₗ[ℂ] strand k u where
  toFun c := ⟨cut u c.val,cut_strand c.property _⟩
  map_add' c d := by
    apply Subtype.ext
    funext n
    change cut u (c.val+d.val) n = cut u c.val n + cut u d.val n
    unfold cut
    split <;> simp
  map_smul' w c := by
    apply Subtype.ext
    funext n
    change cut u (w • c.val) n = w • cut u c.val n
    unfold cut
    split <;> simp
lemma injective_strands (k : ℕ) :
    Function.Injective (LinearMap.pi (takeStrand (M:=M) k)) := by
  intro c d he
  apply Subtype.ext
  rw [← cut_sum M c.val,← cut_sum M d.val]
  exact sum_congr rfl fun u _ => congrArg Subtype.val (congrFun he u)
include M in
theorem principal_finite (hM : 5 ≤ M) (k : ℕ) : FiniteDimensional ℂ (principal M k) := by
  obtain ⟨ι,⟨_⟩,⟨C⟩⟩ := atlas_exists hM
  have hi (u : ZMod M) := C.strand_finite k u
  exact Module.Finite.of_injective _ (injective_strands (M:=M) k)
def nebSpace (k : ℕ) (χ : DirichletCharacter ℂ M) : Submodule ℂ (ℕ → ℂ) := {
  carrier := {c | c ∈ principal M k ∧ ∀ g : (ZMod M)ˣ, diamond k g c = χ g • c}
  zero_mem' := ⟨Submodule.zero_mem _,fun g => by rw [dzero,smul_zero]⟩
  , add_mem' := by
    rintro c d ⟨hc,h⟩ ⟨hd,t⟩
    exact ⟨Submodule.add_mem _ hc hd,fun g => by rw [dadd hc hd,h,t,smul_add]⟩
  smul_mem' := by
    rintro w c ⟨hc,h⟩
    exact ⟨Submodule.smul_mem _ _ hc,fun g => by rw [dscale hc,h,smul_comm]⟩
}
lemma component_mem (hc : c ∈ principal M k) (χ : DirichletCharacter ℂ M) :
    component k χ c ∈ nebSpace k χ := by
  have hh (g : (ZMod M)ˣ) : χ g • diamond k g⁻¹ c ∈ principal M k :=
    Submodule.smul_mem _ _ (dmem hc _)
  refine ⟨Submodule.sum_mem _ (fun g _ => hh g),fun g => ?_⟩
  rw [component,dsum (fun v _ => hh v),Finset.smul_sum]
  rw [← Equiv.sum_comp (Equiv.mulLeft g) (fun v : (ZMod M)ˣ =>
    diamond k g (χ v • diamond k v⁻¹ c))]
  refine sum_congr rfl fun v _ => ?_
  rw [Equiv.coe_mulLeft,dscale (dmem hc _),dmul hc,Units.val_mul,map_mul,smul_smul,
    mul_inv_rev,inv_mul_cancel_right]
lemma component_sum (hc : c ∈ principal M k) :
    ∑ χ : DirichletCharacter ℂ M, component k χ c = (M.totient:ℂ) • c := by
  simp only [component]
  rw [sum_comm]
  simp_rw [← Finset.sum_smul,DirichletCharacter.sum_characters_eq]
  rw [sum_eq_single 1]
  · simp [done hc]
  · intro g _ hg
    rw [ite_eq_right (show g.val ≠ 1 from fun e => hg (Units.ext e)),zero_smul]
  simp
lemma neb_scaled (hc : c ∈ nebSpace k χ) : Scaled k χ c := by
  intro G hb ht
  have hh : (G 0 0:ZMod M)*G 1 1 = 1 := by
    have he := G.property
    rw [Matrix.det_fin_two] at he
    exact inverse_mod he ht
  let g : (ZMod M)ˣ := ⟨G 1 1,G 0 0,(mul_comm _ _).trans hh,hh⟩
  have hg : label M G = diag g := by
    apply Subtype.ext
    apply Subtype.ext
    rw [diag_eq]
    exact diag_matrix (γ:=label M G) (g:=g)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hb)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ht) rfl
  rw [by_label hc.1.2.law hg,← dval hc.1,hc.2,onH_smul]
lemma neb_rule (hc : c ∈ nebSpace k χ) :
    DM.Rule (M^2) k (DM.neb χ) (series c) := (neb_scaled hc).rule
lemma make_neb (h : Scaled k χ c) (hc : c ∈ principal M k) : c ∈ nebSpace k χ := by
  refine ⟨hc,fun g => ?_⟩
  let G := DM.lift (diag g)
  have he : (DM.reduce M G).val = !![(g⁻¹).val,0;0,g.val] := by
    change (label M (DM.lift (diag g))).val.val = _
    rw [DM.label_lift,diag_eq]
  have hb : (M:ℤ) ∣ G 0 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← DM.reduce_apply,he]
    rfl
  have ht : (M:ℤ) ∣ G 1 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← DM.reduce_apply,he]
    rfl
  have hd : (G 1 1:ZMod M) = g.val := by rw [← DM.reduce_apply,he]; rfl
  apply onH_inj (M:=M) (dmem hc _).1 (smul_fourier hc.1 _)
  rw [dval hc,onH_smul,atG]
  exact hd ▸ h G hb ht
lemma neb_finite (hM : 5 ≤ M) (k : ℕ) (χ : DirichletCharacter ℂ M) :
    FiniteDimensional ℂ (nebSpace k χ) := by
  have := principal_finite hM k
  exact Module.Finite.of_injective (Submodule.inclusion
    (show nebSpace k χ ≤ principal M k from fun _ h => h.1)) (Submodule.inclusion_injective _)
lemma neb_of (hc : Fourier c) (hk : 0 < k) {C : ℝ}
    (hb : ∀ z : ℂ, 0 < z.im → ‖series c z‖ * z.im ^ ((k:ℝ)/2) ≤ C)
    (h : DM.Rule (M^2) k (DM.neb χ) (series c)) : c ∈ nebSpace k χ :=
  make_neb (scaled_of h) ⟨hc,vanishing_of hc hk hb h⟩
end GLPrime.Registry.AllLevel
end
end

-- Tempered.Action
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.AllLevel
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
open Operators
variable {a b u v : ℤ} {s j i : ℕ} {F : ℂ → ℂ}
variable [Fact p.Prime]
lemma all_branch (h : Rule (M^2) k (neb χ) F)
    (he : a*v-b*u = 1) (hu : ((M^2:ℕ):ℤ) ∣ u) (hz : 0 < z.im)
    (x : Option (ZMod p)) :
    branch p k χ F ((a*z+b)/(u*z+v)) x =
      neb χ v * (u*z+v)^k * branch p k χ F z (rearrange p a b u v he x) := by
  change _ = _ * branch p k χ F z (perm (a:ZMod p) b u v x)
  cases x with
  | none =>
    rw [perm,Operators.ratio]
    split
    · by_cases hc : p.Coprime M
      · rename_i h₀
        obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₀
        exact infty_to_infty h he hu hz hc ht
      simp [branch,MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime _ _).mp hc)]
    rename_i h₀
    obtain ⟨t,ht⟩ := perm_div u v h₀
    exact infty_to_finite h he hu hz _ ht
  | some j =>
    rw [perm]
    have hi (s t : ℤ) : (s:ZMod p)+j*t = ↑(s+j.val*t) := by simp
    rw [hi,hi,Operators.ratio]
    split
    · rename_i h₀
      obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₀
      exact finite_to_infty h he hu hz _ ht
    rename_i h₀
    obtain ⟨t,ht⟩ := perm_div (a+j.val*u) (b+j.val*v) h₀
    exact finite_to_finite h he hu hz _ _ ht
theorem all_rule (h : Rule (M^2) k (neb χ) F) :
    Rule (M^2) k (neb χ) (fun z => ∑ x, branch p k χ F z x) := by
  intro a b u v he hu z hz
  dsimp only
  rw [← Equiv.sum_comp (rearrange p a b u v he) (branch p k χ F z),mul_sum]
  exact sum_congr rfl fun x _ => all_branch h he hu hz x
omit [Fact p.Prime] in
lemma stable_rule [NeZero M] (hc : c ∈ nebSpace k χ) (hk : 0 < k) (hp : p.Prime) :
    Rule (M^2) k (neb χ) (series (apply k p χ c)) := by
  have : Fact p.Prime := ⟨hp⟩
  intro a b u v he hu z hz
  apply mul_left_cancel₀ (show (p:ℂ) ≠ 0 by exact_mod_cast hp.ne_zero)
  rw [formula hc.1.1 hk χ (raw_pos he hz),mul_left_comm (p:ℂ),formula hc.1.1 hk χ hz]
  exact all_rule (neb_rule hc) _ _ _ _ he hu _ hz
omit [Fact p.Prime] in
lemma kept [NeZero M] (hc : c ∈ nebSpace k χ) (hk : 0 < k)
    (hp : p.Prime) : apply k p χ c ∈ nebSpace k χ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨B,hB⟩ := principal_moderate hc.1
  obtain ⟨_,hb⟩ := growth (p:=p) hc.1.1 hB hk χ
  exact neb_of (fourier hc.1.1 _ _) hk hb (stable_rule hc hk hp)
variable [NeZero M]
def action (hk : 0 < k) (χ : DirichletCharacter ℂ M) (p : Nat.Primes) :
    Module.End ℂ (nebSpace k χ) where
  toFun c := ⟨_,kept c.property hk p.property⟩
  map_add' c d := by
    apply Subtype.ext
    funext n
    change apply k p.val χ (c.val+d.val) n = apply k p.val χ c.val n + apply k p.val χ d.val n
    simp only [at_n,Pi.add_apply]
    split <;> ring
  map_smul' z c := by
    apply Subtype.ext
    funext n
    change apply k p.val χ (z • c.val) n = z • apply k p.val χ c.val n
    simp only [at_n,Pi.smul_apply,smul_eq_mul]
    split <;> ring
lemma commuting (hk : 0 < k) (χ : DirichletCharacter ℂ M) (p q : Nat.Primes) :
    Commute (action hk χ p) (action hk χ q) :=
  LinearMap.ext fun c => Subtype.ext (commute_apply p.property q.property k χ c.val)
end GLPrime.Registry.AllLevel
end
end

-- Tempered.Eigen
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.AllLevel
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
open Operators (apply at_n up up_nat up_int)
variable [NeZero M]
structure Eigen (k : ℕ) (χ : DirichletCharacter ℂ M) (c : ℕ → ℂ) : Prop where
  mem : c ∈ nebSpace k χ
  one : c 1 = 1
  eigen : ∀ p : ℕ, p.Prime → apply k p χ c = c p • c
lemma Eigen.euler (hc : Eigen k χ c) : EulerLaw (up χ) (k-1) c := by
  refine ⟨hc.one,fun p hp n => ?_⟩
  rw [up_nat]
  rw [eq_sub_iff_add_eq,← at_n]
  exact congrFun (hc.eigen p hp) n
theorem Eigen.form (hc : Eigen k χ c) (hk : 2 ≤ k) :
    OGP.Form (M^2) k (up χ) c := by
  refine ⟨pow_pos (NeZero.pos M) _,hk,principal_zero hc.mem.1,hc.one,hc.mem.1.1,
    hc.mem.1.2.global,fun a b u v he hu z hz => ?_,hc.euler.hecke⟩
  rw [up_int χ he hu]
  exact neb_rule hc.mem _ _ _ _ he hu _ hz
lemma first_coeff (hc : c ∈ nebSpace k χ)
    (ho : ∀ p : ℕ, p.Prime → ∃ z : ℂ, apply k p χ c = z • c)
    (h0 : c 1 = 0) : c = 0 := by
  funext n
  change c n = 0
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz : n = 0
    · rw [hz];exact principal_zero hc.1
    by_cases hn : n = 1
    · rwa [hn]
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
    obtain ⟨m,rfl⟩ := hd
    obtain ⟨z,hz'⟩ := ho p hp
    have hlt : m < p*m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero (right_ne_zero_of_mul hz))
      hp.one_lt
    have he := congrFun hz' m
    rw [at_n,Pi.smul_apply,ih _ hlt,ih _ ((Nat.div_le_self m p).trans_lt hlt),
      mul_zero,ite_self,add_zero,smul_zero] at he
    exact he
lemma normalize (hc : c ∈ nebSpace k χ)
    (ho : ∀ p : ℕ, p.Prime → ∃ z : ℂ, apply k p χ c = z • c)
    (hn : c ≠ 0) : Eigen k χ ((c 1)⁻¹ • c) := by
  have ht : c 1 ≠ 0 := fun he => hn (first_coeff hc ho he)
  refine ⟨Submodule.smul_mem _ _ hc,by simp [ht],fun p hp => ?_⟩
  obtain ⟨z,hz⟩ := ho p hp
  have he := congrFun hz 1
  rw [at_n,mul_one,ite_eq_right hp.not_dvd_one,add_zero,Pi.smul_apply,smul_eq_mul] at he
  have hs : apply k p χ ((c 1)⁻¹ • c) = (c 1)⁻¹ • apply k p χ c := by
    funext n
    simp only [at_n,Pi.smul_apply,smul_eq_mul]
    split <;> ring
  rw [hs,hz,Pi.smul_apply,smul_eq_mul,he,mul_comm z,inv_mul_cancel_left₀ ht,smul_comm]
end GLPrime.Registry.AllLevel
end
end

-- Tempered.Descent
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.AllLevel
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
open Operators (apply at_n up up_nat up_int)
variable [NeZero M]
lemma descend {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) (P : V → Prop) (h0 : P 0)
    (h : ∀ μ : ℂ, T.HasEigenvalue μ → ∀ x, P (T x - μ • x) → P x) :
    ∀ x, P x := by
  by_contra! hx
  let S := {W : Submodule ℂ V | (∀ x ∈ W, T x ∈ W) ∧ ∃ x ∈ W, ¬ P x}
  obtain ⟨u,hu⟩ := hx
  obtain ⟨W,⟨hW,x,hw,hn⟩,hm⟩ := wellFounded_lt.has_min S
    ⟨⊤,fun _ _ => trivial,u,trivial,hu⟩
  have : Nontrivial W := ⟨⟨⟨x,hw⟩,0,fun he => hn (by rw [show x = 0 from congrArg Subtype.val he];exact h0)⟩⟩
  let A : Module.End ℂ W := T.restrict hW
  obtain ⟨μ,hμ⟩ := A.exists_eigenvalue
  obtain ⟨v,hv⟩ := hμ.exists_hasEigenvector
  have hv' : T v.val = μ • v.val := congrArg Subtype.val hv.apply_eq_smul
  have he : T.HasEigenvalue μ := Module.End.hasEigenvalue_iff.mpr <| (Submodule.ne_bot_iff _).mpr
    ⟨v.val,Module.End.mem_eigenspace_iff.mpr hv',fun he => hv.2 (Subtype.ext he)⟩
  let D := T - μ • (LinearMap.id : V →ₗ[ℂ] V)
  have hd : ∀ z ∈ W, D z ∈ W :=
    fun z hz => W.sub_mem (hW z hz) (W.smul_mem _ hz)
  have hs : W.map D ∈ S := by
    refine ⟨?_,D x,⟨x,hw,rfl⟩,fun hp => hn (h μ he x hp)⟩
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨T y,hW y hy,by simp [D]⟩
  refine hm _ hs (lt_of_le_not_ge ?_ ?_)
  · rintro _ ⟨z,hz,rfl⟩
    exact hd z hz
  intro hle
  let B : Module.End ℂ W := D.restrict hd
  have hb : Function.Surjective B := by
    intro y
    obtain ⟨z,hz,hzy⟩ := hle y.property
    exact ⟨⟨z,hz⟩,Subtype.ext hzy⟩
  apply hv.2
  refine Module.End.injective_of_surjective ℂ W hb ?_
  rw [map_zero]
  exact Subtype.ext (sub_eq_zero.mpr hv')
open GLPrime.Local
end GLPrime.Registry.AllLevel
end
end

-- Tempered.Tau
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.AllLevel
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
open Operators (apply at_n up up_nat up_int)
variable [NeZero M]
open GLPrime.Local
open GLPrime.Line.Series (norm_mult divisor_bound divisor_summable)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
open Operators (Packet)
variable {ε θ A B : ℝ} {S : Finset ℕ}
theorem small_tau (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 0 < n → tau n ≤ D*(n:ℝ)^ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2/ε)
  have hm' : 1 < ε*m := by linarith [(div_lt_iff₀' hε).mp hm]
  have hm₀ : 0 < m := by exact_mod_cast (div_pos (by norm_num) hε).trans hm
  let a := fun n => ((tau n:ℝ):ℂ)^m
  let s : ℂ := ↑(ε*m)
  have hs : LSeriesSummable a s := by
    refine divisor_summable (m:=m) (fun n => ?_) hm'
    simp [a,tau]
  let D := ∑' n, ‖LSeries.term a s n‖
  let R := 1+|D|
  have hR : 1 ≤ R := by simp [R]
  refine ⟨R,by linarith,fun n hn => ?_⟩
  have h : ‖LSeries.term a s n‖ ≤ R := by
    refine le_trans ?_ ((le_abs_self D).trans (show |D| ≤ R by simp [R]))
    exact hs.norm.le_tsum n (fun i _ => norm_nonneg _)
  rw [LSeries.term_of_ne_zero hn.ne',norm_div,← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : 0 < (n:ℝ)),show a n = ((tau n:ℝ):ℂ)^m from rfl,norm_pow,
    Complex.norm_real,Real.norm_of_nonneg (by unfold tau;positivity : 0 ≤ tau n)] at h
  have ht := (div_le_iff₀ (by positivity : 0 < (n:ℝ)^s.re)).mp h
  apply le_of_pow_le_pow_left₀ hm₀.ne' (by have := zero_lt_one.trans_le hR; positivity)
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity)]
  exact ht.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hR hm₀.ne') (by positivity))
def size (k : ℕ) (ε : ℝ) := ((k:ℝ)-1)/2+ε
end GLPrime.Registry.AllLevel
end
end

-- Tempered.Units
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.AllLevel
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
open Operators (apply at_n up up_nat up_int)
variable [NeZero M]
open GLPrime.Local
open GLPrime.Line.Series (norm_mult divisor_bound divisor_summable)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
open Operators (Packet)
variable {ε θ A B : ℝ} {S : Finset ℕ}
def allowed (M : ℕ) (S : Finset ℕ) (n : ℕ) :=
  ∀ p ∈ M.primeFactors, p ∣ n → p ∈ S
end GLPrime.Registry.AllLevel
end
end

-- General.Cusp
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero Q] [NeZero M]
open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open ModularGroup (T S)
open DM (reduce trans trans_iff trans_eq)
variable {ξ : DirichletCharacter ℂ N} {G H : SL} {f g : ℍ → ℂ}
  {c d₀ a₀ j₀ : ℤ}
open ModularForm
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
variable (h : Q.Coprime M) (hn : N ∣ Q)
variable (hN : N.Coprime M)
variable (α : DirichletCharacter ℂ Q) (b₀ : Cells M → ℂ)
variable (hf : Input M k ξ f) (hg : Input M k ξ g)
open GLPrime.Registry
open DM (Fourier)
variable {c₁ c₂ : ℕ → ℂ}
omit [NeZero M] in
lemma label_of_dvd (hd : M ∣ L) (hg : label L G = 1) : label M G = 1 := by
  have h : reduce L G = 1 := congrArg Subtype.val hg
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  have he := congrArg (fun A => ZMod.castHom hd (ZMod M) (A i j)) h
  change (G i j:ZMod M) = (1:Matrix (Fin 2) (Fin 2) (ZMod M)) i j
  change ZMod.castHom hd (ZMod M) (reduce L G i j) =
    ZMod.castHom hd (ZMod M) ((1:Matrix (Fin 2) (Fin 2) (ZMod L)) i j) at he
  by_cases h : i = j <;> simpa only [DM.reduce_apply,map_intCast,Matrix.one_apply,h,ite_true,ite_false,map_one,map_zero] using he
omit [NeZero M] in
lemma Input.level (hf : Input M k ξ f) (hM : M ∣ L) (hL : N ∣ L) :
    Vanishing L k f := by
  obtain ⟨_,_,a,ha,rfl⟩ := hf.form
  refine ⟨ha.wave.holo,fun G hG => ?_,ha.vanishes⟩
  obtain ⟨hc,hd⟩ := DM.lower_zero _ (label_of_dvd hL hG)
  rw [hf.law _ (label_of_dvd hM hG) hc,hd,map_one,one_smul]
omit [NeZero M] in
lemma Input.other (hf : Input M k ξ f) (hM : M ∣ L) (hL : N ∣ L) (A : Label M) :
    Vanishing L k (rep hN k f A) := by
  rw [rep,by_label (hf.level hM hL).law
    (show label L (pick hN A)⁻¹ = label L (pick hN A)⁻¹ from rfl)]
  exact (hf.level hM hL).slash _
omit [NeZero M] in
lemma Law.period (hf : Law M k ξ f) (τ : ℍ) : f ((M:ℝ) +ᵥ τ) = f τ := by
  have he := hf _ (trans_kernel M) (by simp [trans_eq])
  simpa [at_trans,trans_eq] using congrFun he τ
lemma representation (hL : Vanishing L k f) (hm : Law M k ξ f) :
    Fourier (coeffs M f) ∧ onH M (coeffs M f) = f := by
  apply of_onH_sum
  have hb := hL.scalar.bdd 1
  rw [SlashAction.slash_one] at hb
  exact hasSum_qExpansion (Nat.cast_pos.mpr (NeZero.pos M))
    (periodic_comp_ofComplex hm.period) hL.hol hb
lemma principal_expand (hf : Vanishing (M*L) k f) (hc : Fourier c₁)
    (he : onH M c₁ = f) [NeZero L] : DM.stretch L c₁ ∈ GLPrime.Registry.principal (M*L) k := by
  have ht : onH (M*L) (DM.stretch L c₁) = f := by
    rw [← he]
    funext z
    rw [onH,onH,series, (DM.stretch_sum hc L (div_im_pos (M*L) z.im_pos)).tsum_eq]
    unfold DM.raise
    congr 1
    push_cast
    have h : (L:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
    field_simp
  exact ⟨hc.stretch L,ht.symm ▸ hf⟩
end GLPrime.Eisen.General
end
end

-- General.Characters
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Registry (firstMod lastMod)
variable {M : ℕ} [NeZero M]
open DirichletCharacter
variable [NeZero q] (ψ : DirichletCharacter ℂ q)
def combine (x : DirichletCharacter ℂ M × DirichletCharacter ℂ q) :
    DirichletCharacter ℂ (M*q) :=
  x.1.changeLevel (M.dvd_mul_right q) * x.2.changeLevel (q.dvd_mul_left M)
theorem combine_bijective (h : M.Coprime q) :
    Function.Bijective (combine (M:=M) (q:=q)) := by
  rw [Nat.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ he
    simp only [combine] at he
    have ht : changeLevel (M.dvd_mul_right q) (a/c) = changeLevel (q.dvd_mul_left M) (d/b) := by
      rw [map_div,map_div,div_eq_div_iff_mul_eq_mul,mul_comm _ (changeLevel _ c)]
      exact he
    have hf := factorsThrough_gcd (a/c) (d/b) ht
    rw [h.gcd_eq_one,factorsThrough_one_iff,div_eq_one] at hf
    subst c
    exact Prod.ext rfl (changeLevel_injective _ (mul_left_cancel he))
  · rw [Nat.card_prod,card_eq_totient_of_hasEnoughRootsOfUnity,card_eq_totient_of_hasEnoughRootsOfUnity,
      card_eq_totient_of_hasEnoughRootsOfUnity,Nat.totient_mul h]
omit [NeZero M] [NeZero q] in
lemma combine_unit (ρ : DirichletCharacter ℂ M) {x : ZMod (M*q)} (hu : IsUnit x) :
    combine (ρ,ψ) x = ρ (firstMod M q x) * ψ (lastMod M q x) := by
  obtain ⟨u,rfl⟩ := hu
  simp only [combine,MulChar.mul_apply,changeLevel_eq_cast_of_dvd]
  rfl
omit [NeZero M] [NeZero q] in
lemma combine_nat (ρ : DirichletCharacter ℂ M) (n : ℕ) :
    combine (ρ,ψ) n = ρ n * ψ n := by
  by_cases hu : IsUnit (n:ZMod (M*q))
  · simp only [combine_unit ψ ρ hu,map_natCast]
  rw [MulChar.map_nonunit _ hu]
  by_cases hx : IsUnit (n:ZMod M)
  · have hy : ¬IsUnit (n:ZMod q) := by
      intro he
      rw [ZMod.isUnit_iff_coprime] at hx he
      exact hu ((ZMod.isUnit_iff_coprime _ _).mpr (hx.mul_right he))
    rw [MulChar.map_nonunit _ hy,mul_zero]
  rw [MulChar.map_nonunit _ hx,zero_mul]
lemma combine_primitive (ρ : DirichletCharacter ℂ M)
    (hp : (combine (ρ,ψ)).IsPrimitive) : ρ.IsPrimitive := by
  have hd := ρ.conductor_dvd_level
  have hf : FactorsThrough (combine (ρ,ψ)) (ρ.conductor*q) := by
    refine ⟨Nat.mul_dvd_mul_right hd q,combine (ρ.primitiveCharacter,ψ),?_⟩
    rw [combine,combine,map_mul,← changeLevel_trans,← changeLevel_trans]
    congr 1
    rw [changeLevel_trans ρ.primitiveCharacter hd (M.dvd_mul_right q),
      changeLevel_primitiveCharacter]
  have hh := conductor_dvd_of_mem_conductorSet (combine (ρ,ψ)) hf
  rw [show (combine (ρ,ψ)).conductor = M*q from hp] at hh
  exact Nat.dvd_antisymm hd ((Nat.mul_dvd_mul_iff_right (NeZero.pos q)).mp hh)
end GLPrime.Eisen.General
end
end

-- Adjoint.Reflection
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Adjoint
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP ArithmeticFunction
variable {ξ : DirichletCharacter ℂ N} {f : ℕ → ℂ}
variable (α : DirichletCharacter ℂ Q) (l : ℕ) (g : ℕ → ℂ)
open Complex
open Rankin (archRank argR gammaR)
open GLPrime.Smooth GLPrime.Smooth.Edge GLPrime.Smooth.Smoothed
open Zag (arch three omega)
variable [NeZero Q]
variable [Nontrivial (ZMod Q)] (hg : Form N l ξ g) (h : N ∣ Q) (h₂ : N^2 ∣ Q)
   (hα : α.IsPrimitive) (hn : α^2 ≠ 1)
include hg h₂ hα hn
theorem middle : ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Set.Icc (-1:ℝ) 1,
    PolyAt (fun z => freeL α l g h ξ (1/2+z)) C 3 σ := by
  obtain ⟨B,hB,hb⟩ := bound_series _ (A_sum α l g hg (by norm_num : 1 < (3/2:ℂ).re))
  obtain ⟨D,hD,hd⟩ := lower_edge α l g hg h h₂ hα hn
  let C := max D B
  have hc : 0 ≤ C := hD.trans (le_max_left _ _)
  have h₁ (z : ℂ) (hz : z.re = -(1/2:ℝ)) :
      ‖freeL α l g h ξ z‖ ≤ C * ‖z+2‖^3 :=
    (hd z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have h₂' (z : ℂ) (hz : z.re = 3/2) :
      ‖freeL α l g h ξ z‖ ≤ C * ‖z+2‖^3 := by
    rw [L_eq α l g hg h h₂ hα hn (by linarith)]
    exact ((hb z hz).trans (le_max_right _ _)).trans
      (le_mul_of_one_le_right hc (one_le_pow₀ (slope_size (by linarith))))
  refine ⟨C*4^3,by positivity,fun σ hs z hz => ?_⟩
  have hl : -(1/2:ℝ) ≤ (1/2+z).re := by simp only [add_re,div_ofNat_re,one_re,hz];linarith [hs.1]
  have hr : (1/2+z).re ≤ 3/2 := by simp only [add_re,div_ofNat_re,one_re,hz];linarith [hs.2]
  have h₀ := Edge.maximum (free_diff α l g hg h h₂ hα hn)
    (free_growth α l g hg h h₂ hα hn) 3 h₁ h₂' hl hr
  have hv : ‖1/2+z+2‖ ≤ 4*(1+|z.im|) := by
    apply (norm_le_abs_re_add_abs_im _).trans
    have h₂'' : (1/2+z+2).re ≤ 4 := by rw [add_re];norm_num;linarith [hs.2]
    have h₃ : 0 ≤ (1/2+z+2).re := by rw [add_re];norm_num;linarith [hs.1]
    rw [abs_of_nonneg h₃,show (1/2+z+2).im = z.im by simp]
    linarith [abs_nonneg z.im]
  refine h₀.trans ?_
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 3) hc
theorem reflection :
    Reflection (mark α (A l g)) (mark α⁻¹ (A l g)) (transform (params l (parity α)))
      (conductor Q) (omega α h ξ) (fun z => freeL α l g h ξ (1/2+z)) := by
  refine ⟨(free_diff α l g hg h h₂ hα hn).comp (by fun_prop : Differentiable ℂ
    (fun z : ℂ => 1/2+z)), ?_,fun z hz => L_eq α l g hg h h₂ hα hn (by simp [hz]),fun z hz => ?_⟩
  · obtain ⟨C,hC,hc⟩ := middle α l g hg h h₂ hα hn
    exact ⟨C,3,hC,hc⟩
  · rw [← sub_eq_add_neg]
    exact L_fe α l g hg h h₂ hα hn z hz
theorem smoothed (x t : ℝ) :
    sumAt (fun _ => 1) (mark α (A l g)) x t =
      omega α h ξ * sumAt (transform (params l (parity α))) (mark α⁻¹ (A l g))
        (conductor Q - x) (-t) :=
  (reflection α l g hg h h₂ hα hn).summation (strip_transform _ (params_bound l _))
    (mark_zero _ l g) (mark_zero _ l g) (A_sum _ _ _ hg (by norm_num))
    (A_sum _ _ _ hg (by norm_num)) x t
end GLPrime.Eisen.Adjoint
end
end

-- Delta.Primitive
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Delta
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open Rankin (gauss phaseSum gauss_shift gauss_product gauss_ne square_neg)
open Adjoint (parity params A mark conductor)
open Zag (omega)
variable [NeZero Q] {B : ℕ} {ξ : DirichletCharacter ℂ N}
theorem vanish {x : ZMod Q} (hx : x^2 = 0)
    (hh : ∀ v : ZMod Q, χ (1+x*v) = 1) (ht : x ≠ 0) : gauss χ = 0 := by
  have hf (v : ZMod Q) : gauss χ =
      ∑ d : ZMod Q, (χ d * stdAddChar d) * stdAddChar ((d*x)*v) := by
    rw [gauss,gaussSum,← Equiv.sum_comp (nilpotent_unit hx v).unit.mulLeft
      (fun d => χ d * stdAddChar d)]
    refine sum_congr rfl fun d _ => ?_
    rw [Units.mulLeft_apply,IsUnit.unit_spec,map_mul,hh,one_mul,mul_assoc,← AddChar.map_add_eq_mul]
    congr 2
    ring
  have e := sum_congr (s₁:=univ) rfl (fun v _ => hf v)
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,sum_comm] at e
  refine (mul_eq_zero.mp (e.trans ?_)).resolve_left (by exact_mod_cast NeZero.ne Q)
  apply sum_eq_zero
  intro d _
  rw [← mul_sum]
  by_cases hd : IsUnit d
  · have h : d*x ≠ 0 := fun h' => ht (hd.mul_left_cancel (h'.trans (mul_zero d).symm))
    have he : (∑ v : ZMod Q, stdAddChar (d*x*v)) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar Q h)
    rw [he,mul_zero]
  rw [MulChar.map_nonunit χ hd,zero_mul,zero_mul]
theorem missing {m r : ℕ} (he : Q = m*r) (hr : r.Prime) (hm : r ∣ m)
    (hc : χ.FactorsThrough m) : gauss χ = 0 := by
  have hx : (m:ZMod Q)^2 = 0 := by
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff,he,sq]
    exact Nat.mul_dvd_mul_left _ hm
  apply vanish hx
  · intro v
    have hv := nilpotent_unit hx v
    rw [hc.eq_changeLevel]
    have h₁ := DirichletCharacter.changeLevel_eq_cast_of_dvd hc.χ₀ hc.dvd hv.unit
    change _ = hc.χ₀ (ZMod.castHom hc.dvd (ZMod m) _) at h₁
    simpa only [IsUnit.unit_spec,map_add,map_one,map_mul,map_natCast,ZMod.natCast_self,
      zero_mul,add_zero] using h₁
  rw [Ne,ZMod.natCast_eq_zero_iff,he]
  have hp : 0 < m := Nat.pos_of_ne_zero (left_ne_zero_of_mul (he ▸ NeZero.ne Q))
  exact Nat.not_dvd_of_pos_of_lt hp (by simpa using Nat.mul_lt_mul_of_pos_left hr.one_lt hp)
theorem nonquad (hα : χ.IsPrimitive) (he : 16 ∣ Q) : χ^2 ≠ 1 := by
  obtain ⟨m,hm⟩ := he
  have hy : ((4*m:ℕ):ZMod Q)^2 = 0 := by
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
    exact ⟨m,by rw [hm];ring⟩
  have hx : ((8*m:ℕ):ZMod Q)^2 = 0 := by
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
    exact ⟨4*m,by rw [hm];ring⟩
  intro h
  apply gauss_ne χ hα
  apply vanish hx
  · intro v
    have hv := nilpotent_unit hy v
    have hd : (1+((4*m:ℕ):ZMod Q)*v)^2 = 1+((8*m:ℕ):ZMod Q)*v := by
      push_cast at hy ⊢
      linear_combination v^2 * hy
    rw [← hd,map_pow,← MulChar.pow_apply' χ (by decide),h,MulChar.one_apply hv]
  rw [Ne,ZMod.natCast_eq_zero_iff]
  apply Nat.not_dvd_of_pos_of_lt <;> have := NeZero.pos Q <;> omega
structure Modulus (B p Q : ℕ) : Prop where
  eq : Q = B*p
  prime : p.Prime
  cop : ¬ p ∣ B
  even : 16 ∣ B
  powerful : ∀ r : ℕ, r.Prime → r ∣ B → r^2 ∣ B
theorem lower_level (M : Modulus B p Q) (hn : ¬χ.IsPrimitive) (hg : gauss χ ≠ 0) :
    χ.FactorsThrough B := by
  obtain ⟨s,hs⟩ := χ.conductor_dvd_level
  have hu : s ≠ 1 := by intro e;rw [e,mul_one] at hs;exact hn hs.symm
  obtain ⟨r,hr,t,ht⟩ := Nat.exists_prime_and_dvd hu
  let m := χ.conductor*t
  have he : Q = m*r := by rw [hs,ht];dsimp [m];ring
  have hc : χ.FactorsThrough m :=
    χ.factorsThrough_conductor.mono _ (dvd_mul_right _ _) (he ▸ dvd_mul_right _ _)
  have hrq : r ∣ B*p := by rw [← M.eq,he];exact dvd_mul_left _ _
  rcases hr.dvd_mul.mp hrq with h | h
  · have hsq := (M.powerful r hr h).trans (dvd_mul_right B p)
    rw [← M.eq,he,sq] at hsq
    exact (hg (missing he hr ((Nat.mul_dvd_mul_iff_right hr.pos).mp hsq) hc)).elim
  have hrp := (Nat.prime_dvd_prime_iff_eq hr M.prime).mp h
  rw [hrp] at he
  rwa [Nat.eq_of_mul_eq_mul_right M.prime.pos (he.symm.trans M.eq)] at hc
end GLPrime.Eisen.Delta
end
end

-- Delta.Induced
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Delta
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open Rankin (gauss phaseSum gauss_shift gauss_product gauss_ne square_neg)
open Adjoint (parity params A mark conductor)
open Zag (omega)
variable [NeZero Q] {B : ℕ} {ξ : DirichletCharacter ℂ N}
variable (M : Modulus B p Q)
lemma norm_e (v : ZMod Q) : ‖stdAddChar v‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _
omit [NeZero Q] in
lemma Modulus.base (M : Modulus B p Q) : B ∣ Q := M.eq ▸ dvd_mul_right _ p
omit [NeZero Q] in
lemma Modulus.aux (M : Modulus B p Q) : p ∣ Q := M.eq ▸ dvd_mul_left _ _
include M
lemma Modulus.base_pos : 0 < B := by
  have h := NeZero.pos Q
  rw [M.eq] at h
  exact Nat.pos_of_ne_zero (left_ne_zero_of_mul h.ne')
lemma phase_nonzero {d : ZMod Q} (hd : ¬ p ∣ d.val) : d * (B:ZMod Q) ≠ 0 := by
  intro hv
  have he : ((d.val * B:ℕ) : ZMod Q) = 0 := by simpa using hv
  rw [ZMod.natCast_eq_zero_iff] at he
  conv at he => lhs; rw [M.eq,mul_comm B]
  exact hd ((Nat.mul_dvd_mul_iff_right M.base_pos).mp he)
lemma periodic_cancel (ψ : DirichletCharacter ℂ B) {d : ZMod Q} (hd : ¬ p ∣ d.val) :
    phaseSum (fun x => ψ (ZMod.castHom M.base (ZMod B) x)) d = 0 := by
  let F (x : ZMod Q) := stdAddChar (d*x) * ψ (ZMod.castHom M.base (ZMod B) x)
  have hx : stdAddChar (d*(B:ZMod Q)) ≠ 1 := by
    intro he
    exact phase_nonzero M hd (ZMod.injective_stdAddChar (by rw [he,AddChar.map_zero_eq_one]))
  have hv : stdAddChar (d*(B:ZMod Q)) * ∑ x, F x = ∑ x, F x := by
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft (B:ZMod Q)) F)
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [F,show ∀ x, (Equiv.addLeft (B:ZMod Q)) x = B+x from fun x => rfl,mul_add,AddChar.map_add_eq_mul,map_add,map_natCast,
      ZMod.natCast_self,zero_add,mul_assoc]
  exact (mul_eq_zero.mp (show (stdAddChar (d*(B:ZMod Q)) - 1) * ∑ x, F x = 0 by
    rw [sub_mul,one_mul,hv,sub_self])).resolve_left (sub_ne_zero.mpr hx)
lemma lift_at (ψ : DirichletCharacter ℂ B) (x : ZMod Q) (hx : ¬ p ∣ x.val) :
    ψ.changeLevel M.base x = ψ (ZMod.castHom M.base (ZMod B) x) := by
  by_cases hu : IsUnit x
  · exact DirichletCharacter.changeLevel_eq_cast_of_dvd ψ M.base hu.unit
  have hb : ¬IsUnit (ZMod.castHom M.base (ZMod B) x) := by
    intro hc
    have hv : IsUnit (x.val : ZMod B) := by
      rw [← map_natCast (ZMod.castHom M.base (ZMod B)),ZMod.natCast_zmod_val]
      exact hc
    have hp : x.val.Coprime p := (M.prime.coprime_iff_not_dvd.mpr hx).symm
    apply hu
    rw [← ZMod.natCast_zmod_val x,ZMod.isUnit_iff_coprime]
    conv => rhs; rw [M.eq]
    exact (ZMod.isUnit_iff_coprime _ _ |>.mp hv).mul_right hp
  rw [MulChar.map_nonunit _ hu,MulChar.map_nonunit _ hb]
lemma zeros_count : (univ.filter (fun x : ZMod Q => p ∣ x.val)).card ≤ B := by
  have hsub : univ.filter (fun x : ZMod Q => p ∣ x.val) ⊆
      (range B).image (fun y => ((p*y:ℕ):ZMod Q)) := by
    intro x hx
    obtain ⟨y,hy⟩ := (mem_filter.mp hx).2
    have hv := x.val_lt
    rw [hy,M.eq,mul_comm B] at hv
    exact mem_image.mpr ⟨y,mem_range.mpr (Nat.lt_of_mul_lt_mul_left hv),by rw [← hy,ZMod.natCast_zmod_val]⟩
  exact (card_le_card hsub).trans (card_image_le.trans (card_range _).le)
lemma lower_gauss (hc : χ.FactorsThrough B) {d : ZMod Q} (hd : ¬ p ∣ d.val) :
    ‖phaseSum χ d‖ ≤ B := by
  have he := periodic_cancel M hc.χ₀ hd
  have H : (∀ x : ZMod Q, p ∣ x.val → χ x = 0) := by
    intro x hx
    apply MulChar.map_nonunit
    rw [← ZMod.natCast_zmod_val x,ZMod.isUnit_iff_coprime]
    intro hh
    exact M.prime.ne_one (Nat.dvd_one.mp (hh.gcd_eq_one ▸ Nat.dvd_gcd hx M.aux))
  rw [← sub_zero (phaseSum χ d),← he,phaseSum,phaseSum,← sum_sub_distrib]
  rw [← sum_filter_of_ne (p:=fun x : ZMod Q => p ∣ x.val) (by
    intro x _ hn
    by_contra h
    apply hn
    have hk : χ x = hc.χ₀ (ZMod.castHom M.base (ZMod B) x) :=
      (congrArg (fun α : DirichletCharacter ℂ Q => α x) hc.eq_changeLevel).trans (lift_at M _ x h)
    rw [hk,sub_self])]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _x ∈ univ.filter (fun x : ZMod Q => p ∣ x.val), (1:ℝ))
  · refine sum_le_sum fun x hx => ?_
    rw [H x (mem_filter.mp hx).2,mul_zero,zero_sub,norm_neg,norm_mul,norm_e,one_mul]
    exact hc.χ₀.norm_le_one _
  simpa using (Nat.cast_le (α:=ℝ)).mpr (zeros_count M)
end GLPrime.Eisen.Delta
end
end

-- Delta.Character
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Delta
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open Rankin (gauss phaseSum gauss_shift gauss_product gauss_ne square_neg)
open Adjoint (parity params A mark conductor)
open Zag (omega)
variable [NeZero Q] {B : ℕ} {ξ : DirichletCharacter ℂ N}
def mask (u : ZMod Q) : ℂ := if IsUnit u then 1 else 0
def phi (Q : ℕ) : ℂ := Q.totient
theorem synthesis (u : ZMod Q) :
    (∑ χ : DirichletCharacter ℂ Q, χ u * gauss χ⁻¹) =
      phi Q * (mask u * stdAddChar u) := by
  by_cases hu : IsUnit u
  · rw [mask,ite_eq_left hu,one_mul,← Equiv.sum_comp (Equiv.inv (DirichletCharacter ℂ Q))
      (fun χ => χ u * gauss χ⁻¹)]
    have hv (χ : DirichletCharacter ℂ Q) : χ⁻¹ u = χ u⁻¹ :=
      Rankin.eval_inv (ZMod.mul_inv_of_unit u hu)
    simp only [Equiv.inv_apply,inv_inv,hv,gauss,gaussSum,mul_sum,← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul,DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu,ite_mul,zero_mul]
    simp [phi]
  rw [mask,ite_eq_right hu,zero_mul,mul_zero]
  exact sum_eq_zero fun χ _ => by rw [MulChar.map_nonunit _ hu,zero_mul]
def row (b : ZMod Q) (χ : DirichletCharacter ℂ Q) :=
  phaseSum (χ⁻¹ : DirichletCharacter ℂ Q) b * gauss χ⁻¹
def back (b u : ZMod Q) :=
  ∑ d : (ZMod Q)ˣ, stdAddChar (b*d.val) * stdAddChar ((d⁻¹: (ZMod Q)ˣ).val*u)
theorem row_eq (b u : ZMod Q) :
    (∑ χ : DirichletCharacter ℂ Q, row b χ * χ u) = phi Q * (mask u * back b u) := by
  have hv (χ : DirichletCharacter ℂ Q) :
      row b χ * χ u = ∑ d : (ZMod Q)ˣ, stdAddChar (b*d.val) *
        (χ ((d⁻¹ : (ZMod Q)ˣ).val*u) * gauss χ⁻¹) := by
    rw [row,phaseSum,Rankin.via_units _ (fun a ha => by
      rw [MulChar.map_nonunit _ ha,mul_zero]),sum_mul,sum_mul]
    refine sum_congr rfl fun d _ => ?_
    rw [Rankin.eval_inv d.mul_inv,map_mul χ]
    ring
  simp_rw [hv]
  rw [sum_comm,back,mul_sum,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  have he : mask ((d⁻¹ : (ZMod Q)ˣ).val*u) = mask u := by
    simp [mask]
  rw [← mul_sum,synthesis,he]
  ring
def out (b u : ZMod Q) := mask b * (mask u * stdAddChar (b⁻¹ * u))
theorem out_eq (b u : ZMod Q) :
    (∑ χ : DirichletCharacter ℂ Q, (χ b * gauss χ) * χ⁻¹ u) = phi Q * out b u := by
  by_cases hb : IsUnit b
  · have hu : IsUnit b⁻¹ := IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _ hb)
    rw [← Equiv.sum_comp (Equiv.inv (DirichletCharacter ℂ Q))
       (fun χ => χ b * gauss χ * χ⁻¹ u)]
    have hh (χ : DirichletCharacter ℂ Q) : χ⁻¹ b * gauss χ⁻¹ * χ u =
        χ (b⁻¹*u) * gauss χ⁻¹ := by
      rw [Rankin.eval_inv (ZMod.mul_inv_of_unit _ hb),map_mul];ring
    simp only [Equiv.inv_apply,inv_inv,hh]
    rw [synthesis]
    simp [out,mask,hb,hu]
  rw [out,mask,ite_eq_right hb,zero_mul,mul_zero]
  exact sum_eq_zero fun χ _ => by rw [MulChar.map_nonunit _ hb,zero_mul,zero_mul]
end GLPrime.Eisen.Delta
end
end

-- Climb.Characters
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open Rankin (gauss gauss_ne)
open DirichletCharacter
open General (combine combine_nat)
variable {B : ℕ} [NeZero B] [NeZero q] [NeZero Q]
  {β : DirichletCharacter ℂ B} {ψ : DirichletCharacter ℂ q} {ξ : DirichletCharacter ℂ N}
lemma rigid_product (h : B.Coprime q) (hb : β.IsPrimitive) (hp : ψ.IsPrimitive) :
    (combine (β,ψ)).IsPrimitive := by
  let d := B.dvd_mul_right q
  let e := q.dvd_mul_left B
  let a := changeLevel d β
  let b := changeLevel e ψ
  have ha : a.conductor = B := (conductor_changeLevel β d).trans hb
  have hc : b.conductor = q := (conductor_changeLevel ψ e).trans hp
  apply Nat.dvd_antisymm (a*b).conductor_dvd_level
  apply h.mul_dvd_of_dvd_of_dvd
  · have u := conductor_mul_dvd_lcm_conductor (a*b) b⁻¹
    rw [mul_inv_cancel_right,ha,conductor_inv,hc] at u
    exact h.dvd_of_dvd_mul_right (u.trans (Nat.lcm_dvd_mul _ _))
  · have u := conductor_mul_dvd_lcm_conductor (a*b) a⁻¹
    rw [mul_comm a b,mul_inv_cancel_right,mul_comm b a,hc,conductor_inv,ha] at u
    exact h.symm.dvd_of_dvd_mul_right (u.trans (Nat.lcm_dvd_mul _ _))
lemma square_base (h : ∀ p : ℕ, p.Prime → p ∣ B → p^2 ∣ B) :
    ∃ χ : DirichletCharacter ℂ B, χ.IsPrimitive := by
  have ht : ∃ χ : DirichletCharacter ℂ B, gauss χ ≠ 0 := by
    by_contra! ht
    have hv := Delta.synthesis (1:ZMod B)
    have hh : stdAddChar (1:ZMod B) ≠ 0 := norm_ne_zero_iff.mp (by rw [Delta.norm_e];norm_num)
    have hu : (B.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos B)).ne'
    simp [Delta.phi,ht,Delta.mask,hh,hu] at hv
  obtain ⟨χ,hχ⟩ := ht
  refine ⟨χ,?_⟩
  by_contra hn
  obtain ⟨s,hs⟩ := χ.conductor_dvd_level
  have hu : s ≠ 1 := fun e => by rw [e,mul_one] at hs;exact hn hs.symm
  obtain ⟨r,hr,t,ht⟩ := Nat.exists_prime_and_dvd hu
  let m := χ.conductor*t
  have he : B = m*r := by rw [hs,ht];dsimp [m];ring
  have hc : χ.FactorsThrough m :=
    χ.factorsThrough_conductor.mono _ (dvd_mul_right _ _) (he ▸ dvd_mul_right _ _)
  have hsq := h r hr (he ▸ dvd_mul_left _ _)
  rw [he,sq] at hsq
  exact hχ (Delta.missing he hr ((Nat.mul_dvd_mul_iff_right hr.pos).mp hsq) hc)
end GLPrime.Eisen.Climb
end
end

-- Climb.Family
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open Rankin (gauss gauss_ne)
open DirichletCharacter
open General (combine combine_nat)
variable {B : ℕ} [NeZero B] [NeZero q] [NeZero Q]
  {β : DirichletCharacter ℂ B} {ψ : DirichletCharacter ℂ q} {ξ : DirichletCharacter ℂ N}
lemma not_quad (hα : χ.IsPrimitive) (hr : 2 < r) (he : r^2 ∣ Q) : χ^2 ≠ 1 := by
  obtain ⟨m,hm⟩ := he
  have hy : ((r*m:ℕ):ZMod Q)^2 = 0 := by
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
    exact ⟨m,by rw [hm];ring⟩
  have hx : ((2*(r*m):ℕ):ZMod Q)^2 = 0 := by
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
    exact ⟨4*m,by rw [hm];ring⟩
  intro h
  apply gauss_ne χ hα
  apply Delta.vanish hx
  · intro v
    have hv := nilpotent_unit hy v
    have hd : (1+((r*m:ℕ):ZMod Q)*v)^2 = 1+((2*(r*m):ℕ):ZMod Q)*v := by
      push_cast at hy ⊢
      linear_combination v^2 * hy
    rw [← hd,map_pow,← MulChar.pow_apply' χ (by decide),h,MulChar.one_apply hv]
  rw [Ne,ZMod.natCast_eq_zero_iff]
  have hm' : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ NeZero.pos Q : 0 < r^2*m)
  apply Nat.not_dvd_of_pos_of_lt (by positivity)
  rw [hm,sq,mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right hr (by positivity)
structure Base (N B : ℕ) (β : DirichletCharacter ℂ B) : Prop where
  prim : β.IsPrimitive
  level : N^2 ∣ B
  factor : ∃ r, 2 < r ∧ r^2 ∣ B
lemma base_exists (hN : 0 < N) (hp : p.Prime) (hn : ¬ p ∣ N) :
    ∃ B : ℕ, 0 < B ∧ ¬ p ∣ B ∧ ∃ β : DirichletCharacter ℂ B, Base N B β := by
  obtain ⟨r,hr,hr'⟩ := Nat.exists_infinite_primes (p+3)
  have hh := hr'.pos
  have hb : 0 < (N*r)^2 := by positivity
  have hi : ¬p ∣ r := fun h => by have := (Nat.prime_dvd_prime_iff_eq hp hr').mp h;omega
  let _ : NeZero ((N*r)^2) := ⟨hb.ne'⟩
  obtain ⟨β,hβ⟩ := square_base (B:=(N*r)^2) (fun q hq hd =>
    pow_dvd_pow_of_dvd (hq.dvd_of_dvd_pow hd) _)
  exact ⟨_,hb,fun h => (hp.dvd_mul.mp (hp.dvd_of_dvd_pow h)).elim hn hi,β,
    hβ,pow_dvd_pow_of_dvd (dvd_mul_right _ _) _,r,by omega,
    pow_dvd_pow_of_dvd (dvd_mul_left _ _) _⟩
lemma Base.partner (hb : Base N B β) (hp : q.Prime) (hc : B.Coprime q) (hv : ψ ≠ 1) :
    (combine (β,ψ)).IsPrimitive ∧ combine (β,ψ)^2 ≠ 1 := by
  have hu : ψ.IsPrimitive :=
    (Nat.dvd_prime hp).mp ψ.conductor_dvd_level |>.resolve_left (mt
      (eq_one_iff_conductor_eq_one (χ:=ψ)).mpr hv)
  have ht := rigid_product hc hb.prim hu
  obtain ⟨r,hr,hd⟩ := hb.factor
  exact ⟨ht,not_quad ht hr (hd.trans (B.dvd_mul_right q))⟩
end GLPrime.Eisen.Climb
end
end

-- Quartic.Orthogonal
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter GLPrime.Smooth GLPrime.Smooth.Smoothed
section
variable (q : ℕ) [NeZero q]
theorem orthogonal (i j : ℕ) :
    (∑ χ : DirichletCharacter ℂ q, conj (χ i)*χ j) =
      if i.Coprime q ∧ i ≡ j [MOD q] then (q.totient:ℂ) else 0 := by
  by_cases hi : i.Coprime q
  · have hu := (ZMod.isUnit_iff_coprime i q).mpr hi
    have he (χ : DirichletCharacter ℂ q) : conj (χ i) = χ (i:ZMod q)⁻¹ := by
      rw [Rankin.char_conj,MulChar.inv_apply]
      congr 1
      exact (ZMod.inv_eq_of_mul_eq_one q _ _ (Ring.mul_inverse_cancel _ hu)).symm
    simp_rw [he,sum_char_inv_mul_char_eq ℂ hu]
    simp only [ZMod.natCast_eq_natCast_iff]; split_ifs <;> first | rfl | tauto
  have h : ¬IsUnit (i:ZMod q) := mt (ZMod.isUnit_iff_coprime i q).mp hi
  simp [MulChar.map_nonunit _ h,hi]
end
def spectrum (q : ℕ) (χ : DirichletCharacter ℂ q) (b : ℕ → ℂ) := ∑' n : ℕ, χ n * b n
variable {q d : ℕ} {f g : ℕ → ℂ}
def product (f g : ℕ → ℂ) (p : ℕ × ℕ) := conj (f p.1)*g p.2
theorem product_sum (hf : Summable f) (hg : Summable g) : Summable (product f g) := by
  have hc : Summable (fun n => ‖conj (f n)‖) := by simpa using hf.norm
  exact (hc.mul_norm hg.norm).of_norm
theorem product_tsum (hf : Summable f) (hg : Summable g) :
    (∑' p, product f g p) = conj (∑' n, f n) * (∑' n, g n) := by
  have hc : Summable (fun n => conj (f n)) := by
    apply Summable.of_norm
    simpa using hf.norm
  rw [conj_tsum]
  exact (hc.tsum_mul_tsum hg (product_sum hf hg)).symm
def reduced (q : ℕ) (f g : ℕ → ℂ) :=
  ∑' p : ℕ × ℕ, if p.1.Coprime q ∧ p.1 ≡ p.2 [MOD q] then product f g p else 0
def corr (q : ℕ) (f g : ℕ → ℂ) :=
  ∑' p : ℕ × ℕ, if p.1 ≡ p.2 [MOD q] then product f g p else 0
def times (d : ℕ) (f : ℕ → ℂ) (n : ℕ) := f (d*n)
theorem times_sum (hd : 0 < d) (hf : Summable f) : Summable (times d f) :=
  hf.comp_injective (show Function.Injective (fun n => d*n) from
    fun _ _ e => Nat.eq_of_mul_eq_mul_left hd e)
theorem marked_sum (χ : DirichletCharacter ℂ q) (hf : Summable f) :
    Summable (fun n : ℕ => χ n * f n) := by
  apply Summable.of_norm_bounded hf.norm
  intro n
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
variable [NeZero q]
theorem reduced_eq (hf : Summable f) (hg : Summable g) :
    reduced q f g = (∑ χ : DirichletCharacter ℂ q, conj (spectrum q χ f)*spectrum q χ g)/q.totient := by
  have hq : (q.totient:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  let u := fun χ : DirichletCharacter ℂ q => product (fun n : ℕ => χ n*f n) (fun n : ℕ => χ n*g n)
  have h (χ : DirichletCharacter ℂ q) :
      conj (spectrum q χ f)*spectrum q χ g = ∑' p, u χ p :=
    (product_tsum (marked_sum χ hf) (marked_sum χ hg)).symm
  simp_rw [h]
  rw [eq_div_iff hq,← Summable.tsum_finsetSum (f:=u)
    (fun χ _ => product_sum (marked_sum χ hf) (marked_sum χ hg)),reduced,← tsum_mul_right]
  refine tsum_congr (fun p => ?_)
  have hs (χ) : u χ p = conj (χ (p.1:ZMod q)) * χ (p.2:ZMod q) * product f g p := by
    simp only [u,product,map_mul]; ring
  simp_rw [hs,← sum_mul,orthogonal]
  split <;> ring
namespace Band
variable {m n c : ℕ}
theorem dist_dvd : m ≡ n [MOD c] ↔ c ∣ m.dist n := by
  rcases le_total m n with h|h
  · rw [Nat.dist_eq_sub_of_le h,Nat.modEq_iff_dvd' h]
  rw [Nat.dist_eq_sub_of_le_right h,Nat.ModEq.comm,Nat.modEq_iff_dvd' h]
end Band
end GLPrime.Eisen.Quartic
end
end

-- Delta.Root
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Delta
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open Rankin (gauss phaseSum gauss_shift gauss_product gauss_ne square_neg)
open Adjoint (parity params A mark conductor)
open Zag (omega)
variable [NeZero Q] {B : ℕ} {ξ : DirichletCharacter ℂ N}
def unitRoot (v : Bool) := Complex.I ^ (if v then 0 else 1 : ℕ)
def scalar (h : N ∣ Q) (ξ : DirichletCharacter ℂ N) :=
  ξ.changeLevel h (-1) * (Q:ℂ)^(1/2 : ℂ)
def reflected (b : ZMod Q) (h : N ∣ Q) (ξ : DirichletCharacter ℂ N)
    (χ : DirichletCharacter ℂ Q) :=
  scalar h ξ * unitRoot (parity χ) * (χ b * gauss χ)
lemma root_eq (χ : DirichletCharacter ℂ Q) :
    χ.rootNumber = gauss χ / unitRoot (parity χ) / (Q:ℂ)^(1/2 : ℂ) := by
  simp [DirichletCharacter.rootNumber,parity,unitRoot,gauss]
lemma unitRoot_ne (v : Bool) : unitRoot v ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
lemma scalar_norm (h : N ∣ Q) (ξ : DirichletCharacter ℂ N) :
    ‖scalar h ξ‖ = Real.sqrt Q := by
  have hh : ‖ξ.changeLevel h (-1)‖ = 1 := (ξ.changeLevel h).unit_norm_eq_one (isUnit_one.neg).unit
  rw [scalar,norm_mul,hh,one_mul,
    ← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (NeZero.pos Q)),
    Complex.div_ofNat_re,Complex.one_re,Real.sqrt_eq_rpow]
lemma cancel_root (h : N ∣ Q) (ξ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) :
    (gauss χ⁻¹)^2 * omega χ h ξ =
      scalar h ξ * unitRoot (parity χ) * gauss χ := by
  have hg := gauss_ne χ hχ
  have hq : (Q:ℂ) ≠ 0 := Zag.q_ne
  have hp := unitRoot_ne (parity χ)
  have hq' : (Q:ℂ)^(1/2:ℂ) ≠ 0 := Zag.q_power _
  have hh : (gauss χ)^2 * (gauss χ⁻¹)^2 = (Q:ℂ)^2 := by
    rw [← mul_pow,gauss_product χ hχ,mul_pow,square_neg,one_mul]
  rw [omega,root_eq,Rankin.root,Rankin.factor,scalar]
  field_simp
  linear_combination (ξ.changeLevel h (-1)) * hh
theorem row_reflect (h : N ∣ Q) (ξ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive)
    (b : ZMod Q) : row b χ * omega χ h ξ = reflected b h ξ χ := by
  rw [row,gauss_shift _ hχ.inv,inv_inv,mul_assoc (χ b),← sq,mul_assoc,
    cancel_root h ξ hχ,reflected]
  ring
lemma reflected_norm (h : N ∣ Q) (ξ : DirichletCharacter ℂ N) (b : ZMod Q) :
    ‖reflected b h ξ χ‖ ≤ Real.sqrt Q * ‖gauss χ‖ := by
  have hh (v : Bool) : ‖unitRoot v‖ = 1 := by cases v <;> simp [unitRoot]
  rw [reflected,norm_mul,norm_mul,scalar_norm,hh,mul_one,norm_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _))
    (Real.sqrt_nonneg _)
end GLPrime.Eisen.Delta
end
end

end Ogp01AnglesTypicalProof
