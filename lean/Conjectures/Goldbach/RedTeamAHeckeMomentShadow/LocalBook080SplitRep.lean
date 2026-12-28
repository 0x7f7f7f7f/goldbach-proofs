import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalBook054SmoothedMass
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from goldbach-proofs (Apache-2.0), Ogp01AnglesFixed.
Source modules include Book080SplitRep.
The imports, selections and namespaces are specialized to the discriminant. -/
namespace DeltaShadowAngles
open Ogp01AnglesFixedProof Ogp01AnglesFixedProof.GLPrime

-- SplitRep.Law
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Pseudo
open GLPrime.CubicTrace
open scoped Matrix
variable {G K : Type*} [Group G] [Field K] [CharZero K]
  {t : G → K} {d : G →* K} {c x y z : G}
structure OddLaw (t : G → K) (d : G →* K) (c : G) : Prop extends Law t d where
  invol : c^2 = 1
  sign : d c = -1
namespace OddLaw
variable (l : OddLaw t d c)
def up (c : G) (t : G → K) (x : G) : K := (t x + t (c*x))/2
def down (c : G) (t : G → K) (x : G) : K := (t x - t (c*x))/2
def link (c : G) (t : G → K) (x y : G) : K :=
  up c t (x*y) - up c t x * up c t y
include l
lemma inv_c : c⁻¹ = c := inv_eq_of_mul_eq_one_right (by rw [← sq,l.invol])
lemma zero : t c = 0 := by
  have h := l.toLaw.flip c
  rw [l.inv_c,l.sign] at h
  linear_combination h / 2
lemma up_one : up c t 1 = 1 := by rw [up,mul_one,l.zero,l.one];norm_num
lemma down_one : down c t 1 = 1 := by rw [down,mul_one,l.zero,l.one];norm_num
lemma inverse (x : G) : down c t x = d x * up c t x⁻¹ := by
  have h := l.toLaw.flip (c*x)
  rw [map_mul,l.sign,mul_inv_rev,l.inv_c,l.central x⁻¹ c] at h
  rw [down,up]
  linear_combination (l.toLaw.flip x) / 2 - h / 2
lemma product_c (x y : G) :
    t x * t (c*y) = t (x*c*y) - d y * t (c*x*y⁻¹) := by
  rw [l.product,map_mul,l.sign,mul_inv_rev,l.inv_c,← mul_assoc,← mul_assoc x y⁻¹,l.central _ c]
  simp only [mul_assoc]
  ring
lemma plus (x y : G) :
    t (x*y) + t (c*x*y) + t (x*c*y) + t (c*x*c*y) =
      (t x + t (c*x)) * (t y + t (c*y)) := by
  have h := l.product_c (c*x) y
  rw [← mul_assoc c c,← sq,l.invol,one_mul] at h
  linear_combination - l.product x y - l.product (c*x) y - l.product_c x y - h
lemma minus (x y : G) :
    t (x*y) - t (c*x*y) - t (x*c*y) + t (c*x*c*y) =
      (t x - t (c*x)) * (t y - t (c*y)) := by
  have h := l.product_c (c*x) y
  rw [← mul_assoc c c,← sq,l.invol,one_mul] at h
  linear_combination - l.product x y + l.product (c*x) y + l.product_c x y - h
end OddLaw
end GLPrime.Pseudo
end
end

-- SplitRep.Three
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Pseudo
variable {G K : Type*} [Group G] [Field K] [CharZero K]
  {t : G → K} {d : G →* K} {c x y z : G}
open scoped Matrix
open GLPrime.CubicTrace
namespace OddLaw
variable (l : OddLaw t d c)
include l
lemma insert_plus (x y : G) :
    up c t (x*y) + up c t (x*c*y) = 2*up c t x*up c t y := by
  have h := l.plus x y
  simp only [up,← mul_assoc]
  linear_combination h/2
lemma insert_minus (x y z : G) :
    up c t (x*y*z) - up c t (x*c*y*z) - up c t (x*y*c*z) + up c t (x*c*y*c*z) =
      (up c t (x*z) - up c t (x*c*z)) * (t y - t (c*y)) := by
  have m (w : G) : t (w*y*z)-t (w*c*y*z)-t (w*y*c*z)+t (w*c*y*c*z) =
      (t (w*z)-t (w*c*z))*(t y-t (c*y)) := by
    have h := l.minus (z*w) y
    simp only [← mul_assoc] at h
    rw [l.central (w*y) z,l.central (w*c*y) z,
      mul_assoc (w*y) c z,l.central (w*y) (c*z),
      mul_assoc (w*c*y) c z,l.central (w*c*y) (c*z),
      l.central w z,mul_assoc w c z,l.central w (c*z)]
    simp only [← mul_assoc]
    linear_combination h
  simp only [up,← mul_assoc]
  linear_combination (m x)/2 + (m (c*x))/2
lemma link_right (x y z : G) : link c t x (y*z) =
    link c t x y * up c t z + down c t y * link c t x z := by
  have h := l.insert_plus x (y*z)
  have hu := l.insert_plus (x*c*y) z
  have hv := l.insert_plus (x*y) z
  have hm := l.insert_minus x y z
  simp only [← mul_assoc] at h
  rw [link,link,link,down,← mul_assoc]
  linear_combination hm/4 + h/2 + hv/4 - hu/4 - (up c t z)*(l.insert_plus x y)/2 -
    (t y-t (c*y))*(l.insert_plus x z)/4
lemma link_left (x y z : G) : link c t (x*y) z =
    up c t x * link c t y z + link c t x z * down c t y := by
  have h := l.link_right x y z
  simp only [link,mul_assoc] at h ⊢
  linear_combination h
lemma down_defect (x y z w : G) :
    link c t x y * link c t z w =
      (down c t (y*z) - down c t y * down c t z) * link c t x w := by
  have h := l.link_right x y (z*w)
  rw [← mul_assoc y,l.link_right x (y*z),l.link_right x y z,l.link_right x z] at h
  simp only [link] at h ⊢
  linear_combination -h
end OddLaw
end GLPrime.Pseudo
end
end

-- SplitRep.Rows
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Pseudo
variable {G K : Type*} [Group G] [Field K] [CharZero K]
  {t : G → K} {d : G →* K} {c x y z : G}
open scoped Matrix
open GLPrime.CubicTrace
namespace OddLaw
variable (l : OddLaw t d c)
variable {b e : G → K}
structure Rows (t : G → K) (c : G) (b e : G → K) : Prop where
  one_b : b 1 = 0
  one_e : e 1 = 0
  grow : ∀ x y, link c t x y = b x * e y
  left : ∀ x y, b (x*y) = up c t x * b y + b x * down c t y
  right : ∀ x y, e (x*y) = e x * up c t y + down c t x * e y
  diag : ∀ x y, down c t (x*y) = e x * b y + down c t x * down c t y
include l
lemma rows_zero (h : ∀ x y, link c t x y = 0) : Rows t c 0 0 := by
  refine ⟨rfl,rfl,fun x y => by simp [h],fun x y => by simp,fun x y => by simp,?_⟩
  intro x y
  have ht := sub_eq_zero.mp (show up c t (y⁻¹*x⁻¹) - up c t y⁻¹ * up c t x⁻¹ = 0 from h _ _)
  simp only [Pi.zero_apply,zero_mul,zero_add,l.inverse,mul_inv_rev,map_mul,ht]
  ring
lemma rows_ne {u v : G} (h : link c t u v ≠ 0) :
    Rows t c (fun x => link c t x v / link c t u v) (fun y => link c t u y) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [link,l.up_one]
  · simp [link,l.up_one]
  · intro x y
    have ha := l.down_defect u v x y
    have hb := l.down_defect u v x v
    rw [mul_comm (link c t u v)] at hb
    have he := mul_right_cancel₀ h hb
    rw [← he] at ha
    field_simp
    linear_combination ha
  · intro x y
    rw [l.link_left]
    ring
  · exact fun x y => l.link_right u x y
  · intro x y
    field_simp
    linear_combination -l.down_defect u x y v
lemma determinant (x : G) : up c t x * down c t x - link c t x x = d x := by
  have hx := l.product x x
  have hy := l.product (c*x) x
  rw [mul_inv_cancel,l.one] at hx
  rw [mul_assoc c x x⁻¹,mul_inv_cancel,mul_one,l.zero,mul_zero,add_zero] at hy
  simp only [link,up,down,← mul_assoc]
  linear_combination hx/2 + hy/2
end OddLaw
end GLPrime.Pseudo
end
end

-- SplitRep.Matrix
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Pseudo
variable {G K : Type*} [Group G] [Field K] [CharZero K]
  {t : G → K} {d : G →* K} {c x y z : G}
open scoped Matrix
open GLPrime.CubicTrace
namespace OddLaw
variable (l : OddLaw t d c)
variable {b e : G → K}
def rep (l : OddLaw t d c) (h : Rows t c b e) : G →* Matrix (Fin 2) (Fin 2) K where
  toFun x := !![up c t x,b x;e x,down c t x]
  map_one' := by
    rw [l.up_one,l.down_one,h.one_b,h.one_e]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' x y := by
    have hu := h.grow x y
    rw [link,sub_eq_iff_eq_add] at hu
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_two,hu,h.left,h.right,h.diag] <;> ring
lemma trace_rep (h : Rows t c b e) (x : G) : (l.rep h x).trace = t x := by
  simp [rep,Matrix.trace,Fin.sum_univ_two,up,down]
  ring
lemma det_rep (h : Rows t c b e) (x : G) : (l.rep h x).det = d x := by
  simpa [rep,Matrix.det_fin_two,h.grow] using l.determinant x
variable [TopologicalSpace G] [ContinuousMul G] [TopologicalSpace K] [IsTopologicalRing K]
lemma continuous_rep (h : Rows t c b e) (ht : Continuous t)
    (hb : Continuous b) (he : Continuous e) : Continuous (l.rep h) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j
  · change Continuous (fun x => up c t x)
    unfold up
    simp only [div_eq_mul_inv]
    fun_prop
  · exact hb
  · exact he
  · change Continuous (fun x => down c t x)
    unfold down
    simp only [div_eq_mul_inv]
    fun_prop
def Depends (t : G → K) (f : G → K) :=
  ∀ g y, (∀ x z, t (x*g*z) = t (x*y*z)) → f g = f y
lemma up_dep (c : G) (t : G → K) (g y : G) (h : ∀ x z, t (x*g*z) = t (x*y*z))
    (x z : G) : up c t (x*g*z) = up c t (x*y*z) := by
  simp only [up,← mul_assoc,h]
lemma rep_dep (h : Rows t c b e) (hb : Depends t b) (he : Depends t e)
    (g y : G) (hu : ∀ x z, t (x*g*z) = t (x*y*z)) : l.rep h g = l.rep h y := by
  have hv : t g = t y := by simpa using hu 1 1
  have hw : t (c*g) = t (c*y) := by simpa using hu c 1
  simp [rep,up,down,hv,hw,hb g y hu,he g y hu]
include l in
theorem matrix (ht : Continuous t) :
    ∃ ρ : G →* Matrix (Fin 2) (Fin 2) K, Continuous ρ ∧
      (∀ x, (ρ x).trace = t x) ∧ (∀ x, (ρ x).det = d x) ∧
      ∀ g y, (∀ x z, t (x*g*z) = t (x*y*z)) → ρ g = ρ y := by
  have build (b e : G → K) (h : Rows t c b e) (hb : Continuous b) (he : Continuous e) (hb' : Depends t b) (he' : Depends t e) :
      ∃ ρ : G →* Matrix (Fin 2) (Fin 2) K, Continuous ρ ∧
        (∀ x, (ρ x).trace = t x) ∧ (∀ x, (ρ x).det = d x) ∧
      ∀ g y, (∀ x z, t (x*g*z) = t (x*y*z)) → ρ g = ρ y :=
    ⟨l.rep h,l.continuous_rep h ht hb he,l.trace_rep h,l.det_rep h,l.rep_dep h hb' he'⟩
  by_cases h : ∀ x y, link c t x y = 0
  · exact build 0 0 (l.rows_zero h) continuous_const continuous_const
      (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  push_neg at h
  obtain ⟨u,v,h⟩ := h
  exact build _ _ (l.rows_ne h)
    (by unfold link up;simp only [div_eq_mul_inv];fun_prop)
    (by unfold link up;simp only [div_eq_mul_inv];fun_prop)
    (by
      intro g y hg
      have hu : up c t g = up c t y := by simpa using up_dep c t _ _ hg 1 1
      have hv : up c t (g*v) = up c t (y*v) := by simpa using up_dep c t _ _ hg 1 v
      simp only [link,hu,hv])
    (by
      intro g y hg
      have hu : up c t g = up c t y := by simpa using up_dep c t _ _ hg 1 1
      have hv : up c t (u*g) = up c t (u*y) := by simpa using up_dep c t _ _ hg u 1
      simp only [link,hu,hv])
end OddLaw
end GLPrime.Pseudo
end
end

-- Double.Lift
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} {K : Type} [CommRing K]
variable {φ : S →+* K} {C₀ : DM.SL → ℂ[X]}
open GLPrime.ModularField (stable)
variable {d : ℕ} 
open DM (reduce reduce_apply)
open Matrix.SpecialLinearGroup
open GLPrime.ModularField (rep rep_det Lifts corrected BaseAt Covers indexPerm covers_exists)
variable {J : ZMod p → ℤ} {t s : Option (ZMod p)} {r : K}
open Registry (shift shift_left diag diag_eq)
lemma lift_upper [NeZero M] {a b c : ZMod M} (h : a * c = 1) :
    ∃ X : DM.SL, (reduce M X).val = !![a,b;0,c] := by
  let u : (ZMod M)ˣ := ⟨c,a,by rw [mul_comm,h],h⟩
  let Y := shift (b * a) * diag u
  refine ⟨DM.lift Y,?_⟩
  change (DM.label M (DM.lift Y)).val.val = _
  rw [DM.label_lift]
  unfold Y
  rw [shift_left,diag_eq]
  change !![1,b*a;0,1] * !![a,0;0,c] = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,mul_assoc,h]
def Scaled (M p : ℕ) (R : Mat2) (A : DM.SL) :=
  ∀ i j, (R i j : ZMod M) = (p:ZMod M) * (A i j : ZMod M)
lemma scale_lift [NeZero M] (hu : p.Coprime M) (hr : R.det = (p:ℤ)^2) (hc : R 1 0 = 0) :
    ∃ X : DM.SL, Scaled M p R X := by
  let u := ZMod.unitOfCoprime p hu
  let v := (u⁻¹).val
  have hv : (p:ZMod M)*v = 1 := u.mul_inv
  have hs : (R 0 0 : ZMod M) * (R 1 1 : ZMod M) = (p:ZMod M)^2 := by
    rw [Matrix.det_fin_two,hc,mul_zero,sub_zero] at hr
    exact_mod_cast congrArg (Int.cast (R:=ZMod M)) hr
  have h : (v*(R 0 0:ZMod M))*(v*(R 1 1:ZMod M)) = 1 := by
    rw [mul_mul_mul_comm,hs,← sq,← mul_pow,mul_comm,hv,one_pow]
  obtain ⟨X,hX⟩ := lift_upper (b:=v*(R 0 1:ZMod M)) h
  refine ⟨X,fun i j => ?_⟩
  rw [← reduce_apply,hX]
  fin_cases i <;> fin_cases j <;> simp [← mul_assoc,hv,hc]
lemma Scaled.of_dvd (h : Scaled M p R A) (hn : N ∣ M) : Scaled N p R A := by
  intro i j
  simpa only [map_mul,map_intCast,map_natCast] using congrArg (ZMod.castHom hn (ZMod N)) (h i j)
lemma Scaled.member (h : Scaled (N*d) p R A)
    (hp : (p:ZMod N) = 1) (hs : stable N R) : A ∈ Gamma1 N := by
  have he := h.of_dvd (dvd_mul_right N d)
  exact stable.mem ⟨by simpa [hp] using (he 0 0).symm.trans hs.1,
    by simpa [hp] using (he 1 0).symm.trans hs.2⟩
end GLPrime.Eich
end
end

-- Double.Scale
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} {K : Type} [CommRing K]
variable {φ : S →+* K} {C₀ : DM.SL → ℂ[X]}
open GLPrime.ModularField (stable)
variable {d : ℕ} 
open DM (reduce reduce_apply)
open Matrix.SpecialLinearGroup
open GLPrime.ModularField (rep rep_det Lifts corrected BaseAt Covers indexPerm covers_exists)
variable {J : ZMod p → ℤ} {t s : Option (ZMod p)} {r : K}
namespace Scaled
lemma right (h : Scaled M p R A) (B : DM.SL) : Scaled M p (R*B.val) (A*B) := by
  intro i j
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,Int.cast_add,
    Int.cast_mul]
  unfold Scaled at h
  simp only [h]
  ring
lemma left (h : Scaled M p R A) (B : DM.SL) : Scaled M p (B.val*R) (B*A) := by
  intro i j
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,Int.cast_add,
    Int.cast_mul]
  unfold Scaled at h
  simp only [h]
  ring
lemma cancel (h : Scaled M p R A) (h' : Scaled M p R B) (hu : p.Coprime M) :
    reduce M A = reduce M B := by
  ext i j
  exact (ZMod.unitOfCoprime p hu).isUnit.mul_left_cancel ((h i j).symm.trans (h' i j))
lemma cut (h : Scaled M p R A) (hm : (M:K) = 0) (v : Periods S f C₀) (φ : S →+* K)
    (D : DM.SL) : v.reduced φ D R = (p:K)^w * v.reduced φ D A.val := by
  apply DefinedOver.cut_scale
  intro i
  simpa only [map_mul,map_intCast,map_natCast] using congrArg (ZMod.castHom (ringChar.dvd hm) K) (h i 0)
end Scaled
lemma rep_scaled [NeZero N] [NeZero d] (hu : p.Coprime (N*d)) (hp : (p:ZMod N) = 1)
    (J : ZMod p → ℤ) (s t : Option (ZMod p)) :
    ∃ X : Gamma1 N, Scaled d p (rep p J s * rep p J t) X.val := by
  have hs (i) : stable N (rep p J i) := by cases i <;> simp [stable,rep,hp]
  obtain ⟨X,hX⟩ := scale_lift (R:=rep p J s * rep p J t) hu
    (by rw [Matrix.det_mul,rep_det,rep_det,sq])
    (by cases s <;> cases t <;> simp [rep,Matrix.mul_apply,Fin.sum_univ_two])
  exact ⟨⟨X,hX.member hp ((hs _).mul (hs _))⟩,hX.of_dvd (dvd_mul_left d N)⟩
end GLPrime.Eich
end
end

-- Double.Single
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} {K : Type} [CommRing K]
variable {φ : S →+* K} {C₀ : DM.SL → ℂ[X]}
open GLPrime.ModularField (stable)
variable {d : ℕ} 
open DM (reduce reduce_apply)
open Matrix.SpecialLinearGroup
open GLPrime.ModularField (rep rep_det Lifts corrected BaseAt Covers indexPerm covers_exists)
variable {J : ZMod p → ℤ} {t s : Option (ZMod p)} {r : K}
variable [NeZero N] [Fact p.Prime] {a : S}
  {A₀ B₀ : Gamma1 N} {T₀ : Option (ZMod p) → Gamma1 N}
namespace Periods
variable (h : Periods S f C₀) (φ : S →+* K)
omit [NeZero N] in
lemma split (i : Option (ZMod p)) : corrected J (1:DM.SL) i = rep p J i := by
  cases i <;> simp [corrected,ModularField.adjust]
omit [NeZero N] in
include h in
lemma ident : C₀ 1 = 0 := by
  have ht := h.column (one_mem (Gamma1 N))
  rw [Matrix.SpecialLinearGroup.coe_one] at ht
  exact ht.unique (.one _ _ _)
lemma single (hN : 5 ≤ N) (hc : p.Coprime N) (hp : (p:ZMod N) = 1)
    (ha : IsHeckeEigenformAtχ f p a.val) (hl : Lifts J)
    (ht : Covers J 1 A₀ T₀) (U : Mat2) :
    ∑ t, h.reduced φ (T₀ t).val (rep p J (indexPerm p A₀.val t) * U) =
      φ a * h.reduced φ A₀.val U := by
  have hb : BaseAt p (1:Gamma0 N) := by simp [BaseAt,hp]
  have he := h.hecke hN (dvd_refl _) hc ha hl hb ht
  simp only [Subgroup.coe_one,split,h.ident,correction,map_zero,sub_zero,add_zero] at he
  have hv := congrArg (slice w U) he
  simp only [map_sum,slice_act,map_smul,smul_eq_mul] at hv
  unfold reduced
  rw [← map_sum,← map_mul]
  congr 1
  apply S.subtype_injective
  simp only [map_sum,map_mul,Subring.subtype_apply,DefinedOver.cut_val]
  exact hv
omit [NeZero N] in
lemma move (ht : Covers J 1 A₀ T₀) (i : Option (ZMod p)) :
    rep p J i * A₀.val.val =
      (T₀ i).val.val * rep p J (indexPerm p A₀.val i) := by
  simpa only [Subgroup.coe_one,split] using ht i
end Periods
end GLPrime.Eich
end
end

-- Double.Compare
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} {K : Type} [CommRing K]
variable {φ : S →+* K} {C₀ : DM.SL → ℂ[X]}
open GLPrime.ModularField (stable)
variable {d : ℕ} 
open DM (reduce reduce_apply)
open Matrix.SpecialLinearGroup
open GLPrime.ModularField (rep rep_det Lifts corrected BaseAt Covers indexPerm covers_exists)
variable {J : ZMod p → ℤ} {t s : Option (ZMod p)} {r : K}
namespace Periods
variable (h : Periods S f C₀) (φ : S →+* K)
  (hd : (d:K) = 0) (hc : N.Coprime d)
  (hv : ∀ X ∈ Gamma1 (N*d), r * h.reduced φ X 1 = 0)
  (hu : p.Coprime d)
include hd hc hv in
lemma equivalent_at (ha : A ∈ Gamma1 N) (hb : B ∈ Gamma1 N) (he : reduce d A = reduce d B)
    (X : Gamma1 N) : r * h.reduced φ A X.val.val = r * h.reduced φ B X.val.val := by
  have ht := h.reduced_equivalent φ hd hc hv (mul_mem ha X.property) (mul_mem hb X.property)
    (by rw [map_mul,map_mul,he])
  rw [h.reduced_law φ ha,h.reduced_law φ hb,mul_one,mul_add,mul_add] at ht
  exact add_right_cancel ht
include hd hc hv hu in
lemma scaled_move (X Y Z F G : Gamma1 N)
    (hx : Scaled d p R X.val) (hy : Scaled d p U Y.val)
    (he : R * F.val.val = Z.val.val * U) :
    r * h.reduced φ Z.val (U * G.val.val) =
      (p:K)^w * ((r * h.reduced φ X.val (F.val.val * G.val.val) -
      r * h.reduced φ Y.val G.val.val) + r * h.reduced φ F.val G.val.val) := by
  have hj := hx.right F.val
  rw [he] at hj
  have ht := h.equivalent_at φ hd hc hv (mul_mem X.property F.property)
    (mul_mem Z.property Y.property) (hj.cancel (hy.left Z.val) hu) G
  rw [h.reduced_law φ X.property,h.reduced_law φ Z.property,mul_add,mul_add] at ht
  rw [(hy.right G.val).cut hd h φ,Matrix.SpecialLinearGroup.coe_mul,mul_left_comm r]
  congr 1
  linear_combination -ht
end Periods
end GLPrime.Eich
end
end

-- Double.Square
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} {K : Type} [CommRing K]
variable {φ : S →+* K} {C₀ : DM.SL → ℂ[X]}
open GLPrime.ModularField (stable)
variable {d : ℕ} 
open DM (reduce reduce_apply)
open Matrix.SpecialLinearGroup
open GLPrime.ModularField (rep rep_det Lifts corrected BaseAt Covers indexPerm covers_exists)
variable {J : ZMod p → ℤ} {t s : Option (ZMod p)} {r : K}
variable {a : S} 
  {X : Option (ZMod p) → Option (ZMod p) → Gamma1 N}
  {F G : Gamma1 N}
  {Y : Option (ZMod p) → Gamma1 N}
  {Z : Option (ZMod p) → Option (ZMod p) → Gamma1 N}
namespace Periods
variable (h : Periods S f C₀) (φ : S →+* K)
  (hd : (d:K) = 0) (hc : N.Coprime d)
  (hv : ∀ X ∈ Gamma1 (N*d), r * h.reduced φ X 1 = 0)
  (hu : p.Coprime d)
def total [NeZero p] (h : Periods S f C₀) (φ : S →+* K) (r : K)
    (X : Option (ZMod p) → Option (ZMod p) → Gamma1 N) (B : Mat2) :=
  ∑ i, ∑ j, r * h.reduced φ (X i j).val B
variable [NeZero N] [Fact p.Prime]
  (hN : 5 ≤ N) (hp : (p:ZMod N) = 1) (hn : p.Coprime N)
  (ha : IsHeckeEigenformAtχ f p a.val) (hl : Lifts J)
  (hy : Covers J 1 F Y) (hz : ∀ i, Covers J 1 (Y i) (Z i))
include hN hp hn ha hl hy hz in
lemma repeat_single (B : Mat2) :
    ∑ i, ∑ j, r * h.reduced φ (Z i j).val
      (rep p J (indexPerm p (Y i).val j) * rep p J (indexPerm p F.val i) * B) =
      (φ a)^2 * (r * h.reduced φ F.val B) := by
  simp_rw [Matrix.mul_assoc,← Finset.mul_sum]
  have hi (i) := h.single φ hN hn hp ha hl (hz i) (rep p J (indexPerm p F.val i) * B)
  simp_rw [hi,← Finset.mul_sum,h.single φ hN hn hp ha hl hy]
  ring
include hd hc hv hu hy hz in
omit [NeZero N] in
lemma double_move (hx : ∀ i j, Scaled d p (rep p J j * rep p J i) (X i j).val)
    (G : Gamma1 N) (i j : Option (ZMod p)) :
    r * h.reduced φ (Z i j).val
      (rep p J (indexPerm p (Y i).val j) * rep p J (indexPerm p F.val i) * G.val.val) =
    (p:K)^w * ((r * h.reduced φ (X i j).val (F.val.val*G.val.val) -
      r * h.reduced φ (X (indexPerm p F.val i) (indexPerm p (Y i).val j)).val G.val.val) +
      r * h.reduced φ F.val G.val.val) := by
  exact h.scaled_move φ hd hc hv hu (X i j) _ (Z i j) F G (hx i j) (hx _ _) (by
    rw [Matrix.mul_assoc,move hy,← Matrix.mul_assoc,move (hz i),Matrix.mul_assoc])
end Periods
end GLPrime.Eich
end
end

-- Double.Score
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} {K : Type} [CommRing K]
variable {φ : S →+* K} {C₀ : DM.SL → ℂ[X]}
open GLPrime.ModularField (stable)
variable {d : ℕ} 
open DM (reduce reduce_apply)
open Matrix.SpecialLinearGroup
open GLPrime.ModularField (rep rep_det Lifts corrected BaseAt Covers indexPerm covers_exists)
variable {J : ZMod p → ℤ} {t s : Option (ZMod p)} {r : K}
variable [NeZero N] [Fact p.Prime] {a : S} 
  {X : Option (ZMod p) → Option (ZMod p) → Gamma1 N}
namespace Periods
variable (h : Periods S f C₀) (φ : S →+* K)
  (hd : (d:K) = 0) (hc : N.Coprime d)
  (hv : ∀ X ∈ Gamma1 (N*d), r * h.reduced φ X 1 = 0)
  (hu : p.Coprime d)
include hd hc hv hu in
lemma square_identity (hN : 5 ≤ N) (hp : (p:ZMod N) = 1) (hn : p.Coprime N)
    (ha : IsHeckeEigenformAtχ f p a.val) (hl : Lifts J)
    (hx : ∀ i j, Scaled d p (rep p J j * rep p J i) (X i j).val)
    (F G : Gamma1 N) :
    ((φ a)^2 - (p:K)^w * (p+1:K)^2) * (r * h.reduced φ F.val G.val.val) =
      (p:K)^w * (h.total φ r X (F.val.val*G.val.val) - h.total φ r X G.val.val) := by
  have hb : BaseAt p (1:Gamma0 N) := by simp [BaseAt,hp]
  obtain ⟨Y,hY⟩ := covers_exists hl hb F
  choose Z hZ using fun i => covers_exists hl hb (Y i)
  have ht := h.repeat_single (r:=r) φ hN hp hn ha hl hY hZ G.val.val
  simp_rw [h.double_move φ hd hc hv hu hY hZ hx G,← Finset.mul_sum,
    Finset.sum_add_distrib,Finset.sum_sub_distrib] at ht
  have hi (i : Option (ZMod p)) :
      (∑ j, r * h.reduced φ (X (indexPerm p F.val i) (indexPerm p (Y i).val j)).val G.val.val) =
      ∑ j, r * h.reduced φ (X (indexPerm p F.val i) j).val G.val.val :=
    Equiv.sum_comp (indexPerm p (Y i).val)
      (fun j => r * h.reduced φ (X (indexPerm p F.val i) j).val G.val.val)
  have ho :
      (∑ i, ∑ j, r * h.reduced φ (X (indexPerm p F.val i) j).val G.val.val) =
      h.total φ r X G.val.val :=
    Equiv.sum_comp (indexPerm p F.val)
      (fun i => ∑ j, r * h.reduced φ (X i j).val G.val.val)
  simp_rw [hi,ho] at ht
  simp only [sum_const,card_univ,Fintype.card_option,ZMod.card,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one] at ht
  unfold total at *
  linear_combination -ht
end Periods
end GLPrime.Eich
end
end

-- Double.Mean
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} {K : Type} [CommRing K]
variable {φ : S →+* K} {C₀ : DM.SL → ℂ[X]}
open GLPrime.ModularField (stable)
variable {d : ℕ} 
open DM (reduce reduce_apply)
open Matrix.SpecialLinearGroup
open GLPrime.ModularField (rep rep_det Lifts corrected BaseAt Covers indexPerm covers_exists)
variable {J : ZMod p → ℤ} {t s : Option (ZMod p)} {r : K}
namespace Pairing
variable (e : Pairing N w C₀) (he : e.over S) (h : Periods S f C₀) (φ : S →+* K)
lemma mean : ∑ i ∈ e.s, φ (e.weight he i) * h.reduced φ i.1.val i.2.val.val = 1 := by
  have hv : ∑ i ∈ e.s, e.weight he i * (h i.1.val).integral.cut i.2.val.val = 1 := by
    apply S.subtype_injective
    rw [map_sum,map_one,← e.norm]
    refine sum_congr rfl fun i hi => ?_
    rw [map_mul,Subring.subtype_apply,e.weight_val he i hi]
    rfl
  have ht := congrArg φ hv
  rw [map_sum,map_one] at ht
  simpa only [Periods.reduced,map_mul] using ht
lemma vanish (A : DM.SL) :
    ∑ i ∈ e.s, φ (e.weight he i) *
      (h.reduced φ A (i.1.val.val * i.2.val.val) - h.reduced φ A i.2.val.val) = 0 := by
  have hv : ∑ i ∈ e.s, e.weight he i *
      ((h A).integral.cut (i.1.val.val * i.2.val.val) - (h A).integral.cut i.2.val.val) = 0 := by
    apply S.subtype_injective
    rw [map_sum,map_zero,← e.kill (C₀ A) (h A).integral.degree]
    refine sum_congr rfl fun i hi => ?_
    rw [map_mul,map_sub,Subring.subtype_apply,e.weight_val he i hi]
    rfl
  have ht := congrArg φ hv
  rw [map_sum,map_zero] at ht
  simpa only [Periods.reduced,map_mul,map_sub] using ht
lemma sum_vanish [NeZero p] (r : K) (X : Option (ZMod p) → Option (ZMod p) → Gamma1 N) :
    ∑ i ∈ e.s, φ (e.weight he i) *
      (h.total φ r X (i.1.val.val * i.2.val.val) - h.total φ r X i.2.val.val) = 0 := by
  simp only [Periods.total,← Finset.sum_sub_distrib,Finset.mul_sum,← mul_sub]
  rw [Finset.sum_comm]
  apply sum_eq_zero
  intro u _
  rw [Finset.sum_comm]
  apply sum_eq_zero
  intro t _
  simp_rw [mul_left_comm _ r,← Finset.mul_sum,e.vanish he h φ,mul_zero]
end Pairing
end GLPrime.Eich
end
end

-- Double.Faith
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} {K : Type} [CommRing K]
variable {φ : S →+* K} {C₀ : DM.SL → ℂ[X]}
open GLPrime.ModularField (stable)
variable {d : ℕ} 
open DM (reduce reduce_apply)
open Matrix.SpecialLinearGroup
open GLPrime.ModularField (rep rep_det Lifts corrected BaseAt Covers indexPerm covers_exists)
variable {J : ZMod p → ℤ} {t s : Option (ZMod p)} {r : K}
open GLPrime.GalChar (V ev ev_smul)
variable [NeZero N] [NeZero d] [Fact p.Prime] {a : S}
theorem Periods.faith_square (h : Periods S f C₀) (e : Pairing N w C₀) (he : e.over S)
    (φ : S →+* K) (hd : (d:K) = 0) (hc : N.Coprime d)
    (hN : 5 ≤ N) (hp : (p:ZMod N) = 1) (hn : p.Coprime N) (hu : p.Coprime d)
    (ha : IsHeckeEigenformAtχ f p a.val)
    (hs : IsUnit ((φ a)^2 - (p:K)^w * (p+1:K)^2))
    {hm : ((N*d:ℕ):K) = 0} : CubicTrace.Faith K (h.vec φ hm (dvd_mul_right N d)) := by
  intro x y hxy
  have hv : ∀ X ∈ Gamma1 (N*d), (x-y) * h.reduced φ X 1 = 0 := by
    intro X hX
    have hv := congrArg (fun u => ev u (⟨X,hX⟩ : Gamma1 (N*d))) hxy
    rw [sub_mul,sub_eq_zero]
    exact hv
  obtain ⟨J,hl⟩ := ModularField.lift_exists hn
  choose X hx using fun i j => rep_scaled (hn.mul_right hu) hp (ModularField.mulLift N J) j i
  have ht := h.square_identity φ hd hc hv hu hN hp hn ha hl hx
  apply sub_eq_zero.mp
  apply hs.mul_left_cancel
  rw [mul_zero]
  have he' := e.mean he h φ
  calc
    _ = ∑ i ∈ e.s, φ (e.weight he i) * (((φ a)^2 - (p:K)^w * (p+1:K)^2) *
        ((x-y) * h.reduced φ i.1.val i.2.val.val)) := by
      conv => lhs; rw [← mul_one (_ * _)]; arg 2; rw [← he']
      rw [Finset.mul_sum]
      exact sum_congr rfl fun i _ => by ring
    _ = 0 := by
      simp_rw [ht,mul_left_comm _ ((p:K)^w),← Finset.mul_sum,e.sum_vanish he h φ,mul_zero]
end GLPrime.Eich
end
end

-- Double.Choose
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} {K : Type} [CommRing K]
variable {φ : S →+* K} {C₀ : DM.SL → ℂ[X]}
open GLPrime.ModularField (stable)
variable {d : ℕ} 
open DM (reduce reduce_apply)
open Matrix.SpecialLinearGroup
open GLPrime.ModularField (rep rep_det Lifts corrected BaseAt Covers indexPerm covers_exists)
variable {J : ZMod p → ℤ} {t s : Option (ZMod p)} {r : K}
open OGP (Form wt)
variable {a : ℕ → ℂ} [NeZero N]
lemma square_gap (hp : p.Prime) (h : wt (w+2) a p ≤ 4) :
    (a p)^2 - (p:ℂ)^w * (p+1:ℂ)^2 ≠ 0 := by
  have h₁ : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have h₂ : 0 < (p:ℝ)^w := pow_pos (by linarith) _
  rw [OGP.wt_eq (by omega),show w+2-1 = w+1 by omega,pow_succ (p:ℝ) w,
    div_le_iff₀ (mul_pos h₂ (by linarith))] at h
  intro he
  have hg := congrArg norm (sub_eq_zero.mp he)
  rw [norm_mul,norm_pow,norm_pow,norm_pow,Complex.norm_natCast] at hg
  have hr : ‖(p:ℂ)+1‖ = (p:ℝ)+1 := by
    simpa using Complex.norm_natCast (p+1)
  rw [hr] at hg
  have ht := mul_pos h₂ (sq_pos_of_pos (sub_pos.mpr h₁))
  linarith
lemma choose_prime (hf : Form N (w+2) χ a) (M B : ℕ) [NeZero M] :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ p.Coprime M ∧ (p:ZMod M) = 1 ∧
      (a p)^2 - (p:ℂ)^w * (p+1:ℂ)^2 ≠ 0 := by
  obtain ⟨P,hP⟩ := hf.ramanujan
  obtain ⟨p,hp,h,hc⟩ := Nat.forall_exists_prime_gt_and_modEq (P+B+M) (NeZero.ne M)
    (Nat.coprime_one_left M)
  refine ⟨p,by omega,h,h.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (NeZero.pos M) (by omega)),?_,square_gap h ?_⟩
  · simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ M).mpr hc
  · simpa using (show wt (w+2) a (p^1) ≤ 4 by
      exact (hP _ (by omega) h 1).trans (by norm_num))
theorem Pairing.generate_more (e : Pairing N w C₀) (h : Periods ⊤ f C₀) (hN : 5 ≤ N) {s : Set ℂ} (hs' : s.Finite) :
    ∃ S : Subring ℂ, Algebra.FiniteType ℤ S ∧ IsUnit (2:S) ∧ IsUnit (N:S) ∧
      (∀ u, χ u ∈ S) ∧ Periods S f C₀ ∧ e.over S ∧ s ⊆ S := by
  let g : PVec N × Fin (w+1) → ℂ := fun i => (Pfam₁ w f i.1).coeff i.2.val
  have hs := (((Set.finite_range g).union (Set.finite_range (fun u : ZMod N => χ u))).union
    (e.s.finite_toSet.image e.c)).insert (N:ℂ)⁻¹
  obtain ⟨S,hS,hu⟩ := finite_ring ((hs.insert (2:ℂ)⁻¹).union hs')
  have ht : insert (2:ℂ)⁻¹ (insert (N:ℂ)⁻¹
    ((Set.range g ∪ Set.range (fun u : ZMod N => χ u)) ∪ e.c '' (e.s : Set (Pairs N)))) ⊆ S := fun x hx => hu (.inl hx)
  refine ⟨S,hS,?_,unit_subring N (NeZero.ne N) (ht (.inr (.inl rfl))),
    fun u => ht (.inr (.inr (.inl (.inr ⟨u,rfl⟩)))),h.restrict hN ?_,
    fun i hi => ht (.inr (.inr (.inr ⟨i,hi,rfl⟩))),fun x hx => hu (.inr hx)⟩
  · simpa using unit_subring 2 (by decide) (S:=S) (by simpa using ht (.inl rfl))
  intro x
  have hd := Pfam₁_mem_degree w f x
  refine ⟨hd,fun i => ?_⟩
  by_cases hi : i < w+1
  · exact ht (.inr (.inr (.inl (.inl ⟨(x,⟨i,hi⟩),rfl⟩))))
  rw [coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (mem_degreeLT.mp hd) (by exact_mod_cast le_of_not_gt hi : ((w+1:ℕ) : WithBot ℕ) ≤ i))]
  exact zero_mem _
end GLPrime.Eich
end
end

-- Double.Packet
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} {K : Type} [CommRing K]
variable {φ : S →+* K} {C₀ : DM.SL → ℂ[X]}
open GLPrime.ModularField (stable)
variable {d : ℕ} 
open DM (reduce reduce_apply)
open Matrix.SpecialLinearGroup
open GLPrime.ModularField (rep rep_det Lifts corrected BaseAt Covers indexPerm covers_exists)
variable {J : ZMod p → ℤ} {t s : Option (ZMod p)} {r : K}
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g : GQ} {ℓ : ℕ}
variable [NeZero N] [NeZero d] (hχ : ∀ u, χ u ∈ S)
variable {P₀ : ℕ} {a : ℕ → S}
  (h : Periods S f C₀) (e : Pairing N w C₀) (he : e.over S)
  (hN : 5 ≤ N) [Fact p.Prime] {z₀ : S}
  (hp : (p:ZMod N) = 1) (hn' : p.Coprime N)
  (ha₀ : IsHeckeEigenformAtχ f p z₀.val)
  (hs : IsUnit (z₀^2 - (p:S)^w * (p+1:S)^2)) (hf : f.toCuspForm ≠ 0)
  (ha : ∀ p, P₀ ≤ p → p.Prime → IsHeckeEigenformAtχ f p (a p).val)
  (hc : IsComplexConj c)
include he h hN hp hn' ha₀ hs hf ha hc in
theorem Periods.packet_any (φ : S →+* K) (hd : (d:K) = 0) (hn : N.Coprime d) (hu : p.Coprime d)
    (hg : ∀ p, P₀ ≤ p → p.Prime → p.Coprime (N*d)) :
    Packet (N*d) c P₀ (fun p => φ (a p)) (fun p => φ (factor hχ w p)) := by
  have hv : IsUnit ((φ z₀)^2 - (p:K)^w * (p+1:K)^2) := by
    simpa only [map_add,map_mul,map_sub,map_pow,map_natCast φ,map_one] using hs.map φ
  have hm : ((N*d:ℕ):K) = 0 := by rw [Nat.cast_mul,hd,mul_zero]
  refine ⟨_,detChar hχ w φ hd,h.faith_square e he φ hd hn hN hp hn' hu ha₀ hv (hm:=hm),det_quiet _ _ _ _,
    det_conj _ _ _ hc hf,?_⟩
  intro p hp _
  have hp' := (Fact.out : p.Prime)
  have hq := hg p hp hp'
  refine ⟨⟨_,h.eigen φ hm _ hN hq (ha p hp hp') (b:=integralChar hχ p) rfl,?_⟩,?_⟩
  · simp only [factor,map_mul,map_pow,map_natCast φ,pow_succ]
    ring
  exact fun g hfg => det_frob hχ φ hd hfg (hq.of_dvd_right (dvd_mul_right _ _))
    (hq.of_dvd_right (dvd_mul_left _ _))
end GLPrime.Eich
end
end

-- Unramified.Compare
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
open IsLocalRing
variable {N M n p d ℓ : ℕ} {a b : E} {V : ValuationSubring ℂ} {X : PField}
  {σ τ : ℂ ≃+* ℂ} {χ ψ ρ : Gamma1 M →* ℂ}
variable [Fact p.Prime] [CharP (ResidueField V) p]
lemma ResidueFrob.equal_red (hs : ResidueFrob V p σ) (ht : ResidueFrob V p τ)
    (hx : X ∈ arithmeticField) (hn : X ≠ 0) :
    ∃ z : ℂ, Reduces V (constQ z * (expandQ ℂ p (qAct σ X) /
      expandQ ℂ p (qAct τ X))) 1 := by
  obtain ⟨x,_,X',hX,hr⟩ := arith_normalize V hx hn
  have hu := (hs.reduces hr).div (ht.reduces hr) (pow_ne_zero p hX)
  simp only [map_mul,qAct_const,expand_const,div_self (pow_ne_zero p hX)] at hu
  refine ⟨σ x/τ x,?_⟩
  rw [constQ_div,div_mul_div_comm]
  exact hu
variable [NeZero M] [NeZero d]
theorem DetectAt.same (hM : 5 ≤ M) (hd : DetectAt V M d)
    (hs : ResidueFrob V p σ) (ht : ResidueFrob V p τ)
    (hx : FiniteOrder d χ) (hy : FiniteOrder d ψ) (hz : FiniteOrder d ρ)
    (hu : Transport M d σ χ ψ) (hv : Transport M d τ χ ρ) : ψ = ρ := by
  obtain ⟨a,ha,he⟩ := hx.represent (principal_le_column _) (free_column hM)
  obtain ⟨b,_,hb,hs'⟩ := hu.apply (by omega) ha he
  obtain ⟨c,_,hc,ht'⟩ := hv.apply (by omega) ha he
  obtain ⟨X,hX,hn,hx'⟩ := arithmetic_col (by omega) ha hx he
  obtain ⟨z,hz'⟩ := hs.equal_red ht hX hn
  refine hd.eq hy hz hb hc (n:=M*p) ?_ hz'
  rw [div_pow,map_div₀]
  exact ((hs'.transforms hx').grow p).div ((ht'.transforms hx').grow p)
end GLPrime.ModularField
end
end

-- Unramified.Action
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GalChar
open New GLPrime.PlaceTheory GLPrime.ModularField GLPrime.CubicTrace
open CongruenceSubgroup
variable {N M n p d ℓ : ℕ} {k : Ω →+* ℂ} {g y c : GQ}
  {A : ClosurePlace} {S : Type} [CommRing S] {a b : ℕ → S}
def Agrees {T : Type*} (f : GQ → T) (p : ℕ) :=
  ∀ A : ClosurePlace, A.valuation (p:Ω) < 1 →
    ∀ g y : GQ, IsFrob A p g → IsFrob A p y → f g = f y
theorem pair_uniform (k : Ω →+* ℂ) (N ℓ : ℕ) [NeZero N] [Fact ℓ.Prime] (hc : N.Coprime ℓ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      ∀ (r : ℕ), 0 < r → ∀ hM : 5 ≤ N*ℓ^r,
        Agrees (galois hM (ℓ^r) k) p := by
  obtain ⟨s,hs⟩ := detectAt_all N ℓ hc
  filter_upwards [choose_over k s] with p h _ r hr hM A ha g y hg hy
  obtain ⟨e,he⟩ := exists_comap_intQpBar_eq ha
  obtain ⟨φ,hφ,hV⟩ := h e
  obtain ⟨σ,hσ,hf⟩ := lift_phi k e φ hφ he hg
  obtain ⟨τ,hτ,ht⟩ := lift_phi k e φ hφ he hy
  funext χ
  apply Subtype.ext
  exact (hs _ hV r hr r).same hM hf ht χ.property (galois hM _ k g χ).property
    (galois hM _ k y χ).property (galois_spec hM k g hσ χ) (galois_spec hM k y hτ χ)
theorem action_agrees [NeZero M] [NeZero d] [Finite S] (hM : 5 ≤ M) (hd : (d:S) = 0)
    (h : Agrees (galois hM d k) p) : Agrees (action hM hd k) p := by
  intro A ha g y hg hy
  apply LinearMap.ext
  intro v
  apply test_ext hd
  intro ψ
  rw [action_test,action_test,h A ha g y hg hy]
end GLPrime.GalChar
end
end

-- Unramified.Translate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GalChar
open New GLPrime.PlaceTheory GLPrime.ModularField GLPrime.CubicTrace
open CongruenceSubgroup
variable {N M n p d ℓ : ℕ} {k : Ω →+* ℂ} {g y c : GQ}
  {A : ClosurePlace} {S : Type} [CommRing S] {a b : ℕ → S}
variable {W : Type} [AddCommGroup W] [Module S W] {ρ : GQ →* Module.End S W}
  {δ : GQ →* S} {v : W} {t : GQ → S}
def QuietAt {T : Type*} (t : GQ → T) (p : ℕ) :=
  ∀ x z : GQ, Agrees (fun g => t (x*g*z)) p
lemma quietAt_of_relation (hρ : Agrees ρ p) (hδ : Agrees δ p)
    (hv : Faith S v) (h : ∀ g, Frobenius ρ δ v g (t g)) :
    QuietAt t p := by
  intro x z A ha g y hg hy
  have he := hρ A ha g y hg hy
  have hf : ρ g⁻¹ = ρ y⁻¹ := by
    apply ((Group.isUnit g).map ρ).mul_left_cancel
    rw [← map_mul,mul_inv_cancel,map_one,he,← map_mul,mul_inv_cancel,map_one]
  have hh := hδ A ha g y hg hy
  apply hv
  change t (x*g*z) • v = t (x*y*z) • v
  rw [← (h _).relation.self,← (h _).relation.self]
  simp only [mul_inv_rev,map_mul,he,hf,hh]
end GLPrime.GalChar
end
end

-- Adic.Trace
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GalChar
open New GLPrime.PlaceTheory GLPrime.CubicTrace
variable {R : Type} [CommRing R] {N P M p d ℓ n m : ℕ} {g y c : GQ}
  {a b : ℕ → R} {k : Ω →+* ℂ}
structure PrimeTrace (c : GQ) (P : ℕ) (a b : ℕ → R) where
  t : GQ → R
  δ : GQ →* R
  law : Law t δ
  near : ∀ g, ∀ᶠ y in 𝓝 g, t y = t g
  stable : Quiet δ
  odd : δ c = -1
  primes : ∀ p : ℕ, P ≤ p → ∀ [Fact p.Prime] (g : GQ), Arithmetic p g →
    t g = a p ∧ δ g = b p
  unramified : ∀ p : ℕ, P ≤ p → ∀ [Fact p.Prime], QuietAt t p
theorem Packet.trace [NeZero M] [NeZero d] [Finite R]
    (hp : Packet M c P a b) (hM : 5 ≤ M) (k : Ω →+* ℂ) (hd : (d:R) = 0)
    (hu : IsUnit (2:R))
    (ht : ∀ p : ℕ, P ≤ p → ∀ [Fact p.Prime] (g : GQ),
      Arithmetic p g → Correspondence k M d p g)
    (hi : ∀ p : ℕ, P ≤ p → ∀ [Fact p.Prime], Agrees (ModularField.galois hM d k) p) :
    Nonempty (PrimeTrace c P a b) := by
  obtain ⟨v,δ,hv,hδ,hcδ,h⟩ := hp
  let τ := action hM hd k
  have hτ : Quiet τ := action_open hM hd k
  have he (p : ℕ) (hn : P ≤ p) [Fact p.Prime] (g : GQ) (hg : Arithmetic p g) :
      Frobenius τ δ v g (a p) := by
    obtain ⟨⟨t,ha,hb⟩,hl⟩ := h p hn
    exact ha.all_conjugates hM hd k δ (ht p hn) hg ((hl g hg).trans hb)
  have hy : Dense {g | ∃ y, Frobenius τ δ v g y ∧ (g ∉ (⊤ : Subgroup GQ) → y^2 = δ g)} := by
    apply dense_arithmetic
    filter_upwards [eventually_ge_atTop P] with p hn _ g hg
    exact ⟨a p,he p hn g hg,fun h' => (h' (Subgroup.mem_top _)).elim⟩
  choose t h₁ _ using from_dense hτ hδ (by simp) hy
  refine ⟨⟨t,δ,Relation.law hv hu (fun g => (h₁ g).relation),?_,hδ,hcδ,?_,?_⟩⟩
  · intro g
    have hi := (continuous_inv.tendsto g).eventually (hτ.at_point g⁻¹)
    filter_upwards [hτ.at_point g,hδ.at_point g,hi] with y hy hd hi'
    exact (frob_congr (h₁ y) hy hi' hd).relation.unique hv (h₁ g).relation
  · intro p hn _ g hg
    exact ⟨(h₁ g).relation.unique hv (he p hn g hg).relation,(h p hn).2 g hg⟩
  · intro p hn _
    have ha : Agrees τ p := action_agrees hM hd (hi p hn)
    have hb : Agrees δ p := by
      intro A ha g y hg hy
      exact ((h p hn).2 g ⟨A,ha,hg⟩).trans ((h p hn).2 y ⟨A,ha,hy⟩).symm
    exact quietAt_of_relation ha hb hv h₁
end GLPrime.GalChar
end
end

-- Adic.Limits
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GalChar
open New GLPrime.PlaceTheory GLPrime.CubicTrace
variable {R : Type} [CommRing R] {N P M p d ℓ n m : ℕ} {g y c : GQ}
  {a b : ℕ → R} {k : Ω →+* ℂ}
variable [Fact ℓ.Prime]
open PadicInt (toZModPow)
lemma precision_ext {x y : ℤ_[ℓ]} (h : ∀ n : ℕ, 0 < n → toZModPow n x = toZModPow n y) :
    x = y := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  by_cases hn : 0 < n
  · exact h _ hn
  have he : n = 0 := by omega
  subst n
  haveI : Subsingleton (ZMod (ℓ^0)) := by rw [pow_zero];infer_instance
  exact Subsingleton.elim _ _
lemma precision_near (n : ℕ) (x : ℤ_[ℓ]) :
    ∀ᶠ y in 𝓝 x, toZModPow n y = toZModPow n x := by
  have : 0 < (ℓ:ℝ) := by exact_mod_cast (Fact.out : ℓ.Prime).pos
  filter_upwards [Metric.ball_mem_nhds x (show 0 < (ℓ:ℝ)^(-(n:ℤ)) by positivity)] with y hy
  rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker,PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow,← dist_eq_norm]
  exact (Metric.mem_ball.mp hy).le
lemma lift_near (u : ∀ n : ℕ, 0 < n → GQ → ZMod (ℓ^n))
    (hu : ∀ n hn g, ∀ᶠ y in 𝓝 g, u n hn y = u n hn g)
    (hd : Dense {g | ∃ x : ℤ_[ℓ], ∀ n hn, toZModPow n x = u n hn g}) :
    ∃ t : GQ → ℤ_[ℓ], Continuous t ∧ ∀ n hn g, toZModPow n (t g) = u n hn g := by
  let E : Set (GQ × ℤ_[ℓ]) := {z | ∀ n hn, toZModPow n z.2 = u n hn z.1}
  have hc : IsClosed E := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    rintro ⟨g,x⟩ hx
    change ¬ (∀ n hn, toZModPow n x = u n hn g) at hx
    push_neg at hx
    obtain ⟨n,hn,he⟩ := hx
    change ∀ᶠ z in 𝓝 (g,x), z ∈ Eᶜ
    filter_upwards [(continuous_fst.tendsto (g,x)).eventually (hu n hn g),
      (continuous_snd.tendsto (g,x)).eventually (precision_near n x)] with z h₁ h₂
    exact fun h => he (h₂.symm.trans ((h n hn).trans h₁))
  have hm (g) : ∃ x : ℤ_[ℓ], (g,x) ∈ E := by
    have ht : g ∈ Prod.fst '' E := by
      refine closure_minimal ?_ (isClosedMap_fst_of_compactSpace E hc) (hd g)
      rintro g ⟨x,hx⟩
      exact ⟨(g,x),hx,rfl⟩
    obtain ⟨⟨y,x⟩,hy,rfl⟩ := ht
    exact ⟨x,hy⟩
  choose t ht using hm
  refine ⟨t,?_,fun n hn g => ht g n hn⟩
  rw [continuous_iff_isClosed]
  intro s hs
  have he : t ⁻¹' s = Prod.fst '' (E ∩ Prod.snd ⁻¹' s) := by
    ext g
    constructor
    · exact fun h => ⟨(g,t g),⟨ht g,h⟩,rfl⟩
    rintro ⟨⟨y,x⟩,⟨hy,hx⟩,rfl⟩
    have hy' : t y = x := precision_ext fun n hn => (ht y n hn).trans (hy n hn).symm
    change t y ∈ s
    rw [hy']
    exact hx
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (hc.inter (hs.preimage continuous_snd))
end GLPrime.GalChar
end
end

-- Adic.Together
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GalChar
open New GLPrime.PlaceTheory GLPrime.CubicTrace
variable {R : Type} [CommRing R] {N P M p d ℓ n m : ℕ} {g y c : GQ}
  {a b : ℕ → R} {k : Ω →+* ℂ}
variable [Fact ℓ.Prime]
open PadicInt (toZModPow)
structure AdicTrace (ℓ : ℕ) [Fact ℓ.Prime] (c : GQ) (P : ℕ) (a b : ℕ → ℤ_[ℓ]) where
  t : GQ → ℤ_[ℓ]
  δ : GQ →* ℤ_[ℓ]
  law : Law t δ
  cont : Continuous t
  cont_det : Continuous δ
  odd : δ c = -1
  primes : ∀ p : ℕ, P ≤ p → ∀ [Fact p.Prime] (g : GQ), Arithmetic p g →
    t g = a p ∧ δ g = b p
  unramified : ∀ p : ℕ, P ≤ p → ∀ [Fact p.Prime], QuietAt t p
theorem assemble {a b : ℕ → ℤ_[ℓ]} (hu : IsUnit (2:ℤ_[ℓ]))
    (v : ∀ n : ℕ, 0 < n → PrimeTrace c P (fun p => toZModPow n (a p))
      (fun p => toZModPow n (b p))) : Nonempty (AdicTrace ℓ c P a b) := by
  obtain ⟨t,hc,ht⟩ := lift_near (ℓ:=ℓ) (fun n hn => (v n hn).t)
    (fun n hn => (v n hn).near) (by
      apply dense_arithmetic
      filter_upwards [eventually_ge_atTop P] with p hp h g hg
      exact ⟨a p,fun n hn => ((v n hn).primes p hp g hg).1.symm⟩)
  obtain ⟨d,hd,he⟩ := lift_near (ℓ:=ℓ) (fun n hn => (v n hn).δ)
    (fun n hn => (v n hn).stable.at_point) (by
      apply dense_arithmetic
      filter_upwards [eventually_ge_atTop P] with p hp h g hg
      exact ⟨b p,fun n hn => ((v n hn).primes p hp g hg).2.symm⟩)
  let δ : GQ →* ℤ_[ℓ] := {
    toFun := d
    map_one' := precision_ext fun n hn => by rw [he n hn,map_one,map_one]
    map_mul' := fun x y => precision_ext fun n hn => by
      rw [map_mul,he n hn,he n hn,he n hn,map_mul] }
  refine ⟨⟨t,δ,⟨hu,?_,?_,?_⟩,hc,hd,?_,?_,?_⟩⟩
  · exact precision_ext fun n hn => by rw [ht n hn,(v n hn).law.one,map_ofNat]
  · intro x y
    exact precision_ext fun n hn => by rw [ht n hn,ht n hn,(v n hn).law.central x y]
  · intro x y
    change t x * t y = t (x * y) + d y * t (x * y⁻¹)
    exact precision_ext fun n hn => by
      simp only [map_mul,map_add,ht n hn,he n hn,(v n hn).law.product]
  · change d c = -1
    exact precision_ext fun n hn => by rw [he n hn,(v n hn).odd,map_neg,map_one]
  · intro p hp _ g hg
    exact ⟨precision_ext fun n hn => (ht n hn g).trans ((v n hn).primes p hp g hg).1,
      precision_ext fun n hn => (he n hn g).trans ((v n hn).primes p hp g hg).2⟩
  · intro p hp _ x z A ha g y hg hy
    apply precision_ext
    intro n hn
    exact (ht n hn _).trans (((v n hn).unramified p hp x z A ha g y hg hy).trans
      (ht n hn _).symm)
end GLPrime.GalChar
end
end

-- Adic.Towers
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GalChar
open New GLPrime.PlaceTheory GLPrime.CubicTrace
variable {R : Type} [CommRing R] {N P M p d ℓ n m : ℕ} {g y c : GQ}
  {a b : ℕ → R} {k : Ω →+* ℂ}
variable [Fact ℓ.Prime] [NeZero N]
open PadicInt (toZModPow)
theorem integral_tower {a b : ℕ → ℤ_[ℓ]} (hN : 5 ≤ N) (hu : IsUnit (2:ℤ_[ℓ]))
    (hc : N.Coprime ℓ)
    (h : ∀ n : ℕ, 0 < n → Packet (N*ℓ^n) c P (fun p => toZModPow n (a p))
      (fun p => toZModPow n (b p))) :
    ∃ P' ≥ P, Nonempty (AdicTrace ℓ c P' a b) := by
  let k : Ω →+* ℂ := Classical.ofNonempty
  obtain ⟨P',hP'⟩ := eventually_atTop.1 (((uniform_hecke k N ℓ hc).and
    (pair_uniform k N ℓ hc)).and (eventually_ge_atTop P))
  have hP := (hP' _ le_rfl).2
  refine ⟨P',hP,?_⟩
  have hv (n : ℕ) (hn : 0 < n) :
      Nonempty (PrimeTrace c P' (fun p => toZModPow n (a p)) (fun p => toZModPow n (b p))) := by
    have hM : 5 ≤ N*ℓ^n := hN.trans (Nat.le_mul_of_pos_right N (pow_pos (NeZero.pos ℓ) _))
    have hu' : IsUnit (2 : ZMod (ℓ^n)) := by simpa only [map_ofNat] using hu.map (toZModPow n)
    exact ((h n hn).mono hP).trace hM k (ZMod.natCast_self (ℓ^n)) hu'
      (fun p hp _ g hg => (hP' _ hp).1.1 g hg n hn n)
      (fun p hp _ => (hP' _ hp).1.2 n hn hM)
  exact assemble hu (fun n hn => Classical.choice (hv n hn))
end GLPrime.GalChar
end
end

-- Double.AtPrime
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} {K : Type} [CommRing K]
variable {φ : S →+* K} {C₀ : DM.SL → ℂ[X]}
open GLPrime.ModularField (stable)
variable {d : ℕ} 
open DM (reduce reduce_apply)
open Matrix.SpecialLinearGroup
open GLPrime.ModularField (rep rep_det Lifts corrected BaseAt Covers indexPerm covers_exists)
variable {J : ZMod p → ℤ} {t s : Option (ZMod p)} {r : K}
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g : GQ} {ℓ : ℕ}
variable [NeZero N] (hχ : ∀ u, χ u ∈ S)
variable {P₀ : ℕ} {a : ℕ → S}
  (h : Periods S f C₀) (e : Pairing N w C₀) (he : e.over S)
  (hN : 5 ≤ N) [Fact p.Prime] {z₀ : S}
  (hp : (p:ZMod N) = 1) (hn' : p.Coprime N)
  (ha₀ : IsHeckeEigenformAtχ f p z₀.val)
  (hs : IsUnit (z₀^2 - (p:S)^w * (p+1:S)^2)) (hf : f.toCuspForm ≠ 0)
  (ha : ∀ p, P₀ ≤ p → p.Prime → IsHeckeEigenformAtχ f p (a p).val)
  (hc : IsComplexConj c)
variable [Fact ℓ.Prime]
open PadicInt (toZModPow)
include he h hN hp hn' ha₀ hs hf ha hc in
theorem Periods.adic (φ : S →+* ℤ_[ℓ]) (h₂ : IsUnit (2:S))
    (hl : N.Coprime ℓ) (hpℓ : p.Coprime ℓ)
    (hg : ∀ p, P₀ ≤ p → p.Prime → p.Coprime N ∧ p.Coprime ℓ) :
    ∃ P' ≥ P₀, Nonempty (AdicTrace ℓ c P' (fun p => φ (a p)) (fun p => φ (factor hχ w p))) := by
  have hu : IsUnit (2:ℤ_[ℓ]) := by simpa only [map_ofNat] using h₂.map φ
  refine integral_tower hN hu hl (fun r _ => ?_)
  exact h.packet_any hχ e he hN hp hn' ha₀ hs hf ha hc ((toZModPow r).comp φ)
    (ZMod.natCast_self (ℓ^r)) (hl.pow_right r) (hpℓ.pow_right r)
    (fun q hq hq' => (hg q hq hq').1.mul_right ((hg q hq hq').2.pow_right r))
end GLPrime.Eich
end
end

-- Double.Lattice
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} {K : Type} [CommRing K]
variable {φ : S →+* K} {C₀ : DM.SL → ℂ[X]}
open GLPrime.ModularField (stable)
variable {d : ℕ} 
open DM (reduce reduce_apply)
open Matrix.SpecialLinearGroup
open GLPrime.ModularField (rep rep_det Lifts corrected BaseAt Covers indexPerm covers_exists)
variable {J : ZMod p → ℤ} {t s : Option (ZMod p)} {r : K}
namespace Pairing
variable [NeZero N] (h : Periods S f C₀) (e : Pairing N w C₀)
  {L : Submodule ℤ ℂ} {a b : ℂ}
def Allowed (e : Pairing N w C₀) (L : Submodule ℤ ℂ) (a : ℂ) :=
  ∃ P ∈ degreeLT ℂ (w+1), ∀ i ∈ e.s, ∀ A : Gamma1 N, ∀ B : Mat2,
    e.c i * (a * slice w B (C₀ A.val) +
      (slice w (A.val.val * B) P - slice w B P)) ∈ L
include h in
lemma integral_values : ∃ L : Submodule ℤ ℂ, L.FG ∧ e.Allowed L 1 := by
  obtain ⟨s,hs,hg⟩ := Group.fg_iff.mp (ModularField.fg_sub (Gamma1 N))
  letI := hg.fintype
  let u : (↥(e.s) × ↥s × Fin (w+1)) → ℂ :=
    fun x => e.c x.1.val * (C₀ x.2.1.val.val).coeff x.2.2.val
  let L := Submodule.span ℤ (Set.range u)
  refine ⟨L,Submodule.fg_span (Set.finite_range u),0,zero_mem _,fun i hi A U => ?_⟩
  simp only [map_zero,one_mul,sub_zero,add_zero]
  revert U
  have hA : A ∈ Subgroup.closure s := by rw [hs];trivial
  induction hA using Subgroup.closure_induction with
  | mem x hx =>
    intro U
    rw [slice_sum,Finset.mul_sum]
    refine L.sum_mem (fun j hj => ?_)
    rw [← mul_assoc,mul_comm _ ((mono w j U:ℤ):ℂ),← zsmul_eq_mul]
    exact L.smul_mem _ (Submodule.subset_span
      ⟨(⟨i,hi⟩,⟨x,hx⟩,⟨j,mem_range.mp hj⟩),rfl⟩)
  | one =>
    intro U
    rw [Subgroup.coe_one,h.ident,map_zero,mul_zero]
    exact zero_mem _
  | mul x y _ _ hx hy =>
    intro U
    rw [Subgroup.coe_mul,h.law x.property,map_add,slice_act,mul_add]
    exact add_mem (hx _) (hy _)
  | inv x _ hx =>
    intro U
    have ht := h.law x.property x.val⁻¹
    rw [mul_inv_cancel,h.ident] at ht
    rw [Subgroup.coe_inv,eq_neg_of_add_eq_zero_right ht.symm,map_neg,slice_act,mul_neg]
    exact neg_mem (hx _)
omit [NeZero N] in
lemma Allowed.mem {e : Pairing N w C₀} (ha : e.Allowed L a) : a ∈ L := by
  obtain ⟨P,hP,hh⟩ := ha
  have he : ∑ i ∈ e.s, e.c i * (a * value w C₀ i + diff w i P) = a := by
    simp_rw [mul_add,mul_left_comm _ a,Finset.sum_add_distrib,← Finset.mul_sum,e.norm,e.kill P hP,
      mul_one,add_zero]
  rw [← he]
  exact L.sum_mem fun i hi => hh i hi i.1 i.2.val.val
end Pairing
end GLPrime.Eich
end
end

-- Double.Transfer
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} {K : Type} [CommRing K]
variable {φ : S →+* K} {C₀ : DM.SL → ℂ[X]}
open GLPrime.ModularField (stable)
variable {d : ℕ} 
open DM (reduce reduce_apply)
open Matrix.SpecialLinearGroup
open GLPrime.ModularField (rep rep_det Lifts corrected BaseAt Covers indexPerm covers_exists)
variable {J : ZMod p → ℤ} {t s : Option (ZMod p)} {r : K}
namespace Pairing
variable [NeZero N] (h : Periods S f C₀) (e : Pairing N w C₀)
  {L : Submodule ℤ ℂ} {a b : ℂ}
variable [Fact p.Prime] {B₀ : Gamma0 N} {A₀ : Gamma1 N}
  {T₀ : Option (ZMod p) → Gamma1 N}
omit [NeZero N] in
lemma commute_diff (ht : Covers J B₀ A₀ T₀) (U : Mat2) (P : ℂ[X]) :
    (∑ t, (slice w ((T₀ t).val.val *
      (corrected J B₀.val (indexPerm p A₀.val t) * U)) P -
      slice w (corrected J B₀.val (indexPerm p A₀.val t) * U) P)) =
    slice w (A₀.val.val * U) (∑ t, polyActW w (corrected J B₀.val t) P) -
      slice w U (∑ t, polyActW w (corrected J B₀.val t) P) := by
  have hl (t) : (T₀ t).val.val * (corrected J B₀.val (indexPerm p A₀.val t) * U) =
      corrected J B₀.val t * (A₀.val.val * U) := by
    rw [← Matrix.mul_assoc,← ht t,Matrix.mul_assoc]
  have ho := Equiv.sum_comp (indexPerm p A₀.val)
    (fun t => slice w (corrected J B₀.val t * U) P)
  simp only [hl,Finset.sum_sub_distrib,map_sum,slice_act]
  rw [ho]
include h in
lemma transfer (hN : 5 ≤ N) (hp : p.Coprime N) (ha : IsHeckeEigenformAtχ f p a)
    (hb : e.Allowed L b) : e.Allowed L (a*b) := by
  obtain ⟨P,hP,hh⟩ := hb
  obtain ⟨B,hB⟩ := ModularField.base_exists hp
  obtain ⟨J,hJ⟩ := ModularField.lift_exists hp
  let j := ModularField.mulLift N J
  let Q := ∑ t, polyActW w (corrected j B.val t) P
  refine ⟨b • correction w j (C₀ B.val) + Q,add_mem
    (Submodule.smul_mem _ _ (polyActW_mem _ _ _))
    (Submodule.sum_mem _ (fun _ _ => polyActW_mem _ _ _)),fun i hi A U => ?_⟩
  obtain ⟨T,hT⟩ := covers_exists hJ hB A
  have ht := L.sum_mem (t:=Finset.univ) (fun t _ =>
    hh i hi (T t) (corrected j B.val (indexPerm p A.val t) * U))
  have hd := commute_diff (w:=w) hT U P
  have he := congrArg (slice w U) (h.hecke hN (dvd_refl _) hp ha hJ hB hT)
  simp only [map_sum,slice_act,map_smul,smul_eq_mul,map_add,map_sub] at he
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum] at ht
  have hj : ModularField.mulLift N J = j := rfl
  rw [hj] at hd he
  rw [he,hd] at ht
  unfold Q
  simp only [map_smul,smul_eq_mul,map_add]
  convert ht using 1
  ring
end Pairing
end GLPrime.Eich
end
end

-- Double.Finite
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} {K : Type} [CommRing K]
variable {φ : S →+* K} {C₀ : DM.SL → ℂ[X]}
open GLPrime.ModularField (stable)
variable {d : ℕ} 
open DM (reduce reduce_apply)
open Matrix.SpecialLinearGroup
open GLPrime.ModularField (rep rep_det Lifts corrected BaseAt Covers indexPerm covers_exists)
variable {J : ZMod p → ℤ} {t s : Option (ZMod p)} {r : K}
variable [NeZero N]
def goodValues (f : NebentypusCuspForm N ((w:ℤ)+2) χ) : Set ℂ :=
  { a | ∃ p : ℕ, p.Prime ∧ p.Coprime N ∧ IsHeckeEigenformAtχ f p a }
theorem Pairing.finite (h : Periods S f C₀) (e : Pairing N w C₀) (hN : 5 ≤ N) :
    Module.Finite ℤ (Algebra.adjoin ℤ (goodValues f)) := by
  obtain ⟨L,hl,h₁⟩ := e.integral_values h
  suffices ht : (Algebra.adjoin ℤ (goodValues f)).toSubmodule.FG from
    Module.Finite.iff_fg.mpr ht
  apply hl.of_le
  rw [Algebra.adjoin_eq_span,Submodule.span_le]
  intro a ha
  apply Pairing.Allowed.mem (e:=e)
  change a ∈ Submonoid.closure (goodValues f) at ha
  induction ha using Submonoid.closure_induction_left with
  | one => exact h₁
  | mul_left a ha b _ hb =>
    obtain ⟨p,hp,hc,he⟩ := ha
    letI : Fact p.Prime := ⟨hp⟩
    exact e.transfer h hN hc he hb
end GLPrime.Eich
end
end

-- FieldLift.Schur
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Specialize
open Polynomial
variable {p ℓ n m : ℕ} {a x y b : ℤ} {P Q : ℤ[X]}
lemma avoid (hP : P.natDegree ≠ 0) (ha : a ≠ 0) (x b : ℤ) :
    ∃ t : ℤ, P.eval (x + a*t) ≠ 0 ∧ P.eval (x + a*t) ≠ b ∧ P.eval (x + a*t) ≠ -b := by
  have ht : Function.Injective (fun t : ℤ => x + a*t) :=
    fun _ _ h => mul_left_cancel₀ ha (add_left_cancel h)
  letI := Polynomial.tendstoCofinite_of_natDegree_ne_zero P hP
  have hh := TendstoCofinite.tendsto_cofinite P.eval
  exact ((hh.comp ht.tendsto_cofinite).eventually ((eventually_cofinite_ne 0).and
    ((eventually_cofinite_ne b).and (eventually_cofinite_ne (-b))))).exists
lemma large_divisor (hP : P.natDegree ≠ 0) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ y : ℤ, (p:ℤ) ∣ P.eval y := by
  obtain ⟨t,ht,_⟩ := avoid hP one_ne_zero 0 0
  let x := (0:ℤ)+1*t
  have hx : P.eval x ≠ 0 := ht
  have hf : (B.factorial:ℤ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero B
  obtain ⟨r,h₁,h₂,h₃⟩ := avoid hP (mul_ne_zero hx hf) x (P.eval x)
  let y := x + P.eval x * (B.factorial:ℤ)*r
  obtain ⟨s,hs⟩ := Polynomial.sub_dvd_eval_sub y x P
  let c := 1+(B.factorial:ℤ)*r*s
  have he : P.eval y = P.eval x * c := by
    have hu : y-x = P.eval x * (B.factorial:ℤ)*r := by unfold y; ring
    rw [hu] at hs
    unfold c
    linear_combination hs
  have hm : c.natAbs ≠ 1 := by
    intro h
    have : c = 1 ∨ c = -1 := by omega
    rcases this with h|h
    · exact h₂ (by change P.eval y = _;rw [he,h,mul_one])
    exact h₃ (by change P.eval y = _;rw [he,h,mul_neg_one])
  obtain ⟨p,hp,hc⟩ := Nat.exists_prime_and_dvd hm
  have hd := Int.natCast_dvd.mpr hc
  refine ⟨p,?_,hp,y,by rw [he];exact dvd_mul_of_dvd_right hd _⟩
  by_contra! hv
  have hv' := Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hp.pos hv)
  have hz : (p:ℤ) ∣ 1 := by
    simpa [c] using dvd_sub hd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hv' r) s)
  exact hp.not_dvd_one (by exact_mod_cast hz)
end GLPrime.Specialize
end
end

-- FieldLift.Simple
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Specialize
open Polynomial
variable {p ℓ n m : ℕ} {a x y b : ℤ} {P Q : ℤ[X]}
lemma separates (hP : P.natDegree ≠ 0)
    (h : (P.map (algebraMap ℤ ℚ)).Separable) :
    ∃ z : ℤ, z ≠ 0 ∧ ∀ p : ℕ, ∀ x : ℤ, (p:ℤ) ∣ P.eval x →
      (p:ℤ) ∣ P.derivative.eval x → (p:ℤ) ∣ z := by
  rw [separable_def,derivative_map] at h
  have hv := resultant_ne_zero _ _ h
  rw [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ),
    natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ),resultant_map_map] at hv
  obtain ⟨A,B,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant P P.derivative le_rfl le_rfl
    (Or.inl hP)
  refine ⟨P.resultant P.derivative,fun h => hv (by rw [h,map_zero]),fun p x hx hy => ?_⟩
  have he' := congrArg (eval x) he
  rw [eval_add,eval_C,eval_mul,eval_mul] at he'
  rw [← he']
  exact dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hy _)
lemma simple_root (hP : P.natDegree ≠ 0) (h : (P.map (algebraMap ℤ ℚ)).Separable)
    (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ x : ℤ, (p:ℤ) ∣ P.eval x ∧ ¬ (p:ℤ) ∣ P.derivative.eval x := by
  obtain ⟨z,hz,hz'⟩ := separates hP h
  obtain ⟨p,hb,hp,x,he⟩ := large_divisor hP (B+z.natAbs)
  refine ⟨p,by omega,hp,x,he,fun hd => ?_⟩
  have ht := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (Int.natCast_dvd.mp (hz' p x he hd))
  omega
lemma padic_root [Fact p.Prime] (ha : (p:ℤ) ∣ P.eval x) (hb : ¬ (p:ℤ) ∣ P.derivative.eval x) :
    ∃ z : ℤ_[p], P.aeval z = 0 := by
  have he (A : ℤ[X]) : A.aeval (x:ℤ_[p]) = ((A.eval x:ℤ):ℤ_[p]) := by
    change A.aeval (algebraMap ℤ ℤ_[p] x) = algebraMap ℤ ℤ_[p] (A.eval x)
    rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
  have hu : ‖P.derivative.aeval (x:ℤ_[p])‖ = 1 :=
    le_antisymm (PadicInt.norm_le_one _) (not_lt.mp (by
      rw [he,PadicInt.norm_int_lt_one_iff_dvd]
      exact hb))
  have ht : ‖P.aeval (x:ℤ_[p])‖ < ‖P.derivative.aeval (x:ℤ_[p])‖^2 := by
    rw [hu,one_pow,he,PadicInt.norm_int_lt_one_iff_dvd]
    exact ha
  obtain ⟨z,hz,_⟩ := hensels_lemma ht
  exact ⟨z,hz⟩
end GLPrime.Specialize
end
end

-- FieldLift.Denominator
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Specialize
open Polynomial
variable {p ℓ n m : ℕ} {a x y b : ℤ} {P Q : ℤ[X]}
open IsLocalization
variable {F : ℚ[X]} {a₀ : ℚ}
lemma separable_mul (ha : a₀ ≠ 0) (h : F.Separable) :
    (C a₀ * F).Separable := by
  rw [separable_def,derivative_C_mul]
  obtain ⟨A,B,h⟩ := (separable_def F).mp h
  refine ⟨C a₀⁻¹ * A,C a₀⁻¹ * B,?_⟩
  calc
    _ = (C a₀⁻¹ * C a₀) * (A*F+B*F.derivative) := by ring
    _ = 1 := by rw [← C_mul,inv_mul_cancel₀ ha,h,C_1,mul_one]
lemma rational_to_integral (hf : F.natDegree ≠ 0) (h : F.Separable) :
    ∃ P : ℤ[X], P.natDegree ≠ 0 ∧ (P.map (algebraMap ℤ ℚ)).Separable ∧
      ∃ a : ℚ, a ≠ 0 ∧ P.map (algebraMap ℤ ℚ) = C a * F := by
  let P := integerNormalization (nonZeroDivisors ℤ) F
  obtain ⟨b,hb,he⟩ := integerNormalization_spec (nonZeroDivisors ℤ) F
  have hu : algebraMap ℤ ℚ b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  rw [← algebraMap_smul ℚ,smul_eq_C_mul] at he
  refine ⟨P,?_,?_,_,hu,he⟩
  · rw [← natDegree_map_eq_of_injective (p:=P) (FaithfulSMul.algebraMap_injective ℤ ℚ)]
    unfold P
    rw [he,natDegree_C_mul hu]
    exact hf
  · unfold P
    rw [he]
    exact separable_mul hu h
lemma root_transfer [Fact p.Prime] {z : ℤ_[p]} (ha : a₀ ≠ 0)
    (he : P.map (algebraMap ℤ ℚ) = C a₀ * F)
    (hz : P.aeval z = 0) : F.aeval (z:ℚ_[p]) = 0 := by
  have hm : (algebraMap ℚ ℚ_[p]).comp (algebraMap ℤ ℚ) =
      (algebraMap ℤ_[p] ℚ_[p]).comp (algebraMap ℤ ℤ_[p]) :=
    Subsingleton.elim _ _
  have hu := map_aeval_eq_aeval_map hm P z
  rw [hz,map_zero,he,map_mul,aeval_C] at hu
  exact (mul_eq_zero.mp hu.symm).resolve_left ((map_ne_zero_iff _ (algebraMap ℚ ℚ_[p]).injective).mpr ha)
lemma padic_embedding (K : Type) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] (B : ℕ) :
    ∃ p : ℕ, B < p ∧ ∃ hp : Fact p.Prime, Nonempty (K →ₐ[ℚ] ℚ_[p]) := by
  let e := Field.powerBasisOfFiniteOfSeparable ℚ K
  have hf := Algebra.IsIntegral.isIntegral (R:=ℚ) e.gen
  have hs : (minpoly ℚ e.gen).Separable := (minpoly.irreducible hf).separable
  obtain ⟨P,hP,h',a,ha,he⟩ := rational_to_integral (minpoly.natDegree_pos hf).ne' hs
  obtain ⟨p,hb,hp,x,hx,hx'⟩ := simple_root hP h' B
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨z,hz⟩ := padic_root hx hx'
  exact ⟨p,hb,inferInstance,⟨e.lift (z:ℚ_[p]) (root_transfer ha he hz)⟩⟩
end GLPrime.Specialize
end
end

-- FieldLift.Finite
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Specialize
open Polynomial
variable {p ℓ n m : ℕ} {a x y b : ℤ} {P Q : ℤ[X]}
variable {S : Subring ℂ}
open Algebra
lemma generated (s : Finset S) (hs : adjoin ℤ (s:Set S) = ⊤)
    (R : Subring ℂ) (h : ∀ x ∈ s, S.subtype x ∈ R) : S ≤ R := by
  intro x hx
  let y : S := ⟨x,hx⟩
  have hy : y ∈ adjoin ℤ (s:Set S) := by rw [hs];trivial
  change S.subtype y ∈ R
  clear_value y
  induction hy using Algebra.adjoin_induction with
  | mem z hz => exact h z hz
  | algebraMap r =>
    change S.subtype (r:S) ∈ R
    rw [map_intCast]
    exact intCast_mem _ _
  | add x y _ _ hx hy => rw [map_add];exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul];exact mul_mem hx hy
theorem number_field (s : Finset S) (hs : adjoin ℤ (s:Set S) = ⊤) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (_ : FiniteDimensional ℚ K),
      Nonempty (S →+* K) := by
  let A := adjoin ℚ (S.subtype '' (s : Set S))
  have hf : FiniteType ℚ A := FiniteType.adjoin_of_finite (R:=ℚ) (s.finite_toSet.image S.subtype)
  have h : S ≤ A.toSubring :=
    generated s hs _ fun x hx => subset_adjoin ⟨x,hx,rfl⟩
  obtain ⟨I,hI⟩ := Ideal.exists_maximal A
  let K := A ⧸ I
  letI : Field K := Ideal.Quotient.field I
  have hd : FiniteDimensional ℚ K := finite_of_finite_type_of_isJacobsonRing ℚ K
  exact ⟨K,inferInstance,inferInstance,hd,⟨(Ideal.Quotient.mk I).comp (Subring.inclusion h)⟩⟩
end GLPrime.Specialize
end
end

-- FieldLift.Integral
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Specialize
open Polynomial
variable {p ℓ n m : ℕ} {a x y b : ℤ} {P Q : ℤ[X]}
variable {S : Subring ℂ}
variable {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
lemma integral_norm [Fact p.Prime] {z : ℚ_[p]} (h : IsIntegral ℤ z) : ‖z‖ ≤ 1 := by
  have he : IsIntegral ℤ_[p] z := h.tower_top
  obtain ⟨t,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp he
  rw [PadicInt.algebraMap_apply,PadicInt.norm_coe]
  exact PadicInt.norm_le_one _
omit [FiniteDimensional ℚ K] in
lemma clear_norm [Fact p.Prime] (φ : K →ₐ[ℚ] ℚ_[p]) (z : K) (ha : a ≠ 0)
    (hp : a.natAbs < p) (h : IsIntegral ℤ (a • z)) : ‖φ z‖ ≤ 1 := by
  have he : IsIntegral ℤ (φ (a • z)) := h.map φ.toRingHom.toIntAlgHom
  have hu : ‖(a:ℚ_[p])‖ = 1 := by
    rw [← PadicInt.coe_intCast,PadicInt.norm_coe]
    apply le_antisymm (PadicInt.norm_le_one _)
    rw [← not_lt,PadicInt.norm_intCast_lt_one_iff,Int.natCast_dvd]
    exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr ha) hp
  have hv := integral_norm he
  rw [map_zsmul,zsmul_eq_mul,norm_mul,hu,one_mul] at hv
  exact hv
lemma bounded_map [Fact p.Prime] (φ : S →+* ℚ_[p]) (s : Finset S)
    (hs : Algebra.adjoin ℤ (s:Set S) = ⊤) (h : ∀ z ∈ s, ‖φ z‖ ≤ 1) :
    Nonempty (S →+* ℤ_[p]) := by
  have ht : ∀ z : S, φ z ∈ PadicInt.subring p := by
    intro z
    have hz : z ∈ Algebra.adjoin ℤ (s:Set S) := by rw [hs];trivial
    induction hz using Algebra.adjoin_induction with
    | mem z hz => exact h z hz
    | algebraMap r =>
      change φ (r:S) ∈ PadicInt.subring p
      rw [map_intCast]
      exact intCast_mem _ _
    | add x y _ _ hx hy => rw [map_add];exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul];exact mul_mem hx hy
  exact ⟨φ.codRestrict (PadicInt.subring p) ht⟩
theorem choose_map [hS : Algebra.FiniteType ℤ S] (B : ℕ) :
    ∃ p : ℕ, B < p ∧ ∃ hp : Fact p.Prime, Nonempty (S →+* ℤ_[p]) := by
  obtain ⟨s,hs⟩ := hS.out
  obtain ⟨K,hK,hQ,hf,⟨φ⟩⟩ := number_field s hs
  letI : Algebra.IsAlgebraic ℤ K :=
    ⟨fun x => (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (IsAlgebraic.of_finite ℚ x)⟩
  obtain ⟨a,ha,h⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (s.image φ)
  obtain ⟨p,hb,hp,⟨ψ⟩⟩ := padic_embedding K (B+a.natAbs)
  refine ⟨p,by omega,hp,bounded_map (ψ.toRingHom.comp φ) s hs (fun z hz => ?_)⟩
  exact clear_norm ψ (φ z) ha (by omega) (h _ (mem_image_of_mem φ hz))
end GLPrime.Specialize
end
end

-- FieldLift.Fraction
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Specialize
open Polynomial
variable {p ℓ n m : ℕ} {a x y b : ℤ} {P Q : ℤ[X]}
variable {A : Type} [CommRing A] [IsDomain A] [CharZero A] [Module.Finite ℤ A]
lemma fraction_localization :
    IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)) (FractionRing A) := by
  let M := Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)
  have h₁ : M ≤ nonZeroDivisors A := by
    rintro x ⟨z,hz,rfl⟩
    apply mem_nonZeroDivisors_of_ne_zero
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℤ A)).mpr
      (nonZeroDivisors.ne_zero hz)
  have h₂ : ∀ x ∈ nonZeroDivisors A, ∃ m ∈ M, x ∣ m := by
    intro x hx
    obtain ⟨z,hz,h⟩ := (Algebra.IsAlgebraic.isAlgebraic (R:=ℤ) x).exists_ne_zero_dvd hx
    exact ⟨_,⟨z,mem_nonZeroDivisors_of_ne_zero hz,rfl⟩,h⟩
  exact (IsLocalization.iff_of_le_of_exists_dvd M (nonZeroDivisors A) h₁ h₂).mpr
    (inferInstance : IsFractionRing A (FractionRing A))
lemma int_tower (D E : Type) [CommRing D] [CommRing E] [Algebra D E] : IsScalarTower ℤ D E := by
  constructor
  intro r x y
  rw [Algebra.smul_def (r • x) y, Algebra.smul_def x y,map_zsmul,smul_mul_assoc]
lemma finite_fraction : NumberField (FractionRing A) := by
  letI : IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)) (FractionRing A) :=
    fraction_localization
  letI : FiniteDimensional ℚ (FractionRing A) :=
    @Module.Finite.of_isLocalization ℤ A ℚ (FractionRing A)
      _ _ _ _ _ _ _ _ _ _
      (IsScalarTower.of_algebraMap_eq' (R:=ℤ) (S:=ℚ) (A:=FractionRing A)
        (Subsingleton.elim _ _)) (nonZeroDivisors ℤ) _ _ _
  exact {}
omit [CharZero A] in
lemma faithful {K : Type} [Field K] [CharZero K] (φ : A →+* K) : Function.Injective φ := by
  letI : Algebra A K := φ.toAlgebra
  exact Algebra.IsAlgebraic.injective_tower_top A (FaithfulSMul.algebraMap_injective ℤ K)
end GLPrime.Specialize
end
end

-- Attach.Order
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} {K : Type} [CommRing K]
variable {φ : S →+* K} {C₀ : DM.SL → ℂ[X]}
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g : GQ} {ℓ : ℕ}
variable {q P₀ : ℕ} 
variable [NeZero N]
lemma chi_integral (χ : DirichletCharacter ℂ N) (x : ZMod N) : IsIntegral ℤ (χ x) := by
  by_cases hu : IsUnit x
  · have h : x ^ Fintype.card (ZMod N)ˣ = 1 :=
      by rw [← Nat.card_eq_fintype_card];exact congrArg Units.val (pow_card_eq_one' (x:=hu.unit))
    apply IsIntegral.of_pow (Fintype.card_pos (α:=(ZMod N)ˣ))
    rw [← map_pow,h,map_one]
    exact isIntegral_one
  rw [MulChar.map_nonunit χ hu]
  exact isIntegral_zero
theorem common_order (h : Periods S f C₀) (e : Pairing N w C₀) (he : e.over S)
    (hN : 5 ≤ N) (hχ : ∀ u, χ u ∈ S) :
    ∃ A : Subalgebra ℤ ℂ, Module.Finite ℤ A ∧ A.toSubring ≤ S ∧
      (∀ u, χ u ∈ A) ∧ goodValues f ⊆ A := by
  let T := Algebra.adjoin ℤ (goodValues f)
  have hf : Module.Finite ℤ T := e.finite h hN
  let B := Algebra.adjoin T (Set.range χ)
  have hg : Module.Finite T B := Algebra.finite_adjoin_of_finite_of_isIntegral
    (Set.finite_range χ) (by
      rintro _ ⟨x,rfl⟩
      exact (chi_integral χ x).tower_top)
  have ht : T.toSubring ≤ S := by
    intro x hx
    change x ∈ Algebra.adjoin ℤ (goodValues f) at hx
    induction hx using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨p,hp,hc,ha⟩ := ha
      letI : Fact p.Prime := ⟨hp⟩
      exact e.eigen_mem he h hN hc ha
    | algebraMap r => exact intCast_mem _ _
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  letI : IsScalarTower ℤ T B := Specialize.int_tower _ _
  have hfin : Module.Finite ℤ B := Module.Finite.trans T B
  refine ⟨B.restrictScalars ℤ,hfin,?_,
    fun u => Algebra.subset_adjoin (Set.mem_range_self u),?_⟩
  · intro x hx
    change x ∈ Algebra.adjoin T (Set.range χ) at hx
    induction hx using Algebra.adjoin_induction with
    | mem z hz => obtain ⟨u,rfl⟩ := hz;exact hχ u
    | algebraMap r => exact ht r.property
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  · intro x hx
    exact B.algebraMap_mem (⟨x,Algebra.subset_adjoin hx⟩:T)
end GLPrime.Eich
end
end

-- Attach.Witness
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} {K : Type} [CommRing K]
variable {φ : S →+* K} {C₀ : DM.SL → ℂ[X]}
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g : GQ} {ℓ : ℕ}
variable {q P₀ : ℕ} 
structure Witness (ℓ : ℕ) [Fact ℓ.Prime] (c : GQ) (a b : ℕ → ℂ) where
  A : Subalgebra ℤ ℂ
  finite : Module.Finite ℤ A
  embedding : A →+* ℤ_[ℓ]
  P : ℕ
  u : ℕ → A
  v : ℕ → A
  agree : ∀ p : ℕ, P ≤ p → p.Prime → (u p).val = a p ∧ (v p).val = b p
  ρ : AdicTrace ℓ c P (fun p => embedding (u p)) (fun p => embedding (v p))
def gap (p w : ℕ) (z : ℂ) := z^2 - (p:ℂ)^w * (p+1:ℂ)^2
lemma invert_gap {u : S} (hne : gap p w u.val ≠ 0) (hs : (gap p w u.val)⁻¹ ∈ S) :
    IsUnit (u^2 - (p:S)^w * (p+1:S)^2) := by
  refine IsUnit.of_mul_eq_one (⟨_,hs⟩:S) ?_
  apply S.subtype_injective
  rw [map_mul,map_sub,map_mul,map_pow,map_pow,map_pow,map_add,map_natCast S.subtype,map_one]
  exact mul_inv_cancel₀ hne
lemma coprime_large (hn : 0 < N) (hp : p.Prime) (ht : N < p) : p.Coprime N :=
  hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hn ht)
end GLPrime.Eich
end
end

-- Attach.Assemble
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} {K : Type} [CommRing K]
variable {φ : S →+* K} {C₀ : DM.SL → ℂ[X]}
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g : GQ} {ℓ : ℕ}
variable {q P₀ : ℕ} 
variable [NeZero N] [Fact p.Prime] {a : ℕ → ℂ}
theorem attach_aux (hN : 5 ≤ N) (hf : f.toCuspForm ≠ 0)
    (ha : ∀ p : ℕ, N < p → p.Prime → IsHeckeEigenformAtχ f p (a p))
    (hc : IsComplexConj c) (hp : (p:ZMod N) = 1) (hu : p.Coprime N) (ht : N < p)
    (hne : gap p w (a p) ≠ 0) (B : ℕ) :
    ∃ ℓ : ℕ, B < ℓ ∧ ∃ hℓ : Fact ℓ.Prime,
      Nonempty (Witness ℓ c a (fun q => χ q * (q:ℂ)^(w+1))) := by
  obtain ⟨C₀,hc₀⟩ := periods_top f hN
  obtain ⟨e⟩ := hc₀.pairing hN hf
  obtain ⟨S,hS,h₂,_,hχ,h,he,hi⟩ := e.generate_more hc₀ hN
    (Set.finite_singleton (gap p w (a p))⁻¹)
  let z : S := ⟨a p,e.eigen_mem he h hN hu (ha _ ht Fact.out)⟩
  have hs : IsUnit (z^2 - (p:S)^w * (p+1:S)^2) :=
    invert_gap hne (hi (Set.mem_singleton _))
  obtain ⟨A,hA,hle,hχA,hV⟩ := common_order h e he hN hχ
  let i := Subring.inclusion hle
  obtain ⟨ℓ,hl,hℓ,⟨φ⟩⟩ := Specialize.choose_map (S:=S) (B+N+p)
  have hℓ' : Nat.Prime ℓ := hℓ.out
  have hNℓ := (coprime_large (NeZero.pos N) hℓ' (by omega)).symm
  have hpℓ := (coprime_large (NeZero.pos p) hℓ' (by omega)).symm
  let P₀ := N+ℓ+1
  have hg (q : ℕ) (ht : P₀ ≤ q) (hq : q.Prime) : q.Coprime N ∧ q.Coprime ℓ := by
    unfold P₀ at ht
    exact ⟨coprime_large (NeZero.pos N) hq (by omega),coprime_large hℓ'.pos hq (by omega)⟩
  have hsmall (q) (ht : P₀ ≤ q) : N < q := by unfold P₀ at ht;omega
  have hv (q : ℕ) (ht : P₀ ≤ q ∧ q.Prime) : a q ∈ A :=
    hV ⟨q,ht.2,(hg q ht.1 ht.2).1,ha q (hsmall _ ht.1) ht.2⟩
  let u (q : ℕ) : A := if ht : P₀ ≤ q ∧ q.Prime then ⟨a q,hv q ht⟩ else 0
  let v (q : ℕ) : A := ⟨χ q * (q:ℂ)^(w+1),A.mul_mem (hχA _)
    (A.pow_mem (natCast_mem A _) _)⟩
  have hx (q) (ht : P₀ ≤ q) (hq : Nat.Prime q) : (u q).val = a q := by simp [u,ht,hq]
  have heig (q) (ht : P₀ ≤ q) (hq : Nat.Prime q) : IsHeckeEigenformAtχ f q (i (u q)).val := by
    change IsHeckeEigenformAtχ f q (u q).val
    rw [hx q ht hq]
    exact ha q (hsmall _ ht) hq
  obtain ⟨P',hP,⟨τ⟩⟩ := h.adic hχ e he hN hp hu (ha p ht Fact.out :
    IsHeckeEigenformAtχ f p z.val) hs hf heig hc φ h₂ hNℓ hpℓ hg
  have hm : (fun q => φ (factor hχ w q)) = (fun q => (φ.comp i) (v q)) := by
    funext q
    rw [RingHom.comp_apply]
    congr 1
  rw [hm] at τ
  exact ⟨ℓ,by omega,hℓ,⟨⟨A,hA,φ.comp i,P',u,v,
    fun q hq hq' => ⟨hx q (hP.trans hq) hq',rfl⟩,τ⟩⟩⟩
end GLPrime.Eich
end
end

-- Attach.Form
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} {K : Type} [CommRing K]
variable {φ : S →+* K} {C₀ : DM.SL → ℂ[X]}
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g : GQ} {ℓ : ℕ}
variable {q P₀ : ℕ} 
open OGP (Form)
variable {a : ℕ → ℂ}
theorem attach_form (hf : Form N k χ a) (hc : IsComplexConj c) (B : ℕ) :
    ∃ ℓ : ℕ, B < ℓ ∧ ∃ hℓ : Fact ℓ.Prime,
      Nonempty (Witness ℓ c a (fun q => χ q * (q:ℂ)^(k-1))) := by
  let w := k-2
  have hk : k = w+2 := (Nat.sub_add_cancel hf.weight).symm
  have hl : 0 < N := hf.level
  have hN : 5 ≤ 5*N := by omega
  letI : NeZero N := ⟨hl.ne'⟩
  letI : NeZero (5*N) := ⟨by omega⟩
  obtain ⟨ψ,f,h₀,ha⟩ := raise_all hf hk
  have hf' : Form N (w+2) χ a := hk ▸ hf
  obtain ⟨p,ht,hp,hu,he,hne⟩ := choose_prime hf' (5*N) (5*N)
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨ℓ,hl,hℓ,⟨t⟩⟩ := attach_aux (a:=a) hN h₀
    (fun q hq hq' => (ha q hq hq').1) hc he hu ht hne B
  refine ⟨ℓ,hl,hℓ,?_⟩
  let P' := max t.P (5*N+1)
  let v : AdicTrace ℓ c P' (fun q => t.embedding (t.u q)) (fun q => t.embedding (t.v q)) :=
    { t.ρ with
      primes := fun q hq => t.ρ.primes q (le_of_max_le_left hq)
      unramified := fun q hq => t.ρ.unramified q (le_of_max_le_left hq) }
  refine ⟨⟨t.A,t.finite,t.embedding,P',t.u,t.v,?_,v⟩⟩
  intro q hq hq'
  have hh := t.agree q (le_of_max_le_left hq) hq'
  refine ⟨hh.1,hh.2.trans ?_⟩
  rw [(ha q (le_of_max_le_right hq) hq').2,show w+1 = k-1 by omega]
end GLPrime.Eich
end
end

-- Attach.Field
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
variable {S : Subring ℂ} {K : Type} [CommRing K]
variable {φ : S →+* K} {C₀ : DM.SL → ℂ[X]}
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g : GQ} {ℓ : ℕ}
variable {q P₀ : ℕ} 
variable [Fact ℓ.Prime] {a b : ℕ → ℂ}
structure Common (ℓ : ℕ) [Fact ℓ.Prime] (c : GQ) (a b : ℕ → ℂ) where
  E : Type
  [field : Field E]
  [nf : NumberField E]
  arch : E →+* ℂ
  localMap : E →+* ℚ_[ℓ]
  A : ℕ → E
  B : ℕ → E
  integral : ∀ p, IsIntegral ℤ (A p) ∧ IsIntegral ℤ (B p)
  u : ℕ → ℤ_[ℓ]
  v : ℕ → ℤ_[ℓ]
  match_local : ∀ p, localMap (A p) = u p ∧ localMap (B p) = v p
  P : ℕ
  match_arch : ∀ p : ℕ, P ≤ p → p.Prime → arch (A p) = a p ∧ arch (B p) = b p
  ρ : AdicTrace ℓ c P u v
lemma integral_image {D F : Type} [CommRing D] [CommRing F] [Module.Finite ℤ D]
    (i : D →+* F) (x : D) : IsIntegral ℤ (i x) :=
  (Algebra.IsIntegral.isIntegral (R:=ℤ) x).map i.toIntAlgHom
theorem Witness.common (t : Witness ℓ c a b) : Nonempty (Common ℓ c a b) := by
  let A := t.A
  have : Module.Finite ℤ A := t.finite
  let E := FractionRing A
  letI : NumberField E := Specialize.finite_fraction
  let w : A →+* ℚ_[ℓ] := (algebraMap ℤ_[ℓ] ℚ_[ℓ]).comp t.embedding
  let ε : E →+* ℂ := IsFractionRing.lift (Specialize.faithful A.val.toRingHom)
  let θ : E →+* ℚ_[ℓ] := IsFractionRing.lift (Specialize.faithful w)
  let i := algebraMap A E
  have hε (x : A) : ε (i x) = x.val :=
    IsFractionRing.lift_algebraMap (Specialize.faithful A.val.toRingHom) _
  have hθ (x : A) : θ (i x) = t.embedding x :=
    IsFractionRing.lift_algebraMap (Specialize.faithful w) _
  have hi (x : A) : @IsIntegral ℤ E _ _ (Ring.toIntAlgebra E) (i x) :=
    integral_image i x
  exact ⟨⟨E,ε,θ,i ∘ t.u,i ∘ t.v,fun _ => ⟨hi _,hi _⟩,
    fun q => t.embedding (t.u q),fun q => t.embedding (t.v q),
    fun q => ⟨hθ _,hθ _⟩,t.P,fun q hq hp =>
      ⟨(hε _).trans (t.agree q hq hp).1,(hε _).trans (t.agree q hq hp).2⟩,t.ρ⟩⟩
theorem all_weights (hf : OGP.Form N k χ a) (hc : IsComplexConj c) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ ∃ hp : Fact p.Prime,
      Nonempty (Common p c a (fun q => χ q * (q:ℂ)^(k-1))) := by
  obtain ⟨p,hp,h,⟨t⟩⟩ := attach_form hf hc B
  exact ⟨p,hp,h,t.common⟩
end GLPrime.Eich
end
end

end DeltaShadowAngles
