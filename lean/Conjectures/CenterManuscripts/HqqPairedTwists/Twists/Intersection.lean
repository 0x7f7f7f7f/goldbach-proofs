import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Arithmetic
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Specialization
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Cover2
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Deformation1
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Series

-- Twists.Orbits.Base
section

/-!
Public interfaces for complete sets of representatives and change of
variables. The forward and reverse witnesses use the same matrix A.
Uniqueness follows from its nonzero determinant. Invariance of a weight
is only required on the support of its predicate.
-/
namespace HqqPT.Orbits
open HqqPT.Orbit Modular.HqqCM
noncomputable section

def FixedComplete : Prop :=
  ∀ (N n : ℕ) [NeZero N], 0 < n → ∃ S : Finset Node, Complete N (Fixed n) S

def PureComplete : Prop :=
  ∀ (N n : ℕ) [NeZero N], 0 < n → ∃ S : Finset Node, Complete N (Pure n) S

def Via (A : MatInt) (x y : Node) : Prop :=
  IsIsogeny A x.2 y.2 ∧ y.1 * A = A * x.1

def Descends (N : ℕ) (P : Node → Prop) (e : Node → ℂ) : Prop :=
  ∀ x y, P x → Similar N x y → P y ∧ e x = e y

def Reindex : Prop :=
  ∀ {N : ℕ} [NeZero N], 32 ≤ N →
  ∀ {P Q : Node → Prop} {e f : Node → ℂ} {S T : Finset Node},
    Complete N P S → Complete N Q T → Descends N P e → Descends N Q f →
    ∀ A : MatInt, 0 < A.det →
    (∀ x, P x → ∃ y, Q y ∧ Via A x y ∧ e x = f y) →
    (∀ y, Q y → ∃ x, P x ∧ Via A x y) →
    (∑ x ∈ S, e x) = ∑ y ∈ T, f y

end
end HqqPT.Orbits

end

-- Twists.Orbits.Common
section

/-!
Transport of a marked matrix and its point. We use the action, cancellation
and adjugate lemmas from HqqDenominatorGuard.Isogenies. Keeping the integral
intertwining equation avoids any choice of a rational matrix inverse.
-/
namespace HqqPT.Orbits
open HqqPT.Orbit UpperHalfPlane Modular Modular.HqqCM HqqTwin
open scoped MatrixGroups
noncomputable section

variable {N n m : ℕ} {A B : MatInt} {x y z : Node} {P : Node → Prop} {S : Finset Node}

theorem isogeny_exists (hA : 0 < A.det) (w : ℍ) : ∃ w', IsIsogeny A w w' :=
  ⟨moebiusAct A w, hA, rfl⟩

theorem via_mul (k : Via B y z) (h : Via A x y) : Via (B * A) x z := by
  refine ⟨k.1.mul h.1, ?_⟩
  rw [← mul_assoc, k.2, mul_assoc, h.2, mul_assoc]

theorem via_unique (h : Via A x y) (k : Via A x z) : y = z :=
  Prod.ext (h.1.isRegular.right (h.2.trans k.2.symm)) (h.1.2.symm.trans k.1.2)

theorem via_adj (h : Via A x y) : Via A.adjugate y x := by
  refine ⟨h.1.adjugate, h.1.isRegular.left ?_⟩
  change A * (x.1 * A.adjugate) = A * (A.adjugate * y.1)
  rw [← mul_assoc, ← h.2, mul_assoc, Matrix.mul_adjugate,
    ← mul_assoc, Matrix.mul_adjugate, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

theorem via_trace (h : Via A x y) : x.1.trace = y.1.trace := by
  apply mul_left_cancel₀ h.1.1.ne'
  calc
    A.det * x.1.trace = (A.adjugate * (A * x.1)).trace := by
      rw [← mul_assoc, Matrix.adjugate_mul, smul_mul_assoc, one_mul,
        Matrix.trace_smul, smul_eq_mul]
    _ = ((A * A.adjugate) * y.1).trace := by
      rw [← h.2, ← mul_assoc, Matrix.trace_mul_comm (A.adjugate * y.1) A, mul_assoc]
    _ = A.det * y.1.trace := by
      rw [Matrix.mul_adjugate, smul_mul_assoc, one_mul, Matrix.trace_smul, smul_eq_mul]

theorem via_det (h : Via A x y) : x.1.det = y.1.det := by
  apply mul_left_cancel₀ h.1.1.ne'
  rw [← Matrix.det_mul, ← h.2, Matrix.det_mul, mul_comm]

theorem via_isogeny (h : Via A x y) (hx : IsIsogeny x.1 x.2 x.2) :
    IsIsogeny y.1 y.2 y.2 := by
  refine ⟨by rw [← via_det h]; exact hx.1, ?_⟩
  have e := (h.1.mul hx).2
  rw [← h.2, moebiusAct_mul _ h.1.1, h.1.2] at e
  exact e

theorem via_pure (h : Via A x y) (hx : Pure m x) : Pure m y :=
  ⟨(via_det h).symm.trans hx.1, via_isogeny h hx.2.1, (via_trace h).symm.trans hx.2.2⟩

theorem via_pure_iff (h : Via A x y) : Pure m x ↔ Pure m y :=
  ⟨via_pure h, via_pure (via_adj h)⟩

theorem via_fixed (h : Via A x y) (hx : Fixed n x) : Fixed n y := by
  refine ⟨(via_det h).symm.trans hx.1, via_isogeny h hx.2.1, fun a e => hx.2.2 a ?_⟩
  apply h.1.isRegular.left
  change A * x.1 = A * (a • (1 : MatInt))
  rw [← h.2, e, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

theorem isogeny_add_scalar {w : ℍ} (h : IsIsogeny A w w) (a : ℤ)
    (hp : 0 < (A + a • (1 : MatInt)).det) : IsIsogeny (A + a • (1 : MatInt)) w w := by
  have e := (div_eq_iff (denom_ne_zero_of_det_pos h.1 w)).mp (isIsogeny_iff_div_eq.mp h)
  apply isIsogeny_iff_div_eq.mpr
  apply (div_eq_iff (denom_ne_zero_of_det_pos hp w)).mpr
  simp only [rowValue, Matrix.add_apply, Matrix.smul_apply] at e ⊢
  norm_num [Matrix.one_apply]
  linear_combination e

section Principal

variable {γ δ : SL(2,ℤ)}

theorem val_mul (γ δ : SL(2,ℤ)) : (γ * δ).val = γ.val * δ.val := rfl

theorem val_inv_mul (γ : SL(2,ℤ)) : (γ⁻¹).val * γ.val = (1 : MatInt) := by
  rw [← val_mul, inv_mul_cancel]
  rfl

theorem val_mul_inv (γ : SL(2,ℤ)) : γ.val * (γ⁻¹).val = (1 : MatInt) := by
  rw [← val_mul, mul_inv_cancel]
  rfl

theorem principal_one (N : ℕ) : CM.red N (1 : SL(2,ℤ)) = 1 :=
  map_one (CM.red N)

theorem principal_mul (hγ : CM.red N γ = 1) (hδ : CM.red N δ = 1) :
    CM.red N (γ * δ : SL(2,ℤ)) = 1 := by
  rw [val_mul, map_mul, hγ, hδ, one_mul]

theorem principal_inv (hγ : CM.red N γ = 1) : CM.red N (γ⁻¹ : SL(2,ℤ)) = 1 := by
  calc
    _ = CM.red N γ * CM.red N (γ⁻¹ : SL(2,ℤ)) := by rw [hγ, one_mul]
    _ = 1 := by rw [← map_mul, val_mul_inv, map_one]

theorem principal_conj (δ : SL(2,ℤ)) (hγ : CM.red N γ = 1) :
    CM.red N (δ * γ * δ⁻¹ : SL(2,ℤ)) = 1 := by
  rw [val_mul, val_mul, map_mul, map_mul, hγ, mul_one, ← map_mul, val_mul_inv, map_one]

theorem principal_mono {L : ℕ} (hd : N ∣ L) (hγ : CM.red L γ = 1) : CM.red N γ = 1 := by
  change reduce L γ = 1 at hγ
  change reduce N γ = 1
  rw [← mapMatrix_reduce hd, hγ, map_one]

def move (γ : SL(2,ℤ)) (x : Node) : Node := (γ.val * x.1 * (γ⁻¹).val, γ • x.2)

theorem via_move (γ : SL(2,ℤ)) (x : Node) : Via γ.val x (move γ x) := by
  refine ⟨isIsogeny_coe_iff.mpr rfl, ?_⟩
  change γ.val * x.1 * (γ⁻¹).val * γ.val = γ.val * x.1
  rw [mul_assoc, val_inv_mul, mul_one]

theorem move_one (x : Node) : move 1 x = x := by
  simp [move]

theorem move_mul (γ δ : SL(2,ℤ)) (x : Node) : move (γ * δ) x = move γ (move δ x) :=
  via_unique (via_move _ _) (via_mul (via_move γ _) (via_move δ x))

theorem similar_iff : Similar N x y ↔ ∃ γ : SL(2,ℤ), CM.red N γ = 1 ∧ Via γ.val x y := by
  simp only [HqqPT.Orbit.Similar, Via, isIsogeny_coe_iff]

theorem similar_move (hγ : CM.red N γ = 1) (x : Node) : Similar N x (move γ x) :=
  similar_iff.mpr ⟨γ, hγ, via_move _ _⟩

theorem similar_move_iff : Similar N x y ↔ ∃ γ : SL(2,ℤ), CM.red N γ = 1 ∧ move γ x = y := by
  constructor
  · intro h
    obtain ⟨γ, hγ, h⟩ := similar_iff.mp h
    exact ⟨γ, hγ, via_unique (via_move γ x) h⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact similar_move hγ _

theorem similar_refl (N : ℕ) (x : Node) : Similar N x x :=
  similar_move_iff.mpr ⟨1, principal_one N, move_one _⟩

theorem similar_symm (h : Similar N x y) : Similar N y x := by
  obtain ⟨γ, hγ, rfl⟩ := similar_move_iff.mp h
  exact similar_move_iff.mpr ⟨γ⁻¹, principal_inv hγ, by
    rw [← move_mul, inv_mul_cancel, move_one]⟩

theorem similar_trans (h : Similar N x y) (k : Similar N y z) : Similar N x z := by
  obtain ⟨γ, hγ, h⟩ := similar_iff.mp h
  obtain ⟨δ, hδ, k⟩ := similar_iff.mp k
  exact similar_iff.mpr ⟨δ * γ, principal_mul hδ hγ, via_mul k h⟩

theorem similar_equiv (N : ℕ) : Equivalence (Similar N) :=
  ⟨similar_refl N, fun h => similar_symm h, fun h k => similar_trans h k⟩

theorem similar_mono {L : ℕ} (hd : N ∣ L) (h : Similar L x y) : Similar N x y := by
  obtain ⟨γ, hγ, hv⟩ := similar_iff.mp h
  exact similar_iff.mpr ⟨γ, principal_mono hd hγ, hv⟩

theorem similar_trace (h : Similar N x y) : x.1.trace = y.1.trace := by
  obtain ⟨_, _, hv⟩ := similar_iff.mp h
  exact via_trace hv

theorem similar_det (h : Similar N x y) : x.1.det = y.1.det := by
  obtain ⟨_, _, hv⟩ := similar_iff.mp h
  exact via_det hv

theorem similar_fixed (h : Similar N x y) (hx : Fixed n x) : Fixed n y := by
  obtain ⟨_, _, hv⟩ := similar_iff.mp h
  exact via_fixed hv hx

theorem similar_pure (h : Similar N x y) (hx : Pure n x) : Pure n y := by
  obtain ⟨_, _, hv⟩ := similar_iff.mp h
  exact via_pure hv hx

theorem similar_reduce (h : Similar N x y) : reduce N x.1 = reduce N y.1 := by
  obtain ⟨γ, hγ, _, e⟩ := h
  change reduce N γ = 1 at hγ
  have h' := congrArg (reduce N) e
  rw [map_mul, map_mul, hγ, mul_one, one_mul] at h'
  exact h'.symm

theorem complete_eq (h : Complete N P S) (hx : x ∈ S) (hy : y ∈ S)
    (he : Similar N x y) : x = y :=
  (h.2 x (h.1 x hx)).unique ⟨hx, similar_refl _ _⟩ ⟨hy, he⟩

end Principal

/-- A finite cover by equivalence classes suffices. The centres of the
cover need not satisfy the predicate. Choose one member of the predicate
per class meeting it. -/
theorem transversal {α : Type} {R : α → α → Prop} (hr : Equivalence R)
    (p : α → Prop) (s : Set α) (hs : s.Finite)
    (hc : ∀ x, p x → ∃ y ∈ s, R x y) :
    ∃ t : Finset α, (∀ x ∈ t, p x) ∧ ∀ x, p x → ∃! y, y ∈ t ∧ R x y := by
  classical
  let key : α → Set α := fun x => {y | R x y}
  have he (x y : α) : key x = key y ↔ R x y := by
    constructor
    · intro h
      change y ∈ key x
      rw [h]
      exact hr.refl y
    · intro h
      exact Set.ext fun z => ⟨fun k => hr.trans (hr.symm h) k, fun k => hr.trans h k⟩
  let I := key '' {x | p x}
  have hI : I.Finite := by
    apply (hs.image key).subset
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := hc x hx
    exact ⟨y, hy, ((he x y).mpr hxy).symm⟩
  have hw : ∀ i : I, ∃ x, p x ∧ key x = i.val := fun i => i.property
  choose f hf hk using hw
  let _ := hI.fintype
  have ht := Set.finite_range f
  refine ⟨ht.toFinset, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, rfl⟩ := ht.mem_toFinset.mp hx
    exact hf i
  · intro x hx
    let i : I := ⟨key x, x, hx, rfl⟩
    refine ⟨f i, ⟨ht.mem_toFinset.mpr ⟨i, rfl⟩, (he x _).mp (hk i).symm⟩, ?_⟩
    rintro y ⟨hy, hxy⟩
    obtain ⟨j, rfl⟩ := ht.mem_toFinset.mp hy
    exact congrArg f (Subtype.ext ((hk j).symm.trans ((he x _).mpr hxy).symm) : j = i)

end
end HqqPT.Orbits

end

-- Twists.Pic.Masses
section

/-! Summation of a divisor on a principal cover. Canonical centres
put finitely many separate lists on a common domain of summation. -/
namespace HqqPT.Pic
open UpperHalfPlane Modular Modular.HqqCM Curve HqqTwin Finset
open scoped MatrixGroups Classical

noncomputable section
variable {N L : ℕ} {x y : ℍ} {d : ℍ → ℤ} {Z S : Finset ℍ}

def pointMass (N : ℕ) (x y : ℍ) : ℤ := if SameLevel N x y then 1 else 0

theorem mass_same {x x' : ℍ} (h : SameLevel N x x') (y : ℍ) :
    pointMass N x y = pointMass N x' y := by
  have he : SameLevel N x y ↔ SameLevel N x' y :=
    ⟨same_trans (same_symm h),same_trans h⟩
  rw [pointMass,pointMass,he]

theorem mass_ne : pointMass N x y ≠ 0 ↔ SameLevel N x y := by
  simp [pointMass]

theorem lower_level (hd : N ∣ L) (h : SameLevel L x y) : SameLevel N x y := by
  obtain ⟨γ,hγ,he⟩ := h
  exact ⟨γ,Orbits.principal_mono hd hγ,he⟩

theorem pt_same (h : SameLevel N x y) (hd : 32 ∣ N) : mapPt x = mapPt y := by
  obtain ⟨γ,hγ,rfl⟩ := h
  exact (periodic_map hd γ hγ _).symm

def centre (N : ℕ) (z : ℍ) : ℍ := Classical.epsilon (SameLevel N z)

theorem centre_same (N : ℕ) (z : ℍ) : SameLevel N z (centre N z) :=
  Classical.epsilon_spec ⟨z,same_refl N z⟩

theorem centre_eq (h : SameLevel N x y) : centre N x = centre N y := by
  have e : SameLevel N x = SameLevel N y := funext fun z =>
    propext ⟨same_trans (same_symm h),same_trans h⟩
  rw [centre,centre,e]

theorem same_of_centre (h : centre N x = centre N y) : SameLevel N x y := by
  have e := centre_same N x
  rw [h] at e
  exact same_trans e (same_symm (centre_same N y))

theorem centre_fixed (h : x ∈ S.image (centre L)) : centre L x = x := by
  obtain ⟨y,_,rfl⟩ := mem_image.mp h
  exact (centre_eq (centre_same L y)).symm

def Covers (L : ℕ) (d : ℍ → ℤ) (Z : Finset ℍ) : Prop :=
  ∀ x, d x ≠ 0 → ∃ y ∈ Z, SameLevel L x y

theorem covers_of_reps (h : Reps L d Z) : Covers L d Z :=
  fun x hx => (h x hx).exists

theorem common_reps (h : Covers L d S) : Reps L d (S.image (centre L)) := by
  intro x hx
  obtain ⟨y,hy,he⟩ := h x hx
  refine ⟨centre L y,⟨mem_image_of_mem _ hy,same_trans he (centre_same L y)⟩,?_⟩
  intro t ht
  exact (centre_fixed ht.1).symm.trans (centre_eq (same_trans (same_symm ht.2) he))

theorem same_sum (hL : 32 ∣ L) (hp : ∀ x y, SameLevel L x y → d x = d y)
    (hZ : Reps L d Z) (hS : Reps L d S) (l : APt →+ ℂ) :
    (∑ z ∈ Z, (d z:ℂ) * l (mapPt z)) = ∑ z ∈ S, (d z:ℂ) * l (mapPt z) := by
  have trim (T : Finset ℍ) : (∑ z ∈ T, (d z:ℂ) * l (mapPt z)) =
      ∑ z ∈ T.filter (fun z => d z ≠ 0), (d z:ℂ) * l (mapPt z) := by
    rw [sum_filter]
    refine sum_congr rfl fun z _ => ?_
    by_cases h : d z = 0 <;> simp [h]
  rw [trim Z,trim S]
  let f := fun x (hx : x ∈ Z.filter (fun z => d z ≠ 0)) =>
    (hS x (mem_filter.mp hx).2).exists.choose
  have e (x) (hx : x ∈ Z.filter (fun z => d z ≠ 0)) : f x hx ∈ S ∧ SameLevel L x (f x hx) :=
    (hS x (mem_filter.mp hx).2).exists.choose_spec
  refine sum_bij f ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨(e x hx).1, (hp _ _ (e x hx).2) ▸ (mem_filter.mp hx).2⟩
  · intro x hx y hy hxy
    have he := (e x hx).2
    rw [hxy] at he
    exact (hZ x (mem_filter.mp hx).2).unique ⟨(mem_filter.mp hx).1,same_refl _ _⟩
      ⟨(mem_filter.mp hy).1,same_trans he (same_symm (e y hy).2)⟩
  · intro y hy
    obtain ⟨hy,hn⟩ := mem_filter.mp hy
    obtain ⟨x,hx,he⟩ := (hZ y hn).exists
    have hx' : x ∈ Z.filter (fun z => d z ≠ 0) :=
      mem_filter.mpr ⟨hx,(hp _ _ he) ▸ hn⟩
    exact ⟨x,hx',(hS x (mem_filter.mp hx').2).unique (e x hx') ⟨hy,same_symm he⟩⟩
  intro x hx
  rw [hp _ _ (e x hx).2,pt_same (e x hx).2 hL]

variable [NeZero L]

def subgroup (N L : ℕ) [NeZero L] : Finset (Sheets L) :=
  univ.filter fun b => CM.red N (lift b) = 1

theorem in_subgroup (hd : N ∣ L) {γ : SL(2,ℤ)} (hγ : CM.red N γ = 1) :
    (γ : Sheets L) ∈ subgroup N L := by
  let δ := lift (γ : Sheets L)
  have he : CM.red L (δ * γ⁻¹ : SL(2,ℤ)) = 1 :=
    (red_eq _).mpr (by rw [sl_mul_mod,sl_inv_mod,show (δ : Sheets L) = _ from red_lift _,
      mul_inv_cancel])
  have h := (red_eq _).mp (Orbits.principal_mono hd he)
  rw [sl_mul_mod,sl_inv_mod,(red_eq _).mp hγ,inv_one,mul_one] at h
  exact mem_filter.mpr ⟨mem_univ _,(red_eq _).mpr h⟩

def lifts (N L : ℕ) [NeZero L] (x : ℍ) : Finset ℍ :=
  (subgroup N L).image (fun b => lift b • x)

theorem lifts_cover (hd : N ∣ L) (x : ℍ) : Covers L (pointMass N x) (lifts N L x) := by
  intro y hy
  obtain ⟨γ,hγ,rfl⟩ := mass_ne.mp hy
  exact ⟨_,mem_image_of_mem _ (in_subgroup hd hγ),same_of_mod (red_lift _).symm _⟩

end
end HqqPT.Pic

end

-- Twists.Pic.Action
section

/-! Analytic formulae for the graphs of positive integral matrices.
A fixed point with derivative one forces the matrix to be scalar. -/

namespace HqqPT.Pic
open UpperHalfPlane Modular Modular.HqqCM Curve Orbit Filter Topology Matrix
open ModularForm Derivative
open scoped MatrixGroups Manifold Classical

noncomputable section
variable {A B : MatInt} {N : ℕ} {z : ℍ}

theorem act_md (hA : 0 < A.det) : MDiff (moebiusAct A) := by
  have h (i : Fin 2) : MDiff (rowValue A i) :=
    (mdifferentiable_const.mul UpperHalfPlane.mdifferentiable_coe).add mdifferentiable_const
  have hq := (h 0).div (h 1) (denom_ne_zero_of_det_pos hA)
  intro z
  exact (mdifferentiableAt_ofComplex ((im_div_pos_iff A z).mpr hA)).comp z (hq z)

theorem act_injective (hA : 0 < A.det) : Function.Injective (moebiusAct A) := by
  have inv (z : ℍ) : moebiusAct A.adjugate (moebiusAct A z) = z :=
    IsIsogeny.adjugate (show IsIsogeny A z (moebiusAct A z) from ⟨hA,rfl⟩) |>.2
  exact Function.LeftInverse.injective inv

theorem speed_ne (hA : 0 < A.det) (z : ℍ) : speed A z ≠ 0 :=
  div_ne_zero (Int.cast_ne_zero.mpr hA.ne') (pow_ne_zero _ (denom_ne_zero_of_det_pos hA _))

theorem speed_mul (A : MatInt) (hB : 0 < B.det) (z : ℍ) :
    speed (A*B) z = speed A (moebiusAct B z) * speed B z := by
  rw [speed,speed,speed,det_mul,Int.cast_mul,row_mul_of_det_pos _ hB,
    mul_pow,div_mul_div_comm]

theorem speed_sl (γ : SL(2,ℤ)) (z : ℍ) :
    speed γ.val z = (denom γ z ^ (2:ℤ))⁻¹ := by
  rw [speed,γ.det_coe,Int.cast_one,one_div]
  simp [ModularGroup.denom_apply]

theorem has_speed (hA : 0 < A.det) (z : ℍ) :
    HasDerivAt (fun w => (moebiusAct A (ofComplex w) : ℂ)) (speed A z) (z:ℂ) := by
  let r := fun i w => (A i 0:ℂ) * w + A i 1
  have h (i : Fin 2) : HasDerivAt (r i) (A i 0:ℂ) (z:ℂ) := by
    simpa [r] using ((hasDerivAt_id' (z:ℂ)).const_mul (A i 0:ℂ)).add_const (A i 1:ℂ)
  have he : (fun w => (moebiusAct A (ofComplex w) : ℂ)) =ᶠ[𝓝 (z:ℂ)]
      fun w => r 0 w / r 1 w := by
    filter_upwards [(Complex.continuous_im.continuousAt (x := (z:ℂ))).preimage_mem_nhds
      (Ioi_mem_nhds z.im_pos)] with w hw
    change 0 < w.im at hw
    simp only [coe_moebiusAct hA,rowValue,ofComplex_apply_of_im_pos hw,r]
  have hd : r 1 z ≠ 0 := denom_ne_zero_of_det_pos hA _
  have eq : speed A z = ((A 0 0:ℂ)*r 1 z - r 0 z*(A 1 0:ℂ)) / (r 1 z)^2 := by
    unfold speed
    rw [Matrix.det_fin_two]
    simp only [r,rowValue,Int.cast_sub,Int.cast_mul]
    ring
  rw [eq]
  exact ((h 0).div (h 1) hd).congr_of_eventuallyEq he

theorem normalized_chain {f : ℍ → ℂ} (hf : MDiff f) (hA : 0 < A.det) (z : ℍ) :
    normalizedDerivOfComplex (f ∘ moebiusAct A) z =
      speed A z * normalizedDerivOfComplex f (moebiusAct A z) := by
  let p := fun w => (moebiusAct A (ofComplex w) : ℂ)
  have e : (f ∘ moebiusAct A) ∘ ofComplex = (f ∘ ofComplex) ∘ p := by
    funext w
    simp [p]
  have hz : p z = (moebiusAct A z : ℂ) := by simp [p]
  have hd : DifferentiableAt ℂ (f ∘ ofComplex) (p z) := by
    rw [hz]
    exact (analyticAt_ofComplex hf _).differentiableAt
  have hp : HasDerivAt p (speed A z) (z:ℂ) := has_speed hA z
  rw [normalizedDerivOfComplex,normalizedDerivOfComplex,e,
    deriv_comp _ hd hp.differentiableAt,hp.deriv,hz]
  ring

theorem denom_real (hA : 0 < A.det) (hs : speed A z = 1) : A 1 0 = 0 := by
  have e : (A.det:ℂ) = rowValue A 1 z ^ 2 :=
    (div_eq_one_iff_eq (pow_ne_zero _ (denom_ne_zero_of_det_pos hA z))).mp hs
  have hr : rowValue A 1 z ^ 2 = (↑(Real.sqrt A.det):ℂ)^2 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by exact_mod_cast hA.le),← e]
    simp
  have hi : (rowValue A 1 z).im = 0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr with he|he <;> simp [he]
  simp only [rowValue,Complex.add_im,Complex.mul_im,Complex.intCast_im,
    Complex.intCast_re,zero_mul,add_zero] at hi
  exact Int.cast_eq_zero.mp ((mul_eq_zero.mp hi).resolve_right z.im_pos.ne')

theorem fixed_scalar (h : IsIsogeny A z z) (he : speed A z = 1) :
    A = A 1 1 • (1 : MatInt) :=
  h.eq_smul_one (by simp [rowValue,denom_real h.1 he])

theorem fixed_simple (h : IsIsogeny A z z) (he : speed A z ≠ 1) :
    orderAt (fun x => gap (moebiusAct A x) x) z = 1 := by
  have hf : MDiff (fun x => gap (moebiusAct A x) x) :=
    UpperHalfPlane.mdifferentiable_coe.sub (UpperHalfPlane.mdifferentiable_coe.comp (act_md h.1))
  apply (hf.contMDiff z).analyticAt_comp_symm.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
  · change gap (moebiusAct A (ofComplex (z:ℂ))) (ofComplex (z:ℂ)) = 0
    rw [ofComplex_apply,h.2,gap,sub_self]
  have hi : HasDerivAt (fun w => (ofComplex w:ℂ)) 1 (z:ℂ) := by
    apply (hasDerivAt_id' _).congr_of_eventuallyEq
    filter_upwards [(Complex.continuous_im.continuousAt (x := (z:ℂ))).preimage_mem_nhds
      (Ioi_mem_nhds z.im_pos)] with w hw
    change 0 < w.im at hw
    rw [ofComplex_apply_of_im_pos hw]
  exact (hi.sub (has_speed h.1 z)).deriv.symm ▸ sub_ne_zero.mpr he.symm

theorem simple_action (hA : 0 < A.det) (hs : OffScalar (reduce N A)) :
    SimpleGraph N (moebiusAct A) := by
  intro z γ hg he
  have hm : IsIsogeny (γ.val*A) z z := by
    exact (isIsogeny_coe_iff.mpr he).mul (show IsIsogeny A z (moebiusAct A z) from ⟨hA,rfl⟩)
  have hn : speed (γ.val*A) z ≠ 1 := by
    intro eq
    have e := congrArg (reduce N) (fixed_scalar hm eq)
    rw [map_mul,show reduce N γ.val = 1 from hg,one_mul,map_zsmul,map_one] at e
    exact hs _ e
  simpa only [moebiusAct_coe_mul γ hA] using fixed_simple hm hn

end
end HqqPT.Pic

end

-- Twists.Pic.Rigidity
section

/-! Equality of two j-branches lifts to a single global modular substitution.
It suffices to compare the values and derivatives at one ordinary point. -/
namespace HqqPT.Pic
open UpperHalfPlane Modular Modular.HqqCM Curve Orbit Filter Topology Matrix
open ModularForm Derivative
open scoped MatrixGroups Manifold Classical

noncomputable section
variable {A B : MatInt} {z : ℍ} {γ : SL(2,ℤ)}

theorem pos_sl (γ : SL(2,ℤ)) : 0 < γ.val.det := by rw [γ.det_coe]; decide

theorem pos_left (γ : SL(2,ℤ)) (hA : 0 < A.det) : 0 < (γ.val*A).det :=
  by rw [det_mul];exact mul_pos (pos_sl γ) hA

theorem det_adj (A : MatInt) : A.adjugate.det = A.det := by
  rw [det_adjugate]
  simp

theorem pos_adj (hA : 0 < A.det) : 0 < A.adjugate.det := by rwa [det_adj]

theorem adj_act (hA : 0 < A.det) (z : ℍ) :
    moebiusAct A.adjugate (moebiusAct A z) = z :=
  IsIsogeny.adjugate (show IsIsogeny A z (moebiusAct A z) from ⟨hA,rfl⟩) |>.2

theorem act_surjective (hA : 0 < A.det) : Function.Surjective (moebiusAct A) :=
  fun z => ⟨moebiusAct A.adjugate z,act_injective (pos_adj hA)
    (adj_act hA (moebiusAct A.adjugate z))⟩

theorem speed_inverse (hA : 0 < A.det) (z : ℍ) :
    speed A.adjugate (moebiusAct A z) * speed A z = 1 := by
  rw [← speed_mul _ hA,adjugate_mul]
  have hn : (A.det:ℂ) ≠ 0 := Int.cast_ne_zero.mpr hA.ne'
  unfold speed
  rw [Matrix.det_smul]
  simp [div_eq_iff (pow_ne_zero 2 hn),rowValue]

theorem rigid_action (hA : 0 < A.det) (hB : 0 < B.det)
    (he : moebiusAct A z = moebiusAct B z) (hv : speed A z = speed B z) :
    moebiusAct A = moebiusAct B := by
  have hi : IsIsogeny (B.adjugate * A) z z :=
    (show IsIsogeny B z (moebiusAct B z) from ⟨hB,rfl⟩).adjugate.mul ⟨hA,he⟩
  have hs : speed (B.adjugate * A) z = 1 := by
    rw [speed_mul _ hA,he,hv,speed_inverse hB]
  have eq := fixed_scalar hi hs
  let k := (B.adjugate * A) 1 1
  have hn : k ≠ 0 := by
    intro h
    have hh := hi.1
    rw [show B.adjugate * A = k • 1 from eq,h,zero_smul,det_zero] at hh
    exact lt_irrefl _ hh
  funext x
  have hf : IsIsogeny (B.adjugate * A) x x := by
    rw [show B.adjugate * A = k • 1 from eq]
    exact (isIsogeny_smul_iff hn).mpr (IsIsogeny.refl x)
  apply act_injective (pos_adj hB)
  rw [← moebiusAct_mul _ hA,adj_act hB]
  exact hf.2

theorem j_speed_eq (hA : 0 < A.det) (hB : 0 < B.det)
    (hj : jInvariant ∘ moebiusAct A = jInvariant ∘ moebiusAct B)
    (he : moebiusAct A z = moebiusAct B z)
    (hz : delta jInvariant (moebiusAct B z) ≠ 0) :
    speed A z = speed B z := by
  have h : normalizedDerivOfComplex jInvariant (moebiusAct B z) ≠ 0 :=
    right_ne_zero_of_mul (show multiplier _ * _ ≠ 0 from hz)
  apply mul_right_cancel₀ h
  rw [← normalized_chain mdifferentiable_jInvariant hB,← hj,
      normalized_chain mdifferentiable_jInvariant hA,he]

theorem scalar_sl (he : γ • z = z) (hz : delta jInvariant z ≠ 0) :
    γ = 1 ∨ γ = -1 := by
  have hf : jInvariant ∘ moebiusAct γ.val = jInvariant := by
    funext x
    rw [Function.comp_apply,moebiusAct_coe,jInvariant_smul]
  have ht := normalized_chain mdifferentiable_jInvariant (pos_sl γ) z
  rw [hf,moebiusAct_coe,he] at ht
  have hn : normalizedDerivOfComplex jInvariant z ≠ 0 :=
    right_ne_zero_of_mul (show multiplier _ * _ ≠ 0 from hz)
  have hv : speed γ.val z = 1 := mul_right_cancel₀ hn (ht.symm.trans (one_mul _).symm)
  have hm := fixed_scalar (isIsogeny_coe_iff.mpr he) hv
  let k := γ.val 1 1
  have heq : γ.val = k • (1:MatInt) := hm
  have hk : k ^ 2 = 1 := by
    have hh := γ.det_coe
    rw [heq,det_smul] at hh
    simpa using hh
  rcases sq_eq_one_iff.mp hk with e|e
  · exact Or.inl (Subtype.ext (heq.trans (by rw [e,one_smul];rfl)))
  exact Or.inr (Subtype.ext (heq.trans (by rw [e,neg_one_smul];rfl)))

theorem j_lifts (hA : 0 < A.det) (hB : 0 < B.det)
    (hj : jInvariant ∘ moebiusAct A = jInvariant ∘ moebiusAct B) :
    ∃ γ : SL(2,ℤ), ∀ z, γ • moebiusAct A z = moebiusAct B z := by
  obtain ⟨z,hz⟩ := typical_exists
    (typical_preimage typical_dj (act_md hB).continuous (act_injective hB))
  obtain ⟨γ,hγ⟩ := jInvariant_eq_iff.mp (congrFun hj z)
  have hv : jInvariant ∘ moebiusAct (γ.val*A) = jInvariant ∘ moebiusAct B := by
    rw [← hj]
    funext x
    simp only [Function.comp_apply,moebiusAct_coe_mul _ hA,jInvariant_smul]
  have he : moebiusAct (γ.val*A) z = moebiusAct B z := by rwa [moebiusAct_coe_mul _ hA]
  have hd := j_speed_eq (pos_left γ hA) hB hv he hz
  refine ⟨γ,fun x => ?_⟩
  rw [← moebiusAct_coe_mul _ hA,rigid_action (pos_left γ hA) hB he hd]

theorem action_speeds (hA : 0 < A.det) (hB : 0 < B.det)
    (he : ∀ z, moebiusAct A z = moebiusAct B z) (z : ℍ) : speed A z = speed B z := by
  have ha := has_speed hA z
  simp_rw [he] at ha
  exact ha.unique (has_speed hB z)

end
end HqqPT.Pic

end

-- Twists.Pic.Projective
section

/-! The finite set of sheets of a principal congruence cover,
with the central signs identified. -/

namespace HqqPT.Pic
open UpperHalfPlane Modular Modular.HqqCM Curve Orbit Filter Topology
open scoped MatrixGroups Manifold Classical

noncomputable section
variable {N : ℕ} {γ δ : SL(2,ℤ)} {z : ℍ}

def signPair (N : ℕ) (γ : SL(2,ℤ)) : Set (Sheets N) :=
  {(γ : Sheets N),((-γ : SL(2,ℤ)) : Sheets N)}

abbrev Projective (N : ℕ) := Set.range (signPair N)

def project (N : ℕ) (γ : SL(2,ℤ)) : Projective N := ⟨_,γ,rfl⟩

def rep (b : Projective N) : SL(2,ℤ) := b.property.choose

theorem rep_spec (b : Projective N) : project N (rep b) = b :=
  Subtype.ext b.property.choose_spec

theorem red_neg_sl (N : ℕ) (γ : SL(2,ℤ)) :
    ((-γ : SL(2,ℤ)) : Sheets N) = -(γ : Sheets N) :=
  Subtype.ext (map_neg (reduce N) γ.val)

theorem project_eq : project N γ = project N δ ↔
    (γ : Sheets N) = (δ : Sheets N) ∨ (γ : Sheets N) = ((-δ : SL(2,ℤ)) : Sheets N) := by
  constructor
  · intro h
    have hγ : (γ : Sheets N) ∈ (project N γ).val := Set.mem_insert _ _
    rw [h] at hγ
    exact hγ
  rintro (e|e)
  · apply Subtype.ext
    change signPair N γ = signPair N δ
    rw [signPair,signPair,red_neg_sl,red_neg_sl,e]
  apply Subtype.ext
  change signPair N γ = signPair N δ
  rw [red_neg_sl] at e
  rw [signPair,signPair,red_neg_sl,red_neg_sl]
  rw [e,neg_neg,Set.pair_comm]

theorem project_mul_right (h : project N γ = project N δ) (u : SL(2,ℤ)) :
    project N (γ*u) = project N (δ*u) := by
  rw [project_eq,sl_mul_mod,sl_mul_mod,← neg_mul,sl_mul_mod]
  rcases project_eq.mp h with e|e
  · exact Or.inl (congrArg (· * (u : Sheets N)) e)
  exact Or.inr (congrArg (· * (u : Sheets N)) e)

def shift (N : ℕ) (u : SL(2,ℤ)) : Equiv.Perm (Projective N) where
  toFun b := project N (rep b * u)
  invFun b := project N (rep b * u⁻¹)
  left_inv b := by
    change project N (rep (project N (rep b * u)) * u⁻¹) = b
    rw [project_mul_right (rep_spec (project N (rep b * u))),mul_inv_cancel_right,rep_spec]
  right_inv b := by
    change project N (rep (project N (rep b * u⁻¹)) * u) = b
    rw [project_mul_right (rep_spec (project N (rep b * u⁻¹))),inv_mul_cancel_right,rep_spec]

theorem same_of_project (h : project N γ = project N δ) (z : ℍ) :
    SameLevel N (γ • z) (δ • z) := by
  rcases project_eq.mp h with he|he
  · exact same_of_mod he _
  rw [← ModularGroup.SL_neg_smul δ z]
  exact same_of_mod he _

theorem project_of_same (hz : delta jInvariant z ≠ 0)
    (h : SameLevel N (γ • z) (δ • z)) : project N γ = project N δ := by
  obtain ⟨η,hη,he⟩ := h
  have e : (δ⁻¹ * (η * γ)) • z = z := by rw [mul_smul,mul_smul,he,inv_smul_smul]
  rw [project_eq]
  rcases scalar_sl e hz with hs|hs
  · have he' : η * γ = δ := (inv_mul_eq_one.mp hs).symm
    have h' := congrArg (fun g : SL(2,ℤ) => (g : Sheets N)) he'
    rw [sl_mul_mod,(red_eq _).mp hη,one_mul] at h'
    exact Or.inl h'
  have he' : η * γ = -δ := by
    rw [inv_mul_eq_iff_eq_mul] at hs
    rwa [mul_neg_one] at hs
  have h' := congrArg (fun g : SL(2,ℤ) => (g : Sheets N)) he'
  rw [sl_mul_mod,(red_eq _).mp hη,one_mul] at h'
  exact Or.inr h'

end
end HqqPT.Pic

end

-- Twists.Pic.Complete
section

/-! A complete fibre has zero pullback against every holomorphic
differential. We take the trace over one representative of each sign
pair, which is a level-one holomorphic form of weight two. -/

namespace HqqPT.Pic
open UpperHalfPlane Modular Modular.HqqCM Curve Orbit Theta Finset LaurentSeries
open scoped MatrixGroups Manifold Classical LaurentSeries

noncomputable section
variable {N : ℕ} [NeZero N] {γ δ : SL(2,ℤ)} {z : ℍ} {A : MatInt}

def slValue (g : positive N) (γ : SL(2,ℤ)) : QSeriesFunction N :=
  g.val ((γ : Sheets N)⁻¹).val

theorem slValue_apply (g : positive N) (γ : SL(2,ℤ)) (z : ℍ) :
    slValue g γ z = speed γ.val z * g.val 1 (γ • z) := by
  have e := g.prop.1 γ ((γ : Sheets N)⁻¹).val z
  change g.val ((γ : Sheets N) * (γ : Sheets N)⁻¹).val (γ • z) =
    denom γ z ^ (2:ℤ) * slValue g γ z at e
  rw [mul_inv_cancel] at e
  change g.val 1 (γ • z) = _ at e
  rw [e,speed_sl,inv_mul_cancel_left₀ (zpow_ne_zero _ (denom_ne_zero γ z))]

theorem slValue_mod (g : positive N) (h : (γ : Sheets N) = (δ : Sheets N)) :
    slValue g γ = slValue g δ := by rw [slValue,slValue,h]

theorem slValue_class (g : positive N) (h : project N γ = project N δ) :
    slValue g γ = slValue g δ := by
  rcases project_eq.mp h with he|he
  · exact slValue_mod g he
  rw [slValue_mod g he]
  have eq := action_speeds (pos_sl (-δ)) (pos_sl δ)
    (fun x => by rw [moebiusAct_coe,moebiusAct_coe,ModularGroup.SL_neg_smul])
  exact QSeriesFunction.ext fun z => by
    rw [slValue_apply,slValue_apply,eq,ModularGroup.SL_neg_smul]

theorem slValue_rule (g : positive N) (γ δ : SL(2,ℤ)) (z : ℍ) :
    slValue g γ (δ • z) = denom δ z ^ (2:ℤ) * slValue g (γ*δ) z := by
  rw [slValue_apply,slValue_apply,mul_smul]
  change _ = _ * (speed (γ.val*δ.val) z * _)
  rw [speed_mul _ (pos_sl δ),moebiusAct_coe,speed_sl δ,
    ← mul_assoc,mul_left_comm,mul_inv_cancel₀ (zpow_ne_zero _ (denom_ne_zero δ z)),mul_one]

def completeTrace (g : positive N) : QSeriesFunction N :=
  ∑ b : Projective N, slValue g (rep b)

theorem trace_rule (g : positive N) : ScalarMod 2 (completeTrace g) := by
  intro γ z
  simp only [completeTrace,map_sum,Finset.sum_apply,mul_sum]
  refine Fintype.sum_equiv (shift N γ) _ _ fun b => ?_
  have e : project N (rep b * γ) = project N (rep (shift N γ b)) := (rep_spec _).symm
  rw [slValue_rule,slValue_class g e]

theorem trace_zero (g : positive N) : completeTrace g = 0 := by
  apply weight_two_zero (trace_rule g)
  apply le_orderTop_iff.mpr
  intro j hj
  simp only [completeTrace,slValue,map_sum,HahnSeries.coeff_sum]
  apply sum_eq_zero
  intro b _
  exact le_orderTop_iff.mp (g.prop.2 _) j (lt_trans hj (by decide))

def elementary (g : positive N) (A : MatInt) (z : ℍ) : ℂ :=
  speed A z * g.val 1 (moebiusAct A z)

theorem elementary_left (hA : 0 < A.det) (g : positive N) (γ : SL(2,ℤ)) (z : ℍ) :
    elementary g (γ.val*A) z = speed A z * slValue g γ (moebiusAct A z) := by
  rw [elementary,moebiusAct_coe_mul γ hA,speed_mul _ hA,slValue_apply]
  ring

theorem elementary_zero (hA : 0 < A.det) (g : positive N) (z : ℍ) :
    (∑ b : Projective N, elementary g ((rep b).val * A) z) = 0 := by
  simp_rw [elementary_left hA]
  rw [← mul_sum]
  have e : (∑ b : Projective N, slValue g (rep b) (moebiusAct A z)) = 0 := by
    simpa only [completeTrace,map_sum,Finset.sum_apply,map_zero,Pi.zero_apply] using
      congrFun (congrArg QSeriesFunction.toFun (trace_zero g)) (moebiusAct A z)
  rw [e,mul_zero]

theorem elementary_congr (hA : 0 < A.det) (g : positive N)
    (he : project N γ = project N δ) (z : ℍ) :
    elementary g (γ.val*A) z = elementary g (δ.val*A) z := by
  rw [elementary_left hA,elementary_left hA,slValue_class g he]

end
end HqqPT.Pic

end

-- Twists.Pic.Atlas
section

/-! Complete each distinct moving j-value to all the sheets over it.
Their union defines a motion over any sufficiently deep source level. -/

namespace HqqPT.Pic
open UpperHalfPlane Modular Modular.HqqCM Curve Orbit Theta Filter Topology Finset
open ModularForm Derivative
open scoped MatrixGroups Manifold Classical

noncomputable section
variable {N L : ℕ} {ι : Type}

structure Atlas (N L : ℕ) (ι : Type) where
  A : ι → MatInt
  pos : ∀ i, 0 < (A i).det
  deep : ∀ i, N * (A i).det.natAbs ∣ L
  distinct : Function.Injective (fun i => jInvariant ∘ moebiusAct (A i))

namespace Atlas
variable (B : Atlas N L ι)

def matrix (r : ι × Projective N) : MatInt := (rep r.2).val * B.A r.1

def value (z : ℍ) (i : ι) := jInvariant (moebiusAct (B.A i) z)

def point (z : ℍ) (r : ι × Projective N) := moebiusAct (B.matrix r) z

theorem positive_det (r : ι × Projective N) : 0 < (B.matrix r).det :=
  pos_left (rep r.2) (B.pos _)

theorem level (r : ι × Projective N) : N * (B.matrix r).det.natAbs ∣ L := by
  rw [matrix,Matrix.det_mul,Matrix.SpecialLinearGroup.det_coe,one_mul]
  exact B.deep _

theorem point_eq (z : ℍ) (r : ι × Projective N) :
    B.point z r = rep r.2 • moebiusAct (B.A r.1) z :=
  moebiusAct_coe_mul (rep r.2) (B.pos _) z

theorem base (z : ℍ) (r : ι × Projective N) : jInvariant (B.point z r) = B.value z r.1 := by
  rw [B.point_eq,jInvariant_smul]
  rfl

theorem moving (i : ι) (c : ℂ) : (fun z => B.value z i) ≠ fun _ => c := by
  intro e
  have h : jInvariant = (fun _ => c) := by
    funext w
    obtain ⟨z,rfl⟩ := act_surjective (B.pos i) w
    exact congrFun e z
  exact dj_nonzero (by rw [h,delta_const])

variable [Fintype ι] [NeZero N] [NeZero L]

theorem typical_distinct : ∀ᶠ z in codiscrete ℍ, Function.Injective (B.value z) := by
  have ht : ∀ᶠ z in codiscrete ℍ, ∀ i j, i ≠ j → B.value z i ≠ B.value z j := by
    simp only [Filter.eventually_all]
    intro i j he
    exact typical_separate (mdifferentiable_jInvariant.comp (act_md (B.pos i)))
      (mdifferentiable_jInvariant.comp (act_md (B.pos j))) (B.distinct.ne he)
  exact ht.mono fun _ hz i j h => Classical.byContradiction fun he => hz i j he h

theorem regular : ∀ᶠ z in codiscrete ℍ, Chart N (B.point z) (B.value z) := by
  have hv : ∀ᶠ z in codiscrete ℍ, ∀ r, delta jInvariant (B.point z r) ≠ 0 := by
    rw [eventually_all]
    exact fun r => typical_preimage typical_dj (act_md (B.positive_det r)).continuous
      (act_injective (B.positive_det r))
  have hu : ∀ᶠ z in codiscrete ℍ, ∀ i, delta jInvariant (moebiusAct (B.A i) z) ≠ 0 := by
    rw [eventually_all]
    exact fun i => typical_preimage typical_dj (act_md (B.pos i)).continuous
      (act_injective (B.pos i))
  filter_upwards [B.typical_distinct,hv,hu] with z hz hv hu
  refine ⟨B.base z,hz,hv,?_,?_⟩
  · rintro ⟨i,b⟩ ⟨j,c⟩ h
    have e := value_invariant (functions_j N) h
    rw [B.base,B.base] at e
    have he : j = i := hz e
    subst j
    rw [B.point_eq,B.point_eq] at h
    have he := project_of_same (hu i) h
    change project N (rep b) = project N (rep c) at he
    rw [rep_spec,rep_spec] at he
    rw [he]
  rintro y ⟨i,hi⟩
  obtain ⟨γ,hγ⟩ := jInvariant_eq_iff.mp (show jInvariant (moebiusAct (B.A i) z) =
    jInvariant y from hi.symm)
  refine ⟨(i,project N γ),?_⟩
  rw [B.point_eq,← hγ]
  exact same_of_project (rep_spec _) _

def motion : Motion N L ι (Projective N) where
  p := B.point
  v := B.value
  md r := act_md (B.positive_det r)
  level r f hf := pull_mem hf (B.positive_det r) (B.level r)
  regular := B.regular
  all_v i := pull_mem (functions_j N) (B.pos i) (B.deep i)
  moving := B.moving

theorem total_zero (g : positive N) (z : ℍ) :
    (∑ r, elementary g (B.matrix r) z) = 0 := by
  rw [Fintype.sum_prod_type]
  exact sum_eq_zero fun i _ => elementary_zero (B.pos i) g z

theorem chain (r : ι × Projective N) (x : ℍ) :
    B.motion.speed x r.1 = multiplier x * speed (B.matrix r) x *
        differential (jFunction N) (B.point x r) := by
  have eq : (fun z => B.motion.v z r.1) = jInvariant ∘ moebiusAct (B.matrix r) :=
    funext fun z => (B.base z r).symm
  rw [Motion.speed,eq,delta,Pi.mul_apply,normalized_chain mdifferentiable_jInvariant
    (B.positive_det r),differential_eq,coe_jFunction,mul_assoc]
  rfl

theorem obstruction {m : ι × Projective N → ℕ}
    (h : ∀ (g : positive N) x, (∑ r, (m r:ℂ) * elementary g (B.matrix r) x) = 0) :
    B.motion.ObstructionFree m := by
  intro x
  refine ⟨fun r => multiplier x * ((m r:ℂ) * speed (B.matrix r) x),fun g => ?_,fun r => ?_⟩
  · rw [← mul_zero (multiplier x),← h g x,mul_sum]
    refine sum_congr rfl fun r _ => ?_
    unfold elementary
    simp only [mul_assoc]
    rfl
  rw [B.chain]
  change (_:ℂ) * differential (jFunction N) (B.point x r) = _
  ring

end Atlas
end
end HqqPT.Pic

end

-- Twists.Pic.Weights
section

/-! Collecting multiplicities of coincident graphs and making both
sets of multiplicities effective by a uniform shift. -/
namespace HqqPT.Pic
open Finset
open scoped Classical

noncomputable section
variable {κ ρ : Type} [Fintype κ] [Fintype ρ]

def collect (a : κ → ρ) (c : κ → ℤ) (r : ρ) : ℤ :=
  ∑ i, if a i = r then c i else 0

theorem collect_eq_zero (a : κ → ρ) (c : κ → ℤ) (r : ρ)
    (h : ∀ i, a i ≠ r) : collect a c r = 0 := by
  simp [collect,h]

theorem collect_sum (a : κ → ρ) (c : κ → ℤ) (f : ρ → ℤ) :
    (∑ r, collect a c r * f r) = ∑ i, c i * f (a i) := by
  simp only [collect,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem collect_eval (a : κ → ρ) (c : κ → ℤ) (f : ρ → ℂ) :
    (∑ r, (collect a c r:ℂ) * f r) = ∑ i, (c i:ℂ) * f (a i) := by
  simp only [collect,Int.cast_sum,Int.cast_ite,Int.cast_zero,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

def padding (k : ρ → ℤ) : ℕ := ∑ r, (k r).natAbs

theorem padding_neg (k : ρ → ℤ) : padding (-k) = padding k := by
  simp [padding]

theorem abs_le_padding (k : ρ → ℤ) (r : ρ) : (k r).natAbs ≤ padding k :=
  single_le_sum (f := fun r => (k r).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ r)

def effective (k : ρ → ℤ) (r : ρ) : ℕ := ((padding k:ℤ) + k r).toNat

theorem effective_cast (k : ρ → ℤ) (r : ρ) : (effective k r : ℤ) = padding k + k r := by
  apply Int.toNat_of_nonneg
  have h := abs_le_padding k r
  omega

theorem effective_complex (k : ρ → ℤ) (r : ρ) : (effective k r : ℂ) = (padding k:ℂ) + k r :=
  by exact_mod_cast effective_cast k r

theorem effective_balanced (k : ρ → ℤ) (r : ρ) :
    effective k r + effective (-k) r = 2 * padding k := by
  have h := effective_cast (-k) r
  rw [padding_neg,Pi.neg_apply] at h
  have h' := effective_cast k r
  omega

theorem effective_difference (k : ρ → ℤ) (r : ρ) :
    (effective k r:ℤ) - effective (-k) r = 2 * k r := by
  rw [effective_cast,effective_cast,padding_neg,Pi.neg_apply]
  ring

theorem effective_sum (k : ρ → ℤ) (f : ρ → ℂ) (hf : (∑ r, f r) = 0)
    (hk : (∑ r, (k r:ℂ) * f r) = 0) : (∑ r, (effective k r:ℂ) * f r) = 0 := by
  simp only [effective_complex,add_mul,sum_add_distrib,← mul_sum,hk,hf,mul_zero,add_zero]

theorem effective_sum_neg (k : ρ → ℤ) (f : ρ → ℂ) (hf : (∑ r, f r) = 0)
    (hk : (∑ r, (k r:ℂ) * f r) = 0) : (∑ r, (effective (-k) r:ℂ) * f r) = 0 := by
  apply effective_sum _ _ hf
  simp only [Pi.neg_apply,Int.cast_neg,neg_mul,sum_neg_distrib,hk,neg_zero]

end
end HqqPT.Pic

end

-- Twists.Pic.Assignment
section

/-! Assign each input matrix to a distinct j-branch and a projective
sheet. Equal assignments are collected with their signed multiplicity. -/
namespace HqqPT.Pic
open UpperHalfPlane Modular Modular.HqqCM Curve Orbit Theta Filter Topology Finset
open scoped MatrixGroups Manifold Classical

noncomputable section
variable {N L n : ℕ} {ι : Type} {A B : MatInt}

def Equivalent (N : ℕ) (p q : ℍ → ℍ) : Prop :=
  ∃ γ : SL(2,ℤ), HqqTwin.CM.red N γ = 1 ∧ ∀ z, γ • p z = q z

theorem Equivalent.at_point {p q : ℍ → ℍ} (h : Equivalent N p q) (x : ℍ) :
    SameLevel N (p x) (q x) := by
  obtain ⟨γ,hγ,e⟩ := h
  exact ⟨γ,hγ,e x⟩

theorem Equivalent.simple {p q : ℍ → ℍ} (h : Equivalent N p q) (hs : SimpleGraph N p) :
    SimpleGraph N q := by
  obtain ⟨γ,hγ,e⟩ := h
  intro z δ hδ he
  have hv : HqqTwin.CM.red N (δ*γ : SL(2,ℤ)) = 1 :=
    (red_eq _).mpr (by rw [sl_mul_mod,(red_eq _).mp hδ,(red_eq _).mp hγ,one_mul])
  simp_rw [← e,← mul_smul] at he ⊢
  exact hs z _ hv he

theorem equivalent_of_project {γ δ : SL(2,ℤ)} (h : project N γ = project N δ)
    (p : ℍ → ℍ) : Equivalent N (fun z => γ • p z) (fun z => δ • p z) := by
  have aux (η : SL(2,ℤ)) (he : (γ : Sheets N) = (η : Sheets N)) :
      Equivalent N (fun z => γ • p z) (fun z => η • p z) := by
    exact ⟨η*γ⁻¹,(red_eq _).mpr (by rw [sl_mul_mod,sl_inv_mod,he,mul_inv_cancel]),
      fun z => by rw [mul_smul,inv_smul_smul]⟩
  rcases project_eq.mp h with e|e
  · exact aux _ e
  simpa only [ModularGroup.SL_neg_smul] using aux _ e

variable [NeZero N] [NeZero L]

theorem elementary_eq (hA : 0 < A.det) (hB : 0 < B.det)
    (h : Equivalent N (moebiusAct A) (moebiusAct B)) (g : positive N) (z : ℍ) :
    elementary g A z = elementary g B z := by
  obtain ⟨γ,hγ,he⟩ := h
  have he' (x : ℍ) : moebiusAct (γ.val*A) x = moebiusAct B x :=
    (moebiusAct_coe_mul γ hA x).trans (he _)
  have e : elementary g (γ.val*A) z = elementary g B z := by
    rw [elementary,elementary,he',action_speeds (pos_left γ hA) hB he']
  rw [← e,elementary_left hA,slValue,(red_eq _).mp hγ,inv_one]
  rfl

variable {X : Fin n → MatInt} {C : Atlas N L ι}
variable {a : Fin n → ι × Projective N} {c : Fin n → ℤ}

def Assigned (C : Atlas N L ι) (X : Fin n → MatInt) (a : Fin n → ι × Projective N) : Prop :=
  ∀ i, Equivalent N (moebiusAct (X i)) (moebiusAct (C.matrix (a i)))

theorem assign (hX : ∀ i, 0 < (X i).det)
    (hL : ∀ i, N * (X i).det.natAbs ∣ L) :
    ∃ (ι : Type) (_ : Fintype ι) (C : Atlas N L ι) (a : Fin n → ι × Projective N),
      Assigned C X a := by
  let f := fun i => jInvariant ∘ moebiusAct (X i)
  let ι := Set.range f
  let b := fun r : ι => r.property.choose
  have hb (r : ι) : f (b r) = r.val := r.property.choose_spec
  let C : Atlas N L ι := {
    A := fun r => X (b r)
    pos := fun r => hX (b r)
    deep := fun r => hL (b r)
    distinct := by
      intro r s he
      exact Subtype.ext ((hb r).symm.trans (he.trans (hb s))) }
  let tag := fun i => (⟨f i,i,rfl⟩ : ι)
  have e (i : Fin n) : jInvariant ∘ moebiusAct (C.A (tag i)) = jInvariant ∘ moebiusAct (X i) :=
    hb (tag i)
  choose γ hγ using fun i => j_lifts (C.pos (tag i)) (hX i) (e i)
  refine ⟨ι,Fintype.ofFinite ι,C,fun i => (tag i,project N (γ i)),fun i => ?_⟩
  have he := equivalent_of_project (rep_spec (project N (γ i))).symm
    (moebiusAct (C.A (tag i)))
  simp_rw [hγ] at he
  change Equivalent N _ (moebiusAct ((rep (project N (γ i))).val * C.A (tag i)))
  simpa only [show moebiusAct ((rep (project N (γ i))).val * C.A (tag i)) =
    (fun x => rep (project N (γ i)) • moebiusAct (C.A (tag i)) x) from
      funext (moebiusAct_coe_mul _ (C.pos _))] using he

variable [Fintype ι]

theorem Assigned.test (h : Assigned C X a) (hX : ∀ i, 0 < (X i).det)
    (hv : VanishingPullback N X c) (g : positive N) (z : ℍ) :
    (∑ r, (collect a c r:ℂ) * elementary g (C.matrix r) z) = 0 := by
  rw [collect_eval]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (hv g z)
  rw [← elementary_eq (hX i) (C.positive_det _) (h i)]
  exact (mul_assoc _ _ _).symm

theorem Assigned.obstructions (h : Assigned C X a) (hX : ∀ i, 0 < (X i).det)
    (hv : VanishingPullback N X c) :
    C.motion.ObstructionFree (effective (collect a c)) ∧
    C.motion.ObstructionFree (effective (-collect a c)) := by
  constructor
  · exact C.obstruction fun g z => effective_sum _ _ (C.total_zero g z) (h.test hX hv g z)
  exact C.obstruction fun g z => effective_sum_neg _ _ (C.total_zero g z) (h.test hX hv g z)

end
end HqqPT.Pic

end

-- Twists.Pic.Graphs
section

/-! The principal divisor supplied by a vanishing sum of pullbacks.
It gives a relation between the moving fixed points and an initial fibre. -/
namespace HqqPT.Pic
open UpperHalfPlane Modular Modular.HqqCM Curve Orbit Theta Filter Topology Finset
open scoped MatrixGroups Manifold Classical

noncomputable section
variable {N L n : ℕ} {ι ρ : Type} [Fintype ι] [Fintype ρ]

theorem hits_effective (N : ℕ) (a : Fin n → ρ) (c : Fin n → ℤ)
    (p : ρ → ℍ) (y : ℍ) :
    (hits N p (effective (collect a c)) y:ℤ) - hits N p (effective (-collect a c)) y =
      2 * ∑ i, c i * pointMass N (p (a i)) y := by
  rw [← collect_sum a c (fun r => pointMass N (p r) y),hits,hits,
    Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  by_cases h : SameLevel N (p r) y
  · rw [if_pos h,if_pos h,pointMass,if_pos h,mul_one,effective_difference]
  simp [h,pointMass]

def intersection (N : ℕ) (X : Fin n → MatInt) (c : Fin n → ℤ) (x y : ℍ) : ℤ :=
  ∑ i, c i * pointMass N (moebiusAct (X i) x) y

def divisor (N : ℕ) (X : Fin n → MatInt) (c : Fin n → ℤ) (w z : ℍ) : ℤ :=
  2 * (intersection N X c z z - intersection N X c w z)

variable [NeZero N] [NeZero L]
variable {X : Fin n → MatInt} {C : Atlas N L ι}
variable {a : Fin n → ι × Projective N} {c : Fin n → ℤ}

set_option maxHeartbeats 800000 in
theorem Assigned.diff (h : Assigned C X a) (c : Fin n → ℤ) (x y : ℍ) :
    (hits N (C.motion.p x) (effective (collect a c)) y:ℤ) -
      hits N (C.motion.p x) (effective (-collect a c)) y = 2 * intersection N X c x y := by
  rw [hits_effective,intersection]
  refine congrArg (fun b : ℤ => 2*b) (sum_congr rfl fun i _ => ?_)
  exact congrArg (fun t => c i * t) (mass_same ((h i).at_point x) y).symm

theorem Assigned.divisor_eq (h : Assigned C X a) (c : Fin n → ℤ) (w : ℍ) :
    (fun z => (effect C.motion (effective (collect a c)) (effective (-collect a c)) w z z:ℤ)
      - effect C.motion (effective (-collect a c)) (effective (collect a c)) w z z) =
      divisor N X c w := by
  funext z
  rw [divisor,mul_sub,← h.diff c z z,← h.diff c w z]
  simp only [effect,Nat.cast_add]
  ring

theorem Assigned.transverse (h : Assigned C X a) (hX : ∀ i, 0 < (X i).det)
    (hn : ∀ i, OffScalar (reduce N (X i))) (c : Fin n → ℤ) :
    Transverse C.motion (effective (collect a c)) (effective (-collect a c)) := by
  intro r hr
  by_cases he : ∃ i, a i = r
  · obtain ⟨i,rfl⟩ := he
    exact (h i).simple (simple_action (hX i) (hn i))
  exact False.elim (hr (by
    have hz := collect_eq_zero a c r (not_exists.mp he)
    rw [effective,effective,padding_neg,Pi.neg_apply,hz,neg_zero]))

set_option maxHeartbeats 1200000 in
theorem graph_divisor (hN : Free N) (hd : N ∣ L)
    (hX : ∀ i, 0 < (X i).det) (hL : ∀ i, N * (X i).det.natAbs ∣ L)
    (hn : ∀ i, OffScalar (reduce N (X i))) (hv : VanishingPullback N X c) :
    ∀ᶠ w in codiscrete ℍ, Represents L (divisor N X c w) := by
  obtain ⟨ι,ht,C,a,ha⟩ := assign hX hL
  letI : Fintype ι := ht
  obtain ⟨h,h'⟩ := ha.obstructions hX hv
  filter_upwards [specialization hd hN (ha.transverse hX hn c)
    (effective_balanced (collect a c)) h h'] with w hw
  rw [← ha.divisor_eq c w]
  exact hw

end
end HqqPT.Pic

end

-- Twists.Pic.Fibres
section

/-! The pullback of a point to a deeper principal level, and an
elementary transitivity lemma used for summation over moving points. -/
namespace HqqPT.Pic
open UpperHalfPlane Modular Modular.HqqCM Curve HqqTwin Finset
open scoped MatrixGroups Classical

noncomputable section
variable {N L : ℕ} [NeZero L] {x y : ℍ} {Z : Finset ℍ}

theorem lift_eq (hd : N ∣ L) (h : Free N)
    {a b : Sheets L} (ha : a ∈ subgroup N L) (hb : b ∈ subgroup N L)
    (he : SameLevel L (lift a • x) (lift b • x)) : a = b := by
  have ha' : CM.red N (lift a) = 1 := (mem_filter.mp ha).2
  have hb' : CM.red N (lift b) = 1 := (mem_filter.mp hb).2
  obtain ⟨δ,hδ,eq⟩ := he
  have hδ' := Orbits.principal_mono hd hδ
  have he' : CM.red N (δ * lift a : SL(2,ℤ)) = 1 :=
    (red_eq _).mpr (by
      rw [sl_mul_mod,(red_eq _).mp hδ',(red_eq _).mp ha',one_mul])
  have e := same_unique h he' hb' (by rw [mul_smul,eq])
  have hh := congrArg (fun g : SL(2,ℤ) => (g : Sheets L)) e
  rwa [sl_mul_mod,(red_eq _).mp hδ,red_lift,red_lift,one_mul] at hh

theorem lifts_reps (hd : N ∣ L) (h : Free N) (x : ℍ) :
    Reps L (pointMass N x) (lifts N L x) := by
  intro y hy
  obtain ⟨t,ht,he⟩ := lifts_cover hd x y hy
  refine ⟨t,⟨ht,he⟩,?_⟩
  intro u hu
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu.1
  have e := lift_eq hd h ha hb (same_trans (same_symm hu.2) he)
  rw [e]

theorem point_periodic (hd : N ∣ L) (x y z : ℍ) (h : SameLevel L y z) :
    pointMass N x y = pointMass N x z := by
  have he : SameLevel N x y ↔ SameLevel N x z :=
    ⟨fun e => same_trans e (lower_level hd h),fun e => same_trans e (same_symm (lower_level hd h))⟩
  rw [pointMass,pointMass,he]

theorem point_sum (hd : N ∣ L) (h : Free N) (hN : 32 ∣ N)
    (hZ : Reps L (pointMass N x) Z) (l : APt →+ ℂ) :
    (∑ z ∈ Z, (pointMass N x z:ℂ) * l (mapPt z)) =
      ((subgroup N L).card:ℂ) * l (mapPt x) := by
  rw [same_sum (dvd_trans hN hd) (point_periodic hd x) hZ (lifts_reps hd h x) l,lifts]
  have hi : Set.InjOn (fun b : Sheets L => lift b • x) (↑(subgroup N L)) :=
    fun a ha b hb e => lift_eq hd h ha hb (x := x)
      (by change lift a • x = lift b • x at e;rw [e];exact same_refl _ _)
  rw [sum_image hi]
  have e (b : Sheets L) (hb : b ∈ subgroup N L) :
      (pointMass N x (lift b • x):ℂ) * l (mapPt (lift b • x)) = l (mapPt x) := by
    have he : SameLevel N x (lift b • x) := ⟨lift b,(mem_filter.mp hb).2,rfl⟩
    rw [pointMass,if_pos he,Int.cast_one,one_mul,← pt_same he hN]
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul]

theorem homogeneous_sum {G α : Type} [Group G] [Fintype G]
    (f : G → α) (w : α → ℂ) (h : ∀ a b, f a = f b → ∀ g, f (a*g) = f (b*g))
    (hz : (∑ x ∈ univ.image f, w x) = 0) :
    (∑ a, w (f a)) = 0 := by
  let S := univ.image f
  have hS : S.Nonempty := ⟨_,mem_image_of_mem _ (mem_univ 1)⟩
  let pick := fun x => Classical.epsilon (fun g => f g = x)
  have hp (x) (hx : x ∈ S) : f (pick x) = x := by
    obtain ⟨g,_,hg⟩ := mem_image.mp hx
    exact Classical.epsilon_spec (show ∃ a, f a = x from ⟨g,hg⟩)
  have hr (a : G) : (∑ x ∈ S, w (f (pick x * a))) = 0 := by
    refine Eq.trans (sum_bij (fun x _ => f (pick x * a)) ?_ ?_ ?_ (fun _ _ => rfl)) hz
    · intro x _
      exact mem_image_of_mem _ (mem_univ _)
    · intro x hx y hy he
      have e := h _ _ he a⁻¹
      rwa [mul_inv_cancel_right,mul_inv_cancel_right,hp _ hx,hp _ hy] at e
    intro y hy
    obtain ⟨g,_,rfl⟩ := mem_image.mp hy
    have hv : f (g*a⁻¹) ∈ S := mem_image_of_mem _ (mem_univ _)
    refine ⟨_,hv,?_⟩
    rw [h _ _ (hp _ hv) a,inv_mul_cancel_right]
  have hl (x) : (∑ a : G, w (f (pick x * a))) = ∑ a, w (f a) :=
    Equiv.sum_comp (Equiv.mulLeft (pick x)) (fun g => w (f g))
  have eq : (∑ x ∈ S, ∑ a, w (f (pick x * a))) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun a _ => hr a
  simp_rw [hl] at eq
  rw [sum_const,nsmul_eq_mul] at eq
  exact (mul_eq_zero.mp eq).resolve_left (Nat.cast_ne_zero.mpr (card_pos.mpr hS).ne')

end
end HqqPT.Pic

end

-- Twists.Pic.Image
section

/-! The sum over a complete set of translates of a moving point
vanishes against an additive functional. The zeros are those of
j(adj(A) w) - j(z) on the target curve. -/
namespace HqqPT.Pic
open UpperHalfPlane Modular Modular.HqqCM ModularForm Derivative Curve HqqTwin
open Finset Filter Topology
open scoped MatrixGroups Manifold Classical

noncomputable section
variable {K H : ℕ} [NeZero K] [NeZero H] {A : MatInt} {z w : ℍ}

def LinearPrincipal (L : ℕ) : Prop :=
  ∀ (f g : ℍ → ℂ), f ∈ functions L → g ∈ functions L → f ≠ 0 → g ≠ 0 →
    ∀ Z, Reps L (signedOrder f g) Z → ∀ l : APt →+ ℂ,
      (∑ z ∈ Z, (signedOrder f g z : ℂ) * l (mapPt z)) = 0

def imageFunction (A : MatInt) (z : ℍ) : ℍ → ℂ :=
  jInvariant ∘ moebiusAct A.adjugate - fun _ => jInvariant z

theorem image_mem (hA : 0 < A.det) (hd : A.det.natAbs ∣ K) (z : ℍ) :
    imageFunction A z ∈ functions K := by
  apply (functions K).sub_mem _ ((functions K).algebraMap_mem (jInvariant z))
  apply pull_mem (functions_j 1) (pos_adj hA)
  rwa [one_mul,det_adj]

set_option maxHeartbeats 600000 in
theorem image_ne (hA : 0 < A.det) (z : ℍ) : imageFunction A z ≠ 0 := by
  intro h
  have e : jInvariant = fun _ => jInvariant z := by
    funext w
    obtain ⟨x,rfl⟩ := act_surjective (pos_adj hA) w
    have hx := congrFun h x
    rw [imageFunction,Pi.sub_apply,Function.comp_apply,Pi.zero_apply,sub_eq_zero] at hx
    exact hx
  exact dj_nonzero (by rw [e,delta_const])

theorem image_zero (hA : 0 < A.det) : imageFunction A z w = 0 ↔
    ∃ γ : SL(2,ℤ), moebiusAct A (γ • z) = w := by
  rw [imageFunction,Pi.sub_apply,Function.comp_apply,sub_eq_zero,eq_comm,jInvariant_eq_iff]
  refine exists_congr fun γ => ?_
  constructor
  · intro h
    apply act_injective (pos_adj hA)
    rwa [adj_act hA]
  rintro rfl
  exact (adj_act hA _).symm

theorem image_simple (hA : 0 < A.det) (hz : delta jInvariant z ≠ 0)
    (h : imageFunction A z w = 0) : ord (imageFunction A z) w = 1 := by
  obtain ⟨γ,rfl⟩ := (image_zero hA).mp h
  let y := moebiusAct A (γ • z)
  let f := jInvariant ∘ moebiusAct A.adjugate
  have hj : normalizedDerivOfComplex jInvariant z ≠ 0 :=
    right_ne_zero_of_mul (show multiplier _ * _ ≠ 0 from hz)
  have he : jInvariant ∘ moebiusAct γ.val = jInvariant :=
    funext fun x => by rw [Function.comp_apply,moebiusAct_coe,jInvariant_smul]
  have h' := normalized_chain mdifferentiable_jInvariant (pos_sl γ) z
  rw [he,moebiusAct_coe] at h'
  rw [h'] at hj
  have hg : normalizedDerivOfComplex jInvariant (γ • z) ≠ 0 := right_ne_zero_of_mul hj
  have hf : normalizedDerivOfComplex f y ≠ 0 := by
    unfold f
    rw [normalized_chain mdifferentiable_jInvariant (pos_adj hA)]
    exact mul_ne_zero (speed_ne (pos_adj hA) y) (by unfold y;rw [adj_act hA];exact hg)
  have hn : deriv (f ∘ ofComplex) (y:ℂ) ≠ 0 := right_ne_zero_of_mul hf
  have ha : AnalyticAt ℂ (f ∘ ofComplex) (y:ℂ) :=
    analyticAt_ofComplex (mdifferentiable_jInvariant.comp (act_md (pos_adj hA))) _
  have hv : (f ∘ ofComplex) y = jInvariant z := by
    simp only [Function.comp_apply,ofComplex_apply,f,y,adj_act hA,jInvariant_smul]
  have ho := ha.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hn
  rw [hv] at ho
  exact congrArg ENat.toNat ho

theorem image_same (hA : 0 < A.det) (hd : A.det.natAbs ∣ K)
    (h : imageFunction A z w = 0) (he : SameLevel K w (centre K w)) :
    imageFunction A z (centre K w) = 0 := by
  obtain ⟨γ,hγ,e⟩ := he
  rw [← e,(mem_functions.mp (image_mem hA hd z)).invariant γ hγ,h,mul_zero]

def orbitImage (K H : ℕ) (A : MatInt) (z : ℍ) (b : Sheets H) : ℍ :=
  centre K (moebiusAct A (lift b • z))

theorem orbitImage_reps (hA : 0 < A.det) (hH : K * A.det.natAbs ∣ H) (z : ℍ) :
    Reps K (signedOrder (imageFunction A z) 1) (univ.image (orbitImage K H A z)) := by
  intro w hw
  have hz : imageFunction A z w = 0 := by
    by_contra hn
    exact hw (by rw [signedOrder,ord_of_ne hn,ord_of_ne (by simp),sub_self])
  obtain ⟨γ,rfl⟩ := (image_zero hA).mp hz
  have he := same_of_mod (red_lift (γ : Sheets H)) z
  obtain ⟨δ,hδ,e⟩ := he
  have h := level_action hA hH δ hδ (lift (γ : Sheets H) • z)
  rw [e] at h
  have hh := centre_eq h
  refine ⟨centre K (moebiusAct A (γ • z)),⟨?_,centre_same ..⟩,?_⟩
  · exact mem_image.mpr ⟨(γ : Sheets H),mem_univ _,hh⟩
  intro y hy
  obtain ⟨b,_,hb⟩ := mem_image.mp hy.1
  have hc : centre K y = y := by
    rw [← hb,orbitImage]
    exact (centre_eq (centre_same ..)).symm
  exact hc.symm.trans (centre_eq hy.2).symm

theorem orbitImage_vanish (hA : 0 < A.det) (hd : A.det.natAbs ∣ K)
    (hH : K * A.det.natAbs ∣ H) (hz : delta jInvariant z ≠ 0)
    (h : LinearPrincipal K) (l : APt →+ ℂ) :
    (∑ y ∈ univ.image (orbitImage K H A z), l (mapPt y)) = 0 := by
  have hv := h _ 1 (image_mem hA hd z) (one_mem _) (image_ne hA z) one_ne_zero _
    (orbitImage_reps hA hH z) l
  refine Eq.trans (sum_congr rfl ?_) hv
  intro y hy
  obtain ⟨b,_,rfl⟩ := mem_image.mp hy
  have he : imageFunction A z (orbitImage K H A z b) = 0 :=
    image_same hA hd ((image_zero hA).mpr ⟨lift b,rfl⟩) (centre_same ..)
  rw [signedOrder,image_simple hA hz he,ord_of_ne (show (1:ℍ → ℂ) _ ≠ 0 from one_ne_zero)]
  simp

end
end HqqPT.Pic

end

-- Twists.Pic.DiagonalSum
section

/-! Summation of the specialized divisor. The initial fibre contributes
one copy of the starting point for each sheet of the level change. -/
namespace HqqPT.Pic
open UpperHalfPlane Modular Modular.HqqCM Curve Orbit HqqTwin Finset Filter Topology
open scoped MatrixGroups Manifold Classical

noncomputable section
variable {N L n : ℕ} [NeZero N] [NeZero L] {A : MatInt}
variable {X : Fin n → MatInt} {Z : Fin n → Finset ℍ} {w : ℍ}

theorem same_meet (hA : 0 < A.det) (hL : N * A.det.natAbs ∣ L)
    (x y : ℍ) (h : SameLevel L x y) : meet N A x = meet N A y := by
  have e := lower_level (dvd_trans (dvd_mul_right _ _) hL) h
  obtain ⟨γ,hγ,rfl⟩ := h
  have eq := level_action hA hL γ hγ x
  exact (mass_same eq x).trans (point_periodic (dvd_refl N) _ _ _ e)

theorem cover_all (hd : N ∣ L) (hZ : ∀ i, Reps L (meet N (X i)) (Z i))
    (c : Fin n → ℤ) (w : ℍ) :
    ∃ S, Reps L (divisor N X c w) S ∧
      (∀ i, Reps L (meet N (X i)) S) ∧
      (∀ i, Reps L (pointMass N (moebiusAct (X i) w)) S) := by
  let V := fun i => lifts N L (moebiusAct (X i) w)
  let T := univ.biUnion (fun i => Z i ∪ V i)
  have left (i : Fin n) : Covers L (meet N (X i)) T := by
    intro z hz
    obtain ⟨t,ht,he⟩ := (hZ i z hz).exists
    exact ⟨t,mem_biUnion.mpr ⟨i,mem_univ _,mem_union_left _ ht⟩,he⟩
  have right (i : Fin n) : Covers L (pointMass N (moebiusAct (X i) w)) T := by
    intro z hz
    obtain ⟨t,ht,he⟩ := lifts_cover hd _ z hz
    exact ⟨t,mem_biUnion.mpr ⟨i,mem_univ _,mem_union_right _ ht⟩,he⟩
  refine ⟨T.image (centre L),common_reps ?_,fun i => common_reps (left i),
    fun i => common_reps (right i)⟩
  intro z hz
  by_contra hn
  have h₁ (i) : pointMass N (moebiusAct (X i) z) z = 0 :=
    Classical.byContradiction fun h => hn (left i z h)
  have h₂ (i) : pointMass N (moebiusAct (X i) w) z = 0 :=
    Classical.byContradiction fun h => hn (right i z h)
  exact hz (by simp only [divisor,intersection,h₁,h₂,mul_zero,sum_const_zero,sub_zero])

def evaluate (S : Finset ℍ) (l : APt →+ ℂ) (d : ℍ → ℤ) :=
  ∑ z ∈ S, (d z:ℂ) * l (mapPt z)

theorem evaluate_divisor (S : Finset ℍ) (l : APt →+ ℂ)
    (X : Fin n → MatInt) (c : Fin n → ℤ) (w : ℍ) :
    evaluate S l (divisor N X c w) =
      2 * ((∑ i, (c i:ℂ) * evaluate S l (meet N (X i))) -
        ∑ i, (c i:ℂ) * evaluate S l (pointMass N (moebiusAct (X i) w))) := by
  unfold evaluate divisor intersection
  simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_sub,Int.cast_sum,
    mul_assoc,sub_mul,sum_mul,← mul_sum,sum_sub_distrib]
  congr 2 <;> rw [sum_comm] <;> simp only [mul_sum,mul_assoc] <;> rfl

theorem evaluated (hN : 32 ∣ N) (hn : Free N) (hd : N ∣ L) (hl : LinearPrincipal L)
    (hX : ∀ i, 0 < (X i).det) (hL : ∀ i, N * (X i).det.natAbs ∣ L)
    (hZ : ∀ i, Reps L (meet N (X i)) (Z i)) (c : Fin n → ℤ) (l : APt →+ ℂ)
    (hv : Represents L (divisor N X c w)) :
    (∑ i, (c i:ℂ) * evaluate (Z i) l (meet N (X i))) =
      ((subgroup N L).card:ℂ) * ∑ i, (c i:ℂ) * l (mapPt (moebiusAct (X i) w)) := by
  obtain ⟨S,hs,h₁,h₂⟩ := cover_all hd hZ c w
  obtain ⟨f,hf,g,hg,hf₀,hg₀,he⟩ := hv
  have he' : evaluate S l (divisor N X c w) = 0 := by
    rw [← he]
    exact hl f g hf hg hf₀ hg₀ S (he.symm ▸ hs) l
  rw [evaluate_divisor] at he'
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_left (by norm_num))
  refine Eq.trans ?_ (eq.trans ?_)
  · refine sum_congr rfl fun i _ => congrArg ((c i:ℂ) * ·) ?_
    exact same_sum (dvd_trans hN hd) (same_meet (hX i) (hL i)) (hZ i) (h₁ i) l
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [evaluate,point_sum hd hn hN (h₂ i) l,mul_left_comm]

end
end HqqPT.Pic

end

-- Twists.Pic.Homogeneous
section

/-! Uniformity in the finite orbit of a complete set of translates. -/
namespace HqqPT.Pic
open UpperHalfPlane Modular Modular.HqqCM Curve HqqTwin Finset Filter Topology
open scoped MatrixGroups Manifold Classical

noncomputable section
variable {K H : ℕ} [NeZero K] [NeZero H] {A : MatInt} {z : ℍ}

theorem right_related (hA : 0 < A.det) (hd : A.det.natAbs ∣ K)
    (hz : delta jInvariant z ≠ 0) {γ η : SL(2,ℤ)}
    (he : SameLevel K (moebiusAct A (γ • z)) (moebiusAct A (η • z))) (x : ℍ) :
    SameLevel K (moebiusAct A (γ • x)) (moebiusAct A (η • x)) := by
  obtain ⟨δ,hδ,eq⟩ := he
  have hv : 1 * A.adjugate.det.natAbs ∣ K := by rw [one_mul,det_adj];exact hd
  obtain ⟨u,_,hu⟩ := change_level (pos_adj hA) hv δ hδ
  have e (y : ℍ) : δ • moebiusAct A y = moebiusAct A (u • y) := by
    apply act_injective (pos_adj hA)
    rw [adj_act hA,← moebiusAct_coe δ,← moebiusAct_mul _ (pos_sl δ),hu,
      moebiusAct_coe_mul u (pos_adj hA),adj_act hA]
  rw [e] at eq
  have h := act_injective hA eq
  have hs : (η⁻¹ * (u * γ)) • z = z := by
    rw [mul_smul,mul_smul,h,inv_smul_smul]
  have he' : (η⁻¹ * (u * γ)) • x = x := by
    rcases scalar_sl hs hz with a|a
    · rw [a,one_smul]
    rw [a,ModularGroup.SL_neg_smul,one_smul]
  rw [mul_smul,mul_smul,inv_smul_eq_iff] at he'
  exact ⟨δ,hδ,by rw [e,he']⟩

theorem orbitImage_mul (hA : 0 < A.det) (hH : K * A.det.natAbs ∣ H)
    (a b : Sheets H) (z : ℍ) :
    orbitImage K H A z (a*b) = centre K (moebiusAct A (lift a • lift b • z)) := by
  have hs : (lift (a*b) : Sheets H) = ((lift a * lift b : SL(2,ℤ)) : Sheets H) := by
    rw [sl_mul_mod,red_lift,red_lift,red_lift]
  obtain ⟨δ,hδ,e⟩ := same_of_mod hs z
  rw [mul_smul] at e
  have he := level_action hA hH δ hδ (lift (a*b) • z)
  rw [e] at he
  exact centre_eq he

theorem orbitImage_sum (hA : 0 < A.det) (hd : A.det.natAbs ∣ K)
    (hH : K * A.det.natAbs ∣ H) (hD : 32 ∣ K) (hz : delta jInvariant z ≠ 0)
    (h : LinearPrincipal K) (l : APt →+ ℂ) :
    (∑ b : Sheets H, l (mapPt (moebiusAct A (lift b • z)))) = 0 := by
  have hr (a b : Sheets H) (he : orbitImage K H A z a = orbitImage K H A z b) (u : Sheets H) :
      orbitImage K H A z (a*u) = orbitImage K H A z (b*u) := by
    rw [orbitImage_mul hA hH,orbitImage_mul hA hH]
    exact centre_eq (right_related hA hd hz (same_of_centre he) _)
  have h' := homogeneous_sum (orbitImage K H A z) (fun x => l (mapPt x)) hr
    (orbitImage_vanish hA hd hH hz h l)
  refine Eq.trans (sum_congr rfl fun b _ => ?_) h'
  exact congrArg l (pt_same (centre_same K _) hD)

end
end HqqPT.Pic

end

-- Twists.Pic.Conclusion
section

/-! Averaging the initial point over a deeper full level eliminates
the initial divisor, leaving the desired linear relation. -/

namespace HqqPT.Pic
open UpperHalfPlane Modular Modular.HqqCM Curve Orbit HqqTwin Filter Topology Finset
open scoped MatrixGroups Manifold Classical

noncomputable section
variable {N L n : ℕ} [NeZero N] [NeZero L] {X : Fin n → MatInt}

def degreeProduct (X : Fin n → MatInt) : ℕ := ∏ i, (X i).det.natAbs

theorem degree_pos (hX : ∀ i, 0 < (X i).det) : 0 < degreeProduct X :=
  prod_pos fun i _ => Int.natAbs_pos.mpr (hX i).ne'

theorem degree_dvd (X : Fin n → MatInt) (i : Fin n) :
    (X i).det.natAbs ∣ degreeProduct X :=
  dvd_prod_of_mem (fun i => (X i).det.natAbs) (mem_univ i)

theorem averaged_zero (hl : LinearPrincipal L) (hL : 32 ∣ L)
    (hX : ∀ i, 0 < (X i).det) (hd : ∀ i, (X i).det.natAbs ∣ L)
    (l : APt →+ ℂ) (c : Fin n → ℤ) {b t : ℂ}
    (h : ∀ᶠ w in codiscrete ℍ, b = t * ∑ i, (c i:ℂ) * l (mapPt (moebiusAct (X i) w))) :
    b = 0 := by
  let H := L * degreeProduct X
  haveI : NeZero H := ⟨(Nat.mul_pos (NeZero.pos L) (degree_pos hX)).ne'⟩
  have hH (i) : L * (X i).det.natAbs ∣ H := Nat.mul_dvd_mul_left L (degree_dvd _ _)
  have ht : ∀ᶠ z in codiscrete ℍ, ∀ a : Sheets H,
      b = t * ∑ i, (c i:ℂ) * l (mapPt (moebiusAct (X i) (lift a • z))) := by
    rw [Filter.eventually_all]
    exact fun a => typical_sl h (lift a)
  obtain ⟨z,hz,he⟩ := typical_exists (typical_dj.and ht)
  have e : (∑ _ : Sheets H, b) = 0 := by
    calc
      _ = ∑ a : Sheets H, t * ∑ i, (c i:ℂ) * l (mapPt (moebiusAct (X i) (lift a • z))) :=
        sum_congr rfl fun a _ => he a
      _ = 0 := by
        rw [← mul_sum,sum_comm]
        refine Eq.trans (congrArg (t * ·) (sum_eq_zero ?_)) (mul_zero _)
        intro i _
        rw [← mul_sum,orbitImage_sum (hX i) (hd i) (hH i) hL hz hl l,mul_zero]
  rw [sum_const,nsmul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr (card_pos.mpr univ_nonempty).ne')

theorem graph_law (hN : 32 ∣ N) (hn : Free N)
    (h : ∀ L : ℕ, [NeZero L] → 32 ∣ L → LinearPrincipal L) :
    GraphLaw N := by
  intro n X c hX ho hv l
  refine ⟨N * degreeProduct X,Nat.mul_pos (NeZero.pos N) (degree_pos hX),?_⟩
  intro L hL hd Z hZ
  haveI : NeZero L := ⟨hL.ne'⟩
  have h₁ : N ∣ L := dvd_trans (dvd_mul_right ..) hd
  have h₂ : 32 ∣ L := dvd_trans hN h₁
  have h₃ (i) : N * (X i).det.natAbs ∣ L :=
    dvd_trans (Nat.mul_dvd_mul_left _ (degree_dvd X i)) hd
  have h₄ (i) : (X i).det.natAbs ∣ L := dvd_trans (dvd_mul_left ..) (h₃ i)
  apply averaged_zero (h L h₂) h₂ hX h₄ l c (t := ((subgroup N L).card:ℂ))
  filter_upwards [graph_divisor hn h₁ hX h₃ ho hv] with w hw
  exact evaluated hN hn h₁ (h L h₂) hX h₃ hZ c l hw

end
end HqqPT.Pic

end
