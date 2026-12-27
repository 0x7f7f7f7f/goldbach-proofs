import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup032FieldAction
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup001Basic

section zDoubleMove

/-! Expand the product of the finite operators, then use path multiplicities
to collapse the intermediate sum. -/

noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R]
variable (π : K[X] →+* R) {s t n : ℕ} {P H : K[X]}

def readout (H : K[X]) (F : HeckeFamily K R) (s t : ℕ) (D : Arr K) (M : Arr K[X]) :=
  op π M (F t (face s t H M * D))

def along₂ (P H : K[X]) (F : HeckeFamily K R) (s t : ℕ) (D : Arr K) :=
  ∑ u ∈ range (s+P.natDegree+1), volume K u •
    ∑ B ∈ links s u P, ∑ N ∈ links u t H, readout π (H*P) F s t D (N*B)

lemma along_move {u : ℕ} (P H : K[X]) (F : HeckeFamily K R) (D : Arr K)
    (h : u+H.natDegree < n) :
    along π P (move π H F) s u D = ∑ t ∈ range n, volume K t •
      ∑ B ∈ links s u P, ∑ N ∈ links u t H, readout π (H*P) F s t D (N*B) := by
  unfold along
  simp_rw [move_expand π H F _ h,map_sum,LinearMap.map_smul_of_tower]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← smul_sum]
  congr 1
  refine sum_congr rfl fun B hb => ?_
  rw [along,map_sum]
  refine sum_congr rfl fun N hn => ?_
  rw [readout,op_mul,(link_mul hn hb).2,mul_assoc]

lemma double_move (P H : K[X]) (F : HeckeFamily K R) (D : Arr K)
    (h : s+P.natDegree+H.natDegree < n) :
    move π P (move π H F) s D = ∑ t ∈ range n, volume K t • along₂ π P H F s t D := by
  unfold along₂
  conv_rhs => simp only [smul_sum]; rw [sum_comm]
  refine sum_congr rfl fun u hu => ?_
  have := mem_range.mp hu
  rw [along_move π P H F D (show u+H.natDegree < n by omega),smul_sum]
  simp only [smul_sum]
  exact sum_congr rfl fun t _ => sum_congr rfl fun B _ => sum_congr rfl fun N _ => smul_comm _ _ _

lemma along₂_coprime (hp : Irreducible P) (hh : ¬P ∣ H) (F : HeckeFamily K R)
    (s t : ℕ) (D : Arr K) :
    along₂ π P H F s t D = along π (H*P) F s t D := by
  unfold along₂
  rw [path_sum hp H s t (readout π (H*P) F s t D),blank_zero hp.ne_zero hh,smul_zero,add_zero]
  rfl

lemma along₂_dvd [Fintype R] (hp : Irreducible P) (hm : P.Monic) (hu : IsUnit (π P))
    (H : K[X]) {F : HeckeFamily K R} (hf : Clean F) (s t : ℕ) (D : Arr K) :
    along₂ π P (H*P) F s t D =
      along π (H*P*P) F s t D + Fintype.card K^P.natDegree • along π H F s t D := by
  unfold along₂
  rw [path_sum hp (H*P) s t (readout π (H*P*P) F s t D),mul_assoc H,blank_sum hm]
  refine congrArg (fun e => along π (H*(P*P)) F s t D + Fintype.card K^P.natDegree • e) ?_
  refine sum_congr rfl fun M hM => ?_
  unfold readout
  rw [(scalar_lift hm hM).2,op_mul,op_scalar hu (hf _ _).1.scale]

end DSWBlock.Plane

end

end zDoubleMove

section zMoveLaw

/-! The prime-by-arbitrary product formula and the prime-power recurrence.
No spectral hypothesis is used. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R]
variable (π : K[X] →+* R) {P H : K[X]}

lemma move_coprime (hp : Irreducible P) (hh : ¬P ∣ H) (F : HeckeFamily K R) :
    move π P (move π H F) = move π (H*P) F := by
  funext s D
  have hd := natDegree_mul_le (p := H) (q := P)
  rw [double_move π P H F D (show s+P.natDegree+H.natDegree < s+P.natDegree+H.natDegree+1 by omega),
    move_expand π (H*P) F D (show s+(H*P).natDegree < s+P.natDegree+H.natDegree+1 by omega)]
  exact sum_congr rfl fun t _ => congrArg _ (along₂_coprime π hp hh F s t D)

variable [Fintype R] {F : HeckeFamily K R}

lemma move_dvd (hp : Irreducible P) (hm : P.Monic) (hu : IsUnit (π P)) (H : K[X])
    (hf : Clean F) :
    move π P (move π (H*P) F) = move π (H*P*P) F +
      (Fintype.card K:ℝ)^P.natDegree • move π H F := by
  funext s D
  have h₁ := natDegree_mul_le (p := H) (q := P)
  have h₂ := natDegree_mul_le (p := H*P) (q := P)
  let n := s+P.natDegree+P.natDegree+H.natDegree+1
  simp only [Pi.add_apply,Pi.smul_apply]
  rw [double_move π P (H*P) F D (show s+P.natDegree+(H*P).natDegree < n by unfold n; omega),
      move_expand π (H*P*P) F D (show s+(H*P*P).natDegree < n by unfold n; omega),
      move_expand π H F D (show s+H.natDegree < n by unfold n; omega),smul_sum,← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [along₂_dvd π hp hm hu H hf,← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_pow,smul_add,
    smul_comm (volume K t) ((Fintype.card K:ℝ)^P.natDegree)]

lemma move_power (hp : Irreducible P) (hm : P.Monic) (hu : IsUnit (π P)) (H : K[X])
    (hf : Clean F) (n : ℕ) :
    move π P (move π (H*P^(n+1)) F) = move π (H*P^(n+2)) F +
      (Fintype.card K:ℝ)^P.natDegree • move π (H*P^n) F := by
  rw [pow_succ _ (n+1),pow_succ _ n,← mul_assoc H,← mul_assoc H,← mul_assoc H]
  exact move_dvd π hp hm hu (H*P^n) hf

end DSWBlock.Plane

end

end zMoveLaw

section zFaceAdj

/-! Adjugation reverses a link and its frame, and is adjoint to the
pullback on homogeneous functions. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
open Arr
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R) {s t : ℕ} {H : K[X]} {B : Arr K[X]}

omit [Fintype K] in
lemma op_real (hb : IsUnit (π B.det)) (F : Vec R) {G : Vec R} (hg : hom G) :
    ⟪op π B F,G⟫_ℝ = ⟪F,op π B.adj G⟫_ℝ := by
  have he : op π B (op π B.adj G) = G := by
    rw [← op_mul,adj_mul,op_scalar hb hg]
  have hn : ‖F+op π B.adj G‖=‖op π B F+G‖ := by
    rw [← op_norm π hb (F+op π B.adj G),map_add,he]
  have ht := norm_add_sq_real (op π B F) G
  rw [← hn,op_norm π hb,norm_add_sq_real,op_norm π (by rwa [det_adj])] at ht
  linarith

lemma face_left (hh : H.Monic) (hb : B ∈ links s t H) (D : Arr K) :
    face t s H B.adj * (face s t H B * D) = D := by
  rw [face_adj hb,← mul_assoc,adj_mul,face_det hb,hh.leadingCoeff,scalar_one,one_mul]

lemma face_right (hh : H.Monic) (hb : B ∈ links s t H) (D : Arr K) :
    face s t H B * (face t s H B.adj * D) = D := by
  rw [face_adj hb,← mul_assoc,mul_adj,face_det hb,hh.leadingCoeff,scalar_one,one_mul]

lemma along_adj (hh : H.Monic) (hu : IsUnit (π H)) (F : HeckeFamily K R)
    {G : HeckeFamily K R} (hg : Clean G) (s t : ℕ) :
    (∑ D : Arr K, ⟪along π H F s t D,G s D⟫_ℝ) =
      ∑ D : Arr K, ⟪F t D,along π H G t s D⟫_ℝ := by
  unfold along
  simp only [sum_inner,inner_sum]
  rw [sum_comm,sum_comm (s := univ)]
  refine sum_nbij' Arr.adj Arr.adj (fun _ h => link_adj h) (fun _ h => link_adj h)
    (fun B _ => adj_adj B) (fun B _ => adj_adj B) ?_
  intro B hb
  refine sum_nbij' (face s t H B * ·) (face t s H B.adj * ·)
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
    (fun _ _ => face_left hh hb _) (fun _ _ => face_right hh hb _) ?_
  intro D _
  rw [face_left hh hb,op_real π (by rwa [link_det hb]) _ (hg _ _).1.scale]

end DSWBlock.Plane

end

end zFaceAdj

section zPairing

/-! Finite truncations of the weighted real inner product. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [Fintype R]
variable (n : ℕ) (F G Y : HeckeFamily K R) (r : ℝ)

def pairN (n : ℕ) (F G : HeckeFamily K R) :=
  ∑ s ∈ range n, volume K s * ∑ D, ⟪F s D,G s D⟫_ℝ

def normN (n : ℕ) (F : HeckeFamily K R) := Real.sqrt (pairN n F F)

lemma normN_pos : 0 ≤ normN n F := Real.sqrt_nonneg _

lemma pairN_comm : pairN n F G = pairN n G F := by
  exact sum_congr rfl fun s _ => congrArg (volume K s * ·)
    (sum_congr rfl fun _ _ => real_inner_comm _ _)

lemma pairN_add : pairN n (F+Y) G = pairN n F G + pairN n Y G := by
  simp only [pairN,Pi.add_apply,inner_add_left,sum_add_distrib,mul_add]

lemma pairN_smul : pairN n (r • F) G = r * pairN n F G := by
  simp only [pairN,Pi.smul_apply,real_inner_smul_left,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma pairN_add_right : pairN n G (F+Y) = pairN n G F + pairN n G Y := by
  rw [pairN_comm,pairN_add,pairN_comm n F,pairN_comm n Y]

lemma pairN_smul_right : pairN n G (r • F) = r * pairN n G F := by
  rw [pairN_comm,pairN_smul,pairN_comm]

lemma pairN_self : pairN n F F = ∑ s ∈ range n, volume K s * ∑ D, ‖F s D‖^2 := by
  simp only [pairN,real_inner_self_eq_norm_sq]

lemma pairN_pos : 0 ≤ pairN n F F := by
  rw [pairN_self]
  exact sum_nonneg fun _ _ => mul_nonneg (volume_pos K _).le
    (sum_nonneg fun _ _ => sq_nonneg _)

lemma normN_sq : normN n F ^ 2 = pairN n F F := Real.sq_sqrt (pairN_pos n F)

lemma pairN_le : pairN n F G ≤ normN n F * normN n G := by
  have hv (s : ℕ) : 0 ≤ volume K s := (volume_pos K s).le
  have ht (A : HeckeFamily K R) (s : ℕ) : 0 ≤ volume K s * ∑ D, ‖A s D‖^2 :=
    mul_nonneg (hv s) (sum_nonneg fun _ _ => sq_nonneg _)
  unfold normN
  rw [pairN_self,pairN_self]
  apply le_trans _ (Real.sum_sqrt_mul_sqrt_le (range n) (ht F) (ht G))
  refine sum_le_sum fun s _ => ?_
  rw [Real.sqrt_mul (hv s),Real.sqrt_mul (hv s),mul_mul_mul_comm,Real.mul_self_sqrt (hv s)]
  refine mul_le_mul_of_nonneg_left ?_ (hv s)
  apply le_trans _ (Real.sum_mul_le_sqrt_mul_sqrt univ (fun D => ‖F s D‖) (fun D => ‖G s D‖))
  refine sum_le_sum fun D _ => ?_
  exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact norm_inner_le_norm _ _)

end DSWBlock.Plane

end

end zPairing

section zMoveAdj

/-! Each monic Hecke operator is self-adjoint when tested between two
functions supported in the same truncation. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R) {H : K[X]} {n : ℕ} {F G : HeckeFamily K R}

lemma left_sum (hf : Stops n F) (G : HeckeFamily K R) (s : ℕ) :
    (∑ D : Arr K, ⟪move π H F s D,G s D⟫_ℝ) =
      ∑ t ∈ range n, volume K t * ∑ D, ⟪along π H F s t D,G s D⟫_ℝ := by
  simp_rw [hf.truncate π H s,sum_inner,real_inner_smul_left]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm

lemma right_sum (hg : Stops n G) (F : HeckeFamily K R) (s : ℕ) :
    (∑ D : Arr K, ⟪F s D,move π H G s D⟫_ℝ) =
      ∑ t ∈ range n, volume K t * ∑ D, ⟪F s D,along π H G s t D⟫_ℝ := by
  simp_rw [hg.truncate π H s,inner_sum,real_inner_smul_right]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm

lemma move_adj (hh : H.Monic) (hu : IsUnit (π H)) (hg : Clean G)
    (hs : Stops n F) (ht : Stops n G) :
    pairN n (move π H F) G = pairN n F (move π H G) := by
  simp_rw [pairN,left_sum π hs,right_sum π ht]
  conv_lhs => arg 2; ext s; rw [mul_sum]
  conv_rhs => arg 2; ext s; rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun s _ => ?_
  rw [along_adj π hh hu F hg s t,mul_left_comm]

def rootSize (H : K[X]) := Real.sqrt ((Fintype.card K:ℝ)^H.natDegree)

lemma rootSize_pos (H : K[X]) : 0 < rootSize H := by
  unfold rootSize
  positivity

lemma rootSize_sq (H : K[X]) : rootSize H ^ 2 = (Fintype.card K:ℝ)^H.natDegree :=
  Real.sq_sqrt (by positivity)

def PrimeBound (P : K[X]) : Prop :=
  ∀ (n : ℕ) (F : HeckeFamily K R), Clean F → Stops n F →
    normN n (move π P F) ≤ 2 * rootSize P * normN n F

end DSWBlock.Plane

end

end zMoveAdj

section zHeckeEnergy

/-! A conserved quadratic form for the unnormalized Hecke recursion. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable {π : K[X] →+* R} {P : K[X]} {n : ℕ} {X Y Z : HeckeFamily K R}

def powerEnergy (π : K[X] →+* R) (P : K[X]) (n : ℕ) (X Y : HeckeFamily K R) :=
  pairN n X X + rootSize P^2 * pairN n Y Y - pairN n (move π P Y) X

lemma powerEnergy_init (h : move π P Y = X) (n : ℕ) :
    powerEnergy π P n X Y = (rootSize P * normN n Y)^2 := by
  rw [powerEnergy,h,mul_pow,normN_sq]
  ring

lemma powerEnergy_step (hm : P.Monic) (hu : IsUnit (π P)) (hx : Clean X)
    (hs : Stops n X) (ht : Stops n Y) (h : move π P X = Z + rootSize P^2 • Y) :
    powerEnergy π P n Z X = rootSize P^2 * powerEnergy π P n X Y := by
  rw [powerEnergy,powerEnergy,move_adj π hm hu hx ht hs,h,pairN_add,pairN_smul,
    pairN_add_right,pairN_smul_right]
  ring

lemma powerEnergy_lower (hb : PrimeBound π P) (hy : Clean Y) (ht : Stops n Y)
    (X : HeckeFamily K R) :
    (normN n X - rootSize P * normN n Y)^2 ≤ powerEnergy π P n X Y := by
  have hl := (pairN_le n (move π P Y) X).trans
    (mul_le_mul_of_nonneg_right (hb n Y hy ht) (normN_pos n X))
  rw [powerEnergy,← normN_sq,← normN_sq]
  linarith only [hl]

lemma powerEnergy_rec (hm : P.Monic) (hu : IsUnit (π P)) (A : ℕ → HeckeFamily K R)
    (hc : ∀ j, Clean (A j)) (h₀ : move π P (A 0)=A 1)
    (hr : ∀ j, move π P (A (j+1)) = A (j+2) + rootSize P^2 • A j)
    (m : ℕ) (hs : ∀ j ≤ m, Stops n (A j)) :
    powerEnergy π P n (A (m+1)) (A m) = (rootSize P^(m+1) * normN n (A 0))^2 := by
  induction m with
  | zero => rw [powerEnergy_init h₀,zero_add,pow_one]
  | succ m ih =>
    rw [powerEnergy_step hm hu (hc _) (hs _ (le_refl _)) (hs _ (by omega)) (hr m),
      ih (fun j hj => hs j (by omega)),pow_succ _ (m+1),← mul_pow]
    ring

lemma powerEnergy_bound (hm : P.Monic) (hu : IsUnit (π P)) (hb : PrimeBound π P)
    (A : ℕ → HeckeFamily K R) (hc : ∀ j, Clean (A j)) (h₀ : move π P (A 0)=A 1)
    (hr : ∀ j, move π P (A (j+1)) = A (j+2) + rootSize P^2 • A j)
    (m : ℕ) (hs : ∀ j ≤ m, Stops n (A j)) :
    normN n (A m) ≤ ((m:ℝ)+1) * rootSize P^m * normN n (A 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hs' : ∀ j ≤ m, Stops n (A j) := fun j hj => hs j (by omega)
    have hl := powerEnergy_lower hb (hc m) (hs' m le_rfl) (A (m+1))
    rw [powerEnergy_rec hm hu A hc h₀ hr m hs'] at hl
    have hq := rootSize_pos P
    have hn := normN_pos n (A 0)
    have hd := le_of_sq_le_sq hl (by positivity)
    rw [pow_succ] at hd ⊢
    push_cast
    linarith only [hd,mul_le_mul_of_nonneg_left (ih hs') hq.le]

end DSWBlock.Plane

end

end zHeckeEnergy

section zLinkUnit

/-! A unit determinant contributes only a stabilizer average, up to an
isometry. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock
open Arr
variable {K : Type} [Field K] [Fintype K] {H : K[X]} {s t : ℕ}

lemma frame_sum {B : Arr K} (hb : B.det ≠ 0) {E : Type} [AddCommMonoid E] (f : Arr K → E) :
    (∑ D, f (B*D)) = ∑ D, f D := by
  refine sum_nbij' (B * ·) ((scalar B.det⁻¹ * B.adj) * ·)
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro D _
    rw [← mul_assoc,mul_assoc (scalar _),adj_mul,scalar_mul,inv_mul_cancel₀ hb,scalar_one,one_mul]
  intro D _
  rw [← mul_assoc,← mul_assoc,← scalar_comm,mul_assoc (scalar _),mul_adj,scalar_mul,
    inv_mul_cancel₀ hb,scalar_one,one_mul]

lemma link_unit_card (h : IsUnit H) (s : ℕ) :
    (links s s H).card ≤ (autos K s 0).card := by
  obtain ⟨z,rfl⟩ := h
  have hv := natDegree_eq_zero_of_isUnit z.isUnit
  have hw := natDegree_eq_zero_of_isUnit z⁻¹.isUnit
  apply card_le_card_of_injOn (fun A => A * dil (↑z⁻¹ : K[X]))
  · intro B hb
    have ht := (link_tight hb).toShape
    simp only [drift,hv,zero_add,tsub_self,Nat.zero_div,add_zero] at ht
    have hd : Shape s 0 s 0 (dil (↑z⁻¹ : K[X])) :=
      ⟨.inr (by simp [dil,hw]),slot_zero _ _,slot_zero _ _,.inr (by simp [dil])⟩
    exact mem_autos.mpr ⟨by simp [link_det hb],ht.mul hd⟩
  exact fun _ _ _ _ he => Arr.mul_cancel _ _ (by rw [det_dil]; exact Units.ne_zero _) he

namespace Plane
variable {R : Type} [CommRing R] (π : K[X] →+* R)

lemma move_unit_at (h : IsUnit H) (F : HeckeFamily K R) (s : ℕ) (D : Arr K) :
    move π H F s D = volume K s • along π H F s s D := by
  apply sum_eq_single_of_mem s (mem_range.mpr (by omega))
  intro t _ he
  rw [along,sum_eq_zero,smul_zero]
  intro B hb
  have hv := link_deg hb
  rw [natDegree_eq_zero_of_isUnit h] at hv
  omega

end Plane
end DSWBlock

end

end zLinkUnit

section zUnitNorm

/-! At a unit the finite operator is a contraction on each height. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R) {H : K[X]}

lemma along_sq (h : IsUnit (π H)) (F : HeckeFamily K R) (s t : ℕ) :
    (∑ D, ‖along π H F s t D‖^2) ≤
      ((links s t H).card : ℝ)^2 * ∑ D, ‖F t D‖^2 := by
  let S := links s t H
  let g (D : Arr K) (B : Arr K[X]) := op π B (F t (face s t H B * D))
  have h₁ (D) : ‖along π H F s t D‖^2 ≤ (S.card:ℝ) * ∑ B ∈ S, ‖g D B‖^2 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S (g D)) 2).trans
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun B => ‖g D B‖)
  apply (sum_le_sum (fun D _ => h₁ D)).trans
  rw [← mul_sum,sum_comm,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change _ ≤ (S.card:ℝ) * _
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun B hb => le_of_eq ?_
  have ht := (link_tight hb).full
  change (face s t H B).det ≠ 0 at ht
  rw [← frame_sum ht (fun D => ‖F t D‖^2)]
  refine sum_congr rfl fun D _ => ?_
  unfold g
  rw [op_norm π (by rwa [link_det hb])]

lemma move_unit_sq (h : IsUnit H) (F : HeckeFamily K R) (s : ℕ) :
    (∑ D, ‖move π H F s D‖^2) ≤ ∑ D, ‖F s D‖^2 := by
  simp only [move_unit_at π h,norm_smul,Real.norm_eq_abs,abs_of_pos (volume_pos K s),mul_pow]
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (along_sq π (h.map π) F s s) (sq_nonneg _)).trans
  rw [← mul_assoc,← mul_pow]
  apply mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _)
  apply pow_le_one₀ (mul_nonneg (volume_pos K s).le (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le (α := ℝ) |>.mpr (link_unit_card h s)) (volume_pos K s).le)
  exact (inv_mul_cancel₀ (card_autos_pos K s 0).ne').le

lemma move_unit (h : IsUnit H) (F : HeckeFamily K R) (n : ℕ) :
    normN n (move π H F) ≤ normN n F := by
  apply Real.sqrt_le_sqrt
  rw [pairN_self,pairN_self]
  exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (move_unit_sq π h F s) (volume_pos K s).le

end DSWBlock.Plane

end

end zUnitNorm

section zPrimePowers

/-! Peel off the full power of a monic irreducible. The only arithmetic
cost needed below is a lower bound for the number of monic divisors. -/

noncomputable section
open Polynomial Finset CuspWindow
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] {H P a b : K[X]} {i j : ℕ}

lemma split_power (h : H ≠ 0) (hn : ¬ IsUnit H) :
    ∃ (P J : K[X]) (m : ℕ), Irreducible P ∧ P.Monic ∧ J ≠ 0 ∧
      ¬P ∣ J ∧ 0 < m ∧ J.natDegree < H.natDegree ∧ H = J*P^m := by
  obtain ⟨p,hp,hd⟩ := WfDvdMonoid.exists_irreducible_factor hn h
  let P := normalize p
  have hr : Irreducible P := irreducible_normalize_iff.mpr hp
  have he : P ∣ H := normalize_dvd_iff.mpr hd
  obtain ⟨J,hj,hx⟩ := (hr.prime.finiteMultiplicity_iff_ne_zero.mpr h).exists_eq_pow_mul_and_not_dvd
  let m := multiplicity P H
  have hw : H=J*P^m := hj.trans (mul_comm _ _)
  have hm : 0 < m := by
    by_contra! ht
    have h₀ : m=0 := by omega
    rw [hw,h₀,pow_zero,mul_one] at he
    exact hx he
  have hv : J ≠ 0 := by rintro rfl; exact h (by rw [hw,zero_mul])
  have hu : 0 < P.natDegree := by
    by_contra! ht
    obtain ⟨k,hk⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero ht)
    have hz : k ≠ 0 := by rintro rfl; exact hr.ne_zero (by rw [← hk,map_zero])
    exact hr.not_isUnit (Polynomial.isUnit_iff.mpr ⟨k,isUnit_iff_ne_zero.mpr hz,hk⟩)
  refine ⟨P,J,m,hr,monic_normalize hp.ne_zero,hv,hx,hm,?_,hw⟩
  rw [hw,natDegree_mul hv (pow_ne_zero m hr.ne_zero),natDegree_pow]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos hm hu)

lemma full_exponent (hp : P ≠ 0) (ha : ¬P ∣ a) (he : a*P^i = b*P^j) : j ≤ i := by
  by_contra! ht
  apply ha
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j from ht)
  refine ⟨b*P^k,mul_right_cancel₀ (pow_ne_zero i hp) ?_⟩
  rw [he,hk,pow_add,pow_succ]
  ring

variable [Fintype K]

lemma power_divisors (hp : P.Monic) (hh : H ≠ 0) (hx : ¬ P ∣ H) (m : ℕ) :
    (m+1) * (divs H).card ≤ (divs (H*P^m)).card := by
  rw [← card_range (n := m+1),← card_product]
  refine card_le_card_of_injOn (fun e : ℕ × K[X] => e.2*P^e.1) ?_ ?_
  · rintro ⟨i,a⟩ ha
    obtain ⟨hi,ha⟩ := mem_product.mp ha
    obtain ⟨h₁,h₂⟩ := (divs_mem hh).mp ha
    exact (divs_mem (mul_ne_zero hh (pow_ne_zero m hp.ne_zero))).mpr
      ⟨h₁.mul (hp.pow _),mul_dvd_mul h₂ (pow_dvd_pow P (Nat.le_of_lt_succ (mem_range.mp hi)))⟩
  rintro ⟨i,a⟩ ha ⟨j,b⟩ hb he
  have hn {x : K[X]} (h : x ∈ divs H) : ¬P ∣ x :=
    fun h' => hx (h'.trans ((divs_mem hh).mp h).2)
  change a*P^i=b*P^j at he
  have hi := full_exponent hp.ne_zero (hn (mem_product.mp ha).2) he
  have hj := full_exponent hp.ne_zero (hn (mem_product.mp hb).2) he.symm
  obtain rfl := le_antisymm hj hi
  rw [mul_right_cancel₀ (pow_ne_zero i hp.ne_zero) he]

end DSWBlock

end

end zPrimePowers

section zPowerNorm

/-! Local Ramanujan inequalities at primes control all their powers and
all products. The factor for a general determinant is its monic divisor count. -/

noncomputable section
open Polynomial Finset CuspWindow
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable {π : K[X] →+* R} {P H : K[X]} {F : HeckeFamily K R} {n m b : ℕ}

def Tame (π : K[X] →+* R) (H : K[X]) : Prop :=
  ∀ P : K[X], P ∣ H → Irreducible P → P.Monic → PrimeBound π P

lemma rootSize_power (hp : P ≠ 0) (hh : H ≠ 0) (m : ℕ) :
    rootSize (H*P^m) = rootSize P ^ m * rootSize H := by
  unfold rootSize
  rw [natDegree_mul hh (pow_ne_zero m hp),natDegree_pow,mul_comm m,add_comm,pow_add,pow_mul,
    Real.sqrt_mul (by positivity) ]
  congr 1
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity),← pow_mul _ m 2,mul_comm m,pow_mul,Real.sq_sqrt (by positivity)]

lemma move_power_bound (hp : Irreducible P) (hm : P.Monic) (hu : IsUnit (π P))
    (hb : PrimeBound π P) (hh : H ≠ 0) (hx : ¬P ∣ H) (hv : IsUnit (π H))
    (hf : Clean F) (hs : Stops b F) (hn : b+(H*P^m).natDegree ≤ n) :
    normN n (move π (H*P^m) F) ≤ ((m:ℝ)+1) * rootSize P^m * normN n (move π H F) := by
  let A : ℕ → HeckeFamily K R := fun j => move π (H*P^j) F
  have h₀ : A 0 = move π H F := by simp [A]
  have hc (j) : Clean (A j) :=
    hf.move π (by rw [map_mul,map_pow]; exact hv.mul (hu.pow j))
  have hi : move π P (A 0) = A 1 := by
    rw [h₀,move_coprime π hp hx]
    simp [A]
  have hr (j) : move π P (A (j+1)) = A (j+2) + rootSize P^2 • A j := by
    rw [rootSize_sq]
    exact move_power π hp hm hu H hf j
  have hst (j : ℕ) (hj : j ≤ m) : Stops n (A j) := by
    apply (hs.move π (H*P^j)).mono
    refine le_trans ?_ hn
    rw [natDegree_mul hh (pow_ne_zero _ hp.ne_zero),natDegree_mul hh (pow_ne_zero _ hp.ne_zero),
      natDegree_pow,natDegree_pow]
    gcongr
  have he := powerEnergy_bound hm hu hb A hc hi hr m hst
  rw [h₀] at he
  exact he

lemma power_combine (hp : P.Monic) (hh : H ≠ 0) (hx : ¬P ∣ H) (m : ℕ) :
    ((m:ℝ)+1)*rootSize P^m * (((divs H).card:ℝ)*rootSize H) ≤
      ((divs (H*P^m)).card:ℝ)*rootSize (H*P^m) := by
  have h : ((m:ℝ)+1)*((divs H).card:ℝ) ≤ (divs (H*P^m)).card := by
    exact_mod_cast power_divisors hp hh hx m
  apply le_trans _ (mul_le_mul_of_nonneg_right h (rootSize_pos _).le)
  rw [rootSize_power hp.ne_zero hh]
  exact le_of_eq (by ring)

end DSWBlock.Plane

end

end zPowerNorm

section zMoveNorm

/-! Product of local bounds. A finite truncation containing the entire
output suffices for applications. -/

noncomputable section
open Polynomial Finset CuspWindow
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable {π : K[X] →+* R} {H : K[X]} {F : HeckeFamily K R} {n b : ℕ}

lemma Tame.dvd {J : K[X]} (ht : Tame π H) (hd : J ∣ H) : Tame π J :=
  fun P hp => ht P (hp.trans hd)

theorem move_norm (ht : Tame π H) (hh : H ≠ 0) (hu : IsUnit (π H))
    (hf : Clean F) (hs : Stops b F) (hn : b+H.natDegree ≤ n) :
    normN n (move π H F) ≤ ((divs H).card:ℝ) * rootSize H * normN n F := by
  induction H using (measure (fun a : K[X] => a.natDegree)).wf.induction with
  | h H ih =>
    by_cases hw : IsUnit H
    · have hm : (1:K[X]) ∈ divs H := (divs_mem hh).mpr ⟨monic_one,one_dvd _⟩
      have hl : (1:ℝ) ≤ (divs H).card := by
        exact_mod_cast (show 1 ≤ (divs H).card from card_pos.mpr ⟨_,hm⟩)
      apply (move_unit π hw F n).trans
      rw [rootSize,natDegree_eq_zero_of_isUnit hw,pow_zero,Real.sqrt_one,mul_one]
      exact le_mul_of_one_le_left (normN_pos n F) hl
    obtain ⟨P,J,m,hp,hm,hj,hx,hmo,hdeg,he⟩ := split_power hh hw
    have hv : IsUnit (π J) ∧ IsUnit (π P) := by
      rwa [he,map_mul,map_pow,IsUnit.mul_iff,isUnit_pow_iff hmo.ne'] at hu
    have hd : J ∣ H := by rw [he]; exact dvd_mul_right _ _
    have ht' := ht P (by rw [he]; exact dvd_mul_of_dvd_right (dvd_pow_self P hmo.ne') J) hp hm
    have hi := ih J hdeg (ht.dvd hd) hj hv.1 (by omega)
    rw [he] at hn ⊢
    have he' := move_power_bound hp hm hv.2 ht' hj hx hv.1 hf hs hn
    apply he'.trans
    apply (mul_le_mul_of_nonneg_left hi (mul_nonneg (by positivity)
      (pow_nonneg (rootSize_pos _).le _))).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (power_combine hm hj hx m) (normN_pos n F)

end DSWBlock.Plane

end

end zMoveNorm

section zPinned

/-! Testing on a single frame and height recovers an individual reduced
basis operator with its exact stabilizer denominator. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R) {H : K[X]} {s t n : ℕ} {D : Arr K} {F : Vec R}

def pin (t : ℕ) (D : Arr K) (F : Vec R) : HeckeFamily K R :=
  fun u E => if u=t then if E=D then F else 0 else 0

omit [CommRing R] [Fintype K] [Fintype R] [Field K] in
lemma pin_stops (t : ℕ) (D : Arr K) (F : Vec R) : Stops (t+1) (pin t D F) := by
  intro u hu E
  simp [pin,show u ≠ t by omega]

omit [Field K] [Fintype K] in
lemma pin_clean (hf : Regular F) (ht : total F=0) (t : ℕ) (D : Arr K) :
    Clean (pin t D F) := by
  have h₀ : Regular (0:Vec R) := ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  intro u E
  unfold pin
  split_ifs
  · exact ⟨hf,ht⟩
  all_goals exact ⟨h₀,map_zero _⟩

omit [CommRing R] in
lemma pin_norm (ht : t < n) (D : Arr K) (F : Vec R) :
    normN n (pin t D F)^2 = volume K t * ‖F‖^2 := by
  rw [normN_sq,pairN_self,sum_eq_single_of_mem t (mem_range.mpr ht)]
  · congr 1
    rw [sum_eq_single_of_mem D (mem_univ _)]
    · simp [pin]
    exact fun u _ hn => by simp [pin,hn]
  exact fun u _ hn => by simp [pin,hn]

omit [Fintype R] in
lemma pin_at (t s : ℕ) (D : Arr K) (F : Vec R) (H : K[X]) :
    move π H (pin t D F) s 1 =
      volume K t • hecke π (t+drift s t H) (drift s t H) s 0 H D F := by
  rw [(pin_stops t D F).truncate π,sum_eq_single_of_mem t (mem_range.mpr (Nat.lt_succ_self _))]
  · congr 1
    rw [hecke,framed,sum_filter]
    refine sum_congr rfl fun B _ => ?_
    simp only [pin,mul_one,↓reduceIte,face]
    split <;> simp
  exact fun u _ hn => by simp [along,pin,hn]

omit [CommRing R] in
lemma normN_eval (F : HeckeFamily K R) (hs : s < n) (D : Arr K) :
    volume K s * ‖F s D‖^2 ≤ normN n F ^ 2 := by
  rw [normN_sq,pairN_self]
  apply le_trans _ (single_le_sum (f := fun u => volume K u * ∑ E, ‖F u E‖^2)
    (fun u _ => mul_nonneg (volume_pos K _).le (sum_nonneg fun _ _ => sq_nonneg _))
    (mem_range.mpr hs))
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun E => ‖F s E‖^2) (fun _ _ => sq_nonneg _) (mem_univ D))
    (volume_pos K _).le

end DSWBlock.Plane

end

end zPinned
