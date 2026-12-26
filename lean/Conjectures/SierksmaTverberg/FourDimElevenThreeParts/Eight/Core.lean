import Conjectures.SierksmaTverberg.FourDimElevenThreeParts.Geometry.FourDimTwelve
import Mathlib.LinearAlgebra.Matrix.Rank

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom
open SignedTV

/-- Balanced integer tests whose sign changes under reflection. -/
def OddTest {I : Type} (F : (I → K) → ℤ) : Prop :=
  (∀ q i, ∑ c : K, F (Function.update q i c) = 0) ∧ ∀ q, F (-q) = -F q

/-- The signed tensor identity before projecting away any pair of labels. -/
def OddLaw {J C : Type} [Fintype C] (s : C → ℤ) (v : C → J → K) : Prop :=
  ∀ F : (J → K) → ℤ, OddTest F →
    ∑ j, s j * (∑ t : K, F (fun i => v j i + t)) = 0

lemma oddLaw_of_generic {P : Map11} (hp : Generic P) : OddLaw (signs P) (rep P) := by
  intro F hF
  let u : Word → ℤ := fun q => mass P q * (∑ t : K, F (fun i => q i + t))
  have hu (q : Word) (c : K) : u (fun i => q i + c) = u q := by
    unfold u mass
    rw [wt_shift]
    congr 1
    simp only [add_assoc]
    exact Equiv.sum_comp (Equiv.addLeft c) (fun t => F (fun i => q i + t))
  have hn (q : Word) : u (-q) = u q := by
    have he : (∑ t : K, F (fun i => (-q) i + t)) = -(∑ t : K, F (fun i => q i + t)) := by
      rw [← Equiv.sum_comp (Equiv.neg K) (fun t => F (fun i => (-q) i + t)),
          ← sum_neg_distrib]
      refine sum_congr rfl fun t _ => ?_
      rw [← hF.2]
      congr 1
      funext i
      simp [add_comm]
    simp only [u, mass_neg, he, neg_mul_neg]
  have hz (q : Word) (hf : ¬ SignedTV.feasible (cloud P q)) : u q = 0 := by
    simp [u,mass_eq,hf]
  have h : ∑ q, u q = 0 := by
    simp only [u,Finset.mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro t _
    apply balanced_int hp
    intro q i
    rw [← Equiv.sum_comp (Equiv.addRight t).symm
      (fun c => F (fun k => Function.update q i c k + t))]
    refine Eq.trans ?_ (hF.1 (fun k => q k + t) i)
    refine sum_congr rfl fun c _ => ?_
    congr 1
    funext k
    by_cases hk : k = i
    · simp [hk]
    simp [hk]
  rw [unroot u hu none,regroup hp u hn hz] at h
  change ∑ F : ↥(pool P), u (rep P F) = 0
  omega

namespace Pairing

variable {I J C : Type} [Fintype C]

variable (e : Pairing I J)

def centered (q : J → K) (i : I) : K := q (e.rest i) + (q e.fst + q e.snd)

def inactive (v : C → J → K) := univ.filter fun j => v j e.fst = v j e.snd

lemma card_inactive (v : C → J → K) :
    (e.inactive v).card = Fintype.card C - (e.active v).card := by
  have h := card_filter_add_card_filter_not
    (s := (univ : Finset C)) (p := fun j => v j e.fst = v j e.snd)
  rw [card_univ] at h
  exact Nat.eq_sub_of_add_eq h

end Pairing
end ElevenGeom
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom

/-- A matrix assembled from at most one outer product per index. -/
def dyadicSum {A B C R : Type} [Field R] (T : Finset C) (U : C → A → R)
    (V : C → B → R) : Matrix A B R :=
  Matrix.of fun a b => ∑ j ∈ T, U j a * V j b

lemma dyadicSum_rank {A B C R : Type} [Fintype B] [Field R]
    (T : Finset C) (U : C → A → R) (V : C → B → R) :
    (dyadicSum T U V).rank ≤ T.card := by
  let X : Matrix A (↥T) R := Matrix.of fun a j => U j.val a
  let Y : Matrix (↥T) B R := Matrix.of fun j b => V j.val b
  have he : dyadicSum T U V = X * Y := by
    ext a b
    simp only [dyadicSum,X,Y,Matrix.mul_apply,Matrix.of_apply]
    exact (sum_coe_sort T (fun j => U j a * V j b)).symm
  rw [he,← Fintype.card_coe T]
  exact (Matrix.rank_mul_le_left X Y).trans X.rank_le_card_width

end ElevenGeom
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom

variable {I J C T : Type}

def moved (q : I → K) (t : K) (i : I) := q i + t

end ElevenGeom
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom

variable {I J C T D : Type} [Fintype I] [Fintype J] [Fintype C] [Fintype T] [Fintype D]

namespace Pairing

variable (e : Pairing I J) {s : C → ℤ} {v : C → J → K}

/-- Each stored nine-label partition may be relabeled independently. -/
def orientedAs (v : C → J → K) (f : T ≃ ↥(e.active v)) (g : T → I → K) : Prop :=
  ∀ j, ∃ a b : K, a ≠ 0 ∧ ∀ i, e.column v (f j) i = a * g j i + b

end Pairing
end ElevenGeom
end

open Finset
open scoped Matrix Classical
noncomputable section
namespace ElevenGeom

variable {A B S R : Type} [Fintype A] [Fintype B] [Fintype S] [Field R]

def stack (P Q : Matrix S B R) : Matrix (S ⊕ S) B R := Matrix.of (Sum.elim P Q)

omit [Fintype S] in
lemma stack_mul {D : Type} (P Q : Matrix S B R) (W : Matrix B D R) :
    stack P Q * W = stack (P * W) (Q * W) := by
  ext i j
  cases i <;> rfl

omit [Fintype A] [Fintype B] in
lemma mul_stack (X Y : Matrix A S R) (P Q : Matrix S B R) :
    Matrix.fromBlocks X 0 0 Y * stack P Q = stack (X * P) (Y * Q) := by
  ext i j
  cases i <;> simp [Matrix.mul_apply,Fintype.sum_sum_type,stack] <;> rfl

lemma diagonal_full (X Y : Matrix A S R)
    (hx : X.rank = Fintype.card A) (hy : Y.rank = Fintype.card A) :
    (Matrix.fromBlocks X 0 0 Y).rank = Fintype.card (A ⊕ A) := by
  apply Matrix.mulVec_surjective_iff_rank_eq_card.mp
  intro u
  obtain ⟨x,h₁⟩ := Matrix.mulVec_surjective_iff_rank_eq_card.mpr hx (u ∘ Sum.inl)
  obtain ⟨y,h₂⟩ := Matrix.mulVec_surjective_iff_rank_eq_card.mpr hy (u ∘ Sum.inr)
  refine ⟨Sum.elim x y,?_⟩
  rw [Matrix.fromBlocks_mulVec]
  change X *ᵥ x + (0 : Matrix A S R) *ᵥ y ⊕ᵥ
    ((0 : Matrix A S R) *ᵥ x + Y *ᵥ y) = u
  simp only [h₁,h₂,Matrix.zero_mulVec,add_zero,zero_add]
  funext i
  cases i <;> rfl

/-- Sylvester's rank inequality with two reflected, complementary sets of columns. -/
theorem complementary_rank (X Y : Matrix A S R) (P Q : Matrix S B R)
    (hx : X.rank = Fintype.card A) (hy : Y.rank = Fintype.card A)
    (hz : X * P + Y * Q = 0) :
    2 * Fintype.card A + (stack P Q).rank ≤ (X * P).rank + 2 * Fintype.card S := by
  have h := Matrix.rank_mul_ge (Matrix.fromBlocks X 0 0 Y) (stack P Q)
  have he : Y * Q = -(X * P) := by exact (neg_eq_of_add_eq_zero_right hz).symm
  have hf : stack (X * P) (Y * Q) =
      stack (1 : Matrix A A R) (-(1 : Matrix A A R)) * (X * P) := by
    rw [stack_mul,he,Matrix.one_mul,Matrix.neg_mul,Matrix.one_mul]
  rw [diagonal_full X Y hx hy,mul_stack,hf,Fintype.card_sum,Fintype.card_sum] at h
  have hi := Matrix.rank_mul_le_right
    (stack (1 : Matrix A A R) (-(1 : Matrix A A R))) (X * P)
  omega

omit [Fintype S] in
lemma rank_full_of_kernel (P : Matrix S B R)
    (h : ∀ u : B → R, P *ᵥ u = 0 → u = 0) : P.rank = Fintype.card B := by
  have hi : Function.Injective P.mulVecLin := by
    intro u v he
    apply sub_eq_zero.mp
    apply h
    rw [Matrix.mulVec_sub,sub_eq_zero]
    exact he
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hi,Module.finrank_pi]

lemma row_full_of_kernel (X : Matrix A S R)
    (h : ∀ u : A → R, (∀ j, dotProduct u (X.col j) = 0) → u = 0) :
    X.rank = Fintype.card A := by
  rw [← Matrix.rank_transpose]
  apply rank_full_of_kernel
  intro u hu
  apply h u
  intro j
  rw [dotProduct_comm]
  exact congrFun hu j

end ElevenGeom
end

open Finset
open scoped Matrix Classical
noncomputable section
namespace ElevenGeom

variable {I J C : Type}

def FiberZero (F : (I → K) → ℤ) : Prop :=
  ∀ q i, ∑ c : K, F (Function.update q i c) = 0

def altern (F : (I → K) → ℤ) (x : I → K) : ℤ := F x - F (-x)

lemma FiberZero.altern {F : (I → K) → ℤ} (hF : FiberZero F) : OddTest (altern F) := by
  constructor
  · intro q i
    simp only [ElevenGeom.altern,sum_sub_distrib,hF q i]
    rw [← Equiv.sum_comp (Equiv.neg K) (fun c => F (-Function.update q i c))]
    refine sub_eq_zero.mpr ((hF (-q) i).symm.trans ?_)
    refine sum_congr rfl fun c _ => ?_
    congr 1
    funext k
    by_cases h : k = i
    · simp [h]
    simp [h]
  intro q
  simp [ElevenGeom.altern]

/-- Three elements of the affine orbit, with one orientation reversed. -/
def triad (x : I → K) (t : K) : I → K := if t = 0 then -x else moved x t

def orbit (F : (I → K) → ℤ) (x : I → K) : ℤ := ∑ t : K, F (moved x t)

lemma triad_sum (F : (I → K) → ℤ) (x : I → K) :
    (∑ t : K, F (triad x t)) = orbit F x - F x + F (-x) := by
  have he (t : K) : F (triad x t) =
      F (moved x t) + if t = 0 then F (-x) - F x else 0 := by
    by_cases ht : t = 0
    · subst t
      simp [triad,show moved x 0 = x by funext i; simp [moved]]
    simp [triad,ht]
  simp only [he,sum_add_distrib,orbit]
  simp
  ring

lemma orbit_move (F : (I → K) → ℤ) (x : I → K) (c : K) :
    orbit F (moved x c) = orbit F x := by
  unfold orbit moved
  simp only [add_assoc]
  exact Equiv.sum_comp (Equiv.addLeft c) (fun t => F (fun i => x i + t))

namespace Pairing

def crossWeight (a b : K) : ℤ :=
  (if a+b = 0 then 1 else 0) - (if a-b = 1 then 1 else 0)

lemma crossWeight_left (b : K) : ∑ a, crossWeight a b = 0 := by revert b; decide
lemma crossWeight_right (a : K) : ∑ b, crossWeight a b = 0 := by revert a; decide
lemma crossWeight_move (a b t : K) :
    crossWeight (a+t) (b+t) = (if t = a+b then 1 else 0) - (if a-b = 1 then 1 else 0) := by
  revert a b t
  decide

variable (e : Pairing I J)

def crossLift (F : (I → K) → ℤ) (q : J → K) :=
  crossWeight (q e.fst) (q e.snd) * F (q ∘ e.rest)

lemma crossLift_zero [Fintype I] [Fintype J] {F : (I → K) → ℤ} (hF : FiberZero F) :
    FiberZero (e.crossLift F) := by
  intro q j
  have left (c : K) : Function.update q e.fst c ∘ e.rest = q ∘ e.rest := by
    funext i
    exact Function.update_of_ne (e.outFst i).symm c q
  have right (c : K) : Function.update q e.snd c ∘ e.rest = q ∘ e.rest := by
    funext i
    exact Function.update_of_ne (e.outSnd i).symm c q
  have middle (c : K) (i : I) :
      Function.update q (e.rest i) c ∘ e.rest = Function.update (q ∘ e.rest) i c := by
    funext k
    by_cases hk : k = i
    · simp [hk]
    simp [hk,e.inj.ne hk]
  obtain ⟨_|(_|i),rfl⟩ := e.pull.surjective j
  · change ∑ c : K, e.crossLift F (Function.update q e.fst c) = 0
    simp only [crossLift,left,Function.update_self,Function.update_of_ne e.ne.symm,
      ← Finset.sum_mul,crossWeight_left,zero_mul]
  · change ∑ c : K, e.crossLift F (Function.update q e.snd c) = 0
    simp only [crossLift,right,Function.update_self,Function.update_of_ne e.ne,
      ← Finset.sum_mul,crossWeight_right,zero_mul]
  change ∑ c : K, e.crossLift F (Function.update q (e.rest i) c) = 0
  simp only [crossLift,middle,Function.update_of_ne (e.outFst i),
    Function.update_of_ne (e.outSnd i),← Finset.mul_sum,hF _ i,mul_zero]

lemma orbit_crossLift (F : (I → K) → ℤ) (q : J → K) :
    orbit (e.crossLift F) q = F (e.centered q) -
      (if q e.fst - q e.snd = 1 then orbit F (e.centered q) else 0) := by
  have he : e.centered q = moved (q ∘ e.rest) (q e.fst + q e.snd) := rfl
  rw [he,orbit_move]
  by_cases h : q e.fst - q e.snd = 1 <;>
    simp [orbit,moved,crossLift,crossWeight_move,h,sub_mul,sum_sub_distrib,ite_mul,
      Function.comp_def] <;> rfl

lemma orbit_altern (F : (I → K) → ℤ) (q : I → K) :
    orbit (altern F) q = orbit F q - orbit F (-q) := by
  simp only [orbit,altern,sum_sub_distrib]
  rw [← Equiv.sum_comp (Equiv.neg K) (fun t => F (moved (-q) t))]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  congr 1
  funext i
  simp [moved,add_comm]

def orient (q : J → K) (i : I) : K := (q e.fst - q e.snd) * e.centered q i

lemma centered_neg (q : J → K) : e.centered (-q) = -e.centered q := by
  funext i
  simp [centered]
  ring

lemma orbit_inactive (F : (I → K) → ℤ) {q : J → K} (hq : q e.fst = q e.snd) :
    orbit (altern (e.crossLift F)) q = altern F (e.centered q) := by
  rw [orbit_altern,e.orbit_crossLift,e.orbit_crossLift,e.centered_neg]
  simp [hq,altern]

lemma orbit_active (F : (I → K) → ℤ) {q : J → K} (hq : q e.fst ≠ q e.snd) :
    orbit (altern (e.crossLift F)) q =
      -digit (q e.fst - q e.snd) * ∑ t : K, F (triad (e.orient q) t) := by
  rw [orbit_altern,e.orbit_crossLift,e.orbit_crossLift,e.centered_neg,
    Pi.neg_apply,Pi.neg_apply,show -q e.fst - -q e.snd = -(q e.fst - q e.snd) by ring,
    triad_sum]
  rcases field3 (q e.fst - q e.snd) with hd|hd|hd
  · exact (hq (sub_eq_zero.mp hd)).elim
  · have he : e.orient q = e.centered q := by funext i; simp [orient,hd]
    rw [he,hd]
    simp only [show digit 1 = 1 by decide,ite_true,eq_self,
      ite_eq_right (show (-1:K) ≠ 1 by decide)]
    ring
  have he : e.orient q = -e.centered q := by funext i; simp [orient,hd]
  rw [he,hd]
  simp only [show digit (-1) = -1 by decide,neg_neg,ite_true,eq_self,
    ite_eq_right (show (-1:K) ≠ 1 by decide)]
  ring

variable [Fintype C] [Fintype I] [Fintype J] {v : C → J → K} {s : C → ℤ}

theorem orbit_eq (hl : OddLaw s v) {F : (I → K) → ℤ} (hF : FiberZero F) :
    (∑ j : ↥(e.active v), ∑ t : K,
      e.coeff s v j * F (triad (e.orient (v j.val)) t)) =
      ∑ j ∈ e.inactive v, s j * altern F (e.centered (v j)) := by
  have h := hl _ (e.crossLift_zero hF).altern
  change ∑ j, s j * orbit (altern (e.crossLift F)) (v j) = 0 at h
  rw [← sum_filter_add_sum_filter_not (s := (univ : Finset C))
      (p := fun j => v j e.fst = v j e.snd)] at h
  unfold coeff
  rw [sum_coe_sort (e.active v) (fun j => ∑ t : K,
    s j * digit (v j e.fst - v j e.snd) * F (triad (e.orient (v j)) t))]
  refine Eq.trans ?_ ((neg_eq_of_add_eq_zero_left h).trans ?_)
  · rw [← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [e.orbit_active F (mem_filter.mp hj).2,← Finset.mul_sum]
    ring
  refine sum_congr rfl fun j hj => ?_
  rw [e.orbit_inactive F (mem_filter.mp hj).2]

end Pairing
end ElevenGeom
end

open Finset
open scoped Matrix Classical
noncomputable section
namespace ElevenGeom

variable {I A B R S T D : Type} [Field R]

/-- The left and right evaluations can be taken in any field.  They only
need to factor a balanced integral test on the unprojected labels. -/
structure SplitTests (I A B R : Type) [Field R] where
  left : (I → K) → A → R
  right : (I → K) → B → R
  integral : ∀ a b, ∃ F : (I → K) → ℤ, FiberZero F ∧
    ∀ q, (F q : R) = left q a * right q b

namespace SplitTests

variable (p : SplitTests I A B R)

def leftMatrix (u : S → I → K) : Matrix A S R := Matrix.of fun a j => p.left (u j) a

def rightMatrix (u : S → I → K) (s : S → ℤ) : Matrix S B R :=
  Matrix.of fun j b => (s j : R) * p.right (u j) b

def tailMatrix [Fintype D] (v : D → I → K) (s : D → ℤ) : Matrix A B R :=
  Matrix.of fun a b => ∑ j, (s j : R) *
    (p.left (v j) a * p.right (v j) b - p.left (-(v j)) a * p.right (-(v j)) b)

lemma tail_rank [Fintype D] [Fintype B] (v : D → I → K) (s : D → ℤ) :
    (p.tailMatrix v s).rank ≤ 2 * Fintype.card D := by
  let f : D ⊕ D → A → R :=
    Sum.elim (fun j a => (s j : R) * p.left (v j) a) (fun j a => -(s j : R) * p.left (-v j) a)
  let g : D ⊕ D → B → R := Sum.elim (fun j => p.right (v j)) (fun j => p.right (-v j))
  have he : p.tailMatrix v s = dyadicSum univ f g := by
    ext a b
    simp only [tailMatrix,dyadicSum,Matrix.of_apply,Fintype.sum_sum_type,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    change (s j : R) * _ = (s j : R) * p.left (v j) a * p.right (v j) b +
      -(s j : R) * p.left (-v j) a * p.right (-v j) b
    ring
  rw [he]
  simpa [two_mul] using dyadicSum_rank univ f g

end SplitTests

namespace Pairing

variable {J C : Type} [Fintype I] [Fintype J] [Fintype C]
  (e : Pairing I J) {s : C → ℤ} {v : C → J → K}

def triple (v : C → J → K) (j : ↥(e.active v) × K) : I → K :=
  triad (e.orient (v j.1.val)) j.2

def weights (s : C → ℤ) (v : C → J → K) (j : ↥(e.active v) × K) : ℤ :=
  e.coeff s v j.1

def tails (v : C → J → K) (j : ↥(e.inactive v)) : I → K := e.centered (v j.val)

theorem triple_mul (p : SplitTests I A B R) (hl : OddLaw s v) :
    p.leftMatrix (e.triple v) * p.rightMatrix (e.triple v) (e.weights s v) =
      p.tailMatrix (e.tails v) (fun j => s j.val) := by
  ext a b
  obtain ⟨F,hF,hp⟩ := p.integral a b
  have h := congrArg (Int.cast (R := R)) (e.orbit_eq hl hF)
  simp only [Int.cast_sum,Int.cast_mul,altern,Int.cast_sub,hp] at h
  simp only [SplitTests.leftMatrix,SplitTests.rightMatrix,SplitTests.tailMatrix,
    Matrix.mul_apply,Matrix.of_apply,Fintype.sum_prod_type]
  refine Eq.trans ?_ (h.trans ?_)
  · refine sum_congr rfl fun j _ => sum_congr rfl fun t _ => ?_
    exact mul_left_comm _ _ _
  rw [← sum_coe_sort (e.inactive v)]
  rfl

omit [Fintype I] in
lemma flip_test (F : (I → K) → ℤ) (hF : FiberZero F) :
    FiberZero (fun q => F (-q)) := by
  intro q i
  rw [← Equiv.sum_comp (Equiv.neg K) (fun c => F (-Function.update q i c))]
  refine Eq.trans ?_ (hF (-q) i)
  refine sum_congr rfl fun c _ => ?_
  congr 1
  funext k
  by_cases h : k = i
  · simp [h]
  simp [h]

def flipTests (p : SplitTests I A B R) : SplitTests I A B R where
  left q := p.left (-q)
  right q := p.right (-q)
  integral a b := by
    obtain ⟨F,hF,hp⟩ := p.integral a b
    exact ⟨fun q => F (-q),flip_test F hF,fun q => hp (-q)⟩

theorem triple_cancel (p : SplitTests I A B R) (hl : OddLaw s v) :
    p.leftMatrix (e.triple v) * p.rightMatrix (e.triple v) (e.weights s v) +
    p.leftMatrix (-(e.triple v)) * p.rightMatrix (-(e.triple v)) (e.weights s v) = 0 := by
  change _ + (flipTests p).leftMatrix (e.triple v) *
    (flipTests p).rightMatrix (e.triple v) (e.weights s v) = 0
  rw [e.triple_mul p hl,e.triple_mul (flipTests p) hl]
  ext a b
  simp only [Matrix.add_apply,Matrix.zero_apply,SplitTests.tailMatrix,Matrix.of_apply,
    flipTests,neg_neg,← sum_add_distrib]
  refine sum_eq_zero fun j _ => ?_
  ring

theorem triple_rank_bound [Fintype A] [Fintype B] (p : SplitTests I A B R)
    (hl : OddLaw s v)
    (h₁ : (p.leftMatrix (e.triple v)).rank = Fintype.card A)
    (h₂ : (p.leftMatrix (-(e.triple v))).rank = Fintype.card A) :
    2 * Fintype.card A +
      (stack (p.rightMatrix (e.triple v) (e.weights s v))
        (p.rightMatrix (-(e.triple v)) (e.weights s v))).rank ≤
      2 * (e.inactive v).card + 6 * (e.active v).card := by
  have hr := complementary_rank _ _ _ _ h₁ h₂ (e.triple_cancel p hl)
  rw [e.triple_mul p hl,Fintype.card_prod,Fintype.card_coe,show Fintype.card K = 3 by decide] at hr
  have hs := p.tail_rank (e.tails v) (fun j => s j.val)
  rw [Fintype.card_coe] at hs
  omega

end Pairing
end ElevenGeom
end

open Finset
open scoped Matrix Classical
noncomputable section
namespace ElevenGeom

variable {I J A B R T C : Type} [Field R] [Fintype A] [Fintype B]

def recolor (x : I → K) (a b : K) (i : I) : K := a * x i + b

lemma triad_cover (x : I → K) {a b : K} (ha : a ≠ 0) :
    ∃ t, recolor x a b = triad x t ∨ recolor x a b = -(triad x t) := by
  rcases field3 a with rfl|rfl|rfl
  · contradiction
  · by_cases hb : b = 0
    · refine ⟨0,Or.inr ?_⟩
      funext i
      simp [triad,hb,recolor]
    refine ⟨b,Or.inl ?_⟩
    funext i
    simp [triad,hb,recolor,moved]
  by_cases hb : b = 0
  · refine ⟨0,Or.inl ?_⟩
    funext i
    simp [triad,hb,recolor]
  refine ⟨-b,Or.inr ?_⟩
  funext i
  simp [triad,hb,recolor,moved,add_comm]

lemma triad_neg (x : I → K) (t : K) : triad (-x) t = -triad x (-t) := by
  by_cases ht : t = 0
  · simp [triad,ht]
  funext i
  simp [triad,ht,moved,add_comm]

lemma recolor_cover (x g : I → K) {a b : K} (ha : a ≠ 0) (h : x = recolor g a b)
    {c d : K} (hc : c ≠ 0) :
    ∃ t, recolor g c d = triad x t ∨ recolor g c d = -(triad x t) := by
  have he : recolor g c d = recolor x (c/a) (d - c/a * b) := by
    rw [h]
    funext i
    simp only [recolor,mul_add,← mul_assoc,div_mul_cancel₀ _ ha]
    ring
  rw [he]
  exact triad_cover x (div_ne_zero hc ha)

namespace SplitTests

variable (p : SplitTests I A B R)

/-- The whole affine orbit separates vectors on the larger side. -/
def separates (g : T → I → K) : Prop :=
  ∀ u : B → R, (∀ j a b, a ≠ 0 → dotProduct (p.right (recolor (g j) a b)) u = 0) → u = 0

def reflects : Prop :=
  ∃ σ : Equiv.Perm A, ∀ x a, p.left (-x) a = p.left x (σ a)

def hasWitness (x : T → I → K) : Prop :=
  ∃ u : A → R, u ≠ 0 ∧ ∀ j t, dotProduct u (p.left (triad (x j) t)) = 0

omit [Fintype B] in
lemma hasWitness_neg {x : T → I → K} (hf : p.reflects) (h : p.hasWitness x) :
    p.hasWitness (-x) := by
  obtain ⟨σ,hσ⟩ := hf
  obtain ⟨u,hu,heu⟩ := h
  refine ⟨u ∘ σ,?_,?_⟩
  · intro he
    apply hu
    funext i
    obtain ⟨k,rfl⟩ := σ.surjective i
    exact congrFun he k
  intro j t
  simp only [Pi.neg_apply,triad_neg,dotProduct,hσ,Function.comp_apply]
  exact (Equiv.sum_comp σ (fun a => u a * p.left (triad (x j) (-t)) a)).trans (heu j (-t))

end SplitTests

namespace Pairing

variable [Fintype I] [Fintype J] [Fintype C] (e : Pairing I J)
  {s : C → ℤ} {v : C → J → K} {g : T → I → K} {f : T ≃ ↥(e.active v)}

def directions (v : C → J → K) (f : T ≃ ↥(e.active v)) (j : T) : I → K :=
  e.orient (v (f j).val)

omit [Fintype I] [Fintype J] in
lemma directions_shape (hg : e.orientedAs v f g) (j : T) :
    ∃ a b : K, a ≠ 0 ∧ e.directions v f j = recolor (g j) a b := by
  obtain ⟨a,b,ha,hq⟩ := hg j
  let q := v (f j).val
  let d := q e.fst - q e.snd
  have hd : d ≠ 0 := sub_ne_zero.mpr (mem_filter.mp (f j).property).2
  refine ⟨d*a,d * (b + (q e.fst + q e.snd)),mul_ne_zero hd ha,?_⟩
  funext i
  change d * (e.column v (f j) i + (q e.fst + q e.snd)) = _
  rw [hq]
  unfold recolor
  ring

omit [Fintype A] in
lemma orbit_rank_full (p : SplitTests I A B R) (hg : e.orientedAs v f g)
    (hs : ∀ j, s j = 1 ∨ s j = -1) (hP : p.separates g) :
    (stack (p.rightMatrix (e.triple v) (e.weights s v))
      (p.rightMatrix (-(e.triple v)) (e.weights s v))).rank = Fintype.card B := by
  apply rank_full_of_kernel
  intro u hu
  apply hP
  intro j c d hc
  obtain ⟨a,b,ha,he⟩ := e.directions_shape hg j
  obtain ⟨t,ht⟩ := recolor_cover _ _ ha he (b := b) (d := d) hc
  let k := (f j,t)
  have hw : (e.weights s v k : R) ≠ 0 := by
    rcases e.units s v hs (f j) with h|h <;> simp [weights,k,h]
  rcases ht with h|h
  · rw [h]
    apply (mul_eq_zero.mp (show (e.weights s v k : R) *
      dotProduct (p.right (triad (e.directions v f j) t)) u = 0 from ?_)).resolve_left hw
    rw [dotProduct,Finset.mul_sum]
    simp only [← mul_assoc]
    exact congrFun hu (Sum.inl k)
  rw [h]
  apply (mul_eq_zero.mp (show (e.weights s v k : R) *
    dotProduct (p.right (-triad (e.directions v f j) t)) u = 0 from ?_)).resolve_left hw
  rw [dotProduct,Finset.mul_sum]
  simp only [← mul_assoc]
  exact congrFun hu (Sum.inr k)

theorem orbit_witness (p : SplitTests I A B R) (hl : OddLaw s v)
    (hg : e.orientedAs v f g) (hs : ∀ j, s j = 1 ∨ s j = -1)
    (hP : p.separates g) (hf : p.reflects)
    (hc : 2 * (e.inactive v).card + 6 * (e.active v).card <
      2 * Fintype.card A + Fintype.card B) :
    p.hasWitness (e.directions v f) := by
  by_contra h
  unfold SplitTests.hasWitness at h
  push Not at h
  have h₁ : (p.leftMatrix (e.triple v)).rank = Fintype.card A := by
    apply row_full_of_kernel
    intro u hu
    by_contra hn
    obtain ⟨j,t,hjt⟩ := h u hn
    exact hjt (hu (f j,t))
  obtain ⟨σ,hσ⟩ := hf
  have he : p.leftMatrix (-(e.triple v)) =
      (p.leftMatrix (e.triple v)).reindex σ.symm (Equiv.refl _) := by
    ext a j
    simp [SplitTests.leftMatrix,hσ]
  have h₂ : (p.leftMatrix (-(e.triple v))).rank = Fintype.card A := by
    rw [he,Matrix.rank_reindex,h₁]
  have hr := e.triple_rank_bound p hl h₁ h₂
  rw [e.orbit_rank_full p hg hs hP] at hr
  exact not_le.mpr hc hr

end Pairing
end ElevenGeom
end

open Finset
open scoped Matrix Classical
noncomputable section
namespace ElevenGeom

/-- The redundant integral color vectors are (-1,-1), (1,0), (0,1). -/
def trine (c : K) (b : Bool) : ℤ :=
  if c = 0 then -1 else if c = (if b then -1 else 1) then 1 else 0

lemma trine_balanced (b : Bool) : ∑ c, trine c b = 0 := by revert b; decide
lemma trine_neg (c : K) (b : Bool) : trine (-c) b = trine c (!b) := by revert c b; decide

variable {L M I R : Type} [Fintype L] [Fintype M] [Fintype I]

def coordinates (q : L → K) (a : L → Bool) : ℤ := ∏ i, trine (q i) (a i)

lemma coordinates_zero (a : I → Bool) :
    FiberZero (fun q => coordinates q a) := by
  intro q i
  let d := ∏ k ∈ univ.erase i, trine (q k) (a k)
  have h (c : K) : coordinates (Function.update q i c) a = trine c (a i) * d := by
    rw [coordinates,← mul_prod_erase _ _ (mem_univ i),Function.update_self]
    exact congrArg (trine c (a i) * ·) (prod_congr rfl fun k hk => by
      rw [Function.update_of_ne (mem_erase.mp hk).1])
  simp only [h,← Finset.sum_mul,trine_balanced,zero_mul]

def trineTests (R : Type) [Field R] (e : L ⊕ M ≃ I) :
    SplitTests I (L → Bool) (M → Bool) R where
  left q a := (coordinates (q ∘ e ∘ Sum.inl) a : R)
  right q b := (coordinates (q ∘ e ∘ Sum.inr) b : R)
  integral a b := by
    let d : I → Bool := Sum.elim a b ∘ e.symm
    refine ⟨fun q => coordinates q d,coordinates_zero d,?_⟩
    intro q
    simp only [coordinates]
    rw [← Equiv.prod_comp e,Fintype.prod_sum_type,Int.cast_mul]
    simp only [d,Function.comp_apply,Equiv.symm_apply_apply]
    rfl

lemma trineTests_reflects (R : Type) [Field R] (e : L ⊕ M ≃ I) :
    (trineTests R e).reflects := by
  let f : Equiv.Perm (L → Bool) :=
    ⟨fun a i => !(a i),fun a i => !(a i),fun a => by ext; simp,fun a => by ext; simp⟩
  refine ⟨f,?_⟩
  intro q a
  simp only [trineTests,coordinates,Function.comp_apply,Pi.neg_apply,trine_neg]
  rfl

end ElevenGeom
end

open Finset
open scoped Matrix Classical
noncomputable section
namespace ElevenGeom

abbrev Bit := ZMod 2

variable {I J T C D : Type} [Fintype T] [Fintype D]

/-- Reduction modulo two removes every choice of signs. -/
def OrbitLaw (x : T → I → K) (y : D → I → K) : Prop :=
  ∀ F : (I → K) → ℤ, FiberZero F →
    (∑ j, ∑ t, (F (triad (x j) t) : Bit)) =
    ∑ j, ((F (y j) : Bit) + (F (-y j) : Bit))

theorem OrbitLaw.reflect [Fintype I] {x : T → I → K} {y : D → I → K} (h : OrbitLaw x y) :
    OrbitLaw (-x) y := by
  intro F hF
  refine Eq.trans ?_ ((h _ (Pairing.flip_test F hF)).trans ?_)
  · refine sum_congr rfl fun j _ => ?_
    simp only [Pi.neg_apply,triad_neg]
    exact Equiv.sum_comp (Equiv.neg K) (fun t => (F (-triad (x j) t) : Bit))
  refine sum_congr rfl fun j _ => ?_
  rw [neg_neg,add_comm]

lemma bit_unit {z : ℤ} (hz : z = 1 ∨ z = -1) : (z : Bit) = 1 := by
  rcases hz with rfl|rfl <;> decide

namespace Pairing

variable [Fintype I] [Fintype J] [Fintype C] (e : Pairing I J)
  {s : C → ℤ} {v : C → J → K} {g : T → I → K} {f : T ≃ ↥(e.active v)}

theorem binary_law (hl : OddLaw s v) (hs : ∀ j, s j = 1 ∨ s j = -1)
    (f : T ≃ ↥(e.active v)) : OrbitLaw (e.directions v f) (e.tails v) := by
  intro F hF
  have h := congrArg (Int.cast (R := Bit)) (e.orbit_eq hl hF)
  simp only [Int.cast_sum,Int.cast_mul,altern,Int.cast_add,Int.cast_neg,fun j => bit_unit (hs j),
    fun j => bit_unit (e.units s v hs j),one_mul,sub_eq_add_neg,
    show ∀ z : Bit, -z = z by decide] at h
  rw [← Equiv.sum_comp f,← sum_coe_sort (e.inactive v)] at h
  exact h

/-- All the four-label tests and the equations for the remaining columns use
the very same eight orientations, after fixing the orientation of one column. -/
theorem eight_binary (hl : OddLaw s v) (hs : ∀ j, s j = 1 ∨ s j = -1)
    (hg : e.orientedAs v f g)
    (hsize : Fintype.card C ≤ 15) (hL : (e.active v).card = 8) (r : T) :
    ∃ a b : T → K, a r = 1 ∧ (∀ j, a j ≠ 0) ∧
      OrbitLaw (fun j => recolor (g j) (a j) (b j)) (e.tails v) ∧
      ∀ u : Fin 4 ⊕ Fin 5 ≃ I, (trineTests Bit u).separates g →
        (trineTests Bit u).hasWitness (fun j => recolor (g j) (a j) (b j)) := by
  choose a b ha he using e.directions_shape hg
  let d := a r
  have hd : d ≠ 0 := ha r
  have hh : (fun j => recolor (g j) (d*a j) (d*b j)) =
      fun j i => d * e.directions v f j i := by
    funext j i
    rw [he j]
    simp only [recolor]
    ring
  refine ⟨fun j => d*a j,fun j => d*b j,sq1 hd,fun j => mul_ne_zero hd (ha j),?_,?_⟩
  · rw [hh]
    have hw := e.binary_law hl hs f
    rcases field3 d with h|h|h
    · contradiction
    · simpa only [h,one_mul] using hw
    simp only [h,neg_one_mul]
    exact hw.reflect
  intro u hu
  have hb : 2 * (e.inactive v).card + 6 * (e.active v).card <
      2 * Fintype.card (Fin 4 → Bool) + Fintype.card (Fin 5 → Bool) := by
    rw [e.card_inactive,hL]
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    omega
  have hw := e.orbit_witness (trineTests Bit u) hl hg hs hu (trineTests_reflects _ _) hb
  rw [hh]
  rcases field3 d with h|h|h
  · contradiction
  · simpa only [h,one_mul] using hw
  simp only [h,neg_one_mul]
  exact SplitTests.hasWitness_neg _ (trineTests_reflects _ _) hw

end Pairing

def twice (y : D → I → K) : D ⊕ D → I → K := Sum.elim y (-y)

end ElevenGeom
end

open Finset
open scoped Matrix Classical
noncomputable section
namespace ElevenGeom

variable {A B M N R : Type} [Field R] [Fintype A] [Fintype B] [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]

lemma pivot_bound {Z : Matrix A B R} {W : Matrix M A R} {H : Matrix B M R}
    (hp : W * Z * H = 1) : Fintype.card M ≤ Z.rank := by
  have h := (Matrix.rank_mul_le_left (W * Z) H).trans (Matrix.rank_mul_le_right W Z)
  rwa [hp,Matrix.rank_one] at h

lemma pivot_eq {X : Matrix A N R} {Y : Matrix N B R} {W : Matrix M A R}
    {H : Matrix B M R} (hp : W * (X * Y) * H = 1)
    (hn : Fintype.card N ≤ Fintype.card M) : Y * (H * W) * X = 1 := by
  have he : Fintype.card M = Fintype.card N :=
    le_antisymm ((pivot_bound hp).trans
      ((Matrix.rank_mul_le_left X Y).trans X.rank_le_card_width)) hn
  have h : (W * X) * (Y * H) = 1 := by simpa only [Matrix.mul_assoc] using hp
  have h' := (Matrix.mul_eq_one_comm_of_card_eq M N R he).mp h
  simpa only [Matrix.mul_assoc] using h'

end ElevenGeom
end

open Finset
open scoped Classical Matrix
noncomputable section
namespace ElevenGeom.Packed

/-- Bits are coefficients in the two-element field. -/
def atBit (w i : ℕ) : Bit := if w.testBit i then 1 else 0

lemma atBit_zero (i : ℕ) : atBit 0 i = 0 := by simp [atBit]
lemma atBit_xor (u v i : ℕ) : atBit (u ^^^ v) i = atBit u i + atBit v i := by
  unfold atBit
  rw [Nat.testBit_xor]
  cases u.testBit i <;> cases v.testBit i <;> decide

lemma atBit_and (u v i : ℕ) : atBit (u &&& v) i = atBit u i * atBit v i := by
  unfold atBit
  rw [Nat.testBit_and]
  cases u.testBit i <;> cases v.testBit i <;> decide

def board (n : ℕ) := (1 <<< n) - 1

lemma board_read {i n : ℕ} (hi : i < n) : (board n).testBit i = true := by
  simp [board,Nat.shiftLeft_eq,hi]

def tile (w a b c : ℕ) :=
  (a &&& board w) ||| ((b &&& board w) <<< w) ||| ((c &&& board w) <<< (w+w))

lemma tile_zero {i w : ℕ} (hi : i < w) (a b c : ℕ) :
    (tile w a b c).testBit i = a.testBit i := by
  simp [tile,Nat.testBit_shiftLeft,board_read hi,show ¬ i ≥ w by omega,
    show ¬ i ≥ w+w by omega]

lemma tile_one {i w : ℕ} (hi : i < w) (a b c : ℕ) :
    (tile w a b c).testBit (i+w) = b.testBit i := by
  have hh : (board w).testBit (i+w) = false := by simp [board,Nat.shiftLeft_eq]
  simp [tile,Nat.testBit_shiftLeft,board_read hi,hh,show ¬ i+w ≥ w+w by omega]

lemma tile_two {i w : ℕ} (hi : i < w) (a b c : ℕ) :
    (tile w a b c).testBit (i+(w+w)) = c.testBit i := by
  have hh : (board w).testBit (i+(w+w)) = false := by
    simp [board,Nat.shiftLeft_eq,show ¬i+(w+w)<w by omega]
  have hh' : (board w).testBit (i+w) = false := by simp [board,Nat.shiftLeft_eq]
  simp [tile,Nat.testBit_shiftLeft,board_read hi,hh,hh',
    show i+(w+w)-w=i+w by omega,show i+(w+w) ≥ w by omega]

def encode (r : ℕ) (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => encode r x n + x n * r^n

lemma encode_lt {n r : ℕ} {x : ℕ → ℕ} (hx : ∀ i < n, x i < r) : encode r x n < r^n := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    have hi := ih (fun i h => hx _ (by omega))
    have hb := Nat.mul_le_mul_right (r^n) (hx n (by omega))
    rw [Nat.succ_mul] at hb
    rw [encode,pow_succ']
    omega

lemma encode_pos {n r : ℕ} {x : ℕ → ℕ} (hr : 0 < r)
    {i : ℕ} (hi : i < n) (hx : 0 < x i) : 0 < encode r x n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [encode]
    by_cases h : i = n
    · subst i
      exact Nat.add_pos_right _ (Nat.mul_pos hx (pow_pos hr _))
    exact Nat.add_pos_left (ih (by omega)) _

def variableMask (r j : ℕ) (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    let w := r^n
    let s := variableMask r j f n
    let a := fun k => if j = n then (if f k then board w else 0) else s
    tile w (a 0) (a 1) (if r = 3 then a 2 else 0)

lemma variableMask_read {n r j : ℕ} {x : ℕ → ℕ} (hr : r ≤ 3)
    (hx : ∀ i < n, x i < r) (hj : j < n) (f : ℕ → Bool) :
    (variableMask r j f n).testBit (encode r x n) = f (x j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hlt (i) (h : i < n) := hx i (show i < n+1 by omega)
    have hw := encode_lt hlt
    have hh : x n < r := hx _ (by omega)
    let a (k : ℕ) := if j = n then (if f k then board (r^n) else 0)
      else variableMask r j f n
    have hb : (a (x n)).testBit (encode r x n) = f (x j) := by
      by_cases h : j = n
      · subst j
        cases hfn : f (x n) <;> simp [a,hfn,board_read hw]
      simp only [a,ite_eq_right h]
      exact ih hlt (by omega)
    rw [variableMask,encode]
    change (tile _ (a 0) (a 1) (if r = 3 then a 2 else 0)).testBit _ = _
    rcases (show x n = 0 ∨ x n = 1 ∨ x n = 2 by omega) with h|h|h
    · rw [h,zero_mul,add_zero,tile_zero hw]
      rwa [h] at hb
    · rw [h,one_mul,tile_one hw]
      rwa [h] at hb
    rw [h,two_mul,ite_eq_left (show r = 3 by omega),tile_two hw]
    rwa [h] at hb

end ElevenGeom.Packed
end

open Finset
open scoped Classical Matrix
noncomputable section
namespace ElevenGeom.Packed

def collect (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => collect f n ||| f n

def select (f : ℕ → ℕ) (top : ℕ) : ℕ → ℕ
  | 0 => top
  | n+1 => select f top n &&& f n

def parity (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => parity f n ^^^ f n

lemma collect_read (f : ℕ → ℕ) (n i : ℕ) :
    (collect f n).testBit i = true ↔ ∃ j < n, (f j).testBit i = true := by
  induction n with
  | zero => simp [collect]
  | succ n ih =>
    rw [collect,Nat.testBit_or,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨j,hj,h⟩|h)
      · exact ⟨j,by omega,h⟩
      exact ⟨n,by omega,h⟩
    rintro ⟨j,hj,h⟩
    by_cases he : j = n
    · exact Or.inr (he ▸ h)
    exact Or.inl ⟨j,by omega,h⟩

lemma select_read (f : ℕ → ℕ) (n i top : ℕ) :
    (select f top n).testBit i = true ↔
      top.testBit i = true ∧ ∀ j < n, (f j).testBit i = true := by
  induction n with
  | zero => simp [select]
  | succ n ih =>
    rw [select,Nat.testBit_and,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨⟨ht,h⟩,hn⟩
      refine ⟨ht,fun j hj => ?_⟩
      by_cases he : j = n
      · exact he.symm ▸ hn
      exact h _ (by omega)
    rintro ⟨ht,h⟩
    exact ⟨⟨ht,fun j hj => h _ (by omega)⟩,h _ (by omega)⟩

lemma parity_read (f : ℕ → ℕ) (n i : ℕ) :
    atBit (parity f n) i = ∑ j : Fin n, atBit (f j.val) i := by
  rw [Fin.sum_univ_eq_sum_range (fun j => atBit (f j) i)]
  induction n with
  | zero => simp [parity,atBit_zero]
  | succ n ih => rw [parity,atBit_xor,ih,sum_range_succ]

lemma atBit_iff (w i : ℕ) : atBit w i = 1 ↔ w.testBit i = true := by
  unfold atBit
  cases w.testBit i <;> decide

lemma false_of_zero (w i : ℕ) : atBit w i = 0 ↔ w.testBit i = false := by
  unfold atBit
  cases w.testBit i <;> decide

def selector (n w : ℕ) (i : Fin n) : Bool := w.testBit i.val

lemma selector_bijective (n : ℕ) :
    Function.Bijective (fun w : Fin (2^n) => selector n w.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp⟩
  intro a b h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact congrFun h ⟨i,hi⟩
  rw [Nat.testBit_lt_two_pow (a.isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
    Nat.testBit_lt_two_pow (b.isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]

def coordEnum (n : ℕ) : Fin (2^n) ≃ (Fin n → Bool) :=
  Equiv.ofBijective _ (selector_bijective n)

def witnessCode {n : ℕ} (h : (Fin n → Bool) → Bit) : ℕ :=
  encode 2 (fun j => (h (selector n j)).val) (2^n)

lemma witness_lt {n : ℕ} (h : (Fin n → Bool) → Bit) : witnessCode h < 2^(2^n) := by
  exact encode_lt (fun i _ => ZMod.val_lt _)

lemma witness_pos {n : ℕ} {h : (Fin n → Bool) → Bit} (hn : h ≠ 0) :
    0 < witnessCode h := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hn
  obtain ⟨i,rfl⟩ := (coordEnum n).surjective a
  have hp : ∀ b : Bit, b ≠ 0 → 0 < b.val := by decide
  exact encode_pos (by decide : 0 < 2) i.isLt (hp _ ha)

def allNonzero (n : ℕ) : ℕ := board (2^(2^n)) ^^^ 1

lemma allNonzero_read {n : ℕ} {h : (Fin n → Bool) → Bit} (hn : h ≠ 0) :
    (allNonzero n).testBit (witnessCode h) = true := by
  have ht : (1:ℕ).testBit (witnessCode h) = false := by
    exact Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (witness_pos hn).ne')
  rw [allNonzero,Nat.testBit_xor,board_read (witness_lt h),ht]
  rfl

def coordMask (n j : ℕ) : ℕ := variableMask 2 j (fun x => x == 1) (2^n)

lemma coordMask_read {n : ℕ} (h : (Fin n → Bool) → Bit) (i : Fin (2^n)) :
    atBit (coordMask n i.val) (witnessCode h) = h (selector n i.val) := by
  unfold atBit coordMask witnessCode
  rw [variableMask_read (by decide : 2 ≤ 3) (fun j _ => ZMod.val_lt _) i.isLt]
  exact (show ∀ b : Bit, (if b.val == 1 then (1 : Bit) else 0) = b by decide) _

/-- Evaluate a linear form in all binary row functionals in parallel. -/
def evaluate (n row : ℕ) : ℕ :=
  parity (fun j => if row.testBit j then coordMask n j else 0) (2^n)

lemma evaluate_read {n : ℕ} (h : (Fin n → Bool) → Bit) (row : ℕ)
    {u : (Fin n → Bool) → Bit} (hu : ∀ i : Fin (2^n), atBit row i.val = u (selector n i.val)) :
    atBit (evaluate n row) (witnessCode h) = dotProduct h u := by
  rw [evaluate,parity_read,dotProduct,← Equiv.sum_comp (coordEnum n)]
  refine sum_congr rfl fun i _ => ?_
  change _ = h (selector n i.val) * u (selector n i.val)
  rw [← hu i]
  cases hi : row.testBit i.val <;> simp [atBit_zero,coordMask_read,show atBit row i.val =
      (if row.testBit i.val then (1:Bit) else 0) by rfl,hi]

end ElevenGeom.Packed
end

open Finset
open scoped Classical Matrix
noncomputable section
namespace ElevenGeom.Packed

/-- Pack all trine coordinates of a restricted word into one integer. -/
def rowCode (q : ℕ → K) : ℕ → ℕ
  | 0 => 1
  | n+1 =>
    let a := rowCode q n
    tile (2^n) (if q n = -1 then 0 else a) (if q n = 1 then 0 else a) 0

lemma rowCode_range (q : ℕ → K) {n k : ℕ} (hk : k < 2^n) :
    atBit (rowCode q n) k = ∏ i ∈ range n, (trine (q i) (k.testBit i) : Bit) := by
  induction n generalizing k with
  | zero =>
    have h0 : k = 0 := by simpa using hk
    subst k
    simp [rowCode,atBit]
  | succ n ih =>
    have ht : ∀ (b : K) (v : Bit), (if b = -1 then 0 else v) =
        v * (trine b false : Bit) := by decide
    have hu : ∀ (b : K) (v : Bit), (if b = 1 then 0 else v) =
        v * (trine b true : Bit) := by decide
    rw [prod_range_succ,rowCode]
    by_cases h : k < 2^n
    · rw [Nat.testBit_lt_two_pow h,← ih h,← ht]
      unfold atBit
      rw [tile_zero h]
      by_cases hq : q n = -1 <;> simp [hq]
    have hlow : k - 2^n < 2^n := by rw [pow_succ] at hk; omega
    have he : ∀ i < n, k.testBit i = (k-2^n).testBit i := by
      intro i hi
      have hh := Nat.testBit_two_pow_add_gt hi (k-2^n)
      rwa [Nat.add_sub_of_le (Nat.le_of_not_lt h)] at hh
    have hh : (∏ i ∈ range n, (trine (q i) (k.testBit i) : Bit)) =
        atBit (rowCode q n) (k-2^n) := by
      rw [ih hlow]
      exact prod_congr rfl fun i hi => by rw [he i (mem_range.mp hi)]
    rw [hh,Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_lt h) hk,← hu]
    have hh' := tile_one hlow (if q n = -1 then 0 else rowCode q n)
      (if q n = 1 then 0 else rowCode q n) 0
    rw [Nat.sub_add_cancel (Nat.le_of_not_lt h)] at hh'
    unfold atBit
    rw [hh']
    by_cases hq : q n = 1 <;> simp [hq]

lemma rowCode_read (q : ℕ → K) {n : ℕ} (k : Fin (2^n)) :
    atBit (rowCode q n) k.val =
      (coordinates (fun i : Fin n => q i.val) (selector n k.val) : Bit) := by
  rw [rowCode_range q k.isLt,← Fin.prod_univ_eq_prod_range]
  simp [coordinates,selector]

def vanishing (q : ℕ → K) : ℕ :=
  let d (t : K) := evaluate 4 (rowCode (fun i => if t = 0 then -q i else q i+t) 4)
  allNonzero 4 ^^^ (d 0 ||| d 1 ||| d (-1))

lemma vanishing_read {q : ℕ → K} {h : (Fin 4 → Bool) → Bit} (hn : h ≠ 0)
    (hu : ∀ t, dotProduct h (fun a => (coordinates
      (triad (fun i : Fin 4 => q i.val) t) a : Bit)) = 0) :
    (vanishing q).testBit (witnessCode h) = true := by
  have he (t : K) : (evaluate 4 (rowCode (fun i =>
      if t = 0 then -q i else q i+t) 4)).testBit (witnessCode h) = false := by
    rw [← false_of_zero]
    refine (evaluate_read h _ (u := fun a => (coordinates
      (triad (fun i : Fin 4 => q i.val) t) a : Bit)) ?_).trans (hu t)
    intro k
    rw [rowCode_read _ k]
    by_cases ht : t = 0 <;> simp only [triad,ht,ite_true,ite_false,eq_self] <;> rfl
  unfold vanishing
  rw [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_or,he 0,he 1,he (-1),allNonzero_read hn]
  rfl

def occupied (D : ℕ) (s : Fin 8 → Fin 6) : Prop :=
  ∀ j, D.testBit (6 * j.val + (s j).val) = true

end ElevenGeom.Packed
end

open Finset
open scoped Classical Matrix
noncomputable section
namespace ElevenGeom.Packed

/-- A fixed-stride row layout. The first row occupies the low bits. -/
def assemble (w : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => (f h <<< (w*h)) + assemble w f h

def cell (w p j : ℕ) := (p >>> (w*j)) &&& board w

lemma cell_read {k w : ℕ} (hk : k < w) (p j : ℕ) :
    (cell w p j).testBit k = p.testBit (w*j+k) := by
  simp [cell,board_read hk]

lemma cell_size (w p i : ℕ) : cell w p i < 2^w := by
  apply Nat.and_lt_two_pow
  simp [board,Nat.shiftLeft_eq]

lemma assemble_lt {w h : ℕ} {f : ℕ → ℕ} (hf : ∀ i < h, f i < 2^w) :
    assemble w f h < 2^(w*h) := by
  induction h with
  | zero => simp [assemble]
  | succ h ih =>
    have hi := ih (fun i h' => hf _ (by omega))
    have hh := Nat.mul_le_mul_right (2^(w*h)) (hf h (by omega))
    rw [Nat.succ_mul] at hh
    rw [assemble,Nat.shiftLeft_eq,Nat.mul_succ,add_comm (w*h),pow_add]
    omega

lemma assemble_read {w h i k : ℕ} {f : ℕ → ℕ} (hf : ∀ i < h, f i < 2^w)
    (hi : i < h) (hk : k < w) :
    (assemble w f h).testBit (w*i+k) = (f i).testBit k := by
  induction h with
  | zero => omega
  | succ h ih =>
    have hsmall (i) (h' : i < h) := hf i (show i < h+1 by omega)
    rw [assemble,Nat.shiftLeft_eq,mul_comm (f h),
      Nat.testBit_two_pow_mul_add (f h) (assemble_lt hsmall)]
    by_cases he : i = h
    · subst i
      simp
    have hh : i+1 ≤ h := by omega
    have h' := Nat.mul_le_mul_left w hh
    rw [Nat.mul_succ] at h'
    rw [ite_eq_left (by omega)]
    exact ih hsmall (by omega)

lemma assemble_mul (a w h : ℕ) (f : ℕ → ℕ) :
    a * assemble w f h = assemble w (fun i => a * f i) h := by
  induction h with
  | zero => simp [assemble]
  | succ h ih =>
    simp only [assemble,mul_add,Nat.shiftLeft_eq,ih,mul_assoc]

def flags (w h p k : ℕ) := (p >>> k) &&& assemble w (fun _ => 1) h

lemma flags_eq {w : ℕ} (hw : 0 < w) (h p k : ℕ) :
    flags w h p k =
      assemble w (fun i => if p.testBit (w*i+k) then 1 else 0) h := by
  let f : ℕ → ℕ := fun i => if p.testBit (w*i+k) then 1 else 0
  have h1 : ∀ i < h, (fun _ => 1 : ℕ → ℕ) i < 2^w :=
    fun _ _ => Nat.one_lt_two_pow hw.ne'
  have h2 : ∀ i < h, f i < 2^w := by
    intro i _
    unfold f
    split <;> first | exact Nat.one_lt_two_pow hw.ne' | exact Nat.two_pow_pos _
  apply Nat.eq_of_testBit_eq
  intro t
  rw [flags,Nat.testBit_and,Nat.testBit_shiftRight]
  by_cases ht : t < w*h
  · obtain ⟨i,r,hi,hr,rfl⟩ : ∃ i r, i < h ∧ r < w ∧ t = w*i+r := by
      exact ⟨t / w,t % w,Nat.div_lt_of_lt_mul ht,Nat.mod_lt _ hw,
        by rw [add_comm,Nat.mod_add_div]⟩
    rw [assemble_read h1 hi hr,assemble_read h2 hi hr]
    by_cases he : r = 0
    · subst r
      simp [f,Nat.add_comm]
      cases p.testBit (k+w*i) <;> decide
    have hle : 1 < 2^r := Nat.one_lt_two_pow he
    have hle' : f i < 2^r := by unfold f; split <;> omega
    rw [Nat.testBit_lt_two_pow hle,Nat.testBit_lt_two_pow hle']
    simp
  have hh : 2^(w*h) ≤ 2^t := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow ((assemble_lt h1).trans_le hh),
    Nat.testBit_lt_two_pow ((assemble_lt h2).trans_le hh)]
  simp

/-- Eliminate a pivot from every row by one masked multiplication. -/
def eliminate (w h p k j : ℕ) := p ^^^ (cell w p j * flags w h p k)

lemma eliminate_read {w h i b k : ℕ} (hi : i < h) (hb : b < w) (hk : k < w) (p j : ℕ) :
    atBit (cell w (eliminate w h p k j) i) b =
      atBit (cell w p i) b + atBit (cell w p i) k * atBit (cell w p j) b := by
  have hf : ∀ r < h, cell w p j * (if p.testBit (w*r+k) then 1 else 0) < 2^w := by
    intro r _
    split <;> simp [cell_size]
  have he : atBit (cell w (eliminate w h p k j) i) b =
      atBit (eliminate w h p k j) (w*i+b) := by simp only [atBit,cell_read hb]
  rw [he,eliminate,atBit_xor,flags_eq (Nat.zero_lt_of_lt hb),assemble_mul]
  simp only [atBit,cell_read hb,cell_read hk,assemble_read hf hi hb]
  cases p.testBit (w*i+k) <;> simp [cell_read hb]

end ElevenGeom.Packed
end

open Finset
open scoped Classical Matrix
noncomputable section
namespace ElevenGeom.Packed

abbrev Raw := Fin 8 → Fin 9 → K
abbrev Phases := Fin 8 → Fin 6

def raw (g : ℕ) : Raw := fun j i => (((g >>> (2*(9*j.val + i.val))) % 4 : ℕ) : K)

def axis (l i : ℕ) : Fin 9 :=
  ⟨((l >>> (4*i)) % 16) % 9, Nat.mod_lt _ (by decide)⟩

def layoutOk (l : ℕ) : Bool :=
  collect (fun i => 1 <<< (axis l i).val) 9 == board 9

lemma axis_bijective {l : ℕ} (hl : layoutOk l = true) :
    Function.Bijective (fun i : Fin 9 => axis l i.val) := by
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨?_,rfl⟩
  intro a
  have h := board_read a.isLt
  unfold layoutOk at hl
  rw [beq_iff_eq] at hl
  rw [← hl,collect_read] at h
  obtain ⟨j,hj,he⟩ := h
  refine ⟨⟨j,hj⟩,Fin.ext ?_⟩
  simpa only [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq] using he

def layout (l : ℕ) (hl : layoutOk l = true) : Fin 4 ⊕ Fin 5 ≃ Fin 9 :=
  finSumFinEquiv.trans (Equiv.ofBijective _ (axis_bijective hl))

lemma layout_left {l : ℕ} (hl : layoutOk l = true) (i : Fin 4) :
    layout l hl (Sum.inl i) = axis l i.val := rfl

lemma layout_right {l : ℕ} (hl : layoutOk l = true) (i : Fin 5) :
    layout l hl (Sum.inr i) = axis l (4+i.val) := rfl

def orientation (a : ℕ) : K := if a < 3 then 1 else -1

lemma orientation_ne (a : ℕ) : orientation a ≠ 0 := by unfold orientation; split <;> simp

def chosen (g : Raw) (s : Phases) : Raw :=
  fun j => recolor (g j) (orientation (s j).val) (s j).val

def larger (g : Raw) (l r : ℕ) : ℕ :=
  rowCode (fun i => recolor (g (Fin.ofNat 8 (r / 6))) (orientation (r % 6))
    ((r % 6 : ℕ) : K) (axis l (4+i))) 5 &&& board 32

def gate (g : Raw) (l j a : ℕ) : ℕ := vanishing (fun i =>
  recolor (g (Fin.ofNat 8 j)) (orientation a) (a : K) (axis l i))

def admissible (g : Raw) (s : Phases) : Prop :=
  ∀ e : Fin 4 ⊕ Fin 5 ≃ Fin 9, (trineTests Bit e).separates g →
    (trineTests Bit e).hasWitness (chosen g s)

end ElevenGeom.Packed
end

open Finset
open scoped Classical Matrix
noncomputable section
namespace ElevenGeom.Packed

def startBox : ℕ := board 48 ^^^ 56

lemma at_start {s : Phases} (hs : (s 0).val < 3) : occupied startBox s := by
  intro j
  have hlt : 6 * j.val + (s j).val < 48 := by omega
  rw [startBox, Nat.testBit_xor, board_read hlt]
  by_cases h : j = 0
  · subst j
    have h' : (s 0).val = 0 ∨ (s 0).val = 1 ∨ (s 0).val = 2 := by omega
    rcases h' with h'|h'|h' <;> rw [h'] <;> decide
  have hh : j.val ≠ 0 := fun hj => h (Fin.ext hj)
  have hb : 56 < 2^(6 * j.val + (s j).val) :=
    lt_of_lt_of_le (show 56 < 2^6 by decide) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.testBit_lt_two_pow hb]
  rfl

def noPhase (g : ℕ) : Prop :=
  ∀ s : Phases, (s 0).val < 3 → ¬ admissible (raw g) s

lemma phase_present (a b : K) (ha : a ≠ 0) :
    ∃ t : Fin 6, orientation t.val = a ∧ (t.val : K) = b ∧ (a = 1 → t.val < 3) := by
  revert a b
  decide

theorem phase_certificate {g : ℕ} {J C : Type} [Fintype J] [Fintype C]
    (e : Pairing (Fin 9) J) {s : C → ℤ} {v : C → J → K} {f : Fin 8 ≃ ↥(e.active v)}
    (hl : OddLaw s v) (hs : ∀ j, s j = 1 ∨ s j = -1)
    (hg : e.orientedAs v f (raw g))
    (hsize : Fintype.card C ≤ 15) :
    ∃ t : Phases, (t 0).val < 3 ∧ admissible (raw g) t ∧
      OrbitLaw (chosen (raw g) t) (e.tails v) := by
  have hL : (e.active v).card = 8 := by simpa using Fintype.card_congr f.symm
  obtain ⟨a,b,h₀,ha,ho,hw⟩ := e.eight_binary hl hs hg hsize hL 0
  choose t ht hb hn using fun j => phase_present (a j) (b j) (ha j)
  have he : chosen (raw g) t = fun j => recolor (raw g j) (a j) (b j) := by
    funext j
    simp only [chosen,ht,hb]
  refine ⟨t,hn 0 h₀,?_,?_⟩
  · unfold admissible
    rw [he]
    exact hw
  rw [he]
  exact ho

theorem noPhase.exclude {g : ℕ} (h : noPhase g) {J C : Type} [Fintype J] [Fintype C]
    (e : Pairing (Fin 9) J) {s : C → ℤ} {v : C → J → K} {f : Fin 8 ≃ ↥(e.active v)}
    (hl : OddLaw s v) (hs : ∀ j, s j = 1 ∨ s j = -1)
    (hg : e.orientedAs v f (raw g)) : 16 ≤ Fintype.card C := by
  by_contra! he
  obtain ⟨t,h₀,ha,_⟩ := phase_certificate e hl hs hg (by omega)
  exact h t h₀ ha

end ElevenGeom.Packed
end

open Finset
open scoped Classical Matrix
noncomputable section
namespace ElevenGeom.Packed

/-- Explicit pivot indices avoid an expensive repeated search. -/
def guidedAux (w h pivots : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, p =>
    let k := w - (n+1)
    let j := cell 6 pivots k
    decide (j < h) && (cell w p j).testBit k &&
      guidedAux w h pivots n (eliminate w h p k j)

def guided (w h pivots p : ℕ) := guidedAux w h pivots w p

lemma guidedAux_sound {w h pivots n p : ℕ} (hn : n ≤ w) (hf : guidedAux w h pivots n p = true)
    (hz : ∀ i < h, ∀ b < w-n, atBit (cell w p i) b = 0)
    {u : Fin w → Bit}
    (hu : ∀ i < h, ∑ b : Fin w, atBit (cell w p i) b.val * u b = 0) :
    ∀ b : Fin w, w-n ≤ b.val → u b = 0 := by
  induction n generalizing p with
  | zero =>
    intro b hb
    omega
  | succ n ih =>
    let k := w-(n+1)
    let j := cell 6 pivots k
    have hk : k < w := by unfold k; omega
    have he : w-n = k+1 := by unfold k; omega
    have hs : (decide (j < h) && (cell w p j).testBit k &&
        guidedAux w h pivots n (eliminate w h p k j)) = true := hf
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hs
    have hp : atBit (cell w p j) k = 1 := (atBit_iff _ _).mpr hs.1.2
    have h₁ : ∀ i < h, ∀ b < w-n, atBit (cell w (eliminate w h p k j) i) b = 0 := by
      intro i hi b hb
      rw [eliminate_read hi (by omega) hk]
      by_cases h : b = k
      · subst b
        rw [hp,mul_one]
        exact (show ∀ z : Bit, z + z = 0 by decide) _
      have h' : b < k := by omega
      rw [hz _ hi _ h',hz _ hs.1.1 _ h',mul_zero,zero_add]
    have h₂ : ∀ i < h, ∑ b : Fin w,
        atBit (cell w (eliminate w h p k j) i) b.val * u b = 0 := by
      intro i hi
      simp only [fun b : Fin w => eliminate_read hi b.isLt hk p j,add_mul,sum_add_distrib,
        mul_assoc,← Finset.mul_sum,hu i hi,hu j hs.1.1,mul_zero,add_zero]
    have hu' := ih (by omega) hs.2 h₁ h₂
    intro b hb
    by_cases h : w-n ≤ b.val
    · exact hu' b h
    have hb' : b.val = k := by unfold k; omega
    have ht := hu j hs.1.1
    rw [sum_eq_single_of_mem b (mem_univ _),hb',hp,one_mul] at ht
    · exact ht
    intro i _ hne
    have hval : i.val ≠ b.val := fun h => hne (Fin.ext h)
    by_cases hi : i.val < k
    · rw [hz j hs.1.1 _ hi,zero_mul]
    rw [hu' i (by omega),mul_zero]

theorem guided_sound {w h pivots p : ℕ} (hf : guided w h pivots p = true) {u : Fin w → Bit}
    (hu : ∀ i < h, ∑ b : Fin w, atBit (cell w p i) b.val * u b = 0) : u = 0 := by
  funext b
  exact guidedAux_sound (Nat.le_refl w) hf (by simp) hu b (by omega)

/-- Normalize the natural number before applying a cached operation. -/
def forced {A : Type} (x : ℕ) (f : ℕ → A) : A := Nat.casesOn (x+1) (f 0) f

lemma forced_eq {A : Type} (x : ℕ) (f : ℕ → A) : forced x f = f x := rfl

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && every f n

lemma every_sound {f : ℕ → Bool} {n : ℕ} (h : every f n = true)
    {i : ℕ} (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    by_cases he : i = n
    · exact he.symm ▸ h.1
    exact ih h.2 (by omega)

def digits (n i : ℕ) (b : Bool) :=
  collect (fun j => if j.testBit i = b then 1 <<< j else 0) (2^n)

lemma digits_read {n k : ℕ} (hk : k < 2^n) (i : ℕ) (b : Bool) :
    (digits n i b).testBit k = true ↔ k.testBit i = b := by
  rw [digits,collect_read]
  constructor
  · rintro ⟨j,_,h⟩
    split at h
    next he =>
      have hh : j = k := by simpa [Nat.shiftLeft_eq,Nat.testBit_two_pow] using h
      exact hh ▸ he
    simp at h
  intro he
  exact ⟨k,hk,by simp [he,Nat.shiftLeft_eq]⟩

lemma digits_size (n i : ℕ) (b : Bool) : digits n i b < 2^(2^n) := by
  apply Nat.lt_pow_two_of_testBit
  intro k hk
  apply Bool.eq_false_iff.mpr
  intro hh
  obtain ⟨j,hj,h⟩ := (collect_read _ _ _).mp hh
  split at h
  · have hh : j = k := by simpa [Nat.shiftLeft_eq,Nat.testBit_two_pow] using h
    omega
  simp at h

end ElevenGeom.Packed
end

open Finset
open scoped Classical Matrix
noncomputable section
namespace ElevenGeom.Packed

def tint (g : Raw) (r i : ℕ) :=
  recolor (g (Fin.ofNat 8 (r/6))) (orientation (r % 6)) ((r % 6 : ℕ) : K) (Fin.ofNat 9 i)

def allowed (c : K) (b : Bool) := decide (c ≠ if b then 1 else -1)

lemma rowCode_bool {n k : ℕ} (hk : k < 2^n) (q : ℕ → K) :
    (rowCode q n).testBit k = true ↔ ∀ i < n, allowed (q i) (k.testBit i) = true := by
  have he : ∀ z : Bit, z = 1 ↔ z ≠ 0 := by decide
  have ht : ∀ (c : K) (b : Bool), (trine c b : Bit) ≠ 0 ↔ allowed c b = true := by decide
  rw [← atBit_iff,rowCode_range q hk,he,prod_ne_zero_iff]
  simp only [mem_range,ht]

def slots (g : Raw) (j : ℕ) (b : Bool) :=
  assemble 32 (fun r => if allowed (tint g r j) b then 1 else 0) 48

def plane (g : Raw) (j i : ℕ) (b : Bool) := digits 5 i b * slots g j b

lemma plane_read {r k : ℕ} (hr : r < 48) (hk : k < 32) (g : Raw) (j i : ℕ) (b : Bool) :
    (plane g j i b).testBit (32*r+k) = true ↔
      k.testBit i = b ∧ allowed (tint g r j) b = true := by
  have hl : ∀ s < 48, digits 5 i b * (if allowed (tint g s j) b then 1 else 0) < 2^32 := by
    intro s _
    split
    · rw [mul_one]
      exact digits_size 5 i b
    simp
  rw [plane,slots,assemble_mul,assemble_read hl hr hk]
  by_cases h : allowed (tint g r j) b = true
  · simp only [h,ite_true,mul_one,and_true]
    exact digits_read hk i b
  simp [h]

def layer (g : Raw) (j i : ℕ) := plane g j i false ||| plane g j i true

lemma layer_read {r k : ℕ} (hr : r < 48) (hk : k < 32) (g : Raw) (j i : ℕ) :
    (layer g j i).testBit (32*r+k) = true ↔
      allowed (tint g r j) (k.testBit i) = true := by
  rw [layer,Nat.testBit_or,Bool.or_eq_true,plane_read hr hk,plane_read hr hk]
  cases k.testBit i <;> simp

def big (g : Raw) (l : ℕ) :=
  select (fun i => forced (axis l (4+i)).val (fun j => layer g j i)) (board (32*48)) 5

lemma big_eq {r k : ℕ} (hr : r < 48) (hk : k < 32) (g : Raw) (l : ℕ) :
    atBit (cell 32 (big g l) r) k = atBit (larger g l r) k := by
  have h (i : ℕ) : Fin.ofNat 9 (axis l (4+i)).val = axis l (4+i) := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (axis l (4+i)).isLt
  have he : (cell 32 (big g l) r).testBit k = true ↔ (larger g l r).testBit k = true := by
    rw [cell_read hk,big,select_read,board_read (show 32*r+k < 32*48 by omega),
      larger,Nat.testBit_and,Bool.and_eq_true,board_read hk,
      rowCode_bool (show k < 2^5 from hk)]
    simp only [true_and,and_true,forced_eq,layer_read hr hk,tint,h]
  unfold atBit
  simp only [he]

def guidedOpen (g : Raw) (l pivots : ℕ) : Bool :=
  layoutOk l && guided 32 48 pivots (big g l)

lemma guidedOpen_sound {g : Raw} {l pivots : ℕ} (ho : guidedOpen g l pivots = true) :
    ∃ e : Fin 4 ⊕ Fin 5 ≃ Fin 9, (trineTests Bit e).separates g ∧
      ∀ i : Fin 4, e (Sum.inl i) = axis l i.val := by
  rw [guidedOpen,Bool.and_eq_true] at ho
  refine ⟨layout l ho.1,?_,layout_left ho.1⟩
  intro u hu
  have hz : (fun k : Fin (2^5) => u (selector 5 k.val)) = 0 := by
    refine guided_sound ho.2 ?_
    intro r hr
    let a := orientation (r % 6)
    let b : K := ((r % 6 : ℕ) : K)
    let j := Fin.ofNat 8 (r / 6)
    let q := recolor (g j) a b
    have hh := hu j a b (orientation_ne _)
    rw [dotProduct,← Equiv.sum_comp (coordEnum 5)] at hh
    refine Eq.trans ?_ hh
    refine sum_congr rfl fun k _ => ?_
    rw [big_eq hr k.isLt]
    change atBit (rowCode (fun i => q (axis l (4+i))) 5 &&& board 32) k.val *
      u (selector 5 k.val) =
      (coordinates (q ∘ layout l ho.1 ∘ Sum.inr) (selector 5 k.val) : Bit) *
      u (selector 5 k.val)
    rw [atBit_and,(atBit_iff _ _).mpr (board_read k.isLt),mul_one,rowCode_read]
    rfl
  funext b
  obtain ⟨i,rfl⟩ := (coordEnum 5).surjective b
  exact congrFun hz i

end ElevenGeom.Packed
end

open Finset
open scoped Classical Matrix
noncomputable section
namespace ElevenGeom.Packed

def word (q : ℕ → K) (n : ℕ) := assemble 2 (fun i => (q i).val) n

def readWord (w i : ℕ) : K := ((cell 2 w i : ℕ) : K)

lemma read_word {n i : ℕ} (q : ℕ → K) (hi : i < n) :
    readWord (word q n) i = q i := by
  have h : ∀ i < n, (q i).val < 2^2 := fun j _ => (ZMod.val_lt _).trans (by decide)
  have he : cell 2 (word q n) i = (q i).val := by
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 2
    · rw [cell_read hk,word,assemble_read h hi hk]
    have hh : 2^2 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((cell_size _ _ _).trans_le hh),
      Nat.testBit_lt_two_pow ((h i hi).trans_le hh)]
  rw [readWord,he,ZMod.natCast_zmod_val]

def form (w : ℕ) := evaluate 4 (rowCode (readWord w) 4)

lemma rowCode_congr {q p : ℕ → K} {n : ℕ} (h : ∀ i < n, q i = p i) :
    rowCode q n = rowCode p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rowCode,rowCode,ih (fun i hi => h i (by omega)),h n (by omega)]

def oneForm (q : ℕ → K) (t : K) :=
  forced (word (fun i => if t = 0 then -q i else q i+t) 4) form

def combined (f : K → ℕ) := allNonzero 4 ^^^ (f 0 ||| f 1 ||| f (-1))

def smallMask (w a : ℕ) :=
  let q (i : ℕ) := orientation a * readWord w i + (a : K)
  combined (oneForm q)

def short (g : Raw) (l j : ℕ) := word (fun i => g (Fin.ofNat 8 j) (axis l i)) 4

def table (g : Raw) (l j a : ℕ) := forced (short g l j) (fun w => smallMask w a)

lemma oneForm_eq {p q : ℕ → K} (h : ∀ i < 4, p i = q i) (t : K) :
    oneForm p t = evaluate 4 (rowCode (fun i => if t = 0 then -q i else q i+t) 4) := by
  rw [oneForm,forced_eq,form]
  congr 1
  apply rowCode_congr
  intro i hi
  rw [read_word _ hi,h i hi]

lemma table_eq (g : Raw) (l : ℕ) : table g l = gate g l := by
  funext j a
  have h : ∀ i < 4, orientation a * readWord (short g l j) i + (a : K) =
      recolor (g (Fin.ofNat 8 j)) (orientation a) (a : K) (axis l i) := by
    intro i hi
    rw [short,read_word _ hi]
    rfl
  rw [table,forced_eq]
  exact congrArg combined (funext (oneForm_eq h))

def seen (s : Phases) (f : ℕ → ℕ → ℕ) : Prop :=
  ∃ i, (allNonzero 4).testBit i = true ∧ ∀ j : Fin 8, (f j.val (s j).val).testBit i = true

lemma seen_of_open {g : Raw} {l pivots : ℕ} {s : Phases}
    (ho : guidedOpen g l pivots = true) (ha : admissible g s) :
    seen s (table g l) := by
  rw [table_eq]
  obtain ⟨e,hsep,he⟩ := guidedOpen_sound ho
  obtain ⟨h,hn,hu⟩ := ha e hsep
  refine ⟨_,allNonzero_read hn,?_⟩
  intro j
  apply vanishing_read hn
  intro t
  have hf : Fin.ofNat 8 j.val = j := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt j.isLt
  rw [hf]
  refine Eq.trans ?_ (hu j t)
  congr 1
  funext a
  change _ = (coordinates (triad (chosen g s j) t ∘ e ∘ Sum.inl) a : Bit)
  congr 2
  funext i
  simp only [Function.comp_apply,he,chosen]
  by_cases ht : t = 0 <;> simp only [triad,ht,ite_true,ite_false,eq_self] <;> rfl

end ElevenGeom.Packed
end

open Finset
open scoped Classical Matrix
noncomputable section
namespace ElevenGeom.Packed

def offers (f : ℕ → ℕ → ℕ) (j d : ℕ) :=
  collect (fun a => if d.testBit a then f j a else 0) 6

def claims (f : ℕ → ℕ → ℕ) (D j : ℕ) :=
  forced (cell 6 D j) (offers f j)

def evidence (f : ℕ → ℕ → ℕ) (D : ℕ) := select (claims f D) (allNonzero 4) 8

def denied (f : ℕ → ℕ → ℕ) (C : ℕ) := collect (claims f C) 8

def permit (f : ℕ → ℕ → ℕ) (D C : ℕ) : Bool :=
  if C = 0 then evidence f D == 0 else evidence f D &&& denied f C == 0

def retain (D C : ℕ) : ℕ := if C = 0 then 0 else D ^^^ (D &&& C)

lemma claimed {f : ℕ → ℕ → ℕ} {D i j a : ℕ} (ha : a < 6)
    (hD : D.testBit (6*j+a) = true) (hf : (f j a).testBit i = true) :
    (claims f D j).testBit i = true := by
  rw [claims,forced_eq,offers,collect_read]
  exact ⟨a,ha,by simp [cell_read ha,hD,hf]⟩

lemma seen.retain {s : Phases} {f : ℕ → ℕ → ℕ} {D C : ℕ} (h : seen s f)
    (hd : occupied D s) (hp : permit f D C = true) :
    occupied (retain D C) s := by
  obtain ⟨i,hi,ht⟩ := h
  have he : (evidence f D).testBit i = true := by
    rw [evidence,select_read]
    exact ⟨hi,fun j hj => claimed (s ⟨j,hj⟩).isLt (hd ⟨j,hj⟩) (ht ⟨j,hj⟩)⟩
  unfold permit at hp
  split at hp
  next =>
    rw [beq_iff_eq] at hp
    simp [hp] at he
  next hc =>
    intro j
    have hh : C.testBit (6 * j.val + (s j).val) ≠ true := by
      intro hu
      have hn : (denied f C).testBit i = true := by
        rw [denied,collect_read]
        exact ⟨j.val,j.isLt,claimed (s j).isLt hu (ht j)⟩
      have hy : (evidence f D &&& denied f C).testBit i = true := by simp [he,hn]
      rw [beq_iff_eq] at hp
      simp [hp] at hy
    simp [ElevenGeom.Packed.retain,hc,hd j,hh]

end ElevenGeom.Packed
end

open Finset
open scoped Classical Matrix
noncomputable section
namespace ElevenGeom.Packed

def place (D j a : ℕ) :=
  (D ^^^ (D &&& (board 6 <<< (6*j)))) ||| (1 <<< (6*j+a))

def children (D j : ℕ) : ℕ → List ℕ → List ℕ
  | 0, rest => rest
  | a+1, rest =>
    if D.testBit (6*j+a) then children D j a (place D j a :: rest)
    else children D j a rest

lemma child_mem {d D j n : ℕ} {rest : List ℕ} :
    d ∈ children D j n rest ↔
      d ∈ rest ∨ ∃ a < n, D.testBit (6*j+a) = true ∧ d = place D j a := by
  induction n generalizing rest with
  | zero => simp [children]
  | succ n ih =>
    have hh : (∃ a < n+1, D.testBit (6*j+a) = true ∧ d = place D j a) ↔
        (D.testBit (6*j+n) = true ∧ d = place D j n) ∨
          ∃ a < n, D.testBit (6*j+a) = true ∧ d = place D j a := by
      constructor
      · rintro ⟨a,ha,h⟩
        by_cases he : a = n
        · exact Or.inl (he ▸ h)
        exact Or.inr ⟨a,by omega,h⟩
      rintro (h|⟨a,ha,h⟩)
      · exact ⟨n,by omega,h⟩
      exact ⟨a,by omega,h⟩
    rw [hh,children]
    split <;> rename_i h <;> simp only [ih,List.mem_cons,h] <;> tauto

lemma occupied.place {s : Phases} {D : ℕ} (h : occupied D s) (j : Fin 8) :
    occupied (place D j.val (s j).val) s := by
  intro i
  rw [ElevenGeom.Packed.place,Nat.testBit_or,Bool.or_eq_true]
  by_cases he : i = j
  · subst i
    exact Or.inr (by simp [Nat.shiftLeft_eq])
  have hn : i.val ≠ j.val := fun h => he (Fin.ext h)
  have hx : (board 6 <<< (6*j.val)).testBit (6*i.val+(s i).val) = false := by
    rw [Nat.testBit_shiftLeft]
    by_cases hl : 6*i.val+(s i).val ≥ 6*j.val
    · have hh : ¬ 6*i.val+(s i).val-6*j.val < 6 := by omega
      have hlt : board 6 < 2^(6*i.val+(s i).val-6*j.val) :=
        lt_of_lt_of_le (show board 6 < 2^6 by decide) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow hlt,Bool.and_false]
    simp [hl]
  exact Or.inl (by simp [hx,h i])

def live (s : Phases) (boxes : List ℕ) := ∃ D ∈ boxes, occupied D s

lemma live.split {D : ℕ} {s : Phases} {rest : List ℕ}
    (h : live s (D :: rest)) {j : ℕ} (hj : j < 8) :
    live s (children D j 6 rest) := by
  obtain ⟨d,hd,hs⟩ := h
  rcases List.mem_cons.mp hd with rfl|ht
  · let k : Fin 8 := ⟨j,hj⟩
    exact ⟨_,child_mem.mpr (Or.inr ⟨(s k).val,(s k).isLt,hs k,rfl⟩),hs.place k⟩
  exact ⟨d,child_mem.mpr (Or.inl ht),hs⟩

def resume (d : ℕ) (rest : List ℕ) := if d = 0 then rest else d :: rest

lemma live.cut {D d : ℕ} {s : Phases} {rest : List ℕ}
    (h : live s (D :: rest)) (hs : occupied D s → occupied d s) :
    live s (resume d rest) := by
  obtain ⟨b,hb,h⟩ := h
  rcases List.mem_cons.mp hb with rfl|ht
  · have hh := hs h
    have hn : d ≠ 0 := by
      intro hd
      have hw := hh 0
      simp [hd] at hw
    exact ⟨_,by simp [resume,hn],hh⟩
  exact ⟨_,by unfold resume; split <;> simp [ht],h⟩

end ElevenGeom.Packed
end

open Finset
open scoped Classical Matrix
noncomputable section
namespace ElevenGeom.Packed

/-- Each step uses seven bits for its opcode and eleven bits for its argument.
Opcodes below 64 name an axis, the next eight split a slot, and the rest
delegate the current box to an independent terminal test. -/
structure Plan where
  count : ℕ
  axes : ℕ
  cuts : ℕ
  steps : ℕ

def Plan.axisEntry (p : Plan) (k : ℕ) := cell 228 p.axes k

def Plan.layoutCode (p : Plan) (k : ℕ) := p.axisEntry k &&& board 36

def Plan.ready (p : Plan) (g : Raw) :=
  every (fun k => guidedOpen g (p.layoutCode k) (p.axisEntry k >>> 36)) p.count

def Plan.filterBox (p : Plan) (g : Raw) (D k c : ℕ) :=
  decide (k < p.count) && forced k (fun i => permit (table g (p.layoutCode i)) D c)

def Plan.trace (p : Plan) (g : Raw) (finish : ℕ → ℕ → Bool) : ℕ → List ℕ → Bool
  | 0, rest => rest.isEmpty
  | _+1, [] => false
  | n+1, D :: rest =>
    let op := cell 18 p.steps n
    let k := op % 128
    let c := op >>> 7
    if k < 64 then
      let B := cell 48 p.cuts c
      p.filterBox g D k B &&
        forced (retain D B) (fun d => p.trace g finish n (resume d rest))
    else if k < 72 then
      p.trace g finish n (children D (k-64) 6 rest)
    else finish D c && p.trace g finish n rest

def Plan.verify (p : Plan) (g : Raw) (finish : ℕ → ℕ → Bool) (fuel : ℕ) :=
  p.ready g && p.trace g finish fuel [startBox]

lemma Plan.filter_sound {p : Plan} {g : Raw} {s : Phases} {D k c : ℕ}
    (hr : p.ready g = true) (ha : admissible g s) (hd : occupied D s)
    (hp : p.filterBox g D k c = true) : occupied (retain D c) s := by
  rw [filterBox,Bool.and_eq_true,decide_eq_true_eq,forced_eq] at hp
  have hw := every_sound hr hp.1
  exact (seen_of_open hw ha).retain hd hp.2

lemma Plan.trace_sound {p : Plan} {g : Raw} {s : Phases} {finish : ℕ → ℕ → Bool}
    {fuel : ℕ} {boxes : List ℕ}
    (hr : p.ready g = true) (ha : admissible g s)
    (hf : ∀ D c, occupied D s → finish D c = true → False)
    (ht : p.trace g finish fuel boxes = true) (hb : live s boxes) : False := by
  induction fuel generalizing boxes with
  | zero =>
    rw [trace,List.isEmpty_iff] at ht
    simp [live,ht] at hb
  | succ n ih =>
    cases boxes with
    | nil => simp [live] at hb
    | cons D rest =>
      rw [trace] at ht
      split at ht
      next =>
        rw [Bool.and_eq_true,forced_eq] at ht
        exact ih ht.2 (hb.cut (fun hd => filter_sound hr ha hd ht.1))
      next =>
        split at ht
        next => exact ih ht (hb.split (by omega))
        next =>
          rw [Bool.and_eq_true] at ht
          obtain ⟨d,hd,hs⟩ := hb
          rcases List.mem_cons.mp hd with he|he
          · subst d
            exact hf _ _ hs ht.1
          exact ih ht.2 ⟨d,he,hs⟩

theorem Plan.verify_sound {p : Plan} {g : Raw} {s : Phases} {finish : ℕ → ℕ → Bool}
    {fuel : ℕ} (hv : p.verify g finish fuel = true) (hs : (s 0).val < 3)
    (ha : admissible g s) (hf : ∀ D c, occupied D s → finish D c = true → False) :
    False := by
  rw [verify,Bool.and_eq_true] at hv
  exact trace_sound hv.1 ha hf hv.2 ⟨_,List.mem_singleton_self _,at_start hs⟩

theorem Plan.empty_finish {p : Plan} {g fuel : ℕ}
    (hv : p.verify (raw g) (fun _ _ => false) fuel = true) : noPhase g := by
  intro s hs ha
  exact verify_sound hv hs ha (by simp)

end ElevenGeom.Packed
end

open Finset
open scoped Classical Matrix
noncomputable section
namespace ElevenGeom.Packed

abbrev Word9 := Fin 9 → K

def coefficient (q : Word9) (k : ℕ) : Bit := (coordinates q (selector 9 k) : Bit)

def Represents {D : Type} [Fintype D] (z : ℕ) (y : D → Word9) : Prop :=
  ∀ k < 2^9, atBit z k = ∑ j, (coefficient (y j) k + coefficient (-y j) k)

def Feasible (z : ℕ) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (y : D → Word9), Fintype.card D ≤ 7 ∧ Represents z y

def small (D : ℕ) :=
  every (fun j => let c := cell 6 D j; c == 1 <<< c.log2) 8

lemma small_eq {D : ℕ} {s : Phases} (hd : occupied D s) (hs : small D = true) (j : Fin 8) :
    (cell 6 D j.val).log2 = (s j).val := by
  have h : cell 6 D j.val = 1 <<< (cell 6 D j.val).log2 := by
    exact beq_iff_eq.mp (every_sound hs j.isLt)
  have hh : (cell 6 D j.val).testBit (s j).val = true := by
    rw [cell_read (s j).isLt]
    exact hd j
  rw [h] at hh
  simpa [Nat.shiftLeft_eq,Nat.testBit_two_pow] using hh

def trits : Fin 3 ≃ K :=
  ⟨fun i => (i.val : K),fun c => ⟨c.val,ZMod.val_lt _⟩,by decide,by decide⟩

def triple (g : Raw) (j a : ℕ) :=
  let q := recolor (g (Fin.ofNat 8 j)) (orientation a) (a : K)
  parity (fun t => rowCode (fun i => triad q (t : K) (Fin.ofNat 9 i)) 9) 3

def sourceCode (g : Raw) (D : ℕ) :=
  parity (fun j => forced (cell 6 D j).log2 (triple g j)) 8

lemma source_read {D : ℕ} {s : Phases} (g : Raw) (hd : occupied D s)
    (hs : small D = true) {k : ℕ} (hk : k < 2^9) :
    atBit (sourceCode g D) k =
      ∑ j, ∑ t, coefficient (triad (chosen g s j) t) k := by
  rw [sourceCode,parity_read]
  refine sum_congr rfl fun j _ => ?_
  rw [forced_eq,small_eq hd hs,triple,parity_read,← Equiv.sum_comp trits]
  refine sum_congr rfl fun t _ => ?_
  have hj : Fin.ofNat 8 j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have hi (i : Fin 9) : Fin.ofNat 9 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [hj]
  refine Eq.trans (rowCode_read _ (⟨k,hk⟩ : Fin (2^9))) ?_
  simp only [hi]
  rfl

theorem source_feasible {g : Raw} {D : ℕ} {s : Phases} {C : Type} [Fintype C]
    {y : C → Word9} (hd : occupied D s) (hs : small D = true)
    (ho : OrbitLaw (chosen g s) y) (hc : Fintype.card C ≤ 7) :
    Feasible (sourceCode g D) := by
  refine ⟨C,inferInstanceAs (Fintype C),y,hc,?_⟩
  intro k hk
  rw [source_read g hd hs hk]
  exact ho (fun q => coordinates q (selector 9 k)) (coordinates_zero (selector 9 k))

end ElevenGeom.Packed
end

open Finset
open scoped Classical Matrix
noncomputable section
namespace ElevenGeom.Packed

lemma xor_raise {k i : ℕ} (h : k.testBit i = false) : k ^^^ 2^i = 2^i+k := by
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not] at h
  have he : k / 2^i % 2 = 0 := by omega
  have ho : k / 2^i ^^^ 1 = k / 2^i + 1 := by
    have h1 : (k / 2^i ^^^ 1) % 2 = 1 := by simp [Nat.xor_mod_two_eq_one,he]
    have h2 : (k / 2^i ^^^ 1) / 2 = k / 2^i / 2 := by simp [Nat.xor_div_two]
    omega
  have hp := Nat.div_add_mod (k ^^^ 2^i) (2^i)
  rw [Nat.xor_div_two_pow,Nat.div_self (Nat.two_pow_pos _),ho,Nat.mul_succ,
    Nat.xor_mod_two_pow,Nat.mod_self,Nat.xor_zero] at hp
  have hq := Nat.div_add_mod k (2^i)
  omega

lemma xor_lower {k i : ℕ} (h : k.testBit i = true) : k = 2^i + (k ^^^ 2^i) := by
  have he : (k ^^^ 2^i).testBit i = false := by simp [h,Nat.testBit_two_pow]
  simpa [Nat.xor_assoc] using xor_raise he

lemma encoded (k n : ℕ) : encode 2 (fun i => (k.testBit i).toNat) n = k % 2^n := by
  induction n with
  | zero => simp [encode,Nat.mod_one]
  | succ n ih =>
    have h : (k.testBit n).toNat = k / 2^n % 2 := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      by_cases h : k / 2^n % 2 = 1
      · simp [h]
      simp [h,show k / 2^n % 2 = 0 by omega]
    rw [encode,ih,h,pow_succ,Nat.mod_mul,Nat.mul_comm (k / 2^n % 2)]

def stripe (i : ℕ) := variableMask 2 i (fun v => v == 1) 9

lemma stripe_read {k i : ℕ} (hk : k < 2^9) (hi : i < 9) :
    (stripe i).testBit k = k.testBit i := by
  have h := variableMask_read (x := fun j => (k.testBit j).toNat) (by decide : 2 ≤ 3)
    (fun _ _ => Bool.toNat_lt _) hi (fun v => v == 1)
  rw [encoded,Nat.mod_eq_of_lt hk] at h
  cases hh : k.testBit i <;> simpa [stripe,hh] using h

def flipCode (z i : ℕ) :=
  ((z >>> (1 <<< i)) &&& (board 512 ^^^ stripe i)) ||| ((z <<< (1 <<< i)) &&& stripe i)

lemma flipCode_bit {i k : ℕ} (hi : i < 9) (hk : k < 2^9) (z : ℕ) :
    (flipCode z i).testBit k = z.testBit (k ^^^ 2^i) := by
  have h512 : k < 512 := hk
  rw [flipCode,Nat.testBit_or,Nat.testBit_and,Nat.testBit_and,Nat.testBit_xor,
    board_read h512,stripe_read hk hi,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,
    Nat.shiftLeft_eq,one_mul]
  cases h : k.testBit i
  · simp [xor_raise h]
  have he := xor_lower h
  simp [show k ≥ 2^i by omega,show k-2^i = k ^^^ 2^i by omega]

lemma xor_mem {k i : ℕ} (hk : k < 2^9) (hi : i < 9) : k ^^^ 2^i < 2^9 :=
  Nat.xor_lt_two_pow hk (Nat.pow_lt_pow_right (by decide) hi)

def switchCode (z i j : ℕ) :=
  z ^^^ ((stripe i ^^^ stripe j) &&& (z ^^^ flipCode (flipCode z j) i))

lemma switchCode_bit {i j k : ℕ} (hi : i < 9) (hj : j < 9) (hk : k < 2^9) (z : ℕ) :
    (switchCode z i j).testBit k =
      z.testBit (if k.testBit i = k.testBit j then k else (k ^^^ 2^i) ^^^ 2^j) := by
  simp only [switchCode,Nat.testBit_xor,Nat.testBit_and,stripe_read hk hi,stripe_read hk hj,
    flipCode_bit hi hk,flipCode_bit hj (xor_mem hk hi)]
  cases k.testBit i <;> cases k.testBit j <;> simp

end ElevenGeom.Packed
end

open Finset
open scoped Classical Matrix
noncomputable section
namespace ElevenGeom.Packed

def keyAt (k : ℕ) (i j : Fin 9) :=
  if k.testBit i.val = k.testBit j.val then k else (k ^^^ 2^i.val) ^^^ 2^j.val

lemma keyAt_lt {k : ℕ} (hk : k < 2^9) (i j : Fin 9) : keyAt k i j < 2^9 := by
  unfold keyAt
  split
  · exact hk
  exact xor_mem (xor_mem hk i.isLt) j.isLt

lemma keyAt_selector (k : ℕ) (i j : Fin 9) :
    selector 9 (keyAt k i j) = selector 9 k ∘ Equiv.swap i j := by
  funext r
  simp only [Function.comp_apply,selector,keyAt]
  by_cases he : i = j
  · simp [he]
  have hv : i.val ≠ j.val := fun h => he (Fin.ext h)
  by_cases hr : r = i
  · subst r
    rw [Equiv.swap_apply_left]
    cases hi : k.testBit i.val <;> cases hj : k.testBit j.val <;>
      simp [Nat.testBit_two_pow,hi,hj,hv,hv.symm]
  by_cases hj : r = j
  · subst r
    rw [Equiv.swap_apply_right]
    cases hi : k.testBit i.val <;> cases hj : k.testBit j.val <;>
      simp [Nat.testBit_two_pow,hi,hj,hv,hv.symm]
  have hr' : i.val ≠ r.val := fun h => hr (Fin.ext h.symm)
  have hj' : j.val ≠ r.val := fun h => hj (Fin.ext h.symm)
  rw [Equiv.swap_apply_of_ne_of_ne hr hj]
  split <;> simp [Nat.testBit_two_pow,hr',hj']

lemma coefficient_swap (q : Word9) (k : ℕ) (i j : Fin 9) :
    coefficient q (keyAt k i j) = coefficient (q ∘ Equiv.swap i j) k := by
  unfold coefficient coordinates
  rw [keyAt_selector,← Equiv.prod_comp (Equiv.swap i j)]
  simp

def reverseColor (q : Word9) (i : Fin 9) : Word9 := fun r => if r = i then -q r else q r

lemma coefficient_flip (q : Word9) (k : ℕ) (i : Fin 9) :
    coefficient q (k ^^^ 2^i.val) = coefficient (reverseColor q i) k := by
  unfold coefficient coordinates
  congr 1
  refine prod_congr rfl fun j _ => ?_
  by_cases he : j = i
  · subst j
    simp [selector,Nat.testBit_two_pow,reverseColor,trine_neg]
  have hn : i.val ≠ j.val := fun h => he (Fin.ext h.symm)
  simp [selector,Nat.testBit_two_pow,reverseColor,he,hn]

lemma reverseColor_neg (q : Word9) (i : Fin 9) :
    reverseColor (-q) i = -reverseColor q i := by
  funext j
  by_cases h : j = i <;> simp [reverseColor,h]

variable {D : Type} [Fintype D] {z : ℕ} {y : D → Word9}

lemma Represents.swap (h : Represents z y) (i j : Fin 9) :
    Represents (switchCode z i.val j.val) (fun d => y d ∘ Equiv.swap i j) := by
  intro k hk
  have ht : atBit (switchCode z i.val j.val) k = atBit z (keyAt k i j) := by
    simp only [atBit,switchCode_bit i.isLt j.isLt hk,keyAt]
    rfl
  rw [ht,h _ (keyAt_lt hk i j)]
  simp only [coefficient_swap]
  rfl

lemma Represents.flip (h : Represents z y) (i : Fin 9) :
    Represents (flipCode z i.val) (fun d => reverseColor (y d) i) := by
  intro k hk
  have ht : atBit (flipCode z i.val) k = atBit z (k ^^^ 2^i.val) := by
    simp only [atBit,flipCode_bit i.isLt hk]
  rw [ht,h _ (xor_mem hk i.isLt)]
  simp only [coefficient_flip,reverseColor_neg]

end ElevenGeom.Packed
end

open Finset
open scoped Classical Matrix
noncomputable section
namespace ElevenGeom.Packed

def commute (z i j : ℕ) := if i = j then z else switchCode z i j

def shuffle (z l : ℕ) : ℕ → ℕ
  | 0 => z
  | i+1 => forced (axis l i).val (commute (shuffle z l i) i)

def order (l : ℕ) : ℕ → Fin 9 → Fin 9
  | 0 => id
  | i+1 => order l i ∘ Equiv.swap (Fin.ofNat 9 i) (axis l i)

def changeSigns (z m : ℕ) : ℕ → ℕ
  | 0 => z
  | i+1 => if m.testBit i then flipCode (changeSigns z m i) i else changeSigns z m i

def translate (z code : ℕ) := changeSigns (shuffle z (code >>> 9) 9) code 9

lemma Represents.commute {D : Type} [Fintype D] {z : ℕ} {y : D → Word9}
    (h : Represents z y) (i j : Fin 9) :
    Represents (commute z i.val j.val) (fun d => y d ∘ Equiv.swap i j) := by
  rw [ElevenGeom.Packed.commute]
  split
  next he =>
    have hh := Fin.ext he
    subst i
    simpa using h
  exact h.swap i j

lemma Represents.shuffle {D : Type} [Fintype D] {z : ℕ} {y : D → Word9}
    (h : Represents z y) (l : ℕ) {n : ℕ} (hn : n ≤ 9) :
    Represents (ElevenGeom.Packed.shuffle z l n) (fun d => y d ∘ order l n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [ElevenGeom.Packed.shuffle,forced_eq,order]
    have hh := (ih (by omega)).commute (Fin.ofNat 9 n) (axis l n)
    have hv : (Fin.ofNat 9 n).val = n := Nat.mod_eq_of_lt (by omega)
    rwa [hv] at hh

lemma Feasible.shuffle {z : ℕ} (h : Feasible z) (l : ℕ) :
    Feasible (ElevenGeom.Packed.shuffle z l 9) := by
  obtain ⟨D,hD,y,hc,hr⟩ := h
  exact ⟨D,hD,_,hc,hr.shuffle l le_rfl⟩

lemma Feasible.flip {z : ℕ} (h : Feasible z) (i : Fin 9) :
    Feasible (flipCode z i.val) := by
  obtain ⟨D,hD,y,hc,hr⟩ := h
  exact ⟨D,hD,_,hc,hr.flip i⟩

lemma Feasible.signs {z : ℕ} (h : Feasible z) (m : ℕ) {n : ℕ} (hn : n ≤ 9) :
    Feasible (changeSigns z m n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have hh := ih (by omega)
    rw [changeSigns]
    split
    · exact hh.flip ⟨n,hn⟩
    exact hh

theorem Feasible.translate {z : ℕ} (h : Feasible z) (code : ℕ) :
    Feasible (ElevenGeom.Packed.translate z code) := (h.shuffle _).signs _ le_rfl

end ElevenGeom.Packed
end

open Finset
open scoped Classical Matrix
noncomputable section
namespace ElevenGeom.Packed

/-- The exclusion property for one of the stored nine-label shapes. -/
def Excluded (g : ℕ) : Prop :=
  ∀ (s : Phases) (D : Type) [Fintype D] (y : D → Word9),
    (s 0).val < 3 → admissible (raw g) s → Fintype.card D ≤ 7 →
      OrbitLaw (chosen (raw g) s) y → False

lemma noPhase.excluded {g : ℕ} (h : noPhase g) : Excluded g :=
  fun s _ _ _ h0 ha _ _ => h s h0 ha

theorem Excluded.exclude {g : ℕ} (h : Excluded g) {J C : Type} [Fintype J] [Fintype C]
    (e : Pairing (Fin 9) J) {s : C → ℤ} {v : C → J → K} {f : Fin 8 ≃ ↥(e.active v)}
    (hl : OddLaw s v) (hs : ∀ j, s j = 1 ∨ s j = -1)
    (hg : e.orientedAs v f (raw g)) : 16 ≤ Fintype.card C := by
  by_contra! he
  obtain ⟨t,h₀,ha,ho⟩ := phase_certificate e hl hs hg (by omega)
  refine h t _ _ h₀ ha ?_ ho
  have hL : (e.active v).card = 8 := by simpa using Fintype.card_congr f.symm
  rw [Fintype.card_coe,e.card_inactive,hL]
  omega

structure Catalog where
  size : ℕ
  entry : ℕ → ℕ

def Catalog.sound (c : Catalog) : Prop := ∀ i < c.size, ¬Feasible (c.entry i)

def Catalog.packed (size payload : ℕ) : Catalog := ⟨size,cell 512 payload⟩

def Catalog.join (a b : Catalog) : Catalog :=
  ⟨a.size+b.size,fun i => if i < a.size then a.entry i else b.entry (i-a.size)⟩

theorem Catalog.sound.join {a b : Catalog} (ha : a.sound) (hb : b.sound) :
    (a.join b).sound := by
  intro i hi
  change i < a.size + b.size at hi
  simp only [Catalog.join]
  split
  · exact ha i (by omega)
  exact hb _ (by omega)

def Catalog.finish (c : Catalog) (g : Raw) (tags D t : ℕ) :=
  let tag := cell 56 tags t
  let i := tag &&& board 11
  small D && decide (i < c.size) &&
    (translate (sourceCode g D) (tag >>> 11) == forced i c.entry)

lemma Catalog.reject {g : Raw} {s : Phases} {D : Type} [Fintype D]
    {y : D → Word9} {A : Catalog} {tags : ℕ}
    (h : A.sound) (ho : OrbitLaw (chosen g s) y) (hd : Fintype.card D ≤ 7) :
    ∀ V t, occupied V s → A.finish g tags V t = true → False := by
  intro V t hv he
  simp only [finish,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,forced_eq] at he
  have hr := source_feasible hv he.1.1 ho hd
  apply h _ he.1.2
  rw [← he.2]
  exact hr.translate _

def validates (g : ℕ) (p : Plan) (tags fuel : ℕ) (A : Catalog) :=
  p.verify (raw g) (A.finish (raw g) tags) fuel

theorem validates_sound {g tags fuel : ℕ} {p : Plan} {A : Catalog}
    (h : A.sound) (hv : validates g p tags fuel A = true) : Excluded g := by
  intro s D _ y hs ha hd ho
  exact Plan.verify_sound hv hs ha (Catalog.reject h ho hd)

end ElevenGeom.Packed
end

open Finset
open scoped Classical Matrix
noncomputable section
namespace ElevenGeom.Packed

abbrev LeftIdx := Fin (2^4)
abbrev RightIdx := Fin (2^5)

def leftValue (q : Word9) (r : LeftIdx) : Bit :=
  (coordinates (q ∘ Fin.castAdd 5) (selector 4 r.val) : Bit)

def rightValue (q : Word9) (c : RightIdx) : Bit :=
  (coordinates (q ∘ Fin.natAdd 4) (selector 5 c.val) : Bit)

def mat (z : ℕ) : Matrix LeftIdx RightIdx Bit :=
  Matrix.of fun r c => atBit z (16*c.val+r.val)

lemma coefficient_split (q : Word9) (r : LeftIdx) (c : RightIdx) :
    coefficient q (16*c.val+r.val) = leftValue q r * rightValue q c := by
  unfold coefficient leftValue rightValue coordinates
  rw [Fin.prod_univ_add (a := 4) (b := 5),Int.cast_mul]
  apply congrArg₂ (· * ·)
  · congr 1
    refine prod_congr rfl fun i _ => ?_
    have ht : (16*c.val+r.val).testBit i.val = r.val.testBit i.val := by
      rw [Nat.testBit_two_pow_mul_add c.val r.isLt i.val,ite_eq_left i.isLt]
    exact congrArg _ ht
  congr 1
  refine prod_congr rfl fun i _ => ?_
  have ht : (16*c.val+r.val).testBit (4+i.val) = c.val.testBit i.val := by
    rw [Nat.testBit_two_pow_mul_add c.val r.isLt (4+i.val)]
    simp
  exact congrArg _ ht

variable {D : Type} [Fintype D]

def leftSide (y : D → Word9) : Matrix LeftIdx (D ⊕ D) Bit :=
  Matrix.of fun r j => leftValue (twice y j) r

def rightSide (y : D → Word9) : Matrix (D ⊕ D) RightIdx Bit :=
  Matrix.of fun j c => rightValue (twice y j) c

lemma Represents.factor {z : ℕ} {y : D → Word9} (h : Represents z y) :
    mat z = leftSide y * rightSide y := by
  ext r c
  have hk : 16*c.val+r.val < 2^9 := by
    have hr : r.val < 16 := r.isLt
    have hc : c.val < 32 := c.isLt
    omega
  rw [mat,Matrix.of_apply,h _ hk]
  simp only [coefficient_split,sum_add_distrib,Matrix.mul_apply,leftSide,rightSide,
    Matrix.of_apply,Fintype.sum_sum_type]
  rfl

def pick (w : ℕ) {n : ℕ} (i : Fin n) : LeftIdx :=
  ⟨cell 4 w i.val,cell_size 4 w i.val⟩

def matrixW (n w : ℕ) : Matrix (Fin n) LeftIdx Bit :=
  Matrix.of fun i a => if a = pick w i then 1 else 0

def matrixH (n h : ℕ) : Matrix RightIdx (Fin n) Bit :=
  Matrix.of fun j i => atBit (cell 32 h i.val) j.val

lemma applyW {B : Type} {n w : ℕ} (p : Matrix LeftIdx B Bit) (i : Fin n) (a : B) :
    (matrixW n w * p) i a = p (pick w i) a := by
  simp [matrixW,Matrix.mul_apply]

def columnImage (z m : ℕ) :=
  parity (fun j => if m.testBit j then cell 16 z j else 0) 32

lemma columnImage_eq {n : ℕ} (z h : ℕ) (i : Fin n) (r : LeftIdx) :
    atBit (columnImage z (cell 32 h i.val)) r.val =
      (mat z * matrixH n h) r i := by
  rw [columnImage,parity_read,Matrix.mul_apply]
  refine sum_congr rfl fun j _ => ?_
  have hr : r.val < 16 := r.isLt
  simp only [matrixH,mat,Matrix.of_apply,atBit,cell_read hr]
  cases hh : (cell 32 h i.val).testBit j.val <;> simp [hh,cell_read hr]

def inverseOK (n z w h : ℕ) :=
  every (fun j => let v := columnImage z (cell 32 h j)
    every (fun i => v.testBit (cell 4 w i) == (i == j)) n) n

theorem inverseOK_sound {n z w h : ℕ} (hp : inverseOK n z w h = true) :
    matrixW n w * mat z * matrixH n h = 1 := by
  ext i j
  have he := every_sound (every_sound hp j.isLt) i.isLt
  rw [Matrix.mul_assoc,applyW,← columnImage_eq,Matrix.one_apply]
  change atBit _ (cell 4 w i.val) = _
  rw [atBit,beq_iff_eq.mp he]
  simp [Fin.ext_iff]

end ElevenGeom.Packed
end

open Finset
open scoped Classical Matrix
noncomputable section
namespace ElevenGeom.Packed

def alpha (h : ℕ) (q : Word9) (i : Fin 14) :=
  ∑ c : RightIdx, rightValue q c * atBit (cell 32 h i.val) c.val

structure Tight (z w h : ℕ) (q : Word9) : Prop where
  row : ∀ c : RightIdx,
    (∑ i : Fin 14, alpha h q i * mat z (pick w i) c) = rightValue q c
  col : ∀ r : LeftIdx,
    (∑ i : Fin 14, atBit (columnImage z (cell 32 h i.val)) r.val *
      leftValue q (pick w i)) = leftValue q r
  diag : (∑ i : Fin 14, alpha h q i * leftValue q (pick w i)) = 1
  off : (∑ i : Fin 14, alpha h q i * leftValue (-q) (pick w i)) = 0

variable {D : Type} [Fintype D] {z w h : ℕ} {y : D → Word9}

theorem Represents.oversize (hr : Represents z y) (hd : Fintype.card D ≤ 7)
    (hp : inverseOK 15 z w h = true) : False := by
  have hi := inverseOK_sound hp
  rw [hr.factor] at hi
  have hl := (pivot_bound hi).trans ((Matrix.rank_mul_le_left _ _).trans
    (leftSide y).rank_le_card_width)
  rw [Fintype.card_fin,Fintype.card_sum] at hl
  omega

theorem Represents.tight (hr : Represents z y) (hd : Fintype.card D ≤ 7)
    (hp : inverseOK 14 z w h = true) (d : D) : Tight z w h (y d) := by
  let A := rightSide y * matrixH 14 h
  let B := matrixW 14 w * leftSide y
  have hi := inverseOK_sound hp
  rw [hr.factor] at hi
  have ht : A * B = 1 := by
    have hs : Fintype.card (D ⊕ D) ≤ Fintype.card (Fin 14) := by
      rw [Fintype.card_fin,Fintype.card_sum]
      omega
    have hh := pivot_eq hi hs
    simpa only [A,B,Matrix.mul_assoc] using hh
  have ha : ∀ i : Fin 14, A (Sum.inl d) i = alpha h (y d) i := fun _ => rfl
  have hb (i : Fin 14) (j : D ⊕ D) : B i j = leftValue (twice y j) (pick w i) :=
    applyW _ _ _
  constructor
  · intro c
    have hh : A * (matrixW 14 w * mat z) = rightSide y := by
      rw [hr.factor,← Matrix.mul_assoc (matrixW _ _),← Matrix.mul_assoc A,ht,Matrix.one_mul]
    have he := congrFun (congrFun hh (Sum.inl d)) c
    rw [Matrix.mul_apply] at he
    simp only [ha,applyW] at he
    exact he
  · intro r
    have hh : (mat z * matrixH 14 h) * B = leftSide y := by
      rw [hr.factor,Matrix.mul_assoc (leftSide y),Matrix.mul_assoc (leftSide y),ht,
        Matrix.mul_one]
    have he := congrFun (congrFun hh r) (Sum.inl d)
    rw [Matrix.mul_apply] at he
    simp only [hb,← columnImage_eq] at he
    exact he
  · have he := (congrFun (congrFun ht (Sum.inl d)) (Sum.inl d)).trans
      (Matrix.one_apply_eq _)
    rw [Matrix.mul_apply] at he
    simp only [ha,hb] at he
    exact he
  · have hn : (Sum.inl d : D ⊕ D) ≠ Sum.inr d := by simp
    have he := (congrFun (congrFun ht (Sum.inl d)) (Sum.inr d)).trans
      (Matrix.one_apply_ne hn)
    rw [Matrix.mul_apply] at he
    simp only [ha,hb] at he
    exact he

end ElevenGeom.Packed
end

open Finset
open scoped Classical Matrix
noncomputable section
namespace ElevenGeom.Packed

def position (q : Word9) := encode 3 (fun j => (q (Fin.ofNat 9 j)).val) 9

def allWords := board (3^9)

lemma allWords_read (q : Word9) : (allWords).testBit (position q) = true :=
  board_read (encode_lt (fun j _ => ZMod.val_lt _))

lemma at_allWords (q : Word9) : atBit allWords (position q) = 1 :=
  (atBit_iff _ _).mpr (allWords_read q)

lemma select_value (f : ℕ → ℕ) (n i top : ℕ) :
    atBit (select f top n) i = atBit top i * ∏ j : Fin n, atBit (f j.val) i := by
  rw [Fin.prod_univ_eq_prod_range (fun j => atBit (f j) i)]
  induction n with
  | zero => simp [select]
  | succ n ih => rw [select,atBit_and,ih,prod_range_succ,mul_assoc]

def basic (i : ℕ) (b : Bool) :=
  variableMask 3 i (fun v => allowed (v : K) b) 9

def gridCell (i : ℕ) (b : Bool) :=
  forced i (fun a => if b then basic a true else basic a false)

lemma gridCell_read (q : Word9) (i : Fin 9) (b : Bool) :
    atBit (gridCell i.val b) (position q) = (trine (q i) b : Bit) := by
  have hg : gridCell i.val b = basic i.val b := by rw [gridCell,forced_eq]; cases b <;> rfl
  have hi : Fin.ofNat 9 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [atBit,hg,basic,position,
    variableMask_read (by decide) (fun j _ => ZMod.val_lt _) i.isLt,hi,
    ZMod.natCast_zmod_val]
  exact (show ∀ (x : K) (c : Bool), (if allowed x c then (1:Bit) else 0) =
    (trine x c : Bit) by decide) _ _

def grid (f : ℕ → Fin 9) (n k : ℕ) (b : Bool) :=
  select (fun i => gridCell (f i).val (k.testBit i ^^ b)) allWords n

lemma grid_read {n : ℕ} (q : Word9) (f : ℕ → Fin 9) (k : ℕ) (b : Bool) :
    atBit (grid f n k b) (position q) =
      (coordinates (fun i : Fin n => (if b then -q else q) (f i.val)) (selector n k) : Bit) := by
  rw [grid,select_value,at_allWords,one_mul,coordinates,Int.cast_prod]
  refine prod_congr rfl fun j _ => ?_
  rw [gridCell_read]
  cases b <;> simp [selector,trine_neg]

def leftGrid (l i : ℕ) (b : Bool) :=
  grid (fun j => order l 9 (Fin.ofNat 9 j)) 4 i b

def rightGrid (l i : ℕ) :=
  grid (fun j => order l 9 (Fin.ofNat 9 (4+j))) 5 i false

def completeGrid (i : ℕ) (b : Bool) := grid (Fin.ofNat 9) 9 i b

lemma leftGrid_read (q : Word9) (l : ℕ) (r : LeftIdx) (b : Bool) :
    atBit (leftGrid l r.val b) (position q) =
      leftValue (if b then -(q ∘ order l 9) else q ∘ order l 9) r := by
  rw [leftGrid,grid_read,leftValue]
  have he (i : Fin 4) : Fin.ofNat 9 i.val = Fin.castAdd 5 i :=
    Fin.ext (Nat.mod_eq_of_lt (by omega))
  cases b <;> simp only [he,ite_true,ite_false,eq_self] <;> rfl

lemma rightGrid_read (q : Word9) (l : ℕ) (r : RightIdx) :
    atBit (rightGrid l r.val) (position q) = rightValue (q ∘ order l 9) r := by
  rw [rightGrid,grid_read,rightValue]
  have he (i : Fin 5) : Fin.ofNat 9 (4+i.val) = Fin.natAdd 4 i :=
    Fin.ext (Nat.mod_eq_of_lt (by omega))
  simp only [he]
  rfl

lemma completeGrid_read (q : Word9) (k : ℕ) (b : Bool) :
    atBit (completeGrid k b) (position q) = coefficient (if b then -q else q) k := by
  rw [completeGrid,grid_read,coefficient]
  have he (i : Fin 9) : Fin.ofNat 9 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simp only [he]

end ElevenGeom.Packed
end

open Finset
open scoped Classical Matrix
noncomputable section
namespace ElevenGeom.Packed

def combination (n : ℕ) (mask : ℕ → Bool) (f : ℕ → ℕ) :=
  parity (fun j => if mask j then f j else 0) n

lemma combination_read (n : ℕ) (mask : ℕ → Bool) (f : ℕ → ℕ) (i : ℕ) :
    atBit (combination n mask f) i =
      ∑ j : Fin n, atBit (f j.val) i * (if mask j.val then (1:Bit) else 0) := by
  rw [combination,parity_read]
  refine sum_congr rfl fun j _ => ?_
  cases he : mask j.val <;> simp [he,atBit_zero]

def alphaGrid (l h i : ℕ) :=
  combination 32 (cell 32 h i).testBit (rightGrid l)

def rowGrid (l z w h c : ℕ) :=
  combination 14 (fun i => z.testBit (16*c+cell 4 w i)) (alphaGrid l h)

def colGrid (l z w h r : ℕ) :=
  combination 14 (fun i => (columnImage z (cell 32 h i)).testBit r)
    (fun i => leftGrid l (cell 4 w i) false)

def pairedGrid (l w h : ℕ) (b : Bool) :=
  parity (fun i => alphaGrid l h i &&& leftGrid l (cell 4 w i) b) 14

lemma alphaGrid_read (q : Word9) (l h : ℕ) (i : Fin 14) :
    atBit (alphaGrid l h i.val) (position q) = alpha h (q ∘ order l 9) i := by
  rw [alphaGrid,combination_read,alpha]
  refine sum_congr rfl fun j _ => ?_
  rw [rightGrid_read q l (j : RightIdx)]
  rfl

lemma rowGrid_read {q : Word9} {l z w h : ℕ} (ht : Tight z w h (q ∘ order l 9))
    (c : RightIdx) :
    atBit (rowGrid l z w h c.val) (position q) = atBit (rightGrid l c.val) (position q) := by
  rw [rowGrid,combination_read,rightGrid_read,← ht.row c]
  refine sum_congr rfl fun i _ => ?_
  rw [alphaGrid_read]
  rfl

lemma colGrid_read {q : Word9} {l z w h : ℕ} (ht : Tight z w h (q ∘ order l 9))
    (r : LeftIdx) :
    atBit (colGrid l z w h r.val) (position q) = atBit (leftGrid l r.val false) (position q) := by
  rw [colGrid,combination_read,leftGrid_read]
  refine Eq.trans ?_ (ht.col r)
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm]
  exact congrArg (_ * ·) (leftGrid_read q l (pick w i) false)

lemma pairedGrid_read {q : Word9} {l z w h : ℕ} (ht : Tight z w h (q ∘ order l 9))
    (b : Bool) :
    atBit (pairedGrid l w h b) (position q) = if b then 0 else 1 := by
  rw [pairedGrid,parity_read]
  have he (i : Fin 14) := leftGrid_read q l (pick w i) b
  simp only [pick] at he
  simp only [atBit_and,alphaGrid_read,he]
  cases b
  · exact ht.diag
  exact ht.off

def same (a b : ℕ) := allWords ^^^ (a ^^^ b)

lemma same_read {a b : ℕ} {q : Word9} (h : atBit a (position q) = atBit b (position q)) :
    (same a b).testBit (position q) = true := by
  rw [← atBit_iff,same,atBit_xor,atBit_xor,at_allWords,h]
  exact (show ∀ x : Bit, 1 + (x+x) = 1 by decide) _

def screening (l z w h : ℕ) (b : Bool) :=
  let main := select (fun c => same (rowGrid l z w h c) (rightGrid l c)) allWords 32
  if b then main &&& select (fun r => same (colGrid l z w h r) (leftGrid l r false))
    (pairedGrid l w h false &&& (allWords ^^^ pairedGrid l w h true)) 16
  else main

lemma screening_read {q : Word9} {l z w h : ℕ} (ht : Tight z w h (q ∘ order l 9))
    (b : Bool) : (screening l z w h b).testBit (position q) = true := by
  have hm : (select (fun c => same (rowGrid l z w h c) (rightGrid l c))
      allWords 32).testBit (position q) = true := by
    rw [select_read]
    exact ⟨allWords_read q,fun c hc => same_read (rowGrid_read ht ⟨c,hc⟩)⟩
  cases b
  · exact hm
  have h0 := (atBit_iff _ _).mp (pairedGrid_read ht false)
  have h1 := (false_of_zero _ _).mp (pairedGrid_read ht true)
  simp only [screening,ite_true,eq_self,Nat.testBit_and,hm,Bool.true_and,select_read]
  refine ⟨?_,fun r hr => same_read (colGrid_read ht ⟨r,hr⟩)⟩
  rw [Nat.testBit_xor,allWords_read,h0,h1]
  rfl

end ElevenGeom.Packed
end

open Finset
open scoped Classical Matrix
noncomputable section
namespace ElevenGeom.Packed

def oneProbe (z code : ℕ) :=
  let w := cell 60 (code >>> 36) 0
  let h := cell 480 (code >>> 96) 0
  forced (cell 36 code 0) fun l =>
  forced (shuffle z l 9) fun a =>
    if code.testBit 576 then
      if inverseOK 15 a w h then 0 else allWords
    else if inverseOK 14 a w h then screening l a w h (code.testBit 577) else allWords

lemma Represents.oneProbe {D : Type} [Fintype D] {z : ℕ} {y : D → Word9}
    (hr : Represents z y) (hd : Fintype.card D ≤ 7) (d : D) (code : ℕ) :
    (ElevenGeom.Packed.oneProbe z code).testBit (position (y d)) = true := by
  have ht := hr.shuffle (cell 36 code 0) le_rfl
  simp only [ElevenGeom.Packed.oneProbe,forced_eq]
  split
  · split
    next h => exact (ht.oversize hd h).elim
    exact allWords_read _
  split
  next h => exact screening_read (ht.tight hd h d) _
  exact allWords_read _

def probes (z tape start n : ℕ) :=
  select (fun j => oneProbe z (cell 578 tape (start+j))) allWords n

lemma Represents.probes {D : Type} [Fintype D] {z : ℕ} {y : D → Word9}
    (hr : Represents z y) (hd : Fintype.card D ≤ 7) (d : D) (tape start n : ℕ) :
    (ElevenGeom.Packed.probes z tape start n).testBit (position (y d)) = true := by
  rw [ElevenGeom.Packed.probes,select_read]
  exact ⟨allWords_read _,fun j _ => hr.oneProbe hd d _⟩

def sourceSum (z terms n : ℕ) :=
  parity (fun i => if z.testBit (cell 9 terms i) then 1 else 0) n

def pairSum (terms n : ℕ) :=
  parity (fun i => forced (cell 9 terms i) fun k =>
    completeGrid k false ^^^ completeGrid k true) n

lemma sourceSum_read (z terms n : ℕ) :
    atBit (sourceSum z terms n) 0 = ∑ i : Fin n, atBit z (cell 9 terms i.val) := by
  rw [sourceSum,parity_read]
  refine sum_congr rfl fun i _ => ?_
  unfold atBit
  cases z.testBit (cell 9 terms i.val) <;> decide

lemma pairSum_read (q : Word9) (terms n : ℕ) :
    atBit (pairSum terms n) (position q) =
      ∑ i : Fin n, (coefficient q (cell 9 terms i.val) + coefficient (-q) (cell 9 terms i.val)) := by
  rw [pairSum,parity_read]
  simp only [forced_eq,atBit_xor,completeGrid_read]
  rfl

def discharge (z valid terms n : ℕ) :=
  (sourceSum z terms n).testBit 0 && ((pairSum terms n &&& valid) == 0)

theorem Represents.impossible {D : Type} [Fintype D] {z : ℕ} {y : D → Word9}
    {valid terms n : ℕ} (hr : Represents z y)
    (hv : ∀ j, valid.testBit (position (y j)) = true)
    (hc : discharge z valid terms n = true) : False := by
  rw [discharge,Bool.and_eq_true,beq_iff_eq,← atBit_iff,sourceSum_read] at hc
  have hh (j : D) : atBit (pairSum terms n) (position (y j)) = 0 := by
    have hw := congrArg (fun v => atBit v (position (y j))) hc.2
    simpa only [atBit_and,(atBit_iff _ _).mpr (hv j),mul_one,atBit_zero] using hw
  have he : (∑ i : Fin n, atBit z (cell 9 terms i.val)) = 0 := by
    simp only [fun i : Fin n => hr _ (cell_size 9 terms i.val)]
    rw [sum_comm]
    exact sum_eq_zero fun j _ => (pairSum_read (y j) terms n).symm.trans (hh j)
  exact zero_ne_one (he.symm.trans hc.1)

end ElevenGeom.Packed
end

open Finset
open scoped Classical Matrix
noncomputable section
namespace ElevenGeom.Packed

structure Page where
  count : ℕ
  tensors : ℕ
  headers : ℕ
  tape : ℕ

def Page.catalog (p : Page) := Catalog.packed p.count p.tensors

def checkOne (z header tape : ℕ) :=
  let start := cell 16 header 0
  let n := cell 4 header 4
  let m := cell 4 header 5
  discharge z (probes z tape start n) (header >>> 24) m

def Page.check (p : Page) :=
  every (fun i => forced (p.catalog.entry i) fun z =>
    checkOne z (cell 96 p.headers i) p.tape) p.count

theorem checkOne_sound {z header tape : ℕ} (hc : checkOne z header tape = true) :
    ¬Feasible z := by
  rintro ⟨D,hD,y,hd,hr⟩
  exact hr.impossible (fun j => hr.probes hd j _ _ _) hc

theorem Page.sound {p : Page} (h : p.check = true) : p.catalog.sound := by
  intro i hi
  have he := every_sound h hi
  simp only [forced_eq] at he
  exact checkOne_sound he

end ElevenGeom.Packed
end

open Finset
open scoped Classical Matrix
noncomputable section
namespace ElevenGeom.Packed

def augment (z aux : ℕ) := (z &&& board 512) ||| (aux <<< 512)

def hasRank (z aux pivots n : ℕ) := guided 16 (32+n) pivots (augment z aux)

lemma aug_read (z aux : ℕ) (c : RightIdx) (r : LeftIdx) :
    atBit (cell 16 (augment z aux) c.val) r.val = mat z r c := by
  have hr : r.val < 16 := r.isLt
  have hc : c.val < 32 := c.isLt
  have hb : 16*c.val+r.val < 512 := by omega
  simp only [atBit,cell_read hr,augment,Nat.testBit_or,Nat.testBit_and,
    board_read hb,Nat.testBit_shiftLeft,show ¬ 16*c.val + r.val ≥ 512 by omega,
    decide_false,Bool.false_and,Bool.or_false,Bool.and_true]
  rfl

variable {D : Type} [Fintype D] {y : D → Word9} {z aux pivots n : ℕ}

def augmentedLeft (y : D → Word9) (z aux n : ℕ) :
    Matrix ((D ⊕ D) ⊕ Fin n) LeftIdx Bit :=
  Matrix.of (Sum.elim (leftSide y)ᵀ
    (fun j r => atBit (cell 16 (augment z aux) (32+j.val)) r.val))

lemma Represents.augmented (hr : Represents z y) (hp : hasRank z aux pivots n = true) :
    (augmentedLeft y z aux n).rank = 16 := by
  suffices (augmentedLeft y z aux n).rank = Fintype.card LeftIdx by
    rw [Fintype.card_fin] at this
    exact this
  apply rank_full_of_kernel
  intro u hu
  have hx : (leftSide y)ᵀ *ᵥ u = 0 := by
    funext j
    exact congrFun hu (Sum.inl j)
  have hz : (mat z)ᵀ *ᵥ u = 0 := by
    rw [hr.factor,Matrix.transpose_mul,← Matrix.mulVec_mulVec,hx,Matrix.mulVec_zero]
  apply guided_sound hp
  intro j hj
  by_cases hc : j < 32
  · let c : RightIdx := ⟨j,hc⟩
    refine Eq.trans ?_ (congrFun hz c)
    unfold Matrix.mulVec dotProduct
    exact sum_congr rfl fun r _ => congrArg (· * u r) (aug_read z aux c r)
  let i : Fin n := ⟨j-32,by omega⟩
  have hi : 32+i.val = j := by simp [i,Nat.add_sub_of_le (Nat.le_of_not_lt hc)]
  have h : ∑ r : LeftIdx, atBit (cell 16 (augment z aux) (32+i.val)) r.val * u r = 0 :=
    congrFun hu (Sum.inr i)
  rwa [hi] at h

def inRows (z : ℕ) (q : Word9) : Prop :=
  ∃ u : LeftIdx → Bit, u ᵥ* mat z = rightValue q

theorem Represents.inRows (hr : Represents z y) (hd : Fintype.card D ≤ 7)
    (hn : n ≤ 2) (hp : hasRank z aux pivots n = true) :
    n = 2 ∧ ∀ d, ElevenGeom.Packed.inRows z (y d) := by
  have hh := hr.augmented hp
  have hu := (augmentedLeft y z aux n).rank_le_card_height
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin] at hu
  refine ⟨by omega,fun d => ?_⟩
  have hfull : (augmentedLeft y z aux n).rank = Fintype.card ((D ⊕ D) ⊕ Fin n) := by
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin]
    omega
  let t : D ⊕ D → Bit := Pi.single (Sum.inl d) 1
  obtain ⟨u,hu⟩ := Matrix.mulVec_surjective_iff_rank_eq_card.mpr hfull (Sum.elim t 0)
  have h1 : u ᵥ* leftSide y = t := by
    rw [← Matrix.mulVec_transpose]
    funext j
    exact congrFun hu (Sum.inl j)
  refine ⟨u,?_⟩
  rw [hr.factor,← Matrix.vecMul_vecMul,h1]
  unfold t
  rw [Matrix.single_vecMul,one_smul]
  rfl

end ElevenGeom.Packed
end

open Finset
open scoped Classical Matrix
noncomputable section
namespace ElevenGeom.Packed

def rowCombo (z w n : ℕ) := parity (fun j => cell 16 z (cell 5 w j)) n

def wordCombo (l w n : ℕ) :=
  parity (fun j => forced (cell 5 w j) (rightGrid l)) n

lemma inRows.combo {q : Word9} {z l : ℕ} (h : inRows z (q ∘ order l 9))
    {w n : ℕ} (hc : rowCombo z w n = 0) :
    atBit (wordCombo l w n) (position q) = 0 := by
  obtain ⟨u,hu⟩ := h
  let cols (j : Fin n) : RightIdx := ⟨cell 5 w j.val,cell_size 5 w j.val⟩
  have he : ∀ r : LeftIdx, (∑ j : Fin n, mat z r (cols j)) = 0 := by
    intro r
    have ht : atBit (rowCombo z w n) r.val = 0 := by rw [hc,atBit_zero]
    rw [rowCombo,parity_read] at ht
    refine Eq.trans ?_ ht
    refine sum_congr rfl fun j _ => ?_
    have hr : r.val < 16 := r.isLt
    simp only [mat,Matrix.of_apply,cols,atBit,cell_read hr]
  rw [wordCombo,parity_read]
  have hy : (∑ j : Fin n, rightValue (q ∘ order l 9) (cols j)) = 0 := by
    rw [← hu]
    simp only [Matrix.vecMul,dotProduct]
    rw [sum_comm]
    simp only [← Finset.mul_sum,he,mul_zero,sum_const_zero]
  refine Eq.trans ?_ hy
  exact sum_congr rfl fun j _ => rightGrid_read q l (cols j)

def prune (l z formCode : ℕ) :=
  let w := formCode >>> 4
  let n := formCode &&& 15
  if rowCombo z w n = 0 then allWords ^^^ wordCombo l w n else allWords

lemma inRows.prune {q : Word9} {z l : ℕ} (h : inRows z (q ∘ order l 9)) (formCode : ℕ) :
    (ElevenGeom.Packed.prune l z formCode).testBit (position q) = true := by
  rw [ElevenGeom.Packed.prune]
  split
  next he =>
    rw [Nat.testBit_xor,allWords_read,(false_of_zero _ _).mp (h.combo he)]
    rfl
  exact allWords_read _

def sparseFilter (l z aux pivots forms start count : ℕ) :=
  if count = 0 then
    if hasRank z aux pivots 1 then 0 else allWords
  else if hasRank z aux pivots 2 then
    select (fun i => prune l z (cell 64 forms (start+i))) allWords count
  else allWords

def sparseProbe (z code forms : ℕ) :=
  let aux := cell 32 (code >>> 36) 0
  let pivots := cell 96 (code >>> 68) 0
  let count := cell 4 code 41
  let start := code >>> 168
  forced (cell 36 code 0) fun l =>
    forced (shuffle z l 9) fun a => sparseFilter l a aux pivots forms start count

lemma Represents.sparseProbe {D : Type} [Fintype D] {z : ℕ} {y : D → Word9}
    (hr : Represents z y) (hd : Fintype.card D ≤ 7) (d : D) (code forms : ℕ) :
    (ElevenGeom.Packed.sparseProbe z code forms).testBit (position (y d)) = true := by
  have ht := hr.shuffle (cell 36 code 0) le_rfl
  simp only [ElevenGeom.Packed.sparseProbe,forced_eq,sparseFilter]
  split
  · split
    next h => exact False.elim (by have := (ht.inRows hd (by decide) h).1; contradiction)
    exact allWords_read _
  split
  next h =>
    rw [select_read]
    exact ⟨allWords_read _,fun _ _ => ((ht.inRows hd le_rfl h).2 d).prune _⟩
  exact allWords_read _

end ElevenGeom.Packed
end

open Finset
open scoped Classical Matrix
noncomputable section
namespace ElevenGeom.Packed

structure SparsePage where
  count : ℕ
  tensors : ℕ
  headers : ℕ
  tape : ℕ
  forms : ℕ

def SparsePage.catalog (p : SparsePage) := Catalog.packed p.count p.tensors

def sparseProbes (z tape forms start n : ℕ) :=
  select (fun j => sparseProbe z (cell 184 tape (start+j)) forms) allWords n

def sparseCheck (z header tape forms : ℕ) :=
  let start := cell 16 header 0
  let n := cell 4 header 4
  let m := cell 4 header 5
  discharge z (sparseProbes z tape forms start n) (header >>> 24) m

def SparsePage.check (p : SparsePage) :=
  every (fun i => forced (p.catalog.entry i) fun z =>
    sparseCheck z (cell 96 p.headers i) p.tape p.forms) p.count

theorem sparseCheck_sound {z header tape forms : ℕ}
    (hc : sparseCheck z header tape forms = true) : ¬Feasible z := by
  rintro ⟨D,hD,y,hd,hr⟩
  unfold sparseCheck at hc
  refine hr.impossible ?_ hc
  intro d
  rw [sparseProbes,select_read]
  exact ⟨allWords_read _,fun _ _ => hr.sparseProbe hd d _ _⟩

theorem SparsePage.sound {p : SparsePage} (h : p.check = true) : p.catalog.sound := by
  intro i hi
  have he := every_sound h hi
  simp only [forced_eq] at he
  exact sparseCheck_sound he

end ElevenGeom.Packed
end
