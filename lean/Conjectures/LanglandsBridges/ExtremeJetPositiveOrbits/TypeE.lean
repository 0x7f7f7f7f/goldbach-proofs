import Mathlib
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.GroupComm
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Operators
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Positive
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.RootAction
import Conjectures.LanglandsBridges.ExtremeJetPositiveOrbits.PositiveWords

/-!
The simply laced cases in characteristic three.

Extend the rank seven lattice by zero and transfer the verified rank eight
relations to the supplied signed basis. The reused Goldbach modules in
E8IntegralCartanObstruction are licensed under Apache-2.0.
-/

section

/-!
The E₇ lattice is the coordinate sublattice of E₈ obtained by setting
the last entry to zero.  In both ranks we use the simple roots of E₈.
The E₈ lattice results are from the verified Goldbach library
E8IntegralCartanObstruction, licensed under Apache-2.0.
-/
noncomputable section
open scoped Classical
namespace Jet.Exc

variable (D : Jet.Data)

def pad {r : ℕ} : (Fin r → ℤ) →+ EIC.L where
  toFun a i := if h : i.val < r then a ⟨i.val, h⟩ else 0
  map_zero' := by funext i; simp
  map_add' a b := by funext i; simp; split <;> simp

def idx (i : Fin D.r) : EIC.I :=
  ⟨i.val, by have hi := i.isLt; have h := D.cases; omega⟩

theorem idx_inj : Function.Injective (idx D) :=
  fun _ _ h => Fin.ext (congrArg (fun i : EIC.I => i.val) h)

theorem pad_idx (a : D.V) (i : Fin D.r) : pad a (idx D i) = a i := by
  simp [pad, idx]

theorem pad_inj : Function.Injective (pad (r := D.r)) := by
  intro a b h
  funext i
  simpa only [pad_idx] using congrFun h (idx D i)

theorem pad_e (i : Fin D.r) : pad (D.e i) = EIC.e (idx D i) := by
  funext j
  by_cases hj : j.val < D.r
  · have he : idx D ⟨j.val, hj⟩ = j := Fin.ext rfl
    rw [← he, pad_idx]
    simp [Jet.Data.e, EIC.e, (idx_inj D).eq_iff]
  · have hn : idx D i ≠ j := fun h => hj (h ▸ show (idx D i).val < D.r from i.isLt)
    simp [pad, hj, EIC.e, hn]

set_option maxHeartbeats 5000000 in
private theorem form_seven (a b : Fin 7 → ℤ) :
    Jet.form 3 a b = EIC.D (pad a) (pad b) := by
  norm_num [Jet.form, Jet.lengthAt, Jet.edgeAt, EIC.D, EIC.I, Fin.sum_univ_succ, pad]
  ring

set_option maxHeartbeats 5000000 in
private theorem form_eight (a b : Fin 8 → ℤ) :
    Jet.form 3 a b = EIC.D (pad a) (pad b) := by
  norm_num [Jet.form, Jet.lengthAt, Jet.edgeAt, EIC.D, EIC.I, Fin.sum_univ_succ, pad]
  ring

theorem form_eq (hp : D.p = 3) (a b : D.V) :
    D.B a b = EIC.D (pad a) (pad b) := by
  have hr : D.r = 7 ∨ D.r = 8 := by have h := D.cases; omega
  change Jet.form D.p a b = EIC.D (pad a) (pad b)
  rw [hp]
  change Fin D.r → ℤ at a b
  revert a b
  rcases hr with hr | hr
  · rw [hr]
    exact form_seven
  · rw [hr]
    exact form_eight

theorem len_eq (hp : D.p = 3) (i : Fin D.r) : D.len i = 1 := by
  simp [Jet.Data.len, Jet.lengthAt, hp]

theorem rt_iff (hp : D.p = 3) (a : D.V) : D.rt a ↔ EIC.Rt (pad a) := by
  have h (b : D.V) : b ∈ Set.range D.a ↔ (∀ i, 0 ≤ b i) ∧ EIC.Rt (pad b) := by
    have he : Jet.form D.p b b = EIC.D (pad b) (pad b) := form_eq D hp b b
    rw [D.arr, he]
    norm_num [hp, EIC.Rt]
  constructor
  · rintro (ha | ha)
    · exact ((h _).mp ha).2
    · simpa only [map_neg, neg_neg] using EIC.rt_neg ((h _).mp ha).2
  · intro ha
    rcases lt_or_gt_of_ne (EIC.bruhatRoots.ht_ne _ ha) with hn | hn
    · right
      apply (h _).mpr
      rw [map_neg]
      refine ⟨fun i => ?_, EIC.rt_neg ha⟩
      simpa only [pad_idx, Pi.neg_apply, neg_nonneg] using EIC.rt_neg_coord ha hn (idx D i)
    · left
      exact (h _).mpr ⟨fun i => by simpa only [pad_idx] using EIC.rt_pos ha hn (idx D i), ha⟩

theorem norm_one (hp : D.p = 3) {a : D.V} (ha : D.rt a) : D.B a a = 1 := by
  rw [form_eq D hp]
  exact (rt_iff D hp _).mp ha

theorem pad_refl (hp : D.p = 3) (i : Fin D.r) (a : D.V) :
    pad (D.refl i a) = EIC.refl (EIC.e (idx D i)) (pad a) := by
  rw [Jet.Data.refl, len_eq D hp, Int.ediv_one, map_sub, map_zsmul, form_eq D hp,
      form_eq D hp, pad_e, add_comm]
  rfl

end Jet.Exc

end
end

section

/-!
We calculate in the E₈ adjoint module on a set of independent vectors.
For E₇ their span is the smaller adjoint module.  Checking columns avoids
any choice of an order on the roots, or a complement to that span.
-/
noncomputable section
open scoped Classical
namespace Jet.Exc
variable (D : Jet.Data)

def vec (k : Type) [Field k] : D.J → EIC.Space k :=
  Sum.elim (fun i => EIC.cor k (EIC.e (idx D i)))
    (fun j => EIC.rv k (pad (D.root (.inr j))))

variable {k : Type} [Field k]

def read (hp : D.p = 3) (l : D.J) : EIC.Space k →ₗ[k] k where
  toFun v := match l with
    | .inl i => v.1 (idx D i)
    | .inr j => v.2 ⟨pad (D.root (.inr j)), (rt_iff D hp _).mp (D.rt_root j)⟩
  map_add' v w := by cases l <;> rfl
  map_smul' z v := by cases l <;> rfl

theorem root_eq (j l : Bool × D.I) : D.root (.inr j) = D.root (.inr l) ↔ j = l :=
  D.root_inr_injective.eq_iff

theorem read_vec (hp : D.p = 3) (l j : D.J) :
    read D hp l (vec D k j) = if l = j then 1 else 0 := by
  cases l <;> cases j <;> simp [read, vec, EIC.cor, EIC.cart, EIC.rv, EIC.e,
    (idx_inj D).eq_iff, (pad_inj D).eq_iff, root_eq, eq_comm]

def Acts (M : Matrix D.J D.J k) (A : EIC.Op k) : Prop :=
  ∀ j, ∑ l, M l j • vec D k l = A (vec D k j)

variable {D} {M N : Matrix D.J D.J k} {A B : EIC.Op k}

theorem Acts.entry (h : Acts D M A) (hp : D.p = 3) (l j : D.J) :
    M l j = read D hp l (A (vec D k j)) := by
  rw [← h j, map_sum]
  simp [map_smul, read_vec]

theorem Acts.eq (h : Acts D M A) (h' : Acts D N B) (hp : D.p = 3) (e : A = B) :
    M = N := by
  ext l j
  rw [h.entry hp, h'.entry hp, e]

theorem Acts.mul (h : Acts D M A) (h' : Acts D N B) : Acts D (M * N) (A * B) := by
  intro j
  simp only [Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm, mul_apply_eq_comp, ← h' j, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, ← h m, Finset.smul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [smul_smul, mul_comm]

theorem Acts.vecMul (h : Acts D M A) (hp : D.p = 3) {l j : D.J} {c : k}
    (he : A (vec D k j) = c • vec D k l) (f : D.J → k) :
    Matrix.vecMul f M j = c * f l := by
  simp [Matrix.vecMul, dotProduct, h.entry hp, he, map_smul, read_vec, mul_comm]

end Jet.Exc

end
end

section

/-!
The norm of b + d • a determines all terms of the frozen root string.
For nonopposite roots the only possible contribution has d = 1,
and then there are no predecessors on that string.
-/
noncomputable section
open scoped Classical
namespace Jet.Exc

variable (D : Jet.Data) {a b : D.V}

theorem root_norm_le (hp : D.p = 3) (l : D.J) :
    EIC.D (pad (D.root l)) (pad (D.root l)) ≤ 1 := by
  cases l with
  | inl i =>
    change EIC.D (pad (0 : D.V)) (pad (0 : D.V)) ≤ 1
    rw [map_zero, EIC.D_zero_left]
    decide
  | inr j => exact le_of_eq ((rt_iff D hp _).mp (D.rt_root j))

theorem norm_line (hp : D.p = 3) (ha : D.rt a) (hb : D.rt b) (d : ℤ) :
    EIC.D (pad (b + d • a)) (pad (b + d • a)) =
      1 + d * (d + EIC.ip (pad a) (pad b)) := by
  have hau : EIC.D (pad a) (pad a) = 1 := (rt_iff D hp _).mp ha
  have hbu : EIC.D (pad b) (pad b) = 1 := (rt_iff D hp _).mp hb
  simp only [map_add, map_zsmul, EIC.D_add_left, EIC.D_add_right, EIC.D_smul_left,
    EIC.D_smul_right, hau, hbu, EIC.ip]
  ring

theorem line_lower (hp : D.p = 3) (ha : D.rt a) (hb : D.rt b) (hne : b ≠ -a) :
    -1 ≤ EIC.ip (pad a) (pad b) := by
  have hau := (rt_iff D hp _).mp ha
  have hbu := (rt_iff D hp _).mp hb
  by_cases he : b = a
  · rw [he, EIC.ip_self hau]
    decide
  · exact (EIC.ip_bound hau hbu (fun h => he (pad_inj D h))
      (by rw [← map_neg]; exact fun h => hne (pad_inj D h))).1

theorem line_only (hp : D.p = 3) (ha : D.rt a) (hb : D.rt b) (hne : b ≠ -a)
    (l : D.J) (d : ℕ) (hd : 1 ≤ d) (he : D.root l = b + d • a) :
    d = 1 ∧ D.rt (a + b) := by
  have hn := root_norm_le D hp l
  rw [he, ← Nat.cast_smul_eq_nsmul ℤ, norm_line D hp ha hb] at hn
  have hlow := line_lower D hp ha hb hne
  have huv : (d : ℤ) + EIC.ip (pad a) (pad b) ≤ 0 := by
    by_contra! h
    have hh := mul_pos (show (0 : ℤ) < d by omega) h
    omega
  rw [rt_iff D hp, map_add, EIC.rt_add_iff ((rt_iff D hp _).mp ha) ((rt_iff D hp _).mp hb)]
  omega

theorem no_predecessor (hp : D.p = 3) (ha : D.rt a) (hb : D.rt b)
    (hs : D.rt (a + b)) :
    ((Finset.range 3).filter (fun i => D.rt (b - (i + 1) • a))).card = 0 := by
  rw [rt_iff D hp, map_add, EIC.rt_add_iff ((rt_iff D hp _).mp ha)
    ((rt_iff D hp _).mp hb)] at hs
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro i hi
  have ht := (rt_iff D hp _).mp (Finset.mem_filter.mp hi).2
  rw [EIC.Rt, sub_eq_add_neg, ← Nat.cast_smul_eq_nsmul ℤ, ← neg_smul,
    norm_line D hp ha hb, hs] at ht
  have hm : (0 : ℤ) < (i + 1 : ℕ) := by omega
  nlinarith


theorem line_sum {k : Type} [CommRing k] (hp : D.p = 3) (ha : D.rt a) (hb : D.rt b)
    (hne : b ≠ -a) (l : D.J) (z : k) :
    (∑ d ∈ Finset.Icc (1 : ℕ) 3,
      if D.root l = b + d • a then
        (if D.B a b % 2 = 0 then (1 : k) else -1) *
          (Nat.choose (((Finset.range 3).filter (fun i => D.rt (b - (i + 1) • a))).card + d) d : k) *
          z ^ d
      else 0) =
    if D.rt (a + b) then
      if D.root l = a + b then z * EIC.sign k (pad a) (pad b) else 0
    else 0 := by
  rw [Finset.sum_eq_single 1]
  · rw [one_smul, add_comm b]
    by_cases hs : D.rt (a + b)
    · rw [ite_eq_left hs, no_predecessor D hp ha hb hs, EIC.sign, form_eq D hp]
      simp [mul_comm]
    · have he : D.root l ≠ a + b := by
        intro he
        apply hs
        apply (line_only D hp ha hb hne l 1 le_rfl _).2
        rwa [one_smul, add_comm b]
      rw [ite_eq_right he, ite_eq_right hs]
  · intro d hd hne'
    exact ite_eq_right (fun he => hne' (line_only D hp ha hb hne l d (Finset.mem_Icc.mp hd).1 he).1)
  · simp

end Jet.Exc

end
end

section

/-!
We identify a step on each Cartan and signed-root column with the
adjoint root operator.  The short formulas below use the calculations
in E8IntegralCartanObstruction.ReflectOp and .GroupComm, Apache-2.0.
-/
noncomputable section
open scoped Classical
namespace Jet.Exc
variable (D : Jet.Data) {k : Type} [Field k] {a b : D.V}

theorem cart_sum (k : Type) [Field k] (a : D.V) :
    ∑ i : Fin D.r, (a i : k) • vec D k (.inl i) = EIC.cor k (pad a) := by
  apply Prod.ext
  · funext j
    by_cases hj : j.val < D.r
    · have he : idx D ⟨j.val, hj⟩ = j := Fin.ext rfl
      rw [← he]
      simp [vec, EIC.cor, EIC.cart, EIC.e, Prod.fst_sum, Finset.sum_apply,
        (idx_inj D).eq_iff, pad_idx]
    · have hn (i : Fin D.r) : idx D i ≠ j :=
        fun h => hj (h ▸ show (idx D i).val < D.r from i.isLt)
      simp [vec, EIC.cor, EIC.cart, EIC.e, Prod.fst_sum, Finset.sum_apply, hn, pad, hj]
  · simp [vec, EIC.cor, EIC.cart, Prod.snd_sum]

theorem root_sum (ha : D.rt a) (c : k) :
    ∑ j : Bool × D.I, (if D.root (.inr j) = a then c else 0) • vec D k (.inr j) =
      c • EIC.rv k (pad a) := by
  obtain ⟨j, rfl⟩ := D.rt_exists ha
  simp [root_eq, ite_smul, vec]

theorem delta_sum (ha : D.rt a) (c : k) :
    ∑ j : D.J, (if D.root j = a then c else 0) • vec D k j =
      c • EIC.rv k (pad a) := by
  have hn : (0 : D.V) ≠ a := by
    intro he
    apply D.rt_ht_ne ha
    simp [← he, Jet.Data.ht]
  rw [Fintype.sum_sum_type, root_sum D ha]
  rw [add_eq_right]
  exact Finset.sum_eq_zero fun i _ => by
    change (if (0 : D.V) = a then c else 0) • vec D k (.inl i) = 0
    rw [ite_eq_right hn, zero_smul]

theorem identity_sum (j : D.J) (f : D.J → k) :
    ∑ l : D.J, ((if l = j then 1 else 0) + f l) • vec D k l =
      vec D k j + ∑ l : D.J, f l • vec D k l := by
  simp [add_smul, Finset.sum_add_distrib, ite_smul]

theorem vec_cart (k : Type) [Field k] (i : Fin D.r) :
    vec D k (.inl i) = EIC.cor k (EIC.e (idx D i)) := rfl

theorem vec_root (k : Type) [Field k] (j : Bool × D.I) :
    vec D k (.inr j) = EIC.rv k (pad (D.root (.inr j))) := rfl

private theorem step_cart (hp : D.p = 3) (ha : D.rt a) (t : k) (i : Fin D.r) :
    ∑ l, D.step a t l (.inl i) • vec D k l = EIC.x (pad a) t (vec D k (.inl i)) := by
  simp only [Jet.Data.step, Matrix.of_apply, identity_sum]
  rw [delta_sum D ha, len_eq D hp, Int.ediv_one, form_eq D hp, form_eq D hp, pad_e]
  have hc : EIC.coord (EIC.cor k (EIC.e (idx D i))) (-pad a) = 0 := EIC.coord_cart _ _
  rw [vec_cart, EIC.x_apply, EIC.rootOp_cor, smul_smul, mul_comm t, EIC.ip,
    hc, zero_smul, smul_zero, add_zero]

private theorem step_opp (hp : D.p = 3) (ha : D.rt a) (t : k) (j : Bool × D.I)
    (he : D.root (.inr j) = -a) :
    ∑ l, D.step a t l (.inr j) • vec D k l = EIC.x (pad a) t (vec D k (.inr j)) := by
  have hcs : ∑ i : Fin D.r, (-(a i : k) * t) • vec D k (.inl i) =
      -(t • EIC.cor k (pad a)) := by
    rw [← cart_sum D k a, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [neg_mul, neg_smul, smul_smul, mul_comm]
  have hu := (rt_iff D hp _).mp ha
  simp only [Jet.Data.step, Matrix.of_apply, identity_sum, ite_eq_left he]
  rw [Fintype.sum_sum_type]
  simp only [len_eq D hp, norm_one D hp ha, mul_one, Int.ediv_one, root_sum D ha, hcs]
  rw [vec_root, he, map_neg, EIC.x_apply, EIC.rootOp_rv k hu (EIC.rt_neg hu),
    ite_eq_left rfl, EIC.coord_rv k _ (EIC.rt_neg hu), ite_eq_left rfl, one_smul,
    smul_neg, add_assoc]

private theorem step_other (hp : D.p = 3) (ha : D.rt a) (t : k) (j : Bool × D.I)
    (he : D.root (.inr j) ≠ -a) :
    ∑ l, D.step a t l (.inr j) • vec D k l = EIC.x (pad a) t (vec D k (.inr j)) := by
  have hu := (rt_iff D hp _).mp ha
  have hv := (rt_iff D hp _).mp (D.rt_root j)
  have hneg : pad (D.root (.inr j)) ≠ -pad a := by
    rw [← map_neg]
    exact fun h => he (pad_inj D h)
  have ht : EIC.Rt (pad a + pad (D.root (.inr j))) ↔ D.rt (a + D.root (.inr j)) := by
    rw [rt_iff D hp, map_add]
  simp only [Jet.Data.step, Matrix.of_apply, identity_sum, ite_eq_right he,
    line_sum D hp ha (D.rt_root j) he]
  rw [vec_root, EIC.x_apply, EIC.rootOp_rv k hu hv, ite_eq_right hneg,
    EIC.coord_rv k _ (EIC.rt_neg hu), ite_eq_right (Ne.symm hneg),
    zero_smul, smul_zero, add_zero]
  by_cases hs : D.rt (a + D.root (.inr j))
  · rw [ite_eq_left (ht.mpr hs)]
    simp only [ite_eq_left hs, delta_sum D hs, map_add, smul_smul]
  · rw [ite_eq_right (mt ht.mp hs)]
    simp [hs]

theorem step_acts (hp : D.p = 3) (ha : D.rt a) (t : k) :
    Acts D (D.step a t) (EIC.x (pad a) t) := by
  rintro (i | j)
  · exact step_cart D hp ha t i
  · by_cases he : D.root (.inr j) = -a
    · exact step_opp D hp ha t j he
    · exact step_other D hp ha t j he

end Jet.Exc

end
end

section

/-!
Transfer the verified E₈ group relations to the frozen matrices in
characteristic three. Source of the group identities and the formulas
for reflection representatives: Goldbach E8IntegralCartanObstruction,
.GroupComm, .Elementary and .ReflectOp, Apache-2.0.
-/
noncomputable section
open scoped Classical
namespace Jet.Exc

variable (D : Jet.Data) {k : Type} [Field k]

theorem rep_acts (hp : D.p = 3) (i : Fin D.r) (t : k) :
    Acts D (D.nRep i t) (EIC.nRep (EIC.x (K := k)) (idx D i) t) := by
  have he := step_acts D hp (D.rt_e i) t
  have hm := step_acts D hp (D.rt_neg (D.rt_e i)) t⁻¹
  rw [pad_e] at he
  rw [map_neg, pad_e] at hm
  exact (he.mul hm).mul he

theorem rt_refl (hp : D.p = 3) (i : Fin D.r) {a : D.V} (ha : D.rt a) :
    D.rt (D.refl i a) := by
  rw [rt_iff D hp, pad_refl D hp]
  exact EIC.rt_refl (EIC.rt_e _) ((rt_iff D hp _).mp ha)

end Jet.Exc

namespace Jet.Data
open Jet.Exc

theorem wordLaws3 (D : Jet.Data) {k : Type} [Field k] [CharP k D.p] (hp : D.p = 3) :
    D.WordLaws k := by
  have : CharP k 3 := hp ▸ (inferInstance : CharP k D.p)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha z u
    exact ((step_acts D hp ha z).mul (step_acts D hp ha u)).eq
      (step_acts D hp ha (z + u)) hp (EIC.x_add _ ((rt_iff D hp _).mp ha) z u)
  · intro a b ha hb hpa hpb hne z u
    have hab : b ≠ -a := by
      intro he
      rw [he, ht_neg] at hpb
      omega
    have hn : pad b ≠ -pad a := by
      rw [← map_neg]
      exact fun h => hab (pad_inj D h)
    have haz := step_acts D hp ha z
    have hbu := step_acts D hp hb u
    rcases EIC.x_comm (pad a) (pad b) ((rt_iff D hp _).mp ha) ((rt_iff D hp _).mp hb)
        (fun h => hne (pad_inj D h)) hn z u with h | ⟨hc, v, h⟩
    · refine ⟨1, Submonoid.one_mem _, ?_⟩
      rw [mul_one]
      exact (haz.mul hbu).eq (hbu.mul haz) hp h
    · rw [← map_add] at hc h
      have hs := (rt_iff D hp _).mpr hc
      refine ⟨D.step (a + b) v, Submonoid.subset_closure
        ⟨a + b, hs, (D.ht_add a b).ge, v, rfl⟩, ?_⟩
      exact (haz.mul hbu).eq ((hbu.mul (step_acts D hp hs v)).mul haz) hp h
  · intro i t ht a ha z
    obtain ⟨u, hu⟩ := EIC.nRep_x (idx D i) t ht _ ((rt_iff D hp _).mp ha) z
    have H := rep_acts D hp i t
    refine ⟨u, (H.mul (step_acts D hp ha z)).eq
      ((step_acts D hp (rt_refl D hp i ha) u).mul H) hp ?_⟩
    rw [pad_refl D hp]
    exact hu
  · intro i t ht j
    obtain ⟨l, hl⟩ := D.rt_exists (rt_refl D hp i (D.rt_root j))
    obtain ⟨c, hc, he⟩ := EIC.nRep_rv (idx D i) t ht _ ((rt_iff D hp _).mp (D.rt_root j))
    refine ⟨l, hl, c, hc, (rep_acts D hp i t).vecMul hp ?_⟩
    rw [vec_root, vec_root, hl, pad_refl D hp]
    exact he

end Jet.Data

end
end
