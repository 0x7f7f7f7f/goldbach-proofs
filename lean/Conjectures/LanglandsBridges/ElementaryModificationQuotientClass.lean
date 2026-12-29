import Mathlib.Algebra.Algebra.Pi
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option maxHeartbeats 750000 in

theorem Conjectures.LanglandsBridges.ElementaryModificationQuotientClass : (by
  classical
  exact
    ∀ (A I P : Type) [CommRing A] [Fintype I]
      (a : I → A) (t : A) (S : P → Type)
      [∀ p, CommRing (S p)] [∀ p, Algebra A (S p)]
      (J : P → Type) (idx : ∀ p, J p → I)
      (ev : ∀ p, S p →ₐ[A] (J p → A)),
      (∀ p, Function.Surjective (ev p)) →
      (∀ i, ∃ p j, idx p j = i) →
      let T := fun p => algebraMap A (S p) t
      let cond := fun p (v : S p × S p) =>
        ∀ j, ev p v.1 j = a (idx p j) * ev p v.2 j
      let E := fun p => {v : S p × S p // cond p v}
      let q := fun p (x : E p) => x.val.2 + T p * x.val.1
      let L := fun p => {z : S p // ev p z = 0}
      let inc := fun p (z : S p) => (z, -(T p * z))
      let D := fun i => 1 + t * a i
      ((∀ p, Function.Surjective (q p)) ↔ ∀ i, IsUnit (D i)) ∧
      ((∀ i, IsUnit (D i)) →
        ∃! d : I → A,
          (∀ i, D i * d i = a i) ∧
          (∀ i, IsUnit (1-t*d i) ∧ (1-t*d i)*a i = d i) ∧
          (∀ p (f : S p),
            (cond p (f, 1-T p*f) ↔ ∀ j, ev p f j = d (idx p j))) ∧
          (∀ p (z : S p),
            (ev p z = 0 ↔ ∃ x y : E p,
              x.val.1*y.val.2 - x.val.2*y.val.1 = z)) ∧
          (∀ p (x : E p),
            (q p x = 0 ↔ ∃! z : L p, x.val = inc p z.val)) ∧
          ∀ (B : P → P → Type) [∀ p r, CommRing (B p r)]
            [∀ p r, Algebra A (B p r)]
            (l : ∀ p r, S p →ₐ[A] B p r) (u : ∀ p r, S r →ₐ[A] B p r),
            let δ := fun (f : ∀ p, S p) p r => l p r (f p) - u p r (f r)
            (∃ f : ∀ p, S p, ∀ p j, ev p (f p) j = d (idx p j)) ∧
            ∀ (f : ∀ p, S p), (∀ p j, ev p (f p) j = d (idx p j)) →
              ∀ x : ∀ p, E p, (∀ p, q p (x p) = 1) →
                ∃ z : ∀ p, S p, (∀ p, ev p (z p) = 0) ∧
                  ∀ p r,
                    let c := δ f p r + δ z p r
                    (δ (fun i => (x i).val.1) p r,
                     δ (fun i => (x i).val.2) p r) =
                      (c, -(algebraMap A (B p r) t * c)))) := by
  classical
  intro A I P _ _ a t S _ _ J idx ev hsur hidx T cond E q L inc D
  have cancel (i) (h : IsUnit (D i)) : D i * (h.unit⁻¹).val = 1 := h.unit.val_inv
  have te (p : P) (j : J p) : ev p (T p) j = t :=
    congrFun ((ev p).commutes t) j
  have valq (p : P) (x : E p) (j) :
      ev p (q p x) j = D (idx p j) * ev p x.val.2 j := by
    have h := x.property j
    unfold q D
    rw [map_add,map_mul,Pi.add_apply,Pi.mul_apply,te,h,add_mul,one_mul,mul_assoc]
  have condF (p : P) (y : S p) :
      cond p (y, 1 - T p*y) ↔ ∀ j, D (idx p j) * ev p y j = a (idx p j) := by
    unfold cond D
    apply forall_congr'
    intro j
    simp only [map_sub,map_one,map_mul,Pi.sub_apply,Pi.one_apply,Pi.mul_apply,te]
    constructor
    · intro h
      linear_combination h
    · intro h
      linear_combination h
  constructor
  · constructor
    · intro h i
      obtain ⟨p,j,rfl⟩ := hidx i
      obtain ⟨x,hx⟩ := h p 1
      refine isUnit_iff_exists_inv.mpr ⟨ev p x.val.2 j, ?_⟩
      rw [← valq,hx,map_one,Pi.one_apply]
    · intro hu p
      obtain ⟨y,hy⟩ := hsur p (fun j => ((hu (idx p j)).unit⁻¹).val * a (idx p j))
      have h := (condF p y).mpr (by
        intro j
        rw [hy,← mul_assoc,cancel,one_mul])
      intro z
      refine ⟨⟨(y*z,(1-T p*y)*z),?_⟩,?_⟩
      · intro j
        change ev p (y*z) j = a (idx p j) * ev p ((1-T p*y)*z) j
        rw [map_mul,map_mul,Pi.mul_apply,Pi.mul_apply,h j,mul_assoc]
      · change (1-T p*y)*z + T p*(y*z) = z
        ring
  · intro hu
    let d (i : I) := ((hu i).unit⁻¹).val * a i
    have hd (i) : D i * d i = a i := by
      unfold d
      rw [← mul_assoc,cancel,one_mul]
    have hc (p) (y : S p) : cond p (y,1-T p*y) ↔ ∀ j, ev p y j = d (idx p j) := by
      rw [condF]
      apply forall_congr'
      intro j
      exact (show D (idx p j) * ev p y j = a (idx p j) ↔ ev p y j = d (idx p j) by
        rw [← hd (idx p j), (hu _).mul_right_inj])
    refine ⟨d,⟨hd,?_,hc,?_,?_,?_⟩,?_⟩
    · intro i
      have hi := hd i
      unfold D at hi
      constructor
      · refine isUnit_iff_exists_inv'.mpr ⟨1+t*a i,?_⟩
        linear_combination -t * hi
      · linear_combination -hi
    · intro p z
      constructor
      · intro hz
        obtain ⟨y,hy⟩ := hsur p (fun j => a (idx p j))
        refine ⟨⟨(z,0),?_⟩,⟨(y,1),?_⟩,?_⟩
        · intro j
          simp [hz]
        · intro j
          simp [hy]
        · change z*1 - 0*y = z
          ring
      · rintro ⟨x,y,rfl⟩
        funext j
        simp only [map_sub,map_mul,Pi.sub_apply,Pi.mul_apply,x.property j,y.property j,Pi.zero_apply]
        ring
    · intro p x
      constructor
      · intro h
        have he : ev p x.val.1 = 0 := by
          funext j
          have hy := valq p x j
          rw [h,map_zero,Pi.zero_apply] at hy
          have hzero : ev p x.val.2 j = 0 := (hu _).mul_right_inj.mp
            (by rw [mul_zero]; exact hy.symm)
          exact (x.property j).trans (by rw [hzero,mul_zero]; rfl)
        refine ⟨⟨x.val.1,he⟩,Prod.ext rfl (eq_neg_of_add_eq_zero_left h),?_⟩
        intro z hz
        exact Subtype.ext (congrArg Prod.fst hz).symm
      · rintro ⟨z,hz,_⟩
        unfold q
        rw [hz]
        exact neg_add_cancel _
    · intro B _ _ l u δ
      constructor
      · choose y hy using fun p => hsur p (fun j => d (idx p j))
        exact ⟨y,fun p j => congrFun (hy p) j⟩
      · intro f hf x hx
        have hh (p) : (x p).val.2 = 1 - T p * (x p).val.1 := eq_sub_of_add_eq (hx p)
        refine ⟨fun p => (x p).val.1 - f p,?_,?_⟩
        · intro p
          have he := (hc p (x p).val.1).mp (by rw [← hh]; exact (x p).property)
          rw [map_sub,sub_eq_zero]
          exact funext fun j => (he j).trans (hf p j).symm
        · intro p r c
          unfold c δ
          dsimp only
          rw [hh,hh]
          simp only [T,map_sub,map_one,map_mul,AlgHom.commutes]
          apply Prod.ext <;> dsimp only <;> ring
    · intro e he
      exact funext fun i => (hu i).mul_right_inj.mp ((he.1 i).trans (hd i).symm)
