import Conjectures.LanglandsBridges.OrthogonalBoundedWidthWitness.Tensor

/- 逐对消去插入和收缩。共享端点时重接或产生维数因子，不共享时抽出一个只作用在旧格上的收缩。 -/

-- 把一对新格移到最后。
section
noncomputable section
open Equiv Finset
open scoped Classical
namespace OW

variable {A B P : Type} {E : Type} [Field E] {I : Type} [DecidableEq I]

def tip (p : P) (d : Bool) : A ⊕ (P ⊕ P) :=
  .inr (if d then .inr p else .inl p)

abbrev Rest (A : Type) (p : P) := A ⊕ ({q : P // q ≠ p} ⊕ {q : P // q ≠ p})

def splitPair (A : Type) (p : P) (d : Bool) : (Rest A p ⊕ Bool) ≃ (A ⊕ (P ⊕ P)) where
  toFun
    | .inl (.inl a) => .inl a
    | .inl (.inr (.inl q)) => .inr (.inl q.val)
    | .inl (.inr (.inr q)) => .inr (.inr q.val)
    | .inr false => tip p d
    | .inr true => tip p (!d)
  invFun
    | .inl a => .inl (.inl a)
    | .inr (.inl q) => if h : q = p then .inr d else .inl (.inr (.inl ⟨q,h⟩))
    | .inr (.inr q) => if h : q = p then .inr (!d) else .inl (.inr (.inr ⟨q,h⟩))
  left_inv := by
    rintro ((a | (q | q)) | (b | b))
    · rfl
    · simp [q.property]
    · simp [q.property]
    · cases d <;> simp [tip]
    · cases d <;> simp [tip]
  right_inv := by
    rintro (a | (q | q))
    · rfl
    · by_cases h : q = p
      · subst q
        cases d <;> simp [tip]
      · simp [h]
    · by_cases h : q = p
      · subst q
        cases d <;> simp [tip]
      · simp [h]

def peel (w : (A ⊕ (P ⊕ P)) ≃ B) (p : P) (d : Bool) : (Rest A p ⊕ Bool) ≃ B :=
  (splitPair A p d).trans w

@[simp] theorem peel_false (w : (A ⊕ (P ⊕ P)) ≃ B) (p : P) (d : Bool) :
    peel w p d (.inr false) = w (tip p d) := rfl

@[simp] theorem peel_true (w : (A ⊕ (P ⊕ P)) ≃ B) (p : P) (d : Bool) :
    peel w p d (.inr true) = w (tip p (!d)) := rfl

@[simp] theorem peel_old (w : (A ⊕ (P ⊕ P)) ≃ B) (p : P) (d : Bool) (a : A) :
    peel w p d (.inl (.inl a)) = w (.inl a) := rfl

@[simp] theorem peel_l (w : (A ⊕ (P ⊕ P)) ≃ B) (p : P) (d : Bool)
    (q : {q : P // q ≠ p}) :
    peel w p d (.inl (.inr (.inl q))) = w (.inr (.inl q.val)) := rfl

@[simp] theorem peel_r (w : (A ⊕ (P ⊕ P)) ≃ B) (p : P) (d : Bool)
    (q : {q : P // q ≠ p}) :
    peel w p d (.inl (.inr (.inr q))) = w (.inr (.inr q.val)) := rfl

theorem peel_cup [Fintype A] [DecidableEq A] [Fintype P] [DecidableEq P] [Fintype I]
    (H : Matrix I I E) (hs : H.transpose = H)
    (w : (A ⊕ (P ⊕ P)) ≃ B) (p : P) (d : Bool) :
    cup H w = plug H (peel w p d) * cup H (Equiv.refl (Rest A p)) := by
  ext v u
  rw [plug_mul]
  let f := fun q : P => H (v (w (.inr (.inl q)))) (v (w (.inr (.inr q))))
  have hp : (∏ q : P, f q) = f p * ∏ q : {q : P // q ≠ p}, f q.val := by
    rw [← mul_prod_erase _ f (mem_univ p), prod_subtype (p := fun q => q ≠ p) _ (by simp) f]
  have he : H (v (peel w p d (.inr false))) (v (peel w p d (.inr true))) = f p := by
    cases d with
    | false => rfl
    | true =>
      exact congrArg (fun X : Matrix I I E => X (v (w (.inr (.inl p)))) (v (w (.inr (.inr p))))) hs
  rw [he]
  change (if (fun z => v (w (.inl z))) = u then (1 : E) else 0) * (∏ q : P, f q) =
    f p * ((if (fun z => v (w (.inl z))) = u then (1 : E) else 0) *
      ∏ q : {q : P // q ≠ p}, f q.val)
  rw [hp, mul_left_comm]

end OW
end
end

section
noncomputable section
open Equiv Finset
open scoped Classical
namespace OW

variable {U V W : Type}

/- 单次收缩只改变槽位。先构造与系数域和指标集无关的对应。 -/
lemma connect_equiv [DecidableEq W] (e : (U ⊕ Bool) ≃ W) (f : (V ⊕ Bool) ≃ W)
    (h : e (.inr false) = f (.inr false)) :
    ∃ σ : V ≃ U, ∀ z : V, e (.inl (σ z)) =
      Equiv.swap (e (.inr true)) (f (.inr true)) (f (.inl z)) := by
  let τ := Equiv.swap (e (.inr true)) (f (.inr true))
  have hf (b : Bool) : τ (f (.inr b)) = e (.inr b) := by
    cases b with
    | false =>
      rw [show τ (f (.inr false)) = f (.inr false) from
        Equiv.swap_apply_of_ne_of_ne (by rw [← h]; simp) (by simp)]
      exact h.symm
    | true => exact Equiv.swap_apply_right _ _
  have hx (z : V) : ∃ x : U, e (.inl x) = τ (f (.inl z)) := by
    obtain ⟨a, ha⟩ := e.surjective (τ (f (.inl z)))
    rcases a with x | b
    · exact ⟨x, ha⟩
    · rw [← hf] at ha
      cases f.injective (τ.injective ha)
  choose g hg using hx
  have hgb : Function.Bijective g := by
    constructor
    · intro x y he
      have hh := hg x
      rw [he, hg] at hh
      exact Sum.inl.inj (f.injective (τ.injective hh.symm))
    · intro x
      obtain ⟨a, ha⟩ := (f.trans τ).surjective (e (.inl x))
      change τ (f a) = e (.inl x) at ha
      rcases a with z | b
      · exact ⟨z, Sum.inl.inj (e.injective ((hg z).trans ha))⟩
      · rw [hf] at ha
        cases e.injective ha
  exact ⟨Equiv.ofBijective g hgb, hg⟩

variable {E I : Type} [Field E]

lemma joinWord_ignore (e : (U ⊕ Bool) ≃ W) (u : U → I) (x y : I) {a : W}
    (ha : a ≠ e (.inr false)) : joinWord e u x y a = joinWord e u y y a := by
  obtain ⟨z, rfl⟩ := e.surjective a
  rcases z with z | (_ | _)
  · rw [join_old, join_old]
  · exact False.elim (ha rfl)
  · rw [join_T, join_T]

lemma joinWord_connect [DecidableEq W] (e : (U ⊕ Bool) ≃ W) (f : (V ⊕ Bool) ≃ W)
    (σ : V ≃ U) (hσ : ∀ z : V, e (.inl (σ z)) =
      Equiv.swap (e (.inr true)) (f (.inr true)) (f (.inl z)))
    (u : U → I) (y : I) (hy : y = joinWord e u y y (f (.inr true))) :
    (fun z => joinWord e u y y (f (.inl z))) = u ∘ σ := by
  funext z
  rw [Function.comp_apply, ← join_old e u y y (σ z), hσ]
  by_cases hz : f (.inl z) = e (.inr true)
  · rw [hz, Equiv.swap_apply_left, join_T]
    exact hy
  · rw [Equiv.swap_apply_of_ne_of_ne hz (by simp)]

lemma connect_line [DecidableEq W] [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (e : (U ⊕ Bool) ≃ W) (f : (V ⊕ Bool) ≃ W)
    (h : e (.inr false) = f (.inr false)) (σ : V ≃ U) (hσ : ∀ z : V, e (.inl (σ z)) =
      Equiv.swap (e (.inr true)) (f (.inr true)) (f (.inl z)))
    (D H : Matrix I I E) (hd : D.transpose = D) (hh : D * H = 1)
    (u : U → I) (t : V → I) (y : I) :
    (∑ x : I, D x y * plug H f (joinWord e u x y) t) =
      (if y = joinWord e u y y (f (.inr true)) then (1 : E) else 0) * permM E I σ u t := by
  let v := joinWord e u y y
  let c : E := if (fun z => v (f (.inl z))) = t then 1 else 0
  have he (x : I) : plug H f (joinWord e u x y) t = H x (v (f (.inr true))) * c := by
    have ho : (fun z => joinWord e u x y (f (.inl z))) = (fun z => v (f (.inl z))) := by
      funext z
      exact joinWord_ignore e u x y (by rw [h]; simp)
    have ht : joinWord e u x y (f (.inr true)) = v (f (.inr true)) :=
      joinWord_ignore e u x y (by rw [h]; simp)
    rw [plug, Matrix.of_apply, ho, ht, ← h, join_F, mul_comm]
  have hm : (∑ x, D x y * H x (v (f (.inr true)))) =
      if y = v (f (.inr true)) then (1 : E) else 0 := by
    have hv : D.transpose * H = 1 := by rw [hd, hh]
    rw [← Matrix.one_apply, ← hv, Matrix.mul_apply]
    rfl
  calc
    _ = (∑ x, D x y * H x (v (f (.inr true)))) * c := by
      rw [sum_mul]
      exact sum_congr rfl fun x _ => by rw [he, mul_assoc]
    _ = _ := by
      rw [hm]
      unfold c v
      by_cases hy : y = joinWord e u y y (f (.inr true))
      · rw [joinWord_connect e f σ hσ u y hy]
        rfl
      · rw [ite_eq_right hy, zero_mul, zero_mul]

lemma connect_scalar [DecidableEq W] [Fintype I] [DecidableEq I] (E : Type) [Field E]
    (e : (U ⊕ Bool) ≃ W) (f : (V ⊕ Bool) ≃ W)
    (h : e (.inr false) = f (.inr false)) (u : U → I) :
    (∑ y, if y = joinWord e u y y (f (.inr true)) then (1 : E) else 0) =
    ((if e (.inr true) = f (.inr true) then Fintype.card I else 1 : ℕ) : E) := by
  by_cases he : e (.inr true) = f (.inr true)
  · rw [ite_eq_left he, ← he]
    simp
  rw [ite_eq_right he]
  obtain ⟨a, ha⟩ := e.surjective (f (.inr true))
  rcases a with z | (_ | _)
  · rw [← ha]
    simp
  · rw [h] at ha
    cases f.injective ha
  · exact False.elim (he ha)

theorem connect [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (e : (U ⊕ Bool) ≃ W) (f : (V ⊕ Bool) ≃ W) (h : e (.inr false) = f (.inr false)) :
    ∃ σ : V ≃ U, ∀ (E : Type) [Field E] (I : Type) [Fintype I] [DecidableEq I]
      (D H : Matrix I I E), D.transpose = D → D * H = 1 →
        (plug D e).transpose * plug H f =
          (if e (.inr true) = f (.inr true) then Fintype.card I else 1) • permM E I σ := by
  obtain ⟨σ, hσ⟩ := connect_equiv e f h
  refine ⟨σ, ?_⟩
  intro F _ J _ _ D H hd hh
  ext u t
  rw [cap_mul, sum_comm, Matrix.smul_apply, nsmul_eq_mul, ← connect_scalar F e f h u, sum_mul]
  exact sum_congr rfl fun y _ => connect_line e f h σ hσ D H hd hh u t y

end OW
end
end

-- 当收缩的两端均为旧格，把收缩移到插入之前。
section
noncomputable section
open Equiv Finset
open scoped Classical
namespace OW

variable {U A V W P Q : Type}

theorem cancel_fixed (e : U ⊕ Bool ≃ W) (j : V ⊕ Bool ≃ W)
    (h : ∀ b, e (.inr b) = j (.inr b)) :
    ∃ w : V ≃ U, ∀ v, e (.inl (w v)) = j (.inl v) := by
  have hp (v : V) : ∃ u : U, e (.inl u) = j (.inl v) := by
    obtain ⟨u, hu⟩ := e.surjective (j (.inl v))
    rcases u with u | b
    · exact ⟨u, hu⟩
    · rw [h] at hu
      cases j.injective hu
  choose w hw using hp
  have hinj : Function.Injective w := by
    intro x y hxy
    apply Sum.inl.inj (α := V) (β := Bool)
    apply j.injective
    rw [← hw, ← hw, hxy]
  have hsurj : Function.Surjective w := by
    intro u
    obtain ⟨v, hv⟩ := j.surjective (e (.inl u))
    rcases v with v | b
    · exact ⟨v, Sum.inl.inj (e.injective ((hw v).trans hv))⟩
    · rw [← h] at hv
      cases e.injective hv
  exact ⟨Equiv.ofBijective w ⟨hinj, hsurj⟩, hw⟩

def shuffle_bool (V Q : Type) : (V ⊕ Q) ⊕ Bool ≃ (V ⊕ Bool) ⊕ Q :=
  (sumAssoc V Q Bool).trans ((sumCongr (Equiv.refl V) (sumComm Q Bool)).trans
    (sumAssoc V Bool Q).symm)

theorem trim_slots [Fintype A] [DecidableEq A]
    (e : U ⊕ Bool ≃ W) (f : A ⊕ Q ≃ W)
    (h : ∀ d : Bool, ∃ a : A, e (.inr d) = f (.inl a)) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (g : V ⊕ Bool ≃ A) (w : V ⊕ Q ≃ U),
      (∀ d, e (.inr d) = f (.inl (g (.inr d)))) ∧
      (∀ v, e (.inl (w (.inl v))) = f (.inl (g (.inl v)))) ∧
      (∀ q, e (.inl (w (.inr q))) = f (.inr q)) := by
  choose t ht using h
  let V := {a : A // ∀ b, a ≠ t b}
  let k : V ⊕ Bool → A := Sum.elim (fun v => v.val) t
  have kinj : Function.Injective k := by
    rintro (a | a) (b | b) hab
    · exact congrArg Sum.inl (Subtype.ext hab)
    · exact False.elim (a.property b hab)
    · exact False.elim (b.property a hab.symm)
    · apply congrArg Sum.inr
      have he : e (.inr a) = e (.inr b) := by
        change t a = t b at hab
        rw [ht, ht, hab]
      exact Sum.inr.inj (e.injective he)
  have ksurj : Function.Surjective k := by
    intro a
    by_cases ha : ∀ b, a ≠ t b
    · exact ⟨.inl ⟨a, ha⟩, rfl⟩
    · push Not at ha
      obtain ⟨b, hb⟩ := ha
      exact ⟨.inr b, hb.symm⟩
  let g := Equiv.ofBijective k ⟨kinj, ksurj⟩
  let j := (shuffle_bool V Q).trans ((sumCongr g (Equiv.refl Q)).trans f)
  obtain ⟨w, hw⟩ := cancel_fixed e j ht
  refine ⟨V, inferInstance, inferInstance, g, w, ht, ?_, ?_⟩
  · intro v
    exact hw (.inl v)
  · intro q
    exact hw (.inr q)

variable {E : Type} [Field E] {I : Type} [DecidableEq I]

theorem cup_times [Fintype A] [DecidableEq A] [Fintype P] [Fintype I]
    (H : Matrix I I E) (e : A ⊕ (P ⊕ P) ≃ W) (X : Mat E I A U)
    (v : W → I) (u : U → I) :
    (cup H e * X) v u =
      (∏ p, H (v (e (.inr (.inl p)))) (v (e (.inr (.inr p))))) *
        X (fun z => v (e (.inl z))) u := by
  simp [Matrix.mul_apply, cup, ite_mul]

theorem cap_join_indicator [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V]
    [Fintype I] (D : Matrix I I E) (g : V ⊕ Bool ≃ A) (v : V → I) (u : A → I) :
    (∑ x, ∑ y, D x y * (if joinWord g v x y = u then (1 : E) else 0)) =
      (plug D g).transpose v u := by
  have h := cap_mul D g (1 : Mat E I A A) v u
  simp only [Matrix.mul_one, Matrix.one_apply] at h
  exact h.symm

theorem disjoint_apply [Fintype U] [DecidableEq U] [Fintype A] [DecidableEq A]
    [Fintype W] [DecidableEq W] [Fintype P] [DecidableEq P] [Fintype V] [DecidableEq V]
    [Fintype I] (e : U ⊕ Bool ≃ W) (f : A ⊕ (P ⊕ P) ≃ W)
    (g : V ⊕ Bool ≃ A) (w : V ⊕ (P ⊕ P) ≃ U)
    (hd : ∀ d, e (.inr d) = f (.inl (g (.inr d))))
    (hv : ∀ v, e (.inl (w (.inl v))) = f (.inl (g (.inl v))))
    (hq : ∀ q, e (.inl (w (.inr q))) = f (.inr q))
    (D H : Matrix I I E) :
    (plug D e).transpose * cup H f = cup H w * (plug D g).transpose := by
  ext v u
  let z : V → I := fun a => v (w (.inl a))
  have hj (x y : I) : (fun a => joinWord e v x y (f (.inl a))) = joinWord g z x y := by
    funext a
    obtain ⟨b,rfl⟩ := g.surjective a
    rcases b with b | (_|_)
    · rw [← hv, join_old, join_old]
    · rw [← hd, join_F, join_F]
    · rw [← hd, join_T, join_T]
  have hk (x y : I) (q : P ⊕ P) : joinWord e v x y (f (.inr q)) = v (w (.inr q)) := by
    rw [← hq, join_old]
  rw [cap_mul, cup_times, mul_comm]
  change _ = (plug D g).transpose z u * _
  rw [← cap_join_indicator, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro y _
  simp only [cup, Matrix.of_apply, hj, hk, mul_assoc]

theorem disjoint_cap [Fintype U] [DecidableEq U] [Fintype A] [DecidableEq A]
    [Fintype W] [DecidableEq W] [Fintype P] [DecidableEq P]
    (e : U ⊕ Bool ≃ W) (f : A ⊕ (P ⊕ P) ≃ W)
    (h : ∀ d : Bool, ∃ a : A, e (.inr d) = f (.inl a)) :
    ∃ (V : Type) (fv : Fintype V) (dv : DecidableEq V) (g : V ⊕ Bool ≃ A)
      (w : V ⊕ (P ⊕ P) ≃ U),
      letI := fv
      letI := dv
      ∀ (E : Type) [Field E] (I : Type) [Fintype I] [DecidableEq I] (D H : Matrix I I E),
        (plug D e).transpose * cup H f = cup H w * (plug D g).transpose := by
  obtain ⟨V, fv, dv, g, w, hd, hv, hq⟩ := trim_slots e f h
  let : Fintype V := fv
  let : DecidableEq V := dv
  refine ⟨V, fv, dv, g, w, ?_⟩
  intro E _ I _ _ D H
  exact disjoint_apply e f g w hd hv hq D H

end OW
end
end

-- 多对格子上的等变性。
section
open Equiv Finset
open scoped Classical
noncomputable section
namespace OW

variable {A B C P G : Type} {E : Type} [Field E] {I : Type} [Fintype I] [DecidableEq I]
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype P] [DecidableEq P]

def removeEmpty [IsEmpty P] (f : A ⊕ (P ⊕ P) ≃ B) : A ≃ B :=
  (Equiv.sumEmpty A (P ⊕ P)).symm.trans f

omit [Fintype I] [DecidableEq A] [Fintype B] [DecidableEq B] [DecidableEq P] in
theorem cup_zero [IsEmpty P] (H : Matrix I I E) (e : A ⊕ (P ⊕ P) ≃ B) :
    cup H e = permM E I (removeEmpty e) := by
  ext v u
  simp only [cup, Matrix.of_apply, Fintype.prod_empty, mul_one, permM_apply]
  rfl

omit [DecidableEq P] in
theorem permM_cup (H : Matrix I I E) (e : A ⊕ (P ⊕ P) ≃ B) (f : B ≃ C) :
    permM E I f * cup H e = cup H (e.trans f) := by
  ext v u
  rw [permM_mul]
  rfl

variable {ρ : G → Matrix I I E}

theorem Maps.cups {H : Matrix I I E} (hs : H.transpose = H)
    (hh : ∀ g, ρ g * H * (ρ g).transpose = H)
    (e : A ⊕ (P ⊕ P) ≃ B) : Maps ρ (cup H e) := by
  suffices aux : ∀ n : ℕ, ∀ {P B : Type} [Fintype P] [DecidableEq P]
      [Fintype B] [DecidableEq B], Fintype.card P = n →
      ∀ e : A ⊕ (P ⊕ P) ≃ B, Maps ρ (cup H e) from aux _ rfl e
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P B fp dp fb db hn e
    by_cases h : Nonempty P
    · obtain ⟨p⟩ := h
      rw [peel_cup H hs e p false]
      refine (Maps.plug hh _).mul (ih _ ?_ rfl (Equiv.refl (Rest A p)))
      rw [← hn]
      exact Fintype.card_subtype_lt (x := p) (by simp)
    · have : IsEmpty P := not_nonempty_iff.mp h
      rw [cup_zero]
      exact Maps.perm _

theorem Maps.caps {D : Matrix I I E} (hs : D.transpose = D)
    (hd : ∀ g, (ρ g).transpose * D * ρ g = D)
    (e : A ⊕ (P ⊕ P) ≃ B) : Maps ρ (cup D e).transpose := by
  apply Maps.transpose
  exact Maps.cups hs (fun g => by rw [Matrix.transpose_transpose, hd]) e

end OW
end
end

-- 一般域和有理模型共用同一个重接置换或同一个旧格收缩。
section
open Equiv Finset
open scoped Classical
noncomputable section
namespace OW

variable {G E I J A B P Q : Type} [Field E] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

def Wired (ρ : G → Matrix I I E) (D : Matrix I I E) (D₀ : Matrix J J ℚ)
    (X : Mat E I A A) (X₀ : Mat ℚ J A A) : Prop :=
  (∃ (k : ℕ) (s : Perm A), X = k • permM E I s ∧ X₀ = k • permM ℚ J s) ∨
  (∃ (U : Type) (fu : Fintype U) (du : DecidableEq U) (e : U ⊕ Bool ≃ A),
    let _ := fu
    let _ := du
    ∃ (Z : Mat E I A U) (Z₀ : Mat ℚ J A U), Maps ρ Z ∧
      X = Z * (plug D e).transpose ∧ X₀ = Z₀ * (plug D₀ e).transpose)

variable {ρ : G → Matrix I I E} {D H : Matrix I I E} {D₀ H₀ : Matrix J J ℚ}

theorem Wired.scale {X : Mat E I A A} {X₀ : Mat ℚ J A A}
    (hw : Wired ρ D D₀ X X₀) (n : ℕ) : Wired ρ D D₀ (n • X) (n • X₀) := by
  rcases hw with ⟨k,s,hx,hx'⟩ | ⟨U,fu,du,e,h⟩
  · exact Or.inl ⟨n*k,s, by rw [hx, mul_smul], by rw [hx', mul_smul]⟩
  · let _ := fu
    let _ := du
    obtain ⟨Z,Z₀,hz,hx,hx'⟩ := h
    refine Or.inr ⟨U,fu,du,e,n • Z,n • Z₀,?_,?_,?_⟩
    · rw [← Nat.cast_smul_eq_nsmul E]
      exact hz.smul _
    · rw [hx, Matrix.smul_mul]
    · rw [hx', Matrix.smul_mul]

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] in
theorem no_meeting (e : A ⊕ (P ⊕ P) ≃ B) (f : A ⊕ (Q ⊕ Q) ≃ B)
    (h : ¬∃ (p : P) (q : Q) (d c : Bool), e (tip p d) = f (tip q c)) (p : P) :
    ∀ d : Bool, ∃ a : A, peel e p false (.inr d) = f (.inl a) := by
  intro d
  have he : peel e p false (.inr d) = e (tip p d) := by cases d <;> rfl
  rw [he]
  obtain ⟨a,ha⟩ := f.surjective (e (tip p d))
  rcases a with a | (q | q)
  · exact ⟨a,ha.symm⟩
  · exact (h ⟨p,q,d,false,ha.symm⟩).elim
  · exact (h ⟨p,q,d,true,ha.symm⟩).elim

theorem meet_reduce (hs : D.transpose = D) (ht : H.transpose = H)
    (e : A ⊕ (P ⊕ P) ≃ B) (f : A ⊕ (Q ⊕ Q) ≃ B)
    (p : P) (q : Q) (d c : Bool) (σ : Rest A q ≃ Rest A p) (k : ℕ)
    (h : (plug D (peel e p d)).transpose * plug H (peel f q c) = k • permM E I σ) :
    (cup D e).transpose * cup H f =
      k • ((cup D (Equiv.refl (Rest A p))).transpose *
        cup H ((Equiv.refl (Rest A q)).trans σ)) := by
  rw [peel_cup D hs e p d, peel_cup H ht f q c, Matrix.transpose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc (plug D (peel e p d)).transpose, h,
    Matrix.smul_mul, Matrix.mul_smul, permM_cup]

theorem wire (hs : D.transpose = D) (ht : H.transpose = H) (hh : D * H = 1)
    (hs₀ : D₀.transpose = D₀) (ht₀ : H₀.transpose = H₀) (hh₀ : D₀ * H₀ = 1)
    (hc : Fintype.card I = Fintype.card J)
    (hd : ∀ g, (ρ g).transpose * D * ρ g = D) (hi : ∀ g, ρ g * H * (ρ g).transpose = H)
    (e : A ⊕ (P ⊕ P) ≃ B) (f : A ⊕ (Q ⊕ Q) ≃ B) :
    Wired ρ D D₀ ((cup D e).transpose * cup H f) ((cup D₀ e).transpose * cup H₀ f) := by
  suffices aux : ∀ n : ℕ, ∀ {P Q B : Type} [Fintype P] [DecidableEq P]
      [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B],
      Fintype.card P = n → ∀ (e : A ⊕ (P ⊕ P) ≃ B) (f : A ⊕ (Q ⊕ Q) ≃ B),
      Wired ρ D D₀ ((cup D e).transpose * cup H f) ((cup D₀ e).transpose * cup H₀ f)
      from aux _ rfl e f
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P Q B fp dp fq dq fb db hn e f
    by_cases hp : Nonempty P
    · by_cases hm : ∃ (p : P) (q : Q) (d c : Bool), e (tip p d) = f (tip q c)
      · obtain ⟨p,q,d,c,h⟩ := hm
        obtain ⟨σ,hσ⟩ := connect (peel e p d) (peel f q c) h
        have h₁ := hσ E I D H hs hh
        have h₂ := hσ ℚ J D₀ H₀ hs₀ hh₀
        rw [← hc] at h₂
        rw [meet_reduce hs ht e f p q d c σ _ h₁,
          meet_reduce hs₀ ht₀ e f p q d c σ _ h₂]
        apply Wired.scale
        refine ih _ ?_ rfl _ _
        rw [← hn]
        exact Fintype.card_subtype_lt (x := p) (by simp)
      · obtain ⟨p⟩ := hp
        obtain ⟨V,fv,dv,g,w,hw⟩ := disjoint_cap (peel e p false) f (no_meeting e f hm p)
        let _ := fv
        let _ := dv
        have h₁ := hw E I D H
        have h₂ := hw ℚ J D₀ H₀
        refine Or.inr ⟨V,fv,dv,g,
          (cup D (Equiv.refl (Rest A p))).transpose * cup H w,
          (cup D₀ (Equiv.refl (Rest A p))).transpose * cup H₀ w,
          (Maps.caps hs hd _).mul (Maps.cups ht hi _),?_,?_⟩
        · rw [peel_cup D hs e p false, Matrix.transpose_mul, Matrix.mul_assoc, h₁,
            Matrix.mul_assoc]
        · rw [peel_cup D₀ hs₀ e p false, Matrix.transpose_mul, Matrix.mul_assoc, h₂,
            Matrix.mul_assoc]
    · have : IsEmpty P := not_nonempty_iff.mp hp
      have hnq := Fintype.card_congr (e.trans f.symm)
      simp only [Fintype.card_sum, Fintype.card_of_isEmpty] at hnq
      have : IsEmpty Q := Fintype.card_eq_zero_iff.mp (by omega)
      simp only [cup_zero, permM_transpose, permM_comp]
      exact Or.inl ⟨1, (removeEmpty f).trans (removeEmpty e).symm, by rw [one_smul],
        by rw [one_smul]⟩

end OW
end
end
