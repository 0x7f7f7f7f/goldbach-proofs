import Mathlib
import Conjectures.LanglandsBridges.PureStepCriticalFlags.RootAction

/- The two charts and their intersection, explicit orbit words, cube cover, and the four rank recurrences. -/

namespace CriticalE6

variable {k : Type} [Field k] {l s b r u a p t q α δ : k}

theorem pureBig (he : eqns l s b r u a p t q) (hl : l ≠ 0) (hc : α*r + δ*a = 0) :
    ∃ x y z : k, δ*(x*z+y^3) = 0 ∧ s = l*x ∧ b = l*y ∧ r = 0 ∧
    u = l*y^2 ∧ a = l*(x*z+y^3) ∧ p = l*(y*z) ∧ t = l*z^2 ∧ q = l*z := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := he
  let x := s/l
  let y := b/l
  let z := q/l
  have hs : s = l*x := by unfold x; field_simp
  have hb : b = l*y := by unfold y; field_simp
  have hq : q = l*z := by unfold z; field_simp
  have hr := (mul_eq_zero.mp h₁).resolve_left hl
  have hu : u = l*y^2 := by
    apply mul_left_cancel₀ hl
    rw [h₂,hb]
    ring
  have ha : a = l*(x*z+y^3) := by
    apply mul_left_cancel₀ hl
    rw [h₃,hs,hq,hb,hu]
    ring
  refine ⟨x,y,z,?_,hs,hb,hr,hu,ha,?_,?_,hq⟩
  · rw [hr,mul_zero,zero_add,ha,mul_left_comm] at hc
    exact (mul_eq_zero.mp hc).resolve_left hl
  · apply mul_left_cancel₀ hl
    rw [h₄,hb,hq]
    ring
  · apply mul_left_cancel₀ hl
    rw [h₅,hq]
    ring

theorem pureSmall (he : eqns 0 s b r u a p t q)
    (hn : s ≠ 0 ∨ b ≠ 0 ∨ r ≠ 0 ∨ u ≠ 0 ∨ a ≠ 0 ∨ p ≠ 0 ∨ t ≠ 0 ∨ q ≠ 0) :
    b = 0 ∧ q = 0 ∧ ((r ≠ 0 ∧ u = 0 ∧ p = 0 ∧ t = 0) ∨
      (r = 0 ∧ ((s ≠ 0 ∧ ∃ x : k, u = s*x ∧ p = s*x^2 ∧ t = s*x^3) ∨
        (s = 0 ∧ u = 0 ∧ p = 0 ∧ (a ≠ 0 ∨ t ≠ 0))))) := by
  obtain ⟨_,hb,_,_,hq,hp,ht,hu,hru,hrp,hrt⟩ := he
  rw [zero_mul,eq_comm,sq_eq_zero_iff] at hb hq
  refine ⟨hb,hq,?_⟩
  rw [hb,zero_mul,add_zero] at hp
  rw [hq,mul_zero,add_zero] at ht
  by_cases hr : r = 0
  · refine Or.inr ⟨hr,?_⟩
    by_cases hs : s = 0
    · rw [hs,zero_mul,eq_comm,sq_eq_zero_iff] at hp
      rw [hp,zero_mul,eq_comm,sq_eq_zero_iff] at hu
      exact Or.inr ⟨hs,hp,hu,by simpa [hs,hb,hr,hp,hu,hq] using hn⟩
    let x := u/s
    have hx : u = s*x := by unfold x; field_simp
    have hy : p = s*x^2 := by
      apply mul_left_cancel₀ hs
      rw [hp,hx]
      ring
    refine Or.inl ⟨hs,x,hx,hy,?_⟩
    apply mul_left_cancel₀ hs
    rw [ht,hx,hy]
    ring
  exact Or.inl ⟨hr,(mul_eq_zero.mp hru).resolve_left hr,(mul_eq_zero.mp hrp).resolve_left hr,
    (mul_eq_zero.mp hrt).resolve_left hr⟩

set_option maxHeartbeats 750000 in
theorem pureEnd (k : Type) [Field k] [IsAlgClosed k] [CharP k 2] (j : ℕ) (hj : 1 ≤ j) :
    (by
      classical
      exact
        let cover := fun x y : k => (x ^ 3, x * y, y ^ 3)
        (∀ x y z : k, (x * z + y ^ 3 = 0 ↔ ∃ u v : k, cover u v = (x,y,z))) ∧
        (∀ x y u v : k, (cover x y = cover u v ↔
          ∃ r : k, r ^ 3 = 1 ∧ u = r * x ∧ v = r ^ 2 * y)) ∧
        let deg := fun i : ℕ => if j = 1 then (i + 1) / 2 else i
        let rank := fun (i : ℕ) (n : ℤ) => if n = 2 * (deg i : ℤ) then 1 else (0 : ℕ)
        ∀ b r : ℕ → ℤ → ℕ,
          (∀ n, b 0 n = 0) →
          (∀ i : ℕ, (i < 4 → ∀ n : ℤ, r i n ≤ b i n ∧ r i n ≤ rank i (n + 1) ∧
            b (i + 1) n + r i (n - 1) + r i n = b i n + rank i n)) →
          ∀ n : ℤ, b 4 n =
            if n = 0 ∨ n = 4 then 1
            else if n = 2 then (if j = 1 then 2 else 1)
            else if 2 ≤ j ∧ n = 6 then 1 else 0) := by
  intro cover
  refine ⟨?_,?_,?_⟩
  · intro x y z
    rw [CharTwo.add_eq_zero]
    constructor
    · intro h
      obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < 3)
      by_cases hx : x = 0
      · rw [hx,zero_mul] at h
        have hy : y = 0 := by simpa using h.symm
        obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 3)
        exact ⟨0,v,by simp [cover,hx,hy,hv]⟩
      · have hnu : u ≠ 0 := by intro h₀; simp [h₀, Ne.symm hx] at hu
        refine ⟨u,y/u,?_⟩
        have hv : (y/u)^3 = z := by rw [div_pow,hu,← h,mul_comm,mul_div_cancel_right₀ _ hx]
        simp [cover,hu,hv]
        field_simp
    · rintro ⟨u,v,h⟩
      simp only [cover, Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      rw [mul_pow]
  · intro x y u v
    simp only [cover, Prod.mk.injEq]
    constructor
    · rintro ⟨h₁,h₂,h₃⟩
      by_cases hx : x = 0
      · subst x
        have hu : u = 0 := by simpa using h₁.symm
        subst u
        by_cases hy : y = 0
        · subst y
          have hv : v = 0 := by simpa using h₃.symm
          exact ⟨1,by simp [hv]⟩
        have hv : v ≠ 0 := by intro h; simp [h,hy] at h₃
        refine ⟨y/v,by rw [div_pow,h₃,div_self (pow_ne_zero 3 hv)],by simp,?_⟩
        field_simp
        linear_combination -h₃
      have hu : u ≠ 0 := by intro h; simp [h,hx] at h₁
      refine ⟨u/x,by rw [div_pow,h₁,div_self (pow_ne_zero 3 hu)],by field_simp,?_⟩
      apply mul_left_cancel₀ hu
      rw [← h₂,div_pow]
      field_simp
      linear_combination y*h₁
    · rintro ⟨w,hw,rfl,rfl⟩
      refine ⟨by rw [mul_pow,hw,one_mul], ?_, ?_⟩
      · linear_combination -(x*y)*hw
      · rw [mul_pow, ← pow_mul, show 2*3 = 3*2 by decide, pow_mul, hw,one_pow,one_mul]
  · intro deg rank b r h0 hstep n
    have sum (i : ℕ) (hi : i ≤ 4) : ∀ m, b i m = ∑ v ∈ Finset.range i, rank v m := by
      induction i with
      | zero => simp [h0]
      | succ i ih =>
        have hr (w : ℤ) : r i w = 0 := by
          obtain ⟨h₁,h₂,_⟩ := hstep i hi w
          by_cases he : w + 1 = 2 * (deg i : ℤ)
          · have hz (v : ℕ) : rank v w = 0 := by
              exact ite_eq_right (show w ≠ 2 * (deg v : ℤ) by omega)
            rw [ih (by omega)] at h₁
            simpa [hz] using h₁
          · simpa [rank,he] using h₂
        intro m
        have h := (hstep i hi m).2.2
        rw [hr,hr,add_zero,add_zero,ih (by omega)] at h
        rw [h,Finset.sum_range_succ]
    rw [sum 4 le_rfl, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    by_cases h : j = 1
    · norm_num [rank,deg,h]
      split_ifs <;> omega
    · norm_num [rank,deg,h,show 2 ≤ j by omega]
      split_ifs <;> omega

end CriticalE6

namespace CriticalE6

variable {k : Type} [Field k]

def pc (l s b r u a p t q l' s' b' r' u' a' p' t' q' : k) : Prop :=
  l = l' ∧ s = s' ∧ b = b' ∧ r = r' ∧ u = u' ∧ a = a' ∧ p = p' ∧ t = t' ∧ q = q'

def pcLine (l s b r u a p t q l' s' b' r' u' a' p' t' q' : k) : Prop :=
  ∃ c : k, c ≠ 0 ∧ pc l s b r u a p t q (c*l') (c*s') (c*b') (c*r') (c*u') (c*a') (c*p') (c*t') (c*q')

def pcCon (l s b r u a p t q : k) : Prop :=
  ∃ x y : k, (x ≠ 0 ∨ y ≠ 0) ∧ pcLine l s b r u a p t q 0 (x^3) 0 0 (x^2*y) 0 (x*y^2) (y^3) 0

def pcLin (α l s b r u a p t q : k) : Prop :=
  ∃ x y : k, (x ≠ 0 ∨ y ≠ 0) ∧ pc l s b r u a p t q 0 x 0 y 0 (y*α) 0 0 0

def pcGood (α δ l s b r u a p t q : k) : Prop :=
  eqns l s b r u a p t q ∧ α*r + δ*a = 0 ∧
    (l ≠ 0 ∨ s ≠ 0 ∨ b ≠ 0 ∨ r ≠ 0 ∨ u ≠ 0 ∨ a ≠ 0 ∨ p ≠ 0 ∨ t ≠ 0 ∨ q ≠ 0)

set_option maxHeartbeats 1000000 in
theorem pureCases [CharP k 2] (j : ℕ) (α : k) (hα : α ≠ 0) (l s b r u a p t q : k) :
    let δ : k := if j = 1 then 1 else 0
    (pcGood α δ l s b r u a p t q ∧ l ≠ 0 ↔
      ∃ x y z : k, δ * (x*z+y^3) = 0 ∧
        pcLine l s b r u a p t q 1 x y 0 (y^2) (x*z+y^3) (y*z) (z^2) z) ∧
    (pcGood α δ l s b r u a p t q ∧ l = 0 ↔
      if j = 1 then pcCon l s b r u a p t q ∨ pcLin α l s b r u a p t q else
        (∃ x y : k, pcLine l s b r u a p t q 0 1 0 0 x y (x^2) (x^3) 0) ∨
        (∃ z : k, pcLine l s b r u a p t q 0 0 0 0 0 1 0 z 0) ∨
        pcLine l s b r u a p t q 0 0 0 0 0 0 0 1 0) ∧
    (pcCon l s b r u a p t q ∧ pcLin α l s b r u a p t q ↔
      pcLine l s b r u a p t q 0 1 0 0 0 0 0 0 0) := by
  intro δ
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨⟨he,hc,_⟩,hl⟩
    obtain ⟨x,y,z,hδ,hs,hb,hr,hu,ha,hp,ht,hq⟩ := pureBig he hl hc
    exact ⟨x,y,z,hδ,l,hl,by simp [pc,hs,hb,hr,hu,ha,hp,ht,hq]⟩
  · rintro ⟨x,y,z,hδ,c,hc,h⟩
    simp only [pc,mul_zero,mul_one] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
    refine ⟨⟨?_,?_,Or.inl hc⟩,hc⟩
    · refine ⟨mul_zero _,by ring,by ring,by ring,by ring,?_,?_,by ring,zero_mul _,zero_mul _,zero_mul _⟩
      · linear_combination (l^2*x*y*z)*(CharTwo.two_eq_zero (R := k))
      · linear_combination -(l^2*y^3*z)*(CharTwo.two_eq_zero (R := k))
    · rw [mul_zero,zero_add,mul_left_comm,hδ,mul_zero]
  · rintro ⟨⟨he,hc,hn⟩,rfl⟩
    obtain ⟨hb,hq,hd⟩ := pureSmall he (hn.resolve_left (not_not.mpr rfl))
    by_cases hj : j = 1
    · rw [ite_eq_left hj]
      have ha : a = r*α := by
        rw [show δ = 1 from ite_eq_left hj,one_mul,CharTwo.add_eq_zero,mul_comm] at hc
        exact hc.symm
      rcases hd with ⟨hr,hu,hp,ht⟩ | ⟨hr,(⟨hs,x,hu,hp,ht⟩|⟨hs,hu,hp,hn⟩)⟩
      · exact Or.inr ⟨s,r,Or.inr hr,by simp [pc,hb,hq,ha,hu,hp,ht]⟩
      · exact Or.inl ⟨1,x,Or.inl one_ne_zero,s,hs,by simp [pc,hb,hq,ha,hr,hu,hp,ht]⟩
      · have ht : t ≠ 0 := hn.resolve_left (by simp [ha,hr])
        exact Or.inl ⟨0,1,Or.inr one_ne_zero,t,ht,by simp [pc,hb,hq,ha,hr,hs,hu,hp]⟩
    · rw [ite_eq_right hj]
      have hr : r = 0 := by
        rw [show δ = 0 from ite_eq_right hj,zero_mul,add_zero] at hc
        exact (mul_eq_zero.mp hc).resolve_left hα
      rcases hd with ⟨hn,_⟩ | ⟨_,(⟨hs,x,hu,hp,ht⟩|⟨hs,hu,hp,hn⟩)⟩
      · exact (hn hr).elim
      · have heq : s*(a/s) = a := by field_simp
        exact Or.inl ⟨x,a/s,s,hs,by simp [pc,hb,hq,hr,hu,hp,ht,heq]⟩
      · by_cases ha : a = 0
        · exact Or.inr (Or.inr ⟨t,hn.resolve_left (by simp [ha]),by simp [pc,hb,hq,hr,hs,hu,hp,ha]⟩)
        · have heq : a*(t/a) = t := by field_simp
          exact Or.inr (Or.inl ⟨t/a,a,ha,by simp [pc,hb,hq,hr,hs,hu,hp,heq]⟩)
  · intro h
    by_cases hj : j = 1
    · rw [ite_eq_left hj] at h
      rcases h with ⟨x,y,hn,c,hc,h⟩ | ⟨x,y,hn,h⟩
      · simp only [pc,mul_zero] at h
        obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
        refine ⟨⟨?_,by simp,?_⟩,rfl⟩
        · simp [eqns]
          exact ⟨by ring,by ring,by ring⟩
        · rcases hn with hx|hy
          · exact Or.inr (Or.inl (mul_ne_zero hc (pow_ne_zero 3 hx)))
          · simp [hc,hy]
      · obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
        refine ⟨⟨by simp [eqns],?_,?_⟩,rfl⟩
        · rw [show δ = 1 from ite_eq_left hj,one_mul,CharTwo.add_eq_zero,mul_comm]
        · rcases hn with hx|hy
          · simp [hx]
          · simp [hy]
    · rw [ite_eq_right hj] at h
      rcases h with ⟨x,y,c,hc,h⟩ | ⟨z,c,hc,h⟩ | ⟨c,hc,h⟩
      · simp only [pc,mul_zero,mul_one] at h
        obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
        refine ⟨⟨?_,by simp [δ,hj],Or.inr (Or.inl hc)⟩,rfl⟩
        simp [eqns]
        exact ⟨by ring,by ring,by ring⟩
      · simp only [pc,mul_zero,mul_one] at h
        obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
        simp [pcGood,eqns,δ,hj,hc]
      · simp only [pc,mul_zero,mul_one] at h
        obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
        simp [pcGood,eqns,hc]
  · rintro ⟨⟨x,y,hn,c,hc,h⟩,⟨v,w,_,hw⟩⟩
    obtain ⟨_,_,_,_,_,_,_,ht,_⟩ := hw
    have hy : y = 0 := by
      obtain ⟨_,_,_,_,_,_,_,ht',_⟩ := h
      have h0 := (mul_eq_zero.mp (ht'.symm.trans ht)).resolve_left hc
      simpa using h0
    have hx := hn.resolve_right (not_not.mpr hy)
    exact ⟨c*x^3,mul_ne_zero hc (pow_ne_zero 3 hx),by simpa [pc,hy] using h⟩
  · rintro ⟨c,hc,h⟩
    exact ⟨⟨1,0,Or.inl one_ne_zero,c,hc,by simpa [pc] using h⟩,
      ⟨c,0,Or.inl hc,by simpa [pc] using h⟩⟩

end CriticalE6

noncomputable section
namespace CriticalE6

private abbrev wL : D := -θ
private abbrev wS : D := -(![3,1,2,1,2,1] : D)
private abbrev wR : D := -(![1,0,1,1,1,1] : D)
private abbrev wA : D := e 1
private abbrev wU₁ : D := -(![1,0,1,0,1,0] : D)
private abbrev wU₂ : D := -(![1,0,1,1,0,0] : D)
private abbrev wU₃ : D := -(![1,0,0,0,1,1] : D)
private abbrev wB₁ : D := -(![2,1,2,1,1,0] : D)
private abbrev wB₂ : D := -(![2,1,1,0,2,1] : D)
private abbrev wB₃ : D := -(![2,1,1,1,1,1] : D)
private abbrev wP₁ : D := ![1,1,1,0,1,0]
private abbrev wP₂ : D := ![1,1,1,1,0,0]
private abbrev wP₃ : D := ![1,1,0,0,1,1]
private abbrev wK : D := ![1,1,1,1,1,1]

variable {k : Type} [Field k]

private lemma pwSingle {a : D} (ha : root a) (hf : flip a = a) (x : k)
    {v : M k} (h : Reach v) : Reach (T a x v) := by
  simpa only [folded, ite_eq_left hf] using Reach.step ha x h

private lemma pwDouble {a d : D} (ha : root a) (hf : flip a = d) (hne : d ≠ a) (x : k)
    {v : M k} (h : Reach v) : Reach (T d x (T a x v)) := by
  simpa only [folded, hf, ite_eq_right hne] using Reach.step ha x h

private lemma pwRaise {a s t : D} (ha : root a) (hs : root s) (ht : root t)
    (he : a+s = t) (x : k) : T a x (E s) = E s + x • E t := by
  have hne : s ≠ -a := by
    intro h
    exact root_ne_zero ht (by rw [← he, h, add_neg_cancel])
  rw [T_apply, br_EE _ _ ha hs, ite_eq_right hne, cf_E _ _ ((root_neg_iff a).mpr ha),
    ite_eq_right (Ne.symm hne), he, mul_zero, zero_smul, add_zero]

private lemma pwFixed {a s : D} (ha : root a) (hs : root s) (hb : -1 < b a s)
    (x : k) : T a x (E s) = E s := by
  have hne : s ≠ -a := by
    intro h
    rw [h,b_neg_right,show b a a = 2 from ha] at hb
    omega
  have hsum := mt (root_add_iff ha hs).mp (ne_of_gt hb)
  rw [T_apply, br_EE _ _ ha hs, ite_eq_right hne, E_nonroot _ hsum,
    cf_E _ _ ((root_neg_iff a).mpr ha), ite_eq_right (Ne.symm hne),
    mul_zero, zero_smul, smul_zero, add_zero, add_zero]

private lemma pwOpp (z : k) : T θ z (E wL) = E wL + z • H θ + z^2 • E θ := by
  have hl : root wL := (root_neg_iff θ).mpr root_theta
  rw [T_apply, br_EE _ _ root_theta hl, ite_eq_left rfl, cf_E _ _ hl, ite_eq_left rfl, mul_one]

variable [CharP k 2]

-- The two opposite root moves carry E s to E (a+s) whenever this is a root.
private lemma pwReflect {a s t : D} (ha : root a) (hs : root s) (ht : root t)
    (he : a+s = t) (hf : flip a = a) (h : Reach (E s : M k)) : Reach (E t : M k) := by
  have hn := (root_neg_iff a).mpr ha
  have hf' : flip (-a) = -a := by
    have hh : flip (-a) = -flip a := by funext i; fin_cases i <;> rfl
    rw [hh,hf]
  have hb : -1 < b (-a) s := by
    have hc : b a s = -1 := (root_add_iff ha hs).mp (he.symm ▸ ht)
    rw [b_neg_left, hc]
    decide
  have hw := pwSingle hn hf' 1 (pwSingle ha hf 1 h)
  rw [pwRaise ha hs ht he, one_smul, map_add, pwFixed hn hs hb,
    pwRaise hn ht hs (by rw [← he, neg_add_cancel_left]), one_smul, add_comm (E t : M k), ← add_assoc, double0, zero_add] at hw
  exact hw

private lemma pwS : Reach (E wS : M k) :=
  pwReflect (root_e 1) ((root_neg_iff θ).mpr root_theta) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) Reach.base

private lemma pwA : Reach (E wA : M k) :=
  pwReflect root_theta (by decide +kernel : root wS) (root_e 1)
    (by decide +kernel) (by decide +kernel) pwS

private lemma pwR : Reach (E wR : M k) :=
  pwReflect root_delta (by decide +kernel : root wS) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) pwS

private lemma rwL : root wL := (root_neg_iff _).mpr root_theta
private lemma rwS : root wS := by decide +kernel
private lemma rwA : root wA := root_e _
private lemma rwR : root wR := by decide +kernel
private lemma rwK : root wK := by decide +kernel
private lemma rwP₁ : root wP₁ := by decide +kernel
private lemma rwP₂ : root wP₂ := by decide +kernel
private lemma rwP₃ : root wP₃ := by decide +kernel
private lemma rwU₁ : root wU₁ := by decide +kernel
private lemma rwU₂ : root wU₂ := by decide +kernel
private lemma rwU₃ : root wU₃ := by decide +kernel
private lemma rwB₁ : root wB₁ := by decide +kernel
private lemma rwB₂ : root wB₂ := by decide +kernel
private lemma rwB₃ : root wB₃ := by decide +kernel

-- Three root moves with a common parameter yield the eight vertices of a cube.
omit [CharP k 2] in
private lemma pwTriple {a d c s r t u v w q l : D} (ha : root a) (hd : root d)
    (hc : root c) (hs : root s) (hr : root r) (ht : root t) (hu : root u)
    (hv : root v) (hw : root w) (hq : root q) (hl : root l)
    (e₁ : a+s = r) (e₂ : d+s = t) (e₃ : c+s = u)
    (e₄ : d+r = v) (e₅ : c+r = w) (e₆ : c+t = q)
    (e₇ : c+v = l) (x : k) :
    T c x (T d x (T a x (E s))) = E s + x • (E r + E t + E u) +
      x^2 • (E v + E w + E q) + x^3 • E l := by
  simp only [map_add, map_smul, pwRaise ha hs hr e₁, pwRaise hd hs ht e₂,
    pwRaise hc hs hu e₃, pwRaise hd hr hv e₄, pwRaise hc hr hw e₅,
    pwRaise hc ht hq e₆, pwRaise hc hv hl e₇]
  module

omit [CharP k 2] in
private lemma pwBigBase (x y : k) :
    Reach (k := k) (E wL + x • E wS + y • (E wB₃ + E wB₂ + E wB₁) +
      y^2 • (E wU₃ + E wU₂ + E wU₁) + y^3 • E wA) := by
  have h := pwDouble (d := wP₃) rwP₂ (by decide +kernel) (by decide +kernel) y
    (pwSingle rwP₁ (by decide +kernel) y (pwSingle rwA (by decide +kernel) x Reach.base))
  have hh := pwTriple rwP₁ rwP₂ rwP₃ rwL rwB₃ rwB₂ rwB₁ rwU₃ rwU₂ rwU₁ rwA
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) y
  rw [pwRaise rwA rwL rwS (by decide +kernel)] at h
  simp only [map_add, map_smul, hh, pwFixed rwP₁ rwS (by decide +kernel),
    pwFixed rwP₂ rwS (by decide +kernel), pwFixed rwP₃ rwS (by decide +kernel)] at h
  convert! h using 1
  module

omit [CharP k 2] in
theorem reachBig (x y z : k) :
    Reach (shape 1 x y 0 (y^2) (x*z+y^3) (y*z) (z^2) z) := by
  have h := pwSingle root_theta (by decide +kernel) z (pwBigBase x y)
  simp only [map_add, map_smul, pwOpp, pwRaise root_theta rwS rwA (by decide +kernel),
    pwRaise root_theta rwB₃ rwP₁ (by decide +kernel),
    pwRaise root_theta rwB₂ rwP₂ (by decide +kernel),
    pwRaise root_theta rwB₁ rwP₃ (by decide +kernel),
    pwFixed root_theta rwU₁ (by decide +kernel), pwFixed root_theta rwU₂ (by decide +kernel),
    pwFixed root_theta rwU₃ (by decide +kernel), pwFixed root_theta rwA (by decide +kernel)] at h
  simp only [shape, zero_smul, one_smul, add_zero]
  convert! h using 1
  module

theorem reachCubic (x y : k) : Reach (shape 0 1 0 0 x y (x^2) (x^3) 0) := by
  have h₁ := (root_neg_iff wB₁).mpr rwB₁
  have h₂ := (root_neg_iff wB₂).mpr rwB₂
  have h₃ := (root_neg_iff wB₃).mpr rwB₃
  have h := pwDouble (d := -wB₂) h₁ (by decide +kernel) (by decide +kernel) x
    (pwSingle h₃ (by decide +kernel) x pwS)
  rw [pwTriple h₃ h₁ h₂ rwS rwU₁ rwU₃ rwU₂ rwP₂ rwP₃ rwP₁ root_theta
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)] at h
  have ht := pwSingle root_theta (by decide +kernel) y h
  simp only [map_add, map_smul, pwRaise root_theta rwS rwA (by decide +kernel),
    pwFixed root_theta rwU₁ (by decide +kernel), pwFixed root_theta rwU₂ (by decide +kernel),
    pwFixed root_theta rwU₃ (by decide +kernel), pwFixed root_theta rwP₁ (by decide +kernel),
    pwFixed root_theta rwP₂ (by decide +kernel), pwFixed root_theta rwP₃ (by decide +kernel),
    pwFixed root_theta root_theta (by decide +kernel)] at ht
  simp only [shape, zero_smul, one_smul, add_zero, zero_add]
  convert! ht using 1
  module

theorem reachLin (α x y : k) (h : x ≠ 0 ∨ y ≠ 0) :
    Reach (shape 0 x 0 y 0 (y*α) 0 0 0) := by
  simp only [shape, zero_smul, add_zero, zero_add]
  by_cases hx : x = 0
  · have hy := h.resolve_left (not_not.mpr hx)
    have hw := pwSingle rwK (by decide +kernel) α pwR
    rw [pwRaise rwK rwR rwA (by decide +kernel)] at hw
    have h' := Reach.scale hy hw
    rw [smul_add, smul_smul] at h'
    rw [hx, zero_smul, zero_add]
    exact h'
  · let r := y / x
    have hr : x * r = y := by unfold r; field_simp
    have hw := pwSingle root_theta (by decide +kernel) (r*α)
      (pwSingle root_delta (by decide +kernel) r pwS)
    rw [pwRaise root_delta rwS rwR (by decide +kernel), map_add, map_smul,
      pwRaise root_theta rwS rwA (by decide +kernel),
      pwFixed root_theta rwR (by decide +kernel)] at hw
    have h' := Reach.scale hx hw
    simp only [smul_add, smul_smul, ← mul_assoc, hr] at h'
    rw [add_right_comm] at h'
    exact h'

theorem reachAT (z : k) : Reach (shape 0 0 0 0 0 1 0 z 0) := by
  have hn := (root_neg_iff wS).mpr rwS
  have h := pwSingle hn (by decide +kernel) z pwA
  rw [pwRaise hn rwA root_theta (by decide +kernel)] at h
  simp only [shape, zero_smul, one_smul, add_zero, zero_add]
  exact h

theorem reachT (k : Type) [Field k] [CharP k 2] :
    Reach (shape (k := k) 0 0 0 0 0 0 0 1 0) := by
  simp only [shape, zero_smul, one_smul, add_zero, zero_add]
  exact pwReflect ((root_neg_iff wS).mpr rwS) rwA root_theta
    (by decide +kernel) (by decide +kernel) pwA

end CriticalE6
end

namespace CriticalE6

variable {k : Type} [Field k]

theorem pcfL (l s b r u a p t q : k) :
    cf (-θ) (shape l s b r u a p t q) = l := by
  have h : root (-θ) := by decide +kernel
  simp only [shape, map_add, map_smul, cf_E _ _ h, cf_H]
  simp +decide

private lemma pcfS (l s b r u a p t q : k) :
    cf (-(![3,1,2,1,2,1] : D)) (shape l s b r u a p t q) = s := by
  have h : root (-(![3,1,2,1,2,1] : D)) := by decide +kernel
  simp only [shape, map_add, map_smul, cf_E _ _ h, cf_H]
  simp +decide

private lemma pcfB (l s b r u a p t q : k) :
    cf (-(![2,1,2,1,1,0] : D)) (shape l s b r u a p t q) = b := by
  have h : root (-(![2,1,2,1,1,0] : D)) := by decide +kernel
  simp only [shape, map_add, map_smul, cf_E _ _ h, cf_H]
  simp +decide

theorem pcfR (l s b r u a p t q : k) :
    cf (-(![1,0,1,1,1,1] : D)) (shape l s b r u a p t q) = r := by
  have h : root (-(![1,0,1,1,1,1] : D)) := by decide +kernel
  simp only [shape, map_add, map_smul, cf_E _ _ h, cf_H]
  simp +decide

private lemma pcfU (l s b r u a p t q : k) :
    cf (-(![1,0,1,0,1,0] : D)) (shape l s b r u a p t q) = u := by
  have h : root (-(![1,0,1,0,1,0] : D)) := by decide +kernel
  simp only [shape, map_add, map_smul, cf_E _ _ h, cf_H]
  simp +decide

theorem pcfA (l s b r u a p t q : k) :
    cf (e 1) (shape l s b r u a p t q) = a := by
  have h : root (e 1) := by decide +kernel
  simp only [shape, map_add, map_smul, cf_E _ _ h, cf_H]
  simp +decide

private lemma pcfP (l s b r u a p t q : k) :
    cf (![1,1,1,0,1,0] : D) (shape l s b r u a p t q) = p := by
  have h : root (![1,1,1,0,1,0] : D) := by decide +kernel
  simp only [shape, map_add, map_smul, cf_E _ _ h, cf_H]
  simp +decide

private lemma pcfT (l s b r u a p t q : k) :
    cf θ (shape l s b r u a p t q) = t := by
  have h : root θ := by decide +kernel
  simp only [shape, map_add, map_smul, cf_E _ _ h, cf_H]
  simp +decide

private lemma pcfQ (l s b r u a p t q : k) : (shape l s b r u a p t q).1 3 = q := by
  simp [shape, E, H, θ]

theorem pshapeEq (l s b r u a p t q l' s' b' r' u' a' p' t' q' : k) :
    emb (shape l s b r u a p t q) = emb (shape l' s' b' r' u' a' p' t' q') ↔
      pc l s b r u a p t q l' s' b' r' u' a' p' t' q' := by
  rw [emb_inj.eq_iff]
  constructor
  · intro he
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [← pcfL l s b r u a p t q, he, pcfL]
    · rw [← pcfS l s b r u a p t q, he, pcfS]
    · rw [← pcfB l s b r u a p t q, he, pcfB]
    · rw [← pcfR l s b r u a p t q, he, pcfR]
    · rw [← pcfU l s b r u a p t q, he, pcfU]
    · rw [← pcfA l s b r u a p t q, he, pcfA]
    · rw [← pcfP l s b r u a p t q, he, pcfP]
    · rw [← pcfT l s b r u a p t q, he, pcfT]
    · rw [← pcfQ l s b r u a p t q, he, pcfQ]
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    rfl

private lemma shapeMul (c l s b r u a p t q : k) :
    c • shape l s b r u a p t q =
      shape (c*l) (c*s) (c*b) (c*r) (c*u) (c*a) (c*p) (c*t) (c*q) := by
  simp only [shape, smul_add, smul_smul]

theorem pshapeMul (c l s b r u a p t q : k) :
    c • emb (shape l s b r u a p t q) =
      emb (shape (c*l) (c*s) (c*b) (c*r) (c*u) (c*a) (c*p) (c*t) (c*q)) := by
  rw [← map_smul, shapeMul]

private lemma reachLine {l s b r u a p t q l' s' b' r' u' a' p' t' q' : k}
    (h : pcLine l s b r u a p t q l' s' b' r' u' a' p' t' q')
    (hr : Reach (shape l' s' b' r' u' a' p' t' q')) : Reach (shape l s b r u a p t q) := by
  obtain ⟨c,hc,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
  rw [← shapeMul]
  exact Reach.scale hc hr

variable [CharP k 2]

private lemma reachCon (x y : k) (hn : x ≠ 0 ∨ y ≠ 0) :
    Reach (shape 0 (x^3) 0 0 (x^2*y) 0 (x*y^2) (y^3) 0) := by
  by_cases hx : x = 0
  · have hy := hn.resolve_left (not_not.mpr hx)
    have h := Reach.scale (pow_ne_zero 3 hy) (reachT k)
    rw [shapeMul] at h
    simpa [hx] using h
  · have h := Reach.scale (pow_ne_zero 3 hx) (reachCubic (y/x) 0)
    have h1 : x^3 * (y/x) = x^2*y := by field_simp
    have h2 : x^3 * (y/x)^2 = x*y^2 := by field_simp
    have h3 : x^3 * (y/x)^3 = y^3 := by field_simp
    rw [shapeMul, h1, h2, h3] at h
    simpa only [mul_zero, mul_one] using h

theorem pcReach (j : ℕ) (α : k) (hα : α ≠ 0) (l s b r u a p t q : k)
    (h : pcGood α (if j = 1 then 1 else 0) l s b r u a p t q) :
    Reach (shape l s b r u a p t q) := by
  have hc := pureCases j α hα l s b r u a p t q
  by_cases hl : l = 0
  · have hs := hc.2.1.mp ⟨h,hl⟩
    split at hs
    · rcases hs with ⟨x,y,hn,hline⟩ | ⟨x,y,hn,he⟩
      · exact reachLine hline (reachCon x y hn)
      · obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := he
        exact reachLin α _ _ hn
    · rcases hs with ⟨x,y,hline⟩ | ⟨z,hline⟩ | hline
      · exact reachLine hline (reachCubic x y)
      · exact reachLine hline (reachAT z)
      · exact reachLine hline (reachT k)
  · obtain ⟨x,y,z,_,hline⟩ := hc.1.mp ⟨h,hl⟩
    exact reachLine hline (reachBig x y z)

end CriticalE6

noncomputable section
namespace CriticalE6
variable {k : Type} [Field k] [CharP k 2]

def pExtract (k : Type) [Field k] : Prop :=
  ∀ Y : M k, lin Y → ∀ L : M k →ₗ[k] k,
    (∀ s : D, root s → L (E s) = cf (-s) Y) →
    (∀ x y : M k, br (br Y x) (br Y y) =
       L x • br Y y + L y • br Y x + L (br x y) • Y) →
    ∃ l s b r u a p t q : k, Y = shape l s b r u a p t q ∧ eqns l s b r u a p t q

def pLinear (k : Type) [Field k] : Prop :=
  ∀ l s b r u a p t q : k, lin (shape l s b r u a p t q)

lemma pExtractGood (he : pExtract k) (α δ : k) (v : Raw k)
    (hv : pCritical α δ v) :
    ∃ l s b r u a p t q : k, v = pVal l s b r u a p t q ∧ pcGood α δ l s b r u a p t q := by
  obtain ⟨y,hy,rfl⟩ := pOrbit_lift _ hv.1
  obtain ⟨_,hy',hrel⟩ := (pCritical_emb α δ y).mp hv
  obtain ⟨hn,L,hl,hx⟩ := pReachExt hy
  obtain ⟨l,s,b,r,u,a,p,t,q,rfl,hq⟩ := he _ hy' L hl hx
  rw [pcfR, pcfA] at hrel
  refine ⟨l,s,b,r,u,a,p,t,q,rfl,hq,hrel,?_⟩
  by_contra! hh
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := hh
  apply hn
  simp [shape]

lemma pCritical_val (he : pExtract k) (hi : pLinear k)
    (j : ℕ) (α : k) (hα : α ≠ 0) (l s b r u a p t q : k) :
    pCritical α (if j = 1 then 1 else 0) (pVal l s b r u a p t q) ↔
      pcGood α (if j = 1 then 1 else 0) l s b r u a p t q := by
  constructor
  · intro h
    obtain ⟨l',s',b',r',u',a',p',t',q',hh,hg⟩ := pExtractGood he _ _ _ h
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := (pshapeEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hh
    exact hg
  · intro h
    refine (pCritical_emb _ _ _).mpr ⟨pcReach j α hα _ _ _ _ _ _ _ _ _ h,hi _ _ _ _ _ _ _ _ _,?_⟩
    rw [pcfR, pcfA]
    exact h.2.1

omit [CharP k 2] in
lemma pLine_val (l s b r u a p t q l' s' b' r' u' a' p' t' q' : k) :
    pLine (pVal l s b r u a p t q) (pVal l' s' b' r' u' a' p' t' q') ↔
      pcLine l s b r u a p t q l' s' b' r' u' a' p' t' q' := by
  simp only [pLine, pVal, pshapeMul, pshapeEq, pcLine]

omit [CharP k 2] in
lemma pEq_val (l s b r u a p t q l' s' b' r' u' a' p' t' q' : k) :
    pVal l s b r u a p t q = pVal l' s' b' r' u' a' p' t' q' ↔
      pc l s b r u a p t q l' s' b' r' u' a' p' t' q' :=
  pshapeEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

omit [CharP k 2] in
lemma pL_val (l s b r u a p t q : k) : (pVal l s b r u a p t q).2 (-θ) = l :=
  pcfL l s b r u a p t q

set_option maxHeartbeats 1600000 in
theorem pClassify (he : pExtract k) (hi : pLinear k)
    (j : ℕ) (α : k) (hα : α ≠ 0) (v : Raw k) :
    let δ : k := if j = 1 then 1 else 0
    let con := ∃ x y : k, (x ≠ 0 ∨ y ≠ 0) ∧ pLine v (pCubic x y)
    let ln := ∃ x y : k, (x ≠ 0 ∨ y ≠ 0) ∧ v = x • pS + y • (pR + α • pA)
    (pCritical α δ v ∧ v.2 (-θ) ≠ 0 ↔
      ∃ x y z : k, δ * (x * z + y ^ 3) = 0 ∧ pLine v (pBig x y z)) ∧
    (pCritical α δ v ∧ v.2 (-θ) = 0 ↔
      if j = 1 then con ∨ ln else
        (∃ x y : k, pLine v (pCubic 1 x + y • pA)) ∨
          (∃ z : k, pLine v (pA + z • pT)) ∨ pLine v pT) ∧
    (con ∧ ln ↔ pLine v pS) := by
  dsimp only
  simp only [pBig_eq, pMix_eq, pLin_eq, pAT_eq]
  simp only [pCubic_eq, pT_eq, pS_eq]
  by_cases hv : ∃ l s b r u a p t q : k, v = pVal l s b r u a p t q
  · obtain ⟨l,s,b,r,u,a,p,t,q,rfl⟩ := hv
    simp only [pCritical_val he hi j α hα, pL_val, pLine_val, pEq_val]
    exact pureCases j α hα l s b r u a p t q
  · have hnc : ¬pCritical α (if j = 1 then 1 else 0) v := by
      intro hc
      obtain ⟨l,s,b,r,u,a,p,t,q,hh,_⟩ := pExtractGood he _ _ _ hc
      exact hv ⟨l,s,b,r,u,a,p,t,q,hh⟩
    have hn (l s b r u a p t q : k) : v ≠ pVal l s b r u a p t q :=
      fun hh => hv ⟨l,s,b,r,u,a,p,t,q,hh⟩
    have hnl (l s b r u a p t q : k) : ¬pLine v (pVal l s b r u a p t q) := by
      rintro ⟨c,_,hh⟩
      exact hn _ _ _ _ _ _ _ _ _ (hh.trans (pshapeMul c l s b r u a p t q))
    simp [hnc, hn, hnl]

end CriticalE6
end
