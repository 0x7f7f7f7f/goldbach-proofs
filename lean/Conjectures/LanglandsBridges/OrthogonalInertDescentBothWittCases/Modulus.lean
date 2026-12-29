import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Index
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Normed.Field.ProperSpace
import Mathlib.Algebra.Group.TypeTags.Hom
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Frames
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Averages
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Spherical
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Flags

/- 幺幂根基与稳定子的格子指数及共轭模数。 -/

namespace LiuInert

noncomputable section
namespace IW
open Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
    {g : G →* M k n} {a b h : G}

def External (g : G →* M k n) (a : G) : Prop :=
  ∀ i : I n, grade n n i ≠ n →
    (g a).mulVec (Pi.single i 1) = Pi.single i 1 ∨
    (g a).mulVec (Pi.single i 1) = -Pi.single i 1

theorem External.of_sign {A : M k n} (ha : MiddleIso A)
    (he : g a = A ∨ g a = -A) : External g a := by
  intro i hi
  rcases he with h|h
  · exact Or.inl (h.symm ▸ ha.2 i hi)
  right
  rw [h,Matrix.neg_mulVec,ha.2 i hi]

theorem External.mul (ha : External g a) (hb : External g b) : External g (a*b) := by
  intro i hi
  rw [map_mul,← Matrix.mulVec_mulVec]
  rcases hb i hi with h|h
  · rw [h]
    exact ha i hi
  rw [h,Matrix.mulVec_neg]
  rcases ha i hi with h|h
  · exact Or.inr (congrArg Neg.neg h)
  exact Or.inl ((congrArg Neg.neg h).trans (neg_neg _))

theorem External.inv (ha : External g a) : External g a⁻¹ := by
  intro i hi
  have he : (g a⁻¹).mulVec ((g a).mulVec (Pi.single i 1)) = Pi.single i 1 := by
    rw [Matrix.mulVec_mulVec,← map_mul,inv_mul_cancel,map_one,Matrix.one_mulVec]
  rcases ha i hi with h|h
  · left
    rwa [h] at he
  right
  rw [h,Matrix.mulVec_neg] at he
  exact (neg_neg _).symm.trans (congrArg Neg.neg he)

def outsideGroup (g : G →* M k n) : Subgroup G where
  carrier := {a | External g a}
  one_mem' := fun i hi => Or.inl (by rw [map_one,Matrix.one_mulVec])
  mul_mem' := fun ha hb => External.mul ha hb
  inv_mem' := fun ha => External.inv ha

theorem External.zpow (ha : External g a) (i : ℤ) : External g (a^i) :=
  (outsideGroup g).zpow_mem ha i

theorem External.entry (hg : model g) (ha : External g a) {i j : I n}
    (hij : grade n n i ≠ grade n n j) : g a i j = 0 := by
  have hn : i ≠ j := fun e => hij (congrArg _ e)
  by_cases hj : grade n n j = n
  · have hi : grade n n (bar i) ≠ n := by
      have := grade_bar n i
      omega
    have hj' : mid (Pi.single j (1 : k) : P k n) = Pi.single j 1 := by
      apply (mid_eq _).mpr
      intro l hl
      exact Pi.single_eq_of_ne (fun he : l = j => hl (he.symm ▸ hj)) _
    have hp := model_pol hg a⁻¹ (Pi.single (bar i) 1) ((g a).mulVec (Pi.single j 1))
    rw [Matrix.mulVec_mulVec,← map_mul,inv_mul_cancel,map_one,Matrix.one_mulVec] at hp
    have he : pol (Pi.single (bar i) 1) ((g a).mulVec (Pi.single j 1)) = 0 := by
      rw [← hp]
      rcases ha.inv _ hi with h|h
      · rw [h,orth_single hi hj']
      rw [h,pol_eq,map_neg,LinearMap.neg_apply,← pol_eq,orth_single hi hj',neg_zero]
    rcases i with l|l|⟨⟩
    · change pol (Pi.single (f l) 1) _ = 0 at he
      rw [fpol,Matrix.mulVec_single_one] at he
      exact he
    · change pol (Pi.single (e l) 1) _ = 0 at he
      rw [epol,Matrix.mulVec_single_one] at he
      exact he
    exact (hi rfl).elim
  rcases ha j hj with h|h <;>
    simpa only [Matrix.mulVec_single_one,Matrix.col_apply,Pi.neg_apply,
      Pi.single_eq_of_ne hn,neg_zero] using congrFun h i

theorem External.conj (hg : model g) (ha : External g a) (u : G) (hu : U g u) :
    U g (a*u*a⁻¹) := by
  intro i j hij
  rw [map_mul,map_mul]
  have he : (g a * g u * g a⁻¹) i j = (g a * (1 : M k n) * g a⁻¹) i j := by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : grade n n s = grade n n j
    · rw [Matrix.mul_apply,Matrix.mul_apply]
      congr 1
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : grade n n i = grade n n r
      · rw [hu r s (by omega),Matrix.one_apply]
      rw [ha.entry hg hr,zero_mul,zero_mul]
    rw [ha.inv.entry hg hs,mul_zero,mul_zero]
  rw [he,Matrix.mul_one,← map_mul,mul_inv_cancel,map_one,Matrix.one_apply]

end IW
end

noncomputable section
namespace IW
open Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n q : ℕ}
    {g : G →* M k n} {a : G} {ord : k → ℤ} {π : k}

def EntryBound (A : M k n) (C : ℝ) : Prop := ∀ i j, ‖A i j‖ ≤ C

theorem EntryBound.one {C : ℝ} (hc : 1 ≤ C) : EntryBound (1 : M k n) C := by
  intro i j
  rw [Matrix.one_apply]
  split
  · rwa [norm_one]
  rw [norm_zero]
  exact zero_le_one.trans hc

theorem EntryBound.neg {A : M k n} {C : ℝ} (ha : EntryBound A C) :
    EntryBound (-A) C := fun i j => by rw [Matrix.neg_apply,norm_neg];exact ha i j

theorem EntryBound.add (s : Scale k q ord π) {A B : M k n} {C : ℝ}
    (ha : EntryBound A C) (hb : EntryBound B C) :
    EntryBound (A+B) C := fun i j => (s.ds.na _ _).trans (max_le (ha i j) (hb i j))

theorem EntryBound.mul (s : Scale k q ord π) {A B : M k n} {C D : ℝ}
    (ha : EntryBound A C) (hb : EntryBound B D) (hc : 0 ≤ C) (hd : 0 ≤ D) :
    EntryBound (A*B) (C*D) := by
  intro i j
  rw [Matrix.mul_apply]
  apply nsum s.ds.na _ _ (mul_nonneg hc hd)
  intro r _
  rw [norm_mul]
  exact mul_le_mul (ha i r) (hb r j) (norm_nonneg _) hc

def PowerBound (g : G →* M k n) (a : G) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ i : ℤ, EntryBound (g (a^i)) C

theorem power_nat (h : ∃ C : ℝ, 1 ≤ C ∧
    (∀ i : ℕ, EntryBound (g (a^i)) C) ∧ ∀ i : ℕ, EntryBound (g (a⁻¹^i)) C) :
    PowerBound g a := by
  obtain ⟨C,hc,ha,hb⟩ := h
  refine ⟨C,hc,fun i => ?_⟩
  cases i with
  | ofNat i => simpa only [Int.ofNat_eq_natCast,zpow_natCast] using ha i
  | negSucc i => simpa only [zpow_negSucc,inv_pow] using hb (i+1)

theorem power_involution (s : Scale k q ord π) (g : G →* M k n) (a : G) (ha : a*a=1) :
    PowerBound g a := by
  obtain ⟨t,ht⟩ := s.finite_bound fun i : I n × I n => g a i.1 i.2
  have hc : 1 ≤ (q:ℝ)^t := one_le_pow₀ s.ds.big.le
  have hb (i : ℕ) : a^i = 1 ∨ a^i = a := by
    induction i with
    | zero => exact Or.inl (pow_zero _)
    | succ i ih =>
      rw [pow_succ]
      rcases ih with h|h
      · exact Or.inr (by rw [h,one_mul])
      exact Or.inl (by rw [h,ha])
  have he (i : ℕ) : EntryBound (g (a^i)) ((q:ℝ)^t) := by
    rcases hb i with e|e
    · rw [e,map_one]
      exact EntryBound.one hc
    rw [e]
    exact fun l j => ht (l,j)
  exact power_nat ⟨_,hc,he,by rw [inv_eq_of_mul_eq_one_right ha];exact he⟩

theorem power_aux (s : Scale k q ord π) {D : M k n} {C : ℝ} (hc : 1 ≤ C)
    (hd : EntryBound D C) (hz : D * D = 0) (ha : g a = 1+D ∨ g a = -(1+D)) (i : ℕ) :
    EntryBound (g (a^i)) C ∧ EntryBound (g (a^i)*D) C := by
  induction i with
  | zero =>
    rw [pow_zero,map_one,one_mul]
    exact ⟨EntryBound.one hc,hd⟩
  | succ i ih =>
    rw [pow_succ,map_mul]
    rcases ha with h|h
    · rw [h,mul_add,mul_one,add_mul,mul_assoc _ D D,hz,mul_zero,add_zero]
      exact ⟨ih.1.add s ih.2,ih.2⟩
    rw [h,mul_neg,mul_add,mul_one,neg_mul,add_mul,mul_assoc _ D D,hz,mul_zero,add_zero]
    exact ⟨(ih.1.add s ih.2).neg,ih.2.neg⟩

theorem power_square (s : Scale k q ord π) {A : M k n}
    (hz : (A-1)^2 = 0) (ha : g a = A ∨ g a = -A) :
    PowerBound g a := by
  let D := A-1
  have hz' : D*D=0 := by rw [← pow_two];exact hz
  have he : 1+D=A := by rw [add_comm]; exact sub_add_cancel _ _
  obtain ⟨t,ht⟩ := s.finite_bound fun i : I n × I n => D i.1 i.2
  have hc : 1 ≤ (q:ℝ)^t := one_le_pow₀ s.ds.big.le
  have hd : EntryBound D ((q:ℝ)^t) := fun i j => ht (i,j)
  have hi : g a⁻¹ = 1 + -D ∨ g a⁻¹ = -(1 + -D) := by
    have hh : (1+D)*(1 + -D) = 1 := by
      rw [add_mul,one_mul,mul_add,mul_one,mul_neg,hz',neg_zero,add_zero,add_assoc,neg_add_cancel,add_zero]
    have hl : g a⁻¹ * g a = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
    rcases ha with h|h
    · left
      apply left_inv_eq_right_inv hl
      rwa [h,← he]
    right
    apply left_inv_eq_right_inv hl
    rwa [h,← he,neg_mul_neg]
  refine power_nat ⟨_,hc,fun i => (power_aux (g:=g) (a:=a) s hc hd hz' (by rwa [he]) i).1,fun i => ?_⟩
  exact (power_aux s hc hd.neg (by rw [neg_mul_neg,hz']) hi i).1

end IW
end

noncomputable section
namespace IW
open IT

variable {G : Type} [Group G]

theorem pull_lower {b : G} {B C : Subgroup G} : pull b B ≤ C ↔ B ≤ pull b⁻¹ C := by
  constructor
  · intro h
    simpa only [← pull_mul,mul_inv_cancel,pull_one] using pull_mono b⁻¹ h
  intro h
  simpa only [← pull_mul,inv_mul_cancel,pull_one] using pull_mono b h

theorem power_fixed (A : ℕ → Subgroup G) (b : G)
    (hf : ∀ i j, (A i).relIndex (A j) ≠ 0)
    (m : ℕ) (hm : ∀ i : ℤ, pull (b^i) (A 0) ≤ A m) :
    Modulus A b 1 := by
  let B := ⨆ i : ℤ, pull (b^i) (A 0)
  have h0 : A 0 ≤ B := by
    simpa only [zpow_zero,pull_one] using
      le_iSup (fun i : ℤ => pull (b^i) (A 0)) 0
  have hB : B ≤ A m := iSup_le hm
  have he : pull b B = B := by
    apply le_antisymm
    · apply pull_lower.mpr
      apply iSup_le
      intro i
      apply pull_lower.mp
      rw [← pull_mul,← zpow_add_one]
      exact le_iSup (fun j : ℤ => pull (b^j) (A 0)) (i+1)
    apply iSup_le
    intro i
    apply (show pull b⁻¹ (pull (b^i) (A 0)) ≤ B → _ from
      fun h => by simpa only [inv_inv] using pull_lower.mp h)
    rw [← pull_mul,← zpow_sub_one]
    exact le_iSup (fun j : ℤ => pull (b^j) (A 0)) (i-1)
  have ht : pull b (A 0) ≤ B := (pull_mono b h0).trans he.le
  have hi := pull_index b (A 0) B
  rw [he] at hi
  refine ⟨0,m,h0.trans hB,ht.trans hB,?_⟩
  have hj : ((pull b (A 0)).relIndex (A m) : ℂ) = ((A 0).relIndex (A m) : ℂ) := by
    rw [index_tower ht hB,index_tower h0 hB,hi]
  rw [hj,div_self (Nat.cast_ne_zero.mpr (hf 0 m))]

end IW
end

noncomputable section
namespace IW
open Inert IT

variable {k G : Type} [NontriviallyNormedField k] [LocallyCompactSpace k] [Group G]
    {n q : ℕ} {g : G →* M k n} {a b : G} {ord : k → ℤ} {π : k}

theorem External.stage_pull (hg : model g) (s : Scale k q ord π) (ha : External g a)
    (i : ℕ) : ∃ j, pull a (stage g s i) ≤ stage g s j := by
  obtain ⟨j,hj⟩ := stage_conj g s hg a⁻¹ (ha.inv.conj hg) i
  exact ⟨j,pull_lower.mpr (fun b hb => hj b hb)⟩

theorem modulus_product (hg : model g) (s : Scale k q ord π) (ha : External g a)
    (hb : External g b) (h : Modulus (stage g s) a 1) (h' : Modulus (stage g s) b 1) :
    Modulus (stage g s) (a*b) 1 := by
  simpa only [one_mul] using
    h.mul h' (stage_mono g s) (stage_idx g s hg) (ha.stage_pull hg s) (hb.stage_pull hg s)

theorem modulus_power (hg : model g) (s : Scale k q ord π)
    (ha : External g a) (h : PowerBound g a) : Modulus (stage g s) a 1 := by
  obtain ⟨C,hc,hp⟩ := h
  have h0 : 0 ≤ C := zero_le_one.trans hc
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (C*1*C) s.ds.big
  apply power_fixed _ _ (stage_idx g s hg) m
  intro i
  apply pull_lower.mpr
  intro x hx
  apply mem_pull.mpr
  apply stage_of_norm _ _ _ _ ((ha.zpow i).inv.conj hg _ hx.1)
  rw [map_mul,map_mul,inv_inv,← zpow_neg]
  have hx' : EntryBound (g x) 1 := fun l j => by
    simpa only [IT.cap,Nat.cast_zero,mul_zero,zpow_zero] using hx.2 l j
  have H := ((hp (-i)).mul s hx' h0 zero_le_one).mul s (hp i) (mul_nonneg h0 zero_le_one) h0
  exact fun l j => (H l j).trans hm.le

end IW
end

noncomputable section
namespace IW
open Inert IT

variable {k G : Type} [NontriviallyNormedField k] [Group G]
    {n q : ℕ} {g : G →* M k n} {ord : k → ℤ} {π : k}

theorem negative_refl (gi : Function.Injective g) (hg : model g) {v : P k n} (hv : Q v ≠ 0) :
    ∃ b, g b = -reflM v ∧ b*b=1 := by
  have hd : (-reflM v).det = 1 := by
    have hc : Fintype.card (I n) = 2*(2*n)+1 := by
      simp only [I,J,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
      omega
    rw [Matrix.det_neg,hc,pow_succ,pow_mul,neg_one_sq,one_pow,one_mul,refl_det hv,neg_mul_neg,
      one_mul]
  have hp (x) : Q ((-reflM v).mulVec x) = Q x := by
    rw [Matrix.neg_mulVec,← neg_one_smul k ((reflM v).mulVec x),Q_smul,refl_iso hv,
      neg_one_mul,neg_one_mul,neg_neg]
  obtain ⟨b,hb⟩ := (hg _).mpr ⟨hd,hp⟩
  refine ⟨b,hb,gi ?_⟩
  rw [map_mul,hb,neg_mul_neg,map_one]
  apply Matrix.mulVec_injective
  funext x
  rw [← Matrix.mulVec_mulVec,refl_twice hv,Matrix.one_mulVec]

variable [LocallyCompactSpace k]

theorem modulus_lift (s : Scale k q ord π) (g : G →* M k n) (gi : Function.Injective g)
    (hg : model g) (A : M k n) (ha : MiddleIso A) (a : G) (he : g a = A ∨ g a = -A) :
    Modulus (stage g s) a 1 := by
  have hm := External.of_sign ha he
  by_cases h : ∀ x, Q (A.mulVec x - x) = 0
  · exact modulus_power hg s hm (power_square s (ha.square h) he)
  obtain ⟨x,hx⟩ := not_forall.mp h
  let B := reflM (A.mulVec x - x)
  have hb : MiddleIso B := ha.reflect hx
  obtain ⟨b,hb',h2⟩ := negative_refl gi hg hx
  have hbe : External g b := External.of_sign hb (Or.inr hb')
  have hn : g (b*a) = B*A ∨ g (b*a) = -(B*A) := by
    rw [map_mul,hb']
    rcases he with h|h
    · right
      rw [h,neg_mul]
    left
    rw [h,neg_mul_neg]
  have hi := modulus_lift s g gi hg (B*A) (hb.mul ha) (b*a) hn
  have hp := modulus_power hg s hbe (power_involution s g b h2)
  have ht := modulus_product hg s hbe (hbe.mul hm) hp hi
  rwa [← mul_assoc,h2,one_mul] at ht
termination_by (A-1).rank
decreasing_by exact ha.drop hx

theorem modulus_U (s : Scale k q ord π) (g : G →* M k n) (gi : Function.Injective g)
    (hg : model g) (h : G) (hh : MiddleIso (g h)) :
    IT.Modulus (IT.stage g s) h 1 :=
  modulus_lift s g gi hg (g h) hh h (Or.inl rfl)

end IW
end

noncomputable section
namespace IFreq.Cells
open Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
    {g : G →* M k n} {a : G}

def slot (i j : I n) :=
  ∃ t : Cell n, (i = e (tail t.val.2) ∧ j = f (pre t.val.1)) ∨
    (i = e (pre t.val.1) ∧ j = f (tail t.val.2))

theorem axes (hn : 2 ≤ n) (l : I n) :
    (∃ i, l=e (pre i)) ∨ (∃ j, l=e (tail j)) ∨ l=e (hi hn) ∨
    (∃ i, l=f (pre i)) ∨ (∃ j, l=f (tail j)) ∨ l=f (hi hn) ∨ l=z := by
  rcases l with l|l|⟨⟩
  · rcases pt_cases hn l with ⟨i,rfl⟩ | ⟨j,rfl⟩ | rfl
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr (Or.inl ⟨j,rfl⟩)
    exact Or.inr (Or.inr (Or.inl rfl))
  · refine Or.inr (Or.inr (Or.inr ?_))
    rcases pt_cases hn l with ⟨i,rfl⟩ | ⟨j,rfl⟩ | rfl
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr (Or.inl ⟨j,rfl⟩)
    exact Or.inr (Or.inr (Or.inl rfl))
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))

theorem levz (n : ℕ) : lev n z = n := rfl
theorem tauz (n : ℕ) : τ n z = n := rfl

theorem located (hn : 2 ≤ n) (i j : I n) (hl : lev n i < lev n j) (ht : τ n i ≤ τ n j) :
    slot i j := by
  rcases axes hn i with ⟨r,rfl⟩ | ⟨t,rfl⟩ | rfl | ⟨r,rfl⟩ | ⟨t,rfl⟩ | rfl | rfl <;>
    rcases axes hn j with ⟨r',rfl⟩ | ⟨t',rfl⟩ | rfl | ⟨r',rfl⟩ | ⟨t',rfl⟩ | rfl | rfl <;>
    simp only [tau_pre,tau_tail,tau_hi,tau_pre_f,tau_tail_f,tau_hi_f,tauz,
      lev_pre,lev_tail,lev_hi,lev_pre_f,lev_tail_f,lev_hi_f,levz] at hl ht <;> try omega
  · exact ⟨⟨(r,t'),by dsimp;omega⟩,Or.inr ⟨rfl,rfl⟩⟩
  exact ⟨⟨(r',t),by dsimp;omega⟩,Or.inl ⟨rfl,rfl⟩⟩

theorem slot_values {i j : I n} (h : slot i j) :
    lev n i < lev n j ∧ τ n i ≤ τ n j := by
  rcases h with ⟨⟨⟨r,t⟩,h⟩,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
    simp only [lev_tail,lev_pre,lev_tail_f,lev_pre_f,tau_tail,tau_pre,tau_tail_f,tau_pre_f] <;>
    dsimp only at h <;> omega

theorem rigid (hn : 2 ≤ n) (hg : model g) (ha : a ∈ Szero hg)
    (i j : I n) (h : ¬slot i j) : g a i j = (1 : M k n) i j := by
  obtain ⟨hu,ht⟩ : U g a ∧ (g a).BlockTriangular (τ n) := ha
  rw [Matrix.one_apply]
  rcases lt_or_ge (lev n i) (lev n j) with hl|hl
  · have hlt : τ n j < τ n i := lt_of_not_ge fun t => h (located hn _ _ hl t)
    rw [ht hlt,ite_eq_right (fun e => hl.ne (congrArg (lev n) e))]
  exact hu _ _ hl

theorem antisym (hn : 2 ≤ n) (hg : model g) (ha : a ∈ Szero hg) (r t : J n) :
    g a (e t) (f r) + g a (e r) (f t) = 0 := by
  have hf (p q : J n) : g a (f p) (f q) = if p=q then 1 else 0 := by
    rw [rigid hn hg ha _ _ (by simp [slot,e,f])]
    simp [Matrix.one_apply,f]
  have hz (p : J n) : g a z (f p) = 0 := by
    rw [rigid hn hg ha _ _ (by simp [slot,e,z])]
    simp [Matrix.one_apply,f,z]
  have hp := ppol hg a (Pi.single (f r) 1) (Pi.single (f t) 1)
  rw [Matrix.mulVec_single_one,Matrix.mulVec_single_one,fpol,IW.pol_eq,IW.polar_apply] at hp
  change (∑ l : J n, g a (e l) (f r) * g a (f l) (f t)) + g a z (f r) * g a z (f t) +
    ((∑ l : J n, g a (e l) (f t) * g a (f l) (f r)) + g a z (f t) * g a z (f r)) =
    (Pi.single (f t) 1 : P k n) (e r) at hp
  simp only [hf,hz,add_zero,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true] at hp
  simpa [e,f] using hp

end IFreq.Cells
end

noncomputable section
namespace IFreq.Cells
open Inert

variable {k : Type} [NontriviallyNormedField k] {n : ℕ}

def delta (x : Cell n → k) : M k n := Matrix.of fun i j =>
  ∑ t : Cell n, x t *
    ((if i=e (tail t.val.2) ∧ j=f (pre t.val.1) then 1 else 0) -
      (if i=e (pre t.val.1) ∧ j=f (tail t.val.2) then 1 else 0))

def mat (x : Cell n → k) : M k n := 1 + delta x

theorem no_slot (x : Cell n → k) {i j : I n} (h : ¬slot i j) : delta x i j = 0 := by
  rw [delta,Matrix.of_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [ite_eq_right (fun a => h ⟨t,Or.inl a⟩),ite_eq_right (fun a => h ⟨t,Or.inr a⟩),
    sub_zero,mul_zero]

theorem mat_off (x : Cell n → k) {i j : I n} (h : ¬slot i j) :
    mat x i j = (1 : M k n) i j := by
  rw [mat,Matrix.add_apply,no_slot x h,add_zero]

theorem mat_upper (x : Cell n → k) : Minor.Upper (lev n) (mat x) := by
  intro j i h
  rw [mat_off x (fun hs => (slot_values hs).1.not_ge h),Matrix.one_apply]

theorem mat_tri (x : Cell n → k) : (mat x).BlockTriangular (τ n) := by
  intro i j h
  rw [mat_off x (fun hs => h.not_ge (slot_values hs).2),Matrix.one_apply,
    ite_eq_right (fun e => h.ne (congrArg (τ n) e.symm))]

theorem pre_tail_ne (r : Fin n) (s : Fin (n-1)) : pre r ≠ tail s := by
  intro h
  have he := congrArg Fin.val h
  change r.val = n+s.val at he
  omega

theorem pre_eq {r t : Fin n} : pre r = pre t ↔ r=t :=
  ⟨fun h => Fin.ext (congrArg (fun l : J n => l.val) h),fun h => congrArg pre h⟩

theorem tail_eq {r t : Fin (n-1)} : tail r = tail t ↔ r=t :=
  ⟨fun h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)),fun h => congrArg tail h⟩

theorem mat_one (x : Cell n → k) (s : Cell n) :
    mat x (e (tail s.val.2)) (f (pre s.val.1)) = x s := by
  have he (t : Cell n) :
      (tail s.val.2 = tail t.val.2 ∧ pre s.val.1 = pre t.val.1) ↔ t=s := by
    rw [tail_eq,pre_eq,and_comm,← Prod.ext_iff,← Subtype.ext_iff,eq_comm]
  simp only [mat,Matrix.add_apply,Matrix.one_apply,delta,Matrix.of_apply,e,f,
    reduceCtorEq,ite_false,Sum.inl.injEq,Sum.inr.injEq,he,
    fun i j => (pre_tail_ne i j).symm,false_and,sub_zero,zero_add]
  simp

theorem mat_two (x : Cell n → k) (s : Cell n) :
    mat x (e (pre s.val.1)) (f (tail s.val.2)) = -x s := by
  have he (t : Cell n) :
      (pre s.val.1 = pre t.val.1 ∧ tail s.val.2 = tail t.val.2) ↔ t=s := by
    rw [pre_eq,tail_eq,← Prod.ext_iff,← Subtype.ext_iff,eq_comm]
  simp only [mat,Matrix.add_apply,Matrix.one_apply,delta,Matrix.of_apply,e,f,
    reduceCtorEq,ite_false,Sum.inl.injEq,Sum.inr.injEq,he,pre_tail_ne,false_and,
    zero_sub,zero_add]
  simp

theorem prod_delta (x y : Cell n → k) : delta x * delta y = 0 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases h : slot i l
  · have he : ¬slot l j := by
      rcases h with ⟨s,⟨_,rfl⟩ | ⟨_,rfl⟩⟩ <;> simp [slot,e,f]
    rw [no_slot y he,mul_zero]
  rw [no_slot x h,zero_mul]

theorem mat_mul (x y : Cell n → k) : mat (x+y) = mat x * mat y := by
  have he : delta (x+y) = delta x + delta y := by
    ext i j
    simp only [delta,Matrix.of_apply,Pi.add_apply,add_mul,
      Finset.sum_add_distrib,Matrix.add_apply]
  rw [mat,mat,mat,he,add_mul,mul_add,mul_add,prod_delta]
  simp only [one_mul,mul_one,add_zero]
  rw [add_assoc,add_comm (delta y)]

end IFreq.Cells
end

noncomputable section
namespace IFreq.Cells
open Inert

variable {k : Type} [NontriviallyNormedField k] {n : ℕ}

theorem single_eval (v : P k n) (i r c : I n) :
    (∑ j : I n, (if i=r ∧ j=c then 1 else (0:k))*v j) = if i=r then v c else 0 := by
  by_cases h : i=r <;> simp [h]

theorem delta_eval (x : Cell n → k) (v : P k n) (i : I n) :
    (delta x).mulVec v i = ∑ t, x t *
      ((if i=e (tail t.val.2) then v (f (pre t.val.1)) else 0) -
        (if i=e (pre t.val.1) then v (f (tail t.val.2)) else 0)) := by
  change (∑ j : I n, delta x i j * v j) = _
  simp only [delta,Matrix.of_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  simp only [mul_assoc,← Finset.mul_sum,sub_mul,Finset.sum_sub_distrib,single_eval]

theorem pair_zero (v : P k n) (r t : J n) (c : k) :
    (∑ l : J n, (c*((if e l=e t then v (f r) else 0) -
      (if e l=e r then v (f t) else 0))) * v (f l)) = 0 := by
  simp only [e,Sum.inl.injEq,mul_sub,sub_mul,mul_ite,mul_zero,ite_mul,zero_mul,
    Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

theorem sum_zero (x : Cell n → k) (v : P k n) :
    (∑ l : J n, (delta x).mulVec v (e l) * v (f l)) = 0 := by
  simp only [delta_eval,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun _ _ => pair_zero _ _ _ _

theorem mat_Q (x : Cell n → k) (v : P k n) : Inert.Q ((mat x).mulVec v) = Inert.Q v := by
  have hf (l : J n) : (delta x).mulVec v (f l) = 0 := by simp [delta_eval,e,f]
  have hz : (delta x).mulVec v z = 0 := by simp [delta_eval,e,z]
  simp only [mat,Matrix.add_mulVec,Matrix.one_mulVec,Inert.Q,Pi.add_apply,hf,hz,add_zero,add_mul,
    Finset.sum_add_distrib,sum_zero]

end IFreq.Cells
end

noncomputable section
namespace IFreq
open Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}

namespace Cells
variable {g : G →* M k n}

def read (g : G →* M k n) (a : G) (t : Cell n) : k :=
  g a (e (tail t.val.2)) (f (pre t.val.1))

theorem read_mat (hn : 2 ≤ n) (hg : model g) (a : G) (ha : a ∈ Szero hg) :
    mat (read g a) = g a := by
  ext i j
  by_cases h : slot i j
  · rcases h with ⟨t,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · rw [mat_one]; rfl
    rw [mat_two]
    exact (eq_neg_of_add_eq_zero_right (antisym hn hg ha _ _)).symm
  rw [mat_off _ h,rigid hn hg ha _ _ h]

theorem realize (hg : model g) (x : Cell n → k) :
    ∃ a : Additive (Szero hg), g (a.toMul : G) = mat x := by
  obtain ⟨a,ha⟩ := (hg _).mpr ⟨(mat_upper x).det,mat_Q x⟩
  have hu : U g a := by
    intro i j hij
    rw [ha]
    exact mat_upper x _ _ hij
  have ht : (g a).BlockTriangular (τ n) := by rw [ha]; exact mat_tri x
  exact ⟨Additive.ofMul (⟨a,hu,ht⟩ : Szero hg),ha⟩

theorem basis_equiv (hn : 2 ≤ n) (gi : Function.Injective g) (hg : model g) :
    ∃ E : (Cell n → k) ≃+ Additive (Szero hg),
      ∀ x, g ((E x).toMul : G) = mat x := by
  choose X hX using realize hg
  let Y := fun a : Additive (Szero hg) => read g (a.toMul : G)
  have hx : Function.LeftInverse Y X := by
    intro x
    funext t
    dsimp only [Y,read]
    rw [hX,mat_one]
  have hy : Function.RightInverse Y X := by
    intro a
    apply Additive.toMul.injective
    apply Subtype.ext
    apply gi
    rw [hX]
    exact read_mat hn hg _ a.toMul.property
  have hmul (x y) : X (x+y) = X x + X y := by
    apply Additive.toMul.injective
    apply Subtype.ext
    apply gi
    change g ((X (x+y)).toMul : G) = g (((X x).toMul : G)*((X y).toMul : G))
    rw [map_mul,hX,hX,hX,mat_mul]
  exact ⟨{ toFun := X, invFun := Y, left_inv := hx, right_inv := hy, map_add' := hmul },hX⟩

end Cells

theorem coordinates (hn : 2 ≤ n) (g : G →* M k n) (gi : Function.Injective g) (hg : model g) :
    ∃ E : (Cell n → k) ≃+ Additive (Szero hg), ∀ x i j,
      g ((E x).toMul : G) i j = (1 : M k n) i j + ∑ t : Cell n, x t *
        ((if i=e (tail t.val.2) ∧ j=f (pre t.val.1) then 1 else 0) -
          (if i=e (pre t.val.1) ∧ j=f (tail t.val.2) then 1 else 0)) := by
  obtain ⟨E,hE⟩ := Cells.basis_equiv hn gi hg
  exact ⟨E,fun x i j => by rw [hE];rfl⟩

end IFreq
end

noncomputable section
namespace IFreq.Cells
open Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
    {g : G →* M k n} {c : G}

theorem delta_add (x y : Cell n → k) : delta (x+y) = delta x + delta y := by
  ext i j
  simp only [delta,Matrix.of_apply,Pi.add_apply,add_mul,
    Finset.sum_add_distrib,Matrix.add_apply]

theorem delta_scale (a : k) (x : Cell n → k) : delta (a • x) = a • delta x := by
  ext i j
  simp only [delta,Matrix.of_apply,Pi.smul_apply,Matrix.smul_apply,
    smul_eq_mul,mul_assoc,Finset.mul_sum]

def action (g : G →* M k n) (c : G) : (Cell n → k) →ₗ[k] (Cell n → k) where
  toFun x t := (g c * delta x * g c⁻¹) (e (tail t.val.2)) (f (pre t.val.1))
  map_add' x y := by
    funext t
    rw [delta_add,mul_add,add_mul,Matrix.add_apply,Pi.add_apply]
  map_smul' a x := by
    funext t
    rw [delta_scale,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,Pi.smul_apply]
    rfl

theorem conj_mat (hn : 2 ≤ n) (hg : model g) (hnorm : IT.pull c (Szero hg) = Szero hg)
    (E : (Cell n → k) ≃+ Additive (Szero hg))
    (hE : ∀ x, g ((E x).toMul : G) = mat x) (x : Cell n → k) :
    g (c*((E x).toMul : G)*c⁻¹) = mat (action g c x) := by
  let a : G := (E x).toMul
  have ha : c*a*c⁻¹ ∈ Szero hg := by
    rw [← IT.mem_pull,hnorm]
    exact (E x).toMul.property
  have h : g (c*a*c⁻¹) = 1 + g c * delta x * g c⁻¹ := by
    dsimp only [a]
    rw [map_mul,map_mul,hE,mat,mul_add,mul_one,add_mul,← map_mul g c c⁻¹,mul_inv_cancel,map_one]
  have hr : read g (c*a*c⁻¹) = action g c x := by
    funext t
    rw [read,h,Matrix.add_apply,Matrix.one_apply,
      ite_eq_right (by simp [e,f]),zero_add]
    rfl
  rw [← hr,read_mat hn hg _ ha]

theorem action_equiv (hn : 2 ≤ n) (gi : Function.Injective g) (hg : model g)
    (hnorm : IT.pull c (Szero hg) = Szero hg)
    (E : (Cell n → k) ≃+ Additive (Szero hg))
    (hE : ∀ x, g ((E x).toMul : G) = mat x) :
    ∃ L : (Cell n → k) ≃ₗ[k] (Cell n → k),
      (∀ x, L x = action g c x) ∧
      ∀ x, ((E (L x)).toMul : G) = c*((E x).toMul : G)*c⁻¹ := by
  have he (x) : ((E (action g c x)).toMul : G) = c*((E x).toMul : G)*c⁻¹ := by
    apply gi
    rw [hE,conj_mat hn hg hnorm E hE]
  have hi : Function.Injective (action g c) := by
    intro x y h
    have hu : ((E (action g c x)).toMul : G) = ((E (action g c y)).toMul : G) := by rw [h]
    rw [he,he] at hu
    apply E.injective
    apply Additive.toMul.injective
    exact Subtype.ext (mul_left_cancel (mul_right_cancel hu))
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi
  exact ⟨LinearEquiv.ofBijective _ ⟨hi,hs⟩,fun _ => rfl,he⟩

end IFreq.Cells
end

noncomputable section
namespace IFreq.Cells
open Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
    {g : G →* M k n} {c : G}

theorem delta_unit (t : Cell n) : delta (Pi.single t 1 : Cell n → k) =
    Matrix.single (e (tail t.val.2)) (f (pre t.val.1)) 1 -
    Matrix.single (e (pre t.val.1)) (f (tail t.val.2)) 1 := by
  ext i j
  simp [delta,Pi.single_apply,Matrix.single_apply,eq_comm]

theorem unit_entry (a b : M k n) (r s i j : I n) :
    (a*(Matrix.single r s 1 : M k n)*b) i j = a i r * b s j := by
  rw [Matrix.mul_apply,Finset.sum_eq_single s]
  · rw [Matrix.mul_single_apply_same,mul_one]
  · intro t _ h
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ h,zero_mul]
  · simp

theorem unit_effect (hg : model g)
    (hpre : ∀ i : Fin n, (g c).mulVec (std (e (pre i))) = std (e (pre i)))
    (r t : Cell n) :
    action g c (Pi.single t 1) r =
      g c (e (tail r.val.2)) (e (tail t.val.2)) * if t.val.1=r.val.1 then 1 else 0 := by
  have hp : g c (e (tail r.val.2)) (e (pre t.val.1)) = 0 := by
    rw [← mul_std (g c),hpre]
    simp [std,e,fun i j => (pre_tail_ne i j).symm]
  have hf : g c⁻¹ (f (pre t.val.1)) (f (pre r.val.1)) = if t.val.1=r.val.1 then 1 else 0 := by
    rw [padj hg,inv_inv]
    change pol (std (f (pre r.val.1))) ((g c).mulVec (std (e (pre t.val.1)))) = _
    rw [hpre,std,std,IW.pol_eq,IW.polar_swap,← IW.pol_eq,epol]
    simp [Pi.single_apply,f,pre_eq]
  change (g c * delta (Pi.single t 1 : Cell n → k) * g c⁻¹) (e (tail r.val.2)) (f (pre r.val.1)) = _
  rw [delta_unit,mul_sub,sub_mul,Matrix.sub_apply,unit_entry,unit_entry,hp,zero_mul,
    sub_zero,hf]

theorem unit_tri (hg : model g)
    (hpre : ∀ i : Fin n, (g c).mulVec (std (e (pre i))) = std (e (pre i)))
    (htail : ∀ j : Fin (n-1), ∀ l : I n, (∀ t : Fin (n-1), t ≤ j → l ≠ e (tail t)) →
      g c l (e (tail j))=0) (r t : Cell n) (h : t.val.2.val ≤ r.val.2.val) :
    action g c (Pi.single t 1) r =
      if r=t then g c (e (tail r.val.2)) (e (tail r.val.2)) else 0 := by
  rw [unit_effect hg hpre]
  by_cases he : r=t
  · subst t
    rw [ite_eq_left rfl,ite_eq_left rfl,mul_one]
  rw [ite_eq_right he]
  by_cases hf : t.val.1=r.val.1
  · have ht : t.val.2 ≠ r.val.2 := fun e => he (Subtype.ext (Prod.ext hf e)).symm
    have hv : g c (e (tail r.val.2)) (e (tail t.val.2)) = 0 := by
      apply htail
      intro l hl e1
      have hh : r.val.2 = l := (tail_eq.mp (Sum.inl.inj e1))
      exact ht (le_antisymm (Fin.le_def.mpr h) (hh.symm ▸ hl))
    rw [hv,zero_mul]
  rw [ite_eq_right hf,mul_zero]

end IFreq.Cells
end

noncomputable section
namespace IFreq.Cells

open Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n q : ℕ}
    {g : G →* M k n} {ord : k → ℤ} {π : k} {S : Subgroup G}

def pullMul (γ : G) (S : Subgroup G) : S ≃* IT.pull γ S where
  toFun x := ⟨γ⁻¹*(x:G)*γ,by
    rw [IT.mem_pull,← mul_assoc,mul_inv_cancel_left,mul_inv_cancel_right]
    exact x.property⟩
  invFun y := ⟨γ*(y:G)*γ⁻¹,y.property⟩
  left_inv x := by
    apply Subtype.ext
    change γ*(γ⁻¹*(x:G)*γ)*γ⁻¹ = (x:G)
    rw [← mul_assoc,mul_inv_cancel_left,mul_inv_cancel_right]
  right_inv y := by
    apply Subtype.ext
    change γ⁻¹*(γ*(y:G)*γ⁻¹)*γ = (y:G)
    rw [← mul_assoc,inv_mul_cancel_left,inv_mul_cancel_right]
  map_mul' x y := by
    apply Subtype.ext
    change γ⁻¹*((x:G)*(y:G))*γ = γ⁻¹*(x:G)*γ*(γ⁻¹*(y:G)*γ)
    simp only [mul_assoc,mul_inv_cancel_left]

def lift (γ : G) (E : (Cell n → k) ≃+ Additive S) :
    (Cell n → k) ≃+ Additive (IT.pull γ S) :=
  E.trans (MulEquiv.toAdditive (pullMul γ S))

theorem lift_eval (γ : G) (E : (Cell n → k) ≃+ Additive S) (x : Cell n → k) :
    ((lift γ E x).toMul : G) = γ⁻¹*((E x).toMul : G)*γ := rfl

theorem lift_conj (γ b : G) (E : (Cell n → k) ≃+ Additive S)
    (L : (Cell n → k) ≃ₗ[k] (Cell n → k))
    (he : ∀ x, ((E (L x)).toMul : G) = γ*b*γ⁻¹*((E x).toMul : G)*(γ*b*γ⁻¹)⁻¹) (x) :
    ((lift γ E (L x)).toMul : G) = b*((lift γ E x).toMul : G)*b⁻¹ := by
  rw [lift_eval,lift_eval,he]
  simp only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]

theorem continuous_mat : Continuous (mat : (Cell n → k) → M k n) := by
  apply continuous_matrix
  intro i j
  simp only [mat,Matrix.add_apply,delta,Matrix.of_apply]
  exact continuous_const.add (continuous_finsetSum _ (fun t _ =>
    (continuous_apply t).mul continuous_const))

def decode (g : G →* M k n) (γ : G) (a : M k n) (t : Cell n) : k :=
  (g γ * a * g γ⁻¹) (e (tail t.val.2)) (f (pre t.val.1))

theorem decode_cont (g : G →* M k n) (γ : G) : Continuous (decode g γ) := by
  have h : Continuous (fun a : M k n => g γ * a * g γ⁻¹) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  exact continuous_pi fun _ => h.matrix_elem _ _

theorem lift_cont (γ : G) (E : (Cell n → k) ≃+ Additive S)
    (hE : ∀ x, g ((E x).toMul : G) = mat x) :
    Continuous (fun x => g ((lift γ E x).toMul : G)) := by
  simp only [lift_eval,map_mul,hE]
  exact (continuous_const.matrix_mul continuous_mat).matrix_mul continuous_const

theorem lift_decode (γ : G) (E : (Cell n → k) ≃+ Additive S)
    (hE : ∀ x, g ((E x).toMul : G) = mat x) (x) :
    decode g γ (g ((lift γ E x).toMul : G)) = x := by
  funext t
  rw [decode,lift_eval,← map_mul,← map_mul,← mul_assoc,mul_inv_cancel_left,
    mul_inv_cancel_right,hE,mat_one]

theorem cap_open (s : Scale k q ord π) (t : ℤ) : IsOpen {x : k | ‖x‖ ≤ (q:ℝ)^t} := by
  have he : {x : k | ‖x‖ ≤ (q:ℝ)^t} = {x : k | ‖x‖ < (q:ℝ)^(t+1)} := by
    ext x
    by_cases h : x=0
    · rw [h]
      exact iff_of_true (by simp only [Set.mem_ofPred, norm_zero]; exact (zpow_pos s.ds.pos _).le)
        (by simp only [Set.mem_ofPred, norm_zero]; exact zpow_pos s.ds.pos _)
    change ‖x‖ ≤ (q:ℝ)^t ↔ ‖x‖ < (q:ℝ)^(t+1)
    rw [s.hn _ h,zpow_le_zpow_iff_right₀ s.ds.big,zpow_lt_zpow_iff_right₀ s.ds.big]
    omega
  rw [he]
  exact isOpen_lt continuous_norm continuous_const

theorem lift_set (s : Scale k q ord π) (γ : G) (E : (Cell n → k) ≃+ Additive S)
    (hsub : IT.pull γ S ≤ IT.unip g) (m : ℕ) :
    {x | ((lift γ E x).toMul : G) ∈ IT.stage g s m} =
      {x | ∀ i j, ‖g ((lift γ E x).toMul : G) i j‖ ≤ IT.cap q m i j} := by
  ext x
  exact ⟨fun h => h.2,fun h => ⟨hsub (lift γ E x).toMul.property,h⟩⟩

theorem lift_open (s : Scale k q ord π) (γ : G) (E : (Cell n → k) ≃+ Additive S)
    (hE : ∀ x, g ((E x).toMul : G) = mat x)
    (hsub : IT.pull γ S ≤ IT.unip g) (m : ℕ) :
    IsOpen {x | ((lift γ E x).toMul : G) ∈ IT.stage g s m} := by
  rw [lift_set s γ E hsub]
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (cap_open s _).preimage ((lift_cont γ E hE).matrix_elem i j)

theorem lift_compact [LocallyCompactSpace k] (s : Scale k q ord π) (hg : model g)
    (γ : G) (E : (Cell n → k) ≃+ Additive S)
    (hE : ∀ x, g ((E x).toMul : G) = mat x)
    (hsub : IT.pull γ S ≤ IT.unip g) (m : ℕ) :
    IsCompact {x | ((lift γ E x).toMul : G) ∈ IT.stage g s m} := by
  apply ((IT.stage_compact g s hg m).image (decode_cont g γ)).of_isClosed_subset
  · rw [lift_set s γ E hsub]
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le ((lift_cont γ E hE).matrix_elem i j).norm continuous_const
  intro x hx
  exact ⟨_,⟨_,hx,rfl⟩,lift_decode γ E hE x⟩

end IFreq.Cells
end

noncomputable section
namespace IFreq.Grid
open Inert

variable {k : Type} [NontriviallyNormedField k] {q : ℕ} {ord : k → ℤ} {π : k}

theorem digit_level (s : Scale k q ord π) (m : ℕ) (x : k) :
    ‖x‖ ≤ (q:ℝ)^m ↔ ‖x‖ < (q:ℝ)^(m+1) := by
  by_cases hx : x=0
  · rw [hx,norm_zero]
    exact iff_of_true (pow_nonneg s.ds.pos.le _) (pow_pos s.ds.pos _)
  rw [s.hn _ hx,← zpow_natCast,← zpow_natCast,zpow_le_zpow_iff_right₀ s.ds.big,
    zpow_lt_zpow_iff_right₀ s.ds.big]
  omega

theorem digits (s : Scale k q ord π) (hr : Reps k q) (m : ℕ) :
    ∃ r : Fin q → k, (∀ i, ‖r i‖ ≤ (q:ℝ)^(m+1)) ∧
      ∀ x : k, ‖x‖ ≤ (q:ℝ)^(m+1) → ∃! i, ‖x-r i‖ ≤ (q:ℝ)^m := by
  obtain ⟨r,hb,hc⟩ := hr
  let t := (π⁻¹)^(m+1)
  have ht : ‖t‖ = (q:ℝ)^(m+1) := by
    rw [show t = (π⁻¹)^(m+1) from rfl,norm_pow,norm_inv,s.hn _ s.hp,s.ho,zpow_neg_one,inv_inv]
  have ht0 : t ≠ 0 := pow_ne_zero _ (inv_ne_zero s.hp)
  have hp := pow_pos s.ds.pos (m+1)
  refine ⟨fun i => t*r i,fun i => ?_,fun x hx => ?_⟩
  · rw [norm_mul,ht]
    exact mul_le_of_le_one_right hp.le (hb i)
  have hx' : ‖x/t‖ ≤ 1 := by
    rw [norm_div,ht,div_le_iff₀ hp,one_mul]
    exact hx
  have he (i : Fin q) : ‖x-t*r i‖ ≤ (q:ℝ)^m ↔ ‖x/t-r i‖ < 1 := by
    rw [digit_level s,show x - t*r i = t*(x/t-r i) by
      rw [mul_sub,mul_div_cancel₀ _ ht0],norm_mul,ht]
    conv_rhs => rw [← mul_lt_mul_iff_right₀ hp,mul_one]
  obtain ⟨i,hi,hi'⟩ := hc _ hx'
  exact ⟨i,(he i).mpr hi,fun j hj => hi' j ((he j).mp hj)⟩

theorem full_digits (s : Scale k q ord π) (hr : Reps k q) (m : ℕ) :
    ∃ r : Fin (q^m) → k, (∀ i, ‖r i‖ ≤ (q:ℝ)^m) ∧
      ∀ x : k, ‖x‖ ≤ (q:ℝ)^m → ∃! i, ‖x-r i‖ ≤ 1 := by
  induction m with
  | zero =>
    rw [pow_zero,pow_zero]
    refine ⟨fun _ => 0,by simp,fun x hx => ⟨0,?_,fun y _ => Subsingleton.elim y _⟩⟩
    simpa using hx
  | succ m ih =>
    obtain ⟨r,hb,hc⟩ := ih
    obtain ⟨t,ht,ht'⟩ := digits s hr m
    let E : Fin (q^(m+1)) ≃ Fin (q^m) × Fin q :=
      Fintype.equivOfCardEq (by simp [pow_succ])
    refine ⟨fun i => t (E i).2 + r (E i).1,fun i => ?_,fun x hx => ?_⟩
    · exact s.ds.add_le (ht _) ((hb _).trans
        ((pow_le_pow_iff_right₀ s.ds.big).mpr (Nat.le_succ _)))
    obtain ⟨i,hi,hi'⟩ := ht' x hx
    obtain ⟨j,hj,hj'⟩ := hc (x-t i) hi
    refine ⟨E.symm (j,i),?_,fun l hl => ?_⟩
    · simpa only [E.apply_symm_apply,← sub_sub] using hj
    change ‖x - (t (E l).2 + r (E l).1)‖ ≤ 1 at hl
    rw [← sub_sub] at hl
    have hle : ‖x - t (E l).2‖ ≤ (q:ℝ)^m := by
      have h := s.ds.add_le (hl.trans (one_le_pow₀ s.ds.big.le)) (hb (E l).1)
      rwa [sub_add_cancel] at h
    have e := hi' _ hle
    rw [e] at hl
    apply E.injective
    rw [E.apply_symm_apply]
    exact Prod.ext (hj' _ hl) e

end IFreq.Grid
end

noncomputable section
namespace IFreq.Grid
open Inert

theorem count_reps {X T : Type} [AddCommGroup X] [Fintype T]
    (H K : AddSubgroup X) (r : T → X) (hr : ∀ t, r t ∈ K)
    (h : ∀ x ∈ K, ∃! t, x-r t ∈ H) : H.relIndex K = Fintype.card T := by
  let f : T → (↥K ⧸ H.addSubgroupOf K) :=
    fun t => QuotientAddGroup.mk (⟨r t,hr t⟩ : K)
  have hi : Function.Injective f := by
    intro i j e
    have ht : r i - r j ∈ H :=
      (QuotientAddGroup.eq_iff_sub_mem (N:=H.addSubgroupOf K)
        (x:=⟨r i,hr i⟩) (y:=⟨r j,hr j⟩)).mp e
    exact (h _ (hr i)).unique (by rw [sub_self];exact H.zero_mem) ht
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨v,rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨i,hi,_⟩ := h _ v.property
    exact ⟨i,((QuotientAddGroup.eq_iff_sub_mem (N:=H.addSubgroupOf K)
      (x:=v) (y:=⟨r i,hr i⟩)).mpr hi).symm⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩).symm).trans Nat.card_eq_fintype_card

variable {k ι : Type} [NontriviallyNormedField k] {q : ℕ} {ord : k → ℤ} {π : k}

def box (s : Scale k q ord π) (r : ι → ℕ) : AddSubgroup (ι → k) := by
  let S := {x : ι → k | ∀ i, ‖x i‖ ≤ (q:ℝ)^(r i)}
  have hz : 0 ∈ S := by
    intro i
    rw [Pi.zero_apply,norm_zero]
    exact pow_nonneg s.ds.pos.le _
  have ha : ∀ {x y}, x ∈ S → y ∈ S → x+y ∈ S := fun {_ _} hx hy i => s.ds.add_le (hx i) (hy i)
  have hn : ∀ {x}, x ∈ S → -x ∈ S := by
    intro x hx i
    rw [Pi.neg_apply,norm_neg]
    exact hx i
  exact { carrier := S, zero_mem' := hz, add_mem' := ha, neg_mem' := hn }

theorem box_mono (s : Scale k q ord π) {r t : ι → ℕ} (h : r ≤ t) : box s r ≤ box s t := by
  intro x hx i
  exact (hx i).trans ((pow_le_pow_iff_right₀ s.ds.big).mpr (h i))

theorem box_count [Fintype ι] (s : Scale k q ord π) (hr : Reps k q) (r : ι → ℕ) :
    (box s 0).relIndex (box s r) = ∏ i, q^(r i) := by
  classical
  choose u hu hh using fun i => full_digits s hr (r i)
  let f : (∀ i, Fin (q^(r i))) → (ι → k) := fun t i => u i (t i)
  have hf (t) : f t ∈ box s r := fun i => hu i _
  have he (x) (hx : x ∈ box s r) : ∃! t, x-f t ∈ box s 0 := by
    choose t ht ht' using fun i => (show ∃ t, ‖x i-u i t‖ ≤ 1 ∧ ∀ t', ‖x i-u i t'‖ ≤ 1 → t'=t from hh i (x i) (hx i))
    refine ⟨t,fun i => ?_,fun t' he => ?_⟩
    · change ‖x i - u i (t i)‖ ≤ (q:ℝ)^0
      rw [pow_zero]
      exact ht i
    funext i
    apply ht' i
    have h := he i
    change ‖x i - u i (t' i)‖ ≤ (q:ℝ)^0 at h
    rwa [pow_zero] at h
  rw [count_reps _ _ f hf he,Fintype.card_pi]
  simp

end IFreq.Grid
end

noncomputable section
namespace IFreq.Grid
open Inert

variable {k ι : Type} [NontriviallyNormedField k] [Fintype ι] [DecidableEq ι]
    {q : ℕ} {ord : k → ℤ} {π : k}

theorem expand_vec (x : ι → k) : (∑ j, x j • (Pi.single j 1 : ι → k)) = x := by
  funext i
  simp [Finset.sum_apply,Pi.single_apply]

theorem expand (L : (ι → k) ≃ₗ[k] (ι → k)) (x : ι → k) (i : ι) :
    L x i = ∑ j, x j * L (Pi.single j 1) i := by
  conv_lhs => rw [← expand_vec x,map_sum,Finset.sum_apply]
  simp only [map_smul,Pi.smul_apply,smul_eq_mul]

def highPart (L : (ι → k) ≃ₗ[k] (ι → k)) (x : ι → k) (i : ι) :=
  ∑ j ∈ Finset.univ.erase i, x j * L (Pi.single j 1) i

theorem high_split (L : (ι → k) ≃ₗ[k] (ι → k)) (d : ι → k)
    (hd : ∀ i, L (Pi.single i 1) i = d i) (x : ι → k) (i : ι) :
    L x i = highPart L x i + x i * d i := by
  rw [expand,highPart,← Finset.sum_erase_add _ _ (Finset.mem_univ i),hd]

theorem high_bound (s : Scale k q ord π) (g : ι → ℕ) (L : (ι → k) ≃ₗ[k] (ι → k))
    (d : ι → k) (hL : ∀ i j, g j ≤ g i →
      L (Pi.single j 1) i = if i=j then d i else 0) (hd : ∀ j, d j ≠ 0)
    (r : ι → ℕ) (hr : ∀ i j, g i < g j →
      (q:ℝ)^(r j) * ‖L (Pi.single j 1) i / d j‖ ≤ (q:ℝ)^(r i)) (x : ι → k) (i : ι)
    (hx : ∀ j, g i < g j → ‖x j * d j‖ ≤ (q:ℝ)^(r j)) :
    ‖highPart L x i‖ ≤ (q:ℝ)^(r i) := by
  refine nsum s.ds.na _ _ (pow_nonneg s.ds.pos.le _) ?_
  intro j hj
  rcases le_or_gt (g j) (g i) with h|h
  · rw [hL _ _ h,ite_eq_right (Finset.mem_erase.mp hj).1.symm,mul_zero,norm_zero]
    exact pow_nonneg s.ds.pos.le _
  rw [show x j * L (Pi.single j 1) i = (x j * d j) * (L (Pi.single j 1) i / d j) by
    rw [mul_assoc,mul_div_cancel₀ _ (hd j)],norm_mul]
  exact (mul_le_mul_of_nonneg_right (hx _ h) (norm_nonneg _)).trans (hr _ _ h)

theorem compare (s : Scale k q ord π) (g : ι → ℕ) (L : (ι → k) ≃ₗ[k] (ι → k))
    (d : ι → k) (hL : ∀ i j, g j ≤ g i →
      L (Pi.single j 1) i = if i=j then d i else 0) (hd : ∀ j, d j ≠ 0)
    (r : ι → ℕ) (hr : ∀ i j, g i < g j →
      (q:ℝ)^(r j) * ‖L (Pi.single j 1) i / d j‖ ≤ (q:ℝ)^(r i)) (x : ι → k) :
    L x ∈ box s r ↔ ∀ i, ‖x i * d i‖ ≤ (q:ℝ)^(r i) := by
  have he := high_split L d (fun i => by rw [hL i i le_rfl,ite_eq_left rfl]) x
  constructor
  · intro hx
    classical
    let S := Finset.univ.filter fun j => ¬‖x j * d j‖ ≤ (q:ℝ)^(r j)
    intro j
    by_contra hj
    obtain ⟨i,hi,hm⟩ := Finset.exists_max_image S g
      ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
    have hb : ∀ l, g i < g l → ‖x l * d l‖ ≤ (q:ℝ)^(r l) := by
      intro l hl
      by_contra hh
      exact hl.not_ge (hm l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))
    have h := s.ds.sub_le (hx i) (high_bound s g L d hL hd r hr x i hb)
    rw [he,add_sub_cancel_left] at h
    exact (Finset.mem_filter.mp hi).2 h
  intro hx i
  rw [he]
  exact s.ds.add_le (high_bound s g L d hL hd r hr x i (fun j _ => hx j)) (hx i)

theorem tilt (s : Scale k q ord π) (g : ι → ℕ) (L : (ι → k) ≃ₗ[k] (ι → k))
    (d : ι → k) (hL : ∀ i j, g j ≤ g i →
      L (Pi.single j 1) i = if i=j then d i else 0) (hd : ∀ j, d j ≠ 0) :
    ∃ r t : ι → ℕ, (∀ i, (t i : ℤ) = (r i : ℤ) + ord (d i)) ∧
      (box s r).comap L.toLinearMap.toAddMonoidHom = box s t := by
  obtain ⟨m,hm⟩ := s.finite_bound (fun z : ι × ι => L (Pi.single z.2 1) z.1 / d z.2)
  let b := Finset.univ.sup (fun i => (ord (d i)).natAbs)
  let M := Finset.univ.sup g
  let r := fun i => b + (M-g i)*m
  let t := fun i => ((r i : ℤ)+ord (d i)).toNat
  have he (i : ι) : (t i : ℤ) = (r i : ℤ) + ord (d i) := by
    have hb : (ord (d i)).natAbs ≤ b := Finset.le_sup
      (f:=fun j => (ord (d j)).natAbs) (Finset.mem_univ _)
    apply Int.toNat_of_nonneg
    dsimp only [r]
    omega
  have hr (i j : ι) (h : g i < g j) :
      (q:ℝ)^(r j) * ‖L (Pi.single j 1) i / d j‖ ≤ (q:ℝ)^(r i) := by
    apply (mul_le_mul_of_nonneg_left (hm (i,j)) (pow_nonneg s.ds.pos.le _)).trans
    rw [← pow_add,pow_le_pow_iff_right₀ s.ds.big]
    have hj : g j ≤ M := Finset.le_sup (f:=g) (Finset.mem_univ _)
    have hs := Nat.mul_le_mul_right m (show M-g j+1 ≤ M-g i by omega)
    rw [Nat.add_mul,one_mul] at hs
    dsimp only [r]
    omega
  refine ⟨r,t,he,?_⟩
  ext x
  change L x ∈ box s r ↔ ∀ i, ‖x i‖ ≤ (q:ℝ)^(t i)
  rw [compare s g L d hL hd r hr]
  apply forall_congr'
  intro i
  rw [norm_mul,s.hn _ (hd i),← zpow_natCast,← zpow_natCast,he,zpow_add₀ s.ds.pos.ne',
    zpow_neg,← div_eq_mul_inv,div_le_iff₀ (zpow_pos s.ds.pos _)]

end IFreq.Grid
end

noncomputable section
namespace IFreq.Grid
open Inert

variable {k ι : Type} [NontriviallyNormedField k] {q : ℕ} {ord : k → ℤ} {π : k}

theorem compact_box [LocallyCompactSpace k] (s : Scale k q ord π) (r : ι → ℕ) :
    IsCompact (box s r : Set (ι → k)) := by
  let _ := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace k
  have he : (box s r : Set (ι → k)) =
      Set.univ.pi (fun i => Metric.closedBall (0:k) ((q:ℝ)^(r i))) := by
    ext x
    change (∀ i, ‖x i‖ ≤ (q:ℝ)^(r i)) ↔ _
    simp [Set.mem_pi,Metric.mem_closedBall]
  rw [he]
  exact isCompact_univ_pi fun i => isCompact_closedBall _ _

theorem directed_cover (C : ℕ → AddSubgroup (ι → k)) (hm : Monotone C)
    (ho : ∀ i, IsOpen (C i : Set (ι → k))) (hex : ∀ x, ∃ i, x ∈ C i)
    {K : Set (ι → k)} (hc : IsCompact K) : ∃ i, K ⊆ (C i : Set (ι → k)) := by
  apply hc.elim_directed_cover _ ho
  · exact fun x _ => Set.mem_iUnion.mpr (hex x)
  intro i j
  exact ⟨max i j,hm (le_max_left _ _),hm (le_max_right _ _)⟩

variable [Fintype ι]

theorem open_box (s : Scale k q ord π) (r : ι → ℕ) : IsOpen (box s r : Set (ι → k)) := by
  have he : (box s r : Set (ι → k)) = {x | ∀ i, ‖x i‖ < (q:ℝ)^(r i+1)} := by
    ext x
    exact forall_congr' fun i => digit_level s (r i) (x i)
  rw [he,Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_apply i).norm continuous_const

theorem finite_rel (s : Scale k q ord π) (hr : Reps k q) (D : AddSubgroup (ι → k))
    (hc : IsCompact (D : Set (ι → k))) : (box s 0).relIndex D ≠ 0 := by
  let C := fun m : ℕ => box s (fun _ : ι => m)
  have hm : Monotone C := fun _ _ h => box_mono s (fun _ => h)
  obtain ⟨m,hm'⟩ := directed_cover C hm (fun _ => open_box s _) s.finite_bound hc
  have h : D ≤ box s (fun _ => m) := hm'
  intro hz
  have e := AddSubgroup.relIndex_eq_zero_of_le_right h hz
  rw [box_count s hr] at e
  exact (Finset.prod_ne_zero_iff.mpr (fun _ _ => pow_ne_zero m
    (show q ≠ 0 by have := s.ds.large;omega))) e

theorem cont_equiv (L : (ι → k) ≃ₗ[k] (ι → k)) : Continuous L := by
  classical
  apply continuous_pi
  intro i
  conv => arg 1; ext x; rw [expand L]
  exact continuous_finsetSum _ (fun j _ => (continuous_apply j).mul continuous_const)

theorem compact_comap (L : (ι → k) ≃ₗ[k] (ι → k))
    (D : AddSubgroup (ι → k)) (hc : IsCompact (D : Set (ι → k))) :
    IsCompact (D.comap L.toLinearMap.toAddMonoidHom : Set (ι → k)) := by
  have he : (D.comap L.toLinearMap.toAddMonoidHom : Set (ι → k)) =
      L.symm '' (D : Set (ι → k)) := by
    ext x
    change L x ∈ D ↔ _
    constructor
    · exact fun h => ⟨L x,h,L.symm_apply_apply x⟩
    rintro ⟨y,hy,rfl⟩
    rwa [L.apply_symm_apply]
  rw [he]
  exact hc.image (cont_equiv _)

end IFreq.Grid
end

noncomputable section
namespace IFreq
open Inert

variable {k ι : Type} [NontriviallyNormedField k] [Fintype ι]
    {q : ℕ} {ord : k → ℤ} {π : k}

namespace Grid

theorem ratio_aux {A B C M N X μ : ℂ} (ha : X = A*C*M) (hb : X = B*C*N)
    (hμ : A = μ*B) (hx : X ≠ 0) : μ = N / M := by
  have hm : M ≠ 0 := fun e => hx (by rw [ha,e,mul_zero])
  have hbc : B*C ≠ 0 := fun e => hx (by rw [hb,e,zero_mul])
  apply (eq_div_iff hm).mpr
  apply mul_right_cancel₀ hbc
  calc
    _ = (μ*B)*C*M := by ring
    _ = N*(B*C) := by rw [← hμ,← ha,hb,mul_comm]

theorem tower {X : Type} [AddCommGroup X] {U R D J : AddSubgroup X}
    (hur : U ≤ R) (hrd : R ≤ D) (hdj : D ≤ J) :
    (U.relIndex J : ℂ) = (U.relIndex R : ℂ) * (R.relIndex D : ℂ) * (D.relIndex J : ℂ) := by
  rw [← Nat.cast_mul,AddSubgroup.relIndex_mul_relIndex _ _ _ hur hrd,← Nat.cast_mul,
    AddSubgroup.relIndex_mul_relIndex _ _ _ (hur.trans hrd) hdj]

theorem volume (s : Scale k q ord π) (hr : Reps k q) (d : ι → k) (r t : ι → ℕ)
    (he : ∀ i, (t i:ℤ) = (r i:ℤ) + ord (d i)) :
    ((box s 0).relIndex (box s r) : ℂ) =
      (∏ i, (q:ℂ)^(-ord (d i))) * ((box s 0).relIndex (box s t) : ℂ) := by
  rw [box_count s hr,box_count s hr,Nat.cast_prod,Nat.cast_prod,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Nat.cast_pow,Nat.cast_pow,← zpow_natCast,← zpow_natCast,← zpow_add₀ s.qnz,he]
  congr 1
  omega

theorem compare_index (s : Scale k q ord π) (hr : Reps k q)
    (L : (ι → k) ≃ₗ[k] (ι → k)) (d : ι → k) (r t : ι → ℕ)
    (he : ∀ i, (t i:ℤ) = (r i:ℤ) + ord (d i))
    (ht : (box s r).comap L.toLinearMap.toAddMonoidHom = box s t)
    {D J : AddSubgroup (ι → k)} (hc : IsCompact (J : Set (ι → k)))
    (hrd : box s r ≤ D) (hdj : D ≤ J) (hej : D.comap L.toLinearMap.toAddMonoidHom ≤ J) :
    (∏ i, (q:ℂ)^(-ord (d i))) =
      ((D.comap L.toLinearMap.toAddMonoidHom).relIndex J : ℂ) / (D.relIndex J : ℂ) := by
  let f := L.toLinearMap.toAddMonoidHom
  have hte : box s t ≤ D.comap f := ht ▸ AddSubgroup.comap_mono hrd
  have hrel : (box s t).relIndex (D.comap f) = (box s r).relIndex D := by
    rw [← ht,AddSubgroup.relIndex_comap,AddSubgroup.map_comap_eq_self_of_surjective]
    exact L.surjective
  have ha := tower (box_mono s (show (0 : ι → ℕ) ≤ r from fun _ => Nat.zero_le _)) hrd hdj
  have hb := tower (box_mono s (show (0 : ι → ℕ) ≤ t from fun _ => Nat.zero_le _)) hte hej
  rw [hrel] at hb
  exact ratio_aux ha hb (volume s hr d r t he) (Nat.cast_ne_zero.mpr (finite_rel s hr J hc))

end Grid
open Grid

theorem modulus [LocallyCompactSpace k] [DecidableEq ι] (s : Scale k q ord π) (hr : Reps k q)
    (grade : ι → ℕ) (C : ℕ → AddSubgroup (ι → k))
    (hm : Monotone C) (ho : ∀ i, IsOpen (C i : Set (ι → k)))
    (hc : ∀ i, IsCompact (C i : Set (ι → k))) (hex : ∀ x, ∃ i, x ∈ C i)
    (L : (ι → k) ≃ₗ[k] (ι → k)) (d : ι → k)
    (hL : ∀ i j, grade j ≤ grade i → L (Pi.single j 1) i = if i=j then d i else 0)
    (hd : ∀ i, d i ≠ 0) :
    ∃ i j, C i ≤ C j ∧ (C i).comap L.toLinearMap.toAddMonoidHom ≤ C j ∧
      (∏ l, (q:ℂ)^(-ord (d l))) = (((C i).comap L.toLinearMap.toAddMonoidHom).relIndex
        (C j) : ℂ) / ((C i).relIndex (C j) : ℂ) := by
  obtain ⟨r,t,he,ht⟩ := tilt s grade L d hL hd
  obtain ⟨i,hi⟩ := directed_cover C hm ho hex (compact_box s r)
  obtain ⟨j,hj⟩ := directed_cover C hm ho hex (compact_comap L _ (hc i))
  have ha := hm (show i ≤ max i j from le_max_left _ _)
  have hb : (C i).comap L.toLinearMap.toAddMonoidHom ≤ C (max i j) :=
    le_trans (show _ ≤ C j from hj) (hm (le_max_right _ _))
  exact ⟨i,max i j,ha,hb,compare_index s hr L d r t he ht (hc _) hi ha hb⟩

end IFreq
end

noncomputable section
namespace IFreq
open Inert

variable {k ι G : Type} [NontriviallyNormedField k] [Group G] {q : ℕ} {ord : k → ℤ} {π : k}

namespace Grid

variable {X : Type} [AddGroup X] {S : Subgroup G}

def coord (e : X ≃+ Additive S) (A : Subgroup G) : AddSubgroup X :=
  A.toAddSubgroup.comap (S.subtype.toAdditive.comp e.toAddMonoidHom)

def embed (e : X ≃+ Additive S) : Multiplicative X →* G :=
  S.subtype.comp (AddMonoidHom.toMultiplicativeLeft e.toAddMonoidHom)

theorem embed_inj (e : X ≃+ Additive S) : Function.Injective (embed e) := by
  intro x y h
  apply Multiplicative.toAdd.injective
  apply e.injective
  apply Additive.toMul.injective
  exact Subtype.ext h

def push (e : X ≃+ Additive S) (C : AddSubgroup X) := C.toSubgroup.map (embed e)

theorem push_mono (e : X ≃+ Additive S) : Monotone (push e) :=
  fun _ _ h => Subgroup.map_mono (show _ ≤ _ from fun _ hx => h hx)

theorem push_index (e : X ≃+ Additive S) (C D : AddSubgroup X) :
    (push e C).relIndex (push e D) = C.relIndex D := by
  rw [push,push,Subgroup.relIndex_map_map_of_injective _ _ (embed_inj e),
    AddSubgroup.relIndex_toSubgroup]

theorem push_coord (e : X ≃+ Additive S) (A : Subgroup G) :
    push e (coord e A) = A ⊓ S := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨hy,(e y.toAdd).toMul.property⟩
  rintro ⟨ha,hs⟩
  obtain ⟨v,hv⟩ := e.surjective (Additive.ofMul (⟨x,hs⟩ : S))
  refine ⟨Multiplicative.ofAdd v,?_,?_⟩
  · change ((e v).toMul : G) ∈ A
    rw [hv]
    exact ha
  change ((e v).toMul : G) = x
  rw [hv]
  rfl

theorem push_pull (e : X ≃+ Additive S) (b : G) (L : X →+ X) (hs : Function.Surjective L)
    (he : ∀ x, ((e (L x)).toMul : G) = b*((e x).toMul : G)*b⁻¹)
    (C : AddSubgroup X) :
    push e (C.comap L) = IT.pull b (push e C) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨Multiplicative.ofAdd (L y.toAdd),hy,he _⟩
  rintro ⟨z,hz,hz'⟩
  obtain ⟨y,hy⟩ := hs z.toAdd
  refine ⟨Multiplicative.ofAdd y,?_,?_⟩
  · change L y ∈ C
    rw [hy]
    exact hz
  apply (MulAut.conj b).injective
  change b*((e y).toMul : G)*b⁻¹ = _
  rw [← he,hy]
  exact hz'

end Grid
open Grid

theorem group_modulus [LocallyCompactSpace k] [Fintype ι] [DecidableEq ι]
    (s : Scale k q ord π) (hr : Reps k q) (grade : ι → ℕ)
    (A : ℕ → Subgroup G) (S : Subgroup G) (b : G) (e : (ι → k) ≃+ Additive S)
    (hm : Monotone A) (ho : ∀ i, IsOpen {x | ((e x).toMul : G) ∈ A i})
    (hc : ∀ i, IsCompact {x | ((e x).toMul : G) ∈ A i})
    (hex : ∀ x, ∃ i, ((e x).toMul : G) ∈ A i)
    (L : (ι → k) ≃ₗ[k] (ι → k)) (d : ι → k)
    (hL : ∀ i j, grade j ≤ grade i → L (Pi.single j 1) i = if i=j then d i else 0)
    (hd : ∀ i, d i ≠ 0)
    (he : ∀ x, ((e (L x)).toMul : G) = b*((e x).toMul : G)*b⁻¹) :
    IT.Modulus (fun m => A m ⊓ S) b (∏ l, (q:ℂ)^(-ord (d l))) := by
  let C := fun m => coord e (A m)
  have hm' : Monotone C := fun _ _ h _ hx => hm h hx
  obtain ⟨i,j,hi,hj,hq⟩ := modulus s hr grade C hm' ho hc hex L d hL hd
  have hp : ∀ m, push e (C m) = A m ⊓ S := fun _ => push_coord e _
  have hp' := push_pull e b L.toLinearMap.toAddMonoidHom L.surjective he (C i)
  refine ⟨i,j,?_,?_,?_⟩ <;> dsimp only
  · rw [← hp i,← hp j]
    exact push_mono e hi
  · rw [← hp i,← hp j,← hp']
    exact push_mono e hj
  rw [← hp i,← hp j,← hp',push_index,push_index]
  exact hq

end IFreq
end

noncomputable section
namespace IFreq
open Inert

variable {n : ℕ}

def Cells.fiber (j : Fin (n-1)) :
    {t : Cell n // t.val.2 = j} ≃ Fin (n-j.val) where
  toFun a := ⟨a.val.val.1.val-j.val,by
    have h : j.val ≤ a.val.val.1.val := (congrArg Fin.val a.property).ge.trans a.val.property
    omega⟩
  invFun u := ⟨⟨(⟨u.val+j.val,by omega⟩,j),by dsimp;omega⟩,rfl⟩
  left_inv a := by
    have h : j.val ≤ a.val.val.1.val := (congrArg Fin.val a.property).ge.trans a.val.property
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (Fin.ext (Nat.sub_add_cancel h)) a.property.symm
  right_inv u := Fin.ext (Nat.add_sub_cancel u.val j.val)

theorem cell_prod (q : ℕ) (a : Fin (n-1) → ℤ) :
    (∏ t : Cell n, (q:ℂ)^(-a t.val.2)) =
      ∏ j : Fin (n-1), (q:ℂ)^(-((n-j.val : ℕ):ℤ)*a j) := by
  rw [← Fintype.prod_fiberwise' (fun t : Cell n => t.val.2)
    (fun j => (q:ℂ)^(-a j))]
  apply Finset.prod_congr rfl
  intro j _
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_congr (Cells.fiber j),Fintype.card_fin,
    ← zpow_natCast,← zpow_mul]
  congr 1
  ring

end IFreq
end

noncomputable section
namespace IFreq
open Inert Cells

variable {k G : Type} [NontriviallyNormedField k] [LocallyCompactSpace k] [Group G] {n q : ℕ}
    {ord : k → ℤ} {π : k}

theorem standard_modulus (s : Scale k q ord π) (hr : Reps k q)
    (hn : 2 ≤ n) (g : G →* M k n) (gi : Function.Injective g) (hg : model g)
    (γ : G) (hsub : IT.pull γ (Szero hg) ≤ IT.unip g)
    (b : G) (hnorm : IT.pull (γ*b*γ⁻¹) (Szero hg) = Szero hg)
    (hpre : ∀ i : Fin n, (g (γ*b*γ⁻¹)).mulVec (std (e (pre i))) = std (e (pre i)))
    (htail : ∀ j : Fin (n-1), ∀ l : I n, (∀ t : Fin (n-1), t ≤ j → l ≠ e (tail t)) →
      g (γ*b*γ⁻¹) l (e (tail j))=0)
    (hd : ∀ j : Fin (n-1), g (γ*b*γ⁻¹) (e (tail j)) (e (tail j)) ≠ 0) :
    IT.Modulus (fun m => IT.stage g s m ⊓ IT.pull γ (Szero hg)) b
      (∏ t : Cell n, (q:ℂ)^(-ord (g (γ*b*γ⁻¹) (e (tail t.val.2)) (e (tail t.val.2))))) := by
  obtain ⟨E,hE⟩ := basis_equiv hn gi hg
  obtain ⟨L,hL,he⟩ := action_equiv hn gi hg hnorm E hE
  let d := fun t : Cell n => g (γ*b*γ⁻¹) (e (tail t.val.2)) (e (tail t.val.2))
  refine group_modulus s hr (fun t : Cell n => t.val.2.val) (IT.stage g s)
    (IT.pull γ (Szero hg)) b (lift γ E) (IT.stage_mono g s)
    (lift_open s γ E hE hsub) (lift_compact s hg γ E hE hsub) ?_
    L d ?_ (fun t => hd _) (lift_conj γ b E L he)
  · intro x
    exact (IT.stage_cover g s _).mp (hsub (lift γ E x).toMul.property)
  intro r t h
  rw [hL]
  exact unit_tri hg hpre htail r t h

end IFreq
end

end LiuInert
