import Mathlib

namespace Rep109

theorem total_bound (r : ℤ) (t b : ℤ →₀ ℕ)
    (h : ∀ i : ℤ, (∑ l ∈ Finset.Icc 1 r, t (i + 20 - 2*(l : ℤ))) ≤ b i) :
    r.toNat * (t.sum fun _ v => v) ≤ b.sum fun _ v => v := by
  have one (l : ℤ) (hl : l ∈ Finset.Icc 1 r) :
      (t.sum fun _ v => v) ≤ ∑ i ∈ b.support, t (i + 20 - 2*(l : ℤ)) := by
    let shift (j : ℤ) := j - 20 + 2*(l : ℤ)
    have back (j : ℤ) : shift j + 20 - 2*(l : ℤ) = j := by unfold shift; omega
    have sub : t.support.image shift ⊆ b.support := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      have hb := (Finset.single_le_sum (f := fun k : ℤ => t (shift j + 20 - 2*(k : ℤ)))
        (fun _ _ => Nat.zero_le _) hl).trans (h (shift j))
      rw [back] at hb
      exact Finsupp.mem_support_iff.mpr (ne_of_gt ((Nat.pos_of_ne_zero
        (Finsupp.mem_support_iff.mp hj)).trans_le hb))
    have hinj : Function.Injective shift := fun i j hij => by unfold shift at hij; omega
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
    rw [Finset.sum_image hinj.injOn]
    simp only [back, Finsupp.sum, le_refl]
  calc
    _ = ∑ _ ∈ Finset.Icc 1 r, (t.sum fun _ v => v) := by simp [Int.card_Icc]
    _ ≤ ∑ l ∈ Finset.Icc 1 r, ∑ i ∈ b.support, t (i + 20 - 2*(l : ℤ)) :=
      Finset.sum_le_sum one
    _ ≤ b.sum fun _ v => v := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun i _ => h i

end Rep109


namespace Rep109

theorem exact_pair (E : Type) [Field E] (s w j u l b t : ℕ) :
    let V := fun n : ℕ => Fin n → E
    ∀ (f : V s × V w →ₗ[E] (V s × V j) × (V u × V l))
      (g : (V s × V j) × (V u × V l) →ₗ[E] V b)
      (p : V s →ₗ[E] V u) (inc : V u →ₗ[E] V b)
      (a : V w × V t →ₗ[E] V j) (e : V j →ₗ[E] (V b ⧸ inc.range)),
      (∀ x, (f x).1.1 = x.1 ∧ (f x).2 = (p x.1,0)) →
      f.range = g.ker → (∀ x, inc x = g ((0,0),(x,0))) →
      (∀ x, a x = (f (0,x.1)).1.2) →
      (∀ x, e x = inc.range.mkQ (g ((0,x),(0,0)))) →
      Function.Injective inc ∧ a.range = e.ker := by
  intro V f g p inc a e hf hfg hi ha he
  have lift0 (x : V j) (y : V u) (h : g ((0,x),(y,0)) = 0) :
      y = 0 ∧ x ∈ a.range := by
    have hm : ((0,x),(y,0)) ∈ f.range := by rw [hfg, LinearMap.mem_ker]; exact h
    obtain ⟨⟨v,z⟩,hz⟩ := hm
    obtain ⟨h₁,h₂⟩ := hf (v,z)
    rw [hz] at h₁ h₂
    change 0 = v at h₁
    subst v
    change (y,(0 : V l)) = (p 0,0) at h₂
    rw [map_zero] at h₂
    refine ⟨congrArg Prod.fst h₂, (z,0), ?_⟩
    rw [ha, hz]
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro y hy
    rw [LinearMap.mem_ker, hi] at hy
    exact (lift0 0 y hy).1
  · apply le_antisymm
    · rintro _ ⟨w,rfl⟩
      have hform : f (0,w.1) = ((0,a w),(0,0)) := by
        obtain ⟨h₁,h₂⟩ := hf (0,w.1)
        refine Prod.ext (Prod.ext h₁ (ha w).symm) ?_
        simpa using h₂
      have hm : ((0,a w),(0,0)) ∈ g.ker := by
        rw [← hfg]
        exact ⟨_, hform⟩
      rw [LinearMap.mem_ker, he, LinearMap.mem_ker.mp hm, map_zero]
    · intro x hx
      rw [LinearMap.mem_ker, he, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
      obtain ⟨y,hy⟩ := hx
      rw [hi] at hy
      apply (lift0 x (-y) ?_).2
      have heq : ((0,x),(-y,(0 : V l))) =
          (((0,x),(0,0)) : (V s × V j) × (V u × V l)) - ((0,0),(y,0)) := by
        simp [Prod.mk_sub_mk]
      rw [heq, map_sub, hy, sub_self]

end Rep109


namespace Rep109

theorem rank_add (E : Type) [Field E] (s w j u l t : ℕ) :
    let V := fun n : ℕ => Fin n → E
    ∀ (f : V s × V w →ₗ[E] (V s × V j) × (V u × V l)) (p : V s →ₗ[E] V u)
      (a : V w × V t →ₗ[E] V j),
      (∀ x, (f x).1.1 = x.1 ∧ (f x).2 = (p x.1,0)) →
      (∀ x, a x = (f (0,x.1)).1.2) →
      Module.finrank E ↥f.range = s + Module.finrank E ↥a.range := by
  intro V f p a hf ha
  have zero (x : ↥f.ker) : x.val.1 = 0 := by
    rw [← (hf x.val).1, LinearMap.mem_ker.mp x.property]
    rfl
  have toKer (x : ↥a.ker) : ((0 : V s),x.val.1) ∈ f.ker := by
    rw [LinearMap.mem_ker]
    apply Prod.ext
    · exact Prod.ext (hf _).1 ((ha x.val).symm.trans (LinearMap.mem_ker.mp x.property))
    · rw [(hf _).2, map_zero]
      rfl
  have fromKer (x : ↥f.ker) (y : V t) : (x.val.2,y) ∈ a.ker := by
    rw [LinearMap.mem_ker, ha]
    change (f (0,x.val.2)).1.2 = 0
    rw [← zero x, Prod.mk.eta, LinearMap.mem_ker.mp x.property]
    rfl
  let e : ↥a.ker ≃ₗ[E] (↥f.ker × V t) :=
    { toFun := fun x => (⟨(0,x.val.1), toKer x⟩,x.val.2)
      invFun := fun x => ⟨(x.1.val.2,x.2), fromKer x.1 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun x => Prod.ext (Subtype.ext (Prod.ext (zero x.1).symm rfl)) rfl
      map_add' := fun _ _ => Prod.ext (Subtype.ext (Prod.ext (zero_add _).symm rfl)) rfl
      map_smul' := fun r _ => Prod.ext (Subtype.ext (Prod.ext (smul_zero r).symm rfl)) rfl }
  have he := e.finrank_eq
  have h₁ := f.finrank_range_add_finrank_ker
  have h₂ := a.finrank_range_add_finrank_ker
  simp only [Module.finrank_prod, V, Module.finrank_pi, Fintype.card_fin] at he h₁ h₂ ⊢
  omega

end Rep109

namespace Rep109

theorem connect {E W T U Z : Type} [Field E]
    [AddCommGroup W] [Module E W] [AddCommGroup T] [Module E T] [FiniteDimensional E T]
    [AddCommGroup U] [Module E U] [FiniteDimensional E U] [AddCommGroup Z] [Module E Z]
    (e : W →ₗ[E] T) (a : U →ₗ[E] Z)
    (hd : Module.finrank E ↥e.range + Module.finrank E ↥a.ker = Module.finrank E T) :
    ∃ d : T →ₗ[E] U, e.range = d.ker ∧ d.range = a.ker := by
  have he : Module.finrank E (T ⧸ e.range) = Module.finrank E ↥a.ker := by
    have hh := e.range.finrank_quotient_add_finrank
    omega
  let l : (T ⧸ e.range) ≃ₗ[E] ↥a.ker := LinearEquiv.ofFinrankEq _ _ he
  let d := a.ker.subtype.comp (l.toLinearMap.comp e.range.mkQ)
  refine ⟨d,?_,?_⟩
  · ext x
    rw [LinearMap.mem_ker]
    change _ ↔ (l (e.range.mkQ x) : U) = 0
    rw [← Submodule.Quotient.mk_eq_zero]
    constructor
    · intro h
      change e.range.mkQ x = 0 at h
      rw [h,map_zero]
      rfl
    · intro h
      exact l.injective ((show l (e.range.mkQ x) = 0 from Subtype.ext h).trans (map_zero l).symm)
  · apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact (l (e.range.mkQ x)).property
    · intro y hy
      obtain ⟨u,hu⟩ := l.surjective ⟨y,hy⟩
      obtain ⟨v,hv⟩ := e.range.mkQ_surjective u
      exact ⟨v,congrArg Subtype.val ((congrArg l hv).trans hu)⟩

end Rep109

open Rep109
set_option maxHeartbeats 1500000 in
theorem Conjectures.LanglandsBridges.RepeatedPureOtherLinesExactSequence : (by
  classical
  exact
    ∀ (E : Type) [Field E] [CharZero E] (m : ℕ), 1 ≤ m →
      let r := if m = 1 then 2 else 3
      let V := fun n : ℕ => Fin n → E
      ∀ (t b : ℤ →₀ ℕ) (s j : ℤ → ℕ),
        let U := fun i : ℤ => ∑ l ∈ Finset.Icc 1 r, t (i + 20 - 2*(l : ℤ))
        let L := fun i : ℤ => ∑ l ∈ Finset.Icc 1 (r-1), t (i + 20 - 2*(l : ℤ))
        let W := fun i : ℤ => t (i-2) + t (i-4)
        let D := fun i : ℤ => V (W i) × V (L (i-1))
        let P := fun i : ℤ => V (s i) × V (W i)
        let C := fun i : ℤ => (V (s i) × V (j (i-1))) × (V (U i) × V (L i))
        let total := fun z : ℤ →₀ ℕ => z.sum fun _ v => v
        ∀ (f : ∀ i, P i →ₗ[E] C i)
          (g : ∀ i, C i →ₗ[E] V (b i))
          (h : ∀ i, V (b i) →ₗ[E] P (i+1))
          (p : ∀ i, V (s i) →ₗ[E] V (U i)),
          (∀ i x, (f i x).1.1 = x.1 ∧ (f i x).2 = (p i x.1,0)) →
          (∀ i, LinearMap.range (f i) = LinearMap.ker (g i)) →
          (∀ i, LinearMap.range (g i) = LinearMap.ker (h i)) →
          (∀ i, LinearMap.range (h i) = LinearMap.ker (f (i+1))) →
          let inc := fun i => (g i).comp
            ((LinearMap.inr E (V (s i) × V (j (i-1))) (V (U i) × V (L i))).comp
              (LinearMap.inl E (V (U i)) (V (L i))))
          let Q := fun i => V (b i) ⧸ LinearMap.range (inc i)
          (∀ i, Function.Injective (inc i)) ∧
          (∃ (a : ∀ i, D i →ₗ[E] V (j (i-1)))
            (e : ∀ i, V (j (i-1)) →ₗ[E] Q i)
            (d : ∀ i, Q i →ₗ[E] D (i+1)),
            (∀ i x, a i x = (f i (0,x.1)).1.2) ∧
            (∀ i x, e i x = (Submodule.mkQ (LinearMap.range (inc i)))
              (g i ((0,x),(0,0)))) ∧
            (∀ i, LinearMap.range (a i) = LinearMap.ker (e i)) ∧
            (∀ i, LinearMap.range (e i) = LinearMap.ker (d i)) ∧
            (∀ i, LinearMap.range (d i) = LinearMap.ker (a (i+1)))) ∧
          r * total t ≤ total b ∧
          (total t ≠ 0 → 0 < total b)) := by
  classical
  intro E _ _ m _hm r V t b s j U L W D P C total f g h p hf hfg hgh hhf inc Q
  let a (i : ℤ) : D i →ₗ[E] V (j (i-1)) :=
    { toFun := fun x => (f i (0,x.1)).1.2
      map_add' := by
        intro x y
        rw [Prod.fst_add,show ((0 : V (s i)),x.1 + y.1) = (0,x.1) + (0,y.1) by simp,map_add]
        rfl
      map_smul' := by
        intro c x
        change (f i (0,c • x.1)).1.2 = c • _
        rw [show ((0 : V (s i)),c • x.1) = c • ((0 : V (s i)),x.1) by simp,map_smul]
        rfl }
  let e (i : ℤ) : V (j (i-1)) →ₗ[E] Q i :=
    (inc i).range.mkQ.comp ((g i).comp
      ((LinearMap.inl E (V (s i) × V (j (i-1))) (V (U i) × V (L i))).comp
        (LinearMap.inr E (V (s i)) (V (j (i-1))))))
  have pair (i : ℤ) : Function.Injective (inc i) ∧ (a i).range = (e i).ker :=
    exact_pair E (s i) (W i) (j (i-1)) (U i) (L i) (b i) (L (i-1))
      (f i) (g i) (p i) (inc i) (a i) (e i) (hf i) (hfg i)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have rk (i : ℤ) :
      Module.finrank E ↥(f i).range = s i + Module.finrank E ↥(a i).range :=
    rank_add E (s i) (W i) (j (i-1)) (U i) (L i) (L (i-1))
      (f i) (p i) (a i) (hf i) (fun _ => rfl)
  have hdim (i : ℤ) :
      Module.finrank E ↥(e i).range + Module.finrank E ↥(a (i+1)).ker =
        Module.finrank E (Q i) := by
    have h₁ := (g i).finrank_range_add_finrank_ker
    have h₂ := (h i).finrank_range_add_finrank_ker
    have h₃ := (f (i+1)).finrank_range_add_finrank_ker
    have h₄ := (e i).finrank_range_add_finrank_ker
    have h₅ := (a (i+1)).finrank_range_add_finrank_ker
    have h₆ := (inc i).range.finrank_quotient_add_finrank
    rw [← hfg i, rk i] at h₁
    rw [← hgh i,hhf i] at h₂
    rw [rk] at h₃
    rw [← (pair i).2] at h₄
    rw [LinearMap.finrank_range_of_inj (pair i).1] at h₆
    simp only [Q,D,P,C,V,Module.finrank_prod,Module.finrank_pi,Fintype.card_fin,
      show i+1-1 = i by omega] at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
    omega
  choose d hd hd' using fun i => connect (e i) (a (i+1)) (hdim i)
  have hr : 0 < r := by unfold r; split <;> omega
  have hsum : r.toNat * total t ≤ total b := by
    apply total_bound r t b
    intro i
    have hle := LinearMap.finrank_le_finrank_of_injective (pair i).1
    simpa [V] using hle
  have hz : r * (total t : ℤ) ≤ (total b : ℤ) := by
    have hh : (r.toNat : ℤ) * total t ≤ (total b : ℤ) := by exact_mod_cast hsum
    rwa [Int.toNat_of_nonneg hr.le] at hh
  refine ⟨fun i => (pair i).1,
    ⟨a,e,d,fun _ _ => rfl,fun _ _ => rfl,fun i => (pair i).2,hd,hd'⟩,hz,?_⟩
  intro ht
  exact lt_of_lt_of_le (Nat.mul_pos (by omega) (Nat.pos_of_ne_zero ht)) hsum
