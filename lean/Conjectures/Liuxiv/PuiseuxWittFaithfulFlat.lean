import Mathlib

open HahnSeries
open scoped Pointwise
noncomputable section
variable {A : Type} [Field A] {x y z : HahnSeries ℚ A}

def puLat (Γ : AddSubgroup ℚ) (n : ℕ) : AddSubgroup ℚ :=
  { add_mem' := by
      rintro a b ⟨ha,i,hi⟩ ⟨hb,j,hj⟩
      exact ⟨Γ.add_mem ha hb, i+j, by rw [add_mul,hi,hj,Int.cast_add]⟩
    carrier := {q | q ∈ Γ ∧ ∃ j : ℤ, q * n = j}
    zero_mem' := ⟨Γ.zero_mem, 0, by simp⟩
    neg_mem' := by
      rintro a ⟨ha,i,hi⟩
      exact ⟨Γ.neg_mem ha, -i, by rw [neg_mul,hi,Int.cast_neg]⟩ }

def puSupp (Γ : AddSubgroup ℚ) (x : HahnSeries ℚ A) :=
  ∃ n : ℕ, 0 < n ∧ x.support ⊆ puLat Γ n

theorem puBoth {Γ : AddSubgroup ℚ} (hx : puSupp Γ x) (hy : puSupp Γ y) :
    ∃ n : ℕ, 0 < n ∧ x.support ⊆ puLat Γ n ∧ y.support ⊆ puLat Γ n := by
  obtain ⟨n,hn,hx⟩ := hx
  obtain ⟨m,hm,hy⟩ := hy
  refine ⟨n*m,Nat.mul_pos hn hm,?_,?_⟩
  · intro q hq
    obtain ⟨h,j,hj⟩ := hx hq
    exact ⟨h,j*m,by push_cast; rw [← mul_assoc,hj]⟩
  · intro q hq
    obtain ⟨h,j,hj⟩ := hy hq
    exact ⟨h,j*n,by rw [mul_comm n m]; push_cast; rw [← mul_assoc,hj]⟩

theorem puQuot (L : AddSubgroup ℚ) (hx : x.support ⊆ L) (hy : y.support ⊆ L)
    (hne : x ≠ 0) (hm : x*z = y) : z.support ⊆ L := by
  classical
  have ho : x.coeff x.order ≠ 0 := mt coeff_order_eq_zero.mp hne
  have hL : x.order ∈ L := hx ho
  by_contra h
  have hs : (z.support \ (L : Set ℚ)).Nonempty := Set.not_subset.mp h
  have hw : (z.support \ (L : Set ℚ)).IsWF :=  z.isWF_support.subset (Set.sdiff_subset (t := (L : Set ℚ)))
  let q := Set.IsWF.min hw hs
  have hq : z.coeff q ≠ 0 ∧ q ∉ L := Set.IsWF.min_mem hw hs
  have hn : (x*z).coeff (x.order + q) ≠ 0 := by
    rw [coeff_mul, Finset.sum_eq_single_of_mem (x.order,q)]
    · exact mul_ne_zero ho hq.1
    · exact Finset.mem_antidiagonal.mpr ⟨ho,hq.1,rfl⟩
    · rintro ⟨a,b⟩ hab hne'
      obtain ⟨ha,hb,he⟩ := Finset.mem_antidiagonal.mp hab
      change a + b = x.order + q at he
      have hg : x.order ≤ a := order_le_of_coeff_ne_zero ha
      have hbL : b ∉ L := by
        intro ht
        apply hq.2
        have hv := L.sub_mem (L.add_mem (hx ha) ht) hL
        rwa [he,add_sub_cancel_left] at hv
      have hqb : q ≤ b := Set.IsWF.min_le hw hs ⟨hb,hbL⟩
      exact (hne' (Prod.ext (by dsimp; linarith) (by dsimp; linarith))).elim
  rw [hm] at hn
  apply hq.2
  simpa using L.sub_mem (hy hn) hL

def puPos (x : HahnSeries ℚ A) := ∀ q ∈ x.support, 0 ≤ q

lemma puConst (hx : puPos x) (hy : puPos y) : (x*y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (0,0)]
  · rintro ⟨a,b⟩ hab hne
    obtain ⟨ha,hb,he⟩ := Finset.mem_antidiagonal.mp hab
    change a + b = 0 at he
    have hp := hx a ha
    have hq := hy b hb
    exact (hne (Prod.ext (by dsimp; linarith) (by dsimp; linarith))).elim
  · intro h
    by_contra hn
    exact h (Finset.mem_antidiagonal.mpr ⟨left_ne_zero_of_mul hn,right_ne_zero_of_mul hn,zero_add _⟩)

def puRing (O : ValuationSubring A) (Γ : AddSubgroup ℚ) : Subring (HahnSeries ℚ A) :=
  { add_mem' := by
      rintro x y ⟨hx,hp,h⟩ ⟨hy,hq,h'⟩
      obtain ⟨n,hn,hs,ht⟩ := puBoth h h'
      refine ⟨by rw [coeff_add]; exact add_mem hx hy,?_,n,hn,?_⟩
      · intro q hq'
        exact (support_add_subset x y hq').elim (hp q) (hq q)
      · exact (support_add_subset x y).trans (Set.union_subset hs ht)
    carrier := {x | x.coeff 0 ∈ O ∧ puPos x ∧ puSupp Γ x}
    zero_mem' := by
      refine ⟨by simp,?_,1,by decide,?_⟩
      · simp [puPos]
      · simp
    one_mem' := by
      refine ⟨by simp [coeff_one],?_,1,by decide,?_⟩
      · intro q hq
        by_contra! h
        exact (mem_support _ _ |>.mp hq) (by simp [coeff_one,h.ne])
      · intro q hq
        by_cases h : q = 0
        · subst q; exact (puLat Γ 1).zero_mem
        · exact ((mem_support _ _ |>.mp hq) (by simp [coeff_one,h])).elim
    neg_mem' := by
      rintro x ⟨hx,hp,n,hn,hs⟩
      exact ⟨by rw [coeff_neg]; exact neg_mem hx,
        fun q h => hp q (support_neg_subset x h),n,hn,(support_neg_subset x).trans hs⟩
    mul_mem' := by
      rintro x y ⟨hx,hp,h⟩ ⟨hy,hq,h'⟩
      obtain ⟨n,hn,hs,ht⟩ := puBoth h h'
      refine ⟨by rw [puConst hp hq]; exact mul_mem hx hy,?_,n,hn,?_⟩
      · intro q hq'
        obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp (support_mul_subset hq')
        exact add_nonneg (hp a ha) (hq b hb)
      · intro q hq'
        obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp (support_mul_subset hq')
        exact (puLat Γ n).add_mem (hs ha) (ht hb) }

theorem puDir {O : ValuationSubring A} {Γ : AddSubgroup ℚ}
    (hx : x ∈ puRing O Γ) (hy : y ∈ puRing O Γ)
    (h0 : x ≠ 0) (h1 : y ≠ 0) (hle : x.order ≤ y.order)
    (hee : x.order = y.order → y.leadingCoeff / x.leadingCoeff ∈ O) :
    y / x ∈ puRing O Γ := by
  let z := y / x
  have hmul : x * z = y := mul_div_cancel₀ _ h0
  have ho : y.order = x.order + z.order := by
    rw [← order_mul h0 (show z ≠ 0 from div_ne_zero h1 h0), hmul]
  have hp : puPos z := by
    intro q hq
    have := order_le_of_coeff_ne_zero (show z.coeff q ≠ 0 from hq)
    linarith
  obtain ⟨n,hn,hxs,hys⟩ := puBoth (Γ := Γ) (x := x) (y := y) hx.2.2 hy.2.2
  refine ⟨?_,hp,n,hn,puQuot _ hxs hys h0 hmul⟩
  change z.coeff 0 ∈ O
  by_cases he : z.order = 0
  · have heq : x.order = y.order := by linarith
    have hl : z.leadingCoeff = y.leadingCoeff / x.leadingCoeff := by
      apply (eq_div_iff (show x.leadingCoeff ≠ 0 by simpa [leadingCoeff_eq] using h0)).mpr
      rw [mul_comm,← leadingCoeff_mul,hmul]
    rw [← he, ← leadingCoeff_eq,hl]
    exact hee heq
  · rw [coeff_eq_zero_of_lt_order (by exact lt_of_le_of_ne (by linarith) (Ne.symm he) : 0 < z.order)]
    exact O.zero_mem

theorem puVal (O : ValuationSubring A) (Γ : AddSubgroup ℚ) :
    ValuationRing (puRing O Γ) := by
  refine { cond' := ?_ }
  rintro ⟨x,hx⟩ ⟨y,hy⟩
  by_cases h0 : x = 0
  · subst x
    exact ⟨0,Or.inr (Subtype.ext (mul_zero y))⟩
  by_cases h1 : y = 0
  · subst y
    exact ⟨0,Or.inl (Subtype.ext (mul_zero x))⟩
  have hor : (x.order ≤ y.order ∧
      (x.order = y.order → y.leadingCoeff / x.leadingCoeff ∈ O)) ∨
      (y.order ≤ x.order ∧
      (y.order = x.order → x.leadingCoeff / y.leadingCoeff ∈ O)) := by
    rcases lt_trichotomy x.order y.order with h|h|h
    · exact Or.inl ⟨h.le,fun e => (h.ne e).elim⟩
    · rcases O.mem_or_inv_mem (y.leadingCoeff / x.leadingCoeff) with hm|hm
      · exact Or.inl ⟨h.le,fun _ => hm⟩
      · rw [inv_div] at hm
        exact Or.inr ⟨h.ge,fun _ => hm⟩
    · exact Or.inr ⟨h.le,fun e => (h.ne e).elim⟩
  rcases hor with ⟨h,h'⟩|⟨h,h'⟩
  · exact ⟨⟨_,puDir hx hy h0 h1 h h'⟩,Or.inl (Subtype.ext (mul_div_cancel₀ y h0))⟩
  · exact ⟨⟨_,puDir hy hx h1 h0 h h'⟩,Or.inr (Subtype.ext (mul_div_cancel₀ x h1))⟩
end


theorem puFlat (R : Type) [CommRing R] [IsDomain R] [ValuationRing R]
    (S : Type) [CommRing S] [IsDomain S] [ValuationRing S] (f : R →+* S) :
    f.FaithfullyFlat ↔ Function.Injective f ∧ IsLocalHom f := by
  letI : Algebra R S := f.toAlgebra
  change Module.FaithfullyFlat R S ↔
    Function.Injective (algebraMap R S) ∧ IsLocalHom (algebraMap R S)
  constructor
  · intro h
    exact ⟨FaithfulSMul.algebraMap_injective R S, inferInstance⟩
  · rintro ⟨hi,hl⟩
    haveI : Module.Flat R S := by
      rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,
        ← Submodule.isTorsionFree_iff_torsion_eq_bot,Module.isTorsionFree_iff_algebraMap_injective]
      exact hi
    exact Module.FaithfullyFlat.of_flat_of_isLocalHom




theorem Conjectures.Liuxiv.PuiseuxWittFaithfulFlat : (∀ (A : Type) [Field A] (O : ValuationSubring A) (Γ : AddSubgroup ℚ),
  ∃ R : Subring (HahnSeries ℚ A),
    (∀ x : HahnSeries ℚ A, x ∈ R ↔ x.coeff 0 ∈ O ∧
      ∃ n : ℕ, 0 < n ∧ ∀ q : ℚ, x.coeff q ≠ 0 →
        q ∈ Γ ∧ ∃ j : ℕ, q * n = j) ∧
    ValuationRing R ∧
    ∀ (S : Type) [CommRing S] [IsDomain S] [ValuationRing S] (f : R →+* S),
      f.FaithfullyFlat ↔ Function.Injective f ∧ IsLocalHom f) := by
  intro A _ O Γ
  haveI hv : ValuationRing (puRing O Γ) := puVal O Γ
  refine ⟨puRing O Γ,?_,hv,puFlat (puRing O Γ)⟩
  intro x
  constructor
  · rintro ⟨hc,hp,n,hn,hs⟩
    refine ⟨hc,n,hn,?_⟩
    intro q hq
    obtain ⟨hg,j,hj⟩ := hs hq
    have hj0 : (0:ℚ) ≤ (j:ℚ) := hj ▸ mul_nonneg (hp q hq) (Nat.cast_nonneg n)
    have hj' : 0 ≤ j := by exact_mod_cast hj0
    exact ⟨hg,j.toNat,by rw [hj,← Int.cast_natCast,Int.toNat_of_nonneg hj']⟩
  · rintro ⟨hc,n,hn,hs⟩
    refine ⟨hc,?_,n,hn,?_⟩
    · intro q hq
      obtain ⟨_,j,hj⟩ := hs q hq
      exact nonneg_of_mul_nonneg_left (hj.symm ▸ Nat.cast_nonneg j) (by exact_mod_cast hn : (0:ℚ) < n)
    · intro q hq
      obtain ⟨hg,j,hj⟩ := hs q hq
      exact ⟨hg,(j:ℤ),by simpa using hj⟩

