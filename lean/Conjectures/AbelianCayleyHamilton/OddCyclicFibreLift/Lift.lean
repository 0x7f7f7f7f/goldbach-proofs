import Conjectures.AbelianCayleyHamilton.OddCyclicFibreLift.Paint

-- Uses the HamDecomp lift and edge coverage argument from ProductAndQuotientEngine.Foundation.
open HamDecomp SimpleGraph

open Equiv
namespace Fibre
theorem lift {A Q : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    [AddCommGroup Q] [Fintype Q] [DecidableEq Q] {t : ℕ} (a : A)
    (S T : Finset A) (π : A →+ Q) (hπ : π a = 0) (hord : 3 ≤ addOrderOf a)
    (hn : 3 ≤ Fintype.card Q)
    (hnz : 0 ∉ S) (ha : a ∈ S) (hnS : ∀ s ∈ S, -s ∈ S)
    (ht : T = S \ {a,-a}) (hno : ∀ x ∈ T, π x ≠ 0) (hin : Set.InjOn π (T : Set A))
    (h : HamDecomp.PermDecomp (SimpleGraph.addCayley (π '' (T : Set A))) t) :
    ∃ (b : Fin t → Perm Q) (p : Fin t → Perm A),
      (∀ i, (b i).IsCycleOn Set.univ) ∧ (∀ i x, b i x ≠ x) ∧
      (∀ i j, i ≠ j → ∀ x, b i x ≠ b j x ∧ b j (b i x) ≠ x) ∧
      (∀ i x, π (p i x) = b i (π x)) ∧
      (∀ i x, p i x + a = p i (x+a)) ∧
      (∀ x c d, arc a p c x = arc a p d x → c = d) ∧
      (∀ x c d, arc a p c (arc a p d x) ≠ x) ∧
      (∀ x y, (SimpleGraph.addCayley (S : Set A)).Adj x y ↔
        ∃ c, arc a p c x = y ∨ arc a p c y = x) := by
  obtain ⟨b,cyc,adj,dis,cover⟩ := h
  have negT (s) (hs : s ∈ T) : -s ∈ T := by
    rw [ht,Finset.mem_sdiff] at hs ⊢
    refine ⟨hnS _ hs.1,?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs ⊢
    rintro (e|e)
    · exact hs.2 (Or.inr (neg_eq_iff_eq_neg.mp e))
    · exact hs.2 (Or.inl (neg_injective e))
  have steps (i : Fin t) (x : Q) : ∃ s ∈ T, π s = b i x - x := by
    rcases ((addCayley_adj _ _ _).mp (adj i x)).2 with ⟨s,hs,e⟩|⟨s,hs,e⟩
    · exact ⟨s,hs,by rw [e,sub_eq_neg_add]⟩
    · exact ⟨-s,negT _ hs,by rw [map_neg,e]; abel⟩
  choose step hs hp using steps
  let p (i : Fin t) := lifted π (b i) (step i) (hp i)
  have proj (i) (x : A) : π (p i x) = b i (π x) := lift_proj π _ _ (hp i) x
  have nf (i) (x) : b i x ≠ x := (adj i x).ne.symm
  have diff (i j) (ne : i ≠ j) (x) : b i x ≠ b j x ∧ b j (b i x) ≠ x := by
    obtain ⟨d,r⟩ := dis j i ne.symm x
    exact ⟨d,fun e => r ((b j).eq_symm_apply.mpr e)⟩
  have noback (i j) (x) : b j (b i x) ≠ x := by
    by_cases e : i = j
    · subst j
      have hc : (b i).IsCycleOn ((Finset.univ : Finset Q) : Set Q) := by
        simpa using cyc i
      intro he
      have eq : (b i ^ 2) x = (b i ^ 0) x := by simpa [pow_two] using he
      have bad : (2 : ℕ) = 0 := hc.injOn_pow_apply (Finset.mem_univ x)
        (by rw [Set.mem_Iio,Finset.card_univ]; omega)
        (by rw [Set.mem_Iio,Finset.card_univ]; omega) eq
      omega
    exact (diff i j e x).2
  have up (x : A) : π (x+a) = π x := by rw [map_add,hπ,add_zero]
  refine ⟨b,p,cyc,nf,diff,proj,?_,?_,?_,?_⟩
  · intro i x
    change x + step i (π x) + a = x + a + step i (π (x+a))
    rw [up,add_right_comm]
  · intro x c d e
    have eq := congrArg π e
    cases c <;> cases d <;> simp only [arc,up,proj] at eq
    · rfl
    · exact (nf _ _ eq.symm).elim
    · exact (nf _ _ eq).elim
    · apply congrArg some
      exact of_not_not fun ne => (diff _ _ ne _).1 eq
  · intro x c d e
    have eq := congrArg π e
    cases c <;> cases d <;> simp only [arc,up,proj] at eq
    · change x+a+a = x at e
      have hz : (2 : ℕ) • a = 0 := by
        rw [two_nsmul]
        exact add_left_cancel (show x+(a+a) = x+0 by rw [← add_assoc,e,add_zero])
      have := Nat.le_of_dvd (by decide : 0 < 2) (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz)
      omega
    · exact nf _ _ eq
    · exact nf _ _ eq
    · exact noback _ _ _ eq
  · have edge (c : Option (Fin t)) (x : A) :
        (addCayley (S : Set A)).Adj x (arc a p c x) := by
      have valid (s : A) (mem : s ∈ S) : (addCayley (S : Set A)).Adj x (x+s) := by
        apply (addCayley_adj' _ _ _).mpr
        refine ⟨?_,s,mem,Or.inl rfl⟩
        intro e
        have hz := add_left_cancel (e.symm.trans (add_zero x).symm)
        exact hnz (hz ▸ mem)
      cases c with
      | none => exact valid a ha
      | some i =>
        apply valid (step i (π x))
        have mem := hs i (π x)
        rw [ht] at mem
        exact (Finset.mem_sdiff.mp mem).1
    intro x y
    constructor
    · intro hxy
      have hy : y-x ∈ S := by
        rcases ((addCayley_adj _ _ _).mp hxy).2 with m|m
        · rwa [sub_eq_neg_add]
        · rw [show y-x = -(-y+x) by abel]
          exact hnS _ m
      by_cases exc : y-x ∈ ({a,-a} : Finset A)
      · simp only [Finset.mem_insert,Finset.mem_singleton] at exc
        refine ⟨none,?_⟩
        simp only [arc]
        rcases exc with e|e
        · left
          rw [← e]; abel
        · right
          rw [show a = -(y-x) by rw [e,neg_neg]]; abel
      have mem : y-x ∈ T := by rw [ht]; exact Finset.mem_sdiff.mpr ⟨hy,exc⟩
      have he : s(x,y) ∈ (addCayley (T : Set A)).edgeSet := by
        apply (mem_edgeSet _).mpr
        refine (addCayley_adj _ _ _).mpr ⟨hxy.ne,Or.inl ?_⟩
        rwa [sub_eq_neg_add] at mem
      obtain ⟨i,z,eq⟩ := lift_coverage π T negT hno hin b step hs hp cover _ he
      change s(x,y) = s(z,p i z) at eq
      refine ⟨some i,?_⟩
      rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro ⟨c,e|e⟩
      · rw [← e]; exact edge c x
      · rw [← e]; exact (edge c y).symm

end Fibre
