import Conjectures.AbelianCayleyHamilton.OddCyclicFibreLift.Complete
import Conjectures.AbelianCayleyHamilton.OddCyclicFibreLift.Lift
import Conjectures.AbelianCayleyHamilton.OddCyclicFibreLift.Fibers

theorem Conjectures.AbelianCayleyHamilton.OddCyclicFibreLift : (by
  classical
  let HasHamiltonDecomp : ∀ {V : Type} [DecidableEq V], (SimpleGraph V → ℕ → Prop) :=
    fun {V} _ G k =>
      ∃ (u : Fin k → V) (c : ∀ i, G.Walk (u i) (u i)),
        (∀ i, (c i).IsHamiltonianCycle) ∧
        (∀ i j, (i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges)) ∧
        (∀ e ∈ G.edgeSet, ∃ i, e ∈ (c i).edges)
  let IsValidCayleyGen : ∀ {A : Type} [AddCommGroup A], (Finset A → ℕ → Prop) :=
    fun {A} _ S k =>
      1 ≤ k ∧ (0 : A) ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧ S.card = 2 * k ∧
      AddSubgroup.closure (S : Set A) = ⊤
  let LiftData : ∀ {A : Type} [AddCommGroup A] [DecidableEq A], Finset A → ℕ → A → Prop :=
    fun {A} _ _ S t y =>
      let K := AddSubgroup.zmultiples y
      let m := addOrderOf y
      let d := Nat.card (A ⧸ K)
      let T := (S \ {y, -y} : Finset A)
      let π := QuotientAddGroup.mk' K
      y ∈ S ∧ Odd m ∧ 16 * (t - 1) + 12 ≤ m ∧ 4 * (t - 1) * (m - 1) < d ∧
      (∀ x ∈ T, x ∉ K) ∧ Set.InjOn ⇑π (T : Set A) ∧
      HasHamiltonDecomp (SimpleGraph.addCayley (⇑π '' (T : Set A))) t
  exact ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A) (t : ℕ),
    2 ≤ t → IsValidCayleyGen S (t + 1) → ∀ y : A, LiftData S t y →
    HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) (t + 1)) := by
  classical
  -- The square-switch route follows the task brief building on Rémi de Bette.
  -- The cycle conversion and painting tools are from the community HamDecomp and HamOdd solutions.
  intro _ _ _ A _ _ _ S t ht hS y h
  let K := AddSubgroup.zmultiples y
  let Q := A ⧸ K
  let π := QuotientAddGroup.mk' K
  let T := S \ {y,-y}
  let _ : Fintype Q := Fintype.ofFinite Q
  obtain ⟨hy,odd,wide,long,hno,hin,hq⟩ := h
  have hy0 : y ≠ 0 := fun e => hS.2.1 (e ▸ hy)
  have hy3 : 3 ≤ addOrderOf y := by omega
  have hd : 4*(t-1)*(addOrderOf y-1) < Fintype.card Q := by
    rw [←Nat.card_eq_fintype_card]; exact long
  have q3 : 3 ≤ Fintype.card Q := by
    have := Nat.mul_le_mul (show 4 ≤ 4*(t-1) by omega) (show 2 ≤ addOrderOf y-1 by omega)
    omega
  obtain ⟨onto,hπ,hf,hs⟩ := Fibre.fibers y
  have a3 : 3 ≤ Fintype.card A :=
    q3.trans (Fintype.card_le_of_surjective π onto)
  apply (HamDecomp.perm_iff _ _ a3).mpr
  have qq := (HamDecomp.perm_iff (SimpleGraph.addCayley (π '' (T : Set A))) t q3).mp hq
  have out (x : A) (hx : x ∈ T) : π x ≠ 0 := fun e =>
    hno _ hx ((QuotientAddGroup.eq_zero_iff x).mp e)
  obtain ⟨b,p,hb,hn,sep,hp,hc,hit,back,graph⟩ :=
    Fibre.lift y S T π hπ hy3 q3 hS.2.1 hy hS.2.2.1 rfl out hin qq
  exact Fibre.complete y π b p ht wide hd hy0 odd (addOrderOf_nsmul_eq_zero y)
    onto hf hs hb hn sep hp hc _ hit back graph
