import Mathlib.Algebra.Exact.Basic
import Mathlib.Tactic.Abel

namespace PrescribedLift

theorem solve (k : ℕ) (A : ℕ → Type) [∀ n, AddCommGroup (A n)]
    (f : ∀ n, A (n+1) →+ A n) (hf : ∀ n, Function.Surjective (f n))
    (b : ∀ n, A n) (a : A k) :
    ∃ x : ∀ n, A n, x k = a ∧ ∀ n, x n - f n (x (n+1)) = b n := by
  classical
  induction k generalizing A with
  | zero =>
    let x : ∀ n, A n := Nat.rec (motive := A) a
      (fun n z => (hf n (z - b n)).choose)
    refine ⟨x, rfl, fun n => ?_⟩
    have e : f n (x (n+1)) = x n - b n := (hf n (x n - b n)).choose_spec
    rw [e, sub_sub_cancel]
  | succ k ih =>
    obtain ⟨y,hy,ey⟩ := ih (fun n => A (n+1)) (fun n => f (n+1))
      (fun n => hf (n+1)) (fun n => b (n+1)) a
    let x : ∀ n, A n := fun n => Nat.casesOn (motive := A) n (b 0 + f 0 (y 0)) y
    refine ⟨x, hy, ?_⟩
    rintro (_ | n)
    · exact add_sub_cancel_right _ _
    · exact ey n

end PrescribedLift

theorem Conjectures.Liuxiv.TowerPrescribedLift : (∀ (A : ℕ → Type) [∀ n, AddCommGroup (A n)]
  (f : ∀ n, A (n+1) →+ A n), (∀ n, Function.Surjective (f n)) →
  (∀ (b : ∀ n, A n) (k : ℕ) (a : A k),
    ∃ x : ∀ n, A n, x k = a ∧ ∀ n, x n - f n (x (n+1)) = b n) ∧
  ∀ (B C : ℕ → Type) [∀ n, AddCommGroup (B n)] [∀ n, AddCommGroup (C n)]
    (g : ∀ n, B (n+1) →+ B n) (h : ∀ n, C (n+1) →+ C n)
    (i : ∀ n, A n →+ B n) (p : ∀ n, B n →+ C n),
    (∀ n, Function.Exact (i n) (p n)) → (∀ n, Function.Surjective (p n)) →
    (∀ n a, g n (i (n+1) a) = i n (f n a)) →
    (∀ n b, h n (p (n+1) b) = p n (g n b)) →
    ∀ c : ∀ n, C n, (∀ n, h n (c (n+1)) = c n) →
      ∃ b : ∀ n, B n, (∀ n, p n (b n) = c n) ∧ ∀ n, g n (b (n+1)) = b n) := by
  classical
  intro A _ f hf
  have solve := fun b k a => PrescribedLift.solve k A f hf b a
  refine ⟨solve, ?_⟩
  intro B C _ _ g h i p he hp hg hh c hc
  choose y hy using fun n => hp n (c n)
  have lift (n : ℕ) : ∃ a, i n a = y n - g n (y (n+1)) := by
    apply (he n _).mp
    rw [map_sub, ← hh, hy, hy, hc, sub_self]
  choose b hb using lift
  obtain ⟨x,_,hx⟩ := solve b 0 0
  refine ⟨fun n => y n - i n (x n), ?_, ?_⟩
  · intro n
    rw [map_sub, hy, (he n _).mpr ⟨x n,rfl⟩, sub_zero]
  · intro n
    have e := congrArg (i n) (hx n)
    rw [map_sub, hb] at e
    dsimp only
    rw [map_sub, hg]
    rw [← eq_sub_iff_add_eq.mp e]
    abel
