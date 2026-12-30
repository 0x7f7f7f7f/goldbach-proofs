import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Abel

set_option maxHeartbeats 1000000 in

theorem Conjectures.LanglandsBridges.DanusCollisionMatrixLift : (by
  classical
  exact
    ∀ (R I : Type) [CommRing R] [Fintype I] (m : Ideal R) (L T : Matrix I I R),
      IsNilpotent m → (∀ i j, L i j ∈ m) →
      ∃! B : Matrix I I R, (∀ i j, B i j ∈ m) ∧ B + B.transpose * T * B = L) := by
  intro R I _ _ m L T hm hL
  classical
  let G := fun (X : Matrix I I R) => ∀ i j, X i j ∈ m
  let F := fun (X : Matrix I I R) => L - X.transpose * T * X
  let C := fun (n : ℕ) (X Y : Matrix I I R) => ∀ i j, (X - Y) i j ∈ m ^ n
  have good (X) (hx : G X) : G (F X) := by
    intro i j
    apply m.sub_mem (hL i j)
    rw [Matrix.mul_apply]
    exact m.sum_mem fun a _ => m.mul_mem_left _ (hx a j)
  have step (n) (X Y) (hx : G X) (hy : G Y) (hc : C n X Y) : C (n+1) (F X) (F Y) := by
    have e : F X - F Y = Y.transpose * T * (Y-X) + (Y.transpose-X.transpose) * T * X := by
      simp only [F, Matrix.mul_sub, Matrix.sub_mul]
      abel
    have diff (i j) : Y i j - X i j ∈ m ^ n := by
      rw [← neg_sub]
      exact (m ^ n).neg_mem (hc i j)
    intro i j
    rw [e, pow_succ, Matrix.add_apply]
    apply (m ^ n * m).add_mem
    · rw [Matrix.mul_apply]
      refine (m ^ n * m).sum_mem fun a _ => Ideal.mul_mem_mul_rev (diff a j) ?_
      rw [Matrix.mul_apply]
      exact m.sum_mem fun b _ => m.mul_mem_right _ (hy b i)
    · rw [Matrix.mul_apply]
      refine (m ^ n * m).sum_mem fun a _ => Ideal.mul_mem_mul ?_ (hx a j)
      rw [Matrix.mul_apply]
      exact (m ^ n).sum_mem fun b _ => (m ^ n).mul_mem_right _ (diff b i)
  have iter (n : ℕ) : ∃ X, G X ∧ C n X (F X) ∧ ∀ Y, G Y → F Y = Y → C n X Y := by
    induction n with
    | zero =>
      refine ⟨L, hL, ?_, ?_⟩
      · simp [C]
      · simp [C]
    | succ n ih =>
      obtain ⟨X, hx, hc, hu⟩ := ih
      refine ⟨F X, good X hx, step n X (F X) hx (good X hx) hc, ?_⟩
      intro Y hy he
      have h := step n X Y hx hy (hu Y hy he)
      rwa [he] at h
  obtain ⟨n, hn⟩ := hm
  have eq (X Y) (hc : C n X Y) : X = Y := by
    apply sub_eq_zero.mp
    ext i j
    simpa [hn, Ideal.zero_eq_bot] using hc i j
  obtain ⟨X, hx, hc, hu⟩ := iter n
  refine ⟨X, ⟨hx, eq_sub_iff_add_eq.mp (eq X (F X) hc)⟩, ?_⟩
  rintro Y ⟨hy, he⟩
  exact (eq X Y (hu Y hy (eq_sub_iff_add_eq.mpr he).symm)).symm
