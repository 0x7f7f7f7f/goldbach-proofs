import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Abel

theorem Conjectures.LanglandsBridges.DanusTrialityCenterDifference : (by
  classical
  exact
    ∀ (A : Type) [AddCommGroup A] (u v w z : A) (τ : A ≃+ A),
      2 • u = z → 2 • v = z → 2 • w = z → 2 • z = u + v + w →
      AddSubgroup.closure {u,v,w,z} = ⊤ →
      τ u = v → τ v = w → τ w = u →
      z = 0 ∧ (∀ x, τ x - x = τ (τ x)) ∧
        Function.Bijective (fun x => τ x - x) ∧
        ∀ x, τ x = x → x = 0) := by
  classical
  intro A _ u v w z τ hu hv hw hz hgen hτu hτv hτw
  have hz0 : z = 0 := by
    have h4 : 2 • (2 • z) = 2 • (u + v + w) := congrArg (2 • ·) hz
    rw [nsmul_add, nsmul_add, hu, hv, hw] at h4
    have h4' : 4 • z = 3 • z := by
      calc
        4 • z = 2 • (2 • z) := by abel
        _ = z + z + z := h4
        _ = 3 • z := by abel
    have hsub : 4 • z - 3 • z = 0 := sub_eq_zero.mpr h4'
    have hz1 : 4 • z - 3 • z = z := by abel
    rw [hz1] at hsub
    exact hsub
  have hu2 : 2 • u = 0 := hu.trans hz0
  have hv2 : 2 • v = 0 := hv.trans hz0
  have hw2 : 2 • w = 0 := hw.trans hz0
  have hsum : u + v + w = 0 := by rw [← hz, hz0, nsmul_zero]
  have hid : ∀ x : A, τ x - x = τ (τ x) := by
    intro x
    have hx : x ∈ AddSubgroup.closure ({u, v, w, z} : Set A) := by
      rw [hgen]; exact AddSubgroup.mem_top x
    refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hx
    · intro y hy
      rcases hy with hy | hy | hy | hy
      · rw [hy, hτu, hτv]
        have h1 : v - u - w = -(u + v + w) + 2 • v := by abel
        rw [hsum, hv2] at h1
        exact sub_eq_zero.mp (by simpa using h1)
      · rw [hy, hτv, hτw]
        have h1 : w - v - u = -(u + v + w) + 2 • w := by abel
        rw [hsum, hw2] at h1
        exact sub_eq_zero.mp (by simpa using h1)
      · rw [hy, hτw, hτu]
        have h1 : u - w - v = -(u + v + w) + 2 • u := by abel
        rw [hsum, hu2] at h1
        exact sub_eq_zero.mp (by simpa using h1)
      · rw [hy, hz0, map_zero, map_zero, sub_zero]
    · simp
    · intro a b _ _ iha ihb
      rw [map_add, map_add]
      have : τ a + τ b - (a + b) = (τ a - a) + (τ b - b) := by abel
      rw [this, iha, ihb]
    · intro a _ iha
      rw [map_neg, map_neg]
      have : -τ a - -a = -(τ a - a) := by abel
      rw [this, iha]
  have hbij : Function.Bijective (fun x : A => τ x - x) := by
    have hfun : (fun x : A => τ x - x) = (fun x : A => τ (τ x)) := funext hid
    rw [hfun]
    exact τ.bijective.comp τ.bijective
  refine ⟨hz0, hid, hbij, ?_⟩
  intro x hfix
  have h0 : τ (τ x) = 0 := by rw [← hid x, hfix, sub_self]
  have h1 : τ (τ x) = τ (τ 0) := by rw [h0, map_zero, map_zero]
  exact τ.injective (τ.injective h1)
