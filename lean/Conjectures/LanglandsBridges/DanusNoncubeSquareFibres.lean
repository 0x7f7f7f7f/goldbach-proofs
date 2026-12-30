import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

theorem Conjectures.LanglandsBridges.DanusNoncubeSquareFibres : (by
  classical
  exact
    ∀ (k K : Type) [Field k] [Field K] [CharP k 3] [Algebra k K]
      (c : k) (s : K),
      (∀ x : k, x^3 ≠ c) → s^3 = algebraMap k K c →
      let L := fun x : Fin 3 → k =>
        algebraMap k K (x 0) + algebraMap k K (x 1)*s + algebraMap k K (x 2)*s^2
      (∀ x y, (L x)^2 = (L y)^2 ↔ x = y ∨ x = -y) ∧
      (∀ x y, x ≠ 0 → 2*L x*L y = 0 → y = 0)) := by
  classical
  intro k K _ _ _ _ c s hc hs L
  have hin := (algebraMap k K).injective
  have lin (a b : k) (h : algebraMap k K a * s = algebraMap k K b) :
      a = 0 ∧ b = 0 := by
    by_cases ha : a = 0
    · refine ⟨ha,hin ?_⟩
      simpa [ha] using h.symm
    exfalso
    apply hc (b/a)
    apply hin
    have hn : algebraMap k K a ≠ 0 := (map_ne_zero_iff _ hin).mpr ha
    rw [map_pow,map_div₀,← h,mul_div_cancel_left₀ _ hn,hs]
  have kernel (x : Fin 3 → k) (h : L x = 0) : x = 0 := by
    unfold L at h
    have hd : x 2 = 0 := by
      have hh : algebraMap k K (x 0*x 2 - (x 1)^2) * s =
          algebraMap k K (x 0*x 1 - (x 2)^2*c) := by
        simp only [map_sub,map_mul,map_pow,← hs]
        linear_combination (algebraMap k K (x 2)*s - algebraMap k K (x 1)) * h
      obtain ⟨ha,hb⟩ := lin _ _ hh
      by_contra hn
      apply hc (x 1/x 2)
      rw [div_pow,div_eq_iff (pow_ne_zero _ hn)]
      linear_combination -(x 1)*ha + (x 2)*hb
    have hu : algebraMap k K (x 1) * s = algebraMap k K (-x 0) := by
      rw [hd,map_zero,zero_mul,add_zero] at h
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_right h
    obtain ⟨hb,ha⟩ := lin _ _ hu
    funext i
    fin_cases i
    · exact neg_eq_zero.mp ha
    · exact hb
    · exact hd
  have inj : Function.Injective L := by
    intro x y he
    apply sub_eq_zero.mp
    apply kernel
    simp only [L,Pi.sub_apply,map_sub] at he ⊢
    linear_combination he
  have neg (x : Fin 3 → k) : L (-x) = - L x := by
    simp only [L,Pi.neg_apply,map_neg]
    ring
  constructor
  · intro x y
    rw [sq_eq_sq_iff_eq_or_eq_neg,← neg,inj.eq_iff,inj.eq_iff]
  intro x y hx h
  have h2 : (2:K) ≠ 0 := by
    have hz : (3:k) = 0 := by simpa using CharP.cast_eq_zero k 3
    have hn : (2:k) ≠ 0 := by
      intro he
      have : (1:k) = 0 := by linear_combination hz - he
      exact one_ne_zero this
    simpa only [map_ofNat] using (map_ne_zero_iff _ hin).mpr hn
  exact kernel y ((mul_eq_zero.mp h).resolve_left (mul_ne_zero h2 (fun h => hx (kernel x h))))
