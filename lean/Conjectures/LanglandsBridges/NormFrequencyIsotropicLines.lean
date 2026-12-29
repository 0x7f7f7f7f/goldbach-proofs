import Mathlib
namespace NLine
variable {k D : Type*} [Field k] [Field D] [Algebra k D]
theorem vanish (c : D ≃ₐ[k] D) (s t : D) (x y z : k) (hq : x*y+z^2=0)
    (hf : x • (s*c s) - y • (t*c t) + z • (s*c t + t*c s) = 0) :
    x • s + z • t = 0 ∧ z • s - y • t = 0 := by
  have h (w : D) (e : w * c w = 0) : w = 0 := by
    rcases mul_eq_zero.mp e with h|h
    · exact h
    · exact c.injective (h.trans (map_zero c).symm)
  have hq' := congrArg (algebraMap k D) hq
  rw [map_add,map_mul,map_pow,map_zero] at hq'
  simp only [Algebra.smul_def] at hf
  constructor
  · apply h
    rw [map_add,map_smul,map_smul]
    simp only [Algebra.smul_def]
    linear_combination (algebraMap k D x) * hf + (t*c t) * hq'
  · apply h
    rw [map_sub,map_smul,map_smul]
    simp only [Algebra.smul_def]
    linear_combination -(algebraMap k D y) * hf + (s*c s) * hq'
end NLine
namespace NLine
variable {k D : Type*} [Field k] [Field D] [Algebra k D]
theorem dep (c : D ≃ₐ[k] D) (s t : D) (h : ¬ LinearIndependent k ![s,t]) :
    ∃ v : Fin 3 → k, v ≠ 0 ∧ v 0 * v 1 + (v 2)^2 = 0 ∧
      v 0 • (s*c s) - v 1 • (t*c t) + v 2 • (s*c t + t*c s) = 0 := by
  by_cases ht : t = 0
  · refine ⟨![0,1,0], fun e => ?_, by simp, by simp [ht]⟩
    simpa using congrFun e 1
  obtain ⟨a,ha⟩ : ∃ a : k, a • t = s := by
    by_contra hn
    apply h
    exact linearIndependent_fin2.mpr ⟨ht, fun a h' => hn ⟨a,h'⟩⟩
  subst s
  refine ⟨![1,-(a^2),-a], fun e => ?_, ?_, ?_⟩
  · simpa using congrFun e 0
  · change 1 * -(a^2) + (-a)^2 = 0
    ring
  · change (1 : k) • _ - (-(a^2)) • _ + (-a) • _ = 0
    rw [map_smul]
    simp only [Algebra.smul_def, map_pow, map_neg, map_one]
    ring
end NLine
namespace NLine
variable {k D : Type*} [Field k] [Field D] [Algebra k D]

theorem det (s t : D) (x y z : k) (h : x*y+z^2 ≠ 0)
    (h₁ : x • s + z • t = 0) (h₂ : z • s - y • t = 0) :
    s = 0 ∧ t = 0 := by
  constructor
  · apply (smul_eq_zero.mp (show (x*y+z^2) • s = 0 from ?_)).resolve_left h
    calc
      _ = y • (x • s + z • t) + z • (z • s - y • t) := by module
      _ = 0 := by rw [h₁,h₂];simp
  · apply (smul_eq_zero.mp (show (x*y+z^2) • t = 0 from ?_)).resolve_left h
    calc
      _ = z • (x • s + z • t) - x • (z • s - y • t) := by module
      _ = 0 := by rw [h₁,h₂];simp
end NLine

theorem Conjectures.LanglandsBridges.NormFrequencyIsotropicLines : (by
  classical
  exact
    ∀ (k D : Type*) [Field k] [Field D] [Algebra k D]
      (c : D ≃ₐ[k] D) (s t : D)
      (A : (Fin 3 → k) ≃ₗ[k] (Fin 3 → k)) (μ : k),
      let Q : (Fin 3 → k) → k := fun v => v 0 * v 1 + (v 2) ^ 2
      let F : (Fin 3 → k) → D := fun v =>
        v 0 • (s * c s) - v 1 • (t * c t) + v 2 • (s * c t + t * c s)
      Function.Involutive c → μ ≠ 0 → (∀ v, Q (A v) = μ * Q v) →
        (((∃ v : Fin 3 → k, v ≠ 0 ∧ Q v = 0 ∧ F (A v) = 0) ↔
          ¬ LinearIndependent k ![s, t]) ∧
         ∀ x y : Fin 3 → k, Q x = 0 → Q y = 0 → Q (x + y) ≠ 0 →
           ((F (A x) = 0 ∧ F (A y) = 0) ↔ (s = 0 ∧ t = 0)))) := by
  intro k D _ _ _ c s t A μ Q F hc hμ hA
  have kernel (v : Fin 3 → k) (hv : Q v = 0) (hf : F v = 0) :=
    NLine.vanish c s t (v 0) (v 1) (v 2) hv hf
  have liftQ (v : Fin 3 → k) (hv : Q v = 0) : Q (A v) = 0 := by rw [hA,hv,mul_zero]
  constructor
  · constructor
    · rintro ⟨v,hv,hq,hf⟩ hi
      obtain ⟨e₁,e₂⟩ := kernel (A v) (liftQ v hq) hf
      have free (a b : k) (hab : a • s + b • t = 0) : a = 0 ∧ b = 0 := by
        have e := Fintype.linearIndependent_iff.mp hi ![a,b] (by simpa [Fin.sum_univ_two] using hab)
        exact ⟨e 0, e 1⟩
      obtain ⟨h0,h2⟩ := free _ _ e₁
      have h1 := (free (A v 2) (-A v 1) (by simpa [sub_eq_add_neg] using e₂)).2
      apply hv
      apply A.injective
      rw [map_zero]
      funext i
      fin_cases i
      · exact h0
      · exact neg_eq_zero.mp h1
      · exact h2
    · intro hi
      obtain ⟨v,hv,hq,hf⟩ := NLine.dep c s t hi
      refine ⟨A.symm v, by simpa using hv, ?_, by simpa [F] using hf⟩
      apply (mul_eq_zero.mp (show μ * Q (A.symm v) = 0 by rw [← hA,A.apply_symm_apply]; exact hq)).resolve_left hμ
  · intro x y hx hy hxy
    constructor
    · rintro ⟨fx,fy⟩
      obtain ⟨x₁,x₂⟩ := kernel _ (liftQ x hx) fx
      obtain ⟨y₁,y₂⟩ := kernel _ (liftQ y hy) fy
      have hne : Q (A x + A y) ≠ 0 := by rw [← map_add,hA]; exact mul_ne_zero hμ hxy
      apply NLine.det s t ((A x + A y) 0) ((A x + A y) 1) ((A x + A y) 2) hne
      · simp only [Pi.add_apply,add_smul]
        rw [add_add_add_comm,x₁,y₁,add_zero]
      · simp only [Pi.add_apply,add_smul]
        rw [add_sub_add_comm,x₂,y₂,add_zero]
    · rintro ⟨rfl,rfl⟩
      simp [F]
