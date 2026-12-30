import Mathlib
open Finset
set_option maxHeartbeats 1600000 in

theorem Conjectures.Liuxiv.PglAdjointEntryKernel : (∀ (K : Type) [Field K] (n : ℕ), 0 < n →
  let M := Matrix (Fin n) (Fin n) K
  let G := Matrix.GeneralLinearGroup (Fin n) K
  let Ad := fun (g : G) (X : M) => g.val * X * (g⁻¹).val
  let E := fun i j : Fin n => Matrix.single i j (1 : K)
  (∀ (g h : G) (X : M), Ad (g*h) X = Ad g (Ad h X)) ∧
  (∀ (g : G) (i j k l : Fin n),
    g.val.det * Ad g (E k l) i j = g.val i k * g.val.adjugate l j) ∧
  (∀ (g : G) (X : M), Matrix.trace (Ad g X) = Matrix.trace X ∧
    ∀ i j, Ad g X i j = ∑ k, ∑ l, g.val i k * X k l * (g⁻¹).val l j) ∧
  ∀ g h : G,
    ((∀ X : M, Ad g X = Ad h X) ↔ ∃ c : Kˣ, g.val = c.val • h.val) ∧
    ((∀ X : M, Matrix.trace X = 0 → Ad g X = Ad h X) ↔
      ∃ c : Kˣ, g.val = c.val • h.val)) := by
  classical
  intro K _ n hn
  dsimp only
  let Ad := fun (g : (Matrix (Fin n) (Fin n) K)ˣ) (X : Matrix (Fin n) (Fin n) K) => g.val * X * (g⁻¹).val
  let E := fun i j : Fin n => Matrix.single i j (1 : K)
  haveI : NeZero n := ⟨hn.ne'⟩
  have rep (g h : (Matrix (Fin n) (Fin n) K)ˣ) (X : Matrix (Fin n) (Fin n) K) : Ad (g*h) X = Ad g (Ad h X) := by
    simp only [Ad,mul_inv_rev,Units.val_mul,Matrix.mul_assoc]
  have lm (A : Matrix (Fin n) (Fin n) K) (i j u v : Fin n) :
      (A * E i j) u v = if j=v then A u i else 0 := by
    by_cases e : j=v <;> simp [Matrix.mul_apply,E,Matrix.single_apply,e]
  have rm (A : Matrix (Fin n) (Fin n) K) (i j u v : Fin n) :
      (E i j * A) u v = if i=u then A j v else 0 := by
    by_cases e : i=u <;> simp [Matrix.mul_apply,E,Matrix.single_apply,e]
  refine ⟨rep,?_,?_,?_⟩
  · intro g i j k l
    have adj : g.val.adjugate = g.val.det • (g⁻¹).val := by
      calc
        _ = (g⁻¹).val * (g.val * g.val.adjugate) := by rw [← mul_assoc,Units.inv_mul,one_mul]
        _ = _ := by rw [Matrix.mul_adjugate,Matrix.mul_smul,mul_one]
    change g.val.det * Ad g (E k l) i j = _
    unfold Ad; rw [Matrix.mul_apply]
    simp only [adj,Matrix.smul_apply,lm,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true,smul_eq_mul]
    ring
  · intro g X
    constructor
    · rw [Matrix.trace_mul_comm,← mul_assoc,Units.inv_mul,one_mul]
    intro i j
    change Ad g X i j = _
    unfold Ad
    simp only [Matrix.mul_apply,sum_mul]
    rw [sum_comm]
  intro g h
  have forward (he : ∀ X : Matrix (Fin n) (Fin n) K, Matrix.trace X = 0 → Ad g X = Ad h X) :
      ∃ c : Kˣ, g.val = c.val • h.val := by
    let t := h⁻¹*g
    have co (i j : Fin n) (hij : i ≠ j) : t.val * E i j = E i j * t.val := by
      have tr : Matrix.trace (E i j) = 0 := by
        apply sum_eq_zero
        intro v _
        exact Matrix.single_apply_of_ne _ _ _ _ _ (fun e => hij (e.1.trans e.2.symm))
      have e : Ad t (E i j) = E i j := by
        rw [show t = h⁻¹*g from rfl,rep,he _ tr,← rep,inv_mul_cancel];simp [Ad]
      simpa only [Ad,mul_assoc,Units.inv_mul,mul_one] using congrArg (fun z => z * t.val) e
    let c := t.val 0 0
    have et : t.val = c • (1 : Matrix (Fin n) (Fin n) K) := by
      ext i j
      rw [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
      by_cases hij : i = j
      · subst j
        by_cases hi : i = 0
        · simp [hi,c]
        have e := congrArg (fun z : Matrix (Fin n) (Fin n) K => z i 0) (co i 0 hi)
        simpa [lm,rm,c] using e
      · have e := congrArg (fun z : Matrix (Fin n) (Fin n) K => z i i) (co j i (Ne.symm hij))
        simpa [lm,rm,hij,(Ne.symm hij)] using e
    have hc : c ≠ 0 := by intro e; rw [e,zero_smul] at et; exact t.ne_zero et
    refine ⟨Units.mk0 c hc,?_⟩
    change g.val = c • h.val
    simpa [t,← mul_assoc,Matrix.mul_smul] using congrArg (fun z => h.val * z) et
  have back (he : ∃ c : Kˣ, g.val = c.val • h.val) (X : Matrix (Fin n) (Fin n) K) : Ad g X = Ad h X := by
    obtain ⟨c,hc⟩ := he
    apply (g.isUnit.mul_right_cancel)
    unfold Ad
    rw [mul_assoc _ (g⁻¹).val g.val,Units.inv_mul,mul_one,hc,Matrix.mul_smul,
      mul_assoc _ (h⁻¹).val h.val,Units.inv_mul,mul_one,Matrix.smul_mul]
  exact ⟨⟨fun e => forward (fun x _ => e x),back⟩,⟨forward,fun e x _ => back e x⟩⟩
