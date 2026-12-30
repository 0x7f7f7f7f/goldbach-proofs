import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Walk

open Finset
open scoped Classical
noncomputable section
namespace HalfSun

def valW {S : Finset ℕ} {k : ℕ} (w : Fin k → ↥S) := ∏ i, (w i : ℕ)
def cfW (S : Finset ℕ) (k : ℕ) (n : ℕ) :=
  ((univ : Finset (Fin k → ↥S)).filter (fun w => valW w = n)).card
def reps (S : Finset ℕ) (k : ℕ) (n : ℕ) : ℂ := cfW S k n

private lemma fold_cf {S : Finset ℕ} {R : ℕ} (hS : S ⊆ Icc 1 R)
    (k : ℕ) {A : Type} [AddCommMonoid A] (f : ℕ → A) :
    ∑ n ∈ Icc 1 (R^k), cfW S k n • f n =
      ∑ w : Fin k → ↥S, f (valW w) := by
  have hw (w : Fin k → ↥S) : valW w ∈ Icc 1 (R^k) := by
    unfold valW
    refine mem_Icc.mpr ⟨one_le_prod fun i _ => (mem_Icc.mp (hS (w i).property)).1,?_⟩
    simpa using prod_le_prod (s:=univ) (f:=fun i => (w i : ℕ)) (g:=fun _ => R)
      (fun i _ => (mem_Icc.mp (hS (w i).property)).2)
  simp only [cfW,←sum_const,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun w _ => by simp [hw]

lemma reps_total {S : Finset ℕ} {R : ℕ} (hS : S ⊆ Icc 1 R) (k : ℕ) :
    ∑ n ∈ Icc 1 (R^k), ‖reps S k n‖ ≤ (R:ℝ)^k := by
  have h : S.card ≤ R := by simpa [Nat.card_Icc] using card_le_card hS
  have h' := fold_cf hS k (fun _ => (1:ℝ))
  simp only [nsmul_eq_mul,mul_one,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_coe,Nat.cast_pow] at h'
  simp only [reps,Complex.norm_natCast]
  rw [h']
  gcongr

private lemma cfW_le (S : Finset ℕ) (k n : ℕ) (hn : 0 < n) :
    cfW S k n ≤ n.divisors.card^k := by
  let I := (univ : Finset (Fin k → ↥S)).filter (fun w => valW w = n)
  let f (w : ↥I) : Fin k → ↥n.divisors := fun i => ⟨(w.val i : ℕ),
    Nat.mem_divisors.mpr ⟨by
      rw [← (mem_filter.mp w.property).2]
      exact dvd_prod_of_mem (fun j => (w.val j : ℕ)) (mem_univ i),hn.ne'⟩⟩
  have inj : Function.Injective f := by
    intro x y h
    exact Subtype.ext (funext fun i => Subtype.ext (congrArg (fun v : ↥n.divisors => (v:ℕ)) (congrFun h i)))
  change I.card ≤ _
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective f inj

lemma reps_sq (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 1 ≤ R → ∀ S : Finset ℕ, S ⊆ Icc 1 R →
      (∑ n ∈ Icc 1 (R^k), ‖reps S k n‖^2) ≤ C * (R:ℝ)^ε * (R:ℝ)^k := by
  let δ := ε / ((k:ℝ)+1)^2
  obtain ⟨C,hC,hdiv⟩ := S24Cone.bxDivisorBound (ε:=δ) (by unfold δ; positivity)
  refine ⟨C^k,by positivity,fun R hR S hS => ?_⟩
  have hr : (1:ℝ) ≤ R := by exact_mod_cast hR
  have term n (hn : n ∈ Icc 1 (R^k)) : ‖reps S k n‖ ≤ C^k*(R:ℝ)^ε := by
    obtain ⟨hn,hn'⟩ := mem_Icc.mp hn
    unfold reps
    rw [Complex.norm_natCast]
    calc
      _ ≤ ((n.divisors.card:ℝ))^k := by exact_mod_cast cfW_le S k n hn
      _ ≤ (C*((R:ℝ)^k)^δ)^k := by
        apply pow_le_pow_left₀ (by positivity) _ k
        exact (hdiv n (by omega)).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn') (by unfold δ; positivity)) hC.le)
      _ ≤ _ := by
        rw [mul_pow,←Real.rpow_natCast_mul (by positivity),←Real.rpow_mul_natCast (by positivity)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le hr
        unfold δ
        field_simp
        gcongr; linarith
  refine le_trans (b:=∑ i ∈ Icc 1 (R^k), C^k*(R:ℝ)^ε*‖reps S k i‖) (sum_le_sum fun i hi => ?_) ?_
  · rw [sq]
    exact mul_le_mul_of_nonneg_right (term i hi) (norm_nonneg _)
  · rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (reps_total hS k) (by positivity)

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
private lemma iteration (S : Finset ℕ) (f : ZMod q → ℂ) (k : ℕ) (x : ZMod q) :
    (walk S)^[k] f x = ∑ w : Fin k → ↥S, turn (valW w) f x := by
  induction k generalizing x with
  | zero => simp [valW,turn]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rw [walk]
    rw [sum_subtype S (p:=fun u => u ∈ S) (fun _ => Iff.rfl),
      ← Equiv.sum_comp (Fin.consEquiv (n:=k) (fun _ => ↥S)),Fintype.sum_prod_type]
    apply sum_congr rfl
    intro u _
    calc
      _ = ∑ w : Fin k → ↥S, turn u (turn (valW w) f) x := by
        by_cases h : (u:ℕ).Coprime q
        · simp only [turn,ite_eq_left h]
          exact ih _
        · simp [turn,h]
      _ = _ := by
        apply sum_congr rfl
        intro w _
        rw [turn_mul]
        congr 2
        unfold valW
        rw [Fin.prod_univ_succ]
        simp [Fin.consEquiv]

private lemma class_action (n : ℕ) (f : ZMod q → ℂ) (x : ZMod q) :
    ∑ c : (ZMod q)ˣ, (if (n:ZMod q) = c then (1:ℂ) else 0) *
       f (((c⁻¹ : (ZMod q)ˣ) : ZMod q)^4 * x) = turn n f x := by
  unfold turn
  by_cases h : n.Coprime q
  · obtain ⟨c,hc⟩ := (ZMod.isUnit_iff_coprime _ _).mpr h
    rw [ite_eq_left h,←hc,ZMod.inv_coe_unit]
    simp [Units.val_inj]
  · have hn (c : (ZMod q)ˣ) : (n:ZMod q) ≠ c := fun hh =>
      h ((ZMod.isUnit_iff_coprime _ _).mp ⟨c,hh.symm⟩)
    simp [h,hn]

theorem words {S : Finset ℕ} {R : ℕ} (hS : S ⊆ Icc 1 R) (k : ℕ)
    (f : ZMod q → ℂ) :
    (walk S)^[k] f = mix (classSum q (reps S k) (R^k)) f := by
  funext x
  rw [iteration,←fold_cf hS k (fun n => turn n f x)]
  unfold mix classSum
  simp only [sum_mul]
  rw [sum_comm (s:=univ)]
  refine sum_congr rfl fun n _ => ?_
  rw [nsmul_eq_mul,←class_action,mul_sum]
  apply sum_congr rfl
  intro c _
  unfold reps
  split <;> simp
