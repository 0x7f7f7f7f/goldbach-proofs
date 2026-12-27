import Conjectures.SampleCompression.QuadraticBound.PublicVisits
import Conjectures.SampleCompression.QuadraticBound.WalkHistory

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.PublicTree

open Real Finset Potential SurvivorSet WalkHistory SharedSegment
open scoped Classical

variable {n m d : ℕ} {I J : Type} {H : I → Type} [∀ c, Fintype (H c)]
    {g : I → SegmentBudget.Base n} {C : ℝ} {s : States n H} [Fintype J] [DecidableEq J]
    {X : Type}

def Ticks (test : States n H → X → ℝ) (v γ : ℝ) :
    {m : ℕ} → {s : States n H} → Walk g J H C m s → Prop
  | _, _, .stop => True
  | _, s, .node F a e =>
    History.Bound (fun _ : Choice n => (n:ℝ)⁻¹/2)
      (fun ω z => test (SharedSegment.next F ω.1 ω.2) z - test s z) (fun _ => v) γ ∧
    ∀ i, Ticks test v γ (a i) ∧ Ticks test v γ (e i)

def rounded (d : ℕ) (c : I) :
    {m : ℕ} → {s : States n H} → Walk g J H C m s → Prop
  | _, _, .stop => True
  | _, _, .node F a e =>
    (∀ i, (F c).w i = Survival.move (lower d) (displacement d) ((F c).r i)) ∧
    ∀ i, rounded d c (a i) ∧ rounded d c (e i)

def elapsed : {m : ℕ} → {s : States n H} → Walk g J H C m s → Paths n m → ℕ
  | _, _, .stop, _ => 0
  | _, _, .node _ a e, p =>
    (if (p 0).2 then elapsed (a (p 0).1) (fun j => p j.succ)
     else elapsed (e (p 0).1) (fun j => p j.succ)) + 1

theorem elapsed_le (T : Walk g J H C m s) (p : Paths n m) : elapsed T p ≤ m := by
  induction T with
  | stop => exact Nat.zero_le _
  | node F a e ha he =>
    rw [elapsed]
    apply Nat.succ_le_succ
    split
    · exact ha _ _
    · exact he _ _

private theorem pay {test : States n H → X → ℝ} {v γ : ℝ}
    (α : Law (Fin n)) (T : Walk g J H C m s)
    (tail : History.Bound (law α m).prob
      (fun p z => test (land T p) z - test s z) (fun p => v * elapsed T p) γ)
    (z : X) (a : ℝ) :
    (∑ p, (law α m).prob p * exp (γ*(test (land T p) z - a) -
        γ^2*(v*((elapsed T p : ℝ)+1)))) ≤ exp (γ*(test s z - a) - γ^2*v) := by
  apply le_trans _ (mul_le_of_le_one_left (exp_pos _).le (tail.mgf z))
  rw [sum_mul]
  refine sum_le_sum fun p _ => ?_
  rw [mul_assoc,← exp_add]
  exact le_of_eq (congrArg ((law α m).prob p * ·) (congrArg exp (by ring)))

theorem moment {test : States n H → X → ℝ} {v γ : ℝ}
    (α : Law (Fin n)) (hun : ∀ i, α.prob i = (n:ℝ)⁻¹)
    (T : Walk g J H C m s) (h : Ticks test v γ T) :
    History.Bound (law α m).prob (fun p z => test (land T p) z - test s z)
      (fun p => v * elapsed T p) γ := by
  induction T with
  | @stop m s =>
    refine ⟨(law α m).nonneg,(law α m).total,fun z => ?_⟩
    simp [land,elapsed,Law.total]
  | @node m s F a e ha he =>
    rw [Ticks] at h
    refine ⟨(law α _).nonneg,(law α _).total,fun z => ?_⟩
    have hb := h.1.mgf z
    rw [Fintype.sum_prod_type] at hb
    simp only [Fintype.sum_bool] at hb
    apply le_trans _ hb
    rw [path_sum]
    apply sum_le_sum
    intro i _
    have hp := pay α (a i) (ha i (h.2 i).1) z (test s z)
    have hm := pay α (e i) (he i (h.2 i).2) z (test s z)
    simp only [land,elapsed,Fin.cons_zero,Fin.cons_succ,if_true,
      Bool.false_eq_true,if_false,Nat.cast_add,Nat.cast_one,hun]
    apply le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (add_le_add hp hm) (by norm_num))
      (by positivity : 0 ≤ (n:ℝ)⁻¹))
    exact le_of_eq (by ring)

private lemma atom {Ω : Type} [Fintype Ω] (α : Law (Fin n))
    (f : Paths n m → Ω) (w : Ω) :
    (observe (law α m) f).prob w =
      ∑ p, (law α m).prob p * (if f p = w then 1 else 0) := by
  simp [observe,push,mass,cut,mul_ite]

private lemma unroll {Ω : Type} [Fintype Ω] (α : Law (Fin n))
    (hun : ∀ i, α.prob i = (n:ℝ)⁻¹) (f : Paths n (m+1) → Ω) (w : Ω) :
    (observe (law α (m+1)) f).prob w =
      ∑ i, (n:ℝ)⁻¹ * (((observe (law α m) (fun p => f (Fin.cons (i,true) p))).prob w +
        (observe (law α m) (fun p => f (Fin.cons (i,false) p))).prob w) / 2) := by
  simp only [atom]
  rw [path_sum]
  simp only [hun]

private theorem carry {Ω : Type} [Fintype Ω] (α : Law (Fin n))
    (hun : ∀ i, α.prob i = (n:ℝ)⁻¹) (c : I) (T : Walk g J H C m s) (ht : rounded d c T)
    (ok : Ω → Prop) (rem : Ω → ℕ) (out : Ω → Fin n → ℝ) (f : Paths n m → Ω) (k : ℕ)
    (spec : ∀ p, ok (f p) → rem (f p) + elapsed T p = m+k ∧
      out (f p) = FinalCost.rates ((land T p) c).μ) :
    Visits d ok rem out (m+k) (FinalCost.rates (s c).μ) (observe (law α m) f) := by
  induction T with
  | @stop m s =>
    apply Visits.leaf
    intro w hw h
    have he : ∃ p, f p = w := by
      by_contra! hno
      rw [atom] at hw
      simp [hno] at hw
    obtain ⟨p,rfl⟩ := he
    simpa only [land,elapsed,Nat.add_zero] using! spec p h
  | @node m s F a e ha he =>
    rw [rounded] at ht
    rw [Nat.succ_add]
    apply Visits.visit (fun i => observe (law α m) (fun p => f (Fin.cons (i,true) p)))
      (fun i => observe (law α m) (fun p => f (Fin.cons (i,false) p)))
    · intro i
      rw [← (frame_rates (F c) ht.1 i).1]
      apply ha i (ht.2 i).1
      intro p hp
      simpa only [elapsed,land,Fin.cons_zero,Fin.cons_succ,if_true,Nat.add_succ,
        Nat.succ_add,Nat.add_one,Nat.succ.injEq] using! spec (Fin.cons (i,true) p) hp
    · intro i
      rw [← (frame_rates (F c) ht.1 i).2]
      apply he i (ht.2 i).2
      intro p hp
      simpa only [elapsed,land,Fin.cons_zero,Fin.cons_succ,Bool.false_eq_true,if_false,
        Nat.add_succ,Nat.succ_add,Nat.add_one,Nat.succ.injEq] using! spec (Fin.cons (i,false) p) hp
    exact unroll α hun f

private theorem identity_law {Ω : Type} [Fintype Ω] (p : Law Ω) :
    observe p id = p := by
  have he : (observe p id).prob = p.prob := by
    funext w
    simp [observe,push,mass,cut]
  cases p
  exact Law.mk.injEq .. |>.mpr he

theorem visits (α : Law (Fin n)) (hun : ∀ i, α.prob i = (n:ℝ)⁻¹)
    (c : I) (T : Walk g J H C m s) (ht : rounded d c T) (ok : Paths n m → Prop)
    (rem : Paths n m → ℕ) (out : Paths n m → Fin n → ℝ)
    (k : ℕ) (hk : m ≤ k)
    (spec : ∀ p, ok p → rem p + elapsed T p = k ∧
      out p = FinalCost.rates ((land T p) c).μ) :
    Visits d ok rem out k (FinalCost.rates (s c).μ) (law α m) := by
  have h := carry α hun c T ht ok rem out id (k-m)
    (fun p hp => by simpa only [Nat.add_sub_of_le hk] using! spec p hp)
  rwa [Nat.add_sub_of_le hk,identity_law] at h

end SampleCompression.PublicTree
end
