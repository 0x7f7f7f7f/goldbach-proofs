import Conjectures.SampleCompression.QuadraticBound.GlobalWalk

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.WalkHistory

open Finset SampleCompression.Potential SampleCompression.Prefix
  SampleCompression.Drift SampleCompression.SegmentBudget SampleCompression.SharedSegment
  SampleCompression.SharedSegment.Walk

abbrev Choice (n : ℕ) := Fin n × Bool
abbrev Paths (n m : ℕ) := Fin m → Choice n

variable {n m : ℕ} {I J : Type*} {H : I → Type*} [∀ c, Fintype (H c)]
  {g : I → Base n} {C : ℝ} {s : States n H} [Fintype J] [DecidableEq J]

def step (α : Law (Fin n)) (i : Choice n) := α.prob i.1 / 2

lemma step_total (α : Law (Fin n)) : ∑ i, step α i = 1 := by
  rw [Fintype.sum_prod_type]
  simpa only [Fintype.sum_bool,step,add_halves] using α.total

def law (α : Law (Fin n)) (m : ℕ) : Law (Paths n m) where
  prob p := ∏ i, step α (p i)
  nonneg p := prod_nonneg fun i _ => div_nonneg (α.nonneg _) (by norm_num)
  total := by
    rw [← Fintype.prod_sum (fun (_ : Fin m) => step α)]
    simp [step_total]

lemma law_pos (α : Law (Fin n)) (hun : ∀ i, α.prob i = (n:ℝ)⁻¹) (p : Paths n m) :
    0 < (law α m).prob p := by
  change 0 < ∏ i, step α (p i)
  refine prod_pos fun i _ => ?_
  rw [step,hun]
  have hn : 0 < n := Nat.zero_lt_of_lt (p i).1.isLt
  positivity

lemma path_sum (α : Law (Fin n)) (f : Paths n (m+1) → ℝ) :
    ∑ p, (law α (m+1)).prob p * f p =
      ∑ i, α.prob i * (((∑ p : Paths n m, (law α m).prob p * f (Fin.cons (i,true) p)) +
        ∑ p : Paths n m, (law α m).prob p * f (Fin.cons (i,false) p))/2) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Choice n))
    (fun p => (law α (m+1)).prob p * f p),Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  have he (a : Bool) (p : Paths n m) :
      (law α (m+1)).prob (Fin.cons (i,a) p) = α.prob i / 2 * (law α m).prob p := by
    simp only [law,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,step]
  change (∑ p : Paths n m, (law α (m+1)).prob (Fin.cons (i,true) p) * f (Fin.cons (i,true) p)) +
    (∑ p : Paths n m, (law α (m+1)).prob (Fin.cons (i,false) p) * f (Fin.cons (i,false) p)) = _
  simp only [he,mul_assoc,← mul_sum]
  ring

def land : {m : ℕ} → {s : States n H} → Walk g J H C m s → Paths n m → States n H
  | _, s, .stop, _ => s
  | _, _, .node _ a e, p =>
    if (p 0).2 then land (a (p 0).1) (fun j => p j.succ)
    else land (e (p 0).1) (fun j => p j.succ)

theorem realization (α : Law (Fin n)) (T : Walk g J H C m s) (f : States n H → ℝ) :
    ∑ p, (law α m).prob p * f (land T p) = T.finish α f := by
  induction T with
  | stop => simp only [land,← sum_mul,Law.total,one_mul,finish]
  | node F a e ha he =>
    rw [path_sum,finish]
    refine sum_congr rfl fun i _ => ?_
    simp only [land,Fin.cons_zero,Fin.cons_succ,if_true,Bool.false_eq_true,if_false]
    rw [← ha i,← he i]
    rfl

theorem land_always (T : Walk g J H C m s) {f : States n H → Prop}
    (hf : T.always f) (p : Paths n m) : f (land T p) := by
  induction T with
  | stop => exact hf
  | node F a e ha he =>
    rw [always] at hf
    rw [land]
    split
    · exact ha _ (hf _).1 _
    · exact he _ (hf _).2 _

open SampleCompression.LeafAncestry SampleCompression.SharedCost
open scoped Classical
variable [Fintype I]

def flagged (K : Kernels n H) (w : Law I) (δ : ℝ) :
    {m : ℕ} → {s : States n H} → Fronts n H → Walk g J H C m s → Paths n m → Prop
  | _, s, P, .stop, _ => δ ≤ marked w P s
  | _, s, P, .node F a e, p =>
    δ ≤ marked w P s ∨
      (if (p 0).2 then flagged K w δ (after K P F (p 0).1 true) (a (p 0).1) (fun j => p j.succ)
       else flagged K w δ (after K P F (p 0).1 false) (e (p 0).1) (fun j => p j.succ))

theorem flag_probability (α : Law (Fin n)) (T : Walk g J H C m s) (K : Kernels n H)
    (w : Law I) (δ : ℝ) (P : Fronts n H) :
    ∑ p, (law α m).prob p * (if flagged K w δ P T p then 1 else 0) = hit K w α δ P T := by
  induction T generalizing P with
  | @stop m s => by_cases hx : δ ≤ marked w P s <;> simp [flagged,Law.total,hit,hx]
  | @node m s F a e ha he =>
    rw [hit]
    by_cases hx : δ ≤ marked w P s
    · simp [flagged,hx,Law.total]
    rw [ite_eq_right hx,path_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← ha i (after K P F i true),← he i (after K P F i false)]
    have h1 (p : Paths n m) : flagged K w δ P (.node F a e) (Fin.cons (i,true) p) ↔
        flagged K w δ (after K P F i true) (a i) p := by
      rw [flagged,or_iff_right hx,ite_eq_left (by rfl)]
      rfl
    have h2 (p : Paths n m) : flagged K w δ P (.node F a e) (Fin.cons (i,false) p) ↔
        flagged K w δ (after K P F i false) (e i) p := by
      rw [flagged,or_iff_right hx,ite_eq_right (by exact Bool.false_ne_true)]
      rfl
    simp only [h1,h2]

end SampleCompression.WalkHistory
