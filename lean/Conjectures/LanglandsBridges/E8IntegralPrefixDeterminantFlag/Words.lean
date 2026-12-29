import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Step
import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Series

noncomputable section
open scoped Classical
namespace Flag8.Lab
open EIC Matrix

variable {K : Type} [Field K] {l : Lab} {M N : Mat K} {P Q : L → K → Prop} {a b : L}

inductive Wd (l : Lab) (P : L → K → Prop) : Mat K → Prop
  | one : Wd l P 1
  | step {a : L} {t : K} {M : Mat K} :
    Rt a → P a t → Wd l P M → Wd l P (l.X a t * M)

theorem Wd.single {t : K} (ha : Rt a) (ht : P a t) : l.Wd P (l.X a t) := by
  simpa using (Wd.step ha ht (Wd.one (l:=l)))
theorem Wd.mul (h : l.Wd P M) (h' : l.Wd P N) : l.Wd P (M*N) := by
  induction h with
  | one => simpa
  | step ha ht _ ih => rw [mul_assoc]; exact .step ha ht ih

theorem Wd.mono (h : l.Wd P M) (hq : ∀ a t, Rt a → P a t → Q a t) : l.Wd Q M := by
  induction h with
  | one => exact .one
  | step ha ht _ ih => exact .step ha (hq _ _ ha ht) ih

theorem words_iff (l : Lab) (P : L → K → Prop) (M : Mat K) :
    (∃ w : List (L × K), (∀ z ∈ w, Rt z.1 ∧ P z.1 z.2) ∧
      M = (w.map (fun z => l.X z.1 z.2)).prod) ↔ l.Wd P M := by
  constructor
  · rintro ⟨w,h,rfl⟩
    induction w with
    | nil => exact .one
    | cons z w ih =>
      obtain ⟨ha,hz⟩ := h z (by simp)
      exact .step ha hz (ih (fun t ht => h t (by simp [ht])))
  · intro h
    induction h with
    | one => exact ⟨[],by simp,rfl⟩
    | @step a t N ha ht _ ih =>
      obtain ⟨w,hw,rfl⟩ := ih
      exact ⟨(a,t)::w,by simpa using And.intro (And.intro ha ht) hw,rfl⟩

theorem X_inv (l : Lab) (ha : Rt a) (t : K) : (l.X a t)⁻¹ = l.X a (-t) :=
  inv_eq_right_inv (by rw [l.X_add ha,add_neg_cancel,l.X_zero])

theorem Wd.inv (h : l.Wd P M) (hn : ∀ a t, P a t → P a (-t)) : l.Wd P M⁻¹ := by
  induction h with
  | one => simpa using (Wd.one (P:=P) (l:=l))
  | step ha ht _ ih =>
    rw [Matrix.mul_inv_rev,l.X_inv ha]
    exact ih.mul (.single ha (hn _ _ ht))

theorem Wd.mul_inv (h : l.Wd P M) : M * M⁻¹ = 1 := by
  induction h with
  | one => simp
  | step ha ht _ ih =>
    rw [Matrix.mul_inv_rev,l.X_inv ha,mul_assoc,← mul_assoc _ _ (l.X _ _),ih,
      one_mul,l.X_add ha,add_neg_cancel,l.X_zero]

theorem Wd.inv_mul (h : l.Wd P M) : M⁻¹ * M = 1 := mul_eq_one_comm.mp h.mul_inv

abbrev Roots (l : Lab) (S : L → Prop) (M : Mat K) := l.Wd (fun a _ => S a) M

variable [CharP K 3] {S : L → Prop}

theorem X_commute (l : Lab) (ha : Rt a) (hb : Rt b) (hn : b ≠ -a)
    (hs : ¬Rt (a+b)) (t u : K) :
    l.X a t * l.X b u = l.X b u * l.X a t :=
  (l.X_swap ha hb hn t u).resolve_right (fun h => hs h.1)

theorem X_move (h : l.Roots S M) (ha : Rt a)
    (hs : ∀ b, Rt b → S b → b ≠ -a ∧ (Rt (a+b) → S (a+b))) (t : K) :
    ∃ N, l.Roots S N ∧ l.X a t * M = N * l.X a t := by
  induction h with
  | one => exact ⟨1,.one,by simp⟩
  | @step b u M hb hu _ ih =>
    obtain ⟨N,hN,e⟩ := ih
    obtain ⟨hn,hc⟩ := hs b hb hu
    rw [← mul_assoc]
    rcases l.X_swap ha hb hn t u with h | ⟨hr,v,h⟩
    · exact ⟨_,.step hb hu hN,by rw [h,mul_assoc,e,mul_assoc]⟩
    · refine ⟨l.X b u * (l.X (a+b) v * N),.step hb hu (.step hr (hc hr) hN),?_⟩
      rw [h,mul_assoc,e]
      simp only [mul_assoc]

theorem extract {S' : L → Prop} (h : l.Roots S M) (ha : Rt a)
    (hS : ∀ b, Rt b → S b → b = a ∨ S' b)
    (hs : ∀ b, Rt b → S' b → b ≠ -a ∧ (Rt (a+b) → S' (a+b))) :
    ∃ (N : Mat K) (t : K), l.Roots S' N ∧ M = N * l.X a t := by
  induction h with
  | one => exact ⟨1,0,.one,by rw [l.X_zero,one_mul]⟩
  | @step b u M hb hu _ ih =>
    obtain ⟨N,t,hN,rfl⟩ := ih
    rcases hS b hb hu with rfl | h'
    · obtain ⟨M',hm,e⟩ := X_move hN ha hs u
      exact ⟨M',u+t,hm,by rw [← mul_assoc,e,mul_assoc,l.X_add ha]⟩
    · exact ⟨_,t,.step hb h' hN,(mul_assoc _ _ _).symm⟩

end Flag8.Lab
