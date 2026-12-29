import Mathlib
noncomputable section
open Finsupp
namespace SqAff
open scoped Classical

variable {n : ℕ} {k : Type*} [Field k]
variable (A : Matrix (Fin n) (Fin n) k) (b : Fin n → k) (d : Finset (Fin n) → k)
private abbrev E (n : ℕ) := Fin n →₀ ℕ

private def wt (u : E n) := ∑ i, u i

private lemma inc (u : E n) (i : Fin n) (m : ℕ) :
    wt (u + single i m) = wt u + m := by
  simp [wt, Finset.sum_add_distrib, Finsupp.single_apply]


private def nf (u : E n) : k :=
  if h : ∃ w : E n × Fin n, u = w.1 + single w.2 2 then
    b h.choose.2 * nf h.choose.1 +
      ∑ j, A h.choose.2 j * nf (h.choose.1 + single j 1)
  else d u.support
termination_by wt u
decreasing_by
  all_goals
    have he := congrArg wt h.choose_spec
    simp only [inc] at he ⊢
    omega

private def go (r : E n → k) (i : Fin n) (u : E n) :=
  b i * r u + ∑ j, A i j * r (u + single j 1)

private lemma exchange (r : E n → k) (i j : Fin n) (u : E n) :
    go A b (go A b r i) j u = go A b (go A b r j) i u := by
  unfold go
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have e :
      (∑ x, ∑ y, A j x * (A i y * r (u + single x 1 + single y 1))) =
        ∑ y, ∑ x, A i y * (A j x * r (u + single y 1 + single x 1)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
      rw [add_right_comm u, mul_left_comm]
  rw [e]
  simp_rw [show ∀ x y : Fin n, ∀ z : k, ∀ w : Fin n, A x y * (b w * z) = b w * (A x y * z) from
    fun _ _ _ _ => mul_left_comm ..]
  ring

private lemma joint {u v : E n} {i j : Fin n} (h : u + single i 2 = v + single j 2)
    (hne : i ≠ j) : ∃ z, u = z + single j 2 ∧ v = z + single i 2 := by
  have hl : single j 2 ≤ u := by
    have ht := DFunLike.congr_fun h j
    simp [hne] at ht
    exact single_le_iff.mpr (by omega)
  obtain ⟨t,rfl⟩ := exists_add_of_le hl
  exact ⟨t,add_comm ..,add_right_cancel (show v + single j 2 = _ by rw [← h]; ac_rfl)⟩

private lemma normal (u : E n) (i : Fin n) :
    nf A b d (u + single i 2) = go A b (nf A b d) i u := by
  have H : ∃ w : E n × Fin n, u + single i 2 = w.1 + single w.2 2 := ⟨(u,i),rfl⟩
  rw [nf, dite_eq_left H]
  change go A b (nf A b d) H.choose.2 H.choose.1 = _
  generalize heq : H.choose = p
  have h := H.choose_spec
  rw [heq] at h
  obtain ⟨v,j⟩ := p
  change u + single i 2 = v + single j 2 at h
  change go A b (nf A b d) j v = _
  by_cases hij : i = j
  · subst j
    rw [add_right_cancel h]
  obtain ⟨t, rfl, rfl⟩ := joint h hij
  have left (i j : Fin n) :
      go A b (nf A b d) j (t + single i 2) =
        go A b (go A b (nf A b d) i) j t := by
    unfold go
    rw [normal t i]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by
      rw [add_right_comm t, normal (t+single x 1) i]
      rfl
  rw [left i j,left j i,exchange]
termination_by wt u
decreasing_by all_goals subst_vars; simp [inc]

theorem reductions (A : Matrix (Fin n) (Fin n) k) (b : Fin n → k) : ∀ d : Finset (Fin n) → k, ∃ r : (Fin n →₀ ℕ) → k,
      (∀ u, (∀ i, u i ≤ 1) → r u = d u.support) ∧
      ∀ u i, r (u + Finsupp.single i 2) = b i * r u + ∑ j, A i j * r (u + Finsupp.single j 1) := by
  intro d
  refine ⟨nf A b d, ?_, normal A b d⟩
  intro u hu
  rw [nf,dite_eq_right]
  rintro ⟨⟨v,i⟩,rfl⟩
  have h := hu i
  simp at h

end SqAff
