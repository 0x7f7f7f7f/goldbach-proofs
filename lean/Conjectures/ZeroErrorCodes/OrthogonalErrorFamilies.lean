import Mathlib.Tactic

namespace PartitionCuts.Orthogonal

open Finset

noncomputable section

variable {I V J : Type} [Fintype J]

def dot (a b : J → ℝ) : ℝ := ∑ q, a q * b q

lemma dot_swap (a b : J → ℝ) : dot a b = dot b a := by
  simp [dot, mul_comm]

lemma dot_minus (a b c : J → ℝ) : dot (a - b) c = dot a c - dot b c := by
  simp only [dot, Pi.sub_apply, sub_mul, sum_sub_distrib]

lemma dot_linear (T : Finset I) (w : I → J → ℝ) (c : I → ℝ) (a : J → ℝ) :
    dot (fun q => ∑ i ∈ T, c i * w i q) a = ∑ i ∈ T, c i * dot (w i) a := by
  simp only [dot, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

lemma energy (T : Finset I) (h : J → ℝ) (w : I → J → ℝ) (c : I → ℝ)
    (hh : dot h h = 1) :
    (∑ i ∈ T, c i * dot (w i) h)^2 ≤
      ∑ i ∈ T, ∑ j ∈ T, c i * c j * dot (w i) (w j) := by
  let y := fun q => ∑ i ∈ T, c i * w i q
  have e : (dot y h)^2 ≤ dot y y := by
    have hpos : 0 ≤ ∑ q, (y q - dot y h * h q)^2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    calc
      _ ≤ (dot y h)^2 + ∑ q, (y q - dot y h * h q)^2 := le_add_of_nonneg_right hpos
      _ = dot y y := by
        have hsum (t : ℝ) : ∑ q, (y q - t * h q)^2 =
            dot y y - 2 * t * dot y h + t^2 * dot h h := by
          unfold dot
          rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun q _ => by ring
        rw [hsum, hh]
        ring
  have a : dot y h = ∑ i ∈ T, c i * dot (w i) h := dot_linear T w c h
  rw [← a]
  refine e.trans_eq ?_
  change dot (fun q => ∑ i ∈ T, c i * w i q) y = _
  rw [dot_linear]
  apply sum_congr rfl
  intro i _
  rw [dot_swap, show dot y (w i) = _ from dot_linear T w c (w i), mul_sum]
  apply sum_congr rfl
  intro j _
  rw [dot_swap (w j), mul_assoc]

variable [Fintype V]

def tensor (u : V → J → ℝ) (x : V → J) : ℝ := ∏ v, u v (x v)

theorem factor [DecidableEq V] (u w : V → J → ℝ) :
    dot (tensor u) (tensor w) = ∏ v, dot (u v) (w v) := by
  unfold dot tensor
  rw [Fintype.prod_sum (fun v q => u v q * w v q)]
  simp only [prod_mul_distrib]

theorem product_energy (T : Finset I) (h : V → J → ℝ) (u : I → V → J → ℝ)
    (c : I → ℝ) (hh : ∀ v, dot (h v) (h v) = 1) :
    (∑ i ∈ T, c i * ∏ v, dot (u i v) (h v))^2 ≤
      ∑ i ∈ T, ∑ j ∈ T, c i * c j * ∏ v, dot (u i v) (u j v) := by
  classical
  have unit : dot (tensor h) (tensor h) = 1 := by simp [factor, hh]
  simpa only [factor] using energy T (tensor h) (fun i => tensor (u i)) c unit

theorem product_bound (T : Finset I) (h : V → J → ℝ) (u : I → V → J → ℝ)
    (hh : ∀ v, dot (h v) (h v) = 1)
    (hu : ∀ i ∈ T, ∀ v, dot (u i v) (u i v) = dot (u i v) (h v))
    (sep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∃ v, dot (u i v) (u j v) = 0) :
    (∑ i ∈ T, ∏ v, dot (u i v) (h v)) ≤ 1 := by
  classical
  have e := product_energy T h u (fun _ => 1) hh
  simp only [one_mul] at e
  have diag (i) (hi : i ∈ T) :
      ∑ j ∈ T, ∏ v, dot (u i v) (u j v) = ∏ v, dot (u i v) (h v) := by
    rw [sum_eq_single_of_mem i hi]
    · exact prod_congr rfl (fun v _ => hu i hi v)
    · intro j hj hji
      obtain ⟨v,hv⟩ := sep i hi j hj (Ne.symm hji)
      exact prod_eq_zero (mem_univ v) hv
  rw [sum_congr rfl diag] at e
  nlinarith

section Branches

variable [DecidableEq V]

def piece (h u : V → J → ℝ) (E : Finset V) (v : V) : J → ℝ :=
  if v ∈ E then h v - u v else u v

def mass (p : V → ℝ) (E : Finset V) : ℝ :=
  ∏ v, if v ∈ E then 1 - p v else p v

omit [Fintype V] in
lemma piece_dot (h u : V → J → ℝ) (E : Finset V) (v : V)
    (hu : dot (u v) (u v) = dot (u v) (h v)) :
    dot (piece h u E v) (piece h u E v) = dot (piece h u E v) (h v) := by
  by_cases hv : v ∈ E
  · simp only [piece, ite_eq_left hv]
    have hz : dot (h v - u v) (u v) = 0 := by
      rw [dot_minus, dot_swap (h v), hu, sub_self]
    have right (w : J → ℝ) : dot w (h v - u v) = dot w (h v) - dot w (u v) := by
      simp only [dot, Pi.sub_apply, mul_sub, sum_sub_distrib]
    rw [right, hz, sub_zero]
  · simpa only [piece, ite_eq_right hv] using hu

lemma piece_mass (h u : V → J → ℝ) (E : Finset V)
    (hh : ∀ v, dot (h v) (h v) = 1) :
    (∏ v, dot (piece h u E v) (h v)) = mass (fun v => dot (u v) (h v)) E := by
  apply prod_congr rfl
  intro v _
  by_cases hv : v ∈ E <;> simp [piece, hv, dot_minus, hh]

omit [Fintype V] in
lemma piece_separate (h u : V → J → ℝ) (E F : Finset V) (hne : E ≠ F)
    (hu : ∀ v, dot (u v) (u v) = dot (u v) (h v)) :
    ∃ v, dot (piece h u E v) (piece h u F v) = 0 := by
  have aux (D G : Finset V) (n : ¬D ⊆ G) :
      ∃ v, dot (piece h u D v) (piece h u G v) = 0 := by
    obtain ⟨v,hd,hg⟩ := not_subset.mp n
    refine ⟨v, ?_⟩
    simp only [piece, ite_eq_left hd, ite_eq_right hg, dot_minus, hu, dot_swap (h v), sub_self]
  by_cases hef : E ⊆ F
  · obtain ⟨v,hv⟩ := aux F E (fun hfe => hne (Subset.antisymm hef hfe))
    exact ⟨v, (dot_swap _ _).trans hv⟩
  exact aux E F hef

theorem error_families (T : Finset I) (h : V → J → ℝ) (u : I → V → J → ℝ)
    (A : I → Finset (Finset V)) (hh : ∀ v, dot (h v) (h v) = 1)
    (hu : ∀ i ∈ T, ∀ v, dot (u i v) (u i v) = dot (u i v) (h v))
    (sep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ E ∈ A i, ∀ F ∈ A j,
      ∃ v, v ∉ E ∧ v ∉ F ∧ dot (u i v) (u j v) = 0) :
    (∑ i ∈ T, ∑ E ∈ A i, mass (fun v => dot (u i v) (h v)) E) ≤ 1 := by
  let w := fun x : Σ _i : I, Finset V => piece h (u x.1) x.2
  have b : ∀ x ∈ T.sigma A, ∀ v, dot (w x v) (w x v) = dot (w x v) (h v) := by
    intro x hx v
    exact piece_dot h (u x.1) x.2 v (hu x.1 (mem_sigma.mp hx).1 v)
  have c : ∀ x ∈ T.sigma A, ∀ y ∈ T.sigma A, x ≠ y → ∃ v, dot (w x v) (w y v) = 0 := by
    rintro ⟨i,E⟩ hi ⟨j,F⟩ hj hne
    obtain ⟨hit,he⟩ := mem_sigma.mp hi
    obtain ⟨hjt,hf⟩ := mem_sigma.mp hj
    by_cases hij : i = j
    · subst j
      exact piece_separate h (u i) E F (fun heq => hne (by rw [heq])) (hu i hit)
    obtain ⟨v,ve,vf,vz⟩ := sep i hit j hjt hij E he F hf
    exact ⟨v, by simpa only [w, piece, ite_eq_right ve, ite_eq_right vf] using vz⟩
  have result := product_bound (T.sigma A) h w hh b c
  rw [sum_sigma] at result
  simpa only [w, piece_mass h _ _ hh] using result

end Branches
end
end PartitionCuts.Orthogonal

theorem Conjectures.ZeroErrorCodes.OrthogonalErrorFamilies :
  (by
  classical
  exact ∀ (I V J : Type) [Fintype V] [Fintype J] [DecidableEq V]
    (T : Finset I) (h : V → J → ℝ) (u : I → V → J → ℝ) (A : I → Finset (Finset V)),
    let dot := fun a b : J → ℝ => ∑ q, a q * b q
    (∀ v, dot (h v) (h v) = 1) →
    (∀ i ∈ T, ∀ v, dot (u i v) (u i v) = dot (u i v) (h v)) →
    (∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ E ∈ A i, ∀ F ∈ A j,
        ∃ v, v ∉ E ∧ v ∉ F ∧ dot (u i v) (u j v) = 0) →
    (∑ i ∈ T, ∑ E ∈ A i, ∏ v, if v ∈ E then 1 - dot (u i v) (h v)
      else dot (u i v) (h v)) ≤ 1) := by
  intro I V J _ _ _ T h u A
  exact PartitionCuts.Orthogonal.error_families T h u A
