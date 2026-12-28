import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Deep

variable {F : Type} [Field F] (v : AddValuation F (WithTop ℝ)) {n : ℕ}
  (a : Fin n → ℝ)

private def depthA (A : Matrix (Fin n) (Fin n) F) :=
  Finset.univ.inf (fun ij : Fin n × Fin n =>
    v (A ij.1 ij.2) + ((a ij.1 - a ij.2 : ℝ) : WithTop ℝ))

private theorem depthA_iff (t : ℝ) (A : Matrix (Fin n) (Fin n) F) :
    (t : WithTop ℝ) < depthA v a A ↔ ∀ i j, (t : WithTop ℝ) <
      v (A i j) + ((a i - a j : ℝ) : WithTop ℝ) := by
  simp only [depthA, Finset.lt_inf_iff (WithTop.coe_lt_top t), Finset.mem_univ,
    forall_const, Prod.forall]

private theorem entryPlus (t r : ℝ) {x y : F}
    (hx : (t : WithTop ℝ) < v x + r) (hy : (t : WithTop ℝ) < v y + r) :
    (t : WithTop ℝ) < v (x+y) + r := by
  suffices (t : WithTop ℝ) < min (v x) (v y) + r from
    this.trans_le (add_le_add_left (v.map_add x y) _)
  rcases le_total (v x) (v y) with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

private theorem entrySum (t r : ℝ) (f : Fin n → F) (s : Finset (Fin n))
    (hf : ∀ k, (t : WithTop ℝ) < v (f k) + r) :
    (t : WithTop ℝ) < v (∑ k ∈ s, f k) + r := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s h ih =>
    rw [Finset.sum_insert h]
    exact entryPlus v t r (hf k) ih

private theorem depthPlus (t : ℝ) (A B : Matrix (Fin n) (Fin n) F)
    (hA : (t : WithTop ℝ) < depthA v a A) (hB : (t : WithTop ℝ) < depthA v a B) :
    (t : WithTop ℝ) < depthA v a (A+B) := by
  rw [depthA_iff] at *
  exact fun i j => entryPlus v t _ (hA i j) (hB i j)

private theorem depthMul (t u : ℝ) (A B : Matrix (Fin n) (Fin n) F)
    (hA : (t : WithTop ℝ) < depthA v a A) (hB : (u : WithTop ℝ) < depthA v a B) :
    ((t+u : ℝ) : WithTop ℝ) < depthA v a (A*B) := by
  rw [depthA_iff] at *
  intro i j
  rw [Matrix.mul_apply]
  apply entrySum
  intro k
  rw [v.map_mul, WithTop.coe_add]
  have h := WithTop.add_lt_add (hA i k) (hB k j)
  rw [add_add_add_comm, ← WithTop.coe_add (a i - a k) (a k - a j), sub_add_sub_cancel] at h
  exact h

private theorem depthMask (s : ℝ) (P D : Matrix (Fin n) (Fin n) F)
    (hD : (s : WithTop ℝ) < depthA v a D)
    (h : ∀ i j, P i j = 0 ∨ (P+D) i j = 0) :
    (s : WithTop ℝ) < depthA v a P := by
  rw [depthA_iff] at *
  intro i j
  rcases h i j with hij | hij
  · simp [hij]
  · rw [Matrix.add_apply] at hij
    rw [eq_neg_of_add_eq_zero_left hij, v.map_neg]
    exact hD i j

private theorem depthAbsorb (t : ℝ) (ht : 0 < t) (E P : Matrix (Fin n) (Fin n) F)
    (hE : (t : WithTop ℝ) < depthA v a E)
    (h : (∀ i j, P i j = 0 ∨ (P+E+P*E) i j = 0) ∨
      (∀ i j, P i j = 0 ∨ (P+E+E*P) i j = 0)) :
    (t : WithTop ℝ) < depthA v a P := by
  by_contra! hp
  obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp (hp.trans_lt (WithTop.coe_lt_top t)).ne
  have hP : ((s-t : ℝ) : WithTop ℝ) < depthA v a P := by
    rw [← hs, WithTop.coe_lt_coe]
    exact sub_lt_self _ ht
  have he : (s : WithTop ℝ) < depthA v a E := hs.le.trans_lt (hp.trans_lt hE)
  apply (not_lt_of_ge hs.ge)
  rcases h with h | h
  · have hpe := depthMul v a (s-t) t P E hP hE
    rw [sub_add_cancel] at hpe
    apply depthMask v a s P (E+P*E) (depthPlus v a s E _ he hpe)
    simpa only [add_assoc] using h
  · have hep := depthMul v a t (s-t) E P hE hP
    rw [add_sub_cancel] at hep
    apply depthMask v a s P (E+E*P) (depthPlus v a s E _ he hep)
    simpa only [add_assoc] using h

private theorem depthInverse (t : ℝ) (ht : 0 < t) (A : (Matrix (Fin n) (Fin n) F)ˣ)
    (hA : (t : WithTop ℝ) < depthA v a (↑A-1)) :
    (t : WithTop ℝ) < depthA v a (↑A⁻¹-1) ∧
    ((t+t : ℝ) : WithTop ℝ) < depthA v a (↑A⁻¹-1+(↑A-1)) := by
  let E : Matrix (Fin n) (Fin n) F := ↑A-1
  let P : Matrix (Fin n) (Fin n) F := ↑A⁻¹-1
  have h : P + E + P*E = 0 := by
    unfold P E
    rw [sub_mul, one_mul, mul_sub, A.inv_mul, mul_one]
    abel
  have hP := depthAbsorb v a t ht E P hA (Or.inl fun i j => Or.inr (by rw [h]; rfl))
  refine ⟨hP, depthMask v a (t+t) (P+E) (P*E) (depthMul v a t t P E hP hA) ?_⟩
  exact fun i j => Or.inr (by rw [h]; rfl)

theorem algebra : ∀ (F G : Type) [Field F] [TopologicalSpace F] [IsTopologicalRing F]
      [T2Space F] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [MeasurableSpace G] [BorelSpace G]
      (v : AddValuation F (WithTop ℝ)) (n d p e : ℕ) [Fact p.Prime]
      (ρ : G →* (Matrix (Fin n) (Fin n) F)ˣ)
      (b : Fin n → ℚ) (mu : Fin n → (Fin d → ℝ) →ₗ[ℝ] ℝ)
      (N I : Subgroup G) [MulAction N (Fin d → ℝ)]
      (C : Set (Fin d → ℝ)) (ord : (Fin d → ℚ) → Fin n → Fin n)
      (Up Levi Down : (Fin n → Fin n) → Subgroup G),
    let X := Fin d → ℝ
    let Mat := Matrix (Fin n) (Fin n) F
    let r := fun g : G => (↑(ρ g):Mat)
    let w := fun (x : X) (M : Mat) => Finset.univ.inf
      (fun ij : Fin n × Fin n => v (M ij.1 ij.2)+
        (((b ij.1:ℝ)+mu ij.1 x-((b ij.2:ℝ)+mu ij.2 x):ℝ):WithTop ℝ))
    let small := fun (m : ℕ) (x : X) => {g : G | (m:WithTop ℝ)<w x (r g-1)}
    (∀ x (t : ℝ) (A B : Mat), (t:WithTop ℝ)<w x A → (t:WithTop ℝ)<w x B →
      (t:WithTop ℝ)<w x (A+B)) ∧
    (∀ x (t u : ℝ) (A B : Mat), (t:WithTop ℝ)<w x A → (u:WithTop ℝ)<w x B →
      ((t+u:ℝ):WithTop ℝ)<w x (A*B)) ∧
    (∀ x (t : ℝ), 0<t → ∀ A : Matˣ, (t:WithTop ℝ)<w x ((A:Mat)-1) →
      (t:WithTop ℝ)<w x ((↑A⁻¹:Mat)-1) ∧
      ((t+t:ℝ):WithTop ℝ)<w x ((↑A⁻¹:Mat)-1+((A:Mat)-1))) ∧
    (∀ x (t : ℝ), 0<t → ∀ E P : Mat, (t:WithTop ℝ)<w x E →
      ((∀ i j, P i j = 0 ∨ (P+E+P*E) i j = 0) ∨
        (∀ i j, P i j = 0 ∨ (P+E+E*P) i j = 0)) → (t:WithTop ℝ)<w x P) := by
  intro F G _ _ _ _ _ _ _ _ _ _ v n d p e _ ρ b mu N I _ C ord Up Levi Down
  let a := fun (x : Fin d → ℝ) (i : Fin n) => (b i : ℝ) + mu i x
  exact ⟨fun x => depthPlus v (a x), fun x => depthMul v (a x),
    fun x => depthInverse v (a x), fun x => depthAbsorb v (a x)⟩

end Deep
