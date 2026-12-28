import Mathlib

-- Reused from the verified Jordan flags proof by allezgavin (GPT-6.3-Astra, Codex).
open Finset
open scoped Classical
noncomputable section
namespace RayJFlag
variable {F : Type*} [Field F] {a : ℕ}

def weightNorm (w : Fin a → ℤ) : ℝ :=
  ∑ n : Fin a, (n.val:ℝ)^2 * (univ.filter (fun i => w i = (n.val:ℤ))).card

private theorem term (x : ℤ) (hx : x.natAbs < a) (y : ℝ) :
    (∑ n : Fin a, (n.val:ℝ) * ((if x = (n.val:ℤ) then y else 0) -
                                (if x = -(n.val:ℤ) then y else 0))) = y * x := by
  let n : Fin a := ⟨x.natAbs,hx⟩
  rw [sum_eq_single n]
  · by_cases hp : 0 < x
    · have he : (n.val:ℤ) = x := by dsimp [n]; omega
      rw [ite_eq_left he.symm, ite_eq_right (show x ≠ -(n.val:ℤ) by omega), sub_zero, mul_comm]
      exact congrArg (y * ·) (by exact_mod_cast he)
    by_cases hn : x < 0
    · have he : x = -(n.val:ℤ) := by dsimp [n]; omega
      rw [ite_eq_right (show x ≠ (n.val:ℤ) by omega), ite_eq_left he, he]
      push_cast
      ring
    simp [n, show x = 0 by omega]
  · intro j _ hj
    have h : j.val ≠ x.natAbs := fun e => hj (Fin.ext e)
    simp [show x ≠ (j.val:ℤ) by omega,show x ≠ -(j.val:ℤ) by omega]
  · simp

theorem total (w t : Fin a → ℤ) (δ : ℤ) (hw : ∀ i, (w i).natAbs < a)
    (hb : ∀ s : ℕ, 0 < s →
      (δ:ℝ) * s * ((Finset.univ.filter fun i => w i = (s:ℤ)).card : ℝ) ≤
      (∑ i : Fin a with w i = (s:ℤ), (t i : ℝ)) - (∑ i : Fin a with w i = -(s:ℤ), (t i : ℝ))) :
    (δ:ℝ) * weightNorm w ≤ ∑ i, (t i : ℝ) * w i := by
  unfold weightNorm
  rw [Finset.mul_sum]
  conv_rhs =>
    arg 2; ext i
    rw [← term (w i) (hw i) (t i)]
  rw [Finset.sum_comm]
  apply sum_le_sum
  intro n _
  rw [← Finset.mul_sum, sum_sub_distrib, ← sum_filter, ← sum_filter]
  rcases Nat.eq_zero_or_pos n.val with h|h
  · simp [h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb n.val h) (Nat.cast_nonneg n.val))
  exact le_of_eq (by ring)

theorem double_sum (w t : Fin a → ℤ) (hw : (∑ i, w i) = 0) :
    (∑ i,∑ l, ((t i:ℝ)-t l)*((w i:ℝ)-w l)) =
      2*a*(∑ i,(t i:ℝ)*w i) := by
  have h : (∑ i, (w i:ℝ)) = 0 := by exact_mod_cast hw
  simp only [sub_mul, mul_sub, sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_zero]
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

open Filter in
theorem diverge (E : Matrix (Fin a) (Fin a) F) (lam : ℕ → Fin a → ℤ) (δ : ℕ → ℤ)
    (hd : ∀ j, ∃ i l, E i l ≠ 0 ∧ δ j = lam j i - lam j l)
    (ht : ∀ i l, E i l ≠ 0 → Tendsto (fun j => lam j i - lam j l) atTop atTop) :
    Tendsto δ atTop atTop := by
  refine tendsto_atTop.mpr fun B => ?_
  have h : ∀ᶠ j in atTop, ∀ i l, E i l ≠ 0 → B ≤ lam j i - lam j l := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun l => ?_
    by_cases e : E i l ≠ 0
    · exact (tendsto_atTop.mp (ht i l e) B).mono fun j hj _ => hj
    · simp [e]
  filter_upwards [h] with j hj
  obtain ⟨i,l,he,e⟩ := hd j
  exact e ▸ hj i l he

theorem dims {r : ℕ} (len : Fin r → ℕ) (e : (Σ c : Fin r, Fin (len c)) ≃ Fin a)
    (b : Module.Basis (Fin a) F (Fin a → F)) (E : Matrix (Fin a) (Fin a) F)
    (he : E ≠ 0)
    (h : ∀ (c : Fin r) (k : Fin (len c)), E.mulVec (b (e ⟨c,k⟩)) =
      if h : k.val+1 < len c then b (e ⟨c,⟨k.val+1,h⟩⟩) else 0) :
    let w := fun i : Fin a => (1:ℤ) - (len (e.symm i).1:ℤ) + 2*(e.symm i).2.val
    (∀ i, (w i).natAbs < a) ∧ 0 < weightNorm w := by
  intro w
  have le (c : Fin r) : len c ≤ a := by
    have hl := Fintype.card_le_of_injective (fun j : Fin (len c) => e ⟨c,j⟩)
      (by intro i j hij; simpa using e.injective hij)
    simpa using hl
  constructor
  · intro i
    have := le (e.symm i).1
    have hi := (e.symm i).2.isLt
    unfold w
    omega
  have big : ∃ c, 2 ≤ len c := by
    by_contra! hm
    apply he
    have ez : E.mulVecLin = 0 := by
      apply b.ext
      intro i
      obtain ⟨⟨c,j⟩,rfl⟩ := e.surjective i
      have hj := hm c
      change E.mulVec (b (e ⟨c,j⟩)) = 0
      rw [h, dite_eq_right (by omega)]
    exact Matrix.ext_of_mulVec_single fun i => by
      change E.mulVecLin (Pi.single i 1) = _
      rw [ez]; simp
  obtain ⟨c,hc⟩ := big
  let j : Fin a := ⟨len c-1,by have := le c;omega⟩
  refine sum_pos' (fun _ _ => by positivity) ⟨j,mem_univ _,?_⟩
  have hj : 0 < j.val := by dsimp [j]; omega
  have hcard : 0 < (univ.filter (fun i => w i = (j.val:ℤ))).card := by
    refine card_pos.mpr ⟨e ⟨c, ⟨len c-1,by omega⟩⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    unfold w
    rw [e.symm_apply_apply]
    change 1 - (len c : ℤ) + 2 * ((len c - 1 : ℕ) : ℤ) = ((len c - 1 : ℕ) : ℤ)
    omega
  positivity
end RayJFlag
