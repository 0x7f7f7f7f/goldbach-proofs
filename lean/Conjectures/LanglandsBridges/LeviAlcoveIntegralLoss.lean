import Mathlib

set_option maxHeartbeats 1800000 in
theorem Conjectures.LanglandsBridges.LeviAlcoveIntegralLoss : (by
  classical
  exact
    ∀ g : Fin 6 → ℤ, (∀ i, 0 ≤ g i) →
      let C : (Fin 6 → ℤ) → Fin 6 → ℤ := fun x =>
        ![2 * x 0 - x 1 - x 2 - x 4, 2 * x 1 - x 0,
          2 * x 2 - x 0 - x 3, 2 * x 3 - x 2,
          2 * x 4 - x 0 - x 5, 2 * x 5 - x 4]
      let e : Fin 6 → Fin 6 → ℤ := fun i j => if i = j then 1 else 0
      let a := fun (t : ℕ) (x : Fin 6 → ℤ) => g + (t : ℤ) • e 5 - C x
      let r := fun t : ℕ => (2 * g 2 + g 3 + g 4 + 2 * g 5 + 2 * (t : ℤ)) % 3
      ∃ u : ℕ → Fin 6 → ℤ, Monotone u ∧
        ∀ t : ℕ, 0 ≤ u t ∧
          a t (u t) = (if r t = 0 then 0 else if r t = 1 then e 3 else e 5) ∧
          (∀ x : (Fin 6 → ℤ), (0 ≤ a t x ∧
            3 * a t x 0 + 2 * a t x 1 + 2 * a t x 2 + a t x 3 +
              2 * a t x 4 + a t x 5 ≤ 1) ↔ x = u t) ∧
          (∀ i : Fin 6, g i + (t : ℤ) * e 5 i - (e 3 i + e 5 i) ≤ 2 * u t i)) := by

  classical
  intro g hg C e a r
  let k := fun t : ℕ => (2*g 2 + g 3 + g 4 + 2*g 5 + 2*(t:ℤ)) / 3
  let z := fun t => g 3 - (if r t = 1 then 1 else 0)
  let y := fun t : ℕ => g 5 + (t:ℤ) - (if r t = 2 then 1 else 0)
  let u : ℕ → Fin 6 → ℤ := fun t =>
    ![6*g 0 + 3*g 1 + 4*g 2 + 2*z t + 4*g 4 + 2*y t,
      3*g 0 + 2*g 1 + 2*g 2 + z t + 2*g 4 + y t,
      4*g 0 + 2*g 1 + 2*g 2 + z t + 2*g 4 + 2*k t,
      2*g 0 + g 1 + g 2 + z t + g 4 + k t,
      4*g 0 + 2*g 1 + 2*g 2 + z t + 3*g 4 + y t + k t,
      2*g 0 + g 1 + g 4 + 2*k t]
  have h0 := hg 0
  have h1 := hg 1
  have h2 := hg 2
  have h3 := hg 3
  have h4 := hg 4
  have h5 := hg 5
  have coord (t : ℕ) (x : Fin 6 → ℤ) (i : Fin 6) :
      a t x i = g i + (t:ℤ) * e 5 i - C x i := by
    simp only [a, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
    rw [zsmul_eq_mul, Int.cast_id]
  have sol (t : ℕ) : a t (u t) = (if r t = 0 then 0 else if r t = 1 then e 3 else e 5) := by
    have hr : r t = 0 ∨ r t = 1 ∨ r t = 2 := by unfold r; omega
    rcases hr with hr|hr|hr <;> funext i <;> fin_cases i <;>
      simp [coord, C, u, e, y, z, hr, k] <;> unfold r at hr <;> omega
  refine ⟨u, ?_, ?_⟩
  · apply monotone_nat_of_le_succ
    intro t i
    have hr : (r t = 0 ∧ r (t+1) = 2) ∨ (r t = 1 ∧ r (t+1) = 0) ∨
        (r t = 2 ∧ r (t+1) = 1) := by unfold r; omega
    rcases hr with ⟨hr,hs⟩|⟨hr,hs⟩|⟨hr,hs⟩ <;> fin_cases i <;>
      simp [u, y, z, hr, hs, k] <;> unfold r at hr hs <;> omega
  intro t
  have hk : 0 ≤ k t := by unfold k; omega
  unfold k at hk
  have lower (i : Fin 6) : g i + (t : ℤ) * e 5 i - (e 3 i + e 5 i) ≤ 2 * u t i := by
    have hr : r t = 0 ∨ r t = 1 ∨ r t = 2 := by unfold r; omega
    have he : r t = 1 → 0 < g 3 ∨ 0 < g 4 ∨ 1 ≤ k t := by
      intro hr1
      by_contra! hf
      unfold r at hr1
      unfold k at hf
      have hz : g 2 + g 5 + (t:ℤ) = 0 := by omega
      omega
    rcases hr with hr|hr|hr
    · fin_cases i <;> simp [u, e, y, z, hr, k] <;> omega
    · have hr1 := he hr
      unfold k at hr1
      fin_cases i <;> simp [u, e, y, z, hr, k] <;> unfold r at hr <;> omega
    · fin_cases i <;> simp [u, e, y, z, hr, k] <;> unfold r at hr <;> omega
  refine ⟨?_, sol t, ?_, lower⟩
  · intro i
    specialize lower i
    fin_cases i <;> simp [e] at lower ⊢ <;> omega
  intro x
  constructor
  · rintro ⟨hx,hb⟩
    have a0 := hx 0
    have a1 := hx 1
    have a2 := hx 2
    have a3 := hx 3
    have a4 := hx 4
    have a5 := hx 5
    change 0 ≤ a t x 0 at a0
    change 0 ≤ a t x 1 at a1
    change 0 ≤ a t x 2 at a2
    change 0 ≤ a t x 3 at a3
    change 0 ≤ a t x 4 at a4
    change 0 ≤ a t x 5 at a5
    have hsl : a t x 0 = 0 ∧ a t x 1 = 0 ∧ a t x 2 = 0 ∧ a t x 4 = 0 ∧
        a t x 3 + a t x 5 ≤ 1 := by omega
    have hres : r t = a t x 3 + 2 * a t x 5 := by
      have hsum : 2 * a t x 2 + a t x 3 + a t x 4 + 2 * a t x 5 =
          2*g 2 + g 3 + g 4 + 2*g 5 + 2*(t:ℤ) + 3*(x 0 - x 2 - x 5) := by
        simp [coord,C,e]
        ring
      unfold r
      omega
    have heq : a t x = a t (u t) := by
      rw [sol]
      funext i
      split_ifs <;> fin_cases i <;> simp only [Fin.reduceFinMk, e, Pi.zero_apply] <;> norm_num <;> omega
    have hC : C x = C (u t) := by simpa only [a, sub_right_inj] using heq
    have e0 := congrFun hC 0
    have e1 := congrFun hC 1
    have e2 := congrFun hC 2
    have e3 := congrFun hC 3
    have e4 := congrFun hC 4
    have e5 := congrFun hC 5
    simp [C] at e0 e1 e2 e3 e4 e5
    funext i
    fin_cases i <;> simp <;> linarith only [e0,e1,e2,e3,e4,e5]
  · rintro rfl
    rw [sol]
    split_ifs <;> constructor
    all_goals first | (intro i; fin_cases i <;> norm_num [e]) | norm_num [e]
