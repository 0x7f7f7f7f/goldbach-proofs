import Mathlib

namespace BX

private theorem ent_half (H : Finset (Finset ℕ)) (U : Finset ℕ) (f : Finset ℕ → Finset ℕ)
    (hh : H.Nonempty) (hf : ∀ X ∈ H, f X ⊆ U)
    (p : Finset ℕ → Prop) [DecidablePred p]
    (hp : 2 * (H.filter p).card = H.card)
    (he : ∀ X ∈ H, ∀ Z ∈ H, f Z = f X ↔ (p Z ↔ p X)) :
    let w := fun V : Finset ℕ => ((H.filter fun X => f X = V).card : ℝ) / H.card
    ∑ V ∈ U.powerset, -(w V * Real.log (w V)) = Real.log 2 := by
  intro w
  have hpos : (H.card : ℝ) ≠ 0 := by exact_mod_cast hh.card_pos.ne'
  have hw (X) (hX : X ∈ H) : w (f X) = (1 / 2 : ℝ) := by
    have hc : 2 * (H.filter fun Z => f Z = f X).card = H.card := by
      by_cases h : p X
      · have e : (H.filter fun Z => f Z = f X) = H.filter p :=
          Finset.filter_congr fun Z hZ => by simp only [he X hX Z hZ, h, iff_true]
        rw [e, hp]
      · have e : (H.filter fun Z => f Z = f X) = H.filter (fun Z => ¬ p Z) :=
          Finset.filter_congr fun Z hZ => by simp only [he X hX Z hZ, h, iff_false]
        rw [e]
        have := Finset.card_filter_add_card_filter_not (s := H) p
        omega
    dsimp only [w]
    rw [div_eq_div_iff hpos (by norm_num : (2 : ℝ) ≠ 0), one_mul, mul_comm]
    exact_mod_cast hc
  have hm : ∀ X ∈ H, f X ∈ U.powerset :=
    fun X hX => Finset.mem_powerset.mpr (hf X hX)
  calc
    _ = ∑ V ∈ U.powerset, ∑ _X ∈ H.filter (fun X => f X = V),
          Real.log 2 / (H.card : ℝ) := by
      refine Finset.sum_congr rfl fun V _ => ?_
      by_cases h : (H.filter fun X => f X = V).Nonempty
      · obtain ⟨X, hX⟩ := h
        obtain ⟨hx, rfl⟩ := Finset.mem_filter.mp hX
        rw [Finset.sum_const, nsmul_eq_mul, show Real.log (w (f X)) = -Real.log 2 by
          rw [hw X hx, Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]]
        dsimp only [w]
        ring
      · rw [Finset.not_nonempty_iff_eq_empty] at h
        simp [w, h]
    _ = ∑ _X ∈ H, Real.log 2 / (H.card : ℝ) :=
      Finset.sum_fiberwise_of_maps_to hm _
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hpos]

theorem entropy (H : Finset (Finset ℕ)) (T : Finset ℕ) (Y : Finset ℕ → ℕ → ℕ)
    (hc : T.card = 2) (hh : H.Nonempty)
    (hb : ∀ X ∈ H, ∀ q ∈ T, Y X q < 2)
    (hm : ∀ q ∈ T, 2*(H.filter fun X => Y X q = 1).card = H.card)
    (v : ℕ) (hv : ∀ X ∈ H, (∑ q ∈ T, Y X q) % 2 = v) :
    let ent := fun U : Finset ℕ =>
      let w := fun V : Finset ℕ => ((H.filter fun X => U.filter (fun q => Y X q = 1) = V).card : ℝ) / H.card
      ∑ V ∈ U.powerset, -(w V * Real.log (w V))
    (∑ q ∈ T, ent {q}) - ent T = Real.log 2 := by
  intro ent
  have aux (U : Finset ℕ) (q : ℕ) (hq : q ∈ U) (hqt : q ∈ T)
      (hd : ∀ X ∈ H, ∀ Z ∈ H, (Y Z q = 1 ↔ Y X q = 1) →
        ∀ i ∈ U, (Y Z i = 1 ↔ Y X i = 1)) : ent U = Real.log 2 := by
    apply ent_half H U (fun X => U.filter fun i => Y X i = 1) hh
      (fun _ _ => Finset.filter_subset _ _) (fun X => Y X q = 1) (hm q hqt)
    intro X hX Z hZ
    constructor
    · intro h
      have he := Finset.ext_iff.mp h q
      simpa only [Finset.mem_filter, hq, true_and] using he
    · exact fun h => Finset.filter_congr (hd X hX Z hZ h)
  have hs (q : ℕ) (hq : q ∈ T) : ent {q} = Real.log 2 := by
    apply aux {q} q (by simp) hq
    intro X _ Z _ h i hi
    rwa [Finset.mem_singleton.mp hi]
  have ht : ent T = Real.log 2 := by
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
    apply aux _ a (by simp) (by simp)
    intro X hX Z hZ h i hi
    have hx := hv X hX
    have hz := hv Z hZ
    rw [Finset.sum_pair hab] at hx hz
    have hxa := hb X hX a (by simp)
    have hxb := hb X hX b (by simp)
    have hza := hb Z hZ a (by simp)
    have hzb := hb Z hZ b (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> omega
  rw [Finset.sum_congr rfl hs, ht, Finset.sum_const, hc, two_smul]
  abel

end BX
