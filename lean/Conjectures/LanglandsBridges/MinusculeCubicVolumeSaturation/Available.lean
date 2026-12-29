import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Simple

noncomputable section
open scoped Classical
namespace MCV

-- Codes below 27 store a completing third weight for distinct nonadjacent pairs.
-- A root difference has code 24 + 6d + i, with positive depth d and reflection index i.
-- The kernel checks that each step reaches a simple root or decreases the depth.
private def pairCode : I → I → ℕ :=
  ![![0, 35, 40, 42, 49, 50, 56, 57, 60, 63, 69, 70, 74, 76, 26, 82, 25, 84, 24, 91, 23, 22, 21, 20, 18, 16, 14],
    ![41, 0, 34, 36, 43, 44, 50, 51, 54, 57, 63, 26, 68, 25, 70, 24, 76, 23, 82, 22, 84, 91, 19, 17, 15, 13, 11],
    ![46, 40, 0, 30, 37, 38, 44, 45, 26, 51, 25, 54, 24, 60, 65, 68, 71, 21, 77, 20, 19, 17, 84, 91, 12, 10, 8],
    ![48, 42, 36, 0, 31, 32, 26, 39, 43, 25, 51, 52, 23, 58, 59, 21, 65, 68, 19, 18, 77, 15, 82, 12, 91, 9, 6],
    ![55, 49, 43, 37, 0, 26, 32, 25, 36, 39, 45, 46, 22, 52, 53, 20, 59, 18, 17, 68, 15, 77, 12, 82, 84, 7, 5],
    ![56, 50, 44, 38, 26, 0, 31, 33, 36, 24, 23, 46, 51, 21, 53, 58, 19, 60, 65, 16, 71, 13, 76, 10, 9, 91, 4],
    ![62, 56, 50, 26, 38, 37, 0, 24, 30, 33, 22, 40, 42, 20, 47, 52, 17, 16, 59, 60, 13, 71, 10, 76, 7, 84, 3],
    ![63, 57, 51, 45, 25, 39, 24, 0, 23, 31, 36, 21, 44, 46, 19, 52, 53, 54, 59, 14, 65, 11, 70, 8, 6, 4, 91],
    ![66, 60, 26, 49, 42, 42, 36, 23, 0, 22, 33, 34, 38, 18, 41, 16, 15, 52, 13, 58, 59, 65, 9, 7, 76, 82, 2],
    ![69, 63, 57, 25, 45, 24, 39, 37, 22, 0, 30, 20, 38, 40, 17, 46, 47, 14, 53, 54, 11, 65, 8, 70, 5, 3, 84],
    ![75, 69, 25, 57, 51, 23, 22, 42, 39, 36, 0, 18, 32, 34, 15, 14, 41, 44, 11, 50, 53, 59, 6, 5, 70, 2, 82],
    ![76, 26, 60, 58, 52, 52, 46, 21, 40, 20, 18, 0, 16, 33, 35, 38, 12, 42, 10, 49, 9, 7, 59, 65, 71, 77, 1],
    ![80, 74, 24, 23, 22, 57, 48, 50, 44, 44, 38, 16, 0, 14, 13, 34, 11, 36, 41, 43, 47, 53, 4, 3, 2, 70, 76],
    ![82, 25, 66, 64, 58, 21, 20, 52, 18, 46, 40, 39, 14, 0, 12, 32, 35, 36, 8, 43, 6, 5, 53, 59, 65, 1, 74],
    ![26, 76, 71, 65, 59, 59, 53, 19, 47, 17, 15, 41, 13, 12, 0, 10, 33, 9, 38, 7, 42, 49, 52, 58, 60, 68, 0],
    ![88, 24, 74, 21, 20, 64, 58, 58, 16, 52, 14, 44, 40, 38, 10, 0, 8, 30, 35, 37, 4, 3, 42, 49, 1, 60, 69],
    ![25, 82, 77, 71, 65, 19, 17, 59, 15, 53, 47, 12, 11, 41, 39, 8, 0, 6, 32, 5, 36, 43, 46, 52, 54, 0, 68],
    ![90, 23, 21, 74, 18, 66, 16, 60, 58, 14, 50, 48, 42, 42, 9, 36, 6, 0, 4, 31, 35, 2, 40, 1, 49, 56, 63],
    ![24, 88, 83, 19, 17, 71, 65, 65, 13, 59, 11, 10, 47, 8, 44, 41, 38, 4, 0, 3, 30, 37, 40, 46, 0, 54, 63],
    ![97, 22, 20, 18, 74, 16, 66, 14, 64, 60, 56, 55, 49, 49, 7, 43, 5, 37, 3, 0, 2, 35, 1, 40, 42, 50, 57],
    ![23, 90, 19, 83, 15, 77, 13, 71, 65, 11, 59, 9, 53, 6, 48, 4, 42, 41, 36, 2, 0, 31, 34, 0, 43, 50, 57],
    ![22, 97, 17, 15, 83, 13, 77, 11, 71, 71, 65, 7, 59, 5, 55, 3, 49, 2, 43, 41, 37, 0, 0, 34, 36, 44, 51],
    ![21, 19, 90, 88, 12, 82, 10, 76, 9, 8, 6, 65, 4, 59, 58, 48, 52, 46, 46, 1, 40, 0, 0, 31, 36, 44, 51],
    ![20, 17, 97, 12, 88, 10, 82, 8, 7, 76, 5, 71, 3, 65, 64, 55, 58, 1, 52, 46, 0, 40, 37, 0, 30, 38, 45],
    ![18, 15, 12, 97, 90, 9, 7, 6, 82, 5, 76, 77, 2, 71, 66, 1, 60, 55, 0, 48, 49, 42, 42, 36, 0, 32, 39],
    ![16, 13, 10, 9, 7, 97, 90, 4, 88, 3, 2, 83, 76, 1, 74, 66, 0, 62, 60, 56, 56, 50, 50, 44, 38, 0, 33],
    ![14, 11, 8, 6, 5, 4, 3, 97, 2, 90, 88, 1, 82, 80, 0, 75, 74, 69, 69, 63, 63, 57, 57, 51, 45, 39, 0]]

private def pairDepth (p q : I) := (pairCode p q - 24) / 6

private def direction (p q : I) : J := Fin.ofNat 6 (pairCode p q)

private theorem checkPairs : ∀ p q : I,
    (0 < pairDepth p q ∨ p = q ∨ tri p q (Fin.ofNat 27 (pairCode p q))) ∧
    (0 < pairDepth p q →
      let i := direction p q
      (∀ j, wt p j - wt q j = Ctn i j) ∨
      (0 < pairDepth (Geo.refl i p) (Geo.refl i q) ∧
        pairDepth (Geo.refl i p) (Geo.refl i q) < pairDepth p q)) := by
  decide +kernel

private theorem pair_induction (P : I → I → Prop)
    (base : ∀ p q i, (∀ j, wt p j - wt q j = Ctn i j) → P p q)
    (step : ∀ p q i, P (Geo.refl i p) (Geo.refl i q) → P p q)
    (p q : I) (h : Adj p q) : P p q := by
  have start : 0 < pairDepth p q := by
    rcases (checkPairs p q).1 with hp | he | ht
    · exact hp
    · exact False.elim (h.1 he)
    · exact False.elim (h.2 _ ht)
  suffices ∀ n : ℕ, ∀ r s, 0 < pairDepth r s → pairDepth r s ≤ n → P r s from
    this _ p q start le_rfl
  intro n
  induction n with
  | zero =>
    intro r s hr hs
    omega
  | succ n ih =>
    intro r s hr hs
    rcases (checkPairs r s).2 hr with hb | ⟨h₁, h₂⟩
    · exact base r s _ hb
    · exact step r s _ (ih _ _ h₁ (by omega))

variable {K : Type} [Field K] {G : Subgroup (AutV K)} {p q : I}

private def Moves (G : Subgroup (AutV K)) (p q : I) : Prop :=
  ∀ t : K, ∃ g ∈ G,
    (∀ v : V K, g v p = v p + t * v q) ∧
    ∀ (r : I) (v : V K), (∀ s : I, Shift r s p q → v s = 0) → g v r = v r

private theorem moves_simple (i : J) (hp : ∀ j, wt p j - wt q j = Ctn i j)
    (hg : ∀ t : K, ∃ g ∈ G, ∀ v, g v = (1 + t • op K wt i 1).mulVec v) :
    Moves G p q := by
  have entry (r s : I) : op K wt i 1 r s = if Shift r s p q then 1 else 0 := by
    unfold op Shift
    rw [Matrix.of_apply]
    apply if_congr _ rfl rfl
    apply forall_congr'
    intro j
    rw [hp j, one_mul]
    omega
  have unique (s : I) : Shift p s p q ↔ s = q := by
    refine ⟨fun h => Geo.wt_injective ?_, ?_⟩
    · funext j
      have h' := h j
      omega
    · rintro rfl
      exact fun _ => rfl
  intro t
  obtain ⟨g, hmem, h⟩ := hg t
  have he (r : I) (v : V K) : g v r = v r + t * ((op K wt i 1).mulVec v r) := by
    rw [h, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    rfl
  refine ⟨g, hmem, fun v => ?_, fun r v hv => ?_⟩
  · simp [he, Matrix.mulVec, dotProduct, entry, unique, ite_mul]
  · have hz : (op K wt i 1).mulVec v r = 0 := by
      unfold Matrix.mulVec dotProduct
      refine Finset.sum_eq_zero fun s _ => ?_
      simp only [entry]
      split
      next hs => rw [hv s hs, mul_zero]
      next => rw [zero_mul]
    rw [he, hz, mul_zero, add_zero]

private theorem shift_refl (i : J) {r s : I} (h : Shift r s p q) :
    Shift (Geo.refl i r) (Geo.refl i s) (Geo.refl i p) (Geo.refl i q) := by
  intro j
  simp only [Geo.refl_wt]
  linear_combination h j - Ctn i j * h i

private theorem monomial_row (i : J) (w : AutV K) (c : I → K)
    (he : ∀ s, w (e K s) = c s • e K (Geo.refl i s)) (v : V K) (r : I) :
    w v (Geo.refl i r) = c r * v r := by
  have hsum : ∑ s, v s • e K s = v := by
    funext s
    simp [e, Pi.single_apply]
  calc
    w v (Geo.refl i r) = w (∑ s, v s • e K s) (Geo.refl i r) := by rw [hsum]
    _ = _ := by
      rw [map_sum, Finset.sum_apply, Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
      · rw [map_smul, he]
        simp [e, mul_comm]
      · intro s _ hsr
        have hn : Geo.refl i r ≠ Geo.refl i s := (Geo.reflEquiv i).injective.ne hsr.symm
        rw [map_smul, he]
        simp [e, Pi.single_eq_of_ne hn]

private theorem moves_refl (i : J) (w : AutV K) (hw : w ∈ G)
    (c : I → K) (hc : ∀ r, c r ≠ 0)
    (he : ∀ s, w (e K s) = c s • e K (Geo.refl i s))
    (hm : Moves G (Geo.refl i p) (Geo.refl i q)) : Moves G p q := by
  intro t
  obtain ⟨g, hg, hrow, hrest⟩ := hm (c p * t / c q)
  have h := monomial_row i w c he
  have hconj (v : V K) (r : I) :
      c r * (w⁻¹ * g * w) v r = g (w v) (Geo.refl i r) := by
    rw [← h]
    change w (w.symm (g (w v))) _ = _
    rw [LinearEquiv.apply_symm_apply]
  refine ⟨w⁻¹ * g * w, G.mul_mem (G.mul_mem (G.inv_mem hw) hg) hw, ?_, ?_⟩
  · intro v
    apply mul_left_cancel₀ (hc p)
    rw [hconj, hrow, h, h, mul_add, ← mul_assoc, div_mul_cancel₀ _ (hc q), mul_assoc]
  · intro r v hv
    apply mul_left_cancel₀ (hc r)
    rw [hconj, hrest (Geo.refl i r) (w v), h]
    intro s hs
    have hs' := shift_refl i hs
    simp only [Geo.refl_invol] at hs'
    have hv' := h v (Geo.refl i s)
    rwa [Geo.refl_invol, hv _ hs', mul_zero] at hv'

theorem available_of_simple (h : Geo.Simple G) : Available G := by
  intro p q hq
  apply pair_induction (Moves G) _ _ p q hq
  · intro r s i hp
    apply moves_simple i hp
    intro t
    exact ⟨_, h i 1 (Or.inl rfl) t, Geo.root_apply i 1 (Or.inl rfl) t⟩
  · intro r s i hm
    let c := fun t => if wt t i = 1 then (-1 : K) else 1
    have hc (t : I) : c t ≠ 0 := by
      unfold c
      split <;> simp
    have he (t : I) : Geo.weyl i (1 : K) (e K t) = c t • e K (Geo.refl i t) := by
      simpa [c] using Geo.weyl_e i (one_ne_zero : (1 : K) ≠ 0) t
    exact moves_refl i _ (Geo.weyl_mem h i 1) c hc he hm

end MCV
