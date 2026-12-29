import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.SpinLines
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.GeoCert
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Form

noncomputable section
open scoped Classical
namespace MCV.Geo

variable {K : Type} [Field K] {c : Cub K} {g : AutV K}

private theorem tri_flip {i j k : I} (ht : tri i j k) : tri i k j := by
  intro s
  rw [add_right_comm]
  exact ht s

-- When the second vector has just one nonzero Y coordinate, testing against
-- the corresponding partner in X extracts a single matrix entry.
private theorem spin_extract (hc : Cubic c) {v w : V K} {j p : I} {s : Y}
    (hv : ∀ b, v (y b) = 0) (hw : ∀ b, w (y b) ≠ 0 ↔ b = s)
    (hp : X p) (ht : tri j p (y s)) :
    form c v w (e K p) = c ![j,y s,p] * v j * w (y s) := by
  have only (r q : I) (hne : c ![r,q,p] * v r * w q ≠ 0) : r = j ∧ q = y s := by
    have htr := (hc.1 r q p).mp (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
    have hr : X r := by
      constructor
      · rintro rfl
        obtain ⟨b, _, rfl⟩ := (tri_zero q p).mp htr
        exact hp.2 (bar b) rfl
      · rintro b rfl
        exact (right_ne_zero_of_mul (left_ne_zero_of_mul hne)) (hv b)
    obtain ⟨b, rfl⟩ := x_tri_x hr hp htr
    obtain rfl := (hw b).mp (right_ne_zero_of_mul hne)
    exact ⟨tri_left_unique htr (tri_flip ht), rfl⟩
  rw [form_last, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · refine Finset.sum_eq_single_of_mem (y s) (Finset.mem_univ _) ?_
    intro q _ hq
    exact by_contradiction fun hn => hq (only j q hn).2
  · intro r _ hr
    exact Finset.sum_eq_zero fun q _ => by_contradiction fun hn => hr (only r q hn).1

-- A nonzero entry of the X block carries the kernel of each restricted
-- bilinear form into the kernel belonging to the image Y coordinate.
private theorem spin_transfer (hc : Cubic c) (h : Stab c g)
    (hu : ∀ i, X i → ∀ j, g (e K i) (y j) = 0)
    {i j : I} (hi : X i) (hn : g (e K i) j ≠ 0) (b s : Y)
    (hw : ∀ r, g (e K (y b)) (y r) ≠ 0 ↔ r = s)
    (hs : ∃ p, X p ∧ tri j p (y s)) : ∃ q, X q ∧ tri i q (y b) := by
  obtain ⟨p, hp, ht⟩ := hs
  have he := h (e K i) (e K (y b)) (g.symm (e K p))
  rw [g.apply_symm_apply, spin_extract hc (hu i hi) hw hp ht, form_two] at he
  have hnz := mul_ne_zero (mul_ne_zero ((hc.1 _ _ _).mpr (tri_flip ht)) hn)
    ((hw s).mpr rfl)
  rw [he] at hnz
  obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  have htq := tri_flip ((hc.1 _ _ _).mp (left_ne_zero_of_mul hq))
  exact ⟨q, x_tri_y hi htq, htq⟩

private theorem spin_nonzero (hu : ∀ i, X i → ∀ j, g (e K i) (y j) = 0) :
    ∃ i, X i ∧ ∃ j, X j ∧ g (e K i) j ≠ 0 := by
  by_contra! h
  have hz (i : I) (hi : X i) (k : I) (hk : k ≠ 0) : g (e K i) k = 0 := by
    by_cases ht : X k
    · exact h i hi k ht
    obtain ⟨b, hb⟩ := not_forall.mp (fun H => ht ⟨hk, H⟩)
    rw [not_ne_iff.mp hb]
    exact hu i hi b
  have h1 : X 1 := by decide +kernel
  have h2 : X 2 := by decide +kernel
  have hl : g (e K 2) 0 • e K 1 = g (e K 1) 0 • e K 2 := by
    apply g.injective
    rw [map_smul, map_smul]
    funext k
    by_cases hk : k = 0
    · simp [hk, mul_comm]
    · simp [hz 1 h1 k hk, hz 2 h2 k hk]
  have h0 : g (e K 2) 0 = 0 := by simpa [e] using congrFun hl 1
  have he : g (e K 2) = g 0 := by
    rw [map_zero]
    funext k
    by_cases hk : k = 0
    · exact hk.symm ▸ h0
    · exact hz 2 h2 k hk
  have hbad := congrFun (g.injective he) 2
  simp [e] at hbad

theorem spin (hc : Cubic c) (h : Stab c g)
    (hu : ∀ i, X i → ∀ j, g (e K i) (y j) = 0)
    (hm : (∀ j i, g (e K (y j)) (y i) ≠ 0 ↔ i = j) ∨
      (∀ j i, g (e K (y j)) (y i) ≠ 0 ↔ i = tailSwap j)) :
    (∀ j i, g (e K (y j)) (y i) ≠ 0 ↔ i = j) ∧
      ∀ i, X i → ∀ k, X k → k ≠ i → g (e K i) k = 0 := by
  have hd : ∀ i, X i → ∀ k, X k → k ≠ i → g (e K i) k = 0 := by
    intro i hi k hk hki
    by_contra hn
    apply hki
    apply x_separate hi hk
    intro b hb
    apply spin_transfer hc h hu hi hn b b
    rcases hm with hm | hm
    · exact hm b
    · simpa [tailSwap, hb] using hm b
  refine ⟨?_, hd⟩
  rcases hm with hm | hm
  · exact hm
  obtain ⟨i, hi, k, hk, hn⟩ := spin_nonzero hu
  have hki : k = i := not_ne_iff.mp (fun hki => hn (hd i hi k hk hki))
  subst k
  have bad (b : Y) (hb : b.1 = 4) : ¬ ∃ p, X p ∧ tri i p (y (bar b)) := by
    intro hp
    have ht := spin_transfer hc h hu hi hn b (bar b)
      (by simpa [tailSwap, hb] using hm b) hp
    exact (x_partner_exclusive i hi b).mp ht hp
  rcases x_partner i hi (4, false) with hp | hp
  · exact (bad (4, true) rfl hp).elim
  · exact (bad (4, false) rfl hp).elim

end MCV.Geo
