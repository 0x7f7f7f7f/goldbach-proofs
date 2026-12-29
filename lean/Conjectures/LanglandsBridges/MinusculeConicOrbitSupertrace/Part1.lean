import Mathlib

namespace MinusculeConicHelpers

open scoped Classical

def Ctn0 (i j : Fin 6) : ℤ :=
  if i = j then 2
  else if (i, j) ∈ ({(0, 1), (0, 2), (2, 3), (0, 4), (4, 5)} : Finset (Fin 6 × Fin 6)) ∨
          (j, i) ∈ ({(0, 1), (0, 2), (2, 3), (0, 4), (4, 5)} : Finset (Fin 6 × Fin 6))
  then -1 else 0

def swap6 : Fin 6 → Fin 6
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 4
  | ⟨3, _⟩ => 5
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 3

lemma swap6_inv (i : Fin 6) : swap6 (swap6 i) = i := by
  fin_cases i <;> rfl

lemma Ctn0_swap6 (i j : Fin 6) : Ctn0 (swap6 i) (swap6 j) = Ctn0 i j := by
  decide +revert

lemma Ctn0_symm (i j : Fin 6) : Ctn0 i j = Ctn0 j i := by
  decide +revert

def ht (a : Fin 6 → ℤ) : ℤ :=
  21 * a 0 + 11 * a 1 + 15 * a 2 + 8 * a 3 + 15 * a 4 + 8 * a 5

lemma ht_add (a b : Fin 6 → ℤ) : ht (fun i => a i + b i) = ht a + ht b := by
  dsimp only [ht]; ring

lemma ht_sub (a b : Fin 6 → ℤ) : ht (fun i => a i - b i) = ht a - ht b := by
  dsimp only [ht]; ring

lemma ht_Ctn0 (i : Fin 6) : ht (Ctn0 i) = 1 := by
  decide +revert

lemma ht_swap6 (a : Fin 6 → ℤ) : ht (fun i => a (swap6 i)) = ht a := by
  dsimp only [ht, swap6]; ring

def w0 : Fin 27 → Fin 6 → ℤ
  | ⟨0, _⟩ => ![-1, 0, 0, 0, 1, 0]
  | ⟨1, _⟩ => ![-1, 0, 1, 0, 0, 1]
  | ⟨2, _⟩ => ![-1, 0, 1, 0, 1, -1]
  | ⟨3, _⟩ => ![-1, 1, 0, 0, 1, 0]
  | ⟨4, _⟩ => ![-1, 1, 0, 1, 0, 0]
  | ⟨5, _⟩ => ![-1, 1, 1, -1, 0, 0]
  | ⟨6, _⟩ => ![0, -1, 0, 0, 1, 0]
  | ⟨7, _⟩ => ![0, -1, 0, 1, 0, 0]
  | ⟨8, _⟩ => ![0, -1, 1, -1, 0, 0]
  | ⟨9, _⟩ => ![0, 0, -1, 1, 0, 1]
  | ⟨10, _⟩ => ![0, 0, -1, 1, 1, -1]
  | ⟨11, _⟩ => ![0, 0, 0, -1, 0, 1]
  | ⟨12, _⟩ => ![0, 0, 0, -1, 1, -1]
  | ⟨13, _⟩ => ![0, 0, 0, 0, -1, 1]
  | ⟨14, _⟩ => ![0, 0, 0, 0, 0, -1]
  | ⟨15, _⟩ => ![0, 0, 0, 1, 0, 0]
  | ⟨16, _⟩ => ![0, 0, 1, -1, 0, 0]
  | ⟨17, _⟩ => ![0, 0, 1, 0, -1, 0]
  | ⟨18, _⟩ => ![0, 1, -1, 0, 0, 0]
  | ⟨19, _⟩ => ![0, 1, 0, 0, -1, 1]
  | ⟨20, _⟩ => ![0, 1, 0, 0, 0, -1]
  | ⟨21, _⟩ => ![1, -1, -1, 0, 0, 0]
  | ⟨22, _⟩ => ![1, -1, 0, 0, -1, 1]
  | ⟨23, _⟩ => ![1, -1, 0, 0, 0, -1]
  | ⟨24, _⟩ => ![1, 0, -1, 0, 0, 0]
  | ⟨25, _⟩ => ![1, 0, -1, 1, -1, 0]
  | ⟨26, _⟩ => ![1, 0, 0, -1, -1, 0]
  | ⟨_ + 27, h⟩ => absurd h (by omega)

def stepUp (i : Fin 6) (r : Fin 27) : Option (Fin 27) :=
  match i.val, r.val with
  | 0, 21 => some 0
  | 0, 22 => some 1
  | 0, 23 => some 2
  | 0, 24 => some 3
  | 0, 25 => some 4
  | 0, 26 => some 5
  | 1, 3 => some 6
  | 1, 4 => some 7
  | 1, 5 => some 8
  | 1, 18 => some 21
  | 1, 19 => some 22
  | 1, 20 => some 23
  | 2, 1 => some 9
  | 2, 2 => some 10
  | 2, 5 => some 18
  | 2, 8 => some 21
  | 2, 16 => some 24
  | 2, 17 => some 25
  | 3, 4 => some 5
  | 3, 7 => some 8
  | 3, 9 => some 11
  | 3, 10 => some 12
  | 3, 15 => some 16
  | 3, 25 => some 26
  | 4, 0 => some 13
  | 4, 2 => some 17
  | 4, 3 => some 19
  | 4, 6 => some 22
  | 4, 10 => some 25
  | 4, 12 => some 26
  | 5, 1 => some 2
  | 5, 9 => some 10
  | 5, 11 => some 12
  | 5, 13 => some 14
  | 5, 19 => some 20
  | 5, 22 => some 23
  | _, _ => none

def stepDn (i : Fin 6) (r : Fin 27) : Option (Fin 27) :=
  match i.val, r.val with
  | 0, 0 => some 21
  | 0, 1 => some 22
  | 0, 2 => some 23
  | 0, 3 => some 24
  | 0, 4 => some 25
  | 0, 5 => some 26
  | 1, 6 => some 3
  | 1, 7 => some 4
  | 1, 8 => some 5
  | 1, 21 => some 18
  | 1, 22 => some 19
  | 1, 23 => some 20
  | 2, 9 => some 1
  | 2, 10 => some 2
  | 2, 18 => some 5
  | 2, 21 => some 8
  | 2, 24 => some 16
  | 2, 25 => some 17
  | 3, 5 => some 4
  | 3, 8 => some 7
  | 3, 11 => some 9
  | 3, 12 => some 10
  | 3, 16 => some 15
  | 3, 26 => some 25
  | 4, 13 => some 0
  | 4, 17 => some 2
  | 4, 19 => some 3
  | 4, 22 => some 6
  | 4, 25 => some 10
  | 4, 26 => some 12
  | 5, 2 => some 1
  | 5, 10 => some 9
  | 5, 12 => some 11
  | 5, 14 => some 13
  | 5, 20 => some 19
  | 5, 23 => some 22
  | _, _ => none

lemma w0_inj : Function.Injective w0 := by
  intro a b h
  have : ∀ x y : Fin 27, (∀ j : Fin 6, w0 x j = w0 y j) → x = y := by decide
  exact this a b (fun j => congrFun h j)

lemma w0_coord_range (r : Fin 27) (i : Fin 6) :
    w0 r i = -1 ∨ w0 r i = 0 ∨ w0 r i = 1 := by
  decide +revert

lemma refl_stepUp (i : Fin 6) (r u : Fin 27) (h : stepUp i r = some u) :
    ∀ j : Fin 6, w0 r j = w0 u j + Ctn0 i j := by
  decide +revert

lemma refl_stepDn (i : Fin 6) (r u : Fin 27) (h : stepDn i r = some u) :
    ∀ j : Fin 6, w0 r j = w0 u j - Ctn0 i j := by
  decide +revert

lemma stepUp_iff (i : Fin 6) (r t : Fin 27) :
    (∀ j : Fin 6, w0 r j = w0 t j + Ctn0 i j) ↔ stepUp i r = some t := by
  decide +revert

lemma stepDn_iff (i : Fin 6) (r t : Fin 27) :
    (∀ j : Fin 6, w0 r j = w0 t j - Ctn0 i j) ↔ stepDn i r = some t := by
  decide +revert

lemma stepUp_bind_dn_ne (i j : Fin 6) (hij : i ≠ j) (r : Fin 27) :
    (stepUp i r).bind (stepDn j) = (stepDn j r).bind (stepUp i) := by
  decide +revert

lemma stepUp_bind_dn_eq (i : Fin 6) (r : Fin 27) :
    (stepUp i r).bind (stepDn i) = if w0 r i = 1 then some r else none := by
  decide +revert

lemma stepDn_bind_up_eq (i : Fin 6) (r : Fin 27) :
    (stepDn i r).bind (stepUp i) = if w0 r i = -1 then some r else none := by
  decide +revert

lemma op0_comm (i j : Fin 6) (r t : Fin 27) :
    (∑ u : Fin 27,
      (if ∀ k, w0 r k = w0 u k + Ctn0 i k then (1 : ℚ) else 0) *
      (if ∀ k, w0 u k = w0 t k - Ctn0 j k then (1 : ℚ) else 0)) -
    (∑ u : Fin 27,
      (if ∀ k, w0 r k = w0 u k - Ctn0 j k then (1 : ℚ) else 0) *
      (if ∀ k, w0 u k = w0 t k + Ctn0 i k then (1 : ℚ) else 0)) =
    if i = j ∧ r = t then (w0 r i : ℚ) else 0 := by
  have hs1 : (∑ u : Fin 27,
      (if ∀ k, w0 r k = w0 u k + Ctn0 i k then (1 : ℚ) else 0) *
      (if ∀ k, w0 u k = w0 t k - Ctn0 j k then (1 : ℚ) else 0)) =
      if (stepUp i r).bind (stepDn j) = some t then 1 else 0 := by
    simp_rw [stepUp_iff, stepDn_iff]
    cases hu : stepUp i r with
    | none => simp
    | some u0 =>
      simp only [Option.bind_some, Option.some.injEq]
      rw [Finset.sum_eq_single u0]
      · simp
      · intro u _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ u0) h
  have hs2 : (∑ u : Fin 27,
      (if ∀ k, w0 r k = w0 u k - Ctn0 j k then (1 : ℚ) else 0) *
      (if ∀ k, w0 u k = w0 t k + Ctn0 i k then (1 : ℚ) else 0)) =
      if (stepDn j r).bind (stepUp i) = some t then 1 else 0 := by
    simp_rw [stepUp_iff, stepDn_iff]
    cases hu : stepDn j r with
    | none => simp
    | some u0 =>
      simp only [Option.bind_some, Option.some.injEq]
      rw [Finset.sum_eq_single u0]
      · simp
      · intro u _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ u0) h
  rw [hs1, hs2]
  by_cases hij : i = j
  · subst hij
    rw [stepUp_bind_dn_eq, stepDn_bind_up_eq]
    simp only [true_and]
    rcases w0_coord_range r i with h | h | h <;> by_cases hrt : r = t
    · subst hrt; simp [h]
    · simp [h, hrt]
    · subst hrt; simp [h]
    · simp [h, hrt]
    · subst hrt; simp [h]
    · simp [h, hrt]
  · rw [stepUp_bind_dn_ne i j hij r, sub_self, if_neg (by simp [hij])]

lemma range_eq_w0_of_omega3 (w : Fin 27 → Fin 6 → ℤ)
    (hinj : Function.Injective w)
    (hseed : w0 15 ∈ Set.range w)
    (hrefl : ∀ r : Fin 27, ∀ i : Fin 6, ∃ t : Fin 27,
      ∀ j : Fin 6, w t j = w r j - w r i * Ctn0 i j) :
    ∃ e : Fin 27 ≃ Fin 27, ∀ r j, w r j = w0 (e r) j := by
  have hstep : ∀ (a b : Fin 27) (i : Fin 6),
      w0 a ∈ Set.range w →
      (∀ j : Fin 6, w0 b j = w0 a j - w0 a i * Ctn0 i j) →
      w0 b ∈ Set.range w := by
    intro a b i ⟨r, hr⟩ hrel
    obtain ⟨t, ht⟩ := hrefl r i
    refine ⟨t, funext fun j => ?_⟩
    rw [ht j, hr, hrel j]
  have h15 : w0 15 ∈ Set.range w := hseed
  have h16 : w0 16 ∈ Set.range w := hstep 15 16 3 h15 (by decide)
  have h24 : w0 24 ∈ Set.range w := hstep 16 24 2 h16 (by decide)
  have h3 : w0 3 ∈ Set.range w := hstep 24 3 0 h24 (by decide)
  have h6 : w0 6 ∈ Set.range w := hstep 3 6 1 h3 (by decide)
  have h19 : w0 19 ∈ Set.range w := hstep 3 19 4 h3 (by decide)
  have h22 : w0 22 ∈ Set.range w := hstep 6 22 4 h6 (by decide)
  have h20 : w0 20 ∈ Set.range w := hstep 19 20 5 h19 (by decide)
  have h1 : w0 1 ∈ Set.range w := hstep 22 1 0 h22 (by decide)
  have h23 : w0 23 ∈ Set.range w := hstep 22 23 5 h22 (by decide)
  have h9 : w0 9 ∈ Set.range w := hstep 1 9 2 h1 (by decide)
  have h2 : w0 2 ∈ Set.range w := hstep 1 2 5 h1 (by decide)
  have h11 : w0 11 ∈ Set.range w := hstep 9 11 3 h9 (by decide)
  have h10 : w0 10 ∈ Set.range w := hstep 9 10 5 h9 (by decide)
  have h17 : w0 17 ∈ Set.range w := hstep 2 17 4 h2 (by decide)
  have h12 : w0 12 ∈ Set.range w := hstep 11 12 5 h11 (by decide)
  have h25 : w0 25 ∈ Set.range w := hstep 10 25 4 h10 (by decide)
  have h26 : w0 26 ∈ Set.range w := hstep 12 26 4 h12 (by decide)
  have h4 : w0 4 ∈ Set.range w := hstep 25 4 0 h25 (by decide)
  have h5 : w0 5 ∈ Set.range w := hstep 26 5 0 h26 (by decide)
  have h7 : w0 7 ∈ Set.range w := hstep 4 7 1 h4 (by decide)
  have h8 : w0 8 ∈ Set.range w := hstep 5 8 1 h5 (by decide)
  have h18 : w0 18 ∈ Set.range w := hstep 5 18 2 h5 (by decide)
  have h21 : w0 21 ∈ Set.range w := hstep 8 21 2 h8 (by decide)
  have h0 : w0 0 ∈ Set.range w := hstep 21 0 0 h21 (by decide)
  have h13 : w0 13 ∈ Set.range w := hstep 0 13 4 h0 (by decide)
  have h14 : w0 14 ∈ Set.range w := hstep 13 14 5 h13 (by decide)
  have hall : ∀ b : Fin 27, w0 b ∈ Set.range w := fun b => by
    fin_cases b
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9
    · exact h10
    · exact h11
    · exact h12
    · exact h13
    · exact h14
    · exact h15
    · exact h16
    · exact h17
    · exact h18
    · exact h19
    · exact h20
    · exact h21
    · exact h22
    · exact h23
    · exact h24
    · exact h25
    · exact h26
  let g : Fin 27 → Fin 27 := fun b => Classical.choose (hall b)
  have hg_spec : ∀ b, w (g b) = w0 b := fun b => Classical.choose_spec (hall b)
  have hg_inj : Function.Injective g := fun a b hab =>
    w0_inj ((hg_spec a).symm.trans (congrArg w hab |>.trans (hg_spec b)))
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩
  let e := (Equiv.ofBijective g hg_bij).symm
  refine ⟨e, fun r j => ?_⟩
  have hgr : g (e r) = r := (Equiv.ofBijective g hg_bij).apply_symm_apply r
  have := congrFun (hg_spec (e r)) j
  rwa [hgr] at this

lemma w_comm_of_hyp (w : Fin 27 → Fin 6 → ℤ)
    (hinj : Function.Injective w)
    (homega : ∃ i : Fin 6, (i = 3 ∨ i = 5) ∧
      ∃ r : Fin 27, ∀ j : Fin 6, w r j = if j = i then 1 else 0)
    (hrefl : ∀ r : Fin 27, ∀ i : Fin 6, ∃ t : Fin 27,
      ∀ j : Fin 6, w t j = w r j - w r i * Ctn0 i j)
    (i j : Fin 6) (r t : Fin 27) :
    (∑ u : Fin 27,
      (if ∀ k, w r k = w u k + Ctn0 i k then (1 : ℚ) else 0) *
      (if ∀ k, w u k = w t k - Ctn0 j k then (1 : ℚ) else 0)) -
    (∑ u : Fin 27,
      (if ∀ k, w r k = w u k - Ctn0 j k then (1 : ℚ) else 0) *
      (if ∀ k, w u k = w t k + Ctn0 i k then (1 : ℚ) else 0)) =
    if i = j ∧ r = t then (w r i : ℚ) else 0 := by
  obtain ⟨i0, hi0, r0, hr0⟩ := homega
  rcases hi0 with rfl | rfl
  · have hseed : w0 15 ∈ Set.range w := ⟨r0, funext fun k => by rw [hr0 k]; decide +revert⟩
    obtain ⟨e, he⟩ := range_eq_w0_of_omega3 w hinj hseed hrefl
    have hsum1 := Equiv.sum_comp e.symm (fun u =>
      (if ∀ k, w r k = w u k + Ctn0 i k then (1 : ℚ) else 0) *
      (if ∀ k, w u k = w t k - Ctn0 j k then (1 : ℚ) else 0))
    have hsum2 := Equiv.sum_comp e.symm (fun u =>
      (if ∀ k, w r k = w u k - Ctn0 j k then (1 : ℚ) else 0) *
      (if ∀ k, w r k = w u k + Ctn0 i k then (1 : ℚ) else 0))
    rw [← Equiv.sum_comp e.symm (fun u =>
      (if ∀ k, w r k = w u k + Ctn0 i k then (1 : ℚ) else 0) *
      (if ∀ k, w u k = w t k - Ctn0 j k then (1 : ℚ) else 0)),
        ← Equiv.sum_comp e.symm (fun u =>
      (if ∀ k, w r k = w u k - Ctn0 j k then (1 : ℚ) else 0) *
      (if ∀ k, w u k = w t k + Ctn0 i k then (1 : ℚ) else 0))]
    simp only [he, Equiv.apply_symm_apply]
    simpa [e.injective.eq_iff] using op0_comm i j (e r) (e t)
  · let w' : Fin 27 → Fin 6 → ℤ := fun a k => w a (swap6 k)
    have hinj' : Function.Injective w' := fun a b h =>
      hinj (funext fun k => by simpa [w', swap6_inv] using congrFun h (swap6 k))
    have hseed' : w0 15 ∈ Set.range w' :=
      ⟨r0, funext fun k => by dsimp only [w']; rw [hr0 (swap6 k)]; decide +revert⟩
    have hrefl' : ∀ a i', ∃ b, ∀ k, w' b k = w' a k - w' a i' * Ctn0 i' k := fun a i' => by
      obtain ⟨b, hb⟩ := hrefl a (swap6 i')
      refine ⟨b, fun k => ?_⟩
      dsimp only [w']; rw [hb (swap6 k), ← Ctn0_swap6 i' k]
    obtain ⟨e, he⟩ := range_eq_w0_of_omega3 w' hinj' hseed' hrefl'
    have hw_eq : ∀ a k, w a k = w0 (e a) (swap6 k) := fun a k => by
      have := he a (swap6 k); dsimp only [w'] at this; rwa [swap6_inv] at this
    have hiff1 : ∀ a b idx, (∀ k, w a k = w b k + Ctn0 idx k) ↔
        (∀ k, w0 (e a) k = w0 (e b) k + Ctn0 (swap6 idx) k) := fun a b idx => by
      constructor
      · intro h k; have := h (swap6 k); simp only [hw_eq, swap6_inv] at this
        rwa [← Ctn0_swap6 idx (swap6 k), swap6_inv] at this
      · intro h k; have := h (swap6 k); simp only [hw_eq, ← Ctn0_swap6 idx k]; exact this
    have hiff2 : ∀ a b idx, (∀ k, w a k = w b k - Ctn0 idx k) ↔
        (∀ k, w0 (e a) k = w0 (e b) k - Ctn0 (swap6 idx) k) := fun a b idx => by
      constructor
      · intro h k; have := h (swap6 k); simp only [hw_eq, swap6_inv] at this
        rwa [← Ctn0_swap6 idx (swap6 k), swap6_inv] at this
      · intro h k; have := h (swap6 k); simp only [hw_eq, ← Ctn0_swap6 idx k]; exact this
    rw [← Equiv.sum_comp e.symm (fun u =>
      (if ∀ k, w r k = w u k + Ctn0 i k then (1 : ℚ) else 0) *
      (if ∀ k, w u k = w t k - Ctn0 j k then (1 : ℚ) else 0)),
        ← Equiv.sum_comp e.symm (fun u =>
      (if ∀ k, w r k = w u k - Ctn0 j k then (1 : ℚ) else 0) *
      (if ∀ k, w u k = w t k + Ctn0 i k then (1 : ℚ) else 0))]
    simp only [hiff1, hiff2, Equiv.apply_symm_apply]
    have hsw_inj : (swap6 i = swap6 j) ↔ (i = j) :=
      ⟨fun h => by have := congrArg swap6 h; simpa [swap6_inv] using this, fun h => by rw [h]⟩
    simpa [hsw_inj, e.injective.eq_iff, hw_eq] using op0_comm (swap6 i) (swap6 j) (e r) (e t)

-- Matrix rank / kernel invariance under injective field homomorphism ℚ →+* E
lemma det_map_ne_zero {n : ℕ} {E : Type*} [Field E] (ι : ℚ →+* E)
    (M : Matrix (Fin n) (Fin n) ℚ) (hM : M.det ≠ 0) : (M.map ι).det ≠ 0 := by
  have heq : (M.map ι).det = ι M.det := by
    change (ι.mapMatrix M).det = ι M.det
    exact (RingHom.map_det ι M).symm
  rw [heq]
  exact (map_ne_zero_iff ι ι.injective).mpr hM

lemma exists_nonzero_minor_of_li {C : Type*} [Fintype C] [DecidableEq C] {k : ℕ}
    (v : Fin k → C → ℚ) (hv : LinearIndependent ℚ v) :
    ∃ cols : Fin k → C, (Matrix.of fun i j => v i (cols j)).det ≠ 0 := by
  let M : Matrix (Fin k) C ℚ := Matrix.of v
  have hrank_row : Module.finrank ℚ (Submodule.span ℚ (Set.range v)) = k := by
    rw [finrank_span_eq_card hv, Fintype.card_fin]
  have hrange_row : LinearMap.range M.transpose.mulVecLin = Submodule.span ℚ (Set.range v) := by
    ext x; constructor
    · rintro ⟨w, rfl⟩
      have hw : M.transpose.mulVecLin w = ∑ i : Fin k, w i • v i := by
        funext c; simp [Matrix.mulVec, dotProduct, M, mul_comm, Matrix.vecMul]
      rw [hw]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · intro hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, rfl⟩
        exact ⟨Pi.single i 1, funext fun c => by simp [Matrix.mulVec, dotProduct, M, Pi.single_apply]⟩
      · exact ⟨0, map_zero _⟩
      · rintro _ _ _ _ ⟨w₁, rfl⟩ ⟨w₂, rfl⟩; exact ⟨w₁ + w₂, map_add _ _ _⟩
      · rintro a _ _ ⟨w, rfl⟩; exact ⟨a • w, map_smul _ _ _⟩
  have hrank_col : Module.finrank ℚ (Submodule.span ℚ (Set.range (fun c : C => fun i : Fin k => M i c))) = k := by
    have hrange_col : LinearMap.range M.mulVecLin =
        Submodule.span ℚ (Set.range (fun c : C => fun i : Fin k => M i c)) := by
      ext x; constructor
      · rintro ⟨w, rfl⟩
        have hw : M.mulVecLin w = ∑ c : C, w c • (fun i => M i c) := by
          funext i; simp [Matrix.mulVec, dotProduct, mul_comm]
        rw [hw]; exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
      · intro hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨c, rfl⟩
          exact ⟨Pi.single c 1, funext fun i => by simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
        · exact ⟨0, map_zero _⟩
        · rintro _ _ _ _ ⟨w₁, rfl⟩ ⟨w₂, rfl⟩; exact ⟨w₁ + w₂, map_add _ _ _⟩
        · rintro a _ _ ⟨w, rfl⟩; exact ⟨a • w, map_smul _ _ _⟩
    have h1 : Matrix.rank M = k := by
      rw [← Matrix.rank_transpose]; dsimp only [Matrix.rank]; rw [hrange_row, hrank_row]
    dsimp only [Matrix.rank] at h1; rwa [hrange_col] at h1
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℚ (Set.range (fun c : C => fun i : Fin k => M i c))
  have hfin_s : s.Finite := (Set.finite_range _).subset hs_sub
  have hcard_s : hfin_s.toFinset.card = k := by
    have hfin : Module.finrank ℚ (Submodule.span ℚ s) = hfin_s.toFinset.card := by
      conv_lhs => rw [← Set.Finite.coe_toFinset hfin_s]
      have := finrank_span_eq_card (hs_li.comp (fun x : ↥hfin_s.toFinset => ⟨x.1, hfin_s.mem_toFinset.mp x.2⟩)
        (fun a b h => Subtype.ext (congrArg (Subtype.val : s → Fin k → ℚ) h)))
      have hrg : Set.range (Subtype.val ∘ fun x : ↥hfin_s.toFinset => (⟨x.1, hfin_s.mem_toFinset.mp x.2⟩ : s)) =
          (hfin_s.toFinset : Set (Fin k → ℚ)) := by ext x; simp
      rwa [hrg, Fintype.card_coe] at this
    rw [← hfin, hs_span, hrank_col]
  let eS : Fin k ≃ ↥hfin_s.toFinset :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_s])).symm
  let cols : Fin k → C := fun j => Classical.choose (hs_sub (hfin_s.mem_toFinset.mp (eS j).2))
  have hcols_eq : ∀ j, (fun i => M i (cols j)) = (eS j).1 := fun j =>
    Classical.choose_spec (hs_sub (hfin_s.mem_toFinset.mp (eS j).2))
  refine ⟨cols, ?_⟩
  by_contra hdet0
  have hli_cols : LinearIndependent ℚ (fun j : Fin k => fun i : Fin k => M i (cols j)) := by
    let eSub : Fin k → s := fun j => ⟨(eS j).1, hfin_s.mem_toFinset.mp (eS j).2⟩
    have heSub_inj : Function.Injective eSub := fun a b h =>
      eS.injective (Subtype.ext (congrArg (Subtype.val : s → Fin k → ℚ) h))
    rw [show (fun j : Fin k => fun i : Fin k => M i (cols j)) = (fun j => (eSub j).1) from funext hcols_eq]
    exact hs_li.comp eSub heSub_inj
  obtain ⟨u, hu, hMu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hdep : ∑ j : Fin k, u j • (fun i : Fin k => M i (cols j)) = 0 := by
    funext i
    have hi : ∑ j : Fin k, M i (cols j) * u j = 0 := congrFun hMu i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    simpa [mul_comm] using hi
  have hu0 : ∀ j, u j = 0 := fun j => (Fintype.linearIndependent_iff.mp hli_cols) u hdep j
  exact hu (funext hu0)

lemma li_map_of_li {C : Type*} [Fintype C] [DecidableEq C] {k : ℕ}
    (v : Fin k → C → ℚ) (hv : LinearIndependent ℚ v) {E : Type*} [Field E] (ι : ℚ →+* E) :
    LinearIndependent E (fun i c => ι (v i c)) := by
  obtain ⟨cols, hdet⟩ := exists_nonzero_minor_of_li v hv
  have hdetE : ((Matrix.of fun i j => v i (cols j)).map ι).det ≠ 0 := det_map_ne_zero ι _ hdet
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmul : ((Matrix.of fun i j => v i (cols j)).map ι).transpose.mulVec c = 0 := by
    funext j
    have := congrFun hc (cols j)
    simpa [Matrix.mulVec, dotProduct, mul_comm] using this
  have hu : IsUnit ((Matrix.of fun i j => v i (cols j)).map ι).transpose.det := by
    rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hdetE
  have hc0 : c = 0 :=
    Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hu) (by simpa using hmul)
  exact fun i => congrFun hc0 i

lemma finrank_ker_map_eq {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    {E : Type*} [Field E] (ι : ℚ →+* E) (M : Matrix R C ℚ) :
    Module.finrank E (LinearMap.ker (Matrix.toLin' (M.map ι))) =
    Module.finrank ℚ (LinearMap.ker (Matrix.toLin' M)) := by
  have hle_ker : Module.finrank ℚ (LinearMap.ker (Matrix.toLin' M)) ≤
      Module.finrank E (LinearMap.ker (Matrix.toLin' (M.map ι))) := by
    let b := Module.finBasis ℚ (LinearMap.ker (Matrix.toLin' M))
    let v : Fin (Module.finrank ℚ (LinearMap.ker (Matrix.toLin' M))) → C → ℚ := fun i => (b i).1
    have hv_li : LinearIndependent ℚ v := b.linearIndependent.map' (LinearMap.ker (Matrix.toLin' M)).subtype (Submodule.ker_subtype _)
    have hvE_li : LinearIndependent E (fun i c => ι (v i c)) := li_map_of_li v hv_li ι
    have hvE_mem : ∀ i, (fun c => ι (v i c)) ∈ LinearMap.ker (Matrix.toLin' (M.map ι)) := fun i => by
      rw [LinearMap.mem_ker]; funext r
      have hr : ∑ c : C, M r c * v i c = 0 := congrFun (b i).2 r
      calc (Matrix.toLin' (M.map ι) (fun c => ι (v i c))) r
          = ∑ c : C, ι (M r c) * ι (v i c) := rfl
        _ = ι (∑ c : C, M r c * v i c) := by simp [map_sum, map_mul]
        _ = 0 := by rw [hr, map_zero]
    let vE : Fin (Module.finrank ℚ (LinearMap.ker (Matrix.toLin' M))) → LinearMap.ker (Matrix.toLin' (M.map ι)) :=
      fun i => ⟨fun c => ι (v i c), hvE_mem i⟩
    have hvE_li' : LinearIndependent E vE :=
      hvE_li.of_comp (LinearMap.ker (Matrix.toLin' (M.map ι))).subtype
    have := hvE_li'.fintype_card_le_finrank
    simpa [Fintype.card_fin] using this
  have hle_rank : Matrix.rank M ≤ Matrix.rank (M.map ι) := by
    rw [← Matrix.rank_transpose M, ← Matrix.rank_transpose (M.map ι)]
    have hrangeQ : LinearMap.range M.transpose.mulVecLin = Submodule.span ℚ (Set.range M) := by
      ext x; constructor
      · rintro ⟨w, rfl⟩
        have hw : M.transpose.mulVecLin w = ∑ r : R, w r • M r := by
          funext c; simp [dotProduct, Matrix.vecMul, mul_comm]
        rw [hw]; exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
      · intro hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨r, rfl⟩
          exact ⟨Pi.single r 1, funext fun c => by simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
        · exact ⟨0, map_zero _⟩
        · rintro _ _ _ _ ⟨w₁, rfl⟩ ⟨w₂, rfl⟩; exact ⟨w₁ + w₂, map_add _ _ _⟩
        · rintro a _ _ ⟨w, rfl⟩; exact ⟨a • w, map_smul _ _ _⟩
    have hrangeE : LinearMap.range (M.map ι).transpose.mulVecLin = Submodule.span E (Set.range (M.map ι)) := by
      ext x; constructor
      · rintro ⟨w, rfl⟩
        have hw : (M.map ι).transpose.mulVecLin w = ∑ r : R, w r • (M.map ι) r := by
          funext c; simp [dotProduct, Matrix.vecMul, mul_comm]
        rw [hw]; exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
      · intro hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨r, rfl⟩
          exact ⟨Pi.single r 1, funext fun c => by simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
        · exact ⟨0, map_zero _⟩
        · rintro _ _ _ _ ⟨w₁, rfl⟩ ⟨w₂, rfl⟩; exact ⟨w₁ + w₂, map_add _ _ _⟩
        · rintro a _ _ ⟨w, rfl⟩; exact ⟨a • w, map_smul _ _ _⟩
    dsimp only [Matrix.rank]
    rw [hrangeQ, hrangeE]
    obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℚ (Set.range M)
    have hfin_s : s.Finite := (Set.finite_range M).subset hs_sub
    have hcard_s : hfin_s.toFinset.card = Module.finrank ℚ (Submodule.span ℚ (Set.range M)) := by
      have hfin : Module.finrank ℚ (Submodule.span ℚ s) = hfin_s.toFinset.card := by
        conv_lhs => rw [← Set.Finite.coe_toFinset hfin_s]
        have := finrank_span_eq_card (hs_li.comp (fun x : ↥hfin_s.toFinset => ⟨x.1, hfin_s.mem_toFinset.mp x.2⟩)
          (fun a b h => Subtype.ext (congrArg (Subtype.val : s → C → ℚ) h)))
        have hrg : Set.range (Subtype.val ∘ fun x : ↥hfin_s.toFinset => (⟨x.1, hfin_s.mem_toFinset.mp x.2⟩ : s)) =
            (hfin_s.toFinset : Set (C → ℚ)) := by ext x; simp
        rwa [hrg, Fintype.card_coe] at this
      rw [← hfin, hs_span]
    let eS : Fin hfin_s.toFinset.card ≃ ↥hfin_s.toFinset :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
    let rows : Fin hfin_s.toFinset.card → R := fun i =>
      Classical.choose (hs_sub (hfin_s.mem_toFinset.mp (eS i).2))
    have hrows_eq : ∀ i, M (rows i) = (eS i).1 := fun i =>
      Classical.choose_spec (hs_sub (hfin_s.mem_toFinset.mp (eS i).2))
    have hv_li : LinearIndependent ℚ (fun i => M (rows i)) := by
      let eSub : Fin hfin_s.toFinset.card → s := fun i => ⟨(eS i).1, hfin_s.mem_toFinset.mp (eS i).2⟩
      have heSub_inj : Function.Injective eSub := fun a b h =>
        eS.injective (Subtype.ext (congrArg (Subtype.val : s → C → ℚ) h))
      rw [show (fun i => M (rows i)) = (fun i => (eSub i).1) from funext hrows_eq]
      exact hs_li.comp eSub heSub_inj
    have hvE_li : LinearIndependent E (fun i c => ι (M (rows i) c)) := li_map_of_li _ hv_li ι
    have hvE_mem : ∀ i, (fun c => ι (M (rows i) c)) ∈ Submodule.span E (Set.range (M.map ι)) :=
      fun i => Submodule.subset_span ⟨rows i, rfl⟩
    have hvE_li' : LinearIndependent E (fun i => (⟨fun c => ι (M (rows i) c), hvE_mem i⟩ :
        Submodule.span E (Set.range (M.map ι)))) :=
      hvE_li.of_comp (Submodule.span E (Set.range (M.map ι))).subtype
    have := hvE_li'.fintype_card_le_finrank
    rwa [Fintype.card_fin, hcard_s] at this
  have hrn_Q : Module.finrank ℚ (LinearMap.ker (Matrix.toLin' M)) + Matrix.rank M = Fintype.card C := by
    have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at h1
    change Matrix.rank M + Module.finrank ℚ (LinearMap.ker (Matrix.toLin' M)) = Fintype.card C at h1
    omega
  have hrn_E : Module.finrank E (LinearMap.ker (Matrix.toLin' (M.map ι))) + Matrix.rank (M.map ι) = Fintype.card C := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (M.map ι).mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at h1
    change Matrix.rank (M.map ι) + Module.finrank E (LinearMap.ker (Matrix.toLin' (M.map ι))) = Fintype.card C at h1
    omega
  omega

lemma ker_map_basis {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    {E : Type*} [Field E] (ι : ℚ →+* E) (M : Matrix R C ℚ) {k : ℕ}
    (b : Module.Basis (Fin k) ℚ (LinearMap.ker (Matrix.toLin' M))) :
    ∃ bE : Module.Basis (Fin k) E (LinearMap.ker (Matrix.toLin' (M.map ι))),
      ∀ i, (bE i).1 = fun c => ι ((b i).1 c) := by
  have hv_li : LinearIndependent ℚ (fun i => (b i).1) :=
    b.linearIndependent.map' (LinearMap.ker (Matrix.toLin' M)).subtype (Submodule.ker_subtype _)
  have hvE_li : LinearIndependent E (fun i c => ι ((b i).1 c)) := li_map_of_li _ hv_li ι
  have hvE_mem : ∀ i, (fun c => ι ((b i).1 c)) ∈ LinearMap.ker (Matrix.toLin' (M.map ι)) := fun i => by
    rw [LinearMap.mem_ker]; funext r
    have hr : ∑ c : C, M r c * (b i).1 c = 0 := congrFun (b i).2 r
    calc (Matrix.toLin' (M.map ι) (fun c => ι ((b i).1 c))) r
        = ∑ c : C, ι (M r c) * ι ((b i).1 c) := rfl
      _ = ι (∑ c : C, M r c * (b i).1 c) := by simp [map_sum, map_mul]
      _ = 0 := by rw [hr, map_zero]
  let vE : Fin k → LinearMap.ker (Matrix.toLin' (M.map ι)) := fun i => ⟨fun c => ι ((b i).1 c), hvE_mem i⟩
  have hvE_li' : LinearIndependent E vE :=
    hvE_li.of_comp (LinearMap.ker (Matrix.toLin' (M.map ι))).subtype
  have hdim_eq : Module.finrank E (Submodule.span E (Set.range vE)) =
      Module.finrank E (LinearMap.ker (Matrix.toLin' (M.map ι))) := by
    rw [finrank_span_eq_card hvE_li', Fintype.card_fin, finrank_ker_map_eq ι M,
        Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hspan : Submodule.span E (Set.range vE) = ⊤ :=
    Submodule.eq_top_of_finrank_eq hdim_eq
  refine ⟨Module.Basis.mk hvE_li' (le_of_eq hspan.symm), fun i => ?_⟩
  simp [Module.Basis.mk_apply, vE]

-- Main representation-theoretic computation over ℚ for a single m
section RepTheory

variable (w : Fin 27 → Fin 6 → ℤ) (m : ℕ)

def wtW (x : Fin m → Fin 27) (i : Fin 6) : ℤ := ∑ j : Fin m, w (x j) i

def opQ (i : Fin 6) (s : ℤ) (r t : Fin 27) : ℚ :=
  if ∀ j : Fin 6, w r j = w t j + s * Ctn0 i j then 1 else 0

def lieQ (i : Fin 6) (s : ℤ) : Matrix (Fin m → Fin 27) (Fin m → Fin 27) ℚ :=
  Matrix.of fun x y =>
    ∑ j : Fin m, if Function.update x j (y j) = y then opQ w i s (x j) (y j) else 0

def eQ (i : Fin 6) : Matrix (Fin m → Fin 27) (Fin m → Fin 27) ℚ := lieQ w m i 1
def fQ (i : Fin 6) : Matrix (Fin m → Fin 27) (Fin m → Fin 27) ℚ := lieQ w m i (-1)
def hQ (i : Fin 6) : Matrix (Fin m → Fin 27) (Fin m → Fin 27) ℚ :=
  Matrix.diagonal fun x => (wtW w m x i : ℚ)

lemma opQ_transpose (i : Fin 6) (r t : Fin 27) : opQ w i 1 r t = opQ w i (-1) t r := by
  dsimp only [opQ]
  congr 1; ext; constructor <;> intro h j <;> linarith [h j]

lemma opQ_ne_diag (i : Fin 6) (s : ℤ) (hs : s = 1 ∨ s = -1) (r : Fin 27) :
    opQ w i s r r = 0 := by
  dsimp only [opQ]
  rw [if_neg]; intro h
  have hi := h i
  have hc : Ctn0 i i = 2 := by dsimp only [Ctn0]; simp
  rw [hc] at hi; rcases hs with rfl | rfl <;> omega

lemma eQ_transpose (i : Fin 6) : (eQ w m i).transpose = fQ w m i := by
  ext x y
  simp only [Matrix.transpose_apply, eQ, fQ, lieQ, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hiff : (Function.update y j (x j) = x) ↔ (Function.update x j (y j) = y) := by
    constructor <;> intro h <;> funext p
    · by_cases hp : p = j
      · subst hp; simp
      · have := congrFun h p; simp [Function.update, hp] at this ⊢; exact this.symm
    · by_cases hp : p = j
      · subst hp; simp
      · have := congrFun h p; simp [Function.update, hp] at this ⊢; exact this.symm
  by_cases h : Function.update x j (y j) = y
  · rw [if_pos (hiff.mpr h), if_pos h, opQ_transpose]
  · rw [if_neg (mt hiff.mp h), if_neg h]

lemma fQ_transpose (i : Fin 6) : (fQ w m i).transpose = eQ w m i := by
  rw [← eQ_transpose w m i, Matrix.transpose_transpose]

lemma hQ_transpose (i : Fin 6) : (hQ w m i).transpose = hQ w m i := by
  simp [hQ]

lemma lieQ_wt_shift (i : Fin 6) (s : ℤ) (x y : Fin m → Fin 27)
    (h : lieQ w m i s x y ≠ 0) :
    ∀ k : Fin 6, wtW w m x k = wtW w m y k + s * Ctn0 i k := by
  simp only [lieQ, Matrix.of_apply] at h
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases hu : Function.update x j (y j) = y
  · rw [if_pos hu] at hj
    have hop : ∀ k, w (x j) k = w (y j) k + s * Ctn0 i k := by
      by_contra hn; exact hj (if_neg hn)
    intro k; dsimp only [wtW]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hrest : ∑ p ∈ Finset.univ.erase j, w (x p) k =
        ∑ p ∈ Finset.univ.erase j, w (y p) k :=
      Finset.sum_congr rfl fun p hp => by
        have hpj : p ≠ j := (Finset.mem_erase.mp hp).1
        have := congrFun hu p; simp [Function.update, hpj] at this; rw [this]
    rw [hrest, hop k]; ring
  · rw [if_neg hu] at hj; exact absurd rfl hj

lemma hQ_eQ_comm (i j : Fin 6) :
    hQ w m i * eQ w m j - eQ w m j * hQ w m i = (Ctn0 i j : ℚ) • eQ w m j := by
  ext x y
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hQ, eQ,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h0 : lieQ w m j 1 x y = 0
  · simp [h0]
  · have hsh := lieQ_wt_shift w m j 1 x y h0 i
    rw [hsh, Ctn0_symm j i]; push_cast; ring

lemma hQ_fQ_comm (i j : Fin 6) :
    hQ w m i * fQ w m j - fQ w m j * hQ w m i = -(Ctn0 i j : ℚ) • fQ w m j := by
  ext x y
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hQ, fQ,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h0 : lieQ w m j (-1) x y = 0
  · simp [h0]
  · have hsh := lieQ_wt_shift w m j (-1) x y h0 i
    rw [hsh, Ctn0_symm j i]; push_cast; ring

lemma eQ_fQ_comm
    (hinj : Function.Injective w)
    (homega : ∃ i : Fin 6, (i = 3 ∨ i = 5) ∧
      ∃ r : Fin 27, ∀ j : Fin 6, w r j = if j = i then 1 else 0)
    (hrefl : ∀ r : Fin 27, ∀ i : Fin 6, ∃ t : Fin 27,
      ∀ j : Fin 6, w t j = w r j - w r i * Ctn0 i j)
    (i j : Fin 6) :
    eQ w m i * fQ w m j - fQ w m j * eQ w m i = if i = j then hQ w m i else 0 := by
  ext x y
  have hprod : ∀ (a b : Fin 6) (sa sb : ℤ), sa = 1 ∨ sa = -1 → sb = 1 ∨ sb = -1 →
      (lieQ w m a sa * lieQ w m b sb) x y =
      (∑ p : Fin m,
        if Function.update x p (y p) = y then
          ∑ u : Fin 27, opQ w a sa (x p) u * opQ w b sb u (y p)
        else 0) +
      (∑ p : Fin m, ∑ q ∈ Finset.univ.erase p,
        if Function.update (Function.update x p (y p)) q (y q) = y then
          opQ w a sa (x p) (y p) * opQ w b sb (x q) (y q)
        else 0) := by
    intro a b sa sb hsa hsb
    simp only [Matrix.mul_apply, lieQ, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsplit : ∀ p : Fin m,
        ∑ z : Fin m → Fin 27, ∑ q : Fin m,
          (if Function.update x p (z p) = z then opQ w a sa (x p) (z p) else 0) *
          (if Function.update z q (y q) = y then opQ w b sb (z q) (y q) else 0) =
        (if Function.update x p (y p) = y then
          ∑ u : Fin 27, opQ w a sa (x p) u * opQ w b sb u (y p)
        else 0) +
        (∑ q ∈ Finset.univ.erase p,
          if Function.update (Function.update x p (y p)) q (y q) = y then
            opQ w a sa (x p) (y p) * opQ w b sb (x q) (y q)
          else 0) := by
      intro p
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
      congr 1
      · by_cases hxy : Function.update x p (y p) = y
        · rw [if_pos hxy]
          have hfilt :
              ∑ z : Fin m → Fin 27,
                (if Function.update x p (z p) = z then opQ w a sa (x p) (z p) else 0) *
                (if Function.update z p (y p) = y then opQ w b sb (z p) (y p) else 0) =
              ∑ z ∈ Finset.univ.filter (fun z : Fin m → Fin 27 => Function.update x p (z p) = z),
                opQ w a sa (x p) (z p) * opQ w b sb (z p) (y p) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun z _ => ?_
            by_cases h1 : Function.update x p (z p) = z
            · have h2 : Function.update z p (y p) = y := by
                rw [← h1, Function.update_idem, hxy]
              rw [if_pos h1, if_pos h2, if_pos h1]
            · rw [if_neg h1, if_neg h1, zero_mul]
          rw [hfilt]; symm
          refine Finset.sum_nbij (fun u => Function.update x p u)
            (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Function.update]⟩)
            (fun u₁ _ u₂ _ h => by simpa [Function.update] using congrFun h p)
            (fun z hz => ⟨z p, Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
            (fun u _ => by simp [Function.update])
        · rw [if_neg hxy]
          refine Finset.sum_eq_zero fun z _ => ?_
          by_cases h1 : Function.update x p (z p) = z
          · by_cases h2 : Function.update z p (y p) = y
            · rw [← h1, Function.update_idem] at h2; exact absurd h2 hxy
            · simp [h2]
          · simp [h1]
      · refine Finset.sum_congr rfl fun q hq => ?_
        have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
        rw [Finset.sum_eq_single (Function.update x p (y p))]
        · have hself : Function.update x p (y p) p = y p := Function.update_self p (y p) x
          have hne : Function.update x p (y p) q = x q := Function.update_of_ne hqp (y p) x
          rw [hself, hne, if_pos rfl]
          split_ifs <;> simp
        · intro z _ hz
          by_cases h1 : Function.update x p (z p) = z
          · by_cases h2 : Function.update z q (y q) = y
            · exfalso; apply hz
              rw [← h1]; apply congrArg (Function.update x p)
              have := congrFun h2 p; simp [Function.update, Ne.symm hqp] at this; exact this
            · rw [if_neg h2, mul_zero]
          · rw [if_neg h1, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun p _ => hsplit p, Finset.sum_add_distrib]
  have h1 := hprod i j 1 (-1) (Or.inl rfl) (Or.inr rfl)
  have h2 := hprod j i (-1) 1 (Or.inr rfl) (Or.inl rfl)
  have hoff_eq :
      (∑ p : Fin m, ∑ q ∈ Finset.univ.erase p,
        if Function.update (Function.update x p (y p)) q (y q) = y then
          opQ w i 1 (x p) (y p) * opQ w j (-1) (x q) (y q) else 0) =
      (∑ p : Fin m, ∑ q ∈ Finset.univ.erase p,
        if Function.update (Function.update x p (y p)) q (y q) = y then
          opQ w j (-1) (x p) (y p) * opQ w i 1 (x q) (y q) else 0) := by
    rw [Finset.sum_comm']
    · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q hq => ?_
      have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
      have hupd : Function.update (Function.update x q (y q)) p (y p) =
          Function.update (Function.update x p (y p)) q (y q) :=
        Function.update_comm hqp (y q) (y p) x
      rw [hupd]; split_ifs <;> ring
    · intro p q; simp [Finset.mem_erase, ne_comm]
  simp only [Matrix.sub_apply, eQ, fQ, h1, h2, hoff_eq, add_sub_add_right_eq_sub,
    ← Finset.sum_sub_distrib]
  have hdiag_sum :
      (∑ p : Fin m,
        ((if Function.update x p (y p) = y then
            ∑ u : Fin 27, opQ w i 1 (x p) u * opQ w j (-1) u (y p) else 0) -
         (if Function.update x p (y p) = y then
            ∑ u : Fin 27, opQ w j (-1) (x p) u * opQ w i 1 u (y p) else 0))) =
      ∑ p : Fin m, if i = j ∧ x = y then (w (x p) i : ℚ) else 0 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hxy : Function.update x p (y p) = y
    · rw [if_pos hxy, if_pos hxy]
      have hc := w_comm_of_hyp w hinj homega hrefl i j (x p) (y p)
      have heq_cond : (x p = y p) ↔ (x = y) := by
        constructor
        · intro hp; rw [← hxy, ← hp, Function.update_eq_self]
        · intro h; rw [h]
      have hc' : (∑ u : Fin 27, opQ w i 1 (x p) u * opQ w j (-1) u (y p)) -
          (∑ u : Fin 27, opQ w j (-1) (x p) u * opQ w i 1 u (y p)) =
          if i = j ∧ x = y then (w (x p) i : ℚ) else 0 := by
        have h1 : ∀ u, opQ w i 1 (x p) u = if ∀ k, w (x p) k = w u k + Ctn0 i k then 1 else 0 :=
          fun u => by simp [opQ]
        have h2 : ∀ u, opQ w j (-1) u (y p) = if ∀ k, w u k = w (y p) k - Ctn0 j k then 1 else 0 :=
          fun u => by simp [opQ, sub_eq_add_neg]
        have h3 : ∀ u, opQ w j (-1) (x p) u = if ∀ k, w (x p) k = w u k - Ctn0 j k then 1 else 0 :=
          fun u => by simp [opQ, sub_eq_add_neg]
        have h4 : ∀ u, opQ w i 1 u (y p) = if ∀ k, w u k = w (y p) k + Ctn0 i k then 1 else 0 :=
          fun u => by simp [opQ]
        simp_rw [h1, h2, h3, h4]
        simpa only [heq_cond] using hc
      exact hc'
    · rw [if_neg hxy, if_neg hxy, sub_self]
      have hne : x ≠ y := fun h => hxy (by rw [h, Function.update_eq_self])
      simp [hne]
  rw [hdiag_sum]
  by_cases hij : i = j
  · subst hij
    by_cases hxy : x = y
    · subst hxy; simp [hQ, wtW]
    · simp [hQ, hxy]
  · simp [hij]

-- Triangular decomposition (PBW-lite) and Shapovalov factorization over ℚ
def Aq : Subalgebra ℚ (Matrix (Fin m → Fin 27) (Fin m → Fin 27) ℚ) :=
  Algebra.adjoin ℚ (Set.range (eQ w m) ∪ Set.range (fQ w m))

def Um : Subalgebra ℚ (Matrix (Fin m → Fin 27) (Fin m → Fin 27) ℚ) :=
  Algebra.adjoin ℚ (Set.range (fQ w m))

def Uh : Subalgebra ℚ (Matrix (Fin m → Fin 27) (Fin m → Fin 27) ℚ) :=
  Algebra.adjoin ℚ (Set.range (hQ w m))

def Up : Subalgebra ℚ (Matrix (Fin m → Fin 27) (Fin m → Fin 27) ℚ) :=
  Algebra.adjoin ℚ (Set.range (eQ w m))

lemma eQ_mem_Aq (i : Fin 6) : eQ w m i ∈ Aq w m :=
  Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)

lemma fQ_mem_Aq (i : Fin 6) : fQ w m i ∈ Aq w m :=
  Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

lemma hQ_mem_Aq
    (hinj : Function.Injective w)
    (homega : ∃ i : Fin 6, (i = 3 ∨ i = 5) ∧
      ∃ r : Fin 27, ∀ j : Fin 6, w r j = if j = i then 1 else 0)
    (hrefl : ∀ r : Fin 27, ∀ i : Fin 6, ∃ t : Fin 27,
      ∀ j : Fin 6, w t j = w r j - w r i * Ctn0 i j)
    (i : Fin 6) : hQ w m i ∈ Aq w m := by
  have hc := eQ_fQ_comm w m hinj homega hrefl i i
  rw [if_pos rfl] at hc
  rw [← hc]
  exact sub_mem (mul_mem (eQ_mem_Aq w m i) (fQ_mem_Aq w m i))
    (mul_mem (fQ_mem_Aq w m i) (eQ_mem_Aq w m i))

lemma transpose_mem_Aq {X : Matrix (Fin m → Fin 27) (Fin m → Fin 27) ℚ} (hX : X ∈ Aq w m) :
    X.transpose ∈ Aq w m := by
  induction hX using Algebra.adjoin_induction with
  | mem A hA =>
    rcases hA with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [eQ_transpose]; exact fQ_mem_Aq w m i
    · rw [fQ_transpose]; exact eQ_mem_Aq w m i
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, Matrix.transpose_smul, Matrix.transpose_one,
        ← Algebra.algebraMap_eq_smul_one]
    exact Subalgebra.algebraMap_mem _ r
  | add A B _ _ ihA ihB =>
    rw [Matrix.transpose_add]; exact add_mem ihA ihB
  | mul A B _ _ ihA ihB =>
    rw [Matrix.transpose_mul]; exact mul_mem ihB ihA

lemma hQ_Um_comm (i : Fin 6) {X : Matrix (Fin m → Fin 27) (Fin m → Fin 27) ℚ} (hX : X ∈ Um w m) :
    hQ w m i * X - X * hQ w m i ∈ Um w m := by
  induction hX using Algebra.adjoin_induction with
  | mem A hA =>
    obtain ⟨j, rfl⟩ := hA
    rw [hQ_fQ_comm]; exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (R := ℚ) (s := Set.range (fQ w m)) ⟨j, rfl⟩) _
  | algebraMap r =>
    have : hQ w m i * algebraMap ℚ _ r - algebraMap ℚ _ r * hQ w m i = 0 := by
      simp [Algebra.commutes]
    rw [this]; exact zero_mem _
  | add A B _ _ ihA ihB =>
    have : hQ w m i * (A + B) - (A + B) * hQ w m i =
        (hQ w m i * A - A * hQ w m i) + (hQ w m i * B - B * hQ w m i) := by noncomm_ring
    rw [this]; exact add_mem ihA ihB
  | mul A B hA hB ihA ihB =>
    have : hQ w m i * (A * B) - (A * B) * hQ w m i =
        (hQ w m i * A - A * hQ w m i) * B + A * (hQ w m i * B - B * hQ w m i) := by noncomm_ring
    rw [this]; exact add_mem (mul_mem ihA hB) (mul_mem hA ihB)

lemma hQ_eQ_mul (i j : Fin 6) :
    eQ w m j * hQ w m i = (hQ w m i - (Ctn0 i j : ℚ) • 1) * eQ w m j := by
  have hc := hQ_eQ_comm w m i j
  rw [sub_mul, Matrix.smul_mul, Matrix.one_mul]
  exact eq_sub_of_add_eq (by rw [← hc]; noncomm_ring)

lemma eQ_Uh_comm (j : Fin 6) {Y : Matrix (Fin m → Fin 27) (Fin m → Fin 27) ℚ} (hY : Y ∈ Uh w m) :
    ∃ Y' ∈ Uh w m, eQ w m j * Y = Y' * eQ w m j := by
  induction hY using Algebra.adjoin_induction with
  | mem A hA =>
    obtain ⟨i, rfl⟩ := hA
    exact ⟨hQ w m i - (Ctn0 i j : ℚ) • 1,
      sub_mem (Algebra.subset_adjoin ⟨i, rfl⟩) (Subalgebra.smul_mem _ (one_mem _) _),
      hQ_eQ_mul w m i j⟩
  | algebraMap r =>
    exact ⟨algebraMap ℚ _ r, Subalgebra.algebraMap_mem _ r, (Algebra.commutes r _).symm⟩
  | add A B _ _ ihA ihB =>
    obtain ⟨A', hA', heA⟩ := ihA; obtain ⟨B', hB', heB⟩ := ihB
    exact ⟨A' + B', add_mem hA' hB', by rw [mul_add, heA, heB, add_mul]⟩
  | mul A B _ _ ihA ihB =>
    obtain ⟨A', hA', heA⟩ := ihA; obtain ⟨B', hB', heB⟩ := ihB
    exact ⟨A' * B', mul_mem hA' hB', by rw [← mul_assoc, heA, mul_assoc, heB, ← mul_assoc]⟩

def UmUh : Submodule ℚ (Matrix (Fin m → Fin 27) (Fin m → Fin 27) ℚ) :=
  Submodule.span ℚ { M | ∃ X ∈ Um w m, ∃ Y ∈ Uh w m, M = X * Y }

lemma UmUh_left_fQ (i : Fin 6) {M : Matrix (Fin m → Fin 27) (Fin m → Fin 27) ℚ} (hM : M ∈ UmUh w m) :
    fQ w m i * M ∈ UmUh w m := by
  induction hM using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨X, hX, Y, hY, rfl⟩ := hA
    exact Submodule.subset_span ⟨fQ w m i * X, mul_mem (Algebra.subset_adjoin ⟨i, rfl⟩) hX, Y, hY, by rw [mul_assoc]⟩
  | zero => simp
  | add A B _ _ ihA ihB => rw [mul_add]; exact add_mem ihA ihB
  | smul r A _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ih

lemma UmUh_left_hQ (i : Fin 6) {M : Matrix (Fin m → Fin 27) (Fin m → Fin 27) ℚ} (hM : M ∈ UmUh w m) :
    hQ w m i * M ∈ UmUh w m := by
  induction hM using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨X, hX, Y, hY, rfl⟩ := hA
    have heq : hQ w m i * (X * Y) = (hQ w m i * X - X * hQ w m i) * Y + X * (hQ w m i * Y) := by
      noncomm_ring
    rw [heq]
    exact add_mem
      (Submodule.subset_span ⟨_, hQ_Um_comm w m i hX, Y, hY, rfl⟩)
      (Submodule.subset_span ⟨X, hX, _, mul_mem (Algebra.subset_adjoin ⟨i, rfl⟩) hY, rfl⟩)
  | zero => simp
  | add A B _ _ ihA ihB => rw [mul_add]; exact add_mem ihA ihB
  | smul r A _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ih

lemma eQ_Um_comm
    (hinj : Function.Injective w)
    (homega : ∃ i : Fin 6, (i = 3 ∨ i = 5) ∧
      ∃ r : Fin 27, ∀ j : Fin 6, w r j = if j = i then 1 else 0)
    (hrefl : ∀ r : Fin 27, ∀ i : Fin 6, ∃ t : Fin 27,
      ∀ j : Fin 6, w t j = w r j - w r i * Ctn0 i j)
    (i : Fin 6) {X : Matrix (Fin m → Fin 27) (Fin m → Fin 27) ℚ} (hX : X ∈ Um w m) :
    eQ w m i * X - X * eQ w m i ∈ UmUh w m := by
  have hmul_l : ∀ {M : Matrix (Fin m → Fin 27) (Fin m → Fin 27) ℚ}, M ∈ UmUh w m →
      ∀ {A}, A ∈ Um w m → A * M ∈ UmUh w m := by
    intro M hM A hA
    induction hM using Submodule.span_induction with
    | mem B hB =>
      obtain ⟨X₁, hX₁, Y₁, hY₁, rfl⟩ := hB
      exact Submodule.subset_span ⟨A * X₁, mul_mem hA hX₁, Y₁, hY₁, by rw [mul_assoc]⟩
    | zero => simp
    | add B C _ _ ihB ihC => rw [mul_add]; exact add_mem ihB ihC
    | smul r B _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ih
  have hmul_r_Um : ∀ {M : Matrix (Fin m → Fin 27) (Fin m → Fin 27) ℚ}, M ∈ UmUh w m →
      ∀ {B}, B ∈ Um w m → M * B ∈ UmUh w m := by
    intro M hM B hB
    induction hM using Submodule.span_induction with
    | mem A hA =>
      obtain ⟨X₁, hX₁, Y₁, hY₁, rfl⟩ := hA
      have hcomm : ∀ {Y}, Y ∈ Uh w m → ∀ {C}, C ∈ Um w m → Y * C ∈ UmUh w m := by
        intro Y hY
        induction hY using Algebra.adjoin_induction with
        | mem D hD =>
          obtain ⟨j, rfl⟩ := hD
          intro C hC
          have heq : hQ w m j * C = (hQ w m j * C - C * hQ w m j) + C * hQ w m j := by noncomm_ring
          rw [heq]
          exact add_mem
            (Submodule.subset_span ⟨_, hQ_Um_comm w m j hC, 1, one_mem _, by simp⟩)
            (Submodule.subset_span ⟨C, hC, hQ w m j, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩)
        | algebraMap r =>
          intro C hC
          exact Submodule.subset_span ⟨C, hC, algebraMap ℚ _ r, Subalgebra.algebraMap_mem _ r,
            Algebra.commutes r C⟩
        | add D₁ D₂ _ _ ih₁ ih₂ =>
          intro C hC; rw [add_mul]; exact add_mem (ih₁ hC) (ih₂ hC)
        | mul D₁ D₂ hD1_mem _ ih₁ ih₂ =>
          intro C hC
          rw [mul_assoc]
          have hmem := ih₂ hC
          have hD1 : ∀ {N}, N ∈ UmUh w m → D₁ * N ∈ UmUh w m := by
            have hgen : ∀ {Y'}, Y' ∈ Uh w m → ∀ {N}, N ∈ UmUh w m → Y' * N ∈ UmUh w m := by
              intro Y' hY'
              induction hY' using Algebra.adjoin_induction with
              | mem E hE => obtain ⟨j, rfl⟩ := hE; intro N hN; exact UmUh_left_hQ w m j hN
              | algebraMap r => intro N hN; simp [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ r hN
              | add E₁ E₂ _ _ i1 i2 => intro N hN; rw [add_mul]; exact add_mem (i1 hN) (i2 hN)
              | mul E₁ E₂ _ _ i1 i2 => intro N hN; rw [mul_assoc]; exact i1 (i2 hN)
            exact fun {N} hN => hgen hD1_mem hN
          exact hD1 hmem
      rw [mul_assoc]; exact hmul_l (hcomm hY₁ hB) hX₁
    | zero => simp
    | add A C _ _ ihA ihC => rw [add_mul]; exact add_mem ihA ihC
    | smul r A _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ih
  induction hX using Algebra.adjoin_induction with
  | mem A hA =>
    obtain ⟨j, rfl⟩ := hA
    rw [eQ_fQ_comm w m hinj homega hrefl i j]
    by_cases hij : i = j
    · rw [if_pos hij]
      exact Submodule.subset_span ⟨1, one_mem _, hQ w m i, Algebra.subset_adjoin ⟨i, rfl⟩, by simp⟩
    · rw [if_neg hij]; exact zero_mem _
  | algebraMap r =>
    have : eQ w m i * algebraMap ℚ _ r - algebraMap ℚ _ r * eQ w m i = 0 := by
      simp [Algebra.commutes]
    rw [this]; exact zero_mem _
  | add A B _ _ ihA ihB =>
    have : eQ w m i * (A + B) - (A + B) * eQ w m i =
        (eQ w m i * A - A * eQ w m i) + (eQ w m i * B - B * eQ w m i) := by noncomm_ring
    rw [this]; exact add_mem ihA ihB
  | mul A B hA hB ihA ihB =>
    have : eQ w m i * (A * B) - (A * B) * eQ w m i =
        (eQ w m i * A - A * eQ w m i) * B + A * (eQ w m i * B - B * eQ w m i) := by noncomm_ring
    rw [this]; exact add_mem (hmul_r_Um ihA hB) (hmul_l ihB hA)

def PBW : Submodule ℚ (Matrix (Fin m → Fin 27) (Fin m → Fin 27) ℚ) :=
  Submodule.span ℚ { M | ∃ X ∈ Um w m, ∃ Y ∈ Uh w m, ∃ Z ∈ Up w m, M = X * Y * Z }

lemma Aq_le_PBW
    (hinj : Function.Injective w)
    (homega : ∃ i : Fin 6, (i = 3 ∨ i = 5) ∧
      ∃ r : Fin 27, ∀ j : Fin 6, w r j = if j = i then 1 else 0)
    (hrefl : ∀ r : Fin 27, ∀ i : Fin 6, ∃ t : Fin 27,
      ∀ j : Fin 6, w t j = w r j - w r i * Ctn0 i j)
    {P : Matrix (Fin m → Fin 27) (Fin m → Fin 27) ℚ} (hP : P ∈ Aq w m) :
    P ∈ PBW w m := by
  have hone : (1 : Matrix (Fin m → Fin 27) (Fin m → Fin 27) ℚ) ∈ PBW w m :=
    Submodule.subset_span ⟨1, one_mem _, 1, one_mem _, 1, one_mem _, by simp⟩
  have hmul_f : ∀ i : Fin 6, ∀ {M}, M ∈ PBW w m → fQ w m i * M ∈ PBW w m := by
    intro i M hM
    induction hM using Submodule.span_induction with
    | mem A hA =>
      obtain ⟨X, hX, Y, hY, Z, hZ, rfl⟩ := hA
      exact Submodule.subset_span ⟨fQ w m i * X, mul_mem (Algebra.subset_adjoin ⟨i, rfl⟩) hX,
        Y, hY, Z, hZ, by noncomm_ring⟩
    | zero => simp
    | add A B _ _ ihA ihB => rw [mul_add]; exact add_mem ihA ihB
    | smul r A _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ih
  have hmul_UmUh_Up : ∀ {M}, M ∈ UmUh w m → ∀ {Z}, Z ∈ Up w m → M * Z ∈ PBW w m := by
    intro M hM Z hZ
    induction hM using Submodule.span_induction with
    | mem A hA =>
      obtain ⟨X, hX, Y, hY, rfl⟩ := hA
      exact Submodule.subset_span ⟨X, hX, Y, hY, Z, hZ, rfl⟩
    | zero => simp
    | add A B _ _ ihA ihB => rw [add_mul]; exact add_mem ihA ihB
    | smul r A _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ih
  have hmul_e : ∀ i : Fin 6, ∀ {M}, M ∈ PBW w m → eQ w m i * M ∈ PBW w m := by
    intro i M hM
    induction hM using Submodule.span_induction with
    | mem A hA =>
      obtain ⟨X, hX, Y, hY, Z, hZ, rfl⟩ := hA
      obtain ⟨Y', hY', heY⟩ := eQ_Uh_comm w m i hY
      have heq : eQ w m i * (X * Y * Z) =
          (eQ w m i * X - X * eQ w m i) * (Y * Z) + X * Y' * (eQ w m i * Z) := by
        calc eQ w m i * (X * Y * Z)
            = (eQ w m i * X - X * eQ w m i) * (Y * Z) + X * (eQ w m i * Y) * Z := by noncomm_ring
          _ = (eQ w m i * X - X * eQ w m i) * (Y * Z) + X * (Y' * eQ w m i) * Z := by rw [heY]
          _ = (eQ w m i * X - X * eQ w m i) * (Y * Z) + X * Y' * (eQ w m i * Z) := by noncomm_ring
      have hterm1 : (eQ w m i * X - X * eQ w m i) * (Y * Z) ∈ PBW w m := by
        have hc := eQ_Um_comm w m hinj homega hrefl i hX
        have hr : ∀ {N}, N ∈ UmUh w m → N * Y ∈ UmUh w m := by
          intro N hN
          induction hN using Submodule.span_induction with
          | mem B hB =>
            obtain ⟨X₁, hX₁, Y₁, hY₁, rfl⟩ := hB
            exact Submodule.subset_span ⟨X₁, hX₁, Y₁ * Y, mul_mem hY₁ hY, by rw [mul_assoc]⟩
          | zero => simp
          | add B C _ _ ihB ihC => rw [add_mul]; exact add_mem ihB ihC
          | smul r B _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ih
        rw [← mul_assoc]
        exact hmul_UmUh_Up (hr hc) hZ
      have hterm2 : X * Y' * (eQ w m i * Z) ∈ PBW w m :=
        Submodule.subset_span ⟨X, hX, Y', hY', eQ w m i * Z,
          mul_mem (Algebra.subset_adjoin ⟨i, rfl⟩) hZ, rfl⟩
      rw [heq]; exact add_mem hterm1 hterm2
    | zero => simp
    | add A B _ _ ihA ihB => rw [mul_add]; exact add_mem ihA ihB
    | smul r A _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ih
  have hmul_Aq : ∀ {A}, A ∈ Aq w m → ∀ {M}, M ∈ PBW w m → A * M ∈ PBW w m := by
    intro A hA
    induction hA using Algebra.adjoin_induction with
    | mem B hB =>
      rcases hB with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · intro M hM; exact hmul_e i hM
      · intro M hM; exact hmul_f i hM
    | algebraMap r =>
      intro M hM; simp [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ r hM
    | add B C _ _ ihB ihC =>
      intro M hM; rw [add_mul]; exact add_mem (ihB hM) (ihC hM)
    | mul B C _ _ ihB ihC =>
      intro M hM; rw [mul_assoc]; exact ihB (ihC hM)
  have := hmul_Aq hP hone
  rwa [mul_one] at this

-- Weight spaces and highest-weight spaces over ℚ
def isWt (a : Fin 6 → ℤ) (v : (Fin m → Fin 27) → ℚ) : Prop :=
  ∀ x, v x ≠ 0 → wtW w m x = a

abbrev mkSub {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (s : Set M) (h0 : 0 ∈ s) (ha : ∀ {a b}, a ∈ s → b ∈ s → a + b ∈ s)
    (hs : ∀ (c : R) {x}, x ∈ s → c • x ∈ s) : Submodule R M :=
  ⟨⟨⟨s, ha⟩, h0⟩, hs⟩

def hwSub (a : Fin 6 → ℤ) : Submodule ℚ ((Fin m → Fin 27) → ℚ) :=
  mkSub { v | (∀ i, (eQ w m i).mulVec v = 0) ∧ isWt w m a v }
    ⟨fun i => by simp, fun x hx => absurd rfl hx⟩
    (fun {v₁ v₂} ⟨he1, hw1⟩ ⟨he2, hw2⟩ =>
      ⟨fun i => by rw [Matrix.mulVec_add, he1 i, he2 i, zero_add], fun x hx => by
        by_cases h1 : v₁ x = 0
        · exact hw2 x (by simpa [h1] using hx)
        · exact hw1 x h1⟩)
    (fun r v ⟨he, hw⟩ =>
      ⟨fun i => by rw [Matrix.mulVec_smul, he i, smul_zero],
        fun x hx => hw x (fun h0 => hx (by simp [h0]))⟩)

lemma hQ_mulVec_of_isWt {a : Fin 6 → ℤ} {v : (Fin m → Fin 27) → ℚ} (hv : isWt w m a v) (i : Fin 6) :
    (hQ w m i).mulVec v = (a i : ℚ) • v := by
  funext x
  simp only [hQ, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases h0 : v x = 0
  · simp [h0]
  · rw [hv x h0]

lemma Uh_mulVec_scalar {Y : Matrix (Fin m → Fin 27) (Fin m → Fin 27) ℚ} (hY : Y ∈ Uh w m)
    (a : Fin 6 → ℤ) :
    ∃ c : ℚ, ∀ v, isWt w m a v → Y.mulVec v = c • v := by
  induction hY using Algebra.adjoin_induction with
  | mem A hA =>
    obtain ⟨i, rfl⟩ := hA
    exact ⟨(a i : ℚ), fun v hv => hQ_mulVec_of_isWt w m hv i⟩
  | algebraMap r =>
    exact ⟨r, fun v _ => by
      funext x; simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]⟩
  | add A B _ _ ihA ihB =>
    obtain ⟨cA, hcA⟩ := ihA; obtain ⟨cB, hcB⟩ := ihB
    exact ⟨cA + cB, fun v hv => by rw [Matrix.add_mulVec, hcA v hv, hcB v hv, add_smul]⟩
  | mul A B _ _ ihA ihB =>
    obtain ⟨cA, hcA⟩ := ihA; obtain ⟨cB, hcB⟩ := ihB
    exact ⟨cA * cB, fun v hv => by
      rw [← Matrix.mulVec_mulVec, hcB v hv, Matrix.mulVec_smul, hcA v hv, smul_smul, mul_comm]⟩

lemma Up_mulVec_scalar {Z : Matrix (Fin m → Fin 27) (Fin m → Fin 27) ℚ} (hZ : Z ∈ Up w m) :
    ∃ c : ℚ, ∀ v, (∀ i, (eQ w m i).mulVec v = 0) → Z.mulVec v = c • v := by
  induction hZ using Algebra.adjoin_induction with
  | mem A hA =>
    obtain ⟨i, rfl⟩ := hA
    exact ⟨0, fun v hv => by simp [hv i]⟩
  | algebraMap r =>
    exact ⟨r, fun v _ => by
      funext x; simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]⟩
  | add A B _ _ ihA ihB =>
    obtain ⟨cA, hcA⟩ := ihA; obtain ⟨cB, hcB⟩ := ihB
    exact ⟨cA + cB, fun v hv => by rw [Matrix.add_mulVec, hcA v hv, hcB v hv, add_smul]⟩
  | mul A B _ _ ihA ihB =>
    obtain ⟨cA, hcA⟩ := ihA; obtain ⟨cB, hcB⟩ := ihB
    exact ⟨cA * cB, fun v hv => by
      rw [← Matrix.mulVec_mulVec, hcB v hv, Matrix.mulVec_smul, hcA v hv, smul_smul, mul_comm]⟩

lemma fQ_dot_ht_lt {a b : Fin 6 → ℤ} (hge : ht b ≤ ht a) (i : Fin 6)
    (u v : (Fin m → Fin 27) → ℚ) (hu : isWt w m a u) (hv : isWt w m b v) :
    ∀ x, ((fQ w m i).mulVec v) x ≠ 0 → ht (wtW w m x) < ht b := by
  intro x hx
  simp only [Matrix.mulVec, dotProduct] at hx
  obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  have hfne : fQ w m i x y ≠ 0 := left_ne_zero_of_mul hy
  have hvne : v y ≠ 0 := right_ne_zero_of_mul hy
  have hsh := lieQ_wt_shift w m i (-1) x y hfne
  have hwty : wtW w m y = b := hv y hvne
  have hht : ht (wtW w m x) = ht (wtW w m y) - ht (Ctn0 i) := by
    rw [show wtW w m x = fun k => wtW w m y k - Ctn0 i k from funext fun k => by linarith [hsh k]]
    exact ht_sub _ _
  rw [hht, hwty, ht_Ctn0]; omega

lemma Um_dot_eq {X : Matrix (Fin m → Fin 27) (Fin m → Fin 27) ℚ} (hX : X ∈ Um w m)
    (a b : Fin 6 → ℤ) (hge : ht b ≤ ht a) :
    ∃ c : ℚ, ∀ u v, isWt w m a u → isWt w m b v →
      u ⬝ᵥ (X.mulVec v) = if a = b then c * (u ⬝ᵥ v) else 0 := by
  have hwt_shift : ∀ {Y}, Y ∈ Um w m →
      ∃ c : ℚ, ∀ v b0, isWt w m b0 v →
        ∀ x, ((Y - c • 1).mulVec v) x ≠ 0 → ht (wtW w m x) < ht b0 := by
    intro Y hY
    induction hY using Algebra.adjoin_induction with
    | mem A hA =>
      obtain ⟨i, rfl⟩ := hA
      exact ⟨0, fun v b0 hv x hx => by
        simp only [zero_smul, sub_zero] at hx
        exact fQ_dot_ht_lt w m le_rfl i v v hv hv x hx⟩
    | algebraMap r =>
      exact ⟨r, fun v b0 _ x hx => by
        simp [Algebra.algebraMap_eq_smul_one] at hx⟩
    | add A B _ _ ihA ihB =>
      obtain ⟨cA, hcA⟩ := ihA; obtain ⟨cB, hcB⟩ := ihB
      refine ⟨cA + cB, fun v b0 hv x hx => ?_⟩
      have heq : (A + B - (cA + cB) • 1).mulVec v = (A - cA • 1).mulVec v + (B - cB • 1).mulVec v := by
        simp [sub_mul, add_smul, Matrix.add_mulVec, Matrix.sub_mulVec]; abel
      rw [heq] at hx
      by_cases h1 : ((A - cA • 1).mulVec v) x = 0
      · exact hcB v b0 hv x (by simpa [h1] using hx)
      · exact hcA v b0 hv x h1
    | mul A B _ _ ihA ihB =>
      obtain ⟨cA, hcA⟩ := ihA; obtain ⟨cB, hcB⟩ := ihB
      refine ⟨cA * cB, fun v b0 hv x hx => ?_⟩
      have heq : (A * B - (cA * cB) • 1).mulVec v =
          (A - cA • 1).mulVec ((B - cB • 1).mulVec v) +
          cB • ((A - cA • 1).mulVec v) + cA • ((B - cB • 1).mulVec v) := by
        have h1 : (B - cB • 1).mulVec v = B.mulVec v - cB • v := by
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
        have h2 : (A - cA • 1).mulVec v = A.mulVec v - cA • v := by
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
        have h3 : (A - cA • 1).mulVec (B.mulVec v - cB • v) =
            A.mulVec (B.mulVec v) - cB • A.mulVec v - (cA • B.mulVec v - cA • (cB • v)) := by
          rw [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.smul_mulVec,
              Matrix.one_mulVec, smul_sub]
        rw [h1, h2, h3, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            ← Matrix.mulVec_mulVec]
        funext z; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [heq] at hx
      have hdrop : ∀ {w0 : (Fin m → Fin 27) → ℚ},
          (∀ y, w0 y ≠ 0 → ht (wtW w m y) < ht b0) →
          ∀ y, ((A - cA • 1).mulVec w0) y ≠ 0 → ht (wtW w m y) < ht b0 := by
        intro w0 hw0 y hy
        -- decompose w0 into pure weight vectors
        let w_wt (d : Fin 6 → ℤ) : (Fin m → Fin 27) → ℚ := fun z => if wtW w m z = d then w0 z else 0
        have hw0_eq : w0 = ∑ d ∈ Finset.univ.image (wtW w m), w_wt d := by
          funext z; simp only [Finset.sum_apply, w_wt]
          rw [Finset.sum_eq_single (wtW w m z)]
          · simp
          · intro d _ hd; simp [Ne.symm hd]
          · intro h; exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ z)) h
        rw [hw0_eq, Matrix.mulVec_sum] at hy
        obtain ⟨d, hd, hdy⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Finset.sum_apply] using hy)
        have hlt_d : ht d < ht b0 := by
          by_contra hn; push Not at hn
          have h0 : w_wt d = 0 := funext fun z => by
            dsimp only [w_wt]; split_ifs with hz
            · by_contra hne; have := hw0 z hne; rw [hz] at this; omega
            · rfl
          rw [h0, Matrix.mulVec_zero] at hdy; exact hdy rfl
        have hisd : isWt w m d (w_wt d) := fun z hz => by
          dsimp only [w_wt] at hz; split_ifs at hz with h; exact h; exact absurd rfl hz
        exact (hcA (w_wt d) d hisd y hdy).trans hlt_d
      by_cases h1 : ((A - cA • 1).mulVec ((B - cB • 1).mulVec v)) x = 0
      · by_cases h2 : (cB • ((A - cA • 1).mulVec v)) x = 0
        · have h3 : ((B - cB • 1).mulVec v) x ≠ 0 := by
            intro hz; apply hx
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, h2, hz, zero_add, mul_zero]
          exact hcB v b0 hv x h3
        · simp only [Pi.smul_apply, smul_eq_mul] at h2
          exact hcA v b0 hv x (right_ne_zero_of_mul h2)
      · exact hdrop (hcB v b0 hv) x h1
  obtain ⟨c, hc⟩ := hwt_shift hX
  refine ⟨c, fun u v hu hv => ?_⟩
  have horth : u ⬝ᵥ ((X - c • 1).mulVec v) = 0 := by
    simp only [dotProduct]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hux : u x = 0
    · simp [hux]
    · by_cases hrx : ((X - c • 1).mulVec v) x = 0
      · simp [hrx]
      · have hlt := hc v b hv x hrx
        rw [hu x hux] at hlt; omega
  have : u ⬝ᵥ (X.mulVec v) = c * (u ⬝ᵥ v) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul] at horth
    linarith
  rw [this]
  by_cases hab : a = b
  · rw [if_pos hab]
  · rw [if_neg hab]
    have hdot0 : u ⬝ᵥ v = 0 := Finset.sum_eq_zero fun x _ => by
      by_cases hux : u x = 0
      · simp [hux]
      · by_cases hvx : v x = 0
        · simp [hvx]
        · exact absurd ((hu x hux).symm.trans (hv x hvx)) hab
    rw [hdot0, mul_zero]

lemma shapovalov_factor
    (hinj : Function.Injective w)
    (homega : ∃ i : Fin 6, (i = 3 ∨ i = 5) ∧
      ∃ r : Fin 27, ∀ j : Fin 6, w r j = if j = i then 1 else 0)
    (hrefl : ∀ r : Fin 27, ∀ i : Fin 6, ∃ t : Fin 27,
      ∀ j : Fin 6, w t j = w r j - w r i * Ctn0 i j)
    {P : Matrix (Fin m → Fin 27) (Fin m → Fin 27) ℚ} (hP : P ∈ Aq w m)
    (a b : Fin 6 → ℤ) :
    ∃ c : ℚ, ∀ u v, u ∈ hwSub w m a → v ∈ hwSub w m b →
      u ⬝ᵥ (P.mulVec v) = if a = b then c * (u ⬝ᵥ v) else 0 := by
  by_cases hge : ht b ≤ ht a
  · have hPBW := Aq_le_PBW w m hinj homega hrefl hP
    clear hP
    induction hPBW using Submodule.span_induction with
    | mem A hA =>
      obtain ⟨X, hX, Y, hY, Z, hZ, rfl⟩ := hA
      obtain ⟨cX, hcX⟩ := Um_dot_eq w m hX a b hge
      obtain ⟨cY, hcY⟩ := Uh_mulVec_scalar w m hY b
      obtain ⟨cZ, hcZ⟩ := Up_mulVec_scalar w m hZ
      refine ⟨cX * cY * cZ, fun u v hu hv => ?_⟩
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          hcZ v hv.1, Matrix.mulVec_smul, hcY v hv.2, smul_smul,
          Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
          hcX u v hu.2 hv.2]
      split_ifs <;> ring
    | zero => exact ⟨0, fun _ _ _ _ => by simp⟩
    | add A B _ _ ihA ihB =>
      obtain ⟨cA, hcA⟩ := ihA; obtain ⟨cB, hcB⟩ := ihB
      refine ⟨cA + cB, fun u v hu hv => ?_⟩
      rw [Matrix.add_mulVec, dotProduct_add, hcA u v hu hv, hcB u v hu hv]
      split_ifs <;> ring
    | smul r A _ ih =>
      obtain ⟨cA, hcA⟩ := ih
      refine ⟨r * cA, fun u v hu hv => ?_⟩
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hcA u v hu hv]
      split_ifs <;> ring
  · have hgt : ht a ≤ ht b := by omega
    have hPT : P.transpose ∈ Aq w m := transpose_mem_Aq w m hP
    have hne : a ≠ b := fun h => hge (by rw [h])
    refine ⟨0, fun u v hu hv => ?_⟩
    rw [if_neg hne]
    have hdot : u ⬝ᵥ (P.mulVec v) = v ⬝ᵥ (P.transpose.mulVec u) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [hdot]
    have hPBW := Aq_le_PBW w m hinj homega hrefl hPT
    clear hP hPT
    have hzero : ∀ {M}, M ∈ PBW w m → v ⬝ᵥ (M.mulVec u) = 0 := by
      intro M hM
      induction hM using Submodule.span_induction with
      | mem A hA =>
        obtain ⟨X, hX, Y, hY, Z, hZ, rfl⟩ := hA
        obtain ⟨cX, hcX⟩ := Um_dot_eq w m hX b a hgt
        obtain ⟨cY, hcY⟩ := Uh_mulVec_scalar w m hY a
        obtain ⟨cZ, hcZ⟩ := Up_mulVec_scalar w m hZ
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            hcZ u hu.1, Matrix.mulVec_smul, hcY u hu.2, smul_smul,
            Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
            hcX v u hv.2 hu.2, if_neg (Ne.symm hne), mul_zero]
      | zero => simp
      | add A B _ _ ihA ihB => rw [Matrix.add_mulVec, dotProduct_add, ihA, ihB, zero_add]
      | smul r A _ ih => rw [Matrix.smul_mulVec, dotProduct_smul, ih, smul_zero]
    exact hzero hPBW

-- Gram-Schmidt orthogonal basis over ℚ (no square roots needed!)

end RepTheory

end MinusculeConicHelpers
