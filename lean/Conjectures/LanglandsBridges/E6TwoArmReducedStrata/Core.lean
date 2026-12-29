import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Common

noncomputable section
open scoped Classical
namespace ETS

private theorem core_coord_zero : ∀ p ∈ core, p 3 = 0 ∧ p 5 = 0 := by
  decide +kernel

private theorem core_zero_length (a b : ℕ) {p : D} (hp : p ∈ core) :
    short a b p = 0 := by
  obtain ⟨h3, h5⟩ := core_coord_zero p hp
  simp [short, h3, h5]

private theorem core_keep_length (a b : ℕ) (r : D) {p : D} (hp : p ∈ core) :
    short a b (r - p) = short a b r := by
  obtain ⟨h3, h5⟩ := core_coord_zero p hp
  simp [short, h3, h5]

-- A core step can move an outer root only once in the same direction.
private theorem core_x_step :
    ∀ p ∈ core, ∀ r ∈ xs, rt (r - p) → r - p ∈ xs ∧ ¬rt (r - p - p) := by
  unfold rt
  decide +kernel

private theorem core_w_step :
    ∀ p ∈ core, ∀ r ∈ ws, rt (r - p) → r - p ∈ ws ∧ ¬rt (r - p - p) := by
  unfold rt
  decide +kernel

private theorem core_z_step :
    ∀ p ∈ core, ∀ r ∈ zs, rt (r - p) → r - p ∈ zs ∧ ¬rt (r - p - p) := by
  unfold rt
  decide +kernel

private theorem core_step {p r : D} (hp : p ∈ core) (hr : r ∈ roots)
    (hc : r ∉ core) (h : rt (r - p)) :
    r - p ∈ roots ∧ ¬rt (r - p - p) := by
  simp only [roots, List.mem_append] at hr ⊢
  rcases hr with ((hx|hw)|hz)|hr
  · obtain ⟨he, hn⟩ := core_x_step p hp r hx h
    exact ⟨.inl (.inl (.inl he)), hn⟩
  · obtain ⟨he, hn⟩ := core_w_step p hp r hw h
    exact ⟨.inl (.inl (.inr he)), hn⟩
  · obtain ⟨he, hn⟩ := core_z_step p hp r hz h
    exact ⟨.inl (.inr he), hn⟩
  · exact (hc hr).elim

variable {k : Type} [Field k]

private theorem core_remove_one {a b : ℕ} (len : D → ℕ) (x : Coord k) (f : Rws k)
    {p : D} (hp : p ∈ core)
    (h : ∀ r ∈ roots, Polynomial.X ^ short a b r ∣ (act len x f p).1 r) :
    ∀ r ∈ roots, Polynomial.X ^ short a b r ∣ f.1 r := by
  intro r hr
  by_cases h0 : short a b r = 0
  · simp [h0]
  have hc : r ∉ core := fun h' => h0 (core_zero_length a b h')
  have hne : r ≠ p := fun e => hc (e.symm ▸ hp)
  have h1 := h r hr
  simp only [act, applyOne, hne, ↓reduceIte, add_zero] at h1
  by_cases hrt : rt (r - p)
  · obtain ⟨hrp, hn⟩ := core_step hp hr hc hrt
    have hs := core_keep_length a b r hp
    have he : r - p ≠ p := fun e => h0 (hs.symm.trans (e.symm ▸ core_zero_length a b hp))
    have h2 := h (r - p) hrp
    simp only [hs, act, applyOne, hn, he, ↓reduceIte, add_zero] at h2
    simp only [hrt, ↓reduceIte] at h1
    simpa only [add_sub_cancel_right] using
      dvd_sub h1 (dvd_mul_of_dvd_right h2 (jet len x p))
  · simpa only [hrt, ↓reduceIte, add_zero] using h1

theorem core_remove {k : Type} [Field k] {a b : ℕ} (len : D → ℕ) (x : Coord k) (f : Rws k)
    (h : ∀ r ∈ roots, Polynomial.X ^ short a b r ∣ (core.foldl (act len x) f).1 r) :
    ∀ r ∈ roots, Polynomial.X ^ short a b r ∣ f.1 r := by
  suffices ∀ L : List D, L ⊆ core → ∀ u : Rws k,
      (∀ r ∈ roots, Polynomial.X ^ short a b r ∣ (L.foldl (act len x) u).1 r) →
      ∀ r ∈ roots, Polynomial.X ^ short a b r ∣ u.1 r from this core (by rfl) f h
  intro L
  induction L with
  | nil => exact fun _ _ hu => hu
  | cons p L ih =>
    intro hL u hu
    apply core_remove_one len x u (p := p) (hL (by simp))
    exact ih (fun _ ht => hL (List.mem_cons_of_mem _ ht)) (act len x u p) hu

theorem core_short {k : Type} [Field k] (a b : ℕ) (x : Coord k) (f : Rws k) :
    core.foldl (act (short a b) x) f = f := by
  suffices ∀ L : List D, L ⊆ core → L.foldl (act (short a b) x) f = f from
    this core (by rfl)
  intro L
  induction L with
  | nil => exact fun _ => rfl
  | cons p L ih =>
    intro hL
    have hp : p ∈ core := hL (by simp)
    have hstep : act (short a b) x f p = f := by
      simp [act, jet, core_zero_length a b hp, pack, applyOne]
    rw [List.foldl_cons, hstep]
    exact ih (fun _ ht => hL (List.mem_cons_of_mem _ ht))

end ETS
