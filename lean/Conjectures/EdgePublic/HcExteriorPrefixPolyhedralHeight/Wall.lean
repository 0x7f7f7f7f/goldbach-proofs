import Conjectures.EdgePublic.HcExteriorPrefixPolyhedralHeight.Defs

noncomputable section
namespace PrefixH
open Finset
variable {F : Type} [Field F] {N d : ℕ}

private lemma unitBin {D : ℕ} (hD : 0 < D) (x : ℝ) :
    ((⌊(D:ℝ)*x⌋ : ℤ) : ℝ) / D ≤ x ∧
    x < (((⌊(D:ℝ)*x⌋ : ℤ) : ℝ) + 1) / D := by
  have h : (0 : ℝ) < D := by positivity
  exact ⟨(div_le_iff₀ h).mpr (by rw [mul_comm]; exact Int.floor_le _),
    (lt_div_iff₀ h).mpr (by rw [mul_comm]; exact Int.lt_floor_add_one _)⟩

theorem in_cell {D : ℕ} (hD : 0 < D) (β : Fin N → Space d →ₗ[ℝ] ℝ) (x : Space d) :
    ∃ k, x ∈ cell D β k :=
  ⟨fun i => ⌊(D:ℝ)*β i x⌋, fun i => ⟨(unitBin hD (β i x)).1,(unitBin hD (β i x)).2.le⟩⟩

private lemma bin {D : ℕ} {a b : ℝ} (hD : 0 < D)
    (hn : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ k : ℤ, (1-t)*a + t*b = (k:ℝ)/D → a=b) :
    ∃ k : ℤ, ((k:ℝ)/D ≤ a ∧ a ≤ ((k:ℝ)+1)/D) ∧
      ((k:ℝ)/D ≤ b ∧ b ≤ ((k:ℝ)+1)/D) := by
  let k : ℤ := ⌊(D:ℝ) * min a b⌋
  have he : (k:ℝ)/D ≤ min a b ∧ min a b < ((k:ℝ)+1)/D := unitBin hD _
  have hmax : max a b ≤ ((k:ℝ)+1)/D := by
    by_contra! hh
    let r := ((k:ℝ)+1)/D
    have hr : min a b < r := he.2
    have hr' : r < max a b := hh
    have ha : a ≠ b := by rintro rfl; simp at hr hr'; exact (hr.not_ge hr'.le)
    have hn0 : b-a ≠ 0 := sub_ne_zero.mpr ha.symm
    let t := (r-a)/(b-a)
    have ht : t ∈ Set.Ioo (0:ℝ) 1 := by
      rcases ha.lt_or_gt with h|h
      · rw [min_eq_left h.le] at hr
        rw [max_eq_right h.le] at hr'
        exact ⟨div_pos (by linarith) (by linarith),
          (div_lt_one (by linarith : 0 < b-a)).mpr (by linarith)⟩
      · rw [min_eq_right h.le] at hr
        rw [max_eq_left h.le] at hr'
        exact ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),
          (div_lt_one_of_neg (by linarith : b-a < 0)).mpr (by linarith)⟩
    apply ha (hn t ht (k+1) ?_)
    push_cast
    change (1-(r-a)/(b-a))*a + (r-a)/(b-a)*b = r
    field_simp
    ring
  exact ⟨k,⟨he.1.trans (min_le_left _ _),(le_max_left _ _).trans hmax⟩,
    he.1.trans (min_le_right _ _),(le_max_right _ _).trans hmax⟩

theorem shared {D : ℕ} (hD : 0 < D) (β : Fin N → Space d →ₗ[ℝ] ℝ) (a b : Space d)
    (f : ℝ → Fin N → ℝ)
    (hc : ∀ t, (Set.ncard {i : Fin N | ∃ k : ℤ, f t i=(k:ℝ)/D}) =
      Set.ncard {i : Fin N | ∃ k : ℤ, β i ((1-t) • a+t • b)=(k:ℝ)/D})
    (hp : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ i : Fin N, ∀ k : ℤ,
      f t i=(k:ℝ)/D → ∀ s ∈ Set.Ioo (0:ℝ) 1, f s i=(k:ℝ)/D) :
    ∃ k, a ∈ cell D β k ∧ b ∈ cell D β k := by
  classical
  let e : Fin N × ℤ → ℝ := fun (i,k) => ((k:ℝ)/D - β i a) / (β i b - β i a)
  obtain ⟨s,hs,hn⟩ : ∃ s ∈ Set.Ioo (0:ℝ) 1, s ∉ Set.range e := by
    by_contra! h
    have : (Set.Ioo (0:ℝ) 1).Countable :=
      (Set.countable_range e).mono (fun s hs => h s hs)
    simp at this
    linarith
  let B := fun t : ℝ => {i : Fin N | ∃ k : ℤ, β i ((1-t) • a + t • b)=(k:ℝ)/D}
  have const (i : Fin N) (hi : i ∈ B s) : β i a = β i b := by
    by_contra he
    obtain ⟨k,hk⟩ := hi
    simp only [map_add, map_smul, smul_eq_mul] at hk
    apply hn
    refine ⟨(i,k),?_⟩
    change ((k:ℝ)/D - β i a) / (β i b - β i a) = s
    rw [div_eq_iff (sub_ne_zero.mpr (Ne.symm he))]
    linarith
  have same (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) : B s = B t := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · intro i hi
      have he := const i hi
      obtain ⟨k,hk⟩ := hi
      refine ⟨k,?_⟩
      rw [← hk]
      simp only [map_add, map_smul, smul_eq_mul, he]
      ring
    · change Set.ncard {i : Fin N | ∃ k : ℤ, β i ((1-t) • a+t • b)=(k:ℝ)/D} ≤
        Set.ncard {i : Fin N | ∃ k : ℤ, β i ((1-s) • a+s • b)=(k:ℝ)/D}
      rw [← hc, ← hc]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro i ⟨k,hk⟩
      exact ⟨k,hp t ht i k hk s hs⟩
  have h i (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) (k : ℤ)
      (hk : (1-t)*β i a + t*β i b=(k:ℝ)/D) : β i a = β i b := by
    apply const i
    rw [same t ht]
    exact ⟨k,by simpa only [map_add, map_smul, smul_eq_mul] using hk⟩
  choose k h₁ h₂ using fun i => bin hD (h i)
  exact ⟨k, h₁, h₂⟩

end PrefixH
