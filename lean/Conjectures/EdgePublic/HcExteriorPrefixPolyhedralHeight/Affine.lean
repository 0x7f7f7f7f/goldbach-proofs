import Conjectures.EdgePublic.HcExteriorPrefixPolyhedralHeight.Defs

noncomputable section
namespace PrefixH

private theorem shift_grid {D : ℕ} (x : ℝ) (z : ℤ) :
    (∃ k : ℤ, x + (z:ℝ)/D = (k:ℝ)/D) ↔ ∃ k : ℤ, x = (k:ℝ)/D := by
  constructor
  · rintro ⟨k,h⟩
    refine ⟨k-z, ?_⟩
    rw [Int.cast_sub, sub_div, eq_sub_iff_add_eq]
    exact h
  · rintro ⟨k,h⟩
    exact ⟨k+z, by rw [h, Int.cast_add, add_div]⟩

theorem affine : ∀ (N d D : ℕ) (S : Fin (N+1) → Space d → ℝ)
 (β : Fin N → Space d →ₗ[ℝ] ℝ), 0 < D →
 let X := Space d
 let cell := cell D β
 let u := inc S
 let h := height D S
 (∀ k : Fin N → ℤ, (cell k).Nonempty →
      ∃ (A : X ≃ᵃ[ℝ] X) (p : Equiv.Perm (Fin N)) (z : Fin N → ℤ),
        (∀ i x, β i (A x)=β (p i) x+(z i:ℝ)/(D:ℝ)) ∧
        ∀ x ∈ cell k, ∃ e : Equiv.Perm (Fin N), ∀ i, u x i=β (e i) (A x)) →
 (∀ (k : ℤ) (x : ℝ), (k:ℝ)/D ≤ x → x ≤ ((k:ℝ)+1)/D →
 phi D x = ((k:ℝ)^2+(2*(k:ℝ)+1)*((D:ℝ)*x-k))/(D:ℝ)^2) →
    (∀ k : Fin N → ℤ, ∀ x ∈ cell k, ∀ y ∈ cell k, ∀ t ∈ Set.Icc (0:ℝ) 1,
      h ((1-t) • x+t • y)=(1-t)*h x+t*h y) ∧
    (∀ x : X,
      (Set.ncard {i : Fin N | ∃ k : ℤ, u x i=(k:ℝ)/(D:ℝ)})=
      (Set.ncard {i : Fin N | ∃ k : ℤ, β i x=(k:ℝ)/(D:ℝ)})) := by
  intro N d D S β hd
  dsimp only
  intro hc hp
  constructor
  · intro k x hx y hy t ht
    obtain ⟨A,p,z,hA,he⟩ := hc k ⟨x,hx⟩
    have hsum (w : Space d) (hw : w ∈ cell D β k) :
        height D S w = ∑ i, phi D (β i (A w)) := by
      obtain ⟨e,he'⟩ := he w hw
      unfold height
      simp_rw [he']
      exact Equiv.sum_comp e (fun i => phi D (β i (A w)))
    let m := (1-t) • x + t • y
    have hm : m ∈ cell D β k := by
      intro i
      unfold m
      rw [map_add, map_smul, map_smul]
      exact (convex_Icc (𝕜 := ℝ) _ _) (hx i) (hy i) (sub_nonneg.mpr ht.2) ht.1 (by ring)
    rw [hsum m hm, hsum x hx, hsum y hy, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    let j := k (p i) + z i
    have hj (w : Space d) (hw : w ∈ cell D β k) :
        (j:ℝ)/D ≤ β i (A w) ∧ β i (A w) ≤ ((j:ℝ)+1)/D := by
      unfold j
      rw [hA, Int.cast_add, add_div, add_right_comm, add_div]
      exact ⟨add_le_add_left (hw (p i)).1 _, add_le_add_left (hw (p i)).2 _⟩
    rw [hp j _ (hj m hm).1 (hj m hm).2, hp j _ (hj x hx).1 (hj x hx).2,
      hp j _ (hj y hy).1 (hj y hy).2, hA, hA, hA]
    unfold m
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  · intro x
    let k : Fin N → ℤ := fun i => ⌊(D:ℝ)*β i x⌋
    have hx : x ∈ cell D β k := by
      have hD : (0:ℝ) < D := by exact_mod_cast hd
      intro i
      rw [div_le_iff₀ hD, le_div_iff₀ hD, mul_comm (β i x)]
      exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
    obtain ⟨A,p,z,hA,he⟩ := hc k ⟨x,hx⟩
    obtain ⟨e,he'⟩ := he x hx
    have heq (i : Fin N) : (∃ j : ℤ, inc S x i = (j:ℝ)/D) ↔
        ∃ j : ℤ, β ((e.trans p) i) x = (j:ℝ)/D := by
      rw [he', hA, Equiv.trans_apply]
      exact shift_grid _ _
    refine Set.ncard_congr (fun i _ => (e.trans p) i) (fun i hi => (heq i).mp hi)
      (fun _ _ _ _ h => (e.trans p).injective h) ?_
    intro j hj
    obtain ⟨i,rfl⟩ := (e.trans p).surjective j
    exact ⟨i,(heq i).mpr hj,rfl⟩

end PrefixH
