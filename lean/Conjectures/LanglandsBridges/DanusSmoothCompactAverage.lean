import Mathlib

namespace SmoothCompactAverage

variable {K V W : Type} [Group K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

private noncomputable def mean {s : Set V} (h : s.Finite) : V :=
  (h.toFinset.card : ℂ)⁻¹ • ∑ y ∈ h.toFinset, y

private theorem move (ρ : Representation ℂ K V) (x : V)
    (h : (Set.range fun g : K => ρ g x).Finite) (g : K) {y : V}
    (hy : y ∈ h.toFinset) : ρ g y ∈ h.toFinset := by
  obtain ⟨k, rfl⟩ := h.mem_toFinset.mp hy
  exact h.mem_toFinset.mpr ⟨g * k, by simp only [map_mul, mul_apply_eq_comp]⟩

/-- The fibers over an orbit are translates of the fiber over its base point. -/
private theorem map_mean (σ : Representation ℂ K W) (ρ : Representation ℂ K V)
    (x : W) (f : W →ₗ[ℂ] V) (hf : ∀ g z, f (σ g z) = ρ g (f z))
    (hs : (Set.range fun g : K => σ g x).Finite)
    (ht : (Set.range fun g : K => ρ g (f x)).Finite) :
    f (mean hs) = mean ht := by
  classical
  let s := hs.toFinset
  let t := ht.toFinset
  let F := fun y => s.filter fun z => f z = y
  let n := (F (f x)).card
  have hm : ∀ z ∈ s, f z ∈ t := by
    intro z hz
    obtain ⟨g, rfl⟩ := hs.mem_toFinset.mp hz
    exact ht.mem_toFinset.mpr ⟨g, (hf g x).symm⟩
  have cardF : ∀ y ∈ t, (F y).card = n := by
    intro y hy
    obtain ⟨g, rfl⟩ := ht.mem_toFinset.mp hy
    symm
    refine Finset.card_nbij' (σ g) (σ g⁻¹) ?_ ?_
      (fun z _ => σ.inv_self_apply g z) (fun z _ => σ.self_inv_apply g z)
    · intro z hz
      obtain ⟨hzs, he⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨move σ x hs g hzs, by rw [hf, he]⟩
    · intro z hz
      obtain ⟨hzs, he⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨move σ x hs g⁻¹ hzs, by rw [hf, he, ρ.inv_self_apply]⟩
  have hn : (n : ℂ) ≠ 0 := by
    have hn' : 0 < n := Finset.card_pos.mpr
      ⟨x, Finset.mem_filter.mpr ⟨hs.mem_toFinset.mpr ⟨1, by simp⟩, rfl⟩⟩
    exact_mod_cast hn'.ne'
  have hc : s.card = n * t.card := by
    calc
      s.card = ∑ y ∈ t, (F y).card := Finset.card_eq_sum_card_fiberwise (f := f) hm
      _ = ∑ _y ∈ t, n := Finset.sum_congr rfl cardF
      _ = n * t.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hsum : ∑ z ∈ s, f z = (n : ℂ) • ∑ y ∈ t, y := by
    rw [← Finset.sum_fiberwise_of_maps_to' hm (fun y => y), Finset.smul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.sum_const, Nat.cast_smul_eq_nsmul, cardF y hy]
  unfold mean
  rw [map_smul, map_sum, hsum, hc, Nat.cast_mul, smul_smul, mul_inv_rev,
    inv_mul_cancel_right₀ hn]

-- Average both coordinates and their sum over the same orbit of pairs.
private theorem mean_add [TopologicalSpace K] [CompactSpace K] (ρ : Representation ℂ K V)
    (hloc : ∀ x : V, IsLocallyConstant (fun g : K => ρ g x))
    (H : ∀ x : V, (Set.range fun g : K => ρ g x).Finite)
    (x y : V) : mean (H (x + y)) = mean (H x) + mean (H y) := by
  let a := LinearMap.fst ℂ V V
  let b := LinearMap.snd ℂ V V
  have hxy : (Set.range fun g : K => ρ.prod ρ g (x, y)).Finite :=
    ((hloc x).prodMk (hloc y)).range_finite
  have ha := map_mean (ρ.prod ρ) ρ (x, y) a (fun _ _ => rfl) hxy (H x)
  have hb := map_mean (ρ.prod ρ) ρ (x, y) b (fun _ _ => rfl) hxy (H y)
  have hab := map_mean (ρ.prod ρ) ρ (x, y) (a + b)
    (fun g z => (map_add (ρ g) z.1 z.2).symm) hxy (H (x + y))
  exact hab.symm.trans (congrArg₂ (· + ·) ha hb)

private theorem mean_smul (ρ : Representation ℂ K V)
    (H : ∀ x : V, (Set.range fun g : K => ρ g x).Finite)
    (c : ℂ) (x : V) : mean (H (c • x)) = c • mean (H x) := by
  let f : Module.End ℂ V := c • (LinearMap.id : Module.End ℂ V)
  have hf : ∀ (g : K) (z : V), f (ρ g z) = ρ g (f z) := fun g z =>
    (map_smul (ρ g) c z).symm
  exact (map_mean ρ ρ x f hf (H x) (H (c • x))).symm

end SmoothCompactAverage

open SmoothCompactAverage

theorem Conjectures.LanglandsBridges.DanusSmoothCompactAverage : (by
  classical
  exact
    ∀ (K V : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
      [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ K V),
      (∀ x : V, IsLocallyConstant (fun g : K => ρ g x)) →
      let O := fun x => Set.range (fun g : K => ρ g x)
      (∀ x, (O x).Finite) ∧
      ∃ p : Module.End ℂ V, p * p = p ∧
        (∀ x, ∀ h : (O x).Finite,
          p x = ((h.toFinset.card : ℂ)⁻¹) • ∑ y ∈ h.toFinset, y) ∧
        (∀ g, p * ρ g = p ∧ ρ g * p = p) ∧
        (∀ x, p x = x ↔ ∀ g, ρ g x = x) ∧
        (∀ x, p x ∈ Submodule.span ℂ (O x)) ∧
        ∀ T : Module.End ℂ V, (∀ g, Commute T (ρ g)) → Commute T p) := by
  classical
  intro K V _ _ _ _ _ _ ρ hloc
  let O := fun x : V => Set.range (fun g : K => ρ g x)
  have H : ∀ x, (O x).Finite := fun x => (hloc x).range_finite
  let p : Module.End ℂ V :=
    { toFun := fun x => mean (H x)
      map_add' := mean_add ρ hloc H
      map_smul' := mean_smul ρ H }
  have hleft (g : K) (x : V) : ρ g (p x) = p x := by
    change ρ g (mean (H x)) = mean (H x)
    unfold mean
    rw [map_smul, map_sum]
    congr 1
    exact Finset.sum_nbij' (ρ g) (ρ g⁻¹)
      (fun _ hy => move ρ x (H x) g hy) (fun _ hy => move ρ x (H x) g⁻¹ hy)
      (fun y _ => ρ.inv_self_apply g y) (fun y _ => ρ.self_inv_apply g y)
      (fun _ _ => rfl)
  have hright (g : K) (x : V) : p (ρ g x) = p x := by
    have he : (H (ρ g x)).toFinset = (H x).toFinset := by
      ext y
      rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨k * g, by simp only [map_mul, mul_apply_eq_comp]⟩
      · rintro ⟨k, rfl⟩
        exact ⟨k * g⁻¹, by simp only [map_mul, mul_apply_eq_comp, ρ.inv_self_apply]⟩
    change mean (H (ρ g x)) = mean (H x)
    unfold mean
    rw [he]
  have hfixed (x : V) : p x = x ↔ ∀ g, ρ g x = x := by
    constructor
    · intro hx g
      simpa only [hx] using hleft g x
    · intro hx
      have he : (H x).toFinset = {x} := by
        ext y
        rw [Set.Finite.mem_toFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨g, rfl⟩
          exact hx g
        · rintro rfl
          exact ⟨1, hx 1⟩
      change mean (H x) = x
      simp [mean, he]
  refine ⟨H, p, ?_, fun _ _ => rfl, ?_, hfixed, ?_, ?_⟩
  · exact LinearMap.ext fun x => (hfixed (p x)).mpr fun g => hleft g x
  · exact fun g => ⟨LinearMap.ext (hright g), LinearMap.ext (hleft g)⟩
  · intro x
    change mean (H x) ∈ Submodule.span ℂ (O x)
    unfold mean
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun y hy =>
      Submodule.subset_span ((H x).mem_toFinset.mp hy))
  · intro T hT
    exact LinearMap.ext fun x => map_mean ρ ρ x T
      (fun g z => LinearMap.congr_fun (hT g).eq z) (H x) (H (T x))
