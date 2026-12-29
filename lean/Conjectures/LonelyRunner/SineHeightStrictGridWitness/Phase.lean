import Conjectures.LonelyRunner.SineHeightStrictGridWitness.Defs

-- Adapted from tiphereth-a's GeneralTentFourierHeightBound, replacing continuous
-- transference by a phase in the rational annihilator with a prescribed margin.
open Finset FiniteSpeed
noncomputable section
namespace SGrid

private def Missing {n : ℕ} (w : Fin n → ℕ) (H : ℕ) :=
  ¬ ∃ x, annih w H x ∧ ∀ i, 1 / (n : ℝ) ≤ gap (x i)

private theorem excludeAux {n H : ℕ} (hn : 2 ≤ n)
    (base : Base n) (w : Fin n → ℕ) (hw : ∀ i, 0 < w i)
    (avoid : Missing w H)
    (c : Fin n → ℤ) (hc : perps w H c) (v : Fin n) (hv : c v = 0) :
    c = 0 := by
  by_contra h
  obtain ⟨u,hu⟩ : ∃ i, c i ≠ 0 := by
    by_contra! he
    exact h (funext he)
  let C : Fin n → Fin 2 → ℤ := fun i => ![c i, (w i:ℤ)]
  have hnz : ∀ i, ∃ j, C i j ≠ 0 := fun i =>
    ⟨1,by change (w i:ℤ) ≠ 0; exact_mod_cast (hw i).ne'⟩
  obtain ⟨z,hz,hlt⟩ := collide C hnz 0 u v hu hv
  let y := fun i => dot (C i) z
  have hyp : perps w H y := by
    intro a ha
    have he : ∀ i, y i = c i * z 0 + (w i:ℤ) * z 1 := by
      intro i
      simp [y,dot,C,Fin.sum_univ_two]
    simp_rw [he,mul_add,← mul_assoc]
    rw [sum_add_distrib,← sum_mul,← sum_mul,hc a ha,ha.2,zero_mul,zero_mul,add_zero]
  obtain ⟨s,_,hs⟩ := ints base (by omega : 0 < n) y hz hlt
  apply avoid

  refine ⟨fun i => (y i : ℝ) * s, ?_, ?_⟩
  · intro a ha
    simp_rw [← mul_assoc]
    rw [← sum_mul]
    have eq : (∑ i, (a i : ℝ) * (y i : ℝ)) = 0 := by exact_mod_cast hyp a ha
    rw [eq, zero_mul]
  intro i
  refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) (hs i)
  change ↑((univ.image fun i => (dot (C i) z).natAbs).card) + (1:ℝ) ≤ n
  exact_mod_cast (Nat.succ_le_iff.mpr hlt)

private theorem fullAux {n H : ℕ} (hn : 2 ≤ n)
    (base : Base n) (w : Fin n → ℕ) (hw : ∀ i, 0 < w i)
    (avoid : Missing w H)
    (v : Fin n) :
    space w H ⊔ Submodule.span ℚ {unitRow v} = ⊤ := by
  by_contra h
  let U := space w H ⊔ Submodule.span ℚ {unitRow v}
  obtain ⟨f,hf,hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (show U < ⊤ from lt_top_iff_ne_top.mpr h) (by infer_instance)
  have h0 (y) (hy : y ∈ U) : f y = 0 := by
    have hy' : f y ∈ U.map f := ⟨y,hy,rfl⟩
    rw [hmap] at hy'
    exact hy'
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ) (fun i => f (unitRow i))
  have hb0 : (b.val:ℚ) ≠ 0 := by exact_mod_cast (nonZeroDivisors.ne_zero b.property)
  have he : ∀ i, ∃ a : ℤ, (a:ℚ) = (b.val:ℚ) * f (unitRow i) := by
    intro i
    obtain ⟨a,ha⟩ := hb i
    change (a:ℚ) = b.val • f (unitRow i) at ha
    rw [zsmul_eq_mul] at ha
    exact ⟨a,ha⟩
  choose c hc using he
  have hcv : c v = 0 := by
    have h1 : unitRow v ∈ U := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    have h2 := hc v
    rw [h0 _ h1,mul_zero] at h2
    exact_mod_cast h2
  have hc' : perps w H c := by
    intro z hz
    have hmem : (fun i => (z i:ℚ)) ∈ U :=
      Submodule.mem_sup_left (Submodule.subset_span ⟨z,hz,fun i => rfl⟩)
    have hz0 := h0 _ hmem
    rw [write_dual] at hz0
    have h3 : (∑ i, (z i:ℚ) * (c i:ℚ)) = 0 := by
      simp_rw [hc,mul_left_comm _ (b.val:ℚ)]
      rw [← mul_sum,hz0,mul_zero]
    exact_mod_cast h3
  have hcz := excludeAux hn base w hw avoid c hc' v hcv
  have hf' (i) : f (unitRow i) = 0 := by
    have h1 := hc i
    rw [hcz,Pi.zero_apply,Int.cast_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hb0
  apply hf
  apply LinearMap.ext
  intro x
  rw [write_dual]
  simp [hf']


theorem phase_aux {n H : ℕ} (hn : 2 ≤ n) (base : Base n) (w : Fin n → ℕ)
    (hw : ∀ i, 0 < w i) (h : Module.finrank ℚ (space w H) < n-1) :
    ∃ x, annih w H x ∧ ∀ i, 1 / (n : ℝ) ≤ gap (x i) := by
  by_contra hh
  let v : Fin n := ⟨0, by omega⟩
  have hf := fullAux (H:=H) hn base w hw hh v
  have hunit : unitRow v ≠ 0 := by
    intro h
    simpa [unitRow] using congrFun h v
  have he := Submodule.finrank_sup_add_finrank_inf_eq (space w H) (Submodule.span ℚ {unitRow v})
  rw [hf,finrank_span_singleton hunit] at he
  simp only [finrank_top, Module.finrank_pi, Fintype.card_fin] at he
  omega

end SGrid
