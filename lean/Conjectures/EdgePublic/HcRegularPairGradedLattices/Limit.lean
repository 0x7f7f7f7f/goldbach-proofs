import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace RegPair
open Filter Topology

private theorem cancel_mass (q : ℝ) (hq : 1 < q) (s c m : ℕ) (hc : c ≤ s) :
    q ^ (s*m) * q ^ (-(((s-c)*m : ℕ) : ℝ)) = q ^ (c*m) := by
  have hq' : 0 < q := by linarith
  rw [Real.rpow_neg hq'.le, Real.rpow_natCast,
    show s*m = c*m + (s-c)*m by rw [← Nat.add_mul, Nat.add_sub_of_le hc],
    pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq'.ne'), mul_one]

theorem limit : ∀ (F E G I:Type) [NontriviallyNormedField F] [NormedAddCommGroup E] [NormedSpace F E]
 [Group G] [Fintype I] [DecidableEq I] (O:I → Set E) (i:I) (e:E)
 (ad:G →* (E ≃ₗ[F] E)) (d:Fˣ →* G) (π:Fˣ)
 (dim:I → ℕ) (r c:ℕ) (q:ℝ) (a:I → ℂ) (rank:ℕ → ℕ)
 (σ:ℕ → Equiv.Perm I) (mass:ℕ → I → ℝ) (L:Set E),
 (∀ j k,j≠k → Disjoint (O j) (O k)) →
 (∀ j k,j≠k → (O j∩closure (O k)).Nonempty → dim j<dim k) →
 e∈O i → dim i=2*r → (∀ j,dim j≤2*r) →
 (∀ g,ad g e∈O i) → (∀ t:Fˣ,ad (d t) e=(t:F)^(-2:ℤ) • e) →
 ‖(π:F)‖<1 → 1<q → IsCompact L →
 (∀ s:ℕ,∀ j,O (σ s j)=(fun x:E => (π:F)^(2*s) • x) '' O j) →
 (∀ s:ℕ,∀ j,mass s j≠0 → ∃ x∈L,e+(π:F)^(s-c) • x∈O j) →
 (∃ k,∀ s≥k,mass s i=q^(-(((s-c)*dim i:ℕ):ℝ)) ∧
  (rank s:ℂ)=∑ j,a j*(q^(s*dim j):ℝ)*mass s (σ s j)) →
 (∀ j,j≠i → e∉closure (O j)) ∧
 (∀ s:ℕ,σ s i=i ∧ (π:F)^(2*s) • e∈O i) ∧
 ∃ k,∀ s≥k,(rank s:ℂ)=a i*(q^(c*dim i):ℝ) ∧ (a i=0 → rank s=0) := by
  intro F E G I _ _ _ _ _ _ O i e ad d π dim r c q a rank σ mass L
    hd hb he hi hmax ho ht hp hq hL him hm hr
  have hsep : ∀ j, j ≠ i → e ∉ closure (O j) := by
    intro j hj hj'
    exact (not_lt_of_ge ((hmax j).trans_eq hi.symm)) (hb i j hj.symm ⟨e, he, hj'⟩)
  have hfix : ∀ s : ℕ, σ s i = i ∧ (π:F)^(2*s) • e ∈ O i := by
    intro s
    have h := ho (d ((π^s)⁻¹))
    rw [ht, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, inv_zpow, zpow_neg,
      inv_inv, zpow_ofNat, ← pow_mul, Nat.mul_comm s] at h
    refine ⟨?_, h⟩
    by_contra hne
    apply Set.disjoint_left.mp (hd _ _ hne) _ h
    rw [him]
    exact ⟨e, he, rfl⟩
  refine ⟨hsep, hfix, ?_⟩
  obtain ⟨C,hC⟩ := hL.isBounded.exists_norm_le
  have hlim : Tendsto (fun s : ℕ => ‖(π:F)‖^(s-c) * C) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (norm_nonneg (π:F)) hp).comp (tendsto_sub_atTop_nat c)).mul_const C
  have hzero : ∀ᶠ s : ℕ in atTop, ∀ j, j ≠ i → mass s j = 0 := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ hn => (hn hj).elim
    obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp
      (isClosed_closure.isOpen_compl.mem_nhds (hsep j hj))
    filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with s hs
    intro _
    by_contra hne
    obtain ⟨x,hx,hmem⟩ := hm s j hne
    apply hsub _ (subset_closure hmem)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_pow]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hC x hx) (by positivity)) hs
  obtain ⟨k,hk⟩ := hr
  apply eventually_atTop.mp
  filter_upwards [hzero, eventually_ge_atTop k, eventually_ge_atTop c] with s hz hsk hsc
  obtain ⟨hmass,hsum⟩ := hk s hsk
  have hmain : (rank s : ℂ) = a i * (q^(c*dim i):ℝ) := by
    rw [hsum, sum_eq_single_of_mem i (mem_univ i)]
    · rw [(hfix s).1, hmass, mul_assoc, ← Complex.ofReal_mul, cancel_mass q hq s c _ hsc]
    · intro j _ hj
      have hji : σ s j ≠ i := fun h => hj ((σ s).injective (h.trans (hfix s).1.symm))
      rw [hz _ hji, Complex.ofReal_zero, mul_zero]
  refine ⟨hmain, fun ha => ?_⟩
  rw [ha, zero_mul] at hmain
  exact_mod_cast hmain

end RegPair
