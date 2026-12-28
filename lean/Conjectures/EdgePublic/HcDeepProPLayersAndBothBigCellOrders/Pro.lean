import Mathlib

noncomputable section
open Finset
open scoped Classical

namespace Deep

private theorem gain {R : Type} [Ring R] (w : R → WithTop ℝ)
    (hz : w 0 = ⊤)
    (ha : ∀ (t : ℝ) (A B : R), (t : WithTop ℝ) < w A → (t : WithTop ℝ) < w B →
      (t : WithTop ℝ) < w (A+B))
    (hm : ∀ (t u : ℝ) (A B : R), (t : WithTop ℝ) < w A → (u : WithTop ℝ) < w B →
      ((t+u : ℝ) : WithTop ℝ) < w (A*B))
    (p : ℕ) (δ : ℝ) (hd : 0 < δ) (hp : (δ : WithTop ℝ) < w (p • (1:R)))
    (t : ℝ) (ht : δ ≤ t) (A : R) (h : (t : WithTop ℝ) < w (A-1)) :
    ((t+δ : ℝ) : WithTop ℝ) < w (A^p-1) := by
  have step (k : ℕ) : (t : WithTop ℝ) < w (A^k-1) ∧
      ((t+δ : ℝ) : WithTop ℝ) < w (A^k-1-k • (A-1)) := by
    induction k with
    | zero => simp [hz]
    | succ k ih =>
      have hc := hm t δ _ _ ih.1 (lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht) h)
      constructor
      · have hc' := lt_trans (WithTop.coe_lt_coe.mpr (lt_add_of_pos_right t hd)) hc
        convert ha t _ _ (ha t _ _ ih.1 h) hc' using 2
        rw [pow_succ]
        noncomm_ring
      · convert ha (t+δ) _ _ ih.2 hc using 2
        rw [pow_succ, succ_nsmul]
        noncomm_ring
  have hl := hm t δ _ _ h hp
  rw [mul_smul_comm, mul_one] at hl
  simpa only [sub_add_cancel] using ha (t+δ) _ _ (step p).2 hl

theorem pro : ∀ (F G : Type) [Field F] [TopologicalSpace F] [IsTopologicalRing F]
      [T2Space F] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [MeasurableSpace G] [BorelSpace G]
      (v : AddValuation F (WithTop ℝ)) (n d p e : ℕ) [Fact p.Prime]
      (ρ : G →* (Matrix (Fin n) (Fin n) F)ˣ)
      (b : Fin n → ℚ) (mu : Fin n → (Fin d → ℝ) →ₗ[ℝ] ℝ)
      (N I : Subgroup G) [MulAction N (Fin d → ℝ)]
      (C : Set (Fin d → ℝ)) (ord : (Fin d → ℚ) → Fin n → Fin n)
      (Up Levi Down : (Fin n → Fin n) → Subgroup G),
    let X := Fin d → ℝ
    let Mat := Matrix (Fin n) (Fin n) F
    let r := fun g : G => (↑(ρ g):Mat)
    let w := fun (x : X) (M : Mat) => Finset.univ.inf
      (fun ij : Fin n × Fin n => v (M ij.1 ij.2)+
        (((b ij.1:ℝ)+mu ij.1 x-((b ij.2:ℝ)+mu ij.2 x):ℝ):WithTop ℝ))
    let small := fun (m : ℕ) (x : X) => {g : G | (m:WithTop ℝ)<w x (r g-1)}
    (0:WithTop ℝ)<v (p:F) →
    ((∀ x (t : ℝ) (A B : Mat), (t:WithTop ℝ)<w x A → (t:WithTop ℝ)<w x B →
      (t:WithTop ℝ)<w x (A+B)) ∧
    (∀ x (t u : ℝ) (A B : Mat), (t:WithTop ℝ)<w x A → (u:WithTop ℝ)<w x B →
      ((t+u:ℝ):WithTop ℝ)<w x (A*B))) →
    (∀ (K : Set X), IsCompact K → ∀ O : Set G, IsOpen O → 1 ∈ O →
      ∃ m : ℕ, 0 < m ∧ ∀ x ∈ K, small m x ⊆ O) →
    ∀ (m : ℕ), 0 < m → ∀ J : X → Subgroup G, (∀ x, (J x:Set G)=small m x) →
∀ x, ∀ (Q : Type) [Group Q] [Fintype Q] [TopologicalSpace Q]
        [DiscreteTopology Q] (f : J x →* Q), Continuous f → IsPGroup p f.range := by
  intro F G _ _ _ _ _ _ _ _ _ _ v n d p e _ ρ b mu N I _ C ord Up Levi Down X Mat r w small hp hop hopen m hm J
     hJ x Q _ _ _ _ f hf
  obtain ⟨a,ha,ha'⟩ := exists_between
    (lt_min hp (show (0 : WithTop ℝ) < 1 by exact zero_lt_one))
  obtain ⟨δ,rfl,hδ⟩ := WithTop.lt_iff_exists_coe.mp ha'
  have hd : 0 < δ := WithTop.coe_lt_coe.mp (by simpa using ha)
  have hd1 : δ < 1 := WithTop.coe_lt_coe.mp (by simpa using (lt_min_iff.mp hδ).2)
  have hp' : (δ : WithTop ℝ) < w x (p • (1:Mat)) := by
    apply (Finset.lt_inf_iff (by simp)).mpr
    rintro ⟨i,j⟩ _
    dsimp only [Mat]
    rw [Matrix.smul_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst j
      simpa [nsmul_eq_mul] using (lt_min_iff.mp hδ).1
    · simp [hij]
  have hz : w x 0 = ⊤ := by
    simp [w, Mat]
  have ho : IsOpen (f ⁻¹' ({1} : Set Q)) := (isOpen_discrete _).preimage hf
  obtain ⟨O,hO,hpre⟩ := Topology.IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp ho
  have h1 : (1:G) ∈ O := by
    change (1:J x) ∈ Subtype.val ⁻¹' O
    rw [hpre]
    simp
  obtain ⟨l,_,hl⟩ := hopen {x} isCompact_singleton O hO h1
  obtain ⟨k,hk⟩ := exists_nat_gt ((l : ℝ) / δ)
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  intro y
  obtain ⟨g,hg⟩ := MonoidHom.mem_range.mp y.property
  have hpow (i : ℕ) : (((m:ℝ) + i * δ : ℝ) : WithTop ℝ) <
      w x (r ((g^(p^i) : J x) : G) - 1) := by
    induction i with
    | zero =>
      have hmem : (g : G) ∈ small m x := by rw [← hJ]; exact g.property
      change (m : WithTop ℝ) < w x (r (g:G) - 1) at hmem
      simpa using hmem
    | succ i ih =>
      have ht : δ ≤ (m:ℝ) + i * δ :=
        (hd1.le.trans hm1).trans (le_add_of_nonneg_right (by positivity))
      rw [pow_succ, pow_mul, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      have hr (a : J x) : r ((a^p : J x) : G) = (r (a:G))^p := by
        dsimp only [r]
        rw [Subgroup.coe_pow, map_pow, Units.val_pow_eq_pow_val]
      rw [hr]
      exact gain (w x) hz (hop.1 x) (hop.2 x) p δ hd hp' _ ht _ ih
  have hlt : (l:ℝ) < m + k * δ :=
    lt_of_lt_of_le ((div_lt_iff₀ hd).mp hk) (le_add_of_nonneg_left (by positivity))
  have hmem : ((g^(p^k) : J x) : G) ∈ small l x := by
    change (l : WithTop ℝ) < w x (r ((g^(p^k) : J x) : G) - 1)
    rw [← WithTop.coe_natCast]
    exact lt_trans (WithTop.coe_lt_coe.mpr hlt) (hpow k)
  have hker : g^(p^k) ∈ Subtype.val ⁻¹' O := hl x (Set.mem_singleton x) hmem
  rw [hpre] at hker
  change f (g^(p^k)) = 1 at hker
  refine ⟨k, Subtype.ext ?_⟩
  rw [Subgroup.coe_pow, ← hg, ← map_pow]
  exact hker

end Deep
