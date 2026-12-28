import Mathlib

noncomputable section
open Finset
open scoped Classical
open Topology Filter
namespace Deep

private theorem topShift (m : ℕ) (c : ℝ) (a : WithTop ℝ) :
    (m : WithTop ℝ) < a + ↑c ↔ (↑((m : ℝ) - c) : WithTop ℝ) < a := by
  induction a using WithTop.recTopCoe with
  | top =>
    rw [WithTop.top_add, ← WithTop.coe_natCast]
    exact iff_of_true (WithTop.coe_lt_top _) (WithTop.coe_lt_top _)
  | coe a =>
    rw [← WithTop.coe_natCast, ← WithTop.coe_add, WithTop.coe_lt_coe, WithTop.coe_lt_coe,
      sub_lt_iff_lt_add]

private theorem topUniform {F X : Type} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    [TopologicalSpace X] {n : ℕ} (v : AddValuation F (WithTop ℝ))
    (hb : ∀ O : Set F, IsOpen O → 0 ∈ O → ∃ t : ℝ, {a | (t:WithTop ℝ)<v a} ⊆ O)
    (K : Set X) (hK : IsCompact K) (c : Fin n → Fin n → X → ℝ)
    (hc : ∀ i j, Continuous (c i j))
    (U : Set (Matrix (Fin n) (Fin n) F)) (hu : U ∈ 𝓝 1) :
    ∀ᶠ m : ℕ in atTop, ∀ x ∈ K, ∀ M : Matrix (Fin n) (Fin n) F,
      (∀ i j, (↑((m:ℝ) - c i j x) : WithTop ℝ) < v ((M-1) i j)) → M ∈ U := by
  have hv : {M : Matrix (Fin n) (Fin n) F | M + 1 ∈ U} ∈ 𝓝 0 := by
    have hh : Continuous (fun M : Matrix (Fin n) (Fin n) F => M + 1) :=
      continuous_id.add continuous_const
    exact hh.continuousAt.preimage_mem_nhds (by simpa using hu)
  change {M : Fin n → Fin n → F | Matrix.of M + 1 ∈ U} ∈ 𝓝 (0 : Fin n → Fin n → F) at hv
  rw [nhds_pi] at hv
  obtain ⟨s, _, W, hW, hsub⟩ := Filter.mem_pi.mp hv
  have hrow : ∀ᶠ m : ℕ in atTop, ∀ i : Fin n, ∀ x ∈ K, ∀ f : Fin n → F,
      (∀ j, (↑((m:ℝ) - c i j x) : WithTop ℝ) < v (f j)) → f ∈ W i := by
    apply eventually_all.mpr
    intro i
    have hi : W i ∈ 𝓝 (0 : Fin n → F) := hW i
    rw [nhds_pi] at hi
    obtain ⟨s', _, V, hV, hsub'⟩ := Filter.mem_pi.mp hi
    have hcol : ∀ᶠ m : ℕ in atTop, ∀ j : Fin n, ∀ x ∈ K, ∀ a : F,
        (↑((m:ℝ) - c i j x) : WithTop ℝ) < v a → a ∈ V j := by
      apply eventually_all.mpr
      intro j
      obtain ⟨O,hO,ho,h0⟩ := mem_nhds_iff.mp (hV j)
      obtain ⟨t,ht⟩ := hb O ho h0
      obtain ⟨B,hB⟩ := hK.bddAbove_image (hc i j).continuousOn
      obtain ⟨l,hl⟩ := exists_nat_gt (B+t)
      filter_upwards [eventually_ge_atTop l] with m hm x hx a ha
      apply hO
      apply ht
      have hbnd : c i j x ≤ B := hB ⟨x,hx,rfl⟩
      have hml : (l:ℝ) ≤ m := by exact_mod_cast hm
      exact lt_trans (WithTop.coe_lt_coe.mpr (show t < (m:ℝ) - c i j x by linarith)) ha
    filter_upwards [hcol] with m hm x hx f hf
    exact hsub' (fun j _ => hm j x hx _ (hf j))
  filter_upwards [hrow] with m hm x hx M hM
  have hh : (M-1)+1 ∈ U := hsub (show (M-1 : Matrix (Fin n) (Fin n) F) ∈ s.pi W from
    fun i _ => hm i x hx _ (hM i))
  simpa using hh

theorem top : ∀ (F G : Type) [Field F] [TopologicalSpace F] [IsTopologicalRing F]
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
    (∀ t : ℝ, IsOpen {a : F | (t:WithTop ℝ)<v a} ∧
      IsCompact {a : F | (t:WithTop ℝ)≤v a}) →
    (∀ O : Set F, IsOpen O → 0 ∈ O → ∃ t : ℝ, {a | (t:WithTop ℝ)<v a} ⊆ O) →
    Topology.IsClosedEmbedding (fun g : G => (r g,r g⁻¹)) →
    (∀ x (t : ℝ), 0<t → ∀ A : Matˣ, (t:WithTop ℝ)<w x ((A:Mat)-1) →
      (t:WithTop ℝ)<w x ((↑A⁻¹:Mat)-1) ∧
      ((t+t:ℝ):WithTop ℝ)<w x ((↑A⁻¹:Mat)-1+((A:Mat)-1))) →
    (∀ (K : Set X), IsCompact K → ∀ O : Set G, IsOpen O → 1 ∈ O →
      ∃ m : ℕ, 0 < m ∧ ∀ x ∈ K, small m x ⊆ O) ∧
    ∀ (m : ℕ), 0 < m → ∀ J : X → Subgroup G, (∀ x, (J x:Set G)=small m x) →
    ∀ x, IsOpen (J x:Set G) ∧ IsCompact (J x:Set G) := by
  intro F G _ _ _ _ _ _ _ _ _ _ v n d p e _ ρ b mu N I _ C ord Up Levi Down X Mat r w small ho hb he hi
  let c : Fin n → Fin n → X → ℝ := fun i j x =>
    ((b i : ℝ) + mu i x - ((b j : ℝ) + mu j x))
  have hc (i j : Fin n) : Continuous (c i j) :=
    (continuous_const.add (mu i).continuous_of_finiteDimensional).sub
      (continuous_const.add (mu j).continuous_of_finiteDimensional)
  have hw (m : ℕ) (x : X) (M : Mat) :
      (m : WithTop ℝ) < w x M ↔
        ∀ i j, (↑((m:ℝ) - c i j x) : WithTop ℝ) < v (M i j) := by
    have hm : (m : WithTop ℝ) < ⊤ := by
      rw [← WithTop.coe_natCast]
      exact WithTop.coe_lt_top _
    unfold w
    rw [Finset.lt_inf_iff hm]
    constructor
    · intro h i j
      exact (topShift m (c i j x) _).mp (h (i,j) (mem_univ _))
    · rintro h ⟨i,j⟩ _
      exact (topShift m (c i j x) _).mpr (h i j)
  constructor
  · intro K hK O hO h1
    have hn := hO.mem_nhds h1
    rw [he.isInducing.nhds_eq_comap] at hn
    obtain ⟨T,hT,hsub⟩ := Filter.mem_comap.mp hn
    have hr : r 1 = 1 := by simp [r]
    have ht : T ∈ 𝓝 ((1 : Mat),(1 : Mat)) := by simpa only [inv_one,hr] using hT
    obtain ⟨U,hU,V,hV,hsub'⟩ := mem_nhds_prod_iff.mp ht
    obtain ⟨m,hm,hu,hv⟩ := ((eventually_gt_atTop (0:ℕ)).and
      ((topUniform v hb K hK c hc U hU).and (topUniform v hb K hK c hc V hV))).exists
    refine ⟨m,hm,?_⟩
    intro x hx g hg
    change (m : WithTop ℝ) < w x (r g - 1) at hg
    have hgi : (m : WithTop ℝ) < w x (r g⁻¹ - 1) := by
      have hpos : (0:ℝ) < m := by exact_mod_cast hm
      have hk := (hi x m hpos (ρ g) (by rw [WithTop.coe_natCast]; exact hg)).1
      rw [WithTop.coe_natCast] at hk
      unfold r
      rw [map_inv]
      exact hk
    exact hsub (hsub' ⟨hu x hx _ ((hw m x _).mp hg), hv x hx _ ((hw m x _).mp hgi)⟩)
  intro m _hm J hJ x
  have hopen : IsOpen (J x : Set G) := by
    have hr : Continuous r := he.continuous.fst
    have hh : Continuous (fun g => r g - 1) := hr.sub continuous_const
    rw [hJ]
    change IsOpen {g : G | (m : WithTop ℝ) < w x (r g - 1)}
    simp only [hw, Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    exact (ho ((m:ℝ) - c i j x)).1.preimage (hh.matrix_elem i j)
  refine ⟨hopen,?_⟩
  let D : Fin n → Fin n → Set F := fun i j => {a | (↑((m:ℝ) - c i j x) : WithTop ℝ) ≤ v a}
  let B : Set Mat := {M | ∀ i j, M i j ∈ D i j}
  have hB : IsCompact B := by
    change IsCompact {M : Fin n → Fin n → F | ∀ i j, M i j ∈ D i j}
    exact isCompact_pi_infinite (s := fun i => {f : Fin n → F | ∀ j, f j ∈ D i j})
      (fun i => isCompact_pi_infinite (s := D i) (fun j => (ho ((m:ℝ) - c i j x)).2))
  have hd := hB.image (show Continuous (fun M : Mat => M + 1) from
    continuous_id.add continuous_const)
  have hmem (g : G) (hg : g ∈ J x) : r g ∈ (fun M : Mat => M + 1) '' B := by
    refine ⟨r g - 1, ?_, sub_add_cancel _ _⟩
    have hh : g ∈ (J x : Set G) := hg
    rw [hJ] at hh
    exact fun i j => ((hw m x (r g - 1)).mp hh i j).le
  apply (he.isCompact_preimage (hd.prod hd)).of_isClosed_subset ((J x).isClosed_of_isOpen hopen)
  intro g hg
  exact ⟨hmem g hg, hmem _ ((J x).inv_mem hg)⟩

end Deep
