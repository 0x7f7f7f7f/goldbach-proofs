import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.Stabilizer

/-! Matrix neighborhoods, compact open subgroups and local constancy. -/
noncomputable section
namespace TJ
open LiuInert LiuInert.Inert
open Topology Filter
variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
namespace Setup
variable (D : Setup k G n)

theorem near_one {ε : ℝ} (hε : 0 < ε) : D.near 1 ε := by
  intro i j
  simpa using hε

theorem near_mono {a : G} {ε δ : ℝ} (ha : D.near a ε) (hle : ε ≤ δ) : D.near a δ :=
  fun i j => (ha i j).trans_le hle

theorem near_mul {a b : G} {ε : ℝ} (hε : 0 < ε) (hle : ε ≤ 1)
    (ha : D.near a ε) (hb : D.near b ε) : D.near (a*b) ε := by
  have hk := IT.small_integral D.g D.sc.ds.na b (D.near_mono hb hle)
  intro i j
  rw [map_mul,show D.g a * D.g b - 1 = (D.g a - 1) * D.g b + (D.g b - 1) by
    rw [sub_mul,one_mul,sub_add_sub_cancel],Matrix.add_apply,Matrix.mul_apply]
  apply lt_of_le_of_lt (D.sc.ds.na _ _)
  apply max_lt _ (hb i j)
  suffices ∀ s : Finset (I n), ‖∑ l ∈ s, (D.g a - 1) i l * D.g b l j‖ < ε from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hε
  | @insert l s hl ih =>
    rw [Finset.sum_insert hl]
    apply lt_of_le_of_lt (D.sc.ds.na _ _)
    rw [norm_mul]
    exact max_lt ((mul_le_of_le_one_right (norm_nonneg _) (hk _ _)).trans_lt (ha _ _)) ih

def congruence (ε : ℝ) (hε : 0 < ε) (hle : ε ≤ 1) : Subgroup G where
  carrier := {a | D.near a ε ∧ D.near a⁻¹ ε}
  one_mem' := ⟨D.near_one hε, by rw [inv_one];exact D.near_one hε⟩
  mul_mem' := fun ha hb => ⟨D.near_mul hε hle ha.1 hb.1,
    by rw [mul_inv_rev];exact D.near_mul hε hle hb.2 ha.2⟩
  inv_mem' := fun ha => ⟨ha.2,by rw [inv_inv];exact ha.1⟩

theorem diag_ord {a} (ha : D.near a 1) (i) : D.ord (D.g a i i) = 0 := by
  have he := ha i i
  rw [Matrix.sub_apply,Matrix.one_apply_eq] at he
  have h' := D.sc.ds.small_shift (x:=1) (y:=D.g a i i - 1) (by rwa [norm_one])
  rw [add_sub_cancel, norm_one] at h'
  exact D.sc.ord_norm h'

theorem val_small {a} (ha : D.near a 1)
    (h : (Spin.block D.hn (D.g a)).det = 1 ∧ ∀ x,
      Spin.Q 1 ((Spin.block D.hn (D.g a)).mulVec x) = Spin.Q 1 x) : D.val a = 1 := by
  have he := ha (Spin.idx D.hn 0) (Spin.idx D.hn 0)
  rw [Matrix.sub_apply,Matrix.one_apply_eq] at he
  exact D.spin_val (Spin.near_value 1 _ one_ne_zero h.1 h.2 D.ord D.sc.ds.large
    D.sc.ds.na D.sc.hn he D.s)

theorem chi_small {a} (ha : D.near a 1) (hp : a ∈ D.parG) : D.chi a = 1 := by
  have hk := IT.small_integral D.g D.sc.ds.na a ha
  have hu := kinv D.sc.ds.na D.hg hk
  have hb := tri_inv D.hg hp
  have he (i : Fin (n-1)) : D.ord (blockDet D.g a i) = 0 := by
    have hi : blockDet D.g a i * blockDet D.g a⁻¹ i = 1 := by
      rw [← blockDet_mul hp hb,mul_inv_cancel,blockDet_one]
    have hl := blockDet_int D.sc.ds.na hk i
    have hr := blockDet_int D.sc.ds.na hu i
    apply D.sc.ord_norm
    apply le_antisymm hl
    refine le_trans ?_ (mul_le_of_le_one_right (norm_nonneg _) hr)
    rw [← norm_mul,hi,norm_one]
  simp only [chi,D.val_small ha (Spin.block_so D.hn D.hg hp),weight,D.diag_ord ha,
    he,zpow_zero,Finset.prod_const_one,mul_one]

theorem out_small {a} (ha : D.near a 1) (hp : a ∈ D.bor) : D.out a = 1 := by
  simp only [out,D.val_small ha (Spin.block_so_tau D.hn D.hg D.hr hp.2),destWeight,diag,
    D.diag_ord ha,zpow_zero,Finset.prod_const_one,mul_one]

theorem delta_small {a} (ha : D.near a 1) : D.delta a = 1 := by
  simp [delta,diag,D.diag_ord ha]

theorem transfer_small {a} (ha : D.near a 1) (hp : a ∈ D.bor) :
    D.chi (D.r*a*D.r⁻¹) = 1 := by
  have h := D.transfer hp.1 (D.upper_of_bor hp)
  rwa [D.delta_small ha,div_one,mul_one,D.out_small ha hp] at h

variable [TopologicalSpace G] (emb : Topology.IsClosedEmbedding D.g)
include emb

theorem near_open (ε : ℝ) : IsOpen {a | D.near a ε} := by
  simp only [near,Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_lt (((emb.continuous.sub continuous_const).matrix_elem i j).norm) continuous_const

theorem near_nhds {ε : ℝ} (hε : 0 < ε) : ∀ᶠ a in 𝓝 (1 : G), D.near a ε :=
  (D.near_open emb ε).mem_nhds (D.near_one hε)

theorem neighborhood {p : G → Prop} (h : ∀ᶠ a in 𝓝 (1 : G), p a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a, D.near a ε → p a := by
  obtain ⟨U,hu,ho,h1⟩ := mem_nhds_iff.mp h
  obtain ⟨W,hw,rfl⟩ := emb.isEmbedding.isInducing.isOpen_iff.mp ho
  have hw1 : (1 : M k n) ∈ W := by simpa using h1
  obtain ⟨ε,hε,he⟩ := IT.small_of_open D.g W hw hw1
  exact ⟨ε,hε,fun a ha => hu (he a ha)⟩

variable [IsTopologicalGroup G]
theorem basis [LocallyCompactSpace k] (U₀ : Set G) (h : U₀ ∈ 𝓝 (1 : G)) :
    ∃ J : Subgroup G, IsOpen (J : Set G) ∧ IsCompact (J : Set G) ∧ (J : Set G) ⊆ U₀ := by
  obtain ⟨ε,hε,he⟩ := D.neighborhood emb (p:=fun a => a ∈ U₀) h
  let J := D.congruence (min ε 1) (lt_min hε zero_lt_one) (min_le_right _ _)
  have hj : IsOpen (J : Set G) :=
    (D.near_open emb _).inter ((D.near_open emb _).preimage continuous_inv)
  refine ⟨J,hj,?_,fun a ha => he a (D.near_mono ha.1 (min_le_left _ _))⟩
  apply (Kcompact D.hg emb).of_isClosed_subset (J.isClosed_of_isOpen hj)
  intro a ha
  exact IT.small_integral _ D.sc.ds.na _ (D.near_mono ha.1 (min_le_right _ _))

theorem smooth_rt (v : G → ℂ) (hv : D.smooth v) (a : G) : D.smooth (Avg.right G a v) := by
  obtain ⟨ε,hε,he⟩ := hv
  have hc : Tendsto (fun b => a⁻¹*b*a) (𝓝 1) (𝓝 1) := by
    have e : Continuous (fun b => a⁻¹*b*a) :=
      (continuous_const.mul continuous_id).mul continuous_const
    simpa using e.tendsto 1
  apply D.neighborhood emb (p:=fun b => ∀ x, Avg.right G a v (x*b) = Avg.right G a v x)
  filter_upwards [hc.eventually (D.near_nhds emb hε)] with b hb x
  change v (x*b*a) = v (x*a)
  simpa only [mul_assoc,mul_inv_cancel_left] using he _ hb (x*a)

end Setup
end TJ
