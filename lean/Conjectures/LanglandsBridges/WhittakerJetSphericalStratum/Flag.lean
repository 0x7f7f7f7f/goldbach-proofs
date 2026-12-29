import Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Splitting

noncomputable section
open scoped Classical
namespace WJS.Data

variable (D : Data) {R k : Type} [CommRing R] [Field k] (φ : R →+* k)
    [IsDomain R] [CharZero R]

def degHom (l : D.H → ℤ) : D.V →+ ℤ where
  toFun := D.deg l
  map_zero' := D.deg_zero l
  map_add' := D.deg_add l

lemma positive_hom (f : D.V →+ ℤ) (hf : ∀ q, 0 ≤ f (D.e q))
    {v : D.V} (hv : D.Rt v) (hp : 0 < D.ht v) : 0 ≤ f v := by
  have he : ∑ q, v q • D.e q = v := by
    ext i
    simp [Finset.sum_apply,e,unitVec]
  conv_rhs => rw [← he,map_sum]
  apply Finset.sum_nonneg
  intro q _
  rw [map_zsmul,smul_eq_mul]
  exact mul_nonneg (D.coords hv hp q) (hf q)

variable {D}
lemma Lower.mapped {g : D.Mat R} (hg : D.Lower g) (l : D.H → ℤ)
    (hl : ∀ i, 0 ≤ D.deg l (D.e i)) (s j : D.J) (hs : φ.mapMatrix g s j ≠ 0) :
    s = j ∨ D.ht (D.root s) < D.ht (D.root j) ∧ D.deg l (D.root s) ≤ D.deg l (D.root j) :=
  hg.support l hl s j (fun h => hs (by change φ (g s j) = 0;rw [h,map_zero]))

lemma Lower.action {g : D.Mat R} (hg : D.Lower g) (f : D.J → k) (j : D.J)
    (hf : ∀ i, i ≠ j → φ.mapMatrix g i j ≠ 0 → f i = 0) :
    Matrix.vecMul f (φ.mapMatrix g) j = f j := by
  change (∑ s, f s * φ.mapMatrix g s j) = f j
  rw [Finset.sum_eq_single j]
  · change f j * φ (g j j) = f j
    rw [hg.diag,map_one,mul_one]
  · intro i _ hi
    by_cases h : φ.mapMatrix g i j = 0
    · rw [h,mul_zero]
    · rw [hf i hi h,zero_mul]
  · simp

lemma Lower.kill {g : D.Mat R} (hg : D.Lower g) (l : D.H → ℤ)
    (hl : ∀ i, 0 ≤ D.deg l (D.e i)) (f : D.J → k)
    (h : ∀ j, D.deg l (D.root j) < 0 → Matrix.vecMul f (φ.mapMatrix g) j = 0) :
    ∀ j, D.deg l (D.root j) < 0 → f j = 0 := by
  intro j hj
  by_contra hf
  let S := Finset.univ.filter fun s => D.deg l (D.root s) < 0 ∧ f s ≠ 0
  have hn : S.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,hf⟩⟩
  obtain ⟨s,hs,hm⟩ := Finset.exists_min_image S (fun i => D.ht (D.root i)) hn
  obtain ⟨hs₁,hs₂⟩ := (Finset.mem_filter.mp hs).2
  apply hs₂
  rw [← h s hs₁]
  symm
  apply hg.action
  intro i hi hne
  obtain ⟨ht,hd⟩ := (hg.mapped φ l hl i s hne).resolve_left hi
  by_contra hb
  exact ht.not_ge (hm i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd.trans_lt hs₁,hb⟩))

lemma Split.flag {g : D.Mat k} (hg : D.Split φ g) (l : D.H → ℤ)
    (hl : ∀ i, 0 ≤ D.deg l (D.e i)) (f : D.J → k)
    (hf : ∀ j, f j ≠ 0 ↔ D.ht (D.root j) = 1)
    (h : ∀ j, D.deg l (D.root j) < 0 → Matrix.vecMul f g j = 0) :
    ∀ s j, 0 < D.ht (D.root s) → D.deg l (D.root j) < 0 → g s j = 0 := by
  obtain ⟨a,ha,n,⟨ψ,hw,hψ⟩,b,hb,rfl⟩ := hg
  have hp (q : D.H) : 0 ≤ D.deg l (ψ (D.e q)) := by
    by_contra! hn
    obtain ⟨j,hj,hf',_⟩ := hψ (D.sm q)
    rw [root_sm] at hj
    have hh := hb.kill φ l hl (Matrix.vecMul f (φ.mapMatrix a * n))
      (fun i hi => by rw [Matrix.vecMul_vecMul]; exact h i hi) (.inr j) (by rw [hj];exact hn)
    rw [← Matrix.vecMul_vecMul] at hh
    have hz := hf' _ hh
    rw [ha.action φ f] at hz
    · exact (hf _).mpr (by simp) hz
    · intro i hi he
      have hlt := ((ha.mapped φ l hl i (.inr (D.sm q)) he).resolve_left hi).1
      rw [root_sm,ht_e] at hlt
      exact not_ne_iff.mp fun hn => hlt.ne ((hf i).mp hn)
  intro s j hs hj
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro u _
  rw [Matrix.mul_apply,Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro v _
  by_contra he
  have h₁ := ha.mapped φ l hl s v (left_ne_zero_of_mul (left_ne_zero_of_mul he))
  have h₂ := hb.mapped φ l hl u j (right_ne_zero_of_mul he)
  have h₃ := hw v u (right_ne_zero_of_mul (left_ne_zero_of_mul he))
  have hv : 0 < D.ht (D.root v) := by
    rcases h₁ with rfl|h₁
    · exact hs
    · exact hs.trans h₁.1
  have hu : D.deg l (D.root u) < 0 := by
    rcases h₂ with rfl|h₂
    · exact hj
    · exact h₂.2.trans_lt hj
  rw [h₃] at hu
  apply hu.not_ge
  refine D.positive_hom ((D.degHom l).comp ψ) hp ?_ hv
  cases v with
  | inl p => simp at hv
  | inr i => exact D.rt_root i

end WJS.Data
