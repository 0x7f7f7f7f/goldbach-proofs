import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.SupplyLaw
import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.ProductLattice

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture.LocalProfile, revision 2e79e8c715 (Apache-2.0).

section

/-! Decompose real windows before taking count ratios. -/

noncomputable section
namespace Quartic3.LogGrid
open Semi Finset Real Filter Supply
open scoped Classical BigOperators Topology

variable {v : Space} {t A r δ : ℝ} {V : Finset Space} {D : Level} {n m k l : ℕ} {w : Residue.Ring D}

def bins (t A : ℝ) (w : Residue.Ring D) (v : Space) (δ : ℝ) (p : Digits) :=
  primes t (slab v δ p) A D w

lemma bins_parts (ht : t^4 = 3) (hA : 0 < A) (hv : solid v)
    (hδ : 0 < δ) (m : ℕ) (w : Residue.Ring D) (hsmall : m*δ ≤ 1) :
    Parts (digits m) (bins t A w v δ) (primes t (cell v (m*δ)) A D w) := by
  have hm (x : Quad) (p : Digits) :
      x ∈ bins t A w v δ p ↔
      A⁻¹ • emb t x ∈ slab v δ p ∧ good x ∧ Residue.res D x = w :=
    mem_primes ht (cell_bounded (solid_corner hv _ _) _) hA
  constructor
  · intro x
    rw [mem_primes ht (cell_bounded hv _) hA]
    constructor
    · rintro ⟨hx,hg,hw⟩
      obtain ⟨p,hp,hx⟩ := slab_of_mem hδ hx
      exact ⟨p,hp,(hm x p).mpr ⟨hx,hg,hw⟩⟩
    rintro ⟨p,hp,hx⟩
    obtain ⟨hx,hg,hw⟩ := (hm x p).mp hx
    exact ⟨slab_sub v hδ.le hp hx,hg,hw⟩
  exact fun i hi j hj x hx hy => slab_unique hv hδ hi hj hsmall ((hm x i).mp hx).1 ((hm x j).mp hy).1

lemma bins_blocks (ht : t^4 = 3) (hA : 0 < A) (hv : solid v)
    (hδ : 0 < δ) (k : ℕ) (w : Residue.Ring D) (u : Digits) (hsmall : k*δ ≤ 1) :
    Parts (digits k) (fun p => bins t A w v δ (first k u+p)) (bins t A w v (k*δ) u) := by
  simp only [bins,slab_first]
  exact bins_parts ht hA (solid_corner hv _ _) hδ k w hsmall

lemma Layout.pieces (ht : t^4 = 3) (h : Layout t r V) (hA : 0 < A) (w : Residue.Ring D) :
    Parts V (fun v => primes t (cell v (1000*r)) A D w)
      (primes t (patch V (1000*r)) A D w) := by
  constructor
  · intro x
    rw [mem_primes ht (patch_regular h.solid _).bounded hA]
    constructor
    · rintro ⟨hx,hg,hw⟩
      obtain ⟨v,hv,hx⟩ := mem_patch.mp hx
      exact ⟨v,hv,(mem_primes ht (cell_bounded (h.solid v hv) _) hA).mpr ⟨hx,hg,hw⟩⟩
    rintro ⟨v,hv,hx⟩
    obtain ⟨hx,hg,hw⟩ := (mem_primes ht (cell_bounded (h.solid v hv) _) hA).mp hx
    exact ⟨mem_patch.mpr ⟨v,hv,hx⟩,hg,hw⟩
  intro u hu v hv x hx hy
  by_contra he
  have hs : 1000*r ≤ 1002*r := by linarith only [h.small.1]
  apply Set.disjoint_left.mp (h.separate u hu v hv he)
  · exact cell_mono u hs ((mem_primes ht (cell_bounded (h.solid u hu) _) hA).mp hx).1
  exact cell_mono v hs ((mem_primes ht (cell_bounded (h.solid v hv) _) hA).mp hy).1

lemma Regular.count_limit {W : Set Space} (hW : Regular W) (ht : t^4 = 3)
    (hd : 0 < D) (hw : IsUnit w) :
    Tendsto (fun A : ℝ => ((primes t W A D w).card:ℝ)*log (A^4)/A^4) atTop
      (𝓝 (weightConstant D * vol W)) :=
  prime_jordan ht hW.bounded hW.boundary hd hw

lemma Regular.count_pos {W : Set Space} (hW : Regular W) (ht : t^4 = 3)
    (hd : 0 < D) (hw : IsUnit w) (hp : 0 < vol W) :
    ∀ᶠ A : ℝ in atTop, (primes t W A D w).Nonempty := by
  filter_upwards [(hW.count_limit ht hd hw).eventually
    (lt_mem_nhds (mul_pos (weightConstant_pos hd) hp))] with A hA
  by_contra hn
  simp [not_nonempty_iff_eq_empty.mp hn] at hA

lemma weight_limit {M : Level} {x : Residue.Ring M} {W U : Set Space}
    (ht : t^4 = 3) (hW : Regular W) (hU : Regular U)
    (hd : 0 < D) (hw : IsUnit w) (hm : 0 < M) (hx : IsUnit x) (hp : 0 < vol W) :
    Tendsto (fun A : ℝ => weight (primes t W A M x) (primes t U A D w)) atTop
      (𝓝 ((weightConstant D * vol U)/(weightConstant M * vol W))) := by
  apply ((hU.count_limit ht hd hw).div (hW.count_limit ht hm hx)
    (mul_pos (weightConstant_pos hm) hp).ne').congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with A hA
  have ha := zero_lt_one.trans hA
  have hlog := log_pos (one_lt_pow₀ hA (by decide : (4:ℕ) ≠ 0))
  dsimp only [weight,Pi.div_apply]
  rw [div_div_div_cancel_right₀ (by positivity),mul_div_mul_right _ _ hlog.ne']

lemma weight_same_limit {W U : Set Space}
    (ht : t^4 = 3) (hW : Regular W) (hU : Regular U)
    (hd : 0 < D) (hw : IsUnit w) (hp : 0 < vol W) :
    Tendsto (fun A : ℝ => weight (primes t W A D w) (primes t U A D w)) atTop
      (𝓝 (vol U / vol W)) := by
  simpa only [mul_div_mul_left _ _ (weightConstant_pos hd).ne']
    using weight_limit ht hW hU hd hw hd hw hp

lemma bins_macro (ht : t^4 = 3) (hv : solid v) (hr : 0 < r)
    (hsmall : r ≤ chartRadius/4) (hl : 0 < l)
    (hd : 0 < D) (hw : IsUnit w) :
    ∀ᶠ A : ℝ in atTop, ∀ p ∈ digits l,
      weight (primes t (cell v r) A D w) (bins t A w v (r/l) p) *
        (l:ℝ)^4 ≤ 1+1/10^20 := by
  apply (eventually_all_finset _).mpr
  intro p hp
  have hpos := cell_vol_pos hv hr
  have hw' := weight_same_limit ht (cell_regular hv r)
    (cell_regular (solid_corner hv (r/l) p) (r/l)) hd hw hpos
  have hδ : (l:ℝ)*(r/l) = r := mul_div_cancel₀ r (by positivity)
  have hv' := (volume_compare hv (by positivity : 0 ≤ r/l) hp (hδ.symm ▸ hsmall)).1
  rw [hδ] at hv'
  have hlt : vol (slab v (r/l) p) / vol (cell v r) * (l:ℝ)^4 < 1+1/10^20 := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hpos]
    linarith only [hv',hpos]
  filter_upwards [(hw'.mul_const ((l:ℝ)^4)).eventually (gt_mem_nhds hlt)] with A hA
  exact hA.le

end Quartic3.LogGrid

end
end

section

/-! Mixtures of finite profiles and their Fourier errors. -/

noncomputable section
namespace Quartic3.LogGrid
open Finset
open scoped Classical BigOperators

variable {ι β : Type*} {I : Finset ι} {p : ι → ℝ} {F : ι → β → ℂ} {ε : ℝ}

def blend (I : Finset ι) (p : ι → ℝ) (F : ι → β → ℂ) (y : β) :=
  ∑ i ∈ I, (p i : ℂ) * F i y

lemma blend_support {y : β} (h : blend I p F y ≠ 0) : ∃ i ∈ I, F i y ≠ 0 := by
  by_contra! h'
  exact h (sum_eq_zero fun i hi => by rw [h' i hi,mul_zero])

lemma blend_sum (I : Finset ι) (p : ι → ℝ) (F : ι → β → ℂ) (B : Finset β) :
    ∑ y ∈ B, blend I p F y = ∑ i ∈ I, (p i : ℂ) * ∑ y ∈ B, F i y := by
  simp only [blend,mul_sum]
  rw [sum_comm]

lemma blend_sum_mul (I : Finset ι) (p : ι → ℝ) (F : ι → β → ℂ) (B : Finset β)
    (f : β → ℂ) :
    (∑ y ∈ B, blend I p F y * f y) =
      ∑ i ∈ I, (p i : ℂ) * ∑ y ∈ B, F i y * f y := by
  simp only [blend,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

lemma blend_mass [Fintype β] (hp : ∑ i ∈ I, p i = 1) (hf : ∀ i ∈ I, ∑ y, F i y = 1) :
    ∑ y, blend I p F y = 1 := by
  rw [blend_sum]
  calc
    _ = ∑ i ∈ I, (p i : ℂ) := sum_congr rfl fun i hi => by rw [hf i hi,mul_one]
    _ = 1 := by rw [← Complex.ofReal_sum,hp,Complex.ofReal_one]

lemma blend_wave [AddCommGroup β] [Fintype β] (I : Finset ι) (p : ι → ℝ)
    (F : ι → β → ℂ) (ξ : AddChar β ℂ) :
    Fejer.wave (blend I p F) ξ = ∑ i ∈ I, (p i : ℂ) * Fejer.wave (F i) ξ :=
  blend_sum_mul I p F univ ξ

lemma weighted_close (hp : ∀ i ∈ I, 0 ≤ p i) (hu : ∑ i ∈ I, p i = 1)
    (f g : ι → ℂ) (he : ∀ i ∈ I, p i ≠ 0 → ‖f i - g i‖ ≤ ε) :
    ‖(∑ i ∈ I, (p i : ℂ) * f i) - (∑ i ∈ I, (p i : ℂ) * g i)‖ ≤ ε := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ I, p i * ε := by
      apply sum_le_sum
      intro i hi
      rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp i hi)]
      by_cases hz : p i = 0
      · simp [hz]
      exact mul_le_mul_of_nonneg_left (he i hi hz) (hp i hi)
    _ = ε := by rw [← sum_mul,hu,one_mul]

lemma blend_close [AddCommGroup β] [Fintype β] (hp : ∀ i ∈ I, 0 ≤ p i)
    (hu : ∑ i ∈ I, p i = 1) (ξ : AddChar β ℂ) (g : ι → ℂ)
    (he : ∀ i ∈ I, ‖Fejer.wave (F i) ξ - g i‖ ≤ ε) :
    ‖Fejer.wave (blend I p F) ξ - (∑ i ∈ I, (p i : ℂ)*g i)‖ ≤ ε := by
  rw [blend_wave]
  exact weighted_close hp hu _ g (fun i hi _ => he i hi)

lemma blend_one {y : β} {i : ι} (hi : i ∈ I)
    (hf : ∀ j ∈ I, F j y ≠ 0 → j = i) :
    blend I p F y = (p i : ℂ) * F i y := by
  rw [blend,sum_eq_single_of_mem i hi]
  exact fun j hj h => mul_eq_zero_of_right _ (by_contra fun hn => h (hf j hj hn))

lemma blend_disjoint [Fintype β] (p : ι → ℝ)
    (hd : ∀ i ∈ I, ∀ j ∈ I, ∀ y, F i y ≠ 0 → F j y ≠ 0 → i = j) :
    ∑ y, ‖blend I p F y‖^2 = ∑ i ∈ I, p i ^ 2 * ∑ y, ‖F i y‖^2 := by
  simp only [mul_sum]
  rw [sum_comm (s:=I)]
  apply sum_congr rfl
  intro y _
  by_cases h : ∃ i ∈ I, F i y ≠ 0
  · obtain ⟨i,hi,hf⟩ := h
    have hu (j) (hj : j ∈ I) (hn : F j y ≠ 0) := hd j hj i hi y hn hf
    rw [blend_one hi hu,sum_eq_single_of_mem i hi,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,mul_pow,sq_abs]
    intro j hj hn
    rw [show F j y = 0 from by_contra (fun h' => hn (hu j hj h')), norm_zero]
    ring
  have hz : blend I p F y = 0 := by_contra fun he => h (blend_support he)
  push Not at h
  rw [hz,norm_zero]
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0)]
  exact (sum_eq_zero fun i hi => by rw [h i hi,norm_zero]; ring).symm

lemma blend_jensen (hp : ∀ i ∈ I, 0 ≤ p i) (hu : ∑ i ∈ I, p i = 1)
    (F : ι → β → ℂ) (y : β) :
    ‖blend I p F y‖^2 ≤ ∑ i ∈ I, p i * ‖F i y‖^2 := by
  let m := ∑ i ∈ I, p i * ‖F i y‖
  have hm : ‖blend I p F y‖ ≤ m := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp i hi)]
  apply (pow_le_pow_left₀ (norm_nonneg _) hm 2).trans
  have hl : ∑ i ∈ I, (2*m*(p i*‖F i y‖)-p i*m^2) ≤
      ∑ i ∈ I, p i*‖F i y‖^2 := by
    apply sum_le_sum
    intro i hi
    linarith only [mul_nonneg (hp i hi) (sq_nonneg (‖F i y‖-m))]
  rw [sum_sub_distrib,← mul_sum,← sum_mul,hu,one_mul] at hl
  change 2*m*m-m^2 ≤ _ at hl
  linarith only [hl]

end Quartic3.LogGrid

end
end

section

/-! Large prime norms and the distribution of the finitely many unit classes. -/

noncomputable section
namespace Quartic3.LogGrid
open Semi Finset Real Filter Supply
open scoped Classical BigOperators Topology

variable {t A : ℝ} {W : Set Space} {D M : Level} {x : Residue.Ring M}

lemma Regular.lower (h : Regular W) :
    ∃ c : ℝ, 0 < c ∧ ∀ v ∈ W, c ≤ size v := by
  by_cases hu : W.Nonempty
  · have hc : Continuous (fun v : Space => size v) := size_cont
    obtain ⟨v,hv,hm⟩ := h.bounded.isCompact_closure.exists_isMinOn
      hu.closure hc.continuousOn
    exact ⟨_,h.away v hv,
      fun w hw => hm (subset_closure hw)⟩
  exact ⟨1,one_pos,fun v hv => (hu ⟨v,hv⟩).elim⟩

lemma Regular.large (h : Regular W) (ht : t^4 = 3) :
    ∀ᶠ Y : ℝ in atTop, ∀ a : Quad, Y⁻¹ • emb t a ∈ W → Y^2 < nval a := by
  obtain ⟨c,hc,hb⟩ := h.lower
  filter_upwards [eventually_gt_atTop (1:ℝ),eventually_gt_atTop c⁻¹] with Y hY h
  intro a ha
  have hy := zero_lt_one.trans hY
  have hi := hb _ ha
  rw [size_smul (by positivity),← mass_formula ht,inv_pow,le_inv_mul_iff₀ (by positivity)] at hi
  refine lt_of_lt_of_le ?_ hi
  rw [show Y^4 = Y^2 * Y^2 by ring,mul_assoc]
  exact lt_mul_of_one_lt_right (by positivity) ((inv_lt_iff_one_lt_mul₀ hc).mp
    (h.trans_le (le_self_pow₀ hY.le (by decide : (2:ℕ) ≠ 0))))

end Quartic3.LogGrid
end
end
