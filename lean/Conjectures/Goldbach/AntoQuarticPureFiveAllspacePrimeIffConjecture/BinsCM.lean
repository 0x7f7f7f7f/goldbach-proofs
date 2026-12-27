import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.LiftEstimate
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.SamplingCM
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.ShapeSieve
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Adapted from lllpoiuy, AgfHighdegZzetaNineAllspaceBinaryConjecture (daf065f678).

/- Adapted to the pure quartic ring from LocalProfile in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-! Decompose real windows before taking count ratios. -/

noncomputable section
namespace Quartic5.LogGrid
open Semi Finset Real Filter Supply
open scoped Classical BigOperators Topology

variable {v : Space} {t A r δ : ℝ} {V : Finset Space} {D : Level} {n m k l : ℕ} {w : Residue.Ring D}

def bins (t A : ℝ) (w : Residue.Ring D) (v : Space) (δ : ℝ) (p : Digits) :=
  primes t (slab v δ p) A D w

lemma bins_parts (ht : t^4 = 5) (hA : 0 < A) (hv : solid v)
    (hδ : 0 < δ) (m : ℕ) (w : Residue.Ring D) (hr : tiny r) (hh : (m:ℝ)*δ ≤ 2000*r) :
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
  exact fun i hi j hj x hx hy => slab_unique hv hδ hr hh hi hj ((hm x i).mp hx).1 ((hm x j).mp hy).1

lemma bins_blocks (ht : t^4 = 5) (hA : 0 < A) (hv : solid v)
    (hδ : 0 < δ) (k : ℕ) (w : Residue.Ring D) (u : Digits) (hr : tiny r) (hh : (k:ℝ)*δ ≤ 2000*r) :
    Parts (digits k) (fun p => bins t A w v δ (first k u+p)) (bins t A w v (k*δ) u) := by
  simp only [bins,slab_first]
  exact bins_parts ht hA (solid_corner hv _ _) hδ k w hr hh

lemma Layout.pieces (ht : t^4 = 5) (h : Layout t r V) (hA : 0 < A) (w : Residue.Ring D) :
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
  have hs : 1000*r ≤ 1002*r := by linarith only [h.small.pos]
  apply Set.disjoint_left.mp (h.separate u hu v hv he)
  · exact cell_mono u hs ((mem_primes ht (cell_bounded (h.solid u hu) _) hA).mp hx).1
  exact cell_mono v hs ((mem_primes ht (cell_bounded (h.solid v hv) _) hA).mp hy).1

lemma Regular.count_limit {W : Set Space} (hW : Regular W) (ht : t^4 = 5)
    (hd : 0 < D) (hw : IsUnit w) :
    Tendsto (fun A : ℝ => ((primes t W A D w).card:ℝ)*log (A^4)/A^4) atTop
      (𝓝 (weightConstant D * vol W)) :=
  prime_jordan ht hW.bounded hW.boundary hd hw

lemma Regular.count_pos {W : Set Space} (hW : Regular W) (ht : t^4 = 5)
    (hd : 0 < D) (hw : IsUnit w) (hp : 0 < vol W) :
    ∀ᶠ A : ℝ in atTop, (primes t W A D w).Nonempty := by
  filter_upwards [(hW.count_limit ht hd hw).eventually
    (lt_mem_nhds (mul_pos (weightConstant_pos hd) hp))] with A hA
  by_contra hn
  simp [not_nonempty_iff_eq_empty.mp hn] at hA

lemma weight_limit {M : Level} {x : Residue.Ring M} {W U : Set Space}
    (ht : t^4 = 5) (hW : Regular W) (hU : Regular U)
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
    (ht : t^4 = 5) (hW : Regular W) (hU : Regular U)
    (hd : 0 < D) (hw : IsUnit w) (hp : 0 < vol W) :
    Tendsto (fun A : ℝ => weight (primes t W A D w) (primes t U A D w)) atTop
      (𝓝 (vol U / vol W)) := by
  simpa only [mul_div_mul_left _ _ (weightConstant_pos hd).ne']
    using weight_limit ht hW hU hd hw hd hw hp

lemma bins_macro (ht : t^4 = 5) (hv : solid v) (hr : 0 < r)
    {r₀ : ℝ} (hr₀ : tiny r₀) (hsmall : r ≤ 2000*r₀) (hl : 0 < l)
    (hd : 0 < D) (hw : IsUnit w) :
    ∀ᶠ A : ℝ in atTop, ∀ p ∈ digits l,
      weight (primes t (cell v r) A D w) (bins t A w v (r/l) p) *
        (l:ℝ)^4 ≤ 1+1/10^30 := by
  apply (eventually_all_finset _).mpr
  intro p hp
  have hpos := cell_vol_pos hv hr
  have hw' := weight_same_limit ht (cell_regular hv r)
    (cell_regular (solid_corner hv (r/l) p) (r/l)) hd hw hpos
  have hδ : (l:ℝ)*(r/l) = r := mul_div_cancel₀ r (by positivity)
  have hv' := (volume_compare hv (by positivity : 0 ≤ r/l) hp hr₀ (hδ.le.trans hsmall)).1
  rw [hδ] at hv'
  have hlt : vol (slab v (r/l) p) / vol (cell v r) * (l:ℝ)^4 < 1+1/10^30 := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hpos]
    linarith only [hv',hpos]
  filter_upwards [(hw'.mul_const ((l:ℝ)^4)).eventually (gt_mem_nhds hlt)] with A hA
  exact hA.le

end Quartic5.LogGrid

end
end

section

/-! Mixtures of finite profiles and their Fourier errors. -/

noncomputable section
namespace Quartic5.LogGrid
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
    Quartic5.Fejer.wave (blend I p F) ξ = ∑ i ∈ I, (p i : ℂ) * Quartic5.Fejer.wave (F i) ξ :=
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
    (he : ∀ i ∈ I, ‖Quartic5.Fejer.wave (F i) ξ - g i‖ ≤ ε) :
    ‖Quartic5.Fejer.wave (blend I p F) ξ - (∑ i ∈ I, (p i : ℂ)*g i)‖ ≤ ε := by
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

end Quartic5.LogGrid

end
end

section

/-! Assign the exact output masses to integer points, directly on the finite grid. -/

noncomputable section
namespace Quartic5.LogGrid
open Semi Finset Edge
open scoped Classical BigOperators

variable {N T : ℕ} {U : Finset Quad} {ι : Type*} [Fintype ι]
    {W : ι → Finset Quad} {a : ι → ℝ}

def spot (N : ℕ) (U : Finset Quad) (y : Grid N) : ℂ :=
  if y ∈ U.image (reduce N) then (U.card : ℂ)⁻¹ else 0

def scatter (N : ℕ) (a : ι → ℝ) (W : ι → Finset Quad) :=
  blend univ a (fun i => spot N (W i))

lemma spot_loc {y : Grid N} (h : spot N U y ≠ 0) :
    ∃ x ∈ U, reduce N x = y := by
  apply mem_image.mp
  by_contra hn
  exact h (ite_eq_right hn)

lemma spot_inj (hN : 32*T < N) (hU : ∀ x ∈ U, ‖x‖ ≤ (T:ℝ)) :
    Set.InjOn (reduce N) ↑U :=
  fun x hx y hy e => grid_equal hN
    (by linarith only [hU x hx,Nat.cast_nonneg (α:=ℝ) T]) (hU y hy) e

variable [NeZero N]

lemma spot_test (hN : 32*T < N) (hU : ∀ x ∈ U, ‖x‖ ≤ (T:ℝ)) (f : Grid N → ℂ) :
    (∑ y, spot N U y * f y) = 𝔼 x ∈ U, f (reduce N x) := by
  simp only [spot,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_image (spot_inj hN hU),← mul_sum,expect_eq_sum_div_card,div_eq_inv_mul]

lemma spot_mass (hN : 32*T < N) (hU : ∀ x ∈ U, ‖x‖ ≤ (T:ℝ)) (he : U.Nonempty) :
    ∑ y, spot N U y = 1 := by
  simpa only [mul_one,expect_const he] using spot_test hN hU (fun _ => 1)

lemma spot_energy (hN : 32*T < N) (hU : ∀ x ∈ U, ‖x‖ ≤ (T:ℝ)) (he : U.Nonempty) :
    ∑ y, ‖spot N U y‖^2 = (U.card : ℝ)⁻¹ := by
  have hc : (U.card:ℝ) ≠ 0 := by exact_mod_cast he.card_pos.ne'
  simp only [spot,apply_ite norm,norm_zero,norm_inv,Complex.norm_natCast,ite_pow,
    zero_pow (by decide : (2:ℕ) ≠ 0),← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,card_image_of_injOn (spot_inj hN hU),nsmul_eq_mul]
  field_simp

structure ScatterReady (T : ℕ) (W : ι → Finset Quad) (c : ℝ) : Prop where
  size : ∀ i, ∀ x ∈ W i, ‖x‖ ≤ (T:ℝ)
  separate : ∀ i j, ∀ x ∈ W i, x ∈ W j → i = j
  count : ∀ i, c ≤ (W i).card
  positive : 0 < c

variable {c : ℝ}

omit [Fintype ι] in
lemma ScatterReady.pos (h : ScatterReady T W c) (i) : (W i).Nonempty :=
  card_pos.mp (by exact_mod_cast h.positive.trans_le (h.count i))

omit [Fintype ι] [NeZero N] in
lemma ScatterReady.spots (h : ScatterReady T W c) (hN : 32*T < N)
    (i j : ι) (y : Grid N) (hi : spot N (W i) y ≠ 0) (hj : spot N (W j) y ≠ 0) :
    i = j := by
  obtain ⟨x,hx,he⟩ := spot_loc hi
  obtain ⟨z,hz,hf⟩ := spot_loc hj
  have heq := grid_equal hN
    (by linarith only [h.size i x hx,Nat.cast_nonneg (α:=ℝ) T] : ‖x‖ ≤ 2*(T:ℝ))
    (h.size j z hz) (he.trans hf.symm)
  exact h.separate i j x hx (heq.symm ▸ hz)

lemma ScatterReady.mass (h : ScatterReady T W c) (hN : 32*T < N) (ha : ∑ i, a i = 1) :
    ∑ y, scatter N a W y = 1 :=
  blend_mass ha (fun i _ => spot_mass hN (h.size i) (h.pos i))

lemma ScatterReady.energy (h : ScatterReady T W c) (hN : 32*T < N) (a : ι → ℝ) :
    ∑ y, ‖scatter N a W y‖^2 ≤ (∑ i, a i^2) / c := by
  rw [scatter,blend_disjoint a (fun i _ j _ => h.spots hN i j),sum_div]
  refine sum_le_sum fun i _ => ?_
  rw [spot_energy hN (h.size i) (h.pos i),← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (sq_nonneg _) h.positive (h.count i)

lemma ScatterReady.wave (h : ScatterReady T W c) (hN : 32*T < N)
    (a : ι → ℝ) (ξ : Freq N) :
    Quartic5.Fejer.wave (scatter N a W) ξ =
      ∑ i, (a i:ℂ) * (𝔼 u ∈ W i, ξ (reduce N u)) := by
  rw [scatter,blend_wave]
  exact sum_congr rfl fun i _ => congrArg ((a i:ℂ)*·) (spot_test hN (h.size i) ξ)

end Quartic5.LogGrid

end
end

section

/-! Large prime norms and the distribution of the finitely many unit classes. -/

noncomputable section
namespace Quartic5.LogGrid
open Semi Finset Real Filter Supply
open scoped Classical BigOperators Topology

variable {t A : ℝ} {W : Set Space} {D M : Level} {x : Residue.Ring M}

lemma Regular.lower (h : Regular W) :
    ∃ c : ℝ, 0 < c ∧ ∀ v ∈ W, c ≤ size v := by
  by_cases hu : W.Nonempty
  · obtain ⟨v,hv,hm⟩ := h.bounded.isCompact_closure.exists_isMinOn
      hu.closure size_cont.continuousOn
    exact ⟨size v,lt_of_le_of_ne (by unfold size; positivity) (solid_size (h.away v hv)).symm,
      fun w hw => hm (subset_closure hw)⟩
  exact ⟨1,one_pos,fun v hv => (hu ⟨v,hv⟩).elim⟩

lemma Regular.large (h : Regular W) (_ht : t^4 = 5) :
    ∀ᶠ Y : ℝ in atTop, ∀ a : Quad, Y⁻¹ • emb t a ∈ W → Y^3 < nval a := by
  obtain ⟨c,hc,hb⟩ := h.lower
  filter_upwards [eventually_gt_atTop (1:ℝ),eventually_gt_atTop c⁻¹] with Y hY h
  intro a ha
  have hy := zero_lt_one.trans hY
  have hi := hb _ ha
  rw [emb,size_smul,inv_pow,← mass_eq,le_inv_mul_iff₀ (by positivity)] at hi
  refine lt_of_lt_of_le ?_ hi
  rw [show Y^4 = Y^3*Y^1 by ring,mul_assoc]
  exact lt_mul_of_one_lt_right (by positivity) ((inv_lt_iff_one_lt_mul₀ hc).mp
    (h.trans_le (le_self_pow₀ hY.le (by decide : (1:ℕ) ≠ 0))))

variable [Fintype (Residue.Ring D)]

lemma Regular.lift_parts (hW : Regular W) (ht : t^4 = 5) (hd : 0 < D)
    (h : M ∣ D) (x : Residue.Ring M) :
    ∀ᶠ A : ℝ in atTop, Parts (lifts h x) (fun a => primes t W A D a) (primes t W A M x) := by
  filter_upwards [hW.large ht,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (idx D:ℝ)]
    with A hb hA ha
  have hp := zero_lt_one.trans_le hA
  constructor
  · intro a
    rw [mem_primes ht hW.bounded hp]
    constructor
    · rintro ⟨he,hg,hx⟩
      have hn : idx D < nval a := by
        exact_mod_cast ha.trans_lt ((le_self_pow₀ hA (by decide : (3:ℕ) ≠ 0)).trans_lt
          (hb _ he))
      have hu := isUnit_residue ((Nat.Prime.coprime_iff_not_dvd hg).mpr
        (fun hi => hn.not_ge (Nat.le_of_dvd (idx_pos hd) hi)))
      exact ⟨Residue.res D a,mem_lifts.mpr ⟨(down_res h a).trans hx,hu⟩,
        (mem_primes ht hW.bounded hp).mpr ⟨he,hg,rfl⟩⟩
    rintro ⟨w,hw,ha⟩
    obtain ⟨he,hg,hx⟩ := (mem_primes ht hW.bounded hp).mp ha
    exact ⟨he,hg,by rw [← down_res h,hx,(mem_lifts.mp hw).1]⟩
  intro a _ b _ y hy hz
  exact ((mem_primes ht hW.bounded hp).mp hy).2.2.symm.trans
    ((mem_primes ht hW.bounded hp).mp hz).2.2

lemma weight_at_lift (hd : 0 < D) (h : M ∣ D) (hx : IsUnit x) :
    weightConstant D * (lifts h x).card = weightConstant M := by
  have he : (phiK D:ℝ) = (lifts h x).card * (phiK M:ℝ) := by
    exact_mod_cast (lifts_card hd h hx).symm
  have hh : ((lifts h x).card:ℝ) ≠ 0 := by exact_mod_cast (lifts_nonempty hd h hx).card_pos.ne'
  rw [weightConstant,he,weightConstant,div_mul_eq_div_div,div_right_comm,
    div_mul_cancel₀ _ hh]

lemma Regular.lift_mass (hW : Regular W) (ht : t^4 = 5) (hp : 0 < vol W)
    (hd : 0 < D) (h : M ∣ D) (hx : IsUnit x)
    {y : Residue.Ring M} (hy : IsUnit y) :
    ∀ᶠ A : ℝ in atTop, ∀ a ∈ lifts h x,
      weight (primes t W A M x) (primes t W A D a) * (lifts h y).card ∈
        Set.Icc (0.99999:ℝ) 1.00001 := by
  apply (eventually_all_finset _).mpr
  intro a ha
  have hm := Semi.pos_of_dvd h hd
  have hu := (weight_limit ht hW hW hd (mem_lifts.mp ha).2 hm hx hp).mul_const
    ((lifts h y).card:ℝ)
  rw [div_mul_eq_mul_div,mul_right_comm (weightConstant D),weight_at_lift hd h hy,
    div_self (mul_pos (weightConstant_pos hm) hp).ne'] at hu
  exact hu.eventually (Icc_mem_nhds (by norm_num) (by norm_num))

end Quartic5.LogGrid

end
end
