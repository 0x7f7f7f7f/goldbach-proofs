import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.LiftEstimate
import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.Slabs

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from LocalProfile in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the pure quartic ring from LocalProfile in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-! Decompose real windows before taking count ratios. -/

noncomputable section
namespace Qrt2.LogGrid
open Semi Finset Real Filter Supply
open scoped Classical BigOperators Topology

variable {v : Space} {t A r δ : ℝ} {V : Finset Space} {D n m k l : ℕ} {w : Residue.Ring D}

def bins (t A : ℝ) (w : Residue.Ring D) (v : Space) (δ : ℝ) (p : Digits) :=
  primes t (slab v δ p) A D w

lemma bins_parts (ht : Fejer.Root t) (hA : 0 < A) (hv : solid v)
    (hδ : 0 < δ) (m : ℕ) (w : Residue.Ring D) (hr : tiny r) (hh : (m:ℝ)*δ ≤ 2000*r) :
    Parts (digits m) (bins t A w v δ) (primes t (cell v (m*δ)) A D w) := by
  have hm (x : Triple) (p : Digits) :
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

lemma bins_blocks (ht : Fejer.Root t) (hA : 0 < A) (hv : solid v)
    (hδ : 0 < δ) (k : ℕ) (w : Residue.Ring D) (u : Digits) (hr : tiny r) (hh : (k:ℝ)*δ ≤ 2000*r) :
    Parts (digits k) (fun p => bins t A w v δ (first k u+p)) (bins t A w v (k*δ) u) := by
  simp only [bins,slab_first]
  exact bins_parts ht hA (solid_corner hv _ _) hδ k w hr hh

lemma Layout.pieces (ht : Fejer.Root t) (h : Layout t r V) (hA : 0 < A) (w : Residue.Ring D) :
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

lemma Regular.count_limit {W : Set Space} (hW : Regular W) (ht : Fejer.Root t)
    (hd : 0 < D) (hw : IsUnit w) :
    Tendsto (fun A : ℝ => ((primes t W A D w).card:ℝ)*log (A^4)/A^4) atTop
      (𝓝 (weightConstant D * vol W)) :=
  prime_jordan ht hW.bounded hW.boundary hd hw

lemma Regular.count_pos {W : Set Space} (hW : Regular W) (ht : Fejer.Root t)
    (hd : 0 < D) (hw : IsUnit w) (hp : 0 < vol W) :
    ∀ᶠ A : ℝ in atTop, (primes t W A D w).Nonempty := by
  filter_upwards [(hW.count_limit ht hd hw).eventually
    (lt_mem_nhds (mul_pos (weightConstant_pos hd) hp))] with A hA
  by_contra hn
  simp [not_nonempty_iff_eq_empty.mp hn] at hA

lemma weight_limit {M : ℕ} {x : Residue.Ring M} {W U : Set Space}
    (ht : Fejer.Root t) (hW : Regular W) (hU : Regular U)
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
    (ht : Fejer.Root t) (hW : Regular W) (hU : Regular U)
    (hd : 0 < D) (hw : IsUnit w) (hp : 0 < vol W) :
    Tendsto (fun A : ℝ => weight (primes t W A D w) (primes t U A D w)) atTop
      (𝓝 (vol U / vol W)) := by
  simpa only [mul_div_mul_left _ _ (weightConstant_pos hd).ne']
    using weight_limit ht hW hU hd hw hd hw hp

lemma bins_macro (ht : Fejer.Root t) (hv : solid v) (hr : 0 < r)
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

end Qrt2.LogGrid

end
end

section

/-! Mixtures of finite profiles and their Fourier errors. -/

noncomputable section
namespace Qrt2.LogGrid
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
    Qrt2.Fejer.wave (blend I p F) ξ = ∑ i ∈ I, (p i : ℂ) * Qrt2.Fejer.wave (F i) ξ :=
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
    (he : ∀ i ∈ I, ‖Qrt2.Fejer.wave (F i) ξ - g i‖ ≤ ε) :
    ‖Qrt2.Fejer.wave (blend I p F) ξ - (∑ i ∈ I, (p i : ℂ)*g i)‖ ≤ ε := by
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

end Qrt2.LogGrid

end
end

section

/-! Assign the exact output masses to integer points, directly on the finite grid. -/

noncomputable section
namespace Qrt2.LogGrid
open Semi Finset Edge
open scoped Classical BigOperators

variable {N T : ℕ} {U : Finset Triple} {ι : Type*} [Fintype ι]
    {W : ι → Finset Triple} {a : ι → ℝ}

def spot (N : ℕ) (U : Finset Triple) (y : Grid N) : ℂ :=
  if y ∈ U.image (reduce N) then (U.card : ℂ)⁻¹ else 0

def scatter (N : ℕ) (a : ι → ℝ) (W : ι → Finset Triple) :=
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

structure ScatterReady (T : ℕ) (W : ι → Finset Triple) (c : ℝ) : Prop where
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
    Qrt2.Fejer.wave (scatter N a W) ξ =
      ∑ i, (a i:ℂ) * (𝔼 u ∈ W i, ξ (reduce N u)) := by
  rw [scatter,blend_wave]
  exact sum_congr rfl fun i _ => congrArg ((a i:ℂ)*·) (spot_test hN (h.size i) ξ)

end Qrt2.LogGrid

end
end

section

/-! Large prime norms and the distribution of the finitely many unit classes. -/

noncomputable section
namespace Qrt2.LogGrid
open Semi Finset Real Filter Supply
open scoped Classical BigOperators Topology

variable {t A : ℝ} {W : Set Space} {D M : ℕ} {x : Residue.Ring M}

lemma Regular.lower (h : Regular W) :
    ∃ c : ℝ, 0 < c ∧ ∀ v ∈ W, c ≤ size v := by
  by_cases hu : W.Nonempty
  · obtain ⟨v,hv,hm⟩ := h.bounded.isCompact_closure.exists_isMinOn
      hu.closure size_cont.continuousOn
    exact ⟨size v,prod_pos (fun i _ => norm_pos_iff.mpr (h.away v hv i)),
      fun w hw => hm (subset_closure hw)⟩
  exact ⟨1,one_pos,fun v hv => (hu ⟨v,hv⟩).elim⟩

lemma Regular.large (h : Regular W) (_ht : Fejer.Root t) :
    ∀ᶠ Y : ℝ in atTop, ∀ a : Triple, Y⁻¹ • emb t a ∈ W → Y^2 < nval a := by
  obtain ⟨c,hc,hb⟩ := h.lower
  filter_upwards [eventually_gt_atTop (1:ℝ),eventually_gt_atTop c⁻¹] with Y hY h
  intro a ha
  have hy := zero_lt_one.trans hY
  have hi := hb _ ha
  rw [emb,size_smul,inv_pow,← mass_eq,le_inv_mul_iff₀ (by positivity)] at hi
  refine lt_of_lt_of_le ?_ hi
  rw [show Y^4 = Y^2*Y^2 by ring,mul_assoc]
  exact lt_mul_of_one_lt_right (by positivity) ((inv_lt_iff_one_lt_mul₀ hc).mp
    (h.trans_le (le_self_pow₀ hY.le (by decide : (2:ℕ) ≠ 0))))

variable [Fintype (Residue.Ring D)]

lemma Regular.lift_parts (hW : Regular W) (ht : Fejer.Root t) (hd : 0 < D)
    (h : M ∣ D) (x : Residue.Ring M) :
    ∀ᶠ A : ℝ in atTop, Parts (lifts h x) (fun a => primes t W A D a) (primes t W A M x) := by
  filter_upwards [hW.large ht,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (Supply.period D:ℝ)]
    with A hb hA ha
  have hp := zero_lt_one.trans_le hA
  constructor
  · intro a
    rw [mem_primes ht hW.bounded hp]
    constructor
    · rintro ⟨he,hg,hx⟩
      have hn : Supply.period D < nval a := by
        exact_mod_cast ha.trans_lt ((le_self_pow₀ hA (by decide : (2:ℕ) ≠ 0)).trans_lt
          (hb _ he))
      have hu := isUnit_residue ((Nat.Prime.coprime_iff_not_dvd hg).mpr
        (fun hi => hn.not_ge (Nat.le_of_dvd (Supply.period_pos hd) hi)))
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

lemma Regular.lift_mass (hW : Regular W) (ht : Fejer.Root t) (hp : 0 < vol W)
    (hd : 0 < D) (h : M ∣ D) (hx : IsUnit x)
    {y : Residue.Ring M} (hy : IsUnit y) :
    ∀ᶠ A : ℝ in atTop, ∀ a ∈ lifts h x,
      weight (primes t W A M x) (primes t W A D a) * (lifts h y).card ∈
        Set.Icc (0.99999:ℝ) 1.00001 := by
  apply (eventually_all_finset _).mpr
  intro a ha
  have hm := Nat.pos_of_dvd_of_pos h hd
  have hu := (weight_limit ht hW hW hd (mem_lifts.mp ha).2 hm hx hp).mul_const
    ((lifts h y).card:ℝ)
  rw [div_mul_eq_mul_div,mul_right_comm (weightConstant D),weight_at_lift hd h hy,
    div_self (mul_pos (weightConstant_pos hm) hp).ne'] at hu
  exact hu.eventually (Icc_mem_nhds (by norm_num) (by norm_num))

end Qrt2.LogGrid

end
end



-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the pure quartic ring from LocalProfile in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-! Uniform cell estimates for the prime histograms. -/

noncomputable section
namespace Qrt2.LogGrid
open Semi Finset Real Filter Supply
open scoped Classical BigOperators Topology

variable {v : Space} {t A r δ : ℝ} {D T n m k l : ℕ} {w : Residue.Ring D}

lemma bins_sieve (ht : Fejer.Root t) (hr : tiny r) (hv : solid v) (hu : l ≤ 1002) (hd : 0 < D) :
    ∀ᶠ T : ℕ in atTop, ∀ Y : ℝ, (T:ℝ)^(0.4:ℝ) ≤ Y → ∀ w : Residue.Ring D,
      ∀ p ∈ digits (l*mesh T), ((bins t Y w v (step T r) p).card:ℝ) * log (Y^4) / Y^4 ≤
        2.001 * weightConstant D * vol (slab v (step T r) p) := by
  obtain ⟨L,_,J,hJ,b,hb,d,hd',hs⟩ := Sieve.slab_shapes hr hv
  have h4 : (0:ℝ) < 0.4 := by norm_num
  filter_upwards [step_short hr.pos (by norm_num : (0:ℝ) < 1),
    large_from_power h4 ((cell_regular hv (l*r)).large ht),large_from_power h4
    (Sieve.sharp_count (L:=L) ht hJ hb hd' D hd),eventually_gt_atTop (0:ℕ)] with T hl hg hw hT
  intro Y hY w p hp
  have hy := lt_of_lt_of_le (by positivity) hY
  have hv' := solid_corner hv (step T r) p
  have hsize : ((l*mesh T:ℕ):ℝ)*step T r ≤ 1002*r := by
    rw [step_scale]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu) hr.pos.le
  have hh := hw Y hY w (step T r) _ (by simpa using hl Y hY)
    (hs (step_pos T hr.pos) hp hsize)
  have hn (x) (hx : x ∈ bins t Y w v (step T r) p) : Y^2 < nval x := by
    apply hg Y hY
    rw [← step_scale T l r]
    exact slab_sub v (step_pos T hr.pos).le hp ((mem_primes ht (cell_bounded hv' _) hy).mp hx).1
  refine (div_le_div_of_nonneg_right (hh hn) (by positivity : 0 ≤ Y^4)).trans ?_
  rw [weightConstant,slab,div_right_comm,mul_div_cancel_right₀ _ (by positivity)]
  exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv]; ring)

lemma count_cap {X Y S U c z : ℝ} (hx : 0 < X) (hs : 0 < S) (hc : 0 < c)
    (hz : 0 < z) (h₁ : 0.999 * (c*S) ≤ X*z)
    (h₂ : Y*z ≤ 2.001*c*U) (h₃ : U * (m:ℝ)^4 ≤ (1+1/10^31)*S) :
    Y/X * (m:ℝ)^4 ≤ 2.004 := by
  rw [div_mul_eq_mul_div,div_le_iff₀ hx]
  apply le_of_mul_le_mul_right _ hz
  have ha := mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (m:ℝ)^4)
  have hb := mul_le_mul_of_nonneg_left h₃ hc.le
  linarith only [h₁,ha,hb,mul_pos hc hs]

lemma bins_cap (ht : Fejer.Root t) (hr : tiny r) (hv : solid v)
    (hl : 0 < l) (hu : l ≤ 1002) (hd : 0 < D) (hw : IsUnit w) :
    ∀ᶠ T : ℕ in atTop, ∀ Y : ℝ, (T:ℝ)^(0.4:ℝ) ≤ Y →
      (primes t (cell v (l*r)) Y D w).Nonempty ∧
      ∀ p ∈ digits (l*mesh T), weight (primes t (cell v (l*r)) Y D w)
        (bins t Y w v (step T r) p) * ((l*mesh T:ℕ):ℝ)^4 ≤ 2.004 := by
  have hp : 0 < (l:ℝ)*r := mul_pos (by positivity) hr.pos
  have hs := cell_vol_pos hv hp
  have hc := weightConstant_pos hd
  have h₀ := (cell_regular hv (l*r)).count_pos ht hd hw hs
  have h₁ := ((cell_regular hv (l*r)).count_limit ht hd hw).eventually
    (lt_mem_nhds (show 0.999*(weightConstant D * vol (cell v (l*r))) <
      weightConstant D * vol (cell v (l*r)) by linarith only [mul_pos hc hs]))
  have h4 : (0:ℝ) < 0.4 := by norm_num
  filter_upwards [large_from_power h4 h₀,large_from_power h4 h₁,bins_sieve ht hr hv hu hd,
    large_from_power h4 (eventually_gt_atTop (1:ℝ))] with T hp' hx hy ht'
  intro Y hY
  have hpos := ht' Y hY
  have hz := log_pos (one_lt_pow₀ hpos (by decide : (4:ℕ) ≠ 0))
  have hy' := zero_lt_one.trans hpos
  refine ⟨hp' Y hY,fun p h => ?_⟩
  have hu' : ((l*mesh T:ℕ):ℝ)*step T r ≤ 2000*r := by
    rw [step_scale]
    apply mul_le_mul_of_nonneg_right _ hr.pos.le
    exact_mod_cast (show l ≤ 2000 by omega)
  have h₃ := (volume_compare hv (step_pos T hr.pos).le h hr hu').1
  rw [step_scale] at h₃
  refine count_cap (by exact_mod_cast (hp' Y hY).card_pos) hs hc
    (div_pos hz (by positivity : 0 < Y^4)) ?_ ?_ h₃
  · rw [← mul_div_assoc]
    exact (hx Y hY).le
  rw [← mul_div_assoc]
  exact hy Y hY w p h

end Qrt2.LogGrid

end
end

section

/-! The laws obtained from the actual two prime samples satisfy the finite estimates. -/

noncomputable section
namespace Qrt2.LogGrid
open Semi Finset Real Filter Supply
open scoped Classical BigOperators Topology

variable {v : Space} {t A B r : ℝ} {D T n l : ℕ} {w : Residue.Ring D}

def sampleLaw (n T l : ℕ) (t A : ℝ) (w : Residue.Ring D) (v : Space) (r : ℝ) :=
  hist n (l*mesh T) (primes t (cell v (l*r)) A D w) (bins t A w v (step T r))

lemma sample_cap (ht : Fejer.Root t) (hr : tiny r) (hv : solid v)
    (hl : 0 < l) (hu : l ≤ 1002) (hd : 0 < D) (hw : IsUnit w) :
    ∀ᶠ T : ℕ in atTop, ∀ Y : ℝ, (T:ℝ)^(0.4:ℝ) ≤ Y →
      (primes t (cell v (l*r)) Y D w).Nonempty ∧
      ∀ n [NeZero n], n = radix T →
        Capped n (l*mesh T) (sampleLaw n T l t Y w v r) := by
  filter_upwards [eventually_gt_atTop (0:ℕ),bins_cap ht hr hv hl hu hd hw] with T hT h
  intro Y hY
  obtain ⟨he,hw⟩ := h Y hY
  refine ⟨he,?_⟩
  intro n _ hn
  have hn' : l*mesh T ≤ n := hn.symm ▸ Nat.mul_le_mul_right (mesh T) hu
  apply hist_cap hn' _ he hw
  have hy := lt_of_lt_of_le (by positivity) hY
  simpa only [step_scale] using bins_parts ht hy hv (step_pos T hr.pos) (l*mesh T) w hr
    (by rw [step_scale]; apply mul_le_mul_of_nonneg_right _ hr.pos.le
        exact_mod_cast (show l ≤ 2000 by omega))

lemma sample_flat (ht : Fejer.Root t) (hr : tiny r) (hv : solid v)
    (hl : 0 < l) (hu : l ≤ 1002) (hd : 0 < D) (hw : IsUnit w) :
    ∀ᶠ T : ℕ in atTop, ∀ Y : ℝ, (T:ℝ)^(0.4:ℝ) ≤ Y →
      ∀ n [NeZero n], n = radix T →
        Flat n (l*sections) (depth T) (sampleLaw n T l t Y w v r) := by
  have hc : (l:ℝ)*r ≤ 2000*r :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show l ≤ 2000 by omega)) hr.pos.le
  have hh := bins_macro ht hv (mul_pos (by positivity : (0:ℝ) < l) hr.pos)
    hr hc (Nat.mul_pos hl (show 0 < sections by decide)) hd hw
  filter_upwards [eventually_gt_atTop (0:ℕ),large_from_power
    (by norm_num : (0:ℝ) < 0.4) hh] with T hT h
  intro Y hY n _ hn
  have hy := lt_of_lt_of_le (by positivity) hY
  have hn' : l*sections*depth T ≤ n := by
    rw [mul_assoc,hn]
    exact Nat.mul_le_mul_right _ hu
  rw [sampleLaw,mesh,← mul_assoc]
  apply hist_flat hn' _ (h Y hY)
  intro u _
  rw [← step_macro T l hl r]
  refine bins_blocks ht hy hv (step_pos T hr.pos) _ _ u hr ?_
  rw [step_macro T l hl r]
  have hls : 1 ≤ ((l*sections:ℕ):ℝ) := by
    exact_mod_cast Nat.mul_pos hl (show 0 < sections by decide)
  exact (div_le_self (mul_nonneg (Nat.cast_nonneg l) hr.pos.le) hls).trans hc

def productLaw (n T : ℕ) [NeZero n] (t r A B : ℝ) (a b : Residue.Ring D) (v : Space) :=
  jitter (sampleLaw n T 1 t A a unity r) (sampleLaw n T 1000 t B b v r)

structure PairReady (t r : ℝ) (v : Space) (T : ℕ) (A B : ℝ)
    (a b : Residue.Ring D) : Prop where
  left : (primes t (cell unity r) A D a).Nonempty
  right : (primes t (cell v (1000*r)) B D b).Nonempty
  law : ∀ n [NeZero n], n = radix T → Law (productLaw n T t r A B a b v)
  moment : ∀ n [NeZero n], n = radix T →
    (n:ℝ)^4 * ∑ x, (productLaw n T t r A B a b v x)^2 ≤ 1.56

lemma pair_ready (ht : Fejer.Root t) (hr : tiny r) (hv : solid v)
    (hd : 0 < D) {a b : Residue.Ring D} (ha : IsUnit a) (hb : IsUnit b) :
    ∀ᶠ T : ℕ in atTop, ∀ A B : ℝ, (T:ℝ)^(0.4:ℝ) ≤ A → (T:ℝ)^(0.4:ℝ) ≤ B →
      PairReady t r v T A B a b := by
  filter_upwards [sample_cap (l:=1) ht hr solid_one (by decide) (by decide) hd ha,
    sample_cap (l:=1000) ht hr hv (by decide) (by decide) hd hb,
    sample_flat (l:=1000) ht hr hv (by decide) (by decide) hd hb]
    with T h₁ h₂ h₃
  intro A B hA hB
  obtain ⟨h₁,h₁'⟩ := h₁ A hA
  obtain ⟨h₂,h₂'⟩ := h₂ B hB
  refine ⟨by simpa only [Nat.cast_one,one_mul] using h₁,
    by simpa only [Nat.cast_ofNat] using h₂,?_,?_⟩
  · intro n _ hn
    exact law_jitter (h₁' n hn).1 (h₂' n hn).1
  intro n _ hn
  have hx := h₁' n hn
  rw [one_mul] at hx
  exact contract (m:=mesh T) (n:=n) (depth_pos T) rfl hn hx (h₂' n hn) (h₃ B hB n hn)

end Qrt2.LogGrid

end
end


-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the pure quartic ring from LocalProfile in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-! Each output cell has enough actual lattice points in the prescribed class. -/

noncomputable section
namespace Qrt2.LogGrid
open Semi Finset Real Filter Supply
open scoped Classical BigOperators

variable {v : Space} {t A r : ℝ} {D T n : ℕ} {w : Residue.Ring D}

def bucket (t r : ℝ) (v : Space) (T : ℕ) (w : Residue.Ring D) (p : Digits) : Finset Triple :=
  (lattice t (slab v (step T r) p) T).filter fun x => Residue.res D x = w

lemma mem_bucket (ht : Fejer.Root t) (hv : solid v) (hT : 0 < T)
    {x : Triple} {p : Digits} :
    x ∈ bucket t r v T w p ↔ (T:ℝ)⁻¹ • emb t x ∈ slab v (step T r) p ∧ Residue.res D x = w := by
  rw [bucket,mem_filter,slab,mem_lattice ht (cell_bounded (solid_corner hv _ _) _) (by positivity)]

lemma bucket_estimate (ht : Fejer.Root t) (hv : solid v) (hr : tiny r) (hd : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop, ∀ w : Residue.Ring D, ∀ p ∈ digits (radix T),
      vol (slab v (step T r) p) * T^4 / (Supply.period D:ℝ) - C*(T:ℝ)^3 ≤
        (bucket t r v T w p).card := by
  obtain ⟨L,_,J,hJ,b,_,d,hd',hs⟩ := Sieve.slab_shapes hr hv
  have hD : 1 ≤ (Supply.period D:ℝ) := by exact_mod_cast Supply.period_pos hd
  have hp := Supply.period_pos hd
  obtain ⟨C,hC,h⟩ := Sieve.shape_window (L:=L) (b:=b) ht hJ hd' hD
    (le_refl (0:ℝ)) (by norm_num)
  refine ⟨C/(Supply.period D:ℝ),by positivity,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 1,
    step_short hr.pos (by norm_num : (0:ℝ) < 1)] with T hw hT hε
  intro w p hp
  have h₁ : 1 ≤ (T:ℝ) := by exact_mod_cast hT
  have hδ : (T:ℝ)^(-0.00001:ℝ) ≤ step T r := by
    simpa only [one_mul] using hε T (Real.rpow_le_self_of_one_le h₁ (by norm_num))
  have hsize : (radix T:ℝ)*step T r ≤ 1002*r := by
    simp only [radix,step_scale,Nat.cast_ofNat,le_refl]
  have hh := (hw (Z:=1) (modulus_ne hd) (by simpa [Supply.period] using le_self_pow₀ hD (by decide : (4:ℕ) ≠ 0)) hδ (hs (step_pos T hr.pos) hp hsize)).single w
  rw [add_zero,show (T:ℝ)^(3:ℝ) = (T:ℝ)^3 by norm_cast] at hh
  rw [div_mul_eq_mul_div,← sub_div,div_le_iff₀ (by positivity),mul_comm _ ((Supply.period D:ℝ))]
  unfold bucket
  linarith! only [(abs_le.mp hh).1]

lemma bucket_vol (hr : tiny r) (hv : solid v) {p : Digits} (hp : p ∈ digits (radix T)) :
    0.999 * vol (cell v (1000*r)) ≤ vol (slab v (step T r) p)*(radix T:ℝ)^4 := by
  have he : (radix T:ℝ)*step T r = 1002*r := by
    simpa only [Nat.cast_ofNat,radix] using step_scale T 1002 r
  have hs : (radix T:ℝ)*step T r ≤ 2000*r := by linarith only [he,hr.pos]
  have hh := (volume_compare hv (step_pos T hr.pos).le hp hr hs).2
  rw [he] at hh
  have hm := vol_mono (cell_bounded hv (1002*r))
    (cell_mono v (by linarith only [hr.pos] : 1000*r ≤ 1002*r))
  have hn := cell_vol_pos hv (by linarith only [hr.pos] : 0 < 1000*r)
  linarith only [hh,hm,hn]

lemma bucket_arith {C A D T V U n : ℝ}
    (hT : 1000 ≤ T) (hD : 0 < D) (hV : 0 < V)
    (hs : 0.999 * V ≤ U*n^4) (hc : (1000*C*D/V)*n^4 ≤ T)
    (hn : 0 ≤ n) (hb : U*T^4/D - C*T^3 ≤ A) :
    (2*T+1)^4 / D * V ≤ 16.2 * A * n^4 := by
  have ht : 0 < T := by linarith
  have he : (2*T+1)^4 ≤ (2.001*T)^4 := by
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hT]) 4
  rw [div_mul_eq_mul_div,div_le_iff₀ hV] at hc
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)] at hb
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right he hV.le,
    mul_le_mul_of_nonneg_right hc (pow_nonneg ht.le 3),
    mul_le_mul_of_nonneg_right hb (pow_nonneg hn 4),
    mul_le_mul_of_nonneg_right hs (pow_nonneg ht.le 4),mul_pos hV (pow_pos ht 4)]

theorem bucket_lower (ht : Fejer.Root t) (hv : solid v) (hr : tiny r) (hd : 0 < D) :
    ∀ᶠ T : ℕ in atTop, ∀ w : Residue.Ring D, ∀ p ∈ digits (radix T),
      share D T * vol (cell v (1000*r)) ≤ 16.2 * (bucket t r v T w p).card * (radix T:ℝ)^4 := by
  have hdp := Supply.period_pos hd
  obtain ⟨K,hK,h⟩ := bucket_estimate ht hv hr hd
  have hV := cell_vol_pos hv (by linarith only [hr.pos] : 0 < 1000*r)
  filter_upwards [h,eventually_ge_atTop (1000:ℕ),
    mesh_cube (1000*K*(Supply.period D:ℝ)/vol (cell v (1000*r))) (by positivity)] with T hb hT hC
  intro w p hp
  exact bucket_arith (by exact_mod_cast hT) (by positivity) hV (bucket_vol hr hv hp)
    hC (by positivity) (hb w p hp)

end Qrt2.LogGrid

end
end

section

/-! The profile localized to one of the enlarged real cells. -/

noncomputable section
namespace Qrt2.LogGrid
open Semi Edge Finset Supply Filter
open scoped Classical BigOperators

def target (n T : ℕ) (t r : ℝ) (v : Space) {D : ℕ} (w : Residue.Ring D)
    (i : Point n) := bucket t r v T w (digit i)

def minimumCount (T n D : ℕ) (v : Space) (r : ℝ) : ℝ :=
  share D T * vol (cell v (1000*r)) / (16.2 * (n:ℝ)^4)

structure Resident {D N : ℕ} [NeZero N] (T : ℕ) (t r : ℝ) (v : Space)
    (w : Residue.Ring D) (f : Grid N → ℂ) : Prop where
  support : ∀ y, f y ≠ 0 → ∃ u, ‖u‖ ≤ (T:ℝ) ∧ reduce N u = y ∧ Residue.res D u = w ∧
    (T:ℝ)⁻¹ • emb t u ∈ cell v (1002*r)
  mass : ∑ y, f y = 1
  moment : (∑ y, ‖f y‖^2) * share D T * vol (cell v (1000*r)) ≤ 25.272

variable {v : Space} {V : Finset Space} {t r : ℝ} {D T N n : ℕ} [NeZero n]
    {w : Residue.Ring D}

lemma target_mem (ht : Fejer.Root t) (hT : 0 < T) (hr : 0 < r)
    (hv : solid v) (hn : n = radix T) {x : Triple} {i : Point n}
    (hx : x ∈ target n T t r v w i) :
    (T:ℝ)⁻¹ • emb t x ∈ cell v (1002*r) ∧ Residue.res D x = w := by
  obtain ⟨hm,hx⟩ := (mem_bucket ht hv hT).mp hx
  refine ⟨?_,hx⟩
  have he := slab_sub v (step_pos T hr).le (digit_lt i) hm
  rw [hn,radix,step_scale,Nat.cast_ofNat] at he
  exact he

lemma target_ready (ht : Fejer.Root t) (hl : Layout t r V) (hv : v ∈ V)
    (hd : 0 < D) :
    ∀ᶠ T : ℕ in atTop, ∀ (n : ℕ) [NeZero n], n = radix T → ∀ w : Residue.Ring D,
      ScatterReady T (target n T t r v w) (minimumCount T n D v r) := by
  have hvs := hl.solid v hv
  have hr := hl.small.pos
  filter_upwards [bucket_lower ht hvs hl.small hd,eventually_gt_atTop (0:ℕ)]
    with T hB hT
  intro n _ hn w
  have hn' : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  constructor
  · intro i x hx
    exact (mem_body ht (by positivity : 0 < (T:ℝ))).mp
      (hl.inside (mem_patch.mpr ⟨v,hv,(target_mem ht hT hr hvs hn hx).1⟩))
  · intro i j x hi hj
    have hsize : (n:ℝ)*step T r ≤ 2000*r := by
      rw [hn,radix,step_scale,Nat.cast_ofNat]; linarith only [hr]
    have he := slab_unique hvs (step_pos T hr) hl.small hsize (digit_lt i) (digit_lt j)
      ((mem_bucket ht hvs hT).mp hi).1 ((mem_bucket ht hvs hT).mp hj).1
    exact (code_digit i).symm.trans ((congrArg (code n) he).trans (code_digit j))
  · intro i
    rw [minimumCount,div_le_iff₀ (by positivity)]
    have hh := hB w (digit i) (by rw [← hn]; exact digit_lt i)
    rw [← hn] at hh
    unfold target
    linarith only [hh]
  · have hu := share_pos hd T
    have hp := cell_vol_pos hvs (by linarith only [hr] : 0 < 1000*r)
    unfold minimumCount
    positivity

variable [NeZero N]

lemma scatter_resident (ht : Fejer.Root t) (hl : Layout t r V) (hv : v ∈ V)
    (hd : 0 < D) (hT : 0 < T) (hN : 32*T < N) (hn : n = radix T)
    {a : Point n → ℝ} (ha : Law a) (hm : (n:ℝ)^4 * ∑ x, a x^2 ≤ 1.56)
    (hs : ScatterReady T (target n T t r v w) (minimumCount T n D v r)) :
    Resident T t r v w (scatter N a (target n T t r v w)) := by
  refine ⟨?_,hs.mass hN ha.total,?_⟩
  · intro y hy
    obtain ⟨i,_,hi⟩ := blend_support hy
    obtain ⟨x,hx,he⟩ := spot_loc hi
    have ht' := target_mem ht hT hl.small.pos (hl.solid v hv) hn hx
    exact ⟨x,hs.size i x hx,he,ht'.2,ht'.1⟩
  have he := hs.energy hN a
  have hp := share_pos hd T
  have hv' := cell_vol_pos (hl.solid v hv) (by linarith only [hl.small.pos] : 0 < 1000*r)
  rw [minimumCount,div_div_eq_mul_div,le_div_iff₀ (by positivity)] at he
  linarith only [he,hm]

end Qrt2.LogGrid

end
end

section

/-! A normalized profile on a single residue class of the lifted modulus. -/
open Finset
open scoped Classical BigOperators
noncomputable section
namespace Qrt2.LogGrid
open Edge Semi Supply

structure Single {D N : ℕ} [NeZero N] (T : ℕ) (w : Residue.Ring D) (f : Grid N → ℂ) :
    Prop where
  support : ∀ y, f y ≠ 0 → ∃ u, ‖u‖ ≤ (T:ℝ) ∧ reduce N u = y ∧ Residue.res D u = w
  mass : ∑ y, f y = 1
  moment : (∑ y, ‖f y‖^2) ≤ (1.61:ℝ) / share D T

variable {D N T : ℕ} [NeZero N] {w : Residue.Ring D} {f : Grid N → ℂ}

lemma Single.only (hs : Single T w f) (hN : 32*T < N) {r : Residue.Ring D}
    {x : Triple} (hx : x ∈ bulk D T r) (hne : f (reduce N x) ≠ 0) : w = r := by
  obtain ⟨u,hu,he,hr⟩ := hs.support _ hne
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  have he' := grid_equal hN (by linarith [box_mem.mp hx,Nat.cast_nonneg (α:=ℝ) T]) hu he.symm
  exact hr.symm.trans (he' ▸ hx')

lemma Single.bulk_sum (hs : Single T w f) (hN : 32*T < N) {R : Type*}
    [AddCommMonoid R] (g : ℂ → R) (hg : g 0 = 0) :
    (∑ x ∈ bulk D T w, g (f (reduce N x))) = ∑ y, g (f y) := by
  have hi : Set.InjOn (reduce N) ↑(bulk D T w) := by
    intro a ha b hb he
    have hh := box_mem.mp (mem_filter.mp ha).1
    exact grid_equal hN (by linarith [Nat.cast_nonneg (α:=ℝ) T])
      (box_mem.mp (mem_filter.mp hb).1) he
  rw [← sum_image hi (f:=fun y => g (f y))]
  refine sum_subset (subset_univ _) ?_
  intro y _ hy
  suffices f y = 0 by rw [this,hg]
  by_contra hn
  obtain ⟨u,hu,he,hr⟩ := hs.support _ hn
  exact hy (mem_image.mpr ⟨u,mem_filter.mpr ⟨box_mem.mpr hu,hr⟩,he⟩)

lemma Single.bulk_mass (hs : Single T w f) (hN : 32*T < N) :
    (∑ x ∈ bulk D T w, (f (reduce N x)).re) = 1 := by
  rw [hs.bulk_sum hN Complex.re Complex.zero_re,← Complex.re_sum,hs.mass,Complex.one_re]

lemma Single.bulk_moment (hs : Single T w f) (hN : 32*T < N) :
    (∑ x ∈ bulk D T w, ‖f (reduce N x)‖^2) ≤ (1.61:ℝ) / share D T := by
  rw [hs.bulk_sum hN (fun z => ‖z‖^2) (by simp)]
  exact hs.moment

end Qrt2.LogGrid

end
end

section

/-!
Condition on both unit lifts. With the first lift fixed, multiplication
by it sends the second lift set bijectively onto the output lift set.
Average over the first lift by convexity.
-/
open Finset
open scoped Classical BigOperators
noncomputable section
namespace Qrt2.LogGrid
open Semi Supply Edge

variable {D N M T : ℕ} [NeZero N] [Fintype (Residue.Ring D)]
  {x y : Residue.Ring M} {h : M ∣ D}

omit [NeZero N] in
theorem profile_blend {ι : Type*} {I : Finset ι} {p : ι → ℝ} {f : ι → Grid N → ℂ}
    (hp : ∀ i ∈ I, 0 ≤ p i) (hu : ∑ i ∈ I, p i = 1)
    (hf : ∀ i ∈ I, Profile T h x (f i)) : Profile T h x (blend I p f) := by
  constructor
  · intro v hv
    obtain ⟨i,hi,hn⟩ := blend_support hv
    exact (hf i hi).support v hn
  · intro w hw
    simp only [blend,Complex.re_sum,Complex.re_ofReal_mul]
    rw [sum_comm]
    simp only [← mul_sum]
    have hh := sum_le_sum (s:=I) fun i hi =>
      mul_le_mul_of_nonneg_left ((hf i hi).mass w hw) (hp i hi)
    rw [← sum_mul,hu,one_mul] at hh
    exact hh
  intro w hw
  refine (sum_le_sum fun z _ => blend_jensen hp hu f (reduce N z)).trans ?_
  rw [sum_comm]
  simp only [← mul_sum]
  have hh := sum_le_sum (s:=I) fun i hi =>
    mul_le_mul_of_nonneg_left ((hf i hi).moment w hw) (hp i hi)
  rw [← sum_mul,hu,one_mul] at hh
  exact hh

private lemma weight_moment {p H V : ℝ} (hp : 0 ≤ p) (hh : 0 < H) (hv : 0 < V)
    (hb : p*H ≤ 1.00001) : p^2 * (1.61/V) ≤ 1.65/(V*H^2) := by
  have hs := pow_le_pow_left₀ (mul_nonneg hp hh.le) hb 2
  rw [mul_pow] at hs
  field_simp
  linarith only [hs]

private lemma blend_fixed {a : Residue.Ring D} (hd : 0 < D) (hN : 32*T<N)
    (hx : IsUnit x) (hy : IsUnit y) (ha : a ∈ lifts h x) {p : Residue.Ring D → ℝ}
    (hp : ∀ b ∈ lifts h y, 0 ≤ p b)
    (hw : ∀ b ∈ lifts h y, p b * (lifts h (x*y)).card ∈ Set.Icc (0.99999:ℝ) 1.00001)
    {f : Residue.Ring D → Grid N → ℂ} (hf : ∀ b ∈ lifts h y, Single T (a*b) (f b)) :
    Profile T h (x*y) (blend (lifts h y) p f) := by
  have hh : 0 < ((lifts h (x*y)).card:ℝ) := by
    exact_mod_cast card_pos.mpr (lifts_nonempty hd h (hx.mul hy))
  have he (b) (hb : b ∈ lifts h y) (u : Triple) (hu : u ∈ bulk D T (a*b)) :
      blend (lifts h y) p f (reduce N u) = (p b:ℂ) * f b (reduce N u) := by
    apply blend_one hb
    intro c hc hne
    exact (mem_lifts.mp ha).2.mul_right_injective ((hf c hc).only hN hu hne)
  constructor
  · intro z hz
    obtain ⟨b,hb,hb'⟩ := blend_support hz
    obtain ⟨v,hv,hr,hv'⟩ := (hf b hb).support _ hb'
    exact ⟨v,hv,hr,hv' ▸ mul_mem_lifts ha hb⟩
  · intro w hw'
    obtain ⟨b,hb,rfl⟩ := (mul_lifts_bijective ha y).surjOn hw'
    have hv := (hf b hb).bulk_mass hN
    calc
      _ ≤ p b := (div_le_iff₀ hh).mpr (le_trans (by norm_num) (hw b hb).1)
      _ = p b * (∑ u ∈ bulk D T (a*b), (f b (reduce N u)).re) := by rw [hv,mul_one]
      _ = _ := by
        rw [mul_sum]
        exact sum_congr rfl fun u hu => by rw [he b hb u hu,Complex.re_ofReal_mul]
  intro w hw'
  obtain ⟨b,hb,rfl⟩ := (mul_lifts_bijective ha y).surjOn hw'
  refine le_trans ?_ (weight_moment (hp b hb) hh (share_pos hd T) (hw b hb).2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((hf b hb).bulk_moment hN) (sq_nonneg _))
  rw [mul_sum]
  refine le_of_eq (sum_congr rfl fun u hu => ?_)
  rw [he b hb u hu,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]


private lemma parts_wave {ι : Type*} {I : Finset ι} {P : ι → Finset Triple}
    {S : Finset Triple} (hp : Parts I P S) (L : Finset Triple) (ξ : Freq N) :
    Qrt2.Fejer.wave (measure N L S) ξ =
      ∑ i ∈ I, (weight S (P i):ℂ) * Qrt2.Fejer.wave (measure N L (P i)) ξ := by
  simp only [wave_measure]
  rw [expect_comm,hp.avg]
  exact sum_congr rfl fun i _ => congrArg (_ * ·) (expect_comm _ _ _)

theorem lift_profile {L R : Finset Triple} {P Q : Residue.Ring D → Finset Triple}
    (hd : 0 < D) (h : M ∣ D) (hN : 32*T<N) (hx : IsUnit x) (hy : IsUnit y)
    (hL : L.Nonempty) (hR : R.Nonempty)
    (hp : Parts (lifts h x) P L) (hq : Parts (lifts h y) Q R)
    (hw : ∀ b ∈ lifts h y, weight R (Q b) * (lifts h (x*y)).card ∈ Set.Icc (0.99999:ℝ) 1.00001)
    {U : Freq N → Prop} {ε : ℝ}
    (hf : ∀ a ∈ lifts h x, ∀ b ∈ lifts h y,
      ∃ f : Grid N → ℂ, Single T (a*b) f ∧
        ∀ ξ, U ξ → ‖Qrt2.Fejer.wave f ξ - Qrt2.Fejer.wave (measure N (P a) (Q b)) ξ‖ ≤ ε) :
    ∃ S, Profile T h (x*y) S ∧
      ∀ ξ, U ξ → ‖Qrt2.Fejer.wave S ξ - Qrt2.Fejer.wave (measure N L R) ξ‖ ≤ ε := by
  choose! F hF herror using hf
  let p := fun a => weight L (P a)
  let q := fun b => weight R (Q b)
  let G := fun a => blend (lifts h y) q (F a)
  have hp' (i) (_ : i ∈ lifts h x) : 0 ≤ p i := weight_nn _ _
  have hq' (i) (_ : i ∈ lifts h y) : 0 ≤ q i := weight_nn _ _
  refine ⟨blend (lifts h x) p G,profile_blend hp' (hp.unit hL) ?_,?_⟩
  · intro a ha
    exact blend_fixed hd hN hx hy ha hq' hw (hF a ha)
  intro ξ hξ
  have he : Qrt2.Fejer.wave (measure N L R) ξ =
      ∑ a ∈ lifts h x, (p a:ℂ) * Qrt2.Fejer.wave (measure N (P a) R) ξ := by
    simp only [wave_measure]
    exact hp.avg _
  rw [he]
  apply blend_close hp' (hp.unit hL)
  intro a ha
  rw [parts_wave hq (P a) ξ]
  exact blend_close hq' (hq.unit hR) ξ _ (fun b hb => herror a ha b hb ξ hξ)

end Qrt2.LogGrid

end
end
