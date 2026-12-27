import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.ProfileHist

-- SPDX-License-Identifier: Apache-2.0
-- Adapted to a quartic field with two real places and a complex place,
-- from dhw1225's AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715),
-- under Apache-2.0, retaining the original module credits.
section

/-! The profile localized to one of the enlarged real cells. -/

noncomputable section
namespace Quartic7.LogGrid
open Semi Edge Finset Supply Filter
open scoped Classical BigOperators

def target (n T : ℕ) (t r : ℝ) (v : Space) {D : Level} (w : Residue.Ring D)
    (i : Point n) := bucket t r v T w (digit i)

def minimumCount (T n : ℕ) (D : Level) (v : Space) (r : ℝ) : ℝ :=
  share D T * vol (cell v (1000*r)) / (16.2 * (n:ℝ)^4)

structure Resident {D : Level} {N : ℕ} [NeZero N] (T : ℕ) (t r : ℝ) (v : Space)
    (w : Residue.Ring D) (f : Grid N → ℂ) : Prop where
  support : ∀ y, f y ≠ 0 → ∃ u, ‖u‖ ≤ (T:ℝ) ∧ reduce N u = y ∧ Residue.res D u = w ∧
    (T:ℝ)⁻¹ • emb t u ∈ cell v (1002*r)
  mass : ∑ y, f y = 1
  moment : (∑ y, ‖f y‖^2) * share D T * vol (cell v (1000*r)) ≤ 25.272

variable {v : Space} {V : Finset Space} {t r : ℝ} {D : Level} {T N n : ℕ} [NeZero n]
    {w : Residue.Ring D}

lemma target_mem (ht : t^4 = 7) (hT : 0 < T) (hr : 0 < r)
    (hv : solid v) (hn : n = radix T) {x : Quad} {i : Point n}
    (hx : x ∈ target n T t r v w i) :
    (T:ℝ)⁻¹ • emb t x ∈ cell v (1002*r) ∧ Residue.res D x = w := by
  obtain ⟨hm,hx⟩ := (mem_bucket ht hv hT).mp hx
  refine ⟨?_,hx⟩
  have he := slab_sub v (step_pos T hr).le (digit_lt i) hm
  rw [hn,radix,step_scale,Nat.cast_ofNat] at he
  exact he

lemma target_ready (ht : t^4 = 7) (hl : Layout t r V) (hv : v ∈ V)
    (hd : 0 < D) :
    ∀ᶠ T : ℕ in atTop, ∀ (n : ℕ) [NeZero n], n = radix T → ∀ w : Residue.Ring D,
      ScatterReady T (target n T t r v w) (minimumCount T n D v r) := by
  have hvs := hl.solid v hv
  have hr := hl.small.1
  filter_upwards [bucket_lower ht hvs hl.small hd,eventually_gt_atTop (0:ℕ)]
    with T hB hT
  intro n _ hn w
  have hn' : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  constructor
  · intro i x hx
    exact (mem_body ht (by positivity : 0 < (T:ℝ))).mp
      (hl.inside (mem_patch.mpr ⟨v,hv,(target_mem ht hT hr hvs hn hx).1⟩))
  · intro i j x hi hj
    have hsize : (n:ℝ)*step T r ≤ 3 := by
      rw [hn]
      exact (hl.small.max_scale T (le_refl 1002)).trans (by norm_num)
    have he := slab_unique hvs (step_pos T hr) hsize (digit_lt i) (digit_lt j)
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

lemma scatter_resident (ht : t^4 = 7) (hl : Layout t r V) (hv : v ∈ V)
    (hd : 0 < D) (hT : 0 < T) (hN : 32*T < N) (hn : n = radix T)
    {a : Point n → ℝ} (ha : Law a) (hm : (n:ℝ)^4 * ∑ x, a x^2 ≤ 1.56)
    (hs : ScatterReady T (target n T t r v w) (minimumCount T n D v r)) :
    Resident T t r v w (scatter N a (target n T t r v w)) := by
  refine ⟨?_,hs.mass hN ha.total,?_⟩
  · intro y hy
    obtain ⟨i,_,hi⟩ := blend_support hy
    obtain ⟨x,hx,he⟩ := spot_loc hi
    have ht' := target_mem ht hT hl.small.1 (hl.solid v hv) hn hx
    exact ⟨x,hs.size i x hx,he,ht'.2,ht'.1⟩
  have he := hs.energy hN a
  have hp := share_pos hd T
  have hv' := cell_vol_pos (hl.solid v hv) (by linarith only [hl.small.1] : 0 < 1000*r)
  rw [minimumCount,div_div_eq_mul_div,le_div_iff₀ (by positivity)] at he
  linarith only [he,hm]

end Quartic7.LogGrid

end
end

section

/-! A normalized profile on a single residue class of the lifted modulus. -/
open Finset
open scoped Classical BigOperators
noncomputable section
namespace Quartic7.LogGrid
open Edge Semi Supply

structure Single {D : Level} {N : ℕ} [NeZero N] (T : ℕ) (w : Residue.Ring D) (f : Grid N → ℂ) :
    Prop where
  support : ∀ y, f y ≠ 0 → ∃ u, ‖u‖ ≤ (T:ℝ) ∧ reduce N u = y ∧ Residue.res D u = w
  mass : ∑ y, f y = 1
  moment : (∑ y, ‖f y‖^2) ≤ (1.61:ℝ) / share D T

variable {D : Level} {N T : ℕ} [NeZero N] {w : Residue.Ring D} {f : Grid N → ℂ}

lemma Single.only (hs : Single T w f) (hN : 32*T < N) {r : Residue.Ring D}
    {x : Quad} (hx : x ∈ bulk D T r) (hne : f (reduce N x) ≠ 0) : w = r := by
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

end Quartic7.LogGrid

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
namespace Quartic7.LogGrid
open Semi Supply Edge

variable {D M : Level} {N T : ℕ} [NeZero N] [Fintype (Residue.Ring D)]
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
  have he (b) (hb : b ∈ lifts h y) (u : Quad) (hu : u ∈ bulk D T (a*b)) :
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


private lemma parts_wave {ι : Type*} {I : Finset ι} {P : ι → Finset Quad}
    {S : Finset Quad} (hp : Parts I P S) (L : Finset Quad) (ξ : Freq N) :
    Fejer.wave (measure N L S) ξ =
      ∑ i ∈ I, (weight S (P i):ℂ) * Fejer.wave (measure N L (P i)) ξ := by
  simp only [wave_measure]
  rw [expect_comm,hp.avg]
  exact sum_congr rfl fun i _ => congrArg (_ * ·) (expect_comm _ _ _)

theorem lift_profile {L R : Finset Quad} {P Q : Residue.Ring D → Finset Quad}
    (hd : 0 < D) (h : M ∣ D) (hN : 32*T<N) (hx : IsUnit x) (hy : IsUnit y)
    (hL : L.Nonempty) (hR : R.Nonempty)
    (hp : Parts (lifts h x) P L) (hq : Parts (lifts h y) Q R)
    (hw : ∀ b ∈ lifts h y, weight R (Q b) * (lifts h (x*y)).card ∈ Set.Icc (0.99999:ℝ) 1.00001)
    {U : Freq N → Prop} {ε : ℝ}
    (hf : ∀ a ∈ lifts h x, ∀ b ∈ lifts h y,
      ∃ f : Grid N → ℂ, Single T (a*b) f ∧
        ∀ ξ, U ξ → ‖Fejer.wave f ξ - Fejer.wave (measure N (P a) (Q b)) ξ‖ ≤ ε) :
    ∃ S, Profile T h (x*y) S ∧
      ∀ ξ, U ξ → ‖Fejer.wave S ξ - Fejer.wave (measure N L R) ξ‖ ≤ ε := by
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
  have he : Fejer.wave (measure N L R) ξ =
      ∑ a ∈ lifts h x, (p a:ℂ) * Fejer.wave (measure N (P a) R) ξ := by
    simp only [wave_measure]
    exact hp.avg _
  rw [he]
  apply blend_close hp' (hp.unit hL)
  intro a ha
  rw [parts_wave hq (P a) ξ]
  exact blend_close hq' (hq.unit hR) ξ _ (fun b hb => herror a ha b hb ξ hξ)

end Quartic7.LogGrid

end
end

