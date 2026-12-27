import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.BoxControl
import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.LogScatter

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture.LocalProfile, revision 2e79e8c715 (Apache-2.0).

section

/-! Each output cell has enough actual lattice points in the prescribed class. -/

noncomputable section
namespace Quartic3.LogGrid
open Semi Finset Real Filter Supply
open scoped Classical BigOperators

variable {v : Space} {t A r : ℝ} {D : Level} {T n : ℕ} {w : Residue.Ring D}

def bucket (t r : ℝ) (v : Space) (T : ℕ) (w : Residue.Ring D) (p : Digits) : Finset Quad :=
  (lattice t (slab v (step T r) p) T).filter fun x => Residue.res D x = w

lemma mem_bucket (ht : t^4 = 3) (hv : solid v) (hT : 0 < T)
    {x : Quad} {p : Digits} :
    x ∈ bucket t r v T w p ↔ (T:ℝ)⁻¹ • emb t x ∈ slab v (step T r) p ∧ Residue.res D x = w := by
  rw [bucket,mem_filter,slab,mem_lattice ht (cell_bounded (solid_corner hv _ _) _) (by positivity)]

lemma bucket_vol (hr : tiny r) (hv : solid v) {p : Digits} (hp : p ∈ digits (radix T)) :
    0.999 * vol (cell v (1000*r)) ≤ vol (slab v (step T r) p)*(radix T:ℝ)^4 := by
  have he : (radix T:ℝ)*step T r = 1002*r := by
    simpa only [Nat.cast_ofNat,radix] using step_scale T 1002 r
  have hs : (radix T:ℝ)*step T r ≤ chartRadius/4 := by
    rw [he]
    exact hr.2
  have hh := (volume_compare hv (step_pos T hr.1).le hp hs).2
  rw [he] at hh
  have hm := vol_mono (cell_bounded hv (1002*r))
    (cell_mono v (by linarith only [hr.1] : 1000*r ≤ 1002*r))
  have hn := cell_vol_pos hv (by linarith only [hr.1] : 0 < 1000*r)
  linarith only [hh,hm,hn]


lemma bucket_arith {C A D T V U n : ℝ}
    (hT : 1000 ≤ T) (hD : 0 < D) (hV : 0 < V)
    (hs : 0.999 * V ≤ U*n^4) (hc : (1000*C/V)*n^4 ≤ T)
    (hn : 0 ≤ n) (hb : U*T^4 ≤ D*A + C*T^3) :
    (2*T+1)^4 / D * V ≤ 16.2 * A * n^4 := by
  have ht : 0 < T := by linarith
  have he : (2*T+1)^4 ≤ (2.001*T)^4 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hT]) 4
  rw [div_mul_eq_mul_div,div_le_iff₀ hV] at hc
  rw [div_mul_eq_mul_div,div_le_iff₀ hD]
  linarith only [mul_le_mul_of_nonneg_right he hV.le,
    mul_le_mul_of_nonneg_right hc (pow_nonneg ht.le 3),
    mul_le_mul_of_nonneg_right hb (pow_nonneg hn 4),
    mul_le_mul_of_nonneg_right hs (pow_nonneg ht.le 4),mul_pos hV (pow_pos ht 4)]

theorem bucket_lower (ht : t^4 = 3) (hv : solid v) (hr : tiny r) (hd : 0 < D) :
    ∀ᶠ T : ℕ in atTop, ∀ w : Residue.Ring D, ∀ p ∈ digits (radix T),
      share D T * vol (cell v (1000*r)) ≤ 16.2 * (bucket t r v T w p).card * (radix T:ℝ)^4 := by
  let _ : NeZero D := ⟨hd.ne'⟩
  obtain ⟨K,hK,h⟩ := class_card ht (curveCost_pos hv) D
  have hV := cell_vol_pos hv (by linarith only [hr.1] : 0 < 1000*r)
  filter_upwards [eventually_ge_atTop (1000:ℕ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop K),
    mesh_cube (1000*K/vol (cell v (1000*r))) (by positivity)] with T hT hK' hC
  intro w p hp
  have hbd := slab_border hv (step_pos T hr.1).le hp (hr.steps T 1002 le_rfl)
  have hh := (abs_le.mp (h T hK' _ hbd w)).1
  exact bucket_arith (by exact_mod_cast hT) (by exact_mod_cast idx_pos hd) hV
    (bucket_vol hr hv hp) hC (by positivity) (by unfold bucket; linarith only [hh])


end Quartic3.LogGrid
end
end
section

/-! The profile localized to one of the enlarged real cells. -/

noncomputable section
namespace Quartic3.LogGrid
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

lemma target_mem (ht : t^4 = 3) (hT : 0 < T) (hr : 0 < r)
    (hv : solid v) (hn : n = radix T) {x : Quad} {i : Point n}
    (hx : x ∈ target n T t r v w i) :
    (T:ℝ)⁻¹ • emb t x ∈ cell v (1002*r) ∧ Residue.res D x = w := by
  obtain ⟨hm,hx⟩ := (mem_bucket ht hv hT).mp hx
  refine ⟨?_,hx⟩
  have he := slab_sub v (step_pos T hr).le (digit_lt i) hm
  rw [hn,radix,step_scale,Nat.cast_ofNat] at he
  exact he

lemma target_ready (ht : t^4 = 3) (hl : Layout t r V) (hv : v ∈ V)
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
    have he := slab_unique hvs (step_pos T hr) (digit_lt i) (digit_lt j)
      (hl.small.window T hn.le)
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

lemma scatter_resident (ht : t^4 = 3) (hl : Layout t r V) (hv : v ∈ V)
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

end Quartic3.LogGrid

end
end

section

/-! A normalized profile on a single residue class of the lifted modulus. -/
open Finset
open scoped Classical BigOperators
noncomputable section
namespace Quartic3.LogGrid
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

end Quartic3.LogGrid

end
end

