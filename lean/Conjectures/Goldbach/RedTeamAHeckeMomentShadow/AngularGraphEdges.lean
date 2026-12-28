import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.AngularGraphSupplement
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from Conjectures.Goldbach.Ogp01AnglesFixed.GraphEdges, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed to keep this proof compatible with other developments. -/
open CurveBSD CurveBSD.BSD CurveBSD.BSD.Common
open CurveBSD.BSD.P7 CurveBSD.BSD.Speed
open CurveBSD.BSD.P7.Graph

namespace DeltaShadowAngles
-- Adapted from OpenAI math, commit 0364b3e06d1c3b91010358658966a9ae79491f15.
-- Revised for v4.36 and integrated with the community CurveBSD development.
-- BSD.P7.Graph.Budget
section
open Filter
open CurveBSD.BSD.Speed
noncomputable section
namespace CurveBSD.BSD.P7.Graph
open P2 Real
variable {R L X C W H δ : ℝ}
namespace Budget
variable (b : Budget R L X C W H δ)
include b
end Budget
namespace Sides
variable {F : Level} {I Y : Type} [Fintype Y] (S : Sides F I Y)
end Sides
namespace Geom
open Set
variable {F : Level} {I J Y Z : Type} [Fintype Y] [Fintype Z]
variable {S : Sides F I Y} {T : Sides F J Z}
variable (g : Geom S T R L X C) (b : Budget R L X C W H δ)
include g b
end Geom
open Filter Topology
variable (p : Plan)
theorem budgets (hc : 8 ≤ C) {k} (hk : 1 ≤ k) :
    ∀ᶠ n in atTop,
      Real.log (C*p.X n) ≤ k * p.B n →
      Budget (p.R n) (nearL p n) (p.X n) C (k*p.B n) (nearH p n) (p.nearErr n) ∧
      Budget (p.R n) (p.X n) (p.X n) C (k*p.B n) (farH p n) (p.farErr n) := by
  filter_upwards [bands p hc, farH_ge p, p.B_tendsto.eventually (eventually_ge_atTop (200*k*C^4)),
    p.nearErr_tendsto.eventually (ge_mem_nhds zero_lt_one),
    p.farErr_tendsto.eventually (ge_mem_nhds zero_lt_one)]
    with n hb hfar hB hn hf
  intro hl
  have : 1 ≤ k*p.B n := one_le_mul_of_one_le_of_one_le hk (p.one_le_B n)
  refine ⟨⟨hb.1, this, (log_le_log (mul_pos hb.1.c0 hb.1.l0)
    (mul_le_mul_of_nonneg_left hb.1.upper hb.1.c0.le)).trans hl,
    nearH_ge .., nearH_le .., ?_, hn⟩,
    ⟨hb.2, this, hl, hfar.1, farH_le .., ?_, hf⟩⟩
  · have := p.B_pos n
    have := p.R_pos n
    rw [nearH, Plan.nearErr]
    field_simp
    linarith only [hB, p.B_pos n, le_self_pow₀ (p.one_le_B n) (by decide : 2 ≠ 0)]
  · have := p.B_pos n
    have := p.R_pos n
    have := p.X_pos n
    rw [Plan.farErr, sqrt_div (p.R_pos n).le,
      div_le_iff₀ (zero_lt_one.trans_le hfar.1)]
    calc
      _ = (200*k*C^4) * (p.B n * p.R n / 200) := by ring
      _ ≤ p.B n * (p.B n * p.R n / 200) := by gcongr
      _ = (p.B n^2 * (√(p.R n) / √(p.X n))/100) * (√(p.R n) * √(p.X n) / 2) := by
        field_simp
        rw [sq_sqrt (p.R_pos n).le]
        ring
      _ ≤ _ := by gcongr; exact (div_le_iff₀' (by norm_num)).mpr hfar.2
end CurveBSD.BSD.P7.Graph
end
end
-- BSD.P7.Graph.Scene
section
open Filter
noncomputable section
namespace CurveBSD.BSD.P7.Graph
open P2 Real
open Set MeasureTheory Filter
open scoped Pointwise ENNReal
variable {F : Level} {I J Y Z : Type} [Fintype Y] [Fintype Z]
variable {S : Sides F I Y} {T : Sides F J Z}
variable {bad : Finset Nat.Primes} {R L X C W H δ : ℝ}
namespace Cell
end Cell
namespace Apart
variable {P Q : Profile} (h : Apart P Q)
include h
lemma inf_eq (hp : 0 ≤ P) (hq : 0 ≤ Q) : P ⊓ Q = 0 := by
  apply le_antisymm _ (le_inf hp hq)
  intro x
  exact (mul_eq_zero.mp (h x)).elim (fun e => inf_le_left.trans e.le)
    (fun e => inf_le_right.trans e.le)
end Apart
namespace Sides
variable (S)
lemma mass_le (y : I × Y) : S.mass y ≤ 1 := by
  obtain ⟨i,y⟩ := y
  rw [← S.mass_sum i]
  exact Finset.single_le_sum (f := fun z => S.mass (i,z)) (fun _ _ => (S.mass_pos _).le)
    (Finset.mem_univ _)
variable {y : I × Y}
end Sides
namespace Scene
variable (s : Scene S T bad R L X C W H δ)
include s
lemma P_support (y x) (hx : S.P y x ≠ 0) :
    |x.t| ≤ 1/2 ∧ S.P y x = S.ρ y :=
  let h := S.memP hx
  ⟨s.g.src_small ((S.cell y).sub h.1), S.P_eq h⟩
lemma smallP (y) : (S.P y).mu ≤ 1/100 := by
  rw [S.muP]; exact s.g.src_mass_ok s.b y
lemma costP {A : ℝ} (ha : A ≤ W) (y) :
    (S.P y).energy + (2 + A*S.ρ y) * (S.P y).nu + (A*S.ρ y) * S.mass y ≤
      δ * H * S.mass y := by
  have h' := mul_le_mul ha (s.g.rho_src y) (S.pos y).le s.b.w0.le
  have h : A*S.ρ y ≤ s.b.S := by linarith only [h', s.b.s2, s.b.s1]
  have hm := (S.mass_pos y).le
  calc
    _ ≤ s.b.S * S.mass y + (2+s.b.S) * (2 * S.mass y) + s.b.S * S.mass y := add_le_add (add_le_add (s.energyP y)
        (mul_le_mul (by gcongr) (s.nuP y) (Profile.nu_nonneg (S.regP y).nonneg)
          (add_nonneg (by norm_num) s.b.s0.le))) (mul_le_mul_of_nonneg_right h hm)
    _ ≤ δ * H * S.mass y := by
      rw [← mul_assoc, ← add_mul, ← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith only [s.b.s1, s.b.s_le]) hm
lemma regQ (z) : Profile.Regular F (T.sink H z) :=
  (T.regQ z).smul (mul_pos s.b.h0 (T.pos z)).le
omit s in
lemma sink_nu_sum (j) : ∑ z, (T.sink H (j,z)).nu = H := by
  simp only [Sides.sink, Profile.nu_smul, T.nuQ, mul_assoc, ← Finset.mul_sum, T.total, mul_one]
lemma sink_mu (z) : (T.sink H z).mu ≤ H*s.b.T * T.mass z := by
  rw [Sides.sink, Profile.mu_smul]
  calc
    _ ≤ H*T.ρ z * (C/L * (T.cell z).vol) :=
      mul_le_mul_of_nonneg_left (s.muQ z) (mul_pos s.b.h0 (T.pos z)).le
    _ = H*(C/L)* T.mass z := by unfold Sides.mass; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left s.b.cl_le s.b.h0.le) (T.mass_pos z).le
lemma smallQ (z) : (T.sink H z).mu ≤ 1/100 :=
  ((sink_mu s) z).trans ((mul_le_of_le_one_right
    (mul_pos s.b.h0 s.b.t0).le (Sides.mass_le T z)).trans s.b.ht_small)
lemma sink_mu_sum (j) : ∑ z, (T.sink H (j,z)).mu ≤ H*s.b.T := by
  refine (Finset.sum_le_sum (fun z _ => (sink_mu s) (j,z))).trans ?_
  rw [← Finset.mul_sum, T.mass_sum, mul_one]
lemma sink_cost (j) :
    ∑ z, (H * (T.sink H (j,z)).mu + (T.sink H (j,z)).nu + (T.sink H (j,z)).energy) ≤
      H * (1 + 2*(H*s.b.T)) := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sink_nu_sum]
  linarith only [mul_le_mul_of_nonneg_left ((sink_mu_sum s) j) s.b.h0.le, s.sink_energy_sum j]
lemma costQ (j) :
    ∑ z, (H * (T.sink H (j,z)).mu + (T.sink H (j,z)).nu + (T.sink H (j,z)).energy) ≤
      H * (1 + δ) :=
  ((sink_cost s) j).trans (mul_le_mul_of_nonneg_left
    (by linarith only [s.b.ht_le,s.b.dpos]) s.b.h0.le)
end Scene
end CurveBSD.BSD.P7.Graph
end
end
-- BSD.P7.Graph.Contact
section
open MeasureTheory Filter
noncomputable section
namespace CurveBSD.BSD.P7.Graph
open P2 Real
open Set MeasureTheory MeasureTheory Filter
open scoped Pointwise ENNReal
variable {F : Level} {I J Y Z : Type} [Fintype Y] [Fintype Z]
variable {S : Sides F I Y} {T : Sides F J Z}
variable {bad : Finset Nat.Primes} {R L X C W H δ : ℝ}
namespace Cell
variable {y z : Cell F} {q : Nat.Primes} {d x : F.Time}
end Cell
namespace Scene
variable (s : Scene S T bad R L X C W H δ)
include s
variable {y : I × Y} {z : J × Z} {q : Nat.Primes}
open scoped Classical
omit s in
private lemma seam_eq {P Q : Profile} (h : P.Regular F) (w : Place F) (a : ℝ)
    (hp : ∀ x, P.down F x ≠ 0 → potential F w Q x = a) :
    seamContact F w P Q = F.mass w * (P.mu * a) := by
  rw [seamContact, h.atLevel.mu_eq, ← integral_mul_const]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : P.down F x = 0
  · simp [hx]
  · simp only [hp x hx]
private lemma edge_seam (h : s.g.Edge bad y z q) (w : Place F) :
    seamContact F w (S.P y) (T.Q z) =
      F.mass w * ((S.P y).mu *
        if w ∈ (S.cell y).links (T.cell z) q then weight q else 0) := by
  refine seam_eq (S.regP y) _ _ (fun x hx => ?_)
  have hm := S.downP_mem hx
  have hv : ∀ d ∉ (S.cell y).disp (T.cell z), (T.Q z).down F (x*d) = 0 := by
    intro d hd
    by_contra hn
    exact hd (Cell.mem_disp hm (T.downQ_mem hn))
  rw [potential, ← setIntegral_eq_integral_of_forall_compl_eq_zero hv, s.gamma_disp h]
  split
  · have he : ((S.cell y).jump (T.cell z) q).R = size q := exp_log (size_pos _)
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal
        (log_pos (one_lt_size q)).le, smul_eq_mul,
        T.downQ_eq (Cell.jump_mem h.hit hm), TimeType.mul_R, he, weight]
    have := x.R_pos
    have := size_pos q
    field_simp
  · simp
end Scene
open Guard Rank
section Pair
variable {v : FPlace F} {b : F.Time}
private lemma charge_single {P Q : Rx} {x x' : Point F}
    (hx : finPts v b P = {x}) (hx' : finPts v b Q = {x'}) :
    finCharge v b P Q =
      Guard.weight v (b.g • Place.finite v) P x * M v x x' := by
  have h : x ∈ finPts v b P := by rw [hx]; exact mem_singleton _
  rw [finCharge, tsum_eq_single ⟨x,h.1⟩]
  · simp [peak, hx']
  · rintro ⟨y,hy⟩ hn
    refine mul_eq_zero_of_left (by_contra ?_) _
    intro hw
    have : y ∈ finPts v b P := ⟨hy,(Guard.weight_pos ..).mp (pos_iff_ne_zero.mpr hw)⟩
    rw [hx] at this
    exact hn (Subtype.ext this)
private lemma of_active {p : Profile} {y} (h : y ∈ finPts v b (.ofSeam p)) :
    ∃ x, y = some x ∧ SameOrbit v b x ∧ 0 < p.down F x := by
  cases y with
  | none =>
    have : 0 < depth (b.g • Place.finite v) 0 none := h.2
    simp only [depth_zero,lt_self_iff_false] at this
  | some x => exact ⟨x,rfl,(mem_orbit v).mp (some_mem_points.mp h.1),h.2⟩
private lemma charges_pair {p q : Profile} {m n : ℝ≥0∞}
    (d : F.Time)
    (h : ∀ x x', SameOrbit v x x' → 0 < p.down F x → 0 < q.down F x' →
      x⁻¹ * x' = d ∧
      ENNReal.ofReal (p.down F x) * M v (some x) (some x') ≤ m ∧
      ENNReal.ofReal (q.down F x') * M v (some x) (some x') ≤ n) :
    Charges (.finite v) (.ofSeam p) (.ofSeam q) m n := by
  intro b
  by_cases hn : (finPts v b (.ofSeam p)).Nonempty ∧ (finPts v b (.ofSeam q)).Nonempty
  swap
  · exact ⟨(not_lt.mp (mt (finCharge_pos ..).mp hn)).trans bot_le,
      (not_lt.mp (mt (finCharge_pos ..).mp (mt And.symm hn))).trans bot_le⟩
  obtain ⟨⟨_,hx⟩,_,hx'⟩ := hn
  obtain ⟨x,rfl,ho,hp⟩ := of_active hx
  obtain ⟨x',rfl,ho',hp'⟩ := of_active hx'
  obtain ⟨he,h₁,h₂⟩ := h x x' (ho.symm.trans ho') hp hp'
  have eu : finPts v b (.ofSeam p) = {some x} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨hx,fun y hy => ?_⟩
    obtain ⟨z,rfl,hz,hz'⟩ := of_active hy
    have e := (h z x' (hz.symm.trans ho') hz' hp').1.trans he.symm
    exact congrArg some (inv_injective (mul_right_cancel e))
  have eu' : finPts v b (.ofSeam q) = {some x'} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨hx',fun y hy => ?_⟩
    obtain ⟨z,rfl,hz,hz'⟩ := of_active hy
    exact congrArg some (mul_left_cancel ((h x z (ho.symm.trans hz) hp hz').1.trans he.symm))
  rw [charge_single eu eu', charge_single eu' eu, M_comm v (some x')]
  exact ⟨h₁,h₂⟩
end Pair
namespace Scene
variable (s : Scene S T bad R L X C W H δ)
include s
variable {y : I × Y} {z : J × Z} {q : Nat.Primes} {v : FPlace F}
open scoped Classical
private lemma mixed (he : s.g.Edge bad y z q)
    (hv : Place.finite v ∈ (S.cell y).links (T.cell z) q)
    {x x'} (ho : SameOrbit v x x')
    (hx : x ∈ (S.cell y).region) (hx' : x' ∈ (T.cell z).region) :
    x⁻¹ * x' = (S.cell y).jump (T.cell z) q ∧
      M v (some x) (some x') = ENNReal.ofReal (x.R * log (size q)) := by
  let d := x⁻¹ * x'
  have hd : d ∈ (S.cell y).disp (T.cell z) :=
    Cell.mem_disp hx (by rwa [mul_inv_cancel_left])
  have hn : x ≠ x' := ne_of_apply_ne TimeType.t
    (hx.1.2.trans ((s.g.lt y z).trans hx'.1.1)).ne
  have e := congrArg (fun μ : Measure F.Time => μ {d}) (s.gamma_disp he (.finite v))
  rw [Measure.restrict_apply (measurableSet_singleton _), inter_eq_self_of_subset_left
        (singleton_subset_iff.mpr hd), ite_eq_left hv, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply] at e
  rw [M_eq_gamma v ho hn]
  by_cases hj : (S.cell y).jump (T.cell z) q ∈ ({d} : Set F.Time)
  · rw [indicator_of_mem hj, Pi.one_apply, mul_one] at e
    exact ⟨(mem_singleton_iff.mp hj).symm, by rw [e, ENNReal.ofReal_mul x.R_pos.le]⟩
  · have h := M_pos v (some x) (some x')
    rw [M_eq_gamma v ho hn, e, indicator_of_notMem hj, mul_zero, mul_zero] at h
    exact (lt_irrefl _ h).elim
private lemma edge_charges (he : s.g.Edge bad y z q)
    (hv : Place.finite v ∈ (S.cell y).links (T.cell z) q) :
    Charges (.finite v) (.ofSeam (S.P y)) (.ofSeam (T.sink H z))
      (ENNReal.ofReal (S.tip q y)) (ENNReal.ofReal (T.toll H q z)) := by
  refine charges_pair ((S.cell y).jump (T.cell z) q) ?_
  intro x x' ho hp hq
  have hx := S.downP_mem hp.ne'
  rw [Sides.sink, Profile.down_smul] at hq ⊢
  have hx' := T.downQ_mem (right_ne_zero_of_mul hq.ne')
  obtain ⟨hd,hm⟩ := (mixed s) he hv ho hx hx'
  rw [hm, ← ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_mul hq.le,
    S.downP_eq hx, T.downQ_eq hx']
  refine ⟨hd, ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_le_ofReal (le_of_eq ?_)⟩
  · rw [← mul_assoc, mul_comm (S.ρ y)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hx.1.2.le) (S.pos y).le)
      (log_pos (one_lt_size q)).le
  · have hr : x'.R = x.R * size q := by
      nth_rw 1 [show x' = x * (S.cell y).jump (T.cell z) q by rw [← hd, mul_inv_cancel_left]]
      rw [TimeType.mul_R]
      exact congrArg (x.R * ·) (exp_log (size_pos q))
    rw [hr, Sides.toll, Graph.weight]
    have := x.R_pos
    have := size_pos q
    field_simp
private lemma edge_budget (he : s.g.Edge bad y z q)
    {w} (hw : w ∈ (S.cell y).links (T.cell z) q) {h : ℝ} (hh : 0 ≤ h) :
    Guard.Budget w (.ofSeam (h • S.P y)) (.ofSeam (T.sink H z))
      (ENNReal.ofReal (T.toll H q z + h*S.tip q y)) := by
  obtain ⟨_,v,rfl,_⟩ := Cell.mem_links.mp hw
  have hc := ((edge_charges s) he hw).smul hh zero_le_one
  rw [one_smul, ENNReal.ofReal_one, one_mul] at hc
  rw [Rx.ofSeam_smul]
  refine hc.budget ?_
  rw [ENNReal.ofReal_add (T.toll_pos s.b.h0 q z).le (mul_nonneg hh (S.tip_pos q y).le),
    ENNReal.ofReal_mul hh, add_comm]
omit s in
private lemma scale_contact (w : Place F) (p q : Profile) (a : ℝ) :
    seamContact F w p (a • q) = a * seamContact F w p q := by
  simp only [seamContact, CurveBSD.BSD.P2.potential, Profile.down_smul, integral_const_mul]
  simp only [mul_left_comm _ a, integral_const_mul]
lemma sink_seam (he : s.g.Edge bad y z q) (w : Place F) :
    seamContact F w (S.P y) (T.sink H z) =
      if w ∈ (S.cell y).links (T.cell z) q then (S.P y).mu * (F.mass w * T.toll H q z)
      else 0 := by
  rw [Sides.sink, scale_contact, (edge_seam s) he, Sides.toll]
  split <;> ring
lemma guarded (g : Bip I J Y Z δ) (hf : g.f = s.g.flow bad) (y) :
    Guarded g F H y (S.P y) (fun z => T.sink H z) := by
  unfold Guarded
  rw [hf]
  have hex (z) : ∃ q, 0 < s.g.flow bad y z → s.g.Edge bad y z q := by
    by_cases h : 0 < s.g.flow bad y z
    · obtain ⟨q,hq⟩ := s.g.edge_of_pos h
      exact ⟨q,fun _ => hq⟩
    · exact ⟨⟨2,Nat.prime_two⟩,fun he => (h he).elim⟩
  choose v hv using hex
  refine ⟨fun z => (S.cell y).links (T.cell z) (v z),
    (fun _ _ hn => s.g.disjoint_links hn ..), fun z hz => ?_⟩
  have he := hv z hz
  have ht := (T.toll_pos s.b.h0 (v z) z).le
  have hd := (S.tip_pos (v z) y).le
  refine ⟨_, _, ht, hd, ?_, ?_, fun w hw => ?_, fun w hw => ?_,
    fun w hw h hh => (edge_budget s) he hw hh.1.le⟩
  · rw [he.flow_eq, ← mul_assoc]; rfl
  · exact (mul_le_of_le_one_right (add_nonneg ht hd) (s.g.k_le (v z) y z)).trans
      ((s.g.duration_le s.b he.hit).trans
        (mul_le_of_le_one_left s.b.h0.le (by linarith only [s.b.d_le])))
  · rw [(sink_seam s) he, ite_eq_left hw]
  · rw [(sink_seam s) he, ite_eq_right hw]
end Scene
end CurveBSD.BSD.P7.Graph
end
end
-- BSD.P7.Graph.Mix
section
open Filter
noncomputable section
namespace CurveBSD.BSD.P7.Graph
open P2 Real
open Set MeasureTheory Filter
open scoped Pointwise ENNReal
section
variable {ι : Type} [Fintype ι]
end
variable {F : Level} {I J Y Z : Type} [Fintype Y] [Fintype Z]
variable {S : Sides F I Y} {T : Sides F J Z}
variable {bad : Finset Nat.Primes} {R L X C W H δ : ℝ}
namespace Scene
variable (s : Scene S T bad R L X C W H δ)
include s
lemma flow_le (y z) : s.g.flow bad y z ≤ √R*s.b.T := by
  rcases (s.g.flow_nonneg bad y z).eq_or_lt with h | h
  · exact h.symm.trans_le (mul_nonneg (sqrt_nonneg _) s.b.t0.le)
  obtain ⟨q,hq⟩ := s.g.edge_of_pos h
  rw [hq.flow_eq]
  exact (mul_le_of_le_one_right (mul_pos (T.pos z) (weight_pos q)).le
    (s.g.k_le ..)).trans (s.g.edge_size s.b hq.hit)
lemma flow_small (y z) : s.g.flow bad y z ≤ δ := by
  have h : √R*s.b.T ≤ s.b.gap := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (sqrt_nonneg _) (one_le_sqrt.mpr s.b.l1)) s.b.t0.le
  linarith only [(flow_le s) y z,h,s.b.gap_le,s.b.dpos]
def bip : Bip I J Y Z δ where
  μ := S.mass
  f := s.g.flow bad
  μ_pos := S.mass_pos
  μ_sum := S.mass_sum
  f_nonneg := s.g.flow_nonneg bad
  f_le := (flow_small s)
  outgoing := s.outgoing
def data {A : ℝ} (ha : A ≤ W) : ProfileData A (bip s) where
  F := F
  H := H
  H_pos := s.b.h0
  P := S.P
  regular_P := S.regP
  apart_P i _ _ h := Apart.inf_eq (S.apartP i h) (S.regP _).nonneg (S.regP _).nonneg
  mu_P := S.muP
  mu_P_lt y := ((smallP s) y).trans_lt (by norm_num)
  cost_P y := ⟨S.ρ y, (S.pos _).le, (P_support s) y, (costP s) ha y⟩
  Q := T.sink H
  regular_Q := (regQ s)
  apart_Q j _ _ h :=
    Apart.inf_eq (((T.apartQ j h).smul_left _).smul_right _) ((regQ s) _).nonneg ((regQ s) _).nonneg
  mu_Q_lt z := ((smallQ s) z).trans_lt (by norm_num)
  sum_nu_Q j := (sink_nu_sum j).ge
  cost_Q := (costQ s)
  apart_edge y z _ := Apart.inf_eq ((s.apart y z).smul_right _) (S.regP _).nonneg ((regQ s) _).nonneg
  mu_edge y z _ := (add_le_add ((smallP s) y) ((smallQ s) z)).trans_lt (by norm_num)
  guarded := (guarded s) (bip s) rfl
end Scene
end CurveBSD.BSD.P7.Graph
end
end

end DeltaShadowAngles
