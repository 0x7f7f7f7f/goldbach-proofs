import Conjectures.EdgePublic.GeoPotentialRangeGeometry.Base
import Conjectures.EdgePublic.GeoPotentialRangeGeometry.Near

noncomputable section
open Finset Filter Topology
namespace PotentialRange
variable {d N : ℕ}

private theorem inverse_barrier {p : ℝ} (hp : p < 0) (U : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r^p ≤ U → δ ≤ r := by
  let A := 1 + |U|
  have hA : 0 < A := by unfold A; positivity
  have hU : U < A := by unfold A; linarith [le_abs_self U]
  refine ⟨A^(p⁻¹), Real.rpow_pos_of_pos hA _, ?_⟩
  intro r hr hb
  by_contra! he
  have hlt := Real.rpow_lt_rpow_of_neg hr he hp
  rw [← Real.rpow_mul hA.le, inv_mul_cancel₀ hp.ne, Real.rpow_one] at hlt
  linarith

theorem barrier_gap {s : ℝ} (hs : -2 < s) (U : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → barrier s r ≤ U → δ ≤ r := by
  rcases lt_trichotomy s 0 with h | h | h
  · simpa [barrier, h.ne, h] using inverse_barrier (show -s-2 < 0 by linarith) U
  · subst s
    refine ⟨Real.exp (-U), Real.exp_pos _, ?_⟩
    intro r hr hb
    simp only [barrier, ite_true] at hb
    exact (Real.le_log_iff_exp_le hr).mp (by linarith)
  · simpa [barrier, h.ne', h.not_gt] using inverse_barrier (show -s < 0 by linarith) U

def allowance (d : ℕ) (s B : ℝ) : ℝ :=
  coefficient d s * B + correction d s B B

theorem retained {s h B : ℝ} {x : Fin N → Point d} {i j : Fin N}
    (hd : 2 ≤ d) (hh : 0 < h) (hhB : h ≤ B) (win : LocalWindow d N s B h x i)
    (hij : i ≠ j) (hne : chord (x i) (x j) / h ≤ 1) :
    barrier s (chord (x i) (x j) / h) ≤
      (B+B*allowance d s B) / coefficient d s := by
  let r := fun k => chord (x i) (x k) / h
  have hr (k : Fin N) : 0 ≤ r k := div_nonneg (chord_nn _ _) hh.le
  obtain ⟨w, _, hw, one, range, weight, sum⟩ := win
  have hwj := one j hij hne
  have hB := hh.le.trans hhB
  have hc := coeff_pos s hd
  have ha : 0 ≤ allowance d s B := add_nonneg (mul_nonneg hc.le hB)
    (correction_bounds s hd hB le_rfl hB le_rfl).1
  let D := allowance d s B
  have aux (k : Fin N) (hwk : w k ≠ 0) :
      coefficient d s * barrier s (r k) ≤ influence d s h (r k) + D := by
    have corr := (correction_bounds s hd hh.le hhB (hr k) (range k hwk)).2
    unfold influence D allowance
    linarith only [corr, mul_nonneg hc.le hB]
  have signs (k : Fin N) : 0 ≤ w k * (influence d s h (r k) + D) := by
    by_cases hk : w k = 0
    · simp [hk]
    refine mul_nonneg (hw k) ?_
    have corr := (correction_bounds s hd hh.le hhB (hr k) (range k hk)).2
    have lower := mul_le_mul_of_nonneg_left
      ((neg_le_neg (range k hk)).trans (barrier_floor s (hr k))) hc.le
    unfold influence D allowance
    linarith only [corr, lower]
  have chosen := single_le_sum (f := fun k => w k * (influence d s h (r k) + D))
    (fun k _ => signs k) (mem_univ j)
  rw [hwj, one_mul] at chosen
  simp only [mul_add, sum_add_distrib, ← sum_mul] at chosen
  apply (le_div_iff₀ hc).mpr
  rw [mul_comm]
  exact (aux j (by rw [hwj]; norm_num)).trans
    (chosen.trans (add_le_add sum (mul_le_mul_of_nonneg_right weight ha)))

theorem scale_pos (d : ℕ) (hn : 2 ≤ N) : 0 < scale d N :=
  Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _

theorem scale_compare {h B : ℝ} (hd : 2 ≤ d) (hn : 2 ≤ N) (hB : 1 ≤ B)
    (hh : 0 < h) (hK : (N:ℝ)*h^d ≤ B) :
    h ≤ B * scale d N ∧ h ≤ B := by
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn0 : (0:ℝ) < N := by linarith
  have hp := scale_pos d hn
  have id : scale d N ^ d = (N:ℝ)⁻¹ := by
    unfold scale
    rw [← Real.rpow_mul_natCast hn0.le, div_mul_cancel₀ _ hd'.ne', Real.rpow_neg_one]
  have hm : B ≤ B^d := by
    simpa using pow_le_pow_right₀ hB (show 1 ≤ d by omega)
  have hB' : 0 < B := by linarith
  have hpow : h^d ≤ (B*scale d N)^d := by
    rw [mul_pow, id, ← div_eq_mul_inv, le_div_iff₀ hn0, mul_comm]
    exact hK.trans hm
  have hi := (pow_le_pow_iff_left₀ hh.le (mul_pos hB' hp).le (by omega : d ≠ 0)).mp hpow
  refine ⟨hi, hi.trans ?_⟩
  exact mul_le_of_le_one_right hB'.le
    ((pow_le_pow_iff_left₀ hp.le zero_le_one (by omega : d ≠ 0)).mp
      (by rw [id, one_pow]; exact inv_le_one_of_one_le₀ hn'))

theorem geometry_from_windows {s : ℝ} (hd : 2 ≤ d) (hs : -2 < s)
    (hw : UniformWindows d s) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ x : Fin N → Point d, best s x →
        (∀ i j, i ≠ j → c*scale d N ≤ chord (x i) (x j)) ∧
        (∀ z, sphere z → ∃ i, chord z (x i) ≤ C*scale d N) := by
  obtain ⟨B, hB, hAll⟩ := hw
  obtain ⟨δ, hδ, lower⟩ := barrier_gap hs ((B+B*allowance d s B) / coefficient d s)
  have hc : 0 < min 1 δ := lt_min zero_lt_one hδ
  refine ⟨min 1 δ, 2*B, hc, by linarith, ?_⟩
  intro n hn x hb
  obtain ⟨h, hnat, hK, cov, win⟩ := hAll n hn x hb
  have hh := lt_of_lt_of_le (scale_pos d hn) hnat
  obtain ⟨hupper, hbound⟩ := scale_compare hd hn hB hh hK
  constructor
  · intro i j hij
    have hpos := chord_pos ((minimizer_injective hd hs hb).ne hij)
    refine (mul_le_mul_of_nonneg_left hnat hc.le).trans ((le_div_iff₀ hh).mp ?_)
    rcases le_total (chord (x i) (x j) / h) 1 with hnear | hfar
    · exact (min_le_right _ _).trans (lower _ (div_pos hpos hh)
        (retained hd hh hbound (win i) hij hnear))
    · exact (min_le_left _ _).trans hfar
  · intro z hz
    obtain ⟨i,hi⟩ := cov z hz
    exact ⟨i, hi.trans (by linarith only [hupper])⟩

def PublishedGoal : Prop := by
  classical
  exact (∀ d : ℕ, 2 ≤ d → ∀ s : ℝ, -2 < s → s < (d:ℝ) →
    let X := Fin (d+1) → ℝ
    let sphere := fun x : X => ∑ i, (x i)^2 = 1
    let chord := fun x y : X => Real.sqrt (∑ i, (x i-y i)^2)
    let kernel := fun r : ℝ =>
     if 0 < s then r^(-s) else if s = 0 then -Real.log r else -(r^(-s))
    let h := fun N : ℕ => (N:ℝ)^(-(1:ℝ)/d)
    let admissible := fun (N : ℕ) (x : Fin N → X) =>
     (∀ i, sphere (x i)) ∧ (0 ≤ s → Function.Injective x)
    let cost := fun (N : ℕ) (x : Fin N → X) =>
     ∑ i, ∑ j, if i = j then (0:ℝ) else kernel (chord (x i) (x j))
    let best := fun (N : ℕ) (x : Fin N → X) =>
     admissible N x ∧ ∀ y, admissible N y → cost N x ≤ cost N y
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (N : ℕ), 2 ≤ N → ∀ x, best N x →

    (∀ i j, i ≠ j → c*h N ≤ chord (x i) (x j)) ∧
    (∀ z, sphere z → ∃ i, chord z (x i) ≤ C*h N))

theorem published_goal_of_windows
    (windows : ∀ d : ℕ, 2 ≤ d → ∀ s : ℝ, -2 < s → s < (d:ℝ) → UniformWindows d s) :
    PublishedGoal := by
  unfold PublishedGoal
  intro d hd s hs hsd
  exact geometry_from_windows hd hs (windows d hd s hs hsd)

/- The projected coordinate paths avoid any choice of a tangent frame.
The following local calculus facts record values and the first two derivatives. -/
private def Jet (f : ℝ → ℝ) (a b c : ℝ) : Prop :=
  f 0 = a ∧ ∃ D : ℝ → ℝ, D 0 = b ∧ HasDerivAt D c 0 ∧ ∀ᶠ t in 𝓝 0, HasDerivAt f (D t) t

private theorem jet_const (a : ℝ) : Jet (fun _ => a) a 0 0 :=
  ⟨rfl, fun _ => 0, rfl, hasDerivAt_const _ _, Eventually.of_forall fun t => hasDerivAt_const t a⟩

private theorem jet_id : Jet (fun t => t) 0 1 0 :=
  ⟨rfl, fun _ => 1, rfl, hasDerivAt_const _ _, Eventually.of_forall hasDerivAt_id'⟩

variable {f g : ℝ → ℝ} {a b c e l m : ℝ}

private theorem Jet.add (hf : Jet f a b c) (hg : Jet g e l m) :
    Jet (fun t => f t + g t) (a+e) (b+l) (c+m) := by
  obtain ⟨hf0, D, hD0, hD, hd⟩ := hf
  obtain ⟨hg0, E, hE0, hE, he⟩ := hg
  refine ⟨by simp only [hf0, hg0], fun t => D t + E t, by simp only [hD0, hE0], hD.fun_add hE, ?_⟩
  filter_upwards [hd, he] with t h1 h2 using h1.fun_add h2

private theorem Jet.mul (hf : Jet f a b c) (hg : Jet g e l m) :
    Jet (fun t => f t * g t) (a*e) (b*e+a*l) (c*e+b*l+(b*l+a*m)) := by
  obtain ⟨hf0, D, hD0, hD, hd⟩ := hf
  obtain ⟨hg0, E, hE0, hE, he⟩ := hg
  refine ⟨by simp only [hf0, hg0], fun t => D t * g t + f t * E t, by simp only [hD0, hE0, hf0, hg0], ?_, ?_⟩
  · have h := (hD.fun_mul he.self_of_nhds).fun_add (hd.self_of_nhds.fun_mul hE)
    simpa only [hf0, hg0, hD0, hE0] using h
  · filter_upwards [hd, he] with t h1 h2 using h1.fun_mul h2

private theorem Jet.rpow (hf : Jet f a b c) (p : ℝ) (ha : a ≠ 0) :
    Jet (fun t => f t ^ p) (a^p) (b*p*a^(p-1))
      (c*p*a^(p-1)+(b*p)*(b*(p-1)*a^(p-2))) := by
  obtain ⟨hf0, D, hD0, hD, hd⟩ := hf
  have hz : f 0 ≠ 0 := hf0.symm ▸ ha
  refine ⟨by simp only [hf0], fun t => D t * p * f t ^ (p-1), by simp only [hD0, hf0], ?_, ?_⟩
  · have h := (hD.mul_const p).fun_mul (hd.self_of_nhds.rpow_const (p := p-1) (Or.inl hz))
    simpa only [hf0, hD0, show p-1-1=p-2 by ring] using h
  · filter_upwards [hd, hd.self_of_nhds.continuousAt.eventually_ne hz] with t ht ht'
    exact ht.rpow_const (Or.inl ht')

private theorem Jet.inv_one (hf : Jet f 1 0 c) : Jet (fun t => (f t)⁻¹) 1 0 (-c) := by
  simpa [Real.rpow_neg_one] using hf.rpow (-1) one_ne_zero

private theorem jet_quad (x y z : ℝ) : Jet (fun t => x + y*t + z*t*t) x y (2*z) := by
  simpa [two_mul] using ((jet_const x).add ((jet_const y).mul jet_id)).add
    (((jet_const z).mul jet_id).mul jet_id)

private theorem jet_sum (F : Fin N → ℝ → ℝ) (A B C : Fin N → ℝ)
    (ok : ∀ i, Jet (F i) (A i) (B i) (C i)) (S : Finset (Fin N)) :
    Jet (fun t => ∑ i ∈ S, F i t) (∑ i ∈ S, A i) (∑ i ∈ S, B i) (∑ i ∈ S, C i) := by
  induction S using Finset.induction_on with
  | empty => simpa using jet_const 0
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (ok i).add ih

private theorem Jet.max_nonpos (hf : Jet f a b c) (hm : IsLocalMax f 0) : c ≤ 0 := by
  obtain ⟨_, D, _, hD, hd⟩ := hf
  have hd1 : deriv f =ᶠ[𝓝 0] D := hd.mono fun _ h => h.deriv
  have hd2 : deriv (deriv f) 0 = c := hd1.deriv_eq.trans hD.deriv
  by_contra! hc
  have hl := isLocalMin_of_deriv_deriv_pos (hd2.symm ▸ hc : 0 < deriv (deriv f) 0)
    hm.deriv_eq_zero hd.self_of_nhds.continuousAt
  have heq : f =ᶠ[𝓝 0] fun _ => f 0 := by
    have h1 : ∀ᶠ t in 𝓝 (0:ℝ), f 0 ≤ f t := hl
    have h2 : ∀ᶠ t in 𝓝 (0:ℝ), f t ≤ f 0 := hm
    filter_upwards [h1,h2] with t h k using le_antisymm k h
  have hzero := heq.deriv.deriv_eq
  simp at hzero
  linarith

private theorem dot_swap (x y : Point d) : dot x y = dot y x := by
  simp [dot, mul_comm]

private theorem dot_one {x : Point d} (hx : sphere x) : dot x x = 1 := by
  simpa [dot, pow_two, sphere] using hx

private def column (x : Point d) (k : Fin (d+1)) : Point d :=
  fun j => (if k = j then 1 else 0) - x k * x j

private theorem dot_column (x y : Point d) (k : Fin (d+1)) :
    dot (column x k) y = y k - x k * dot x y := by
  unfold dot
  calc
    _ = ∑ j, ((if k = j then y k else 0) - x k*(x j*y j)) := by
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : k = j <;> simp [column, hj] <;> ring
    _ = _ := by rw [sum_sub_distrib, ← mul_sum]; simp

private def mass (x : Point d) (k : Fin (d+1)) : ℝ := 1-(x k)^2

private theorem column_mass {x : Point d} (hx : sphere x) (k : Fin (d+1)) :
    dot (column x k) (column x k) = mass x k := by
  have hxk : dot x (column x k) = 0 := by
    rw [dot_swap, dot_column, dot_one hx]
    ring
  rw [dot_column, hxk]
  simp [column, mass, pow_two]

private theorem mass_pos {x : Point d} (hx : sphere x) (k : Fin (d+1)) : 0 ≤ mass x k := by
  rw [← column_mass hx]
  exact sum_nonneg fun _ _ => mul_self_nonneg _

private def travel (x : Point d) (k : Fin (d+1)) (t : ℝ) : Point d :=
  fun j => ((1-mass x k/4*t*t)*x j + t*column x k j)/(1+mass x k/4*t*t)

private theorem travel_dot (x : Point d) (k : Fin (d+1)) (t : ℝ) (y : Point d) :
    dot (travel x k t) y =
    ((1-mass x k/4*t*t)*dot x y + t*dot (column x k) y)/(1+mass x k/4*t*t) := by
  unfold dot travel
  simp only [div_mul_eq_mul_div, ← sum_div, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]

private theorem travel_den {x : Point d} (hx : sphere x) (k : Fin (d+1)) (t : ℝ) :
    0 < 1+mass x k/4*t*t := by
  rw [mul_assoc]
  exact add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (div_nonneg (mass_pos hx k) (by norm_num)) (mul_self_nonneg t))

private theorem travel_sphere {x : Point d} (hx : sphere x) (k : Fin (d+1)) (t : ℝ) :
    sphere (travel x k t) := by
  have hu : dot (column x k) x = 0 := by rw [dot_column, dot_one hx]; ring
  have he : dot (travel x k t) (travel x k t) = 1 := by
    rw [travel_dot, dot_swap x (travel x k t), dot_swap (column x k) (travel x k t),
        travel_dot, travel_dot, dot_one hx, hu, dot_swap x (column x k), hu, column_mass hx]
    have hn := (travel_den hx k t).ne'
    generalize hden : 1+mass x k/4*t*t = den at hn ⊢
    field_simp
    rw [← hden]
    ring
  simpa [sphere, dot, pow_two] using he

private theorem travel_zero (x : Point d) (k : Fin (d+1)) : travel x k 0 = x := by
  funext j
  simp [travel]

private def slopeAt (x y : Point d) (k : Fin (d+1)) := y k - x k * dot x y

private theorem jet_chord {x y : Point d} (hx : sphere x) (hy : sphere y) (k : Fin (d+1)) :
    Jet (fun t => chord (travel x k t) y ^ 2) (chord x y ^ 2)
      (-2*slopeAt x y k) (2*mass x k * dot x y) := by
  let A := mass x k
  let u := dot x y
  let v := slopeAt x y k
  let r := chord x y
  have he : (fun t => chord (travel x k t) y ^ 2) =
      (fun t => (r^2+(-2*v)*t+((1+u)*A/2)*t*t) * (1+0*t+(A/4)*t*t)⁻¹) := by
    funext t
    unfold A u v r slopeAt
    rw [chord_sq_dot (travel_sphere hx k t) hy, chord_sq_dot hx hy, travel_dot, dot_column]
    rw [zero_mul, add_zero]
    have hn := (travel_den hx k t).ne'
    generalize hden : 1+mass x k/4*t*t = den at hn ⊢
    field_simp
    rw [← hden]
    ring
  rw [he]
  have hj := (jet_quad (r^2) (-2*v) ((1+u)*A/2)).mul (jet_quad 1 0 (A/4)).inv_one
  have hr : r^2 = 2-2*u := chord_sq_dot hx hy
  simp only [mul_zero, zero_mul, mul_one, add_zero, zero_add] at hj
  simp only [zero_mul, add_zero]
  convert hj using 1
  change 2*A*u = _
  rw [hr]
  ring

private def bend (p : ℝ) (x y : Point d) (k : Fin (d+1)) : ℝ :=
  (p*dot x y*(chord x y ^ 2)^(p/2-1))*mass x k +
    (p*(p-2)*(chord x y ^ 2)^(p/2-2))*(slopeAt x y k)^2

private def speed (p : ℝ) (x y : Point d) (k : Fin (d+1)) : ℝ :=
  (-2*slopeAt x y k)*(p/2)*(chord x y ^ 2)^(p/2-1)

private theorem jet_power {x y : Point d} (hx : sphere x) (hy : sphere y) (hne : x ≠ y)
    (p : ℝ) (k : Fin (d+1)) :
    Jet (fun t => chord (travel x k t) y ^p)
      ((chord x y ^2)^(p/2)) (speed p x y k) (bend p x y k) := by
  have hr := chord_pos hne
  have h := (jet_chord hx hy k).rpow (p/2) (sq_pos_of_pos hr).ne'
  have hid : (fun t => chord (travel x k t) y ^p) =
      (fun t => (chord (travel x k t) y ^2) ^(p/2)) := by
    funext t
    rw [← Real.rpow_two, ← Real.rpow_mul (chord_nn _ _)]
    ring_nf
  rw [hid]
  unfold speed bend
  convert h using 1
  ring

private theorem sum_mass {x : Point d} (hx : sphere x) :
    ∑ k, mass x k = (d:ℝ) := by
  unfold mass
  unfold sphere at hx
  rw [sum_sub_distrib, hx]
  simp

private theorem sum_slope {x y : Point d} (hx : sphere x) (hy : sphere y) :
    ∑ k, (slopeAt x y k)^2 = 1 - (dot x y)^2 := by
  unfold sphere at hx hy
  calc
    _ = ∑ k, ((y k)^2+(x k)^2*(dot x y)^2-(x k*y k)*(2*dot x y)) := by
      refine sum_congr rfl fun k _ => ?_
      unfold slopeAt
      ring
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, hx, hy]
      unfold dot
      ring

private theorem sum_bend {x y : Point d} (hx : sphere x) (hy : sphere y) (hne : x ≠ y)
    {p : ℝ} (hp : 0 < p) :
    (∑ k, bend p x y k) = influence d (-p) 1 (chord x y) := by
  unfold bend
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_mass hx, sum_slope hx hy]
  have hne' := neg_lt_zero.mpr hp
  simp only [influence, coefficient, barrier, correction, ite_eq_left hne', ite_eq_right hne'.ne,
    neg_neg, one_pow, mul_one]
  have hr := chord_pos hne
  have h2 : 0 < chord x y ^2 := by positivity
  have hrp : (chord x y ^2)^(p/2) = chord x y ^ p := by
    rw [← Real.rpow_two, ← Real.rpow_mul hr.le]
    ring_nf
  rw [Real.rpow_sub h2 (p/2) 1, Real.rpow_sub h2 (p/2) 2, hrp, Real.rpow_one,
    Real.rpow_two, Real.rpow_sub hr p 2, Real.rpow_two]
  have hdot : dot x y = 1 - chord x y ^2/2 := by linarith [chord_sq_dot hx hy]
  rw [hdot]
  field_simp
  ring

theorem scale_influence {p h r : ℝ} (d : ℕ) (hp : 0 < p) (hh : 0 < h) (hr : 0 ≤ r) :
    influence d (-p) h (r/h) = h^2 / h^p * influence d (-p) 1 r := by
  have hne' := neg_lt_zero.mpr hp
  simp only [influence, coefficient, barrier, correction, ite_eq_left hne', ite_eq_right hne'.ne,
    neg_neg, one_pow, mul_one, Real.div_rpow hr hh.le, Real.rpow_sub hh p 2, Real.rpow_two]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

private theorem bend_nonpos {s : ℝ} {x : Fin N → Point d} (hd : 2 ≤ d) (hs : -2 < s)
    (hneg : s < 0) (hb : best s x) (i : Fin N) (k : Fin (d+1)) :
    (∑ j, if i = j then 0 else bend (-s) (x i) (x j) k) ≤ 0 := by
  let F (j : Fin N) (t : ℝ) := if i = j then 0 else chord (travel (x i) k t) (x j)^(-s)
  let A (j : Fin N) := if i = j then 0 else ((chord (x i) (x j)^2)^((-s)/2))
  let B (j : Fin N) := if i = j then 0 else speed (-s) (x i) (x j) k
  let C (j : Fin N) := if i = j then 0 else bend (-s) (x i) (x j) k
  have hj := jet_sum F A B C (fun j => by
    by_cases he : i = j
    · simpa [F, A, B, C, he] using jet_const 0
    · simpa [F, A, B, C, he] using jet_power (hb.1.1 i) (hb.1.1 j)
        ((minimizer_injective hd hs hb).ne he) (-s) k) univ
  have vs (t : ℝ) : (∑ j, F j t) = -omitted s x i (travel (x i) k t) := by
    unfold omitted
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases he : i = j <;> simp [F, kernel, he, hneg.not_gt, hneg.ne]
  apply hj.max_nonpos
  refine Eventually.of_forall fun t => ?_
  change (∑ j, F j t) ≤ ∑ j, F j 0
  rw [vs, vs, travel_zero]
  exact neg_le_neg (move_min hb i _ (travel_sphere (hb.1.1 i) k t) (fun ge => (hneg.not_ge ge).elim))

theorem negative_trace {s h : ℝ} {x : Fin N → Point d} (hd : 2 ≤ d) (hs : -2 < s)
    (hneg : s < 0) (hb : best s x) (hh : 0 < h) (i : Fin N) :
    (∑ j, if i = j then 0 else influence d s h (chord (x i) (x j)/h)) ≤ 0 := by
  have H := sum_le_sum (s := univ) fun k _ => bend_nonpos hd hs hneg hb i k
  rw [sum_comm, sum_const_zero] at H
  have hp := neg_pos.mpr hneg
  refine le_trans (le_of_eq ?_)
    (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ h^2 / h^(-s) by positivity) H)
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases he : i = j
  · simp [he]
  simp only [ite_eq_right he]
  rw [sum_bend (hb.1.1 i) (hb.1.1 j) ((minimizer_injective hd hs hb).ne he) hp]
  simpa only [neg_neg] using scale_influence d hp hh (chord_nn (x i) (x j))

theorem chord_upper {x y : Point d} (hx : sphere x) (hy : sphere y) :
    chord x y ≤ 2 := by
  nlinarith [chord_sq_bound hx hy]

/- A consequence without any compactness, equidistribution or regularization.
This is weaker than the N^(-1/d) separation in the target. -/
theorem weak_negative_separation {s : ℝ} (hd : 2 ≤ d) (hs : -2 < s) (hneg : s < 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ x : Fin N → Point d, best s x →
      ∀ i j, i ≠ j → c * (N:ℝ)^((-s-2)⁻¹) ≤ chord (x i) (x j) := by
  let p := -s-2
  have hp : p < 0 := by unfold p; linarith
  let A := coefficient d s
  let B := correction d s 2 2
  have ha : 0 < A := coeff_pos s hd
  have hB : 0 ≤ B := (correction_bounds s hd (by norm_num : (0:ℝ) ≤ 2)
    le_rfl (by norm_num : (0:ℝ) ≤ 2) le_rfl).1
  obtain ⟨c, hc, hc'⟩ := inverse_barrier hp (B/A)
  refine ⟨c, hc, ?_⟩
  intro n hn x hb i j hij
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : 0 < (n:ℝ)^(p⁻¹) := by positivity
  let r := fun k => chord (x i) (x k)
  have hr (k : Fin n) : 0 ≤ r k := chord_nn _ _
  have hr2 (k : Fin n) : r k ≤ 2 := chord_upper (hb.1.1 _) (hb.1.1 _)
  let z := fun k => if i = k then 0 else A * r k ^ p
  have hz (k : Fin n) : 0 ≤ z k := by
    unfold z
    split
    · exact le_rfl
    exact mul_nonneg ha.le (Real.rpow_nonneg (hr k) p)
  let f := fun k => if i = k then 0 else influence d s 1 (r k / 1)
  have hx (k : Fin n) : z k ≤ f k + B := by
    by_cases hk : i = k
    · simpa [z, f, hk] using hB
    have hb' : correction d s 1 (r k) ≤ B :=
      (correction_bounds s hd zero_le_one (by norm_num) (hr k) (hr2 k)).2
    simp only [f, z, ite_eq_right hk, div_one, influence, barrier, ite_eq_right hneg.ne,
      ite_eq_left hneg, A, p]
    linarith only [hb']
  have hu : ∑ k, f k ≤ 0 := negative_trace hd hs hneg hb zero_lt_one i
  have hl := (single_le_sum (f := z) (fun k _ => hz k) (mem_univ j)).trans
    (sum_le_sum (fun k _ => hx k))
  rw [sum_add_distrib] at hl
  simp only [z, ite_eq_right hij, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hl
  have hrj : 0 < r j := chord_pos ((minimizer_injective hd hs hb).ne hij)
  apply (le_div_iff₀ hn1).mp
  apply hc' _ (div_pos hrj hn1)
  rw [Real.div_rpow hrj.le hn1.le, ← Real.rpow_mul hn0.le, inv_mul_cancel₀ hp.ne, Real.rpow_one,
    div_le_div_iff₀ hn0 ha]
  linarith only [hu, hl]

def Anchor (s h : ℝ) (x : Fin N → Point d) (o : Point d) (a : ℝ) : Prop :=
  (∀ j, scaled s h x j (x j) - a ≤ penalty s (chord o (x j)/h)) ∧
  ∀ y, sphere y → (0 ≤ s → ∀ j, y ≠ x j) →
    -penalty s (chord o y/h) ≤ total s h x y - a

def traceTerm (s h : ℝ) (x : Fin N → Point d) (i j : Fin N) : ℝ :=
  if i = j then 0 else influence d s h (chord (x i) (x j)/h)

theorem trace_upper {s h a : ℝ} {x : Fin N → Point d} {i : Fin N} (hd : 2 ≤ d)
    (hs : -2 < s) (hb : best s x) (hh : 0 < h) (ha : Anchor s h x (x i) a) :
    ∑ j, traceTerm s h x i j ≤ if s < 0 then 0 else a := by
  by_cases hneg : s < 0
  · rw [ite_eq_left hneg]
    exact negative_trace hd hs hneg hb hh i
  rw [ite_eq_right hneg]
  have hi := ha.1 i
  have he : ∑ j, traceTerm s h x i j = scaled s h x i (x i) := by
    refine sum_congr rfl fun j _ => ?_
    rcases (not_lt.mp hneg).eq_or_lt with h | h
    · subst s
      simp [traceTerm, influence, coefficient, correction, barrier, kernel]
    · simp [traceTerm, influence, coefficient, correction, barrier, kernel, h, h.ne', hneg]
  rw [he]
  rcases (not_lt.mp hneg).eq_or_lt with h | h
  · subst s
    simpa [penalty, chord_self, sub_nonpos] using hi
  · simpa [penalty, h, sub_nonpos] using hi

/- The analytic estimate one can feed into the finite proof. Its last line is
only about the smooth far field, excluding every scaled distance at most one.
For s ≥ 0 it bounds the anchored value from below. For s < 0 it bounds the
coordinate Laplacian from above. -/
def FarEstimates (d : ℕ) (s : ℝ) : Prop :=
  ∃ B : ℝ, 1 ≤ B ∧ ∀ N : ℕ, 2 ≤ N → ∀ x : Fin N → Point d, best s x →
    ∃ h : ℝ, scale d N ≤ h ∧ (N:ℝ)*h^d ≤ B ∧
      (∀ z, sphere z → ∃ i, chord z (x i) ≤ 2*h) ∧
      ∀ i, ∃ w : Fin N → ℝ, w i = 0 ∧ (∀ j, 0 ≤ w j) ∧
        (∀ j, i ≠ j → chord (x i) (x j)/h ≤ 1 → w j = 1) ∧
        (∀ j, w j ≠ 0 → chord (x i) (x j)/h ≤ B) ∧ (∑ j, w j) ≤ B ∧
        ∀ a, Anchor s h x (x i) a →
          (if s < 0 then 0 else a) - B ≤ ∑ j, (1-w j)*traceTerm s h x i j

theorem uniform_windows_of_far {s : ℝ} (hd : 2 ≤ d) (hs : -2 < s)
    (hfar : FarEstimates d s) : UniformWindows d s := by
  obtain ⟨B,hB,hAll⟩ := hfar
  refine ⟨B, hB, ?_⟩
  intro n hn x hb
  obtain ⟨h, hnat, hK, cov, far⟩ := hAll n hn x hb
  have hh := lt_of_lt_of_le (scale_pos d hn) hnat
  refine ⟨h, hnat, hK, cov, ?_⟩
  intro i
  obtain ⟨w, wi, hw, one, range, weight, bound⟩ := far i
  refine ⟨w, wi, hw, one, range, weight, ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, Anchor s h x (x i) a := penalized_anchor hb hn hh (x i)
  have hi := trace_upper hd hs hb hh ha
  have he : ∑ j, w j * influence d s h (chord (x i) (x j)/h) =
      ∑ j, w j * traceTerm s h x i j := by
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : i = j
    · subst j
      simp [wi]
    · simp [traceTerm, hj]
  rw [he]
  have low := bound a ha
  simp only [sub_mul, one_mul, sum_sub_distrib] at low
  linarith only [hi, low]

theorem published_goal_of_far
    (smooth : ∀ d : ℕ, 2 ≤ d → ∀ s : ℝ, -2 < s → s < (d:ℝ) → FarEstimates d s) :
    PublishedGoal := by
  apply published_goal_of_windows
  intro d hd s hs hsd
  exact uniform_windows_of_far hd hs (smooth d hd s hs hsd)

/- A scale-local formulation of the remaining analytic inputs. The first
is a one-step improvement of coarse density bounds when N h^d is large.
The second is a far-field estimate allowed to grow linearly in N h^d.
Neither one assumes a natural-scale occupancy or covering bound. -/

def population (x : Fin N → Point d) (z : Point d) (r : ℝ) : ℝ :=
  ∑ i, if chord z (x i) ≤ r then (1:ℝ) else 0

def densityAt (x : Fin N → Point d) (l u r : ℝ) : Prop :=
  ∀ z, sphere z → l*((N:ℝ)*r^d) ≤ population x z r ∧ population x z r ≤ u*((N:ℝ)*r^d)

def Coarse (x : Fin N → Point d) (l u h : ℝ) : Prop :=
  0 < h ∧ h ≤ 2 ∧ 1 ≤ (N:ℝ)*h^d ∧ ∀ r, h < r → r ≤ 2 → densityAt x l u r

def Recovery (d : ℕ) (s l u : ℝ) : Prop :=
  ∃ T : ℝ, 2^d ≤ T ∧
    ∀ N : ℕ, 2 ≤ N → ∀ x : Fin N → Point d, best s x →
      ∀ h, Coarse x l u h → T < (N:ℝ)*h^d → ∀ r, h/2 < r → r ≤ h → densityAt x l u r

def Smooth (d : ℕ) (s l u : ℝ) : Prop :=
  ∃ L H : ℝ, 1 ≤ L ∧ 0 ≤ H ∧
    ∀ N : ℕ, 2 ≤ N → ∀ x : Fin N → Point d, best s x →
    ∀ h, Coarse x l u h → ∀ i,
      ∃ w : Fin N → ℝ, w i = 0 ∧ (∀ j, 0 ≤ w j ∧ w j ≤ 1) ∧
        (∀ j, i ≠ j → chord (x i) (x j)/h ≤ 1 → w j = 1) ∧
        (∀ j, w j ≠ 0 → chord (x i) (x j)/h ≤ L) ∧
        ∀ a, Anchor s h x (x i) a →
          (if s < 0 then 0 else a) - H*((N:ℝ)*h^d) ≤ ∑ j, (1-w j)*traceTerm s h x i j

theorem bounded_scale {s l u : ℝ} (hd : 2 ≤ d) (hrec : Recovery d s l u) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ N : ℕ, 2 ≤ N → ∀ x : Fin N → Point d, best s x →
      ∃ h, Coarse x l u h ∧ (N:ℝ)*h^d ≤ T := by
  obtain ⟨T, hT, improve⟩ := hrec
  have hT1 : 1 ≤ T := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hT
  refine ⟨T, hT1, ?_⟩
  intro n hn x hx
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  by_contra! hbig
  have descent (k : ℕ) :
      ∃ h, Coarse x l u h ∧ (n:ℝ)*h^d * 2^k ≤ (n:ℝ)*2^d := by
    induction k with
    | zero =>
      refine ⟨2, ⟨by norm_num, le_rfl, ?_, ?_⟩, by simp⟩
      · exact one_le_mul_of_one_le_of_one_le hn1 (one_le_pow₀ (by norm_num))
      · intro r hr hr'
        exact (hr.not_ge hr').elim
    | succ k ih =>
      obtain ⟨h, hc, hle⟩ := ih
      have hK := hbig h hc
      have hpow : (2:ℝ) ≤ 2^d := by
        simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ d by omega)
      refine ⟨h/2, ⟨by linarith [hc.1], by linarith [hc.2.1], ?_, ?_⟩, ?_⟩
      · rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
        exact hT.trans hK.le
      · intro r hr hr'
        rcases le_or_gt r h with hrh | hrh
        · exact improve n hn x hx h hc hK r hr hrh
        · exact hc.2.2.2 r hrh hr'
      · refine le_trans ?_ hle
        rw [div_pow, ← mul_div_assoc, pow_succ, div_mul_eq_mul_div,
          div_le_iff₀ (by positivity)]
        have hh := hc.1
        have hh' := mul_le_mul_of_nonneg_left hpow
          (show 0 ≤ (n:ℝ)*h^d * 2^k by positivity)
        linarith only [hh']
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((n:ℝ)*2^d) (by norm_num : (1:ℝ) < 2)
  obtain ⟨h,hc,hbound⟩ := descent k
  exact hk.not_ge ((le_mul_of_one_le_left (by positivity) hc.2.2.1).trans hbound)

theorem coarse_scale {l u h : ℝ} {x : Fin N → Point d}
    (hd : 2 ≤ d) (hn : 2 ≤ N) (hc : Coarse x l u h) : scale d N ≤ h := by
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hn0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  apply (pow_le_pow_iff_left₀ (scale_pos d hn).le hc.1.le (by omega : d ≠ 0)).mp
  unfold scale
  rw [← Real.rpow_mul_natCast hn0.le, div_mul_cancel₀ _ hd'.ne', Real.rpow_neg_one,
    inv_le_iff_one_le_mul₀ hn0, mul_comm]
  exact hc.2.2.1

theorem coarse_cover {s l u h : ℝ} {x : Fin N → Point d}
    (hl : 0 < l) (hn : 2 ≤ N) (hb : best s x) (hc : Coarse x l u h) (z : Point d)
    (hz : sphere z) : ∃ i, chord z (x i) ≤ 2*h := by
  rcases le_or_gt 1 h with h1 | h1
  · let i : Fin N := ⟨0,by omega⟩
    exact ⟨i, (chord_upper hz (hb.1.1 i)).trans (by linarith)⟩
  have hh := hc.1
  have hn0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlow := (hc.2.2.2 (2*h) (by linarith) (by linarith) z hz).1
  by_contra! hnone
  have hz' : population x z (2*h) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    exact ite_eq_right (hnone i).not_ge
  rw [hz'] at hlow
  exact (show 0 < l*((N:ℝ)*(2*h)^d) by positivity).not_ge hlow

theorem coarse_mass {l u h L : ℝ} {x : Fin N → Point d}
    (hu : 0 ≤ u) (hL : 1 ≤ L) (hc : Coarse x l u h) {z : Point d} (hz : sphere z)
    (w : Fin N → ℝ) (hw : ∀ j, w j ≤ 1)
    (hr : ∀ j, w j ≠ 0 → chord z (x j)/h ≤ L) :
    ∑ j, w j ≤ ((u+1)*(L+1)^d)*((N:ℝ)*h^d) := by
  let r := (L+1)*h
  have hh := hc.1
  have hrh : h < r := by unfold r; nlinarith
  have hrpos := hh.trans hrh
  have hid : ((u+1)*(L+1)^d)*((N:ℝ)*h^d) = (u+1)*((N:ℝ)*r^d) := by
    unfold r
    rw [mul_pow]
    ring
  rw [hid]
  rcases le_or_gt r 2 with hr2 | hr2
  · have hbound : ∑ j, w j ≤ population x z r := by
      refine sum_le_sum fun j _ => ?_
      by_cases h : w j = 0
      · rw [h]
        split <;> norm_num
      · have hd := (div_le_iff₀ hh).mp (hr j h)
        have h' : chord z (x j) ≤ r := by unfold r; linarith
        rw [ite_eq_left h']
        exact hw j
    exact (hbound.trans (hc.2.2.2 r hrh hr2 z hz).2).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · have hsum : ∑ j, w j ≤ (N:ℝ) := by
      simpa using sum_le_sum (s := univ) (fun i _ => hw i)
    exact hsum.trans ((le_mul_of_one_le_right (Nat.cast_nonneg N)
      (one_le_pow₀ (by linarith : 1 ≤ r))).trans
      (le_mul_of_one_le_left (by positivity) (by linarith)))

theorem far_of_analytic {s l u : ℝ} (hd : 2 ≤ d) (hl : 0 < l) (hu : 0 ≤ u)
    (hrec : Recovery d s l u) (hsm : Smooth d s l u) : FarEstimates d s := by
  obtain ⟨T,hT,select⟩ := bounded_scale hd hrec
  obtain ⟨L,H,hL,hH,smooth⟩ := hsm
  let M := (u+1)*(L+1)^d
  have hM : 0 ≤ M := by unfold M; positivity
  let B := max T (max L (max (M*T) (H*T)))
  have hT' : T ≤ B := le_max_left _ _
  have hL' : L ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMT : M*T ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hHT : H*T ≤ B := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨B, hT.trans hT', ?_⟩
  intro n hn x hx
  obtain ⟨h,hc,hbound⟩ := select n hn x hx
  refine ⟨h, coarse_scale hd hn hc, hbound.trans hT', coarse_cover hl hn hx hc, ?_⟩
  intro i
  obtain ⟨w,wi,hw,near,range,far⟩ := smooth n hn x hx h hc i
  refine ⟨w,wi, (fun j => (hw j).1), near, fun j hj => (range j hj).trans hL', ?_, ?_⟩
  · exact (coarse_mass hu hL hc (hx.1.1 i) w (fun j => (hw j).2) range).trans
      ((mul_le_mul_of_nonneg_left hbound hM).trans hMT)
  · intro a ha
    exact (sub_le_sub_left ((mul_le_mul_of_nonneg_left hbound hH).trans hHT) _).trans (far a ha)

theorem published_goal_of_analytic
    (analytic : ∀ d : ℕ, 2 ≤ d → ∀ s : ℝ, -2 < s → s < (d:ℝ) →
      ∃ l u : ℝ, 0 < l ∧ 0 ≤ u ∧ Recovery d s l u ∧ Smooth d s l u) :
    PublishedGoal := by
  apply published_goal_of_far
  intro d hd s hs hsd
  obtain ⟨_,_,hl,hu,hrec,hsm⟩ := analytic d hd s hs hsd
  exact far_of_analytic hd hl hu hrec hsm

end PotentialRange
end

noncomputable section
open Finset Filter Topology
namespace PotentialRange
variable {d N : ℕ}

def ray (z v : Point d) (t : ℝ) : Point d :=
  fun j => ((1-dot v v/4*t*t)*z j + t*v j)/(1+dot v v/4*t*t)

def rayField (s h L a : ℝ) (x : Fin N → Point d) (z : Point d) (y : Point d) : ℝ :=
  (∑ j, if chord z (x j) / h ≤ 32*L then 0
    else kernel s (chord y (x j) / h)) - a

def budget (s h L : ℝ) (d N : ℕ) (o z : Point d) : ℝ :=
  (N:ℝ)*h^d + penalty s (L + chord o z / h)

def RayInterpolate (m : ℕ) : Prop :=
  ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < C ∧
    ∀ (g : ℝ → ℝ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
      (∀ t ∈ Set.Icc (0:ℝ) 1, ContDiffAt ℝ m g t) →
      (∀ t ∈ Set.Icc (0:ℝ) 1, |g t| ≤ A) →
      (∀ t ∈ Set.Icc (0:ℝ) 1, |iteratedDeriv m g t| ≤ B) →
      (∀ t ∈ Set.Icc (0:ℝ) ε, |g t - g 0| ≤ A/16 + C*B) ∧
        (∀ t ∈ Set.Icc (0:ℝ) 1, |g t - g 0| ≤ C*(A+B)*t) ∧
        |deriv (deriv g) 0| ≤ C*(A+B)

def RayKernel (d : ℕ) (s : ℝ) (m : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (h L : ℝ) (z v w : Point d), 0 < h → 1 ≤ L →
      sphere z → dot z v = 0 → dot v v ≤ 1 → sphere w →
      32*L < chord z w / h →
      ∀ t ∈ Set.Icc (0:ℝ) 1,
        let f := fun r : ℝ => kernel s (chord (ray z v (h*(L*r))) w / h)
        ContDiffAt ℝ m f t ∧
          |iteratedDeriv m f t| ≤ C * L^m * (chord z w / h)^(-s-(m:ℝ))

def ShellBound (d : ℕ) (u q : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ {N : ℕ} {l h L : ℝ} {x : Fin N → Point d}, 1 ≤ L → Coarse x l u h →
      ∀ z : Point d, sphere z →
        (∑ j, if chord z (x j) / h ≤ 32*L then 0
          else (chord z (x j) / h)^(-q)) ≤ C*((N:ℝ)*h^d)

def CapTransport (d : ℕ) (s l u : ℝ) : Prop :=
  ∃ h₀ L C : ℝ, 0 < h₀ ∧ 1 ≤ L ∧ 0 < C ∧
    ∀ {N : ℕ} {x : Fin N → Point d} {h : ℝ} {o : Point d} {a : ℝ},
      2 ≤ N → best s x → Coarse x l u h → h ≤ h₀ → sphere o → Anchor s h x o a →
      ∀ z, sphere z →
        |rayField s h L a x z z| ≤ C * budget s h L d N o z ∧
        ∀ y, sphere y → chord z y / h ≤ 1 →
          |rayField s h L a x z y - rayField s h L a x z z| ≤
            C * budget s h L d N o z * (chord z y / h)

end PotentialRange
end

noncomputable section
open Finset Filter Topology
namespace PotentialRange

def GlobalEstimate (d : ℕ) (s l u : ℝ) : Prop :=
  ∃ h₀ L C : ℝ, 0 < h₀ ∧ 1 ≤ L ∧ 0 < C ∧
    ∀ {N : ℕ} {x : Fin N → Point d} {h : ℝ} {o : Point d} {a : ℝ},
      2 ≤ N → best s x → Coarse x l u h → h ≤ h₀ → sphere o → Anchor s h x o a →
      ∀ z, sphere z →
        |rayField s h L a x z z| ≤ C * budget s h L d N o z ∧
        (∀ y, sphere y → chord z y / h ≤ 1 →
          |rayField s h L a x z y - rayField s h L a x z z| ≤
            C * budget s h L d N o z * (chord z y / h)) ∧
        (∀ v : Point d, dot z v = 0 → dot v v ≤ 1 →
          |deriv (deriv (fun t : ℝ => rayField s h L a x z (ray z v (h*(L*t))))) 0| ≤
            C * budget s h L d N o z)

end PotentialRange
end

noncomputable section
open Finset Filter Topology
namespace PotentialRange
variable {d N : ℕ}

def smoothField (s h : ℝ) (x : Fin N → Point d) (η : Fin N → ℝ) (a : ℝ) (z : Point d) : ℝ :=
  (∑ j, (1 - η j) * kernel s (chord z (x j) / h)) - a

def CenteredEstimate (d : ℕ) (s l u : ℝ) : Prop :=
  ∃ h₀ L C : ℝ, 0 < h₀ ∧ 1 ≤ L ∧ 0 ≤ C ∧
    ∀ N : ℕ, 2 ≤ N → ∀ x : Fin N → Point d, best s x →
    ∀ h, Coarse x l u h → h ≤ h₀ → ∀ i : Fin N,
      ∃ η : Fin N → ℝ, (∀ j, 0 ≤ η j ∧ η j ≤ 1) ∧
        (∀ j, chord (x i) (x j)/h ≤ 1 → η j = 1) ∧
        (∀ j, η j ≠ 0 → chord (x i) (x j)/h ≤ L) ∧
        ∀ a, Anchor s h x (x i) a →
          (0 ≤ s → |smoothField s h x η a (x i)| ≤ C*((N:ℝ)*h^d)) ∧
          (s < 0 → ∀ k : Fin (d+1),
            |deriv (deriv (fun t : ℝ => smoothField s h x η a (travel (x i) k (h*t)))) 0|
              ≤ C*((N:ℝ)*h^d))

end PotentialRange
end

noncomputable section
open Finset Filter Topology
namespace PotentialRange

variable {d N : ℕ}

private theorem smooth_rescale_jet {f : ℝ → ℝ} {a b c : ℝ} (hf : Jet f a b c) (h : ℝ) :
    Jet (fun t => f (h*t)) a (b*h) (c*h^2) := by
  obtain ⟨hf0, D, hD0, hD, hd⟩ := hf
  have hs (t : ℝ) : HasDerivAt (fun v : ℝ => h*v) h t := by
    simpa using (hasDerivAt_id' t).const_mul h
  refine ⟨by simpa using hf0, fun t => D (h*t)*h, by simp [hD0], ?_, ?_⟩
  · have hD' : HasDerivAt D c (h*0) := by simpa using hD
    simpa only [Function.comp_def, pow_two, mul_assoc] using
      (hD'.comp 0 (hs 0)).mul_const h
  · have ht : Tendsto (fun v : ℝ => h*v) (𝓝 0) (𝓝 0) := by
      simpa using (hs 0).continuousAt.tendsto
    filter_upwards [ht.eventually hd] with t hd'
    exact hd'.comp t (hs t)

private theorem smooth_jet_second {f : ℝ → ℝ} {a b c : ℝ} (hf : Jet f a b c) :
    deriv (deriv f) 0 = c := by
  obtain ⟨_, D, _, hD, hd⟩ := hf
  have he : deriv f =ᶠ[𝓝 0] D := hd.mono fun _ h => h.deriv
  exact he.deriv_eq.trans hD.deriv

/-- The signed trace at a particle, computed using all projected axes.
The cutoff at the particle is one, so no derivative of a self term is taken. -/
theorem smooth_trace_identity {s h : ℝ} {x : Fin N → Point d} {i : Fin N}
    {η : Fin N → ℝ} (hd : 2 ≤ d) (hs : -2 < s) (hneg : s < 0)
    (hb : best s x) (hh : 0 < h) (hi : η i = 1) (a : ℝ) :
    (∑ k : Fin (d+1),
      deriv (deriv (fun t : ℝ => smoothField s h x η a (travel (x i) k (h*t)))) 0)
        = -(∑ j, (1 - η j) * traceTerm s h x i j) := by
  let q (j : Fin N) := -(1-η j) / h^(-s)
  let A (j : Fin N) := q j * ((chord (x i) (x j)^2)^((-s)/2))
  let B (k : Fin (d+1)) (j : Fin N) := q j * (speed (-s) (x i) (x j) k * h)
  let C (k : Fin (d+1)) (j : Fin N) := q j * (bend (-s) (x i) (x j) k * h^2)
  have hder (k : Fin (d+1)) :
      deriv (deriv (fun t : ℝ => smoothField s h x η a (travel (x i) k (h*t)))) 0 =
        ∑ j, C k j := by
    let F (j : Fin N) (t : ℝ) :=
      (1 - η j) * kernel s (chord (travel (x i) k (h*t)) (x j) / h)
    have hj (j : Fin N) : Jet (F j) (A j) (B k j) (C k j) := by
      by_cases hij : i = j
      · subst j
        simpa [F, A, B, C, q, hi] using jet_const 0
      have hF : F j = fun t : ℝ => q j * chord (travel (x i) k (h*t)) (x j)^(-s) := by
        funext t
        simp only [F, q, kernel, ite_eq_right hneg.not_gt, ite_eq_right hneg.ne,
          Real.div_rpow (chord_nn _ _) hh.le]
        ring
      rw [hF]
      have hp := jet_power (hb.1.1 i) (hb.1.1 j)
        ((minimizer_injective hd hs hb).ne hij) (-s) k
      simpa only [A, B, C, zero_mul, zero_add, add_zero] using
        (jet_const (q j)).mul (smooth_rescale_jet hp h)
    have hsum := (jet_sum F A (B k) (C k) hj univ).add (jet_const (-a))
    simpa only [smoothField, F, sub_eq_add_neg, add_zero] using smooth_jet_second hsum
  simp_rw [hder]
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst j
    simp [C, q, hi]
  have hp := neg_pos.mpr hneg
  have hscale : influence d s h (chord (x i) (x j)/h) =
      h^2 / h^(-s) * influence d s 1 (chord (x i) (x j)) := by
    simpa only [neg_neg] using scale_influence d hp hh (chord_nn (x i) (x j))
  unfold C
  rw [← mul_sum, ← sum_mul, sum_bend (hb.1.1 i) (hb.1.1 j)
    ((minimizer_injective hd hs hb).ne hij) hp]
  simp only [neg_neg, traceTerm, ite_eq_right hij, hscale, q]
  ring

private theorem smooth_value_identity {s h : ℝ} {x : Fin N → Point d}
    {η : Fin N → ℝ} {i : Fin N} (hs : 0 ≤ s) (hi : η i = 1) (a : ℝ) :
    smoothField s h x η a (x i) = (∑ j, (1 - η j) * traceTerm s h x i j) - a := by
  unfold smoothField
  congr 1
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst j
    simp [hi]
  rcases hs.eq_or_lt with h | h
  · subst s
    simp [traceTerm, influence, coefficient, correction, barrier, kernel, hij]
  · simp [traceTerm, influence, coefficient, correction, barrier, kernel, hij, h, h.ne', h.not_gt]

/-- Uniform upper bound for the anchor from one simultaneous average over
all sources. The estimate does not depend on the sign of the anchor. -/
theorem smooth_anchor_upper {s h a C : ℝ} {x : Fin N → Point d} {i : Fin N}
    (hs : 0 ≤ s) (hn : 2 ≤ N) (hh : 0 < h) (ha : Anchor s h x (x i) a)
    (havg : ∃ y : Point d, sphere y ∧ chord (x i) y ≤ h ∧ (∀ j, y ≠ x j) ∧
      total s h x y ≤ C * (N : ℝ)) :
    a ≤ (C + 1) * (N : ℝ) := by
  obtain ⟨y, hy, hd, hfree, hsum⟩ := havg
  have hp : penalty s (chord (x i) y/h) ≤ 1 := by
    rcases hs.eq_or_lt with he | he
    · subst s
      simpa [penalty] using (div_le_one hh).mpr hd
    · simp [penalty, he]
  have hn' : (2 : ℝ) ≤ N := by exact_mod_cast hn
  linarith only [hsum, hp, ha.2 y hy (fun _ => hfree), hn']

theorem smooth_of_centered {s l u : ℝ} (hd : 2 ≤ d) (hs : -2 < s)
    (hsd : s < (d:ℝ)) (hcenter : CenteredEstimate d s l u) :
    Smooth d s l u := by
  obtain ⟨h₀, L, C, hh₀, hL, hC, hc⟩ := hcenter
  have big : ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 2 ≤ n → ∀ x : Fin n → Point d,
      best s x → ∀ h, Coarse x l u h → h₀ ≤ h → ∀ i : Fin n, ∀ a,
      Anchor s h x (x i) a → (if s < 0 then 0 else a) ≤ D * ((n:ℝ)*h^d) := by
    rcases lt_or_ge s 0 with hneg | hpos
    · refine ⟨0, le_rfl, ?_⟩
      intro n hn x hb h hco hlarge i a ha
      simp [hneg]
    obtain ⟨D, hD, hbound⟩ := near_average hpos hsd
    refine ⟨(D+1)/h₀^d, by positivity, ?_⟩
    intro n hn x hb h hco hlarge i a ha
    rw [ite_eq_right (not_lt.mpr hpos)]
    obtain ⟨y, hy, hclose, hf, ht⟩ := hbound hco.1 hco.2.1 (x i) (hb.1.1 i) x hb.1.1 univ
    have ht' : total s h x y ≤ D * (n:ℝ) := by simpa [total] using ht
    refine (smooth_anchor_upper hpos hn hco.1 ha ⟨y, hy, hclose, hf, ht'⟩).trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < h₀^d)]
    calc
      _ ≤ (D+1) * (n:ℝ) * h^d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh₀.le hlarge d) (by positivity)
      _ = _ := mul_assoc _ _ _
  obtain ⟨D, hD, hbnd⟩ := big
  let H := max (((d:ℝ)+1)*C) D
  have hH : 0 ≤ H := hD.trans (le_max_right _ _)
  refine ⟨max L (2/h₀), H, hL.trans (le_max_left _ _), hH, ?_⟩
  intro n hn x hb h hco i
  have hh := hco.1
  have hK : 0 ≤ (n:ℝ)*h^d := by positivity
  rcases le_or_gt h h₀ with hsmall | hlarge
  · obtain ⟨η, hη, hone, hrange, hest⟩ := hc n hn x hb h hco hsmall i
    have hi := hone i (by simp [chord_self])
    let w (j : Fin n) : ℝ := if i = j then 0 else η j
    refine ⟨w, by simp [w], ?_, ?_, ?_, ?_⟩
    · intro j
      by_cases he : i = j
      · simp [w, he]
      · simpa [w, he] using hη j
    · intro j hj hr
      simpa [w, hj] using hone j hr
    · intro j hj
      have hnz : η j ≠ 0 := by
        intro hz
        exact hj (by simp [w, hz])
      exact (hrange j hnz).trans (le_max_left _ _)
    intro a ha
    have hsum : (∑ j, (1 - w j) * traceTerm s h x i j) =
        ∑ j, (1 - η j) * traceTerm s h x i j := by
      refine sum_congr rfl fun j _ => ?_
      by_cases he : i = j
      · subst j
        simp [traceTerm]
      · simp [w, he]
    rw [hsum]
    have hHC : ((d:ℝ)+1)*C ≤ H := le_max_left _ _
    rcases lt_or_ge s 0 with hneg | hpos
    · rw [ite_eq_left hneg]
      have ht := sum_le_sum (s := univ) fun k _ =>
        (abs_le.mp ((hest a ha).2 hneg k)).2
      rw [smooth_trace_identity hd hs hneg hb hh hi a] at ht
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one] at ht
      linarith only [ht, mul_le_mul_of_nonneg_right hHC hK]
    · rw [ite_eq_right (not_lt.mpr hpos)]
      have ht := (abs_le.mp ((hest a ha).1 hpos)).1
      rw [smooth_value_identity hpos hi a] at ht
      have hCH : C ≤ H := (le_mul_of_one_le_left hC (by simp : (1:ℝ) ≤ (d:ℝ)+1)).trans hHC
      linarith only [ht, mul_le_mul_of_nonneg_right hCH hK]
  · let w (j : Fin n) : ℝ := if i = j then 0 else 1
    refine ⟨w, by simp [w], ?_, ?_, ?_, ?_⟩
    · intro j
      by_cases he : i = j <;> simp [w, he]
    · intro j hj _
      simp [w, hj]
    · intro j _
      refine le_trans ?_ (le_max_right L (2/h₀))
      exact div_le_div₀ (by norm_num) (chord_upper (hb.1.1 i) (hb.1.1 j)) hh₀ hlarge.le
    intro a ha
    have hzero : (∑ j, (1-w j) * traceTerm s h x i j) = 0 := by
      refine sum_eq_zero fun j _ => ?_
      by_cases he : i = j <;> simp [w, traceTerm, he]
    rw [hzero, sub_nonpos]
    exact (hbnd n hn x hb h hco hlarge.le i a ha).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hK)

end PotentialRange
end

noncomputable section
open Finset Filter Topology
namespace PotentialRange

variable {d N : ℕ}

private theorem smooth_column {x : Point d} {L : ℝ} (hx : sphere x)
    (hL : 1 ≤ L) (k : Fin (d+1)) :
    ∃ v : Point d, dot x v = 0 ∧ dot v v ≤ 1 ∧
      ∀ h t : ℝ, ray x v (h*(L*t)) = travel x k (h*t) := by
  let v : Point d := fun j => column x k j / L
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hz : dot x v = 0 := by
    have he : dot x v = dot x (column x k) / L := by
      simp only [dot, v, ← mul_div_assoc, ← sum_div]
    rw [he, dot_swap, dot_column, dot_one hx]
    simp
  have hmass : dot v v = mass x k / L^2 := by
    rw [← column_mass hx k]
    simp only [dot, v, div_mul_div_comm, ← sum_div, pow_two]
  have hunit : dot v v ≤ 1 := by
    rw [hmass, div_le_one (by positivity : 0 < L^2)]
    exact (sub_le_self 1 (sq_nonneg (x k))).trans (one_le_pow₀ hL)
  refine ⟨v, hz, hunit, ?_⟩
  intro h t
  have hm : dot v v/4*(h*(L*t))*(h*(L*t)) = mass x k/4*(h*t)*(h*t) := by
    rw [hmass]
    field_simp
  funext j
  have hv : h*(L*t)*v j = h*t*column x k j := by
    unfold v
    field_simp
  simp only [ray, travel, hm, hv]

private theorem smooth_budget {s l u h L : ℝ} {x : Fin N → Point d}
    (hc : Coarse x l u h) (hL : 1 ≤ L) (z : Point d) :
    budget s h L d N z z ≤ (1 + penalty s L) * ((N:ℝ)*h^d) := by
  have hLp : 0 ≤ L := zero_le_one.trans hL
  have hp : 0 ≤ penalty s L := by
    unfold penalty
    split_ifs <;> positivity
  simp only [budget, chord_self, zero_div, add_zero]
  rw [add_mul, one_mul]
  exact add_le_add le_rfl (le_mul_of_one_le_right hp hc.2.2.1)

/-- Specialize the global field estimate to a particle and all projected axes. -/
theorem centered_of_global {s l u : ℝ} (hg : GlobalEstimate d s l u) :
    CenteredEstimate d s l u := by
  obtain ⟨h₀, L, C, hh₀, hL, hC, hf⟩ := hg
  have hLp : 0 ≤ L := zero_le_one.trans hL
  have hp : 0 ≤ penalty s L := by
    unfold penalty
    split_ifs <;> positivity
  have hL' : 1 ≤ 32 * L := by linarith
  refine ⟨h₀, 32*L, C*(1+penalty s L), hh₀, hL', by positivity, ?_⟩
  intro n hn x hb h hc hsmall i
  let η (j : Fin n) : ℝ := if chord (x i) (x j)/h ≤ 32*L then 1 else 0
  refine ⟨η, ?_, ?_, ?_, ?_⟩
  · intro j
    unfold η
    split <;> simp
  · intro j hj
    exact ite_eq_left (hj.trans hL')
  · intro j hj
    by_contra hnot
    exact hj (ite_eq_right hnot)
  intro a ha
  have he : smoothField s h x η a = rayField s h L a x (x i) := by
    funext y
    unfold smoothField rayField
    congr 1
    refine sum_congr rfl fun j _ => ?_
    unfold η
    split <;> simp
  have hmain := hf hn hb hc hsmall (hb.1.1 i) ha (x i) (hb.1.1 i)
  have hbound : C * budget s h L d n (x i) (x i) ≤
      C * (1 + penalty s L) * ((n:ℝ)*h^d) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (smooth_budget hc hL (x i)) hC.le
  rw [he]
  constructor
  · intro _
    exact hmain.1.trans hbound
  intro _ k
  obtain ⟨v, hv, hu, heq⟩ := smooth_column (hb.1.1 i) hL k
  simpa only [heq] using (hmain.2.2 v hv hu).trans hbound

end PotentialRange
end
