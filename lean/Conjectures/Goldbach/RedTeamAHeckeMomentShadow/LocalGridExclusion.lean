import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalDigitRecovery
-- SPDX-License-Identifier: Apache-2.0

section
/-! A scalar grid with exact integer shifts, and the far graph motion. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
noncomputable section

open Transport Transport.Cube
variable {q : ℕ} [NeZero q] {r M b H s : ℕ}
variable {I Y Z ι : Type} [Fintype I] [Fintype Y] [Fintype Z] [Fintype ι]
  {P : I × Y → Panel q r M b} {δ S vel : ℝ} {k : ℕ}
  {g : Bip I (Fin 2) Y Z δ} (hs : s+H=M) (hk : 0 < k)

def grid (hk : 0 < k) : Grid ℝ Unit :=
  ⟨(ContinuousLinearEquiv.funUnique Unit ℝ ℝ).symm,k,hk⟩

lemma lip : (grid hk).lip ≤ 4*k := by
  have he : ‖(grid hk).e.toContinuousLinearMap‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound (grid hk).e.toContinuousLinearMap (by norm_num) ?_
    intro x
    rw [one_mul,pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    exact le_rfl
  rw [Grid.lip,Fintype.card_unit,Nat.cast_one,one_mul]
  exact mul_le_of_le_one_right (by positivity) he

lemma corner (p : Unit → UnitAddCircle) (x : ℝ) :
    |(grid hk).corner p x - x| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  apply ((grid hk).corner_close p x).trans
  refine ContinuousLinearMap.opNorm_le_bound (grid hk).e.symm.toContinuousLinearMap (by norm_num) ?_
  intro f
  rw [one_mul]
  exact norm_le_pi_norm f ()

def schedule (P : I × Y → Panel q r M b) (hs : s+H=M) (hk : 0 < k) (S : ℝ) :
    Schedule ℝ Unit (I × Y) (Obs (Sheet q r M)) (Front q r M) ℤ where
  grid := grid hk
  stamp x := ⌊x*S⌋
  token y L J := (P y).observe hs L J 0

structure Orbit (g : Bip I (Fin 2) Y Z δ) (P : I × Y → Panel q r M b) (ι : Type)
    [Fintype ι] (S vel : ℝ) where
  time : Z → ι
  per : ι → I × Y → ℤ
  speed : Z → ℝ
  row : Z → Front q r M
  scale : 1 ≤ S
  nn : 0 ≤ vel
  sum : ∀ y, ∑ i, |(per i y:ℝ)| ≤ S
  bound : ∀ z y, |speed z * (per (time z) y:ℝ)| ≤ vel*S
  congr : ∀ z y, 0 < g.f y (0,z) → (per (time z) y:W q M) = row z ⬝ᵥ (P y).col

namespace Orbit
variable (F : Orbit g P ι S vel)

include F in
omit [NeZero q] [Fintype I] in
lemma positive : 0 < S := lt_of_lt_of_le zero_lt_one F.scale

def signal (a : ι) (y : I × Y) := (F.per a y:ℝ)/S

def wave (z : Z) (y : I × Y) := F.speed z * (F.per (F.time z) y:ℝ)

def flight (F : Orbit g P ι S vel) (hs : s+H=M) (hk : 0 < k) :
    Drift.Flight g (schedule P hs hk S) ι vel where
  W := F.signal
  ω z y := F.wave z y / S
  nn := F.nn
  bound z y := by
    rw [Real.norm_eq_abs,abs_div,abs_of_pos F.positive,div_le_iff₀ F.positive]
    exact F.bound z y
  period z := by
    refine ⟨F.time z,F.speed z,-F.row z,slide (fun v => -(F.row z ⬝ᵥ v)),?_,?_⟩
    · funext y
      rw [Pi.smul_apply,smul_eq_mul,signal,wave,mul_div_assoc]
    intro y hy L j
    change (P y).observe hs (L + -F.row z) ⌊(j + F.signal (F.time z) y)*S⌋ 0 = _
    rw [add_mul,signal,div_mul_cancel₀ _ F.positive.ne',Int.floor_add_intCast]
    exact (P y).period hs L _ _ _ (F.congr z y hy)

omit [NeZero q] in
lemma short (t : ι → UnitAddCircle) (y : I × Y) :
    |theta F.signal t y| ≤ 1 := by
  rw [theta,Finset.sum_apply]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  have eq : (∑ i, |F.signal i y|) ≤ 1 := by
    simp only [signal,abs_div,abs_of_pos F.positive,← Finset.sum_div]
    exact (div_le_one F.positive).mpr (F.sum y)
  refine le_trans (Finset.sum_le_sum ?_) eq
  intro i _
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (rep_mem _).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (rep_mem _).2.le

def push (y : I × Y) := ∑ z, g.f y (0,z) * F.wave z y

omit [Fintype I] in
lemma weighted (y : I × Y) : (F.flight hs hk).weighted y * S = F.push y := by
  rw [Drift.Flight.weighted,Finset.sum_mul,push]
  refine Finset.sum_congr rfl fun z _ => ?_
  change g.f y (0,z) * (F.wave z y/S)*S = _
  rw [mul_assoc,div_mul_cancel₀ _ F.positive.ne']

end Orbit

end
end HeckeResearch.Readings.Word
end

section
/-! Sufficient conditions for the archimedean shift to induce the right integral shear. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
noncomputable section

open Transport Transport.Cube
variable {q : ℕ} [NeZero q] {r M b H s : ℕ}
variable {Y Z Z' ι : Type} [Fintype Y] [Fintype Z] [Fintype Z'] [Fintype ι]
  {I : Type} [Fintype I] {a l D k : ℕ} {V ε η d δ S vel : ℝ}
  {g : Bip (Fin (r+1)) (Fin r) Y Z d} {g' : Bip (Fin (r+1)) (Fin 2) Y Z' δ}
  {P : Fin (r+1) × Y → Panel q r M b} {u : Fin (r+1) × Y → W q M}
  {T : Fin (r+1) × Y → ℝ}

def Guard (q s b : ℕ) (S : ℝ) : Prop :=
  8*S*(q:ℝ)^b ≤ (q:ℝ)^s

omit [NeZero q] in
lemma short_int (hg : Guard q s b S) (_hS : 0 ≤ S)
    {J : ℤ} (hJ : |(J:ℝ)| ≤ 8*S) : J.natAbs*q^b ≤ q^s := by
  have h₁ : (J.natAbs:ℝ)*(q:ℝ)^b ≤ (q:ℝ)^s := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    exact (mul_le_mul_of_nonneg_right hJ (by positivity)).trans hg
  exact_mod_cast h₁

structure Landing (g : Bip (Fin (r+1)) (Fin r) Y Z d)
    (u : Fin (r+1) × Y → W q M) (a s b : ℕ) (S : ℝ)
    (T : Fin (r+1) × Y → ℝ) where
  j : Fin r
  w : Z → ℕ
  zeta : Z → W q M
  wrap : ∀ y, (|T y|+4*S)*(q:ℝ)^b*(q:ℝ)^a ≤ (q:ℝ)^M
  local_edge : ∀ y z, 0 < g.f y (j,z) →
    0 < w z ∧ w z ≤ q^M ∧ q^s*q^a ≤ w z ∧
      ∃ c : ℕ, u y = c*zeta z ∧ |T y - w z * (c:ℝ)| ≤ 4*S

variable (E : Landing g u a s b S T)
include E in
lemma land (hs : s+H=M) (hS : 1 ≤ S) (hv : Tolerance q a V ε)
    (hg : Guard q s b S)
    (L : Fin (r+1) × Y → Front q r M) (J : Fin (r+1) × Y → ℤ)
    (hJ : ∀ y, |(J y:ℝ) - T y| ≤ 4*S) :
    Shear (g := g) V ε E.j (fun y => (P y).observe hs (L y) (J y) 0)
      (fun y => (P y).observe hs (L y) (J y) (u y)) := by
  intro z
  refine ⟨shear (E.w z) (E.zeta z),?_⟩
  intro y hy
  obtain ⟨h₁,h₂,h₃,c,hu,h₄⟩ := E.local_edge y z hy
  dsimp only
  rw [hu]
  refine (P y).shear_near hs _ _ hv ⟨h₁,h₂,h₃,?_,?_⟩ (E.zeta z)
  · have hb : ((J y).natAbs:ℝ) ≤ |T y| + 4*S := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,add_comm]
      rw [show (J y:ℝ) = ((J y:ℝ) - T y) + T y from (sub_add_cancel ..).symm]
      exact (abs_add_le ..).trans (add_le_add (hJ y) le_rfl)
    have h : ((J y).natAbs:ℝ)*(q:ℝ)^b*(q:ℝ)^a ≤ (q:ℝ)^M :=
      le_trans (by gcongr) (E.wrap y)
    exact_mod_cast h
  apply short_int hg (by linarith)
  push_cast
  apply (abs_sub_le _ (T y) _).trans
  linarith only [hJ y,h₄]

def value (hk : 0 < k) (S : ℝ) (p : Unit → UnitAddCircle) (x : ℝ) : ℤ :=
  ⌊(grid hk).corner p x * S⌋

lemma value_close (hk : 0 < k) (hS : 1 ≤ S) (p : Unit → UnitAddCircle) (x t : ℝ)
    (ht : |t| ≤ 1) : |(value hk S p (x+t):ℝ) - x*S| ≤ 3*S := by
  let y := (grid hk).corner p (x+t)
  have he : |y-x| ≤ 2 := (abs_sub_le y (x+t) x).trans
    (by rw [add_sub_cancel_left]; linarith only [corner hk p (x+t),ht])
  have hf := mul_le_mul_of_nonneg_right he (by linarith : 0 ≤ S)
  rw [← abs_of_nonneg (by linarith : 0 ≤ S),← abs_mul,abs_of_nonneg (by linarith : 0 ≤ S)] at hf
  unfold value
  rw [abs_le]
  dsimp only [y] at *
  constructor <;> linarith only [hS,abs_le.mp hf, Int.floor_le ((grid hk).corner p (x+t) * S),
    Int.lt_floor_add_one ((grid hk).corner p (x+t) * S)]

end
end HeckeResearch.Readings.Word
end

section
/-! From a near decoder and a far approximate response to a joint passage certificate. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
noncomputable section

open Transport Transport.Cube
variable {q : ℕ} [NeZero q] {r M b H s : ℕ}
variable {Y Z Z' ι : Type} [Fintype Y] [Fintype Z] [Fintype Z'] [Fintype ι]
  {I : Type} [Fintype I] {a l D k : ℕ} {V ε η d δ S vel : ℝ}
  {g : Bip (Fin (r+1)) (Fin r) Y Z d} {g' : Bip (Fin (r+1)) (Fin 2) Y Z' δ}
  {P : Fin (r+1) × Y → Panel q r M b} {u : Fin (r+1) × Y → W q M}
  {T : Fin (r+1) × Y → ℝ}

structure Target (F : Orbit g' P ι S vel) (T : Fin (r+1) × Y → ℝ) (η : ℝ) : Prop where
  close : ∃ U, Drift.Small g' η U ∧ ∀ y ∉ U, |F.push y - T y| ≤ S

structure Window (q s b M H a l : ℕ) (S V ε : ℝ) : Prop where
  ha : a ≤ s
  ha' : a ≤ H
  hl : l ≤ M
  hb : b ≤ M
  hv : Tolerance q a V ε
  hg : Guard q s b S

variable (E : Landing g u a s b S T) (F : Orbit g' P ι S vel)
  (R : Reader P u D) (A : Entry g P a l) (ht : Target F T η)
  (hs : s+H=M) (hk : 0 < k) (Wn : Window q s b M H a l S V ε)

include E R A ht Wn in
lemma passage :
    Drift.Passage q (count r M (H+a)) (b+a) (r*l+2*a) (count r M H) b V ε η g
      (F.flight hs hk) := by
  have hS := F.scale
  constructor
  · exact Int.measurable_floor.comp (measurable_id.mul_const S)
  · intro t p
    let J (y) := value hk S (p.1 y) ((0 + theta F.signal t) y)
    refine enter P hs A p.2 J Wn.ha Wn.ha' Wn.hl Wn.hb Wn.hv ?_
    intro y
    apply short_int Wn.hg F.positive.le
    have hc := value_close hk hS (p.1 y) 0 _ (F.short t y)
    simp only [zero_add,zero_mul,sub_zero] at hc
    simp only [J,zero_add]
    linarith only [hS,hc]
  obtain ⟨U,hU,hclose⟩ := ht.close
  refine ⟨U,hU,?_⟩
  intro t p
  let J (y) := if y ∈ U then ⌊T y⌋ else
    value hk S (p.1 y) (((F.flight hs hk).weighted + theta F.signal t) y)
  have hJ y : |(J y:ℝ) - T y| ≤ 4*S := by
    unfold J
    split
    · rw [abs_le]
      constructor <;> linarith only [hS,Int.lt_floor_add_one (T y),Int.floor_le (T y)]
    next hy =>
      have hc := value_close hk hS (p.1 y) ((F.flight hs hk).weighted y) _ (F.short t y)
      rw [F.weighted] at hc
      exact (abs_sub_le _ (F.push y) _).trans ((add_le_add hc (hclose y hy)).trans_eq (by ring))
  refine ⟨_,_,E.j,?_,land (P := P) E hs hS Wn.hv Wn.hg p.2 J hJ,R.finish hs p.2 J⟩
  intro y hy
  dsimp only [J]
  rw [ite_eq_right hy]
  rfl

end
end HeckeResearch.Readings.Word
end

section
/-! The finite energy constraint for a pair of compatible prime graphs. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
noncomputable section

open Transport Transport.Cube
variable {q : ℕ} [NeZero q] {r M b H s : ℕ}
variable {Y Z Z' ι : Type} [Fintype Y] [Fintype Z] [Fintype Z'] [Fintype ι]
  {I : Type} [Fintype I] {a l D k : ℕ} {V ε η d δ S vel : ℝ}
  {g : Bip (Fin (r+1)) (Fin r) Y Z d} {g' : Bip (Fin (r+1)) (Fin 2) Y Z' δ}
  {P : Fin (r+1) × Y → Panel q r M b} {u : Fin (r+1) × Y → W q M}
  {T : Fin (r+1) × Y → ℝ}
variable {C h : ℝ}
  (E : Landing g u a s b S T) (F : Orbit g' P ι S vel)
  (R : Reader P u D) (A : Entry g P a (b+l)) (ht : Target F T η)
  (hs : s+H=M)

def cost (r M H b a l : ℕ) (d ε h : ℝ) :=
  Drift.initial r (count r M (H+a)) (b+a) (r*(b+l)+2*a) M (r+2) d ε h -
  Drift.final r (count r M H) b M (r+2) d ε h

def fee (k : ℕ) (δ η h vel : ℝ) := Drift.allowance h δ η (1/(2*k+1)) (4*k) vel

include E R A ht hs in
theorem constraint (hk : 0 < k) (Wn : Window q s b M H a (b+l) S (r+2) ε)
    (hC : Drift.Limit C) (hq : q.Prime) (hM : 2 ≤ M) (hh : 0 < h)
    (hd : d ∈ Set.Ico (0:ℝ) (1/2)) (hδ : δ ∈ Set.Icc (0:ℝ) 1)
    (t : ProfileData C g) (t' : ProfileData C g') (m : ℕ)
    (hw : t'.H = m * t.H) (hsrc : t.P = t'.P) :
    cost r M H b a l d ε h ≤ fee k δ η h vel := by
  have hm : (2:ℝ) ≤ M := by exact_mod_cast hM
  have hm' : (0:ℝ) < M := by linarith only [hm]
  have hlog : 1 ≤ Real.log q * (M:ℝ) := by
    have h₂ := Real.log_two_gt_d9
    apply le_trans _ (mul_le_mul (Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (by exact_mod_cast hq.two_le : (2:ℝ) ≤ q)) hm (by norm_num) (by
        exact Real.log_nonneg (by exact_mod_cast hq.one_lt.le)))
    linarith
  have hv : (count r M M:ℝ)/M ≤ (r+2:ℝ) := by
    rw [div_le_iff₀ hm',count]
    push_cast
    exact le_of_eq (by ring)
  refine (hC (passage E F R A ht hs hk Wn) hh hd hδ Wn.hv.nonneg hm' hlog hq card_page hv
    t t' m hw hsrc).trans ?_
  change Drift.allowance h δ η (grid hk).deficit (grid hk).lip vel ≤ _
  unfold fee Drift.allowance
  simp only [Grid.deficit,grid,Fintype.card_unit,Nat.cast_one]
  have h₁ := hδ.1
  have h₂ := F.nn
  gcongr
  exact lip hk

end
end HeckeResearch.Readings.Word
end

section
/-! The ideal energy gap is controlled by a single digit inequality. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
noncomputable section

namespace Error
variable {r M H a b l : ℕ} {d δ η h ε V vel e : ℝ}

def room (r b a l : ℕ) : Prop := r*l + a*(r*r+1) < b

def start (r M H b a l : ℕ) :=
  Trial.lower r (count r M (H+a)) (b+a) (r*(b+l)+2*a) M

def stop (r M H b : ℕ) :=
  Trial.lastBound r (count r M H) b M

lemma diff (hm : 0 < M) :
    start r M H b a l - stop r M H b =
    ((b:ℝ) - (r*l:ℕ) - (a*(r*r+1):ℕ)) / ((M:ℝ)*(r+1:ℝ)^2) := by
  have hM : (0:ℝ) < M := by exact_mod_cast hm
  unfold start stop Trial.lower Trial.lastBound count
  push_cast
  field_simp
  ring

lemma gap {B : ℝ} (hm : 0 < M) (hr : room r b a l)
    (hM : (M:ℝ) ≤ B) (hV : (r:ℝ)+2 ≤ B) :
    1/B^3 ≤ start r M H b a l - stop r M H b := by
  have hn : (0:ℝ) < M := by exact_mod_cast hm
  have hv : (r:ℝ)+1 ≤ B := by linarith only [hV]
  rw [diff hm]
  have hB := hn.trans_le hM
  have he : 1 ≤ (b:ℝ) - (r*l:ℕ) - (a*(r*r+1):ℕ) := by
    rw [le_sub_iff_add_le,le_sub_iff_add_le]
    exact_mod_cast (show 1 + a*(r*r+1) + r*l ≤ b by unfold room at hr;omega)
  apply div_le_div₀ (zero_le_one.trans he) he (by positivity)
  rw [show B^3 = B*B^2 by ring]
  gcongr

lemma stop_le (hm : 0 < M) (hs : H ≤ M) :
    stop r M H b ≤ (r:ℝ)+2 := by
  have hn : (0:ℝ) < M := by exact_mod_cast hm
  have hH : (H:ℝ) ≤ M := by exact_mod_cast hs
  have hb := div_le_self (by positivity : (0:ℝ) ≤ b) (by simp : (1:ℝ) ≤ r+1)
  unfold stop Trial.lastBound count
  rw [div_le_iff₀ hn]
  push_cast
  linarith only [hb,hH,Nat.cast_nonneg (α := ℝ) b]

lemma fac (r : ℕ) : Trial.fac r ≤ 2 := by
  unfold Trial.fac
  rw [div_le_iff₀ (by positivity)]
  linarith

structure Near (V d ε h e : ℝ) : Prop where
  tol : 0 ≤ e
  hd : 0 ≤ d
  small : d ≤ 1
  rank : h^2*d ≤ e
  extra : d*V ≤ e
  clip : tail V h ≤ e
  info : loss V ε ≤ e
  rare : h*√ε ≤ e

variable (N : Near (r+2) d ε h e)

include N in
lemma first :
    start r M H b a l - 332*e ≤
      Drift.initial r (count r M (H+a)) (b+a) (r*(b+l)+2*a) M (r+2) d ε h := by
  have ha : prefixError (r+2) (5*d) h ≤ 51*e := by
    unfold prefixError
    linarith only [N.clip,N.rank]
  have hb : pairError (r+2) d h ε ≤ 31*e := by
    unfold pairError
    linarith only [N.rank,N.info,N.clip,N.extra]
  have hn := (Trial.fpos r).le
  have he := N.tol
  have hf := fac r
  have hf' : Trial.fac r ^ 2 ≤ 2^2 := by gcongr
  have x := mul_le_mul_of_nonneg_left ha (sq_nonneg (Trial.fac r))
  have y := mul_le_mul_of_nonneg_left hb hn
  have z := mul_le_mul_of_nonneg_right hf' he
  have w := mul_le_mul_of_nonneg_right hf he
  unfold start Drift.initial
  linarith only [x,y,z,w,N.rank]

include N in
lemma last (hm : 0 < M) (hs : H ≤ M) :
    Drift.final r (count r M H) b M (r+2) d ε h ≤ stop r M H b + 494*e := by
  have hx : 1 + 5*d ≤ 6 := by linarith only [N.small]
  have hn : 0 ≤ 1 + 5*d := by linarith only [N.hd]
  have hy := (mul_le_mul_of_nonneg_left (stop_le (r := r) (b := b) hm hs) N.hd).trans N.extra
  have hz := (mul_le_mul_of_nonneg_left N.clip hn).trans (mul_le_mul_of_nonneg_right hx N.tol)
  unfold stop at *
  unfold Drift.final
  linarith only [hy,hz,N.rank,N.rare]

end Error

namespace Error
variable {r M H a b l : ℕ} {d δ η h ε V vel e : ℝ}

structure Far (k : ℕ) (δ η h vel e : ℝ) : Prop where
  rank : h^2*δ ≤ e
  mass : h^2*η ≤ e
  corner : h^2*(1/(2*k+1)) ≤ e
  speed : h^2*δ*k*vel ≤ e

lemma far {k : ℕ} (F : Far k δ η h vel e) :
    fee k δ η h vel ≤ 672*e := by
  unfold fee Drift.allowance
  linarith only [F.rank,F.mass,F.corner,F.speed]

theorem separates {k : ℕ} {B : ℝ} (hB : 10000 ≤ B)
    (hm : 0 < M) (hr : room r b a l) (hs : H ≤ M)
    (hM : (M:ℝ) ≤ B) (hV : (r:ℝ)+2 ≤ B)
    (N : Near (r+2) d ε h (1/B^4)) (F : Far k δ η h vel (1/B^4)) :
    fee k δ η h vel < cost r M H b a l d ε h := by
  have h₀ : 0 < B := by linarith only [hB]
  have hi : 1498*(1/B^4) < 1/B^3 := by field_simp;linarith only [hB]
  have hg := gap (H := H) hm hr hM hV
  have h₁ := first (M := M) (H := H) (b := b) (a := a) (l := l) N
  have h₂ := last (b := b) N hm hs
  unfold cost
  linarith only [far F,hi,hg,h₁,h₂]

end Error

end
end HeckeResearch.Readings.Word
end

section
/-! Explicit clipping and precision parameters for a polynomial energy gap. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
noncomputable section

namespace Error
variable {B V d δ η vel : ℝ} {k : ℕ}
structure Scale (B : ℝ) : Prop where
  large : 10000 ≤ B
  moment : Gaussian.cubic 1 ≤ B

namespace Scale
variable (s : Scale B)
include s

lemma one : 1 ≤ B := by linarith only [s.large]
lemma pos : 0 < B := zero_lt_one.trans_le s.one

lemma power {i j : ℕ} (h : i ≤ j) : B^i ≤ B^j := pow_le_pow_right₀ s.one h

lemma inverse (j : ℕ) : 1/B^j ≤ 1 := one_div_le_one_div_of_le (by norm_num)
  (one_le_pow₀ s.one) |>.trans_eq (by norm_num)

lemma gain {i j l : ℕ} (h : i+l ≤ j) :
    B^i*(1/B^j) ≤ 1/B^l := by
  have := s.pos
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact s.power h

lemma rank {d : ℝ} (hd : d ≤ 1/B^48) :
    (B^10)^2*d ≤ 1/B^4 := by
  have := s.pos
  rw [← pow_mul]
  exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans (s.gain (by decide))

lemma root : Real.sqrt (1/B^48) = 1/B^24 := by
  have := s.pos
  rw [show 48 = 24*2 by decide,pow_mul,Real.sqrt_div (by norm_num),Real.sqrt_one,
    Real.sqrt_sq (by positivity)]

lemma rare : B^10*√(1/B^48) ≤ 1/B^4 := by
  rw [s.root]
  exact s.gain (by decide)

lemma clip (hv : V ≤ B) : tail V (B^10) ≤ 1/B^4 := by
  have hp := s.pos
  have hc : Gaussian.cubic V ≤ B^4 := by
    have he : Gaussian.cubic V = Real.sqrt V^3 * Gaussian.cubic 1 := by
      simp [Gaussian.cubic]
    have hr : Real.sqrt V ≤ B := (Real.sqrt_le_iff.mpr
      ⟨hp.le,hv.trans (le_self_pow₀ s.one (by decide))⟩)
    rw [he,show B^4=B^3*B by ring]
    apply mul_le_mul _ s.moment Gaussian.cubic_nonneg (by positivity)
    gcongr
  have h₄ : (4:ℝ) ≤ B := by linarith only [s.large]
  rw [tail,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ B*B^4*B^4 := by have := Gaussian.cubic_nonneg (V := V);gcongr
    _ = B^9 := by ring
    _ ≤ _ := s.power (by decide)

lemma info (hv : V ≤ B) : loss V (1/B^48) ≤ 1/B^4 := by
  have hp := s.pos
  have h₂ : 2 ≤ B := by linarith only [s.large]
  have he : V + 1/B^48 ≤ B^2 := by
    have hx := mul_le_mul_of_nonneg_right h₂ hp.le
    nlinarith only [hx,hv,s.one,s.inverse 48]
  have hv' := Real.sqrt_le_iff.mpr ⟨hp.le,he⟩
  have h₁ : 1/B^48 ≤ 1/B^24 :=
    one_div_le_one_div_of_le (by positivity) (s.power (by decide))
  rw [loss,s.root]
  calc
    _ ≤ 1/B^24 + 1/B^24 * B := by gcongr
    _ ≤ B^2 * (1/B^24) := by
      rw [mul_comm (1/B^24),← one_add_mul]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [h₂]) (by positivity)
    _ ≤ _ := s.gain (by decide)

lemma near (hv : V ≤ B) (hd : 0 ≤ d) (hd' : d ≤ 1/B^48) :
    Near V d (1/B^48) (B^10) (1/B^4) := by
  have hp := s.pos
  refine ⟨by positivity,hd,hd'.trans (s.inverse _),s.rank hd',?_,s.clip hv,s.info hv,s.rare⟩
  apply (mul_le_mul_of_nonneg_left hv hd).trans
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hd' hp.le).trans
    (by simpa only [pow_one] using s.gain (by decide : 1+4 ≤ 48))

lemma far (hk : (k:ℝ) = B^30) (hd : δ ≤ 1/B^48)
    (hm : η ≤ 1/B^48) (hf : δ*vel ≤ 1/B^60) :
    Far k δ η (B^10) vel (1/B^4) := by
  have hp := s.pos
  refine ⟨s.rank hd,s.rank hm,?_,?_⟩
  · rw [hk,← pow_mul]
    have ht : 1/(2*B^30+1) ≤ 1/B^30 :=
      one_div_le_one_div_of_le (by positivity) (by linarith only [show (0:ℝ) ≤ B^30 by positivity])
    exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans (s.gain (by decide))
  rw [hk,show (B^10)^2*δ*B^30*vel = B^50*(δ*vel) by ring]
  exact (mul_le_mul_of_nonneg_left hf (by positivity)).trans (s.gain (by decide))

end Scale
end Error

end
end HeckeResearch.Readings.Word
end

section
/-! The quantitative finite obstruction for a combined family of integral moments. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
noncomputable section

open Transport Transport.Cube
variable {q : ℕ} [NeZero q] {r M b H s : ℕ}
variable {Y Z Z' ι : Type} [Fintype Y] [Fintype Z] [Fintype Z'] [Fintype ι]
  {I : Type} [Fintype I] {a l D k : ℕ} {V ε η d δ S vel : ℝ}
  {g : Bip (Fin (r+1)) (Fin r) Y Z d} {g' : Bip (Fin (r+1)) (Fin 2) Y Z' δ}
  {P : Fin (r+1) × Y → Panel q r M b} {u : Fin (r+1) × Y → W q M}
  {T : Fin (r+1) × Y → ℝ}
variable {B : ℕ} {C : ℝ}

structure Limits (q r b M H s a l B : ℕ) (S d δ η vel : ℝ) : Prop where
  scale : Error.Scale B
  prime : q.Prime
  sum : s+H=M
  height : 2 ≤ M
  short : M ≤ B
  rank : r+2 ≤ B
  guard₁ : a ≤ s
  guard₂ : a ≤ H
  zone : b+l ≤ M
  room : Error.room r b a l
  reserve : B^50 ≤ q^a
  grid : Guard q s b S
  near : d ∈ Set.Icc (0:ℝ) (1/(B:ℝ)^48)
  far : δ ∈ Set.Icc (0:ℝ) (1/(B:ℝ)^48)
  mass : η ≤ 1/(B:ℝ)^48
  speed : δ*vel ≤ 1/(B:ℝ)^60

omit [NeZero q] in
lemma Limits.tol (N : Limits q r b M H s a l B S d δ η vel) :
    Tolerance q a (r+2) (1/(B:ℝ)^48) := by
  have hp := N.scale.pos
  have hb := N.scale.large
  have hr : (r:ℝ)+2 ≤ B := by exact_mod_cast N.rank
  refine ⟨by positivity,?_⟩
  have he : (B:ℝ)^50 ≤ (q:ℝ)^a := by exact_mod_cast N.reserve
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1/(B:ℝ)^48))
  rw [show 1/(B:ℝ)^48 * (B:ℝ)^50 = (B:ℝ)^2 by field_simp]
  nlinarith only [hr,hb]

theorem exclude (hC : Drift.Limit C) (N : Limits q r b M H s a l B S d δ η vel)
    (E : Landing g u a s b S T) (F : Orbit g' P ι S vel)
    (R : Reader P u D) (A : Entry g P a (b+l)) (ht : Target F T η)
    (t : ProfileData C g) (t' : ProfileData C g') (m : ℕ)
    (hw : t'.H = m * t.H) (hsrc : t.P = t'.P) : False := by
  have hp := N.scale.pos
  have hB := N.scale.large
  have hq := N.prime
  have hm := N.height
  have hv : (r:ℝ)+2 ≤ B := by exact_mod_cast N.rank
  have hz := N.zone
  have hs := N.sum
  have hu := N.scale.near hv N.near.1 N.near.2
  have hf := N.scale.far (by push_cast; rfl : ((B^30 : ℕ):ℝ) = (B:ℝ)^30)
    N.far.2 N.mass N.speed
  have hsep := Error.separates hB (by omega : 0<M) N.room (by omega : H ≤ M)
    (by exact_mod_cast N.short : (M:ℝ) ≤ B) hv hu hf
  have h₁ : 1/(B:ℝ)^48 < 1/2 := by
    apply one_div_lt_one_div_of_lt (by norm_num)
    exact lt_of_lt_of_le (by linarith only [hB] : (2:ℝ) < B)
      (le_self_pow₀ N.scale.one (by decide))
  have Wn : Window q s b M H a (b+l) S (r+2) (1/(B:ℝ)^48) :=
    ⟨N.guard₁,N.guard₂,hz,by omega,N.tol,N.grid⟩
  exact hsep.not_ge (constraint E F R A ht hs (pow_pos (Nat.cast_pos.mp hp) _) Wn hC hq hm (by positivity)
    ⟨N.near.1,N.near.2.trans_lt h₁⟩ ⟨N.far.1,N.far.2.trans (N.scale.inverse _)⟩ t t' m hw hsrc)

end
end HeckeResearch.Readings.Word
end
