import Conjectures.Bsd.ClosureApexGateW28Reserve.AGHinge
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGOrd
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGMass
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGHost
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase11
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase09
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase28
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase29

/- SPDX-License-Identifier: Apache-2.0
   Adapted from OpenAI, openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Each section below identifies its upstream module. -/

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate.Dial
variable (e : Dial)

theorem s_shift {i j k : ℕ} (h : i+j ≤ k) : e.s^k * e.s⁻¹^i ≤ e.s^j := by
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos e.s_pos _), mul_comm, ← pow_add]
  exact e.spow h
theorem up_s {i j : ℕ} (h : i < j) {c : ℝ} (hc : c ≤ 1000000) :
    c * e.s⁻¹^i ≤ e.s⁻¹^j := by
  apply (mul_le_mul_of_nonneg_right (hc.trans e.invs) (pow_nonneg (inv_nonneg.mpr e.s_pos.le) i)).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ e.invs1 h
theorem loweps : 1000000 ≤ e.eps⁻¹ := e.invs.trans (inv_anti₀ e.eps_pos e.eps_le_s)
theorem loweps1 : 1 ≤ e.eps⁻¹ := le_trans (by norm_num) e.loweps
theorem up_e {i j : ℕ} (h : i < j) {c : ℝ} (hc : c ≤ 1000000) :
    c * e.eps⁻¹^i ≤ e.eps⁻¹^j := by
  apply (mul_le_mul_of_nonneg_right (hc.trans e.loweps) (pow_nonneg (inv_nonneg.mpr e.eps_pos.le) i)).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ e.loweps1 h
theorem dim_big : (e.d:ℝ)^2 ≤ e.s⁻¹ := by
  rw [← one_div]
  exact (le_div_iff₀ e.s_pos).mpr e.valid.s_hi
theorem s_lt {k : ℕ} (h : 1 ≤ k) : e.s^k < 1 :=
  (e.spow1 h).trans_lt (e.s_small.trans_lt (by norm_num))
theorem s_half {k : ℕ} (h : 1 ≤ k) : e.s^k ≤ 1/2 :=
  (e.spow1 h).trans (e.s_small.trans (by norm_num))
theorem eps_half {k : ℕ} (h : 1 ≤ k) : e.eps^k ≤ 1/2 :=
  (pow_le_pow_left₀ e.eps_pos.le e.eps_le_s k).trans (e.s_half h)
theorem s_gap {i j : ℕ} (h : i < j) {c : ℝ} (hc : c ≤ 1000000) :
    c ≤ e.s^i * e.s⁻¹^j := by
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos e.s_pos _)]
  exact e.scut h hc
theorem ssmall_mul {i : ℕ} (h : i < 1000000) {c : ℝ} (hc : c ≤ 1000000) :
    c * e.eps ≤ e.s^i :=
  (mul_le_mul_of_nonneg_right hc e.eps_pos.le).trans
    ((mul_le_mul_of_nonneg_left (e.eps_hi (i:=i+1) (by omega)) (by norm_num : (0:ℝ) ≤ 1000000)).trans
      (e.scut (by omega) le_rfl))
end OAI.NumberTheory.EllipticRank.Gate.Dial
end

/- OAI.NumberTheory.EllipticRank.ANG.Mask.Pallet -/
section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Spectrum
open scoped Classical
open Gate Wind
open Housing (Axis)

namespace Mask

variable {t : Theater} {A : t.Item}

abbrev Sec (t : Theater) := Sector (Axis t.d)

structure Pallet (A : t.Item) (Z : Sec t) (r : Shard) (w trim : ℝ) where
  Ω : Type
  desk : Desk t.P Ω
  x : Ω → r.label → t.Lane → ℤ
  costume (i) : Costume t.frame Z A.sku w trim desk (fun u => x u i)
  hue (i) (j) : Hue t.frame (Kit.st desk) Z (fun u => (x u i j : t.R))
  inj : Function.Injective (fun u i j => (x u i j : t.R))

def slack (t : Theater) := (t.N : ℝ)⁻¹ / 4
def room (t : Theater) := (t.N : ℝ)^10 / 4
def cut (t : Theater) := t.s^5 / 4

def InStock (A : t.Item) (Z : Sec t) : Prop :=
  ∃ (r : Shard) (P : Pallet A Z r (room t) (cut t)),
    P.desk.ht ≤ A.h * t.n * (t.base * (Nat.card r.label * Z.mass)) ∧
    (A.e - slack t) * (t.base * (Nat.card r.label * Z.mass)) ≤ P.desk.e

theorem base_ge (t : Theater) : 1 ≤ t.base := by
  unfold Theater.base
  have h := t.ratio_pos
  rw [one_le_div h]
  have u : (t.I.G:ℝ) ≤ t.n := (le_self_pow₀ t.I.G_one (by decide : (10000:ℕ) ≠ 0)).trans (t.G_N.trans ((le_self_pow₀ t.N1 (by decide : (10000:ℕ) ≠ 0)).trans t.N_n))
  have v : (1:ℝ) ≤ Nat.card t.D := Nat.one_le_cast.mpr Nat.card_pos
  exact (t.ratio_le.trans u).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) v)

lemma recover {w} (h : w ≤ room t) {z : t.Lane → ℤ} (s : A.sku.Short w z) (a) :
    (z a : t.R).valMinAbs = z a :=
  A.unpack a ((s a).trans (Real.exp_le_exp.mpr (by
    gcongr
    apply h.trans
    unfold room
    linarith only [show (0:ℝ) ≤ t.N ^ 10 by positivity])))

lemma recover_inj {I Ω : Type} {w} (h : w ≤ room t) {x : Ω → I → t.Lane → ℤ}
    (s : ∀ i u, A.sku.Short w (x u i)) (j : Function.Injective x) :
    Function.Injective (fun u i a => (x u i a : t.R)) := by
  intro u v e
  apply j
  funext i a
  rw [←recover h (s i u), ←recover h (s i v), show (x u i a : t.R) = (x v i a : t.R)
    from congrFun (congrFun e i) a]

lemma lanes (t : Theater) : (Nat.card t.Lane : ℝ) ≤ t.s⁻¹^2 := by
  rw [Nat.card_sum, Nat.cast_add, ← two_mul]
  apply (mul_le_mul_of_nonneg_left t.card (by norm_num : (0:ℝ) ≤ 2)).trans
  simpa using t.up_s (by decide : 1 < 2) (by norm_num : (2:ℝ) ≤ 1000000)

lemma width (t : Theater) : t.k * Real.log 2 ≤ t.s⁻¹ := by
  rw [t.klog]
  exact t.nwidth.trans t.H2s

end Mask
end OAI.NumberTheory.EllipticRank.ANG
end
end

/- OAI.NumberTheory.EllipticRank.Apex.Huge.API -/
section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Gate Housing

namespace Huge

variable (e : Dial)

abbrev I := Axis e.d

def U : ℝ := e.s⁻¹ ^ 20

lemma U_pos : 0 < U e := pow_pos (inv_pos.mpr e.s_pos) _

def source : Sector (I e) :=
  Sector.ofRect 0 (fun _ => 2 * U e) (fun _ => mul_pos zero_lt_two (U_pos _))

def l : ℕ := ⌈e.eps⁻¹ ^ 4000⌉₊
def m (Z : Sector (I e)) : ℕ := ⌈l e / Z.mass⌉₊
def q : ℝ := e.s ^ 20
def δ : ℝ := e.eps ^ 6

def problem (Y Z : Sector (I e)) : Problem (I e) where
  X := Fin (l e)
  Y := Fin (m e Z) × Fin (l e)
  Z := Fin (m e Z)
  sx _ := source e
  sy _ := Y
  sz _ := Z
  edge x y z := y = (z,x)

structure Target (Z : Sector (I e)) where
  c : I e → ℝ
  w : I e → ℝ
  eq : (Z : Set (Slope (I e))) = rect c w
  far : ∃ i, e.s⁻¹ ^ 500 ≤ c i
  bounded (i) : |c i| ≤ e.eps⁻¹
  range (i) : w i ∈ Set.Icc e.eps 1

structure Good (Y Z : Sector (I e)) : Prop where
  range : (problem e Y Z).Range ((1 - q e)*δ e) ((1 + q e)*δ e)
  act : ACT.Activates (problem e Y Z) (e.eps⁻¹ ^ 100)
    ((1 - e.s^10) * l e * (source e).mass * Real.log 2)

theorem l_lower : e.eps⁻¹ ^ 4000 ≤ (l e : ℝ) := Nat.le_ceil _

theorem m_lower (Z) : (l e : ℝ) ≤ m e Z * Z.mass :=
  (div_le_iff₀ Z.mass_pos).mp (Nat.le_ceil _)

instance : NeZero (l e) := ⟨by
  have : (0:ℝ) < l e := (pow_pos (inv_pos.mpr e.eps_pos) _).trans_le (l_lower e)
  exact_mod_cast this.ne'⟩

instance (Z) : NeZero (m e Z) := ⟨by
  intro h
  have := m_lower e Z
  rw [h, Nat.cast_zero, zero_mul] at this
  exact this.not_gt (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (l e)))⟩

set_option maxRecDepth 4096 in
theorem eps_small : e.eps ≤ e.s ^ 1000000 ∧ 0 < e.eps ∧ e.eps ≤ 1/1000000 ∧
    e.s ≤ 1/1000000 ∧ 0 < e.s :=
  ⟨e.eps_s,e.eps_pos, by exact e.eps_le_s.trans e.s_small,e.s_small,e.s_pos⟩

set_option maxRecDepth 16384 in
theorem l_upper : (l e : ℝ) ≤ 2 * e.eps⁻¹ ^ 4000 := by
  have h (x : ℝ) (hx : 1 ≤ x) : (⌈x⌉₊ : ℝ) ≤ 2*x := by
    have b := Nat.ceil_lt_add_one (zero_le_one.trans hx)
    linarith only [hx,b]
  exact h _ (one_le_pow₀ e.loweps1)

set_option maxRecDepth 4096 in
theorem m_upper (Z) : m e Z * Z.mass ≤ (1 + e.s^10) * l e := by
  have : (1:ℝ) ≤ e.s^10 * l e := by 
    have h := e.eps_hi (by decide : 10 ≤ 1000000)
    have k : (e.s^10)⁻¹ ≤ (l e:ℝ) := (inv_anti₀ e.eps_pos h).trans
      ((le_self_pow₀ e.loweps1 (by decide : (4000:ℕ) ≠ 0)).trans (l_lower e))
    simpa only [mul_inv_cancel₀ (pow_pos e.s_pos 10).ne'] using mul_le_mul_of_nonneg_left k (pow_pos e.s_pos 10).le
  have h : (m e Z:ℝ) < l e / Z.mass + 1 := Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg _) Z.mass_pos.le)
  have b := mul_le_mul_of_nonneg_right h.le Z.mass_pos.le
  rw [add_mul,div_mul_cancel₀ _ Z.mass_pos.ne',one_mul] at b
  linarith only [b,Z.mass_le,this]

set_option maxRecDepth 16384 in
theorem m_bdd (Z) (h : e.eps ^ 100 ≤ Z.mass) : (m e Z : ℝ) ≤ e.eps⁻¹ ^ 5000 := by
  have p := e.eps_pos
  have s : 1+e.s^10 ≤ 2 := by linarith only [e.s_half (by decide : 1 ≤ 10)]
  have u := (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (m e Z))).trans
    ((m_upper e Z).trans (mul_le_mul s (l_upper e) (Nat.cast_nonneg _) (by norm_num)))
  have v := (le_div_iff₀ (pow_pos p 100)).mpr u
  apply v.trans
  rw [div_eq_mul_inv,← inv_pow,← mul_assoc, mul_assoc ((2:ℝ)*2),← pow_add]
  exact e.up_e (by decide) (by norm_num)

end Huge
end OAI.NumberTheory.EllipticRank.Apex
end
end

/- OAI.NumberTheory.EllipticRank.ANG.Mask.Source -/
section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Spectrum
open scoped Classical
open Gate Wind
open Housing (Axis)
open Apex

namespace Mask

variable {t : Theater} {A : t.Item}

abbrev Source (A : t.Item) (r : Shard) := Pallet A (Huge.source t.toDial) r 0 0

structure CheapSource {r} (P : Source A r) : Prop where
  cost : P.desk.ht ≤ A.h * t.n * (t.base * Nat.card r.label)
  rate : (A.e - t.s^10) * (t.base * Nat.card r.label) ≤ P.desk.e

lemma axes (t : Theater) : (Fintype.card (Axis t.d) : ℝ) ≤ t.s⁻¹ := by
  rw [Housing.axis_card]
  push_cast
  have k : (t.d : ℝ) ≤ t.s⁻¹ / 2 := by nlinarith only [t.dim_big,t.d_large]
  linarith only [k,t.d_large]

lemma source [WAPI] (h : t.House) (A : t.Item) :
    ∃ (r : Shard) (P : Source A r), CheapSource P := by
  obtain ⟨I, Ω, fi, ne, d, x, cost, rate, inj, fit⟩ := A.supply
  have inj' := recover_inj (t := t) (by unfold room; positivity) (fun i => (fit i).1) inj
  obtain ⟨y,j,c,f,hue,haze⟩ := broaden (k := Huge.source t.toDial) (Huge.U_pos _)
    rfl h.estate d t.frame
  have on' (i) := (fit i).2.carry (j.comp (fun u => x u i))
  have less : d.e - y.e ≤ t.s^10 * (t.base * Nat.card I) := f.trans (by
    have log : Real.log (Nat.card Ω) ≤
        Nat.card I * (Nat.card t.Lane * (t.k * Real.log 2)) := by
      rcases Nat.eq_zero_or_pos (Nat.card Ω) with e|e
      · simp only [e,Nat.cast_zero,Real.log_zero]
        positivity
      apply le_trans (Real.log_le_log (by exact_mod_cast e)
        (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ inj')))
      rw [Nat.card_fun,Nat.card_fun,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow,t.log_ring]
    have hs := t.s_pos
    have hu := Huge.U_pos t.toDial
    have a := (mul_le_mul (lanes t) (width t) (by positivity) (by positivity : 0 ≤ t.s⁻¹^2))
    have v := log.trans (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _))
    have g : 0 ≤ 2*(Fintype.card (Axis t.d):ℝ)*(Huge.U t.toDial)⁻¹ := by positivity
    apply (mul_le_mul_of_nonneg_left v g).trans
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (axes t)
      (by norm_num : (0:ℝ) ≤ 2)) (inv_nonneg.mpr hu.le)) (by positivity))
    rw [Huge.U, inv_pow, inv_inv]
    have hh : 2*t.s^20 * t.s⁻¹^4 ≤ t.s^10 := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (t.s_shift (by decide : 4+11 ≤ 20)) (by norm_num : (0:ℝ) ≤ 2)).trans
        (t.scut (by decide) (by norm_num))
    have w := mul_le_mul_of_nonneg_right (base_ge t) (Nat.cast_nonneg (α:=ℝ) (Nat.card I))
    linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) (Nat.card I)),mul_le_mul_of_nonneg_left w (pow_pos hs 10).le])
  refine ⟨⟨I⟩, ⟨Ω, y, x, fun i => ⟨⟨on' i, fun _ => haze _⟩,
    fun u a => by simpa using (fit i).1 u a⟩, fun _ _ =>
    hue.by_eq (fun _ _ e => by cases e; rfl), inj'⟩, ⟨c.trans (cost.trans ?_),?_⟩⟩
  · exact le_of_eq (by ring)
  · change (A.e - t.s^10) * (t.base * Nat.card I) ≤ y.e
    linarith only [less,rate]

lemma CheapSource.nn {r} {P : Source A r} (h : CheapSource P) :
    0 ≤ A.h := by
  have x := zero_lt_one.trans_le (base_ge t)
  have y : (0:ℝ) < Nat.card r.label := Nat.cast_pos.mpr Nat.card_pos
  exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left (P.desk.ht_nonneg.trans h.cost) (mul_pos x y)) t.n_pos

end Mask
end OAI.NumberTheory.EllipticRank.ANG
end
end

/- OAI.NumberTheory.EllipticRank.ANG.Mask.Flight -/
section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Spectrum
open scoped Classical
open Gate Wind
open Housing (Axis)
open Apex

namespace Mask

variable {t : Theater} {A : t.Item}

abbrev space (t : Theater) := t.spaceAt zero_lt_one zero_lt_one

structure Flight (t : Theater) where
  Y : Sec t
  Z : Sec t
  rect : ∃ c w, Z.carrier = rect c w
  lower : t.eps ^ 100 ≤ Z.mass
  good : Huge.Good t.toDial Y Z

abbrev len (t : Theater) := Huge.l t.toDial

abbrev Src (t : Theater) := Huge.source t.toDial

def a (t : Theater) := (1 - t.s^20)*t.eps^6
def b (t : Theater) := (1 + t.s^20)*t.eps^6

def claim (t : Theater) :=
  (1 - t.s^10) * len t * (Src t).mass * Real.log 2

lemma lim (t : Theater) : (t.k : ℝ) ≤ t.s⁻¹^2 := by
  have l : 1/2 ≤ Real.log 2 := by have u := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num); rw [Real.log_inv] at u; linarith
  have u := (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) t.k)).trans (width t)
  have v : 2*t.s⁻¹ ≤ t.s⁻¹^2 := by simpa using t.up_s (by decide : 1 < 2) (by norm_num : (2:ℝ) ≤ 1000000)
  linarith only [u,v]

lemma small (t : Theater) : (Nat.card t.Lane : ℝ) * t.k ≤ t.eps⁻¹^100 := by
  apply (mul_le_mul (lanes t) (lim t) (Nat.cast_nonneg _) (sq_nonneg _)).trans
  rw [← sq]
  exact (pow_le_pow_left₀ (sq_nonneg _) t.s_eps_inv 2).trans (pow_le_pow_right₀ t.loweps1 (by decide))

lemma a_pos (t : Theater) : 0 < a t := by
  exact mul_pos (sub_pos.mpr (t.s_lt (by decide))) (pow_pos t.eps_pos _)

lemma a_le (t : Theater) : a t ≤ b t := by
  unfold a b
  gcongr
  linarith only [show 0 ≤ t.s^20 by positivity]

lemma b_le (t : Theater) : b t ≤ t.eps := by
  apply (mul_le_mul_of_nonneg_right (show 1+t.s^20 ≤ 2 by linarith only [t.s_half (by decide : 1 ≤ 20)]) (pow_pos t.eps_pos 6).le).trans
  simpa using t.ecut (by decide : 1 < 6) (by norm_num : (2:ℝ) ≤ 1000000)

lemma gap (t : Theater) : (b t - a t) * (2 * t.k) ≤ t.s^10 := by
  have u := (sub_le_self (b t) (a_pos t).le).trans (b_le t)
  have w := mul_le_mul u (mul_le_mul_of_nonneg_left (lim t) (by norm_num : (0:ℝ) ≤ 2)) (by positivity) t.eps_pos.le
  apply w.trans
  rw [mul_left_comm,← mul_assoc,inv_pow,← div_eq_mul_inv,div_le_iff₀ (pow_pos t.s_pos _),← pow_add]
  exact t.ssmall_mul (by decide) (by norm_num)

namespace Flight
variable (F : Flight t)

open Drum

abbrev problem := Huge.problem t.toDial F.Y F.Z

lemma ready : Drum.Ready F.problem t.k (a t) (b t) (t.eps⁻¹^100) (claim t) where
  cert := .inl F.good.act
  range := F.good.range
  a_pos := a_pos _
  a_le := a_le _
  b_le := by exact (b_le t).trans (t.eps_le_s.trans (t.s_small.trans (by norm_num)))
  narrow := by exact (gap t).trans (t.s_lt (by decide)).le
  k_pos := NeZero.pos _

lemma grazes : Grazes (Src t) F.Y F.Z t.eps := by
  let x : Fin (len t) := 0
  let z : Fin (Huge.m t.toDial F.Z) := 0
  exact grazes_slice fun p m q n k e => (F.ready.range x (z,x) z rfl p m q n k e).2.trans (b_le _)

lemma fee (r : Shard) :
    ((xCap (space t) F.problem r.label t.Lane t.k -
        val (space t) r.label t.Lane t.k (a t) (b t) (claim t)) +
        3*(2*b t*xCap (space t) F.problem r.label t.Lane t.k)) ≤
      t.s^5 * (Nat.card r.label * len t) := by
  let X := xCap (space t) F.problem r.label t.Lane t.k
  let g := (b t - a t)*(2*t.k)
  have xeq : X = Nat.card r.label * Nat.card t.Lane * (t.k * Real.log 2)
      * (len t * (Src t).mass) := by
    have e : (∑ᶠ x, (F.problem.sx x).mass) = len t * (Src t).mass := by
      change (∑ᶠ _ : Fin (len t), (Src t).mass) = _
      rw [FSum.const,Nat.card_fin]
    unfold X xCap
    rw [e,show (space t).D / (space t).Z = 1 by change (1:ℝ)/1 = 1; norm_num]
    ring
  have xnn : 0 ≤ X := by rw [xeq]; have := (Src t).mass_pos; positivity
  have eq : val (space t) r.label t.Lane t.k (a t) (b t) (claim t) =
      (1-g) * (1-t.s^10) * X := by
    rw [xeq]
    unfold g val claim
    rw [show (space t).D / (space t).Z = 1 by change (1:ℝ)/1 = 1; norm_num]
    ring
  rw [eq]
  change X - _ + 3*(2*b t*X) ≤ _
  calc
    _ = (g + (1-g)*(t.s^10) + 6*b t) * X := by ring
    _ ≤ t.s^9 * X := mul_le_mul_of_nonneg_right (by
        have gnn : 0 ≤ g := mul_nonneg (sub_nonneg.mpr (a_le t)) (by positivity)
        have k := (b_le t).trans (t.eps_hi (by decide : 10 ≤ 1000000))
        linarith only [k,show g ≤ t.s^10 from gap t,mul_nonneg gnn (pow_pos t.s_pos 10).le,t.scut (by decide : 9 < 10) (by norm_num : (8:ℝ) ≤ 1000000)]) xnn
    _ ≤ _ := by
      rw [xeq]
      have hs := t.s_pos
      have a := mul_le_mul (lanes t) (width t) (by positivity) (sq_nonneg _)
      have h := mul_le_mul a (Src t).mass_le (Src t).mass_pos.le (by positivity)
      have b := mul_le_mul_of_nonneg_left h (pow_pos hs 9).le
      have e : t.s^9 * (t.s⁻¹^2 * t.s⁻¹ * 1) ≤ t.s^5 := by
        rw [mul_one,← pow_succ]
        exact t.s_shift (by decide)
      have v := mul_le_mul_of_nonneg_left (b.trans e) (show (0:ℝ) ≤ Nat.card r.label * (len t:ℝ) by positivity)
      linarith only [v]

end Flight
end Mask
end OAI.NumberTheory.EllipticRank.ANG
end
end

/- OAI.NumberTheory.EllipticRank.ANG.Mask.Takeoff -/
section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Spectrum
open scoped Classical
open Gate Wind
open Housing (Axis)
open Apex

namespace Mask

variable {t : Theater} {A : t.Item}

namespace Flight
variable (F : Flight t)

open Drum

open LEX LEX.Env LEX.Env.Trace

variable {r : Shard} {P : Source A r}

abbrev crate (P : Source A r) :=
  piSt (fun _ : Fin (len t) => Kit.st P.desk)

abbrev tray (P : Source A r) : (space t).lex.Seat (crate P) := ⟨0⟩
abbrev tank (r : Shard) : (space t).lex.Seat (fuel (space t) F.problem r.label) := ⟨1⟩

variable (P)

abbrev letter (i : r.label) (x : Fin (len t)) (u : (space t).Ω) :=
  P.x ((tray P).sym u x) i

def f : (space t).Ω → X F.problem r.label t.Lane t.k :=
  fun u i a x => letter P i x u a

abbrev trace0 := start {(tray P).root}

abbrev τ := (trace0 P).enlarge {(F.tank r).root}
abbrev test := Env.tap (tray P).sym + Env.tap (F.tank r).sym

lemma apart : (F.tank r).root ≠ (tray P).root := fun e => Nat.noConfusion (congrArg Root.index e)

lemma new : (F.tank r).root ∉ (trace0 P).roots := by simpa using F.apart P

lemma good_test : (F.τ P).Good (F.test P) :=
  (F.tank r).add_good ((tray P).good 0) (F.new P) 0

lemma left : (F.τ P).Live (F.test P) (tray P).sym := .le Flow.Test.fst_le
lemma right : (F.τ P).Live (F.test P) (F.tank r).sym := .le Flow.Test.snd_le

lemma typed : XTyped (F.f P) :=
  fun i a x => ((hue_pi _ (fun _ : Fin (len t) => Kit.st P.desk) x _).mpr (P.hue i a)).seat (tray P)

lemma clear [WAPI] (h : t.House) (i : r.label) (x : Fin (len t)) :
    Clear (Src t) A.sku 0 (Real.exp 0) (letter P i x) := by
  let z (_ : Fin (len t)) := Kit.st P.desk
  have c := (P.costume i).carry _ (carry_pi h.estate.traffic z x)
  refine Clear.seat h.estate.traffic (tray P) ((hue_pi _ z x (fun u => P.x u i)).mpr ?_) c.lit c.fits
  have rec' (u) := recover (by unfold room; positivity) ((P.costume i).fit.1 u)
  refine Hue.pi fun j => (P.hue i j).by_eq fun u v e => ?_
  calc
    _ = _ := (rec' u j).symm
    _ = _ := (congrArg ZMod.valMinAbs e).trans (rec' v j)

lemma ht : (∑ root ∈ (F.τ P).roots, root.ht) ≤ len t * P.desk.ht := by
  simp only [τ,trace0, start_enlarge]
  rw [Finset.union_comm,Finset.singleton_union]
  change (∑ root ∈ ({(F.tank r).root,(tray P).root} : Finset _), root.ht) ≤ _
  rw [Finset.sum_insert (Finset.mem_singleton.not.mpr (F.apart P)),Finset.sum_singleton,
    (tray P).ht,(F.tank r).ht,Env.ht,Env.ht,(fuel_open (space t) F.problem r.label).height, zero_div, zero_add]
  change _ / (1:ℝ) ≤ _
  rw [div_one]
  have k := Reel.ht_pi (fun _ : Fin (len t) => (Kit.st P.desk).ready)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at k
  rw [Kit.ht_eq P.desk]
  exact k

lemma live_f : (trace0 P).Live (Env.tap (tray P).sym) (F.f P) :=
  Live.map (f := (tray P).sym) .refl fun u i a x => (P.x (u x) i a : t.R)

lemma input : len t * P.desk.e ≤ (trace0 P).H (Env.tap (tray P).sym) (F.f P) := by
  have j (u v) (e : F.f P u = F.f P v) : (tray P).sym u = (tray P).sym v := by
    funext x
    apply P.inj
    funext i a
    exact congrFun (congrFun (congrFun e i) a) x
  apply le_trans _ (((tray P).good 0).H_mono (F.live_f P) j)
  rw [H_self,Env.rate]
  have e := Reel.H_tuple (fun _ : Fin (len t) => (Kit.st P.desk).ready.roll) (fun _ => id)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  change _ ≤ _ * ((1:ℝ)/1)
  rw [div_one,mul_one]
  rw [Kit.e_eq P.desk]
  exact e.ge

abbrev out0 := output F.problem (F.f P) (F.tank r).sym

abbrev m := Huge.m t.toDial F.Z
abbrev shards (r : Shard) : Shard := {label := r.label × Fin F.m}

def out (u) (j : (F.shards r).label) (i) := F.out0 P u j.1 i j.2

lemma live_out : (F.τ P).Live (F.test P) (F.out P) :=
  (output_live (F.typed P) (fuel_typed _) ((F.live_f P).enlarge_left _ _) (F.right P)).map
    fun g (j : (F.shards r).label) i => g j.1 i j.2

lemma transfer [WAPI] (h : t.House) :
    len t * P.desk.e ≤ (F.τ P).H (F.test P) (F.out P) +
      t.s^5 * (Nat.card r.label * len t) := by
  apply (F.input P).trans
  apply (liftH (h.spirit _ _) F.ready (small t) (F.tank r) (F.typed P) ((tray P).good 0)
    (F.live_f P) (F.new P)).trans
  refine add_le_add ((F.good_test P).H_mono (F.live_out P) fun _ _ e => ?_) (F.fee r)
  funext i a z
  exact congrFun (congrFun e (i,z)) a

end Flight
end Mask
end OAI.NumberTheory.EllipticRank.ANG
end
end

/- OAI.NumberTheory.EllipticRank.ANG.Mask.Trail -/
section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Spectrum
open scoped Classical
open Gate Wind
open Housing (Axis)
open Apex

namespace Mask

variable {t : Theater} {A : t.Item}

open Real

lemma side (t : Theater) :
    len t * (exp 0 * exp (t.N/2)) ≤ exp (room t) := by
  rw [Real.exp_zero, one_mul]
  have e : (0 : ℝ) < len t := by exact_mod_cast NeZero.pos _
  rw [←Real.log_le_log_iff (by positivity) (exp_pos _), Real.log_mul e.ne' (exp_pos _).ne',
    Real.log_exp, Real.log_exp]
  have m := Real.log_le_log e (Huge.l_upper _)
  rw [Real.log_mul (by positivity) (by have := t.eps_pos; positivity), Real.log_pow] at m
  have h : log 2 ≤ 1 := by exact (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans (by norm_num)
  have q : log t.eps⁻¹ ≤ (t.N:ℝ) := by 
    rcases le_total (log t.eps⁻¹) 1 with h|h
    · exact h.trans t.N1
    · exact (le_self_pow₀ h (by decide : (10000:ℕ) ≠ 0)).trans t.eps_N
  have v : 10000 * (t.N:ℝ) ≤ room t := by unfold room; linarith only [t.Npow (by decide : 1 < 10) (by norm_num : (40000:ℝ) ≤ 1000000)]
  linarith only [h,m,q,v,t.N_large]

lemma narrow (i) :
    exp 0 * exp (A.sku.width i) ≤ exp t.eps⁻¹ := by
  rw [Real.exp_zero, one_mul, Real.exp_le_exp]
  exact (A.width i).trans ((mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (Nat.cast_nonneg _)).trans
    ((le_add_of_nonneg_left (show (0:ℝ) ≤ (t.N:ℝ)^10 by positivity)).trans t.Hwidth))

def fog (t : Theater) := len t * t.eps^100000

namespace Flight
variable (F : Flight t)

open Drum

open LEX LEX.Env LEX.Env.Trace

variable {r : Shard} {P : Source A r}

variable (P) (j : (F.shards r).label)

abbrev bit (x : Fin (len t)) (u : (space t).Ω) : ℤ :=
  ((F.tank r).sym u j.1 (j.2,x)).val

abbrev strokeAt (x) := stroke F.Z (2^t.k) (letter P j.1 x) (F.bit j x)

private lemma applySum {I M N : Type} [Finite I] [AddCommMonoid N] (f : I → M → N) (x : M) :
    (∑ᶠ i, f i) x = ∑ᶠ i, f i x := by
  have := Fintype.ofFinite I
  simp [finsum_eq_sum_of_fintype, Finset.sum_apply]

lemma out_eq : (fun u => F.out P u j) = ∑ᶠ x, F.strokeAt P j x := by
  funext u i
  unfold out out0 output Problem.slot
  rw [applySum (F.strokeAt P j), applySum (fun x => F.strokeAt P j x u), applySum]
  apply finsum_congr
  intro x
  rw [finsum_eq_single _ (show F.problem.Y from (j.2,x)), ite_eq_left (by rfl)]
  · simp only [strokeAt,stroke,bit,Int.cast_natCast]
    rfl
  · exact fun _ h => ite_eq_right h

lemma trail [WAPI] [PrismAPI] (h : t.House) :
    Shaded (F.τ P) (F.test P) F.Z A.sku (cut t) (exp (room t)) (fog t)
      (fun u => F.out P u j) := by
  have q := Shaded.finsum (F.good_test P) (F.strokeAt P j) (fun x =>
    dye (d := t.toDial) h.estate (F.good_test P)
      (x := letter P j.1 x) (y := F.bit j x)
      ((F.left P).map fun u => P.x (u x) j.1)
      ((F.right P).map fun u => ((u j.1 (j.2,x)).val : ℤ))
      (clear P h j.1 x) (fuel_flake h.estate (F.tank r) j.1 (j.2,x))
      F.rect F.grazes (by exact (lanes t).trans t.s_eps_inv) (exp_pos _).le
      (narrow (A := A)) _)
  rw [Nat.card_fin, show (space t).D / (space t).Z = 1 by change (1:ℝ)/1 = 1; norm_num, mul_one] at q
  rw [out_eq]
  exact q.mono (by unfold cut; linarith only [t.ssmall_mul (by decide : 5 < 1000000) (by norm_num : (8:ℝ) ≤ 1000000)]) (side t) le_rfl

end Flight
end Mask
end OAI.NumberTheory.EllipticRank.ANG
end
end

/- OAI.NumberTheory.EllipticRank.ANG.Mask.Land -/
section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Spectrum
open scoped Classical
open Gate Wind
open Housing (Axis)
open Apex

namespace Mask

variable {t : Theater} {A : t.Item}

namespace Flight
variable (F : Flight t)

open Drum

open LEX LEX.Env LEX.Env.Trace

variable {r : Shard} {P : Source A r}

lemma cards (r) :
    (Nat.card (F.shards r).label : ℝ) = Nat.card r.label * F.m := by
  rw [Nat.card_prod,Nat.cast_mul,Nat.card_fin]

def raw (r) := t.base * (Nat.card (F.shards r).label * F.Z.mass)

lemma raw_lb (r) : t.base * Nat.card r.label * len t ≤ F.raw r := by
  rw [raw,cards, mul_assoc _ (F.m:ℝ), ←mul_assoc]
  exact mul_le_mul_of_nonneg_left (Huge.m_lower ..) (by have := base_ge t; positivity)

lemma raw_ub (r) : F.raw r ≤ t.base * Nat.card r.label * ((1+t.s^10) * len t) := by
  rw [raw,cards, mul_assoc _ (F.m:ℝ), ←mul_assoc]
  exact mul_le_mul_of_nonneg_left (Huge.m_upper ..) (by have := base_ge t; positivity)

lemma cost (s : CheapSource P) : len t * P.desk.ht ≤ A.h * t.n * F.raw r :=
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left s.cost (Nat.cast_nonneg _)
    _ = A.h * t.n * (t.base * Nat.card r.label * len t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (F.raw_lb r) (mul_nonneg s.nn t.n_pos.le)

private lemma fog_bound {x y m : ℝ} (hx : 0 < x) (xy : x ≤ y) (hy : y ≤ 1)
    {a : ℕ} (hm : m ≤ x⁻¹^a) (b k : ℕ) (h : a + k ≤ b) : m * x^b ≤ y^k := by
  calc
    _ ≤ x⁻¹^a * x^b := mul_le_mul_of_nonneg_right hm (pow_nonneg hx.le _)
    _ ≤ x⁻¹^a * x^(a+k) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx.le (xy.trans hy) h)
        (pow_nonneg (inv_nonneg.mpr hx.le) _)
    _ = x^k := by rw [pow_add,← mul_assoc,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hx.ne'),one_mul]
    _ ≤ y^k := pow_le_pow_left₀ hx.le xy _

private lemma scale_bound {a b c d e v : ℝ} (h : b*d ≤ e)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hev : e * (a*c) ≤ v) : a*b*(c*d) ≤ v := by
  rw [mul_mul_mul_comm, mul_comm (a*c)]
  exact (mul_le_mul_of_nonneg_right h (mul_nonneg ha hc)).trans hev

lemma rate [WAPI] (h : t.House) (s : CheapSource P) :
    (A.e - slack t) * F.raw r ≤
      (F.τ P).H (F.test P) (F.out P) - Nat.card (F.shards r).label * fog t := by
  let v := t.base * Nat.card r.label * len t
  have vn : 0 ≤ v := by unfold v; have := base_ge t; positivity
  have input : (A.e - t.s^10) * v ≤ len t * P.desk.e := by
    apply le_trans (le_of_eq _) (mul_le_mul_of_nonneg_left s.rate (Nat.cast_nonneg (α := ℝ) (len t)))
    unfold v; ring
  have top : A.e * F.raw r ≤ A.e * ((1 + t.s^10) * v) :=
    mul_le_mul_of_nonneg_left ((F.raw_ub r).trans (by unfold v; exact le_of_eq (by ring))) A.e_lo
  have b : t.s^5 * (Nat.card r.label * len t) ≤ t.s^5 * v := by
    unfold v
    rw [mul_assoc t.base]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) (base_ge t)) (pow_pos t.s_pos 5).le
  have a : Nat.card (F.shards r).label * fog t ≤ t.s^5 * v := by
    rw [cards, fog]
    have hs : t.s ≤ 1 := t.s_small.trans (by norm_num)
    have es : t.eps ≤ t.s := t.eps_s.trans
      (pow_le_of_le_one t.s_pos.le hs (by decide))
    have fm : (F.m:ℝ) ≤ t.eps⁻¹ ^ 5000 := Huge.m_bdd _ _ F.lower
    exact scale_bound (fog_bound t.eps_pos es hs fm 100000 5 (by decide))
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) b
  have small : A.e * t.s^10 + t.s^10 + t.s^5 + t.s^5 ≤ slack t := by
    have p := zero_lt_one.trans_le t.N1
    have h := A.e_le.trans (t.GN (by decide))
    have k : A.e * t.s^10 ≤ t.s^5 := by
      have hh : (t.N:ℝ)*t.s ≤ 1 := by simpa using t.Ns (by decide : 1 ≤ 10000)
      linarith only [mul_le_mul_of_nonneg_right h (pow_pos t.s_pos 10).le,mul_le_mul_of_nonneg_right hh (pow_pos t.s_pos 9).le,t.spow (by decide : 5 ≤ 9)]
    unfold slack
    have w : 16*(t.N:ℝ)*t.s^5 ≤ 1 := by
      have u : 16*(t.N:ℝ) ≤ (t.N:ℝ)^2 := by simpa using t.Npow (by decide : 1 < 2) (by norm_num : (16:ℝ) ≤ 1000000)
      exact (mul_le_mul u (t.spow1 (by decide)) (pow_pos t.s_pos 5).le (by positivity)).trans (t.Ns (by decide))
    rw [← one_div,div_right_comm,le_div_iff₀ p]
    linarith only [w,mul_le_mul_of_nonneg_right k p.le,mul_le_mul_of_nonneg_right (t.spow (by decide : 5 ≤ 10)) p.le]
  have m : slack t * v ≤ slack t * F.raw r :=
    mul_le_mul_of_nonneg_left (F.raw_lb r) (by unfold slack; positivity)
  linarith only [input, F.transfer P h, top, a, b, m, mul_le_mul_of_nonneg_right small vn]

lemma land [WAPI] [PrismAPI] (h : t.House) (A : t.Item) : InStock A F.Z := by
  obtain ⟨r,P,s⟩ := source h A
  obtain ⟨α,d,z,c,e,inj,k⟩ := mint_shaded h.estate (F.good_test P) (F.live_out P)
    (k := fun _ => F.Z) (fun i => F.trail P i h)
  have coat (i) : Costume t.frame F.Z A.sku (room t) (cut t) (t.kit.box d)
      (fun u => z u i) := ⟨(k i).2.1,(k i).2.2⟩
  refine ⟨F.shards r, ⟨α,t.kit.box d,z,coat, fun i j =>
    (k i).1.by_eq (fun _ _ => congrArg (fun x : t.Lane → ℤ => (x j : t.R))),
    recover_inj le_rfl (fun i => (coat i).fit.1) inj⟩, ?_, ?_⟩
  · rw [Kit.ht_eq]
    unfold Env.ht at c
    rw [show (space t).lex.Z = 1 from rfl,div_one] at c
    exact c.trans ((F.ht P).trans (F.cost s))
  · rw [Kit.e_eq]
    unfold Env.rate at e
    rw [show (space t).lex.D = 1 from rfl, show (space t).lex.Z = 1 from rfl,div_one,mul_one] at e
    exact (F.rate h s).trans e

end Flight
end Mask
end OAI.NumberTheory.EllipticRank.ANG
end
end

/- OAI.NumberTheory.EllipticRank.ANG.Mask.Pool -/
section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Spectrum
open scoped Classical
open Gate Wind
open Housing (Axis)
open Apex

namespace Mask

variable {t : Theater} {A : t.Item}

abbrev Port (t : Theater) := t.stock.slot × t.Row

abbrev site {t : Theater} (p : Port t) := t.site p.2 (t.stock.color p.1)

def unit (p : Port t) (r : Shard) :=
  t.base * (Nat.card r.label * (site p).mass)

lemma total (t : Theater) (r) :
    (∑ᶠ p : Port t, unit p r) = t.E r := by
  unfold unit site
  rw [←mul_finsum,←mul_finsum,FSum.prod]
  simp_rw [t.rows_mass]
  rw [←mul_finsum,Stage.E,t.sizeLab,Theater.base, Stage.W, FSum.prod]
  simp_rw [FSum.const]
  rw [←mul_finsum]
  ring

structure Pool (A : t.Item) where
  r : Port t → Shard
  w : Shard
  link (p) : (r p).Lift w
  P (p) : Pallet A (site p) (r p) (room t) (cut t)
  cost (p) : (P p).desk.ht ≤ A.h * t.n * unit p (r p)
  rate (p) : (A.e - slack t) * unit p (r p) ≤ (P p).desk.e

namespace Pool
variable (B : Pool A)

abbrev I := Σ p, (B.link p).I

local instance : Fintype (Port t) := Fintype.ofFinite _

abbrev Ω := ∀ i : B.I, (B.P i.1).Ω
abbrev tray (i : B.I) := Kit.st (B.P i.1).desk
abbrev desk : Desk t.P B.Ω := t.kit.box (piSt B.tray)

lemma weight :
    (∑ i : B.I, unit i.1 (B.r i.1)) = t.E B.w := by
  rw [←total, finsum_eq_sum_of_fintype,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  unfold unit
  rw [Nat.card_congr (B.link p).coord, Nat.card_prod, Nat.cast_mul,
    ←Nat.card_eq_fintype_card]
  ring

lemma cost_total : B.desk.ht ≤ A.h * t.Z B.w := by
  rw [Stage.Z,mul_comm _ (t.n:ℝ),←mul_assoc,←B.weight,Finset.mul_sum,Kit.ht_eq]
  apply (Reel.ht_pi (fun i => (B.tray i).ready)).trans
  exact Finset.sum_le_sum fun i _ =>
    (Kit.ht_eq (B.P i.1).desk).ge.trans (B.cost _)

lemma rate_total : (A.e - slack t) * t.E B.w ≤ B.desk.e := by
  rw [←B.weight,Finset.mul_sum,Kit.e_eq]
  have eq := Reel.H_tuple (fun i => (B.tray i).ready.roll) (fun _ => id)
  apply le_trans _ eq.ge
  exact Finset.sum_le_sum fun i _ => (B.rate i.1).trans (Kit.e_eq _).le

def letter (u : B.Ω) (p : Port t) (j : B.w.label) : t.Lane → ℤ :=
  (B.P p).x (u ⟨p,((B.link p).coord j).1⟩) ((B.link p).coord j).2

def signal (u : B.Ω) : (t.Pair B.w).Label :=
  fun i => (t.Pair B.w).coord.symm fun
    | .inl (l,a) => B.letter u (l,i.2) i.1 (.inl a)
    | .inr (l,a) => B.letter u (l,i.2) i.1 (.inr a)

lemma pitch (u : B.Ω) (i l a) :
    t.pitch B.w (a := t.Pair B.w) i (t.line B.w l a) (B.signal u) =
      B.letter u (l,i.2) i.1 a := by
  unfold Stage.pitch signal
  rw [AddEquiv.apply_symm_apply]
  cases a <;> rfl

lemma inj : Function.Injective B.signal := by
  intro u v e
  funext ⟨p,x⟩
  apply (B.P p).inj
  funext y a
  obtain ⟨j,k⟩ := (B.link p).coord.surjective (x,y)
  have eq : (B.letter u p j a : t.R) = (B.letter v p j a : t.R) := by
    rw [← B.pitch u (j,p.2) p.1,← B.pitch v (j,p.2) p.1,e]
  unfold letter at eq
  rw [k] at eq
  exact eq

lemma tone_letter (p j a) :
    Hue t.frame (Kit.st B.desk) (site p) (fun u => (B.letter u p j a : t.R)) := by
  let v := (B.link p).coord j
  exact (hue_pi t.frame B.tray ⟨p,v.1⟩ (fun u => ((B.P p).x u v.2 a : t.R))).mpr
    ((B.P p).hue v.2 a)

lemma tone (i l a) :
    Hue t.frame (Kit.st B.desk)
      (t.site i.2 ((t.Pair B.w).cell (t.line B.w l a)))
      (t.pitch B.w (a := t.Pair B.w) i (t.line B.w l a) ∘ B.signal) := by
  let p : Port t := (l,i.2)
  rw [show (t.Pair B.w).cell (t.line B.w l a) = t.stock.color l by cases a <;> rfl]
  exact Eq.mpr (congrArg _ (funext (fun u => B.pitch u i l a))) (B.tone_letter p i.1 a)

abbrev pile : Pile t B.w (t.Pair B.w) where
  packet := ⟨B.desk.bundle, B.signal, B.inj⟩
  tone := by
    rintro i (⟨l,a⟩|⟨l,a⟩)
    · exact B.tone i l (.inl a)
    · exact B.tone i l (.inr a)

lemma starts [WAPI] (tr : t.kit.Traffic) : A.Starts B.pile where
  cost := ((div_le_iff₀ (t.Z_pos B.w)).mpr B.cost_total).trans (le_add_of_nonneg_right (by positivity))
  rate := sub_le_iff_le_add.mp ((le_div_iff₀ (t.E_pos B.w)).mpr B.rate_total)
  tag i l := by
    let p : Port t := (l,i.2)
    let v := (B.link p).coord i.1
    have c : Costume t.frame (site p) A.sku (room t) (cut t) B.desk
        (fun u => B.letter u p i.1) :=
      ((B.P p).costume v.2).carry _ (carry_pi tr B.tray ⟨p,v.1⟩)
    rwa [show t.lineLift B.w i l ∘ B.pile.packet.signal = (fun u => B.letter u p i.1) by
      funext u a
      change (t.pitch _ _ _ (B.signal u)).valMinAbs = _
      rw [pitch]
      exact recover le_rfl (c.fit.1 u) a]

end Pool

lemma pool [WAPI] (tr : t.kit.Traffic) (h : ∀ p, InStock A (site p)) : A.Initial := by
  choose r P k using h
  obtain ⟨w,l⟩ := Shard.common r
  let B : Pool A := ⟨r,w,fun p => (l p).some,P,fun p => (k p).1,fun p => (k p).2⟩
  exact ⟨B.w, B.pile, B.starts tr⟩

end Mask
end OAI.NumberTheory.EllipticRank.ANG
end
end

/- OAI.NumberTheory.EllipticRank.Apex.Huge.Tiles -/
section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Gate Housing

namespace Huge

variable (e : Dial)

def t := e.s⁻¹ ^ 100

set_option maxRecDepth 4096 in
theorem t_pos : 0 < t e := by
  rw [t]
  exact pow_pos (inv_pos.mpr e.s_pos) 100

theorem double_pos : 0 < 2 * U e := mul_pos zero_lt_two (U_pos e)

theorem ssmall : 0 < e.s ∧ e.s ≤ 1/1000000 := ⟨e.s_pos,e.s_small⟩

theorem dim_le : (dim (I e) : ℝ) + 1 ≤ e.s⁻¹ := by
  simp [dim, I, Axis, Tag]
  nlinarith only [e.dim_big,e.d_large]

theorem trim {n : ℕ} (hn : n ≤ dim (I e) + 1) :
    1 - e.s^30 ≤ (1 - e.s^40)^n := by
  refine le_trans (b := 1 + (n : ℝ)*(-e.s^40)) ?_
    (one_add_mul_le_pow (by linarith only [e.s_half (by decide : 1 ≤ 40)]) n)
  have : (n:ℝ) ≤ e.s⁻¹ := le_trans (by exact_mod_cast hn) (dim_le e)
  have h := e.s_shift (by decide : 1+30 ≤ 40)
  rw [pow_one] at h
  linarith only [mul_le_mul_of_nonneg_left this (pow_pos e.s_pos 40).le,h]

namespace Target
variable {e} {Z : Sector (I e)} (T : Target e Z)

def n (i : I e) := ⌈2 * U e * (1+t e) / T.w i⌉₊
abbrev Key := ∀ i : I e, Fin (T.n i)
def side (i) := 2 * U e / T.n i
def center (k : T.Key) (i) := knot (2*U e) (k i)

theorem w_pos (i) : 0 < T.w i := e.eps_pos.trans_le (T.range i).1

set_option maxRecDepth 4096 in
theorem n_pos (i) : 0 < T.n i :=
  Nat.ceil_pos.mpr <| div_pos (mul_pos (double_pos e) (add_pos zero_lt_one (t_pos e))) (T.w_pos i)

set_option maxRecDepth 4096 in
theorem side_pos (i) : 0 < T.side i :=
  div_pos (double_pos e) (by exact_mod_cast T.n_pos i)

theorem side_upper (i) : (1+t e) * T.side i ≤ T.w i := by
  have h : 2 * U e * (1+t e) / T.w i ≤ T.n i := Nat.le_ceil _
  rw [div_le_iff₀ (T.w_pos i)] at h
  rw [side, ← mul_div_assoc, div_le_iff₀ (by exact_mod_cast T.n_pos i)]
  simpa [mul_comm] using h

set_option maxRecDepth 4096 in
theorem side_small (i) : T.side i ≤ e.s^100 := by
  have h : t e * T.side i ≤ 1 := by linarith only [T.side_upper i,(T.range i).2,T.side_pos i]
  rw [t,inv_pow,inv_mul_le_iff₀ (pow_pos e.s_pos 100),mul_one] at h
  exact h

set_option maxRecDepth 4096 in
theorem side_lower (i) : (1-e.s^40)*T.w i ≤ t e * T.side i := by
  have h : (T.n i:ℝ) * T.w i ≤ 2 * U e * (1+t e) + T.w i := by
    have x := T.w_pos i
    have z := t_pos e
    have u := U_pos e
    have b := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * U e * (1+t e) / T.w i)
    have p := mul_le_mul_of_nonneg_right b.le x.le
    rw [add_mul,div_mul_cancel₀ _ x.ne',one_mul] at p
    exact p
  rw [side, ← mul_div_assoc, le_div_iff₀ (by exact_mod_cast T.n_pos i), mul_assoc,
    mul_comm (T.w i)]
  refine (mul_le_mul_of_nonneg_left h (by exact (sub_nonneg.mpr (e.s_lt (by decide)).le))).trans ?_
  have a : 3 ≤ e.s^40 * t e := by exact e.s_gap (by decide) (by norm_num)
  have b : 1 ≤ U e := by exact one_le_pow₀ e.invs1
  have s := pow_pos e.s_pos 40
  linarith only [b,(T.range i).2,mul_le_mul_of_nonneg_left a (U_pos e).le,mul_pos s (U_pos e),mul_pos s (T.w_pos i)]

theorem side_eps (i) : e.eps^2 ≤ T.side i := by
  have a : e.eps/2 ≤ t e * T.side i := by
    have : 1/2 ≤ 1-e.s^40 := by linarith only [e.s_half (by decide : 1 ≤ 40)]
    linarith only [mul_le_mul this (T.range i).1 e.eps_pos.le (by linarith only [this]),T.side_lower i]
  rw [t,inv_pow,le_inv_mul_iff₀ (pow_pos e.s_pos _)] at a
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left (e.ssmall_mul (by decide : 100 < 1000000) (by norm_num : (2:ℝ) ≤ 1000000)) e.eps_pos.le]) a

theorem bound (k : T.Key) (i) : |T.center k i| + T.side i/2 ≤ U e := by
  simpa [center,side] using abs_knot_add (double_pos e) (k i)

theorem center_le (k : T.Key) (i) : |T.center k i| ≤ U e := by
  linarith [T.bound k i, T.side_pos i]

def tile (k : T.Key) := Sector.ofRect (T.center k) T.side T.side_pos

open Set MeasureTheory

theorem cover :
    (source e : Set (Slope (I e))) ⊆ ⋃ k, (T.tile k : Set (Slope (I e))) := by
  intro x hx
  choose k hk using fun i => knot_cover (double_pos e) (T.n_pos i)
    (x := x i) (by simpa using hx i)
  exact mem_iUnion.mpr ⟨k,hk⟩

theorem tiles_lower : (source e).mass ≤ ∑ k, (T.tile k).mass :=
  (measureReal_mono T.cover).trans (measureReal_iUnion_fintype_le _)

theorem apart : Pairwise (Function.onFun Disjoint
    (fun k => interior (T.tile k : Set (Slope (I e))))) := by
  intro k j h
  rw [Function.onFun,Set.disjoint_left]
  intro x hx hy
  apply h
  have hx' : x ∈ interior (rect (T.center k) T.side) := hx
  funext i
  exact knot_unique (rect_interior.mp hx' i) (interior_subset hy i)

theorem tiles_upper : (∑ k, (T.tile k).mass) ≤ 1 := by
  have mass_int (K : Sector (I e)) :
      K.mass = (angular _).real (interior (K : Set (Slope (I e)))) := by
    rw [Sector.mass,measureReal_def,measureReal_def,
      measure_interior_of_null_frontier (angular_frontier K.convex)]
  simp_rw [mass_int]
  rw [← measureReal_iUnion_fintype T.apart (fun _ => isOpen_interior.measurableSet)]
  exact measureReal_le_one

end Target
end Huge
end OAI.NumberTheory.EllipticRank.Apex
end
end

/- OAI.NumberTheory.EllipticRank.Apex.Huge.Radii -/
section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Gate Housing

namespace Huge

variable (e : Dial)

variable {e}

theorem rad_le {p : Mom (I e)} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, |p i| ≤ r) :
    radius p ≤ e.s⁻¹ * r := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (inv_nonneg.mpr e.s_pos.le) hr)
  rw [radius_sq,mul_pow]
  calc
    _ ≤ ∑ _i : Option (I e), r^2 := Finset.sum_le_sum fun i _ =>
      sq_le_sq.mpr ((h i).trans (le_abs_self _))
    _ = dim (I e) * r^2 := by simp [dim]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact (le_add_of_nonneg_right zero_le_one).trans ((dim_le e).trans (le_self_pow₀ e.invs1 (by decide)))) (sq_nonneg _)

end Huge

def Huge.over {e : Dial} (c : Slope (Huge.I e)) := (1 + e.s^50) * radius (dir c)

namespace Huge
variable {e : Dial}

theorem one_over (c : Slope (I e)) : 1 ≤ Huge.over c := by
  exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (pow_nonneg e.s_pos.le _)) (one_le_radius_dir c)

theorem over_pos (c : Slope (I e)) : 0 < Huge.over c := zero_lt_one.trans_le (one_over _)

def Close (c : Slope (I e)) (p : Mom (I e)) :=
  ∀ i, |p i - dir c i| ≤ e.s^60 * radius (dir c)

theorem near {c : Slope (I e)} {p} (h : Close c p) :
    radius p ∈ Set.Icc ((1-e.s^40)*Huge.over c) (Huge.over c) := by
  have diff : |radius p - radius (dir c)| ≤ e.s^50 * radius (dir c) := by
    have a : |radius p - radius (dir c)| ≤ radius (p - dir c) := abs_norm_sub_norm_le _ _
    refine (a.trans (rad_le (mul_nonneg (pow_nonneg e.s_pos.le _) (radius_nonneg _)) h)).trans ?_
    rw [← mul_assoc,mul_comm e.s⁻¹]
    exact mul_le_mul_of_nonneg_right (by simpa only [pow_one] using e.s_shift (by decide : 1+50 ≤ 60)) (radius_nonneg _)
  have t : 2 * e.s^50 ≤ e.s^40 := by exact e.scut (by decide) (by norm_num)
  constructor <;> (unfold Huge.over; linarith only [(abs_le.mp diff).1,(abs_le.mp diff).2,mul_le_mul_of_nonneg_right t (radius_nonneg (dir c)),mul_nonneg (mul_nonneg (pow_nonneg e.s_pos.le 40) (pow_nonneg e.s_pos.le 50)) (radius_nonneg (dir c))])

theorem sandwich (K : Sector (I e)) (c w : Slope (I e)) (h : (K : Set (Slope (I e))) = rect c w)
    (hw : ∀ i, 0 < w i) (hn : ∀ x ∈ K, Close c (dir x)) :
    dens (I e) (Huge.over c) * (∏ i, w i) ≤ K.mass ∧
    (1-e.s^30)*K.mass ≤ dens (I e) (Huge.over c) * (∏ i, w i) := by
  rw [← volume_rect c w (fun i => (hw i).le), ← h]
  refine ⟨angular_lower K.compact.measurableSet _ (over_pos _) (fun _ hx => (near (hn _ hx)).2),
    ?_⟩
  have h40 : 0 < 1-e.s^40 := by exact sub_pos.mpr (e.s_lt (by decide))
  calc
    _ ≤ (1-e.s^40)^(dim (I e)+1) * K.mass :=
      mul_le_mul_of_nonneg_right (trim e le_rfl) K.mass_pos.le
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left
        (angular_upper K.compact.measurableSet K.compact.measure_lt_top.ne _
          (mul_pos h40 (over_pos c)) (fun _ hx => (near (hn _ hx)).1))
        (pow_nonneg h40.le _)).trans ?_
      exact le_of_eq (by unfold dens; rw [mul_pow]; field_simp; rfl)

namespace Target

variable {Z : Sector (I e)} (T : Target e Z)

def Rx (k : T.Key) := Huge.over (T.center k)
def Ry := Huge.over T.c

theorem rx_small (k : T.Key) : T.Rx k ≤ e.s⁻¹ ^ 25 := by
  have a : radius (dir (T.center k)) ≤ e.s⁻¹ * U e := by
    apply rad_le (U_pos e).le
    rintro (_|i)
    · rw [dir_none]; rw [abs_one]; exact one_le_pow₀ e.invs1
    · exact T.center_le _ _
  have b : 1 + e.s ^ 50 ≤ 2 := by linarith only [e.s_half (by decide : 1 ≤ 50)]
  unfold Rx Huge.over
  refine (mul_le_mul b a (radius_nonneg _) (by norm_num)).trans ?_
  unfold U; rw [← pow_succ']; exact e.up_s (by decide) (by norm_num)

theorem far_c : e.s⁻¹ ^ 500 ≤ radius (dir T.c) := by
  obtain ⟨i,h⟩ := T.far
  exact (h.trans (le_abs_self _)).trans (abs_le_radius (dir T.c) (some i))

theorem y_threshold : e.s⁻¹ ^ 30 ≤ e.s ^ 60 * radius (dir T.c) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left T.far_c (pow_pos e.s_pos 60).le)
  rw [inv_pow e.s 500,← div_eq_mul_inv,le_div_iff₀ (pow_pos e.s_pos _),mul_comm]
  exact e.s_shift (by decide)

theorem ratio_min (k : T.Key) : e.s⁻¹ ^ 300 ≤ T.Ry / T.Rx k := by
  rw [le_div_iff₀ (show 0 < T.Rx k from over_pos _)]
  unfold Ry Huge.over
  refine le_trans ?_ (le_mul_of_one_le_left (radius_nonneg _) (by exact le_add_of_nonneg_right (pow_nonneg e.s_pos.le _)))
  exact (mul_le_mul_of_nonneg_left (T.rx_small k) (by positivity)).trans
    ((by rw [← pow_add]; exact pow_le_pow_right₀ e.invs1 (by decide) : _ ≤ e.s⁻¹ ^ 500).trans T.far_c)

theorem target_upper :
    (1-e.s^30)*Z.mass ≤ dens (I e) T.Ry * ∏ i, T.w i := by
  refine (sandwich Z _ _ T.eq T.w_pos ?_).2
  intro x hx
  change x ∈ (Z : Set (Slope (I e))) at hx
  rw [T.eq] at hx
  intro i
  refine le_trans ?_ T.y_threshold
  have : 1 ≤ e.s⁻¹ ^ 30 := by exact one_le_pow₀ e.invs1
  match i with
  | none => simpa using (zero_le_one.trans this)
  | some i =>
    rw [dir_some, dir_some]
    linarith only [hx i, (T.range i).2, this]

theorem tile_mass (k : T.Key) :
    dens (I e) (T.Rx k) * (∏ i, T.side i) ≤ (T.tile k).mass ∧
    (1-e.s^30)*(T.tile k).mass ≤ dens (I e) (T.Rx k) * (∏ i, T.side i) := by
  apply sandwich _ _ _ rfl T.side_pos
  intro x hx
  have := one_le_radius_dir (T.center k)
  intro i
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) this)
  match i with
  | none => simp; positivity
  | some i => exact (hx i).trans (by linarith only [T.side_small i,e.spow (by decide : 60 ≤ 100),T.side_pos i])

end Target
end Huge
end OAI.NumberTheory.EllipticRank.Apex
end
end

/- OAI.NumberTheory.EllipticRank.Apex.Huge.Rows -/
section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Gate Housing

namespace Huge

variable (e : Dial)

theorem card_lt : Fintype.card (I e) ≤ dim (I e) + 1 := by simp [dim]

theorem tmin : 1 ≤ t e := by exact one_le_pow₀ e.invs1
theorem trim30 : 0 < 1-e.s^30 := by exact sub_pos.mpr (e.s_lt (by decide))
theorem trim40 : 0 < 1-e.s^40 := by exact sub_pos.mpr (e.s_lt (by decide))

namespace Target

variable {e} {Z : Sector (I e)} (T : Target e Z)

def A (k : T.Key) := (T.Ry/T.Rx k) ^ (dim (I e)+1) / t e ^ dim (I e)

set_option maxRecDepth 4096 in
theorem Amin (k : T.Key) : t e ≤ T.A k := by
  rw [A, le_div_iff₀ (pow_pos (t_pos e) _), ← pow_succ']
  apply pow_le_pow_left₀ (t_pos e).le
  refine le_trans ?_ (T.ratio_min k)
  exact pow_le_pow_right₀ e.invs1 (by decide)

theorem prod_width :
    (1-e.s^30) * (∏ i, T.w i) ≤ t e ^ (Fintype.card (I e)) * ∏ i, T.side i := by
  refine (mul_le_mul_of_nonneg_right (trim e (card_lt e))
    (Finset.prod_nonneg fun _ _ => (T.w_pos _).le)).trans ?_
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_const,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (trim40 e).le (T.w_pos _).le)
    (fun _ _ => T.side_lower _)

set_option maxRecDepth 4096 in
theorem relative (k : T.Key) :
    (1-e.s^30)^2 * (T.A k * t e) * Z.mass ≤ (T.tile k).mass := by
  have ta := (t_pos e).trans_le (T.Amin k)
  have dy := dens_pos (I e) (show 0 < T.Ry from over_pos _)
  calc
    _ = (T.A k * t e) * ((1-e.s^30) * ((1-e.s^30)*Z.mass)) := by ring
    _ ≤ (T.A k * t e) * ((1-e.s^30) * (dens (I e) T.Ry * ∏ i, T.w i)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left T.target_upper (trim30 e).le)
        (mul_pos ta (t_pos e)).le
    _ = (T.A k * t e * dens (I e) T.Ry) * ((1-e.s^30) * ∏ i, T.w i) := by ring
    _ ≤ (T.A k * t e * dens (I e) T.Ry) * (t e ^ Fintype.card (I e) * ∏ i, T.side i) :=
      mul_le_mul_of_nonneg_left T.prod_width (mul_pos (mul_pos ta (t_pos e)) dy).le
    _ = dens (I e) (T.Rx k) * (∏ i, T.side i) := by
      rw [← mul_assoc]
      congr 1
      rw [A, dens, dens, div_pow]
      have : t e ^ dim (I e) = t e ^ Fintype.card (I e) * t e := by simp [dim,pow_succ]
      rw [this]
      have hy : 0 < T.Ry := over_pos _
      have := t_pos e
      field_simp
    _ ≤ _ := (T.tile_mass k).1

def rows (k : T.Key) := ⌊l e * (T.tile k).mass / Z.mass⌋₊

set_option maxRecDepth 4096 in
private theorem weaken (k : T.Key) :
    (1 - q e) * (1+t e) * (1+T.A k) + 1 ≤ (1-e.s^30)^2 * (T.A k * t e) := by
  have a : 4*e.s^30 ≤ q e := by exact e.scut (by decide) (by norm_num)
  have b : 10 ≤ q e * t e := by exact e.s_gap (by decide) (by norm_num)
  have a0 := T.Amin k
  have t0 := tmin e
  have g : 1 - q e/2 ≤ (1-e.s^30)^2 := by nlinarith only [a, sq_nonneg (e.s^30)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right g (mul_nonneg ((t_pos _).le.trans a0) (t_pos _).le))
  have qp : 0 ≤ q e := by unfold q; positivity
  linarith only [a0,t0,mul_nonneg qp (show 0 ≤ 1 + t e + T.A k by linarith),
    mul_le_mul_of_nonneg_right b ((t_pos _).le.trans a0)]

theorem rows_ge (k : T.Key) :
    (1 - q e) * l e * (1+t e) * (1+T.A k) ≤ T.rows k := by
  have h : _ ≤ l e * (T.tile k).mass / Z.mass := (le_div_iff₀ Z.mass_pos).mpr
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (T.relative k) (by positivity) :
      l e * ((1-e.s^30)^2 * (T.A k * t e)) * Z.mass ≤ _)
  have g := (mul_le_mul_of_nonneg_left (T.weaken k) (Nat.cast_nonneg (l e))).trans h
  have fl := Nat.lt_floor_add_one (l e * (T.tile k).mass / Z.mass)
  have : (1:ℝ) ≤ l e := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (l e))
  unfold rows
  linarith only [g,fl,this]

def rowMap : (Σ k, Fin (T.rows k)) ↪ Fin (m e Z) :=
  Nonempty.some (by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_sigma, Fintype.card_fin]
    rw [← Nat.cast_le (α := ℝ), Nat.cast_sum]
    calc
      _ ≤ ∑ k, l e * (T.tile k).mass / Z.mass :=
        Finset.sum_le_sum fun k _ => Nat.floor_le
          (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (T.tile k).mass_pos.le) Z.mass_pos.le)
      _ ≤ m e Z := by
        rw [← Finset.sum_div, ← Finset.mul_sum, div_le_iff₀ Z.mass_pos]
        exact (mul_le_of_le_one_right (Nat.cast_nonneg _) T.tiles_upper).trans (m_lower e Z))

end Target
end Huge
end OAI.NumberTheory.EllipticRank.Apex
end
end

/- OAI.NumberTheory.EllipticRank.Apex.Huge.Fuel -/
section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Gate Housing

namespace Huge

variable (e : Dial)

theorem δ_pos : 0 < δ e := pow_pos e.eps_pos _

def F := e.s⁻¹ ^ 30

theorem F_pos : 0 < F e := pow_pos (inv_pos.mpr e.s_pos) _

theorem source_cone {p : Mom (I e)} :
    p ∈ (source e).cone ↔ 0 ≤ p none ∧ ∀ i, |p (some i)| ≤ p none * U e := by
  rw [Sector.cone_rect (c := 0) (w := fun _ => 2 * U e) rfl]
  simp [show p none * (2 * U e) / 2 = p none * U e by ring]

namespace Target

variable {e} {Z : Sector (I e)} (T : Target e Z)

def fuel : Sector (I e) :=
  Sector.ofRect (fun i => T.c i / δ e) (fun _ => 2 * F e / δ e)
    (fun _ => div_pos (mul_pos zero_lt_two (F_pos e)) (δ_pos e))

theorem fuel_cone {p : Mom (I e)} :
    p ∈ T.fuel.cone ↔ 0 ≤ p none ∧ ∀ i,
      |p (some i) - p none / δ e * T.c i| ≤ p none / δ e * F e := by
  rw [fuel,Sector.cone_rect (Sector.coe_ofRect ..)]
  simp [show ∀ a x d : ℝ, a * (x/d) = a/d*x by intros; ring,
    show p none / δ e * (2 * F e) / 2 = p none / δ e * F e by ring]

private theorem share {c f q x y b : ℝ} (hc : 10*f ≤ q*c) (hf : 1 ≤ f)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hx : |x| ≤ f) (hy : |y-b*c| ≤ b*f)
    (hz : |x+y-c| ≤ 1) :
    1-q ≤ b ∧ b ≤ 1+q := by
  have cf : f < c := by have p := pos_of_mul_pos_right (lt_of_lt_of_le (by linarith : 0 < 10*f) hc) hq0.le; linarith only [hc,hf,mul_le_of_le_one_left p.le hq1]
  rw [abs_le] at hx hy hz
  constructor
  · apply le_of_mul_le_mul_right _ (show 0 < c+f by linarith)
    linarith [mul_nonneg hq0.le (show 0 ≤ f by linarith)]
  · apply le_of_mul_le_mul_right _ (show 0 < c-f by linarith)
    linarith [mul_le_mul_of_nonneg_right hq1 (show 0 ≤ f by linarith)]

theorem range_problem :
    (problem e T.fuel Z).Range ((1-q e)*δ e) ((1+q e)*δ e) := by
  intro _ _ _ _ x hx y hy hz h
  obtain ⟨i,hi⟩ := T.far
  obtain ⟨hx0,hx⟩ := (source_cone e).mp hx
  obtain ⟨hy0,hy⟩ := T.fuel_cone.mp hy
  have g : |x (some i) + y (some i) - T.c i| ≤ T.w i / 2 := by
    simpa only [h,one_mul] using! ((Sector.cone_rect T.eq).mp hz).2 i
  have hx1 : x none ≤ 1 := h ▸ le_add_of_nonneg_right hy0
  rw [Set.mem_Icc, ← le_div_iff₀ (δ_pos e), ← div_le_iff₀ (δ_pos e)]
  refine share ?_ ?_ ?_ ?_ ?_ (hy i) (g.trans (by linarith only [(T.range i).2]))
  · apply le_trans _ (mul_le_mul_of_nonneg_left hi (pow_pos e.s_pos 20).le)
    unfold F
    rw [inv_pow e.s 500,← div_eq_mul_inv,le_div_iff₀ (pow_pos e.s_pos _),mul_assoc,mul_comm (e.s⁻¹^30)]
    apply (mul_le_mul_of_nonneg_left (e.s_shift (by decide : 30+21 ≤ 500)) (by norm_num : (0:ℝ) ≤ 10)).trans
    exact e.scut (by decide) (by norm_num)
  · exact one_le_pow₀ e.invs1
  · exact pow_pos e.s_pos _
  · exact pow_le_one₀ e.s_pos.le e.s1
  · exact (hx i).trans (by exact (mul_le_of_le_one_left (U_pos e).le hx1).trans (pow_le_pow_right₀ e.invs1 (by decide)))

end Target
end Huge
end OAI.NumberTheory.EllipticRank.Apex
end
end

/- OAI.NumberTheory.EllipticRank.Apex.Huge.Plan -/
section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Gate Housing

namespace Huge

variable (e : Dial)

open ACT

def h := e.eps ^ 4
def P := e.eps⁻¹ ^ 10

def spec : Spec (I e) := ⟨q e, h e, δ e, P e, {none}⟩

def simple {ι : Type} [Fintype ι] (A : Problem ι) : Grouping A where
  X := A.X
  Y := A.Y
  Z := A.Z
  gx := id
  gy := id
  gz := id
  E := A.edge

def chi : Face (I e) := (δ e)⁻¹ • coord none

theorem spec_ok : (spec e).Valid where
  q_pos := pow_pos e.s_pos _
  q_le := show q e ≤ _ by exact (e.spow1 (by decide)).trans (e.s_small.trans (by norm_num))
  h_pos := pow_pos e.eps_pos _
  h_le := show h e ≤ q e by exact (pow_le_of_le_one e.eps_pos.le e.eps1 (by decide : (4:ℕ) ≠ 0)).trans (e.eps_hi (by decide))
  δ_pos := δ_pos e
  δ_le := show δ e ≤ q e*h e by unfold δ q h; rw [show (6:ℕ) = 2+4 from rfl,pow_add]; exact mul_le_mul_of_nonneg_right ((pow_le_of_le_one e.eps_pos.le e.eps1 (by decide : (2:ℕ) ≠ 0)).trans (e.eps_hi (by decide))) (pow_pos e.eps_pos 4).le
  P_ge := show 1/q e ≤ P e by rw [one_div]; exact (inv_anti₀ e.eps_pos (e.eps_hi (by decide : 20 ≤ 1000000))).trans (le_self_pow₀ e.loweps1 (by decide))
  axes_card := by simp [spec]
  axes_none := by simp [spec]

namespace Target

variable {e} {Z : Sector (I e)} (T : Target e Z)

abbrev G := simple (problem e T.fuel Z)

def D (k : T.Key) : Mom (I e)
  | none => δ e
  | some i => T.c i - T.center k i

def width : Mom (I e)
  | none => h e
  | some i => (1-e.s^40)*T.side i

def fee (k : T.Key) (p : Mom (I e)) :=
  ∑ i, tangent (T.center k i) (p (some i))

def dot (k : T.Key) (p : Mom (I e)) :=
  ∑ i, 2*T.center k i * p (some i)

theorem charge (k : T.Key) (p r) :
    T.fee k p + T.dot k r = T.fee k (p+r) := by
  unfold fee dot
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.add_apply]
  unfold tangent
  ring

def B (k : T.Key) : Block T.G where
  I := Fin (l e)
  R := Fin (T.rows k)
  J := Unit
  x i _ := i
  y r i := (T.rowMap ⟨k,r⟩,i)
  z r _ := T.rowMap ⟨k,r⟩
  t := t e
  C _ := dir (T.center k)
  D := T.D k
  w := T.width
  Rx := T.Rx k
  Ry := T.Ry
  χ := chi e
  fx _ _ := T.fee k
  fy _ _ := T.dot k
  fz _ _ := T.fee k

variable {T} {k : T.Key} {p : Mom (I e)}

theorem xbox (hp : p ∈ (T.B k).bx ()) :
    |p none - 1| ≤ h e / 2 ∧
    ∀ i, |p (some i) - T.center k i| ≤ (1-e.s^40)*T.side i/2 :=
  ⟨hp none, fun _ => hp _⟩

theorem xtrim (hp : p ∈ (T.B k).bx ()) (i) :
    |p (some i) - T.center k i| < T.side i/2 :=
  ((xbox hp).2 i).trans_lt (by
    linarith only [mul_pos (pow_pos e.s_pos 40) (T.side_pos i)])

theorem x_select (hp : p ∈ (T.B k).bx ()) (j : T.Key)
    (g : T.fee k p ≤ T.fee j p) : k = j := by
  have a (i) := tangent_knot (i := k i) (x := p (some i)) (w := 2*U e) (xtrim hp i) (j i)
  funext i
  by_contra ne
  exact g.not_gt (Finset.sum_lt_sum (fun i _ => (a i).1) ⟨i,Finset.mem_univ _,
    (a i).1.lt_of_ne (fun h => ne ((a i).2 h))⟩)

theorem xcover (hp : p ∈ (T.B k).bx ()) : p ∈ (source e).cone := by
  have ph := (xbox hp).1
  refine (source_cone e).mpr ⟨by unfold h at ph; linarith only [(abs_le.mp ph).1,e.eps_half (by decide : 1 ≤ 4)], ?_⟩
  intro i
  have g : (1 - p none) * U e ≤ e.s^40 * T.side i / 2 := by
    refine (mul_le_mul_of_nonneg_right (show 1 - p none ≤ h e / 2 by linarith only [(abs_le.mp ph).1])
      (U_pos e).le).trans ?_
    have s : e.eps * U e ≤ e.s^40 := by
      exact (mul_le_mul_of_nonneg_right (e.eps_hi (by decide : 60 ≤ 1000000)) (U_pos e).le).trans (e.s_shift (by decide))
    have a := (mul_le_mul_of_nonneg_left s (sq_nonneg e.eps)).trans
      (mul_le_mul_of_nonneg_right (T.side_eps i) (pow_pos e.s_pos 40).le)
    unfold h
    rw [mul_comm (e.s^40)]; linarith only [a,mul_le_mul_of_nonneg_right (e.epspow (by decide : 3 ≤ 4)) (U_pos e).le]
  linarith only [g,T.bound k i,(xbox hp).2 i, abs_sub_abs_le_abs_sub (p (some i)) (T.center k i)]

theorem xrad (hp : p ∈ (T.B k).bx ()) : radius p ≤ T.Rx k := by
  refine (near ?_).2
  intro i
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_radius_dir _))
  match i with
  | none => exact (xbox hp).1.trans (by unfold h; exact (half_le_self (pow_pos e.eps_pos _).le).trans ((pow_le_of_le_one e.eps_pos.le e.eps1 (by decide : (4:ℕ) ≠ 0)).trans (e.eps_hi (by decide))))
  | some i => exact (xtrim hp i).le.trans (by exact (half_le_self (T.side_pos i).le).trans ((T.side_small i).trans (e.spow (by decide))))

theorem yhigh (hp : p ∈ (T.B k).by' (spec e)) :
    |p none - δ e| ≤ h e/8 * δ e := by
  refine (hp none).trans ?_
  rw [Block.wy, ite_eq_left (spec_ok e).axes_none]
  change 6*h e / P e / 2 ≤ _
  unfold P h δ
  rw [inv_pow, div_inv_eq_mul]
  linarith only [e.ecut (by decide : 10 < 14) (by norm_num : (24:ℝ) ≤ 1000000)]

theorem ylevel (hp : p ∈ (T.B k).by' (spec e)) :
    |p none / δ e - 1| ≤ h e/8 := by
  rw [div_sub_one (δ_pos e).ne', abs_div, abs_of_pos (δ_pos e), div_le_iff₀ (δ_pos e)]
  exact yhigh hp

set_option maxRecDepth 4096 in
theorem yclose (hp : p ∈ (T.B k).by' (spec e)) (i) :
    |p (some i) - T.c i| ≤ F e / 4 := by
  have a := hp (some i)
  rw [Block.wy, ite_eq_right (by simp [spec])] at a
  have g : |p (some i) - (T.c i - T.center k i)| ≤ 1 := by
    refine a.trans ?_
    change t e * ((1-e.s^40)*T.side i)/2 ≤ _
    rw [mul_left_comm]
    have : t e * T.side i ≤ 1 := by
      linarith only [T.side_pos i,T.side_upper i,(T.range i).2]
    linarith only [this,mul_nonneg (pow_nonneg e.s_pos.le 40) (mul_pos (t_pos e) (T.side_pos i)).le]
  have f : 1 + U e ≤ F e / 4 := by
    calc
      _ ≤ 2 * U e := by have : 1 ≤ U e := by exact one_le_pow₀ e.invs1
                        linarith
      _ ≤ _ := by unfold F U; linarith only [e.up_s (by decide : 20 < 30) (by norm_num : (8:ℝ) ≤ 1000000)]
  have a₀ := abs_le.mp g
  have a₁ := abs_le.mp (T.center_le k i)
  rw [abs_le]
  constructor <;> linarith only [a₀.1,a₀.2,a₁.1,a₁.2,f]

theorem ycover (hp : p ∈ (T.B k).by' (spec e)) : p ∈ T.fuel.cone := by
  have v := ylevel hp
  have r : 1/2 ≤ p none / δ e := by unfold h at v; linarith only [(abs_le.mp v).1,e.eps_half (by decide : 1 ≤ 4)]
  refine T.fuel_cone.mpr ⟨by linarith only [(le_div_iff₀ (δ_pos e)).mp r,δ_pos e], fun i => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right r (F_pos e).le)
  have b : |(p none / δ e - 1) * T.c i| ≤ F e / 4 := by
    rw [abs_mul]
    refine (mul_le_mul v (T.bounded i) (abs_nonneg _) ((abs_nonneg _).trans v)).trans ?_
    unfold h F
    rw [← div_eq_mul_inv,div_le_iff₀ e.eps_pos]
    have a : (1:ℝ) ≤ e.s⁻¹^30 := one_le_pow₀ e.invs1
    linarith only [mul_le_mul_of_nonneg_right a e.eps_pos.le,pow_le_of_le_one e.eps_pos.le e.eps1 (by decide : (4:ℕ) ≠ 0),e.eps_pos]
  have u := abs_le.mp (yclose hp i)
  have v' := abs_le.mp b
  rw [abs_le]
  constructor <;> linarith only [u.1,u.2,v'.1,v'.2]

theorem yrad (hp : p ∈ (T.B k).by' (spec e)) : radius p ≤ T.Ry := by
  refine (near ?_).2
  intro i
  refine le_trans ?_ T.y_threshold
  change _ ≤ F e
  match i with
  | none =>
      have a := yhigh hp
      have b : h e / 8 * δ e ≤ δ e := by exact mul_le_of_le_one_left (δ_pos e).le (by unfold h; linarith only [e.eps_half (by decide : 1 ≤ 4)])
      have c : δ e ≤ 1 := by exact pow_le_one₀ e.eps_pos.le e.eps1
      have d : 1 ≤ F e := by exact one_le_pow₀ e.invs1
      rw [dir_none]
      rw [abs_le]; constructor <;> linarith only [(abs_le.mp a).1,(abs_le.mp a).2,b,c,d]
  | some i => exact (yclose hp i).trans (by linarith only [F_pos e])

theorem zcover (hp : p ∈ (T.B k).bz (spec e) ()) : p ∈ Z.cone := by
  have hp0 : |p none - 1| ≤ h e := by
    have a := hp none
    rw [Block.wz, ite_eq_left (spec_ok e).axes_none] at a
    change |p none - (1+δ e)| ≤ h e/2 at a
    have b : δ e ≤ h e/2 := by unfold δ h; linarith only [e.ecut (by decide : 4 < 6) (by norm_num : (2:ℝ) ≤ 1000000)]
    rw [abs_le]; constructor <;> linarith only [(abs_le.mp a).1,(abs_le.mp a).2,b,δ_pos e]
  refine (Sector.cone_rect T.eq).mpr ⟨by unfold h at hp0; linarith only [(abs_le.mp hp0).1,e.eps_half (by decide : 1 ≤ 4)], fun i => ?_⟩
  have a : |p (some i) - T.c i| ≤ (1-e.s^40)*T.w i/2 := by
    have b := hp (some i)
    rw [Block.wz, ite_eq_right (by simp [spec])] at b
    change |p (some i) - (T.center k i + (T.c i - T.center k i))| ≤
      (1+t e)*((1-e.s^40)*T.side i)/2 at b
    rw [add_sub_cancel, mul_left_comm] at b
    exact b.trans <| div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (T.side_upper i) (trim40 e).le) zero_le_two
  have b : |(p none-1)*T.c i| ≤ e.s^40*T.w i/4 := by
    rw [abs_mul]
    refine (mul_le_mul hp0 (T.bounded i) (abs_nonneg _) ((abs_nonneg _).trans hp0)).trans ?_
    unfold h
    rw [← div_eq_mul_inv,div_le_iff₀ e.eps_pos]
    have a := mul_le_mul_of_nonneg_left (T.range i).1 (pow_pos e.s_pos 40).le
    have u := e.ssmall_mul (by decide : 40 < 1000000) (by norm_num : (4:ℝ) ≤ 1000000)
    linarith only [mul_le_mul_of_nonneg_right a e.eps_pos.le,mul_le_mul_of_nonneg_right u (sq_nonneg e.eps),e.epspow (by decide : 3 ≤ 4)]
  have c : (1-p none)*T.w i ≤ e.s^40/2*T.w i := by
    apply mul_le_mul_of_nonneg_right _ (T.w_pos i).le
    exact (show 1-p none ≤ h e by linarith only [(abs_le.mp hp0).1]).trans (by unfold h; linarith only [e.ssmall_mul (by decide : 40 < 1000000) (by norm_num : (2:ℝ) ≤ 1000000),pow_le_of_le_one e.eps_pos.le e.eps1 (by decide : (4:ℕ) ≠ 0)])
  rw [abs_le] at a b ⊢
  constructor <;> linarith only [a.1,a.2,b.1,b.2,c]

end Target
end Huge
end OAI.NumberTheory.EllipticRank.Apex
end
end
