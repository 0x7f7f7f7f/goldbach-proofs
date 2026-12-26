import Conjectures.Bsd.ClosureApexGateW28Reserve.AGMass
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase29
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase28
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase24
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGOrd
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase26
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGHost

/- SPDX-License-Identifier: Apache-2.0
   Adapted from OpenAI, openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Each section below identifies its upstream module. -/

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate.Dial
variable (d : Dial)
theorem N1 : (1:ℝ) ≤ d.N := le_trans (by norm_num) d.N_large
theorem H1 : 1 ≤ d.I.H := le_trans (by norm_num) d.H_large
theorem Gbig : (1000000:ℝ) ≤ d.I.G := by exact_mod_cast d.I.G_lower
theorem L0 : 0 ≤ d.I.L := d.I.L_pos.le
theorem L20 : 0 ≤ 2*d.I.L := mul_nonneg (by norm_num) d.L0
theorem dust0 : 0 < d.I.dust := inv_pos.mpr d.I.H_pos
theorem dust1 : d.I.dust ≤ 1 := d.I.dust_le_one
theorem s1 : d.s ≤ 1 := d.s_small.trans (by norm_num)
theorem spow {j k : ℕ} (h : j ≤ k) : d.s^k ≤ d.s^j :=
  pow_le_pow_of_le_one d.s_pos.le d.s1 h
theorem spow1 {k : ℕ} (h : 1 ≤ k) : d.s^k ≤ d.s := by
  simpa only [pow_one] using d.spow h
theorem eps_le_s : d.eps ≤ d.s := d.eps_s.trans (d.spow1 (by decide))
theorem eps1 : d.eps ≤ 1 := d.eps_le_s.trans d.s1
theorem epspow {j k : ℕ} (h : j ≤ k) : d.eps^k ≤ d.eps^j :=
  pow_le_pow_of_le_one d.eps_pos.le d.eps1 h
theorem GN {k : ℕ} (h : k ≤ 10000) : (d.I.G:ℝ)^k ≤ d.N :=
  (pow_le_pow_right₀ d.I.G_one h).trans d.G_N
theorem GM {k : ℕ} (h : k ≤ 64) : (d.I.G:ℝ)^k ≤ d.I.M :=
  (pow_le_pow_right₀ d.I.G_one h).trans d.I.G_le
theorem MH {k : ℕ} (h : k ≤ 100000) : (d.I.M:ℝ)^k ≤ d.I.H :=
  (pow_le_pow_right₀ d.I.M_one h).trans d.M_H
theorem MleH : (d.I.M:ℝ) ≤ d.I.H := by simpa only [pow_one] using d.MH (k:=1) (by decide)
theorem Npow {i j : ℕ} (h : i < j) {c : ℝ} (hc : c ≤ 1000000) :
    c * (d.N:ℝ)^i ≤ (d.N:ℝ)^j := by
  apply (mul_le_mul_of_nonneg_right (hc.trans d.N_large) (by positivity : (0:ℝ) ≤ (d.N:ℝ)^i)).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ d.N1 h
theorem Nn {k : ℕ} (h : k ≤ 10000) : (d.N:ℝ)^k ≤ d.n :=
  (pow_le_pow_right₀ d.N1 h).trans d.N_n
theorem NH {k : ℕ} (h : k ≤ 10000) : (d.N:ℝ)^k ≤ d.I.H :=
  (d.Nn h).trans d.n_H
theorem Hs {k : ℕ} (h : k ≤ 10000) : d.I.H^k ≤ d.s⁻¹ :=
  (pow_le_pow_right₀ d.H1 h).trans d.H_s
theorem Ns {k : ℕ} (h : k ≤ 10000) : (d.N:ℝ)^k * d.s ≤ 1 := by
  have a := (d.NH h).trans ((le_self_pow₀ d.H1 (by decide : (10000:ℕ) ≠ 0)).trans d.H_s)
  rw [← one_div] at a
  exact (le_div_iff₀ d.s_pos).mp a

theorem reduce_power {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/1000000)
    {j k : ℕ} (h : j < k) {c : ℝ} (hc : c ≤ 1000000) :
    c*x^k ≤ x^j := by
  have h1 := hx'.trans (by norm_num : (1:ℝ)/1000000 ≤ 1)
  have c1 : 1000000*x ≤ 1 := by linarith only [hx']
  have v := pow_le_pow_of_le_one hx.le h1 h
  rw [pow_succ] at v
  exact (mul_le_mul hc v (pow_nonneg hx.le _) (by norm_num)).trans
    (by linarith only [mul_le_mul_of_nonneg_right c1 (pow_nonneg hx.le j)])
theorem scut {i j : ℕ} (h : i < j) {c : ℝ} (hc : c ≤ 1000000) : c*d.s^j ≤ d.s^i :=
  reduce_power d.s_pos d.s_small h hc
theorem ecut {i j : ℕ} (h : i < j) {c : ℝ} (hc : c ≤ 1000000) : c*d.eps^j ≤ d.eps^i :=
  reduce_power d.eps_pos (d.eps_le_s.trans d.s_small) h hc
theorem dcut {i j : ℕ} (h : i < j) {c : ℝ} (hc : c ≤ 1000000) : c*d.I.dust^j ≤ d.I.dust^i :=
  reduce_power d.dust0 (by rw [one_div]; exact inv_anti₀ (by norm_num) d.H_large) h hc
theorem dustpow {i j : ℕ} (h : i ≤ j) : d.I.dust^j ≤ d.I.dust^i :=
  pow_le_pow_of_le_one d.dust0.le d.dust1 h
theorem dust_le {i : ℕ} (h : 1 ≤ i) : d.I.dust^i ≤ d.I.dust := by
  simpa only [pow_one] using d.dustpow h
theorem sH {i : ℕ} (h : i ≤ 10000) : d.s ≤ d.I.dust^i := by
  rw [Inv.Scale.dust,inv_pow]
  exact le_inv_of_le_inv₀ (pow_pos d.I.H_pos i) (d.Hs h)
theorem sprod {i j : ℕ} (h : i+j ≤ 10000) :
    d.s * d.I.H^i ≤ d.I.dust^j := by
  have p := d.I.H_pos
  refine (mul_le_mul_of_nonneg_right (d.sH h) (pow_nonneg p.le i)).trans_eq ?_
  rw [pow_add, mul_right_comm, Inv.Scale.dust,inv_pow, inv_mul_cancel₀ (pow_pos p i).ne',one_mul]
theorem sabsorb {i : ℕ} (h : i < 10000) {c : ℝ} (hc : c ≤ 1000000) :
    c * d.I.H^i ≤ d.s⁻¹ := by
  refine (mul_le_mul_of_nonneg_right (hc.trans d.H_large) (pow_nonneg d.I.H_pos.le i)).trans ?_
  rw [← pow_succ']
  exact d.Hs h
theorem eps_hi {i : ℕ} (h : i ≤ 1000000) : d.eps ≤ d.s^i := d.eps_s.trans (d.spow h)
theorem NleH : (d.N : ℝ) ≤ d.I.H := by simpa only [pow_one] using d.NH (k := 1) (by decide)
theorem Gs : (d.I.G:ℝ) ≤ d.I.H := d.I.G_M.trans d.MleH
theorem nwidth : d.width * d.n ≤ d.I.H^2 := by
  rw [sq]
  exact mul_le_mul (d.width_le.trans d.Gs) d.n_H (Nat.cast_nonneg _) d.I.H_pos.le
theorem invs : 1000000 ≤ d.s⁻¹ :=
  d.H_large.trans ((le_self_pow₀ d.H1 (by decide : (10000:ℕ) ≠ 0)).trans d.H_s)
theorem invs1 : 1 ≤ d.s⁻¹ := le_trans (by norm_num) d.invs
theorem s_eps_inv : d.s⁻¹ ^ 2 ≤ d.eps⁻¹ := by
  rw [inv_pow]
  exact inv_anti₀ d.eps_pos (d.eps_hi (by decide))
theorem H2s : d.I.H^2 ≤ d.s⁻¹ := d.Hs (by decide)
theorem Hwidth : (d.N:ℝ)^10 + d.n * d.width ≤ d.eps⁻¹ := by
  rw [mul_comm (d.n:ℝ)]
  have eq : (d.N:ℝ)^10 ≤ d.I.H^2 :=
    (d.NH (by decide)).trans (le_self_pow₀ d.H1 (by decide))
  exact (add_le_add eq d.nwidth).trans (by rw [← two_mul]; exact (d.sabsorb (by decide) (by norm_num)).trans (inv_anti₀ d.eps_pos d.eps_le_s))
theorem dgap : 2*d.I.dust^64 + 4*d.I.L*d.I.dust^48 ≤ d.I.dust^8 * d.I.dust^8 := by
  have v : d.I.L*d.I.dust^48 ≤ d.I.dust^47 := by
    apply (mul_le_mul_of_nonneg_right (d.I.L_G.trans d.Gs) (pow_nonneg d.dust0.le 48)).trans_eq
    rw [pow_succ', ← mul_assoc, Inv.Scale.dust,mul_inv_cancel₀ d.I.H_pos.ne', one_mul]
  rw [← pow_add]
  linarith only [v,d.dustpow (by decide : 47 ≤ 64),d.dcut (by decide : 8+8 < 47) (by norm_num : (6:ℝ) ≤ 1000000)]
theorem fine_bound {a b : ℝ} (ha : a ≤ d.I.H^2) (hb : b ≤ d.I.H^2) (h0 : 0 ≤ b) :
    a*d.I.dust^64 + d.s^8*b ≤ d.I.dust^48 := by
  have f : a*d.I.dust^64 ≤ d.I.dust^62 := by
    apply (mul_le_mul_of_nonneg_right ha (pow_nonneg d.dust0.le 64)).trans_eq
    rw [show (64:ℕ) = 2 + 62 from rfl,pow_add,←mul_assoc, Inv.Scale.dust,inv_pow,
      mul_inv_cancel₀ (pow_pos d.I.H_pos 2).ne',one_mul]
  have k := (mul_le_mul (d.spow1 (by decide : 1 ≤ 8)) hb h0 d.s_pos.le).trans (d.sprod (by decide : 2+62 ≤ 10000))
  linarith only [f,k,d.dcut (by decide : 48 < 62) (by norm_num : (2:ℝ) ≤ 1000000)]
set_option maxRecDepth 4096 in
theorem cut_room {v : ℝ} (hv : 0 ≤ v) :
    2*(v/d.N) ≤ v/(d.I.G:ℝ)^100 := by
  have p := (zero_lt_one.trans_le d.N1)
  have g := d.I.G_real
  rw [← mul_div_assoc,div_le_div_iff₀ p (pow_pos g 100)]
  have h : 2*(d.I.G:ℝ)^100 ≤ d.N :=
    (mul_le_mul_of_nonneg_right d.I.G_two (by positivity)).trans (by rw [← pow_succ']; exact d.GN (by decide))
  linarith only [mul_le_mul_of_nonneg_left h hv]
theorem v_s : d.v ≤ d.s^2 := pow_le_pow_left₀ d.eps_pos.le d.eps_le_s _
theorem sN : 20*(d.N:ℝ)*d.s^2 ≤ 1 := by
  have u : 20*(d.N:ℝ) ≤ (d.N:ℝ)^2 := by
    simpa using d.Npow (by decide : 1 < 2) (by norm_num : (20:ℝ) ≤ 1000000)
  exact (mul_le_mul u (d.spow1 (by decide)) (sq_nonneg _) (sq_nonneg _)).trans (d.Ns (by decide))
theorem seps : 2*d.eps ≤ d.s^6 := by
  exact (mul_le_mul_of_nonneg_left (d.eps_hi (by decide : 7 ≤ 1000000)) (by norm_num : (0:ℝ) ≤ 2)).trans
    (d.scut (by decide) (by norm_num))
theorem grow : 2*d.v ≤ d.eps := by simpa [v] using d.ecut (by decide : 1 < 2) (by norm_num : (2:ℝ) ≤ 1000000)
theorem stroke_small {q : ℝ} (lo : d.v ≤ 2*q) (hi : q ≤ 2*d.v) :
    q ≤ d.s^8*(1-q) ∧ d.s^10 ≤ d.s^8*(1-q) := by
  have u : q ≤ d.s^10 := hi.trans (d.grow.trans (d.eps_hi (by decide)))
  have h : 2*d.s^10 ≤ d.s^8 := d.scut (by decide) (by norm_num)
  have k : q ≤ 1/2 := u.trans ((d.spow1 (by decide)).trans (d.s_small.trans (by norm_num)))
  have a := mul_le_mul_of_nonneg_left k (pow_nonneg d.s_pos.le 8)
  constructor <;> linarith only [u,h,a]
theorem arm_gap :
    2 / d.v * (2*d.eps^8 + d.eps^16) ≤ d.I.dust^64 := by
  have he := d.eps_pos
  have p : 0 < d.v := pow_pos he _
  have z : 6*d.eps^8 ≤ d.eps^3 := d.ecut (by decide) (by norm_num)
  refine le_trans (b := d.eps) ?_ (d.eps_le_s.trans (d.sH (by decide)))
  rw [div_mul_eq_mul_div,div_le_iff₀ p,v]
  linarith only [z,d.epspow (by decide : 8 ≤ 16)]

end OAI.NumberTheory.EllipticRank.Gate.Dial
end

/- OAI.NumberTheory.EllipticRank.Gate.Move.Pass -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Theater
open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Housing Apex.Drum
variable (t : Theater) (r : Shard)

abbrev Oil := Unit → t.RowLabel r → Dig

def refinery : Station t.C (t.Oil r) :=
  fuel (t.space r) (t.hopAct (t.S r)) Unit

lemma refinery_height : (t.lab r).ht (t.refinery r) = 0 := by
  rw [Env.ht, show (t.refinery r).ready.ht = 0 from (fuel_open (t.space r) (t.hopAct (t.S r)) Unit).height]
  simp

abbrev Motor := (t.lab r).Seat (t.refinery r)

variable {r} (w : t.Motor r) {a : Shape (t.g r)}

abbrev gas (i : t.RowLabel r) : t.Ω r → Dig := fun u => w.sym u () i

lemma gas_typed (i : t.RowLabel r) : Typed (t.fuelSite i.2) (t.gas w i) :=
  fuel_typed (E := t.space r) (A := t.hopAct (t.S r)) w () i

def pass (a : Shape (t.g r)) (f : t.Ω r → a.Label) (u : t.Ω r) : a.Label :=
  (t.see a).symm fun x =>
    if x.1.2 = 0 then 0
    else beam (t.air a x) (t.ear a (t.prevWire a x) f) (t.gas w x.1) u

variable {t}
variable {f g : t.Ω r → a.Label}

lemma pass_ear (x) :
    t.ear a x (t.pass w a f) =
    if x.1.2 = 0 then 0 else beam (t.air a x) (t.ear a (t.prevWire a x) f) (t.gas w x.1) := by
  funext
  unfold ear pass
  rw [AddEquiv.apply_symm_apply]
  split <;> rfl

lemma Tune.pass (h : t.Tune a f) : t.Tune a (t.pass w a f) := by
  intro x
  rw [pass_ear]
  split
  · exact .zero
  · exact beam.typed _ (h.color _) (t.gas_typed w _).color

lemma pass_live (h : t.Tune a f) {τ : (t.lab r).Trace} {G : Exact (t.Ω r)}
    (l : τ.Live G f) (m : τ.Live G w.sym) :
    τ.Live G (t.pass w a f) := by
  refine ear_live fun x => ?_
  rw [pass_ear]
  split
  · exact live_zero
  · exact beam.live _ (h.color _) (t.gas_typed w _).color (live_ear l _) (m.map fun y => y () x.1)

lemma pass_add (h : t.Tune a f) (j : t.Tune a g) :
    Agree (t.pass w a (f+g)) (t.pass w a f + t.pass w a g) := by
  refine ear_agree fun x => ?_
  rw [pass_ear,ear_add,ear_add,pass_ear,pass_ear]
  split
  · rw [add_zero]
    exact Agree.refl 0
  · exact beam.add _ (h.color _) (j.color _) (t.gas_typed w _).color

lemma pass_perm (π : (t.lab r).Perm) :
    t.pass (w.perm π) a (f ∘ π.act) = t.pass w a f ∘ π.act := by
  funext u
  unfold pass
  rw [Function.comp_apply]
  congr 1
  funext x
  split
  · rfl
  · exact congrFun (proj_perm (t.air a x)
      (t.ear a (t.prevWire a x) f * lamp t.k (t.gas w x.1)) π).symm u

lemma pass_map (h : t.Tune a f) {b : Shape (t.g r)} (e : a.Hom b) :
    Agree (t.pass w b (fun u j => e (f u j))) (fun u j => e (t.pass w a f u j)) := by
  refine ear_agree fun x => ?_
  rw [pass_ear,ear_map,ear_map]
  have ty := (t.gas_typed w x.1).color
  split
  next he =>
    let := Fintype.ofFinite (Fiber a (b.cell x.2))
    rw [finsum_eq_sum_of_fintype]
    refine Agree.of_eq (Finset.sum_eq_zero fun z _ => ?_).symm
    rw [pass_ear,ite_eq_left he]
    funext; simp
  next he =>
    refine (beam.fin _ (fun z : Fiber a (b.cell x.2) => (h.color (t.prevWire a (x.1,z))).map (cf e x.2 z * ·)) ty).trans ?_
    refine agree_fin fun z => ?_
    rw [pass_ear,ite_eq_right he, show t.air a (x.1,z) = t.air b x from congrArg (t.site x.1.2) z.2]
    exact beam.mul _ (h.color _) ty _
end Theater
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Tag.Ink -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame
variable {t : Theater} {r : Shard}

open OAI.NumberTheory.RankCircuits.Spectrum

namespace Theater.Item

abbrev blot (k) (x : t.Ω r → t.Lane → t.R) (y : t.Ω r → Dig) (u) (a) :=
  beam k (fun v => x v a) y u

variable (A : t.Item)

structure Ink (F : t.Frame r) (k : Sector (Housing.Axis t.d)) (w m : ℝ)
    (x : t.Ω r → t.Lane → t.R) : Prop where
  ceiling : w ≤ (t.N:ℝ)^10
  clear : Clear k A.sku m (Real.exp w) (fun u a => (x u a).valMinAbs)
  live : F.τ.Live F.deck x

variable {A} [WAPI] {F : t.Frame r}

lemma Marked.ink (est : Estate t.kit) {p} {w m : t.Row → ℝ} (h : A.Marked w m p)
    (c : ∀ i, w i ≤ (t.N:ℝ)^10)
    (x : p.Seat) (l : F.τ.Live F.deck x.note) (i z) :
    A.Ink F (t.area i z) (w i.2) (m i.2) (t.block i z ∘ x.note) where
  ceiling := c _
  clear := {
    lit := (seat_carries (E := t.lab r) est.traffic x).mono fun _ y =>
      (h i z).lit.carry (y.comp (t.lineLift r i z ∘ p.packet.signal))
    fits := fun u => (h i z).fits (x.sym u)
    typed := .pi fun a => by
      rw [Stage.area, ← t.line_cell (r := r) z a]
      exact (x.tuned (i,t.line r z a)).map ZMod.valMinAbs
  }
  live := l.map _

abbrev Draft (A : t.Item) (F : t.Frame r) (k) (m s fee) (x : t.Ω r → t.Lane → t.R) :=
  Shaded F.τ F.deck k A.sku m s fee x

variable {k : Sector (Housing.Axis t.d)} {w m : ℝ} {x : t.Ω r → t.Lane → t.R} [PrismAPI]

omit [WAPI] in
lemma Ink.draft (h : A.Ink F k w m x) :
    A.Draft F k m (Real.exp w) 0 x := by
  have g := h.clear.shade (m := 2^t.k) F.good (h.live.map (fun x a => (x a).valMinAbs))
  rw [show castLetter (2^t.k) (fun u a => (x u a).valMinAbs) = x from by
    funext u a; simp [castLetter]] at g
  exact ⟨_,_,g⟩

lemma Ink.dye (h : A.Ink F k w m x) (est : Estate t.kit)
    {y : t.Ω r → Dig} {l}
    (fl : Flake l (fun u => ((y u).val : ℤ))) (live : F.τ.Live F.deck y)
    {i c} (g : Grazes k l (t.site i c) t.eps) :
    A.Draft F (t.site i c) (m + 2*t.eps) (Real.exp (w + t.N/2)) (t.mist r)
      (blot (t.site i c) x y) := by
  rw [Real.exp_add]
  have card : (Nat.card t.Lane : ℝ) ≤ t.eps⁻¹ := by
    rw [Nat.card_sum]
    push_cast
    have n := mul_le_mul_of_nonneg_right (show 2 ≤ t.s⁻¹ from le_trans (by norm_num) t.invs) (inv_nonneg.mpr t.s_pos.le)
    linarith only [n,t.card,t.s_eps_inv]
  have width (a) : Real.exp w * Real.exp (A.sku.width a) ≤ Real.exp t.eps⁻¹ := by
    rw [← Real.exp_add,Real.exp_le_exp]
    refine (add_le_add h.ceiling ((A.width a).trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)))).trans ?_
    exact t.Hwidth
  have e : stroke (t.site i c) (2^t.k) (fun u a => (x u a).valMinAbs)
      (fun u => ((y u).val : ℤ)) = blot (t.site i c) x y := by
    unfold stroke
    simp only [ZMod.coe_valMinAbs, Int.cast_natCast]; rfl
  rw [← e]
  exact ANG.dye (d := t.toDial) (E := t.space r) est F.good
    (h.live.map fun x a => (x a).valMinAbs)
    (live.map fun y => (y.val : ℤ)) h.clear fl ⟨_,_,t.site_rect i c⟩ g card (by positivity) width _
end Theater.Item
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Bridge.Release -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame
variable {t : Theater} {r : Shard} {a b : Shape (t.g r)}

variable {F : t.Frame r} {A B : Type}

abbrev Matched (x : F.Track a) (p : Pile t r a) :=
  Share F.τ F.deck x.sig p.packet

namespace Matched

lemma obtain (x : F.Track a) : ∃ p, Matched x p := by
  obtain ⟨_,y,c,h⟩ := (F.good.mint_range x.live).exists
  refine ⟨⟨rangePacket y,fun i z => ?_⟩,rangePacket_share y c⟩
  exact Typed.tint (E := t.space r)
    (f := wrap x.sig) (g := t.pitch r (a := a) i z ∘ Subtype.val) (x.tune (i,z)) h

variable {x : F.Track a} {p : Pile t r a} (h : Matched x p)
include h

lemma entropy : p.e = x.H :=
  (packet_rate ..).symm.trans h.rate

lemma cost (s) :
    p.ht + wt t.K * (∑ v ∈ s, F.τ.earned v) ≤ ∑ r ∈ F.τ.roots, r.ht := by
  rw [Pile.ht,← packet_ht]
  exact h.ht s

lemma cost_le : p.ht ≤ ∑ r ∈ F.τ.roots, r.ht := by simpa using h.cost ∅

lemma fee {s} {g : t.Ω r → B} {b : Flow.Deck t.P.flow B}
    (showed : Display s g b) (d : Disjoint F.τ.roots s) (k : a.Label × B → A) :
    ((p.pile.prod b).push k).ent / t.E r ≤
      Hw F.τ F.deck s (fun u => k (x.sig u,g u)) := by
  rw [div_eq_mul_inv,← t.DZ]
  exact h.joint showed d k
end Matched
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Bridge.Rise -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame
variable {t : Theater} {r : Shard} {a b : Shape (t.g r)}

namespace Theater

def slope (t : Theater) {r : Shard} (a : Shape (t.g r)) : Exact a.Label :=
  ∑ i : t.RowLabel r, Test.exact (t.rise i.2) (fun x => x i)

lemma slope_ramp :
    (t.slope a).dil (t.lab r).D = t.ramp a := by
  simp [slope,Stage.ramp,mul_comm _ (t.n : ℝ)]

def run (t : Theater) {r : Shard} (a : Shape (t.g r))
    (x : t.Ω r → a.Label) : Exact (t.Ω r) :=
  ∑ i, tap (fun u => x u i) (t.rise i.2)

variable (a) (x : t.Ω r → a.Label)

lemma run_eq : t.run a x = (t.slope a).pull x := by
  simp [slope,run,tap,Function.comp_def]

lemma tap_run : tap x ≤ t.run a x :=
  Test.exact_le.mpr fun _ _ e => funext fun i =>
    e.eq ((Test.exact_mono (t.rise_nn i.2)).trans
      (Test.le_sum (T := fun j => tap (fun u => x u j) (t.rise j.2))
        (Finset.mem_univ i)))

lemma knows_run (τ : (t.lab r).Trace) :
    τ.Knows (t.run a x) (tap x) :=
  .sum (fun i _ => (Live.map (τ := τ) (f := x) .refl (· i)).tap _)

lemma good_run {τ : (t.lab r).Trace} (g : τ.Good (tap x)) :
    τ.Good (t.run a x) :=
  g.transfer (knows_run ..) (.le (tap_run ..))

end Theater

namespace Pile.Seat
variable {x : Pile t r a} (w : x.Seat)

lemma clear (d) : (start {w.root}).Good (tap w.note d) :=
  (w.good d).transfer (.le (w.from_sym _)) (.le (w.to_sym _))

lemma price (d) : (start {w.root}).p (tap w.note d) = d * x.e := by
  rw [(w.clear d).p_congr (w.from_sym _) (w.to_sym _),w.p_start,packet_rate]
  rfl

lemma price_run :
    (start {w.root}).p (t.run a w.note) = x.ramp := by
  have g := good_run _ _ (w.clear 0)
  have e := w.reads none ((t.slope a).pull x.packet.signal)
  rw [Test.pull_pull,Test.pull_dil,slope_ramp] at e
  refine (g.p_congr ?_ ?_).trans (e.trans ?_)
  · rw [run_eq]
    exact Test.snd_le
  · exact Test.both ((w.to_sym _).trans (tap_run ..)) (by rw [run_eq])
  · rw [Pile.ramp,pile,Flow.Packet.deck,Flow.Deck.rank_mk]

end Pile.Seat

lemma Matched.run {τ} {z : t.Ω r → a.Label} {p : Pile t r a}
    (h : Share τ (tap z) z p.packet) :
    p.ramp ≤ τ.p (t.run a z) := by
  have g := good_run a z h.choose_spec.1.frame
  have i := h.rank (t.slope a)
  rw [slope_ramp,← run_eq] at i
  rw [g.p_congr Test.snd_le (Test.both (tap_run ..) le_rfl)]
  exact i
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Move.Thrust -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Theater
open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

variable {t : Theater} {r : Shard} (w : t.Motor r)
  {a : Shape (t.g r)} {f : t.Ω r → a.Label}

abbrev strokes (t : Theater) := Set.Icc ((1-t.s^10)*t.v) ((1+t.s^10)*t.v)

lemma thrust_ear (h : t.Tune a f)
    {d e c : ℝ} (x : t.Wire a)
    (eq : x.1.2 ≠ 0 → ∀ q ∈ t.strokes, c ≤ d*(1-q) + e*q)
    {R : Realm (t.space r)}
    (l : R.Held (t.ear a (t.prevWire a x) f) d) (m : R.Held w.sym e) :
    R.Held (t.ear a x (t.pass w a f)) c := by
  rw [pass_ear]
  split
  · exact .zero
  next ne =>
    refine beam.holds _ (h _) (t.gas_typed w _) l (m.map fun y => y () x.1) ?_
    intro p hp q hq pq u
    have j := eq ne _ (t.hop_act_range a _ _ x ⟨rfl,rfl⟩ p hp q hq pq u)
    change p none + q none = 1 at u
    rwa [← u,add_sub_cancel_right] at j

lemma thrust (h : t.Tune a f)
    {d e c : ℝ} (eq : ∀ q ∈ t.strokes, c ≤ d*(1-q) + e*q)
    {R : Realm (t.space r)} (l : R.Held f d) (m : R.Held w.sym e) :
    R.Held (t.pass w a f) c :=
  ear_held fun x => thrust_ear w h x (fun _ => eq) (held_ear l _) m

lemma pass_may (h : t.Tune a f)
    {d e c : ℝ} (eq : ∀ q ∈ t.strokes, c ≤ d*(1-q) + e*q)
    (τ : (t.lab r).Trace) :
    τ.May (tap (t.pass w a f) c) (tap f d + tap w.sym e) := by
  apply may
  simp only [Realm.has_add,tap,Realm.has_tap]
  exact fun _ j => thrust w h eq j.1 j.2

lemma stroke_lo_hi {q} (h : q ∈ t.strokes) : t.v ≤ 2*q ∧ q ≤ 2*t.v := by
  have u : t.s^10 ≤ 1/2 := by exact (t.spow1 (by decide)).trans (t.s_small.trans (by norm_num))
  constructor <;> linarith only [h.1,h.2,mul_le_mul_of_nonneg_right u t.v_pos.le,t.v_pos]

lemma stroke_ratio {q} (h : q ∈ t.strokes) :
    |q*t.v⁻¹ - 1| ≤ t.s^10 := by
  rw [abs_le, ← div_eq_mul_inv, le_sub_iff_add_le, sub_le_iff_le_add,
      le_div_iff₀ t.v_pos, div_le_iff₀ t.v_pos]
  constructor <;> linarith only [h.1,h.2]

lemma stroke_eq (t : Theater) (d b : ℝ) :
    ∀ q ∈ t.strokes, d + b ≤
      (d + (|d|+|b|)*t.s^8)*(1-q) + (t.v⁻¹ * b)*q := by
  intro q h
  have r : d*q ≤ |d| * (t.s^8*(1-q)) := by
    obtain ⟨u,v⟩ := stroke_lo_hi h
    exact mul_le_mul (le_abs_self d) (t.stroke_small u v).1 (by linarith only [u,t.v_pos]) (abs_nonneg _)
  have s : b*(1-q*t.v⁻¹) ≤ |b| * (t.s^8*(1-q)) := by
    obtain ⟨u,v⟩ := stroke_lo_hi h
    have k : |1-q*t.v⁻¹| ≤ t.s^10 := by rw [abs_sub_comm]; exact stroke_ratio h
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (k.trans (t.stroke_small u v).2) (abs_nonneg _)
  linear_combination r+s

lemma pass_fee (h : t.Tune a f) (d b : ℝ)
    (τ : (t.lab r).Trace) :
    τ.May (tap (t.pass w a f) (d+b)) (tap f d + tap w.sym (t.v⁻¹*b))
      ((|d|+|b|)*(t.s^8*a.vol)) := by
  have l : d ≤ d + (|d|+|b|)*t.s^8 := by simp; positivity
  have j := (pass_may w h (stroke_eq t d b) τ).trans
    (((h.cheap.climb τ l).up Test.fst_le).add (.le Test.snd_le))
  simpa [mul_assoc] using j

lemma pass_unit (h : t.Tune a f) (τ : (t.lab r).Trace) :
    τ.May (tap (t.pass w a f) 1) (tap f 1 + tap w.sym) (t.s^8*a.vol) := by
  simpa using pass_fee w h 1 0 τ
end Theater
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Song.Gear -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Theater
open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

namespace Frame
variable {t : Theater} {r : Shard} {F : t.Frame r}

open Track

variable {a b : Shape (t.g r)}

structure Gear (F : t.Frame r) where
  motor : t.Motor r
  live : F.τ.Live F.deck motor.sym

namespace Gear
variable (g : F.Gear)

def go (x : F.Track a) : F.Track a :=
  ⟨_,x.tune.pass _,pass_live g.motor x.tune x.live g.live⟩

lemma listen (x : F.Track a) : (g.go x).Listen (t.s^8*a.vol) x := by
  have i := (pass_unit _ x.tune F.τ).trans ((May.le Test.snd_le).add ((g.live.at_depth 0).up Test.fst_le))
  simp at i
  exact i

lemma go_add (x y : F.Track a) :
    Agree (g.go (x+y)).sig (g.go x + g.go y).sig :=
  pass_add _ x.tune y.tune

lemma go_sub (x y : F.Track a) :
    Agree (g.go (x-y)).sig (g.go x - g.go y).sig := by
  have h := g.go_add (x-y) y
  rw [sub_add_cancel] at h
  rw [← add_sub_cancel_right (g.go (x-y)) (g.go y)]
  exact h.symm.sub (.refl _)

lemma go_map (x : F.Track a) (e : a.Hom b) :
    Agree (g.go (x.map e)).sig ((g.go x).map e).sig :=
  pass_map _ x.tune _

lemma go_pair (x : F.Track a) (y : F.Track b) :
    g.go (x.pair y) = (g.go x).pair (g.go y) := by
  apply Subtype.ext
  funext u
  apply (t.see _).injective
  apply funext
  rintro ⟨i,z|z⟩
  · change t.ear (a.prod b) (i,Sum.inl z) (t.pass g.motor _ (x.pair y).sig) u =
      t.ear _ (i,z) (t.pass g.motor _ x.sig) u
    rw [pass_ear,pass_ear]
    rfl
  · change t.ear (a.prod b) (i,Sum.inr z) (t.pass g.motor _ (x.pair y).sig) u =
      t.ear _ (i,z) (t.pass g.motor _ y.sig) u
    rw [pass_ear,pass_ear]
    rfl

lemma go_dist (x y : F.Track a) :
    (g.go x-g.go y).H ≤ (x-y).H + t.s^8*a.vol :=
  ((g.listen _).change (g.go_sub x y)).entropy
end Gear
end Frame
end Theater
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Hinge.Triad -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame
variable {t : Theater} {r : Shard} {a b : Shape (t.g r)}

lemma Player.over {B : Type} {p : t.Packet B} (w : Player r p) :
    Over {w.root} w.note :=
  ⟨w.L, fun _ => by rw [rootsTest_singleton]; exact (w.to_root _).trans (w.to_sym _)⟩

def pm {A : Type} [AddCommGroup A] : Bool → A → A
  | true => id
  | false => (- ·)

lemma pm_flip {A : Type} [AddCommGroup A] (b : Bool) (x : A) :
    pm (!b) x = -pm b x := by cases b <;> simp [pm]

lemma pm_apply {A B : Type} [AddCommGroup A] (b : Bool) (f : B → A) (x : B) :
    pm b f x = pm b (f x) := by cases b <;> rfl

lemma pm_sig (j : Bool) {F : t.Frame r} (x : F.Track a) :
    (pm j x).sig = pm j x.sig := by cases j <;> rfl

structure Hinge (p : Pile t r a) where
  left : p.Seat
  right : p.Seat
  motor : t.Motor r
  lr : left.root ≠ right.root
  lm : left.root ≠ motor.root
  rm : right.root ≠ motor.root
  plus : Bool

namespace Hinge
variable {p : Pile t r a} (h : Hinge p)

abbrev rods := ({h.left.root} : Finset _) ∪ {h.right.root}
abbrev roots := h.rods ∪ {h.motor.root}

lemma l : h.left.root ∈ h.roots := by simp [roots,rods]
lemma r_mem : h.right.root ∈ h.roots := by simp [roots,rods]
lemma m : h.motor.root ∈ h.roots := by simp [roots]

lemma dlr : Disjoint ({h.left.root} : Finset _) {h.right.root} := by simpa using h.lr
lemma dm : Disjoint h.rods {h.motor.root} := by simp [rods,h.lm.symm,h.rm.symm]

abbrev start := t.clean r h.roots
abbrev τ := h.start.τ

abbrev x := h.left.sing h.l
abbrev y := h.right.sing h.r_mem
abbrev gas := h.motor.sym
abbrev gear : h.start.Gear := ⟨h.motor,L₀_mem _ h.m⟩

def push : h.start.Track a := pm h.plus (h.gear.go h.x)

def z : h.start.Track a := h.y + h.push

def pair := h.x.pair h.z

lemma z_sig : h.z.sig = h.right.note + pm h.plus (t.pass h.motor a h.left.note) :=
  congrArg (h.right.note + ·) (pm_sig h.plus (h.gear.go h.x))

def gain := h.z.H - p.e

lemma base : h.y.H = p.e := h.right.steady _

lemma push_live {s} (l : h.left.root ∈ s) (m : h.motor.root ∈ s) :
    L₀ s h.push.sig := by
  rw [push,pm_sig]
  have n := pass_live h.motor h.left.tuned (h.left.on l) (L₀_mem _ m)
  rw [funext (fun x => pm_apply h.plus (h.gear.go h.x).sig x)]
  exact Live.map n (pm h.plus)

lemma gain_nn : 0 ≤ h.gain := by
  let s : Finset _ := {h.left.root} ∪ {h.motor.root}
  have d : Disjoint ({h.right.root} : Finset _) s := by simp [s,h.lr.symm,h.rm]
  have u : {h.right.root} ∪ s = h.roots :=
    (Finset.union_assoc ..).symm.trans
      (congrArg (· ∪ {h.motor.root}) (Finset.union_comm ..))
  have i := h.right.over.dpi (h.push_live (by simp [s]) (by simp [s])) d (0 : _ →+ a.Label)
  rw [u,h.right.H] at i
  unfold H₀ at i
  rw [(good_roots ..).H_zero (f := (0 : _ →+ a.Label) ∘ h.right.note) (fun _ _ => rfl),
      (good_roots ..).H_zero (f := (0 : _ →+ a.Label) ∘ (h.right.note + h.push.sig)) (fun _ _ => rfl), add_zero] at i
  exact i

end Hinge

def Pile.Steady (p : Pile t r a) (δ : ℝ) :=
  ∀ h : Hinge p, h.gain ≤ δ

lemma Pile.Steady.mono {p : Pile t r a} {d e : ℝ} (h : p.Steady d) (m : d ≤ e) :
    p.Steady e := fun w => (h w).trans m

lemma Pile.Steady.full {p : Pile t r a} (e : p.e = a.vol) : p.Steady 0 :=
  fun w => sub_nonpos.mpr (w.z.cap.trans e.ge)
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Hinge.Poster -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame
variable {t : Theater} {r : Shard} {a b : Shape (t.g r)}

namespace Hinge
variable {p : Pile t r a} (h : Hinge p)

abbrev fuel (_ : Hinge p) := (t.lab r).rate (t.refinery r)

lemma sum_ht : ∑ z ∈ h.τ.roots, z.ht = p.ht + p.ht := by
  change ∑ z ∈ h.roots, _ = _
  rw [roots, Finset.sum_union h.dm,rods,Finset.sum_union h.dlr]
  rw [Finset.sum_singleton,Finset.sum_singleton,Finset.sum_singleton,
    h.left.height,h.right.height,h.motor.ht,t.refinery_height,add_zero]
  rfl

lemma bids {L R} (l : (Trace.start {h.left.root}).Good L)
    (r : (Trace.start {h.right.root}).Good R) (d) :
    h.τ.Bid none (L + R + tap h.gas d)
      ((Trace.start {h.left.root}).p L + (Trace.start {h.right.root}).p R + d * h.fuel) := by
  have g := l.enlarge r h.dlr
  have dm : Disjoint ((Trace.start {h.left.root}).enlarge {h.right.root}).roots {h.motor.root} :=
    h.dm
  have m := (g.enlarge (h.motor.good d) dm).bid
  rw [g.enlarge_p (h.motor.good d) dm,l.enlarge_p r h.dlr,h.motor.p_start,
    start_enlarge,start_enlarge] at m
  exact m

lemma triple (l r d) :
    h.τ.Bid none (tap h.x.sig l + tap h.y.sig r + tap h.gas d)
      (l*p.e + r*p.e + d*h.fuel) := by
  have i := h.bids (h.left.clear l) (h.right.clear r) d
  rw [h.left.price,h.right.price] at i
  exact i

lemma rolls (d) :
    h.τ.Bid none (t.run a h.x.sig + t.run a h.y.sig + tap h.gas d)
      (p.ramp + p.ramp + d*h.fuel) := by
  have i := h.bids (good_run _ _ (h.left.clear 0)) (good_run _ _ (h.right.clear 0)) d
  rw [h.left.price_run,h.right.price_run] at i
  exact i

lemma pair_to (d) : tap h.pair.sig d ≤ tap h.x.sig d + tap h.z.sig d :=
  Test.exact_le.mpr fun _ _ e => congrArg₂ (fun (x z : a.Label) i => (x i,z i))
    (e.eq Test.fst_le) (e.eq Test.snd_le)

lemma pair_x (d) : tap h.x.sig d ≤ tap h.pair.sig d :=
  Test.exact_le.mpr fun _ _ e =>
    congrArg (fun (q : (a.prod a).Label) i => (q i).1) (e.eq le_rfl)

lemma pair_z (d) : tap h.z.sig d ≤ tap h.pair.sig d :=
  Test.exact_le.mpr fun _ _ e =>
    congrArg (fun (q : (a.prod a).Label) i => (q i).2) (e.eq le_rfl)

lemma recover {C} (m : h.τ.Live C h.gas) (q : h.τ.Live C h.pair.sig) :
    h.τ.Knows h.start.deck C := by
  have l : h.τ.Live C h.x.sig := q.down (h.pair_x _)
  have z : h.τ.Live C h.z.sig := q.down (h.pair_z _)
  have b : h.τ.Live C h.push.sig := by
    rw [push,pm_sig,funext (fun x => pm_apply h.plus (h.gear.go h.x).sig x)]
    exact Live.map (pass_live _ h.x.tune l m) (pm h.plus)
  have k : h.τ.Live C h.y.sig := by
    have n : h.τ.Live C (h.z - h.push).sig := Live.map₂ z b (· - ·)
    simpa only [Hinge.z,add_sub_cancel_right] using n

  change h.τ.Knows (rootsTest h.roots 0) C
  rw [roots,rootsTest_union h.dm,rods,rootsTest_union h.dlr,
    rootsTest_singleton h.motor.root]
  exact .add (.add (l.down (h.left.over.covers 0)) (k.down (h.right.over.covers 0)))
    (m.down (h.motor.to_root 0))

def center := tap h.gas (-1) + tap h.pair.sig

lemma know_center : h.τ.Knows h.center h.start.deck :=
  .add (Live.tap h.gear.live _) h.pair.live

lemma center_knows : h.τ.Knows h.start.deck h.center :=
  h.recover (.blind (by simp [tap,center])) (.le Test.snd_le)

lemma center_good : h.τ.Good h.center :=
  h.start.good.transfer h.know_center h.center_knows

lemma center_H : h.τ.H h.center h.z.sig = h.z.H :=
  (H_congr h.start.good h.center_good h.z.live h.center_knows h.know_center).symm
end Hinge
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Hinge.Wind -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame
variable {t : Theater} {r : Shard} {a b : Shape (t.g r)}

def Stage.arm (t : Stage) := 2 / t.v

lemma Stage.arm_pos (t : Stage) : 0 < t.arm :=
  div_pos (by norm_num) t.v_pos

namespace Hinge
variable {p : Pile t r a} (h : Hinge p)

lemma previous {q} (w : q ∈ t.strokes) (i : t.Row) (n : i ≠ 0) :
    t.rise i ≤ t.rise (t.prev i)*(1-q) + (-t.arm)*q := by
  have a : t.rise i + 5 = t.rise (t.prev i) := by
    unfold Stage.rise
    rw [← t.val_prev i n]
    push_cast
    ring
  have k : t.arm*q ≤ 4 := by unfold Stage.arm; rw [div_mul_eq_mul_div,div_le_iff₀ t.v_pos]; linarith only [(stroke_lo_hi w).2]
  have j : t.rise (t.prev i)*q ≤ 1 := by
    obtain ⟨u,v⟩ := stroke_lo_hi w
    have h := mul_le_mul (t.rise_le (t.prev i)) (v.trans (mul_le_mul_of_nonneg_left t.v_s (by norm_num : (0:ℝ) ≤ 2))) (by linarith only [u,t.v_pos]) (by positivity)
    linarith only [h,t.sN]
  linear_combination k+j+a

lemma moved (l d c : ℝ) (e : ∀ q ∈ t.strokes, c ≤ l*(1-q)+d*q) :
    h.τ.Bid none (tap h.x.sig l + tap h.z.sig c + tap h.gas d)
      (l*p.e + c*p.e + d*h.fuel) := by
  refine ((h.triple l c d).free (A := tap h.z.sig c) ?_ le_rfl).down ?_
  · apply may
    simp only [Realm.has_add,tap,Realm.has_tap]
    rintro _ ⟨⟨x,y⟩,g⟩
    rw [h.z_sig,funext (pm_apply h.plus (t.pass _ _ _))]
    exact y.add ((thrust h.motor h.x.tune e x g).map (pm h.plus))
  · (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)

lemma tail :
    h.τ.Bid none (tap h.gas (-1) + tap h.pair.sig (-1)) (-2*p.e-h.fuel) := by
  have j := h.moved (-1) (-1) (-1) (by intro _ _; linarith)
  exact (j.down (Test.both Test.snd_le ((h.pair_to _).trans Test.fst_le))).mono (by linarith only)

lemma head :
    h.gain ≤ t.arm * (h.τ.p h.center + h.fuel) := by
  have f := h.moved 0 t.arm 1 (fun q w => by
    unfold Stage.arm; rw [zero_mul,zero_add,div_mul_eq_mul_div,le_div_iff₀ t.v_pos]; linarith only [(stroke_lo_hi w).1])
  have b := (h.center_good.dil t.arm).bid
  rw [h.center_good.scale t.arm_pos.le] at b
  have b := b.down (v := none) (U := tap h.x.sig + tap h.z.sig + tap h.gas (-t.arm)) (by
    simp only [center,tap,Test.add_dil,Test.exact_dil,mul_neg,mul_one,mul_zero]
    exact Test.both ((Test.both (h.pair_x _) (h.pair_z _)).trans Test.snd_le) Test.fst_le)
  have m := b.stitch f (v := none)
    (T := tap h.x.sig + tap h.z.sig 1 + tap h.gas) (by (repeat' first | apply Test.Stitch.add | apply Test.Stitch.tap | apply Test.Stitch.retain_plain | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft]) <;> simp)
  have n := (m.down (by
    simp only [center,tap,Test.add_stamp,Test.exact_stamp]
    exact Test.both (Test.both Test.snd_le ((h.pair_to _).trans (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both | (apply Test.subtap <;> first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | norm_num)))))
      (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)))).boundH h.center_good (h.z.live.trans h.center_knows)
  rw [h.center_H] at n
  unfold gain
  linarith only [n]

lemma incline :
    h.τ.Bid none (tap h.gas (-t.arm) + t.run (a.prod a) h.pair.sig)
      (2*p.ramp - t.arm*h.fuel) := by
  refine (((h.rolls (-t.arm)).free ?_ le_rfl).down (add_le_add Test.snd_le le_rfl)).mono (by linarith only)
  apply may
  simp only [run,tap,Realm.has_add,Realm.has_sum,Realm.has_tap,Finset.mem_univ,true_implies]
  rintro R ⟨⟨x,y⟩,g⟩ i
  have e : R.Held (fun u => t.pass h.motor a h.x.sig u i) (t.rise i.2) := by
    have k (z) : R.Held (t.ear a (i,z) (t.pass h.motor a h.x.sig)) (t.rise i.2) :=
      thrust_ear h.motor h.x.tune _
        (d := t.rise (t.prev i.2)) (fun n _ w => previous w _ n)
        ((x (i.1,t.prev i.2)).map (fun v => a.coord v z)) g
    exact R.read _ k (fun _ _ l => a.coord.injective (funext l))
  have z : R.Held (fun u => h.z.sig u i) (t.rise i.2) := by
    simp only [h.z_sig,Pi.add_apply,pm_apply]
    exact (y i).add (e.map (pm h.plus))
  exact (x i).pair z

lemma spin :
    h.gain ≤ t.arm * (h.pair.H - 2*p.e) := by
  refine h.head.trans (mul_le_mul_of_nonneg_left ?_ t.arm_pos.le)
  have c := h.tail.extend
    (by rw [Test.solid_plain]; exact .add (Live.tap h.gear.live _) (Live.tap h.pair.live _))
    h.start.good h.pair.live Test.snd_le 0 (by norm_num)
  have c := (c.down (Test.both (Test.fst_le.trans Test.fst_le) Test.snd_le)).cold h.center_good
  change h.τ.p h.center ≤ _ + _ * h.pair.H at c
  linarith only [c]
end Hinge
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Ord.Double -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems OAI.NumberTheory.RankCircuits Flow

abbrev Shard.dbl (r : Shard) := Shard.prod {label := Bool} r
abbrev Shard.two (r : Shard) : Lift r r.dbl := Lift.repeatBy r _

namespace Stage
variable (t : Stage) {r : Shard} (a : Shape (t.g r))

abbrev enlist : (a.Label × a.Label) ≃+ (a.prod a).Label where
  toFun p i := (p.1 i,p.2 i)
  invFun x := (fun i => (x i).1,fun i => (x i).2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

abbrev sheets : (a.Label × a.Label) ≃+ (t.adjust r.dbl a).Label where
  toFun p
    | ((false,k),i) => p.1 (k,i)
    | ((true,k),i) => p.2 (k,i)
  invFun x := (fun i => x ((false,i.1),i.2), fun i => x ((true,i.1),i.2))
  left_inv _ := rfl
  right_inv _ := by funext ⟨⟨b,_⟩,_⟩; cases b <;> rfl
  map_add' _ _ := by funext ⟨⟨b,_⟩,_⟩; cases b <;> rfl

abbrev stretch := (t.enlist a).symm.trans (t.sheets a)

lemma stretch_le :
    (t.ramp (t.adjust r.dbl a)).pull (t.stretch a) ≤ t.ramp (a.prod a) := by
  rw [ramp,Test.sum_pull,Test.sum_le]
  rintro ⟨⟨b,k⟩,i⟩ _
  rw [Test.exact_pull,ramp]
  apply le_trans _ (Test.le_sum (Finset.mem_univ (k,i)))
  cases b
  · exact Test.exact_le.mpr fun _ _ e => congrArg Prod.fst (e.eq le_rfl)
  · exact Test.exact_le.mpr fun _ _ e => congrArg Prod.snd (e.eq le_rfl)

lemma sheet_copy {F : Flow} (x : Deck F a.Label) :
    r.two.copy a x = (x.prod x).map (t.sheets a).toAddMonoidHom := by
  rw [Shard.Lift.copy_sum,Fintype.sum_bool,add_comm,
    Deck.prod_eq,Deck.add_map,Deck.map_map,Deck.map_map]
  congr 2 <;> apply AddMonoidHom.ext <;> intro z <;> funext ⟨⟨b,k⟩,i⟩ <;>
    rw [Shard.Lift.scatter_at] <;>
    cases b <;> split <;> (first | rfl | contradiction)

lemma E_dbl : t.E r.dbl = 2*t.E r := by
  rw [r.two.E,show r.two.size = 2 from by change (Fintype.card Bool : ℝ) = _; simp]

lemma Z_dbl : t.Z r.dbl = 2*t.Z r := by rw [Z,Z,E_dbl,mul_assoc]

end Stage

namespace Pile
variable {t : Theater} {r : Shard} {a : Shape (t.g r)} (x : Pile t r (a.prod a))

abbrev stretch : Pile t r.dbl (t.adjust _ a) where
  packet := x.packet.map (t.stretch a) (t.stretch a).injective
  tone := by
    rintro ⟨⟨(_|_),k⟩,i⟩ z
    · exact x.tone (k,i) (.inl z)
    · exact x.tone (k,i) (.inr z)

lemma stretch_pile : x.stretch.pile = x.pile.map (t.stretch a).toAddMonoidHom := rfl

lemma stretch_e : x.stretch.e = x.e / 2 := by
  rw [e,Theater.Pe,t.E_dbl,div_mul_eq_div_div_swap]
  rfl

lemma stretch_ht : x.stretch.ht = x.ht / 2 := by
  rw [ht,Theater.Ph,t.Z_dbl,div_mul_eq_div_div_swap]
  rfl

lemma stretch_ramp : x.stretch.ramp ≤ x.ramp / 2 := by
  rw [ramp,ramp,x.stretch_pile,Deck.rank_map,t.Z_dbl,
    ← div_mul_eq_div_div_swap]
  exact div_le_div_of_nonneg_right (Deck.rank_mono _ _ (t.stretch_le a))
    (mul_nonneg (by norm_num) (t.Z_pos r).le)
end Pile
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Tag.Pass -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame
variable {t : Theater} {r : Shard}

open OAI.NumberTheory.RankCircuits.Spectrum

namespace Theater.Item

variable {A : t.Item} (p : A.Entry r)

abbrev ceiling (p : A.Entry r) := t.room (p.b+t.eps^16)

private lemma hop_blot (f : t.Motor r) (x : t.Ω r → (t.Pair r).Label)
    (i : t.RowLabel r) (z : t.stock.slot) :
    t.block i z ∘ t.pass f _ x =
      if i.2 = 0 then 0 else blot (t.area i z)
        (t.block (i.1,t.prev i.2) z ∘ x) (t.gas f i) := by
  funext u a
  change t.ear _ (i,t.line r z a) _ u = _
  rw [pass_ear]
  split
  · rfl
  · unfold Stage.air
    rw [t.line_cell]
    rfl

private lemma grazes_hop (i c) :
    Grazes (t.site (t.prev i) c) (t.fuelSite i) (t.site i c) t.eps :=
  grazes_slice fun _ hp _ hq hz h => by
    have m := (abs_le.mp (t.hop_range hp hq hz h)).2
    apply le_trans _ t.grow
    exact (div_le_iff₀ t.v_pos).mp (by linarith only [m,pow_le_one₀ t.s_pos.le t.s1 (n:=40)])

namespace Entry
variable (h : Hinge p.x)

lemma fog_nn (t : Theater) (r) : 0 ≤ t.fog r := (t.mist_nn r).trans (t.mist_le r)

variable [WAPI] [PrismAPI] (est : Estate t.kit)
include est

lemma print : A.Manuscript h.start (ceiling p) t.tagTrim
    (t.stretch (t.Pair r) ∘ h.pair.sig) := by
  have m : A.Marked (t.room p.b) t.tagTrim p.x := p.tag
  have l := m.ink est (t.room_end p.le) h.left h.x.live
  have right := m.ink est (t.room_end p.le) h.right h.y.live
  have s (d) : Real.exp (t.room p.b d) ≤ Real.exp (ceiling p d) :=
    Real.exp_le_exp.mpr (by rw [ceiling,t.room_step]; exact le_add_of_nonneg_right (by positivity))
  rintro ⟨⟨(_|_),k⟩,d⟩ z
  · exact (l (k,d) z).draft.mono le_rfl (s d) (fog_nn ..)
  let i := (k,d)
  change A.Draft h.start (t.area i z) (t.tagTrim d)
    (Real.exp (ceiling p d)) _ (t.block i z ∘ h.z.sig)
  rw [h.z_sig, show ∀ y x b, t.block i z ∘ (y + pm b x) =
      (t.block i z ∘ y) + pm b (t.block i z ∘ x) from by
      intros; funext; simp only [Function.comp_apply, Pi.add_apply, pm_apply,map_add]; cases ‹Bool›
      · rw [pm,pm]; rw [map_neg]; rfl
      · rfl,
    hop_blot]
  have cur := (right i z).draft
  split
  · rw [show ∀ b, pm b (0 : t.Ω _ → t.Lane → t.R) = 0 from by intro b; cases b <;> simp [pm], add_zero]
    exact cur.mono le_rfl (s d) (fog_nn ..)
  rename_i n
  have prev : (t.prev d).val < d.val := Nat.lt_of_succ_le (t.val_prev d n).le
  have skip : t.tagTrim (t.prev d) + 2*t.eps ≤ t.tagTrim d :=
    (add_le_add le_rfl (by exact t.seps)).trans (t.tagTrim_skip prev)
  have w := (l (k,t.prev d) z).dye est (y := t.gas h.motor i)
    (fuel_flake (A := t.hopAct (t.S r)) est h.motor () i)
    (h.gear.live.map fun y => y () i) (grazes_hop d _)
  have w := w.mono skip (Real.exp_le_exp.mpr (add_le_add le_rfl
    (show (t.N:ℝ)/2 ≤ (t.N:ℝ)^6 by exact (half_le_self (Nat.cast_nonneg _)).trans (le_self_pow₀ t.N1 (by decide))))) le_rfl
  have sum := t.room_skip p.b 0 prev
  simp only [zero_add] at sum
  have fee := (zero_add _).le.trans (t.mist_le r)
  cases h.plus
  · exact (cur.add (w.neg h.start.good) h.start.good).mono le_rfl sum fee
  · exact (cur.add w h.start.good).mono le_rfl sum fee

lemma steady (C : t.Rolling) (hA : A.Initial) (top : p.Top) :
    p.x.Steady (t.I.dust^64) := by
  intro h
  have k := p.step top C hA
  obtain ⟨q,m,c,e⟩ := A.publish h.start est le_rfl t.E_dbl (t.room_end k)
    (h.pair.live.map (t.stretch _)) (p.print h est)
  rw [h.sum_ht] at c
  have v : h.pair.H ≤ _ := (h.start.good.H_mono
    (h.pair.live.map (t.stretch _)) (fun _ _ e => (t.stretch _).injective e)).trans e
  let s : A.Entry r.dbl := ⟨q,_,add_nonneg p.nn (by positivity),k,m⟩
  have ceiling : q.e ≤ p.x.e + t.eps^8 :=
    p.protect top C s (show q.ht ≤ _ by linarith only [c]) le_rfl
  have b : h.pair.H - 2*p.x.e ≤ 2*t.eps^8 + t.eps^16 := by linarith only [ceiling,v]
  exact h.spin.trans ((mul_le_mul_of_nonneg_left b t.arm_pos.le).trans (by
    exact t.arm_gap))
end Entry
end Theater.Item
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Hinge.Toll -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems OAI.NumberTheory.RankCircuits Flow
variable {t : Theater} {r : Shard} {R : Inv.Roll}

namespace Bill
variable (q : Bill t r R)

abbrev paired := q.src.prod q.src

abbrev duo (i) : q.paired.Label × (q.fogs.Label × q.fogs.Label) →+
    (q.dst i).Label × (q.dst i).Label where
  toFun z := (q.eat i (((t.enlist _).symm z.1).1,z.2.1),
    q.eat i (((t.enlist _).symm z.1).2,z.2.2))
  map_zero' := Prod.ext (map_zero (q.eat i)) (map_zero (q.eat i))
  map_add' _ _ := by
    apply Prod.ext <;> funext <;> dsimp <;> rw [← map_add] <;> rfl

variable (x : Pile t r q.paired)

abbrev duoDeck (i) :=
  (x.pile.prod (q.haze.prod q.haze)).map (q.duo i)

lemma ray_duo (i) :
    (q.receipt.lift r.two).ray i x.stretch =
      (q.duoDeck x i).map (t.sheets _).toAddMonoidHom := by
  have m : (q.receipt.lift r.two).mist i =
      (r.two.copy q.fogs q.haze).map ((q.lift r.two).spray i) :=
    r.two.copy_along q.fogs (q.dst i) (q.fan i).toAddMonoidHom _
  rw [Receipt.ray,m,x.stretch_pile,t.sheet_copy,add_comm,Deck.map_map,Deck.map_map]
  rw [duoDeck,Deck.map_map]
  rw [Deck.prod_eq x.pile,Deck.add_map,Deck.map_map,Deck.map_map]
  congr 2 <;> apply AddMonoidHom.ext <;> intro z <;>
    funext ⟨⟨b,k⟩,j⟩ <;> cases b <;> rfl

lemma ask_duo (i) :
    (q.receipt.lift r.two).ask i x.stretch =
      (q.duoDeck x i).ent / t.E r / 2 := by
  rw [Receipt.ask,ray_duo,Deck.ent_map_eq _ (t.sheets _).injective,t.E_dbl,
    div_mul_eq_div_div_swap]

open scoped BigOperators in
 
lemma squeeze (p : q.receipt.Entry) (C : t.Rolling) (near : q.receipt.Near p)
    (cost : x.ht ≤ 2*p.ht) (rate : 2*p.e ≤ x.e)
    (g : ℝ) (drop : x.ramp ≤ 2*p.ramp - g)
    (fee : ∀ i, (q.duoDeck x i).ent / t.E r ≤ 2*q.receipt.ask i p + t.I.dust^48) :
    g ≤ t.I.dust^8 := by
  have toll : (q.receipt.lift r.two).toll x.stretch ≤ q.receipt.toll p + t.I.dust^48 := by
    unfold Receipt.toll
    apply le_trans (b := 𝔼 i, (q.receipt.ask i p + t.I.dust^48)) _
      (by rw [Finset.expect_add_distrib]; simp)
    refine Finset.expect_le_expect fun i _ => ?_
    rw [ask_duo]
    linarith only [fee i, show 0 ≤ t.I.dust^48 by positivity]
  have m := ((q.receipt.lift r.two).merit_award C x.stretch).trans
    ((q.receipt.award_lift C r.two).trans near)
  rw [Receipt.merit,Receipt.merit,Receipt.score,Receipt.score,x.stretch_ht,x.stretch_e] at m
  have l : 0 ≤ t.I.L := by exact t.L0
  have d : 0 < t.I.dust^8 := by exact pow_pos t.dust0 _
  apply le_of_mul_le_mul_left _ d
  have b : 2*t.I.dust^64 + 4*t.I.L*t.I.dust^48 ≤ t.I.dust^8 * t.I.dust^8 := by exact t.dgap
  linear_combination b + 2*m + cost + t.I.L*rate + t.I.dust^8*(drop + 2*x.stretch_ramp) + 4*t.I.L*toll
end Bill
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Hinge.Turn -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame
variable {t : Theater} {r : Shard} {a b : Shape (t.g r)}

namespace Theater.Frame
variable {F : t.Frame r}

private lemma track_apply_neg (x : F.Track a) (e : a.Hom b) :
    (-x).map e = -(x.map e) :=
  Track.ext fun _ _ => map_neg e _

lemma Track.pm_map (j : Bool) (x : F.Track a) (e : a.Hom b) :
    (pm j x).map e = pm j (x.map e) := by
  cases j
  · exact track_apply_neg x e
  · rfl

namespace Gear
variable (g : F.Gear) (j : Bool)

abbrev turn (x : F.Track a) := pm j (g.go x)

lemma turn_map (x : F.Track a) (e : a.Hom b) :
    Agree (g.turn j (x.map e)).sig ((g.turn j x).map e).sig := by
  unfold turn
  rw [Track.pm_map]
  cases j
  · exact (g.go_map x e).neg
  · exact g.go_map x e

lemma turn_pair (x : F.Track a) (y : F.Track b) :
    g.turn j (x.pair y) = (g.turn j x).pair (g.turn j y) := by
  unfold turn
  rw [go_pair]
  cases j <;> rfl

lemma turn_flip (x : F.Track a) :
    g.turn (!j) x = -g.turn j x :=
  pm_flip ..

lemma turn_listen (x : F.Track a) : (g.turn j x).Listen (t.s^8*a.vol) x := by
  cases j
  · exact (g.listen x).by_eq fun _ _ => congrArg (- ·)
  · exact g.listen x

variable {c : Shape (t.g r)}

lemma bend (x z : F.Track a) (e : a.Hom c) :
    ((x.map e).pair ((z + g.turn j x).map e)).H ≤
      (x.map e).H + (z.map e).H + t.s^8*c.vol := by
  let l := Track.Listen.self (x := (x.map e).pair (z.map e))
  have k := (l.fst.chain (g.turn_listen j (x.map e))).change (g.turn_map j x e)
  have m := (l.fst.pair (l.snd.add k)).entropy
  rw [Track.add_map]
  exact m.trans (add_le_add ((x.map e).pair_cap _) (by simp))

lemma bend_pair (x z : F.Track a) (u v : F.Track b)
    (e : (a.prod b).Hom c) :
    (((x.pair u).map e).pair (((z+g.turn j x).pair v).map e)).H ≤
      ((x.pair u).map e).H + ((z.pair (v + g.turn (!j) u)).map e).H + t.s^8*c.vol := by
  have k := g.bend j (x.pair u) (z.pair (v + g.turn (!j) u)) e
  rw [turn_pair] at k
  have d : z.pair (v + g.turn (!j) u) + (g.turn j x).pair (g.turn j u)
      = (z + g.turn j x).pair (v + g.turn (!j) u + g.turn j u) := rfl
  rw [d,show v + g.turn (!j) u + g.turn j u = v by simp [turn_flip]] at k
  exact k

end Gear

abbrev gears {s} (f : t.Motor r) (m : f.root ∈ s) : (t.clean r s).Gear :=
  ⟨f,L₀_mem _ m⟩

end Theater.Frame

lemma Pile.Steady.rate {p : Pile t r a} {δ} (h : p.Steady δ)
    {s} (x y : p.Seat) (f : t.Motor r)
    (l : x.root ∈ s) (k : y.root ∈ s) (m : f.root ∈ s)
    (xy : x.root ≠ y.root) (xf : x.root ≠ f.root) (yf : y.root ≠ f.root) (j : Bool) :
    (y.sing k + (gears f m).turn j (x.sing l)).H ≤ p.e + δ := by
  let v : Hinge p := ⟨x,y,f,xy,xf,yf,j⟩
  have e : v.roots ⊆ s := Finset.union_subset
    (Finset.union_subset (Finset.singleton_subset_iff.mpr l)
      (Finset.singleton_subset_iff.mpr k)) (Finset.singleton_subset_iff.mpr m)
  have a : (y.sing k + (gears f m).turn j (x.sing l)).sig = v.z.sig := by
    cases j <;> rfl
  change H₀ s _ ≤ _
  rw [a,H₀_subset e v.z.live]
  exact sub_le_iff_le_add'.mp (h v)
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Bridge.Screen -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame
variable {t : Theater} {r : Shard} {a b : Shape (t.g r)}

namespace Bill
variable {R : Inv.Roll} (q : Bill t r R)

abbrev Screen := (t.lab r).Roster q.stack

namespace Screen
variable {q} (w : q.Screen)

abbrev lane (j) : (q.pile j).Seat := w.seat j

abbrev fog : t.Ω r → q.fogs.Label := q.sign ∘ w.vec

lemma fog_inj : Function.Injective q.sign := by
  intro _ _ e
  exact funext fun j => (q.pile j).packet.inj (congrFun (q.transpose.injective e) j)

lemma display : Display w.roots w.fog q.haze :=
  ⟨_,w,q.sign,rfl,rfl,q.haze_stack⟩

end Screen

lemma Screen.over {q : Bill t r R} (w : q.Screen) : Over w.roots w.fog :=
  ⟨w.display.live,fun d => (w.feed_vec d).trans (Test.exact_le.mpr fun _ _ e =>
    Screen.fog_inj (e.eq le_rfl))⟩

namespace Screen
variable {q} (w : q.Screen)

lemma rate : H₀ w.roots w.fog = ∑ j, (q.pile j).e :=
  w.display.price.trans q.haze_entropy

lemma tune : t.Tune q.fogs w.fog := Tune.pi fun j => (w.lane j).tuned

abbrev track {s} (l : w.roots ⊆ s) : (t.clean r s).Track q.fogs :=
  ⟨w.fog,w.tune,L₀_sub l w.over.live⟩

variable {p : q.receipt.Entry} (v : p.Seat) (m : v.root ∉ w.roots)

include m in
lemma price (i) :
    H₀ ({v.root} ∪ w.roots) (fun u => q.eat i (v.note u,w.fog u)) = q.receipt.ask i p := by
  rw [Receipt.ask,← q.eat_deck]
  exact ((v.display.pair w.display (by simpa)).push (q.eat i)).price

include m in
 
lemma response {s} (l : w.roots ⊆ s) (k : v.root ∈ s) (i) :
    (((v.sing k).pair (w.track l)).map (q.test i)).H = q.receipt.ask i p := by
  rw [← w.price v m i]
  exact H₀_subset (Finset.union_subset
    (Finset.singleton_subset_iff.mpr k) l)
    ((v.display.pair w.display (by simpa)).push (q.eat i)).live

lemma fresh (q : Bill t r R) (s : Finset (t.lab r).Root) :
    ∃ w : q.Screen, Disjoint s w.roots := Batch.exists_fresh _ _
end Screen
end Bill
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Bridge.Timer -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame
variable {t : Theater} {r : Shard} {a b : Shape (t.g r)}

namespace Bill
variable {R : Inv.Roll} (q : Bill t r R)

namespace Screen
variable {q} (w : q.Screen)
variable {p : q.receipt.Entry} (v : p.Seat) (i : R.Ω)
variable {s} (l : w.roots ⊆ s) (k : v.root ∈ s)
variable (n : (t.clean r s).Track q.fogs)

lemma time (m : v.root ∉ w.roots)
    {u} (e : u ⊆ s) (d : Disjoint ({v.root} ∪ w.roots) u) (h : L₀ u n.sig) :
    (((v.sing k).pair (w.track l + n)).map (q.test i)).H ≤
      q.receipt.ask i p + (w.track l + n).H - ∑ j, (q.pile j).e := by
  let s' := ({v.root} ∪ w.roots) ∪ u
  have e' : s' ⊆ s := Finset.union_subset
    (Finset.union_subset (Finset.singleton_subset_iff.mpr k) l) e
  have dis : Disjoint ({v.root} : Finset _) w.roots := by simpa
  have o := v.over.pair w.over dis
  let g (a : t.Ω r) := (v.note a,(w.track l+n).sig a)
  have eq : (fun a => (v.note a,w.fog a)) + (fun a => (0,n.sig a)) = g :=
    funext fun _ => Prod.ext (add_zero _) rfl
  have y : L₀ u (fun a => ((0 : q.src.Label), n.sig a)) := Live.map h (Prod.mk (0 : q.src.Label))
  have j := o.dpi y d (q.eat i)

  have z : L₀ s' g := eq ▸ Live.map₂ (L₀_sub Finset.subset_union_left o.live)
    (L₀_sub Finset.subset_union_right y) (·+·)
  have price : H₀ ({v.root} ∪ w.roots) ((q.eat i) ∘ fun a => (v.note a,w.fog a)) = q.receipt.ask i p := w.price v m i
  rw [eq,price,H₀_pair dis v.L w.over.live,w.rate,
    ← H₀_subset e' z] at j
  change H₀ s' ((q.eat i) ∘ g) ≤ _ at j
  rw [← H₀_subset e' (Live.map z (q.eat i)),
    ← H₀_subset (Finset.singleton_subset_iff.mpr k) v.L] at j
  refine j.trans ?_
  calc
    _ ≤ H₀ s v.note + (w.track l + n).H - (H₀ s v.note + ∑ j, (q.pile j).e)
        + q.receipt.ask i p := add_le_add (sub_le_sub ((good_roots ..).H_pair (v.on k)
        (w.track l+n).live) le_rfl) le_rfl
    _ = _ := by ring
end Screen
end Bill
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Hinge.Stable -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame
variable {t : Theater} {r : Shard} {a b : Shape (t.g r)}

namespace Bill
variable {R : Inv.Roll} (q : Bill t r R)

local instance {t : Stage} {r : Shard} (a : Shape (t.g r)) : Module (t.g r).𝕜 a.Sig := Theater.stringMod a

abbrev proj (i) : q.fogs.Hom (q.fog i) := LinearMap.proj i

variable {q}

lemma fog_price {F : t.Frame r} (x : F.Track q.fogs) :
    x.H ≤ ∑ i, (x.map (q.proj i)).H := by
  let l := fun i => (x.map (q.proj i)).live
  refine le_trans (F.good.H_mono (Live.pi (f := fun z i => (x.map (q.proj i)).sig z) l) ?_)
    (F.good.H_pi l)
  exact fun _ _ e => funext fun k => funext fun i => congrFun (congrFun e i) k

lemma fog_steady (v w : q.Screen) {s} (g : t.Motor r) (j : Bool)
    (l : v.roots ⊆ s) (k : w.roots ⊆ s) (m : g.root ∈ s)
    (d : Disjoint v.roots w.roots) (dv : g.root ∉ v.roots) (dw : g.root ∉ w.roots)
    (δ : ℝ) (h : ∀ i, (q.pile i).Steady δ) :
    (w.track k + (gears g m).turn j (v.track l)).H ≤
      ∑ i, (q.pile i).e + Fintype.card q.I * δ := by
  rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const,← Finset.sum_add_distrib]
  apply (fog_price _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  have z := (h i).rate (v.lane i) (w.lane i) g (l (v.mem i)) (k (w.mem i)) m
    (Finset.disjoint_iff_ne.mp d _ (v.mem i) _ (w.mem i))
    (ne_of_mem_of_not_mem (v.mem i) dv) (ne_of_mem_of_not_mem (w.mem i) dw) j
  rw [Track.add_map]
  apply le_trans (Track.change_le ?_) z
  exact Agree.add (.refl _) ((gears g m).turn_map j (v.track l) (q.proj i)).symm

variable (v w : q.Screen) (g : t.Motor r) (j : Bool) {s}

lemma turn_live (l : v.roots ⊆ s) (m : g.root ∈ s) :
    L₀ (insert g.root v.roots) ((gears g m).turn j (v.track l)).sig := by
  have x := pass_live g v.tune (L₀_sub (Finset.subset_insert g.root _) v.over.live)
    (L₀_mem _ (Finset.mem_insert_self ..))
  cases j
  · exact Live.map x (- ·)
  · exact x

lemma screened {p : q.receipt.Entry} (y : p.Seat) (i)
    (l : v.roots ⊆ s) (k : w.roots ⊆ s) (m : g.root ∈ s) (n : y.root ∈ s)
    (d : Disjoint v.roots w.roots) (dv : g.root ∉ v.roots) (dw : g.root ∉ w.roots)
    (yv : y.root ∉ v.roots) (yw : y.root ∉ w.roots) (yg : y.root ≠ g.root)
    (δ : ℝ) (h : ∀ i, (q.pile i).Steady δ) :
    (((y.sing n).pair (w.track k + (gears g m).turn j (v.track l))).map (q.test i)).H ≤
      q.receipt.ask i p + Fintype.card q.I * δ := by
  have z := w.time y i k n _ yw (Finset.insert_subset m l)
    (by simp [d.symm,yv,dw,yg.symm]) (turn_live v g j l m)
  linarith only [z,fog_steady v w g j l k m d dv dw δ h]
end Bill
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Hinge.Open -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame
variable {t : Theater} {r : Shard} {a b : Shape (t.g r)}

namespace Hinge
variable {p : Pile t r a} (h : Hinge p)

lemma ready : h.τ.Ready (tap h.gas (-1)) (tap h.pair.sig) := h.center_good

abbrev openFrame : t.Frame r := ⟨_,_,h.ready.after⟩

abbrev jewel : h.openFrame.Track (a.prod a) := ⟨_,h.pair.tune,.refl⟩

def credit := h.τ.charge (tap h.gas (-1)) (tap h.pair.sig) + h.fuel

lemma credit_large : h.gain ≤ t.arm * h.credit :=
  h.head.trans (mul_le_mul_of_nonneg_left
    (add_le_add (h.center_good.cold.mono h.ready.order.cold
      (add_le_add le_rfl (by simp [tap]))) le_rfl) t.arm_pos.le)

lemma credit_nn : 0 ≤ h.credit :=
  nonneg_of_mul_nonneg_right (h.gain_nn.trans h.credit_large) t.arm_pos

lemma cut {k Y s} (bid : h.τ.Bid none (tap h.gas (-k) + Y) s)
    (good : h.openFrame.τ.Good Y) :
    h.openFrame.τ.p Y ≤ s + k*h.fuel - k*h.credit := by
  apply ((bid.down ?_).peel_cold (A := tap h.gas (-1)) (B := tap h.pair.sig) (s := k) good).trans
  · unfold credit; exact le_of_eq (by ring)
  simp [tap]

lemma value : 2*p.e ≤ h.jewel.H := by
  have g : h.openFrame.τ.Good (tap h.pair.sig) := h.openFrame.good
  have e := rebate (show h.openFrame.τ.Good (tap h.pair.sig + 0) by rw [add_zero]; exact g)
    (by simp)
  rw [add_zero,add_zero] at e
  change 0 ≤ _ + h.jewel.H at e
  linarith only [e,h.cut h.tail (g.stamp _),h.credit_nn]

lemma drop : h.openFrame.τ.p (t.run _ h.pair.sig) ≤ 2*p.ramp - h.gain := by
  linarith only [h.cut h.incline (good_run _ _ h.openFrame.good),h.credit_large]
end Hinge
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Hinge.Loot -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame
variable {t : Theater} {r : Shard} {a b : Shape (t.g r)}

namespace Hinge
variable {p : Pile t r a} (h : Hinge p)

abbrev DuoPile := Pile t r (a.prod a)

structure Loot (q : DuoPile (a := a)) : Prop where
  cost : q.ht ≤ 2*p.ht
  rate : 2*p.e ≤ q.e
  drop : q.ramp ≤ 2*p.ramp - h.gain
  fee {s} {A B : Type} {g : t.Ω r → B} {b : Flow.Deck t.P.flow B}
    (showed : Display s g b) (d : Disjoint h.roots s) (k : (a.prod a).Label × B → A) :
    ((q.pile.prod b).push k).ent / t.E r ≤ H₀ (h.roots ∪ s) (fun u => k (h.pair.sig u,g u))

lemma collect : ∃ q, h.Loot q := by
  obtain ⟨q,m⟩ := Matched.obtain h.jewel
  refine ⟨q,⟨?_,?_,?_,?_⟩⟩
  · rw [two_mul,← h.sum_ht]
    exact m.cost_le
  · rw [m.entropy]
    exact h.value
  · apply (Matched.run (τ := h.openFrame.τ) (z := h.pair.sig) m).trans
    exact h.drop
  · intro _ _ _ _ _ showed d k
    exact (m.fee showed d k).trans
      ((good_wings h.openFrame.good d).H_start
        (Live.map (Live.pair (left_Lw h.jewel.live) (right_Lw showed.live)) k))
end Hinge
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Hinge.Winner -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame
variable {t : Theater} {r : Shard} {a b : Shape (t.g r)}

namespace Bill
variable {R : Inv.Roll} (q : Bill t r R)

variable {q} {p : q.receipt.Entry} (v : Hinge p) {x : Pile t r q.paired}
variable (k : v.Loot x) (i : R.Ω)
variable (δ : ℝ) (h : ∀ i, (q.pile i).Steady δ)
include k h in
 
lemma test_low :
    (q.duoDeck x i).ent / t.E r ≤
      2*q.receipt.ask i p + Fintype.card q.I * δ + t.s^8*(q.dst i).vol := by
  obtain ⟨m,d⟩ := Screen.fresh q v.roots
  obtain ⟨n,d'⟩ := Screen.fresh q (v.roots ∪ m.roots)
  obtain ⟨e,g⟩ := Finset.disjoint_union_left.mp d'
  have dis := Finset.disjoint_union_right.mpr ⟨d,e⟩
  let s := v.roots ∪ (m.roots ∪ n.roots)
  have f : v.roots ⊆ s := Finset.subset_union_left
  have l : m.roots ⊆ s := Finset.subset_union_left.trans Finset.subset_union_right
  have b : n.roots ⊆ s := Finset.subset_union_right.trans Finset.subset_union_right
  let X := v.left.sing (f v.l)
  let Y := v.right.sing (f v.r_mem)
  let G := gears v.motor (f v.m)
  let Z := Y + G.turn v.plus X
  let reply := ((X.pair (m.track l)).map (q.test i)).pair (((Z.pair (n.track b))).map (q.test i))
  have P : (X.pair Z).sig = v.pair.sig := by
    have z : Z.sig = v.z.sig := by
      change Y.sig + (pm v.plus (G.go X)).sig = _
      rw [pm_sig,v.z_sig]
      rfl
    exact congrArg (fun f u i => (X.sig u i, f u i)) z
  apply (k.fee (m.display.pair n.display g) dis (q.duo i)).trans
  rw [← P]
  have red : H₀ s ((t.enlist (q.dst i)).symm ∘ reply.sig) ≤ reply.H :=
    (good_roots ..).H_mono reply.live fun _ _ => congrArg _
  apply red.trans
  apply (G.bend_pair v.plus X Y _ _ (q.test i)).trans
  have first := m.response v.left (Finset.disjoint_left.mp d v.l) l (f v.l) i
  have second := screened m n v.motor (!v.plus) v.right i l b (f v.m) (f v.r_mem)
    g (Finset.disjoint_left.mp d v.m) (Finset.disjoint_left.mp e v.m)
    (Finset.disjoint_left.mp d v.r_mem) (Finset.disjoint_left.mp e v.r_mem) v.rm δ h
  exact add_le_add ((add_le_add first.le second).trans (by linarith only)) le_rfl

lemma winner_steady (C : t.Rolling)
    (fog : ∀ i, (q.pile i).Steady (t.I.dust^64))
    (len : Fintype.card q.I ≤ t.I.H ^ 2)
    (dst : ∀ i, (q.dst i).vol ≤ t.I.H ^ 2)
    (near : q.receipt.Near p) :
    p.Steady (t.I.dust^8) := by
  intro v
  obtain ⟨x,k⟩ := v.collect
  refine q.squeeze x p C near k.cost k.rate _ k.drop (fun i => ?_)
  apply (test_low v k i _ fog).trans
  rw [add_assoc]
  apply add_le_add le_rfl
  exact t.fine_bound len (dst i) (q.dst i).vol_nonneg
end Bill
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Move.Free -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Theater
open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

variable {t : Theater} {r : Shard} (w : t.Motor r)
  {a : Shape (t.g r)} {f : t.Ω r → a.Label}

open Apex.Drum

abbrev earX (f : t.Ω r → a.Label) : t.Ω r → X (t.hopAct a) Unit Unit t.k :=
  fun u _ _ x => t.ear a x f u

abbrev loop (f : t.Ω r → a.Label) :=
  output (t.hopAct a) (earX f) w.sym

lemma loop_at (x) : (fun u => loop w f u () () x) =
    beam (t.air a x) (t.ear a (t.prevWire a x) f) (t.gas w x.1) := by
  rw [loop, output_paths]
  let : Unique (Paths (t.hopAct a) x) :=
    { default := ⟨(_, _),rfl,rfl⟩
      uniq := fun p => Subtype.ext (Prod.ext p.2.1 p.2.2) }
  rw [finsum_unique]
  rfl

lemma loop_high (s : Spirit (t.space r))
    (small : a.vol ≤ t.I.H^2) (tune : t.Tune a f)
    {τ : (t.lab r).Trace} {G : Exact (t.Ω r)}
    (h : τ.Good G) (l : τ.Live G f) (n : w.root ∉ τ.roots) :
    τ.H G f ≤ (τ.enlarge {w.root}).H (G + tap w.sym) (loop w f) + a.vol/t.N := by
  have x : XTyped (earX f) := fun _ _ _ => tune _
  have e : τ.Live G (earX f) := l.map fun z (_ _ : Unit) => t.see a z
  refine (h.H_mono e (fun _ _ j => (t.see a).injective (congrFun (congrFun j ()) ()))).trans ?_
  have warm := t.warmHop a small
  have few : (Nat.card Unit : ℝ)*t.k ≤ t.hits := by
    rw [Nat.card_unique]
    rw [Nat.cast_one, one_mul]
    exact t.tall.2.trans (t.H2s.trans (le_self_pow₀ t.invs1 (by decide : (8:ℕ) ≠ 0)))
  refine (liftH s warm.ready few w x h e n).trans (add_le_add le_rfl ?_)
  have i := warm.value (t.space r) Unit Unit
  rw [t.xCapHop] at i ⊢
  have j : (2*t.s^2 + 12*t.v)*a.vol ≤ a.vol/t.N := by
    have n := zero_lt_one.trans_le t.N1
    rw [le_div_iff₀ n,mul_right_comm]
    apply mul_le_of_le_one_left a.vol_nonneg
    linarith only [t.sN,mul_le_mul_of_nonneg_right t.v_s n.le, mul_nonneg n.le (sq_nonneg t.s)]
  linarith only [i,j]

lemma loop_fee (tune : t.Tune a f)
    {τ : (t.lab r).Trace} {G : Exact (t.Ω r)}
    (h : τ.Good G) (l : τ.Live G f) (m : τ.Live G w.sym) :
    τ.H G (loop w f) ≤ τ.H G (t.pass w a f) + a.vol/t.N := by
  have x : XTyped (earX f) := fun _ _ _ => tune _
  have e : τ.Live G (earX f) := l.map fun z (_ _ : Unit) => t.see a z
  have y : YTyped (A := t.hopAct a) w.sym := fuel_typed w
  have o := output_live x y e m
  let tail (u) (x : t.Wire a) := if x.1.2 = 0 then loop w f u () () x else 0
  have j : τ.Live G tail := o.map fun z (x : t.Wire a) =>
    if x.1.2 = 0 then z () () x else 0
  have cost : Cheap tail (a.vol/t.N) := by
    refine Cheap.mono (.pi fun z => ?_) (t.cap_row a 0)
    by_cases hz : z.1.2 = 0
    · simp only [tail,hz,ite_true]
      exact cheap_cap (output_typed x y () () z)
    · simp only [tail,hz,ite_false]
      exact ⟨fun τ _ _ _ => by rw [mul_zero]; exact .le (Test.exact_le.mpr fun _ _ _ => rfl)⟩
  have p := pass_live w tune l m
  refine (h.H_mono (p.pair j) ?_).trans ((h.H_pair p j).trans
    (add_le_add le_rfl (cost.H h j)))
  intro u v uv
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj uv
  funext _ _ z
  by_cases hz : z.1.2 = 0
  · simpa only [tail, hz, ite_true] using congrFun h₂ z
  · have eq : t.ear a z (t.pass w a f) u = t.ear a z (t.pass w a f) v :=
      congrArg (fun z' => t.see a z' z) h₁
    rwa [pass_ear,ite_eq_right hz,← loop_at] at eq

lemma pass_high (s : Spirit (t.space r))
    (small : a.vol ≤ t.I.H^2) (tune : t.Tune a f)
    {τ : (t.lab r).Trace} {G : Exact (t.Ω r)}
    (h : τ.Good G) (l : τ.Live G f) (n : w.root ∉ τ.roots) :
    τ.H G f ≤ (τ.enlarge {w.root}).H (G + tap w.sym) (t.pass w a f) + 2*(a.vol/t.N) := by
  rw [two_mul,← add_assoc]
  exact (loop_high w s small tune h l n).trans
    (add_le_add (loop_fee w tune (w.add_good h n _) (l.enlarge_left _ _) (.le Test.snd_le)) le_rfl)
end Theater
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Hinge.Flat -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame
variable {t : Theater} {r : Shard} {a b : Shape (t.g r)}

lemma launch (s : Spirit (t.space r)) {D}
    (x : (t.clean r D).Track a) (g : t.Motor r) (m : g.root ∉ D)
    (small : a.vol ≤ t.I.H^2) :
    x.H ≤ H₀ (D ∪ {g.root}) (t.pass g a x.sig) + 2*(a.vol/t.N) := by
  apply (pass_high g s small x.tune (good_roots ..) x.live m).trans
  unfold H₀
  have d : Disjoint D {g.root} := by simpa
  have w := g.add_good (good_roots D 0) m 0
  have y := pass_live g x.tune (x.live.enlarge_left {g.root} _) (.le Test.snd_le)
  rw [start_enlarge] at w y ⊢
  have eq : rootsTest (D ∪ {g.root}) 0 = _ :=
    (rootsTest_union d 0).trans (congrArg _ (rootsTest_singleton _ _))
  exact add_le_add
    (H_congr w (good_roots ..) y
      (.le (by rw [eq]; exact add_le_add le_rfl (g.from_root _)))
      (.le (by rw [eq]; exact add_le_add le_rfl (g.to_root _)))).le le_rfl

namespace Pile
open Flow (Deck)

lemma display_sum (p : Pile t r a) (x y : p.Seat) (n : x.root ≠ y.root) :
    Display ({x.root} ∪ {y.root}) (x.note + y.note) (p.pile + p.pile) := by
  exact (x.display.pair y.display (by simpa)).push (fun z => z.1+z.2)

lemma Steady.flat {p : Pile t r a} (h : p.Steady (t.I.dust^8))
    (s : Spirit (t.space r)) (small : a.vol ≤ t.I.H^2) :
    p.Flat := by
  let x : p.Seat := ⟨0⟩
  obtain ⟨y,d⟩ := Seat.fresh p {x.root}
  have xy : x.root ≠ y.root := Ne.symm (by simpa using d)
  let D : Finset _ := {x.root} ∪ {y.root}
  obtain ⟨g,m⟩ := LEX.Env.Seat.exists_fresh (t.refinery r) D
  let B := D ∪ {g.root}
  obtain ⟨z,n⟩ := Seat.fresh p B
  have xD : x.root ∈ D := by simp [D]
  have yD : y.root ∈ D := by simp [D]
  have xB : x.root ∈ B := Finset.subset_union_left xD
  have yB : y.root ∈ B := Finset.subset_union_left yD
  have gB : g.root ∈ B := by simp [B]
  let G := gears g gB
  let X := x.sing xB
  let Y := y.sing yB
  have t0 := z.over.triangle (by simpa) (G.go X).live (G.go Y).live
  let C := {z.root} ∪ B
  have inc : B ⊆ C := Finset.subset_union_right
  have k : z.root ∈ C := by simp [C]
  have x0 := h.rate x z g (inc xB) k (inc gB) (ne_of_mem_of_not_mem xB n)
    (ne_of_mem_of_not_mem xD m) (ne_of_mem_of_not_mem gB n).symm true
  have y0 := h.rate y z g (inc yB) k (inc gB) (ne_of_mem_of_not_mem yB n)
    (ne_of_mem_of_not_mem yD m) (ne_of_mem_of_not_mem gB n).symm false
  have a0 : (G.go (X+Y)).H ≤ p.e + 2*t.I.dust^8 := by
    apply (Track.change_le (G.go_add X Y)).trans
    rw [z.H] at t0
    apply (t0.trans (sub_le_sub (add_le_add x0 y0) le_rfl)).trans
    change (_+_)-p.e ≤ _
    exact le_of_eq (by ring)
  have a1 := launch s (x.sing xD + y.sing yD) g m small
  change H₀ D (x.note+y.note) ≤ (G.go (X+Y)).H + _ at a1
  rw [(p.display_sum x y xy).price] at a1
  rw [Flat,Deck.defect,sub_div, ← p.e_eq]
  have b : 2*t.I.dust^8 + 2*(a.vol/t.N) ≤ t.I.dust^4 + a.vol/t.I.G^100 := by
    exact add_le_add (by exact t.dcut (by decide) (by norm_num)) (by exact t.cut_room a.vol_nonneg)
  linarith only [a0,a1,b]
end Pile
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Run -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame
variable {t : Theater} {r : Shard}

open OAI.NumberTheory.RankCircuits.Spectrum

lemma nil_steady {a : Shape (t.g r)} (v : a.vol ≤ t.I.M) :
    (Pile.nil t r a).Steady t.I.dust := by
  intro h
  have e := (h.gear.turn_listen h.plus h.x).entropy
  change h.push.H ≤ _ at e
  have u : h.x.H = 0 := (h.left.steady _).trans (Pile.nil_e ..)
  have j : t.s^8*a.vol ≤ t.I.dust := by exact (mul_le_mul (t.spow1 (by decide)) (v.trans t.MleH) a.vol_nonneg t.s_pos.le).trans (by simpa using t.sprod (by decide : 1+1 ≤ 10000))
  exact sub_le_iff_le_add'.mpr ((Track.pair_bound (x := h.y) (y := h.push)
    (fun _ _ => congrArg₂ (· + ·))).trans (add_le_add h.base.le
      (e.trans (by rw [u,zero_add]; exact j))))

variable [WAPI]

namespace Theater.House
variable (h : t.House)
include h

lemma rolling : t.Rolling := ⟨h.estate.traffic,Pile.cap⟩

variable [PrismAPI]

lemma origin {a : Shape (t.g r)} {x : Pile t r a} (m : x.Origin) :
    x.Steady (t.I.dust^64) := by
  cases m with
  | full x e => exact (Pile.Steady.full e).mono (by positivity)
  | tag p init top => exact p.steady h.estate h.rolling init top

lemma winner {R} {q : Bill t r R} (s : q.Scope (t.I.H^2))
    {p} (n : q.receipt.Near p) : p.Steady (t.I.dust^8) :=
  Bill.winner_steady h.rolling (fun i => h.origin (s.origin i)) s.len s.dst n

lemma social : t.Social :=
  fun _ s _ n => (h.winner s n).flat (h.atSpace _) s.src

end Theater.House

namespace Script.Play

variable {t : Script} (q : Play t r) (h : t.toTheater.House)

include h

lemma steady [PrismAPI] {k} (hp : t.plain r (.key k)) :
    (q.supplier k).Steady t.I.dust := by
  match k with
  | .nil a => exact nil_steady a.property
  | .win j => exact (h.winner ((q.m.scope j).mono (by exact t.MleH.trans (le_self_pow₀ t.H1 (by decide)))) (q.near j)).mono (by exact t.dust_le (by decide))
  | .mark (.mask u) => exact (h.origin (q.m.origin u)).mono (by exact t.dust_le (by decide))
  | .mark (.gate _) => exact False.elim hp
end Script.Play
end OAI.NumberTheory.EllipticRank.Gate
end
end
