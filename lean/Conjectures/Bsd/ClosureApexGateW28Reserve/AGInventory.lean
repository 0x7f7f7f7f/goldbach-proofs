import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase27
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGGame
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGLock
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase28

/- SPDX-License-Identifier: Apache-2.0
   Adapted from OpenAI, openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Each section below identifies its upstream module. -/

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Scale
variable (s : Scale)
theorem exec_sum {a b : ℕ} (ha : a ≤ s.T^40) (hb : b ≤ s.T^40) :
    a+b ≤ s.T^41 := by
  exact (Nat.add_le_add ha hb).trans (by rw [← two_mul]; exact s.two_pow_le_nat (by decide))

theorem exec_rich {a b : ℕ} (ha : a ≤ s.T^40) (hb : b ≤ s.T^40) :
    ((a+b:ℕ):ℝ) ≤ (s.T:ℝ)^300 := by
  exact_mod_cast (s.exec_sum ha hb).trans (s.pow_mono_nat (by decide : 41 ≤ 300))

theorem exec_walk {a : ℕ} (ha : a ≤ s.T^41) : (a:ℝ) ≤ s.H / 2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
  refine le_trans ?_ (s.T_pow_le_H (by decide : 42 ≤ 1000000))
  exact_mod_cast (Nat.mul_le_mul_left 2 ha).trans (s.two_pow_le_nat (by decide : 41 < 42))

theorem exec_below {a : ℕ} (ha : a ≤ s.T^41) :
    (a:ℝ) * (s.M:ℝ)^5 ≤ (s.T:ℝ)^45 := by
  have k := Nat.mul_le_mul ha s.M5_le_T_nat
  rw [← pow_succ] at k
  exact_mod_cast k.trans (s.pow_mono_nat (by decide : 41+1 ≤ 45))

set_option maxRecDepth 4096 in
theorem exec_card {a : ℕ} (ha : a ≤ s.T^50) :
    (a:ℝ) * (1 / (s.T:ℝ)^300) ≤ 1 / (s.T:ℝ)^200 := by
  rw [mul_one_div,div_le_div_iff₀ (s.T_pow_pos _) (s.T_pow_pos _),one_mul]
  have h : (a:ℝ) ≤ (s.T:ℝ)^50 := by exact_mod_cast ha
  refine (mul_le_mul_of_nonneg_right h (s.T_pow_pos 200).le).trans ?_
  rw [← pow_add]
  exact s.T_pow_mono (by decide)

theorem exec_fee {v : ℝ} (hv : 0 ≤ v) : 0 ≤ s.fee v :=
  (add_nonneg s.dust_nn (div_nonneg hv (pow_pos s.G_real _).le))
end OAI.NumberTheory.EllipticRank.Inv.Scale
end

/- OAI.NumberTheory.EllipticRank.Inv.Price.Risk -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
open OAI.NumberTheory.RankCircuits.Flow

open Gems

variable {P : Palette} {E : P.Extra} {w : P.Wallet}

variable {α : Shape P.g} {ι : Type} [Fintype ι]

def risk (w : P.Wallet) {K I : Shape P.g} (b : Bundle P.W (K.prod I))
    (k : Bundle P.W K) (i : Bundle P.W I) :=
  2 * w.q.minusK b k + 2 * w.wire b i - wr b - wr k - wr i

theorem Execution.delta {K I : Shape P.g} {a b : Bundle P.W (K.prod I)}
    {k : Bundle P.W K} {i : Bundle P.W I} {w' alt : P.Wallet} {s : P.Stamp}
    (e : w.Execution a b k i w' alt s) :
    w'.delta (s.one _) (k.prod i) ≤
      w.delta a b + (w.risk b k i - 2 * alt.q.proj b) +
      (P.s.G : ℝ)^2 * (we a + we b + we (k.prod i) + P.s.fee (K.prod I).vol) := by
  unfold Wallet.delta risk
  rw [wr_one,we_one,wr_prod,we_prod]
  have qa := we_nn a
  have qb := we_nn b
  have qk := we_nn k
  have qi := we_nn i
  have qf := P.s.exec_fee (K.prod I).vol_nonneg
  have g : (100:ℝ) ≤ P.s.G := by
    exact_mod_cast (show 100 ≤ P.s.G from (by decide : 100 ≤ 1000000).trans P.s.G_lower)
  have bound : 12 * (P.s.G:ℝ) + 10 ≤ (P.s.G:ℝ)^2 := by nlinarith only [g]
  have u := mul_le_mul_of_nonneg_right bound
    (add_nonneg (add_nonneg (add_nonneg qa qb) (add_nonneg qk qi)) qf)
  have w := mul_nonneg (Nat.cast_nonneg P.s.G : (0:ℝ) ≤ P.s.G)
    (add_nonneg (add_nonneg qa qb) (add_nonneg qk qi))
  linarith only [e.rate,e.err,e.diff,qa,qb,qk,qi,qf,u,w]

namespace Sound

variable (hw : Sound E w)
include hw

theorem proj_empty (a : Bundle P.W (α.prod (.empty _))) (h : w.Has a.slots) :
    w.q.proj a = 0 :=
  (hw.cold_same (a.proj_empty 1)).trans ((hw.core a.ctx h).zero none)

theorem risk_stub (a b : Bundle P.W α) (h : w.Has a.slots) :
    w.risk a.stub b (.nil _) ≤ w.delta a b := by
  have g : w.q.minusK a.stub b = w.q.diff a b :=
    hw.cold_same (a.minusK_stub b)
  unfold risk delta
  rw [g,wr_nil,show wr a.stub = wr a from rfl]
  linarith only [hw.wire_nil a.stub h,we_nn a,we_nn b]

theorem delta_pi {X : ι → Shape P.g} (a b : ∀ j, Bundle P.W (X j))
    (h : w.Has ((Bundle.pi a).slots.prod (Bundle.pi b).slots)) :
    w.delta (.pi a) (.pi b) ≤ ∑ j, w.delta (a j) (b j) := by
  let same := Bundle.diff_pi (P := Clock.dry) a b
  have g : w.q.diff (.pi a) (.pi b) ≤ ∑ j, w.q.diff (a j) (b j) :=
    (hw.cold_same same).trans_le (hw.cold_pi _ (h.of_bag
      (by rw [← same.bag,Bundle.slots_diff])))
  simp only [delta,wr_pi,we_pi,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  linarith only [g]

variable {K I : ι → Shape P.g} (b : ∀ j, Bundle P.W ((K j).prod (I j)))
  (k : ∀ j, Bundle P.W (K j)) (i : ∀ j, Bundle P.W (I j))

theorem risk_pi
    (h : w.Has ((Bundle.fuse b).slots.prod ((Bundle.pi k).prod (Bundle.pi i)).slots)) :
    w.risk (.fuse b) (.pi k) (.pi i) ≤ ∑ j, w.risk (b j) (k j) (i j) := by
  rw [Bundle.slots_prod] at h
  let same := Bundle.minusK_fuse (P := Clock.dry) b k
  have g : w.q.minusK (.fuse b) (.pi k) ≤ ∑ j, w.q.minusK (b j) (k j) :=
    (hw.cold_same same).trans_le (hw.cold_pi _ (h.sub (by
      rw [← same.bag,Bundle.slots_minusK]
      simp only [SlotList.bag_prod]
      exact add_le_add le_rfl le_self_add)))
  have t := hw.wire_pi b i (h.sub (by
    simp only [SlotList.bag_prod]; exact add_le_add le_rfl le_add_self))
  simp only [risk,show wr (.fuse b) = wr (.pi b) from rfl,wr_pi,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  linarith only [g,t]

end Sound
end OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Execute.Split -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

structure Op (P : Palette) where
  K : Shape P.g
  I : Shape P.g
  b : Bundle P.W (K.prod I)
  k : Bundle P.W K
  i : Bundle P.W I

variable {ι : Type} [Fintype ι]

namespace Op

abbrev shape (p : P.Op) := p.K.prod p.I
abbrev result (p : P.Op) := p.k.prod p.i

abbrev stub {K} (a b : Bundle P.W K) : P.Op :=
  ⟨_,_,a.stub,b,.nil _⟩

abbrev pi (p : ι → P.Op) : P.Op :=
  ⟨_,_,.fuse (fun j => (p j).b),.pi (fun j => (p j).k),.pi (fun j => (p j).i)⟩

variable (p : ι → P.Op)

theorem pi_vol : (pi p).shape.vol = ∑ j, (p j).shape.vol := by
  simp [shape,pi,Shape.vol_prod,Shape.vol_pi,finsum_eq_sum_of_fintype,Finset.sum_add_distrib]

theorem pi_input : (pi p).b.l.bag = ∑ j, (p j).b.l.bag :=
  SlotList.bag_pi _

theorem pi_result : (pi p).result.l.bag = ∑ j, (p j).result.l.bag := by
  simp only [result,pi,Bundle.l_prod,Bundle.l_pi,SlotList.bag_prod,SlotList.bag_pi,Finset.sum_add_distrib]

variable {μ : P.Mask}

def Action (μ : P.Mask) (q : P.Op) (a b : P.Cargo) : Prop :=
  μ.Represents q.b a ∧ μ.Represents q.result b

theorem action_stub {K} {a b : Bundle P.W K} {m n}
    (ha : μ.Represents a m) (hb : μ.Represents b n) : Action μ (stub a b) m n := by
  refine ⟨ha,?_⟩
  simp only [Mask.Represents,result,stub,Bundle.l_prod,Bundle.l_nil,SlotList.bag_prod,SlotList.bag_nil,add_zero]
  exact hb

theorem action_pi {a b : ι → P.Cargo} (h : ∀ j, Action μ (p j) (a j) (b j)) :
    Action μ (pi p) (∑ j, a j) (∑ j, b j) := by
  simp only [Action,Mask.Represents,map_sum]
  rw [pi_result,pi_input]
  exact ⟨Finset.sum_congr rfl (fun j _ => (h j).1),Finset.sum_congr rfl (fun j _ => (h j).2)⟩

end Op

namespace Seal
variable {s : Seal W B} {x y : State W}

def Priced (s : Seal W B) (p : P.Op) (f : ℝ) : Prop :=
  ∀ ⦃x z : State W⦄, s.Near x → Ready B.toCabinet s.mask z ((P.s.T : ℝ)^300) →
    x.w.risk p.b p.k p.i - 2 * z.w.q.proj p.b ≤
      f + p.shape.vol / (P.s.G : ℝ)^58 + 1 / (P.s.T : ℝ)^300

def Covered (s : Seal W B) (p : P.Op) (f : ℝ) : Prop :=
  s.Frame p.b → s.Frame p.result →
  ∀ {x y}, s.Near x → s.Near y →
    x.w.risk p.b p.k p.i - 2 * y.w.q.proj p.b ≤
      f + p.shape.vol / (P.s.G : ℝ)^58 + 1 / (P.s.T : ℝ)^200

theorem Near.proj_lower (n : s.Near x) (p : ι → P.Op) (e : s.Frame (Op.pi p).b)
    (f : ι → ℝ)
    (price : ∀ j z, Ready B.toCabinet s.mask z ((P.s.T : ℝ)^300) →
      f j ≤ (z : State W).w.q.proj (p j).b) :
    ∑ j, f j ≤ x.w.q.proj (Op.pi p).b := by
  have same := Bundle.proj_fuse (P := Clock.dry) (fun j => (p j).b) 1
  exact le_trans (n.peel (fun j => (p j).b.proj 0 1) (e.rich n)
    (e.size.trans (P.s.pow_mono_nat (by decide))) f (fun j z b => price j z (s.tower.below b)))
    (x.sound.cold_same same.symm).le

theorem fusion (p : ι → P.Op) (f : ι → ℝ)
    (card : Fintype.card ι ≤ P.s.T^50)
    (price : ∀ j, s.Priced (p j) (f j)) :
    s.Covered (Op.pi p) (∑ j, f j) := by
  intro b r x y n m
  have has := ((b.rich n).prod (r.rich n)).has
    (by rw [SlotList.size_prod]; exact P.s.exec_rich b.size r.size)
  have h : x.w.risk (Op.pi p).b (Op.pi p).k (Op.pi p).i ≤
      ∑ j, x.w.risk (p j).b (p j).k (p j).i :=
    x.sound.risk_pi (fun j => (p j).b) (fun j => (p j).k) (fun j => (p j).i) has

  have g := m.proj_lower p b (fun j =>
    (x.w.risk (p j).b (p j).k (p j).i - f j -
      (p j).shape.vol / (P.s.G : ℝ)^58 - 1 / (P.s.T : ℝ)^300) / 2)
    (fun j _ hz => by linarith only [price j n hz])
  simp only [div_eq_mul_inv] at g
  rw [← Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    Finset.sum_sub_distrib,← Finset.sum_mul,← Op.pi_vol,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at g
  have a := P.s.exec_card card
  simp only [div_eq_mul_inv] at a ⊢
  linarith only [a,g,h]

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Execute.Move -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Seal
variable {s : Seal W B} {x : State W}

structure Act (s : Seal W B) (x : State W) (p : P.Op) (a : Bundle P.W p.shape)
    (y z : State W) (t : P.Stamp) : Prop where
  free : x.Free a
  walk : x.Walk a.slots y
  alt : s.Near z
  exe : x.w.Execution a p.b p.k p.i y.w z.w t

variable {p : P.Op} {a : Bundle P.W p.shape}

theorem act (close : s.base.Below ((P.s.T : ℝ)^100) x) (f : x.Free a)
    (b : s.Frame p.b) (r : s.Frame p.result) (v : p.shape.vol ≤ P.s.H / 4) :
    ∃ y z t, s.Act x p a y z t := by
  have n : s.Near x := close.mono (P.s.T_pow_mono (by decide))
  have all := ((r.rich n).prod (b.rich n)).combine f.has
    (f.special.prod x.owned.special)
    (by rw [SlotList.size_prod]; exact P.s.exec_rich r.size b.size)
  have use : x.w.Has ((a.slots.prod p.result.slots).prod (x.bill.target.slots.prod p.b.slots)) :=
    all.of_bag (by simp only [SlotList.bag_prod]; ac_rfl)
  have re : x.w.Has (((a.slots.prod p.result.slots).prod x.bill.target.slots).prod p.b.slots) :=
    use.of_bag (by simp only [SlotList.bag_prod,add_assoc])

  have go : x.w.Has ((a.prod p.result).slots.prod p.b.slots) :=
    re.sub (by
      rw [Bundle.slots_prod]
      simp only [SlotList.bag_prod]
      exact add_le_add le_self_add le_rfl)
  obtain ⟨w,w',t,good,good',e⟩ := W.execute x.good a p.b p.k p.i v go
  obtain ⟨y,rfl,h⟩ := n.safe.walk good e.move f.has (P.s.exec_walk (f.size.trans (P.s.pow_mono_nat (by decide))))
  have size : (a.slots.prod (p.k.prod p.i).slots).size ≤ P.s.T^41 := by
    change (a.slots.prod p.result.slots).size ≤ _
    rw [SlotList.size_prod]; exact P.s.exec_sum f.size r.size
  obtain ⟨z,rfl,j⟩ := n.safe.walk good' e.second re.left (P.s.exec_walk size)
  have below := j.below (d := (P.s.T : ℝ)^45) (P.s.exec_below size)
  exact ⟨y,z,t,f,h,(close.trans below).mono (by
    exact_mod_cast (show P.s.T^100 + P.s.T^45 ≤ P.s.T^200 from
      (Nat.add_le_add le_rfl (P.s.pow_mono_nat (by decide : 45 ≤ 100))).trans
      (by rw [← two_mul]; exact P.s.two_pow_le_nat (by decide)))),e⟩

namespace Act
variable {y z : State W} {t : P.Stamp}
variable (g : s.Act x p a y z t)
include g

theorem gap : x.w.Gap 0 y.w :=
  g.exe.move.gap_special g.free.has.left g.free.special

theorem below : x.Below ((P.s.T : ℝ)^45) y :=
  g.walk.below (P.s.exec_below (g.free.size.trans (P.s.pow_mono_nat (by decide))))

theorem heroes : State.Heroes (t.one p.shape) :=
  fun _ => g.exe.mint.hero

theorem post : y.Free (t.one p.shape) := by
  refine ⟨(fun _ => Or.inr g.exe.mint.hero),by simp only [Bundle.slots_eq,Stamp.l_one,SlotList.size_map,SlotList.size_single]; exact one_le_pow₀ P.s.T_pos_nat,?_⟩
  intro j nn
  classical
  simp only [needs_prod]
  change needs (.single (.key (⟨p.shape,t⟩ : P.Port))) j + _ ≤ _
  rw [needs_single]
  split
  · next e =>
      cases e
      rw [g.walk.bill]
      have h := x.has _ nn
      rw [g.exe.mint.fresh,Nat.le_zero] at h
      rw [h,add_zero]
      exact g.exe.mint.copies
  · rw [zero_add]; exact y.has j nn

theorem toll_zero : (t.one p.shape).slots.total toll = 0 := by
  have src : t.source = none := g.exe.mint.source
  simp only [Bundle.slots_eq,Stamp.l_one,SlotList.total_map,SlotList.total_single,toll,src]; rfl

end Act
end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Scale
variable (s : Scale)
theorem exec_step {v : ℝ} (h : 0 ≤ v) (i : ℕ) :
    100 * (v / (s.G:ℝ)^(i+1)) ≤ v / (s.G:ℝ)^i := by
  have q : (100:ℝ) ≤ s.G := by
    exact_mod_cast (show 100 ≤ s.G from (by decide : 100 ≤ 1000000).trans s.G_lower)
  refine (mul_le_mul_of_nonneg_right q (div_nonneg h (pow_pos s.G_real _).le)).trans_eq ?_
  have g := s.G_real
  rw [pow_succ]
  field_simp

theorem exec_tstep (i : ℕ) :
    100 * (1 / (s.T:ℝ)^(i+1)) ≤ 1 / (s.T:ℝ)^i := by
  have q : (100:ℝ) ≤ s.T := le_trans (by norm_num) s.T_big
  refine (mul_le_mul_of_nonneg_right q (div_nonneg zero_le_one (s.T_pow_pos _).le)).trans_eq ?_
  have g := s.T_pos
  rw [pow_succ]
  field_simp

theorem exec_inv {i j : ℕ} (h : i ≤ j) : 1 / (s.T:ℝ)^j ≤ 1 / (s.T:ℝ)^i :=
  one_div_le_one_div_of_le (s.T_pow_pos _) (s.T_pow_mono h)

theorem exec_large {v : ℝ} (l : (s.T:ℝ)^12 ≤ v) :
    1 ≤ v / (s.G:ℝ)^64 := by
  rw [le_div_iff₀ (pow_pos s.G_real _),one_mul]
  exact s.G_le.trans (s.M_T.trans ((s.T_le_pow (by decide)).trans l))

set_option maxRecDepth 4096 in
theorem exec_reserve {v w : ℝ} (l : (s.T:ℝ)^12 ≤ v) (h : w ≤ 2*v) :
    (s.G:ℝ) * s.fee w ≤ 3 * (v / (s.G:ℝ)^63) := by
  have e := s.dust_le_one.trans (s.exec_large l)
  have k := div_le_div_of_nonneg_right h (pow_pos s.G_real 64).le
  have a : s.fee w ≤ 3 * (v / (s.G:ℝ)^64) := by
    unfold fee
    rw [mul_div_assoc] at k
    linarith only [e,k]
  refine (mul_le_mul_of_nonneg_left a s.G_real.le).trans_eq ?_
  have g := s.G_real
  field_simp

theorem exec_deck {a b k : ℕ} (hi : k ≤ s.T^30) (sz : b ≤ s.T^40) (c : a ≤ 2*s.T) :
    k * a + b ≤ s.T^50 := by
  have m := Nat.mul_le_mul hi c
  rw [mul_left_comm,← pow_succ] at m
  have p := m.trans (s.two_pow_le_nat (by decide : 30+1 < 40))
  exact (Nat.add_le_add p sz).trans (by rw [← two_mul]; exact s.two_pow_le_nat (by decide))

theorem exec_cap {a : ℕ} (h : a ≤ s.T^50) : (a:ℝ) ≤ s.H / 2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
  refine le_trans ?_ (s.T_pow_le_H (by decide : 51 ≤ 1000000))
  exact_mod_cast (Nat.mul_le_mul_left 2 h).trans (s.two_pow_le_nat (by decide : 50 < 51))
end OAI.NumberTheory.EllipticRank.Inv.Scale
end

/- OAI.NumberTheory.EllipticRank.Inv.Execute.Equity -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Seal
variable {s : Seal W B} {x : State W}

variable {p : P.Op} {a : Bundle P.W p.shape} {y z : State W} {t : P.Stamp}
variable {tank : ℝ}

namespace Act

variable (g : s.Act x p a y z t)
variable (low : (P.s.T : ℝ)^12 ≤ tank) (vol : p.shape.vol ≤ 2 * tank)
include g low vol

set_option maxRecDepth 4096 in
theorem we_step :
    we (t.one p.shape) ≤ we a + tank / (P.s.G : ℝ)^60 := by
  rw [we_one]
  have u := P.s.exec_reserve low vol
  have n := (P.s.T_pow_pos _).le.trans low
  have p := P.s.route_geo n (by decide : 61 ≤ 63)
  have q := P.s.exec_step n 60
  have z := div_nonneg n (pow_pos P.s.G_real 61).le
  linarith only [u,p,q,z,g.exe.err]

set_option maxRecDepth 4096 in
theorem post_pot :
    y.pot ≤ x.pot + a.slots.total toll - x.w.q.rebate P.s.B a +
      tank / (P.s.G : ℝ)^60 := by
  have u := P.s.exec_reserve low vol
  have n := (P.s.T_pow_pos _).le.trans low
  have p := P.s.route_geo n (by decide : 61 ≤ 63)
  have q := P.s.exec_step n 60
  have z := div_nonneg n (pow_pos P.s.G_real 61).le
  have c := P.s.exec_card (g.free.size.trans (P.s.pow_mono_nat (by decide)))
  rw [mul_one_div] at c
  have t := c.trans ((P.s.inv_T_le_one _).trans ((P.s.exec_large low).trans
    (P.s.route_geo n (by decide : 61 ≤ 64))))
  linarith only [g.walk.pot,g.exe.spent,u,p,q,z,t]

variable (n : s.Near x) (b : s.Frame p.b) (r : s.Frame p.result)
variable (clear : we a ≤ tank / (P.s.G : ℝ)^48)
include n b r clear

set_option maxRecDepth 4096 in
theorem delta_step {f} (h : s.Covered p f) :
    y.w.delta (t.one p.shape) p.result ≤
      x.w.delta a p.b + f + tank / (P.s.G : ℝ)^44 := by
  have nn := (P.s.T_pow_pos _).le.trans low
  have k := (P.s.exec_large low).trans (P.s.route_geo nn (by decide : 48 ≤ 64))
  have u := P.s.dust_le_one.trans k
  have d := div_le_div_of_nonneg_right vol (pow_pos P.s.G_real 64).le
  rw [mul_div_assoc] at d
  have e := P.s.route_geo nn (by decide : 48 ≤ 64)
  have l := b.we_low.trans ((P.s.inv_T_le_one _).trans k)
  have i := r.we_low.trans ((P.s.inv_T_le_one _).trans k)
  have t : we a + we p.b + we p.result + P.s.fee p.shape.vol ≤
      6 * (tank / (P.s.G:ℝ)^48) := by
    unfold Scale.fee
    linarith only [clear,l,i,u,d,e]
  have m := mul_le_mul_of_nonneg_left t (sq_nonneg (P.s.G:ℝ))
  have big := P.s.G_real
  rw [show (P.s.G:ℝ)^2 * (6 * (tank / (P.s.G:ℝ)^48)) = 6 * (tank / (P.s.G:ℝ)^46) by
    field_simp] at m
  have v := div_le_div_of_nonneg_right vol (pow_pos P.s.G_real 58).le
  rw [mul_div_assoc] at v
  have w := P.s.route_geo nn (by decide : 45 ≤ 58)
  have x := P.s.route_geo nn (by decide : 45 ≤ 46)
  have y := (P.s.inv_T_le_one 200).trans (k.trans (P.s.route_geo nn (by decide : 45 ≤ 48)))
  have z := div_nonneg nn (pow_pos P.s.G_real 45).le
  have q := P.s.exec_step nn 44
  linarith only [g.exe.delta,h b r n g.alt,m,v,w,x,y,z,q]

set_option maxRecDepth 4096 in
theorem equity {i j : ℕ} (few : j ≤ P.s.l^2) {f} (hf : 0 ≤ f) (h : s.Covered p f)
    {earned : ℝ}
    (gain : (j = i ∧ earned = 0) ∨
      (j = i + 1 ∧ earned ≤ x.w.q.rebate P.s.B p.b)) :
    y.equity j (t.one p.shape) p.result ≤
      x.equity i a p.b + P.s.L * f - earned + tank / (P.s.G : ℝ)^40 := by
  have earn : earned ≤ x.w.q.rebate P.s.B a +
      (P.weight i - P.weight j) * x.w.delta a p.b := by
    rcases gain with ⟨rfl,rfl⟩ | ⟨rfl,gain⟩
    · rw [sub_self,zero_mul,add_zero]
      exact x.sound.rebate_nn _ g.free.has.left _
    · rw [show P.weight i - P.weight (i+1) = (P.s.l : ℝ)^2 by unfold weight; push_cast; ring]
      exact gain.trans (x.sound.rebate_exchange a _ (g.free.available n b))
  have charge : P.weight j * y.w.delta (t.one p.shape) p.result ≤
      P.weight j * x.w.delta a p.b + P.s.L * f + tank / (P.s.G : ℝ)^42 := by
    have nn := (P.s.T_pow_pos _).le.trans low
    have wn : 0 ≤ P.weight j := (div_nonneg (zero_le_one.trans (P.s.l_one.trans P.s.l_L)) (add_nonneg
      zero_le_one P.s.disc_nn)).trans (weight_low few)
    have a := mul_le_mul_of_nonneg_left (g.delta_step low vol n b r clear h) wn
    have d := mul_le_mul_of_nonneg_right (P.weight_le j) hf
    have e := mul_le_mul_of_nonneg_right ((P.weight_le j).trans P.s.L_G)
      (div_nonneg nn (pow_pos P.s.G_real 44).le)
    have v := P.s.G_real
    rw [show (P.s.G:ℝ) * (tank / (P.s.G:ℝ)^44) = tank / (P.s.G:ℝ)^43 by field_simp] at e
    have m := P.s.route_geo nn (by decide : 42 ≤ 43)
    linarith only [a,d,e,m]
  unfold State.equity
  have nn := (P.s.T_pow_pos _).le.trans low
  have p := P.s.route_geo nn (by decide : 41 ≤ 60)
  have q := P.s.route_geo nn (by decide : 41 ≤ 42)
  have u := P.s.exec_step nn 40
  have z := div_nonneg nn (pow_pos P.s.G_real 41).le
  linarith only [charge,earn,g.post_pot low vol,g.toll_zero,p,q,u,z]

end Act
end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Execute.Piece -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Seal
variable {s : Seal W B} {x : State W}

variable (s)

abbrev port (t : P.C.Tok) : Bundle P.W t.shape :=
  .single P.W (s.mask.port t)

abbrev carry (t : P.C.Tok) : P.Op :=
  .stub (s.port t) (s.port t)

abbrev fork (f : P.C.Fork) : P.Op :=
  ⟨_,_,s.mask.portfolio f.input,s.port f.k,s.port f.i⟩

variable {fast : Bool}

abbrev job : B.Job fast → P.Op
  | .reset a b _ => .stub (s.mask.portfolio a) (s.mask.portfolio b)
  | .split f _ => s.fork f

theorem port_rep (t) : s.mask.Represents (s.port t) {t} :=
  (SlotList.bag_single _).trans (s.mask.load_singleton t).symm

theorem carry_act (t) : (s.carry t).Action s.mask {t} {t} :=
  Op.action_stub (s.port_rep _) (s.port_rep _)

theorem job_act (j : B.Job fast) :
    (s.job j).Action s.mask j.trade.input.bag j.trade.output.bag := by
  cases j with
  | reset a b => exact Op.action_stub (s.mask.represents a) (s.mask.represents b)
  | split f =>
    refine ⟨s.mask.represents f.input,?_⟩
    change ((s.port f.k).prod (s.port f.i)).l.bag =
      s.mask.load ((SlotList.single f.k).prod (.single f.i)).bag
    simp only [port,Bundle.l_prod,Bundle.l_single,Stamp.l_one,SlotList.bag_prod,SlotList.bag_single,map_add,Mask.load_singleton]

variable {t : P.C.Tok}

theorem wr_port (t) : wr (s.port t) = (s.mask.tag t).rate := wr_single _
theorem we_port (t) : we (s.port t) = (s.mask.tag t).err := we_single _

variable {s} in
set_option maxRecDepth 4096 in
theorem Near.diag (n : s.Near x) (h : B.Visible t) :
    x.w.delta (s.port t) (s.port t) ≤
      t.shape.vol / (P.s.G : ℝ)^59 + 1 / (P.s.T : ℝ)^350 := by
  have d := n.ready.diag h
  change x.w.q.diff (s.port t) (s.port t) ≤ _ at d
  rw [delta,s.wr_port,s.we_port]
  have g := P.s.exec_step t.shape.vol_nonneg 59
  have a := P.s.exec_inv (by decide : 351 ≤ 400)
  have b := P.s.exec_inv (by decide : 351 ≤ 500)
  have c := P.s.exec_tstep 350
  have q := div_nonneg t.shape.vol_nonneg (pow_pos P.s.G_real 60).le
  have u := div_nonneg zero_le_one (P.s.T_pow_pos 351).le
  linarith only [d,n.ready.err h,g,a,b,c,q,u]

theorem priced_stub {α : Shape P.g} (a b : Bundle P.W α) (f : ℝ)
    (ha : ∀ {x : State W}, Ready B.toCabinet s.mask x ((P.s.T : ℝ)^300) → x.w.Has a.slots)
    (hf : ∀ {x}, s.Near x → x.w.delta a b ≤
      f + α.vol / (P.s.G : ℝ)^58 + 1 / (P.s.T : ℝ)^300) :
    s.Priced (.stub a b) f := by
  intro x y n r
  change x.w.risk a.stub b (.nil _) - 2 * y.w.q.proj a.stub ≤
    f + (α.prod (.empty _)).vol / _ + _
  rw [y.sound.proj_empty a.stub (ha r),mul_zero,sub_zero,Shape.vol_prod,Shape.vol_empty,add_zero]
  exact (x.sound.risk_stub a b (ha n.ready)).trans (hf n)

theorem priced_carry (h : B.Visible t) : s.Priced (s.carry t) 0 :=
  s.priced_stub _ _ _ (fun r => r.port h)
    (fun n => by
      have k := P.s.route_geo t.shape.vol_nonneg (by decide : 58 ≤ 59)
      have g := P.s.exec_inv (by decide : 300 ≤ 350)
      linarith only [n.diag h,k,g])

set_option maxRecDepth 4096 in
theorem priced_fork {f} (h : B.Knows f) : s.Priced (s.fork f) 0 := by
  intro x y n r
  change x.w.risk (s.mask.portfolio f.input) (s.port f.k) (s.port f.i) -
    2 * y.w.q.proj (s.mask.portfolio f.input) ≤
    0 + (f.K.shape.prod f.I.shape).vol / _ + _
  have k := (n.ready.witness h false).kernel rfl
  have i := (n.ready.witness h true).wire rfl
  change x.w.q.minusK _ (s.port f.k) ≤ _ at k
  change x.w.wire _ (s.port f.i) ≤ _ at i
  have a := (r.witness h false).rate
  have b := (r.witness h true).rate
  rw [ite_eq_right Bool.false_ne_true] at a
  rw [ite_eq_left rfl] at b
  rw [risk,s.wr_port,s.wr_port]
  have v := (f.K.shape.prod f.I.shape).vol_nonneg
  have p := P.s.route_geo v (by decide : 59 ≤ 60)
  have u := P.s.exec_step v 58
  have e := P.s.exec_inv (by decide : 301 ≤ 400)
  have z := P.s.exec_tstep 300
  have q := div_nonneg v (pow_pos P.s.G_real 59).le
  have x := div_nonneg zero_le_one (P.s.T_pow_pos 301).le
  linarith only [k,i,(abs_le.mp a).1,(abs_le.mp b).2,p,u,e,z,q,x]

set_option maxRecDepth 4096 in
theorem priced_job (j : B.Job fast) : s.Priced (s.job j) (s.jobFee j) := by
  cases j with
  | @reset α a b _ _ m =>
    have g := (B.small_reset m).sub (m := a.slots) (by rw [SlotList.bag_prod]; exact le_self_add)
    exact s.priced_stub (s.mask.portfolio a) (s.mask.portfolio b) (s.charge a b)
      (fun r => r.has g.fits ((show (a.slots.size:ℝ) ≤ (P.s.M:ℝ)^5 by exact_mod_cast g.size).trans P.s.M5_le_T300)) (fun n => by
        have u := P.s.exec_inv (by decide : 300 ≤ 400)
        have v := div_nonneg α.vol_nonneg (pow_pos P.s.G_real 58).le
        linarith only [(abs_le.mp (n.charge m)).2,u,v])
  | split f m => exact s.priced_fork (B.split m)

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Execute.Batch -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Seal
variable {s : Seal W B} {x : State W}

variable (s) (r : B.Play)

abbrev Item (B : P.Book) (fast) := B.Job fast ⊕ P.C.Tok

variable {fast : Bool}

abbrev piece : Item B fast → P.Op :=
  Sum.elim s.job s.carry

def input : Item B fast → P.Cargo :=
  Sum.elim (fun j => j.trade.input.bag) (fun t => {t})

def output : Item B fast → P.Cargo :=
  Sum.elim (fun j => j.trade.output.bag) (fun t => {t})

def chargeItem : Item B fast → ℝ :=
  Sum.elim s.jobFee (fun _ => 0)

theorem piece_act : ∀ t : Item B fast, (s.piece t).Action s.mask (input t) (output t)
  | .inl _ => s.job_act _
  | .inr _ => s.carry_act _

variable (fast) (k : ℕ) (pad : SlotList P.C.Tok)

abbrev rack := SlotList.deck k (r.job fast) pad

abbrev batch : P.Op :=
  .pi fun j => s.piece ((rack r fast k pad).slot j)

theorem rack_input :
    (rack r fast k pad).total input = k • r.load fast + pad.bag := by
  rw [rack,SlotList.total_deck,Book.Play.load,SlotList.bag_pi]; rfl

theorem rack_output :
    (rack r fast k pad).total output = k • r.unload fast + pad.bag := by
  rw [rack,SlotList.total_deck,Book.Play.unload,SlotList.bag_pi]; rfl

theorem batch_act :
    (s.batch r fast k pad).Action s.mask (k • r.load fast + pad.bag)
      (k • r.unload fast + pad.bag) := by
  rw [← rack_input, ← rack_output]
  exact Op.action_pi _ (fun j => s.piece_act ((rack r fast k pad).slot j))

theorem rack_fee :
    (rack r fast k pad).total s.chargeItem = if fast then 0 else k * s.resets r := by
  rw [rack,SlotList.total_deck,nsmul_eq_mul]
  change (k : ℝ) * (r.job fast).total s.jobFee + pad.total (fun _ => 0) = _
  rw [SlotList.total_const,smul_zero,add_zero]
  cases fast
  · rfl
  · simp [SlotList.total]

theorem rack_size (hi : k ≤ P.s.T^30) (sz : pad.size ≤ P.s.T^40) :
    (rack r fast k pad).size ≤ P.s.T^50 := by
  rw [rack,SlotList.size_deck]
  exact P.s.exec_deck hi sz (r.job_size fast)

theorem batch_cover (hi : k ≤ P.s.T^30)
    (on : B.On pad.bag) (sz : pad.size ≤ P.s.T^40) :
    s.Covered (s.batch r fast k pad) (if fast then 0 else k * s.resets r) := by
  rw [← s.rack_fee r fast k pad]
  apply fusion _ _ (rack_size _ _ _ _ hi sz)
  exact SlotList.all_deck k (r.job fast) pad (fun t => s.Priced (s.piece t) (s.chargeItem t))
    (fun _ => s.priced_job _) (fun j => s.priced_carry (.inl (on _ (pad.slot_mem j))))

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Execute.Rebate -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Seal
variable {s : Seal W B} {x : State W}

variable (s) (r : B.Play) (k : ℕ) (pad : SlotList P.C.Tok) (v : Option P.K.V)

def testPile (q : P.Op) : Pile P.W.Sym (P.K.ports v) :=
  (q.b.proj 0 P.s.B).pile

theorem job_test (j : B.Job true) :
    testPile v (s.job j) = Pile.map s.mask.play (j.ask v).val.pile := by cases j; rfl

theorem heat_jobs :
    (s.heat (k • (r.row v).bag)).pile =
      k • (r.job true).total (fun j => testPile v (s.job j)) := by
  rw [heat,Block.map_pile,Book.scene_pile,map_nsmul,map_nsmul,Book.pile_bag,Block.pi_pile,map_sum]
  refine congrArg (k • ·) (Finset.sum_congr rfl (fun _ _ => ?_))
  exact (s.job_test v _).symm

def padding : Ctx P.W.Sym := .pi fun j => (s.carry (pad.slot j)).b.ctx

private theorem noop_pi {ι : Type} [Fintype ι] (c : ι → Ctx P.W.Sym) :
    Block.Same (P := P.K.ports v) (.pi (fun j => .noop (c j))) (.noop (.pi c)) := by
  refine Block.Same.of_eq (.refl (.pi c)) (fun _ => rfl) ?_
  change (∑ _j : ι, (0 : Test (P.K.ports v) (Ctx.pi c).Ω)) = 0
  simp

theorem pad_test :
    (Block.noop (s.padding pad)).pile = pad.total (fun t => testPile v (s.carry t)) := by
  rw [padding,← Block.pile_eq.mpr (noop_pi v _),Block.pi_pile]
  exact Finset.sum_congr rfl (fun _ _ => (Block.pile_eq.mpr (Bundle.proj_empty ..)).symm)

theorem batch_test :
    ((s.batch r true k pad).b.proj 0 P.s.B).Same
      ((s.heat (k • (r.row v).bag)).prod (.noop (s.padding pad))) := by
  refine (Bundle.proj_fuse
    (fun j => (s.piece ((rack r true k pad).slot j)).b) P.s.B).trans ?_
  rw [← Block.pile_eq,Block.pi_pile,Block.prod_pile,heat_jobs,pad_test]
  exact SlotList.total_deck k (r.job true) pad (fun t => testPile v (s.piece t))

variable {s r}

theorem Near.rebate (n : s.Near x) (t : r.Threat E) (fast : Bool)
    (lo : P.s.T^12 ≤ k) (hi : k ≤ P.s.T^30) (g : s.Frame (s.batch r fast k pad).b) :
    (if fast then k * s.target r x else 0) ≤
      x.w.q.rebate P.s.B (s.batch r fast k pad).b := by
  cases fast
  · exact x.sound.rebate_nn _ (g.has n) _
  · refine n.target_batch t lo hi _ (fun v => ?_)
    have eq := s.batch_test r k pad v
    exact (eq.cost x.sound.invariant).trans
      (x.sound.noop _ _ _ ((g.has n).of_bag eq.bag.symm))

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Execute.Run -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Seal
variable {s : Seal W B} {x : State W}

open Book.Play
variable {r : B.Play}

variable {σ : r.Schedule} {i j k : ℕ} {c : P.Cargo}

structure Range (σ : r.Schedule) (c : P.Cargo) : Prop where
  on : B.On c
  card : c.card ≤ P.s.T^40
  vol : volume c ≤ 2 * σ.tank

theorem range_of_route (p : r.Route σ.first c i j k)
    (hi : i ≤ σ.units) (hj : j ≤ σ.units) :
    Range σ c :=
  ⟨p.on σ.on,(σ.route_card p hi hj).trans (P.s.pow_mono_nat (by decide)),p.vol.trans_le σ.vol⟩

theorem Checkpoint.step (game : r.Threat E) (fast : Bool) (m : ℕ) (carry : P.Cargo)
    (one : fast = false → m = 1) (lo : 0 < m) (hi : m ≤ σ.units)
    (few : i ≤ σ.units) (runs : count fast k ≤ P.s.l^2)
    (input : Range σ (carry + (m * stride P) • r.load fast))
    (output : Range σ (carry + (m * stride P) • r.unload fast))
    (prev : s.Checkpoint σ i j k x (carry + (m * stride P) • r.load fast)) :
    ∃ y, s.Checkpoint σ (slow fast i) (many fast m j) (count fast k) y
      (carry + (m * stride P) • r.unload fast) := by
  have hk : k ≤ P.s.l^2 := (Nat.le_add_right ..).trans runs
  have n := prev.near few hk
  obtain ⟨pad,rfl⟩ := SlotList.bag_onto carry
  rw [add_comm] at input prev
  rw [add_comm] at output ⊢

  let M := m * stride P
  have low : P.s.T^12 ≤ M := by
    exact (Nat.le_mul_of_pos_right _ P.s.route_l1).trans (Nat.le_mul_of_pos_left _ lo)
  have high : M ≤ P.s.T^30 := by
    exact (Nat.mul_le_mul_right (stride P) hi).trans (σ.mass_le.trans (P.s.pow_mono_nat (by decide)))
  let p := s.batch r fast M pad
  have on := input.on.sub le_add_self
  have size : pad.size ≤ P.s.T^40 :=
    pad.card_bag.symm.trans_le ((Multiset.card_le_card le_add_self).trans input.card)
  have cover := s.batch_cover r fast M pad high on size

  have act := s.batch_act r fast M pad
  have b : s.Frame p.b := s.frame act.1 input.on input.card
  have d : s.Frame p.result := s.frame act.2 output.on output.card
  have vol : p.shape.vol ≤ 2 * σ.tank := act.1.vol.trans_le input.vol
  
  obtain ⟨a,free,q,err,-⟩ := prev.holds p.b act.1
  obtain ⟨y,z,t,g⟩ := Seal.act (prev.close_enough few hk) free b d
    (by
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<4)]
      have a := mul_le_mul_of_nonneg_right (show (8:ℝ) ≤ P.s.T from le_trans (by norm_num) P.s.T_big)
        (P.s.T_pow_pos 20).le
      rw [← pow_succ'] at a
      linarith only [vol,σ.tank_le,a,P.s.T_pow_le_H (by decide : 20+1 ≤ 1000000)])
  refine ⟨y,(prev.close.trans g.below).mono (by
    have x := congrArg (Nat.cast : ℕ → ℝ) (count_inc fast i k)
    rw [Nat.cast_add (slow fast i) (count fast k),Nat.cast_add (i+k) 1,Nat.cast_add i k,Nat.cast_one] at x
    rw [x,add_mul _ (1:ℝ),one_mul]),
    prev.gap.zero_trans g.gap,Seal.holds (t.one p.shape) p.result act.2 g.post ?_ ?_
      (fun _ => g.heroes)⟩

  · 
    refine le_trans ?_ (s.allowance_mono σ _ _ _ n g.gap)
    rw [allowance_step _ _ _ _ _ _ _ _ one]
    refine le_trans ?_ (add_le_add (sub_le_sub (add_le_add q le_rfl) le_rfl) le_rfl)
    refine g.equity σ.tank_ge vol n b d (err.trans (haze_le few hk)) runs ?_ cover ?_
    · split
      · exact le_rfl
      · exact mul_nonneg (Nat.cast_nonneg _) (s.resets_nn r)
    · have rebate := n.rebate M pad game fast low high b
      by_cases f : fast
      · exact Or.inr ⟨by simp [count,f],rebate⟩
      · exact Or.inl ⟨by simp [count,f],by simp [f]⟩
  · rw [haze_step]
    exact (g.we_step σ.tank_ge vol).trans (add_le_add err le_rfl)

variable (s σ)

theorem run (game : r.Threat E)
    (seed : s.Checkpoint σ 0 0 0 s.base σ.first)
    (p : r.Route σ.first c i j k)
    (hi : i ≤ σ.units) (hj : j ≤ σ.units) (hk : k ≤ P.s.l^2) :
    ∃ x, s.Checkpoint σ i j k x c := by
  induction p with
  | nil => exact ⟨_,seed⟩
  | @step i j k fast m pos one carry p ih =>
    have li : i ≤ σ.units := (Nat.le_add_right ..).trans hi
    have lj : j ≤ σ.units := (Nat.le_add_right ..).trans hj
    obtain ⟨x,h⟩ := ih li lj ((Nat.le_add_right ..).trans hk)
    have le : m ≤ σ.units := by cases fast <;> simp at * <;> omega
    exact h.step game fast m carry one pos le li hk (range_of_route p li lj)
      (range_of_route (.step fast m pos one carry p) hi hj)

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end


/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Scale
variable (s : Scale)
theorem exec_L : 0 ≤ s.L := zero_le_one.trans (s.l_one.trans s.l_L)
theorem exec_D : 0 < 1 + s.disc := add_pos_of_pos_of_nonneg zero_lt_one s.disc_nn

theorem exec_num {a i j : ℕ} (h : a ≤ s.T^50) (p : i + 50 ≤ j) :
    (a:ℝ) * (1 / (s.T:ℝ)^j) ≤ 1 / (s.T:ℝ)^i := by
  rw [mul_one_div,div_le_div_iff₀ (s.T_pow_pos _) (s.T_pow_pos _),one_mul,mul_comm]
  have m : (a:ℝ) ≤ (s.T:ℝ)^50 := by exact_mod_cast h
  refine (mul_le_mul_of_nonneg_left m (s.T_pow_pos i).le).trans ?_
  rw [← pow_add]
  exact s.T_pow_mono p

theorem exec_discount {i j : ℕ} (p : i+2 ≤ j) :
    100 * s.L * (1 / (s.T:ℝ)^j) ≤ 1 / (s.T:ℝ)^i := by
  have m := s.L_M.trans s.M_T
  have g := s.T_pos
  have a := s.exec_inv (i := i+2) p
  have b := mul_le_mul m a (div_nonneg zero_le_one (s.T_pow_pos _).le) g.le
  rw [show (s.T:ℝ) * (1 / (s.T:ℝ)^(i+2)) = 1 / (s.T:ℝ)^(i+1) by
        rw [pow_succ _ (i+1)];field_simp] at b
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 100)).trans (s.exec_tstep i)

theorem exec_Lvol {v : ℝ} (hv : 0 ≤ v) (i : ℕ) :
    s.L * (v / (s.G:ℝ)^(i+1)) ≤ v / (s.G:ℝ)^i := by
  refine (mul_le_mul_of_nonneg_right s.L_G (div_nonneg hv (pow_pos s.G_real _).le)).trans_eq ?_
  have g := s.G_real
  rw [pow_succ]
  field_simp

theorem exec_tiny {a : ℕ} (h : a ≤ s.T^50) {x : ℝ} (e : x ≤ 1 / (s.T:ℝ)^300) :
    (a:ℝ) * x ≤ 1 / 2 := by
  refine (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _)).trans
    ((s.exec_num h (by decide : 1+50 ≤ 300)).trans ?_)
  rw [pow_one]
  exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) s.T_big)
end OAI.NumberTheory.EllipticRank.Inv.Scale
end

/- OAI.NumberTheory.EllipticRank.Inv.Execute.Stock -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

private theorem attach_free {w : P.Wallet} {l l' : P.Lot}
    (h : w.Has l) (n : l'.All (Catalog.Slot.All Port.Native)) :
    w.Has (l.prod l') :=
  h.combine (w.has_native n) (fun _ nk _ hn => nk (Wallet.needs_all n hn))

theorem Wallet.Sound.delta_le {w : P.Wallet} (hw : Sound E w)
    {α} (a b : Bundle P.W α) (h : w.Has (a.slots.prod b.slots)) :
    w.delta a b ≤ wr a + wr b + 12 * (we a + we b) := by
  have e : w.q.diff a b ≤ wr (a.prod b) + we (a.prod b) :=
    hw.ent_upper (a.prod b).ctx (by rwa [Bundle.slots_ctx,Bundle.slots_prod]) _
  rw [wr_prod,we_prod] at e
  unfold delta; linarith only [e]

namespace Seal
variable (s : Seal W B)

set_option maxRecDepth 4096 in
theorem one {t} (h : B.Visible t) :
    ∃ a : Bundle P.W t.shape, a.l.All Port.Native ∧ a.slots.size = 1 ∧
      we a ≤ 1 / (P.s.T : ℝ)^500 ∧
      a.slots.total toll + P.s.L * s.base.w.delta a (s.port t) ≤
        P.credit t + t.shape.vol / (P.s.G : ℝ)^57 + 1 / (P.s.T : ℝ)^300 := by
  have err : we (s.port t) ≤ 1 / (P.s.T : ℝ)^500 :=
    (s.we_port _).trans_le (s.near_base.ready.err h)
  have v := t.shape.vol_nonneg
  rcases credit_cases t with c|⟨k,rfl,c⟩
  · obtain ⟨k,⟨e⟩,r,z⟩ := P.zero t.shape h.good.vol
    let a := (Bundle.single P.W (P.supplier k)).turn e
    have freePorts : a.l.All Port.Native := fun _ => ⟨_,rfl⟩
    have err' : we a ≤ 1 / (P.s.T : ℝ)^500 := by
      rw [we_turn,we_single]; change P.s.dust ≤ _; exact P.s.dust_le_T (by decide)
    refine ⟨a,freePorts,by simp only [a,Bundle.slots_eq,Bundle.l_turn,Bundle.l_single,SlotList.size_map,SlotList.size_single],err',?_⟩
    have free : a.slots.total toll = 0 := by simp only [a,Bundle.slots_eq,Bundle.l_turn,Bundle.l_single,SlotList.total_map,SlotList.total_single]; exact z
    have rate : wr a = 0 := by rw [wr_turn,wr_single]; exact r
    have d := s.base.sound.delta_le a (s.port t)
      (Wallet.Has.swap (attach_free (s.near_base.ready.port h) freePorts))
    rw [s.wr_port] at d
    have u : s.base.w.delta a (s.port t) ≤ t.shape.vol + 25 * (1 / (P.s.T:ℝ)^500) := by
      linarith only [d,rate,s.near_base.ready.rate_high h,err,err']
    have r := mul_le_mul_of_nonneg_left u P.s.exec_L
    have g := mul_le_mul_of_nonneg_right
      (P.s.L_G.trans (le_self_pow₀ P.s.G_one (by decide : (3:ℕ) ≠ 0))) v
    have z := P.s.exec_discount (by decide : 300+2 ≤ 500)
    have w := mul_nonneg P.s.exec_L (div_nonneg zero_le_one (P.s.T_pow_pos 500).le)
    have m := div_nonneg v (pow_pos P.s.G_real 57).le
    linarith only [c,free,r,g,z,w,m]
  · refine ⟨s.port (.seed k),fun _ => s.mask.seed_native k,by simp only [port,Bundle.slots_eq,Bundle.l_single,Stamp.l_one,SlotList.size_map,SlotList.size_single],err,?_⟩
    have cost : (s.port (.seed k)).slots.total toll = P.cost (.key k) := by
      simp only [port,Bundle.slots_eq,Bundle.l_single,Stamp.l_one,Mask.port_seed,SlotList.total_map,SlotList.total_single]; rfl
    have a := mul_le_mul_of_nonneg_left (s.near_base.diag h) P.s.exec_L
    have e := P.s.exec_discount (by decide : 300+2 ≤ 350)
    have q := mul_nonneg P.s.exec_L (div_nonneg zero_le_one (P.s.T_pow_pos 350).le)
    have m := (P.s.exec_Lvol v 58).trans (P.s.route_geo v (by decide : 57 ≤ 58))
    linarith only [c,cost,a,e,q,m]

set_option maxRecDepth 4096 in
theorem stock (c : P.Cargo) (on : B.On c) (size : c.card ≤ P.s.T^40) :
    ∃ (α : Shape P.g) (a b : Bundle P.W α),
      s.mask.Represents b c ∧ s.base.Free a ∧ we a ≤ 1 / (P.s.T : ℝ)^400 ∧
      s.base.equity 0 a b ≤ s.base.pot + dot P.credit c +
        volume c / (P.s.G : ℝ)^57 + 1 / (P.s.T : ℝ)^200 := by
  obtain ⟨l,rfl⟩ := SlotList.bag_onto c
  choose a freePorts small err cost using
    fun j => s.one (t := l.slot j) (.inl (on _ (l.slot_mem j)))
  let b j := s.port (l.slot j)
  have e : s.mask.Represents (.pi b) l.bag := by
    unfold Mask.Represents
    rw [Bundle.l_pi,SlotList.bag_pi]
    change ∑ j, (b j).l.bag = s.mask.load (∑ j, {l.slot j})
    rw [map_sum]
    exact Finset.sum_congr rfl (fun _ _ => s.port_rep _)
  have count : Fintype.card l.I ≤ P.s.T^40 := l.card_bag.symm.trans_le size
  have all : (Bundle.pi a).l.All Port.Native :=
    (SlotList.all_pi ..).mpr freePorts
  have f : s.base.Free (.pi a) := by
    refine ⟨fun j => Or.inl (all j), ?_, (attach_free ?_ ?_).swap⟩
    · rw [Bundle.slots_pi,SlotList.size_pi]
      simpa only [small,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] using count
    · exact s.base.has
    · exact all

  refine ⟨_,.pi a,.pi b,e,f,?_,?_⟩
  · rw [we_pi]
    exact (sum_bound err).trans (P.s.exec_num (count.trans (P.s.pow_mono_nat (by decide))) (by decide))
  · have d := s.base.sound.delta_pi a b
      (f.available s.near_base (s.frame e on size))
    have c := Finset.sum_le_sum (s := Finset.univ) (fun j _ => cost j)
    simp only [Finset.sum_add_distrib,div_eq_mul_inv,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,← Finset.mul_sum,← Finset.sum_mul] at c
    rw [State.equity,weight,Bundle.slots_pi,SlotList.total_pi,dot_bag,volume,dot_bag]
    conv_rhs => simp only [SlotList.total]
    have z := P.s.exec_card (count.trans (P.s.pow_mono_nat (by decide)))
    have a := mul_le_mul_of_nonneg_left d P.s.exec_L
    simp only [Nat.cast_zero,zero_mul,sub_zero,div_eq_mul_inv] at z ⊢
    linarith only [a,c,z]

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Execute.File -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E}

namespace Bill
variable {ι : Type} [Fintype ι] (b : ι → P.Bill)

abbrev file : P.Bill where
  coupons := .pi fun j => (b j).coupons
  accept := (SlotList.all_pi ..).mpr (fun j => (b j).accept)
  target := (Bundle.pi fun j => (b j).target).turn {
    toFun u k := u k.1 k.2
    invFun v j k := v ⟨j,k⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

theorem file_length : (file b).coupons.size = ∑ j, (b j).coupons.size :=
  SlotList.size_pi _

theorem file_S :
    (file b).ticket.S = ∑ j, (b j).ticket.S :=
  SlotList.total_pi (fun j => (b j).coupons) Coupon.S

theorem file_fee : (file b).fee = ∑ j, (b j).fee :=
  SlotList.total_pi ..

abbrev fileNoise :
    (file b).ticket.noise.ctx.Reindex
      (Coupon.pi fun j => (b j).ticket).noise.ctx where
  a := {
    toFun u := ⟨u.1.1,⟨u.1.2,u.2⟩⟩
    invFun v := ⟨⟨v.1,v.2.1⟩,v.2.2⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  b := {
    toFun u t j k := u t ⟨j,k⟩
    invFun v t i := v t i.1 i.2
    left_inv _ := rfl
    right_inv _ := rfl }
  ha _ := rfl
  hb _ _ := rfl

theorem file_saw (t) :
    ((file b).ticket.saw P.supply (file b).target t).Same
      ((Coupon.pi fun j => (b j).ticket).saw P.supply (.pi fun j => (b j).target) t) := by
  let r : (file b).target.ctx.Reindex (Bundle.pi fun j => (b j).target).ctx :=
    Bundle.turnView ..
  refine Block.Same.tap (r.prod ((fileNoise b).map P.supply)) 1 ((file b).ticket.see t)
    ((Coupon.pi fun j => (b j).ticket).see t) ?_
  intro u v
  exact ⟨fun h => funext fun x => funext fun j => funext fun k => congrFun (congrFun h x) ⟨j,k⟩,
    fun h => funext fun x => funext fun k => congrFun (congrFun (congrFun h x) k.1) k.2⟩

variable {w : P.Wallet}

theorem file_ask (hw : Sound E w) (has : w.Has (file b).target.slots) :
    (file b).ticket.ask P.supply w.q (file b).target ≤
      ∑ j, (b j).ticket.ask P.supply w.q (b j).target := by
  refine le_trans ?_ (hw.ask_pi _ _ has)
  rw [Coupon.ask_eq,Coupon.ask_eq]
  exact (Finset.expect_congr rfl (fun t _ => (file_saw b t).cost hw.invariant)).le

theorem file_claim (hw : Sound E w) (has : w.Has (file b).target.slots) :
    ∑ j, (b j).claim w ≤ (file b).claim w := by
  unfold claim
  rw [file_S]
  simp only [← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum]
  have r : wr (file b).target = ∑ j, wr (b j).target := wr_pi _
  have e : we (file b).target = ∑ j, we (b j).target := we_pi _
  rw [file_fee,r,e]
  apply div_le_div_of_nonneg_right _ P.s.exec_D.le
  have h := mul_le_mul_of_nonneg_left (file_ask b hw has)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) P.s.exec_L)
  linarith only [h]

abbrev fuse (c d : P.Bill) : P.Bill :=
  file fun j : Bool => if j then c else d

theorem fuse_length (c d : P.Bill) :
    (c.fuse d).coupons.size = c.coupons.size + d.coupons.size := by
  rw [fuse,file_length,Fintype.sum_bool]
  rfl

theorem Owned.fuse {c d : P.Bill} (a : c.Owned) (b : d.Owned) :
    (c.fuse d).Owned := by
  rintro ⟨(_|_),j⟩
  · exact b j
  · exact a j

theorem fuse_has {c d : P.Bill} (h : w.Has (c.target.slots.prod d.target.slots)) :
    w.Has (c.fuse d).target.slots := by
  apply h.of_bag
  change (SlotList.pi fun j : Bool => (if j then c else d).target.slots).bag = _
  rw [SlotList.bag_pi,SlotList.bag_prod,Fintype.sum_bool]; rfl

theorem fuse_claim (c d : P.Bill) (hw : Sound E w)
    (h : w.Has (c.target.slots.prod d.target.slots)) :
    c.claim w + d.claim w ≤ (c.fuse d).claim w :=
  le_trans (by rw [Fintype.sum_bool]; exact le_rfl) (file_claim _ hw (fuse_has h))

end Bill

theorem State.Safe.file {x : State W} (h : x.Safe) (c : P.Bill) (owner : c.Owned)
    (has : x.w.Has (c.target.slots.prod x.bill.target.slots))
    (size : (c.coupons.size : ℝ) ≤ P.s.H / 2) :
    ∃ y : State W, y.w = x.w ∧
      y.pot ≤ x.pot - c.claim x.w + c.coupons.size / (P.s.T : ℝ)^300 := by
  refine ⟨⟨x.w,x.good,x.ink,c.fuse x.bill,
    by rw [Bill.fuse_length,Nat.cast_add]; linarith only [h.length,size],owner.fuse x.owned,Bill.fuse_has has⟩,rfl,?_⟩
  change x.w.spent - (c.fuse x.bill).claim x.w +
    (x.w.ink + (c.fuse x.bill).coupons.size) / (P.s.T : ℝ)^300 ≤ _
  rw [Bill.fuse_length,Nat.cast_add,State.pot]
  have bound (s a b z i m n d : ℝ) (hz : a + b ≤ z) :
      s - z + (i + (m + n)) / d ≤ s - b + (i + n) / d - a + m / d := by
    apply (add_le_add_left (sub_le_sub_left hz s) _).trans
    exact le_of_eq (by ring)
  exact bound _ _ _ _ _ _ _ _ (c.fuse_claim _ x.sound has)

end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Execute.Face -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Wallet.Sound
variable {w : P.Wallet} (hw : Sound E w)
include hw

open scoped BigOperators

theorem ask_pad {α} (b : Bundle P.W α) (h : w.Has b.slots) :
    2 * (Coupon.pad P.C P.roll α).ask P.supply w.q b = w.q.full b := by
  let c := P.supply.ctx (Bundle.nil P.C).ctx
  have has : w.Has (b.slots.prod c.toSlotList) := h.fresh _
  suffices e : (Coupon.pad P.C P.roll α).ask P.supply w.q b =
      𝔼 t, if P.roll.bit t then w.q.full b else 0 by
    rw [e,P.roll.fair (fun f => if f then w.q.full b else 0)]
    simp
  refine Finset.expect_congr rfl (fun t _ => ?_)
  change w.q.ent (b.ctx.prod c)
    (fun u j => ((if P.roll.bit t then LinearMap.fst _ _ _ else 0) :
      (α.prod (.empty _)).Hom α) (u.1 j,u.2 j)) = _
  split
  · exact (hw.cold_same (Block.Same.tap_fst (c := b.ctx) 1 id c)).trans (hw.noop _ _ _ has)
  · exact (hw.cold_same (Block.Same.tap_noop (c := b.ctx.prod c)
      1 (fun _ => (0 : α.Label)) (fun _ _ => rfl))).trans
        ((hw.core _ has).zero none)

theorem face_pad {α} (b : Bundle P.W α) (h : w.Has b.slots) :
    -(2 * P.s.L * we b) ≤ w.face (.pad P.C P.roll α) b := by
  unfold Wallet.face
  rw [show (Coupon.pad P.C P.roll α).S = 0 from rfl]
  rw [le_div_iff₀ P.s.exec_D]
  have u := congrArg (fun q : ℝ => P.s.L * q) (hw.ask_pad b h)
  have v := mul_le_mul_of_nonneg_left (abs_le.mp (hw.full_range b h)).2 P.s.exec_L
  have g := mul_nonneg (mul_nonneg P.s.exec_L (we_nn b)) P.s.disc_nn
  linarith only [u,v,g]

end Wallet.Sound

namespace Bill

variable {w : P.Wallet} (hw : Sound E w) (b : P.Bill)

abbrev on (b : P.Bill) (a : Bundle P.W b.ticket.src) : P.Bill :=
  {b with target := a}

include hw in

theorem recover (a : Bundle P.W b.ticket.src)
    (h : w.Has (a.slots.prod b.target.slots)) {i : ℕ} (hi : i ≤ P.s.l^2) :
    b.claim w ≤ (b.on a).claim w + P.weight i * w.delta a b.target := by
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (weight_low hi) (hw.delta_nn a _ h)))
  rw [claim,claim]
  change _ ≤ (P.s.L * (wr a - we a) -
    2 * P.s.L * b.ticket.ask P.supply w.q a - b.ticket.S - b.fee) / _ + _
  rw [div_mul_eq_mul_div,← add_div]
  apply div_le_div_of_nonneg_right _ P.s.exec_D.le
  unfold delta
  have e := mul_le_mul_of_nonneg_left (hw.ask b.ticket a b.target h) P.s.exec_L
  have q := mul_nonneg P.s.exec_L (we_nn a)
  have v := mul_nonneg P.s.exec_L (we_nn b.target)
  linarith only [e,q,v]

end Bill

theorem Wallet.Sound.batch {w : P.Wallet} (hw : Sound E w)
    {ι : Type} [Fintype ι] (d : ι → Coupon P.C P.roll)
    (ok : ∀ j, P.accept (d j)) (a : ∀ j, Bundle P.W (d j).src)
    (h : w.Has (Bundle.pi a).slots) :
    ∑ j, w.face (d j) (a j) ≤
      (Bill.batch d ok a).claim w + (Fintype.card ι * P.s.dust +
        (Coupon.pi d).src.vol / (P.s.G : ℝ)^64) := by
  refine le_trans ?_ (add_le_add (Bill.bid_batch d ok a hw h) le_rfl)
  have fee : ∑ j, P.s.fee (d j).src.vol =
      Fintype.card ι * P.s.dust + (Coupon.pi d).src.vol / (P.s.G : ℝ)^64 := by
    simp [Scale.fee,Shape.vol_pi,finsum_eq_sum_of_fintype,
      Finset.sum_add_distrib,← Finset.sum_div]
  rw [← fee,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun j _ => ?_)
  unfold Wallet.face bid
  rw [div_le_iff₀ P.s.exec_D,add_mul,div_mul_cancel₀ _ P.s.exec_D.ne']
  have u := mul_nonneg (P.s.exec_fee (d j).src.vol_nonneg) P.s.disc_nn
  linarith only [u]

namespace Seal
variable {s : Seal W B} {x : State W}

set_option maxRecDepth 4096 in
theorem Near.collect (n : s.Near x) (gap : s.base.w.Gap 0 x.w)
    {c i q error must} (h : s.Holds x c i q error must)
    (few : i ≤ P.s.l^2) (heroes : must)
    (b : P.Bill) (f : s.Frame b.target)
    (rep : s.mask.Represents b.target c)
    (size : b.coupons.size ≤ P.s.T^50) :
    s.base.pot + b.claim x.w - 2 ≤ q := by
  obtain ⟨a,free,le,-,hero⟩ := h _ rep
  obtain ⟨y,e,pot⟩ := n.safe.file (b.on a) (hero heroes) free.has
    (by change (b.coupons.size : ℝ) ≤ _; exact P.s.exec_cap size)
  change y.pot ≤ x.pot - (b.on a).claim x.w + b.coupons.size / _ at pot
  have low := s.minimum (x := y) (by rwa [e])
  have nn : 0 ≤ a.slots.total toll := Lot.bill_nn _
  unfold State.equity at le
  have u := (P.s.exec_card size).trans (P.s.inv_T_le_one _)
  rw [mul_one_div] at u
  linarith only [b.recover x.sound a (free.available n f) few,pot,low,le,nn,u]

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Execute.Redeem -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Seal
variable {s : Seal W B} {x : State W}

abbrev LotItem (B : P.Book) := B.Sale ⊕ P.C.Tok

abbrev coupon : LotItem B → Coupon P.C P.roll
  | .inl j => j.d
  | .inr t => .pad _ _ t.shape

abbrev take : (j : LotItem B) → Bundle P.C.tokens (coupon j).src
  | .inl j => j.x
  | .inr t => .single P.C.tokens t

variable (s) (r : B.Play) (k : ℕ) (pad : SlotList P.C.Tok)

abbrev manifest := SlotList.deck k r.sale pad

theorem take_bag :
    (Bundle.pi fun i => take ((manifest r k pad).slot i)).l.bag =
      k • r.lots + pad.bag := by
  have g : pad.total (fun t => (take (B := B) (.inr t)).l.bag) = pad.bag := by
    simp only [take,Bundle.l_single,SlotList.bag_single,SlotList.l_wrap]; rfl
  rw [Bundle.l_pi,SlotList.bag_pi]
  exact (SlotList.total_deck k r.sale pad (fun j => (take j).l.bag)).trans (by
    rw [g,Book.Play.lots,SlotList.bag_pi]; rfl)

theorem coupons (on : B.On pad.bag) :
    (manifest r k pad).All fun j => P.accept (coupon j) :=
  SlotList.all_deck _ _ _ _ (fun i => (r.sale.slot i).accept) (fun i =>
    P.pads _ ((show B.Visible (pad.slot i) from .inl (on _ (pad.slot_mem i))).good.vol))

variable (on : B.On pad.bag)

abbrev redeem (on : B.On pad.bag) : P.Bill :=
  Bill.batch (fun i => coupon ((manifest r k pad).slot i)) (coupons r k pad on)
    (fun i => s.mask.portfolio (take ((manifest r k pad).slot i)))

theorem redeem_rep :
    s.mask.Represents (s.redeem r k pad on).target (k • r.lots + pad.bag) := by
  rw [← take_bag]
  exact s.mask.represents (Bundle.pi fun i => take ((manifest r k pad).slot i))

theorem redeem_size (hi : k ≤ P.s.T^30) (size : pad.size ≤ P.s.T^40) :
    (s.redeem r k pad on).coupons.size ≤ P.s.T^50 := by
  change (manifest r k pad).size ≤ _
  rw [manifest,SlotList.size_deck]
  exact P.s.exec_deck hi size r.sale_size

def appraisal (x : State W) (j : LotItem B) :=
  x.w.face (coupon j) (s.mask.portfolio (take j))

variable {s}

set_option maxRecDepth 4096 in
theorem Near.appraise (n : s.Near x) {t} (h : B.Visible t) :
    -(1 / (P.s.T : ℝ)^400) ≤ s.appraisal x (.inr t) := by
  refine le_trans ?_ (x.sound.face_pad (s.port t) (n.ready.port h))
  rw [s.we_port]
  have v := mul_le_mul_of_nonneg_left (n.ready.err h) P.s.exec_L
  have p := P.s.exec_discount (by decide : 400+2 ≤ 500)
  have q := mul_nonneg P.s.exec_L (div_nonneg zero_le_one (P.s.T_pow_pos 500).le)
  linarith only [v,p,q]

theorem Near.appraise_all (n : s.Near x) (on : B.On pad.bag) :
    k * s.proceeds r x + pad.size * -(1 / (P.s.T : ℝ)^400) ≤
      (manifest r k pad).total (s.appraisal x) := by
  rw [manifest,SlotList.total_deck,nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  rw [← nsmul_eq_mul,← SlotList.total_const]
  exact SlotList.total_le (fun i => n.appraise (.inl (on _ (pad.slot_mem i))))

set_option maxRecDepth 4096 in
theorem Near.redeem (n : s.Near x) (hi : k ≤ P.s.T^30)
    {c} (due : k • r.lots ≤ c) (active : B.On c) (size : c.card ≤ P.s.T^40) :
    ∃ b : P.Bill, s.mask.Represents b.target c ∧ b.coupons.size ≤ P.s.T^50 ∧
      k * s.proceeds r x ≤ b.claim x.w + volume c / (P.s.G : ℝ)^64 + 1 := by
  obtain ⟨z,rfl⟩ := exists_add_of_le due
  obtain ⟨l,rfl⟩ := SlotList.bag_onto z
  have on := active.sub le_add_self
  have small : l.size ≤ P.s.T^40 :=
    l.card_bag.symm.trans_le ((Multiset.card_le_card le_add_self).trans size)
  let b := s.redeem r k l on
  have rep : s.mask.Represents b.target _ := s.redeem_rep r k l on
  have len : b.coupons.size ≤ _ := s.redeem_size r k l on hi small
  have price : (manifest r k l).total (s.appraisal x) ≤ b.claim x.w +
      (b.coupons.size * P.s.dust + b.ticket.src.vol / (P.s.G : ℝ)^64) :=
    x.sound.batch _ (coupons r k l on) _ ((s.frame rep active size).has n)
  rw [rep.vol] at price
  refine ⟨b,rep,len,?_⟩
  have u := P.s.exec_tiny len (P.s.dust_le_T (by decide))
  have q := P.s.exec_tiny (small.trans (P.s.pow_mono_nat (by decide)))
    (P.s.exec_inv (by decide : 300 ≤ 400))
  linarith only [price,u,q,n.appraise_all r k l on]

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Execute.Close -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Seal
variable {s : Seal W B} {x : State W}

open Book.Play
variable {r : B.Play}

variable (s) (σ : r.Schedule)

set_option maxRecDepth 4096 in
theorem seed : s.Checkpoint σ 0 0 0 s.base σ.first := by
  obtain ⟨α,a,b,e,f,h,l⟩ := s.stock σ.first σ.on (σ.card.trans (P.s.pow_mono_nat (by decide)))
  refine ⟨by simpa using s.base.below_refl,s.base.w.gap_refl,
    holds a b e f ?_ ?_ (by simp)⟩
  · rw [allowance_zero]
    unfold capital
    have nn := (P.s.T_pow_pos _).le.trans σ.tank_ge
    have a := div_le_div_of_nonneg_right σ.vol (pow_pos P.s.G_real 57).le
    rw [mul_div_assoc] at a
    have b := P.s.route_geo nn (by decide : 5 ≤ 57)
    have c := (P.s.inv_T_le_one 200).trans ((P.s.exec_large σ.tank_ge).trans
      (P.s.route_geo nn (by decide : 5 ≤ 64)))
    have d := P.s.exec_step nn 4
    have e := div_nonneg nn (pow_pos P.s.G_real 5).le
    linarith only [l,σ.budget,a,b,c,d,e]
  · unfold haze
    simp only [Nat.cast_zero,add_zero,one_mul]
    have nn := (P.s.T_pow_pos _).le.trans σ.tank_ge
    exact h.trans ((P.s.inv_T_le_one _).trans ((P.s.exec_large σ.tank_ge).trans
      (P.s.route_geo nn (by decide))))

include s in

set_option maxRecDepth 4096 in
theorem deny (game : r.Threat E) : False := by
  obtain ⟨σ⟩ := r.schedule
  obtain ⟨x,h⟩ := s.run σ game (s.seed σ) σ.route le_rfl le_rfl σ.runs_le
  have n := h.near le_rfl σ.runs_le
  have g := range_of_route σ.route le_rfl le_rfl
  obtain ⟨b,rep,len,price⟩ := n.redeem r σ.mass (σ.mass_le.trans (P.s.pow_mono_nat (by decide))) σ.dues g.on g.card
  have low := n.collect h.gap h.holds σ.runs_le σ.forces_step b (s.frame rep g.on g.card) rep len
  have nn := (P.s.T_pow_pos _).le.trans σ.tank_ge
  have a := div_le_div_of_nonneg_right g.vol (pow_pos P.s.G_real 64).le
  rw [mul_div_assoc] at a
  have b := P.s.route_geo nn (by decide : 4 ≤ 64)
  have c := P.s.exec_large σ.tank_ge
  have d := P.s.exec_step nn 3
  linarith only [low,price,s.shortfall σ x,a,b,c,d]

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Theorem -/
namespace OAI.NumberTheory.EllipticRank.Inv.Palette

theorem inventory {P : Palette} {E : P.Extra} (W : P.Bank E) :
    P.Contract E := by
  refine of_books (fun B => ?_)
  by_contra bad
  obtain ⟨s⟩ := W.seal B
  obtain ⟨_,r⟩ := Book.threat bad
  exact s.deny r

end OAI.NumberTheory.EllipticRank.Inv.Palette
