import Mathlib.Tactic.Rify
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase27
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase28
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_EllipticRank_Inv_Quote_Expect
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_EllipticRank_Inv_Game_Sep
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGLock
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase32

/- SPDX-License-Identifier: Apache-2.0
   Adapted from OpenAI, openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Each section below identifies its upstream module. -/

/- OAI.NumberTheory.EllipticRank.Inv.API.Dot -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

variable {α β : Type*} {A : Type*} [AddCommMonoid A]

def dot (f : α → A) : Multiset α →+ A where
  toFun b := (b.map f).sum
  map_zero' := by simp
  map_add' := by simp

theorem dot_apply_sum (f : α → A) (b : Multiset α) : dot f b = (b.map f).sum := rfl

@[simp] theorem dot_singleton (f : α → A) (a : α) :
    dot f {a} = f a := by simp [dot_apply_sum]

@[simp] theorem dot_cons (f : α → A) (a : α) (b : Multiset α) :
    dot f (a ::ₘ b) = f a + dot f b := by simp [dot_apply_sum]

theorem dot_map (f : β → A) (b : Multiset α) (g : α → β) :
    dot f (b.map g) = dot (fun x => f (g x)) b := by simp [dot_apply_sum]

theorem dot_add (f g : α → A) (b : Multiset α) :
    dot (fun x => f x + g x) b = dot f b + dot g b := by
  induction b using Multiset.induction <;> simp [*,add_add_add_comm]

theorem dot_const (a : A) (b : Multiset α) :
    dot (fun _ => a) b = b.card • a := by
  induction b using Multiset.induction <;> simp [*,succ_nsmul']

@[simp] theorem dot_bag (f : α → A) (l : SlotList α) : dot f l.bag = l.total f :=
  (l.total_bag f).symm

variable {b : Multiset α} {f g : α → A}

theorem dot_congr (h : ∀ i ∈ b, f i = g i) : dot f b = dot g b :=
  congrArg Multiset.sum (Multiset.map_congr rfl h)

section order
variable [PartialOrder A] [IsOrderedAddMonoid A]

theorem dot_le (h : ∀ i ∈ b, f i ≤ g i) : dot f b ≤ dot g b := by
  obtain ⟨l,rfl⟩ := SlotList.bag_onto b
  rw [dot_bag,dot_bag]; exact SlotList.total_le (fun i => h _ (l.slot_mem i))

theorem dot_nn (h : ∀ i ∈ b, 0 ≤ f i) : 0 ≤ dot f b := by
  simpa [dot_const] using dot_le (f := fun _ => 0) h

theorem dot_mono (h : ∀ i, 0 ≤ f i) : Monotone (dot f) := by
  intro b c le
  obtain ⟨d,rfl⟩ := exists_add_of_le le
  rw [map_add]
  exact le_add_of_nonneg_right (dot_nn (fun i _ => h i))

end order

variable (f g : α → ℝ) (b : Multiset α)

theorem dot_sub : dot (fun x => f x - g x) b = dot f b - dot g b := by
  rw [eq_sub_iff_add_eq,← dot_add]; simp

theorem dot_mul (r : ℝ) :
    dot (fun x => r * f x) b = r * dot f b := by
  induction b using Multiset.induction <;> simp [*,mul_add]

theorem dot_div (r : ℝ) :
    dot (fun x => f x / r) b = dot f b / r := by
  simp [div_eq_inv_mul,dot_mul]

end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Game.Basket -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

namespace Book
variable {B : P.Book}

abbrev Tx (B : P.Book) := ↥B.trades

variable (B)

inductive Job : Bool → Type 1
  | reset {α : Shape P.g} (x y : Bundle P.C.tokens α)
      {hx : P.GoodLot x.l} {hy : P.GoodLot y.l}
      (mem : Trade.reset x y hx hy ∈ B.trades) : Job false
  | split (f : P.C.Fork) {good : P.GoodFork f} {fast : Bool}
      (mem : Trade.split f good fast ∈ B.trades) : Job fast

structure Sale where
  d : Coupon P.C P.roll
  accept : P.accept d
  x : Bundle P.C.tokens d.src
  good : P.GoodLot x.l
  mem : Trade.cash d accept x good ∈ B.trades

structure Basket where
  job (fast : Bool) : SlotList (B.Job fast)
  sale : SlotList B.Sale

variable {B} {fast : Bool}

def Job.tx : B.Job fast → B.Tx
  | .reset _ _ m => ⟨_,m⟩
  | .split _ m => ⟨_,m⟩

def Sale.tx (s : B.Sale) : B.Tx := ⟨_,s.mem⟩

abbrev Job.fork : B.Job true → P.C.Fork
  | .split f _ => f

abbrev Job.trade (j : B.Job fast) := j.tx.val
abbrev Sale.trade (s : B.Sale) := s.tx.val

namespace Basket

def pools (r : B.Basket) : Multiset B.Tx :=
  (r.job false).bag.map Job.tx + (r.job true).bag.map Job.tx + r.sale.bag.map Sale.tx

theorem dot_pools {A : Type*} [AddCommMonoid A] (r : B.Basket) (f : B.Tx → A) :
    dot f r.pools = (r.job false).total (fun j => f j.tx) +
      (r.job true).total (fun j => f j.tx) + r.sale.total (fun s => f s.tx) := by
  simp only [pools,map_add,dot_map,dot_bag]

theorem partition (b : Multiset B.Tx) : ∃ r : B.Basket, r.pools = b := by
  suffices ∃ (s : Multiset (B.Job false)) (f : Multiset (B.Job true)) (c : Multiset B.Sale),
      s.map Job.tx + f.map Job.tx + c.map Sale.tx = b by
    obtain ⟨s,f,c,e⟩ := this
    obtain ⟨s,rfl⟩ := SlotList.bag_onto s
    obtain ⟨f,rfl⟩ := SlotList.bag_onto f
    obtain ⟨c,rfl⟩ := SlotList.bag_onto c
    exact ⟨⟨fun | false => s | true => f, c⟩,e⟩
  induction b using Multiset.induction with
  | empty => exact ⟨0,0,0,by simp⟩
  | cons t b ih =>
    obtain ⟨s,f,c,rfl⟩ := ih
    obtain ⟨t,m⟩ := t
    cases t with
    | reset x y =>
      exact ⟨.reset x y m ::ₘ s, f, c, by simp; rfl⟩
    | split g _ fast =>
      cases fast
      · exact ⟨.split g m ::ₘ s, f, c, by simp; rfl⟩
      · exact ⟨s, .split g m ::ₘ f, c, by simp; rfl⟩
    | _ =>
      rename_i d a x h
      exact ⟨s,f,⟨d,a,x,h,m⟩ ::ₘ c, by simp; rfl⟩

variable (r : B.Basket)

def count := r.pools.card

theorem count_eq :
    r.count = (r.job false).size + (r.job true).size + r.sale.size := by
  simp [count,pools,SlotList.card_bag]

theorem count_job (f) : (r.job f).size ≤ r.count := by
  rw [count_eq]; cases f <;> omega

theorem count_sale : r.sale.size ≤ r.count := by
  rw [count_eq]; omega

def total {A : Type*} [AddCommMonoid A] (f : P.Trade → A) : A :=
  dot (fun t : B.Tx => f t.val) r.pools

theorem breakdown {A : Type*} [AddCommMonoid A] (f : P.Trade → A) :
    r.total f = (r.job false).total (fun j => f j.trade) +
      (r.job true).total (fun j => f j.trade) + r.sale.total (fun s => f s.trade) :=
  r.dot_pools _

def bulk := r.total Trade.vol + r.count / (P.s.M : ℝ)

end Basket
end Book
end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Game.Play -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

abbrev Heights (P : Palette) := P.C.Tok → ℝ

def Trade.debt (t : P.Trade) (h : P.Heights) :=
  t.input.total h - t.payout * t.output.total h

namespace Book

structure Play (B : P.Book) extends B.Basket where
  many : P.s.T ≤ toBasket.count
  count_le : toBasket.count ≤ 2 * P.s.T

namespace Play
variable {B : P.Book} (r : B.Play)

theorem job_size (f) : (r.job f).size ≤ 2 * P.s.T :=
  (r.count_job f).trans r.count_le

theorem sale_size : r.sale.size ≤ 2 * P.s.T :=
  r.count_sale.trans r.count_le

theorem vol_nn : 0 ≤ r.total Trade.vol :=
  dot_nn (fun t _ => t.val.vol_nn)

theorem vol_le : r.total Trade.vol ≤ r.bulk := by
  exact le_add_of_nonneg_right (by positivity)

theorem bulk_low : (P.s.T : ℝ) / P.s.M ≤ r.bulk := by
  unfold Basket.bulk
  exact le_add_of_nonneg_of_le r.vol_nn (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr r.many) (Nat.cast_nonneg _))

theorem bulk_one : 1 ≤ r.bulk := (one_le_div P.s.M_real).mpr P.s.M_T |>.trans r.bulk_low

theorem bulk_nn : 0 ≤ r.bulk := zero_le_one.trans r.bulk_one

theorem total_bound {f : P.Trade → ℝ} {a : ℝ} (h : ∀ t, f t ≤ a) :
    r.total f ≤ r.count * a :=
  (dot_le (g := fun _ => a) (fun t _ => h t.val)).trans_eq (by rw [dot_const,nsmul_eq_mul]; rfl)

theorem bulk_high : r.bulk ≤ (P.s.T : ℝ)^2 := by
  unfold Basket.bulk
  exact P.s.count_bulk (r.total_bound Trade.vol_le)
    (by exact_mod_cast r.count_le) (Nat.cast_nonneg _)

def debts (h : P.Heights) := r.total (fun t => t.debt h)
 
def earnings (p : P.Table) := r.total (Trade.payoff p)

def Threat (E : P.Extra) : Prop :=
  ∀ p h, B.Quoted E p → P.Cap h →
    r.debts h + r.bulk / (P.s.G : ℝ)^2 ≤ r.earnings p

end Play
end Book
end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Game.Excess -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

theorem weighted_bound {f : P.K.V → ℝ} {r : ℝ} (nn : 0 ≤ r) (h : ∀ v, |f v| ≤ r) :
    |∑ v, P.K.wt v * f v| ≤ P.s.l * r := by
  refine (Finset.abs_sum_le_sum_abs ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right P.wt_le nn))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun v _ => ?_)
  rw [abs_mul,abs_of_nonneg (P.wt_nn _)]
  exact mul_le_mul_of_nonneg_left (h v) (P.wt_nn v)

namespace Blanket

variable {p : P.Table} (hp : P.Blanket p)
include hp

theorem ent (c : Ctx P.C.tokens.Sym) {X : Type} (f : c.Ω → X) :
    |p.ent c f| ≤ (P.s.M : ℝ)^20 :=
  (hp.bound none _ zero_le_one (c.clamp_tap 1 f zero_le_one le_rfl)).trans_eq (one_mul _)

theorem rkey (t : P.C.Tok) :
    |p.rkey t| ≤ (P.s.M : ℝ)^20 := hp.ent _ _

theorem rate {l} (h : P.GoodLot l) :
    |l.total p.rkey| ≤ (P.s.M : ℝ)^21 :=
  (abs_total_bound (fun _ => hp.rkey _)).trans (by
    rw [pow_succ (P.s.M : ℝ) 20, mul_comm ((P.s.M : ℝ)^20)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.1) (by positivity))

theorem diff {α} (x y : Bundle P.C.tokens α) :
    |p.diff x y| ≤ (P.s.M : ℝ)^20 := hp.ent _ _

theorem ask (d : Coupon P.C P.roll) (x : Bundle P.C.tokens d.src) :
    |d.ask P.C.offer p x| ≤ (P.s.M : ℝ)^20 := by
  unfold Coupon.ask; exact abs_expect_bound (fun _ => hp.ent _ _)

theorem rebate {K I : Shape P.g} (x : Bundle P.C.tokens (K.prod I)) :
    |p.rebate P.s.B x| ≤ (P.s.M : ℝ)^24 := by
  unfold Db.rebate
  refine (weighted_bound (r := (P.s.M : ℝ)^22) (by positivity) ?_).trans ?_
  · intro v
    have h v := hp.bound v _ (d := P.s.M) (Nat.cast_nonneg _)
      (x.clamp_proj 0 P.s.B (by simp) (P.s.B_le.trans P.s.l_M))
    refine (abs_sub _ _).trans ((add_le_add (h none) (h (some v))).trans ?_)
    rw [← two_mul, mul_comm (P.s.M : ℝ),← pow_succ]
    exact P.s.mul_small_pow (by decide) (by norm_num)
  · exact (mul_le_mul_of_nonneg_right P.s.l_M (by positivity)).trans (by
      rw [mul_comm,← pow_succ]
      exact P.s.small_pow (by decide))

theorem payoff (t : P.Trade) :
    |t.payoff p| ≤ (P.s.M : ℝ)^24 := by
  have hl : |P.s.L| ≤ P.s.M := (abs_of_pos P.s.L_pos).trans_le P.s.L_M
  have sc : 4 * (P.s.M : ℝ)^22 ≤ (P.s.M : ℝ)^24 :=
    P.s.mul_small_pow (by decide) (by norm_num)
  cases t with
  | reset x y hx hy =>
    rw [Trade.payoff,abs_mul,abs_neg]
    have lim : |2 * p.diff x y| ≤ 2 * (P.s.M : ℝ)^21 := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left ((hp.diff x y).trans
        (P.s.small_pow (by decide))) (by norm_num)
    refine le_trans (mul_le_mul hl
      ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add lim (hp.rate hx)))
        (hp.rate hy))) (abs_nonneg _) (Nat.cast_nonneg _)) ?_
    exact le_trans (le_of_eq (by ring)) sc
  | split f g earn =>
    cases earn
    · rw [Trade.payoff,abs_zero]; positivity
    · exact hp.rebate _
  | _ =>
    rename_i d a x g
    rw [Trade.payoff,abs_div]
    have dd : 1 ≤ |1 + P.s.disc| := (le_add_of_nonneg_right P.s.disc_nn).trans (le_abs_self _)
    refine (div_le_self (abs_nonneg _) dd).trans ?_
    have h₁ := abs_mul P.s.L (x.l.total p.rkey)
    have h₂ := abs_mul (2 * P.s.L) (d.ask P.C.offer p x)
    rw [abs_mul (2:ℝ) P.s.L,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h₂
    have b₁ := h₁.trans_le (mul_le_mul hl (hp.rate g) (abs_nonneg _) (Nat.cast_nonneg _))
    have b₂ := h₂.trans_le (mul_le_mul
      (mul_le_mul_of_nonneg_left hl (by norm_num))
      ((hp.ask d x).trans (P.s.small_pow (by decide : 20 ≤ 21)))
      (abs_nonneg _) (by positivity))
    have b₃ := (P.S_le a).trans (P.s.small_pow (by decide : 5 ≤ 22))
    refine (abs_sub _ _).trans ((add_le_add
      ((abs_sub _ _).trans (add_le_add b₁ b₂)) b₃).trans ?_)
    exact le_trans (le_of_eq (by ring)) sc

end Blanket

theorem Cap.bound {h : P.Heights} (cap : P.Cap h) {l} (g : P.GoodLot l) :
    l.total h ≤ (P.s.M : ℝ)^4 := by
  refine (SlotList.total_bound (r := (P.s.M : ℝ)^2) ?_).trans ?_
  · intro i
    exact (cap.le _).trans ((mul_le_mul
      (pow_le_pow_right₀ P.s.G_one (by decide : 3 ≤ 64) |>.trans P.s.G_le)
      (g.2 i).vol (Shape.vol_nonneg _) (Nat.cast_nonneg _)).trans_eq (sq _).symm)
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr g.1) (by positivity)).trans
      (by rw [mul_comm,← pow_succ]; exact P.s.small_pow (by decide))

namespace Trade

def excess (p : P.Table) (h : P.Heights) (t : P.Trade) :=
  t.payoff p - t.debt h - P.s.slack t.vol

theorem honest {p : P.Table} {h : P.Heights} {t : P.Trade} :
    t.Honest p h ↔ t.excess p h ≤ 0 := by
  unfold Honest excess debt; constructor <;> intro e <;> linarith only [e]

theorem payout_nn (t : P.Trade) : 0 ≤ t.payout := by
  unfold payout; split
  · exact sub_nonneg.mpr P.s.disc_le
  · exact zero_le_one

theorem excess_low {p : P.Table} {h : P.Heights} (hp : P.Blanket p) (cap : P.Cap h)
    (t : P.Trade) :
    -((P.s.M : ℝ)^30) ≤ t.excess p h := by
  have pos : 0 ≤ t.payout * t.output.total h :=
    mul_nonneg (payout_nn _) (SlotList.total_nn (fun _ => cap.nn _))
  unfold excess debt
  have s₀ : P.s.slack t.vol ≤ 2 * (P.s.M : ℝ)^24 := by
    have a := P.s.inv_M.trans (one_le_pow₀ (n := 24) P.s.M_one)
    have b := (div_le_self t.vol_nn P.s.G_one).trans
      (t.vol_le.trans (P.s.small_pow (by decide : 2 ≤ 24)))
    unfold Scale.slack
    rw [two_mul]
    exact add_le_add a b
  have k := (cap.bound t.in_good).trans (P.s.small_pow (by decide : 4 ≤ 24))
  have t₀ := P.s.mul_small_pow (by decide : 24 < 30) (by norm_num : (4:ℝ) ≤ 1000000)
  linarith only [(abs_le.mp (hp.payoff t)).1,k,pos,s₀,t₀]

theorem excess_blend {p q : P.Table} {h k : P.Heights} (t : P.Trade) (m : Blend) :
    m.Mix (t.excess p h) (t.excess q k) (t.excess (m.of p q) (m.of h k)) :=
  Blend.sub (Blend.sub (t.payoff_blend m) (by
    unfold debt SlotList.total
    exact Blend.sub (Blend.total (fun _ => Blend.val))
      (Blend.mul (Blend.total (fun _ => Blend.val))))) (Blend.const _)

end Trade
end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Game.Draft -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

namespace Book

def excess (B : P.Book) (p : P.Table) (h : P.Heights) (t : B.Tx) :=
  t.val.excess p h

variable {E : P.Extra} {B : P.Book}

theorem dual (bad : ¬B.Solved E) :
    ∃ w : B.Tx → ℝ, (∀ t, 0 ≤ w t) ∧ ∑ t, w t = 1 ∧
      ∀ p h, B.Quoted E p → P.Cap h → 0 ≤ ∑ t, w t * B.excess p h t := by
  let s : Set (B.Tx → ℝ) :=
    {x | ∃ p h, B.Quoted E p ∧ P.Cap h ∧ x = B.excess p h}
  have cs : Convex ℝ s := by
    apply Blend.convex
    rintro m _ _ ⟨p,h,u,v,rfl⟩ ⟨q,k,u',v',rfl⟩
    exact ⟨_,_,u.blend m u',v.blend m v',
      funext fun t => Eq.symm (t.val.excess_blend m)⟩
  have no : ∀ x ∈ s, ¬∀ i, x i < 0 := by
    rintro _ ⟨p,h,u,v,rfl⟩ g
    exact bad ⟨p,h,u,v,fun t ht => Trade.honest.mpr (g ⟨t,ht⟩).le⟩
  have : Nonempty B.Tx := B.ne.coe_sort
  obtain ⟨w,u,v,g⟩ := frequencies s cs no
  exact ⟨w,u,v,fun p h a b => g _ ⟨p,h,a,b,rfl⟩⟩

theorem round_dual (bad : ¬B.Solved E) :
    ∃ b : Multiset B.Tx, P.s.T ≤ b.card ∧ b.card ≤ 2 * P.s.T ∧
      ∀ p h, B.Quoted E p → P.Cap h → -((P.s.M : ℝ)^32) ≤ dot (B.excess p h) b := by
  obtain ⟨w,u,v,g⟩ := dual bad
  let m t := ⌈(P.s.T : ℝ) * w t⌉₊
  have lo t : (P.s.T : ℝ) * w t ≤ m t := Nat.le_ceil _
  have up t : (m t : ℝ) ≤ (P.s.T : ℝ) * w t + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (u t))).le
  let b : Multiset B.Tx := ∑ t, m t • ({t} : Multiset B.Tx)
  have card : (b.card : ℝ) = ∑ t, (m t : ℝ) := by simp [b]
  have ct : Fintype.card B.Tx ≤ _ := (Fintype.card_coe _).trans_le B.nt
  refine ⟨b,?_,?_,?_⟩
  · have a := Finset.sum_le_sum (s := Finset.univ) (fun t _ => lo t)
    rw [← Finset.mul_sum,v,mul_one,← card] at a
    exact Nat.cast_le.mp a
  · have a := sum_add_err up
    rw [← Finset.mul_sum,v,mul_one,← card] at a
    have k : (Fintype.card B.Tx : ℝ) ≤ (P.s.M : ℝ)^2 := by exact_mod_cast ct
    have e := k.trans (P.s.M_pow_T (by decide))
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    linarith only [a,e]
  · intro p h q cap
    have a := sum_add_err
      (f := fun t => P.s.T * (w t * B.excess p h t))
      (g := fun t => m t * B.excess p h t)
      (r := (P.s.M : ℝ)^30)

      (fun t => by
        have nn : -((P.s.M : ℝ)^30) ≤ B.excess p h t := t.val.excess_low q.blanket cap
        have n₀ := sub_nonneg.mpr (lo t)
        have n₁ : (m t : ℝ) - P.s.T * w t ≤ 1 := by linarith only [up t]
        have h₀ := mul_le_mul_of_nonneg_left nn n₀
        have h₁ := mul_le_mul_of_nonneg_right n₁ (show 0 ≤ (P.s.M : ℝ)^30 by positivity)
        linarith only [h₀,h₁])
    rw [← Finset.mul_sum] at a
    simp only [b,map_sum,map_nsmul,dot_singleton,nsmul_eq_mul]
    have k : (Fintype.card B.Tx : ℝ) ≤ (P.s.M : ℝ)^2 := by exact_mod_cast ct
    have err := mul_le_mul_of_nonneg_right k (show 0 ≤ (P.s.M : ℝ)^30 by positivity)
    rw [← pow_add,show (2:ℕ)+30=32 by decide] at err
    have ge := mul_nonneg (Nat.cast_nonneg (α := ℝ) P.s.T) (g p h q cap)
    linarith only [err,a,ge]

theorem excess_eq (r : B.Play) (p : P.Table) (h : P.Heights) :
    dot (B.excess p h) r.pools =
    r.earnings p - r.debts h -
      ((r.count : ℝ) * (P.s.M : ℝ)⁻¹ + r.total Trade.vol / P.s.G) := by
  unfold excess Trade.excess Scale.slack
  rw [dot_sub,dot_sub,dot_add,dot_const,nsmul_eq_mul,dot_div]
  rfl

theorem threat (bad : ¬B.Solved E) : ∃ r : B.Play, r.Threat E := by
  obtain ⟨b,n,c,g⟩ := round_dual bad
  obtain ⟨r,rfl⟩ := Basket.partition b
  let p : B.Play := ⟨r,n,c⟩
  refine ⟨p,fun q h u v => ?_⟩
  have i := g q h u v
  change _ ≤ dot _ p.pools at i
  rw [excess_eq] at i
  unfold Basket.bulk
  have e := P.s.absorb_error (Nat.cast_le.mpr p.many) p.vol_nn
  linarith only [e,i]

end Book
end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Route.Cargo -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

variable (P) in abbrev Cargo := Multiset P.C.Tok

def volume : P.Cargo →+ ℝ := dot fun t => t.shape.vol

theorem volume_mono : Monotone (volume (P := P)) :=
  dot_mono fun t => t.shape.vol_nonneg

theorem volume_nn (a : P.Cargo) : 0 ≤ volume a :=
  dot_nn fun t _ => t.shape.vol_nonneg

theorem volume_bundle {α} (a : Bundle P.C.tokens α) :
    volume a.l.bag = α.vol :=
  (dot_bag ..).trans a.vol.symm

theorem Trade.volume (t : P.Trade) : volume t.input.bag = t.vol :=
  dot_bag ..

namespace Book

def On (B : P.Book) (a : P.Cargo) : Prop :=
  ∀ t ∈ a, t ∈ B.tokens

variable {B : P.Book} {a b : P.Cargo}

theorem On.sub (h : B.On b) (e : a ≤ b) : B.On a :=
  fun _ m => h _ (Multiset.mem_of_le e m)

theorem On.add (h : B.On a) (g : B.On b) : B.On (a+b) :=
  fun t m => (Multiset.mem_add.mp m).elim (h t) (g t)

theorem on_zero : B.On 0 := by simp [On]

theorem On.copies (h : B.On a) (n : ℕ) : B.On (n • a) := by
  induction n with
  | zero => rw [zero_smul]; exact on_zero
  | succ n ih => rw [succ_nsmul]; exact ih.add h

theorem on_bag {l} : B.On (SlotList.bag l) ↔ l.All (· ∈ B.tokens) :=
  (l.all_bag _).symm

theorem Job.out_vol {fast} (j : B.Job fast) :
    volume j.trade.output.bag = volume j.trade.input.bag := by
  cases j with
  | reset x y => exact (volume_bundle y).trans (volume_bundle x).symm
  | split f =>
    change volume ((SlotList.single f.k).prod (.single f.i)).bag = volume f.src.bag
    simp only [volume,dot_bag,SlotList.total_prod,SlotList.total_single]
    exact f.vol.symm.trans (SlotList.vol_bundle _ _)

namespace Play

variable (r : B.Play)

def load (fast : Bool) : P.Cargo :=
  (SlotList.pi fun i => ((r.job fast).slot i).trade.input).bag

def unload (fast : Bool) : P.Cargo :=
  (SlotList.pi fun i => ((r.job fast).slot i).trade.output).bag

def lots : P.Cargo :=
  (SlotList.pi fun i => (r.sale.slot i).trade.input).bag

def demand : P.Cargo := r.load false + r.load true + r.lots

theorem load_on (f) : B.On (r.load f) :=
  on_bag.mpr ((SlotList.all_pi ..).mpr fun _ => B.input (Subtype.property _))

theorem unload_on (f) : B.On (r.unload f) :=
  on_bag.mpr ((SlotList.all_pi ..).mpr fun _ => B.output (Subtype.property _))

theorem lots_on : B.On r.lots :=
  on_bag.mpr ((SlotList.all_pi ..).mpr fun _ => B.input (Subtype.property _))

theorem demand_on : B.On r.demand :=
  ((r.load_on _).add (r.load_on _)).add r.lots_on

private theorem bound {α : Type*} (l : SlotList α) (sz : l.size ≤ 2 * P.s.T)
    (f : α → SlotList P.C.Tok) (h : ∀ i, (f i).size ≤ P.s.M) :
    (SlotList.pi fun i => f (l.slot i)).bag.card ≤ P.s.T^2 := by
  rw [SlotList.card_bag,SlotList.size_pi]
  refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => h (l.slot i))).trans ?_
  rw [Finset.card_univ,smul_eq_mul]
  change l.size * _ ≤ _
  calc l.size * P.s.M ≤ (2 * P.s.T) * P.s.M := Nat.mul_le_mul_right _ sz
    _ = P.s.T * (2 * P.s.M) := by ring
    _ ≤ P.s.T * P.s.T := Nat.mul_le_mul_left _ P.s.two_M_le_T_nat
    _ = P.s.T^2 := by ring

theorem load_card (f) : (r.load f).card ≤ P.s.T^2 :=
  bound _ (r.job_size f) (fun j => j.trade.input) (fun j => j.trade.in_good.1)

theorem unload_card (f) : (r.unload f).card ≤ P.s.T^2 :=
  bound _ (r.job_size f) (fun j => j.trade.output) (fun j => j.trade.out_good.1)

theorem lots_card : r.lots.card ≤ P.s.T^2 :=
  bound _ r.sale_size (fun j => j.trade.input) (fun j => j.trade.in_good.1)

theorem demand_card : r.demand.card ≤ P.s.T^3 := by
  rw [demand,Multiset.card_add,Multiset.card_add]
  have a := r.load_card false
  have b := r.load_card true
  have c := r.lots_card
  have d := P.s.three_T2_le_T3_nat
  omega

theorem dot_demand (h : P.Heights) :
    dot h r.demand = r.total (fun t => t.input.total h) := by
  simp only [demand,map_add,load,lots,dot_bag,SlotList.total_pi]
  exact (r.breakdown fun t => t.input.total h).symm

theorem demand_vol : volume r.demand ≤ r.bulk :=
  (r.dot_demand _).trans_le r.vol_le

theorem unload_eq (f) : volume (r.unload f) = volume (r.load f) := by
  rw [load,unload,SlotList.bag_pi,SlotList.bag_pi,map_sum,map_sum]
  exact Finset.sum_congr rfl (fun _ _ => Job.out_vol _)

theorem unloads : volume (r.unload false + r.unload true) ≤ r.bulk := by
  rw [map_add,unload_eq,unload_eq,← map_add]
  exact (volume_mono (a := _) (b := r.demand) le_self_add).trans r.demand_vol

theorem debts_eq (h : P.Heights) :
    r.debts h = dot h r.demand - (dot h (r.unload false) + (1-P.s.disc) * dot h (r.unload true)) := by
  rw [debts]; unfold Trade.debt Basket.total
  rw [dot_sub,dot_demand]
  refine congrArg (_ - ·) ?_
  rw [r.dot_pools]
  have jobs (f) : (r.job f).total (fun j => j.trade.payout * j.trade.output.total h) =
      (if f then 1-P.s.disc else 1) * dot h (r.unload f) := by
    rw [unload,dot_bag,SlotList.total_pi,Finset.mul_sum]
    have key (f) (j : B.Job f) : j.trade.payout = (if f then 1-P.s.disc else 1) := by
      cases f <;> cases j <;> rfl
    exact Finset.sum_congr rfl (fun i _ => congrArg (· * _) (key f _))
  have sold : r.sale.total (fun j => j.trade.payout * j.trade.output.total h) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    change 1 * (SlotList.nil _).total h = 0
    rw [SlotList.total_nil,mul_zero]
  rw [jobs,jobs,sold]
  simp

end Play
end Book
end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Execute.Represents -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Mask

def load (μ : P.Mask) : P.Cargo →+ Multiset P.Port where
  toFun m := m.map μ.port
  map_zero' := rfl
  map_add' := Multiset.map_add _

theorem load_singleton (μ : P.Mask) (t) : μ.load {t} = {μ.port t} :=
  Multiset.map_singleton _ _

variable {α : Shape P.g}

def Represents (μ : P.Mask) (b : Bundle P.W α) (m : P.Cargo) : Prop :=
  b.l.bag = μ.load m

theorem represents (μ : P.Mask) (a : Bundle P.C.tokens α) :
    μ.Represents (μ.portfolio a) a.l.bag :=
  SlotList.bag_map ..

variable {μ : P.Mask} {b : Bundle P.W α} {m : P.Cargo}

namespace Represents
variable (e : μ.Represents b m)
include e

theorem bag : b.l.bag = μ.load m := e

theorem unique {β} {b' : Bundle P.W β} (e' : μ.Represents b' m) :
    b.l.bag = b'.l.bag := e.bag.trans e'.bag.symm

theorem vol : α.vol = volume m := by
  have h : α.vol = dot (fun t : P.Port => t.shape.vol) b.l.bag :=
    b.vol.trans (dot_bag (fun t : P.Port => t.shape.vol) b.l).symm
  rw [h,e.bag]
  exact dot_map ..

theorem size : b.slots.size = m.card := by
  change b.l.size = _
  rw [← SlotList.card_bag,e.bag]
  exact Multiset.card_map ..

theorem all {p : P.Port → Prop} (h : ∀ t ∈ m, p (μ.port t)) :
    b.l.All p := by
  rw [SlotList.all_bag,e.bag]
  rintro _ ht
  obtain ⟨_,g,rfl⟩ := Multiset.mem_map.mp ht
  exact h _ g

end Represents
end Mask

namespace Seal
variable {s : Seal W B} {x : State W} {α : Shape P.g}

structure Frame (s : Seal W B) (b : Bundle P.W α) : Prop where
  size : b.slots.size ≤ P.s.T^40
  all : b.l.All fun a => ∃ t, B.Visible t ∧ s.mask.port t = a

variable {b : Bundle P.W α} {m : P.Cargo}

theorem frame (s : Seal W B) (e : s.mask.Represents b m) (on : B.On m)
    (size : m.card ≤ P.s.T^40) : s.Frame b :=
  ⟨e.size.trans_le size,e.all fun t h => ⟨t,.inl (on _ h),rfl⟩⟩

namespace Frame
variable (f : s.Frame b)
include f

theorem rich (n : s.Near x) : x.w.Rich ((P.s.T : ℝ)^300) b.slots :=
  show b.l.All _ from f.all.imp (by rintro _ ⟨_,h,rfl⟩; exact n.ready.plenty h)

theorem has (n : s.Near x) : x.w.Has b.slots :=
  (f.rich n).has (by
    have : (b.slots.size : ℝ) ≤ (P.s.T : ℝ)^40 := by exact_mod_cast f.size
    exact this.trans (P.s.T_pow_mono (by norm_num)))

theorem we_low : we b ≤ 1 / (P.s.T : ℝ)^400 :=
  (SlotList.total_bound (l := b.slots) (f := werr) (r := 1 / (P.s.T : ℝ)^500) (f.all.imp
    (q := fun a : P.Port => a.stamp.err ≤ 1 / (P.s.T : ℝ)^500) (by
    rintro _ ⟨_,h,rfl⟩; exact s.near_base.ready.err h))).trans (P.s.size_T500 f.size)

end Frame
end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Price.Discrepancy -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
open OAI.NumberTheory.RankCircuits.Flow

open Gems

variable {P : Palette} {E : P.Extra} {w : P.Wallet}

variable {α K I : Shape P.g}

def delta (w : P.Wallet) (x y : Bundle P.W α) :=
  2 * w.q.diff x y - wr x - wr y + 10 * (we x + we y)

namespace Sound

variable (hw : Sound E w)
include hw

theorem delta_nn (x y : Bundle P.W α) (h : w.Has (x.slots.prod y.slots)) :
    0 ≤ w.delta x y := by
  unfold delta
  (first | linarith [hw.diff_lower x y h, hw.diff_lower y x h.swap, hw.invariant.diff_comm x y, we_nn x, we_nn y] | (have hc0 := (hw.diff_lower x y h); have hc1 := (hw.diff_lower y x h.swap); have hc2 := (hw.invariant.diff_comm x y); have hc3 := (we_nn x); have hc4 := (we_nn y); (try rify at hc0); (try rify at hc1); (try rify at hc2); (try rify at hc3); (try rify at hc4); (try rify); (try push_cast at *); first | linarith | (rw [abs_le]; constructor <;> linarith)))

theorem delta_ge (x y : Bundle P.W α) (h : w.Has (x.slots.prod y.slots)) :
    w.q.diff x y - wr y + we y ≤ w.delta x y := by
  unfold delta
  (first | linarith [hw.diff_lower y x h.swap, hw.invariant.diff_comm x y, we_nn x, we_nn y] | (have hc0 := (hw.diff_lower y x h.swap); have hc1 := (hw.invariant.diff_comm x y); have hc2 := (we_nn x); have hc3 := (we_nn y); (try rify at hc0); (try rify at hc1); (try rify at hc2); (try rify at hc3); (try rify); (try push_cast at *); first | linarith | (rw [abs_le]; constructor <;> linarith)))

theorem delta_comm (x y : Bundle P.W α) : w.delta x y = w.delta y x := by
  unfold delta
  (first | linarith [hw.invariant.diff_comm x y] | (have hc0 := (hw.invariant.diff_comm x y); (try rify at hc0); (try rify); (try push_cast at *); first | linarith | (rw [abs_le]; constructor <;> linarith)))

theorem proj_exchange (x y : Bundle P.W (K.prod I))
    (h : w.Has (x.slots.prod y.slots)) (v) {a : ℝ} (ha : 0 ≤ a) :
    w.q.cost v (x.proj 0 a) ≤
      w.q.cost v (y.proj 0 a) + a * (w.q.diff x y - wr y + we y) := by
  let π (u : (K.prod I).Label) (j) := (u j).2
  refine hw.contaminate x y h v π ?_ a ha

  intro x₁ x₂ y₁ y₂ h₁ h₂
  have e : π x₁ - π y₁ = π x₂ - π y₂ := congrArg π h₂
  rw [h₁] at e
  exact sub_left_injective e

theorem rebate_nn (x : Bundle P.W (K.prod I)) (h : w.Has x.slots) (a : ℝ) :
    0 ≤ w.q.rebate a x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (P.wt_nn _)
    (sub_nonneg.mpr (hw.tap_cool x.ctx h _ (fun u j => (u j).2) a))

theorem rebate_exchange (x y : Bundle P.W (K.prod I))
    (h : w.Has (x.slots.prod y.slots)) :
    w.q.rebate P.s.B y ≤ w.q.rebate P.s.B x + (P.s.l : ℝ)^2 * w.delta x y := by
  have b := P.s.B_pos.le
  have wt : (∑ v, P.K.wt v) * (P.s.B * w.delta x y) ≤ (P.s.l : ℝ)^2 * w.delta x y := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hw.delta_nn x y h)
    calc (∑ v, P.K.wt v) * P.s.B ≤ (P.s.l : ℝ) * P.s.B := mul_le_mul_of_nonneg_right P.wt_le b
      _ ≤ (P.s.l : ℝ) * P.s.l := mul_le_mul_of_nonneg_left P.s.B_le (Nat.cast_nonneg _)
      _ = (P.s.l : ℝ)^2 := by ring
  refine le_trans ?_ (add_le_add le_rfl wt)
  unfold Db.rebate
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (P.wt_nn v)
  unfold delta
  have hc0 := hw.proj_exchange x y h (some v) b
  have hc1 := hw.proj_exchange y x h.swap none b
  rw [← hw.invariant.diff_comm x y] at hc1
  have k := mul_nonneg b (add_nonneg (we_nn x) (we_nn y))
  linarith

end Sound
end OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Execute.Hold -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

variable {α β : Shape P.g} {x : State W}

namespace State

structure Free (x : State W) (a : Bundle P.W α) : Prop where
  special : Special a.slots
  size : a.slots.size ≤ P.s.T^40
  has : x.w.Has (a.slots.prod x.bill.target.slots)

def Heroes (a : Bundle P.W α) : Prop :=
  a.l.All (fun t => t.stamp.hero = true)

theorem Free.available {s : Seal W B} {a : Bundle P.W α} (h : x.Free a)
    (n : s.Near x) {b : Bundle P.W β} (f : s.Frame b) :
    x.w.Has (a.slots.prod b.slots) :=
  h.has.left.combine_special h.special (f.rich n).hero (f.has n)

end State

def weight (P : Palette) (i : ℕ) := P.s.L - i * (P.s.l : ℝ)^2

theorem weight_le (P : Palette) (i) : P.weight i ≤ P.s.L := by
  unfold weight
  have : 0 ≤ (i : ℝ) * (P.s.l : ℝ)^2 := by positivity
  linarith

theorem weight_low {i} (le : i ≤ P.s.l^2) : P.s.L / (1 + P.s.disc) ≤ P.weight i := by
  unfold weight
  have hl : (1 : ℝ) ≤ P.s.l := P.s.l_one
  have lpos : (0 : ℝ) < P.s.l := by linarith
  have hi : (i : ℝ) ≤ (P.s.l : ℝ)^2 := by exact_mod_cast le
  have L32 : (P.s.l : ℝ)^32 ≤ P.s.L := P.s.l_le
  have d : P.s.disc = (P.s.l : ℝ)⁻¹ := rfl
  rw [d, div_le_iff₀ (by positivity)]
  have e2 : (P.s.l : ℝ)^2 * (P.s.l : ℝ)⁻¹ = P.s.l := by
    rw [pow_two, mul_assoc, mul_inv_cancel₀ lpos.ne', mul_one]
  have ex : (P.s.L - i * (P.s.l : ℝ)^2) * (1 + (P.s.l : ℝ)⁻¹) =
      P.s.L + P.s.L * (P.s.l : ℝ)⁻¹ - i * (P.s.l : ℝ)^2 - i * ((P.s.l : ℝ)^2 * (P.s.l : ℝ)⁻¹) := by
    ring
  rw [ex, e2]
  have l2 : (2 : ℝ) ≤ P.s.l := le_trans (by norm_num)
    (show (1000000 : ℝ) ≤ P.s.l by exact_mod_cast P.s.J_big.trans P.s.J_le)
  have k1 : (i : ℝ) * (P.s.l : ℝ)^2 ≤ (P.s.l : ℝ)^4 := by
    have := mul_le_mul_of_nonneg_right hi (by positivity : (0 : ℝ) ≤ (P.s.l : ℝ)^2)
    calc (i : ℝ) * (P.s.l : ℝ)^2 ≤ (P.s.l : ℝ)^2 * (P.s.l : ℝ)^2 := this
      _ = (P.s.l : ℝ)^4 := by ring
  have k2 : (i : ℝ) * P.s.l ≤ (P.s.l : ℝ)^4 := by
    have := mul_le_mul_of_nonneg_right hi lpos.le
    have l34 : (P.s.l : ℝ)^3 ≤ (P.s.l : ℝ)^4 := pow_le_pow_right₀ hl (by norm_num)
    calc (i : ℝ) * P.s.l ≤ (P.s.l : ℝ)^2 * P.s.l := this
      _ = (P.s.l : ℝ)^3 := by ring
      _ ≤ (P.s.l : ℝ)^4 := l34
  have k3 : 2 * (P.s.l : ℝ)^4 ≤ P.s.L * (P.s.l : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ lpos]
    have p5 := pow_pos lpos 5
    have a : 2 * (P.s.l : ℝ)^5 ≤ (P.s.l : ℝ)^6 := by rw [pow_succ]; nlinarith
    have b : (P.s.l : ℝ)^6 ≤ (P.s.l : ℝ)^32 := pow_le_pow_right₀ hl (by norm_num)
    calc 2 * (P.s.l : ℝ)^4 * P.s.l = 2 * (P.s.l : ℝ)^5 := by ring
      _ ≤ P.s.L := by linarith
  linarith

def State.equity (x : State W) (i : ℕ) (a b : Bundle P.W α) :=
  x.pot + a.slots.total toll + P.weight i * x.w.delta a b

namespace Seal
variable {s : Seal W B}

def Holds (s : Seal W B) (x : State W) (c : P.Cargo) (i : ℕ) (q error : ℝ)
    (must : Prop) : Prop :=
  ∀ {β} (b : Bundle P.W β), s.mask.Represents b c →
    ∃ a, x.Free a ∧ x.equity i a b ≤ q ∧ we a ≤ error ∧ (must → State.Heroes a)

theorem holds {c i q error must} (a b : Bundle P.W α)
    (g : s.mask.Represents b c) (f : x.Free a)
    (low : x.equity i a b ≤ q) (err : we a ≤ error) (hero : must → State.Heroes a) :
    s.Holds x c i q error must := by
  intro β d h
  have e := h.unique g
  obtain ⟨p,l,m⟩ := Bundle.relocate (P := Clock.dry) a b d e.symm
  have u : p.slots = a.slots := by rw [Bundle.slots_eq,Bundle.slots_eq,l]
  have v : d.slots.bag = b.slots.bag := by simp only [Bundle.slots_eq,SlotList.bag_map,e]
  have diff : x.w.q.diff p d = x.w.q.diff a b := x.sound.cold_same m
  refine ⟨p,⟨by rw [u]; exact f.special,by rw [u]; exact f.size,
    by rw [u]; exact f.has⟩,?_,by rw [we,u]; exact err,?_⟩
  · suffices x.equity i p d = x.equity i a b by exact this.trans_le low
    simp only [State.equity,delta,diff,wr,we,u,SlotList.total_bag,v]
  · intro t; rw [State.Heroes,l]; exact hero t

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Quote.Mapped -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

namespace Mask

variable (μ : P.Mask) {α β K I : Shape P.g} {R : Ports}

theorem map_prod (a : Bundle P.C.tokens α) (b : Bundle P.C.tokens β)
    {X : Type} (f : (α.prod β).Label → X) :
    (((a.prod b).read (P := R) 1 f).map μ.play).Same
      (((μ.portfolio a).prod (μ.portfolio b)).read 1 f) :=
  Block.Same.of_eq
    ⟨Equiv.refl (a.l.I ⊕ b.l.I),Equiv.refl (α.prod β).Label,
     by rintro (_|_) <;> rfl, by rintro (_|_) x <;> rfl⟩
    (fun _ => rfl) (Test.pull_id (Test.exact 1 f)).symm

theorem map_diff (a b : Bundle P.C.tokens α) :
    ((a.diff (P := R) b).map μ.play).Same ((μ.portfolio a).diff (μ.portfolio b)) :=
  μ.map_prod a b _

theorem map_minusK (a : Bundle P.C.tokens (K.prod I)) (b : Bundle P.C.tokens K) :
    ((a.minusK (P := R) b).map μ.play).Same ((μ.portfolio a).minusK (μ.portfolio b)) :=
  μ.map_prod a b _

theorem map_minusI (a : Bundle P.C.tokens I) (b : Bundle P.C.tokens (K.prod I)) :
    ((a.minusI (P := R) b).map μ.play).Same ((μ.portfolio a).minusI (μ.portfolio b)) :=
  μ.map_prod a b _

theorem map_proj (a : Bundle P.C.tokens (K.prod I)) (s t) :
    (a.proj (P := R) s t).map μ.play = (μ.portfolio a).proj s t := rfl

theorem offer (u : P.C.Slot) :
    μ.play.slot (P.C.offer.slot u) = P.supply.slot u := by
  cases u with
  | key k =>
    change (.key (μ.port (.seed k)) : P.W.Slot) = _
    unfold port; rw [μ.seed]; rfl
  | aux _ => rfl

private theorem cell (u : P.C.Slot) (x : P.C.Sym u) :
    (⟨_,μ.play.alphabet (P.C.offer.slot u) (P.C.offer.alphabet u x)⟩ : Sigma P.W.Sym) =
      ⟨_,P.supply.alphabet u x⟩ := by
  cases u with
  | key k =>
    change (⟨.key (μ.port (.seed k)),x⟩ : Sigma P.W.Sym) = _
    unfold port; rw [μ.seed]; rfl
  | aux _ => rfl

theorem map_saw (d : Coupon P.C P.roll) (a : Bundle P.C.tokens d.src) (t) :
    ((d.saw P.C.offer a t).map μ.play).Same (d.saw P.supply (μ.portfolio a) t) :=
  Block.Same.of_eq
    (.ofCell (Equiv.refl (a.l.I ⊕ d.noise.l.I)) (Equiv.refl (d.src.Label × d.fog.Label))
      (by rintro (i|i); rfl; exact μ.offer (.key (d.noise.l.slot i)))
      (by rintro (i|i) x; rfl; exact μ.cell _ (d.noise.ctx.sym i x.2)))
    (fun _ => rfl) (Test.pull_id (d.saw P.supply (μ.portfolio a) t).t).symm

end Mask
end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Quote.Aligned -/
section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Seal
variable {s : Seal W B} {x : State W}

def Aligned (s : Seal W B) (x : State W) (p : P.Table) : Prop :=
  ∀ (A : P.QueryBlock), B.Small A.slots → p.cost none A = x.value s.mask A

namespace Aligned

variable {p : P.Table} (e : s.Aligned x p) (n : s.Near x)
variable {α K I : Shape P.g}
include e

theorem diff (a b : Bundle P.C.tokens α) (h : B.Small (a.slots.prod b.slots)) :
    p.diff a b = x.w.q.diff (s.mask.portfolio a) (s.mask.portfolio b) :=
  (e (a.diff b) (by rwa [Bundle.slots_diff])).trans (x.sound.cold_same (s.mask.map_diff ..))

theorem proj (a : Bundle P.C.tokens (K.prod I)) (h : B.Small a.slots) :
    p.proj a = x.w.q.proj (s.mask.portfolio a) :=
  e (a.proj 0 1) h

theorem minusK (a : Bundle P.C.tokens (K.prod I)) (b : Bundle P.C.tokens K)
    (h : B.Small (a.slots.prod b.slots)) :
    p.minusK a b = x.w.q.minusK (s.mask.portfolio a) (s.mask.portfolio b) :=
  (e (a.minusK b) (by rwa [Bundle.slots_minusK])).trans (x.sound.cold_same (s.mask.map_minusK ..))

theorem minusI (a : Bundle P.C.tokens I) (b : Bundle P.C.tokens (K.prod I))
    (h : B.Small (a.slots.prod b.slots)) :
    p.minusI a b = x.w.q.minusI (s.mask.portfolio a) (s.mask.portfolio b) :=
  (e (a.minusI b) (by rwa [Bundle.slots_minusI])).trans (x.sound.cold_same (s.mask.map_minusI ..))

theorem ask (d : Coupon P.C P.roll) (a : Bundle P.C.tokens d.src)
    (h : B.Small (a.slots.prod (d.noise.slots.map P.C.offer.slot))) :
    d.ask P.C.offer p a = d.ask P.supply x.w.q (s.mask.portfolio a) := by
  rw [Coupon.ask_eq,Coupon.ask_eq]
  exact Finset.expect_congr rfl (fun t _ => (e (d.saw P.C.offer a t) (by rwa [Coupon.slots_saw])).trans
    (x.sound.cold_same (s.mask.map_saw d a t)))

theorem rate (u : P.C.tokens.Slot) (h : u.All B.Visible) :
    p.rate u = x.w.q.rate (s.mask.play.slot u) := by
  have l := e ((Ctx.single _ u).tap 1 id) (Cabinet.small_single h)
  cases u <;> exact l

theorem rkey {t} (h : B.Visible t) :
    p.rkey t = x.w.q.rkey (s.mask.port t) :=
  e.rate (.key t) h

theorem joint {j} (hj : j ∈ B.joints) (cold : j.v = none) (n : s.Near x) :
    j.Adds p := by
  have b := j.size
  cases j; cases cold
  rename_i list _ _ _ _
  have a i : list.slot i ∈ B.atoms none := B.joint_atom hj i
  change list.size ≤ _ at b
  change |p.cost none (.pi list.slot) - ∑ i, p.cost none (list.slot i)| ≤ _
  rw [e _ (B.small hj),Finset.sum_congr rfl (fun i _ => e _ (B.atom (a i)).toSmall)]
  exact (n.atoms a (show list.size ≤ _ from b.trans (P.s.M_le_T.trans (Nat.le_self_pow (by norm_num) _)))).trans P.s.T400_le_inv_M

include n

theorem rate_err (u : P.C.tokens.Slot) (h : u.All B.Visible) :
    |p.rate u - wrate (s.mask.play.slot u)| ≤ 1 / (P.s.T : ℝ)^500 := by
  rw [e.rate u h]
  exact (x.sound.rate_range _ (n.ready.has (Cabinet.small_single h).fits
    (by rw [SlotList.size_single, Nat.cast_one]; exact P.s.T_pow_one 300))).trans (n.ready.slot_err u h)

theorem fresh (a : P.C.Slot) :
    |p.rate (P.C.offer.slot a) - P.rate a| ≤ (P.s.M : ℝ)⁻¹ := by
  have b := e.rate_err n _ (B.visible_offer a)
  rw [s.mask.offer] at b
  cases a <;> exact b.trans P.s.T500_le_inv_M

theorem tag_err {t} (h : B.Visible t) :
    |p.rkey t - (s.mask.tag t).rate| ≤ 1 / (P.s.T : ℝ)^500 :=
  e.rate_err n (.key t) h

theorem wr_err (a : Bundle P.C.tokens α) (h : B.Small a.slots) :
    |a.l.total p.rkey - wr (s.mask.portfolio a)| ≤ 1 / (P.s.T : ℝ)^400 :=
  (total_err (l := a.l) (g := fun t => (s.mask.tag t).rate)
    (fun i => e.tag_err n (h.fits i))).trans
      (by change (a.slots.size : ℝ) * _ ≤ _; exact P.s.M5_T500 h.size)

theorem cap {t} (h : B.Visible t) : p.rkey t ≤ t.shape.vol := by
  rw [e.rkey h]; exact n.ready.cap h

theorem diag {t} (h : B.Visible t) :
    p.diff (.single P.C.tokens t) (.single P.C.tokens t) ≤ p.rkey t + P.s.slack t.shape.vol := by
  have g := (Cabinet.small_key h).fits
  rw [e.diff (.single P.C.tokens t) (.single P.C.tokens t)
    ⟨by simp only [Bundle.slots_eq,Bundle.l_single,SlotList.size_prod,SlotList.size_map,SlotList.size_single]; (have := P.s.M_add_M_le_M5; have := P.s.two_le_M; omega), by simpa only [Bundle.slots_eq,Bundle.l_single,SlotList.map_single] using g.prod g⟩]
  exact (n.ready.diag h).trans (P.s.slack_kit t.shape.vol_nonneg (e.tag_err n h))

set_option maxRecDepth 4096 in
theorem cut {f} (hf : B.Knows f) : Cut p f := by
  have hk : B.Visible f.k := .inl hf
  have hi : B.Visible f.i := .inl (hf.child true)
  have k := n.ready.witness hf false
  have i := n.ready.witness hf true
  have kr := k.rate
  have ir := i.rate
  rw [ite_eq_right Bool.false_ne_true] at kr
  rw [ite_eq_left rfl] at ir
  have ek := e.tag_err n hk
  have ei := e.tag_err n hi
  have en := e.wr_err n _ hf.small
  change |f.src.total p.rkey - _| ≤ _ at en
  have v := f.shape.vol_nonneg
  have size : f.input.slots.size ≤ _ := hf.good.size
  refine ⟨?_,?_,?_,?_⟩
  · rw [e.proj _ hf.small]
    have k1 := P.s.T500_le_T400
    have k2 := P.s.ten_T400_le_inv_M
    have k3 : 0 ≤ 1 / (P.s.T : ℝ)^400 := by have := P.s.T_pow_pos 400; positivity
    rw [abs_le] at ir ei ⊢; constructor <;> linarith [ir.1, ir.2, ei.1, ei.2]
  · have k1 := P.s.T500_le_T400
    have k2 := P.s.ten_T400_le_inv_M
    have k3 : 0 ≤ 1 / (P.s.T : ℝ)^400 := by have := P.s.T_pow_pos 400; positivity
    rw [abs_le] at en ek ei kr ir ⊢
    constructor <;> linarith [en.1, en.2, ek.1, ek.2, ei.1, ei.2, kr.1, kr.2, ir.1, ir.2]
  · rw [e.minusK]
    · exact (k.kernel rfl).trans (by
      have ve := Shape.vol_eq_of_iso f.e
      have g := P.s.vol_G60_le v
      have k1 := P.s.T500_le_T400
      have k2 := P.s.ten_T400_le_inv_M
      have k3 : 0 ≤ 1 / (P.s.T : ℝ)^400 := by have := P.s.T_pow_pos 400; positivity
      rw [abs_le] at en
      unfold Scale.slack
      first | (rw [← ve]; linarith) | (rw [ve]; linarith) | linarith)
    · refine ⟨?_,hf.small.fits.prod (Cabinet.small_key hk).fits⟩
      change (f.input.slots.prod (.single (.key f.k))).size ≤ _
      rw [SlotList.size_prod,SlotList.size_single]
      exact (Nat.add_le_add_right size 1).trans P.s.M_add_one_le_M5_nat
  · rw [e.minusI]
    · exact (i.image rfl).trans (by
      have ve := Shape.vol_eq_of_iso f.e
      have g := P.s.vol_G60_le v
      have k1 := P.s.T500_le_T400
      have k2 := P.s.ten_T400_le_inv_M
      have k3 : 0 ≤ 1 / (P.s.T : ℝ)^400 := by have := P.s.T_pow_pos 400; positivity
      rw [abs_le] at ei
      unfold Scale.slack
      first | (rw [← ve]; linarith) | (rw [ve]; linarith) | linarith)
    · refine ⟨?_,(Cabinet.small_key hi).fits.prod hf.small.fits⟩
      rw [SlotList.size_prod]
      change (SlotList.single (.key f.i : P.C.tokens.Slot)).size + _ ≤ _
      rw [SlotList.size_single]
      have := P.s.M_add_one_le_M5_nat
      omega

theorem upper (c : Ctx P.C.tokens.Sym) (small : B.Small c.toSlotList)
    {r : c.I → ℝ} (h : ∀ i, |r i| ≤ 1) :
    p ⟨c, none, r, 0⟩ ≤ (∑ i, r i * p.rate (c.slot i)) + (P.s.M : ℝ)⁻¹ := by
  let a := s.mask.play.ctx c
  refine (e ⟨c,r,0⟩ small).le.trans ((x.sound.blank_bound a
    (n.ready.has small.fits (by
      have a : (c.toSlotList.size : ℝ) ≤ (P.s.M : ℝ)^5 := by exact_mod_cast small.size
      exact a.trans P.s.M5_le_T300)) r h).trans ?_)
  change ∑ i, (r i * wrate (s.mask.play.slot (c.slot i)) + werr (s.mask.play.slot (c.slot i))) ≤ _
  refine (sum_add_err (g := fun i => r i * p.rate (c.slot i)) (r := 1 / (P.s.T : ℝ)^400) ?_).trans
    (add_le_add le_rfl (by change (c.toSlotList.size : ℝ) * _ ≤ _; exact P.s.M5_T400_le_inv_M small.size))
  intro i
  have ha := e.rate_err n _ (small.fits i)
  have hb := h i
  have hc := n.ready.slot_err _ (small.fits i)
  have hd : |r i * wrate (s.mask.play.slot (c.slot i)) - r i * p.rate (c.slot i)| ≤
      1 / (P.s.T : ℝ)^500 := by
    rw [← mul_sub, abs_mul]
    calc |r i| * |wrate (s.mask.play.slot (c.slot i)) - p.rate (c.slot i)|
        ≤ 1 * (1 / (P.s.T : ℝ)^500) :=
          mul_le_mul hb (by rw [abs_sub_comm]; exact ha) (abs_nonneg _) zero_le_one
      _ = 1 / (P.s.T : ℝ)^500 := one_mul _
  have hk := P.s.two_T500_le_T400
  rw [abs_le] at hd
  linarith [hd.2]

end Aligned
end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Quote.Masking -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
open OAI.NumberTheory.RankCircuits.Flow

open Gems

variable {P : Palette} {E : P.Extra} {w : P.Wallet}

private theorem exact_play (μ : P.Mask) {Ω : Type} {R : Ports}
    (u : P.C.tokens.Slot) (d : ℝ) (f : Ω → P.C.tokens.Sym u) :
    Test.exact (P := R) d ((μ.play.alphabet u) ∘ f) = Test.exact d f := by
  cases u <;> rfl

theorem reveals_play (μ : P.Mask) (c : Ctx P.C.tokens.Sym) {R : Ports} (s : c.I → ℝ) :
    (μ.play.ctx c).reveals (P := R) s = c.reveals s :=
  Finset.sum_congr rfl (fun i _ => exact_play μ (c.slot i) (s i) (c.sym i))

def spread (w : P.Wallet) (ws : Warm P) (μ : P.Mask) : P.Table :=
  fun q => w.quotes ws μ q.v ⟨q.c,q.s,q.t⟩

namespace Sound

variable (hw : Sound E w) (ws : Warm P) (μ : P.Mask)
include hw

theorem quotes_cold (A) : w.quotes ws μ none A = w.cold (A.map μ.play) := by
  rw [quotes,back,(Block.nil_prod _).cost hw.invariant,hw.cost_nil,sub_zero]
  rfl

theorem spread_cold (c s t) :
    w.spread ws μ ⟨c,none,s,t⟩ = w.q ⟨μ.play.ctx c,none,s,t⟩ :=
  hw.quotes_cold ws μ ⟨c,s,t⟩

theorem spread_invariant : Db.Invariant (w.spread ws μ) where
  mono c v s s' t t' h := by
    let X : Tape (μ.play.ctx c) (P.K.ports v) := ⟨s,t⟩
    let Y : Tape (μ.play.ctx c) (P.K.ports v) := ⟨s',t'⟩
    have l : X.scene ≤ Y.scene := by
      unfold Tape.scene
      rw [reveals_play,reveals_play]
      exact h
    let b := (back ws v).tape
    exact sub_le_sub
      (hw.invariant.fare_mono (v := v) (Tape.prod_mono (x := b) le_rfl l)) le_rfl

  reindex r v s t := by
    unfold spread quotes
    apply congrArg (· - _)
    apply Block.Same.cost _ hw.invariant
    exact Block.Same.prod (.refl _) (Block.Same.of_eq (r.map _) (fun _ => rfl) rfl)

theorem spread_core (c : Ctx P.C.tokens.Sym)
    (has : ∀ v, w.Has ((back ws v).slots.prod ((μ.play.ctx c).toSlotList))) :
    Db.LocalCore (w.spread ws μ) c where
  zero v := sub_eq_zero.mpr (hw.noop v _ _ (has v))
  scale k hk s t := by
    rw [hw.spread_cold,hw.spread_cold]
    exact (hw.core _ (has none).right).scale k hk s t
  stitch := by
    intro v s u r t a b h
    rw [hw.spread_cold]

    let X : Tape (μ.play.ctx c) (P.K.ports v) := ⟨u,a⟩
    let Y : Tape (μ.play.ctx c) Clock.dry := ⟨r,b⟩
    let Z : Tape (μ.play.ctx c) (P.K.ports v) := ⟨s,t⟩
    have g : X.scene.Stitch Y.scene Z.scene := by
      unfold Tape.scene
      rw [reveals_play,reveals_play,reveals_play]
      exact h
    have e := (hw.core _ (has v)).merge (v := v)
      (Tape.prod_stitch (Tape.stitch_zero (back ws v).tape) g)
    rw [hw.zero_left none _ (has v)] at e
    exact (sub_le_sub e (le_refl (w.q.cost v (back ws v)))).trans_eq
      (sub_add_eq_add_sub ..).symm

end Sound
end OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Quote.Pre -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Seal
variable {s : Seal W B} {x : State W}

open scoped Classical

structure Pre (s : Seal W B) (x : State W) (p : P.Table) : Prop where
  aligned : s.Aligned x p
  blanket : P.Blanket p
  menu {m : P.Menu} : m.keys ⊆ B.tokens → Prices E m p

theorem pre_convex : Convex ℝ {p | s.Pre x p} := by
  apply Blend.convex
  intro m p q l r
  refine ⟨?_,l.blanket.blend m r.blanket,fun h => (l.menu h).blend m (r.menu h)⟩
  intro A h
  apply m.eq (l.aligned A h) (r.aligned A h) <;> ((try dsimp only [Joint.Adds,SlotList.total,Db.rebate,Coupon.ask,Db.proj,
      Db.minusK,Db.minusI,Db.diff,Db.rkey,Db.rate,Db.ent,Db.cost,Blend.of]); first | rfl | with_reducible_and_instances (repeat' first | apply Blend.const | apply Blend.val | apply Blend.add | apply Blend.mul | apply Blend.neg | apply Blend.total | intro))

theorem Pre.quote {p} (h : s.Pre x p) (n : s.Near x)
    (hot : ∀ j ∈ B.joints, j.v ≠ none → j.Adds p) :
    B.Quoted E p where
  blanket := h.blanket
  menu := h.menu
  cut := h.aligned.cut n
  joint := fun {j} m => if e : j.v = none then h.aligned.joint m e n else hot j m e

variable (s x)

def pre (ws : Warm P) : P.Table :=
  fun q => if B.Small q.c.toSlotList then x.w.spread ws s.mask q else 0

variable (ws : Warm P)

theorem apply_pre {c : Ctx P.C.tokens.Sym} (h : B.Small c.toSlotList) (v r t) :
    s.pre x ws ⟨c,v,r,t⟩ = x.w.spread ws s.mask ⟨c,v,r,t⟩ :=
  ite_eq_left h

theorem pre_cost (v) (A : P.Question v) (h : B.Small A.slots) :
    (s.pre x ws).cost v A = x.w.quotes ws s.mask v A :=
  s.apply_pre x ws (c := A.c) h _ _ _

theorem pre_align : s.Aligned x (s.pre x ws) :=
  fun A h => (s.pre_cost x ws none A h).trans (x.sound.quotes_cold ..)

theorem pre_invariant : Db.Invariant (s.pre x ws) where
  mono c v r r' t t' h := by
    dsimp only [pre]; split
    · exact (x.sound.spread_invariant ws s.mask).mono c v h
    · exact le_rfl
  reindex := by
    intro c d e v r t
    have g : B.Small c.toSlotList ↔ B.Small d.toSlotList :=
      ⟨fun h => h.sub e.bag.ge,fun h => h.sub e.bag.le⟩
    dsimp only [pre]
    simp only [g]
    split
    · exact (x.sound.spread_invariant ws s.mask).reindex e v r t
    · rfl

def Warming (x : State W) {v} (A : Block P.W.Sym (P.K.ports v)) : Prop :=
  A.slots.size ≤ P.s.T ^ 100 ∧ x.w.Rich ((P.s.T : ℝ)^300) A.slots

variable {s x ws}

namespace Near

variable (n : s.Near x)

include n

theorem warm_has {v A} (h : Warming x (v := v) A) {l} (g : B.Small l) :
    x.w.Has (A.slots.prod (l.map s.mask.play.slot)) := by
  refine (h.2.prod (n.ready.rich g.fits)).has ?_
  rw [SlotList.size_prod,SlotList.size_map]
  exact P.s.T100_M5 h.1 g.size

theorem warm_marginal {v A} (h : Warming x (v := v) A)
    (D : P.Question v) (g : B.Small D.slots) {d : ℝ} (hd : 0 ≤ d) (c : D.Clamp d) :
    |x.w.q.cost v (A.prod (D.map s.mask.play)) - x.w.q.cost v A| ≤
      d * (P.s.M : ℝ) ^ 20 :=
  (x.sound.marginal v _ _ (n.warm_has h g) hd (c.map _)).trans
    (mul_le_mul_of_nonneg_left ((n.ready.total_le g.fits).trans (P.s.size_M5_M20 g.size)) hd)

variable (warm : ∀ v, Warming x (v := v) (back ws v))
include warm

theorem blanket : P.Blanket (s.pre x ws) where
  toInvariant := s.pre_invariant ..
  fresh := (s.pre_align x ws).fresh n
  bound v A d hd c := by
    by_cases h : B.Small A.slots
    · rw [s.pre_cost x ws _ _ h]
      exact n.warm_marginal (warm v) A h hd c
    · have e : (s.pre x ws).cost v A = 0 :=
        ite_eq_right (show ¬ B.Small A.c.toSlotList from h)
      rw [e, abs_zero]; exact mul_nonneg hd (by positivity)

theorem supports (c : Ctx P.C.tokens.Sym) (h : B.Small c.toSlotList) :
    Db.Local (s.pre x ws) c (P.s.M : ℝ)⁻¹ := by
  have t := x.sound.spread_core ws s.mask c (fun v => n.warm_has (warm v) h)
  exact {
    zero v := by rw [s.apply_pre x ws h]; exact t.zero v
    stitch g := by simp only [s.apply_pre x ws h]; exact t.stitch g
    scale k hk r a := by simp only [s.apply_pre x ws h]; exact t.scale k hk r a
    upper := (s.pre_align x ws).upper n c h }

theorem prices {m : P.Menu} (inc : m.keys ⊆ B.tokens) :
    Prices E m (s.pre x ws) where
  supports c h := n.supports warm c (Cabinet.small_of_menu inc h)
  cap t h := (s.pre_align x ws).cap n (.inl (inc h))
  abs_self t h := (s.pre_align x ws).diag n (.inl (inc h))
  extra := subset_convexHull ℝ _ <|
    x.sound.honors m s.mask ws _ x.ink
      (fun v => by
        change (((back ws (some v)).slots.size) : ℝ) ≤ _
        exact (by exact_mod_cast (warm (some v)).1 : (((back ws (some v)).slots.size) : ℝ) ≤ (P.s.T : ℝ)^100).trans
          (P.s.T_pow_le_H (by norm_num)))
      (fun v _ h => n.warm_has (warm v) (Cabinet.small_of_menu inc h))
      (fun v A h => s.pre_cost x ws v A (Cabinet.small_of_menu inc h))

omit warm in

theorem pre (hw : ∀ v, Warming x (v := some v) (ws v)) :
    s.Pre x (s.pre x ws) := by
  have h : ∀ v, Warming x (v := v) (back ws v)
    | none => ⟨by rw [back]; simp only [Block.slots_nil,SlotList.size_nil,Bundle.slots_eq,Bundle.l_nil,SlotList.size_map,Nat.zero_le], x.w.rich_nil _⟩
    | some v => hw v
  exact ⟨s.pre_align x ws, n.blanket h, n.prices h⟩

end Near
end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Quote.Window -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book} {v : Option P.K.V}

namespace Book

abbrev Gen (B : P.Book) (v : Option P.K.V) := ↥(B.atoms v)

theorem gen_card (B : P.Book) (v : Option P.K.V) : Fintype.card (B.Gen v) ≤ P.s.M^3 :=
  (Fintype.card_coe _).trans_le (B.atoms_card v)

def scene (b : Multiset (B.Gen v)) : P.Question v :=
  Block.pi fun i => ((SlotList.ofBag b).slot i).val

def pile : Multiset (B.Gen v) →+ Pile P.C.tokens.Sym (P.K.ports v) where
  toFun b := (b.map fun a => a.val.pile).sum
  map_zero' := by simp
  map_add' := by simp

theorem scene_pile (b : Multiset (B.Gen v)) :
    (scene b).pile = pile b := by
  rw [scene,Block.pi_pile]
  exact ((SlotList.ofBag b).total_bag (·.val.pile)).trans
    (congrArg pile (SlotList.bag_ofBag b))

@[simp] theorem pile_singleton (a : B.Gen v) : pile {a} = a.val.pile := by
  show (Multiset.map (fun a : B.Gen v => Block.pile a.val) {a}).sum = _
  rw [Multiset.map_singleton, Multiset.sum_singleton]

theorem pile_bag (l : SlotList (B.Gen v)) :
    pile l.bag = (Block.pi fun i => (l.slot i).val).pile := by
  rw [Block.pi_pile]; exact (l.total_bag (·.val.pile)).symm

theorem scene_fits (b : Multiset (B.Gen v)) :
    B.Fits (scene b).slots :=
  B.pi_fits fun _ => Subtype.property _

theorem scene_size (b : Multiset (B.Gen v)) :
    (scene b).slots.size ≤ b.card * P.s.M^5 := by
  let l := SlotList.ofBag b
  have e : b.card = Fintype.card l.I :=
    (congrArg Multiset.card (SlotList.bag_ofBag b)).symm.trans l.card_bag
  rw [e]; exact B.pi_size fun _ => Subtype.property _

end Book

namespace Seal

variable (s : Seal W B) (x : State W)

def raw (A : P.Question v) := x.w.q.cost v (A.map s.mask.play)

def heat (b : Multiset (B.Gen v)) := (Book.scene b).map s.mask.play

def fare (b : Multiset (B.Gen v)) := s.raw x (Book.scene b)

theorem raw_congr {A D : P.Question v} (h : A.Same D) : s.raw x A = s.raw x D :=
  (h.map _).cost x.sound.invariant

theorem raw_nil : s.raw x (v := v) .nil = 0 :=
  ((Block.map_nil _).cost x.sound.invariant).trans (x.sound.cost_nil v)

theorem fare_eq {b : Multiset (B.Gen v)} {A : P.Question v} (h : Book.pile b = A.pile) :
    s.fare x b = s.raw x A :=
  s.raw_congr x (Block.pile_eq.mp ((Book.scene_pile b).trans h))

theorem fare_zero : s.fare x (v := v) 0 = 0 :=
  (s.fare_eq x (A := .nil) (by simp)).trans (s.raw_nil x)

theorem fare_add (a : Multiset (B.Gen v)) {b : Multiset (B.Gen v)} {A : P.Question v}
    (h : Book.pile b = A.pile) :
    s.fare x (a+b) = x.w.q.cost v ((s.heat a).prod (A.map s.mask.play)) :=
  (s.fare_eq x (A := (Book.scene a).prod A) (by rw [map_add,h,Block.prod_pile,Book.scene_pile])).trans
    ((Block.map_prod ..).cost x.sound.invariant)

variable {s x}

theorem Near.heat (n : s.Near x) {b : Multiset (B.Gen v)} (h : b.card ≤ P.s.T^60) :
    Warming x (v := v) (s.heat b) :=
  ⟨(Book.scene_size b).trans (P.s.card_M5_T100 h),n.ready.rich (Book.scene_fits b)⟩

theorem Near.fare_lip (n : s.Near x) (b : Multiset (B.Gen v)) (i : B.Gen v)
    (h : b.card ≤ P.s.T^60) :
    |s.fare x (b + {i}) - s.fare x b| ≤ (P.s.M : ℝ)^24 := by
  rw [s.fare_add x b (Book.pile_singleton i)]
  have t := B.atom i.property
  exact (n.warm_marginal (n.heat h) i.val t.toSmall (Nat.cast_nonneg _) t.clamp).trans P.s.M_mul_M20

end Seal

structure Ray (B : P.Book) where
  row (v : Option P.K.V) : SlotList (B.Gen v)
  size (v : Option P.K.V) : (row v).size ≤ 2 * P.s.T
  k : ℕ
  lo : P.s.T^12 ≤ k
  hi : k ≤ P.s.T^30

namespace Seal.Near

variable {s : Seal W B} {x : State W}
variable (n : s.Near x) (r : Ray B)

include n

def window (v : Option P.K.V) : Window P (B.Gen v) where
  cost := s.fare x
  zero := s.fare_zero x
  lip := n.fare_lip
  card := B.gen_card v
  ray := (r.row v).bag
  size := ((r.row v).card_bag).trans_le (r.size v)
  k := r.k
  lo := r.lo
  hi := r.hi

end Seal.Near
end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Quote.Heat -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Seal
variable {s : Seal W B} {x : State W}

open scoped BigOperators Classical

namespace Near

variable (n : s.Near x) (r : Ray B)

abbrev Dice := ∀ v, (n.window r (some v)).Spin

def ws (t : n.Dice r) : Warm P :=
  fun v => s.heat ((n.window r (some v)).back (t v))

def hot : P.Table := 𝔼 t, s.pre x (n.ws r t)

theorem hot_pre : s.Pre x (n.hot r) :=
  expect_mem (s := {p | s.Pre x p}) pre_convex (fun t => n.pre (fun v =>
    n.heat (((n.window r (some v)).back_bound (t v)).trans (P.s.pow_mono_nat (by norm_num)))))

theorem hot_marg {v} (hv : v ≠ none)
    (b : Multiset (B.Gen v)) {A : P.Question v}
    (h : Book.pile b = A.pile) (g : B.Small A.slots) :
    (n.hot r).cost v A = (n.window r v).marg b := by
  obtain _|v := v; · contradiction
  simp only [Db.cost,hot,Finset.expect_apply,Window.marg]
  refine Eq.trans ?_ (expect_coord (X := fun u => (n.window r (some u)).Spin) v (fun _ => _))
  refine Finset.expect_congr rfl (fun t _ => (s.pre_cost x (n.ws r t) _ A g).trans ?_)
  exact congrArg (· - _) (s.fare_add x ((n.window r (some v)).back (t v)) h).symm

theorem hot_gen {v} (hv : v ≠ none) (i : B.Gen v) :
    (n.hot r).cost v i.val = (n.window r v).marg {i} :=
  n.hot_marg r hv _ (Book.pile_singleton i) (B.atom i.property).toSmall

theorem hot_total {v} (hv : v ≠ none) (l : SlotList (B.Gen v)) :
    l.total (fun i => (n.hot r).cost v i.val) =
      (l.bag.map fun i => (n.window r v).marg {i}).sum :=
  (SlotList.total_congr (g := fun i => (n.window r v).marg {i})
    (fun _ => n.hot_gen r hv _)).trans (l.total_bag _)

theorem hot_add {v} (hv : v ≠ none) (l : SlotList (B.Gen v))
    (size : l.size ≤ 2 * P.s.T)
    (sm : B.Small (Block.pi fun i => (l.slot i).val).slots) :
    |(n.hot r).cost v (Block.pi fun i => (l.slot i).val) -
      l.total (fun i => (n.hot r).cost v i.val)| ≤ (P.s.M : ℝ)⁻¹ := by
  rw [n.hot_marg r hv _ (Book.pile_bag l) sm,n.hot_total r hv]
  exact ((n.window r v).additive (l.card_bag.trans_le size)).trans P.s.two_T3_le_inv_M

theorem hot_quote : B.Quoted E (n.hot r) :=
  (n.hot_pre r).quote n (fun j h hv => n.hot_add r hv
    (.ofFamily fun i => ⟨j.list.slot i,B.joint_atom h i⟩)
    (j.size.trans (by have := P.s.two_M_le_T_nat; omega))
    (B.small h))

end Near

theorem Aligned.fare {p} (e : s.Aligned x p) (n : s.Near x)
    (b : Multiset (B.Gen none)) (size : b.card ≤ P.s.T ^ 150) :
    |s.fare x b - (b.map fun i => p.cost none i.val).sum| ≤ 1 / (P.s.T : ℝ)^400 := by
  obtain ⟨l,rfl⟩ := SlotList.bag_onto b
  rw [s.fare_eq x (Book.pile_bag l), ← l.total_bag, SlotList.total_congr
    (g := fun i => x.value s.mask i.val)
    (f := fun i => p.cost none i.val)
    (fun j => e _ (B.atom (l.slot j).property).toSmall)]
  exact n.atoms (fun j => (l.slot j).property) (l.card_bag.symm.trans_le size)

namespace Near
variable (n : s.Near x) (r : Ray B)

theorem hot_batch (v) :
    |r.k * (r.row v).total (fun i => (n.hot r).cost v i.val) -
      s.fare x (r.k • (r.row v).bag)| ≤ r.k / (P.s.T : ℝ)^2 := by
  by_cases hv : v = none
  · subst v
    have h := (n.hot_pre r).aligned.fare n (r.k • (r.row none).bag)
      (by rw [Multiset.card_nsmul,SlotList.card_bag]
          calc r.k * (r.row none).size ≤ P.s.T^30 * (2 * P.s.T) := Nat.mul_le_mul r.hi (r.size none)
            _ = 2 * P.s.T^31 := by ring
            _ ≤ P.s.T^150 := P.s.two_pow_le_nat (by norm_num))
    rw [Multiset.map_nsmul,Multiset.sum_nsmul,← SlotList.total_bag,nsmul_eq_mul] at h
    rw [abs_sub_comm]
    exact h.trans (P.s.T400_le_k r.lo)
  · rw [n.hot_total r hv]
    exact (n.window r v).batch

end Near
end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Scale
variable (s : Scale)

theorem market_small {n : ℕ} (h : n ≤ s.M^5) : (n:ℝ) ≤ (s.T:ℝ)^300 :=
  (Nat.cast_le.mpr (h.trans s.M5_le_T_nat)).trans (s.T_le_pow (by decide))

theorem market_count {n : ℕ} (h : n ≤ 2 * s.T) :
    (n:ℝ) * (1 / (s.T:ℝ)^300) ≤ 1 / (s.T:ℝ)^200 := by
  have a : (n:ℝ) ≤ (s.T:ℝ)^100 := by
    exact_mod_cast h.trans (by simpa using s.two_pow_le_nat (by decide : 1 < 100))
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (s.T_pow_pos _) (s.T_pow_pos _), one_mul]
  exact (mul_le_mul_of_nonneg_right a (s.T_pow_pos _).le).trans_eq (pow_add _ 100 200).symm

theorem market_err :
    25 * s.L * (1 / (s.T:ℝ)^400) ≤ 1 / (s.T:ℝ)^300 := by
  have a : 25 * s.L ≤ (s.T:ℝ)^100 := by
    refine (mul_le_mul_of_nonneg_left s.L_M (by norm_num : (0:ℝ) ≤ 25)).trans ?_
    have q := s.mul_small_pow (by decide : 1 < 2) (by norm_num : (25:ℝ) ≤ 1000000)
    rw [pow_one] at q
    exact (q.trans (s.M_pow_T (by decide))).trans (s.T_le_pow (by decide))
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (s.T_pow_pos _) (s.T_pow_pos _), one_mul]
  exact (mul_le_mul_of_nonneg_right a (s.T_pow_pos _).le).trans_eq (pow_add _ 100 300).symm

theorem market_margin {b : ℝ} (h : 1 ≤ b) :
    (s.T:ℝ)⁻¹ + 2 * (1 / (s.T:ℝ)^200) ≤ b / (s.G:ℝ)^2 / 2 := by
  have a : 6 * (s.G:ℝ)^2 ≤ s.T :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s.G_real.le s.G_M 2)
      (by norm_num : (0:ℝ) ≤ 6)).trans ((s.mul_small_pow (by decide : 2 < 3)
        (by norm_num)).trans (s.M_pow_T (by decide)))
  have up := one_div_le_one_div_of_le s.T_pos (s.T_le_pow (by decide : (200:ℕ) ≠ 0))
  rw [← one_div]
  refine (show 1 / (s.T:ℝ) + 2 * (1 / (s.T:ℝ)^200) ≤ 3 / s.T by
    linarith only [up,show 3 / (s.T:ℝ) = 3 * (1 / s.T) by ring]).trans ?_
  rw [div_div, div_le_div_iff₀ s.T_pos (by have := s.G_real; positivity)]
  nlinarith only [a,mul_le_mul_of_nonneg_right h s.T_pos.le]

theorem market_weight (k : ℕ) :
    (s.l:ℝ) * (2*k / (s.T:ℝ)^2) ≤ k / (s.T:ℝ) := by
  have e : 2 * (s.l:ℝ) ≤ s.T :=
    (mul_le_mul_of_nonneg_left s.l_M (by norm_num)).trans (by exact_mod_cast s.two_M_le_T_nat)
  rw [← mul_div_assoc, div_le_div_iff₀ (s.T_pow_pos _) s.T_pos]
  convert mul_le_mul_of_nonneg_right e (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) s.T_pos.le) using 1 <;> ring

end OAI.NumberTheory.EllipticRank.Inv.Scale
end

/- OAI.NumberTheory.EllipticRank.Inv.Route.Deficit -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

variable (P)

def credit : P.Heights :=
  fun t =>
    let a := (P.s.G : ℝ)^3 * t.shape.vol
    match t.view with
    | .inl k => min a (P.cost (.key k))
    | .inr _ => a

theorem cap : P.Cap P.credit where
  nn t := by
    have nn : 0 ≤ (P.s.G : ℝ)^3 * t.shape.vol := mul_nonneg (by positivity) t.shape.vol_nonneg
    dsimp only [credit]
    split
    · exact le_min nn (P.cost_nn _)
    · exact nn
  le t := by
    dsimp only [credit]
    split
    · exact min_le_left ..
    · exact le_rfl
  offer _ := min_le_right ..

variable {P}

theorem credit_cases (t : P.C.Tok) :
    P.credit t = (P.s.G : ℝ)^3 * t.shape.vol ∨
    ∃ k, t = .seed k ∧ P.credit t = P.cost (.key k) := by
  induction t using Catalog.Tok.induction with
  | child => exact .inl rfl
  | seed k =>
    dsimp [credit]
    rcases min_choice ((P.s.G : ℝ)^3 * (Catalog.Tok.seed k).shape.vol) (P.cost (.key k)) with e|e
    · exact .inl e
    · exact .inr ⟨_,rfl,e⟩

theorem dot_credit (a : P.Cargo) :
    dot P.credit a ≤ (P.s.G : ℝ)^3 * volume a := by
  rw [volume,← dot_mul]
  exact dot_le fun _ _ => P.cap.le _

open scoped Classical

private theorem cover (a b : P.Cargo) :
    ∃ h, P.Cap h ∧ dot P.credit (a-b) = dot h a - dot h b := by
  let h t := if t ∈ a-b then P.credit t else 0
  have le t : h t ≤ P.credit t := by unfold h; split; exact le_rfl; exact P.cap.nn _
  refine ⟨h,⟨?_,fun t => (le t).trans (P.cap.le _),
    fun k => (le _).trans (P.cap.offer k)⟩,?_⟩
  · intro t; unfold h; split; exact P.cap.nn _; exact le_rfl
  have x : dot h (a-b) = dot P.credit (a-b) := dot_congr (fun _ m => ite_eq_left m)
  have y : dot h (b-a) = 0 :=
    (dot_congr (g := fun _ => 0) (fun _ m => ite_eq_right (fun n =>
      lt_asymm (Multiset.mem_sub.mp m) (Multiset.mem_sub.mp n)))).trans
      (by rw [dot_const,smul_zero])
  have e : a - b + b = b - a + a := by
    ext
    rw [Multiset.count_add,Multiset.count_add,Multiset.count_sub,Multiset.count_sub]
    omega
  rw [eq_sub_iff_add_eq,← x,← map_add,e,map_add,y,zero_add]

namespace Book.Play

variable {B : P.Book} (r : B.Play)

def out : P.Cargo :=
  P.s.l • r.unload false + (P.s.l - 1) • r.unload true

def deficit : P.Cargo := P.s.l • r.demand - r.out

theorem covered : P.s.l • r.demand ≤ r.deficit + r.out :=
  le_tsub_add

theorem deficit_le : r.deficit ≤ P.s.l • r.demand :=
  tsub_le_self

def burden := dot P.credit r.deficit / P.s.l

theorem deficit_price :
    dot P.credit r.deficit = P.s.l * r.burden := by
  have hl := zero_lt_one.trans_le P.s.l_one
  unfold burden
  field_simp

theorem priced : ∃ h, P.Cap h ∧ r.debts h = r.burden := by
  obtain ⟨h,hc,e⟩ := cover (P.s.l • r.demand) r.out
  refine ⟨h,hc,?_⟩
  rw [r.debts_eq,burden,deficit,e,out]
  simp only [map_add,map_nsmul,nsmul_eq_mul,Nat.cast_sub (Nat.one_le_cast.mp P.s.l_one),Nat.cast_one]
  have hl := zero_lt_one.trans_le P.s.l_one
  unfold Scale.disc
  field_simp
  <;> ring

theorem burden_nn : 0 ≤ r.burden :=
  div_nonneg (dot_nn (fun _ _ => P.cap.nn _)) (Nat.cast_nonneg _)

end Book.Play
end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Execute.Proceeds -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

def Wallet.face (w : P.Wallet) (d : Coupon P.C P.roll) (a : Bundle P.W d.src) :=
  (P.s.L * (wr a - we a) - 2 * P.s.L * d.ask P.supply w.q a - d.S) / (1 + P.s.disc)

namespace Book.Sale
variable (j : B.Sale)

theorem small : B.Small j.x.slots :=
  ⟨j.good.1.trans (le_self_pow₀ P.s.M_pos (by decide)),Cabinet.fits_of_lot (B.input j.mem)⟩

theorem small_ask : B.Small (j.x.slots.prod (j.d.noise.slots.map P.C.offer.slot)) := by
  refine ⟨?_,j.small.fits.prod (B.fits_fresh _)⟩
  simp only [Bundle.slots_eq,SlotList.size_prod,SlotList.size_map]
  exact (Nat.add_le_add j.good.1 (P.noise_le j.accept)).trans P.s.M_add_M_le_M5

end Book.Sale

namespace Seal

def sale (s : Seal W B) (x : State W) (j : B.Sale) :=
  x.w.face j.d (s.mask.portfolio j.x)

def proceeds (s : Seal W B) (r : B.Play) (x : State W) := r.sale.total (s.sale x)

variable {s : Seal W B} {p : P.Table} {x y : State W}

theorem Near.we_small (n : s.Near x) {α} (a : Bundle P.C.tokens α) (h : B.Small a.slots) :
    we (s.mask.portfolio a) ≤ 1 / (P.s.T : ℝ)^400 :=
  (n.ready.total_err h.fits).trans (P.s.M5_T500 h.size)

set_option maxRecDepth 65536 in
theorem Aligned.sale (e : s.Aligned x p) (n : s.Near x) (j : B.Sale) :
    j.trade.payoff p ≤ s.sale x j + 1 / (P.s.T : ℝ)^300 := by
  unfold Seal.sale Wallet.face
  change (P.s.L * j.x.l.total p.rkey -
    2 * P.s.L * j.d.ask P.C.offer p j.x - j.d.S) / (1+P.s.disc) ≤ _
  rw [e.ask _ _ j.small_ask]
  have a := (abs_le.mp (e.wr_err n _ j.small)).2
  have g := mul_le_mul_of_nonneg_left (add_le_add a (n.we_small _ j.small)) P.s.L_pos.le
  have den : 0 < 1 + P.s.disc := add_pos_of_pos_of_nonneg zero_lt_one P.s.disc_nn
  have u := mul_nonneg P.s.L_pos.le (div_nonneg zero_le_one (P.s.T_pow_pos 400).le)
  have d := mul_nonneg P.s.disc_nn (div_nonneg zero_le_one (P.s.T_pow_pos 300).le)
  rw [div_le_iff₀ den, add_mul, div_mul_cancel₀ _ den.ne']
  linarith only [P.s.market_err,g,u,d]

theorem Aligned.proceeds (e : s.Aligned x p) (n : s.Near x) (r : B.Play) :
    r.sale.total (fun j => j.trade.payoff p) ≤ s.proceeds r x + 1 / (P.s.T : ℝ)^200 :=
  (sum_add_err (fun i => e.sale n (r.sale.slot i))).trans
    (add_le_add le_rfl (P.s.market_count r.sale_size))

theorem Near.sale_mono (n : s.Near x) (g : x.w.Gap 0 y.w) (j : B.Sale) :
    s.sale x j ≤ s.sale y j := by
  let a := s.mask.portfolio j.x
  have le : j.d.ask P.supply y.w.q a ≤ j.d.ask P.supply x.w.q a := by
    rw [Coupon.ask_eq,Coupon.ask_eq]
    refine Finset.expect_le_expect (fun _ _ => (g.zero_preserves ((P.s.T : ℝ)^300)).cold ?_ ?_)
    · rw [Coupon.slots_saw]
      exact (n.ready.rich j.small.fits).prod (x.w.rich_supply _ _)
    · rw [Coupon.slots_saw]
      have sz : (a.slots.prod (j.d.noise.slots.map P.supply.slot)).size ≤ P.s.M^5 :=
        j.small_ask.size
      exact P.s.market_small sz
  unfold Seal.sale Wallet.face
  exact div_le_div_of_nonneg_right (sub_le_sub (sub_le_sub le_rfl
    (mul_le_mul_of_nonneg_left le (mul_nonneg (by norm_num) P.s.L_pos.le))) le_rfl) (add_nonneg zero_le_one P.s.disc_nn)

theorem Near.proceeds_mono (n : s.Near x) (g : x.w.Gap 0 y.w) (r : B.Play) :
    s.proceeds r x ≤ s.proceeds r y :=
  Finset.sum_le_sum fun _ _ => n.sale_mono g _

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Execute.Resets -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Seal
variable {s : Seal W B} {x : State W}

variable {α : Shape P.g}

def charge (s : Seal W B) (a b : Bundle P.C.tokens α) :=
  s.base.w.delta (s.mask.portfolio a) (s.mask.portfolio b)

def jobFee (s : Seal W B) {fast} : B.Job fast → ℝ
  | .reset a b _ => s.charge a b
  | .split .. => 0

def resets (s : Seal W B) (r : B.Play) := (r.job false).total s.jobFee

variable {a b : Bundle P.C.tokens α} {ha : P.GoodLot a.l} {hb : P.GoodLot b.l}

theorem value_diff (s : Seal W B) (x : State W) (a b : Bundle P.C.tokens α) :
    x.value s.mask (a.diff b) = x.w.q.diff (s.mask.portfolio a) (s.mask.portfolio b) :=
  x.sound.cold_same (s.mask.map_diff ..)

set_option maxRecDepth 65536 in
theorem Near.charge (n : s.Near x) (h : Trade.reset a b ha hb ∈ B.trades) :
    |x.w.delta (s.mask.portfolio a) (s.mask.portfolio b) - s.charge a b| ≤
      1 / (P.s.T : ℝ)^400 := by
  have atom : (a.diff b) ∈ B.atoms none := B.trade_atom h none
  unfold Seal.charge delta
  simp only [← value_diff]
  rw [abs_le]
  have u : (2:ℝ) ≤ (P.s.T:ℝ)^150 :=
    ((by norm_num : (2:ℝ) ≤ 1000000).trans P.s.T_big).trans (P.s.T_le_pow (by decide))
  have d := (mul_le_mul_of_nonneg_right u (inv_nonneg.mpr P.s.F_pos.le)).trans P.s.T150_div_F
  constructor <;> linarith only [n.value_le atom s.near_base,s.near_base.value_le atom n,d]

theorem charge_nn (s : Seal W B) (h : B.Small (a.slots.prod b.slots)) :
    0 ≤ s.charge a b := by
  apply s.base.sound.delta_nn
  exact (s.near_base.ready.has h.fits (P.s.market_small h.size)).of_bag (by simp only [Bundle.slots_eq,Mask.l_portfolio,SlotList.bag_prod,SlotList.map_prod,SlotList.map_map,SlotList.bag_map,Mask.slot_key])

theorem jobFee_nn (s : Seal W B) {fast} (j : B.Job fast) : 0 ≤ s.jobFee j := by
  cases j with
  | reset _ _ h => exact s.charge_nn (B.small_reset h)
  | split => exact le_refl _

@[simp] theorem jobFee_fast (s : Seal W B) (j : B.Job true) : s.jobFee j = 0 := by cases j; rfl

theorem resets_nn (s : Seal W B) (r : B.Play) : 0 ≤ s.resets r :=
  Finset.sum_nonneg fun _ _ => s.jobFee_nn _

variable {p : P.Table}

set_option maxRecDepth 65536 in
theorem Aligned.slow (e : s.Aligned x p) (n : s.Near x) (j : B.Job false) :
    j.trade.payoff p ≤ -P.s.L * s.jobFee j + 1 / (P.s.T : ℝ)^300 := by
  cases j with
  | reset a b h =>
    have g := B.small_reset h
    have ga := g.sub (m := a.slots) (by rw [SlotList.bag_prod]; exact le_self_add)
    have gb := g.sub (m := b.slots) (by rw [SlotList.bag_prod]; exact le_add_self)
    change -P.s.L * (2 * p.diff a b - a.l.total p.rkey - b.l.total p.rkey) ≤
      -P.s.L * s.charge a b + _
    rw [e.diff a b g]
    have h₁ := (abs_le.mp (e.wr_err n _ ga)).2
    have h₂ := (abs_le.mp (e.wr_err n _ gb)).2
    have h₃ := (abs_le.mp (n.charge h)).1
    unfold delta at h₃
    have bound := sub_nonneg.mpr (add_le_add (add_le_add h₁ h₂)
      (mul_le_mul_of_nonneg_left (add_le_add (n.we_small _ ga) (n.we_small _ gb))
        (by norm_num : (0:ℝ) ≤ 10)))
    have u := div_nonneg zero_le_one (P.s.T_pow_pos 400).le
    have hh := mul_nonneg P.s.L_pos.le (add_nonneg bound (sub_nonneg.mpr h₃))
    linarith only [hh,P.s.market_err,mul_nonneg P.s.L_pos.le u]
  | split =>
    change 0 ≤ -P.s.L * 0 + _
    simp

theorem Aligned.resets (e : s.Aligned x p) (n : s.Near x) (r : B.Play) :
    (r.job false).total (fun j => j.trade.payoff p) ≤
      -P.s.L * s.resets r + 1 / (P.s.T : ℝ)^200 := by
  unfold Seal.resets SlotList.total
  rw [Finset.mul_sum]
  exact (sum_add_err (fun i => e.slow n ((r.job false).slot i))).trans
    (add_le_add le_rfl (P.s.market_count (r.job_size false)))

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Execute.Target -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Book

def Job.ask (v) (j : B.Job true) : B.Gen v :=
  ⟨_,B.trade_atom j.tx.property v⟩

namespace Play

variable (r : B.Play)

def row (v) := (r.job true).map (Job.ask v)

def quoteRow (p : P.Table) (v) := (r.row v).total (fun i => p.cost v i.val)

def fast (p : P.Table) := (r.job true).total (fun j => j.trade.payoff p)

theorem fast_eq (p : P.Table) :
    r.fast p = ∑ v, P.K.wt v * (r.quoteRow p none - r.quoteRow p (some v)) := by
  simp only [quoteRow,row,SlotList.total_map]
  simp only [SlotList.total,← Finset.sum_sub_distrib,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  cases (r.job true).slot i; rfl

end Play
end Book

namespace Seal

def target (s : Seal W B) (r : B.Play) (x : State W) :=
  r.burden + (r.bulk / (P.s.G : ℝ)^2) / 2 + P.s.L * s.resets r - s.proceeds r x

variable {s : Seal W B} {r : B.Play} {x y : State W}

theorem Near.target_anti (n : s.Near x) (g : x.w.Gap 0 y.w) (r : B.Play) :
    s.target r y ≤ s.target r x :=
  sub_le_sub le_rfl (n.proceeds_mono g r)

theorem Aligned.target {p} (e : s.Aligned x p) (n : s.Near x)
    (q : B.Quoted E p) (t : r.Threat E) :
    s.target r x + (P.s.T : ℝ)⁻¹ ≤ r.fast p := by
  obtain ⟨h,c,g⟩ := r.priced
  have w := t p h q c
  rw [g,Book.Play.earnings,r.breakdown] at w
  unfold Seal.target Book.Play.fast
  linarith only [w,e.resets n r,e.proceeds n r,P.s.market_margin r.bulk_one]

theorem Near.target_batch (n : s.Near x) (t : r.Threat E)
    {k : ℕ} (lo : P.s.T^12 ≤ k) (hi : k ≤ P.s.T^30) {K I : Shape P.g}
    (b : Bundle P.W (K.prod I))
    (fare : ∀ v, x.w.q.cost v (b.proj 0 P.s.B) = s.fare x (k • (r.row v).bag)) :
    k * s.target r x ≤ x.w.q.rebate P.s.B b := by
  let ray : Ray B := ⟨r.row,fun _ => r.job_size true,k,lo,hi⟩
  let p := n.hot ray
  have h (v) : |k * r.quoteRow p v - x.w.q.cost v (b.proj 0 P.s.B)| ≤
      k / (P.s.T : ℝ)^2 := by rw [fare]; exact n.hot_batch ray v
  have g : s.target r x + (P.s.T : ℝ)⁻¹ ≤ r.fast p :=
    (n.hot_pre ray).aligned.target n (n.hot_quote ray) t
  suffices f : |k * r.fast p - x.w.q.rebate P.s.B b| ≤ k / (P.s.T : ℝ) by
    rw [div_eq_mul_inv] at f
    linarith only [(abs_le.mp f).2,mul_le_mul_of_nonneg_left g (Nat.cast_nonneg k)]

  rw [r.fast_eq,Db.rebate,Finset.mul_sum,← Finset.sum_sub_distrib]
  simp only [mul_left_comm (k : ℝ) (P.K.wt _),← mul_sub]
  exact (weighted_bound (r := 2*k / (P.s.T : ℝ)^2) (by positivity)
    (fun v => by
      have h₁ := abs_le.mp (h none)
      have h₂ := abs_le.mp (h (some v))
      rw [abs_le, mul_div_assoc]
      constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2])).trans (P.s.market_weight k)

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Scale
variable (s : Scale)

theorem route_l : s.l ≤ s.G := Nat.cast_le.mp (s.l_L.trans s.L_G)
theorem route_l1 : 1 ≤ s.l := Nat.one_le_cast.mp s.l_one
theorem route_G : 2 ≤ s.G := (by decide : 2 ≤ 1000000).trans s.G_lower
theorem route_G1 : 1 ≤ s.G := (by decide : 1 ≤ 2).trans s.route_G

theorem route_l2 : 2 * s.l ≤ s.G := by
  have h : (2:ℝ) ≤ s.l := by
    exact_mod_cast (show 2 ≤ s.l from (by decide : 2 ≤ 1000000).trans s.l_lower)
  have k : (2:ℝ) * s.l ≤ s.G := calc
    _ ≤ (s.l:ℝ) * s.l := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
    _ = (s.l:ℝ)^2 := (sq _).symm
    _ ≤ s.L := (pow_le_pow_right₀ s.l_one (by decide : (2 : ℕ) ≤ 32)).trans s.l_le
    _ ≤ _ := s.L_G
  exact_mod_cast k

theorem route_Gpow {j : ℕ} (hj : j ≤ 64) : s.G^j ≤ s.M := by
  have k := (pow_le_pow_right₀ s.G_one hj).trans s.G_le
  exact_mod_cast k

theorem route_lT : s.l ≤ s.T := Nat.cast_le.mp (s.l_M.trans s.M_T)

theorem route_sum {i k : ℕ} (hi : i ≤ s.G^9) (hk : k ≤ s.l^2) :
    i + k ≤ s.G^10 := by
  have ku := hk.trans ((Nat.pow_le_pow_left s.route_l 2).trans
    (Nat.pow_le_pow_right s.route_G1 (by decide : 2 ≤ 9)))
  calc
    _ ≤ 2 * s.G^9 := by omega
    _ ≤ s.G * s.G^9 := Nat.mul_le_mul_right _ s.route_G
    _ = _ := (pow_succ' s.G 9).symm

theorem route_geo {v : ℝ} (hv : 0 ≤ v) {i j : ℕ} (h : i ≤ j) :
    v / (s.G:ℝ)^j ≤ v / (s.G:ℝ)^i :=
  div_le_div_of_nonneg_left hv (pow_pos s.G_real _) (pow_le_pow_right₀ s.G_one h)

end OAI.NumberTheory.EllipticRank.Inv.Scale
end

/- OAI.NumberTheory.EllipticRank.Inv.Route.Route -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

namespace Book.Play
variable {B : P.Book} {r : B.Play}

abbrev stride (P : Palette) := P.s.T^12 * P.s.l

variable (r)

inductive Route (a : P.Cargo) : P.Cargo → ℕ → ℕ → ℕ → Prop
  | nil : Route a a 0 0 0
  | step {s f i} (fast : Bool) (k : ℕ)
      (pos : 0 < k)
      (slow : fast = false → k = 1)
      (carry : P.Cargo)
      (prev : Route a (carry + (k * (stride P)) • r.load fast) s f i) :
      Route a (carry + (k * (stride P)) • r.unload fast)
        (s + (if fast then 0 else 1))
        (f + (if fast then k else 0))
        (i + (if fast then 1 else 0))

def Can (a b : P.Cargo) (s f i : ℕ) : Prop := ∃ c, b ≤ c ∧ r.Route a c s f i

variable {r}
variable {a b c : P.Cargo} {s f i s' f' i' : ℕ}

theorem Route.trans (p : r.Route a b s f i) (q : r.Route b c s' f' i') :
    r.Route a c (s+s') (f+f') (i+i') := by
  induction q with
  | nil => exact p
  | step fast k pos slow carry _ ih =>
    simpa only [add_assoc] using Route.step fast k pos slow carry ih

theorem Route.carry (p : r.Route a b s f i) (c : P.Cargo) :
    r.Route (c+a) (c+b) s f i := by
  induction p with
  | nil => exact .nil
  | step fast k pos slow d _ ih =>
    rw [← add_assoc] at ih ⊢
    exact Route.step fast k pos slow _ ih

theorem Route.can (p : r.Route a b s f i) : r.Can a b s f i :=
  ⟨_,le_rfl,p⟩

namespace Can

theorem carry (p : r.Can a b s f i) (c : P.Cargo) :
    r.Can (c+a) (c+b) s f i :=
  let ⟨_,h,q⟩ := p
  ⟨_,add_le_add le_rfl h,q.carry c⟩

theorem up (p : r.Can a b s f i) (h : a ≤ c) : r.Can c b s f i := by
  obtain ⟨d,rfl⟩ := exists_add_of_le h
  rw [add_comm]
  obtain ⟨e,g,q⟩ := p.carry d
  exact ⟨_,le_add_self.trans g,q⟩

theorem down (p : r.Can a b s f i) (h : c ≤ b) : r.Can a c s f i :=
  let ⟨_,g,q⟩ := p
  ⟨_,h.trans g,q⟩

theorem nil : r.Can a a 0 0 0 := Route.can .nil

theorem trans (p : r.Can a b s f i) (q : r.Can b c s' f' i') :
    r.Can a c (s+s') (f+f') (i+i') :=
  let ⟨_,h,p'⟩ := p
  let ⟨_,g,q'⟩ := q.up h
  ⟨_,g,p'.trans q'⟩

theorem repeat_catalyst (p : r.Can (c+a) (c+b) s f i) (k : ℕ) :
    r.Can (c+k•a) (c+k•b) (k*s) (k*f) (k*i) := by
  induction k with
  | zero => simp only [zero_smul,zero_mul]; exact nil
  | succ k ih =>
    rw [succ_nsmul,succ_nsmul,Nat.succ_mul,Nat.succ_mul,Nat.succ_mul]
    rw [show c + (k•a + a) = a + (c + k•a) by ac_rfl]
    refine (ih.carry a).trans ?_
    rw [show a + (c+k•b) = k•b + (c+a) by ac_rfl,
        show c + (k•b + b) = k•b + (c+b) by ac_rfl]
    exact p.carry _

theorem slow (a : P.Cargo) :
    r.Can (a + stride P • r.load false) (a + stride P • r.unload false) 1 0 0 := by
  simpa using (Route.step (r := r) false 1 (by decide) (fun _ => rfl) a .nil).can

theorem fast {q : ℕ} (hq : 0 < q) (a : P.Cargo) :
    r.Can (a + q • stride P • r.load true) (a + q • stride P • r.unload true) 0 q 1 := by
  simpa [mul_smul] using
    (Route.step (r := r) true q hq (by simp) a .nil).can

end Can

theorem Route.vol (p : r.Route a b s f i) :
    volume b = volume a := by
  induction p with
  | nil => rfl
  | step _ _ _ _ _ _ ih => rw [← ih,map_add,map_add,map_nsmul,map_nsmul,r.unload_eq]

theorem Route.on (p : r.Route a b s f i) (h : B.On a) : B.On b := by
  induction p with
  | nil => exact h
  | step _ _ _ _ _ _ ih =>
    exact (ih.sub le_self_add).add ((r.unload_on _).copies _)

theorem Route.card (p : r.Route a b s f i) :
    b.card ≤ a.card + (s+f) * stride P * P.s.T^2 := by
  induction p with
  | nil => simp
  | step fast k pos slow _ _ ih =>
    rw [Multiset.card_add] at ih ⊢
    rw [Multiset.card_nsmul]
    cases fast
    · rw [slow rfl]; simp
      have t := Nat.mul_le_mul_left (stride P) (r.unload_card false)
      rw [add_right_comm, Nat.add_mul, one_mul, Nat.add_mul]
      omega
    · simp
      have t := Nat.mul_le_mul_left (k * stride P) (r.unload_card true)
      rw [← Nat.add_assoc, Nat.add_mul, Nat.add_mul]
      omega

end Book.Play
end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Route.Grow -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

namespace Book.Play
variable {B : P.Book} {r : B.Play}

variable (r)

def seed (fast : Bool) := stride P • r.unload fast

def gain := P.s.T^12 • r.unload true

def injection := P.s.T^12 • r.deficit

def due := stride P • r.lots

theorem gain_full : P.s.l • r.gain = r.seed true := by
  rw [gain,seed,← mul_smul,mul_comm]

theorem liquid :
    r.gain + stride P • r.demand ≤ r.seed false + (r.injection + r.seed true) := by
  have h : r.unload true + P.s.l • r.demand ≤
      P.s.l • r.unload false + (r.deficit + P.s.l • r.unload true) := by
    refine (add_le_add le_rfl r.covered).trans ?_
    have e : (P.s.l-1) • r.unload true + r.unload true = P.s.l • r.unload true := by
      rw [← succ_nsmul,Nat.sub_add_cancel (show 1 ≤ P.s.l from P.s.route_l1)]
    rw [out,← e]
    exact le_of_eq (by ac_rfl)
  unfold gain seed injection stride
  simpa only [smul_add,mul_smul] using nsmul_le_nsmul_right h (P.s.T^12)

theorem line :
    r.Can (r.seed false + (r.injection + r.seed true))
      (r.seed false + ((r.due + r.gain) + stride P • r.load true))
      1 0 0 := by
  rw [add_comm (r.seed false) ((r.due + r.gain) + _)]

  refine (Can.slow _).up (le_trans ?_ r.liquid)
  rw [due,demand,smul_add,smul_add]
  exact le_of_eq (by ac_rfl)

theorem period {q : ℕ} (hq : 0 < q) :
    r.Can ((r.seed false + q • r.seed true) + q • r.injection)
      ((r.seed false + q • r.seed true) + q • (r.due + r.gain))
      q q 1 := by
  have p := r.line.repeat_catalyst q
  rw [mul_one,mul_zero,smul_add q (r.due + r.gain),
    ← add_assoc (r.seed false) (q • (r.due + r.gain))] at p
  have p := p.trans (Can.fast hq _)
  rw [add_zero,zero_add,zero_add,smul_add q r.injection] at p
  exact (p.up (le_of_eq (by ac_rfl))).down
    (le_of_eq (by unfold seed; ac_rfl))

theorem doubling {q : ℕ} (hq : 0 < q) :
    r.Can ((r.seed false + q • r.seed true) + (P.s.l*q) • r.injection)
      ((r.seed false + (q*2) • r.seed true) + (P.s.l*q) • r.due)
      (P.s.l*q) (P.s.l*q) P.s.l := by
  have p := (r.period hq).repeat_catalyst P.s.l
  rw [mul_one,← mul_smul,← mul_smul,smul_add,
    show (P.s.l*q) • r.gain = q • r.seed true by rw [mul_comm,mul_smul,r.gain_full]] at p
  refine p.down (le_of_eq ?_)
  rw [mul_two,add_smul]
  rw [← add_assoc (r.seed false) (q • r.seed true),add_assoc, add_comm (q • r.seed true) ((P.s.l*q) • r.due)]

def start (u : ℕ) := r.seed false + r.seed true + u • r.injection

theorem stages (n : ℕ) :
    ∃ u : ℕ, u + P.s.l = P.s.l * 2^n ∧
    r.Can (r.start u)
      ((r.seed false + (2^n : ℕ) • r.seed true) + u • r.due)
      u u (n * P.s.l) := by
  induction n with
  | zero =>
    refine ⟨0,by simp,?_⟩
    rw [start,zero_smul,zero_smul,pow_zero,one_smul,zero_mul]
    exact Can.nil
  | succ n ih =>
    obtain ⟨u,e,p⟩ := ih
    rw [pow_succ,Nat.succ_mul]
    refine ⟨u + P.s.l*2^n, by rw [add_right_comm,e]; ring,?_⟩
    have up := p.carry ((P.s.l * 2^n) • r.injection)
    have dq := (r.doubling (q := 2^n) (by positivity)).carry (u • r.due)
    rw [start,add_smul,add_smul]
    refine (up.up ?_).trans ((dq.up ?_).down ?_)
    all_goals apply le_of_eq; try unfold start
    all_goals simp only [add_comm,add_left_comm,add_assoc]

end Book.Play
end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Route.Schedule -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

namespace Book.Play
variable {B : P.Book} {r : B.Play}

structure Schedule (r : B.Play) where
  units : ℕ
  large : P.s.G^8 ≤ units
  few : units ≤ P.s.G^9
  runs : ℕ
  runs_le : runs ≤ P.s.l^2
  last : P.Cargo
  route : r.Route (r.start units) last units units runs
  due : units • r.due ≤ last

private theorem level (P : Palette) :
    ∃ n ≤ P.s.J, P.s.G^8 ≤ 2^n ∧ 2^n ≤ 2 * P.s.G^8 := by
  have h := (show P.s.G^8 ≤ P.s.M from P.s.route_Gpow (by decide)).trans P.s.M_le
  generalize P.s.J = j at h ⊢
  induction j with
  | zero =>
    exact ⟨0,le_rfl,h,by rw [pow_zero]; have := one_le_pow₀ P.s.route_G1 (n := 8); omega⟩
  | succ j ih =>
    by_cases g : P.s.G^8 ≤ 2^j
    · obtain ⟨n,l,e⟩ := ih g
      exact ⟨n,Nat.le_succ_of_le l,e⟩
    · exact ⟨_,le_rfl,h,by rw [pow_succ]; omega⟩

theorem schedule (r : B.Play) : Nonempty (Schedule r) := by
  obtain ⟨n,le,lo,up⟩ := level P
  obtain ⟨u,e,m,ge,route⟩ := r.stages n
  have low : P.s.G^8 ≤ u := by
    have x := P.s.route_l.trans (le_self_pow₀ P.s.route_G1 (by decide : (8:ℕ) ≠ 0))
    have b := Nat.mul_le_mul (show 2 ≤ P.s.l from (by decide : 2 ≤ 1000000).trans P.s.l_lower) lo
    omega
  have high : u ≤ P.s.G^9 := by
    have v := Nat.mul_le_mul_left P.s.l up
    rw [← Nat.mul_assoc, Nat.mul_comm P.s.l 2] at v
    have w := v.trans (Nat.mul_le_mul_right _ P.s.route_l2)
    rw [← pow_succ'] at w
    norm_num at w
    omega
  have run : n * P.s.l ≤ P.s.l^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (le.trans P.s.J_le)
  exact ⟨⟨u,low,high,_,run,m,route,
    le_add_self.trans ge⟩⟩

namespace Schedule

variable (s : Schedule r)

abbrev first := r.start s.units

def mass := s.units * stride P

def tank := s.mass * r.bulk

theorem mass_le : s.mass ≤ P.s.T^15 := by
  have hu := s.few.trans ((P.s.route_Gpow (by decide)).trans P.s.M_le_T)
  have h := Nat.mul_le_mul hu (Nat.mul_le_mul_left (P.s.T^12) P.s.route_lT)
  exact h.trans (by rw [← pow_succ,← pow_succ']; exact P.s.pow_mono_nat (by decide))

theorem mass_ge : P.s.T^12 ≤ s.mass := by
  have hu : 1 ≤ s.units := (one_le_pow₀ P.s.route_G1).trans s.large
  exact (Nat.le_mul_of_pos_right _ P.s.route_l1).trans (Nat.le_mul_of_pos_left _ hu)

theorem tank_ge : (P.s.T : ℝ)^12 ≤ s.tank := by
  unfold tank
  exact (show (P.s.T:ℝ)^12 ≤ s.mass by exact_mod_cast s.mass_ge).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) r.bulk_one)

theorem tank_le : s.tank ≤ (P.s.T : ℝ)^20 := by
  unfold tank
  have h : (s.mass:ℝ) ≤ (P.s.T:ℝ)^15 := by exact_mod_cast s.mass_le
  refine (mul_le_mul h r.bulk_high r.bulk_nn (by positivity)).trans ?_
  rw [← pow_add]
  exact P.s.T_pow_mono (by decide)

theorem dues : s.mass • r.lots ≤ s.last := by
  rw [mass,mul_smul]; exact s.due

theorem forces_step : 0 < s.units := (one_le_pow₀ P.s.route_G1).trans s.large

theorem on : B.On s.first :=
  (((r.unload_on _).copies _).add ((r.unload_on _).copies _)).add
    ((((r.demand_on.copies _).sub r.deficit_le).copies _).copies _)

theorem fuel : s.units • r.injection ≤ s.mass • r.demand := by
  rw [mass,stride,mul_smul,mul_smul]
  exact nsmul_le_nsmul_right (nsmul_le_nsmul_right r.deficit_le _) _

theorem card : s.first.card ≤ P.s.T^25 := by
  have f := Multiset.card_le_card s.fuel
  unfold first start seed stride
  rw [Multiset.card_add,Multiset.card_add,Multiset.card_nsmul,Multiset.card_nsmul]
  refine (add_le_add le_rfl f).trans ?_
  rw [Multiset.card_nsmul]
  have v (f) : stride P * (r.unload f).card ≤ P.s.T^15 := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul_left (P.s.T^12) P.s.route_lT) (r.unload_card f)).trans ?_
    rw [← pow_succ,← pow_add]
  have a := Nat.mul_le_mul s.mass_le r.demand_card
  rw [← pow_add] at a
  have b := P.s.two_pow_le_nat (by decide : 15 < 18)
  have c := P.s.two_pow_le_nat (by decide : 18 < 25)
  have u := v false
  have w := v true
  unfold stride at u w
  norm_num at a
  omega

theorem route_card {b i j k} (p : r.Route s.first b i j k)
    (hi : i ≤ s.units) (hj : j ≤ s.units) :
    b.card ≤ P.s.T^30 := by
  have hu : (i+j) * stride P ≤ 2 * s.mass := by
    rw [mass,← Nat.mul_assoc 2]; exact Nat.mul_le_mul_right _ (by omega)
  have h := Nat.mul_le_mul_right (P.s.T^2) (hu.trans (Nat.mul_le_mul_left _ s.mass_le))
  rw [mul_assoc 2,← pow_add] at h
  have x := h.trans (P.s.two_pow_le_nat (by decide : 15+2 < 25))
  exact p.card.trans ((Nat.add_le_add s.card x).trans
    (by rw [← two_mul]; exact P.s.two_pow_le_nat (by decide)))

theorem seed_vol : volume (r.seed false + r.seed true) ≤ s.tank / (P.s.G : ℝ)^8 := by
  rw [seed,seed,← smul_add,map_nsmul,nsmul_eq_mul]
  unfold tank mass stride
  rw [le_div_iff₀ (pow_pos P.s.G_real _)]
  have q : (P.s.G:ℝ)^8 ≤ s.units := by exact_mod_cast s.large
  rw [Nat.cast_mul s.units, mul_assoc (s.units:ℝ)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right q (mul_nonneg (Nat.cast_nonneg _) r.bulk_nn))
  rw [mul_comm _ ((P.s.G:ℝ)^8)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r.unloads
    (Nat.cast_nonneg _)) (by positivity)

theorem vol : volume s.first ≤ 2 * s.tank := by
  have f := volume_mono s.fuel
  have t : volume (s.mass • r.demand) ≤ s.tank := by
    rw [map_nsmul,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left r.demand_vol (Nat.cast_nonneg _)
  rw [first,start,map_add]
  rw [two_mul]
  exact add_le_add (s.seed_vol.trans (div_le_self
    ((P.s.T_pow_pos 12).le.trans s.tank_ge) (one_le_pow₀ P.s.G_one))) (f.trans t)

theorem budget :
    dot P.credit s.first ≤ s.mass * r.burden + s.tank / (P.s.G : ℝ)^5 := by
  have e : dot P.credit (s.units • r.injection) = s.mass * r.burden := by
    rw [mass,stride,injection,map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul,r.deficit_price]
    push_cast; ring
  rw [first,start,map_add,e]
  rw [add_comm]
  refine add_le_add le_rfl ((dot_credit _).trans ?_)
  refine (mul_le_mul_of_nonneg_left s.seed_vol (by positivity)).trans_eq ?_
  have g := P.s.G_real
  field_simp

end Schedule
end Book.Play
end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end

/- OAI.NumberTheory.EllipticRank.Inv.Execute.Checkpoint -/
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

def capital := s.base.pot + σ.mass * r.burden + σ.tank / (P.s.G : ℝ)^4

def allowance (i j k : ℕ) (x : State W) :=
  s.capital σ + (i * (stride P : ℝ)) * (P.s.L * s.resets r) -
    (j * (stride P : ℝ)) * s.target r x +
    (i + (k : ℝ)) * (σ.tank / (P.s.G : ℝ)^40)

def haze (i k : ℕ) :=
  (1 + (i : ℝ) + k) * (σ.tank / (P.s.G : ℝ)^60)

structure Checkpoint (i j k : ℕ) (x : State W) (c : P.Cargo) : Prop where
  close : s.base.Below ((i + (k : ℝ)) * (P.s.T : ℝ)^45) x
  gap : s.base.w.Gap 0 x.w
  holds : s.Holds x c k (s.allowance σ i j k x) (haze σ i k) (0 < i)

theorem allowance_zero (x : State W) :
    s.allowance σ 0 0 0 x = s.capital σ := by simp [allowance]

theorem allowance_mono (i j k) {x y : State W} (n : s.Near x) (g : x.w.Gap 0 y.w) :
    s.allowance σ i j k x ≤ s.allowance σ i j k y := add_le_add (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (n.target_anti g r)
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))) le_rfl

abbrev slow (fast : Bool) (i : ℕ) := i + if fast then 0 else 1
abbrev many (fast : Bool) (m j : ℕ) := j + if fast then m else 0
abbrev count (fast : Bool) (k : ℕ) := k + if fast then 1 else 0

theorem count_inc (fast i k) : slow fast i + count fast k = i + k + 1 := by
  cases fast <;> simp [slow,count] <;> omega

theorem haze_step (fast i k) :
    haze σ (slow fast i) (count fast k) = haze σ i k + σ.tank / (P.s.G : ℝ)^60 := by
  cases fast <;> simp only [slow,count,Bool.false_eq_true,↓reduceIte,haze] <;> push_cast <;> ring

theorem allowance_step (fast : Bool) (i j k m : ℕ) (x : State W)
    (one : fast = false → m = 1) :
    s.allowance σ (slow fast i) (many fast m j) (count fast k) x =
      s.allowance σ i j k x +
      P.s.L * (if fast then 0 else ((m * stride P : ℕ) : ℝ) * s.resets r) -
      (if fast then ((m * stride P : ℕ) : ℝ) * s.target r x else 0) +
      σ.tank / (P.s.G : ℝ)^40 := by
  cases fast
  · rw [one rfl]; simp [slow,many,count,allowance] <;> ring
  · simp [slow,many,count,allowance] <;> ring

theorem shortfall (x : State W) :
    s.allowance σ σ.units σ.units σ.runs x ≤
      s.base.pot + σ.mass * s.proceeds r x - σ.tank / (P.s.G : ℝ)^3 := by
  have h : ((σ.units : ℝ) + σ.runs) * σ.tank ≤ (P.s.G : ℝ)^10 * σ.tank := by
    have p : (σ.units : ℝ) + σ.runs ≤ (P.s.G : ℝ)^10 := by
      exact_mod_cast P.s.route_sum σ.few σ.runs_le
    exact mul_le_mul_of_nonneg_right p ((P.s.T_pow_pos _).le.trans σ.tank_ge)
  unfold allowance capital target
  have m : (σ.mass:ℝ) = (σ.units:ℝ) * stride P := by rw [Schedule.mass,Nat.cast_mul]
  have g := P.s.G_real
  have n := (P.s.T_pow_pos _).le.trans σ.tank_ge
  have t : (σ.mass:ℝ) * (r.bulk / (P.s.G : ℝ)^2 / 2) = σ.tank / (P.s.G : ℝ)^2 / 2 := by
    rw [← mul_div_assoc,← mul_div_assoc]; rfl
  have q : ((σ.units:ℝ) + σ.runs) * (σ.tank / (P.s.G:ℝ)^40) ≤ σ.tank / (P.s.G:ℝ)^30 := by
    rw [← mul_div_assoc]
    refine (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (P.s.G:ℝ)^40)).trans_eq ?_
    field_simp
  have u : 3 * (σ.tank / (P.s.G:ℝ)^3) ≤ σ.tank / (P.s.G:ℝ)^2 / 2 := by
    have a : (6:ℝ) ≤ P.s.G := by exact_mod_cast (show 6 ≤ P.s.G from (by decide : 6 ≤ 1000000).trans P.s.G_lower)
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left a n]
  rw [← m]
  have q' := q.trans (P.s.route_geo n (by decide : 3 ≤ 30))
  have c := P.s.route_geo n (by decide : 3 ≤ 4)
  linarith only [q',c,t,u]

variable {s σ} {i j k : ℕ} {c : P.Cargo}

theorem Checkpoint.close_enough (h : s.Checkpoint σ i j k x c)
    (hi : i ≤ σ.units) (hk : k ≤ P.s.l^2) :
    s.base.Below ((P.s.T : ℝ)^100) x :=
  h.close.mono (by
    have b : (i:ℝ) + k ≤ P.s.T := by
      exact_mod_cast (P.s.route_sum (hi.trans σ.few) hk).trans ((P.s.route_Gpow (by decide)).trans P.s.M_le_T)
    refine (mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ (P.s.T:ℝ)^45)).trans ?_
    rw [← pow_succ']
    exact P.s.T_pow_mono (by decide))

theorem Checkpoint.near (h : s.Checkpoint σ i j k x c)
    (hi : i ≤ σ.units) (hk : k ≤ P.s.l^2) : s.Near x :=
  (h.close_enough hi hk).mono (P.s.T_pow_mono (by decide))

theorem haze_le (hi : i ≤ σ.units) (hk : k ≤ P.s.l^2) :
    haze σ i k ≤ σ.tank / (P.s.G : ℝ)^48 := by
  unfold haze
  have u := P.s.route_sum (hi.trans σ.few) hk
  have b : (1:ℝ) + i + k ≤ (P.s.G:ℝ)^12 := by
    have a : 1 ≤ P.s.G^10 := one_le_pow₀ P.s.route_G1
    have x : 2 * P.s.G^10 ≤ P.s.G^12 := by
      refine (Nat.mul_le_mul_right _ P.s.route_G).trans ?_
      rw [← pow_succ']
      exact Nat.pow_le_pow_right P.s.route_G1 (by decide)
    exact_mod_cast (show 1 + i + k ≤ P.s.G^12 by omega)
  have g := P.s.G_real
  have n := (P.s.T_pow_pos _).le.trans σ.tank_ge
  refine (mul_le_mul_of_nonneg_right b (div_nonneg n (by positivity : 0 ≤ (P.s.G:ℝ)^60))).trans_eq ?_
  field_simp

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end
