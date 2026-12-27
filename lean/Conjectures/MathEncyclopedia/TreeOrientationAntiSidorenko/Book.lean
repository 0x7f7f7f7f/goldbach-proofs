import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Kernel
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Even
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Unary

section
noncomputable section
namespace Arbor.LowRow
open GlobalTree LowKernel

structure Base where
  s : Fin 3 → Bool
  t : Fin 3 → Bool
  c : Fin 3 → Chart
  v : Entry
  i : Fin 3
  l : Fin 3
  j : Fin 3
  χ : ℝ
  ω : ℝ
  scene : Scene s t c v i l j
  valid : (Chart.node 3 s t c v).ValidTree
  tree : ∀ k, (c k).ValidTree
  vv : v.a 0 = 1
  low : v.b 0 = 0
  ch : 1 ≤ χ
  om : 20/9 ≤ ω
  active : (Chart.node 3 s t c v).act = 1
  lives : 2 ≤ (c i).act + (c l).act + (c j).act

variable {W : Type*} [Fintype W] {A : W → W → Prop}
  {sp : SpeSplit A (bias A)} {r : Base} {cap : Fin 3 → ℝ}

def Base.p (r : Base) := Chart.node 3 r.s r.t r.c r.v

def Base.cost (r : Base) (I : Moment) (cap : Fin 3 → ℝ) :=
  (∑ k, cap k) + I (r.p.charge r.χ r.ω)

def posFee (v : Entry) (a θ z : ℝ) :=
  3/10 * θ * v.x z + 7/25 * v.e z ^ 2 + a * max 0 (v.e z)

def negFee (v : Entry) (z : ℝ) :=
  3/10 * v.x z + 7/25 * v.e z ^ 2 + 9/20 * v.J z + 49/200 * max 0 (v.e z)

def gear (v : Entry) (θ j z : ℝ) := rates v θ j z

structure Book (sp : SpeSplit A (bias A)) (r : Base) (cap : Fin 3 → ℝ) where
  m : Fin 3 → ℝ
  l : Fin 3 → ℝ
  duo : ∀ k, Duo sp (r.c k) (m k) (l k)
  leg : ∀ k, l k ≤ sp.moment (r.c k).entry.b

namespace Book

def buys (x : Book sp r cap) (k : Fin 3) (θ : ℝ) (f : Spec) : Prop :=
  Pay sp (x.m k) (x.l k) (cap k) θ f

def plus (x : Book sp r cap) (k : Fin 3) (a : ℝ) : Prop :=
  ∀ θ, (θ=3/4 ∨ θ=33/20) → x.buys k θ (posFee (r.c k).entry a θ)

def neg (x : Book sp r cap) (k : Fin 3) : Prop :=
  x.buys k 1 (negFee (r.c k).entry)

def extra (x : Book sp r cap) (k : Fin 3) : Prop :=
  x.buys k 1 (fun z => rates (r.c k).entry 1 (9/20) z + extraPay (r.c k).entry z)

def dead (x : Book sp r cap) (k : Fin 3) : Prop :=
  x.m k = 0 ∧ x.l k = 0 ∧ 0 ≤ cap k ∧ (r.c k).entry.b = (fun _ => 0)

def threeIn (x : Book sp r cap) : Prop :=
  x.plus r.i 0 ∧ x.plus r.l 0 ∧ x.neg r.j

def amount (x : Book sp r cap) :=
  stdM (x.m r.i) (x.l r.i) (x.m r.l) (x.l r.l) (x.m r.j) (x.l r.j)
    (parentU sp.moment r.v r.t r.c r.j)

def a (x : Book sp r cap) := stdA (x.l r.i) (x.l r.l)

def symL (x : Book sp r cap) (cfg : Config) :=
  parentL sp.moment cfg r.v r.t r.c r.i r.l r.j x.a x.a
    (symClip sp.moment (remA r.v) r.v.b x.a)

def pairL (x : Book sp r cap) (cfg : Config) (w C D : ℝ) :=
  parentL sp.moment cfg r.v r.t r.c r.i r.l r.j x.a (w*x.a)
    (pairClip sp.moment (remA r.v) r.v.b (r.c r.j).entry.b x.a C D)

def pays (x : Book sp r cap) (l θ : ℝ) (f : Spec) : Prop :=
  Pay sp x.amount l (r.cost sp.moment cap) θ f

def lowPay (x : Book sp r cap) : Prop :=
  x.pays (x.symL mixed) (1/2) (rates r.v (1/2) 0) ∧
  ∀ θ, (θ=3/4 ∨ θ=1) →
    x.pays (x.symL mixed) θ (fun z => rates r.v θ (9/20) z + outNeg r.v z)

def highPay (x : Book sp r cap) (l : ℝ) : Prop :=
  x.pays l (33/20) (rates r.v (33/20) 0)

def odd (x : Book sp r cap) (k : Fin 3) (e : ℝ) : Prop :=
  x.dead k ∧ (r.c k).entry.a = (fun _ => e)

def raw (x : Book sp r cap) (k : Fin 3) (ω : ℝ) : Prop :=
  ∀ θ : ℝ, x.buys k θ (EvenRow.raw (r.c k) 1 ω θ)

def leaf (x : Book sp r cap) (k : Fin 3) : Prop :=
  x.m k = 0 ∧ x.l k = (2 - Real.sqrt (5/4)) * sp.moment (fun _ => 1) ∧
  sp.moment leafCap ≤ cap k ∧
  (r.c k).entry.a = (fun _ => 0) ∧ (r.c k).entry.b = (fun _ => 1)

def bonus (x : Book sp r cap) (k : Fin 3) : Prop :=
  ∀ θ, (θ=3/4 ∨ θ=33/20) →
    x.buys k θ (fun z => posFee (r.c k).entry (13/40) θ z + Fund.C z)

end Book

def MixedOK (sp : SpeSplit A (bias A)) (r : Base) (cap : Fin 3 → ℝ) : Prop :=
  ∀ x : Book sp r cap, x.threeIn → x.lowPay

def FullOK (sp : SpeSplit A (bias A)) (r : Base) (cap : Fin 3 → ℝ) : Prop :=
  ∀ x : Book sp r cap, x.plus r.i 0 → x.plus r.l (13/40) → x.neg r.j →
    (r.c r.j).entry.a 0 = 1 →
    (3 ≤ (r.c r.i).act + (r.c r.l).act + (r.c r.j).act ∨ x.bonus r.l) →
    x.highPay (x.symL full)

def PairOK (sp : SpeSplit A (bias A)) (r : Base) (cap : Fin 3 → ℝ) : Prop :=
  ∀ x : Book sp r cap, x.plus r.i 0 → x.odd r.l 0 → x.extra r.j →
    (r.c r.j).entry.a 0 = 1 → 6/5 ≤ r.χ →
    x.highPay (x.pairL paired (5/2) 0.14 0.65)

def ZeroOK (sp : SpeSplit A (bias A)) (r : Base) (cap : Fin 3 → ℝ) : Prop :=
  ∀ x : Book sp r cap, x.plus r.i 0 → x.plus r.l 0 → (r.c r.j).entry.a 0 = 0 →
    (x.odd r.j 0 ∨ x.leaf r.j ∨ (∃ w, 5/2 ≤ w ∧ x.raw r.j w ∧ ¬LiveLeaf (r.c r.j)
      ∧ (r.c r.j).shape.Active)) →
    x.highPay (x.symL zeroThree)

def OeOK (sp : SpeSplit A (bias A)) (r : Base) (cap : Fin 3 → ℝ) : Prop :=
  ∀ x : Book sp r cap, x.odd r.l 1 → x.extra r.j →
    (r.c r.i).entry.a 0 = 0 → (r.c r.j).entry.a 0 = 1 → 2 ≤ r.χ →
    (x.leaf r.i ∨ (∃ w, 10/3 ≤ w ∧ x.raw r.i w ∧ ¬LiveLeaf (r.c r.i)
      ∧ (r.c r.i).shape.Active)) →
    x.highPay (x.pairL oe (-3/5) 0.19 0.625)

end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow
open GlobalTree OrientSign Chart

universe v

structure EvenSeat (p : Chart) (w : ℝ) where
  x : Stage
  d : Fin x.n → Bool
  g : ℝ
  eq : p = x.close d g
  seed : Seed x
  close_ok : Seal x d g w
  even : Even x.n

def EvenSeat.count {p : Chart} {w : ℝ} (a : EvenSeat p w) :=
  (Shape.live (limbs a.x)).card

inductive LowSplit (r : Base) (w : Fin 3 → ℝ) : Prop
  | zero (aj : (r.c r.j).entry.a 0 = 0) (wj : 5/2 ≤ w r.j)
  | full (ai : (r.c r.i).entry.a 0 = 1) (al : (r.c r.l).entry.a 0 = 0)
      (aj : (r.c r.j).entry.a 0 = 1) (all : 3 ≤ (r.c r.i).act + (r.c r.l).act + (r.c r.j).act)
  | pair (ai : (r.c r.i).entry.a 0 = 1) (al : (r.c r.l).shape = Shape.tip)
      (aj : (r.c r.j).entry.a 0 = 1) (hi : (r.c r.i).shape.Active)
      (hj : (r.c r.j).shape.Active) (chi : 6/5 ≤ r.χ)
  | oe (ai : (r.c r.i).entry.a 0 = 0) (al : (r.c r.l).shape = Shape.tip.single)
      (aj : (r.c r.j).entry.a 0 = 1) (hi : (r.c r.i).shape.Active)
      (hj : (r.c r.j).shape.Active) (chi : 2 ≤ r.χ)
      (a : EvenSeat (r.c r.i) (w r.i))
      (wi : 10/3 ≤ w r.i) (ws : a.count = 1 → 5 ≤ w r.i)
  | active (ai : (r.c r.i).entry.a 0 = 1) (al : (r.c r.l).entry.a 0 = 0)
      (aj : (r.c r.j).shape = Shape.tip.single) (hi : (r.c r.i).shape.Active)
      (hl : (r.c r.l).shape.Active) (chi : 2 ≤ r.χ)
      (a : EvenSeat (r.c r.l) (w r.l))
      (wl : 10/3 ≤ w r.l) (ws : a.count = 1 → 5 ≤ w r.l) (hn : a.count ≤ 1)
  | bonus (ai : (r.c r.i).entry.a 0 = 1) (al : (r.c r.l).entry.a 0 = 0)
      (aj : (r.c r.j).shape = Shape.tip.single) (hi : (r.c r.i).shape.Active)
      (hl : (r.c r.l).shape.Active) (chi : 2 ≤ r.χ)
      (a : EvenSeat (r.c r.l) (w r.l))
      (wl : 10/3 ≤ w r.l) (hn : 2 ≤ a.count)

def PlusCase : Prop :=
  ∀ {W : Type v} [Fintype W] [Nonempty W] {A : W → W → Prop}
    {sp : SpeSplit A (bias A)} {r : Base} {w cap : Fin 3 → ℝ},
    (∀ k, (r.c k).shape.Pruned) → LowSplit r w →
    (∀ k, Serves request sp (r.c k) (w k) (cap k)) →
    Offers sp r.p (r.cost sp.moment cap) (plusMenu r.v)

def MinusCase : Prop :=
  ∀ {W : Type v} [Fintype W] [Nonempty W] {A : W → W → Prop}
    {sp : SpeSplit A (bias A)} {r : Base} {w cap : Fin 3 → ℝ},
    (∀ k, (r.c k).shape.Pruned) →
    (∀ k, Serves request sp (r.c k) (w k) (cap k)) →
    Offers sp r.p (r.cost sp.moment cap) (minusMenu r.v)

end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow

open GlobalTree Fund EvenRow BridgeLemmas

def zeroFee (v : Entry) (z : ℝ) : ℝ :=
  0.434 * v.x z + 7/25*v.e z^2 + 1/2 * max 0 (v.e z) + 2/3 * v.J z

theorem zeroFee_ordinary {v : Entry} (h : Chart.cond v) (ha : v.a 0 = 0)
    {z ω : ℝ} (hz : 0 < z) (hu : z ≤ q) (hω : 2 ≤ ω) :
    zeroFee v z ≤ yieldAt v 1 ω 1 z := by
  obtain ⟨hb,hx,hx1,he⟩ := line_ok h hz hu
  have hq : z ≤ 49/120 := hu
  let H := 1/6+2*z/3
  have hH : 0 ≤ H := by unfold H; positivity
  have hS : H + 7/25 ≤ K z := by
    have hh := k_slack hz
    unfold c at hh
    unfold H
    linarith
  have hT : rho0 z + 0.434 + (H - 9/20*z^2) * v.x z ≤ 1 := by
    have h₀ : 0 ≤ H - 9/20*z^2 := by
      unfold H
      linarith only [hz,mul_nonneg (sub_nonneg.mpr hq) hz.le]
    have hh := mul_le_of_le_one_right h₀ hx1
    unfold H at hh ⊢
    linarith only [hh,rho_up z,sq_nonneg (z-10/27)]
  have hX := b_row hb hx (v.e z) 1 H 0.434 (7/25) (1/2) (by norm_num) hH hS hT
    (by linarith only [rho_cap z]) (by
       have hh := mul_le_of_le_one_right hH hx1
       unfold H at hh ⊢
       linarith only [hh,hq])
  rw [he] at hX
  unfold H at hX
  unfold zeroFee yieldAt Entry.M Entry.J
  rw [ha,sub_zero]
  linarith only [hX,row_budget_weak hz le_rfl hω v]

theorem zeroFee_leaf {v : Entry} (ha : v.a = fun _ => 0) (hb : v.b = fun _ => 1) (z : ℝ) :
    zeroFee v z ≤ leafCap z + leafCoef := by
  obtain ⟨hx,he,_,hJ,_⟩ := leaf_data ha hb z
  simp only [zeroFee,hx,he,hJ,max_self,show (0:ℝ)^2=0 by norm_num,mul_zero,add_zero,mul_one]
  unfold leafCap muStar
  split_ifs <;> linarith only [sq_nonneg z,leaf_gt]

variable {W : Type*} [Fintype W] {A : W → W → Prop}
  {sp : SpeSplit A (bias A)} {r : Base} {cap : Fin 3 → ℝ} {x : Book sp r cap}

def ZeroInput (x : Book sp r cap) (j : Fin 3) : Prop :=
  x.odd j 0 ∨ x.leaf j ∨ (∃ w, 5/2 ≤ w ∧ x.raw j w ∧ ¬LiveLeaf (r.c j) ∧ (r.c j).shape.Active)

theorem Book.zeroFee_pay (x : Book sp r cap) (j : Fin 3) (ha : (r.c j).entry.a 0 = 0)
    (h : ZeroInput x j) : x.buys j 1 (zeroFee (r.c j).entry) := by
  rcases h with ⟨⟨hm,hl,hc,hb⟩,hA⟩|⟨hm,hl,hc,hA,hb⟩|⟨ω,hω,hr,hn,hp⟩
  · have he : zeroFee (r.c j).entry = (fun _ => 0) := by
      funext z; simp [zeroFee,hA,hb,Entry.x,Entry.e,Entry.J,Jet.line,Jet.slope]
    simpa [Book.buys,Pay,hm,hl,he,
      Jet.slope,sp.moment_const] using hc
  · have hh : sp.moment (zeroFee (r.c j).entry) ≤
        sp.moment (fun z => leafCap z + leafCoef*1) :=
      moment_mono_pos sp fun z _ _ => by rw [mul_one]; exact zeroFee_leaf hA hb z
    rw [sp.moment_add,sp.moment_smul] at hh
    unfold Book.buys Pay
    rw [hm,hl]
    unfold leafCoef at hh
    linarith only [hc,hh]
  · apply (show Pay sp (x.m j) (x.l j) (cap j) 1 (EvenRow.raw (r.c j) 1 ω 1) from hr 1).weaken
    intro z hz hu
    have ht := r.tree j
    generalize r.c j = p at ht hp hn ha ⊢
    cases p with
    | node n s t k v =>
      exact (zeroFee_ordinary ht.cond_at ha hz hu (by linarith : 2 ≤ ω)).trans
        (standard_yield ht ha (act_le_sum hp hn) 1 ω 1 hz hu)

theorem Book.zero_neg (x : Book sp r cap) (j : Fin 3) (ha : (r.c j).entry.a 0 = 0)
    (h : ZeroInput x j) : x.neg j := by
  have hp := x.zeroFee_pay j ha h
  refine Pay.weaken hp ?_
  intro z hz hu
  have hh := (line_ok (r.tree j).cond_at hz hu).2.1
  have hj : 0 ≤ (r.c j).entry.J z := sq_nonneg _
  unfold zeroFee negFee
  linarith only [hh,hj,le_max_left 0 ((r.c j).entry.e z)]

end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow
open GlobalTree

variable {W : Type*} [Fintype W] {A : W → W → Prop}
  {sp : SpeSplit A (bias A)} {r : Base} {cap : Fin 3 → ℝ} {k : Fin 3}

def ActiveInput (x : Book sp r cap) : Prop :=
  x.leaf r.l ∨ ∃ w : Entry, Chart.cond w ∧
    (∀ z, (r.c r.l).entry.a z = z*w.b z ∨ (r.c r.l).entry.a z = -(z*w.b z)) ∧
    ∀ θ, x.buys r.l θ (EvenRow.onlyYield (r.c r.l).entry w 1 5 θ)

inductive Picked (x : Book sp r cap) : Prop
  | zero (hi : x.plus r.i 0) (hl : x.plus r.l 0) (aj : (r.c r.j).entry.a 0 = 0)
      (hz : ZeroInput x r.j)
  | full (hi : x.plus r.i 0) (hl : x.plus r.l (13/40)) (hj : x.neg r.j)
      (aj : (r.c r.j).entry.a 0 = 1)
      (hsur : 3 ≤ (r.c r.i).act + (r.c r.l).act + (r.c r.j).act ∨ x.bonus r.l)
  | pair (hi : x.plus r.i 0) (hl : x.odd r.l 0) (hj : x.extra r.j)
      (aj : (r.c r.j).entry.a 0 = 1) (hχ : 6/5 ≤ r.χ)
  | oe (hl : x.odd r.l 1) (hj : x.extra r.j)
      (ai : (r.c r.i).entry.a 0 = 0) (aj : (r.c r.j).entry.a 0 = 1)
      (hχ : 2 ≤ r.χ)
      (hraw : x.leaf r.i ∨ ∃ w, 10/3 ≤ w ∧ x.raw r.i w ∧
        ¬LiveLeaf (r.c r.i) ∧ (r.c r.i).shape.Active)
  | active (hi : x.plus r.i 0) (hj : x.odd r.j 1) (hχ : 2 ≤ r.χ)
      (al : (r.c r.l).entry.a 0 = 0) (hactive : ActiveInput x)

namespace Book

def holds (x : Book sp r cap) (k : Fin 3) (menu : Menu) :=
  menu.keep (x.m k) (x.l k) ∧ ∀ θ f, menu.tier θ f → x.buys k θ f

theorem assemble {I L J : Menu}
    (hi : Offers sp (r.c r.i) (cap r.i) I)
    (hl : Offers sp (r.c r.l) (cap r.l) L)
    (hj : Offers sp (r.c r.j) (cap r.j) J) :
    ∃ x : Book sp r cap, x.holds r.i I ∧ x.holds r.l L ∧ x.holds r.j J := by
  let ask := fun k => if k = r.i then I else if k = r.l then L else J
  have ht := r.scene.triple
  have h1 : ask r.i = I := by simp [ask]
  have h2 : ask r.l = L := by simp [ask,ht.ij.symm]
  have h3 : ask r.j = J := by simp [ask,ht.ik.symm,ht.jk.symm]
  have all (k : Fin 3) : Offers sp (r.c k) (cap k) (ask k) := by
    have hx : k ∈ ({r.i,r.l,r.j} : Finset (Fin 3)) := ht.cover ▸ Finset.mem_univ k
    rw [Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · rwa [h1]
    · rwa [h2]
    rwa [h3]
  choose m l hd hb hk hp using all
  let x : Book sp r cap := ⟨m,l,hd,hb⟩
  have h (k : Fin 3) : x.holds k (ask k) := ⟨hk k,hp k⟩
  exact ⟨x, h1 ▸ h r.i, h2 ▸ h r.l, h3 ▸ h r.j⟩

variable {x : Book sp r cap}

theorem holds.plain (h : x.holds k (standardMenu (r.c k).entry plainTiers (fun _ => 0))) :
    x.plus k 0 := by
  intro θ ht
  refine Pay.weaken (h.2 θ _ ⟨0,⟨ht,rfl⟩,rfl⟩) ?_
  intro z _ _
  simp [posFee,rates]

theorem holds.minus (h : x.holds k (minusMenu (r.c k).entry)) : x.neg k := by
  refine Pay.weaken (h.2 1 _ ⟨9/20,⟨Or.inr rfl,rfl⟩,rfl⟩) ?_
  intro z _ _
  unfold negFee rates outNeg
  linarith only [sq_nonneg ((r.c k).entry.F z)]

theorem holds.extra (h : x.holds k (extraMenu (r.c k).entry)) : x.extra k :=
  h.2 1 _ ⟨9/20,⟨rfl,rfl⟩,rfl⟩

theorem holds.odd (h : x.holds k deadMenu)
    (hb : (r.c k).entry.b = fun _ => 0) {a : ℝ} (ha : (r.c k).entry.a = fun _ => a) :
    x.odd k a := by
  obtain ⟨hm,hl⟩ := h.1
  refine ⟨⟨hm,hl,?_,hb⟩,ha⟩
  have hh := h.2 1 (fun _ => 0) ⟨rfl,rfl⟩
  simpa [buys,Pay,hm,hl,sp.moment_const] using hh

theorem holds.even (h : x.holds k (evenLeaf sp.moment))
    (ha : (r.c k).entry.a = fun _ => 0) (hb : (r.c k).entry.b = fun _ => 1) :
    x.leaf k := by
  obtain ⟨hm,hl⟩ := h.1
  refine ⟨hm,hl,?_,ha,hb⟩
  have hh := h.2 0 leafCap ⟨rfl,rfl⟩
  simpa [buys,Pay,hm] using hh

theorem holds.raw {w : ℝ} (h : x.holds k (EvenRow.universal (r.c k) 1 w)) :
    x.raw k w := fun θ => h.2 θ _ fun _ _ _ => le_rfl

end Book

end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow

open GlobalTree LowKernel Fund

variable {W : Type*} [Fintype W] {A : W → W → Prop}
  {sp : SpeSplit A (bias A)} {r : Base} {cap : Fin 3 → ℝ}
  {κi κl γ : ℝ}

def Base.posA (r : Base) (κi κl z : ℝ) : ℝ :=
  7/25*((r.c r.i).entry.e z ^ 2 + (r.c r.l).entry.e z ^ 2) +
    κi * max 0 ((r.c r.i).entry.e z) + κl * max 0 ((r.c r.l).entry.e z)

def Base.posV (r : Base) (γ z : ℝ) : ℝ :=
  (0.225+0.6*γ) * ((r.c r.i).entry.x z + (r.c r.l).entry.x z)

def Base.posU (r : Base) (z : ℝ) : ℝ :=
  0.17*((r.c r.i).entry.x z + (r.c r.l).entry.x z) -
    0.325*((r.c r.i).entry.e z + (r.c r.l).entry.e z)

def Book.positiveCost (x : Book sp r cap) (γ : ℝ) : ℝ :=
  (x.m r.i - x.l r.i) + (x.m r.l - x.l r.l) +
  pos (ell (x.l r.i) (x.l r.l))/2 - 4*γ*pos (ell (x.l r.i) (x.l r.l))

def Base.posX (r : Base) (z : ℝ) := (r.c r.i).entry.x z + (r.c r.l).entry.x z

theorem Base.posX_nn (r : Base) (sp : SpeSplit A (bias A)) :
    0 ≤ sp.moment r.posX := by
  apply moment_nonneg_pos
  intro z hz hq
  exact add_nonneg (EvenRow.line_ok (r.tree r.i).cond_at hz hq).2.1
    (EvenRow.line_ok (r.tree r.l).cond_at hz hq).2.1

theorem Base.posV_le (r : Base) (sp : SpeSplit A (bias A)) (hγ : γ ≤ 1/8) :
    sp.moment (r.posV γ) ≤ 0.495 * sp.moment r.posX := by
  change sp.moment (fun z => (0.225+0.6*γ)*r.posX z) ≤ _
  rw [sp.moment_smul]
  exact mul_le_mul_of_nonneg_right (by linarith only [hγ]) (r.posX_nn sp)

theorem Book.posU_le (x : Book sp r cap) :
    sp.moment r.posU ≤ 0.495 * sp.moment r.posX + 0.65 * x.a := by
  have he : r.posU = fun z => 0.495 * r.posX z -
      0.325 * ((r.c r.i).entry.b z + (r.c r.l).entry.b z) := by
    funext z
    unfold Base.posU Base.posX Entry.e
    ring
  rw [he,sp.moment_sub,sp.moment_smul,sp.moment_smul,sp.moment_add]
  have he' : -ell (x.l r.i) (x.l r.l) ≤ x.a := le_max_left _ _
  unfold ell at he'
  linarith only [he',x.leg r.i,x.leg r.l]

theorem Book.alloc_pair (x : Book sp r cap) (hi : x.plus r.i κi) (hl : x.plus r.l κl)
    {θ : ℝ} (ht : θ = 3/4 ∨ θ = 33/20) :
    x.m r.i + x.m r.l - θ * (x.l r.i + x.l r.l) + sp.moment (r.posA κi κl) +
      3/10*θ*sp.moment r.posX ≤ cap r.i + cap r.l := by
  have he :
      (fun z => posFee (r.c r.i).entry κi θ z + posFee (r.c r.l).entry κl θ z) =
      fun z => r.posA κi κl z + 3/10*θ*r.posX z := by
    funext z
    unfold Base.posA Base.posX posFee
    ring
  have hh := congrArg sp.moment he
  rw [sp.moment_add,sp.moment_add,sp.moment_smul] at hh
  have h1 : Pay sp (x.m r.i) (x.l r.i) (cap r.i) θ (posFee (r.c r.i).entry κi θ) := hi θ ht
  have h2 : Pay sp (x.m r.l) (x.l r.l) (cap r.l) θ (posFee (r.c r.l).entry κl θ) := hl θ ht
  unfold Pay at h1 h2
  linarith only [h1,h2,hh]

theorem Book.alloc_high (x : Book sp r cap) (hi : x.plus r.i κi) (hl : x.plus r.l κl)
    (γ : ℝ) (he : ell (x.l r.i) (x.l r.l) ≤ 0) :
    x.positiveCost γ + 1.30*x.a + sp.moment (r.posA κi κl) + 0.495 * sp.moment r.posX
      ≤ cap r.i + cap r.l := by
  unfold positiveCost a stdA LowKernel.neg pos
  rw [max_eq_left (neg_nonneg.mpr he),max_eq_right he]
  unfold ell
  linarith only [x.alloc_pair hi hl (Or.inr rfl)]

theorem Book.pos_allocate (x : Book sp r cap) (hi : x.plus r.i κi) (hl : x.plus r.l κl)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1/8) :
    x.positiveCost γ + 1.30*x.a + sp.moment (r.posA κi κl) + sp.moment (r.posV γ)
      ≤ cap r.i + cap r.l := by
  rcases le_total (ell (x.l r.i) (x.l r.l)) 0 with he|he
  · exact le_trans (add_le_add le_rfl (r.posV_le sp hγ')) (x.alloc_high hi hl γ he)
  have hv : sp.moment (r.posV γ) = (0.225+0.6*γ)*sp.moment r.posX :=
    sp.moment_smul (0.225+0.6*γ) r.posX
  have hk : 0 ≤ 1-20/9*γ := by linarith
  have hk' : 0 ≤ 20/9*γ := by positivity
  unfold positiveCost a stdA pos LowKernel.neg
  rw [max_eq_right (neg_nonpos.mpr he),max_eq_left he,hv]
  unfold ell
  linarith only [mul_le_mul_of_nonneg_left (x.alloc_pair hi hl (Or.inl rfl)) hk,
    mul_le_mul_of_nonneg_left (x.alloc_pair hi hl (Or.inr rfl)) hk']

theorem Book.pos_split (x : Book sp r cap) (hi : x.plus r.i κi) (hl : x.plus r.l κl)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1/8)
    (hdisc : 2*(x.a - (1-disc x.a)) ≥ x.a*(1-disc x.a)) :
    x.positiveCost γ + 1.30*(1-disc x.a) + sp.moment (r.posA κi κl) +
      disc x.a * sp.moment (r.posV γ) + (1-disc x.a) * sp.moment r.posU
      ≤ cap r.i + cap r.l := by
  rcases le_total (ell (x.l r.i) (x.l r.l)) 0 with he|he
  · have h0 : 0 ≤ x.a := le_max_right _ _
    have hd : 0 ≤ disc x.a := (Real.exp_pos _).le
    have hu : 0 ≤ 1-disc x.a := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h0))
    linarith only [hdisc,x.alloc_high hi hl γ he,
      mul_le_mul_of_nonneg_left (r.posV_le sp hγ') hd,
      mul_le_mul_of_nonneg_left (x.posU_le) hu]
  have hz : x.a = 0 := max_eq_right (neg_nonpos.mpr he)
  have h := x.pos_allocate hi hl hγ hγ'
  rw [hz] at h ⊢
  simp only [disc,neg_zero,Real.exp_zero,sub_self,mul_zero,zero_mul,one_mul,add_zero] at h ⊢
  exact h

end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow.Base
open GlobalTree Fund LowKernel

variable (r : Base) {z : ℝ}

def D : ℝ :=
  (r.c r.i).entry.b q + (r.c r.l).entry.b q - (r.c r.j).entry.b q

theorem rem_eq (z : ℝ) : remA r.v z =
    z*((r.c r.j).entry.b z - (r.c r.i).entry.b z - (r.c r.l).entry.b z) := by
  rw [remA, r.scene.row, Chart.row, r.scene.triple.sum, r.scene.si,r.scene.sl,r.scene.sj]
  norm_num [bandSign]
  ring

theorem col_eq (z : ℝ) : r.v.b z =
    side (r.t r.i) (r.c r.i) z + side (r.t r.l) (r.c r.l) z +
    side (r.t r.j) (r.c r.j) z := by
  rw [r.scene.col,Chart.col,r.scene.triple.sum]
  rfl

theorem slope : Jet.slope r.v.a = -r.D := by
  have h := r.rem_eq q
  unfold remA at h
  unfold D Jet.slope
  rw [r.vv]
  change (r.v.a q - 1) / q = _
  rw [h,mul_div_cancel_left₀ _ q_pos.ne']
  ring

theorem D_bound : 0 ≤ r.D ∧ r.D ≤ 2 := by
  have hu := r.valid.cond_at.1.slope_upper
  have hl := r.valid.cond_at.1.slope_lower
  change Jet.slope r.v.a ≤ 1 - r.v.a 0 at hu
  change -2 * r.v.a 0 ≤ Jet.slope r.v.a at hl
  rw [r.slope,r.vv] at hu hl
  constructor <;> linarith

theorem F_eq (z : ℝ) : r.v.F z = remA r.v z + z*r.D := by
  rw [Entry.F,Jet.line,remA,r.slope,r.vv]
  ring

theorem J_eq (z : ℝ) : r.v.J z = (remA r.v z)^2 := by
  rw [Entry.J,r.vv,remA]

theorem x_bound (hz : 0 < z) (_hu : z ≤ q) : 0 ≤ r.v.x z ∧ r.v.x z ≤ z := by
  have h : Range (r.v.b 0) r.v.d := range_of_inside r.valid.cond_at.2
  rcases h with ⟨_,h0,h1⟩|⟨he,_⟩
  · change _ ≤ r.v.b 0 + z*r.v.d ∧ r.v.b 0 + z*r.v.d ≤ _
    rw [r.low,zero_add]
    exact ⟨mul_nonneg hz.le h0,mul_le_of_le_one_right hz.le h1⟩
  · have he' := r.low.symm.trans he
    exact zero_ne_one he' |>.elim

theorem xk (k : Fin 3) (hz : 0 < z) (hu : z ≤ q) :
    0 ≤ (r.c k).entry.x z ∧ (r.c k).entry.x z ≤ 1 :=
  ⟨(EvenRow.range_line (r.tree k).cond_at.2 hz.le hu).1,
    (EvenRow.range_line (r.tree k).cond_at.2 hz.le hu).2.1⟩

theorem vk (k : Fin 3) : Range ((r.c k).entry.b 0) (r.c k).entry.d :=
  range_of_inside (r.tree k).cond_at.2

theorem G_le (k : Fin 3) (hu : z ≤ q) :
    2*Fund.c z*z*|(r.c k).entry.e z| ≤ (r.c k).entry.G z := by
  have h : 0 ≤ (r.c k).entry.b 0 := by
    rcases r.vk k with ⟨e,_⟩|⟨e,_⟩ <;> norm_num [e]
  exact le_add_of_nonneg_right (mul_nonneg (eps_nonneg hu) h)

def minCharge (χ n z : ℝ) : ℝ :=
  C z*n + r.v.M z + K z * (χ * r.v.e z ^ 2 + (20/9) * r.v.F z ^ 2) +
    2*Fund.c z*z*(|(r.c r.i).entry.e z| + |(r.c r.l).entry.e z| + |(r.c r.j).entry.e z|)

theorem charge_bound {χ n : ℝ}
    (hc : χ ≤ r.χ) (hn : n+1 ≤ (r.c r.i).act + (r.c r.l).act + (r.c r.j).act)
    (hz : 0 < z) (hu : z ≤ q) :
    r.minCharge χ n z ≤ r.p.charge r.χ r.ω z := by
  have hK := (K_pos hz.le).le
  have hC : 0 ≤ C z := by linarith only [C_lower hz.le]
  unfold p minCharge
  rw [Chart.charge,r.scene.triple.sum,r.scene.triple.sum,r.active]
  linarith only [r.G_le r.i hu,r.G_le r.l hu,r.G_le r.j hu,
    mul_le_mul_of_nonneg_left hn hC,
    mul_le_mul_of_nonneg_right hc (mul_nonneg hK (sq_nonneg (r.v.e z))),
    mul_le_mul_of_nonneg_right r.om (mul_nonneg hK (sq_nonneg (r.v.F z)))]

theorem charge_one (hz : 0 < z) (hu : z ≤ q) :
    r.minCharge 1 1 z ≤ r.p.charge r.χ r.ω z :=
  r.charge_bound r.ch (by linarith only [r.lives]) hz hu

theorem cost_eq (I : Moment) (cap : Fin 3 → ℝ) :
    r.cost I cap = cap r.i + cap r.l + cap r.j + I (r.p.charge r.χ r.ω) := by
  rw [cost,r.scene.triple.sum]

end Arbor.LowRow.Base
end
end
