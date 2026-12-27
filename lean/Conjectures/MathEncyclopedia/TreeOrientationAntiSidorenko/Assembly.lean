import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Book
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Side
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Active
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Kernel
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Three
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Unary
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Mixed
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Negative
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Pair
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Broad
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Mirror
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Full
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.FirstCover
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.LastCover

section
noncomputable section
namespace Arbor.LowRow
open GlobalTree Fund EvenRow OrientSign

variable {W : Type*} [Fintype W] {A : W → W → Prop}
  {sp : SpeSplit A (bias A)} {r : Base} {cap : Fin 3 → ℝ} {k : Fin 3}
  {x : Book sp r cap} {p : Chart} {w : ℝ}

theorem Book.dead_plus (h : x.dead k) : x.plus k 0 := by
  obtain ⟨hm,hl,hc,hb⟩ := h
  intro θ _
  have he : posFee (r.c k).entry 0 θ = fun _ => 0 := by
    funext z
    simp [posFee,hb,Entry.x,Entry.e,Jet.line,Jet.slope]
  simpa [Book.buys,Pay,hm,hl,he,sp.moment_const] using hc

theorem Book.odd_neg {a : ℝ} (h : x.odd k a) : x.neg k := by
  obtain ⟨⟨hm,hl,hc,hb⟩,ha⟩ := h
  have he : negFee (r.c k).entry = fun _ => 0 := by
    funext z
    simp [negFee,hb,ha,Entry.x,Entry.e,Entry.J,Jet.line,Jet.slope]
  simpa [Book.neg,Book.buys,Pay,hm,hl,he,sp.moment_const] using hc

theorem Book.extra_neg (h : x.extra k) : x.neg k := by
  refine Pay.weaken h ?_
  intro z hz hu
  have hq : 0 ≤ (1-2*z)/10 := by unfold q at hu; linarith
  have hw : 0 ≤ wStar z := le_min (le_max_left _ _) hq
  unfold negFee rates extraPay outNeg
  split
  · linarith only [mul_nonneg hw (abs_nonneg (r.c k).entry.d),sq_nonneg ((r.c k).entry.F z)]
  linarith only [sq_nonneg ((r.c k).entry.F z)]

theorem Book.pos_shrink {a : ℝ} (h : x.plus k a) (ha : 0 ≤ a) : x.plus k 0 := by
  intro θ ht
  refine Pay.weaken (h θ ht) ?_
  intro z _ _
  unfold posFee
  linarith only [mul_nonneg ha (le_max_left (0:ℝ) ((r.c k).entry.e z))]

theorem Book.bonus_plus (h : x.bonus k) : x.plus k (13/40) := by
  intro θ ht
  refine Pay.weaken (h θ ht) ?_
  intro z hz _
  exact le_add_of_nonneg_right ((show (0:ℝ) ≤ 211/1000 by norm_num).trans (C_lower hz.le))

def loadMenu (v : Entry) (f : ℝ → ℝ) : Menu :=
  ⟨fun θ g => (θ = 3/4 ∨ θ = 33/20) ∧ g = fun z => posFee v (13/40) θ z + f z,
   fun _ _ => True⟩

theorem loaded_normal {θ z : ℝ} (v : Entry) (ht : θ=3/4 ∨ θ=33/20) :
    posFee v (13/40) θ z ≤ normal v θ z := by
  have hj : 0 ≤ v.J z := sq_nonneg _
  unfold posFee normal rates
  rcases ht with rfl|rfl <;>
    linarith only [hj,le_max_left 0 (v.e z),sq_nonneg (v.F z)]

theorem loaded_flex (v : Entry) : Flexible v (loadMenu v (fun _ => 0)) := by
  refine ⟨fun _ _ => True.intro,?_⟩
  rintro θ _ ⟨ht,rfl⟩
  right
  have hh : 3/4 ≤ θ ∧ θ ≤ 2 := by rcases ht with rfl|rfl <;> norm_num
  exact ⟨hh.1,hh.2,fun z _ _ => (add_zero _).le.trans (loaded_normal (z:=z) v ht)⟩

theorem Book.holds.loaded (h : x.holds k (loadMenu (r.c k).entry (fun _ => 0))) :
    x.plus k (13/40) := by
  intro θ ht
  exact Pay.weaken (h.2 θ _ ⟨ht,rfl⟩) fun _ _ _ => le_of_eq (add_zero _).symm

theorem Book.holds.bonus (h : x.holds k (loadMenu (r.c k).entry C)) :
    x.bonus k := fun θ ht => h.2 θ _ ⟨ht,rfl⟩

theorem EvenSeat.blank (a : EvenSeat p w) (hc : a.count = 0) : NoLive p := by
  rw [a.eq]
  change ∀ i, ¬(a.x.kid i).shape.Active
  intro i hi
  have hh : i ∈ Shape.live (limbs a.x) := Shape.mem_live.mpr hi
  exact Finset.notMem_empty i (Finset.card_eq_zero.mp hc ▸ hh)

theorem EvenSeat.not_leaf (a : EvenSeat p w) (hc : 1 ≤ a.count) : ¬LiveLeaf p := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hc
  intro hl
  have hh := hl.2
  rw [a.eq] at hh
  exact hh i (Shape.mem_live.mp hi)

theorem EvenSeat.surplus (a : EvenSeat p w) (hc : 2 ≤ a.count) {z : ℝ}
    (hz : 0 < z) : C z ≤ EvenRow.surplus p z := by
  classical
  have h1 : (2:ℝ) ≤ ∑ i, (a.x.kid i).act := by
    change (2:ℝ) ≤ ∑ i, if (limbs a.x i).Active then (1:ℝ) else 0
    rw [Shape.sum_active]
    exact_mod_cast hc
  have hp : p.act ≤ 1 := by unfold Chart.act;split <;> norm_num
  have hh := mul_le_mul_of_nonneg_left (show 1 ≤ (∑ i, (a.x.kid i).act) - p.act by
    linarith only [h1,hp]) ((show (0:ℝ) ≤ 211/1000 by norm_num).trans (C_lower hz.le))
  rw [mul_one] at hh
  conv at hh => rhs; rhs; rhs; rw [a.eq]
  rw [a.eq]
  exact hh

theorem EvenSeat.bonus (a : EvenSeat p w) (hc : 2 ≤ a.count) (hw : 5/2 ≤ w)
    (ha : p.entry.a 0 = 0) (hv : p.ValidTree) :
    EvenRow.Fits p 1 w (loadMenu p.entry C) := by
  refine ⟨fun _ _ => True.intro,?_⟩
  rintro θ _ ⟨ht,rfl⟩ z hz hu
  have hh : 3/4 ≤ θ ∧ θ ≤ 2 := by rcases ht with rfl|rfl <;> norm_num
  have hn := (loaded_normal (z := z) p.entry ht).trans
    (normal_yield hv.cond_at ha hz hu le_rfl hw hh.1 hh.2)
  refine le_trans (add_le_add hn (a.surplus hc hz)) ?_
  cases p with
  | node _ _ _ _ _ => exact signed_yield hv ha 1 w θ hz hu

end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow
open GlobalTree Fund EvenRow OrientSign Finset

variable {W : Type*} [Fintype W] {A : W → W → Prop}
  {sp : SpeSplit A (bias A)} {r : Base} {cap : Fin 3 → ℝ}
  {x : Book sp r cap} {w : ℝ}

theorem active_seat (a : EvenSeat (r.c r.l) w) (hc : a.count = 1) (hw : 5 ≤ w)
    (hr : x.raw r.l w) : ActiveInput x := by
  have hcard : (Shape.live (limbs a.x)).card = 1 := hc
  obtain ⟨i,hi⟩ := card_eq_one.mp hcard
  have hact : (a.x.kid i).shape.Active :=
    (Shape.mem_live (c := limbs a.x)).mp (by rw [hi]; exact mem_singleton_self _)
  have hn (j) (hj : j ≠ i) : ¬(a.x.kid j).shape.Active := by
    intro ha
    have hh : j ∈ Shape.live (limbs a.x) := Shape.mem_live.mpr ha
    rw [hi,mem_singleton] at hh
    exact hj hh
  refine Or.inr ⟨(a.x.kid i).entry,(a.seed.tree i).cond_at,?_,?_⟩
  · intro z
    rw [congrArg Chart.entry a.eq,(single_values a.seed a.close_ok a.even i hn z).1]
    cases h : a.d i <;> simp [bandSign]
  intro θ
  apply Pay.weaken (hr θ)
  intro z hz _
  have hraw : EvenRow.raw (r.c r.l) 1 w θ z = EvenRow.raw (a.x.close a.d a.g) 1 w θ z :=
    congrArg (fun p => EvenRow.raw p 1 w θ z) a.eq
  rw [congrArg Chart.entry a.eq,hraw,single_raw _ a.seed a.d a.close_ok a.even i hact hn 1 θ hz]
  unfold onlyYield
  have hk := K_pos hz.le
  have hv := mul_le_mul_of_nonneg_right hw
    (show 0 ≤ z^2 * ((a.x.kid i).entry.b z - (a.x.kid i).entry.b q)^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_left hv hk.le]

def InputPair (x : Book sp r cap) (k : Fin 3) (w : ℝ) : Prop :=
  x.leaf k ∨ (x.raw k w ∧ ¬LiveLeaf (r.c k) ∧ (r.c k).shape.Active)

theorem even_pair {k : Fin 3} (hp : (r.c k).shape.Pruned)
    (hk : Serves request sp (r.c k) w (cap k))
    (ha : (r.c k).entry.a 0 = 0) (hl : (r.c k).shape.Active) :
    ∃ M, Offers sp (r.c k) (cap k) M ∧
      ∀ x : Book sp r cap, x.holds k M → InputPair x k w := by
  by_cases hL : LiveLeaf (r.c k)
  · obtain ⟨h0,h1⟩ := live_data (r.tree k) hp hL
    rw [ha] at h0
    exact ⟨_,hk.even ha hL,fun _ h => Or.inl (h.even h0 h1)⟩
  exact ⟨_,hk.universal ha hl hL,fun _ h => Or.inr ⟨h.raw,hL,hl⟩⟩

theorem even_zero (hp : (r.c r.j).shape.Pruned)
    (hk : Serves request sp (r.c r.j) w (cap r.j))
    (ha : (r.c r.j).entry.a 0 = 0) (hw : 5/2 ≤ w) :
    ∃ M, Offers sp (r.c r.j) (cap r.j) M ∧
      ∀ x : Book sp r cap, x.holds r.j M → ZeroInput x r.j := by
  by_cases hl : (r.c r.j).shape.Active
  · obtain ⟨M,hm,hz⟩ := even_pair hp hk ha hl
    refine ⟨M,hm,?_⟩
    intro x h
    rcases hz x h with h1|h1
    · exact Or.inr (Or.inl h1)
    exact Or.inr (Or.inr ⟨w,hw,h1⟩)
  obtain ⟨h0,h1⟩ := dead_data (r.tree r.j) hp hl
  rw [ha] at h0
  exact ⟨_,hk.dead hl,fun _ h => Or.inl (h.odd h1 h0)⟩

theorem InputPair.as_oe (h : InputPair x r.i w) (hw : 10/3 ≤ w) :
    x.leaf r.i ∨ (∃ u, 10/3 ≤ u ∧ x.raw r.i u ∧ ¬LiveLeaf (r.c r.i) ∧
      (r.c r.i).shape.Active) := by
  rcases h with h|h
  · exact Or.inl h
  exact Or.inr ⟨w,hw,h⟩

theorem InputPair.as_active (h : InputPair x r.l w)
    (a : EvenSeat (r.c r.l) w) (hw : 10/3 ≤ w) (ws : a.count = 1 → 5 ≤ w)
    (hn : a.count ≤ 1) (ha : (r.c r.l).entry.a 0 = 0) : x.plus r.l 0 ∧ ActiveInput x := by
  rcases h with h|⟨hr,hL,hl⟩
  · refine ⟨?_,Or.inl h⟩
    intro θ hθ
    have ht : 3/4 ≤ θ := by rcases hθ with rfl|rfl <;> norm_num
    apply Pay.weaken (x.oe_leaf_buy h θ)
    intro z hz hu
    obtain ⟨hx,he,_⟩ := leaf_data h.2.2.2.1 h.2.2.2.2 z
    simpa only [posFee,hx,he,mul_one,sq,mul_zero,zero_mul,add_zero] using normal_leaf hz hu ht
  have hc : a.count = 1 := by
    rcases Nat.eq_zero_or_pos a.count with h0|h0
    · exact (hL ⟨hl,a.blank h0⟩).elim
    omega
  refine ⟨?_,active_seat a hc (ws hc) hr⟩
  intro θ hθ
  have ht : 3/4 ≤ θ ∧ θ ≤ 33/20 := by rcases hθ with rfl|rfl <;> norm_num
  exact Pay.weaken (hr θ) fun _ hz hu => oe_yield_pos (r.tree _) ha hw hL hl hz hu ht.1 ht.2

end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow

open GlobalTree EvenRow

variable {W : Type*} [Fintype W] {A : W → W → Prop}
    {sp : SpeSplit A (bias A)} {r : Base} {w cap : Fin 3 → ℝ}

theorem pick_minus (hk : ∀ k, Serves request sp (r.c k) (w k) (cap k)) :
    ∃ x : Book sp r cap, x.threeIn := by
  obtain ⟨x,hi,hl,hj⟩ := Book.assemble (r:=r) (cap:=cap)
    (hk r.i).plain (hk r.l).plain (hk r.j).minus
  exact ⟨x,hi.plain,hl.plain,hj.minus⟩

theorem pick_book (hpr : ∀ k, (r.c k).shape.Pruned) (hs : LowSplit r w)
    (hk : ∀ k, Serves request sp (r.c k) (w k) (cap k)) :
    ∃ x : Book sp r cap, x.threeIn ∧ Picked x := by
  cases hs with
  | zero aj wj =>
    obtain ⟨Q,hQ,hp⟩ := even_zero (r := r) (cap := cap) (hpr _) (hk _) aj wj
    obtain ⟨x,hi,hl,hj⟩ := Book.assemble (r:=r) (cap:=cap) (hk r.i).plain (hk r.l).plain hQ
    have he := hp x hj
    exact ⟨x,⟨hi.plain,hl.plain,x.zero_neg r.j aj he⟩,.zero hi.plain hl.plain aj he⟩
  | full _ al aj all =>
    obtain ⟨x,hi,hl,hj⟩ := Book.assemble (r:=r) (cap:=cap)
      (hk r.i).plain ((hk r.l).flex al (loaded_flex _)) (hk r.j).minus
    exact ⟨x,⟨hi.plain,Book.pos_shrink hl.loaded (by norm_num),hj.minus⟩,
      .full hi.plain hl.loaded hj.minus aj (Or.inl all)⟩
  | pair _ al aj _ _ chi =>
    have h0 : ¬(r.c r.l).shape.Active := by rw [al]; exact Shape.tip_not_active
    obtain ⟨hA,hB⟩ := tip_data (r.tree r.l) al
    obtain ⟨x,hi,hl,hj⟩ := Book.assemble (r:=r) (cap:=cap)
      (hk r.i).plain ((hk r.l).dead h0) ((hk r.j).extra aj)
    have hh := hl.odd hB hA
    exact ⟨x,⟨hi.plain,Book.dead_plus hh.1,Book.extra_neg hj.extra⟩,
      .pair hi.plain hh hj.extra aj chi⟩
  | oe ai al aj hia _ chi _ wi =>
    have h0 : ¬(r.c r.l).shape.Active := by rw [al]; exact Shape.single_tip_not_active
    obtain ⟨hA,hB⟩ := one_data (r.tree r.l) al
    obtain ⟨Q,hQ,hp⟩ := even_pair (r := r) (cap := cap) (k := r.i) (hpr _) (hk _) ai hia
    obtain ⟨x,hi,hl,hj⟩ := Book.assemble (r:=r) (cap:=cap)
      hQ ((hk r.l).dead h0) ((hk r.j).extra aj)
    have hh := hl.odd hB hA
    have hx := (hp x hi).as_oe wi
    exact ⟨x,⟨x.oe_plus hx ai,Book.dead_plus hh.1,Book.extra_neg hj.extra⟩,
      .oe hh hj.extra ai aj chi hx⟩
  | active _ al aj _ hla chi a wl ws hn =>
    have h0 : ¬(r.c r.j).shape.Active := by rw [aj]; exact Shape.single_tip_not_active
    obtain ⟨hA,hB⟩ := one_data (r.tree r.j) aj
    obtain ⟨Q,hQ,hp⟩ := even_pair (r := r) (cap := cap) (k := r.l) (hpr _) (hk _) al hla
    obtain ⟨x,hi,hl,hj⟩ := Book.assemble (r:=r) (cap:=cap)
      (hk r.i).plain hQ ((hk r.j).dead h0)
    have hh := hj.odd hB hA
    obtain ⟨hx,hy⟩ := (hp x hl).as_active a wl ws hn al
    exact ⟨x,⟨hi.plain,hx,Book.odd_neg hh⟩,.active hi.plain hh chi al hy⟩
  | bonus _ al aj _ hla _ a wl hn =>
    have h0 : ¬(r.c r.j).shape.Active := by rw [aj]; exact Shape.single_tip_not_active
    obtain ⟨hA,hB⟩ := one_data (r.tree r.j) aj
    have ht := a.not_leaf (by omega)
    have hb := a.bonus hn (by linarith) al (r.tree r.l)
    obtain ⟨x,hi,hl,hj⟩ := Book.assemble (r:=r) (cap:=cap)
      (hk r.i).plain ((hk r.l).raw al hla ht hb) ((hk r.j).dead h0)
    have hpos := Book.bonus_plus hl.bonus
    have hneg := Book.odd_neg (hj.odd hB hA)
    exact ⟨x,⟨hi.plain,Book.pos_shrink hpos (by norm_num),hneg⟩,
      .full hi.plain hpos hneg (congrFun hA 0) (Or.inr hl.bonus)⟩

end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow
open GlobalTree LowKernel

variable {W : Type*} [Fintype W] [Nonempty W] {A : W → W → Prop}
    {sp : SpeSplit A (bias A)} {r : Base} {cap : Fin 3 → ℝ}

omit [Nonempty W] in
theorem lift_payment {m l s c θ : ℝ} {f g : Spec}
    (hp : Pay sp m l c θ f) (ht : 0 ≤ θ) (hl : l ≤ s)
    (hfg : ∀ z, g z ≤ f z) : Pay sp m s c θ g := by
  have he := mul_le_mul_of_nonneg_left hl ht
  have hh := sp.moment_mono (R := g) (S := f) (fun z _ => hfg z)
  unfold Pay at *
  linarith only [he,hh,hp]

namespace Book

def actual (x : Book sp r cap) (l : ℝ) : Prop :=
  Duo sp r.p x.amount l ∧ l ≤ sp.moment r.v.b

theorem mixed_actual (x : Book sp r cap) : x.actual (x.symL mixed) :=
  r.scene.mixed_duo (x.duo r.i) (x.duo r.l) (x.duo r.j)

theorem zero_actual (x : Book sp r cap) : x.actual (x.symL zeroThree) :=
  r.scene.zero_duo (x.duo r.i) (x.duo r.l) (x.duo r.j)

theorem full_actual (x : Book sp r cap) : x.actual (x.symL full) :=
  r.scene.full_duo (x.duo r.i) (x.duo r.l) (x.duo r.j)

theorem pair_actual (x : Book sp r cap) (hl : x.odd r.l 0) :
    x.actual (x.pairL paired (5/2) 0.14 0.65) :=
  r.scene.pair_duo (x.duo r.i) (x.duo r.l) (x.duo r.j) hl.1.2.1 (x.leg r.i) (x.leg r.l)

theorem oe_actual (x : Book sp r cap) (hl : x.odd r.l 1) :
    x.actual (x.pairL oe (-3/5) 0.19 0.625) :=
  r.scene.oe_duo (x.duo r.i) (x.duo r.l) (x.duo r.j) hl.1.2.1 (x.leg r.i) (x.leg r.l)

omit [Nonempty W] in
theorem choose_max (x : Book sp r cap) {a b : ℝ} (ha : x.actual a) (hb : x.actual b) :
    x.actual (max a b) := by
  rcases le_total a b with h|h
  · rw [max_eq_right h]; exact hb
  rw [max_eq_left h]; exact ha

theorem minus_offer (x : Book sp r cap) (h : x.lowPay) :
    Offers sp r.p (r.cost sp.moment cap) (minusMenu r.v) := by
  obtain ⟨hd,hl⟩ := x.mixed_actual
  refine Offers.of_rates hd hl ?_
  rintro θ _ ⟨ht,rfl⟩
  exact h.2 θ ht

theorem plus_offer (x : Book sp r cap) (h : x.lowPay) {l : ℝ}
    (hd : x.actual l) (hp : x.highPay l) :
    Offers sp r.p (r.cost sp.moment cap) (plusMenu r.v) := by
  obtain ⟨hc,hl⟩ := x.choose_max x.mixed_actual hd
  refine Offers.of_rates hc hl ?_
  intro θ j ht
  rcases ht with ⟨h0|h0,hj⟩|⟨ht,hj⟩
  · subst θ j
    exact lift_payment h.1 (by norm_num) (le_max_left _ _) fun _ => (add_zero _).le
  · subst θ j
    exact lift_payment hp (by norm_num) (le_max_right _ _) fun _ => (add_zero _).le
  subst j
  have h0 : 0 ≤ θ := by rcases ht with rfl|rfl <;> norm_num
  refine lift_payment (h.2 θ ht) h0 (le_max_left _ _) ?_
  intro z
  apply add_le_add le_rfl
  unfold outNeg
  positivity

theorem combine (x : Book sp r cap) (hm : MixedOK sp r cap) (hf : FullOK sp r cap)
    (hp : PairOK sp r cap) (hz : ZeroOK sp r cap) (ho : OeOK sp r cap)
    (ha : ActiveOK sp r cap) (h : x.threeIn) (hx : Picked x) :
    Offers sp r.p (r.cost sp.moment cap) (plusMenu r.v) := by
  have h0 := hm x h
  cases hx with
  | zero hi hl aj h1 => exact x.plus_offer h0 x.zero_actual (hz x hi hl aj h1)
  | full hi hl hj aj h1 => exact x.plus_offer h0 x.full_actual (hf x hi hl hj aj h1)
  | pair hi hl hj aj h1 => exact x.plus_offer h0 (x.pair_actual hl) (hp x hi hl hj aj h1)
  | oe hl hj ai aj h1 hr => exact x.plus_offer h0 (x.oe_actual hl) (ho x hl hj ai aj h1 hr)
  | active hi hj h1 al hx => exact ha x hi hj h1 al hx

end Book

end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow

open GlobalTree OrientSign Finset
open scoped Classical

structure FrameLow (r : Frame 3) (d : Fin 3 → Bool) (g ω : ℝ) : Prop where
  legal : r.Legal
  conforms : Fits plan r
  closed : Seal r.stage d g ω
  allowed : Permit r.stage d ω
  active : r.stage.shape.Active
  live : 2 ≤ (Shape.live (nodes r.x)).card
  low : r.stage.b 0 = 0

namespace FrameLow

variable {r : Frame 3} {d : Fin 3 → Bool} {g ω : ℝ} {i l j : Fin 3}

theorem rule (h : FrameLow r d g ω) : RuleData r.x r.s r.t r.χ r.ω := h.conforms.row

theorem aone (h : FrameLow r d g ω) : (r.tree d g).entry.a 0 = 1 :=
  h.closed.inside.1.trans (ite_eq_left (by change Odd 3; decide))

theorem kid_even (h : FrameLow r d g ω) (hi : (r.kids i).entry.a 0 = 0) :
    Even (r.x i).n := by
  apply Nat.not_odd_iff_even.mp
  intro ho
  rw [Cubic.child_bit h.legal,grandBit,ite_eq_left ho] at hi
  exact one_ne_zero hi

theorem kid_low_tip (h : FrameLow r d g ω) (hi : (r.kids i).entry.a 0 = 0)
    (hd : ¬(r.kids i).shape.Active) : (r.kids i).shape = Shape.tip := by
  rcases (h.legal.children i).pruned.inactive hd with ht|ho
  · exact ht
  have he : (r.x i).n = 1 := congrArg Shape.arity ho
  have hv := h.kid_even hi
  rw [he] at hv
  norm_num at hv

theorem kid_low_fee (h : FrameLow r d g ω) (hi : (r.kids i).entry.a 0 = 0) :
    5/2 ≤ r.ω i :=
  (show Permit (r.x i) (r.s i) _ from h.conforms.permit i).even (h.kid_even hi)

def make (h : FrameLow r d g ω) (ht : Cubic.Triple i l j)
    (hi : d i = true) (hl : d l = true) (hj : d j = false) : Base where
  s := d
  t := r.t
  c := r.kids
  v := (r.tree d g).entry
  i := i
  l := l
  j := j
  χ := r.χ
  ω := ω
  scene := ⟨ht,rfl,rfl,hi,hl,hj⟩
  valid := h.legal.seed.close_valid h.closed.inside
  tree := h.legal.seed.tree
  vv := h.aone
  low := h.low
  ch := h.rule.basic
  om := h.allowed.odd (by change Odd 3; decide)
  active := ite_eq_left h.active
  lives := by rw [ht.activation]; exact_mod_cast h.live

def Pick (h : FrameLow r d g ω) : Prop :=
  ∃ (i l j : Fin 3) (ht : Cubic.Triple i l j)
    (hi : d i = true) (hl : d l = true) (hj : d j = false),
    LowSplit (h.make ht hi hl hj) r.ω

def seat (h : FrameLow r d g ω) (hi : (r.kids i).entry.a 0 = 0) :
    EvenSeat (r.kids i) (r.ω i) :=
  ⟨r.x i,r.s i,r.g i,rfl,h.legal.children i,h.legal.seals i,h.kid_even hi⟩

theorem single_O (h : FrameLow r d g ω) (hm : (Shape.live (nodes r.x)).card = 2)
    (hh : (Shape.high (nodes r.x)).card = 2)
    (hi : (r.kids i).entry.a 0 = 0) (ho : (r.kids j).shape = Shape.tip.single) :
    2 ≤ r.χ ∧ 10/3 ≤ r.ω i ∧ ((h.seat hi).count = 1 → 5 ≤ r.ω i) := by
  have hp : (Shape.node 3 (nodes r.x)).Pruned := h.legal.pruned
  have hk : (Shape.ones (nodes r.x)).card = 1 :=
    le_antisymm hp.ones_le (card_pos.mpr ⟨j, Shape.mem_ones.mpr ho⟩)
  obtain ⟨hc,hf⟩ := h.rule.active rfl hm hh hk
  exact ⟨hc,hf i (h.kid_even hi)⟩

theorem nonzero (h : FrameLow r d g ω) (ht : Cubic.Triple i l j)
    (hi : d i = true) (hl : d l = true) (hj : d j = false)
    (ai : (r.kids i).entry.a 0 = 1) (al : (r.kids l).entry.a 0 = 0)
    (aj : (r.kids j).entry.a 0 = 1) (hh : (Shape.high (nodes r.x)).card = 2) : h.Pick := by
  have ht0 := h.live
  have hu := Shape.live_le (nodes r.x)
  rcases (show (Shape.live (nodes r.x)).card = 3 ∨ (Shape.live (nodes r.x)).card = 2 by omega)
    with h3|h2
  · have hc := ht.activation r
    rw [h3] at hc
    exact ⟨i,l,j,ht,hi,hl,hj,LowSplit.full ai al aj (by norm_num at hc; exact hc.ge)⟩
  obtain ⟨a,ha⟩ := trio_missing rfl h2
  have act (k : Fin 3) : (r.kids k).shape.Active ↔ k ≠ a :=
    Shape.mem_live.symm.trans (ha k)
  have hd : ¬(r.kids a).shape.Active := mt (act a).mp (not_not.mpr rfl)
  have hx : a ∈ ({i,l,j} : Finset (Fin 3)) := ht.cover ▸ mem_univ a
  rw [mem_insert,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · have ho := (Cubic.stub_of_dead h.legal ai hd).shape
    obtain ⟨hc,hw,hs⟩ := h.single_O h2 hh al ho
    exact ⟨l,a,j,ht.exchange,hl,hi,hj,LowSplit.oe al ho aj
      ((act l).mpr ht.ij.symm) ((act j).mpr ht.ik.symm) hc (h.seat al) hw hs⟩
  · have hL := h.kid_low_tip al hd
    exact ⟨i,a,j,ht,hi,hl,hj,LowSplit.pair ai hL aj ((act i).mpr ht.ij)
      ((act j).mpr ht.jk.symm) (h.rule.pair rfl h2 hh)⟩
  have ho := (Cubic.stub_of_dead h.legal aj hd).shape
  have lai := (act i).mpr ht.ik
  have lal := (act l).mpr ht.jk
  obtain ⟨hc,hw,hs⟩ := h.single_O h2 hh al ho
  refine ⟨i,l,a,ht,hi,hl,hj,?_⟩
  rcases le_or_gt (h.seat al).count 1 with h1|h1
  · exact LowSplit.active ai al ho lai lal hc (h.seat al) hw hs h1
  exact LowSplit.bonus ai al ho lai lal hc (h.seat al) hw h1

theorem pick (h : FrameLow r d g ω) : h.Pick := by
  obtain ⟨i,l,j,ht,hi,hl,hj⟩ := Cubic.triple_sign rfl d h.closed.count
  by_cases hjh : j ∈ Shape.high (nodes r.x)
  · have hpos : 0 < (Shape.high (nodes r.x)).card := card_pos.mpr ⟨j,hjh⟩
    have hle := Shape.high_le (nodes r.x)
    have hn : ¬Odd (Shape.high (nodes r.x)).card := fun hodd =>
      zero_ne_one (h.low.symm.trans (h.legal.high_iff.mpr hodd))
    rw [Nat.odd_iff] at hn
    have hh : (Shape.high (nodes r.x)).card = 2 := by omega
    obtain ⟨a,ha⟩ := trio_missing rfl hh
    have hx : a ∈ ({i,l,j} : Finset (Fin 3)) := ht.cover ▸ mem_univ a
    have h0 := Cubic.bit_low (a := a) h.legal (mt (ha a).mp (not_not.mpr rfl))
    have h1 (b : Fin 3) (he : b ≠ a) := Cubic.bit_high h.legal ((ha b).mpr he)
    rw [mem_insert,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact h.nonzero ht.exchange hl hi hj (h1 l ht.ij.symm) h0 (h1 j ht.ik.symm) hh
    · exact h.nonzero ht hi hl hj (h1 i ht.ij) h0 (h1 j ht.jk.symm) hh
    exact ((ha a).mp hjh rfl).elim
  have h0 := Cubic.bit_low h.legal hjh
  exact ⟨i,l,j,ht,hi,hl,hj,LowSplit.zero h0 (h.kid_low_fee h0)⟩

end FrameLow
end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow

open GlobalTree

universe u v

theorem reduce (hplus : PlusCase.{v}) (hminus : MinusCase.{v}) :
    LowCase.{v} := by
  intro r d g ω hr hf hs hp ha hm hb W _ _ A sp cap hk
  have h : FrameLow r d g ω := ⟨hr,hf,hs,hp,ha,hm,hb⟩
  obtain ⟨i,l,j,ht,hi,hl,hj,hcase⟩ := h.pick
  let b := h.make ht hi hl hj
  have hpr (k : Fin 3) : (b.c k).shape.Pruned := (hr.children k).pruned
  have h1 := hplus (sp := sp) (r := b) (w := r.ω) (cap := cap) hpr hcase hk
  have h2 := hminus (sp := sp) (r := b) (w := r.ω) (cap := cap) hpr hk
  exact Serves.of_low (p := r.tree d g) h.aone hb ha
    (not_leaf_of_some (r := r) d g (by omega)) h1 h2

theorem goal_of_books {V : Type u} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (ht : T.IsTree)
    (hR : ReflectCase.{v}) (hW : WideCase.{v})
    (hplus : PlusCase.{v}) (hminus : MinusCase.{v}) :
    Goal.{u,v} T :=
  goal_of_three_cases T ht hR (reduce hplus hminus) hW

end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow

open GlobalTree

universe u v

def NeedMixed : Prop :=
  ∀ {W : Type v} [Fintype W] [Nonempty W] {A : W → W → Prop}
    (sp : SpeSplit A (bias A)) (r : Base) (cap : Fin 3 → ℝ), MixedOK sp r cap

def NeedFull : Prop :=
  ∀ {W : Type v} [Fintype W] [Nonempty W] {A : W → W → Prop}
    (sp : SpeSplit A (bias A)) (r : Base) (cap : Fin 3 → ℝ), FullOK sp r cap

def NeedPair : Prop :=
  ∀ {W : Type v} [Fintype W] [Nonempty W] {A : W → W → Prop}
    (sp : SpeSplit A (bias A)) (r : Base) (cap : Fin 3 → ℝ), PairOK sp r cap

def NeedZero : Prop :=
  ∀ {W : Type v} [Fintype W] [Nonempty W] {A : W → W → Prop}
    (sp : SpeSplit A (bias A)) (r : Base) (cap : Fin 3 → ℝ), ZeroOK sp r cap

def NeedOe : Prop :=
  ∀ {W : Type v} [Fintype W] [Nonempty W] {A : W → W → Prop}
    (sp : SpeSplit A (bias A)) (r : Base) (cap : Fin 3 → ℝ), OeOK sp r cap

def NeedActive : Prop :=
  ∀ {W : Type v} [Fintype W] [Nonempty W] {A : W → W → Prop}
    (sp : SpeSplit A (bias A)) (r : Base) (cap : Fin 3 → ℝ), ActiveOK sp r cap

theorem minus_case (hm : NeedMixed.{v}) : MinusCase.{v} := by
  intro W _ _ A sp r w cap _ hk
  obtain ⟨x,hx⟩ := pick_minus (r := r) hk
  exact x.minus_offer (hm sp r cap x hx)

theorem plus_case
    (hm : NeedMixed.{v})
    (hf : NeedFull.{v})
    (hp : NeedPair.{v})
    (hz : NeedZero.{v})
    (ho : NeedOe.{v})
    (ha : NeedActive.{v}) : PlusCase.{v} := by
  intro W _ _ A sp r w cap hpr hs hk
  obtain ⟨x,hx,hf'⟩ := pick_book hpr hs hk
  exact x.combine (hm sp r cap) (hf sp r cap) (hp sp r cap) (hz sp r cap)
    (ho sp r cap) (ha sp r cap) hx hf'

theorem need_zero : NeedZero.{v} := by
  intro W _ _ A sp r cap
  exact EvenZero.zero_ok r sp cap

theorem low_complete
    (hm : NeedMixed.{v})
    (hf : NeedFull.{v})
    (hp : NeedPair.{v})
    (ho : NeedOe.{v})
    (ha : NeedActive.{v}) : LowCase.{v} :=
  reduce (plus_case hm hf hp need_zero ho ha) (minus_case hm)

theorem goal_of_five {V : Type u} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (ht : T.IsTree)
    (hR : ReflectCase.{v}) (hW : WideCase.{v})
    (hm : NeedMixed.{v})
    (hf : NeedFull.{v})
    (hp : NeedPair.{v})
    (ho : NeedOe.{v})
    (ha : NeedActive.{v}) : Goal.{u,v} T :=
  goal_of_three_cases T ht hR (low_complete hm hf hp ho ha) hW

end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowRow

open GlobalTree

universe u v

theorem need_mixed : NeedMixed.{v} := by
  intro W _ _ A sp r cap
  exact mixedOK sp r cap

theorem combined_minus : MinusCase.{v} := minus_case need_mixed

theorem combined_plus (hf : NeedFull.{v}) (hp : NeedPair.{v})
    (ho : NeedOe.{v}) (ha : NeedActive.{v}) : PlusCase.{v} :=
  plus_case need_mixed hf hp need_zero ho ha

theorem low_of_four (hf : NeedFull.{v}) (hp : NeedPair.{v})
    (ho : NeedOe.{v}) (ha : NeedActive.{v}) : LowCase.{v} :=
  reduce (combined_plus hf hp ho ha) combined_minus

theorem close_four {V : Type u} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (ht : T.IsTree)
    (hR : ReflectCase.{v}) (hW : WideCase.{v})
    (hf : NeedFull.{v}) (hp : NeedPair.{v})
    (ho : NeedOe.{v}) (ha : NeedActive.{v}) : Goal.{u,v} T :=
  goal_of_three_cases T ht hR (low_of_four hf hp ho ha) hW

end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.LowOE

open LowKernel LowMixed LowRow GlobalTree

def scaled : ℝ := 122/165

theorem scale_bound {a : ℝ} (ha : 0 ≤ a) :
    (1-LowKernel.disc a)*(2.08/3 + (33/20)/(4*scaled)) +
      mu*LowKernel.disc a*((-3/5)*a)^2 ≤ 1.30*a := by
  have h := mul_le_mul_of_nonneg_right (disc_base a) ha
  have h0 := mul_nonneg (disc_pos a).le ha
  unfold mu scaled
  linarith only [disc_loss a,h,h0,ha]

theorem combine_ends {a f Y R B Q J H C V : ℝ} (ha : 0 ≤ a)
    (hf : LowKernel.disc a*a = (1-LowKernel.disc a)*f)
    (hr : H ≤ B + 1/(4*scaled) + scaled * R)
    (hv : Y + mu * Q + clip * C - 33/20 * B ≤ V)
    (hu : 0 < a → Y + tc * R + 1.2 * mu * f * J ≤ V + 2.08/3) :
    Y - 33/20 * (B - ((1-LowKernel.disc a)*H + 2*oe.α*LowKernel.disc a*
      (Q+((-3/5)*a)^2-2*((-3/5)*a)*J) + oe.β*LowKernel.disc a*C)) ≤ V + 1.30*a := by
  rcases ha.eq_or_lt with h|h
  · subst a
    norm_num [LowKernel.disc,oe,Config.β]
    unfold mu clip at hv
    linarith only [hv]
  have hv' := mul_le_mul_of_nonneg_left hv (disc_pos a).le
  have hu' := mul_le_mul_of_nonneg_left (hu h) (sub_nonneg.mpr (disc_one ha))
  have hr' := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr (disc_one ha))
  have hs := scale_bound ha
  have he := congrArg (fun t => t*J) hf
  unfold mu clip tc scaled Config.β oe at *
  linarith only [hv',hu',hr',hs,he]

def taper (I : Moment) (r : Base) :=
  0.625 * h1 I (remA r.v) + h2 I r.v.b / 4

def shiftClip (I : Moment) (r : Base) (a : ℝ) :=
  pairClip I (remA r.v) r.v.b (r.c r.j).entry.b a 0.19 0.625

variable {W : Type*} [Fintype W] {A : W → W → Prop}
  {sp : SpeSplit A (bias A)} {r : Base} {cap : Fin 3 → ℝ}

theorem mode_payment (x : Book sp r cap) (hl : x.odd r.l 1) :
    ∃ φ ξ ν νj, Mode φ ξ ν νj ∧
      (0 < x.a → φ = 33/20) ∧
      (x.m r.i-x.l r.i) + pos (LowKernel.ell (x.l r.i) (x.l r.l))/2 =
        x.m r.i - φ*x.l r.i - 1.30*x.a ∧
      ξ*taper sp.moment r + νj*sp.moment (r.c r.j).entry.b -
        ν*sp.moment (r.c r.i).entry.b = clip * shiftClip sp.moment r x.a := by
  have h0 := hl.1.2.1
  have hb := r.scene.mu_eq sp
  rw [hl.1.2.2.2,sp.moment_const,zero_mul,sub_zero] at hb
  by_cases hi : 0 ≤ x.l r.i
  · have he : x.a = 0 := by
      unfold Book.a stdA neg LowKernel.ell
      rw [h0]
      exact max_eq_right (by linarith only [hi])
    have hm : (x.m r.i-x.l r.i) + pos (LowKernel.ell (x.l r.i) (x.l r.l))/2 =
        x.m r.i - 3/4*x.l r.i - 1.30*x.a := by
      rw [he,h0,pos,LowKernel.ell,max_eq_left (by linarith only [hi])]
      ring
    by_cases hb' : 1 < size sp.moment (remA r.v) r.v.b
    · refine ⟨3/4,clip,tipMax,tipMax,Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩),
        fun hh => (lt_irrefl 0 (hh.trans_le he.le)).elim,hm,?_⟩
      rw [shiftClip,pairClip,ite_eq_left he,ite_eq_left hb',hb,taper,tipMax]
      ring
    refine ⟨3/4,0,0,0,Or.inl ⟨rfl,rfl,rfl,rfl⟩,
      fun hh => (lt_irrefl 0 (hh.trans_le he.le)).elim,hm,?_⟩
    rw [shiftClip,pairClip,ite_eq_left he,ite_eq_right hb']
    ring
  have hn : x.l r.i < 0 := not_le.mp hi
  have he : x.a = -(x.l r.i / 2) := by
    rw [Book.a,stdA,neg,LowKernel.ell,h0,add_zero,max_eq_left (by linarith only [hn])]
  have hm : (x.m r.i-x.l r.i) + pos (LowKernel.ell (x.l r.i) (x.l r.l))/2 =
      x.m r.i - 33/20*x.l r.i - 1.30*x.a := by
    rw [he,h0,pos,LowKernel.ell,max_eq_right (by linarith only [hn])]
    ring
  have hx : x.a ≠ 0 := by linarith only [he,hn]
  rcases le_total (sp.moment (r.c r.j).entry.b) 0 with hh|hh
  · refine ⟨33/20,clip,0,0,Or.inr (Or.inr ⟨rfl,rfl,rfl,Or.inl rfl⟩),fun _ => rfl,hm,?_⟩
    rw [shiftClip,pairClip,ite_eq_right hx,max_eq_right hh,taper]
    ring
  refine ⟨33/20,clip,0,tipMax,Or.inr (Or.inr ⟨rfl,rfl,rfl,Or.inr rfl⟩),fun _ => rfl,hm,?_⟩
  rw [shiftClip,pairClip,ite_eq_right hx,max_eq_left hh,taper,tipMax]
  ring

end Arbor.LowOE
end
end

section
noncomputable section
namespace Arbor.LowOE
open LowKernel LowRow GlobalTree

def negCash (r : Base) (z : ℝ) :=
  rates (r.c r.j).entry 1 (9/20) z + extraPay (r.c r.j).entry z

def booked (I : Moment) (r : Base) (P : ℝ → Spec) (φ : ℝ) :=
  I (r.p.charge r.χ r.ω) + I (P φ) + I (negCash r) - I (rates r.v (33/20) 0)

def vPart (r : Base) (ξ ν νj z : ℝ) : ℝ :=
  aux r z + mu * ((qReal r z)^2 + z*(qImag r z)^2) +
    ξ*(0.625*(remA r.v z)^2/z + (r.v.b z)^2/4) +
    νj*(r.c r.j).entry.b z - ν*(r.c r.i).entry.b z - (33/20)*r.v.b z

def uPart (r : Base) (f z : ℝ) : ℝ :=
  aux r z + tc*((1+remA r.v z)^2 + z*(r.v.b z)^2) +
    1.2 * mu * f * qImag r z

def body (I : Moment) (r : Base) := parentU I r.v r.t r.c r.j / 6
def firstQ (I : Moment) (r : Base) := quad I (qReal r) (qImag r)
def otherQ (I : Moment) (r : Base) := quad I (fun z => 1+remA r.v z) r.v.b

variable {W : Type*} [Fintype W] {A : W → W → Prop}
    (sp : SpeSplit A (bias A)) {r : Base} {P : ℝ → Spec}

theorem booked_eq (r : Base) (P : ℝ → Spec) (φ : ℝ) :
    booked sp.moment r P φ =
      sp.moment (right r P φ) - sp.moment (rates r.v (33/20) 0) := by
  have he : right r P φ = fun z => r.p.charge r.χ r.ω z + P φ z + negCash r z := by
    funext z
    unfold right negCash
    ring
  rw [he,sp.moment_add,sp.moment_add]
  rfl

theorem aux_eq (r : Base) : sp.moment (aux r) = body sp.moment r := by
  unfold aux
  rw [sp.moment_div]
  rfl

theorem tap_eq (r : Base) :
    sp.moment (fun z => 0.625*(remA r.v z)^2/z + (r.v.b z)^2/4) = taper sp.moment r := by
  simp_rw [mul_div_assoc]
  rw [sp.moment_add,sp.moment_smul,sp.moment_div]
  rfl

theorem v_sum (r : Base) (ξ ν νj : ℝ) :
    sp.moment (vPart r ξ ν νj) =
      body sp.moment r + mu*firstQ sp.moment r +
        ξ*taper sp.moment r + νj*sp.moment (r.c r.j).entry.b -
        ν*sp.moment (r.c r.i).entry.b - 33/20*sp.moment r.v.b := by
  unfold vPart
  rw [sp.moment_sub,sp.moment_sub,sp.moment_add,sp.moment_add,sp.moment_add,
    aux_eq,sp.moment_smul,sp.moment_smul,tap_eq,
    sp.moment_smul,sp.moment_smul,sp.moment_smul]
  rfl

theorem u_sum (r : Base) (f : ℝ) :
    sp.moment (uPart r f) =
      body sp.moment r + tc*otherQ sp.moment r + 1.2*mu*f*sp.moment (qImag r) := by
  unfold uPart
  rw [sp.moment_add,sp.moment_add,aux_eq,sp.moment_smul,sp.moment_smul]
  rfl

theorem v_bound (hv : VClause r P) {φ ξ ν νj a : ℝ}
    (hm : Mode φ ξ ν νj)
    (hc : ξ*taper sp.moment r + νj*sp.moment (r.c r.j).entry.b -
        ν*sp.moment (r.c r.i).entry.b = clip * shiftClip sp.moment r a) :
    body sp.moment r + mu*firstQ sp.moment r + clip * shiftClip sp.moment r a -
      33/20*sp.moment r.v.b ≤ booked sp.moment r P φ := by
  have h : sp.moment (fun z => vPart r ξ ν νj z + rates r.v (33/20) 0 z) ≤
      sp.moment (right r P φ) := Fund.moment_mono_pos sp (fun _ hz hu => hv hm hz hu)
  rw [sp.moment_add,v_sum] at h
  rw [booked_eq]
  linarith only [h,hc]

theorem u_bound [Nonempty W] (hu : UClause r P) {f : ℝ} (hf : 0 ≤ f) (hf1 : f ≤ 1) :
    body sp.moment r + tc*otherQ sp.moment r + 1.2*mu*f*sp.moment (qImag r) ≤
      booked sp.moment r P (33/20) + 2.08/3 := by
  have h : sp.moment (fun z => uPart r f z + rates r.v (33/20) 0 z) ≤
      sp.moment (fun z => right r P (33/20) z + 2.08) :=
    Fund.moment_mono_pos sp (fun _ hz hv => hu hf hf1 hz hv)
  rw [sp.moment_add,u_sum,sp.moment_add,sp.moment_const] at h
  have hb : dot (bias A) (bias A) ≤ 1/3 := by rw [dot_self]; exact skew_bias_sq_le _
  rw [booked_eq]
  linarith only [h,hb]

end Arbor.LowOE
end
end

section
noncomputable section
namespace Arbor.LowOE

open LowKernel LowRow GlobalTree

variable {W : Type*} [Fintype W] [Nonempty W] {A : W → W → Prop}
    {sp : SpeSplit A (bias A)} {r : Base} {P : ℝ → Spec} {cap : Fin 3 → ℝ}

theorem integrated (x : Book sp r cap) (hl : x.odd r.l 1)
    (hj : x.extra r.j) (hp : ∀ φ, x.buys r.i φ (P φ))
    (hv : VClause r P) (hu : UClause r P) :
    x.highPay (x.pairL oe (-3/5) 0.19 0.625) := by
  obtain ⟨φ,ξ,ν,νj,hm,hφ,hid,hc⟩ := mode_payment x hl
  have ha : 0 ≤ x.a := stdA_nn _ _
  obtain ⟨f,hf,hf1,he⟩ := LowMixed.disc_blend ha
  have hu' : 0 < x.a →
      body sp.moment r + tc*otherQ sp.moment r + 1.2*mu*f*sp.moment (qImag r) ≤
        booked sp.moment r P φ + 2.08/3 := by
    intro hx
    rw [hφ hx]
    exact u_bound sp hu hf hf1
  have hb := combine_ends ha he
    (LowKernel.root_le sp (remA r.v) r.v.b (by norm_num [scaled] : 0 < scaled))
    (v_bound sp hv hm hc) hu'
  change body sp.moment r - 33/20 * x.pairL oe (-3/5) 0.19 0.625 ≤
    booked sp.moment r P φ + 1.30*x.a at hb
  have hi : x.m r.i - φ*x.l r.i + sp.moment (P φ) ≤ cap r.i := hp φ
  have hn : x.m r.j - 1*x.l r.j + sp.moment (negCash r) ≤ cap r.j := hj
  change x.amount - 33/20*x.pairL oe (-3/5) 0.19 0.625 +
    sp.moment (rates r.v (33/20) 0) ≤ r.cost sp.moment cap
  rw [Base.cost_eq,Book.amount,stdM]
  unfold booked body at hb
  linarith only [hi,hn,hb,hid,hl.1.1,hl.1.2.1,hl.1.2.2.1]

theorem oe_of_point (sp : SpeSplit A (bias A)) (r : Base) (cap : Fin 3 → ℝ)
    (h : PointLaw r) : OeOK sp r cap := by
  intro x hl hj hai haj hc hp
  obtain ⟨P,hp',hP⟩ := obtain_fee x hp hai
  obtain ⟨hv,hu⟩ := h hP hl.1.2.2.2 hl.2 hai haj hc
  exact integrated x hl hj hp' hv hu

end Arbor.LowOE
end
end

section
noncomputable section
namespace Arbor.LowRow
open GlobalTree

universe u v

theorem need_pair : NeedPair.{v} := by
  intro W _ _ A sp r cap
  exact PairPay.pairOK sp r cap

theorem need_active : NeedActive.{v} := by
  intro W _ _ A sp r cap
  exact active_ok sp r cap

theorem need_oe (h : ∀ r, LowOE.PointLaw r) : NeedOe.{v} := by
  intro W _ _ A sp r cap
  exact LowOE.oe_of_point sp r cap (h r)

theorem low_pair (hf : NeedFull.{v}) (ho : ∀ r, LowOE.PointLaw r) :
    LowCase.{v} :=
  low_of_four hf need_pair (need_oe ho) need_active

theorem close_pair {V : Type u} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (ht : T.IsTree)
    (hR : ReflectCase.{v}) (hW : WideCase.{v}) (hf : NeedFull.{v})
    (ho : ∀ r, LowOE.PointLaw r) : Goal.{u,v} T :=
  goal_of_three_cases T ht hR (low_pair hf ho) hW

end Arbor.LowRow
end
end

section
noncomputable section
namespace Arbor.Wide
open Finset GlobalTree OrientSign

variable {n : ℕ} {r : Frame n} {d : Fin n → Bool} {g ω : ℝ}

theorem counts (d : Fin n → Bool) (ho : Odd n)
    (hh : (∑ i, bandSign (d i)) = grandBit (Fintype.card (Fin n))) :
    (posIndices d).card = (negIndices d).card + 1 ∧
    (posIndices d).card + (negIndices d).card = n := by
  have ha := split_sum d (fun _ => (1:ℝ))
  have hb := signed_sum d (fun _ => (1:ℝ))
  rw [Fintype.card_fin,grandBit,ite_eq_left ho] at hh
  simp only [mul_one, sum_const, nsmul_eq_mul,card_univ,Fintype.card_fin] at ha hb
  rw [hh] at hb
  constructor
  · have he : ((posIndices d).card : ℝ) = (negIndices d).card + (1:ℝ) := by linarith
    exact_mod_cast he
  · exact_mod_cast ha.symm

theorem live_count (u : Fin n → Chart) (d : Fin n → Bool) :
    (livePos u d).card + (liveNeg u d).card = (Shape.live (fun i => (u i).shape)).card := by
  have hd : Disjoint (livePos u d) (liveNeg u d) := by
    refine disjoint_left.mpr fun i h1 h2 => ?_
    have a : d i = true := (mem_filter.mp (mem_inter.mp h1).1).2
    have b : d i = false := (mem_filter.mp (mem_inter.mp h2).1).2
    simp [a] at b
  rw [← card_union_of_disjoint hd]
  congr 1
  ext i
  simp only [livePos,liveNeg,posIndices,negIndices,mem_union,mem_inter,mem_filter,mem_univ]
  cases d i <;> simp

theorem live_sum (u : Fin n → Chart) (d : Fin n → Bool) :
    (∑ i, (u i).act) = ((livePos u d).card:ℝ) + ((liveNeg u d).card:ℝ) := by
  rw [← Nat.cast_add,live_count]
  exact Shape.sum_active (fun i => (u i).shape)

theorem separate (hr : r.Legal) (hp : Permit r.stage d ω)
    (ht : Together (nodes r.x)) :
    (livePos r.kids d).card + 1 = (posIndices d).card ∧
    (liveNeg r.kids d).card + 1 = (negIndices d).card ∧
    ∃ i ∈ negIndices d, (r.kids i).entry.a 0 = 0 := by
  obtain ⟨i,hi⟩ := card_eq_one.mp ht.1
  obtain ⟨j,hj⟩ := card_eq_one.mp ht.2
  have h0 : nodes r.x i = Shape.tip := Shape.mem_tips.mp (by rw [hi];simp)
  have h1 : nodes r.x j = Shape.tip.single := Shape.mem_ones.mp (by rw [hj];simp)
  have hpr : (Shape.node n (nodes r.x)).Pruned := hr.pruned
  obtain ⟨hf,hp'⟩ := hp.flags.pair i j h0 h1
  have hn : (Shape.live (nodes r.x))ᶜ = {i} ∪ {j} := by
    rw [hpr.inactive_kids,hi,hj]
  have hz : (r.kids i).entry.a 0 = 0 := congrFun (tip_data (hr.seed.tree i) h0).1 _
  have hx : posIndices d \ Shape.live (nodes r.x) = {j} := by
    rw [sdiff_eq_inter_compl,hn]
    ext a
    simp [posIndices]
    constructor
    · rintro ⟨ha,rfl|h⟩
      · simp [hf] at ha
      · exact h
    · rintro rfl
      simp [hp']
  have hy : negIndices d \ Shape.live (nodes r.x) = {i} := by
    rw [sdiff_eq_inter_compl,hn]
    ext a
    simp [negIndices]
    constructor
    · rintro ⟨ha,h|rfl⟩
      · exact h
      · simp [hp'] at ha
    · rintro rfl
      simp [hf]
  have hh := card_sdiff_add_card_inter (posIndices d) (Shape.live (nodes r.x))
  have hh' := card_sdiff_add_card_inter (negIndices d) (Shape.live (nodes r.x))
  rw [hx, card_singleton, Nat.add_comm] at hh
  rw [hy, card_singleton, Nat.add_comm] at hh'
  exact ⟨hh,hh',i,mem_filter.mpr ⟨mem_univ _,hf⟩,hz⟩

end Arbor.Wide
end
end

section
noncomputable section
namespace Arbor.Wide
open Finset GlobalTree OrientSign

variable {n : ℕ} {r : Frame n} {d : Fin n → Bool} {ω : ℝ}

theorem abs_cols (hr : r.Legal) (s : Finset (Fin n)) :
    |∑ a ∈ s, bandSign (r.t a) * (r.kids a).entry.a 0| ≤ (s.card : ℝ) := by
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  rw [← nsmul_one (s.card : ℕ), ← sum_const]
  refine sum_le_sum fun a _ => ?_
  rw [abs_mul,abs_bandSign,one_mul]
  have he : (r.kids a).entry.a 0 = 0 ∨ (r.kids a).entry.a 0 = 1 := (hr.seed.tree a).cond_at.1.2.1
  rcases he with h|h <;> simp [h]

theorem j_le (hr : r.Legal) (d : Fin n → Bool) :
    |jCol (posIndices d).card r.kids d r.t| ≤
      1/((posIndices d).card : ℝ) * (negIndices d).card := by
  rw [jCol,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/((posIndices d).card : ℝ))]
  exact mul_le_mul_of_nonneg_left (abs_cols hr _) (by positivity)

theorem j_strict (hr : r.Legal) (hp : Permit r.stage d ω)
    (ht : Together (nodes r.x))
    (hn : (negIndices d).card = 2) :
    |jCol 3 r.kids d r.t| ≤ 1/3 := by
  obtain ⟨_,_,i,hi,h0⟩ := separate hr hp ht
  have h := abs_cols hr ((negIndices d).erase i)
  have eq : ((negIndices d).erase i).card = 1 := by rw [card_erase_of_mem hi,hn]
  rw [eq,Nat.cast_one] at h
  rw [jCol,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/((3:ℕ):ℝ)),
    ← add_sum_erase _ _ hi,h0,mul_zero,zero_add]
  norm_num
  linarith

theorem shape_count (hr : r.Legal) (hp : Permit r.stage d ω)
    (hf : Odd n) (hn : 5 ≤ n)
    (hc : (∑ i, bandSign (d i)) = grandBit (Fintype.card (Fin n))) :
    Cases (posIndices d).card (livePos r.kids d).card (liveNeg r.kids d).card
      (jCol (posIndices d).card r.kids d r.t) := by
  obtain ⟨hpn,hs⟩ := counts d hf hc
  have h1 : (livePos r.kids d).card ≤ (posIndices d).card :=
    card_le_card inter_subset_left
  have h2 : (liveNeg r.kids d).card ≤ (negIndices d).card :=
    card_le_card inter_subset_left
  have hk : (Shape.node n (nodes r.x)).Pruned := hr.pruned
  have h3 : (livePos r.kids d).card + (liveNeg r.kids d).card =
      (Shape.live (nodes r.x)).card := live_count r.kids d
  have h4 := hk.count
  have h5 := hk.tips_le
  have h6 := hk.ones_le
  have h7 := j_le hr d
  by_cases h : (posIndices d).card = 3
  · have hno : (negIndices d).card = 2 := by omega
    rw [h]
    rw [h,hno] at h7
    have hu : |jCol 3 r.kids d r.t| ≤ 2/3 := h7.trans (by norm_num)
    refine Or.inl ⟨rfl,?_⟩
    by_cases ht : Together (nodes r.x)
    · obtain ⟨hp',hn',_⟩ := separate hr hp ht
      exact Or.inl ⟨by omega,by omega,j_strict hr hp ht hno⟩
    · unfold Together at ht
      have h8 : ((livePos r.kids d).card = 3 ∧ (liveNeg r.kids d).card = 1) ∨
          ((livePos r.kids d).card = 2 ∧ (liveNeg r.kids d).card = 2) ∨
          ((livePos r.kids d).card = 3 ∧ (liveNeg r.kids d).card = 2) := by omega
      rcases h8 with ⟨h8,h9⟩|⟨h8,h9⟩|⟨h8,h9⟩
      · exact .inr (.inl ⟨h8,h9,hu⟩)
      · exact .inr (.inr (.inl ⟨h8,h9,hu⟩))
      · exact .inr (.inr (.inr ⟨h8,h9,hu⟩))
  · refine Or.inr ⟨by omega,h1,by omega,by omega,h7.trans ?_⟩
    rw [hpn,Nat.cast_add,Nat.cast_one]
    have he : 0 < ((negIndices d).card:ℝ) + 1 := by positivity
    field_simp
    linarith

end Arbor.Wide
end
end

section
noncomputable section
namespace Arbor.Wide
open GlobalTree OrientSign

universe u

variable {n : ℕ} {r : Frame n} {d : Fin n → Bool} {g ω : ℝ}
    {W : Type*} [Fintype W] {A : W → W → Prop} {sp : SpeSplit A (bias A)}

theorem ask_wide {p : Chart} {w cap : ℝ} (hs : Serves request sp p w cap) (a : Bool) :
    Offers sp p cap (req p.entry a) := by
  cases a
  · refine hs.minus.restrict (fun _ _ _ => True.intro) ?_
    rintro θ _ ⟨j,⟨rfl,rfl⟩,rfl⟩
    refine ⟨_,⟨9/20,⟨.inr rfl,rfl⟩,rfl⟩,?_⟩
    intro z _ _
    unfold negFee outNeg
    linarith only [sq_nonneg (p.entry.F z)]
  · exact hs.plain

theorem config_of_frame (hr : r.Legal) (hf : Fits plan r)
    (hs : Seal r.stage d g ω) (hp : plan.permit r.stage d ω)
    (ho : Odd n) (hn : 5 ≤ n) :
    Config (posIndices d).card d r.t r.kids (r.tree d g).entry r.χ ω := by
  have va : (r.tree d g).entry.a 0 = 1 :=
    hs.inside.1.trans (ite_eq_left ho)
  have hw : 20/9 ≤ ω := Permit.odd hp ho
  have hh : Rule r := hf.row
  refine ⟨hr.seed.close_valid hs.inside,va,rfl,hh.basic,hw,?_,live_sum _ _,?_⟩
  · intro i h
    exact (dead_data (p := r.kids i) (hr.seed.tree i) (hr.children i).pruned h).symm
  · exact shape_count hr hp ho hn hs.count

theorem wide_reduce (h : Reduction.{u}) : WideCase.{u} := by
  intro n r d g ω hr hf hs hp ha ho hn W _ _ A sp cap hk
  have hc := config_of_frame hr hf hs hp ho hn
  have offers := h hc sp cap (fun i => ask_wide (hk i) (d i))
  have hpr : (Shape.node n (nodes r.x)).Pruned := hr.pruned
  have hl := hpr.bound
  have hnle := not_leaf_of_some (r := r) d g (by omega)
  exact Serves.of_odd hc.one ha hnle (offers _ (.inl rfl)) (offers _ (.inr (.inl rfl)))
    (offers _ (.inr (.inr rfl)))

end Arbor.Wide
end
end

section
noncomputable section
namespace Arbor
open GlobalTree

universe u v

theorem complete_reflect : ReflectCase.{v} := by
  intro n r d g ω hr hf hs hp ha hn hm W _ _ A sp cap hk
  exact Reflect.frame_serves hr hf hs hp ha hn hm hk

theorem complete_full : LowRow.NeedFull.{v} := by
  intro W _ _ A sp r cap
  exact LowMixed.full_ok

theorem tree_of_tables (hw : Wide.Tables) (ho : ∀ r, LowOE.PointLaw r)
    {V : Type u} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (ht : T.IsTree) : Goal.{u,v} T :=
  LowRow.close_pair T ht complete_reflect (Wide.wide_reduce (Wide.reduce hw)) complete_full ho

end Arbor
end
end

section
noncomputable section
namespace Arbor.LowOE
open Fund GlobalTree LowKernel LowRow

variable {r : Base} {P : ℝ → Spec} {z φ ξ ν νj : ℝ}

theorem Setup.region (h : Setup r) (hz : 0 < z) (hu : z ≤ q) :
    Region z r.D ((negative r).x z) ((unsigned r).x z) (award r z) :=
  region_of r h.lb hz hu

theorem Setup.v_piece (h : Setup r) (hp : Provides r P) (hv : VReal)
    (hm : Mode φ ξ ν νj) (hz : 0 < z) (hu : z ≤ q) :
    (remA r.v z + z*(negative r).b z)^2/(24*z) +
      mu*(1+1.85*remA r.v z + 2.45*z*(negative r).b z)^2 + ξ*(0.625*(remA r.v z)^2/z) +
      νj*(negative r).b z - ν*(unsigned r).b z + sigma z*((unsigned r).a z)^2 ≤
      reRoom r (P φ z) z + mu := by
  have hP : PaysAt z φ ((unsigned r).x z) ((unsigned r).e z) ((unsigned r).a z) (P φ z) :=
    hp φ hm.val.2.1 z hz hu
  have hh := hv (e := (negative r).e z) (h.region hz hu) hP hm
  dsimp only at hh
  rw [← h.expandR] at hh
  have hB (v : Entry) : v.x z + v.e z = v.b z := by rw [Entry.e,add_sub_cancel]
  rw [hB,hB] at hh
  exact hh

theorem Setup.v_clause (h : Setup r) (hp : Provides r P) (hv : VReal) :
    VClause r P := by
  intro φ ξ ν νj z hm hz hu
  have he := h.v_piece hp hv hm hz hu
  have hi := v_imag hz hu (r.x_bound hz hu).1 (r.x_bound hz hu).2
    (eps_sign r) hm.val.2.2.2.2.2.1 (h.order_F hz) (r.v.b z)
  have hb := h.bill P φ hz hu
  unfold vIm at hi
  rw [h.vanish] at hi
  rw [Setup.aux_eq_oe, h.real, h.imag]
  unfold rates
  unfold imRoom at hb
  simp only [negative,unsigned] at he hi hb ⊢
  linarith only [he,hi,hb]

theorem Setup.u_piece (h : Setup r) (hp : Provides r P)
    (hz : 0 < z) (hu : z ≤ q) :
    (remA r.v z + z*(negative r).b z)^2/(24*z) + tc*(1+remA r.v z)^2 ≤
      reRoom r (P (33/20) z) z + 1.341 := by
  have hP : PaysAt z (33/20) ((unsigned r).x z) ((unsigned r).e z)
      ((unsigned r).a z) (P (33/20) z) := hp _ le_rfl z hz hu
  have hh := u_real (e := (negative r).e z) (h.region hz hu) hP
  dsimp only at hh
  rw [← h.expandR] at hh
  have hB (v : Entry) : v.x z + v.e z = v.b z := by rw [Entry.e,add_sub_cancel]
  rw [hB] at hh
  exact hh

theorem Setup.u_clause (h : Setup r) (hp : Provides r P) : UClause r P := by
  intro f z hf hf1 hz hu
  have he := h.u_piece hp hz hu
  have hi := u_imag hz hu (r.x_bound hz hu).1 (r.x_bound hz hu).2
    (eps_sign r) hf hf1 (r.v.b z) (diffJ r z)
  have hb := h.bill P (33/20) hz hu
  unfold uIm at hi
  rw [Setup.aux_eq_oe,h.imag]
  unfold rates
  unfold imRoom at hb
  linarith only [he,hi,hb,C_lower hz.le,sq_nonneg ((negative r).F z)]

theorem point_of_v (hv : VReal) (r : Base) : PointLaw r := by
  intro P hp hl ha hi hj hc
  have h : Setup r := ⟨hl,ha,hi,hj,hc⟩
  exact ⟨h.v_clause hp hv,h.u_clause hp⟩

end Arbor.LowOE
end
end

section
namespace Arbor.Wide
open Box

theorem all_tables : Tables := by
  intro g s h u
  cases g <;> cases s <;> cases h <;> cases u
  · exact sol0000
  · exact sol0001
  · exact sol0100
  · exact sol0101
  · exact sol0010
  · exact sol0011
  · exact sol0110
  · exact sol0111
  · exact sol0020
  · exact sol0021
  · exact sol0120
  · exact sol0121
  · exact sol0030
  · exact sol0031
  · exact sol0130
  · exact sol0131
  · exact sol1000
  · exact sol1001
  · exact sol1100
  · exact sol1101
  · exact sol1010
  · exact sol1011
  · exact sol1110
  · exact sol1111
  · exact sol1020
  · exact sol1021
  · exact sol1120
  · exact sol1121
  · exact sol1030
  · exact sol1031
  · exact sol1130
  · exact sol1131
  · exact sol2000
  · exact sol2001
  · exact sol2100
  · exact sol2101
  · exact sol2010
  · exact sol2011
  · exact sol2110
  · exact sol2111
  · exact sol2020
  · exact sol2021
  · exact sol2120
  · exact sol2121
  · exact sol2030
  · exact sol2031
  · exact sol2130
  · exact sol2131
  · exact sol3000
  · exact sol3001
  · exact sol3100
  · exact sol3101
  · exact sol3010
  · exact sol3011
  · exact sol3110
  · exact sol3111
  · exact sol3020
  · exact sol3021
  · exact sol3120
  · exact sol3121
  · exact sol3030
  · exact sol3031
  · exact sol3130
  · exact sol3131
  · exact sol4000
  · exact sol4001
  · exact sol4100
  · exact sol4101
  · exact sol4010
  · exact sol4011
  · exact sol4110
  · exact sol4111
  · exact sol4020
  · exact sol4021
  · exact sol4120
  · exact sol4121
  · exact sol4030
  · exact sol4031
  · exact sol4130
  · exact sol4131

universe v

theorem complete : Reduction.{v} := reduce all_tables

end Arbor.Wide
end
