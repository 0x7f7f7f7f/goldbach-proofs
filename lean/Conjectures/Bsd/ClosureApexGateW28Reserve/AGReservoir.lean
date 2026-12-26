import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase16
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGPrices
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase05
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase02
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase17

/- SPDX-License-Identifier: Apache-2.0
   Adapted from OpenAI, openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Each section below identifies its upstream module. -/

/- OAI.NumberTheory.RankCircuits.PF.Listings -/
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

open Filter Topology
variable {S : Scene} {K : Type} [Field K]

def N (n : ℕ) : ℝ := n + 1
def date (n : ℕ) : ℕ := (n+1)^8
def η (n : ℕ) : ℝ := (N n ^ 4)⁻¹
def κ (n : ℕ) : ℝ := N n ^ 6

lemma Npos (n) : 0 < N n := by unfold N; positivity
lemma date_pos (n) : 0 < date n := by unfold date; positivity
lemma ηpos (n) : 0 < η n := by unfold η; have := Npos n; positivity
lemma κpos (n) : 0 < κ n := by unfold κ; have := Npos n; positivity

lemma large_N : Tendsto N atTop atTop :=
  tendsto_atTop_mono (fun n => by unfold N; linarith) tendsto_natCast_atTop_atTop

lemma large_date : Tendsto date atTop atTop :=
  (tendsto_pow_atTop (by decide : (8:ℕ) ≠ 0)).comp (tendsto_add_atTop_nat 1)

lemma date_eq (n) : (date n : ℝ) = N n ^ 8 := by simp [date,N]

lemma log_date (n) : log (date n) ≤ 8 * N n := by
  rw [date_eq, Real.log_pow]
  norm_num; linarith [Real.log_le_sub_one_of_pos (Npos n)]

lemma small_η : Tendsto η atTop (𝓝 0) :=
  ((tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp large_N).inv_tendsto_atTop

def phase (C : Chart S) (c : ℝ) (n : ℕ) : Temp C.P :=
  ⟨min (max 0 (c / date n)) C.P.μ, le_min (le_max_left ..) C.P.μpos.le, min_le_right ..⟩

lemma phase_eventually (C : Chart S) {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ n in atTop, (phase C c n).val = c / date n := by
  have t : Tendsto (fun n => c / (date n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp large_date)
  filter_upwards [t.eventually (ge_mem_nhds C.P.μpos)] with n hn
  dsimp [phase]
  rw [max_eq_right (by positivity),min_eq_left hn]

lemma phase_zero (C : Chart S) (n) : phase C 0 n = C.P.frozen :=
  Subtype.ext (by simp [phase,Market.frozen,C.P.μpos.le])

lemma phase_pos (C : Chart S) {c : ℝ} (hc : 0 < c) (n) : 0 < (phase C c n).val := by
  dsimp [phase]; exact lt_min ((show 0 < c / (date n:ℝ) from by exact div_pos hc (Nat.cast_pos.mpr (date_pos n))).trans_le
    (le_max_right ..)) C.P.μpos

structure Listing (S : Scene) (K : Type) [Field K] where
  I : Type
  [fintype : Fintype I]
  menu : I → Menu S K

instance (l : Listing S K) : Fintype l.I := l.fintype

variable (C : Chart S) (n : ℕ)

def Card.stock (g : Card S K) : Bundle C.Site K :=
  (g.rate / κ n) • lot (dpack ((g.round (date n)).lay.map (C.name ∘ g.site))
    (g.round (date n)).nonzero (g.round (date n)).integral)

def Menu.game (m : Menu S K) : Game C.Site K (Option m.I) where
  lot a := a.elim 0 (fun i => (m.card i).stock C n)
  nn := by
    rintro (_|i)
    · exact le_rfl
    · exact smul_nonneg (div_nonneg (m.card i).pos.le (κpos n).le) (lot_nn _)
  score a := (a.elim m.floor (fun i => (m.card i).score (date n))) / κ n

namespace Listing
variable (l : Listing S K)

abbrev Acts := (i : l.I) → Option (l.menu i).I

instance : Fintype l.Acts := Fintype.ofFinite _

def game : Game C.Site K l.Acts where
  lot a := ∑ i, ((l.menu i).game C n).lot (a i)
  nn _ := Finset.sum_nonneg (fun i _ => ((l.menu i).game C n).nn _)
  score a := ∑ i, ((l.menu i).game C n).score (a i)

def empty : Listing S K := ⟨Empty, Empty.elim⟩

def pay (c : ℝ) : Listing S K := ⟨l.I,fun i => (l.menu i).pay c⟩

lemma pay_lot (c : ℝ) : ((l.pay c).game C n).lot = (l.game C n).lot := rfl

end Listing

abbrev LocalPrice (C : Chart S) (a : Air K) (c : ℝ) (n : ℕ) :=
  QPrice C.Site a.v a.na (c / date n)

abbrev Air.State (a : Air K) (S : Scene) (c : ℝ) := PF.State S a.v a.na c

abbrev Air.Rep (a : Air K) (S : Scene) (c : ℝ) := PF.Rep S a.v a.na c

variable (a : Air K) {c : ℝ}

def Air.mark (p : LocalPrice C a c n) : a.State S c :=
  ⟨date n,date_pos n,p.pull C.name⟩

lemma Menu.reward (m : Menu S K) (p : LocalPrice C a c n) (j) :
    κ n * (m.game C n).reward (a.ticket p) j = m.action a.σ (a.mark C n p) j := by
  cases j with
  | none =>
    simp only [Game.reward,game,Option.elim_none,map_zero,action]
    have := κpos n; field_simp <;> simp
  | some i =>
    simp only [Game.reward,game,Option.elim_some,action,Card.stock,map_smul,Air.ticket_pack,
      smul_eq_mul,Card.play,Round.cost,Air.mark]
    have cancel (d r m x : ℝ) (hd : 0 < d) :
        d * (r / d * x + m / d) = m + r * x := by
      field_simp
      ring
    erw [Layout.map_comp]
    exact cancel (κ n) (m.card i).rate ((m.card i).score (date n)) _ (κpos n)

lemma Listing.play (l : Listing S K) (p : LocalPrice C a c n) :
    κ n * (l.game C n).play (a.ticket p) = ∑ i, (l.menu i).play a.σ (a.mark C n p) := by
  have he (j) : κ n * (l.game C n).reward (a.ticket p) j =
      ∑ i, (l.menu i).action a.σ (a.mark C n p) (j i) := by
    simp_rw [← Menu.reward]
    simp only [Game.reward,game,map_sum,← Finset.mul_sum, Finset.sum_add_distrib]

  choose b hb using fun i => Finite.exists_max ((l.menu i).action a.σ (a.mark C n p))
  apply le_antisymm
  · rw [← le_div_iff₀' (κpos n)]
    refine ciSup_le (fun j => (le_div_iff₀' (κpos n)).mpr ?_)
    rw [he]
    exact Finset.sum_le_sum fun i _ => Menu.le_play ..
  · apply le_trans _ (mul_le_mul_of_nonneg_left ((l.game C n).le_play _ b) (κpos n).le)
    rw [he]
    exact Finset.sum_le_sum fun i _ => ciSup_le (hb i)

lemma Card.format_date (g : Card S K) :
    ∃ B, ∀ᶠ n in atTop, fmt (g.round (date n)).X ≤ B * N n := by
  obtain ⟨d,hd⟩ := g.format
  refine ⟨|d| * 8, ?_⟩
  filter_upwards [large_date.eventually hd] with n hn
  have h := Real.log_nonneg (by exact_mod_cast date_pos n : 1 ≤ (date n : ℝ))
  rw [fmt]
  linarith only [hn,mul_le_mul_of_nonneg_right (le_abs_self d) h,
    mul_le_mul_of_nonneg_left (log_date n) (abs_nonneg d)]

lemma Listing.small (l : Listing S K) :
    ∃ B, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ j,
      bulk ((l.game C n).lot j) ≤ B * (N n / κ n) := by
  have one (m : Menu S K) (i : Option m.I) :
      ∃ B, ∀ᶠ n in atTop, bulk ((m.game C n).lot i) ≤ B * (N n / κ n) := by
    cases i with
    | none => exact ⟨0, .of_forall fun _ => by simp [Menu.game]⟩
    | some i =>
      obtain ⟨d,h⟩ := (m.card i).format_date

      refine ⟨(m.card i).rate * d, ?_⟩
      filter_upwards [h] with n hn
      simp only [Menu.game,Option.elim_some,Card.stock,map_smul,smul_eq_mul,bulk_pack]
      have := κpos n
      have hp := (m.card i).pos
      apply (mul_le_mul_of_nonneg_left hn (div_nonneg hp.le this.le)).trans_eq
      ring
  choose g hg using fun (j : l.Acts) i => one (l.menu i) (j i)
  obtain ⟨b,hb⟩ := (Set.finite_range fun j => ∑ i, g j i).bddAbove
  refine ⟨|b|, abs_nonneg _, eventually_all.mpr fun j => ?_⟩
  filter_upwards [eventually_all.mpr (hg j)] with n hn
  simp only [game,map_sum]
  apply (Finset.sum_le_sum (fun i _ => hn i)).trans
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right
    ((hb (Set.mem_range_self j)).trans (le_abs_self _)) (by exact div_nonneg (Npos n).le (κpos n).le)

def compRate : Place K → ℝ → ℝ
  | .arch _ => id
  | .fin _ => fun _ => 0

lemma Listing.compensate (l : Listing S K) (w : Place K) (hc : 0 ≤ c) :
    ∀ᶠ n in atTop, ∀ j,
      (phase C c n).val * (warm w).height (phase C c n) ((l.game C n).lot j) +
        (l.game C n).score j ≤ ((l.pay (compRate w c)).game C n).score j := by
  have menu (m : Menu S K) (j : Option m.I) : ∀ᶠ n in atTop,
      (phase C c n).val * (warm w).height (phase C c n) ((m.game C n).lot j) +
      (m.game C n).score j ≤ ((m.pay (compRate w c)).game C n).score j := by

    cases j with
    | none => exact .of_forall fun _ => by simp [Menu.game,Menu.pay]
    | some i =>
      filter_upwards [large_date.eventually (m.card i).arch,phase_eventually C hc] with n hn hk
      let r := (m.card i).round (date n)
      simp only [Menu.game,Menu.pay,Card.pay,Option.elim_some,Card.stock,map_smul,
        smul_eq_mul,Air.height_pack,hk]
      let v w := ((warm w).session (phase C c n)).ht ((warm w).σ ∘ r.tensor)
      have est w b (h : ∀ x, (warm w).v ((warm w).σ (r.tensor x)) ≤ exp b) : v w ≤ b :=
        ((warm w).session _).ht_le ((warm w).nz r.nonzero) h
      cases w with
      | arch σ =>
        have high := est (.arch σ) _ (hn σ)
        dsimp only [compRate,id]
        rw [← mul_assoc]
        apply (add_le_add (mul_le_mul_of_nonneg_left high
          (by have := κpos n; have hp := (m.card i).pos; positivity)) (le_rfl)).trans
        apply le_of_eq
        have h1 := (m.card i).pos
        have h2 := κpos n
        have h3 : 0 < (date n : ℝ) := by exact_mod_cast date_pos n
        field_simp
        ring
      | fin e =>
        have high := est (.fin e) 0 fun x => by
          rw [Real.exp_zero]
          exact finEmb_norm_le_one e.2 ⟨_,r.integral x⟩
        dsimp only [compRate]
        have := κpos n
        have hp := (m.card i).pos
        have hd := date_pos n
        rw [zero_mul,add_zero]
        exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hp.le this.le) high))

  apply eventually_all.mpr
  intro j
  filter_upwards [eventually_all.mpr fun i => menu (l.menu i) (j i)] with n hn
  simp only [game,pay,map_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => hn i

end OAI.NumberTheory.RankCircuits.PF
end
end

/- OAI.NumberTheory.RankCircuits.PF.Books -/
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

open Filter Topology
variable {S : Scene} {K : Type} [Field K]

open scoped Classical

lemma height_line {D V : Type} {P : Market V D} (a : Air K) (k : Temp P) (x y) :
    a.height k (line K x y) = 0 := by
  rw [line,map_smul,Air.height_pack]
  have e : (⨆ i, (a.session k).v ((a.σ ∘ wire Bool K) i)) = 1 := by
    apply le_antisymm
    · refine ciSup_le (fun i => ?_)
      simp only [Function.comp_apply,wire]
      split <;> simp
    · apply le_trans _ (le_ciSup (Set.finite_range _).bddAbove (true,true))
      simp [wire]
  rw [Session.ht,e,Real.log_one,smul_zero]

lemma wire_height (C : Chart S) (a : Air K) (k : Temp C.P) (μ : Toss C.Move) (r) :
    a.height k ((C.reservoir K r).stock μ) = 0 := by
  simp only [Chart.reservoir,Game.stock,Toss.linear]
  refine Eq.trans (μ.avg_congr ?_) (μ.const _)
  intro m _
  cases m <;> simp [Chart.wires,Chart.base,Chart.lineV,height_line]

lemma wire_bound (K : Type) [Field K] (C : Chart S) :
    ∃ B, 0 ≤ B ∧ ∀ r μ, bulk ((C.reservoir K r).stock μ) ≤ B := by
  obtain ⟨b,h⟩ := (Set.finite_range (fun m => bulk (C.wires K m))).bddAbove
  refine ⟨|b|,abs_nonneg _,fun r μ => ?_⟩
  rw [Game.stock,Toss.linear]
  exact μ.le (fun i => (h (Set.mem_range_self i)).trans (le_abs_self _))

variable [NumberField K]

inductive Valid : Air K → ℝ → Prop
  | base : Valid (cold K) 0
  | place (w : Place K) {c} (hc : 0 < c) : Valid (warm w) c

lemma Valid.nn {a : Air K} {c} (h : Valid a c) : 0 ≤ c := by cases h; rfl; positivity
lemma Valid.mode {a : Air K} {c} (h : Valid a c) : Mode a.σ a.v a.na c := by
  cases h with
  | base => exact Mode.cold (arch0 K)
  | place w hc =>
    cases w with
    | arch σ => exact Mode.arch σ _ hc
    | fin e => exact Mode.fin e.2 _ hc

variable (C : Chart S)

lemma solo_compare {a : Air K} {c} (hv : Valid a c) :
    ∃ D, ∀ᶠ n in atTop, ∀ μ,
      |(C.reservoir K (η n)).solo a (phase C c n) μ -
        (C.reservoir K (η n)).solo (cold K) C.P.frozen μ| ≤ D / date n := by
  cases hv with
  | base => exact ⟨0, .of_forall fun _ _ => by simp [phase_zero]⟩
  | @place w c hc =>
    obtain ⟨s,hs⟩ : ∃ s, w ∈ spots s := by
      cases w with
      | arch => exact ⟨∅,by simp⟩
      | fin e => exact ⟨{e},by simp⟩
    obtain ⟨B,hB,bd⟩ := wire_bound K C
    let d := c * C.P.tax * B
    have dn : 0 ≤ d := by unfold d; have := C.P.tax_pos; positivity
    refine ⟨((spots s).card + 1) * d, ?_⟩

    filter_upwards [phase_eventually C hc.le] with n hn μ
    let x := (C.reservoir K (η n)).stock μ
    have hx := (C.reservoir K (η n)).stock_nn μ
    have err (v) :
        0 ≤ ((cold K).Q C.P.frozen x + d / date n) - (warm v).Q (phase C c n) x := by
      have := (warm v).Q_upper (phase C c n) hx
      rw [wire_height,hn] at this
      unfold d
      have hn' := mul_le_mul_of_nonneg_left (bd (η n) μ)
        (show 0 ≤ c / (date n:ℝ) * C.P.tax by have := C.P.tax_pos; positivity)
      simp only [div_eq_mul_inv] at hn' this ⊢
      linarith only [this,hn']
    have one := Finset.single_le_sum (fun v _ => err v) hs
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const (b := d / date n), nsmul_eq_mul] at one
    simp only [Game.solo,add_sub_add_right_eq_sub]
    change |(warm w).Q _ x - (cold K).Q _ x| ≤ _
    have hprod := Air.Q_product _ (phase_pos C hc n) s (show 0 ≤ x from hx)
    have hp : 0 ≤ d / (date n:ℝ) := by positivity
    have hp' := mul_nonneg (Nat.cast_nonneg (α := ℝ) (spots s).card) hp
    have he := err w
    simp only [div_eq_mul_inv] at one he hp hp' ⊢
    rw [abs_le]
    constructor <;> linarith only [he,one,hprod,hp,hp']

def baseline (K : Type) [Field K] [NumberField K] (n : ℕ) :=
  (C.reservoir K (η n)).pot (Game.zero C.Site K) (cold K) C.P.frozen

def book (a : Air K) (c : ℝ) (l : Listing S K) (n : ℕ) : ℝ :=
  κ n * ((C.reservoir K (η n)).pot (l.game C n) a (phase C c n) -
    baseline C K n)

lemma κ_small (D : ℝ) : Tendsto (fun n => κ n * (D / date n)) atTop (𝓝 0) := by
  have e n : κ n * (D / date n) = D / N n ^ 2 := by
    have h := Npos n
    rw [κ,date_eq]; field_simp
  simp_rw [e]
  exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide)).comp large_N)

lemma book_empty {a : Air K} {c} (hv : Valid a c) :
    Tendsto (book C a c Listing.empty) atTop (𝓝 0) := by
  obtain ⟨D,hD⟩ := solo_compare C hv
  apply squeeze_zero_norm' (a := fun n => κ n * (D / date n)) _ (κ_small D)
  filter_upwards [hD] with n hn
  let G := C.reservoir K (η n)
  let H := (Listing.empty (K := K)).game C n
  let k := phase C c n
  have e (μ ν) : G.winnings H a k μ ν = G.solo a k μ := by
    have h1 : H.lot = fun _ => 0 := by
      funext i
      simp [H,Listing.game,Listing.empty]
      exact Finset.sum_eq_zero fun j _ => Empty.elim j
    have h2 : H.score = fun _ => 0 := by
      funext i
      simp [H,Listing.game,Listing.empty]
      exact Finset.sum_eq_zero fun j _ => Empty.elim j
    simp [Game.winnings,Game.solo,Game.stock,h1,h2,Toss.const]
  rw [book, Real.norm_eq_abs,abs_mul, abs_of_pos (κpos n)]
  apply mul_le_mul_of_nonneg_left _ (κpos n).le
  obtain ⟨μ,ν,he⟩ := G.pot_attained H a k
  obtain ⟨v,hv⟩ := G.solo_attained (cold K) C.P.frozen

  unfold baseline
  rw [abs_le]
  constructor <;> linarith only [he,hv,(abs_le.mp (hn v)).1,(abs_le.mp (hn μ)).2,
    e μ ν,e v ν,G.solo_le (cold K) C.P.frozen μ,G.le_pot H a k v ν]

lemma book_product (l : Listing S K) {c} (hc : 0 < c) (n : ℕ) (s : Finset (FinPlace K)) :
    ∑ _ ∈ spots s, book C (cold K) 0 l n ≤ ∑ w ∈ spots s, book C (warm w) c l n := by
  simp only [book,phase_zero,← Finset.mul_sum,Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (κpos n).le
  exact sub_le_sub (Game.pot_product _ _ _ (phase_pos C hc n) s) (le_refl _)

lemma book_upper (l : Listing S K) {c} (hc : 0 < c) (w : Place K) {δ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, book C (warm w) c l n ≤
      book C (cold K) 0 (l.pay (compRate w c)) n + δ := by
  obtain ⟨B,_,hB⟩ := wire_bound K C
  obtain ⟨b,bn,hb⟩ := l.small C
  let D := c * C.P.tax * (B+b)
  filter_upwards [l.compensate C w hc.le, phase_eventually C hc.le, hb,
    (κ_small D).eventually (ge_mem_nhds hδ)] with n cost temp bd small
  let G := C.reservoir K (η n)
  let H := l.game C n
  let H' : Game _ _ l.Acts := (l.pay (compRate w c)).game C n
  let k := phase C c n
  obtain ⟨μ,ν,eq⟩ := G.pot_attained H (warm w) k
  have le := G.le_pot H' (cold K) C.P.frozen μ ν

  rw [Game.winnings,show H'.stock = H.stock from rfl] at le
  have charge :
      k.val * (warm w).height k (H.stock ν) + ν.avg H.score ≤ ν.avg H'.score := by
    rw [Game.stock,Toss.linear, ← Toss.mul, ← Toss.add]
    exact ν.mono cost
  have size : bulk (G.stock μ + H.stock ν) ≤ B+b := by
    rw [map_add]
    apply add_le_add (hB _ _)
    rw [Game.stock,Toss.linear]
    apply le_trans (ν.le bd)
    have : N n ≤ κ n := le_self_pow₀ (by unfold N; linarith) (by decide)
    exact mul_le_of_le_one_right bn (by exact (div_le_one (κpos n)).mpr this)
  have up := (warm w).Q_upper k (add_nonneg (G.stock_nn μ) (H.stock_nn ν))
  have zero : (warm w).height k (G.stock μ) = 0 := wire_height ..
  rw [map_add,zero,zero_add,mul_add,← mul_assoc _ C.P.tax] at up
  have error : k.val * C.P.tax * bulk (G.stock μ + H.stock ν) ≤ D / date n := by
    unfold D
    apply (mul_le_mul_of_nonneg_left size (mul_nonneg k.property.1 C.P.tax_pos.le)).trans_eq
    rw [show k.val = _ from temp]
    ring

  have bound : G.pot H (warm w) k ≤ G.pot H' (cold K) C.P.frozen + D / date n := by
    rw [Game.winnings] at eq
    linarith only [eq,le,charge,error,up]
  rw [book,book,phase_zero]
  change κ n * (G.pot H (warm w) k - _) ≤ κ n * (G.pot H' (cold K) C.P.frozen - _) + _
  linarith only [mul_le_mul_of_nonneg_left bound (κpos n).le,small]

lemma slack (b d : ℝ) :
    ∀ᶠ n in atTop, b * (N n / κ n) + d / date n ≤ η n / 10 := by
  have t : Tendsto (fun n => b / N n + d * η n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := b) |>.div_atTop large_N).add (small_η.const_mul d)
  filter_upwards [t.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/10))] with n hn
  have h := mul_le_mul_of_nonneg_right hn (ηpos n).le
  rw [show 1/10 * η n = η n / 10 by ring] at h
  apply h.trans_eq'
  have hp := Npos n
  rw [date_eq,κ,η]; field_simp

lemma book_difference {a : Air K} {c} (hv : Valid a c)
    (l l' : Listing S K) :
    ∀ᶠ n in atTop, ∃ p : LocalPrice C a c n, C.Sound p.dist (η n) ∧
      book C a c l n - book C a c l' n ≤
        (∑ i, (l.menu i).play a.σ (a.mark C n p)) -
        (∑ i, (l'.menu i).play a.σ (a.mark C n p)) + η n := by
  obtain ⟨D,hD⟩ := solo_compare C hv
  obtain ⟨b,hb,e⟩ := l.small C
  obtain ⟨b',hb',e'⟩ := l'.small C
  filter_upwards [hD,e,e',slack (C.P.spread * (b+b')) (2*D),
    small_η.eventually (ge_mem_nhds C.pos),phase_eventually C hv.nn] with n bd s s' err small temp

  have diff := Game.difference (C.reservoir K (η n)) (l.game C n) (l'.game C n)
    a (phase C c n) (B := (b+b') * (N n / κ n))
    (fun j => (s j).trans (mul_le_mul_of_nonneg_right (by exact le_add_of_nonneg_right hb') (div_nonneg (Npos n).le (κpos n).le)))
    (fun j => (s' j).trans (mul_le_mul_of_nonneg_right (by exact le_add_of_nonneg_left hb) (div_nonneg (Npos n).le (κpos n).le)))
    (sub_lt_self _ (by exact div_pos (ηpos n) (κpos n) : 0 < η n / κ n))
  rw [temp] at diff
  obtain ⟨p,μ,near,maximal,val⟩ := diff
  have stay : μ .stay ≠ 0 := C.interior (K := K) μ (ηpos n) small (fun ν => by
    have h₁ := near ν
    have h₂ := (abs_le.mp (bd μ)).2
    have h₃ := (abs_le.mp (bd ν)).1
    simp only [div_eq_mul_inv] at err h₁ h₂ h₃
    linarith only [err,h₁,h₂,h₃])
  refine ⟨p,C.sound a p (ηpos n).le (μ.maximal maximal stay), ?_⟩
  rw [← Listing.play, ← Listing.play]
  unfold book
  have h := mul_le_mul_of_nonneg_left val (κpos n).le
  rw [mul_sub, mul_div_cancel₀ _ (κpos n).ne'] at h
  linarith only [h]

omit [NumberField K] in
lemma local_nonempty {a : Air K} {c} (hc : 0 ≤ c) (n) : Nonempty (LocalPrice C a c n) := by
  let k : Temp C.P := ⟨C.P.μ,C.P.μpos.le,le_rfl⟩
  let G := Game.zero C.Site K
  obtain ⟨p,_⟩ := G.winner G a k
  let d := (c / date n) / k.val
  have hk : 0 < k.val := C.P.μpos
  unfold LocalPrice
  rw [← show d * k.val = c / date n from div_mul_cancel₀ _ hk.ne']
  exact ⟨p.scale (div_nonneg (by positivity) hk.le)⟩

end OAI.NumberTheory.RankCircuits.PF
end
end

/- OAI.NumberTheory.RankCircuits.PF.Cool -/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

open Filter Topology
variable {S : Scene} {K : Type} [Field K]

open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

lemma cool {D ι : Type} [Fintype D] [Nonempty D]
    {v : AbsoluteValue K ℝ} {na : Bool} {k : ι → ℝ}
    (arch : na = false → ∀ n : ℕ, v n = n)
    (u : Ultrafilter ι) (p : ∀ i, QPrice D v na (k i))
    (hk : Tendsto k u (𝓝 0))
    (z : D) (hb : ∀ x, ∃ B, ∀ᶠ i in u.toFilter, (p i).dist z x ≤ B) :
    ∃ W : Finset D → ℝ, ∃ q : Price W (trivAV K),
      ∀ x y, Tendsto (fun i => (p i).dist x y) u (𝓝 (q.d x y)) := by
  choose B hB using hb
  let b := B z + ∑ x, B x
  have width : ∀ᶠ i in u.toFilter, (p i).width Finset.univ ≤ b := by
    filter_upwards [eventually_all.mpr hB] with i hi
    exact ((p i).width_le_star z _).trans
      (add_le_add (hi z) (Finset.sum_le_sum fun x _ => hi x))

  have entry (c : WithBot ℝ) :
      Tendsto (fun i => scaleBot (k i) c) u (𝓝 (scaleBot 0 c)) := by
    induction c with
    | bot => simp
    | coe x =>
      simp only [scaleBot_coe]
      exact (WithBot.isEmbedding_coe.continuous.tendsto _).comp (hk.mul_const x)
  let val {X : Type} [Finite X] (L : Layout D X) (T) :=
    limUnder u (fun i => (p i).val L T)

  have tend {X : Type} [Finite X] (L : Layout D X) (T) :
      Tendsto (fun i => (p i).val L T) u (𝓝 (val L T)) := by
    have cap (c) : ∀ᶠ i in u.toFilter, scaleBot (k i) c ≤ (↑(1:ℝ) : WithBot ℝ) :=
      (entry c).eventually (ge_mem_nhds (by
        induction c <;> simp [scaleBot]))
    have bv : ∀ᶠ i in u.toFilter, (p i).val L T ∈ Set.Icc ⊥ ((↑(1:ℝ):WithBot ℝ) + (↑(b * fmt X):WithBot ℝ)) := by
      filter_upwards [width,eventually_all.mpr fun x => cap (logBot (v (T x)))] with i hi e
      refine ⟨bot_le,?_⟩
      exact ((p i).val_le_of_entry_le Finset.univ_nonempty (by simp) e).trans
        (add_le_add le_rfl (WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_right hi (fmt_nonneg _))))
    obtain ⟨y,_,hy⟩ := isCompact_Icc.ultrafilter_le_nhds (u.map _) (le_principal_iff.mpr bv)
    exact tendsto_nhds_limUnder ⟨y,hy⟩

  let Q : QPrice D v true 0 := {
    val
    val_eq_bot := by
      intro X _ L T
      constructor
      · intro h
        funext x
        have := le_of_tendsto_of_tendsto' (entry _) (tend L T) fun i => (p i).entry_le_val L T x
        simpa [h] using this
      · rintro rfl
        exact tendsto_nhds_unique (tend L _) (by simp)
    val_tmul := fun L N T U => tendsto_nhds_unique (tend ..)
      (by simpa only [QPrice.val_tmul] using (tend L T).add (tend N U))
    val_smul := fun L c T => tendsto_nhds_unique (tend ..)
      (by simpa only [QPrice.val_smul] using (entry (logBot (v c))).add (tend L T))
    mono_kernel := by
      intro X Y _ _ L M T U f hf hi h
      cases na
      · have a := arch rfl (Fintype.card Y + 1)
        have z0 : scaleBot 0 (logBot (v (Fintype.card Y + 1:ℕ))) = 0 := by
          rw [a, logBot_of_ne_zero (by positivity), scaleBot_coe, zero_mul, WithBot.coe_zero]
        rw [← zero_add (val L T), ← z0]
        refine le_of_tendsto_of_tendsto' (tend ..) ((entry _).add (tend ..)) (fun i => ?_)
        refine (p i).bounded_kernel _ hf (fun x => ColumnBound.false_iff.mpr ?_) h
        rw [a]
        exact (Finset.sum_le_sum (fun y _ => ColumnBound.true_iff.mp (hi x) y)).trans (by simp)
      · exact le_of_tendsto_of_tendsto' (tend ..) (tend ..) (fun i => (p i).mono_kernel hf hi h)
    binary := by
      intro _ _
      refine ⟨b*log 2, ?_⟩
      intro X _ L _ T U
      refine le_of_tendsto_of_tendsto (tend ..) (((tend L T).max (tend L U)).add_const _) ?_
      filter_upwards [width] with i hi
      exact ((p i).val_add_le (L := L) Finset.univ_nonempty (by simp) T U).trans
        (add_le_add le_rfl (WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_right hi log2pos.le)))
  }
  have e (x) : scaleBot 0 (logBot (v x)) = logBot (trivAV K x) := by
    rcases eq_or_ne x 0 with rfl | h
    · simp
    rw [logBot_of_ne_zero (v.pos h).ne', scaleBot_coe]
    simp [trivAV,h]
  refine ⟨_, Q.toPrice (trivAV_ultra _) e, fun x y => ?_⟩
  have h := tend (Layout.wire x y Bool) (wire Bool K)
  change Tendsto _ _ (𝓝 (Q.val _ _)) at h
  simp only [QPrice.val_wire,Nat.card_eq_fintype_card,Fintype.card_bool,Nat.cast_ofNat] at h
  have t : Tendsto (fun i => (p i).dist x y * log 2) u (𝓝 (Q.dist x y * log 2)) :=
    WithBot.isEmbedding_coe.tendsto_nhds_iff.mpr h
  change Tendsto _ _ (𝓝 (Q.dist x y))
  simpa [log2pos.ne'] using t.div_const (log 2)

end OAI.NumberTheory.RankCircuits.PF
end
end

/- OAI.NumberTheory.RankCircuits.PF.Relocate -/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

open Filter Topology
variable {S : Scene} {K : Type} [Field K]

open OAI.NumberTheory.ExtendedRiemannHypothesis WireGeometry Set
open scoped Classical

variable [Price.Geometry]

section
variable {D : Type} {W : Finset D → ℝ} {v : AbsoluteValue K ℝ} (p : Price W v)

def OnLine (a b z : D) (x : ℝ) : Prop := p.d a z = x ∧ p.d z b = p.d a b - x

lemma line_bound {a b z y : D} {x r s : ℝ}
    (hl : 0 < p.d a b) (hz : OnLine p a b z x)
    (ha : p.d a y ≤ r) (hb : p.d y b ≤ s) :
    p.d z y ^ 2 ≤
      (1-x/p.d a b)*(r^2-x^2) + (x/p.d a b)*(s^2 - (p.d a b-x)^2) := by
  let t := x/p.d a b
  have ht : t ∈ Icc 0 1 := by
    exact ⟨div_nonneg (by linarith [hz.1,p.d_nonneg a z]) hl.le,
      (div_le_one hl).mpr (by linarith [hz.2,p.d_nonneg z b])⟩
  have bet : Between p.d a b z t := by constructor <;> (unfold t; field_simp <;> linarith [hz.1,hz.2])
  have h := Price.Geometry.cat p ht bet y
  rw [p.d_comm b y] at h
  apply h.trans

  have ee : (1-t)*r^2+t*s^2 - t*(1-t)*p.d a b^2 =
      (1-t)*(r^2-x^2) + t*(s^2 - (p.d a b-x)^2) := by
    unfold t; field_simp; ring
  rw [← ee]
  have ha' := pow_le_pow_left₀ (p.d_nonneg ..) ha 2
  have hb' := pow_le_pow_left₀ (p.d_nonneg ..) hb 2
  exact sub_le_sub
    (add_le_add (mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hb' ht.1)) le_rfl

lemma line_dist {a b z y : D} {x u : ℝ}
    (hl : 0 < p.d a b) (hz : OnLine p a b z x) (hy : OnLine p a b y u) :
    p.d z y = |x-u| := by
  apply le_antisymm
  · apply le_of_sq_le_sq _ (abs_nonneg _)
    apply (line_bound p hl hz hy.1.le hy.2.le).trans
    rw [sq_abs]
    apply le_of_eq; field_simp; ring
  rw [abs_le]; constructor <;> linarith only [p.d_triangle a z y, p.d_triangle a y z,p.d_comm z y,hz.1,hy.1]

lemma line_stable {a b z y : D} {x r : ℝ}
    (hl : 0 < p.d a b) (hz : OnLine p a b z x) (hr : 0 ≤ r)
    (ha : p.d a y ≤ x+r) (hb : p.d y b ≤ p.d a b - x + r) :
    p.d z y ^ 2 ≤ (2*p.d a b + r) * r := by
  have h0 : 0 ≤ x := hz.1 ▸ p.d_nonneg ..
  have h1 : x ≤ p.d a b := by linarith only [hz.2,p.d_nonneg z b]
  let t := x / p.d a b
  have ht : t ∈ Icc 0 1 := by constructor <;> (first | exact div_nonneg h0 hl.le | exact (div_le_one hl).mpr h1)
  let k := (2*p.d a b + r) * r
  have cap (s) (hs : s ≤ p.d a b) : (s+r)^2 - s^2 ≤ k := by unfold k; linarith only [mul_le_mul_of_nonneg_right hs hr]
  apply (line_bound p hl hz ha hb).trans
  apply le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (cap x h1) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (cap _ (by linarith)) ht.1))
  linarith

end

omit [Price.Geometry] in
lemma pair_diff {D : Type} (d : D → D → ℝ) (comm : ∀ x y, d x y = d y x)
    (tri : ∀ x y z, d x z ≤ d x y + d y z) (x y z w) :
    |d x y - d z w| ≤ d x z + d y w := by
  rw [abs_le]
  constructor <;> linarith only [comm x z,comm y w,tri x z y,tri z w y,tri z x w,tri x y w]

namespace Chart

variable (C : Chart S) (n : ℕ) {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}

def Ready (x : S.Site) := x ∈ range S.core → x.1 ∈ C.H

def shift := 10*C.R / N n ^ 2

omit [Price.Geometry] in
lemma shift_pos : 0 < C.shift n := by (unfold shift; have := Npos n; have hR : 0 < C.R := (by linarith [C.big]); positivity)

structure Close (p : QPrice C.Site v na k) (q : QPrice S.Site v na k) : Prop where
  dist {x y} (hx : C.Ready x) (hy : C.Ready y) :
    |q.dist x y - p.dist (C.name x) (C.name y)| ≤ 2*C.shift n
  real {D X : Type} [Finite X] (L : Layout D X) (T : X → K)
      (f : D → S.Site) (hf : ∀ d, C.Ready (f d)) :
    |q.real (L.map f) T - (p.pull C.name).real (L.map f) T| ≤ C.shift n * fmt X
  core : na = true → ∀ x ∈ Icc (-C.R) (C.R-1), ∀ y ∈ Icc (-C.R) (C.R-1),
    q.dist (S.core x) (S.core y) = Dist.dist x y

def l : C.Site := .inl C.L
def r : C.Site := .inl C.U

omit [Price.Geometry] in
lemma Sound.length {C : Chart S} {d} {e} (h : C.Sound d e) :
    C.A ≤ d C.l C.r ∧ d C.l C.r ≤ 3*C.R := by
  have := h.visible C.L C.U
  rw [C.length] at this
  unfold l r
  unfold A; constructor <;> linarith only [C.small,C.big,(abs_le.mp this).1,(abs_le.mp this).2]

lemma relocate (p : QPrice C.Site v na k) (hp : C.Sound p.dist (η n))
    (hv : na = true → IsNonarchimedean v) (hk : 0 ≤ k) :
    ∃ q, C.Close n p q := by
  have hs := (C.shift_pos n).le
  cases na
  · refine ⟨p.pull C.name, ?_, ?_, by simp⟩
    · intro x y hx hy
      rw [QPrice.pull_dist]
      rw [sub_self,abs_zero]; positivity
    · intros; rw [sub_self,abs_zero]; exact mul_nonneg hs (fmt_nonneg _)
  obtain ⟨w,hw,ew⟩ := QPrice.exists_target (hv rfl) hk
  let p₀ := p.toPrice hw ew
  let d := p.dist C.l C.r
  have low : C.A ≤ d := hp.length.1
  have pos : 0 < d := C.Apos.trans_le low
  have high : d ≤ 3*C.R := hp.length.2
  let t (x : ℝ) := min 1 (max 0 ((x+C.R)/d))
  obtain ⟨W,Q,e,b⟩ := Price.Geometry.insert_many p₀ (fun _ => C.l) (fun _ => C.r) t
    (fun _ => ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩)
  let q := QPrice.ofPrice Q hk ew
  have eqd : q.dist = Q.d := by
    funext x y
    exact QPrice.ofPrice_width _ _ _ (by simp)
  have ext (x y) : Q.d (.inl x) (.inl y) = p.dist x y := e.d ..
  have len : Q.d (.inl C.l) (.inl C.r) = d := ext ..
  have hl : 0 < Q.d (.inl C.l) (.inl C.r) := len.symm ▸ pos

  let f (x : S.Site) : C.Site ⊕ ℝ :=
    if x ∈ range S.core then .inr x.1 else .inl (C.name x)
  have fc (x : ℝ) : f (S.core x) = .inr x := by
    unfold f; rw [ite_eq_left (mem_range_self x)]; rfl
  have line x (hx : x ∈ Icc (-C.R) (C.R-1)) :
      OnLine Q (.inl C.l) (.inl C.r) (f (S.core x)) (x+C.R) := by
    have td : t x = (x+C.R)/d := by
      unfold t
      rw [max_eq_right (by exact div_nonneg (by linarith [hx.1]) pos.le),min_eq_right (by apply (div_le_one pos).mpr; unfold A at low; linarith [hx.2,C.small])]
    rw [fc]
    obtain ⟨h1,h2⟩ := b x
    constructor
    · rw [h1,len,td]; field_simp
    rw [h2,len,td]; field_simp <;> ring

  have move (x) (hx : C.Ready x) :
      Q.d (f x) (.inl (C.name x)) ≤ C.shift n := by
    by_cases h : x ∈ range S.core
    swap
    · unfold f; rwa [ite_eq_right h,Q.d_self]
    obtain ⟨y,rfl⟩ := h
    let z : C.H := ⟨y,hx (mem_range_self _)⟩
    change Q.d (f (S.core z)) (.inl (C.name (S.core z))) ≤ _
    rw [C.name_core _ z.property]
    refine le_of_sq_le_sq ((line_stable Q hl
      (line _ ⟨(C.lo z).le,(C.hi z).le⟩) (ηpos n).le
      (by rw [ext]; exact hp.left z)
      (by rw [ext,ext]; exact hp.right z)).trans ?_) hs

    have hn : η n ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by unfold N; linarith))
    rw [len,show C.shift n ^ 2 = (10*C.R)^2 * η n by unfold shift η; ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith [C.big]) (ηpos n).le

  refine ⟨q.pull f, ?_,?_,?_⟩
  · intro x y hx hy
    rw [QPrice.pull_dist,eqd,← ext]
    apply (pair_diff _ Q.d_comm Q.d_triangle ..).trans
    exact (add_le_add (move x hx) (move y hy)).trans_eq (two_mul _).symm
  · intro D X _ L T g hg
    have real (M : Layout C.Site X) : q.real (M.map Sum.inl) T = p.real M T :=
      congrArg (WithBot.unbotD 0) (e M T)
    rw [QPrice.pull_real,QPrice.pull_real,← real]
    simp only [← Layout.map_comp]
    exact q.move_le _ _ _ _ (by rw [eqd]; exact fun i _ => move _ (hg i))
  · intro _ x hx y hy
    rw [QPrice.pull_dist,eqd,line_dist Q hl (line x hx) (line y hy), add_sub_add_right_eq_sub,Real.dist_eq]

end Chart
end OAI.NumberTheory.RankCircuits.PF
end
end

/- OAI.NumberTheory.RankCircuits.PF.Fit -/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

open Filter Topology
variable {S : Scene} {K : Type} [Field K]

open OAI.NumberTheory.ExtendedRiemannHypothesis Set
open scoped Classical

namespace Chart
variable (C : Chart S)

lemma near [Price.Geometry]
    {v : AbsoluteValue K ℝ} {W} (p : Price W v) (h : C.Sound p.d 0)
    (x : S.Site) (hx : C.Ready x) :
    p.d (C.name x) (.inl (C.visible x)) ^ 2 ≤ 20*C.ε*C.R := by
  rcases em (x ∈ range S.core) with ⟨y,rfl⟩|hoff
  swap
  · rw [C.name_off x hoff,p.d_self]
    have : 0 < C.R := by linarith [C.big]
    have := C.pos
    norm_num; positivity
  let z : C.H := ⟨y,hx (mem_range_self _)⟩
  let b := C.visible (S.core z)
  rw [C.name_core z z.prop]
  let d := p.d C.l C.r
  have lo : C.A ≤ d := h.length.1
  have hi : d ≤ 3*C.R := h.length.2
  have left : p.d C.l (.inr z) ≤ y+C.R := by simpa using! h.left z
  have right : p.d (.inr z) C.r ≤ d - (y+C.R) := by simpa using! h.right z
  have line : OnLine p C.l C.r (.inr z) (y+C.R) := by
    constructor <;> linarith [p.d_triangle C.l (.inr z) C.r]

  have low : -C.R < y := C.lo z
  have high : y < C.R - 1 := C.hi z
  have be : b.val = S.core y := C.visible_val _ (C.named z)
  have dl : C.d C.L b = dist (-C.R) y := C.exact_d _ _ _ (by rw [be]; exact .core _ _)
  have du : C.d b C.U = dist y C.R := C.exact_d _ _ _ (by rw [be]; exact .core _ _)
  have lbd : p.d C.l (.inl b) ≤ y+C.R + 2*C.ε := by
    have := h.visible C.L b; rw [dl,Real.dist_eq] at this
    unfold l
    rw [abs_of_nonpos (show -C.R-y ≤ 0 by linarith)] at this
    linarith only [(abs_le.mp this).2,C.pos]
  have rbd : p.d (.inl b) C.r ≤ d - (y+C.R) + 2*C.ε := by
    have := h.visible b C.U; rw [du,Real.dist_eq] at this
    change |p.d (.inl b) C.r - _| ≤ _ at this
    rw [abs_of_nonpos (show y-C.R ≤ 0 by linarith)] at this
    unfold A at lo
    linarith only [(abs_le.mp this).2,lo,C.pos]
  apply (line_stable p (C.Apos.trans_le lo) line (by linarith [C.pos]) lbd rbd).trans
  nlinarith only [mul_le_mul_of_nonneg_right hi C.pos.le,
    mul_le_mul_of_nonneg_left (show C.ε ≤ C.R by linarith [C.big,C.small]) C.pos.le,
    mul_nonneg C.pos.le (show 0 ≤ C.R by linarith [C.big])]

end Chart

def second : Ultrafilter ℕ := Ultrafilter.of atTop

lemma second_top : second.toFilter ≤ atTop := Ultrafilter.of_le _

def Atlas.double (M : Atlas S) : Ultrafilter (Chart S × ℕ) :=
  M.u.bind (fun C => second.map (Prod.mk C))

abbrev Atlas.f (M : Atlas S) := M.double.toFilter

lemma Atlas.ev (M : Atlas S) {p : Chart S × ℕ → Prop} :
    (∀ᶠ i in M.f, p i) ↔ ∀ᶠ C in M.u.toFilter, ∀ᶠ n in second.toFilter, p (C,n) := Iff.rfl

namespace Atlas
variable (M : Atlas S)

lemma eventually {p : Chart S × ℕ → Prop}
    (h : ∀ C, ∀ᶠ n in atTop, p (C,n)) : ∀ᶠ i in M.f, p i :=
  M.ev.mpr (.of_forall fun C => (h C).filter_mono second_top)

lemma snd : Tendsto Prod.snd M.f atTop :=
  fun _ h => M.eventually (fun _ => h)

lemma fst : Tendsto Prod.fst M.f M.u :=
  fun _ h => M.ev.mpr (Eventually.mono h fun _ hi => .of_forall fun _ => hi)

lemma ready (x : S.Site) : ∀ᶠ i in M.f, i.1.Ready x :=
  (M.fst.eventually (M.hidden x.1)).mono fun _ h _ => h

lemma tendsto {g : Chart S × ℕ → ℝ} {r}
    (h : ∀ C, Tendsto (fun n => g (C,n)) atTop (𝓝 r)) : Tendsto g M.f (𝓝 r) :=
  fun _ hs => M.eventually (fun C => (h C).eventually hs)

lemma vanish (g : Chart S → ℝ) :
    Tendsto (fun i => g i.1 / N i.2) M.f (𝓝 0) :=
  M.tendsto fun C => (tendsto_const_nhds (x := g C)).div_atTop large_N

lemma shift : Tendsto (fun i => i.1.shift i.2) M.f (𝓝 0) :=
  M.tendsto fun C => (tendsto_const_nhds (x := 10*C.R)).div_atTop ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp large_N)

end Atlas

structure Trail (S : Scene) (a : Air K) (c : ℝ) where
  p (C : Chart S) (n : ℕ) : LocalPrice C a c n
  sound (C : Chart S) : ∀ᶠ n in atTop, C.Sound (p C n).dist (η n)

namespace Trail
variable {a : Air K} {c : ℝ} (T : Trail S a c)

lemma cool_chart (C : Chart S) :
    ∃ W : Finset C.Site → ℝ, ∃ p : Price W (trivAV a.L),
      C.Sound p.d 0 ∧ ∀ x y, Tendsto (fun n => (T.p C n).dist x y) second (𝓝 (p.d x y)) := by
  have ev := (T.sound C).filter_mono second_top
  have hb (x : C.Site) : ∃ B, ∀ᶠ n in second.toFilter, (T.p C n).dist (.inl C.L) x ≤ B := by
    cases x with
    | inl x =>
      refine ⟨C.d C.L x + C.ε, ev.mono (fun n h => ?_)⟩
      linarith only [(abs_le.mp (h.visible C.L x)).2]
    | inr x =>
      refine ⟨x+C.R+1, ?_⟩
      filter_upwards [ev,(small_η.mono_left second_top).eventually
        (ge_mem_nhds zero_lt_one)] with n h hn
      linarith only [h.left x,hn]
  have tk : Tendsto (fun n => c / date n) second (𝓝 0) :=
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp large_date)).mono_left second_top
  obtain ⟨W,p,t⟩ := cool a.arch second (T.p C) tk _ hb

  have u := small_η.mono_left second_top
  refine ⟨W,p,⟨?_,?_,?_,?_⟩,t⟩
  · exact fun x y => le_of_tendsto ((t ..).sub_const _).abs (ev.mono fun _ h => h.visible x y)
  · exact fun x y => le_of_tendsto_of_tendsto ((t ..).sub_const _).abs
      (u.const_mul _) (ev.mono fun _ h => h.core x y)
  · exact fun x => le_of_tendsto_of_tendsto (t ..) (u.const_add _) (ev.mono fun _ h => h.left x)
  · exact fun x => le_of_tendsto_of_tendsto (t ..) (((t ..).sub_const _).add u)
      (ev.mono fun _ h => h.right x)

variable (M : Atlas S)

lemma hidden_near [Price.Geometry] (x : S.Site) :
    Tendsto (fun i => (T.p i.1 i.2).dist (i.1.name x) (.inl (i.1.visible x)))
      M.f (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => M.ev.mpr ?_
  filter_upwards [M.hidden x.1,M.precise (δ^2/30) (by positivity)] with C h hid
  obtain ⟨_,p,hp,t⟩ := T.cool_chart C
  refine (t _ _) (U := Metric.ball 0 δ) (Metric.isOpen_ball.mem_nhds ?_)
  rw [Metric.mem_ball, Real.dist_eq]
  have hi := C.near p hp x (fun _ => h)
  rw [sub_zero]
  by_contra! he
  have hsq := pow_le_pow_left₀ hδ.le he 2
  rw [sq_abs] at hsq
  nlinarith only [hsq,hi,hid,sq_pos_of_pos hδ]

lemma sound_ev : ∀ᶠ i in M.f, i.1.Sound (T.p i.1 i.2).dist (η i.2) :=
  M.eventually T.sound

lemma step [Price.Geometry] {x y : S.Site} {r} (h : Scene.Step x y r) :
    Tendsto (fun i => (T.p i.1 i.2).dist (i.1.name x) (i.1.name y))
      M.f (𝓝 r) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  have hd := ge_mem_nhds (by positivity : 0 < δ/4)
  filter_upwards [T.sound_ev M, M.fst.eventually (M.visible x), M.fst.eventually (M.visible y),
    (T.hidden_near M x).eventually hd, (T.hidden_near M y).eventually hd,
    M.fst.eventually (M.precise (δ/4) (by positivity))]
  rintro ⟨C,n⟩ hp hx hy h1 h2 hr
  have ex := C.exact_d (C.visible x) (C.visible y) r
    (by rw [C.visible_val x hx,C.visible_val y hy]; exact h)
  have hi := hp.visible (C.visible x) (C.visible y)
  dsimp only at *
  rw [ex] at hi
  rw [Real.dist_eq]
  have hv := pair_diff _ (T.p C n).dist_comm (T.p C n).dist_triangle
    (C.name x) (C.name y) (.inl (C.visible x)) (.inl (C.visible y))
  have he := mul_le_mul_of_nonneg_left C.big C.pos.le
  rw [abs_lt]; constructor <;> linarith only [h1,h2,hr,hδ,he,C.pos,
    (abs_le.mp hi).1,(abs_le.mp hi).2,(abs_le.mp hv).1,(abs_le.mp hv).2]

end Trail

lemma close_limit {ι : Type*} {l : Filter ι} {f g b : ι → ℝ} {x : ℝ}
    (hg : Tendsto g l (𝓝 x)) (hb : Tendsto b l (𝓝 0))
    (h : ∀ᶠ i in l, |f i - g i| ≤ b i) : Tendsto f l (𝓝 x) := by
  have t := (squeeze_zero_norm' (f := fun i => f i - g i) h hb).add hg
  simpa using t

namespace Trail

variable {a : Air K} {c : ℝ} (T : Trail S a c)

abbrev Index (S : Scene) := Chart S × ℕ

def mark (i : Index S) : a.State S c := a.mark i.1 i.2 (T.p i.1 i.2)

abbrev Also (S : Scene) (a : Air K) (c : ℝ) :=
  (i : Index S) → QPrice S.Site a.v a.na (c / date i.2)

def state (q : Also S a c) (i : Index S) : a.State S c :=
  ⟨date i.2,date_pos _,q i⟩

variable {M : Atlas S} {q : Also S a c}

def Close (M : Atlas S) (q : Also S a c) :=
  ∀ᶠ i in M.f, i.1.Close i.2 (T.p i.1 i.2) (q i)

lemma close_exists [Price.Geometry] [NumberField K] (M : Atlas S) (hv : Valid a c) :
    ∃ q, T.Close M q := by
  have ultra : a.na = true → IsNonarchimedean a.v := by
    cases hv with
    | base => exact fun _ => trivAV_ultra _
    | place w =>
      cases w with
      | arch => intro h; contradiction
      | fin e =>
        have na (F : Type) [NormedField F] [IsUltrametricDist F] :
            IsNonarchimedean (NormedField.toAbsoluteValue F) :=
          fun x y => IsUltrametricDist.norm_add_le_max x y
        exact fun _ => na (Cp e.1)
  have ex (C : Chart S) (n) :
      ∃ q, C.Sound (T.p C n).dist (η n) → C.Close n (T.p C n) q := by
    by_cases h : C.Sound (T.p C n).dist (η n)
    · obtain ⟨q,hq⟩ := C.relocate n _ h ultra (by have := hv.nn; positivity)
      exact ⟨q,fun _ => hq⟩
    · exact ⟨(T.p C n).pull C.name, fun hp => (h hp).elim⟩
  choose q h using ex
  exact ⟨fun i => q i.1 i.2,(T.sound_ev M).mono fun i => h i.1 i.2⟩

lemma fits [Price.Geometry] (hq : T.Close M q) :
    Good (M.double.map (state q)).toFilter := by
  change Good (map (state q) M.f)
  refine ⟨tendsto_map'_iff.mpr (large_date.comp M.snd), ?_, ?_, ?_⟩
  · intro x y r h
    rw [tendsto_map'_iff]
    have lim : Tendsto (fun i => 2*i.1.shift i.2) M.f (𝓝 0) := by
      simpa using M.shift.const_mul 2
    exact close_limit (T.step M h) lim (by
      filter_upwards [hq,M.ready x,M.ready y] with i hi hx hy
      exact hi.dist hx hy)

  · intro h R
    rw [eventually_map]
    filter_upwards [hq,M.fst.eventually (M.large (R+1))] with i hi he x hx y hy
    have hr : R+1 ≤ i.1.R := he
    exact hi.core h x (by constructor <;> linarith [hx.1,hx.2])
      y (by constructor <;> linarith [hy.1,hy.2])
  · intro x y
    rw [tendsto_map'_iff]
    apply squeeze_zero_norm' _ (M.vanish (fun C => (20*C.R + 2)*8))
    filter_upwards [hq,T.sound_ev M,
      M.fst.eventually (M.hidden x),M.fst.eventually (M.hidden y)]
    rintro ⟨C,n⟩ hi hp hx hy
    have h1 := hi.dist (x := S.core x) (y := S.core y) (fun _ => hx) (fun _ => hy)
    dsimp only at *
    rw [C.name_core _ hx,C.name_core _ hy] at h1
    have h2 := hp.core ⟨x,hx⟩ ⟨y,hy⟩
    dsimp only at h2
    have ey : |(q (C,n)).dist (S.core x) (S.core y) - dist x y| ≤ 2*C.shift n + 2*η n := by
      rw [Real.dist_eq]
      rw [abs_le]; constructor <;> linarith only [(abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h2).1,(abs_le.mp h2).2]
    simp only [Function.comp_apply,state,Real.norm_eq_abs,abs_mul]
    have ln := Real.log_nonneg (by exact_mod_cast date_pos n : 1 ≤ (date n:ℝ))
    rw [abs_of_nonneg ln]
    apply (mul_le_mul ey (log_date n) ln (by have := C.shift_pos n; have := ηpos n; positivity)).trans
    unfold Chart.shift η
    have : 1 ≤ N n := by unfold N; linarith
    field_simp
    nlinarith [one_le_pow₀ this (n := 2)]

lemma action_near (hq : T.Close M q) (m : Menu S K) (j : Option m.I) :
    Tendsto (fun i =>
      m.action a.σ (T.mark i) j - m.action a.σ (state q i) j) M.f (𝓝 0) := by
  cases j with
  | none => simp [Menu.action]
  | some j =>
    let g := m.card j
    obtain ⟨b,hb⟩ := g.format_date
    apply squeeze_zero_norm' _ (M.vanish (fun C => g.rate * (10*C.R) * b))
    filter_upwards [hq,M.snd.eventually hb,
      eventually_all.mpr (fun d => M.ready (g.site d))]
    rintro ⟨C,n⟩ hi hn h
    let r := g.round (date n)
    have hcost := hi.real r.lay (a.σ ∘ r.tensor) g.site h
    change ‖g.play _ _ - g.play _ _‖ ≤ _
    simp only [Card.play,mark,Air.mark,state,add_sub_add_left_eq_sub,← mul_sub,
      Real.norm_eq_abs,abs_mul,abs_of_pos g.pos]
    rw [abs_sub_comm]
    apply (mul_le_mul_of_nonneg_left (hcost.trans
      (mul_le_mul_of_nonneg_left hn (C.shift_pos n).le)) g.pos.le).trans
    dsimp only [Chart.shift]
    apply le_of_eq
    have := Npos n
    field_simp

lemma near (hq : T.Close M q) (m : Menu S K) :
    Tendsto (fun i => m.play a.σ (T.mark i) - m.play a.σ (state q i)) M.f (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  filter_upwards [eventually_all.mpr fun j =>
    Metric.tendsto_nhds.mp (T.action_near hq m j) (δ/2) (by positivity)] with i hi
  simp only [Real.dist_eq,sub_zero] at *
  have left : m.play a.σ (T.mark i) ≤ m.play a.σ (state q i) + δ/2 :=
    ciSup_le (fun j => by linarith only [(abs_lt.mp (hi j)).2,m.le_play a.σ (state q i) j])
  have right : m.play a.σ (state q i) ≤ m.play a.σ (T.mark i) + δ/2 :=
    ciSup_le (fun j => by linarith only [(abs_lt.mp (hi j)).1,m.le_play a.σ (T.mark i) j])
  rw [abs_lt]; constructor <;> linarith

lemma representative [NumberField K] [Price.Geometry] (M : Atlas S) (h : Valid a c) :
    ∃ p : a.Rep S c, ∀ m : Menu S K,
      Tendsto (fun i => m.play a.σ (T.mark i)) M.f (𝓝 (m.eval a.σ p)) := by
  obtain ⟨q,hq⟩ := T.close_exists M h
  let p : a.Rep S c := ⟨_, T.fits hq⟩
  refine ⟨p,fun m => ?_⟩
  have t : Tendsto (fun i => m.play a.σ (state q i)) M.f (𝓝 (m.eval a.σ p)) :=
    tendsto_map'_iff.mp (m.tendsto a.σ p h.mode)
  simpa using (T.near hq m).add t

end Trail
end OAI.NumberTheory.RankCircuits.PF
end
end

/- OAI.NumberTheory.RankCircuits.PF.BooksLimit -/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

open Filter Topology
variable {S : Scene} {K : Type} [Field K]

open OAI.NumberTheory.ExtendedRiemannHypothesis

abbrev Bag (S : Scene) (K : Type) [Field K] := Multiset (Menu S K)

def Bag.total (g : Menu S K → ℝ) : Bag S K →+ ℝ where
  toFun x := (x.map g).sum
  map_zero' := by simp
  map_add' := by simp

def Air.profile (a : Air K) {c} (p : a.Rep S c) : Bag S K →+ ℝ :=
  Bag.total (fun m => m.eval a.σ p)

def Bag.pay (c : ℝ) (x : Bag S K) : Bag S K := x.map (Menu.pay c)

def Listing.bag (l : Listing S K) : Bag S K :=
  Finset.univ.val.map l.menu

lemma Listing.pay_bag (l : Listing S K) (d : ℝ) : (l.pay d).bag = l.bag.pay d := by
  rw [Bag.pay,bag,bag,Multiset.map_map]
  rfl

lemma Air.profile_apply' (a : Air K) {c} (p : a.Rep S c) (x : Bag S K) :
    a.profile p x = (x.map (fun m => m.eval a.σ p)).sum := rfl

lemma Listing.profile_bag (l : Listing S K) (a : Air K) {c} (p : a.Rep S c) :
    a.profile p l.bag = ∑ i, (l.menu i).eval a.σ p := by
  simp only [Air.profile_apply',bag,Multiset.map_map]
  rfl

def Bag.list (x : Bag S K) : Listing S K :=
  ⟨Fin x.toList.length,x.toList.get⟩

lemma Bag.bag_list (x : Bag S K) : x.list.bag = x := by
  change Finset.univ.val.map x.toList.get = x
  rw [Fin.univ_val_map,List.ofFn_get,Multiset.coe_toList]

lemma Listing.empty_bag : (Listing.empty (S := S) (K := K)).bag = 0 := by
  simp [empty,bag]
  exact Finset.univ_eq_empty

variable [NumberField K]

def record (a : Air K) (c : ℝ) (l : Listing S K) (i : Trail.Index S) := book i.1 a c l i.2

private lemma depChoice {A : Type*} {B : A → Type*} [∀ i, Nonempty (B i)]
    {p : ∀ i, B i → Prop} {l : Filter A} (h : ∀ᶠ i in l, ∃ y, p i y) :
    ∃ f : (∀ i, B i), ∀ᶠ i in l, p i (f i) := by
  choose! f hf using fun i (hi : ∃ y, p i y) => hi
  exact ⟨f,h.mono hf⟩

namespace Atlas
variable (M : Atlas S) {a : Air K} {c : ℝ}

def V (a : Air K) (c : ℝ) (x : Bag S K) :=
  limUnder M.f (record a c x.list)

lemma empty (hv : Valid a c) :
    Tendsto (record a c Listing.empty) M.f (𝓝 0) :=
  M.tendsto fun C => book_empty C hv

variable [Price.Geometry]

lemma diff_ev (hv : Valid a c) (l l' : Listing S K) :
    ∃ p : a.Rep S c, ∀ r > a.profile p l.bag - a.profile p l'.bag,
      ∀ᶠ i in M.f, record a c l i - record a c l' i ≤ r := by
  have : ∀ C : Chart S, ∀ n, Nonempty (LocalPrice C a c n) :=
    fun C n => local_nonempty C hv.nn n
  choose f hf using fun C : Chart S => depChoice (book_difference C hv l l')
  let T : Trail S a c := ⟨f,fun C => (hf C).mono (fun _ h => h.1)⟩
  obtain ⟨p,hp⟩ := T.representative M hv

  let P (k : Listing S K) i := ∑ j, (k.menu j).play a.σ (T.mark i)
  have tend (k : Listing S K) : Tendsto (P k) M.f (𝓝 (a.profile p k.bag)) := by
    rw [Listing.profile_bag]
    exact tendsto_finsetSum _ (fun _ _ => hp _)
  have hd := ((tend l).sub (tend l')).add (small_η.comp M.snd)
  rw [add_zero] at hd
  have ev : ∀ᶠ i in M.f, record a c l i - record a c l' i ≤ P l i - P l' i + η i.2 :=
    M.eventually (fun C => (hf C).mono fun _ h => h.2)
  exact ⟨p,fun _ h => (ev.and (hd.eventually (ge_mem_nhds h))).mono fun _ k => k.1.trans k.2⟩

lemma limit_exists (hv : Valid a c) (l : Listing S K) :
    Tendsto (record a c l) M.f (𝓝 (limUnder M.f (record a c l))) := by
  have bound l l' : ∃ r, ∀ᶠ i in M.f, record a c l i - record a c l' i ≤ r := by
    obtain ⟨p,h⟩ := M.diff_ev hv l l'
    exact ⟨_,h _ (lt_add_one _)⟩
  obtain ⟨b,hb⟩ := bound l Listing.empty
  obtain ⟨d,hd⟩ := bound Listing.empty l
  have ev : ∀ᶠ i in M.f, record a c l i ∈ Set.Icc (-1-d) (b+1) := by
    filter_upwards [hb,hd,(M.empty hv).eventually (Icc_mem_nhds
      (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1))] with i hi hi' h
    constructor <;> linarith [h.1,h.2]
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds (M.double.map (record a c l))
    (le_principal_iff.mpr ev)
  exact tendsto_nhds_limUnder ⟨x,hx⟩

lemma limit_diff (hv : Valid a c) (l l' : Listing S K) :
    ∃ p : a.Rep S c, limUnder M.f (record a c l) - limUnder M.f (record a c l') ≤
      a.profile p l.bag - a.profile p l'.bag := by
  obtain ⟨p,h⟩ := M.diff_ev hv l l'
  exact ⟨p,le_of_forall_gt_imp_ge_of_dense fun _ hr => le_of_tendsto
    ((M.limit_exists hv l).sub (M.limit_exists hv l')) (h _ hr)⟩

lemma diff (hv : Valid a c) (x y : Bag S K) :
    ∃ p : a.Rep S c, M.V a c x - M.V a c y ≤ a.profile p x - a.profile p y := by
  simpa only [Bag.bag_list,V] using M.limit_diff hv x.list y.list

lemma limit (hv : Valid a c) (l : Listing S K) :
    Tendsto (record a c l) M.f (𝓝 (M.V a c l.bag)) := by
  have h (m k : Listing S K) (e : m.bag = k.bag) :
      limUnder M.f (record a c m) ≤ limUnder M.f (record a c k) := by
    obtain ⟨_,hi⟩ := M.limit_diff hv m k
    rwa [e,sub_self,sub_nonpos] at hi
  unfold V
  rw [le_antisymm (h _ l (Bag.bag_list _)) (h l _ (Bag.bag_list _).symm)]
  exact M.limit_exists hv l

lemma V_zero (hv : Valid a c) : M.V a c 0 = 0 :=
  by simpa only [Listing.empty_bag] using tendsto_nhds_unique (M.limit hv Listing.empty) (M.empty hv)

lemma list_limit (hv : Valid a c) (x : Bag S K) :
    Tendsto (record a c x.list) M.f (𝓝 (M.V a c x)) :=
  M.limit_exists hv _

lemma upper (hc : 0 < c) (x : Bag S K) (w : Place K) :
    M.V (warm w) c x ≤ M.V (cold K) 0 (x.pay (compRate w c)) := by
  have t := M.limit .base (x.list.pay (compRate w c))
  rw [Listing.pay_bag,Bag.bag_list] at t
  refine le_of_forall_pos_le_add (fun δ hd => le_of_tendsto_of_tendsto
    (M.list_limit (.place w hc) x) (t.add_const δ) ?_)
  exact M.eventually fun C => book_upper C x.list hc w hd

lemma product (hc : 0 < c) (x : Bag S K) (s : Finset (FinPlace K)) :
    ∑ _ ∈ spots s, M.V (cold K) 0 x ≤ ∑ w ∈ spots s, M.V (warm w) c x :=
  le_of_tendsto_of_tendsto'
    (tendsto_finsetSum _ fun _ _ => M.list_limit .base x)
    (tendsto_finsetSum _ fun w _ => M.list_limit (.place w hc) x)
    (fun i => book_product i.1 x.list hc i.2 s)

end Atlas
end OAI.NumberTheory.RankCircuits.PF
end
end

/- OAI.NumberTheory.RankCircuits.PF.Dilation -/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

open Filter Topology
variable {S : Scene} {K : Type} [Field K]

abbrev Factor : Type := Set.Ioi (0 : ℝ)

def Factor.prod (a b : Factor) : Factor := ⟨a.val * b.val,Set.mem_Ioi.mpr (mul_pos (Set.mem_Ioi.mp a.2) (Set.mem_Ioi.mp b.2))⟩

lemma Factor.pos (a : Factor) : 0 < a.val := a.2

lemma Menu.scale_prod (m : Menu S K) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    m.scale _ (mul_pos hr hs) = (m.scale s hs).scale r hr := by
  simp [Menu.scale,Card.scale,Scene.mul_smul_site hr.le hs.le, div_eq_mul_inv,mul_assoc]

lemma Menu.scale_pay (m : Menu S K) {r} (hr : 0 < r) {d e} (he : e = d / r) :
    (m.scale r hr).pay d = (m.pay e).scale r hr := by
  simp [Menu.scale,Menu.pay,Card.scale,Card.pay,he,mul_div_assoc',div_mul_eq_mul_div]

lemma Menu.pay_zero (m : Menu S K) : m.pay 0 = m := by
  simp [Menu.pay,Card.pay]

variable (x y : Bag S K)

namespace Bag

def scale (r : Factor) (x : Bag S K) : Bag S K := x.map (Menu.scale r.val r.pos)

lemma scale_add (r) : scale r (x+y) = scale r x + scale r y := Multiset.map_add ..

lemma pay_add (d) : pay d (x+y) = pay d x + pay d y := Multiset.map_add ..

lemma scale_prod (r s) : scale (Factor.prod r s) x = scale r (scale s x) := by
  unfold scale
  rw [Multiset.map_map]
  exact congrArg (Multiset.map · x) (funext fun m => m.scale_prod r.pos s.pos)

lemma scale_pay (r : Factor) {d e : ℝ} (he : e = d / r.val) :
    pay d (scale r x) = scale r (pay e x) := by
  unfold pay scale
  simp only [Multiset.map_map]
  exact congrArg (Multiset.map · x) (funext fun m => m.scale_pay r.pos he)

lemma zero_pay : pay 0 x = x := by
  simp [pay, show Menu.pay (S:=S) (K:=K) 0 = id from funext Menu.pay_zero]

lemma pay_empty (d : ℝ) : pay d (0 : Bag S K) = 0 := rfl
end Bag

variable {a : Air K} {c c' : ℝ}

lemma Menu.scale_play (m : Menu S K) (i : State S a.v a.na c)
    {r} (hr : 0 < r) (e : c' = c / r) :
    (m.scale r hr).play a.σ i = m.play a.σ (i.zoom r hr c' e) := by
  unfold Menu.play
  refine iSup_congr ?_
  rintro (_|j)
  · rfl
  · simp [Menu.action,Menu.scale,Card.play,Card.scale,Round.zoom_cost,State.zoom_t,
      div_eq_mul_inv,mul_assoc]

variable [NumberField K]

lemma Menu.scale_eval (m : Menu S K) (h : Valid a c) (p : a.Rep S c)
    {r} (hr : 0 < r) (e : c' = c / r) :
    (m.scale r hr).eval a.σ p = m.eval a.σ (p.zoom r hr c' e) := by
  refine tendsto_nhds_unique (m.scale r hr |>.tendsto a.σ p h.mode) ?_
  subst c'
  have t := m.tendsto a.σ (p.zoom r hr _ rfl) (h.mode.zoom hr)
  rw [Rep.zoom_f,tendsto_map'_iff] at t

  exact t.congr' (Eventually.of_forall fun i => (m.scale_play i hr rfl).symm)

omit [NumberField K] in
lemma Air.profile_one (p : a.Rep S c) (m : Menu S K) :
    a.profile p {m} = m.eval a.σ p := by simp [Air.profile_apply']

lemma Air.zoom_eq (h : Valid a c) (p : a.Rep S c) (r : Factor) (e : c' = c/r.val) :
    a.profile p (x.scale r) = a.profile (p.zoom r.val r.pos c' e) x := by
  simp only [Air.profile_apply',Bag.scale,Multiset.map_map]
  exact congrArg (fun f => (Multiset.map f x).sum) (funext fun m => m.scale_eval h p r.pos e)

lemma Air.bounded (h : Valid a c) :
    Mean.Bounded (fun p : a.Rep S c => a.profile p x) := by
  induction x using Multiset.induction_on with
  | empty => simp only [map_zero]; exact .const 0
  | cons m x ih =>
    simp only [← Multiset.singleton_add,map_add,Air.profile_one]
    exact (m.bounded a.σ h.mode).add ih

lemma Menu.pay_bound (m : Menu S K) (h : Valid a c) :
    ∃ C, ∀ (p : a.Rep S c) (d δ : ℝ), 0 ≤ δ → d ≤ δ →
      (m.pay d).eval a.σ p ≤ m.eval a.σ p + C*δ := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun i => (m.card i).bill)).bddAbove
  refine ⟨|b|,fun p d δ hn hd => le_of_tendsto_of_tendsto'
    ((m.pay _).tendsto _ p h.mode) ((m.tendsto _ p h.mode).add_const _) ?_⟩

  intro i
  refine (m.pay d).play_le _ _ ((m.floor_le a.σ i).trans (by exact le_add_of_nonneg_right (by positivity))) ?_
  intro (j : m.I)
  have hv := m.card_le a.σ i j
  have hw : (m.card j).bill ≤ b := hb (Set.mem_range_self j)
  unfold Card.play at hv
  simp only [pay,Card.pay,Card.play]
  linarith only [hv,mul_le_mul_of_nonneg_left hd (m.card j).nonneg,
    mul_le_mul_of_nonneg_right (hw.trans (le_abs_self b)) hn]

lemma Air.pay_bound (h : Valid a c) :
    ∃ C, ∀ (p : a.Rep S c) (d δ : ℝ), 0 ≤ δ → d ≤ δ →
      a.profile p (x.pay d) ≤ a.profile p x + C*δ := by
  induction x using Multiset.induction_on with
  | empty => exact ⟨0,by simp [Bag.pay_empty]⟩
  | cons m x ih =>
    obtain ⟨A,hA⟩ := m.pay_bound h
    obtain ⟨B,hB⟩ := ih
    refine ⟨A+B,fun p d δ hn hd => ?_⟩
    rw [← Multiset.singleton_add,Bag.pay_add,show Bag.pay d {m} = {m.pay d}
      by simp [Bag.pay]]
    simp only [map_add,Air.profile_one]
    linarith only [hA p d δ hn hd,hB p d δ hn hd]

end OAI.NumberTheory.RankCircuits.PF
end
end

/- OAI.NumberTheory.RankCircuits.PF.Ray -/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

open Filter Topology
variable {S : Scene} {K : Type} [Field K]

open OAI.NumberTheory.ExtendedRiemannHypothesis Set

def defect {A : Type} (d : A → A → ℝ) (t : ℝ) (x y z : A) :=
  √((1-t) * d x z ^ 2 + t * d y z ^ 2 - t*(1-t) * d x y ^ 2)

variable {v : AbsoluteValue K ℝ} {k t : ℝ}

section
variable [Price.Geometry] {A D X : Type} [Fintype D] [Finite X]

lemma approximate_between {W : Finset A → ℝ} (p : Price W v)
    (L : Layout D X) (T : X → K) (x y z : D → A) (ht : t ∈ Icc 0 1) :
    p.real (L.map z) T ≤ (1-t) * p.real (L.map x) T + t * p.real (L.map y) T +
      ∑ i, defect p.d t (x i) (y i) (z i) * log (Nat.card (L.Leg i)) := by
  classical
  let : DecidableEq (A ⊕ D) := Classical.typeDecidableEq _
  obtain ⟨_,q,hq,hb⟩ := Price.Geometry.insert_many p x y _ (fun _ => ht)
  have e (f : D → A) :
      p.real (L.map f) T = q.real (L.map (Sum.inl ∘ f)) T := by
    rw [Layout.map_comp]
    exact congrArg (WithBot.unbotD 0) (hq _ T).symm
  rw [e x,e y,e z]
  have hc := q.real_between L T (Sum.inl ∘ x) (Sum.inl ∘ y) Sum.inr ht (fun i _ => hb i)
  refine (sub_le_iff_le_add'.mp ((le_abs_self _).trans
    (q.move_on L T (Sum.inl ∘ z) Sum.inr Finset.univ (by simp)))).trans
    (add_le_add hc (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)))
  change q.d _ _ ≤ _
  rw [q.d_comm]
  refine Real.le_sqrt_of_sq_le ?_
  simpa only [Function.comp_apply,hq.d] using Price.Geometry.cat q ht (hb i) (.inl (z i))

lemma q_between (p : QPrice A v true k) (hv : IsNonarchimedean v) (hk : 0 ≤ k)
    (L : Layout D X) (T : X → K) (x y z : D → A) (ht : t ∈ Icc 0 1) :
    p.real (L.map z) T ≤ (1-t) * p.real (L.map x) T + t * p.real (L.map y) T +
      ∑ i, defect p.dist t (x i) (y i) (z i) * log (Nat.card (L.Leg i)) := by
  obtain ⟨_,h,e⟩ := QPrice.exists_target hv hk
  exact approximate_between (p.toPrice h e) L T x y z ht

end

lemma affine_defect {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (x y : A) (r : ℝ) :
    defect dist r x y ((1-r) • x + r • y) = 0 := by
  simp only [defect,dist_eq_norm]
  rw [show x - ((1-r) • x + r • y) = r • (x-y) by module,
    show y - ((1-r) • x + r • y) = (r-1) • (x-y) by module]
  simp only [norm_smul, Real.norm_eq_abs,mul_pow,sq_abs]
  apply (congrArg Real.sqrt ?_).trans Real.sqrt_zero
  ring

variable {b : Bool}

lemma Rep.small_defect (p : Rep S v b k) {x y z} (h : Scene.Mix t x y z) :
    Tendsto (fun i => defect i.price.dist t x y z) p.f (𝓝 0) := by
  cases h with
  | apt a u w =>
    have sq r s := (p.good.step (.apt a r s)).pow 2
    rw [← affine_defect u w t]
    exact ((((sq ..).const_mul _).add ((sq ..).const_mul _)).sub ((sq ..).const_mul _)).sqrt

lemma Rep.exact_defect (p : Rep S v true k) (x y z : ℝ) (hz : z = (1-t) • x + t • y) :
    ∀ᶠ i in p.f, defect i.price.dist t (S.core x) (S.core y) (S.core z) = 0 := by
  let R := |x|+|y|+|z|
  filter_upwards [p.good.core rfl R] with i hi
  have hx : x ∈ Icc (-R) R := by constructor <;> (unfold R; linarith only [le_abs_self x,le_abs_self y,le_abs_self z,neg_le_abs x,neg_le_abs y,neg_le_abs z])
  have hy : y ∈ Icc (-R) R := by constructor <;> (unfold R; linarith only [le_abs_self x,le_abs_self y,le_abs_self z,neg_le_abs x,neg_le_abs y,neg_le_abs z])
  have hz' : z ∈ Icc (-R) R := by constructor <;> (unfold R; linarith only [le_abs_self x,le_abs_self y,le_abs_self z,neg_le_abs x,neg_le_abs y,neg_le_abs z])
  rw [defect,hi _ hx _ hz',hi _ hy _ hz',hi _ hx _ hy,hz]
  exact affine_defect x y t

variable (C : Card S K) (σ : Arch K) (p : Cold S)

lemma ray_term (j : C.D) (ht : 0 < t) :
    Tendsto (fun i => defect i.price.dist t 0 (C.site j) (t • C.site j) *
      log (Nat.card ((C.round i.t).lay.Leg j))) p.f (𝓝 0) := by
  by_cases h : C.site j ∈ range S.core
  · obtain ⟨r,hr⟩ := h
    apply tendsto_const_nhds.congr'
    filter_upwards [p.exact_defect 0 r (t*r) (t:=t) (by simp)] with i hi
    rw [Scene.core_zero] at hi
    rw [← hr,Scene.smul_core ht.le,hi,zero_mul]
  obtain ⟨b,hb⟩ := C.leg j h
  have hm : Scene.Mix t 0 (C.site j) (t • C.site j) := by
    obtain ⟨a,x,e⟩ := Scene.exists_site (C.site j)
    rw [← e, ← a.site_smul ht.le]
    simpa using Scene.Mix.apt (t:=t) a 0 x

  have l := (p.small_defect hm).mul_const b
  rw [zero_mul] at l
  refine squeeze_zero' (.of_forall fun i =>
    mul_nonneg (Real.sqrt_nonneg _) (Real.log_natCast_nonneg _))
    ((p.good.temp.eventually hb).mono fun i hi =>
      mul_le_mul_of_nonneg_left hi (Real.sqrt_nonneg _)) l

private lemma unbot_nonpos {x : WithBot ℝ} (h : x ≤ 0) : x.unbotD 0 ≤ 0 := by
  cases x with
  | bot => exact le_rfl
  | coe => exact WithBot.coe_le_coe.mp h

lemma origin_le {D X : Type} [Finite X]
    (i : State S (trivAV ℂ) true 0) (L : Layout D X) (T : X → ℂ) :
    i.price.real (L.map fun _ => 0) T ≤ 0 := by
  let := Fintype.ofFinite X
  rw [Layout.map_const]
  apply unbot_nonpos
  rw [QPrice.val_atom,QPrice.width_singleton_na,soft_zero]
  apply Finset.sup_le
  intro x _
  cases logBot _ <;> simp [scaleBot]

variable [Price.Geometry]

lemma ray_card (ht : 0 < t) (ht' : t ≤ 1) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in p.f, (C.scale t ht).play σ i ≤ C.play σ i + δ := by
  let := Fintype.ofFinite C.D
  have l := (tendsto_finsetSum Finset.univ (fun j _ => ray_term C p j ht)).const_mul (C.rate/t)
  rw [Finset.sum_const_zero,mul_zero] at l
  filter_upwards [l.eventually (ge_mem_nhds hd)] with i hi
  have h := q_between i.price (trivAV_ultra _) (by simp) (C.round i.t).lay
    (σ ∘ (C.round i.t).tensor) (fun _ => 0) C.site (fun j => t • C.site j) ⟨ht.le,ht'⟩
  simp only [Card.play,Card.scale,Round.cost]
  have hj := div_pos C.pos ht
  have ho := origin_le i (C.round i.t).lay (σ ∘ (C.round i.t).tensor)
  have hh := mul_le_mul_of_nonneg_left h hj.le
  have hz := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hj.le (sub_nonneg.mpr ht')) ho
  rw [mul_add,mul_add,← mul_assoc _ t,div_mul_cancel₀ _ ht.ne'] at hh
  linarith only [hi,hh,hz]

lemma ray_menu (m : Menu S K) (ht : 0 < t) (ht' : t ≤ 1) :
    (m.scale t ht).eval σ p ≤ m.eval σ p := by
  refine le_of_forall_pos_le_add fun δ hd => le_of_tendsto_of_tendsto
    ((m.scale t ht).tendsto σ p (.cold σ)) ((m.tendsto σ p (.cold σ)).add_const δ) ?_
  filter_upwards [eventually_all.mpr fun a => ray_card (m.card a) σ p ht ht' hd] with i hi
  exact (m.scale t ht).play_le σ i ((m.floor_le σ i).trans (by linarith))
    fun a => (hi a).trans (add_le_add (m.card_le σ i a) le_rfl)

lemma ray_mono [NumberField K] (x : Bag S K) {r s : Factor} (h : r ≤ s)
    (q : (cold K).Rep S 0) :
    (cold K).profile q (x.scale r) ≤ (cold K).profile q (x.scale s) := by
  let a : Factor := ⟨r.val/s.val, Set.mem_Ioi.mpr (div_pos r.pos s.pos)⟩
  have ha : a.val ≤ 1 := (div_le_one s.pos).mpr h
  rw [show r = a.prod s from Subtype.ext (div_mul_cancel₀ _ s.pos.ne').symm,Bag.scale_prod]
  generalize x.scale s = y
  induction y using Multiset.induction_on with
  | empty => exact le_rfl
  | cons m y ih =>
    rw [← Multiset.singleton_add,Bag.scale_add,map_add,map_add]
    apply add_le_add _ ih
    simp only [Bag.scale,Multiset.map_singleton,Air.profile_one]
    exact ray_menu (arch0 K) q m a.pos ha

end OAI.NumberTheory.RankCircuits.PF
end
end

/- OAI.NumberTheory.RankCircuits.PF.Germ -/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

open Filter Topology
variable {S : Scene} {K : Type} [Field K]
 [NumberField K] [OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry]

namespace Atlas

variable (M : Atlas S) (x y z : Bag S K)

abbrev F (x : Bag S K) := M.V (cold K) 0 x

def germ (x : Bag S K) := ⨅ r : Factor, M.F (x.scale r)

lemma F_diff (r : Factor) :
    ∃ p : (cold K).Rep S 0, M.F (x.scale r) - M.F (y.scale r) ≤
      (cold K).profile p x - (cold K).profile p y := by
  obtain ⟨p,hp⟩ := M.diff .base (x.scale r) (y.scale r)
  have h : 0 = (0 : ℝ) / r.val := by simp
  rw [Air.zoom_eq _ .base _ _ h,Air.zoom_eq _ .base _ _ h] at hp
  exact ⟨_,hp⟩

lemma germ_le (r) : M.germ x ≤ M.F (x.scale r) := by
  apply ciInf_le _ r
  obtain ⟨b,hb⟩ := Air.bounded x .base
  refine ⟨-b,?_⟩
  rintro _ ⟨t,rfl⟩
  obtain ⟨p,hp⟩ := M.F_diff 0 x t
  change M.V _ _ 0 - _ ≤ _ at hp
  rw [M.V_zero .base,map_zero] at hp
  linarith only [hp,(abs_le.mp (hb p)).1,(abs_le.mp (hb p)).2]

lemma germ_diff {b : ℝ} (h : ∀ p : (cold K).Rep S 0,
    (cold K).profile p x - (cold K).profile p y ≤ b) :
    M.germ x - M.germ y ≤ b := by
  rw [sub_le_comm]
  apply le_ciInf
  intro r
  obtain ⟨p,hp⟩ := M.F_diff x y r
  linarith only [hp,M.germ_le x r,h p]

lemma F_mono {r r' s s' : Factor} (hr : r ≤ r') (hs : s ≤ s') :
    M.F (x.scale r + y.scale s) ≤ M.F (x.scale r' + y.scale s') := by
  obtain ⟨p,hp⟩ := M.diff .base (x.scale r + y.scale s) (x.scale r' + y.scale s')
  rw [map_add,map_add] at hp
  exact sub_nonpos.mp (hp.trans (sub_nonpos.mpr (add_le_add
    (ray_mono x hr p) (ray_mono y hs p))))

lemma mixed {I : Type*} {l : Filter I} {r s : I → Factor}
    (hr : Tendsto (fun i => (r i).val) l (𝓝 0))
    (hs : Tendsto (fun i => (s i).val) l (𝓝 0)) :
    Tendsto (fun i => M.F (x.scale (r i) + y.scale (s i))) l (𝓝 (M.germ (x+y))) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    apply Eventually.of_forall
    intro i
    have h := M.germ_le (x+y) (min (r i) (s i))
    rw [Bag.scale_add] at h
    exact hb.trans_le (h.trans (M.F_mono x y (min_le_left ..) (min_le_right ..)))
  intro b hb
  obtain ⟨t,ht⟩ := exists_lt_of_ciInf_lt hb

  rw [Bag.scale_add] at ht
  filter_upwards [hr.eventually (ge_mem_nhds t.pos),hs.eventually (ge_mem_nhds t.pos)] with i h k
  exact ht.trans_le' (M.F_mono x y h k)

omit [OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry] in
private lemma drip : Tendsto (fun t : Factor => t.val) atBot (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ h => .of_forall fun t => h.trans t.pos, fun b hb => ?_⟩
  exact eventually_lt_atBot (⟨b,hb⟩ : Factor)

lemma germ_scale (r : Factor) : M.germ (x + y.scale r) = M.germ (x + y) := by
  have d : Tendsto (fun t : Factor => (t.prod r).val) atBot (𝓝 0) := by
    simpa using! drip.mul_const r.val
  refine tendsto_nhds_unique (M.mixed _ _ drip drip) ?_
  simpa only [Bag.scale_prod] using M.mixed x y drip d

end Atlas

def Bag.returned (w : Place K) (x : Bag S K) := x.pay (compRate w 1)

abbrev Sky (S : Scene) (K : Type) [Field K] [NumberField K] :=
  ∀ w : Place K, (warm w).Rep S 1

def report (p : Sky S K) (w : Place K) : Bag S K →+ ℝ :=
  (warm w).profile (p w)

namespace Atlas
variable (M : Atlas S) (x y z : Bag S K)

lemma warm_compare :
    ∃ C, ∀ (w : Place K) (t u : Factor), u.val = t.val*t.val → ∀ z,
      ∃ p : (warm w).Rep S 1,
        M.V (warm w) u.val (x.scale t + y.scale u) -
        (M.F (x.scale t + (Bag.returned w z).scale u) + C*t.val)
        ≤ (warm w).profile p y - (warm w).profile p z := by
  obtain ⟨C,hC⟩ := Air.pay_bound x .base
  refine ⟨C,fun w t u e z => ?_⟩
  have hv := Valid.place w u.pos
  obtain ⟨p,hp⟩ := M.diff hv (x.scale t + y.scale u) (x.scale t + z.scale u)
  have eu : 1 = u.val / u.val := by exact (div_self u.pos.ne').symm
  rw [map_add,map_add,add_sub_add_left_eq_sub,Air.zoom_eq _ hv p u eu,
    Air.zoom_eq _ hv p u eu] at hp
  refine ⟨_, (sub_le_sub le_rfl ?_).trans hp⟩
  apply (M.upper u.pos _ w).trans
  have hz : compRate w 1 = compRate w u.val / u.val := by
    cases w; exact eu; simp [compRate]
  let d := compRate w u.val / t.val
  rw [Bag.pay_add,Bag.scale_pay x t (rfl : d = _),Bag.scale_pay z u hz]
  let z' := (z.returned w).scale u
  obtain ⟨q,hq⟩ := M.diff .base ((x.pay d).scale t + z') (x.scale t + z')

  have et : 0 = 0 / t.val := by simp
  rw [map_add,map_add,add_sub_add_right_eq_sub,Air.zoom_eq _ .base q t et,
    Air.zoom_eq _ .base q t et] at hq
  refine sub_le_iff_le_add'.mp (hq.trans (sub_le_iff_le_add'.mpr (hC _ d _ t.pos.le ?_)))
  dsimp [d]
  cases w <;> simp only [compRate,id]
  · rw [e, mul_div_cancel_right₀ _ t.pos.ne']
  · rw [zero_div]; exact t.pos.le

lemma germ_warm (s : Finset (FinPlace K)) (z : Place K → Bag S K) {b : ℝ}
    (h : ∀ p : Sky S K, ∑ w ∈ spots s, (report p w y - report p w (z w)) ≤ b) :
    ∑ w ∈ spots s, (M.germ (x+y) - M.germ (x + (z w).returned w)) ≤ b := by
  obtain ⟨C,hC⟩ := M.warm_compare x y
  have d : Tendsto (fun t : Factor => (t.prod t).val) atBot (𝓝 0) := by
    simpa using! drip.mul drip
  have l (w) := (M.mixed x y drip d).sub
    ((M.mixed x ((z w).returned w) drip d).add (drip.const_mul C))
  simp only [mul_zero,add_zero] at l
  refine le_of_tendsto' (tendsto_finsetSum (spots s) (fun w _ => l w)) ?_
  intro t
  choose p hp using fun w => hC w t (t.prod t) rfl (z w)
  refine le_trans ?_ ((Finset.sum_le_sum (fun w _ => hp w)).trans (h p))
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  exact sub_le_sub (M.product (t.prod t).pos _ s) le_rfl

end Atlas
end OAI.NumberTheory.RankCircuits.PF
end
end

/- OAI.NumberTheory.RankCircuits.PF.Separate -/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

open Filter Topology
variable {S : Scene} {K : Type} [Field K]
 [NumberField K]

structure Moment (S : Scene) (K : Type) [Field K] [NumberField K] where
  H : Bag S K →+ ℝ
  scale (x : Bag S K) (r : Factor) : H (x.scale r) = H x
  diff (x y : Bag S K) {b : ℝ}
    (h : ∀ p : (cold K).Rep S 0, (cold K).profile p x - (cold K).profile p y ≤ b) :
    H x - H y ≤ b
  compare (s : Finset (FinPlace K)) (y : Bag S K) (z : Place K → Bag S K) {b : ℝ}
    (h : ∀ p : Sky S K, ∑ w ∈ spots s, (report p w y - report p w (z w)) ≤ b) :
    ∑ w ∈ spots s, (H y - H ((z w).returned w)) ≤ b

namespace Atlas
variable [OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry] (M : Atlas S)

def changeBy (y x : Bag S K) := M.germ (x+y) - M.germ x

lemma bounded_change (y : Bag S K) : Mean.Bounded (M.changeBy y) := by
  obtain ⟨b,hb⟩ := Air.bounded y .base
  refine ⟨b,fun x => abs_sub_le_iff.mpr
    ⟨M.germ_diff _ _ (fun p => ?_),M.germ_diff _ _ (fun p => ?_)⟩⟩
    <;> rw [map_add] <;> linarith only [(abs_le.mp (hb p)).1,(abs_le.mp (hb p)).2]

include M in
lemma moment : Nonempty (Moment S K) := by
  obtain ⟨E,hE⟩ := Mean.invariant (I := Bag S K)
  let H : Bag S K →+ ℝ := {
    toFun y := E.avg (M.changeBy y)
    map_zero' := by
      rw [show M.changeBy (0 : Bag S K) = fun _ => 0 from funext fun x => by simp [changeBy], E.const]
    map_add' := by
      intro y z
      rw [← hE _ (M.bounded_change z) y,← E.add]
      congr 1
      funext x
      simp only [changeBy,← add_assoc]; ring }
  refine ⟨H, ?_, ?_, ?_⟩
  · intro x r
    exact congrArg E.avg (funext fun y => by rw [changeBy,changeBy,M.germ_scale])
  · intro x y b h
    change E.avg _ - E.avg _ ≤ _
    rw [← E.sub]
    refine E.le_const ((M.bounded_change x).sub (M.bounded_change y)) (fun z => ?_)
    rw [changeBy,changeBy,sub_sub_sub_cancel_right]
    refine M.germ_diff _ _ fun p => ?_
    rw [map_add,map_add,add_sub_add_left_eq_sub]
    exact h p
  · intro s y z b h
    simp only [H,AddMonoidHom.coe_mk,ZeroHom.coe_mk,← E.sub]
    rw [← E.sum]
    refine E.le_const (Mean.Bounded.sum (fun _ _ => (M.bounded_change _).sub (M.bounded_change _)))
      (fun x => ?_)
    simpa only [changeBy,sub_sub_sub_cancel_right] using M.germ_warm x y s z h

end Atlas

namespace Moment
variable (m : Moment S K)

lemma base_mean :
    ∃ E : Mean ((cold K).Rep S 0),
      ∀ x, E.avg (fun p => (cold K).profile p x) = m.H x := by
  let val (x : Bag S K) p := (cold K).profile (S:=S) (c:=0) p x
  let test x y p := val x p - val y p - (m.H x - m.H y)
  obtain ⟨E,hE⟩ := Mean.exists_by_tests (fun f => ∃ x y, f = test x y)
    ⟨0,0,by ext; simp [test]⟩
    (by
      rintro _ _ ⟨x,y,rfl⟩ ⟨u,v,rfl⟩
      refine ⟨x+u,y+v,?_⟩
      funext p
      simp only [test,val,map_add,Pi.add_apply]; ring)
    (by
      rintro _ ⟨x,y,rfl⟩ b hb
      linarith [m.diff x y (fun p => sub_le_iff_le_add.mp (hb p))])
  have h x y : m.H x - m.H y ≤ E.avg (val x) - E.avg (val y) := by
    have hv (x) : Mean.Bounded (val x) := Air.bounded x .base
    have g := hE _ ⟨x,y,rfl⟩ (((hv x).sub (hv y)).sub (.const _))
    unfold test at g
    rwa [E.sub,E.sub,E.const,sub_nonneg] at g
  refine ⟨E, fun x => ?_⟩
  have a := h 0 x
  have b := h x 0
  simp only [val,map_zero,E.const] at a b
  linarith

def test (s : Finset (FinPlace K)) (y : Bag S K) (z : Place K → Bag S K)
    (p : Sky S K) :=
  ∑ w ∈ spots s, ((report p w y - report p w (z w)) -
    (m.H y - m.H ((z w).returned w)))

lemma test_mono {s t : Finset (FinPlace K)} (h : s ⊆ t) (y : Bag S K) (z : Place K → Bag S K) :
    ∃ z', m.test s y z = m.test t y z' := by
  classical
  refine ⟨fun w => if w ∈ spots s then z w else y, ?_⟩
  have hs : spots s ⊆ spots t := by
    rintro (_|v)
    · simp
    · simp only [spots_fin]; exact (h ·)
  funext p
  simp only [test]
  refine Eq.trans ?_ (Finset.sum_subset hs ?_)
  · exact Finset.sum_congr rfl fun w hw => by rw [ite_eq_left hw]
  · intro w _ hw
    rw [ite_eq_right hw]
    cases w
    · simp at hw
    · simp [Bag.returned,compRate,Bag.zero_pay]

lemma test_sup (s y z) (b : ℝ) (h : ∀ p, m.test s y z p ≤ b) : 0 ≤ b := by
  simp only [test] at h
  have e := m.compare s y z (fun p => sub_le_iff_le_add.mp (by
    rw [← Finset.sum_sub_distrib]; exact h p))
  linarith

lemma test_bounded (s y z) : Mean.Bounded (m.test s y z) := by
  have h (w : Place K) x : Mean.Bounded (fun p : Sky S K => report p w x) :=
    (Air.bounded x (.place w zero_lt_one)).comp (fun p : Sky S K => p w)
  unfold test
  exact Mean.Bounded.sum fun w _ => ((h w _).sub (h w _)).sub (.const _)

lemma sky_nonneg : ∃ E : Mean (Sky S K), ∀ s y z, 0 ≤ E.avg (m.test s y z) := by
  classical
  obtain ⟨E,hE⟩ := Mean.exists_by_tests (fun f => ∃ s y z, f = m.test s y z)
    ⟨∅,0,fun _ => 0, by funext; simp [test,Bag.returned,Bag.pay_empty]⟩
    (by
      rintro _ _ ⟨s,y,z,rfl⟩ ⟨t,u,v,rfl⟩
      obtain ⟨z',hz⟩ := m.test_mono (show s ⊆ s ∪ t from Finset.subset_union_left) y z
      obtain ⟨v',hv⟩ := m.test_mono (show t ⊆ s ∪ t from Finset.subset_union_right) u v
      rw [hz,hv]
      refine ⟨s ∪ t,y+u,z'+v',?_⟩
      funext p
      simp only [test,Pi.add_apply,map_add,Bag.returned,Bag.pay_add,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (by rintro _ ⟨s,y,z,rfl⟩; exact m.test_sup s y z)
  exact ⟨E,fun s y z => hE _ ⟨_,_,_,rfl⟩ (m.test_bounded s y z)⟩

def paid (E : Mean (Sky S K)) (w : Place K) (x : Bag S K) :=
  E.avg (fun p => report p w x)

lemma seek : ∃ E : Mean (Sky S K),
    (∀ w x, paid E w x ≤ m.H (x.returned w)) ∧
    (∀ y s, 0 ≤ ∑ w ∈ spots s, (paid E w y - m.H y)) := by
  classical
  obtain ⟨E,hE⟩ := m.sky_nonneg
  refine ⟨E, fun w x => ?_, fun y s => ?_⟩
  · obtain ⟨s,hs⟩ : ∃ s, w ∈ spots s := by
      cases w
      case arch => exact ⟨∅,by simp⟩
      case fin v => exact ⟨{v},by simp⟩
    let z u := if u = w then x else 0
    have h : m.test s 0 z = fun p => m.H (x.returned w) - report p w x := by
      funext p
      unfold test
      rw [Finset.sum_eq_single_of_mem w hs]
      · simp only [z,ite_true,map_zero]; ring
      · intro u _ hu
        simp [z,hu,Bag.returned,Bag.pay_empty]
    have g := hE s 0 z
    rwa [h,E.sub,E.const,sub_nonneg] at g
  · have g := hE s y (fun _ => 0)
    unfold test at g
    simp only [Bag.returned,Bag.pay_empty,map_zero,sub_zero] at g
    simpa only [paid,E.sum,E.sub,E.const] using g

include m in
lemma formula : Nonempty (Formula S K) := by
  obtain ⟨D,hD⟩ := m.base_mean
  obtain ⟨E,hE,pf⟩ := m.seek
  let W (w : Place K) := E.map (fun p => p w)
  let M : Means S K := ⟨arch0 K,D,fun v => W (.fin v),fun σ => W (.arch σ)⟩
  have c u : M.c u = m.H {u} := by
    rw [← hD]
    simp only [Air.profile_one]
    rfl
  have f u v : M.f u v = paid E (.fin v) {u} := by
    simp only [paid,report,Air.profile_one]
    rfl
  have a u σ : M.a u σ = paid E (.arch σ) {u} := by
    simp only [paid,report,Air.profile_one]
    rfl
  refine ⟨M,fun u v => ?_,fun u σ => ?_,fun u s => ?_, fun u r hr => ?_⟩
  · rw [f,c]
    simpa only [Bag.returned,compRate,Bag.zero_pay] using hE (.fin v) {u}
  · rw [a,c]
    simpa only [Bag.returned,compRate,Bag.pay,id_eq,Multiset.map_singleton] using hE (.arch σ) {u}
  · have h := pf {u} s
    rw [sum_spots] at h
    simp only [Finset.sum_sub_distrib] at h
    simp only [f,c,a,Finset.sum_sub_distrib]
    linarith
  · rw [c,c]
    simpa only [Bag.scale,Multiset.map_singleton] using m.scale {u} ⟨r,hr⟩

end Moment
end OAI.NumberTheory.RankCircuits.PF
end
end

/- OAI.NumberTheory.RankCircuits.PF -/
section
namespace OAI.NumberTheory.RankCircuits.PF

theorem exists_formula {S : Scene} (h : S.ModularPrices)
    (K : Type) [Field K] [NumberField K] : Nonempty (Formula S K) := by
  let := Geo.geometry
  obtain ⟨M⟩ := atlas h
  obtain ⟨m⟩ := M.moment (K := K)
  exact m.formula

end OAI.NumberTheory.RankCircuits.PF
end
