import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.PriceFixed.PF04StatesAndPrice
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.PriceFixed.PF01PushHelpers

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section P07bGainsAndGridCash

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Gains, bids, grid independence, cash law, and `BasicPriceTheory` / `PricingFull`
over `Conjectures.Bsd.ShaInitialV2.Fixed.FoldedSqFull`.
Adapted from `OAI/NumberTheory/ShaFiniteness/Ops/{Gains,GridCash,BasicTheory,BasicProof}.lean`
(Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.PriceFixed.Fsq

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShowCurtain
open Conjectures.Bsd.PriceFixed
open Set Filter Topology

lemma allVPlace_sum_above' {K : Type} [Field K] [NumberField K]
    (p : Nat.Primes) {f : AllVPlace K → ℝ} (h : ∀ v, v.1 ≠ p → f v = 0) :
    ∑ᶠ v, f v = ∑ v : VPlace K p, f ⟨p, v⟩ := by
  let e : VPlace K p ↪ AllVPlace K := ⟨fun v => ⟨p, v⟩, fun _ _ h => by simpa using h⟩
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.map e), Finset.sum_map]
  · rfl
  · rintro ⟨q, v⟩ hv
    have : q = p := by by_contra ne; exact hv (h _ ne)
    subst q
    exact Finset.mem_map.mpr ⟨v, Finset.mem_univ _, rfl⟩

lemma tape_lat_burst' {D : Script} {S : SquareFull D} (t : TapeFull S)
    (g : Levels) {p : Nat.Primes} (f : VPlace D.K p → Fin g.n → t.Cut)
    (i : Fin g.n) (B : t.Hist) (v : VPlace D.K p) :
    t.lat (g.burst f i ++ B) ⟨p, v⟩ =
      TapeFull.subPart (t.red ⟨p, v⟩ (f v i)) (t.lat B ⟨p, v⟩) ((t.lat B ⟨p, v⟩).down (g.jump i)) := by
  classical
  obtain ⟨_, _, he, ha, hb⟩ := g.burst_split f i v
  rw [he, List.append_assoc, Tp.lat_append' t _ ha, List.cons_append,
    tape_lat_cons, ite_eq_left (g.step_v f v i), Tp.lat_append' t _ hb,
    Levels.step_X, Levels.step_d]
  rfl

variable {D : Script} [TapeTheoryFull] [FlagTheory.{1}] (S : FoldedSqFull D)

def heater' (v : AllVPlace D.K) : Heater' (X := FoldedSqFull.State S) (S.tape.vert v) where
  red X := S.tape.red v X.val
  mono X Y := S.tape_valid.red_mono v (state_adm' S X) (state_adm' S Y)
  rank X := S.tape_valid.rank_red v (state_adm' S X)
  top := Tp.red_top' S.tape S.tape_valid v
  bot := Tp.red_bot' S.tape S.tape_valid v

variable {p : Nat.Primes} {g f : Levels}
variable {Q R : VPlace D.K p → FoldedSqFull.State S}

lemma lat_charges' (h : ∀ v, g.Supports' (Q v)) (B : S.tape.Hist) (v : VPlace D.K p) :
    S.tape.lat (charges' S g Q ++ B) ⟨p, v⟩ =
      ((heater' S ⟨p, v⟩).heat (Q v) (S.tape.lat B ⟨p, v⟩)).down g.hi := by
  rw [charges_eq', Levels.rounds, ← (heater' S _).run_eq (h v)]
  generalize Fin.last g.n = i
  induction i using Fin.induction with
  | zero => rw [Levels.rush_zero, List.nil_append, Heater'.run_zero]
  | succ i ih =>
    rw [Levels.rush_succ, List.append_assoc, tape_lat_burst', ih, Heater'.run_succ]
    rfl

lemma lat_charges_else' (g : Levels) (Q : VPlace D.K p → FoldedSqFull.State S)
    (B : S.tape.Hist) {v : AllVPlace D.K} (hv : v.1 ≠ p) :
    S.tape.lat (charges' S g Q ++ B) v = S.tape.lat B v :=
  Tp.lat_append' S.tape _ fun m hm => by
    have ha := charges_at' S g Q m hm
    intro he; exact hv (he ▸ ha)

def rise' (Q : VPlace D.K p → FoldedSqFull.State S) (B : S.tape.Hist) (X : S.tape.Cut)
    (v : VPlace D.K p) : ℝ :=
  (S.tape.red ⟨p, v⟩ X).idx
    ((heater' S ⟨p, v⟩).heat (Q v) (S.tape.lat B ⟨p, v⟩)) (S.tape.lat B ⟨p, v⟩)

def gain' (Q : VPlace D.K p → FoldedSqFull.State S) (B : S.tape.Hist) (X : S.tape.Cut) : ℝ :=
  ∑ v, VPlaceWeight v * rise' S Q B X v

def bid' (Q : VPlace D.K p → FoldedSqFull.State S) (X : S.tape.Cut) : ℝ :=
  S.tape.deg [] X + gain' S Q [] X

variable {X Y : S.tape.Cut}

private lemma idx_dip' (hX : S.tape.Adm X) (v : AllVPlace D.K)
    (K L : (S.tape.vert v).Lat) (s : ℝ) :
    (S.tape.red v X).idx (K.down s) L =
      (S.tape.red v X).idx K L - s * len X := by
  rw [← (S.tape.red v X).idx_add K (K.down s) L,
    Tower.Sub.idx_down, S.tape_valid.rank_red _ hX, mul_comm]
  ring

lemma gain_eq' (h : ∀ v, g.Supports' (Q v)) (B : S.tape.Hist) (hX : S.tape.Adm X) :
    S.tape.deg B X + gain' S Q B X =
      S.tape.deg (charges' S g Q ++ B) X + g.hi * len X := by
  have hh := Tp.deg_sub' S.tape (charges' S g Q ++ B) B X
  rw [allVPlace_sum_above' p] at hh
  · simp only [lat_charges' S h, idx_dip' S hX, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, sum_VPlaceWeight, one_mul] at hh
    unfold gain' rise'
    linarith
  · intro v hv
    rw [lat_charges_else' S _ _ _ hv, Tower.Sub.idx_self, mul_zero]

lemma bid_eq' (h : ∀ v, g.Supports' (Q v)) (hX : S.tape.Adm X) :
    bid' S Q X = S.tape.deg (charges' S g Q) X + g.hi * len X := by
  rw [bid', gain_eq' S h _ hX, List.append_nil]

lemma le_gain' (h : ∀ v, Simple (Q v)) (B : S.tape.Hist) (X : S.states) :
    ∑ v, VPlaceWeight v * pair (Q v) (ind X : FoldedSqFull.State S) ≤ gain' S Q B X.val :=
  Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
    ((heater' S ⟨p, v⟩).le_idx (h v) _ _) (VPlaceWeight_pos v).le

lemma gain_top' (h : ∀ v, Simple (Q v)) (B : S.tape.Hist) :
    gain' S Q B ⊤ = ∑ v, VPlaceWeight v * len (Q v) := by
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [rise', Tp.red_top' S.tape S.tape_valid, Tower.Sub.idx_top, Heater'.idx_heat _ (h v)]

lemma bid_top' (h : ∀ v, Simple (Q v)) :
    bid' S Q ⊤ = ∑ v, VPlaceWeight v * len (Q v) := by
  rw [bid', Tp.deg_nil' S.tape, S.tape_valid.cheap_top.2, neg_zero, zero_add, gain_top' S h]

lemma bid_zero' : bid' S (p := p) 0 X = S.tape.deg [] X := by
  simp [bid', gain', rise', Heater'.heat_zero, Tower.Sub.idx_self]

lemma gain_shift' (h : ∀ v, Simple (Q v)) (r : VPlace D.K p → ℝ)
    (B : S.tape.Hist) (hX : S.tape.Adm X) :
    gain' S (fun v => shift (Q v) (r v)) B X =
      gain' S Q B X + (∑ v, VPlaceWeight v * r v) * len X := by
  rw [gain', gain', Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [rise', rise', Heater'.heat_shift _ (h v), idx_dip' S hX]
  ring

lemma bid_shift' (h : ∀ v, Simple (Q v)) (r : VPlace D.K p → ℝ) (hX : S.tape.Adm X) :
    bid' S (fun v => shift (Q v) (r v)) X =
      bid' S Q X + (∑ v, VPlaceWeight v * r v) * len X := by
  rw [bid', bid', gain_shift' S h r _ hX, add_assoc]

lemma rel_gain_le' (h : ∀ v, Simple (Q v)) (k : ∀ v, Simple (R v)) (le : Q ≤ R)
    (B : S.tape.Hist) (hX : S.tape.Adm X) (hY : S.tape.Adm Y) (hxy : X ≤ Y) :
    gain' S Q B Y - gain' S Q B X ≤ gain' S R B Y - gain' S R B X := by
  suffices gain' S R B X - gain' S Q B X ≤ gain' S R B Y - gain' S Q B Y by linarith
  unfold gain'
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← mul_sub, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (VPlaceWeight_pos v).le
  have sub (Z : S.tape.Cut) :
      rise' S R B Z v - rise' S Q B Z v =
        (S.tape.red ⟨p, v⟩ Z).idx
          ((heater' S ⟨p, v⟩).heat (R v) (S.tape.lat B ⟨p, v⟩))
          ((heater' S ⟨p, v⟩).heat (Q v) (S.tape.lat B ⟨p, v⟩)) :=
    (sub_eq_iff_eq_add).mpr (Tower.Sub.idx_add ..).symm
  rw [sub, sub]
  exact Tower.Sub.idx_mono (S.tape_valid.red_mono _ hX hY hxy)
    (Heater'.heat_mono _ (h v) (k v) (le v) le_rfl)

lemma rel_bid_le' (h : ∀ v, Simple (Q v)) (k : ∀ v, Simple (R v)) (le : Q ≤ R)
    (hX : S.tape.Adm X) (hY : S.tape.Adm Y) (hxy : X ≤ Y) :
    bid' S Q Y - bid' S Q X ≤ bid' S R Y - bid' S R X := by
  unfold bid'
  linarith [rel_gain_le' S h k le [] hX hY hxy]

/-! ## Grid independence & Cash Law (`Ops/GridCash.lean`) -/

lemma gridPrice_mono' (hp : Unram D.K p) (h : ∀ v, g.Supports' (Q v))
    (k : ∀ v, f.Supports' (R v)) (le : Q ≤ R) :
    gridPrice' S g Q ≤ gridPrice' S f R := by
  rw [← rawFlag_le_rawFlag' S, raw_gridPrice' S _ _ hp, raw_gridPrice' S _ _ hp]
  refine (Tp.atPrice' S.tape S.tape_valid _).compare
    (Tp.atPrice' S.tape S.tape_valid _) _ _ (fun _ => Iff.rfl) ?_
  intro X Y hx hy hxy
  have ax := subset_closure (s := {Z | S.tape.Small Z}) hx
  have ay := subset_closure (s := {Z | S.tape.Small Z}) hy
  have b := rel_bid_le' S (fun v => (h v).simple) (fun v => (k v).simple) le ax ay hxy
  rw [bid_eq' S h ax, bid_eq' S h ay, bid_eq' S k ax, bid_eq' S k ay] at b
  exact b

lemma gridPrice_congr' (hp : Unram D.K p) (h : ∀ v, g.Supports' (Q v))
    (k : ∀ v, f.Supports' (Q v)) :
    gridPrice' S g Q = gridPrice' S f Q :=
  (gridPrice_mono' S hp h k le_rfl).antisymm (gridPrice_mono' S hp k h le_rfl)

lemma simplePrice_eq' (hp : Unram D.K p) (h : ∀ v, g.Supports' (Q v)) :
    simplePrice' S Q = gridPrice' S g Q := by
  have e : ∃ g : Levels, ∀ v, g.Supports' (Q v) := ⟨_, h⟩
  rw [simplePrice', dite_eq_left e]
  exact gridPrice_congr' S hp e.choose_spec h

lemma gridPrice_shift' (hp : Unram D.K p) (h : ∀ v, g.Supports' (Q v))
    (r : VPlace D.K p → ℝ) (k : ∀ v, f.Supports' (shift (Q v) (r v))) :
    gridPrice' S f (fun v => shift (Q v) (r v)) =
      shift (gridPrice' S g Q) (∑ v, VPlaceWeight v * r v) := by
  apply (isometry_rawFlag' S).injective
  rw [rawFlag_shift', raw_gridPrice' S _ _ hp, raw_gridPrice' S _ _ hp, shift_shift]
  refine (Tp.atPrice' S.tape S.tape_valid _).congr
    (Tp.atPrice' S.tape S.tape_valid _) _ _ (fun _ => Iff.rfl) ?_
  intro X hx
  have ax := subset_closure (s := {Z | S.tape.Small Z}) hx
  rw [add_mul, ← add_assoc]
  have b := bid_shift' S (fun v => (h v).simple) r ax
  rw [bid_eq' S k ax, bid_eq' S h ax] at b
  exact b

lemma len_gridPrice' (hp : Unram D.K p) (h : ∀ v, g.Supports' (Q v)) :
    len (gridPrice' S g Q) = ∑ v, VPlaceWeight v * len (Q v) := by
  rw [← len_rawFlag' S, raw_gridPrice' S _ _ hp, len_shift,
    Tp.len_price' S.tape S.tape_valid, rate_raw' S, one_mul,
    ← bid_top' S (fun v => (h v).simple),
    bid_eq' S h (subset_closure (tape_small_top S.tape S.tape_valid)),
    tape_len_top S.tape S.tape_valid, mul_one]

private lemma cashLaw_mk' {X : Type 1} {I : Type} [Flags X] [FlagTheory.{1}] [Fintype I]
    {w : I → ℝ} {D : Set X} {p : (I → X) → X}
    (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (hsup : ∀ ⦃x y⦄, x ∈ D → y ∈ D → x ⊔ y ∈ D)
    (hsh : ∀ ⦃x⦄, x ∈ D → ∀ r, shift x r ∈ D)
    (hmono : ∀ ⦃x y⦄, (∀ i, x i ∈ D) → (∀ i, y i ∈ D) → x ≤ y → p x ≤ p y)
    (hcash : ∀ ⦃x⦄, (∀ i, x i ∈ D) → ∀ r : I → ℝ,
      p (fun i => shift (x i) (r i)) = shift (p x) (∑ i, w i * r i))
    (htr : ∀ ⦃x⦄, (∀ i, x i ∈ D) → len (p x) = ∑ i, w i * len (x i)) :
    Ops.CashLaw w D p where
  pos := hpos
  sum_one := hsum
  sup_mem := hsup
  shift_mem := hsh
  mono := hmono
  cash := hcash
  trace := htr
  dist_le := by
    intro x y hx hy
    classical
    have hgap : ∀ {a b : I → X}, (∀ i, a i ∈ D) → (∀ i, b i ∈ D) →
        gap (p a) (p b) ≤ ∑ i, w i * gap (a i) (b i) := fun {a b} ha hb => by
      have hz : ∀ i, (a ⊔ b) i ∈ D := fun i => hsup (ha i) (hb i)
      rw [gap_eq_sup]
      refine (sub_le_sub (len_mono (sup_le (hmono ha hz le_sup_left)
        (hmono hb hz le_sup_right))) le_rfl).trans_eq ?_
      rw [htr hz, htr hb]
      simp only [gap_eq_sup, mul_sub, Finset.sum_sub_distrib, Pi.sup_apply]
    have hcall : ∀ {a b : I → X}, (∀ i, a i ∈ D) → (∀ i, b i ∈ D) → ∀ r : I → ℝ,
        call (p a) (p b) (∑ i, w i * r i) ≤ ∑ i, w i * call (a i) (b i) (r i) :=
      fun {a b} ha hb r => by
        rw [call, ← hcash ha]
        exact hgap hb (fun i => hsh (ha i) (r i))
    have hsingle : ∀ {a b : I → X}, (∀ j, a j ∈ D) → (∀ j, b j ∈ D) → ∀ i : I,
        (∀ j, j ≠ i → a j = b j) → dist (p a) (p b) ≤ w i * dist (a i) (b i) :=
      fun {a b} ha hb i he => by
        have hcs : ∀ s : ℝ, call (p a) (p b) s ≤ call (dil (w i) (a i)) (dil (w i) (b i)) s :=
          fun s => by
            let t := s / w i
            have eq : s = w i * t := (mul_div_cancel₀ s (hpos i).ne').symm
            rw [eq, call_dil _ _ (hpos i).le]
            have k := hcall ha hb (fun j => if j = i then t else 0)
            rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),
              Finset.sum_eq_single_of_mem i (Finset.mem_univ i), ite_eq_left rfl] at k
            · exact k
            · intro j _ h; simp [h, he j h, call, shift_zero_eq, gap_self]
            · intro j _ h; simp [h]
        have hcs' : ∀ s : ℝ, call (p b) (p a) s ≤ call (dil (w i) (b i)) (dil (w i) (a i)) s :=
          fun s => by
            let t := s / w i
            have eq : s = w i * t := (mul_div_cancel₀ s (hpos i).ne').symm
            rw [eq, call_dil _ _ (hpos i).le]
            have k := hcall hb ha (fun j => if j = i then t else 0)
            rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),
              Finset.sum_eq_single_of_mem i (Finset.mem_univ i), ite_eq_left rfl] at k
            · exact k
            · intro j _ h; simp [h, (he j h).symm, call, shift_zero_eq, gap_self]
            · intro j _ h; simp [h]
        rw [← dist_dil (hpos i).le]
        refine le_of_sq_le_sq ?_ dist_nonneg
        rw [← area_bt', ← area_bt', area, area]
        refine mul_le_mul_of_nonneg_left (MeasureTheory.integral_mono ?_ ?_ ?_) (by norm_num)
        · exact MeasureTheory.Integrable.add (LawTheory.integrableOn_call ..) (LawTheory.integrableOn_call ..)
        · exact MeasureTheory.Integrable.add (LawTheory.integrableOn_call ..) (LawTheory.integrableOn_call ..)
        · exact fun s => add_le_add (hcs s) (hcs' s)
    suffices ∀ s : Finset I, (∀ i, i ∉ s → x i = y i) →
        dist (p x) (p y) ≤ ∑ i ∈ s, w i * dist (x i) (y i) from
      this Finset.univ (by simp)
    intro s
    induction s using Finset.induction_on generalizing x with
    | empty =>
      intro he
      have : x = y := funext fun i => he i (by simp)
      simp [this]
    | @insert i s hi ih =>
      intro he
      let z := Function.update x i (y i)
      have zi : z i = y i := Function.update_self ..
      have zj : ∀ j, j ≠ i → z j = x j := fun _ h => Function.update_of_ne h _ _
      have hz : ∀ j, z j ∈ D := fun j => by
        rcases eq_or_ne j i with rfl | h
        · rw [zi]; exact hy j
        · rw [zj j h]; exact hx j
      rw [Finset.sum_insert hi]
      refine (dist_triangle _ (p z) _).trans (add_le_add ?_ ?_)
      · simpa only [zi] using hsingle hx hz i (fun j h => (zj j h).symm)
      · have eq : ∀ j ∉ s, z j = y j := fun j hj => by
          rcases eq_or_ne j i with rfl | h
          · exact zi
          · rw [zj j h, he j (by simp [h, hj])]
        refine (ih hz eq).trans_eq (Finset.sum_congr rfl fun j hj => ?_)
        rw [zj j (ne_of_mem_of_not_mem hj hi)]

lemma simple_cashLaw' (hp : Unram D.K p) :
    Ops.CashLaw VPlaceWeight {x | Simple x} (simplePrice' S (p := p)) :=
  cashLaw_mk' VPlaceWeight_pos sum_VPlaceWeight (fun _ _ => Simple.sup) (fun _ => Simple.shift)
    (fun Q R hx hy le => by
      obtain ⟨g, h⟩ := exists_common_levels' hx
      obtain ⟨f, k⟩ := exists_common_levels' hy
      rw [simplePrice_eq' S hp h, simplePrice_eq' S hp k]
      exact gridPrice_mono' S hp h k le)
    (fun Q hx r => by
      obtain ⟨g, h⟩ := exists_common_levels' hx
      obtain ⟨f, k⟩ := exists_common_levels' (fun v => (h v).simple.shift (r v))
      rw [simplePrice_eq' S hp k, simplePrice_eq' S hp h]
      exact gridPrice_shift' S hp h r k)
    (fun Q hx => by
      obtain ⟨g, h⟩ := exists_common_levels' hx
      rw [simplePrice_eq' S hp h, len_gridPrice' S hp h])

lemma cashLaw' (hp : Unram D.K p) :
    Ops.CashLaw VPlaceWeight Set.univ (price' S (p := p)) :=
  cashLaw_extend (simple_cashLaw' S hp) dense_simple'

lemma extension_grid' (hp : Unram D.K p) (h : ∀ v, g.Supports' (Q v)) :
    price' S Q = gridPrice' S g Q :=
  (cashExtend_eq' (simple_cashLaw' S hp) dense_simple' (fun v => (h v).simple)).trans
    (simplePrice_eq' S hp h)

lemma extension_zero' (hp : Unram D.K p) : price' S (p := p) 0 = 0 := by
  obtain ⟨g, h⟩ := exists_common_levels' (x := (0 : VPlace D.K p → FoldedSqFull.State S))
    (fun _ => simple_zero)
  apply (isometry_rawFlag' S).injective
  rw [extension_grid' S hp h, raw_gridPrice' S _ _ hp, rawFlag_zero']
  suffices shift (Tp.price' S.tape (charges' S (p := p) g 0)) g.hi =
      shift (Tp.price' S.tape []) 0 by
    have hz : Tp.price' S.tape [] = 0 :=
      le_antisymm (by
        rw [show (0 : F S.tape.Cut) = anchor 0 from by simp [anchor, shift_zero_eq], le_anchor_iff']
        intro s hs
        rw [Tp.cut_price' S.tape S.tape_valid]
        have hopt_bot : S.tape.Opt [] 0 ⊥ := by
          obtain ⟨Y, hY, eq⟩ := (S.tape_valid.delay_good []).attain 0
          refine ⟨tape_small_bot S.tape S.tape_valid,
            ((S.tape_valid.delay_good []).bound (tape_small_bot S.tape S.tape_valid) 0).antisymm ?_⟩
          rw [← eq]
          change S.tape.deg [] Y + 0 * len Y ≤ S.tape.deg [] ⊥ + 0 * len ⊥
          rw [Tp.deg_bot' S.tape S.tape_valid, zero_mul, zero_mul, add_zero, add_zero]
          exact Tp.deg_nonpos' S.tape S.tape_valid hY []
        exact bot_unique (delay_opt_mono (S.tape_valid.delay_good [])
          (delay_opt_leader (S.tape_valid.delay_good []) (-s)) hopt_bot (neg_lt_zero.mpr hs)))
        (by
          rw [show (0 : F S.tape.Cut) = anchor 0 from by simp [anchor, shift_zero_eq],
            anchor_le_iff', Tp.cut_price' S.tape S.tape_valid, neg_zero]
          have htop : (S.tape.delay []).Opt 0 ⊤ := by
            have ht := tape_opt_top S.tape S.tape_valid []
            have hc : scHistCost S.tape [] = 0 := by simp [scHistCost]
            rw [hc] at ht
            exact ht
          exact top_unique (delay_le_leader htop))
    simpa [hz, shift_zero_eq] using this
  refine (Tp.atPrice' S.tape S.tape_valid _).congr
    (Tp.atPrice' S.tape S.tape_valid _) _ _ (fun _ => Iff.rfl) ?_
  intro X hx
  change S.tape.deg _ X + _ = S.tape.deg [] X + _
  rw [← bid_eq' S h (subset_closure hx), bid_zero' S, zero_mul, add_zero]

/-! ## Gate equivariance (`Ops/BasicProof.lean`) -/

lemma charges_act' (g : Levels) (Q : VPlace D.K p → FoldedSqFull.State S) (k : Gate) :
    charges' S g (fun v => gateAct S.motion k (Q v)) =
      (charges' S g Q).instCut (Tp.motion S.tape S.tape_valid k) := by
  rw [charges_eq', charges_eq', Levels.instCut_rounds]
  congr 1; funext v i
  rw [gateAct_cut', coe_motion' S]

lemma gridPrice_act' (hp : Unram D.K p) (g : Levels)
    (Q : VPlace D.K p → FoldedSqFull.State S) (k : Gate) :
    gridPrice' S g (fun v => gateAct S.motion k (Q v)) =
      gateAct S.motion k (gridPrice' S g Q) := by
  apply (isometry_rawFlag' S).injective
  rw [rawFlag_act' S, raw_gridPrice' S _ _ hp, raw_gridPrice' S _ _ hp,
    charges_act' S, Tp.price_motion' S.tape S.tape_valid, gateAct_shift']

lemma extension_act' (hp : Unram D.K p) (Q : VPlace D.K p → FoldedSqFull.State S) (k : Gate) :
    price' S (fun v => gateAct S.motion k (Q v)) = gateAct S.motion k (price' S Q) := by
  have cp : Continuous (price' S (p := p)) := continuous_cashExtend' (simple_cashLaw' S hp) _
  have ca : Continuous (gateAct S.motion k : FoldedSqFull.State S → FoldedSqFull.State S) :=
    (gateAct_isometry' (X := FoldedSqFull.State S) S.motion k).continuous
  have hc : IsClosed {Q : VPlace D.K p → FoldedSqFull.State S |
      price' S (fun v => gateAct S.motion k (Q v)) = gateAct S.motion k (price' S Q)} :=
    isClosed_eq (cp.comp (continuous_pi fun i => ca.comp (continuous_apply i))) (ca.comp cp)
  refine closure_minimal ?_ hc (dense_forall_mem' dense_simple' (VPlace D.K p) Q)
  intro Q h
  obtain ⟨g, hg⟩ := exists_common_levels' h
  have hk : ∀ v, g.Supports' (gateAct S.motion k (Q v)) :=
    fun v s t hst => by rw [gateAct_cut', gateAct_cut', hg v hst]
  change price' S (fun v => gateAct S.motion k (Q v)) = gateAct S.motion k (price' S Q)
  rw [extension_grid' S hp hk, extension_grid' S hp hg, gridPrice_act' S hp]

lemma pricingFixed_proof' (hp : Unram D.K p) : PricingFull S p (price' S (p := p)) where
  law := cashLaw' S hp
  act := extension_act' S hp
  zero := extension_zero' S hp

/-! ## Convenience accessors for `P08` -/

lemma len_price' (hp : Unram D.K p) (Q : VPlace D.K p → FoldedSqFull.State S) :
    len (price' S Q) = ∑ v, VPlaceWeight v * len (Q v) :=
  (cashLaw' S hp).trace (fun _ => trivial)

lemma dist_price_le' (hp : Unram D.K p) (Q R : VPlace D.K p → FoldedSqFull.State S) :
    dist (price' S Q) (price' S R) ≤ ∑ v, VPlaceWeight v * dist (Q v) (R v) :=
  cashLaw_dist_le (cashLaw' S hp) (fun _ => trivial) (fun _ => trivial)

lemma size_price_le' (hp : Unram D.K p) (Q : VPlace D.K p → FoldedSqFull.State S) :
    size (price' S Q) ≤ ∑ v, VPlaceWeight v * size (Q v) := by
  simpa [extension_zero' S hp, dist_origin] using dist_price_le' S hp Q 0

lemma size_price_const_le' (hp : Unram D.K p) (x : FoldedSqFull.State S) :
    size (price' S (p := p) fun _ => x) ≤ size x :=
  (size_price_le' S hp _).trans_eq (by rw [← Finset.sum_mul, sum_VPlaceWeight, one_mul])

lemma continuous_price' (hp : Unram D.K p) : Continuous (price' S (p := p)) :=
  continuous_cashExtend' (simple_cashLaw' S hp) _

lemma raw_price' (hp : Unram D.K p) (h : ∀ v, g.Supports' (Q v)) :
    rawFlag' S (price' S Q) = shift (Tp.price' S.tape (charges' S g Q)) g.hi := by
  rw [extension_grid' S hp h]
  exact raw_gridPrice' S _ _ hp

lemma cut_price_val' (hp : Unram D.K p) (h : ∀ v, g.Supports' (Q v)) (t : ℝ) :
    (cut (price' S Q) t).val = S.tape.hn (charges' S g Q) (g.hi - t) := by
  have hp' := push_cut (X := FoldedSqFull.State S) (Y := F S.tape.Cut)
    (embed_toPush (f := (Subtype.val : S.states → S.tape.Cut)) (embed_states' S))
    (price' S Q) t
  rw [show (cut (price' S Q) t).val = cut (rawFlag' S (price' S Q)) t from hp'.symm,
    raw_price' S hp h, cut_shift, Tp.cut_price' S.tape S.tape_valid, neg_sub]

lemma nice_cut_price' (hp : Unram D.K p) (h : ∀ v, g.Supports' (Q v)) (t : ℝ) :
    S.Nice (cut (price' S Q) t).val := by
  rw [cut_price_val' S hp h]
  exact (stored_charges' S g Q hp).nice_hn _

end Conjectures.Bsd.PriceFixed.Fsq

end
end P07bGainsAndGridCash

section P08PriceTheoryFixed

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Composition, support inequalities, diagonal price asymptotics, and final proof of
`Conjectures.Bsd.ShaInitialV2.Fixed.BlockPriceTheoryFixed` (zero `noFolded`, zero `exfalso`).
Adapted from `OAI/NumberTheory/ShaFiniteness/Ops/{Compose,Support,Asymptote,PriceProof}.lean`
(Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.PriceFixed.Fsq

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShowCurtain
open Conjectures.Bsd.PriceFixed
open Set Filter Topology

private lemma idx_both' {H : Stage} {M : H.Motion} {T : Tower M}
    (U : T.Sub) (K L : T.Lat) (s : ℝ) :
    U.idx (K.down s) (L.down s) = U.idx K L := by
  have a := U.idx_add K (K.down s) (L.down s)
  have b := U.idx_add K L (L.down s)
  rw [U.idx_down] at a b
  linarith

private lemma cont_sum' {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : α => (0 : ℝ))
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma cont_pair_mk' {X : Type 1} [Flags X] [FlagTheory.{1}]
    {α : Type*} [TopologicalSpace α] {f g : α → X}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun a => pair (f a) (g a) :=
  continuous_pair_comp hf hg

private lemma cont_cadd_mk' {X : Type 1} [Flags X] [FlagTheory.{1}]
    {α : Type*} [TopologicalSpace α] {f g : α → X}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun a => cadd (f a) (g a) :=
  continuous_cadd_comp hf hg

private lemma cont_size_sq_mk' {X : Type 1} [Flags X] [FlagTheory.{1}]
    {α : Type*} [TopologicalSpace α] {f : α → X} (hf : Continuous f) :
    Continuous fun a => size (f a) ^ 2 :=
  (continuous_size.comp hf).pow 2

variable {D : Script} [TapeTheoryFull] [FlagTheory.{1}] (S : FoldedSqFull D)
variable {p : Nat.Primes} (hp : Unram D.K p)
variable {Q R : VPlace D.K p → FoldedSqFull.State S}

/-! ## 1. Composing simple charges (`Ops/Compose.lean`) -/

lemma heat_cadd' (u : AllVPlace D.K) {x y : FoldedSqFull.State S}
    (hx : SimpleOn' S.cheapSet x) (hy : SimpleOn' S.cheapSet y) :
    (heater' S u).heat (cadd x y) 0 =
      (heater' S u).heat y ((heater' S u).heat x 0) :=
  (heater' S u).heat_cadd hx hy
    ⟨fun _ ha _ hb => (basis_cheap' S).supClosed ha hb,
     fun _ ha _ hb => (basis_cheap' S).infClosed ha hb⟩
    (fun _ ha _ hb => S.tape_valid.red_cheap u ha hb)

lemma bid_cadd' {g : Levels} (h : ∀ v, g.Supports' (Q v))
    (hQ : ∀ v, SimpleOn' S.cheapSet (Q v))
    (hR : ∀ v, SimpleOn' S.cheapSet (R v)) (X : S.tape.Cut) :
    bid' S (fun v => cadd (Q v) (R v)) X =
      bid' S Q X + gain' S R (charges' S g Q) X := by
  rw [bid', bid', add_assoc]
  congr 1
  rw [gain', gain', gain', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← mul_add]
  congr 1
  rw [rise', rise', rise', ← List.append_nil (charges' S g Q), lat_charges' S h,
    show S.tape.lat [] ⟨p, v⟩ = 0 from rfl, heat_cadd' S _ (hQ _) (hR _),
    Heater'.heat_down _ (hR _).simple, idx_both', add_comm, Tower.Sub.idx_add]

lemma le_bid_cadd' (hQ : ∀ v, SimpleOn' S.cheapSet (Q v))
    (hR : ∀ v, SimpleOn' S.cheapSet (R v)) (X : S.states) :
    bid' S Q X.val + ∑ v, VPlaceWeight v * pair (R v) (ind X : FoldedSqFull.State S) ≤
      bid' S (fun v => cadd (Q v) (R v)) X.val := by
  obtain ⟨g, h⟩ := exists_common_levels' (fun v => (hQ v).simple)
  rw [bid_cadd' S h hQ hR]
  exact add_le_add le_rfl (le_gain' S (fun v => (hR v).simple) _ X)

/-! ## 2. Support inequalities (`Ops/Support.lean`) -/

private lemma closure_ind' {α : Type*} [TopologicalSpace α] {A : Set α}
    {P : α → Prop} (x : α) (hx : x ∈ closure A) (hc : IsClosed {x | P x})
    (h : ∀ x ∈ A, P x) : P x :=
  closure_minimal (fun _ => h _) hc hx

section WithHp
include hp

lemma bid_le' (h : ∀ v, Simple (Q v)) {X : S.states} (hX : S.Nice X.val) :
    bid' S Q X.val ≤ pair (price' S Q) (ind X : FoldedSqFull.State S) := by
  obtain ⟨g, hg⟩ := exists_common_levels' h
  rw [bid_eq' S hg (state_adm' S X), ← pair_rawFlag' S, rawFlag_ind' S,
    raw_price' S hp hg, pair_shift_left, len_ind']
  exact add_le_add (Tp.deg_le_pair' S.tape S.tape_valid _ hX.small) le_rfl

lemma bid_cut_price' (h : ∀ v, Simple (Q v)) (t : ℝ) :
    bid' S Q (cut (price' S Q) t).val =
      pair (price' S Q) (ind (cut (price' S Q) t) : FoldedSqFull.State S) := by
  obtain ⟨g, hg⟩ := exists_common_levels' h
  let X : S.states := cut (price' S Q) t
  change bid' S Q X.val = pair (price' S Q) (ind X : FoldedSqFull.State S)
  have k : S.tape.Opt (charges' S g Q) (g.hi - t) X.val := by
    rw [show X.val = _ from cut_price_val' S hp hg t]
    exact delay_opt_leader (S.tape_valid.delay_good _) _
  rw [bid_eq' S hg (state_adm' S X), ← pair_rawFlag' S, rawFlag_ind' S,
    raw_price' S hp hg, pair_shift_left, len_ind', Tp.deg_eq_pair' S.tape S.tape_valid k]

lemma nice_cut_price_simple' (h : ∀ v, Simple (Q v)) (t : ℝ) :
    S.Nice (cut (price' S Q) t).val :=
  let ⟨_, hg⟩ := exists_common_levels' h
  nice_cut_price' S hp hg t

lemma support_price' (Q : VPlace D.K p → FoldedSqFull.State S) {X : S.states} (hX : S.Nice X.val) :
    ∑ v, VPlaceWeight v * pair (Q v) (ind X : FoldedSqFull.State S) ≤
      pair (price' S Q) (ind X : FoldedSqFull.State S) + S.tape.ht X.val := by
  have cp := continuous_price' S hp
  refine closure_ind' Q (dense_forall_mem' dense_simple' (VPlace D.K p) Q)
    (isClosed_le (cont_sum' _ fun v _ =>
        continuous_const.mul ((continuous_pair.comp ((continuous_apply v).prodMk continuous_const))))
      ((continuous_pair.comp (cp.prodMk continuous_const)).add continuous_const))
    (fun Q h => ?_)
  have b := bid_le' S hp h hX
  rw [bid', Tp.deg_nil' S.tape] at b
  change ∑ v, VPlaceWeight v * pair (Q v) (ind X : FoldedSqFull.State S) ≤
    pair (price' S Q) (ind X : FoldedSqFull.State S) + S.tape.ht X.val
  linarith [le_gain' S h [] X]

lemma support_cheap' (Q : VPlace D.K p → FoldedSqFull.State S) {X : S.states}
    (hX : S.tape.Cheap X.val) :
    ∑ v, VPlaceWeight v * pair (Q v) (ind X : FoldedSqFull.State S) ≤
      pair (price' S Q) (ind X : FoldedSqFull.State S) := by
  simpa only [hX.2, add_zero] using support_price' S hp Q (cheap_nice' S hX)

omit hp in
private lemma weighted_layers' (Q : VPlace D.K p → FoldedSqFull.State S) :
    Layered (fun x => ∑ v, VPlaceWeight v * pair (Q v) x) :=
  Layered.sum fun v _ => (Layered.pair_right (Q v)).const_mul _

lemma support_lives' (Q : VPlace D.K p → FoldedSqFull.State S)
    {x : FoldedSqFull.State S} (hx : ∀ t, cut x t ∈ S.cheapSet) :
    ∑ v, VPlaceWeight v * pair (Q v) x ≤ pair (price' S Q) x := by
  refine (weighted_layers' S Q).le (Layered.pair_right _) ?_ x
    (fun t => support_cheap' S hp Q (hx t))
  have hind : (ind (⊤ : S.states) : FoldedSqFull.State S) = anchor 1 :=
    cut_ext' fun t => by rw [cut_ind, cut_anchor']; split_ifs <;> first | rfl | linarith
  simp [hind, anchor, pair_shift_right, pair_zero_right, len_price' S hp]

lemma price_const' {x : FoldedSqFull.State S} (hx : ∀ t, cut x t ∈ S.cheapSet) :
    price' S (p := p) (fun _ => x) = x := by
  have k := support_lives' S hp (fun _ => x) hx
  rw [← Finset.sum_mul, sum_VPlaceWeight, one_mul, pair_self] at k
  apply dist_eq_zero.mp
  nlinarith [dist_sq_eq (price' S (p := p) fun _ => x) x,
    pow_le_pow_left₀ (size_nonneg _) (size_price_const_le' S hp x) 2]

private lemma increment_simple'
    (hQ : ∀ v, SimpleOn' S.cheapSet (Q v))
    (hR : ∀ v, SimpleOn' S.cheapSet (R v)) :
    size (price' S Q) ^ 2 + ∑ v, VPlaceWeight v * pair (R v) (price' S Q) ≤
      pair (price' S (fun v => cadd (Q v) (R v))) (price' S Q) := by
  rw [← pair_self]
  refine ((Layered.pair_right _).add (weighted_layers' S R)).le
    (Layered.pair_right _) ?_ (price' S Q) ?_
  · have hind : (ind (⊤ : S.states) : FoldedSqFull.State S) = anchor 1 :=
      cut_ext' fun t => by rw [cut_ind, cut_anchor']; split_ifs <;> first | rfl | linarith
    simp [hind, anchor, pair_shift_right, pair_zero_right, len_price' S hp,
      len_cadd, mul_add, Finset.sum_add_distrib]
  · intro t
    have h := fun v => (hQ v).simple
    rw [← bid_cut_price' S hp h]
    exact (le_bid_cadd' S hQ hR _).trans (bid_le' S hp
      (fun v => (h v).cadd (hR v).simple)
      (nice_cut_price_simple' S hp h t))

lemma increment' (hQ : ∀ v, ∀ t, cut (Q v) t ∈ S.cheapSet)
    (hR : ∀ v, ∀ t, cut (R v) t ∈ S.cheapSet) :
    size (price' S Q) ^ 2 + ∑ v, VPlaceWeight v * pair (R v) (price' S Q) ≤
      pair (price' S (fun v => cadd (Q v) (R v))) (price' S Q) := by
  have cp := continuous_price' S hp
  let d := {x : FoldedSqFull.State S | SimpleOn' S.cheapSet x}
  have cl {T : VPlace D.K p → FoldedSqFull.State S} (h : ∀ v, ∀ t, cut (T v) t ∈ S.cheapSet) :
      T ∈ closure {T | ∀ v, T v ∈ d} := by
    rw [closure_forall_mem' (fun _ => d)]
    intro v
    exact (basis_cheap' S).mem_closure_simpleOn_iff'.mpr fun t =>
      (basis_cheap' S).subset_complete (h v t)
  have hQ_step : ∀ Q₀ : VPlace D.K p → FoldedSqFull.State S, (∀ v, Q₀ v ∈ d) →
      size (price' S Q₀) ^ 2 + ∑ v, VPlaceWeight v * pair (R v) (price' S Q₀) ≤
        pair (price' S (fun v => cadd (Q₀ v) (R v))) (price' S Q₀) := by
    intro Q₀ hQ₀
    refine closure_ind'
      (P := fun R₀ : VPlace D.K p → FoldedSqFull.State S =>
        size (price' S Q₀) ^ 2 + ∑ v, VPlaceWeight v * pair (R₀ v) (price' S Q₀) ≤
          pair (price' S (fun v => cadd (Q₀ v) (R₀ v))) (price' S Q₀))
      R (cl hR) ?_ (fun R₀ hR₀ => increment_simple' S hp hQ₀ hR₀)
    refine isClosed_le ?_ ?_
    · exact continuous_const.add (cont_sum' Finset.univ fun v _ =>
        continuous_const.mul (cont_pair_mk' (continuous_apply v) continuous_const))
    · exact cont_pair_mk'
        (cp.comp (continuous_pi fun v => cont_cadd_mk' continuous_const (continuous_apply v)))
        continuous_const
  refine closure_ind'
    (P := fun Q₀ : VPlace D.K p → FoldedSqFull.State S =>
      size (price' S Q₀) ^ 2 + ∑ v, VPlaceWeight v * pair (R v) (price' S Q₀) ≤
        pair (price' S (fun v => cadd (Q₀ v) (R v))) (price' S Q₀))
    Q (cl hQ) ?_ hQ_step
  refine isClosed_le ?_ ?_
  · exact (cont_size_sq_mk' cp).add (cont_sum' Finset.univ fun v _ =>
      continuous_const.mul (cont_pair_mk' continuous_const cp))
  · exact cont_pair_mk'
      (cp.comp (continuous_pi fun v => cont_cadd_mk' (continuous_apply v) continuous_const))
      cp

/-! ## 3. Diagonal asymptotics (`Ops/Asymptote.lean`) -/

private lemma test_asymptote' {y : FoldedSqFull.State S} (hy : SimpleOn' (finSet' S) y) :
    ∃ C : ℝ, ∀ x : FoldedSqFull.State S,
      pair y x ≤ pair y (price' S (p := p) (fun _ => x)) + C := by
  obtain ⟨g, hg⟩ := simple_levels hy.simple
  let X (i : Fin g.n) : S.states := cut y (g.val i.succ)
  refine ⟨∑ i, g.jump i * S.tape.ht (X i).val, fun x => ?_⟩
  rw [hg.pair_eq, hg.pair_eq, len_price' S hp, ← Finset.sum_mul, sum_VPlaceWeight, one_mul]
  have hs : ∑ i, g.jump i * pair (ind (X i) : FoldedSqFull.State S) x ≤
      ∑ i, (g.jump i * pair (ind (X i) : FoldedSqFull.State S) (price' S (p := p) (fun _ => x)) +
        g.jump i * S.tape.ht (X i).val) :=
    Finset.sum_le_sum fun i _ => by
      rw [← mul_add, AR.pair_comm _ x, AR.pair_comm _ (price' S _)]
      apply mul_le_mul_of_nonneg_left _ (g.jump_pos i).le
      have b := support_price' S hp (fun _ => x) (X := X i) (hy.mem _)
      rw [← Finset.sum_mul, sum_VPlaceWeight, one_mul] at b
      exact b
  rw [Finset.sum_add_distrib] at hs
  linarith

lemma asymptote_price' (x : FoldedSqFull.State S) :
    Tendsto (fun t : ℝ => dil t⁻¹ (price' S (p := p) (fun _ => dil t x))) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨y, hy, hyx⟩ :=
    ((basis_fin' S).dense_simpleOn' (dense_fin' S)).exists_dist_lt x (half_pos he)
  rw [dist_comm] at hyx
  obtain ⟨C, hC⟩ := test_asymptote' S hp hy
  have lim : Tendsto (fun t : ℝ => dist y x ^ 2 + 2 * (t⁻¹ * C)) atTop
      (𝓝 (dist y x ^ 2)) := by
    simpa using ((tendsto_inv_atTop_zero.mul_const C).const_mul 2).const_add (dist y x ^ 2)
  filter_upwards [eventually_gt_atTop 0, lim.eventually
    (gt_mem_nhds ((sq_lt_sq₀ dist_nonneg (half_pos he).le).mpr hyx))] with t ht hk
  let z := dil t⁻¹ (price' S (p := p) (fun _ => dil t x))
  have it := (inv_pos.mpr ht).le
  have test : pair y x ≤ pair y z + t⁻¹ * C := by
    have k := mul_le_mul_of_nonneg_left (hC (dil t x)) it
    rw [pair_dil_right ht.le, inv_mul_cancel_left₀ ht.ne', mul_add, ← pair_dil_right it] at k
    exact k
  have norm : size z ≤ size x := by
    unfold z
    rw [size_dil it]
    refine (mul_le_mul_of_nonneg_left (size_price_const_le' S hp _) it).trans_eq ?_
    rw [size_dil ht.le, inv_mul_cancel_left₀ ht.ne']
  have d : dist y z < ε / 2 := by
    apply (sq_lt_sq₀ dist_nonneg (half_pos he).le).mp
    refine lt_of_le_of_lt ?_ hk
    rw [dist_sq_eq, dist_sq_eq]
    linarith [pow_le_pow_left₀ (size_nonneg _) norm 2]
  rw [dist_comm] at d
  exact (dist_triangle z y x).trans_lt (by linarith)

end WithHp

end Conjectures.Bsd.PriceFixed.Fsq

/-! ## 4. Main Target: `BlockPriceTheoryFixed` -/

namespace Conjectures.Bsd.PriceFixed

open Filter Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.PriceFixed.Fsq

/-- Exact grid-pinned pricing predicate using verbatim `SupportsExact` (`Levels.Supports'`),
matching `OAI/NumberTheory/ShaFiniteness/Ops/BasicTheory.lean` with zero `p263.Supports` bug. -/
structure PricingExact [TapeTheoryFull] [FlagTheory.{1}] {D : Script}
    (S : FoldedSqFull D) (p : Nat.Primes)
    (f : (VPlace D.K p → FoldedSqFull.State S) → FoldedSqFull.State S) : Prop where
  grid {g : Levels} {Q : VPlace D.K p → FoldedSqFull.State S}
      (h : ∀ v, g.Supports' (Q v)) : f Q = gridPrice' S g Q
  gain {g : Levels} {Q : VPlace D.K p → FoldedSqFull.State S}
      (h : ∀ v, g.Supports' (Q v)) (B : S.tape.Hist) (X : FoldedSqFull.states S) :
      S.tape.deg B X.val + ∑ v, VPlaceWeight v * pair (Q v) (ind X : FoldedSqFull.State S) ≤
        S.tape.deg (charges' S g Q ++ B) X.val + g.hi * len X
  law : Ops.CashLaw VPlaceWeight Set.univ f
  act (Q : VPlace D.K p → FoldedSqFull.State S) (k : Gate) :
      f (fun v => gateAct (FoldedSqFull.motion S) k (Q v)) =
        gateAct (FoldedSqFull.motion S) k (f Q)
  zero : f 0 = 0

/-- Exact `BasicPriceTheory` using `SupportsExact` (`Levels.Supports'`). -/
class BasicPriceTheoryExact [TapeTheoryFull] [FlagTheory.{1}] : Prop where
  has {D : Script} (S : FoldedSqFull D) {p : Nat.Primes} (hp : Unram D.K p) :
    ∃ f : (VPlace D.K p → FoldedSqFull.State S) → FoldedSqFull.State S,
      PricingExact S p f

/-- Exact `PriceTheory` using `SupportsExact` (`Levels.Supports'`), uniquely pinning
`(BasicPriceTheoryExact.has S hp).choose = price' S` via `grid` + continuity + density. -/
class PriceTheoryExact [TapeTheoryFull] [FlagTheory.{1}] : Prop
    extends BasicPriceTheoryExact where
  diag {D : Script} (S : FoldedSqFull D) {p : Nat.Primes} (hp : Unram D.K p)
      {x : FoldedSqFull.State S} (hx : ∀ t, cut x t ∈ FoldedSqFull.cheapSet S) :
    (BasicPriceTheoryExact.has S hp).choose (fun _ => x) = x
  asymptote {D : Script} (S : FoldedSqFull D) {p : Nat.Primes} (hp : Unram D.K p)
      (x : FoldedSqFull.State S) :
    Tendsto (fun t : ℝ =>
      dil t⁻¹ ((BasicPriceTheoryExact.has S hp).choose (fun _ => dil t x))) atTop (𝓝 x)
  inc {D : Script} (S : ModelFull D) {p : Nat.Primes} (hp : Unram D.K p)
      {A J : Set ℕ} (h : Disjoint A J) (c d : VPlace D.K p → Chamber)
      (hc : ∀ v, (c v).On A) (hd : ∀ v, (d v).On J) :
    let f := (BasicPriceTheoryExact.has S.toFoldedSqFull hp).choose
    size (f (S.meter.eval ∘ c)) ^ 2 ≤
      pair (f (fun v => cadd (S.meter.eval (c v)) (S.meter.eval (d v))))
        (f (S.meter.eval ∘ c))
  fee_nonneg {D : Script} (S : SquareFull D) (b : Fee D) : 0 ≤ S.fee b

theorem pricingExact_proof' [TapeTheoryFull] [FlagTheory.{1}] {D : Script}
    (S : FoldedSqFull D) {p : Nat.Primes} (hp : Unram D.K p) :
    PricingExact S p (price' S (p := p)) :=
  { grid := fun h => extension_grid' S hp h
    gain := fun {g} {Q} h B X => by
      have h1 := gain_eq' S h B (state_adm' S X)
      have h2 := le_gain' S (fun v => (h v).simple) B X
      change S.tape.deg B X.val + ∑ v, VPlaceWeight v * pair (Q v) (ind X : FoldedSqFull.State S) ≤
        S.tape.deg (charges' S g Q ++ B) X.val + g.hi * len X.val
      linarith
    law := cashLaw' S hp
    act := extension_act' S hp
    zero := extension_zero' S hp }

theorem eq_price'_of_pricingExact [TapeTheoryFull] [FlagTheory.{1}] {D : Script}
    (S : FoldedSqFull D) {p : Nat.Primes} (hp : Unram D.K p)
    {f : (VPlace D.K p → FoldedSqFull.State S) → FoldedSqFull.State S}
    (hf : PricingExact S p f) : f = price' S (p := p) := by
  have hc_f : Continuous f :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
      rw [NNReal.coe_one, ← hf.law.sum_one, Finset.sum_mul]
      exact (hf.law.dist_le (fun _ => trivial) (fun _ => trivial)).trans
        (Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) (hf.law.pos i).le)).continuous
  have hc_p : Continuous (price' S (p := p)) := continuous_price' S hp
  funext Q
  exact closure_minimal
    (fun R hR => by
      obtain ⟨g, hg⟩ := exists_common_levels' hR
      change f R = price' S R
      rw [hf.grid hg, extension_grid' S hp hg])
    (isClosed_eq hc_f hc_p)
    (dense_forall_mem' dense_simple' (VPlace D.K p) Q)

theorem inc_price' [TapeTheoryFull] [FlagTheory.{1}] {D : Script}
    (S : ModelFull D) {p : Nat.Primes} (hp : Unram D.K p)
    {A J : Set ℕ} (hd : Disjoint A J) (c d : VPlace D.K p → Chamber)
    (hc : ∀ v, (c v).On A) (kd : ∀ v, (d v).On J) :
    size (price' S.toFoldedSqFull (S.meter.eval ∘ c)) ^ 2 ≤
      pair (price' S.toFoldedSqFull (fun v => cadd (S.meter.eval (c v)) (S.meter.eval (d v))))
        (price' S.toFoldedSqFull (S.meter.eval ∘ c)) := by
  let Q := S.meter.eval ∘ c
  let R := S.meter.eval ∘ d
  have hQ : ∀ v, ∀ t, cut (Q v) t ∈ S.toFoldedSqFull.cheapSet := fun v t => S.cheap_eval _ t
  have hR : ∀ v, ∀ t, cut (R v) t ∈ S.toFoldedSqFull.cheapSet := fun v t => S.cheap_eval _ t
  have hinc := increment' S.toFoldedSqFull hp hQ hR
  refine le_trans (le_add_of_nonneg_right (Finset.sum_nonneg ?_)) hinc
  intro v _
  apply mul_nonneg (VPlaceWeight_pos v).le
  rw [AR.pair_comm]
  refine le_trans (Finset.sum_nonneg ?_) (support_lives' S.toFoldedSqFull hp Q (hR v))
  intro u _
  exact mul_nonneg (VPlaceWeight_pos u).le (pair_eval_disjoint' S.meter (hc u) (kd v) hd).ge

theorem basicPriceTheoryExact [TapeTheoryFull] [FlagTheory.{1}] : BasicPriceTheoryExact :=
  { has := fun S _ hp => ⟨price' S, pricingExact_proof' S hp⟩ }

theorem priceTheoryExact [TapeTheoryFull] [FlagTheory.{1}] : PriceTheoryExact :=
  { toBasicPriceTheoryExact := basicPriceTheoryExact
    diag := fun S _ hp _ hx => by
      have : BasicPriceTheoryExact := basicPriceTheoryExact
      have heq := eq_price'_of_pricingExact S hp
        (BasicPriceTheoryExact.has S hp).choose_spec
      rw [heq]; exact price_const' S hp hx
    asymptote := fun S _ hp x => by
      have : BasicPriceTheoryExact := basicPriceTheoryExact
      have heq := eq_price'_of_pricingExact S hp
        (BasicPriceTheoryExact.has S hp).choose_spec
      rw [heq]; exact asymptote_price' S hp x
    inc := fun S _ hp _ _ hd c d hc kd => by
      have : BasicPriceTheoryExact := basicPriceTheoryExact
      have heq := eq_price'_of_pricingExact S.toFoldedSqFull hp
        (BasicPriceTheoryExact.has S.toFoldedSqFull hp).choose_spec
      change size ((BasicPriceTheoryExact.has S.toFoldedSqFull hp).choose (S.meter.eval ∘ c)) ^ 2 ≤
        pair ((BasicPriceTheoryExact.has S.toFoldedSqFull hp).choose
          (fun v => cadd (S.meter.eval (c v)) (S.meter.eval (d v))))
          ((BasicPriceTheoryExact.has S.toFoldedSqFull hp).choose (S.meter.eval ∘ c))
      rw [heq]; exact inc_price' S hp hd c d hc kd
    fee_nonneg := fun S b => square_fee_nonneg S b }

theorem price_exists_with_inc [TapeTheoryFull] [FlagTheory.{1}] {D : Script}
    (S : ModelFull D) {p : Nat.Primes} (hp : Unram D.K p) :
    ∃ f : (VPlace D.K p → FoldedSqFull.State S.toFoldedSqFull) →
        FoldedSqFull.State S.toFoldedSqFull,
      PricingFull S.toFoldedSqFull p f ∧
      (∀ {x : FoldedSqFull.State S.toFoldedSqFull},
        (∀ t, cut x t ∈ FoldedSqFull.cheapSet S.toFoldedSqFull) → f (fun _ => x) = x) ∧
      (∀ (x : FoldedSqFull.State S.toFoldedSqFull),
        Tendsto (fun t : ℝ => dil t⁻¹ (f (fun _ => dil t x))) atTop (𝓝 x)) ∧
      (∀ {A J : Set ℕ}, Disjoint A J → ∀ (c d : VPlace D.K p → Chamber),
        (∀ v, (c v).On A) → (∀ v, (d v).On J) →
        size (f (S.meter.eval ∘ c)) ^ 2 ≤
          pair (f (fun v => cadd (S.meter.eval (c v)) (S.meter.eval (d v))))
            (f (S.meter.eval ∘ c))) :=
  ⟨price' S.toFoldedSqFull, pricingFixed_proof' S.toFoldedSqFull hp,
    fun hx => price_const' S.toFoldedSqFull hp hx,
    fun x => asymptote_price' S.toFoldedSqFull hp x,
    fun hd c d hc kd => inc_price' S hp hd c d hc kd⟩

end Conjectures.Bsd.PriceFixed

end
end P08PriceTheoryFixed
