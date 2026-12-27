import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.WordLengths
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.FieldSupply
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part019
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.GraphTransfer
import Conjectures.EmberEdisonNumberTheory.LixiangSieveMethods.AnalyticNumberTheory.SieveMethods.BrunTitchmarshFull
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.UnitPrimes
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

section
/-!
## Lifted logarithmic strips for a quartic unit pool with two real places

Split the finite pool into eight sectors so that the absolute value at
each place is linear within a sector. This allows the short-relation and
strip bounds of @zhengjieji, Seven Parts 002 and 018 (108bb05fa,
Apache-2.0), to be used at each of two places.
-/

open Finset Filter
open Real (exp log sqrt exp_pos exp_le_exp exp_neg exp_log)
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace Quartic5.BandHaar

open Word Edge

open Seven (shortWindow shortPreserves)

lemma eventually_inj (s : Set Quad) (hs : s.Finite) :
    ∀ᶠ N : ℕ in atTop, Set.InjOn (reduce N) s := by
  suffices ∀ᶠ N : ℕ in atTop, ∀ x ∈ s, ∀ y ∈ s, ‖x-y‖ < (N:ℝ) by
    filter_upwards [this] with N hn x hx y hy he
    exact sub_eq_zero.mp (small_eq_zero (hn x hx y hy) (by rw [map_sub, he, sub_self]))
  exact hs.eventually_all.mpr fun x _ =>
    hs.eventually_all.mpr fun y _ => tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop ‖x-y‖)

lemma eventually_lift {α : Type} (S : Finset α) (f : α → Quad) (D : ℕ) :
    ∀ᶠ N : ℕ in atTop, Set.InjOn (reduce N) (shortWindow S f D) :=
  eventually_inj _ (Seven.shortWindow_finite S f D)

abbrev Sign := Fin 3 → Bool

def coefficient (e : Bool) : ℝ := if e then 1 else -1

def signs (r : ℝ) (v : Quad) : Sign := fun i => decide (0 ≤ realPlaces r i v)

lemma sign_mul (r : ℝ) (v : Quad) (i : Fin 3) :
    coefficient (signs r v i) * realPlaces r i v = |realPlaces r i v| := by
  by_cases h : 0 ≤ realPlaces r i v
  · simp [signs, coefficient,h, abs_of_nonneg h]
  simp [signs, coefficient,h, abs_of_neg (lt_of_not_ge h)]

variable {U : Finset Quad} {r L h : ℝ} {q N D : ℕ} {z : Quad} {e : Sign}

def sector (U : Finset Quad) (r : ℝ) (e : Sign) : Finset ↥U :=
  univ.filter fun a => signs r a.val = e

def logCoord (U : Finset Quad) (r : ℝ) (i : Fin 3) (x : ↥U) := logAt r i x.val

def freq (U : Finset Quad) (z : Quad) (x : ↥U) := prod x.val z

def phase (U : Finset Quad) (z : Quad) (N : ℕ) (x : ↥U) := reduce N (freq U z x)

abbrev WindowOn (U : Finset Quad) (r : ℝ) (q : ℕ) :=
  Window r q (fun i : ↥U => i.val)

lemma signed_place (w : WindowOn U r q) (i : Fin 3) {x : ↥U} (hx : x ∈ sector U r e) :
    exp (logCoord U r i x) = coefficient (e i) * realPlaces r i x.val := by
  rw [logCoord, logAt, exp_log (abs_pos.mpr (place_ne w.root (w.unit x) i)),
    ← (mem_filter.mp hx).2, sign_mul]

lemma lift_preserves (w : WindowOn U r q) (hz : z ≠ 0)
    (hn : Set.InjOn (reduce N) (shortWindow univ (freq U z) D)) (i : Fin 3) :
    shortPreserves (sector U r e) (phase U z N) (fun x => exp (logCoord U r i x)) D := by
  intro p n hp hn' hdp hdn he
  have he₀ : (p.map (freq U z)).sum = (n.map (freq U z)).sum := by
    apply hn ⟨p,fun _ _ => mem_univ _, hdp, rfl⟩ ⟨n,fun _ _ => mem_univ _, hdn, rfl⟩
    rw [map_multiset_sum,map_multiset_sum,Multiset.map_map,Multiset.map_map]
    exact he
  have ht (s : Multiset ↥U) :
      realPlaces r i (s.map (freq U z)).sum =
        (s.map (fun x => realPlaces r i x.val)).sum * realPlaces r i z := by
    rw [map_multiset_sum, Multiset.map_map, ← Multiset.sum_map_mul_right]
    simp only [Function.comp_def, freq, places_mul w.root]
  have hv := congrArg (realPlaces r i) he₀
  rw [ht,ht] at hv
  have hnz : realPlaces r i z ≠ 0 :=
    fun h => hz (place_inj w.root i (h.trans (map_zero _).symm))
  have hl (s : Multiset ↥U) (hs : ∀ x ∈ s, x ∈ sector U r e) :
      (s.map (fun x => exp (logCoord U r i x))).sum =
        coefficient (e i) * (s.map (fun x => realPlaces r i x.val)).sum := by
    rw [← Multiset.sum_map_mul_left, Multiset.map_congr (s := s) rfl
      (fun x hx => signed_place w i (hs x hx))]
  rw [hl p hp,hl n hn',mul_right_cancel₀ hnz hv]

lemma shorter {α Γ : Type} [AddCommGroup Γ] {S : Finset α} {x : α → Γ} {y : α → ℝ}
    (hp : shortPreserves S x y D) {d : ℕ} (hd : d ≤ D) :
    shortPreserves S x y d :=
  fun p n h₁ h₂ h₃ h₄ => hp p n h₁ h₂ (h₃.trans hd) (h₄.trans hd)

lemma lift_subset {α Γ : Type} [AddCommGroup Γ] {S : Finset α} {x : α → Γ} {y : α → ℝ}
    (hp : shortPreserves S x y D) (hs : S.card ≤ D)
    (p : Finset α) (hp' : p ⊆ S) (n : Finset α) (hn : n ⊆ S)
    (he : (∑ i ∈ p, x i) = ∑ i ∈ n, x i) :
    (∑ i ∈ p, y i) = ∑ i ∈ n, y i := by
  rw [← sum_map_val, ← sum_map_val] at he ⊢
  exact hp p.val n.val (fun _ h => hp' h) (fun _ h => hn h)
    ((card_le_card hp').trans hs) ((card_le_card hn).trans hs) he

lemma separated (w : WindowOn U r q) (hg : scaleGood r q)
    (i : Fin 3) {x y : ↥U} (hx : x ∈ sector U r e) (hy : y ∈ sector U r e) (hne : x ≠ y) :
    1/(1000000*(q:ℝ)) ≤ |logCoord U r i x - logCoord U r i y| := by
  refine logAt_gap w.root hg (w.unit x) (w.unit y) i (w.span (next i) x y) ?_
  intro he
  have he' : exp (logCoord U r i x) = exp (logCoord U r i y) := congrArg exp he
  rw [signed_place w i hx, signed_place w i hy] at he'
  have hc : coefficient (e i) ≠ 0 := by unfold coefficient; split <;> norm_num
  exact hne (Subtype.ext (place_inj w.root i (mul_left_cancel₀ hc he')))

def cells (a h : ℝ) := Icc ⌊a⌋ ⌊a+h⌋

lemma cell_count (a : ℝ) (hh : 1 ≤ h) : ((cells a h).card : ℝ) ≤ 3*h := by
  have hle := Int.floor_mono (show a ≤ a + h by linarith)
  rw [cells, Int.card_Icc, ← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.floor_le (a+h), Int.lt_floor_add_one a]

lemma in_cells {a : ℝ} {i : Fin 3} {x : ↥U} (hx : logCoord U r i x ∈ Set.Icc a (a+h)) :
    Word.bin r (fun y : ↥U => y.val) i x ∈ cells a h :=
  mem_Icc.mpr ⟨Int.floor_mono hx.1, Int.floor_mono hx.2⟩

lemma strip_card (w : WindowOn U r q) (hL : 1 ≤ L) (hq : (q:ℝ) ≤ 20*L)
    (hh : 1 ≤ h) (i : Fin 3) (T : Finset ↥U) (a : ℝ)
    (ht : ∀ x ∈ T, logCoord U r i x ∈ Set.Icc a (a+h)) :
    (T.card:ℝ) ≤ 200000*h*L := by
  let j := Word.next i
  have hj : Word.next i = j := rfl
  have h₁ := w.at_most i j hj T (cells a h) (around q 0) (fun x hx => in_cells (ht x hx))
    (fun x _ => w.mem j x)
  rw [around_card] at h₁
  have hr := Nat.cast_le (α := ℝ) |>.mpr h₁
  push_cast at hr
  have h₂ : 2*(q:ℝ)+1 ≤ 41*L := by linarith
  apply hr.trans
  have hp : 0 < h := by linarith
  have hp' : 0 < L := by linarith
  calc
    _ ≤ 1331 * (3*h * (41*L)) := by gcongr; exact cell_count a hh
    _ ≤ _ := by linarith only [mul_nonneg hp.le hp'.le]

lemma small_strip_card (w : WindowOn U r q) (hh : 1 ≤ h) (T : Finset ↥U) (a : ℝ)
    (ht : ∀ x ∈ T, logCoord U r 0 x ∈ Set.Icc a (a+h)) (b : ℤ) :
    ((Seven.stripBin T (logCoord U r 1) b).card:ℝ) ≤ 4000*h := by
  let R := Seven.stripBin T (logCoord U r 1) b
  have h₁ := w.at_most 0 1 (by decide) R (cells a h) {b}
    (fun x hx => in_cells (ht x (mem_filter.mp hx).1))
    (fun _ hx => mem_singleton.mpr (mem_filter.mp hx).2)
  rw [card_singleton,mul_one] at h₁
  have h₂ := Nat.cast_le (α := ℝ) |>.mpr h₁
  push_cast at h₂
  change (R.card:ℝ) ≤ _
  linarith [cell_count a hh]

lemma cell_card (w : WindowOn U r q) (hh : 1 ≤ h)
    (T : Finset ↥U) (a b : ℝ)
    (h₁ : ∀ x ∈ T, logCoord U r 0 x ∈ Set.Icc a (a+h))
    (h₂ : ∀ x ∈ T, logCoord U r 1 x ∈ Set.Icc b (b+h)) :
    (T.card:ℝ) ≤ 12000*h^2 := by
  have h₃ := w.at_most 0 1 (by decide) T (cells a h) (cells b h)
    (fun x hx => in_cells (h₁ x hx)) (fun x hx => in_cells (h₂ x hx))
  have hr := Nat.cast_le (α := ℝ) |>.mpr h₃
  push_cast at hr
  have hp : 0 < h := by linarith
  refine hr.trans ?_
  calc
    _ ≤ 1331 * (3*h * (3*h)) := by gcongr <;> exact cell_count _ hh
    _ ≤ _ := by linarith [sq_nonneg h]

end Quartic5.BandHaar
end
end

section
/-!
Uniform strip parameters and a sector union bound. The two strip axes below
feed the generic moment estimates of @zhengjieji, Seven Part018 (108bb05fa,
Apache-2.0).
-/
open Finset Filter
open Real (exp log sqrt exp_pos exp_le_exp exp_neg exp_log)
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace Quartic5.BandHaar

open Word Edge
open Seven (chance)
open Seven.Aux.Strip (Axis slots label row wave)

variable {U : Finset Quad} {r L h : ℝ} {q N D : ℕ} {z : Quad} {e : Sign}

structure Scales (L h : ℝ) : Prop where
  one : 1 ≤ L
  huge : 1024 ≤ h
  room : h ≤ L
  gap : 8*L*exp (-h) < 1/(20000000 * L)

namespace Scales
variable (s : Scales L h)
include s

lemma lpos : 0 < L := zero_lt_one.trans_le s.one
lemma hpos : 0 < h := by linarith only [s.huge]
lemma hone : 1 ≤ h := by linarith only [s.huge]

lemma count : ((slots (20*L) h).card:ℝ) ≤ 80*L/h := by
  simpa only [← mul_assoc, show (4:ℝ)*20=80 by norm_num] using
    Seven.Aux.Strip.slot_count s.hpos (show h ≤ 20*L by linarith only [s.room,s.one])

lemma count_le : ((slots (20*L) h).card:ℝ) ≤ 80*L :=
  s.count.trans (div_le_self (by linarith only [s.one]) s.hone)

lemma narrow {n : ℝ} (hn : n ≤ 8*L) (hq : (q:ℝ) ≤ 20*L) (hq₀ : 1 ≤ q) :
    n * exp (-h) < 1 / (1000000 * (q:ℝ)) := by
  refine (mul_le_mul_of_nonneg_right hn (exp_pos _).le).trans_lt (s.gap.trans_le ?_)
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma place (w : WindowOn U r q) (hq : (q:ℝ) ≤ 20*L) (i : Fin 3) (x : ↥U) :
    logCoord U r i x ∈ Set.Icc (-2*(20*L)) (20*L) := by
  have hw : 2 * |logCoord U r i x| ≤ q := w.size i x
  constructor <;> linarith [s.one,abs_nonneg (logCoord U r i x),le_abs_self (logCoord U r i x),
    neg_le_abs (logCoord U r i x)]

lemma axis (w : WindowOn U r q) (hg : scaleGood r q) (hq : (q:ℝ) ≤ 20*L) (i : Fin 3) :
    Axis (sector U r e) (logCoord U r i) (20*L) h (200000*h*L) 1 := by
  have hl := s.lpos
  have hh := s.hpos
  refine ⟨hh,?_,by positivity, by norm_num,fun x _ => s.place w hq i x,
    fun W _ a ht => strip_card w s.one hq s.hone i W a ht, ?_⟩
  · rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp h,s.huge])
  intro W hw a ht
  suffices W.card ≤ 1 by exact_mod_cast this
  apply card_le_one.mpr
  intro x hx y hy
  by_contra hne
  have h₁ := separated w hg i (hw hx) (hw hy) hne
  have h₂ := s.narrow (show 8 ≤ 8*L by linarith [s.one]) hq hg.1
  apply h₂.not_ge
  refine h₁.trans (abs_le.mpr ?_)
  obtain ⟨hx₁,hx₂⟩ := ht x hx
  obtain ⟨hy₁,hy₂⟩ := ht y hy
  constructor <;> linarith

lemma grid_cell (w : WindowOn U r q) (hq : (q:ℝ) ≤ 20*L) (i j : ℕ) :
    ((row (row (sector U r e) (label (20*L) h (logCoord U r 0)) i)
      (label (20*L) h (logCoord U r 1)) j).card:ℝ) ≤ 12000*h^2 := by
  apply cell_card w s.hone _ (Seven.Aux.Strip.base (20*L) h i)
    (Seven.Aux.Strip.base (20*L) h j)
  · intro x hx
    exact Seven.Aux.Strip.label_row s.hpos (fun y _ => s.place w hq 0 y) x
      (mem_filter.mp hx).1
  · exact Seven.Aux.Strip.label_row s.hpos (fun y _ => s.place w hq 1 y)

omit s in
theorem eventually : ∀ᶠ L : ℝ in atTop, Scales L (4 * log L) := by
  filter_upwards [eventually_ge_atTop (100000000:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (256:ℝ))]
    with L hL ht
  have hl : 0 < L := by linarith
  have he : exp (4*log L) = L^4 := by
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.exp_nat_mul, exp_log hl]
  refine ⟨by linarith,by linarith,?_,?_⟩
  · have h₁ := Real.add_one_le_exp (log L/2)
    have h₂ := pow_le_pow_left₀ (by linarith : 0 ≤ log L/2+1) h₁ 2
    rw [sq (exp _),← Real.exp_add,add_halves,exp_log hl] at h₂
    nlinarith
  rw [exp_neg,he]
  field_simp
  nlinarith

end Scales

lemma sign_count : Fintype.card Sign = 8 := by simp [Sign]

lemma sector_bound [NeZero N] (U : Finset Quad) (r : ℝ) (z : Quad) (χ : Freq N) :
    |symbol z U χ| * U.card ≤
      ∑ e : Sign, ‖wave (phase U z N) (sector U r e) χ‖ := by
  rw [symbol,expect_eq_sum_div_card,abs_div,Nat.abs_cast]
  calc
    _ ≤ |∑ i ∈ U, (χ (reduce N (prod i z))).re| := by
      rcases eq_or_ne U.card 0 with h|h
      · simp [h]
      rw [div_mul_cancel₀ _ (by positivity)]
    _ = |∑ e : Sign, (wave (phase U z N) (sector U r e) χ).re| := by
      simp only [Seven.Aux.Strip.wave, Complex.re_sum, sector, phase, freq]
      rw [sum_fiberwise, sum_coe_sort U (fun i => (χ (reduce N (prod i z))).re)]
    _ ≤ _ := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => Complex.abs_re_le_norm _)

lemma sector_chance [NeZero N] (r : ℝ) {T a X : ℝ} (ht : 8*T ≤ a*U.card)
    (h : ∀ e, chance (fun χ : Freq N =>
      T ≤ ‖wave (phase U z N) (sector U r e) χ‖) ≤ X) :
    chance (fun χ : Freq N => a ≤ |symbol z U χ|) ≤ 8*X := by
  have hh := Seven.chance_cover (fun χ : Freq N => a ≤ |symbol z U χ|) univ
    (fun e χ => T ≤ ‖wave (phase U z N) (sector U r e) χ‖) ?_ (fun e _ => h e)
  · simpa only [card_univ, sign_count, Nat.cast_ofNat] using hh
  intro χ hχ
  by_contra! hn
  have hl := sum_lt_sum_of_nonempty univ_nonempty (fun e he => hn e he)
  rw [sum_const,card_univ,sign_count,nsmul_eq_mul,Nat.cast_ofNat] at hl
  exact hl.not_ge (ht.trans ((mul_le_mul_of_nonneg_right hχ (Nat.cast_nonneg _)).trans
    (sector_bound U r z χ)))

end Quartic5.BandHaar
end
end

section
/-!
Two transverse strip selections for the transition range. The probabilistic
selection argument comes from @zhengjieji, Seven Part018, 108bb05fa
(Apache-2.0). Here separation makes the near-fibre size at most one.
-/
open Finset Filter
open Real (exp log sqrt exp_pos exp_le_exp exp_neg exp_log)
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace Quartic5.BandHaar

open Word Edge
open Seven (chance shortWindow)
open Seven.Aux.Strip (label slots wave)

variable {L h s d C : ℝ}

def deep (L h d s : ℝ) := ⌈d * sqrt s * L / h⌉₊

structure Wide (L h C d s : ℝ) : Prop extends Scales L h where
  price : 1000000 * h * exp (-(h/256)) ≤ d*s
  small : s ≤ 1
  size : L = exp (h/4)
  width : 0 < d
  fit : 160*d + 48000*d^2 < C

namespace Wide
variable (w : Wide L h C d s)
include w

lemma spos : 0 < s := by
  have hh := w.toScales.hpos
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) w.price) w.width.le

lemma root : s ≤ sqrt s := Real.le_sqrt_of_sq_le
  (by rw [sq]; exact mul_le_of_le_one_right w.spos.le w.small)

lemma room' : h ≤ d * sqrt s * L := by
  have hh := w.toScales.hpos
  have hh' : h ≤ 1000000 * h * exp (-(h/256)) * L := by
    rw [w.size, mul_assoc, ← Real.exp_add]
    exact le_trans (by linarith : h ≤ 1000000 * h) (le_mul_of_one_le_right
      (by positivity) (Real.one_le_exp_iff.mpr (by linarith)))
  exact hh'.trans (mul_le_mul_of_nonneg_right
    (w.price.trans (mul_le_mul_of_nonneg_left w.root w.width.le)) w.toScales.lpos.le)

lemma deep_lo : d * sqrt s * L ≤ deep L h d s * h :=
  (div_le_iff₀ w.toScales.hpos).mp (Nat.le_ceil _)

lemma deep_hi : deep L h d s * h ≤ 2 * d * sqrt s * L := by
  have h₁ := w.room'
  have hh := w.toScales.hpos
  have hd := w.width
  have hl := w.toScales.lpos
  have h₂ := (lt_div_iff₀ hh).mp
    (show (deep L h d s : ℝ) < (d * sqrt s * L + h) / h by
      rw [add_div,div_self hh.ne']
      exact Nat.ceil_lt_add_one (by positivity : 0 ≤ d * sqrt s * L / h))
  linarith

lemma enough : 1 ≤ (h/256) * deep L h d s := by
  linarith only [w.deep_lo,w.room',w.huge]

lemma pay : ((slots (20*L) h).card:ℝ) * exp (-(h/256)) ≤ (h/256) * deep L h d s := by
  have hp : 80 * exp (-(h/256)) ≤ d * sqrt s / 256 := by
    have he := mul_le_mul_of_nonneg_right w.huge (exp_pos (-(h/256))).le
    have hl := mul_le_mul_of_nonneg_left w.root w.width.le
    linarith only [w.price,he,hl,exp_pos (-(h/256))]
  exact (mul_le_mul_of_nonneg_right w.toScales.count_le (exp_pos _).le).trans
    (by linarith only [w.deep_lo,mul_le_mul_of_nonneg_right hp w.toScales.lpos.le])

lemma threshold : 200000 * h * L * 1 ≤ exp (-16 * (h/256)) * (d*s*h*L)^2 := by
  have hh := w.toScales.hpos
  have hl := w.toScales.lpos
  have hp : 1000000 * exp (-(h/256)) ≤ d*s := by
    refine le_trans ?_ w.price
    exact mul_le_mul_of_nonneg_right (by linarith [w.huge]) (exp_pos _).le
  have he : 1 ≤ exp (-16 * (h/256)) * (exp (-(h/256)))^2 * L := by
    rw [w.size, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.one_le_exp_iff]
    linarith
  have hw := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp 2)
    (show 0 ≤ exp (-16 * (h/256)) * h^2 * L^2 by positivity)
  have hu := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le
    w.toScales.hone he) (show 0 ≤ h * L by positivity)
  linarith only [hw,hu,show 0 ≤ h*L by positivity]

lemma sufficient :
    2 * (slots (20*L) h).card * (d*s*h*L) +
      deep L h d s * (deep L h d s * (12000*h^2)) < C * s * L^2 := by
  have hh := w.toScales.hpos
  have hl := w.toScales.lpos
  have hs := w.spos
  have hd := w.width
  have h₁ : 2 * (slots (20*L) h).card * (d*s*h*L) ≤ 160 * d * s * L^2 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w.toScales.count
      (by norm_num : (0:ℝ) ≤ 2)) (show 0 ≤ d*s*h*L by positivity)).trans_eq ?_
    field_simp
    ring
  have h₂ := pow_le_pow_left₀ (by positivity) w.deep_hi 2
  rw [mul_pow (2*d*sqrt s), mul_pow (2*d), Real.sq_sqrt hs.le] at h₂
  linarith only [h₁,h₂,mul_lt_mul_of_pos_right w.fit (show 0 < s * L^2 by positivity)]

lemma decay :
    8 * exp (-3 * (h/256) * deep L h d s) ≤ exp (-(d/256) * sqrt s * L) := by
  have hh : 8 ≤ exp (2*(h/256)*deep L h d s) := by
    linarith only [Real.add_one_le_exp (2*(h/256)*deep L h d s), w.room', w.huge, w.deep_lo]
  refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans ?_
  rw [← Real.exp_add,exp_le_exp]
  linarith only [w.deep_lo]

omit w in
theorem eventually (hC : 0 < C) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ L : ℝ in atTop,
      ∀ s : ℝ, 1 / (log L)^400 / 10 ≤ s → s ≤ 1 → Wide L (4*log L) C d s := by
  let d := min 1 (C/100000)
  have hd : 0 < d := by unfold d; positivity
  have hf : 160*d + 48000*d^2 < C := by
    have h₁ : d ≤ 1 := min_le_left _ _
    have h₂ : d ≤ C/100000 := min_le_right _ _
    nlinarith
  refine ⟨d,hd,?_⟩
  have ht : Tendsto (fun L : ℝ => log L / 64) atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (by norm_num)
  filter_upwards [Scales.eventually,
    ((Real.tendsto_exp_div_pow_atTop 401).comp ht).eventually
      (eventually_ge_atTop (40000000 * 64^401 / d))]
    with L w' he s hs hs'
  have hl := w'.lpos
  have hlog : 0 < log L := by linarith only [w'.hpos]
  refine ⟨w',?_,hs',by rw [show 4*log L/4 = log L by ring,exp_log hl],hd,hf⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs hd.le)
  rw [show 4*log L/256 = log L/64 by ring, exp_neg]
  change 40000000 * 64^401 / d ≤ exp (log L/64) / (log L/64)^401 at he
  rw [div_pow] at he
  field_simp at he
  field_simp
  linarith only [he]

end Wide

variable {U : Finset Quad} {r b c : ℝ} {q N D : ℕ} {z : Quad} {e : Sign}

lemma wide_sector [NeZero N] (w : Wide L h C d s) (u : WindowOn U r q)
    (hg : scaleGood r q) (hq : (q:ℝ) ≤ 20*L) (hz : z ≠ 0)
    (hn : Set.InjOn (reduce N) (shortWindow univ (freq U z) D))
    (hD : 80*L ≤ (D:ℝ)) :
    chance (fun χ : Freq N => C*s*L^2 ≤ ‖wave (phase U z N) (sector U r e) χ‖) ≤
      exp (-3 * (h/256) * deep L h d s) := by
  have h₁ := w.toScales.axis (e := e) u hg hq 0
  have h₂ := w.toScales.axis (e := e) u hg hq 1
  have hs : (slots (20*L) h).card ≤ D :=
    by exact_mod_cast w.toScales.count_le.trans hD
  have hd := w.width
  have hl := w.toScales.lpos
  have hh := w.toScales.hpos
  have hp := w.spos
  have hδ : 0 < d*s*h*L := by positivity
  have ha : 0 ≤ h/256 := by positivity
  exact Seven.Aux.Strip.wave_bound
    (fun x hx => Seven.Aux.Strip.label_mem hh (h₁.place x hx))
    (fun x hx => Seven.Aux.Strip.label_mem hh (h₂.place x hx))
    hδ.le (by positivity) (w.toScales.grid_cell u hq)
    w.sufficient ha w.enough w.pay
    (h₁.event (lift_preserves u hz hn 0) hs ha hδ w.threshold w.pay _ Subset.rfl)
    (h₂.event (lift_preserves u hz hn 1) hs ha hδ w.threshold w.pay)

theorem wide_tail [NeZero N] (w : Wide L h (c*b/8) d s) (hc : 0 < c)
    (u : WindowOn U r q) (hg : scaleGood r q) (hq : (q:ℝ) ≤ 20*L)
    (hb : b*L^2 ≤ (U.card:ℝ)) (hz : z ≠ 0)
    (hn : Set.InjOn (reduce N) (shortWindow univ (freq U z) D)) (hD : 80*L ≤ (D:ℝ)) :
    chance (fun χ : Freq N => c*s ≤ |symbol z U χ|) ≤ exp (-(d/256)*sqrt s*L) := by
  refine le_trans (sector_chance r ?_ (fun _ => wide_sector w u hg hq hz hn hD)) w.decay
  linarith only [mul_le_mul_of_nonneg_left hb (mul_pos hc w.spos).le]

end Quartic5.BandHaar
end
end

section
/-!
The moments of the two parity classes are accumulated separately.
Adapted from @zhengjieji, Seven Part002, 108bb05fa, Apache-2.0.
In a sign sector distinct points in the same row have a genuine gap,
so only diagonal differences contribute to the mixed quadratic moment.
-/

open Finset Filter
open Real (exp log sqrt exp_pos exp_le_exp exp_neg exp_log)
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace Quartic5.BandHaar

open Word Edge
open Seven (shortWindow shortPreserves sparseRe lowFree lowFree_of_projection
  band belowBand levels bandBudget)
open Seven.Aux.Strip (wave)

section Moment
variable {ι Γ : Type} [AddCommGroup Γ] {x : ι → Γ} {y : ι → ℝ}
  {S T R : Finset ι} {D k : ℕ} {b h : ℝ}

lemma strip_free (hp : shortPreserves S x (fun i => exp (y i)) D)
    (hd : 2*k+2 ≤ D) (hr : R ⊆ S) (ht : T ⊆ S)
    (high : ∀ i ∈ R, b ≤ y i) (low : ∀ i ∈ T, y i ≤ b-h)
    (hsmall : (2*k:ℝ) * exp (-h) < 1)
    (hg : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → (2*k:ℝ) * exp (-h) < |y i - y j|) :
    (∀ i ∈ R, lowFree T x (2*k) (x i)) ∧
    (∀ i ∈ R, ∀ j ∈ R, lowFree T x (2*k) (x i + x j)) ∧
    (∀ i ∈ R, ∀ j ∈ R, i ≠ j → lowFree T x (2*k) (x i - x j)) := by
  have hy (i) (hi : i ∈ T) : 0 ≤ exp (y i) ∧ exp (y i) ≤ exp (b-h) :=
    ⟨(exp_pos _).le, exp_le_exp.mpr (low i hi)⟩
  have he : ((2*k:ℕ):ℝ) * exp (b-h) = 2*k*exp (-h)*exp b := by
    rw [sub_eq_neg_add,Real.exp_add,Nat.cast_mul,Nat.cast_ofNat,← mul_assoc]
  have hh (i) (hi : i ∈ R) : ((2*k:ℕ):ℝ) * exp (b-h) < exp (y i) := by
    rw [he]
    exact (mul_lt_of_lt_one_left (exp_pos _) hsmall).trans_le (exp_le_exp.mpr (high i hi))
  have hz : 0 ≤ exp (b-h) := (exp_pos _).le
  refine ⟨?_,?_,?_⟩
  · intro i hi
    simpa only [Multiset.map_singleton,Multiset.sum_singleton,Multiset.map_zero,
      Multiset.sum_zero,sub_zero] using
      lowFree_of_projection (d := 2*k) hp ht hz hy {i} 0
        (by simpa using hr hi) (by simp) (by simp; omega) (by simp; omega)
        (by simpa [abs_of_pos (exp_pos _)] using hh i hi)
  · intro i hi j hj
    have hbig : ((2*k:ℕ):ℝ) * exp (b-h) < |exp (y i) + exp (y j)| :=
      ((hh i hi).trans (lt_add_of_pos_right _ (exp_pos _))).trans_le (le_abs_self _)
    simpa only [Multiset.map_cons,Multiset.sum_cons,Multiset.map_singleton,
      Multiset.sum_singleton,Multiset.map_zero,Multiset.sum_zero,sub_zero] using
      lowFree_of_projection (d := 2*k) hp ht hz hy (i ::ₘ {j}) 0
        (by simp [hr hi,hr hj]) (by simp) (by simp; omega) (by simp; omega) (by simpa using hbig)
  intro i hi j hj hij
  have hbig : ((2*k:ℕ):ℝ) * exp (b-h) < |exp (y i) - exp (y j)| := by
    rw [he]
    exact lt_of_not_ge fun h => (hg i hi j hj hij).not_ge
      (Seven.Aux.Strip.close_logs (high i hi) (high j hj) (by positivity) h)
  simpa only [Multiset.map_singleton,Multiset.sum_singleton] using
    lowFree_of_projection (d := 2*k) hp ht hz hy {i} {j}
      (by simpa using hr hi) (by simpa using hr hj) (by simp; omega) (by simp; omega)
      (by simpa using hbig)

variable [Fintype Γ]

lemma mixed (hk : 0 < k) (a : ι → ℂ) (ha : ∀ i, ‖a i‖ = 1)
    (h : (∀ i ∈ R, lowFree T x (2*k) (x i)) ∧
      (∀ i ∈ R, ∀ j ∈ R, lowFree T x (2*k) (x i + x j)) ∧
      (∀ i ∈ R, ∀ j ∈ R, i ≠ j → lowFree T x (2*k) (x i - x j))) :
    (𝔼 ξ, sparseRe R x a ξ * sparseRe T x a ξ ^ (2*k-1)) = 0 ∧
    ∀ H : ℝ, 0 < H → (𝔼 ξ, sparseRe T x a ξ ^ (2*k)) ≤ H^(2*k) →
      (𝔼 ξ, sparseRe R x a ξ ^ 2 * sparseRe T x a ξ ^ (2*k-2)) ≤
        ((∑ i ∈ R, ‖a i‖^2) + 0) * H^(2*k-2) := by
  refine ⟨Seven.sparse_linear_vanish R T x a a _ (fun i hi =>
    (h.1 i hi).mono (Nat.sub_le _ _)),?_⟩
  intro H hH hm
  have hd : R.diag ⊆ R ×ˢ R := by
    intro p hp
    obtain ⟨hi,he⟩ := mem_diag.mp hp
    exact mem_product.mpr ⟨hi,he ▸ hi⟩
  rw [Seven.sparse_quadratic_reduce R T x a a (2*k-2) R.diag hd
    (fun i hi j hj => (h.2.1 i hi j hj).mono (Nat.sub_le _ _))
    (fun i hi j hj hne => (h.2.2 i hi j hj (fun he => hne
      (mem_diag.mpr ⟨hi,he⟩))).mono (Nat.sub_le _ _)), sum_diag]
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_mul,ha,AddChar.norm_apply,
    one_mul,one_pow,Complex.ofReal_one,Complex.one_re,sum_const,
    nsmul_eq_mul,mul_one,add_zero]
  have hm' : (𝔼 ξ, sparseRe T x a ξ ^ (2*k-2)) ≤ H^(2*k-2) := by
    simpa using Seven.sparse_mixed_product _ _ (by omega : 0 < 2*k) (even_two_mul k)
      0 (2*k-2) (by omega) hH hH hm hm
  linarith only [mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg R.card),
    show 0 ≤ (R.card:ℝ)*H^(2*k-2) by positivity]

end Moment

variable {U : Finset Quad} {r L h F D : ℝ} {q N D₀ k : ℕ} {z : Quad} {e : Sign}

lemma front_moment [NeZero N] (s : Scales L h) (w : WindowOn U r q)
    (hq : (q:ℝ) ≤ 20*L) (hz : z ≠ 0)
    (hn : Set.InjOn (reduce N) (shortWindow univ (freq U z) D₀))
    (hu : U.card ≤ D₀) {R : Finset ↥U} (hr : R ⊆ sector U r e)
    {b : ℝ} (hb : ∀ i ∈ R, logCoord U r 0 i ∈ Set.Icc b (b+h))
    (a : ↥U → ℂ) (ha : ∀ i, ‖a i‖ = 1)
    (hf : 10^12 * k * h^2 * L ≤ F^2) :
    (𝔼 ξ, sparseRe R (phase U z N) a ξ ^ (2*k)) ≤ F^(2*k) := by
  have hp := lift_preserves (e := e) w hz hn 1
  have hc : (sector U r e).card ≤ D₀ := by
    refine le_trans (card_le_univ _) ?_
    rw [Fintype.card_coe]
    exact hu
  have hj : 2*(4000*h+1) ≤ 10000*h := by linarith [s.hone]
  have hl := Seven.strip_layer_moment R (logCoord U r 1)
    (small_strip_card w s.hone R b hb) hj (phase U z N)
    (fun p h₁ n h₂ => lift_subset hp hc p (h₁.trans hr) n (h₂.trans hr)) a
    (fun i _ => (ha i).le) k
  rw [pow_mul]
  have hh := s.hpos
  have hL := s.lpos
  refine hl.trans (pow_le_pow_left₀ (by positivity) (le_trans ?_ hf) _)
  have hcard := strip_card w s.one hq s.hone 0 R b hb
  calc
    _ ≤ 48 * (k:ℝ) * (10000*h * (200000*h*L * 1^2)) := by gcongr
    _ ≤ _ := by linarith only [show 0 ≤ (k:ℝ)*h^2*L by positivity]

lemma height_start (s : Scales L h) (w : WindowOn U r q)
    (hq : (q:ℝ) ≤ 20*L) (x : ↥U) : -40*L ≤ logCoord U r 0 x := by
  linarith only [(s.place w hq 0 x).1]

lemma height_end (s : Scales L h) (w : WindowOn U r q)
    (hq : (q:ℝ) ≤ 20*L) (x : ↥U) (hx : x ∈ sector U r e) :
    levels (logCoord U r 0) (-40*L) h x < ⌈80*L⌉₊ := by
  have hl := s.lpos
  refine Seven.levels_limit (sector U r e) _ s.hpos (by positivity) ?_ x hx
  intro y _
  linarith only [(s.place w hq 0 y).2,hl,Nat.le_ceil (80*L),
    le_mul_of_one_le_right (show (0:ℝ) ≤ ⌈80*L⌉₊ by positivity) s.hone]

lemma mixed_band [NeZero N] (s : Scales L h) (w : WindowOn U r q)
    (hg : scaleGood r q) (hq : (q:ℝ) ≤ 20*L) (hz : z ≠ 0)
    (hn : Set.InjOn (reduce N) (shortWindow univ (freq U z) D₀))
    (hk : 0 < k) (hk' : (k:ℝ) ≤ L) (hd : 2*k+2 ≤ D₀) (c j : ℕ)
    (a : ↥U → ℂ) (ha : ∀ i, ‖a i‖ = 1) :
    let l := levels (logCoord U r 0) (-40*L) h
    let R := band (sector U r e) l c j
    let T := belowBand (sector U r e) l c j
    let x := phase U z N
    (𝔼 ξ, sparseRe R x a ξ * sparseRe T x a ξ ^ (2*k-1)) = 0 ∧
    ∀ H : ℝ, 0 < H → (𝔼 ξ, sparseRe T x a ξ ^ (2*k)) ≤ H^(2*k) →
      (𝔼 ξ, sparseRe R x a ξ ^ 2 * sparseRe T x a ξ ^ (2*k-2)) ≤
        ((∑ i ∈ R, ‖a i‖^2) + 0) * H^(2*k-2) := by
  intro l R T x
  rcases R.eq_empty_or_nonempty with hr | hr
  · simp [hr,sparseRe]
  have hm := fun (i : ↥U) (_ : i ∈ sector U r e) => height_start s w hq i
  have hh := Seven.band_bounds _ _ s.hpos hm c j
  have hl := Seven.band_separation _ _ s.hpos hm c j hr
  have hw := s.narrow (show 2*(k:ℝ) ≤ 8*L by linarith [s.one]) hq hg.1
  apply mixed hk a ha
  apply strip_free (lift_preserves (e := e) w hz hn 0) hd (filter_subset _ _) (filter_subset _ _)
    (fun i hi => (hh i hi).1) hl
  · have hp : 1 ≤ (q:ℝ) := by exact_mod_cast hg.1
    exact hw.trans_le ((div_le_one (by positivity : 0 < 1000000*(q:ℝ))).mpr (by linarith))
  intro i hi j hj hne
  exact hw.trans_le (separated w hg 0 (mem_filter.mp hi).1 (mem_filter.mp hj).1 hne)

lemma sector_card (s : Scales L h) (w : WindowOn U r q) (hq : (q:ℝ) ≤ 20*L) :
    ((sector U r e).card : ℝ) ≤ 3000000*L^2 := by
  have hc := Nat.cast_le (α := ℝ) |>.mpr ((card_le_univ (sector U r e)).trans w.total)
  push_cast at hc
  have hh : 2*(q:ℝ)+1 ≤ 41*L := by linarith [s.one]
  have hp := s.lpos
  refine hc.trans ?_
  calc
    _ ≤ 1331 * (41*L * (41*L)) := by gcongr
    _ ≤ _ := by linarith [sq_nonneg L]

lemma parity_sum [NeZero N] (s : Scales L h) (w : WindowOn U r q)
    (hg : scaleGood r q) (hq : (q:ℝ) ≤ 20*L) (hz : z ≠ 0)
    (hn : Set.InjOn (reduce N) (shortWindow univ (freq U z) D₀))
    (hu : U.card ≤ D₀) (hk : 0 < k) (hk' : (k:ℝ) ≤ L) (hd : 2*k+2 ≤ D₀)
    (hf : 10^12 * k * h^2 * L ≤ F^2) (hF : 0 < F) (hD : 0 < D) (hK : 4*k*F ≤ D)
    (a : ↥U → ℂ) (ha : ∀ i, ‖a i‖ = 1) :
    (𝔼 χ, sparseRe (sector U r e) (phase U z N) a χ ^ (2*k)) ≤
      (8 * bandBudget k ⌈80*L⌉₊ D F (3000000*L^2) 0)^k := by
  let S := sector U r e
  let x := phase U z N
  let l := levels (logCoord U r 0) (-40*L) h
  let n := ⌈80*L⌉₊
  have hb (c j : ℕ) :
      (𝔼 χ, sparseRe (band S l c j) x a χ ^ (2*k)) ≤ F^(2*k) := by
    have hm := fun (i : ↥U) (_ : i ∈ sector U r e) => height_start s w hq i
    exact front_moment s w hq hz hn hu (filter_subset _ _)
      (Seven.band_bounds _ _ s.hpos hm c j) a ha hf
  have hc (c : ℕ) :
      (𝔼 χ, sparseRe (belowBand S l c n) x a χ ^ (2*k)) ≤
        bandBudget k n D F (3000000*L^2) 0 ^ k := by
    have he := Seven.color_moment S l x a hk c n hD hF (le_refl 0) hK
      (fun j _ => hb c j)
      (fun j _ => (mixed_band (e := e) s w hg hq hz hn hk hk' hd c j a ha).1)
      (fun j _ => (mixed_band (e := e) s w hg hq hz hn hk hk' hd c j a ha).2)
    have hv : (∑ i ∈ S, ‖a i‖^2) ≤ 3000000*L^2 := by
      simp only [ha,one_pow,sum_const,nsmul_eq_mul,mul_one]
      exact sector_card s w hq
    refine he.trans (pow_le_pow_left₀
      (Seven.bandBudget_nonneg hD hF (by positivity) le_rfl) ?_ _)
    unfold bandBudget
    gcongr
  have he (χ : Freq N) :
      sparseRe S x a χ = sparseRe (belowBand S l 0 n) x a χ +
        sparseRe (belowBand S l 1 n) x a χ :=
    Seven.band_sum_colors S l (height_end s w hq) _
  change (𝔼 χ, sparseRe S x a χ ^ (2*k)) ≤ _
  simp only [he]
  exact Seven.add_two_moments hk
    (Seven.bandBudget_nonneg hD hF (by positivity) le_rfl) _ _ (hc 0) (hc 1)

lemma moment [NeZero N] (s : Scales L h) (w : WindowOn U r q)
    (hg : scaleGood r q) (hq : (q:ℝ) ≤ 20*L) (hz : z ≠ 0)
    (hn : Set.InjOn (reduce N) (shortWindow univ (freq U z) D₀))
    (hu : U.card ≤ D₀) (hk : 0 < k) (hk' : (k:ℝ) ≤ L) (hd : 2*k+2 ≤ D₀)
    (hf : 10^12 * k * h^2 * L ≤ F^2) (hF : 0 < F) (hD : 0 < D) (hK : 4*k*F ≤ D) :
    (𝔼 χ : Freq N, ‖wave (phase U z N) (sector U r e) χ‖ ^ (2*k)) ≤
      (8 * (8 * bandBudget k ⌈80*L⌉₊ D F (3000000*L^2) 0))^k := by
  apply Seven.complex_moment _ hk
    (mul_nonneg (by norm_num) (Seven.bandBudget_nonneg hD hF (by positivity) le_rfl))
  · simpa [Seven.Aux.Strip.wave,sparseRe,Complex.re_sum] using
      parity_sum (e := e) s w hg hq hz hn hu hk hk' hd hf hF hD hK
        (fun _ => 1) (by simp)
  simpa [Seven.Aux.Strip.wave,sparseRe,Complex.im_sum] using
    parity_sum (e := e) s w hg hq hz hn hu hk hk' hd hf hF hD hK
      (fun _ => -Complex.I) (by simp)

end Quartic5.BandHaar
end
end

section
/-!
Moment choices for the moderate deviation range. The extra logarithms
in the exponent pay for the count of frequency blocks.
-/
open Finset Filter
open Real (exp log sqrt exp_pos exp_le_exp exp_neg exp_log)
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace Quartic5.BandHaar

open Word Edge
open Seven (chance shortWindow bandBudget)
open Seven.Aux.Strip (wave)

variable {L v t C A : ℝ} {k : ℕ}

lemma log_save (B : ℝ) : ∀ᶠ v : ℝ in atTop,
    1 ≤ log v ∧ B^3 * (log v)^6 ≤ v := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    ((Real.tendsto_exp_div_pow_atTop 6).comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop (B^3)), eventually_gt_atTop (0:ℝ)] with v h hv hv'
  change B^3 ≤ exp (log v) / (log v)^6 at hv
  rw [exp_log hv'] at hv
  exact ⟨h,(le_div_iff₀ (by positivity)).mp hv⟩

structure Moderate (L t C A v : ℝ) (k : ℕ) : Prop where
  scales : Scales L (4*t)
  big : 1000 ≤ t
  small : t^400 * v ≤ L
  one : 1 ≤ v
  pos : 0 < C
  room : 100 ≤ C*t
  enough : A*t^2*v*(log v)^2 + 8 ≤ (k:ℝ)
  side : 0 < k
  cap : (k:ℝ) ≤ t^6*v
  gain : 10^10 * (k:ℝ) ≤ C^2*v^2

namespace Moderate

lemma eventually (hC : 0 < C) (hA : 0 < A) :
    ∀ᶠ L : ℝ in atTop, ∀ v : ℝ, (log L)^3 ≤ v → v ≤ L/(log L)^400 →
      ∃ k, Moderate L (log L) C A v k := by
  let B := 10^10*(A+9)/C^2
  obtain ⟨V,hV⟩ := eventually_atTop.1 (log_save B)
  filter_upwards [Scales.eventually,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1000:ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop V),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100/C)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (A+9))]
    with L sc ht hV₀ hC₀ hA₀ v hv hv'
  let t := log L
  have ht' : 1 ≤ t := by unfold t; linarith
  have ht₀ : 0 < t := zero_lt_one.trans_le ht'
  have htv := (le_self_pow₀ ht' (by decide : 3 ≠ 0)).trans hv
  have hv₁ : 1 ≤ v := ht'.trans htv
  have hv₀ := zero_lt_one.trans_le hv₁
  obtain ⟨hlog,hs⟩ := hV v (hV₀.trans htv)
  have hupper : log v ≤ t := Real.log_le_log hv₀ (hv'.trans
    (div_le_self sc.lpos.le (one_le_pow₀ ht')))
  let W := t^2*v*(log v)^2
  have hw : 1 ≤ W := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht') hv₁) (one_le_pow₀ hlog)
  let k := ⌈(A+8)*W⌉₊
  have h₁ : (A+8)*W ≤ (k:ℝ) := Nat.le_ceil _
  have h₂ : (k:ℝ) ≤ (A+9)*W := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ (A+8)*W)).le.trans ?_
    linarith
  refine ⟨k,sc,ht,?_,hv₁,hC,?_,?_,?_,?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hv'
  · rw [mul_comm]
    exact (div_le_iff₀ hC).mp hC₀
  · change A*t^2*v*(log v)^2 + 8 ≤ _
    rw [mul_assoc A, mul_assoc A]
    change A*W+8 ≤ _
    linarith
  · exact_mod_cast (lt_of_lt_of_le (by positivity) h₁ : 0 < (k:ℝ))
  · apply h₂.trans
    change (A+9)*(t^2*v*(log v)^2) ≤ t^6*v
    calc
      _ ≤ t*(t^2*v*t^2) := by gcongr
      _ = t^5*v := by ring
      _ ≤ t^6*v := by gcongr; norm_num
  · have hB : 0 < B := by unfold B; positivity
    have hsave : B*t^2*(log v)^2 ≤ v := by
      refine (pow_le_pow_iff_left₀ (by positivity) hv₀.le (by decide : 3 ≠ 0)).mp ?_
      calc
        _ = (B^3*(log v)^6) * (t^3)^2 := by ring
        _ ≤ v*v^2 := by gcongr
        _ = v^3 := by ring
    unfold B at hsave
    field_simp at hsave
    have hp := mul_le_mul_of_nonneg_right hsave hv₀.le
    refine (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 10^10)).trans ?_
    change 10^10*((A+9)*(t^2*v*(log v)^2)) ≤ _
    linarith only [hp]

variable (m : Moderate L t C A v k)
include m

lemma tone : 1 ≤ t := by linarith only [m.big]
lemma tpos : 0 < t := zero_lt_one.trans_le m.tone
lemma vpos : 0 < v := zero_lt_one.trans_le m.one
lemma fit {n : ℕ} (h : n ≤ 400) : t^n*v ≤ L := by
  have ht := m.tone
  have hv := m.vpos
  exact le_trans (by gcongr) m.small

lemma ktop : (k:ℝ) ≤ L := m.cap.trans (m.fit (by decide))

lemma decay : 8*(1/4:ℝ)^k ≤ exp (-A*t^2*v*(log v)^2) := by
  have h : (1/4:ℝ) ≤ exp (-1) := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (exp_pos _) (by linarith [Real.exp_one_lt_three])
  have h' : (8:ℝ) ≤ exp 8 := by linarith only [Real.add_one_le_exp 8]
  refine (mul_le_mul h' (pow_le_pow_left₀ (by norm_num) h k) (by positivity)
    (exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,exp_le_exp]
  linarith only [m.enough]

lemma factor :
    10^12 * (k:ℝ) * (4*t)^2 * L ≤ t^20 * v * L := by
  have ht := m.tone
  have hv := m.vpos
  have hl := m.scales.lpos
  have h : (16:ℝ)*10^12 ≤ t^6 :=
    (by norm_num : (16:ℝ)*10^12 ≤ 1000^6).trans (pow_le_pow_left₀ (by norm_num) m.big 6)
  calc
    _ = 16*10^12 * (k:ℝ) * t^2 * L := by ring
    _ ≤ t^6 * (t^6*v) * t^2 * L := by gcongr; exact m.cap
    _ = t^14 * v * L := by ring
    _ ≤ _ := by gcongr; norm_num

lemma scale : v*L/t ≤ C*v*L/100 := by
  have h := mul_le_mul_of_nonneg_right m.room (mul_pos m.vpos m.scales.lpos).le
  have ht := m.tpos
  field_simp
  linarith only [h]

variable {F : ℝ}

lemma allowed (hf : F^2 ≤ t^20*v*L) (hF : 0 < F) :
    4*(k:ℝ)*F ≤ C*v*L/100 := by
  have ht := m.tpos
  have hv := m.vpos
  have hl := m.scales.lpos
  have hp : (4:ℝ) ≤ t := by linarith only [m.big]
  refine le_trans ?_ m.scale
  rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow]
  calc
    _ ≤ (t*(t^6*v))^2 * (t^20*v*L) := by gcongr; exact m.cap
    _ = (t^36*v)*v^2*L/t^2 := by field_simp
    _ ≤ L*v^2*L/t^2 := by gcongr; exact m.fit (by decide)
    _ = _ := by ring

lemma count : 32 * (⌈80*L⌉₊:ℝ) ≤ t^2*L := by
  have hp := (Nat.ceil_lt_add_one (by linarith only [m.scales.one] : 0 ≤ 80*L)).le
  have hl := m.scales.one
  have ht := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) m.big 2)
    m.scales.lpos.le
  linarith

lemma absorb (hf : F^2 ≤ t^20*v*L) (hF : 0 < F) :
    32 * (⌈80*L⌉₊:ℝ) * (k:ℝ)^2 * F^3 ≤ (C*v*L/100)^3 := by
  have ht := m.tpos
  have hv := m.vpos
  have hl := m.scales.lpos
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) m.scale 3)
  rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow, show (F^3)^2=(F^2)^3 by ring]
  calc
    _ ≤ (t^2*L * (t^6*v)^2)^2 * (t^20*v*L)^3 := by
      gcongr (?_ * ?_^2)^2 * ?_^3
      · exact m.count
      exact m.cap
    _ = (t^94*v)*v^6*L^5/t^6 := by field_simp
    _ ≤ L*v^6*L^5/t^6 := by gcongr; exact m.fit (by decide)
    _ = _ := by ring

lemma cost (hf : F^2 ≤ t^20*v*L) (hF : 0 < F) :
    4 * (8 * (8 * bandBudget k ⌈80*L⌉₊ (C*v*L/100) F (3000000*L^2) 0)) ≤
      (C*v*L)^2 := by
  have hD := div_pos (mul_pos (mul_pos m.pos m.vpos) m.scales.lpos)
    (by norm_num : (0:ℝ) < 100)
  have h := Seven.bandBudget_bound (V := 3000000*L^2) (R := 0) hD (m.absorb hf hF)
  have hh := mul_le_mul_of_nonneg_right m.gain (sq_nonneg L)
  linarith only [h,hh,sq_nonneg (C*v*L)]

end Moderate
end Quartic5.BandHaar
end
end

section
/-!
Uniform Haar tails at all relevant thresholds. The lift is chosen at the
level of a whole finite window, independently of the threshold.
-/
open Finset Filter
open Real (exp log sqrt exp_pos exp_le_exp exp_neg exp_log)
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace Quartic5.BandHaar

open Word Edge
open Seven (chance shortWindow bandBudget)
open Seven.Aux.Strip (wave)

variable {L v t C A b c : ℝ} {k : ℕ}
variable {U : Finset Quad} {r : ℝ} {q N D₀ : ℕ} {z : Quad} {e : Sign}

lemma moderate_sector [NeZero N] (m : Moderate L t C A v k) (w : WindowOn U r q)
    (hg : scaleGood r q) (hq : (q:ℝ) ≤ 20*L) (hz : z ≠ 0)
    (hn : Set.InjOn (reduce N) (shortWindow univ (freq U z) D₀))
    (hu : U.card ≤ D₀) (hD₀ : 80*L ≤ (D₀:ℝ)) :
    chance (fun χ : Freq N => C*v*L ≤ ‖wave (phase U z N) (sector U r e) χ‖) ≤
      (1/4:ℝ)^k := by
  have ht := m.tpos
  have hl := m.scales.lpos
  have hv := m.vpos
  have hk := m.side
  have hc := m.pos
  let F := sqrt (10^12*k*(4*t)^2*L)
  have hF : 0 < F := by unfold F; positivity
  have hf : F^2 = 10^12*k*(4*t)^2*L := Real.sq_sqrt (by positivity)
  have hD : 0 < C*v*L/100 := by positivity
  have hnk : 2*k+2 ≤ D₀ := by
    have h : 2*(k:ℝ)+2 ≤ (D₀:ℝ) := by linarith only [m.ktop,m.scales.one,hD₀]
    exact_mod_cast h
  have hf' := hf.le.trans m.factor
  have hm := moment (e := e) m.scales w hg hq hz hn hu hk m.ktop hnk hf.ge hF hD
    (m.allowed hf' hF)
  exact Seven.moment_chance hm (by positivity)
    (mul_nonneg (by norm_num) (mul_nonneg (by norm_num)
      (Seven.bandBudget_nonneg hD hF (by positivity) le_rfl))) (m.cost hf' hF)

theorem moderate_tail [NeZero N] (m : Moderate L t (c*b/8) A v k) (hc : 0 < c)
    (w : WindowOn U r q) (hg : scaleGood r q) (hq : (q:ℝ) ≤ 20*L)
    (hb : b*L^2 ≤ (U.card:ℝ)) (hz : z ≠ 0)
    (hn : Set.InjOn (reduce N) (shortWindow univ (freq U z) D₀))
    (hu : U.card ≤ D₀) (hD₀ : 80*L ≤ (D₀:ℝ)) :
    chance (fun χ : Freq N => c*v/L ≤ |symbol z U χ|) ≤
      exp (-A*t^2*v*(log v)^2) := by
  refine le_trans (sector_chance r ?_
    (fun _ => moderate_sector m w hg hq hz hn hu hD₀)) m.decay
  have h := mul_le_mul_of_nonneg_left hb m.vpos.le
  have hl := m.scales.lpos
  field_simp
  linarith only [h]

theorem haar_tails (b c D : ℝ) (hb : 0 < b) (hc : 0 < c) (hD : 0 < D) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {r : ℝ} {q : ℕ} {U : Finset Quad} {z : Quad},
        WindowOn U r q → scaleGood r q → (q:ℝ) ≤ 20*L →
        b * L^2 ≤ (U.card:ℝ) → z ≠ 0 →
        ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
        (∀ v : ℝ, (log L)^3 ≤ v → v ≤ L/(log L)^400 →
          chance (fun ξ : Freq N => c*v/L ≤ |symbol z U ξ|) ≤
          exp (-D*(log L)^2 * v * (log v)^2)) ∧
        (∀ a : ℝ, 1/(log L)^400 / 10 ≤ a → a ≤ 1 →
          chance (fun ξ : Freq N => c*a ≤ |symbol z U ξ|) ≤
          exp (-d*sqrt a*L)) := by
  have hC : 0 < c*b/8 := by positivity
  obtain ⟨d,hd,hwide⟩ := Wide.eventually hC
  refine ⟨d/256,by positivity,?_⟩
  filter_upwards [hwide,Moderate.eventually hC hD] with L hw hm r q U z w hg hq hu hz
  let D₀ := U.card + ⌈80*L⌉₊
  have hU : U.card ≤ D₀ := Nat.le_add_right _ _
  have hD₀ : 80*L ≤ (D₀:ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr (Nat.le_add_left _ _))
  filter_upwards [eventually_lift univ (freq U z) D₀] with N hn inst
  constructor
  · intro v hv₁ hv₂
    obtain ⟨k,m⟩ := hm v hv₁ hv₂
    exact moderate_tail m hc w hg hq hu hz hn hU hD₀
  intro a ha₁ ha₂
  exact wide_tail (hw a ha₁ ha₂) hc w hg hq hu hz hn hD₀

end Quartic5.BandHaar
end
end

end

section

/-! Finite dyadic decompositions for the reciprocal bounds. -/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology

namespace Quartic5.Orders

def dyadicPoint (x : ℝ) (j : ℕ) : ℝ := x * (2 : ℝ) ^ j

theorem dyadicPoint_zero (x : ℝ) : dyadicPoint x 0 = x := by simp [dyadicPoint]

theorem dyadicPoint_succ (x : ℝ) (j : ℕ) :
    dyadicPoint x (j + 1) = 2 * dyadicPoint x j := by
  rw [dyadicPoint, dyadicPoint, pow_succ]
  ring

theorem dyadicPoint_ge {x : ℝ} (hx : 0 ≤ x) (j : ℕ) : x ≤ dyadicPoint x j := by
  calc
    x = x * 1 := (mul_one _).symm
    _ ≤ dyadicPoint x j := mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num)) hx

theorem dyadicPoint_pos {x : ℝ} (hx : 0 < x) (j : ℕ) : 0 < dyadicPoint x j :=
  hx.trans_le (dyadicPoint_ge hx.le j)

theorem log_dyadicPoint {x : ℝ} (hx : 0 < x) (j : ℕ) :
    Real.log (dyadicPoint x j) = Real.log x + j * Real.log 2 := by
  rw [dyadicPoint, Real.log_mul hx.ne' (pow_ne_zero _ (by norm_num)), Real.log_pow]

def dyadicBand {α : Type*} (s : Finset α) (size : α → ℝ) (z : ℝ) : Finset α :=
  s.filter (fun a => z < size a ∧ size a ≤ 2 * z)

theorem mem_dyadicBand {α : Type*} {s : Finset α} {size : α → ℝ} {z : ℝ} {a : α} :
    a ∈ dyadicBand s size z ↔ a ∈ s ∧ z < size a ∧ size a ≤ 2 * z :=
  Finset.mem_filter

theorem sum_dyadic {α : Type*} (s : Finset α) (size w : α → ℝ) {z : ℝ}
    (hz : 0 ≤ z) (N : ℕ) :
    (∑ a ∈ s.filter (fun a => z < size a ∧ size a ≤ dyadicPoint z N), w a) =
      ∑ j ∈ Finset.range N, ∑ a ∈ dyadicBand s size (dyadicPoint z j), w a := by
  induction N with
  | zero =>
    rw [dyadicPoint_zero, Finset.filter_false_of_mem fun a _ h => (not_lt_of_ge h.2) h.1]
    simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih, dyadicPoint_succ]
    let s₁ := s.filter (fun a => z < size a ∧ size a ≤ dyadicPoint z N)
    let s₂ := dyadicBand s size (dyadicPoint z N)
    have hd : Disjoint s₁ s₂ := by
      refine Finset.disjoint_left.mpr fun a ha hb => ?_
      exact not_lt_of_ge (Finset.mem_filter.mp ha).2.2 (mem_dyadicBand.mp hb).2.1
    rw [← Finset.sum_union hd]
    apply congrArg (fun S : Finset α => ∑ a ∈ S, w a)
    ext a
    simp only [s₁, s₂, Finset.mem_union, Finset.mem_filter, mem_dyadicBand]
    have h₀ := dyadicPoint_ge hz N
    have h₁ : dyadicPoint z N ≤ 2 * dyadicPoint z N := by linarith
    constructor
    · rintro ⟨ha, hl, hu⟩
      by_cases h : size a ≤ dyadicPoint z N
      · exact Or.inl ⟨ha, hl, h⟩
      · exact Or.inr ⟨ha, lt_of_not_ge h, hu⟩
    · rintro (⟨ha, hl, hu⟩ | ⟨ha, hl, hu⟩)
      · exact ⟨ha, hl, hu.trans h₁⟩
      · exact ⟨ha, h₀.trans_lt hl, hu⟩

theorem sum_dyadic_of_window {α : Type*} (s : Finset α) (size w : α → ℝ) {z : ℝ}
    (hz : 0 ≤ z) (N : ℕ) (hs : ∀ a ∈ s, z < size a ∧ size a ≤ dyadicPoint z N) :
    (∑ a ∈ s, w a) =
      ∑ j ∈ Finset.range N, ∑ a ∈ dyadicBand s size (dyadicPoint z j), w a := by
  simpa only [Finset.filter_true_of_mem hs] using sum_dyadic s size w hz N

theorem exists_dyadicPoint_ge {α : Type*} (s : Finset α) (size : α → ℝ) {z : ℝ}
    (hz : 0 < z) : ∃ N : ℕ, ∀ a ∈ s, size a ≤ dyadicPoint z N := by
  have ht : Tendsto (dyadicPoint z) atTop atTop := by
    unfold dyadicPoint
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop hz
  let B := ∑ a ∈ s, |size a|
  obtain ⟨N, hN⟩ := (eventually_atTop.mp (ht.eventually_ge_atTop B))
  refine ⟨N, fun a ha => ?_⟩
  exact (le_abs_self (size a)).trans ((Finset.single_le_sum
    (f := fun a => |size a|) (fun b _ => abs_nonneg _) ha).trans (hN N le_rfl))

theorem sum_dyadic_le_tsum {α : Type*} (s : Finset α) (size w : α → ℝ) {z : ℝ}
    (hz : 0 < z) (hs : ∀ a ∈ s, z < size a) {v : ℕ → ℝ} (hv : Summable v)
    (hv₀ : ∀ j, 0 ≤ v j)
    (hband : ∀ j, (∑ a ∈ dyadicBand s size (dyadicPoint z j), w a) ≤ v j) :
    (∑ a ∈ s, w a) ≤ ∑' j, v j := by
  obtain ⟨N, hN⟩ := exists_dyadicPoint_ge s size hz
  rw [sum_dyadic_of_window s size w hz.le N (fun a ha => ⟨hs a ha, hN a ha⟩)]
  exact (Finset.sum_le_sum fun j _ => hband j).trans (hv.sum_le_tsum _ (fun j _ => hv₀ j))

theorem dyadicPoint_rpow_neg {z γ : ℝ} (hz : 0 < z) (j : ℕ) :
    dyadicPoint z j ^ (-γ) = z ^ (-γ) * ((2 : ℝ) ^ (-γ)) ^ j := by
  rw [dyadicPoint, Real.mul_rpow hz.le (by positivity), ← Real.rpow_natCast_mul (by norm_num),
    mul_comm (j : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]

theorem dyadic_power_bound {γ z : ℝ} (hz : 0 < z) (j : ℕ) :
    0 ≤ dyadicPoint z j ^ (-γ) :=
  Real.rpow_nonneg (dyadicPoint_pos hz j).le _

theorem summable_dyadic_rpow_neg {γ z : ℝ} (hγ : 0 < γ) (hz : 0 < z) :
    Summable fun j => dyadicPoint z j ^ (-γ) := by
  simp_rw [dyadicPoint_rpow_neg hz]
  exact (summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (neg_neg_of_pos hγ))).mul_left _

theorem tsum_dyadic_rpow_neg {γ z : ℝ} (hγ : 0 < γ) (hz : 0 < z) :
    (∑' j, dyadicPoint z j ^ (-γ)) = z ^ (-γ) / (1 - (2 : ℝ) ^ (-γ)) := by
  simp_rw [dyadicPoint_rpow_neg hz]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (neg_neg_of_pos hγ)), div_eq_mul_inv]

theorem sum_linear_inv_sq_le {a b : ℝ} (hb : 0 < b) (ha : b ≤ a) (N : ℕ) :
    (∑ j ∈ Finset.range N, 1 / (a + b * j) ^ 2) ≤ 2 / (b * a) := by
  have hx (j : ℕ) : 0 < a + b * j := add_pos_of_pos_of_nonneg (hb.trans_le ha) (by positivity)
  have htel (j : ℕ) :
      1 / (a + b * j) ^ 2 ≤ (2 / b) * (1 / (a + b * j) - 1 / (a + b * (j + 1))) := by
    let x := a + b * (j : ℝ)
    have hxp : 0 < x := hx j
    have hxb : b ≤ x := ha.trans (le_add_of_nonneg_right (by positivity))
    have heq : a + b * ((j : ℝ) + 1) = x + b := by dsimp [x]; ring
    rw [heq]
    change 1 / x ^ 2 ≤ (2 / b) * (1 / x - 1 / (x + b))
    rw [show 1 / x - 1 / (x + b) = b / (x * (x + b)) by
      field_simp [hxp.ne', (add_pos hxp hb).ne']; ring]
    rw [show (2 / b) * (b / (x * (x + b))) = 2 / (x * (x + b)) by field_simp [hb.ne']]
    apply (div_le_div_iff₀ (sq_pos_of_pos hxp) (mul_pos hxp (add_pos hxp hb))).mpr
    nlinarith [mul_le_mul_of_nonneg_left hxb hxp.le]
  apply (Finset.sum_le_sum (fun j _ => htel j)).trans
  rw [← Finset.mul_sum]
  have hsum : (∑ j ∈ Finset.range N,
    (1 / (a + b * (j : ℝ)) - 1 / (a + b * ((j : ℝ) + 1)))) =
      1 / a - 1 / (a + b * (N : ℝ)) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]
      ring
  rw [hsum]
  calc
    _ ≤ (2 / b) * (1 / a) :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (div_nonneg zero_le_one (hx N).le))
        (div_nonneg (by norm_num) hb.le)
    _ = _ := by ring

end Quartic5.Orders

end
end

section

/-! Reciprocal prime estimates in progressions of prime-power modulus, using Brun–Titchmarsh. -/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace Quartic5.Orders

open LixiangAnalyticNumberTheory.SieveMethods (brun_titchmarsh_two piAP_sub_eq_card_interval)

def PrimePowerPeriod (d : ℕ) : Prop := ∃ p k : ℕ, p.Prime ∧ d = p ^ k

theorem primePowerPeriod_one : PrimePowerPeriod 1 := ⟨2, 0, by decide, by decide⟩

theorem primePowerPeriod_pos {d : ℕ} (hd : PrimePowerPeriod d) : 0 < d := by
  obtain ⟨p, k, hp, rfl⟩ := hd
  exact pow_pos hp.pos k

theorem primePowerPeriod_totient {d : ℕ} (hd : PrimePowerPeriod d) : d ≤ 2 * d.totient := by
  obtain ⟨p, k, hp, rfl⟩ := hd
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.totient_prime_pow_succ hp, pow_succ]
    have hh : p ≤ 2 * (p - 1) := by have := hp.two_le; omega
    calc
      p ^ k * p ≤ p ^ k * (2 * (p - 1)) := Nat.mul_le_mul_left _ hh
      _ = _ := by ring

def primeAPBetween (d : ℕ) (x y : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter fun p => p.Prime ∧ p ≡ 1 [MOD d]

theorem mem_primeAPBetween {d p : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    p ∈ primeAPBetween d x y ↔ x < p ∧ (p : ℝ) ≤ y ∧ p.Prime ∧ p ≡ 1 [MOD d] := by
  simp only [primeAPBetween, Finset.mem_filter, Finset.mem_Ioc, Nat.floor_lt hx, Nat.le_floor_iff hy]
  tauto

theorem primeAPBetween_card_le {d : ℕ} (hd : 0 < d) {x y : ℝ} (hx : 0 ≤ x)
    (hy : (d : ℝ) < y) :
    ((primeAPBetween d x (x + y)).card : ℝ) ≤ 2 * y / (d.totient * Real.log (y / d)) := by
  have h := brun_titchmarsh_two (a := 1) hx hd hy
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast hd
  rw [piAP_sub_eq_card_interval d 1 (hd₀.trans hy).le] at h
  exact h

theorem prime_mod_sub_one_dvd {d p : ℕ} (hp : p.Prime) (hm : p ≡ 1 [MOD d]) : d ∣ p - 1 :=
  (Nat.modEq_iff_dvd' hp.one_lt.le).mp hm.symm

theorem prime_mod_gt {d p : ℕ} (hp : p.Prime) (hm : p ≡ 1 [MOD d]) : d < p := by
  have hp₀ := hp.one_lt
  have h := Nat.le_of_dvd (by omega : 0 < p - 1) (prime_mod_sub_one_dvd hp hm)
  omega

theorem primeAP_card_one {s : Finset ℕ} {d : ℕ} (hd : 0 < d)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≡ 1 [MOD d] ∧ (p : ℝ) ≤ 2 * d) : s.card ≤ 1 := by
  have hsub : s ⊆ {d + 1} := by
    intro p hp
    obtain ⟨hP, hmod, hle⟩ := hs p hp
    have h₁ := prime_mod_gt hP hmod
    have h₂ : p ≤ 2 * d := by exact_mod_cast hle
    obtain ⟨j, hj⟩ := prime_mod_sub_one_dvd hP hmod
    have hj₀ : 0 < j := by
      apply Nat.pos_of_ne_zero
      intro h
      simp [h] at hj
      omega
    have hj₁ : j = 1 := by
      by_contra hn
      have hj' : 2 ≤ j := by omega
      have := Nat.mul_le_mul_left d hj'
      omega
    simp only [hj₁, mul_one] at hj
    exact Finset.mem_singleton.mpr (by omega)
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)

theorem primeAP_reciprocal_base {s : Finset ℕ} {d : ℕ} (hd : 0 < d)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≡ 1 [MOD d] ∧ (p : ℝ) ≤ 2 * d) :
    (∑ p ∈ s, 1 / (p : ℝ)) ≤ 1 / d := by
  calc
    _ ≤ ∑ _ ∈ s, 1 / (d : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      apply one_div_le_one_div_of_le (by exact_mod_cast hd)
      exact_mod_cast (prime_mod_gt (hs p hp).1 (hs p hp).2.1).le
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hh : (s.card : ℝ) ≤ 1 := by exact_mod_cast primeAP_card_one hd hs
      calc
        (s.card : ℝ) * (1 / (d : ℝ)) ≤ 1 * (1 / (d : ℝ)) :=
          mul_le_mul_of_nonneg_right hh (by positivity)
        _ = _ := one_mul _

theorem primeAP_reciprocal_dyadic {s : Finset ℕ} {d : ℕ} (hd : PrimePowerPeriod d)
    {z : ℝ} (hz : (d : ℝ) < z)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≡ 1 [MOD d] ∧ z < p ∧ (p : ℝ) ≤ 2 * z) :
    (∑ p ∈ s, 1 / (p : ℝ)) ≤ 4 / ((d : ℝ) * Real.log (z / d)) := by
  have hd' := primePowerPeriod_pos hd
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast hd'
  have hz₀ : 0 < z := hd₀.trans hz
  have hsub : s ⊆ primeAPBetween d z (z + z) := by
    intro p hp
    obtain ⟨hP, hmod, h₁, h₂⟩ := hs p hp
    exact (mem_primeAPBetween hz₀.le (by positivity)).mpr ⟨h₁, by linarith, hP, hmod⟩
  have hcount := (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
    (primeAPBetween_card_le hd' hz₀.le hz)
  have hlog : 0 < Real.log (z / d) := Real.log_pos ((one_lt_div hd₀).mpr hz)
  have hφ : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd'
  have htot : (d : ℝ) ≤ 2 * d.totient := by exact_mod_cast primePowerPeriod_totient hd
  calc
    _ ≤ ∑ _ ∈ s, 1 / z := by
      refine Finset.sum_le_sum fun p hp => one_div_le_one_div_of_le hz₀ (hs p hp).2.2.1.le
    _ = (s.card : ℝ) * (1 / z) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * z / (d.totient * Real.log (z / d))) * (1 / z) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = 2 / (d.totient * Real.log (z / d)) := by field_simp
    _ ≤ _ := by
      apply (div_le_div_iff₀ (mul_pos hφ hlog) (mul_pos hd₀ hlog)).mpr
      nlinarith [mul_le_mul_of_nonneg_right htot hlog.le]

theorem primeAP_reciprocal_small_modulus {s : Finset ℕ} {d : ℕ} (hd : PrimePowerPeriod d)
    {z : ℝ} (hz : 1 < z) (hdz : (d : ℝ) ≤ Real.sqrt z)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≡ 1 [MOD d] ∧ z < p ∧ (p : ℝ) ≤ 2 * z) :
    (∑ p ∈ s, 1 / (p : ℝ)) ≤ 8 / ((d : ℝ) * Real.log z) := by
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast primePowerPeriod_pos hd
  have hv : (d : ℝ) < z := hdz.trans_lt (Real.sqrt_lt_self_iff.mpr hz)
  apply (primeAP_reciprocal_dyadic hd hv hs).trans
  have hg : 0 < Real.log z := Real.log_pos hz
  have hb := Real.log_le_log hd₀ hdz
  rw [Real.log_sqrt (by positivity)] at hb
  have hgl : 0 < Real.log (z / d) := Real.log_pos ((one_lt_div hd₀).mpr hv)
  apply (div_le_div_iff₀ (mul_pos hd₀ hgl) (mul_pos hd₀ hg)).mpr
  rw [Real.log_div (by positivity) hd₀.ne']
  nlinarith [mul_le_mul_of_nonneg_right hb hd₀.le]

theorem dyadicPoint_nat_log_cover {Y : ℝ} (hY : 1 ≤ Y) (d : ℕ) (hd : 0 < d) :
    Y ≤ dyadicPoint d (⌈Real.log Y / Real.log 2⌉₊) := by
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have h₀ := Nat.le_ceil (Real.log Y / Real.log 2)
  have h₁ : Real.log Y ≤ (⌈Real.log Y / Real.log 2⌉₊ : ℝ) * Real.log 2 :=
    (div_le_iff₀ (Real.log_pos (by norm_num))).mp h₀
  have h₂ : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have h₃ := Real.log_nonneg h₂
  apply (Real.log_le_log_iff hY₀ (dyadicPoint_pos (by exact_mod_cast hd) _)).mp
  rw [log_dyadicPoint (by exact_mod_cast hd)]
  linarith

theorem harmonic_sum_range_le (N : ℕ) :
    (∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1)) ≤ 1 + Real.log N := by
  simpa only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Rat.cast_add,
    Rat.cast_one, one_div, Nat.cast_add, Nat.cast_one] using harmonic_le_one_add_log N

theorem primeAP_reciprocal_window {s : Finset ℕ} {d : ℕ} (hd : PrimePowerPeriod d)
    (N : ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≡ 1 [MOD d] ∧ (p : ℝ) ≤ dyadicPoint d (N + 1)) :
    (∑ p ∈ s, 1 / (p : ℝ)) ≤ (1 + 4 / Real.log 2 * (1 + Real.log N)) / d := by
  have hd' := primePowerPeriod_pos hd
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast hd'
  rw [sum_dyadic_of_window s (fun p => (p : ℝ)) (fun p => 1 / (p : ℝ)) hd₀.le (N + 1)
    (fun p hp => ⟨by exact_mod_cast prime_mod_gt (hs p hp).1 (hs p hp).2.1, (hs p hp).2.2⟩)]
  rw [Finset.sum_range_succ', dyadicPoint_zero]
  have hb := primeAP_reciprocal_base hd' (s := dyadicBand s (fun p => (p : ℝ)) d)
    (fun p hp => ⟨(hs p (mem_dyadicBand.mp hp).1).1, (hs p (mem_dyadicBand.mp hp).1).2.1,
      (mem_dyadicBand.mp hp).2.2⟩)
  have hband (j : ℕ) :
      (∑ p ∈ dyadicBand s (fun p => (p : ℝ)) (dyadicPoint d (j + 1)), 1 / (p : ℝ)) ≤
        (4 / Real.log 2 / d) * (1 / ((j : ℝ) + 1)) := by
    let z := dyadicPoint d (j + 1)
    have hz : (d : ℝ) < z := by
      change (d : ℝ) < (d : ℝ) * (2 : ℝ) ^ (j + 1)
      have hpow := one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (Nat.succ_ne_zero j)
      simpa only [mul_one] using mul_lt_mul_of_pos_left hpow hd₀
    have hh := primeAP_reciprocal_dyadic hd hz
      (s := dyadicBand s (fun p => (p : ℝ)) z) (fun p hp => by
        obtain ⟨hp', ha, hb⟩ := mem_dyadicBand.mp hp
        exact ⟨(hs p hp').1, (hs p hp').2.1, ha, hb⟩)
    apply hh.trans_eq
    have hz₀ := hd₀.trans hz
    rw [Real.log_div hz₀.ne' hd₀.ne', log_dyadicPoint hd₀, add_sub_cancel_left, Nat.cast_succ]
    field_simp
  calc
    _ ≤ (∑ j ∈ Finset.range N, (4 / Real.log 2 / d) * (1 / ((j : ℝ) + 1))) + 1 / d := add_le_add (Finset.sum_le_sum fun j _ => hband j) hb
    _ ≤ (4 / Real.log 2 / d) * (1 + Real.log N) + 1 / d := by
      rw [← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (harmonic_sum_range_le N)
        (div_nonneg (div_nonneg (by norm_num) (Real.log_pos (by norm_num)).le) hd₀.le)) le_rfl
    _ = _ := by ring

theorem primeAP_reciprocal_le {s : Finset ℕ} {d : ℕ} (hd : PrimePowerPeriod d)
    {Y : ℝ} (hY : Real.exp 1 ≤ Y)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≡ 1 [MOD d] ∧ (p : ℝ) ≤ Y) :
    (∑ p ∈ s, 1 / (p : ℝ)) ≤
      (1 + 4 / Real.log 2 * (1 + Real.log (2 + 1 / Real.log 2) + Real.log (Real.log Y))) / d := by
  let N := ⌈Real.log Y / Real.log 2⌉₊
  have hlo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hY₀ : 0 < Y := (Real.exp_pos _).trans_le hY
  have hY₁ : 1 ≤ Real.log Y := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos _) hY
  have hN₀ : 0 < N := by
    have h := Nat.le_ceil (Real.log Y / Real.log 2)
    exact_mod_cast (div_pos (zero_lt_one.trans_le hY₁) (Real.log_pos (by norm_num))).trans_le h
  have hd' := primePowerPeriod_pos hd
  have hcover := dyadicPoint_nat_log_cover ((Real.one_le_exp_iff.mpr (by norm_num)).trans hY) d hd'
  have hmax : Y ≤ dyadicPoint d (N + 1) := by
    have hpos := dyadicPoint_pos (x := (d : ℝ)) (by exact_mod_cast hd') N
    rw [dyadicPoint_succ]
    exact hcover.trans (by linarith)
  apply (primeAP_reciprocal_window hd N (fun p hp =>
    ⟨(hs p hp).1, (hs p hp).2.1, (hs p hp).2.2.trans hmax⟩)).trans
  have hN : (N : ℝ) ≤ (2 + 1 / Real.log 2) * Real.log Y := by
    have h₁ := (Nat.ceil_lt_add_one (div_nonneg (zero_le_one.trans hY₁) hlo.le)).le
    have h₂ : (1 : ℝ) ≤ 2 * Real.log Y := by linarith
    dsimp [N]
    rw [add_mul, one_div, ← div_eq_inv_mul]
    linarith
  have hlg := Real.log_le_log (by exact_mod_cast hN₀ : (0 : ℝ) < N) hN
  rw [Real.log_mul (by positivity : (2 + 1 / Real.log 2) ≠ 0) (by linarith : Real.log Y ≠ 0)] at hlg
  refine div_le_div_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by norm_num) hlo.le))) (Nat.cast_nonneg _)

end Quartic5.Orders

end
end

section

/-! Reciprocal prime ideal bounds obtained from the quartic degree and the norm of short powers. -/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace Quartic5.Orders

open Quartic5.Field Quartic5.Fejer

def PrimeFamily (s : Finset (Ideal O)) : Prop :=
  ∀ I ∈ s, I.IsPrime ∧ I ≠ ⊥

def basePrime (I : Ideal O) : ℕ := I.absNorm.minFac

def residueDegree (I : Ideal O) : ℕ := Nat.log (basePrime I) I.absNorm

theorem basePrime_data {I : Ideal O} (hI : I.IsPrime) (hI₀ : I ≠ ⊥) :
    (basePrime I).Prime ∧ I ∈ primesAbove (Supply.level (basePrime I)) ∧
      0 < residueDegree I ∧ residueDegree I ≤ 4 ∧
      I.absNorm = basePrime I ^ residueDegree I := by
  obtain ⟨p, f, hp, hpI, hf, hf', h⟩ := prime_absNorm_data hI hI₀
  have hbase : basePrime I = p := by rw [basePrime, h, hp.pow_minFac hf.ne']
  have hdeg : residueDegree I = f := by rw [residueDegree, hbase, h, Nat.log_pow hp.one_lt]
  simp only [hbase, hdeg]
  exact ⟨hp, (mem_above_scalar hp.pos).mpr ⟨hI, hpI⟩, hf, hf', h⟩

theorem basePrime_eq_absNorm {I : Ideal O} (hI : I.absNorm.Prime) : basePrime I = I.absNorm :=
  hI.minFac_eq

theorem residueDegree_eq_one_iff {I : Ideal O} (hI : I.IsPrime) (hI₀ : I ≠ ⊥) :
    residueDegree I = 1 ↔ I.absNorm.Prime := by
  have h := basePrime_data hI hI₀
  constructor
  · intro he
    rw [h.2.2.2.2, he, pow_one]
    exact h.1
  · intro hp
    rw [residueDegree, basePrime_eq_absNorm hp]
    simpa only [pow_one] using Nat.log_pow hp.one_lt 1

theorem basePrime_weight_le {s : Finset (Ideal O)} (hs : PrimeFamily s)
    (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p) :
    (∑ I ∈ s, w (basePrime I)) ≤ 4 * ∑ p ∈ s.image basePrime, w p := by
  rw [← Finset.sum_fiberwise_of_maps_to' (g := basePrime) (t := s.image basePrime)
    (fun I h => Finset.mem_image_of_mem _ h), Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hw _)
  apply Nat.cast_le (α := ℝ) |>.mpr
  obtain ⟨I, hIs, rfl⟩ := Finset.mem_image.mp hp
  refine (Finset.card_le_card (t := primesAbove (Supply.level (basePrime I))) ?_).trans
    (primesAbove_card_le_four (basePrime_data (hs I hIs).1 (hs I hIs).2).1)
  intro J hJ
  obtain ⟨hJs, hJb⟩ := Finset.mem_filter.mp hJ
  exact hJb ▸ (basePrime_data (hs J hJs).1 (hs J hJs).2).2.1

theorem degreeOne_weight_le {s : Finset (Ideal O)} (hs : PrimeFamily s)
    (hdeg : ∀ I ∈ s, I.absNorm.Prime) (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p) :
    (∑ I ∈ s, w I.absNorm) ≤ 4 * ∑ p ∈ s.image Ideal.absNorm, w p := by
  have hi : s.image basePrime = s.image Ideal.absNorm :=
    Finset.image_congr fun I hI => basePrime_eq_absNorm (hdeg I hI)
  rw [← hi]
  exact (Finset.sum_congr rfl (fun I hI => congrArg w
    (basePrime_eq_absNorm (hdeg I hI)).symm)).le.trans (basePrime_weight_le hs w hw)

theorem natural_card_bounded {s : Finset ℕ} {z : ℝ}
    (hs : ∀ n ∈ s, 0 < n ∧ (n : ℝ) ≤ z) : (s.card : ℝ) ≤ max 0 z := by
  have hsub : s ⊆ Finset.Icc 1 ⌊max 0 z⌋₊ := by
    intro n hn
    exact Finset.mem_Icc.mpr ⟨(hs n hn).1, Nat.le_floor ((hs n hn).2.trans (le_max_right _ _))⟩
  have hcard : s.card ≤ ⌊max 0 z⌋₊ := by
    simpa using Finset.card_le_card hsub
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (le_max_left _ _))

theorem finite_reciprocal_le {α : Type*} (s : Finset α) (size : α → ℝ)
    {z C : ℝ} (hz : 0 < z) (hs : ∀ a ∈ s, z ≤ size a) (hc : (s.card : ℝ) ≤ C) :
    (∑ a ∈ s, 1 / size a) ≤ C / z := by
  calc
    _ ≤ ∑ _a ∈ s, 1 / z := Finset.sum_le_sum fun a ha => one_div_le_one_div_of_le hz (hs a ha)
    _ = (s.card : ℝ) / z := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ _ := div_le_div_of_nonneg_right hc hz.le

theorem finite_rpow_neg_le {α : Type*} (s : Finset α) (size : α → ℝ)
    {z C γ : ℝ} (hz : 0 < z) (hγ : 0 ≤ γ)
    (hs : ∀ a ∈ s, z ≤ size a) (hc : (s.card : ℝ) ≤ C) :
    (∑ a ∈ s, size a ^ (-γ)) ≤ C * z ^ (-γ) := by
  calc
    _ ≤ ∑ _a ∈ s, z ^ (-γ) :=
      Finset.sum_le_sum fun a ha => Real.rpow_le_rpow_of_nonpos hz (hs a ha) (neg_nonpos.mpr hγ)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hz.le _)

theorem rational_power_tail {s : Finset ℕ} {z γ : ℝ} (hz : 0 < z) (hγ : 1 < γ)
    (hs : ∀ p ∈ s, z < p) :
    (∑ p ∈ s, (p : ℝ) ^ (-γ)) ≤ 2 * z ^ (-(γ - 1)) / (1 - (2 : ℝ) ^ (-(γ - 1))) := by
  have hγ' : 0 < γ - 1 := sub_pos.mpr hγ
  have hsum := (summable_dyadic_rpow_neg hγ' hz).mul_left 2
  refine (sum_dyadic_le_tsum s (fun p => (p : ℝ)) (fun p => (p : ℝ) ^ (-γ)) hz hs hsum
     (fun j => mul_nonneg (by norm_num) (dyadic_power_bound hz j)) ?_).trans_eq ?_
  · intro j
    let x := dyadicPoint z j
    let A := dyadicBand s (fun p => (p : ℝ)) x
    have hx := dyadicPoint_pos hz j
    have hc : (A.card : ℝ) ≤ 2 * x := by
      have hh := natural_card_bounded (s := A) (fun p hp => by
        have hm := mem_dyadicBand.mp hp
        exact ⟨by exact_mod_cast hx.trans hm.2.1, hm.2.2⟩)
      rwa [max_eq_right (by positivity)] at hh
    apply (finite_rpow_neg_le A _ hx (zero_le_one.trans hγ.le)
      (fun p hp => (mem_dyadicBand.mp hp).2.1.le) hc).trans_eq
    rw [mul_assoc, ← Real.rpow_one x, ← Real.rpow_add hx]
    congr 3
    ring
  · rw [tsum_mul_left, tsum_dyadic_rpow_neg hγ' hz, mul_div_assoc]

theorem higherDegree_tail_quantitative {s : Finset (Ideal O)} (hs : PrimeFamily s)
    (hdeg : ∀ I ∈ s, ¬ I.absNorm.Prime) {z : ℝ} (hz : 1 ≤ z)
    (hP : ∀ I ∈ s, z < I.absNorm) :
    (∑ I ∈ s, 1 / (I.absNorm : ℝ)) ≤ 40 * z ^ (-(1 / 2 : ℝ)) := by
  let s₂ := s.filter (fun I : Ideal O => residueDegree I = 2)
  let s₃ := s.filter (fun I : Ideal O => residueDegree I = 3)
  let s₄ := s.filter (fun I : Ideal O => residueDegree I = 4)
  have hpos : 0 < z := zero_lt_one.trans_le hz
  have hsplit : (s₂ ∪ s₃) ∪ s₄ = s := by
    ext I
    simp only [s₂, s₃, s₄, Finset.mem_union, Finset.mem_filter]
    constructor
    · tauto
    · intro h
      have hb := basePrime_data (hs I h).1 (hs I h).2
      have hh : residueDegree I ≠ 1 := fun he =>
        hdeg I h ((residueDegree_eq_one_iff (hs I h).1 (hs I h).2).mp he)
      have htwo : (residueDegree I = 2 ∨ residueDegree I = 3) ∨ residueDegree I = 4 := by omega
      tauto
  have hd : Disjoint s₂ s₃ := Finset.disjoint_left.mpr fun I h₂ h₃ =>
    (by decide : (2 : ℕ) ≠ 3) ((Finset.mem_filter.mp h₂).2.symm.trans (Finset.mem_filter.mp h₃).2)
  have hd' : Disjoint (s₂ ∪ s₃) s₄ := by
    apply Finset.disjoint_left.mpr
    intro I h h'
    have h4 := (Finset.mem_filter.mp h').2
    rcases Finset.mem_union.mp h with h|h <;> have := (Finset.mem_filter.mp h).2 <;> omega
  rw [← hsplit, Finset.sum_union hd', Finset.sum_union hd]
  have hh (f : ℕ) (hf : 1 < f) :
      (∑ I ∈ s.filter (fun I => residueDegree I = f), 1 / (I.absNorm : ℝ)) ≤
        8 * z ^ (-(1 - 1 / (f : ℝ))) / (1 - (2 : ℝ) ^ (-((f : ℝ) - 1))) := by
    let sf := s.filter (fun I => residueDegree I = f)
    have hf' : (1 : ℝ) < f := by exact_mod_cast hf
    have hs' : PrimeFamily sf := fun I hI => hs I (Finset.mem_filter.mp hI).1
    have he (I : Ideal O) (hI : I ∈ sf) : I.absNorm = basePrime I ^ f := by
      rw [← (Finset.mem_filter.mp hI).2]
      exact (basePrime_data (hs' I hI).1 (hs' I hI).2).2.2.2.2
    have he' (I : Ideal O) (hI : I ∈ sf) : (1 : ℝ) / I.absNorm = (basePrime I : ℝ) ^ (-(f : ℝ)) := by
      rw [he I hI, Real.rpow_neg (by positivity), Real.rpow_natCast, Nat.cast_pow, one_div]
    have hwin (p : ℕ) (hp : p ∈ sf.image basePrime) : z ^ (1 / (f : ℝ)) < p := by
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hp
      have hv := hP I (Finset.mem_filter.mp hI).1
      rw [he I hI, Nat.cast_pow] at hv
      have hf₀ : 0 < (f : ℝ) := zero_lt_one.trans hf'
      have hlt := Real.rpow_lt_rpow hpos.le hv (one_div_pos.mpr hf₀)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_one_div, div_self hf₀.ne', Real.rpow_one] at hlt
      exact hlt
    have hmain := rational_power_tail (s := sf.image basePrime)
      (Real.rpow_pos_of_pos hpos (1 / (f : ℝ))) hf' hwin
    change (∑ I ∈ sf, 1 / (I.absNorm : ℝ)) ≤ _
    rw [Finset.sum_congr rfl he']
    refine (basePrime_weight_le hs' (fun n => (n : ℝ) ^ (-(f : ℝ)))
      (fun _ => by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_left hmain (by norm_num)).trans_eq ?_
    rw [← Real.rpow_mul hpos.le]
    have hff : (f : ℝ) ≠ 0 := by positivity
    have hex : 1 / (f : ℝ) * (-((f : ℝ) - 1)) = -(1 - 1 / (f : ℝ)) := by field_simp
    rw [hex]
    ring
  have h₂ := hh 2 (by decide)
  have h₃ := hh 3 (by decide)
  have h₄ := hh 4 (by decide)
  norm_num [Real.rpow_neg] at h₂ h₃ h₄
  have hpow : z ^ (-(2 / 3 : ℝ)) ≤ z ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hz (by norm_num)
  have hnonneg : 0 ≤ z ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hpos.le _
  have hpow' : z ^ (-(3 / 4 : ℝ)) ≤ z ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hz (by norm_num)
  change (∑ I ∈ s₂, 1 / (I.absNorm : ℝ)) + (∑ I ∈ s₃, 1 / (I.absNorm : ℝ)) +
    ∑ I ∈ s₄, 1 / (I.absNorm : ℝ) ≤ _
  norm_num [Real.rpow_neg] at hpow hpow' hnonneg ⊢
  linarith

theorem smallOrder_reciprocal_le {s : Finset (Ideal O)} (hs : PrimeFamily s)
    {z H : ℝ} (hz : 0 < z) (hH : 0 ≤ H) (hP : ∀ I ∈ s, z ≤ I.absNorm)
    (hord : ∀ I ∈ s, (orderOf (residueUnit I turn) : ℝ) ≤ H) :
    (∑ I ∈ s, 1 / (I.absNorm : ℝ)) ≤ 18 * H ^ 2 / z := by
  apply finite_reciprocal_le s (fun I => (I.absNorm : ℝ)) hz hP
  have hh : s ⊆ smallOrderPrimes ⌊H⌋₊ := by
    intro I hI
    exact mem_smallOrderPrimes (hs I hI).1 (hs I hI).2 (Nat.le_floor (hord I hI))
  have hc := (Finset.card_le_card hh).trans (smallOrderPrimes_card _)
  refine (by exact_mod_cast hc : (s.card : ℝ) ≤ 18 * (⌊H⌋₊ : ℝ) ^ 2).trans ?_
  have hf := Nat.floor_le hH
  gcongr

theorem smallOrder_tail {s : Finset (Ideal O)} (hs : PrimeFamily s)
    {z γ : ℝ} (hz : 0 < z) (hγ₀ : 0 < γ) (hγ : γ < 1 / 2)
    (hP : ∀ I ∈ s, z < I.absNorm)
    (hord : ∀ I ∈ s, (orderOf (residueUnit I turn) : ℝ) ≤ (I.absNorm : ℝ) ^ γ) :
    (∑ I ∈ s, 1 / (I.absNorm : ℝ)) ≤
      18 * (2 : ℝ) ^ (2 * γ) * z ^ (-(1 - 2 * γ)) / (1 - (2 : ℝ) ^ (-(1 - 2 * γ))) := by
  let C := 18 * (2 : ℝ) ^ (2 * γ)
  let p := 1 - 2 * γ
  have hp : 0 < p := by dsimp [p]; linarith
  have hsum := (summable_dyadic_rpow_neg hp hz).mul_left C
  refine (sum_dyadic_le_tsum s (fun I => (I.absNorm : ℝ)) (fun I => 1 / (I.absNorm : ℝ))
    hz hP hsum (fun j => mul_nonneg (by positivity) (dyadic_power_bound hz j)) ?_).trans_eq ?_
  · intro j
    let x := dyadicPoint z j
    let A := dyadicBand s (fun I => (I.absNorm : ℝ)) x
    have hx := dyadicPoint_pos hz j
    have hB (I : Ideal O) (hI : I ∈ A) : (orderOf (residueUnit I turn) : ℝ) ≤ (2 * x) ^ γ := by
      obtain ⟨hi, hlo, hhi⟩ := mem_dyadicBand.mp hI
      exact (hord I hi).trans (Real.rpow_le_rpow (hx.trans hlo).le hhi hγ₀.le)
    apply (smallOrder_reciprocal_le (s := A) (fun I hI => hs I (mem_dyadicBand.mp hI).1)
      hx (by positivity) (fun I hI => (mem_dyadicBand.mp hI).2.1.le) hB).trans_eq
    change 18 * ((2 * x) ^ γ) ^ (2 : ℕ) / x = C * x ^ (-p)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.mul_rpow (by norm_num) hx.le]
    push_cast
    have hpow : x ^ (2 * γ) / x = x ^ (-p) := by
      calc
        _ = x ^ (2 * γ) / x ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = x ^ (2 * γ - 1) := (Real.rpow_sub hx _ _).symm
        _ = _ := by dsimp [p]; congr 1; ring
    rw [show γ * 2 = 2 * γ by ring]
    calc
      _ = C * (x ^ (2 * γ) / x) := by unfold C; ring
      _ = _ := by rw [hpow]
  · rw [tsum_mul_left, tsum_dyadic_rpow_neg hp hz, mul_div_assoc]

end Quartic5.Orders

end
end

section

/-! Counting individual residue fibers in a box in the exponent lattice. -/

noncomputable section
open scoped Classical BigOperators

namespace Quartic5.Orders

open Quartic5.Field Quartic5.Fejer

private theorem interval_progression_card_le (S : Finset ℤ) (d B : ℕ) (a : ℤ)
    (hd : 0 < d) (hS : ∀ x ∈ S, a ≤ x ∧ x ≤ a + (B : ℤ))
    (hcong : ∀ x ∈ S, ∀ y ∈ S, (d : ℤ) ∣ x - y) :
    (S.card : ℝ) ≤ 1 + (B : ℝ) / (d : ℝ) := by
  by_cases hne : S.Nonempty
  · let m := S.min' hne
    have hm : m ∈ S := Finset.min'_mem _ _
    have hd' : 0 < (d : ℤ) := by exact_mod_cast hd
    let k (x : ℤ) : ℕ := ((x - m) / (d : ℤ)).toNat
    have hk (x : ℤ) (hx : x ∈ S) : (d : ℤ) * (k x : ℤ) = x - m := by
      have hmx : 0 ≤ x - m := sub_nonneg.mpr (Finset.min'_le _ _ hx)
      rw [Int.toNat_of_nonneg (Int.ediv_nonneg hmx hd'.le), mul_comm]
      exact Int.ediv_mul_cancel (hcong x hx m hm)
    have hmaps : (S : Set ℤ).MapsTo k (Finset.range (⌊(B : ℝ) / d⌋₊ + 1)) := by
      intro x hx
      have hxb : x - m ≤ (B : ℤ) := by
        linarith [(hS x hx).2, (hS m hm).1]
      rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
      apply Nat.le_floor
      rw [le_div_iff₀ (by exact_mod_cast hd : 0 < (d : ℝ)), mul_comm]
      exact_mod_cast (hk x hx).trans_le hxb
    have hinj : (S : Set ℤ).InjOn k := by
      intro x hx y hy he
      have hxy : x - m = y - m := by rw [← hk x hx, ← hk y hy, he]
      exact sub_left_injective hxy
    have hc := Finset.card_le_card_of_injOn k hmaps hinj
    rw [Finset.card_range] at hc
    exact (Nat.cast_le.mpr hc).trans (by
      rw [Nat.cast_add, Nat.cast_one, add_comm]
      exact add_le_add_right (Nat.floor_le (by positivity : (0 : ℝ) ≤ (B : ℝ) / d)) _)
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    positivity

theorem residueUnit_turn_dvd_coordinate_sub (I : Ideal O) (u v : Expo)
    (huv : residueUnit I u = residueUnit I v)
    (ha : u.toAdd.1 = v.toAdd.1) (hs : u.toAdd.2.2 = v.toAdd.2.2) :
    (orderOf (residueUnit I turn) : ℤ) ∣ u.toAdd.2.1 - v.toAdd.2.1 := by
  have hu : u = expo u.toAdd.1 u.toAdd.2.1 u.toAdd.2.2 := rfl
  have hv : v = expo v.toAdd.1 v.toAdd.2.1 v.toAdd.2.2 := rfl
  conv at huv =>
    lhs
    rw [hu, expo_decomp, map_mul, map_mul, map_zpow, map_zpow]
  conv at huv =>
    rhs
    rw [hv, expo_decomp, map_mul, map_mul, map_zpow, map_zpow]
  rw [ha, hs] at huv
  exact (orderOf_dvd_sub_iff_zpow_eq_zpow).mpr
    (mul_left_cancel (mul_right_cancel huv))

theorem unit_fiber_card_le (U : Finset Expo) (B : ℕ) (a₀ b₀ : ℤ)
    (hU : ∀ u ∈ U, (a₀ ≤ u.toAdd.1 ∧ u.toAdd.1 ≤ a₀ + (B : ℤ)) ∧
      (b₀ ≤ u.toAdd.2.1 ∧ u.toAdd.2.1 ≤ b₀ + (B : ℤ)))
    (I : Ideal O) (hI : I.IsPrime) (hI₀ : I ≠ ⊥)
    (z : O) (hz : z ∉ I) (γ : Oˣ) (b : O ⧸ I) :
    ((U.filter fun u => Ideal.Quotient.mk I (z * (γ : O) * (unitMap u : O)) = b).card : ℝ) ≤
    2 * ((B : ℝ) + 1) * (1 + (B : ℝ) / (orderOf (residueUnit I turn) : ℝ)) := by
  let _ : I.IsPrime := hI
  let _ := Ideal.finiteQuotientOfFreeOfNeBot I hI₀
  let S := U.filter fun u => Ideal.Quotient.mk I (z * (γ : O) * (unitMap u : O)) = b
  let g (u : Expo) : ℤ × ZMod 2 := (u.toAdd.1, u.toAdd.2.2)
  let d := orderOf (residueUnit I turn)
  have hd : 0 < d := orderOf_pos _
  let G := (Finset.Icc a₀ (a₀ + (B : ℤ))).product (Finset.univ : Finset (ZMod 2))
  have hG : (S : Set Expo).MapsTo g G := by
    intro u hu
    have hu' := (Finset.mem_filter.mp hu).1
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (hU u hu').1, Finset.mem_univ _⟩
  have hfiber (c : ℤ × ZMod 2) : ((S.filter fun u => g u = c).card : ℝ) ≤
      1 + (B : ℝ) / (d : ℝ) := by
    let V := S.filter fun u => g u = c
    let f (u : Expo) := u.toAdd.2.1
    have hcoords {u v : Expo} (hu : u ∈ V) (hv : v ∈ V) :
        u.toAdd.1 = v.toAdd.1 ∧ u.toAdd.2.2 = v.toAdd.2.2 := by
      have h := (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
      have ha : (g u).1 = (g v).1 := congrArg Prod.fst h
      have hs : (g u).2 = (g v).2 := congrArg Prod.snd h
      exact ⟨ha, hs⟩
    have hfinj : (V : Set Expo).InjOn f := by
      intro u hu v hv he
      obtain ⟨ha, hs⟩ := hcoords hu hv
      exact Multiplicative.toAdd.injective (Prod.ext ha (Prod.ext he hs))
    have hred {u v : Expo} (hu : u ∈ V) (hv : v ∈ V) :
        residueUnit I u = residueUnit I v := by
      have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.trans
        (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.symm
      simp only [map_mul] at h
      have hz' : Ideal.Quotient.mk I z ≠ 0 := mt (Ideal.Quotient.eq_zero_iff_mem).mp hz
      have hγ : Ideal.Quotient.mk I (γ : O) ≠ 0 := ((γ.isUnit).map _).ne_zero
      apply Units.ext
      simp only [residueUnit_val]
      exact mul_left_cancel₀ (mul_ne_zero hz' hγ) h
    change (V.card : ℝ) ≤ _
    rw [← Finset.card_image_of_injOn hfinj]
    apply interval_progression_card_le _ d B b₀ hd
    · intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      exact (hU u (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1).2
    · intro x hx y hy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact residueUnit_turn_dvd_coordinate_sub I u v (hred hu hv) (hcoords hu hv).1
        (hcoords hu hv).2
  have hGc : G.card = (B + 1) * 2 := by
    have hlen : a₀ + (B : ℤ) + 1 - a₀ = ((B + 1 : ℕ) : ℤ) := by push_cast; ring
    simp [G, Finset.card_product, Int.card_Icc, hlen, ZMod.card]
  change (S.card : ℝ) ≤ _
  rw [Finset.card_eq_sum_card_fiberwise hG, Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ G, (1 + (B : ℝ) / (d : ℝ)) := Finset.sum_le_sum fun c _ => hfiber c
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hGc]; push_cast; ring

end Quartic5.Orders

end
end
