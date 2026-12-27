import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.WaveCM
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.BandsReal

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from BandsReal in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

section
/-!
## Lifted logarithmic strips for a real cubic unit pool

Split the finite pool into eight sectors so that the absolute value at
each place is linear within a sector. This allows the short-relation and
strip bounds of @zhengjieji, Seven Parts 002 and 018 (108bb05fa,
Apache-2.0), to be used at each of two places.
-/

open Finset Filter
open Real (exp log sqrt exp_pos exp_le_exp exp_neg exp_log)
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace NineCM.BandHaar

open Cubic81.Word Edge

open Seven (shortWindow shortPreserves)

lemma eventually_inj (s : Set Triple) (hs : s.Finite) :
    ∀ᶠ N : ℕ in atTop, Set.InjOn (reduce N) s := by
  suffices ∀ᶠ N : ℕ in atTop, ∀ x ∈ s, ∀ y ∈ s, ‖x-y‖ < (N:ℝ) by
    filter_upwards [this] with N hn x hx y hy he
    exact sub_eq_zero.mp (small_eq_zero (hn x hx y hy) (by rw [map_sub, he, sub_self]))
  exact hs.eventually_all.mpr fun x _ =>
    hs.eventually_all.mpr fun y _ => tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop ‖x-y‖)

lemma eventually_lift {α : Type} (S : Finset α) (f : α → Triple) (D : ℕ) :
    ∀ᶠ N : ℕ in atTop, Set.InjOn (reduce N) (shortWindow S f D) :=
  eventually_inj _ (Seven.shortWindow_finite S f D)

abbrev Sign := Fin 3 → Bool

def coefficient (e : Bool) : ℝ := if e then 1 else -1

def signs (r : ℝ) (v : Triple) : Sign := fun i => decide (0 ≤ Cubic81.realPlaces r i v.1)

lemma sign_mul (r : ℝ) (v : Triple) (i : Fin 3) :
    coefficient (signs r v i) * Cubic81.realPlaces r i v.1 = |Cubic81.realPlaces r i v.1| := by
  by_cases h : 0 ≤ Cubic81.realPlaces r i v.1
  · simp [signs, coefficient,h, abs_of_nonneg h]
  simp [signs, coefficient,h, abs_of_neg (lt_of_not_ge h)]

variable {U : Finset Triple} {r L h : ℝ} {q N D : ℕ} {z : Triple} {e : Sign}

def sector (U : Finset Triple) (r : ℝ) (e : Sign) : Finset ↥U :=
  univ.filter fun a => signs r a.val = e

def logCoord (U : Finset Triple) (r : ℝ) (i : Fin 3) (x : ↥U) := logAt r i x.val.1

def freq (U : Finset Triple) (z : Triple) (x : ↥U) := prod x.val z

def phase (U : Finset Triple) (z : Triple) (N : ℕ) (x : ↥U) := reduce N (freq U z x)

abbrev WindowOn (U : Finset Triple) (r : ℝ) (q : ℕ) :=
  Window r q (fun i : ↥U => i.val.1)

lemma signed_place (w : WindowOn U r q) (i : Fin 3) {x : ↥U} (hx : x ∈ sector U r e) :
    exp (logCoord U r i x) = coefficient (e i) * Cubic81.realPlaces r i x.val.1 := by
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
  let f : Triple →+ Triple := { toFun := fun u => prod u z
                                map_zero' := by rw [prod_comm];exact Field.ofTriple_inj (by rw [Field.ofTriple_mul,map_zero,mul_zero])
                                map_add' := by intro x y; rw [prod_comm,prod_add,prod_comm z,prod_comm z] }
  have ht (s : Multiset ↥U) :
      (s.map (freq U z)).sum = f (s.map (fun x => x.val)).sum := by
    rw [map_multiset_sum, Multiset.map_map]; rfl
  rw [ht,ht] at he₀
  have hval : (p.map (fun x => x.val)).sum = (n.map (fun x => x.val)).sum :=
    Mid.prod_injective hz he₀
  have hv := congrArg ((Cubic81.realPlaces r i).comp (AddMonoidHom.fst Cubic81.Triple Cubic81.Triple)) hval
  rw [map_multiset_sum, map_multiset_sum, Multiset.map_map,Multiset.map_map] at hv
  change (p.map (fun x => Cubic81.realPlaces r i x.val.1)).sum =
    (n.map (fun x => Cubic81.realPlaces r i x.val.1)).sum at hv
  have hl (s : Multiset ↥U) (hs : ∀ x ∈ s, x ∈ sector U r e) :
      (s.map (fun x => exp (logCoord U r i x))).sum =
        coefficient (e i) * (s.map (fun x => Cubic81.realPlaces r i x.val.1)).sum := by
    rw [← Multiset.sum_map_mul_left, Multiset.map_congr (s := s) rfl
      (fun x hx => signed_place w i (hs x hx))]
  rw [hl p hp,hl n hn',hv]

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
  exact hne (w.inj (place_inj w.root i (mul_left_cancel₀ hc he')))

def cells (a h : ℝ) := Icc ⌊a⌋ ⌊a+h⌋

lemma cell_count (a : ℝ) (hh : 1 ≤ h) : ((cells a h).card : ℝ) ≤ 3*h := by
  have hle := Int.floor_mono (show a ≤ a + h by linarith)
  rw [cells, Int.card_Icc, ← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.floor_le (a+h), Int.lt_floor_add_one a]

lemma in_cells {a : ℝ} {i : Fin 3} {x : ↥U} (hx : logCoord U r i x ∈ Set.Icc a (a+h)) :
    Cubic81.Word.bin r (fun y : ↥U => y.val.1) i x ∈ cells a h :=
  mem_Icc.mpr ⟨Int.floor_mono hx.1, Int.floor_mono hx.2⟩

lemma strip_card (w : WindowOn U r q) (hL : 1 ≤ L) (hq : (q:ℝ) ≤ 20*L)
    (hh : 1 ≤ h) (i : Fin 3) (T : Finset ↥U) (a : ℝ)
    (ht : ∀ x ∈ T, logCoord U r i x ∈ Set.Icc a (a+h)) :
    (T.card:ℝ) ≤ 200000*h*L := by
  obtain ⟨j,hj⟩ := (show ∀ i : Fin 3, ∃ j, i ≠ j by decide) i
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

end NineCM.BandHaar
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
namespace NineCM.BandHaar

open Cubic81.Word Edge
open Seven (chance)
open Seven.Aux.Strip (Axis slots label row wave)

variable {U : Finset Triple} {r L h : ℝ} {q N D : ℕ} {z : Triple} {e : Sign}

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

lemma sector_bound [NeZero N] (U : Finset Triple) (r : ℝ) (z : Triple) (χ : Freq N) :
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

end NineCM.BandHaar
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
namespace NineCM.BandHaar

open Cubic81.Word Edge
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

variable {U : Finset Triple} {r b c : ℝ} {q N D : ℕ} {z : Triple} {e : Sign}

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

end NineCM.BandHaar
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
namespace NineCM.BandHaar

open Cubic81.Word Edge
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

variable {U : Finset Triple} {r L h F D : ℝ} {q N D₀ k : ℕ} {z : Triple} {e : Sign}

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

end NineCM.BandHaar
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
namespace NineCM.BandHaar

open Cubic81.Word Edge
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
end NineCM.BandHaar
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
namespace NineCM.BandHaar

open Cubic81.Word Edge
open Seven (chance shortWindow bandBudget)
open Seven.Aux.Strip (wave)

variable {L v t C A b c : ℝ} {k : ℕ}
variable {U : Finset Triple} {r : ℝ} {q N D₀ : ℕ} {z : Triple} {e : Sign}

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
      ∀ {r : ℝ} {q : ℕ} {U : Finset Triple} {z : Triple},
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

end NineCM.BandHaar
end
end

end
