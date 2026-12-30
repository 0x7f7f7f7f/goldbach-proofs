import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Global
import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Costs
import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Parameters
import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Primes
import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Upper
import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Below

open Finset S24
open scoped Classical
noncomputable section
namespace HalfSun

open Filter

/-!
We use the positive lower term and the residue charts of the earlier
Sun24ExceptionalSet11Part16 proof by allezgavin. On a smaller box,
simultaneous prime dilations preserve the chart. Compare their total
against the Fourier bound: on small moduli we interpolate the cost of a
single dilation sum from a long product, on large moduli we use separation.
-/

private lemma impossible {X W C : ℝ} (hx : 0 < X) (hw : 100 ≤ W) (hc : C ≤ W) :
    ¬ X / W^4 ≤ C * (X / W^8) := by
  have h : 0 < W := by linarith
  have ht : W < W^4 := by
    simpa using pow_lt_pow_right₀ (show 1 < W by linarith) (show 1 < (4:ℕ) by decide)
  apply not_le.mpr
  rw [←mul_div_assoc,div_lt_div_iff₀ (by positivity) (by positivity)]
  calc
    _ < W^4 * X * W^4 := by gcongr; exact hc.trans_lt ht
    _ = _ := by ring

theorem thin : Thin := by
  intro δ hδ
  obtain ⟨t,η,ht,hη,hs⟩ := parameters δ hδ
  refine ⟨η,hη,?_⟩
  intro L hl hL
  obtain ⟨R₀,hr₀⟩ := primes L hl η hη
  obtain ⟨C,_,hC⟩ := below η hη
  obtain ⟨K,_,hK⟩ := charge
  have tend : Tendsto (fun P : ℕ => (P:ℝ)^η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [costs t η hη, hs (max R₀ (2*L)), eventually_ge_atTop 1,
    tend.eventually (eventually_ge_atTop C), tend.eventually (eventually_ge_atTop K),
    tend.eventually (eventually_ge_atTop ((2*(L:ℝ))^2))] with P b pp hp hc hk hsize
  obtain ⟨R,Y,D,s,hr,hy,hδ'⟩ := pp
  intro x y r hr1 hr4
  let W := (P:ℝ)^η
  let E := leaf P L (1/W^2) (x,y,r)
  change (E.card:ℝ) ≤ _
  by_contra! he
  have hp' : (0:ℝ) < P := by exact_mod_cast hp
  have hr' : (0:ℝ) < R := by exact_mod_cast s.rp
  have hy' : (0:ℝ) < Y := by exact_mod_cast s.yp
  have hw : 0 < W := by unfold W; positivity
  have hcE : (P:ℝ)^2*(R:ℝ)^20 ≤ E.card := by
    refine (mul_le_mul_of_nonneg_left hδ' (sq_nonneg _)).trans ?_
    rw [Real.rpow_add hp',Real.rpow_two] at he
    exact he.le
  have hv (n : ℕ) (hn : n ∈ E) : slab P n ∧ Across P L n x y r (1/W^2) :=
    ⟨in_band hn, (mem_filter.mp hn).2⟩
  have hE : E ⊆ Icc 1 (top P) := by
    intro n hn
    exact (mem_filter.mp (mem_filter.mp (mem_filter.mp hn).1).1).1
  obtain ⟨S,i,j,hS,hpr,hcard,hzoom⟩ := hr₀ R (le_trans (le_max_left ..) hr) x y
  have hRY : R*Y ≤ P := le_trans (Nat.mul_le_mul_right _
    (by simpa using Nat.pow_le_pow_right s.rp (by decide : 1 ≤ 2))) s.fit
  have hS' : (R:ℝ)/W ≤ S.card := by
    refine le_trans ?_ hcard
    exact div_le_div_of_nonneg_left hr'.le (by positivity)
      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr s.ru) hη.le)
  have lb := hC t P R Y D L x y r i j W S E b s ht hp hl hL hr1 hr4 rfl hc hsize
    ((le_max_right ..).trans hy) hS hpr hS' (fun u hu => hzoom u hu Y P hRY) hv
  have hu := hK P L r S (rect L i j Y Y) E (E.card * (Y:ℝ)^2 * R / W^8)
    hp hr1 hr4 (fun u hu => (hpr u hu).pos) (fun n hn => (hv n hn).1) (by positivity)
    (upper b s ht hp hl hL i j S hS E hE hcE)
  have hep : (0:ℝ) < E.card := lt_of_lt_of_le (by positivity) hcE
  exact impossible (by positivity) b.big hk (lb.trans hu)
