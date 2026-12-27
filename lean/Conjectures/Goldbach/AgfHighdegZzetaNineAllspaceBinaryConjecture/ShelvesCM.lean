import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.ShutterCM
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.HaarCM
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.SignedBlocks

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from SignedBlocks in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


variable (Ω : Set NineCM.Triple)
section

/-!
Weighted level-set bounds in the moderate and large ranges.
-/

open Finset Filter Real
open Seven.Aux (fourthRoot)
open scoped Classical BigOperators
noncomputable section
namespace NineCM.Mid
open NineCM.Field Supply Edge

variable {T N : ℕ} [NeZero N] {b C η θ v L a D E X d e : ℝ} {z γ : Triple}
  {P U : Finset Triple}

lemma tail_le_zero (ha : 0 ≤ a) :
    tail N P U z a ≤
      region P (fun ξ : Freq N => ∃ χ ∈ ({0} : Finset (Freq N)), a/2 ≤ |symbol z U (ξ-χ)|) := by
  unfold tail region
  refine expect_le_expect fun ξ _ => ?_
  simp only [mem_singleton,exists_eq_left,sub_zero]
  split_ifs with h₁ h₂ <;> first | exact le_rfl | positivity | linarith

lemma shelf_bound (h : Transfer Ω N T L D E X z γ U) (hh : Height L v (shelf L v) E)
    (hh' : Seven.chance (fun ξ : Freq N => 1/16*v/L ≤ |symbol z U ξ|) ≤
      exp (-((2*D+60)*10000000) * (log L)^2 * v * (log v)^2)) :
    v/L * tail N (pruned Ω T) (Piece.shift γ U) z (v/L) ≤ X * mass T/(log v)^2 := by
  have hL := hh.positive
  have hv := hh.vpos
  have ht := hh.log_one
  have he := hh.vlog
  have hs := hh.start_pos
  have hhaar : Haar N L v (shelf L v) D z U := by
    unfold Haar
    rw [show v/(16*L) = 1/16*v/L by ring]
    exact hh'.trans_eq (by unfold shelf start; congr 1; ring)
  have hW : (({0}:Finset (Freq N)).card:ℝ) ≤ exp (widthBound L v) := by
    rw [card_singleton,Nat.cast_one]
    exact one_le_exp (by unfold widthBound; positivity)
  refine (mul_le_mul_of_nonneg_left
    ((tail_le_zero (by positivity)).trans (h v _ hh hhaar _ hW)) (by positivity)).trans_eq ?_
  unfold shelf
  field_simp

lemma tower_bound (h : Transfer Ω N T L D E X z γ U)
    (hh : Height L (a*L) (tower L a e) E) (hw : (log L)^2 ≤ widthBound L (a*L))
    (he : 0 < e) (ha : 0 < a) (hd : (2*D+60)*e ≤ d)
    (hh' : Seven.chance (fun ξ : Freq N => 1/16*a ≤ |symbol z U ξ|) ≤ exp (-d*sqrt a*L)) :
    WaveWide N (pruned Ω T) (Piece.shift γ U) z a ((log L)^2)
      (X*10000000/e*(log L)^2/sqrt a*mass T) := by
  have hL := hh.positive
  have hhaar : Haar N L (a*L) (tower L a e) D z U := by
    unfold Haar
    rw [show a*L/(16*L) = 1/16*a by field_simp]
    apply hh'.trans
    apply exp_le_exp.mpr
    rw [tower,neg_mul,neg_mul,neg_mul,neg_le_neg_iff,← mul_assoc,← mul_assoc]
    gcongr
  intro W hW
  have hi := h _ _ hh hhaar W (hW.trans (exp_le_exp.mpr hw))
  rw [mul_div_cancel_right₀ _ hL.ne'] at hi
  refine hi.trans_eq ?_
  unfold start tower
  field_simp

def Shelves (N : ℕ) [NeZero N] (T : ℕ) (z : Triple) (Y : Finset Triple) (X : ℝ) :=
  ∀ v : ℝ, (log (log T))^3 ≤ v → v ≤ log T/(log (log T))^400 →
    v/log T * tail N (pruned Ω T) Y z (v/log T) ≤ X * mass T / (log v)^2

def Towers (N : ℕ) [NeZero N] (T : ℕ) (z : Triple) (Y : Finset Triple) (X : ℝ) :=
  ∀ a : ℝ, 1/(log (log T))^400/10 ≤ a → a ≤ 1 →
    a * tail N (pruned Ω T) Y z a ≤ X * mass T * fourthRoot a


theorem levels_late (hb : 0 < b) (hc : 0 < C) (hθ : 0 < θ) (hs : θ ≤ 1/10000000)
    (he : θ ≤ η/10) (hz : z ≠ 0) :
    ∃ X Y : ℝ, 0 < X ∧ 0 < Y ∧ ∀ᶠ T : ℕ in atTop,
      ∀ {t : ℝ} {q : ℕ} {γ : Triple} {U : Finset Triple}, Piece t b C η θ z T q γ U →
      ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], T.factorial ∣ N →
      Shelves Ω N T z (Piece.shift γ U) X ∧ Towers Ω N T z (Piece.shift γ U) Y := by
  obtain ⟨D,E,X,hD,hE,hX,h⟩ := transfer_late Ω hb C hθ hs he
  obtain ⟨d,hd,hhaar⟩ := BandHaar.haar_tails b (1/16) ((2*D+60)*10000000)
    hb (by norm_num) (by positivity)
  let e := min (3/1000000) (d/(2*D+60))
  have he' : 0 < e := by unfold e; positivity
  have hd' : (2*D+60)*e ≤ d :=
    (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  obtain ⟨Y,hY,hy⟩ := pre_piece_late Ω hb hc (by linarith : 0 < η) hz
    (by positivity : 0 < X*10000000/e)
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨X,Y,hX,hY,?_⟩
  filter_upwards [h,hy,ht.eventually hhaar,ht.eventually (shelf_height_late E),
    ht.eventually (tower_height_late E hE he' (min_le_left _ _)),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1)]
    with T hT hy' hhaar' hh hw hL t q γ U hp
  filter_upwards [eventually_gt_atTop (6*T),hhaar' hp.window hp.scale hp.q_le hp.lower hz]
    with N hN hr inst hn
  change 1 ≤ log (log T) at hL
  have htr := hT hz hp hN hn
  obtain ⟨hm,hw'⟩ := hr
  refine ⟨fun v hv h₁ => shelf_bound Ω htr (hh v hv h₁) (hm v hv h₁),?_⟩
  intro a ha h₁
  obtain ⟨hh',h₀⟩ := hw a ha h₁
  exact hy' hp hN hn a ha h₁ (tower_bound Ω htr hh' h₀ he'
    (lt_of_lt_of_le (by positivity) ha) hd' (hw' a ha h₁))

end NineCM.Mid

end
end

section

/-!
Summation of weighted tails. The lower sum telescopes against 1/log v.
The upper sum uses the fourth-root summation inequality of Seven.
-/

open Finset Filter Real
open Seven.Aux (fourthRoot bridge_sequence)
open scoped Classical BigOperators
noncomputable section
namespace NineCM.Mid
open NineCM.Field Supply Edge

variable {N T : ℕ} [NeZero N] {P U : Finset Triple} {z : Triple}
  {u v a d p B r X Y : ℝ}

lemma tail_nonneg : 0 ≤ tail N P U z a :=
  expect_nonneg fun _ _ => by split <;> positivity

lemma slice_zero (h : r ≤ a) : slice N P U z a r = 0 := by
  have hh (x : ℝ) : ¬ (a ≤ x ∧ x < r) := fun hx => (not_lt.mpr (h.trans hx.1)) hx.2
  simp [slice,hh]

lemma slice_split :
    slice N P U z a r ≤ slice N P U z a d + slice N P U z d r := by
  unfold slice
  rw [← expect_add_distrib]
  refine expect_le_expect fun ξ _ => ?_
  split_ifs with h h₁ h₂
  all_goals try first | exact le_add_of_nonneg_left (by positivity)
                      | exact le_add_of_nonneg_right (by positivity)
                      | positivity
  rename_i h₂
  exact False.elim ((lt_or_ge |symbol z U ξ| d).elim (fun h' => h₁ ⟨h.1,h'⟩)
    fun h' => h₂ ⟨h',h.2⟩)

lemma slice_step (hu : 0 ≤ u) (hv : v ≤ 2*u) :
    slice N P U z u r ≤ slice N P U z v r + 2*(u*tail N P U z u) := by
  unfold slice tail region
  rw [← mul_assoc,mul_expect,← expect_add_distrib]
  refine expect_le_expect fun ξ _ => ?_
  split_ifs with h h₁ h₂
  all_goals try first | exact le_add_of_nonneg_right (by positivity)
                      | positivity
  swap
  · rename_i h₂
    exact False.elim (h₂ h.1)
  rw [zero_add]
  exact mul_le_mul_of_nonneg_right
    ((lt_of_not_ge fun hx => h₁ ⟨hx,h.2⟩).le.trans hv) (sq_nonneg _)

lemma log_gain (hd : 0 < d) (hl : 1 ≤ log d) (hB : 0 ≤ B) :
    8*B/log (2*d) + 2*B/(log d)^2 ≤ 8*B/log d := by
  have h₁ : (1:ℝ)/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
    rw [log_inv] at h
    linarith only [h]
  have h₂ : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have he : log 2 + log d ≤ 4 * (log 2 * log d) := by
    nlinarith only [h₁,h₂,hl]
  have h₃ : 0 < log 2 := by linarith only [h₁]
  rw [log_mul (by norm_num) hd.ne']
  field_simp
  linarith only [mul_le_mul_of_nonneg_left he hB]

lemma shelf_sequence (f : ℝ → ℝ) (hd : 0 < d) (hl : 1 ≤ log d) (hB : 0 ≤ B)
    (hm : ∀ u, d ≤ u → u ≤ p → f u ≤ f (2*u) + 2*B/(log u)^2)
    (he : ∀ u, p ≤ u → f u ≤ 0) (n : ℕ) (hn : p ≤ d*2^n) :
    f d ≤ 8*B/log d := by
  induction n generalizing d with
  | zero =>
    rw [pow_zero,mul_one] at hn
    exact (he d hn).trans (by positivity)
  | succ n ih =>
    rcases le_total p d with h|h
    · exact (he d h).trans (by positivity)
    have hu : d ≤ 2*d := by linarith only [hd]
    have hi := ih (d:=2*d) (by positivity) (hl.trans (log_le_log hd hu))
      (fun u hu' => hm u (hu.trans hu')) (hn.trans_eq (by rw [pow_succ]; ring))
    exact (hm d le_rfl h).trans ((add_le_add hi le_rfl).trans (log_gain hd hl hB))

lemma reach_bound (hd : 0 < d) (p : ℝ) : ∃ n : ℕ, p ≤ d*2^n := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (p/d) (by norm_num : (1:ℝ)<2)
  exact ⟨n,((div_lt_iff₀' hd).mp hn).le⟩

lemma shelf_slice (h : Shelves Ω N T z U X) (hX : 0 < X) (hL : 1 ≤ log T)
    (ht : 3 ≤ log (log T)) :
    slice N (pruned Ω T) U z ((log (log T))^3/log T) (1/(log (log T))^400) ≤
      8 * (X * mass T) / log ((log (log T))^3) := by
  let t := log (log T)
  let p := log T / t^400
  have hl := zero_lt_one.trans_le hL
  have hm := mass_pos hL
  have ht' : 1 ≤ t := by unfold t; linarith only [ht]
  have hd : 0 < t^3 := by positivity
  have hh : 1 ≤ log (t^3) := (le_log_iff_exp_le hd).mpr
    (exp_one_lt_three.le.trans (ht.trans (le_self_pow₀ ht' (by decide))))
  obtain ⟨n,hc⟩ := reach_bound hd p
  refine shelf_sequence (fun u => slice N (pruned Ω T) U z (u/log T) (1/t^400))
    hd hh (by positivity) ?_ ?_ n hc
  · intro u hu hp
    have hu' := hd.trans_le hu
    have he := slice_step (N:=N) (P:=pruned Ω T) (U:=U) (z:=z) (r:=1/t^400)
      (div_pos hu' hl).le (v:=2*u/log T) (le_of_eq (by ring))
    refine he.trans (add_le_add le_rfl ?_)
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h u hu hp) (by norm_num)
  intro u hu
  apply le_of_eq
  apply slice_zero
  exact (le_div_iff₀ hl).mpr ((le_of_eq (by unfold p; ring : 1/t^400*log T = p)).trans hu)

lemma tower_slice (h : Towers Ω N T z U Y) (hY : 0 < Y) (hL : 1 ≤ log T)
    (hd' : 0 < d) (hp : 1/(log (log T))^400/10 ≤ d) (hd : d ≤ r) (hr : r ≤ 1) :
    slice N (pruned Ω T) U z d r ≤
      8640 * (Y * mass T) * fourthRoot r := by
  have hb : 0 ≤ Y * mass T := mul_nonneg hY.le (mass_pos hL).le
  obtain ⟨n,hc⟩ := reach_bound hd' r
  refine (bridge_sequence (fun u => slice N (pruned Ω T) U z u r) hd'.le hb
    ?_ hd n hc).trans ?_
  · intro u v hu huv hv hv'
    refine (slice_step (hd'.le.trans hu) hv').trans (add_le_add le_rfl ?_)
    have hh := h u (hp.trans hu)
      ((huv.trans hv).trans hr)
    exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hb (sqrt_nonneg _)))
  rw [slice_zero le_rfl]
  linarith only [mul_nonneg hb (show 0 ≤ fourthRoot d from sqrt_nonneg _)]

lemma tower_tail (h : Towers Ω N T z U Y) (ht : 1 ≤ log (log T))
    (hr : 0 < r) (hd : 1/(log (log T))^400 ≤ r) (hr' : r ≤ 1) :
    tail N (pruned Ω T) U z r ≤ (Y * fourthRoot r / r) * mass T := by
  apply (mul_le_mul_iff_right₀ hr).mp
  exact (h r ((div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 10)).trans hd)
    hr').trans_eq (by field_simp)

end NineCM.Mid

end
end

section

/-!
The middle part of the spectral sum and the bare tail above its upper endpoint.
-/

open Finset Filter Real
open Seven.Aux (fourthRoot fourthRoot_mono)
open scoped Classical BigOperators
noncomputable section
namespace NineCM.Mid
open NineCM.Field Supply Edge

variable {N T : ℕ} [NeZero N] {U : Finset Triple} {z : Triple}
  {b C η θ r X Y ε : ℝ}

lemma small_end (hY : 0 < Y) (hε : 0 < ε) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1/2 ∧
      ∀ r : ℝ, r ≤ r₀ → 8640 * Y * fourthRoot r ≤ ε/2 := by
  let u := ε/2/(8640*Y)
  have hu : 0 < u := by unfold u; positivity
  refine ⟨min (1/2) (u^4),by positivity,min_le_left _ _,?_⟩
  intro r hr
  have he : fourthRoot (u^4) = u := by
    rw [fourthRoot,show 4=2*2 by rfl,pow_mul,sqrt_sq (by positivity),sqrt_sq hu.le]
  exact (le_div_iff₀' (by positivity)).mp
    ((fourthRoot_mono (hr.trans (min_le_right _ _))).trans_eq he)

lemma end_late (X : ℝ) (hε : 0 < ε) (hr : 0 < r) :
    ∀ᶠ T : ℕ in atTop, 1 ≤ log T ∧ 3 ≤ log (log T) ∧
      1/(log (log T))^400 ≤ r ∧ 8*X / log ((log (log T))^3) ≤ ε/2 := by
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht := tendsto_log_atTop.comp hl
  have hx := tendsto_log_atTop.comp ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp ht)
  filter_upwards [hl.eventually (eventually_ge_atTop 1),ht.eventually (eventually_ge_atTop 3),
    ht.eventually (eventually_ge_atTop (1/r)),hx.eventually (eventually_ge_atTop (8*X/(ε/2))),
    hx.eventually (eventually_gt_atTop 0)] with T hL hT hv hu hp
  change 3 ≤ log (log T) at hT
  change 1/r ≤ log (log T) at hv
  change 0 < log ((log (log T))^3) at hp
  refine ⟨hL,hT,?_,(div_le_iff₀ hp).mpr ((div_le_iff₀' (by positivity)).mp hu)⟩
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact (div_le_iff₀ hr).mp (hv.trans (le_self_pow₀ (by linarith only [hT]) (by decide)))

lemma middle_slice (hX : 0 < X) (hY : 0 < Y) (hL : 1 ≤ log T)
    (ht : 3 ≤ log (log T)) (hd : 1/(log (log T))^400 ≤ r) (hr : r ≤ 1)
    (hx : 8*X / log ((log (log T))^3) ≤ ε/2) (hy : 8640 * Y * fourthRoot r ≤ ε/2)
    (h : Shelves Ω N T z U X) (g : Towers Ω N T z U Y) :
    slice N (pruned Ω T) U z ((log (log T))^3/log T) r ≤ ε * mass T := by
  have hm := mass_pos hL
  have he := tower_slice Ω (d:=1/(log (log T))^400) g hY hL (by positivity)
    (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 10)) hd hr
  refine (slice_split.trans (add_le_add (shelf_slice Ω h hX hL ht) he)).trans ?_
  calc
    _ = (8*X/log ((log (log T))^3) + 8640*Y*fourthRoot r) * mass T := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hx,hy]) hm.le

theorem middle (hb : 0 < b) (hc : 0 < C) (hθ : 0 < θ) (hs : θ ≤ 1/10000000)
    (he : θ ≤ η/10) (hz : z ≠ 0) : Estimate Ω b C η θ z := by
  obtain ⟨X,Y,hX,hY,h⟩ := levels_late Ω hb hc hθ hs he hz
  intro ε hε
  obtain ⟨r₀,hr₀,hr₁,hr₂⟩ := small_end hY hε
  refine ⟨r₀,hr₀,hr₁,?_⟩
  intro r hr hr'
  have hr₃ : r ≤ 1 := by linarith only [hr',hr₁]
  refine ⟨Y * fourthRoot r / r,by unfold fourthRoot; positivity,?_⟩
  filter_upwards [h,end_late X hε hr] with T hT hs t q γ U hp
  obtain ⟨hL,ht,hd,hx⟩ := hs
  filter_upwards [hT hp] with N hn inst hN
  obtain ⟨ha,hw⟩ := hn hN
  exact ⟨middle_slice Ω hX hY hL ht hd hr₃ hx (hr₂ r hr') ha hw,
    tower_tail Ω hw (by linarith only [ht]) hr hd hr₃⟩

end NineCM.Mid

end
end
section

/-!
Signed low-frequency input, in the scale of one prime.
-/

open Finset Filter Real
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace NineCM.Blend

open Supply Edge

def LowResult (t b C η θ : ℝ) (z : Triple) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop, ∀ {q : ℕ} {γ : Triple} {U : Finset Triple},
    Piece t b C η θ z T q γ U →
    ∀ (N : ℕ) [NeZero N], 6*T < N → T.factorial ∣ N →
    |𝔼 ξ : Freq N,
      Cubic81.Small.clip ((log (log T))^3) (log T * symbol z (Piece.shift γ U) ξ) *
        ‖wave (pruned Ω T) ξ‖^2| ≤ ε * (volume T / log T)

end NineCM.Blend

end
end
