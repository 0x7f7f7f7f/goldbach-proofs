import Conjectures.Bsd.ClosureErFoundW28Reserve.G2D1_04_BalletV6Perform
import Conjectures.Bsd.ClosureErFoundW28Reserve.G2D1_03_BalletV6Line

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

noncomputable section

-- Source module: BalletV6Energy
/- The concrete test uses a zero-height bundle and pays a strictly positive
   squared-distance cost for both moving coordinates. -/
namespace Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6.Line
open ErUpperMegaA.NSA ErUpperMegaA.Growth ErUpperMegaA.Square PatchUpperBalletAirV4.BalletV4

variable {G : Scale} (κ : ErUpperMegaA.HX.Sig G)

def curve : CurveV4 G κ κ where
  RoofH := G
  RoofH_pos := by
    unfold Scale.v
    split
    · norm_num
    · exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  pays := κ.Idx
  Bundle U _ := U.Flag → ℝ
  bundleHeight b X := (G.ofReal (b X)) ^ 2
  bundlePair b X := Real.sqrt (b X.1 ^ 2 + b X.2 ^ 2)
  bundleD := fun {V _} _ S => V.subDim S
  bundleD_bot := fun {V _} _ => V.subDim_bot
  bundleHeight_nonneg := fun b f => sq_nonneg (G.ofReal (b f))
  bundleSpec := fun {V _} _ _ _ S n => V.subDim S = n
  bundleRefund := fun {V _} _ _ _ X Y => V.subDelta X Y
  graded := ∀ x : ℝ, 0 ≤ x ^ 2
  compact := IsCompact (Set.Icc (-1 : ℝ) 1)

abbrev bundle : (curve κ).Bundle (space κ) (fun _ => space κ) := fun _ => 0

theorem quota : (play κ).Quota (bundle κ) 2 := by
  have pay : (0 : HReal) ≤ std (2 * premiumV4 strip design) :=
    std_le (mul_nonneg (by norm_num) (premium_pos design strip).le)
  have free : ((G.ofReal 0) ^ 2).val / (PatchUpperBalletAirV4.NSA.resV4 G 1).val = 0 := by
    change (0 : HReal) ^ 2 / _ = 0
    simp
  constructor
  · intro j _ _
    refine ⟨_, gate_zero κ j, ?_⟩
    change ((G.ofReal (Real.sqrt ((0 : ℝ) ^ 2 + 0 ^ 2))) ^ 2).val /
      (PatchUpperBalletAirV4.NSA.resV4 G 1).val ≤ _
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_zero]
    exact free.le.trans pay
  · intro _ _ _; exact free.le.trans pay
  · intro _ _ _ _; exact free.le.trans pay

def energy (X : ℝ × ℝ) := X.1 ^ 2 + X.2 ^ 2

theorem price (r : RunIdxV4 design) (X : ℝ × ℝ) :
    pairPrice (play κ) (bundle κ) 2 r X = std (energy X) := by
  have single (x : ℝ) : costV4 (bundle κ) 1 2 x (0 : ℝ) = std (x ^ 2) := by
    change (0 : HReal) ^ 2 / (PatchUpperBalletAirV4.NSA.resV4 G 1).val +
      std (2 / 2 : ℝ) * (std |x - 0|) ^ 2 = std (x ^ 2)
    have powstd (y : ℝ) : (std y : HReal) ^ 2 = std (y ^ 2) :=
      (map_pow Scale.stdRingHom y 2).symm
    rw [zero_pow (by decide : 2 ≠ 0), zero_div, zero_add, sub_zero,
      show (2 : ℝ) / 2 = 1 by norm_num, show (std (1 : ℝ) : HReal) = 1 from rfl,
      one_mul, powstd, sq_abs]
  have ante : (play κ).ante (some r) = (0 : ℝ) := zero_add (0 : ℝ)
  have cmp (i : ℕ) : compareAt (play κ) i = (0 : ℝ) := zero_add (0 : ℝ)
  unfold pairPrice energy
  erw [ante, cmp, single, single, std_add]

theorem price_iff (r : RunIdxV4 design) (X Y : ℝ × ℝ) (c : ℝ) :
    pairPrice (play κ) (bundle κ) 2 r X - pairPrice (play κ) (bundle κ) 2 r Y ≤ std c ↔
      energy X - energy Y ≤ c := by
  erw [price, price, ← show (std (energy X - energy Y) : HReal) = std (energy X) - std (energy Y)
    from map_sub Scale.stdRingHom _ _]
  exact std_iff

theorem closed (r : RunIdxV4 design) : ClosedBall (space κ) (pairPrice (play κ) (bundle κ) 2 r) := by
  intro O D b c h
  change ℝ × ℝ at O D
  let A := {X : ℝ × ℝ | (|X.1-O.1| ≤ b ∧ |X.2-O.2| ≤ b) ∧ energy X - energy O ≤ c}
  have cl : IsClosed A := by
    unfold A energy
    simp only [Set.ofPred_and]
    exact IsClosed.inter (IsClosed.inter (isClosed_le (by fun_prop) continuous_const)
      (isClosed_le (by fun_prop) continuous_const)) (isClosed_le (by fun_prop) continuous_const)
  have mem : D ∈ closure A := by
    rw [Metric.mem_closure_iff]
    intro e he
    obtain ⟨X, move, cost, sp⟩ := h (e / 2) (half_pos he)
    change ℝ × ℝ at X
    refine ⟨X, ⟨(pair_jog κ).mp move, (price_iff κ r X O c).mp cost⟩, ?_⟩
    change (std |X.1-D.1| : HReal) + std |X.2-D.2| ≤ std (e/2) at sp
    rw [← std_add, std_iff] at sp
    rw [dist_comm, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
    constructor <;> linarith [abs_nonneg (X.1-D.1), abs_nonneg (X.2-D.2)]
  rw [cl.closure_eq] at mem
  exact ⟨D, (pair_jog κ).mpr mem.1, (price_iff κ r D O c).mpr mem.2,
    near_self κ _, near_self κ _⟩

theorem mid_energy (X Y : ℝ × ℝ) :
    energy (mid X Y) ≤ max (energy X) (energy Y) := by
  calc
    _ ≤ (energy X + energy Y) / 2 := by
      unfold mid energy
      dsimp
      nlinarith [sq_nonneg (X.1 - Y.1), sq_nonneg (X.2 - Y.2)]
    _ ≤ _ := by linarith [le_max_left (energy X) (energy Y), le_max_right (energy X) (energy Y)]

theorem mid_jog {X Y O : ℝ × ℝ} {b : ℝ}
    (hx : Jog (pairSpace κ) X O b) (hy : Jog (pairSpace κ) Y O b) :
    Jog (pairSpace κ) (mid X Y) O b := by
  have bound {x y z : ℝ} (h : |x-z| ≤ b) (k : |y-z| ≤ b) : |(x+y)/2-z| ≤ b := by
    rw [abs_le] at h k ⊢
    constructor <;> linarith
  obtain ⟨a, c⟩ := (pair_jog κ).mp hx
  obtain ⟨d, e⟩ := (pair_jog κ).mp hy
  exact (pair_jog κ).mpr ⟨bound a d, bound c e⟩

end Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6.Line

-- Source module: BalletV6Witness
namespace Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6.Line
open ErUpperMegaA.NSA ErUpperMegaA.Growth PatchUpperBalletAirV4.BalletV4

variable {G : Scale} (κ : ErUpperMegaA.HX.Sig G)

theorem room_ge : 2 ≤ roomV4 design strip 2 := by
  unfold roomV4
  rw [delta]
  norm_num [design, strip, OAI.NumberTheory.RankCircuits.Assembly.Strip.tail]

theorem rate_ge : 20 * roomV4 design strip 2 + 7 ≤ rate design strip 2 2 := by
  unfold rate
  linarith [room_ge, premium_pos design strip]

theorem origin {r : RunIdxV4 design} {Y : ℝ} {O : ℝ × ℝ}
    (e : Entry (play κ) G 2 r Y O) : O = (0, Y) ∧ |Y| ≤ 20 * roomV4 design strip 2 := by
  have a : O.1 = 0 + (0 : ℝ) := near_eq κ e.main
  have b : O.2 = 0 + Y := near_eq κ e.mem
  have h := e.phase
  erw [sample, round_zero] at h
  change (std |Y - ((0 : ℕ) : ℝ)| : HReal) ≤ std _ at h
  rw [std_iff, Nat.cast_zero, sub_zero] at h
  exact ⟨Prod.ext (a.trans (zero_add _)) (b.trans (zero_add _)), h⟩

theorem energy_step {x y h s : ℝ} (hs : IsSign s) (hh : 0 < h)
    (xle : x+h ≤ rate design strip 2 2) (yle : y+h ≤ rate design strip 2 2) :
    energy (x + h * (1+s), y + h * (1-s)) - energy (x,y) ≤
      4 * deltaV4 strip design * h * rate design strip 2 2 := by
  rw [delta]
  rcases hs with rfl | rfl
  · rw [mul_one]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left xle (by positivity))
    unfold energy
    dsimp
    ring
  · rw [mul_one]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left yle (by positivity))
    unfold energy
    dsimp
    ring

set_option maxHeartbeats 800000 in
theorem local_laws : LocalLaws (play κ) (bundle κ) 2 2 := by
  constructor
  · intro X _ _ _ _
    exact G.mod_std X
  · exact closed κ
  · intro r X Y O b hx hy
    change ℝ × ℝ at X Y O
    dsimp only
    erw [mid_eq, price, price, price]
    refine ⟨mid_jog κ hx hy, ?_⟩
    rcases le_max_iff.mp (mid_energy X Y) with h | h
    · exact (std_le h).trans (le_max_left _ _)
    · exact (std_le h).trans (le_max_right _ _)
  · intro r Y O e _
    change ℝ at Y
    change ℝ × ℝ at O
    have h : openingAt (play κ) r Y = O := by
      refine Eq.trans ?_ (origin κ e).1.symm
      change ((0:ℝ) + (0 + part (std (1 : ℝ)) * 0), 0 + Y) = (0, Y)
      simp
    erw [h, sub_self]
    have rate0 : 0 ≤ rate design strip 2 2 := by linarith [rate_ge, room_ge]
    have hc : 0 < strip.C := strip.clip
    have hd := delta_pos design strip
    exact ⟨(Jog.refl _ _).mono (by unfold radius; positivity),
      std_le (by unfold toll; positivity)⟩
  · intro r Y O e W gate _ s t h hs ht hh hc X hx
    change ℝ at Y
    change ℝ × ℝ at O W X
    obtain ⟨ho, hy⟩ := origin κ e
    have hw := gate_unique κ gate
    subst W
    change t+h ≤ (1 : ℝ) at hc
    obtain ⟨h1, h2⟩ := (pair_jog κ).mp hx
    rw [ho] at h1 h2
    have rad : radius design strip t ≤ 6 := by
      unfold radius
      rw [delta, one_mul]
      change 1 + 5*t ≤ (6:ℝ)
      linarith
    have xle : X.1 + h ≤ rate design strip 2 2 := by
      have a : X.1 - 0 ≤ 6 := (le_abs_self _).trans (h1.trans rad)
      linarith [rate_ge, room_ge]
    have yle : X.2 + h ≤ rate design strip 2 2 := by
      have a : X.2 - Y ≤ 6 := (le_abs_self _).trans (h2.trans rad)
      linarith [rate_ge, le_abs_self Y]
    dsimp only
    erw [kick_formula]
    constructor
    · apply (pair_jog κ).mpr
      rw [delta]
      rcases hs with rfl | rfl <;> dsimp <;> constructor <;> rw [abs_le] <;>
        constructor <;> linarith
    · exact (price_iff κ r _ _ _).mpr (energy_step hs hh xle yle)
  · intro r Y O _
    have cmp (i : ℕ) : compareAt (play κ) i = (0 : ℝ) := zero_add (0 : ℝ)
    erw [cmp, sub_self]
    have hr := room_pos design strip (K := 2) (by norm_num)
    have hd := delta_pos design strip
    exact std_le (by positivity)

/-- Concrete midpoint drive with a nonconstant phase trajectory. -/
theorem actual_run : RunV4 (play κ) 2 (track (play κ)) := by
  constructor
  · rw [track_zero _ (packs κ)]
    exact ((space κ).nd_self _).le
  · intro k _
    have hr := room_pos design strip (K := 2) (by norm_num)
    exact (track_exact (play κ) k).trans (std_le (by positivity))
  · intro r W gate reach start idle step e he
    obtain ⟨X, walk, sp⟩ := guided_walk (guides κ) r W gate e he
    exact ⟨X, walk.realize reach start idle step, sp⟩

theorem moving_performance :
    track (play κ) 0 ≠ track (play κ) 1 ∧ RunV4 (play κ) 2 (track (play κ)) ∧
      (play κ).Perform (bundle κ) 2 (factor 2 2) :=
  ⟨moves κ, actual_run κ, perform (local_laws κ) (by norm_num) (by norm_num)
    (packs κ) (quota κ) (actual_run κ)⟩

end Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6.Line

-- Source module: BalletV6Example
namespace Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6.Line
open ErUpperMegaA.NSA ErUpperMegaA.Growth PatchUpperBalletAirV4.BalletV4
open PatchUpperBalletAirV4.NSA

variable {G : Scale} (κ : ErUpperMegaA.HX.Sig G)

theorem y_eq (u : HReal) : (play κ).Y u = part u := by
  change part (tempoV4 design 1 * u) = part u
  rw [tempo_one, one_mul]

theorem tail_bound {c : ℝ} (hc : 0 < c) :
    max 0 ((std (1 : ℝ) : HReal) + std (-c)) ≤ std (2 / (1+c)^2) := by
  apply max_le (std_le (show (0 : ℝ) ≤ _ by positivity))
  rw [← std_add, std_iff, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (c-1/2), pow_pos hc 3]

set_option maxHeartbeats 600000 in
theorem angle : (play κ).Angle 2 := by
  constructor
  · refine ⟨1, zero_le_one, by norm_num, ?_⟩
    intro u v hu hv
    erw [y_eq, y_eq]
    change AlmostEq 2 (std |part u - part v| : HReal)
      (std (1 * deltaV4 strip design) * (resV4 G |u-v|).val)
    rw [delta, mul_one, show (std (1 : ℝ) : HReal) = 1 from rfl, one_mul]
    exact diff_close G hu hv
  · intro s c hs hc
    have h : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    erw [y_eq, y_eq]
    change max 0 ((std |part (std s) - part (std (0 : ℝ))| : HReal) +
        std (-(deltaV4 strip design * c))) ≤ std (deltaV4 strip design * (2 / (1+c)^2)) ∧
      max 0 ((std |part (std (0 : ℝ)) - part (std s)| : HReal) +
        std (-(deltaV4 strip design * c))) ≤ std (deltaV4 strip design * (2 / (1+c)^2))
    rw [part_std, part_std, sub_zero, zero_sub, abs_neg, h, delta, one_mul, one_mul]
    exact ⟨tail_bound hc, tail_bound hc⟩
  · intro u v hu hv
    change AlmostLE 2 (std |(0 : ℝ) - 0| : HReal)
      (std (2 * deltaV4 strip design) * (resV4 G |u-v|).val)
    rw [sub_self, abs_zero, delta, mul_one, show (std (0 : ℝ) : HReal) = 0 from rfl,
      show (std (2 : ℝ) : HReal) = 2 from rfl]
    apply tiny_of_small
    intro e he
    have h := small_of_tiny (diff_close G hu hv) (half_pos he)
    have h1 : (0 : HReal) ≤ std |part u - part v| := std_le (abs_nonneg _)
    have h2 : (std (e / 2) : HReal) + std (e / 2) = std e := by rw [← std_add, add_halves]
    have h3 := (abs_lt.mp h).2
    have hp := lt_of_le_of_lt (abs_nonneg _) h
    rw [abs_of_nonneg (le_max_right _ _), max_lt_iff]
    constructor <;> linarith
  · intro j _
    change (std |part (tempoV4 design 1 * (j : HReal)) - 0| : HReal) ^ 2 -
      (std |part (tempoV4 design 1 * (j : HReal)) - 0| : HReal) ^ 2 ≤
      std (2 * deltaV4 strip design ^ 2)
    rw [sub_self]
    exact std_le (by positivity)

theorem floor (large : Scale.lt (ErUpperMegaA.ScaleSeq.QS 400000) G) :
    FloorV4 (curve κ) (space κ) 1 := by
  have m : G.Mod 1 := G.mod_std 1
  have near (g : HReal) : AlmostLE g 1 1 := by
    unfold AlmostLE
    rw [sub_self, max_self]
    rintro ⟨n, hn⟩
    rw [abs_one, abs_zero, mul_zero] at hn
    exact not_le_of_gt zero_lt_one hn
  exact ⟨zero_lt_one, ⟨0, by simp⟩, by rw [inv_one]; exact m, large, zero_lt_one,
    near _, near _⟩

/-- Every scale meeting the public size cutoff admits a real, moving slot
    satisfying both the geometric and the payment hypotheses of V6. -/
theorem example_slot (large : Scale.lt (ErUpperMegaA.ScaleSeq.QS 400000) G) :
    FitV4 (play κ) 1 2 ∧ (play κ).Quota (bundle κ) 2 ∧ Guided (play κ) ∧
      LocalLaws (play κ) (bundle κ) 2 2 ∧ track (play κ) 0 ≠ track (play κ) 1 ∧
      (play κ).Perform (bundle κ) 2 (factor 2 2) := by
  have fl := floor κ large
  have fit : FitV4 (play κ) 1 2 :=
    ⟨fl.small, fl.large, floor_wide fl, packs κ, angle κ, by norm_num⟩
  obtain ⟨S, run⟩ := runV6 (play κ) fit (guides κ)
  exact ⟨fit, quota κ, guides κ, local_laws κ, moves κ,
    perform (local_laws κ) (by norm_num) fit.one fit.pack (quota κ) run⟩

end Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6.Line
