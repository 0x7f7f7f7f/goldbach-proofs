import Conjectures.Bsd.ClosureErFoundW28Reserve.G2D1_01_BalletV6Core

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

noncomputable section

-- Source module: BalletV6Budget
/- Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2,
   RankCircuits/Assembly/Price and Torque/Ballet/Budget, Apache-2.0.
   The estimates here use the actual strip and recipe fields. -/
namespace Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6
open PatchUpperBalletAirV4.BalletV4

variable (d : RecipeV4) (q : StripV4) (m K : ℝ)

def radius (x : ℝ) : ℝ := deltaV4 q d * (q.C + 5 * x)
def rate : ℝ := K * premiumV4 q d + 16 * m * (100 * roomV4 d q K)
def toll (x : ℝ) : ℝ := 2 * deltaV4 q d * (q.C + x) * rate d q m K
def switchCost : ℝ := (m / 2) * (41 * roomV4 d q K * (K * deltaV4 q d))
def bill : ℝ := 2 * toll d q m K q.C + switchCost d q m K
def factor : ℝ := 8 * K + 12800 * m * K + (41 / 2) * m * K ^ 2

theorem delta_pos : 0 < deltaV4 q d :=
  div_pos zero_lt_one (mul_pos (zero_lt_one.trans_le d.casts) (Real.sqrt_pos.2 q.s_pos))

theorem premium_pos : 0 < premiumV4 q d := by
  have h : 0 < d.η * q.ℓ := mul_pos d.jitter q.pos
  have he : d.η * q.ℓ ≤ 1 / 10 * (1 / 10) :=
    mul_le_mul d.small q.short q.pos.le (by norm_num)
  have tax : 0 < q.taxLog d := by
    apply Real.log_pos
    rw [lt_div_iff₀ h]
    linarith [d.casts]
  exact mul_pos (div_pos (mul_pos (zero_lt_one.trans_le d.casts) q.amp_pos) q.s_pos) tax

theorem radius_mono : Monotone (radius d q) := by
  intro a b h
  exact mul_le_mul_of_nonneg_left (by linarith) (delta_pos d q).le

theorem radius_final : radius d q q.C ≤ 8 * (1 + q.C) * deltaV4 q d := by
  unfold radius
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith [q.clip]) (delta_pos d q).le

theorem strip_budget :
    d.N * (1 + q.C) * (deltaV4 q d * premiumV4 q d +
      deltaV4 q d ^ 2 * (1 + q.C + d.N * q.tail)) ≤ lossV4 q d := by
  have hb : 1 + q.C ≤ q.b := by linarith [q.bank, q.clip]
  have hc := q.clip
  have ht : 0 < q.tail := by unfold OAI.NumberTheory.RankCircuits.Assembly.Strip.tail; positivity
  have hd := delta_pos d q
  have hp := premium_pos d q
  have hn : 0 < (d.N : ℝ) := zero_lt_one.trans_le d.casts
  have hs := Real.sqrt_pos.mpr q.s_pos
  have hb' : 0 < q.b := zero_lt_one.trans_le q.bank_one
  calc
    _ ≤ d.N * q.b * (deltaV4 q d * premiumV4 q d +
        deltaV4 q d ^ 2 * (q.b + d.N * q.tail)) := by gcongr
    _ = storeV4 q * (premiumV4 q d + (q.b / d.N + q.tail) / Real.sqrt q.s) := by
      unfold storeV4 deltaV4
      field_simp
    _ ≤ lossV4 q d := by
      unfold lossV4 storeV4
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hs.le))
        (div_nonneg hb'.le hs.le)

variable {m K}

theorem factor_one (mp : 0 < m) (kp : 1 ≤ K) : 1 ≤ factor m K := by
  have hk := zero_lt_one.trans_le kp
  unfold factor
  have a : 0 ≤ 12800 * m * K := by positivity
  have b : 0 ≤ 41 / 2 * m * K ^ 2 := by positivity
  linarith

theorem toll_mono (mp : 0 < m) (kp : 1 ≤ K) : Monotone (toll d q m K) := by
  have hk := zero_lt_one.trans_le kp
  have hd := delta_pos d q
  have hr : 0 < rate d q m K := add_pos (mul_pos hk (premium_pos d q))
    (mul_pos (by positivity) (mul_pos (by norm_num) (room_pos d q kp)))
  intro a b h
  unfold toll
  gcongr

theorem total_bill (mp : 0 < m) (kp : 1 ≤ K) :
    d.N * bill d q m K ≤ factor m K * lossV4 q d := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (strip_budget d q)
    (zero_le_one.trans (factor_one mp kp)))
  rw [mul_assoc (d.N : ℝ), mul_left_comm (factor m K)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  unfold bill switchCost toll rate roomV4 factor
  have hp := premium_pos d q
  have hc := q.clip
  have hd := delta_pos d q
  have ht : 0 < q.tail := by unfold OAI.NumberTheory.RankCircuits.Assembly.Strip.tail; positivity
  have hL : 0 < 1 + q.C + d.N * q.tail := by positivity
  generalize 1 + q.C + d.N * q.tail = L at *
  have hk := zero_lt_one.trans_le kp
  apply sub_nonneg.mp
  ring_nf
  positivity

end Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6

-- Source module: BalletV6Chain
/- Finite chain argument adapted from openai/math at
   25d68c071b4859f800ddbe07a3d51f37830104d2, Torque/Ballet/Chain
   (Apache-2.0). Here each movement is proved directly on the two cuts. -/
namespace Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6
open ErUpperMegaA.NSA PatchUpperBalletAirV4.BalletV4

variable {G : Scale} {κ : ErUpperMegaA.HX.Sig G} {V : SpaceObjV4 G κ}

def Jog (V : SpaceObjV4 G κ) (X Y : V.Flag) (b : ℝ) : Prop :=
  V.nudged X Y (std b)

theorem Jog.refl (V : SpaceObjV4 G κ) (X : V.Flag) : Jog V X X 0 := by
  have h (t : HReal) : V.subLe (V.cut X t) (V.cut X (t - std (0 : ℝ))) :=
    V.cut_antitone X _ _ (sub_le_self _ le_rfl)
  exact ⟨h, h⟩

theorem Jog.mono {X Y : V.Flag} {a b : ℝ} (h : Jog V X Y a) (le : a ≤ b) :
    Jog V X Y b :=
  ⟨fun t => V.subLe_trans _ _ _ (h.1 t)
    (V.cut_antitone Y _ _ (sub_le_sub_left (std_le le) t)),
   fun t => V.subLe_trans _ _ _ (h.2 t)
    (V.cut_antitone X _ _ (sub_le_sub_left (std_le le) t))⟩

theorem std_add (a b : ℝ) : std (a + b) = (std a : HReal) + std b :=
  map_add Scale.stdRingHom _ _

theorem Jog.trans {X Y Z : V.Flag} {a b : ℝ} (h : Jog V X Y a) (k : Jog V Y Z b) :
    Jog V X Z (a + b) := by
  constructor
  · intro t
    rw [std_add, ← sub_sub]
    exact V.subLe_trans _ _ _ (h.1 t) (k.1 _)
  · intro t
    rw [add_comm a b, std_add, ← sub_sub]
    exact V.subLe_trans _ _ _ (k.2 t) (h.2 _)

theorem Jog.chain {n : ℕ} (U : Fin (n+1) → V.Flag) {b : ℝ}
    (h : ∀ i : Fin n, Jog V (U i.succ) (U i.castSucc) b) :
    Jog V (U (Fin.last n)) (U 0) (n * b) := by
  suffices ∀ i : Fin (n+1), Jog V (U i) (U 0) ((i.val : ℝ) * b) from this _
  intro i
  induction i using Fin.induction with
  | zero => simpa using Jog.refl V (U 0)
  | succ i ih =>
    refine ((h i).trans ih).mono ?_
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by ring)

theorem choose_chain {n : ℕ} (M : Fin (n+1) → Type) (x : M 0)
    (R : ∀ i : Fin n, M i.castSucc → M i.succ → Prop)
    (h : ∀ i u, ∃ v, R i u v) :
    ∃ f : ∀ i, M i, f 0 = x ∧ ∀ i, R i (f _) (f _) := by
  choose g hg using h
  refine ⟨Fin.induction x g, Fin.induction_zero .., fun i => ?_⟩
  beta_reduce
  rw [Fin.induction_succ]
  exact hg ..

theorem telescope {n : ℕ} (U : Fin (n+1) → HReal) (F : Fin n → HReal) {c : ℝ}
    (h : ∀ i : Fin n, F i + (U i.succ - U i.castSucc) ≤ std c) :
    U (Fin.last n) - U 0 + (∑ i, F i) ≤ std (n * c) := by
  have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
  have tel : (∑ i : Fin n, U i.succ) - ∑ i : Fin n, U i.castSucc =
      U (Fin.last n) - U 0 := by
    linear_combination (Fin.sum_univ_castSucc U) - (Fin.sum_univ_succ U)
  rw [tel, add_comm] at s
  change _ ≤ Scale.stdRingHom (n * c)
  rw [map_mul, map_natCast]
  exact s

end Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6

-- Source module: BalletV6Dynamics
namespace Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6
open ErUpperMegaA.NSA PatchUpperBalletAirV4.BalletV4

variable {G : Scale} {κ : ErUpperMegaA.HX.Sig G} {d : RecipeV4}
    {q : StripV4} {ε : HReal} {V : SpaceObjV4 G κ}

/-- A reference curve has a local truncation error quadratic in the time
    step. The bound is required only for that round and that gate. -/
structure Guide (p : PlayV4 d q ε V) (r : RunIdxV4 d) (W : (prodObjV4 V V).Flag) where
  point : ℝ → (prodObjV4 V V).Flag
  L : ℝ
  nn : 0 ≤ L
  initial : point 0 = openingV4 p (track p) r
  final : point q.C = endingV4 p (track p) r
  consistency : ∀ t h : ℝ, 0 ≤ t → 0 < h → t + h ≤ q.C →
    ∀ X, ((prodObjV4 V V).nd (p.tick r W t h X) (point (t + h))).val ≤
      ((prodObjV4 V V).nd X (point t)).val + std (L * h ^ 2)

def Guided (p : PlayV4 d q ε V) : Prop :=
  ∀ (r : RunIdxV4 d) (W : (prodObjV4 V V).Flag),
    p.Gate (r.val + 1) W → Nonempty (Guide p r W)

variable {p : PlayV4 d q ε V} {r : RunIdxV4 d} {W : (prodObjV4 V V).Flag}

theorem Guide.subdivide (g : Guide p r W) {h : ℝ} (hp : 0 < h) (n : ℕ)
    (hn : n * h ≤ q.C) :
    ∃ X, Walk p (track p) r W (n * h) X ∧
      SpanV4 (prodObjV4 V V) X (g.point (n * h)) (n * (g.L * h ^ 2)) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, g.initial]
    exact ⟨_, .start, ((prodObjV4 V V).nd_self _).le⟩
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hn
    obtain ⟨X, walk, bound⟩ := ih ((le_add_of_nonneg_right hp.le).trans hn)
    rw [Nat.cast_succ, add_mul, one_mul, add_mul, one_mul]
    refine ⟨_, .tick (by positivity) hp hn walk, ?_⟩
    have est := g.consistency (n * h) h (by positivity) hp hn X
    exact est.trans ((add_le_add_left bound _).trans (map_add Scale.stdRingHom _ _).symm.le)

/-- The number of steps is chosen *after* the requested tolerance. -/
theorem guided_walk (guides : Guided p) : Tracks p (track p) := by
  intro r W gate e he
  obtain ⟨g⟩ := guides r W gate
  obtain ⟨n, hn⟩ := exists_nat_gt (g.L * q.C ^ 2 / e)
  have hc := q.clip
  have hl := g.nn
  have hn' : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  let h := q.C / n
  have hp : 0 < h := div_pos hc hn'
  have eq : (n : ℝ) * h = q.C := mul_div_cancel₀ _ hn'.ne'
  obtain ⟨X, walk, bound⟩ := g.subdivide hp n eq.le
  have err : n * (g.L * h ^ 2) ≤ e := by
    calc
      _ = g.L * q.C ^ 2 / n := by unfold h; field_simp
      _ ≤ e := (div_le_iff₀ hn').mpr (by rw [mul_comm e]; exact ((div_lt_iff₀ he).mp hn).le)
  rw [eq] at walk bound
  rw [g.final] at bound
  exact ⟨X, walk, bound.trans (std_le err)⟩

/-- The raw quantified play has fixed midpoint dynamics. No endpoint
    reachability for arbitrary storage sequences is required. -/
def RunTheoremV6 : Prop :=
  ∀ {G : Scale} {κ : ErUpperMegaA.HX.Sig G}
    {d : RecipeV4} {q : StripV4} {ε : HReal} {V : SpaceObjV4 G κ}
    (p : PlayV4 d q ε V) {z : G.R} {K : ℝ},
    FitV4 p z K → Guided p → ∃ S : ℕ → V.Flag, RunV4 p K S

theorem runV6 : RunTheoremV6 := by
  intro G κ d q ε V p z K fit guides
  exact ⟨track p, run_track p fit (guided_walk guides)⟩

end Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6

-- Source module: BalletV6Session
/- The per-round invariant follows Torque/Ballet/Session in openai/math
   25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
   Prices are the sum of the two component costs, so a pair pays twice
   the mean toll. Analytical inputs are local to a single kick or sublevel. -/
namespace Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6
open ErUpperMegaA.NSA ErUpperMegaA.Growth ErUpperMegaA.Square
open PatchUpperBalletAirV4.BalletV4

variable {G : Scale} {κ κH : ErUpperMegaA.HX.Sig G}
    {V : SpaceObjV4 G κ} {C : CurveV4 G κ κH} {V' : HPrime → SpaceObjV4 G κH}
    {d : RecipeV4} {q : StripV4} {ε : HReal} {m K : ℝ}

def Near (V : SpaceObjV4 G κ) (X Y : V.Flag) : Prop := Much 2 (V.nd X Y).val 1

def store (p : PlayV4 d q ε V) (Y : V.Flag) := V.moveAut (p.M 0) Y

def compareAt (p : PlayV4 d q ε V) (i : ℕ) :=
  store p (p.X (std (phiV4 d i)))

theorem compare_zero (p : PlayV4 d q ε V) {z : G.R} (pk : p.Packs z) :
    compareAt p 0 = p.ante none := by
  have h : phiV4 d 0 = 0 := by simp [phiV4]
  unfold compareAt store PlayV4.X
  rw [h]
  change V.moveAut (p.M 0) (p.x.run (fun _ => tempoV4 d ε * 0)) = _
  simp only [mul_zero, pk.x_zero]
  rfl

theorem compare_final (p : PlayV4 d q ε V) {z : G.R} (pk : p.Packs z) :
    compareAt p d.N = p.post none := by
  cases hr : d.rank with
  | false =>
    have h : phiV4 d d.N = phiV4 d 0 := by simp [phiV4, hr]
    have hc : compareAt p d.N = compareAt p 0 := by unfold compareAt; rw [h]
    rw [hc, compare_zero p pk]
    simp [PlayV4.post, hr]
  | true =>
    have h : phiV4 d d.N = d.N := by simp [phiV4, hr]
    have hn : (d.N : ℝ) ≠ 0 := (zero_lt_one.trans_le d.casts).ne'
    have hn' : (std (d.N : ℝ) : HReal) ≠ 0 := (map_ne_zero_iff Scale.stdRingHom
      Scale.stdRingHom.injective).mpr hn
    unfold compareAt store PlayV4.X tempoV4
    rw [h, div_mul_cancel₀ _ hn']
    simp [PlayV4.post, hr]

def pairPrice (p : PlayV4 d q ε V) (a : C.Bundle V V') (m : ℝ) (r : RunIdxV4 d)
    (X : (prodObjV4 V V).Flag) : HReal :=
  costV4 a ε m X.1 (p.ante (some r)) + costV4 a ε m X.2 (compareAt p (r.val + 1))

def openingAt (p : PlayV4 d q ε V) (r : RunIdxV4 d) (Y : V.Flag) :
    (prodObjV4 V V).Flag :=
  (V.moveAut (p.M (r.val + 1)) (V.addFlag p.y.base (V.scaleFlag (std (p.rampAmt r)) p.P)),
    store p Y)

/-- A sublevel of a price inside a cut ball admits a representative at every
    limit in standard distance. This is a property of a space and its price
    function. It mentions no play, gate, run, or prescribed destination. -/
def ClosedBall (V : SpaceObjV4 G κ) (f : (prodObjV4 V V).Flag → HReal) : Prop :=
  ∀ (O D : (prodObjV4 V V).Flag) (b c : ℝ),
    (∀ e : ℝ, 0 < e → ∃ X, Jog (prodObjV4 V V) X O b ∧ f X - f O ≤ std c ∧
      SpanV4 (prodObjV4 V V) X D e) →
    ∃ X, Jog (prodObjV4 V V) X O b ∧ f X - f O ≤ std c ∧ Near V X.1 D.1 ∧ Near V X.2 D.2

/-- Local data for a main flag and an incoming storage flag. -/
structure Entry (p : PlayV4 d q ε V) (H : Scale) (K : ℝ) (r : RunIdxV4 d)
    (Y : V.Flag) (O : (prodObjV4 V V).Flag) : Prop where
  fitsMain : V.fits O.1 H
  fitsMem : V.fits O.2 H
  main : Near V O.1 (p.center (some r))
  mem : Near V O.2 (store p Y)
  phase : SpanV4 V Y (track p r.val) (20 * roomV4 d q K)

/-- Explicit local analytical inputs. No field supplies an entire round,
    a run, or any choice of output registers. -/
structure LocalLaws (p : PlayV4 d q ε V) (a : C.Bundle V V') (m K : ℝ) : Prop where
  fits : ∀ (X Y : V.Flag) (b : ℝ), V.fits Y C.RoofH → Jog V X Y b → V.fits X C.RoofH
  closed : ∀ r, ClosedBall V (pairPrice p a m r)
  midpoint : ∀ r (X Y O : (prodObjV4 V V).Flag) b,
    Jog (prodObjV4 V V) X O b → Jog (prodObjV4 V V) Y O b →
    let Z := (prodObjV4 V V).segFlag X Y (std (1 / 2 : ℝ))
    Jog (prodObjV4 V V) Z O b ∧
      pairPrice p a m r Z ≤ max (pairPrice p a m r X) (pairPrice p a m r Y)
  preload : ∀ r Y O, Entry p C.RoofH K r Y O →
    feeV4 a ε (V.moveAut (p.M (r.val + 1)) p.P) ≤ std (K * premiumV4 q d) →
    Jog (prodObjV4 V V) (openingAt p r Y) O (radius d q 0) ∧
      pairPrice p a m r (openingAt p r Y) - pairPrice p a m r O ≤ std (2 * toll d q m K 0)
  kick : ∀ r Y O, Entry p C.RoofH K r Y O →
    ∀ W, p.Gate (r.val + 1) W →
    feeV4 (C.bundlePair a) ε W ≤ std (K * premiumV4 q d) →
    ∀ s t h : ℝ, IsSign s → 0 ≤ t → 0 < h → t + h ≤ q.C →
    ∀ X, Jog (prodObjV4 V V) X O (radius d q t) →
    let Z := p.kick (r.val + 1) W s t h X
    Jog (prodObjV4 V V) Z X (5 * deltaV4 q d * h) ∧
      pairPrice p a m r Z - pairPrice p a m r X ≤ std (4 * deltaV4 q d * h * rate d q m K)
  switch : ∀ r Y O, Entry p C.RoofH K r Y O →
    (V.nd O.2 (compareAt p (r.val + 1))).val ^ 2 -
      (V.nd O.2 (compareAt p r.val)).val ^ 2 ≤
        std (41 * roomV4 d q K * (K * deltaV4 q d))

variable {p : PlayV4 d q ε V} {a : C.Bundle V V'} {r : RunIdxV4 d}
    {O : (prodObjV4 V V).Flag} {Y : V.Flag}

def Paid (p : PlayV4 d q ε V) (a : C.Bundle V V') (m K : ℝ)
    (r : RunIdxV4 d) (O : (prodObjV4 V V).Flag)
    (t : ℝ) (X : (prodObjV4 V V).Flag) : Prop :=
  Jog (prodObjV4 V V) X O (radius d q t) ∧
    pairPrice p a m r X - pairPrice p a m r O ≤ std (2 * toll d q m K t)

theorem paid_kick (laws : LocalLaws p a m K) (entry : Entry p C.RoofH K r Y O)
    {W : (prodObjV4 V V).Flag} (gate : p.Gate (r.val + 1) W)
    (cheap : feeV4 (C.bundlePair a) ε W ≤ std (K * premiumV4 q d))
    {s t h : ℝ} (hs : IsSign s) (ht : 0 ≤ t) (hh : 0 < h) (hc : t + h ≤ q.C)
    {X : (prodObjV4 V V).Flag} (hx : Paid p a m K r O t X) :
    Paid p a m K r O (t + h) (p.kick (r.val + 1) W s t h X) := by
  obtain ⟨move, price⟩ := laws.kick r Y O entry W gate cheap s t h hs ht hh hc X hx.1
  refine ⟨(move.trans hx.1).mono (le_of_eq (by unfold radius; ring)), ?_⟩
  have hsum := add_le_add price hx.2
  rw [sub_add_sub_cancel, ← std_add] at hsum
  exact hsum.trans (std_le (le_of_eq (by unfold toll; ring)))

theorem paid_tick (laws : LocalLaws p a m K) (entry : Entry p C.RoofH K r Y O)
    {W : (prodObjV4 V V).Flag} (gate : p.Gate (r.val + 1) W)
    (cheap : feeV4 (C.bundlePair a) ε W ≤ std (K * premiumV4 q d))
    {t h : ℝ} (ht : 0 ≤ t) (hh : 0 < h) (hc : t + h ≤ q.C)
    {X : (prodObjV4 V V).Flag} (hx : Paid p a m K r O t X) :
    Paid p a m K r O (t + h) (p.tick r W t h X) := by
  have left := paid_kick laws entry gate cheap (s := 1) (Or.inl rfl) ht hh hc hx
  have right := paid_kick laws entry gate cheap (s := -1) (Or.inr rfl) ht hh hc hx
  obtain ⟨move, price⟩ := laws.midpoint r _ _ _ _ left.1 right.1
  exact ⟨move, sub_le_iff_le_add.mpr (price.trans
    (max_le (sub_le_iff_le_add.mp left.2) (sub_le_iff_le_add.mp right.2)))⟩

end Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6
