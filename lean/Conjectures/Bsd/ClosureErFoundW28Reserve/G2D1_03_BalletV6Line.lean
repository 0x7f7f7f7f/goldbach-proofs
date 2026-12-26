import Conjectures.Bsd.ClosureErFoundW28Reserve.G2D1_02_BalletV6Session

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

noncomputable section

-- Source module: BalletV6Performance
/- Finite settlement and comparison, adapted from openai/math at
   25d68c071b4859f800ddbe07a3d51f37830104d2, Torque/Ballet/{Session,Chain}
   (Apache-2.0). All quantities use the concrete two-flag tick. -/
namespace Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6
open ErUpperMegaA.NSA ErUpperMegaA.Growth ErUpperMegaA.Square
open PatchUpperBalletAirV4.BalletV4

variable {G : Scale} {κ κH : ErUpperMegaA.HX.Sig G}
    {V : SpaceObjV4 G κ} {C : CurveV4 G κ κH} {V' : HPrime → SpaceObjV4 G κH}
    {d : RecipeV4} {q : StripV4} {ε : HReal} {m K : ℝ}
    {p : PlayV4 d q ε V} {a : C.Bundle V V'} {r : RunIdxV4 d}
    {S : ℕ → V.Flag} {O : (prodObjV4 V V).Flag}

theorem settle (laws : LocalLaws p a m K) (mp : 0 < m) (kp : 1 ≤ K)
    (quota : p.Quota a K) (run : RunV4 p K S)
    (entry : Entry p C.RoofH K r (S r.val) O) :
    ∃ X U : V.Flag,
      Jog V X O.1 (radius d q q.C) ∧ Jog V U O.2 (radius d q q.C) ∧
      Near V X (p.goal r) ∧ Near V U (store p (S (r.val + 1))) ∧
      costV4 a ε m X (p.ante (some r)) - costV4 a ε m O.1 (p.ante (some r)) +
        (costV4 a ε m U (compareAt p (r.val + 1)) - costV4 a ε m O.2 (compareAt p r.val)) ≤
        std (bill d q m K) := by
  obtain ⟨W, gate, cheap⟩ := quota.gate (r.val+1) (Nat.succ_pos _) r.isLt
  have start : Paid p a m K r O 0 (openingV4 p S r) :=
    laws.preload r _ O entry (quota.ramp _ (Nat.succ_pos _) r.isLt)
  have approach := run.approach r W gate (Paid p a m K r O)
    ⟨openingV4 p S r, start, ((prodObjV4 V V).nd_self _).le⟩
    (fun t u le _ hx => ⟨hx.1.mono (radius_mono d q le),
      hx.2.trans (std_le (mul_le_mul_of_nonneg_left (toll_mono d q mp kp le) (by norm_num)))⟩)
    (fun _ _ ht hh hc _ hx => paid_tick laws entry gate cheap ht hh hc hx)
  obtain ⟨Z, move, price, main, mem⟩ :=
    laws.closed r O (endingV4 p S r) (radius d q q.C)
      (2 * toll d q m K q.C) (by
        intro e he
        obtain ⟨X, paid, sp⟩ := approach e he
        exact ⟨X, paid.1, paid.2, sp⟩)
  have jx : Jog V Z.1 O.1 (radius d q q.C) := ⟨fun t => (move.1 t).1, fun t => (move.2 t).1⟩
  have ju : Jog V Z.2 O.2 (radius d q q.C) := ⟨fun t => (move.1 t).2, fun t => (move.2 t).2⟩
  refine ⟨Z.1, Z.2, jx, ju, main, mem, ?_⟩
  have shift : costV4 a ε m O.2 (compareAt p (r.val + 1)) -
      costV4 a ε m O.2 (compareAt p r.val) ≤ std (switchCost d q m K) := by
    unfold costV4 switchCost
    rw [add_sub_add_left_eq_sub, ← mul_sub]
    have hn : (0 : HReal) ≤ std (m / 2) := std_le (half_pos mp).le
    exact (mul_le_mul_of_nonneg_left (laws.switch _ _ _ entry) hn).trans
      (map_mul Scale.stdRingHom _ _).symm.le
  unfold bill
  rw [std_add]
  unfold pairPrice at price
  linarith only [price, shift]

/-- A single honest run settles all registers. Storage is chosen dependently,
    main flags are chosen for their actual rounds, and the last store is returned. -/
theorem perform {z : G.R} (laws : LocalLaws p a m K) (mp : 0 < m) (kp : 1 ≤ K)
    (pk : p.Packs z) (quota : p.Quota a K) (run : RunV4 p K S) :
    p.Perform a m (factor m K) := by
  intro F fits close
  let M (i : Fin (d.N + 1)) := { U : V.Flag // V.fits U C.RoofH ∧ Near V U (store p (S i.val)) }
  have zero : S 0 = p.y.base :=
    V.nd_eq_zero _ _ (le_antisymm run.zero (V.nd_nonneg _ _))
  have initial : Near V (F none) (store p (S 0)) := by
    rw [zero]
    exact close none
  let x : M 0 := ⟨F none, fits none, initial⟩
  let main (i : Fin d.N) (X : V.Flag) :=
    costV4 a ε m X (p.ante (some i)) - costV4 a ε m (F (some i)) (p.ante (some i))
  let mem (i : Fin (d.N + 1)) (u : M i) := costV4 a ε m u.val (compareAt p i.val)
  let R (i : Fin d.N) (u : M i.castSucc) (v : M i.succ) :=
    Jog V v.val u.val (radius d q q.C) ∧
    ∃ X, Jog V X (F (some i)) (radius d q q.C) ∧ Near V X (p.goal i) ∧
      main i X + (mem _ v - mem _ u) ≤ std (bill d q m K)
  have step (i : Fin d.N) (u : M i.castSucc) : ∃ v, R i u v := by
    let O : (prodObjV4 V V).Flag := (F (some i), u.val)
    have entry : Entry p C.RoofH K i (S i.val) O :=
      ⟨fits (some i), u.property.1, close (some i), u.property.2, run.approx _ i.isLt.le⟩
    obtain ⟨X, U, jx, ju, nearX, nearU, price⟩ := settle laws mp kp quota run entry
    exact ⟨⟨U, laws.fits _ _ _ u.property.1 ju, nearU⟩, ju, X, jx, nearX, price⟩
  obtain ⟨u, hu, path⟩ := choose_chain M x R step
  choose X move goal cap using fun i => (path i).2
  refine ⟨fun r => r.elim (u (Fin.last d.N)).val X, ?_, fun i => goal i, ?_⟩
  · rintro (_ | i)
    · have j := Jog.chain (V := V) (fun i => (u i).val) (fun i => (path i).1)
      rw [hu] at j
      exact j.mono (mul_le_mul_of_nonneg_left (radius_final d q) (Nat.cast_nonneg _))
    · exact (move i).mono (radius_final d q)
  · have tel := telescope (fun i => mem i (u i)) (fun i => main i (X i)) cap
    rw [hu] at tel
    rw [Fintype.sum_option, ← compare_final p pk, ← compare_zero p pk]
    exact tel.trans (std_le (total_bill d q mp kp))

end Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6

-- Source module: BalletV6Line
/- A concrete test space for the local estimates. It is the real line
   with threshold cuts, the translation action and affine midpoints. -/
namespace Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6.Line
open ErUpperMegaA.NSA ErUpperMegaA.Growth PatchUpperBalletAirV4.BalletV4

variable {G : Scale} (κ : ErUpperMegaA.HX.Sig G)

theorem std_iff {a b : ℝ} : (std a : HReal) ≤ std b ↔ a ≤ b :=
  ⟨fun h => (Filter.Germ.coe_le.mp h).exists.choose_spec, std_le⟩

theorem std_eq {a b : ℝ} : (std a : HReal) = std b ↔ a = b :=
  Scale.stdRingHom.injective.eq_iff

def part (x : HReal) : ℝ := sSup {t : ℝ | std t ≤ x}

theorem part_std (x : ℝ) : part (std x) = x := by
  unfold part
  simp only [std_iff]
  exact csSup_Iic

theorem tiny_zero : Much 2 (0 : HReal) 1 := by
  rintro ⟨n, hn⟩
  rw [abs_zero, mul_zero, abs_one] at hn
  exact not_le_of_gt (zero_lt_one : (0 : HReal) < 1) hn

theorem tiny_std {x : ℝ} (hp : 0 ≤ x) (h : Much 2 (std x : HReal) 1) : x = 0 := by
  refine le_antisymm (le_of_not_gt fun hx => ?_) hp
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / x) (by norm_num : (1 : ℝ) < 2)
  apply h
  refine ⟨n, ?_⟩
  rw [abs_one, abs_of_nonneg (show (0 : HReal) ≤ std x from std_le hp),
    abs_of_pos (by norm_num : (0 : HReal) < 2), max_self]
  have est := std_le ((div_lt_iff₀ hx).mp hn).le
  change Scale.stdRingHom 1 ≤ Scale.stdRingHom (2 ^ n * x) at est
  rw [map_one, map_mul, map_pow, map_ofNat] at est
  exact est

open Classical in
def space : SpaceObjV4 G κ where
  Carrier := κ.Idx
  dim := 1
  dim_nonneg := zero_le_one
  volumeUnit := 1
  mass := 1
  Sub := Set HReal
  Flag := ℝ
  Aut := ℝ
  cut f t := Set.Iic (std f - t)
  subDim s := if s.Nonempty then 1 else 0
  subLe := (· ⊆ ·)
  subInf := (· ∩ ·)
  subTop := Set.univ
  subBot := ∅
  subDelta s t := if s = t then 0 else 1
  subLeak s t := if s ⊆ t then 0 else 1
  box f c := std |f| ≤ c
  nd f g := G.ofReal |f - g|
  npair f g := G.ofReal (f * g)
  ntail f g c := max 0 (G.ofReal |f - g| + c)
  ntr f := G.ofReal (f + -f)
  fits f H := H.Mod (std f)
  scaleFlag t f := part t * f
  addFlag := (· + ·)
  segFlag x y t := (1 - part t) * x + part t * y
  moveAut := (· + ·)
  autOne := 0
  autMul := (· + ·)
  autInv := Neg.neg
  zeroFlag := 0
  unitPt f := (G.ofReal f, G.ofReal (-f))
  zero_box c h := by rw [abs_zero]; exact h
  box_mono _ _ _ h hx := hx.trans h
  nd_nonneg f g := std_le (abs_nonneg (f-g))
  nd_self f := by rw [sub_self, abs_zero]; rfl
  nd_eq_zero f g h := sub_eq_zero.mp (abs_eq_zero.mp (std_eq (b := 0) |>.mp h))
  nd_symm f g := by rw [abs_sub_comm f g]
  nd_triangle f g h := by
    change (std |f-h| : HReal) ≤ std |f-g| + std |g-h|
    rw [← std_add]
    exact std_le (abs_sub_le f g h)
  moveAut_one := zero_add
  moveAut_mul := add_assoc
  moveAut_inv_left := neg_add_cancel_left
  moveAut_inv_right := add_neg_cancel_left
  moveAut_nd a f g := by rw [add_sub_add_left_eq_sub]
  addFlag_zero := add_zero
  zero_addFlag := zero_add
  addFlag_assoc := add_assoc
  scaleFlag_one f := by change part (std (1 : ℝ)) * f = f; rw [part_std, one_mul]
  scaleFlag_zero f := by change part (std (0 : ℝ)) * f = 0; rw [part_std, zero_mul]
  segFlag_self f t := by ring
  subDim_nonneg s := by split <;> first | exact zero_le_one | exact le_rfl
  subDim_bot := by simp; rfl
  subLe_refl _ := Set.Subset.rfl
  subLe_trans _ _ _ h k := h.trans k
  subLe_antisymm _ _ h k := Set.Subset.antisymm h k
  subBot_le _ := Set.empty_subset _
  le_subTop _ := Set.subset_univ _
  cut_antitone _ _ _ le := Set.Iic_subset_Iic.mpr (sub_le_sub_left le _)

theorem near_eq {x y : ℝ} (h : BalletV6.Near (space κ) x y) : x = y :=
  sub_eq_zero.mp (abs_eq_zero.mp (tiny_std (abs_nonneg (x-y)) h))

theorem near_self (x : ℝ) : BalletV6.Near (space κ) x x := by
  change Much 2 (std |x - x| : HReal) 1
  rw [sub_self, abs_zero]
  exact tiny_zero

theorem jog_iff {x y b : ℝ} : Jog (space κ) x y b ↔ |x - y| ≤ b := by
  change ((∀ t : HReal, Set.Iic (std x - t) ⊆ Set.Iic (std y - (t - std b))) ∧
    (∀ t : HReal, Set.Iic (std y - t) ⊆ Set.Iic (std x - (t - std b)))) ↔ _
  simp only [Set.Iic_subset_Iic]
  rw [abs_sub_le_iff]
  have sub (a b : ℝ) : std (a - b) = (std a : HReal) - std b := map_sub Scale.stdRingHom _ _
  rw [← std_iff, ← std_iff (a := y-x), sub, sub]
  constructor
  · rintro ⟨h, k⟩
    constructor <;> linarith [h 0, k 0]
  · rintro ⟨h, k⟩
    constructor <;> intro t <;> linarith

theorem pair_jog {X Y : ℝ × ℝ} {b : ℝ} :
    Jog (prodObjV4 (space κ) (space κ)) X Y b ↔ |X.1-Y.1| ≤ b ∧ |X.2-Y.2| ≤ b := by
  rw [← jog_iff κ, ← jog_iff κ]
  constructor
  · intro h
    exact ⟨⟨fun t => (h.1 t).1, fun t => (h.2 t).1⟩, ⟨fun t => (h.1 t).2, fun t => (h.2 t).2⟩⟩
  · rintro ⟨h, k⟩
    exact ⟨fun t => ⟨h.1 t, k.1 t⟩, fun t => ⟨h.2 t, k.2 t⟩⟩

end Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6.Line

-- Source module: BalletV6Standard
namespace Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6.Line
open ErUpperMegaA.NSA ErUpperMegaA.Growth PatchUpperBalletAirV4.NSA

theorem ssub (a b : ℝ) : std (a-b) = (std a : HReal) - std b :=
  map_sub Scale.stdRingHom _ _

theorem smul (a b : ℝ) : std (a*b) = (std a : HReal) * std b :=
  map_mul Scale.stdRingHom _ _

theorem sabs (a : ℝ) : std |a| = |(std a : HReal)| := by
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (show (0 : HReal) ≤ std a from std_le h)]
  · rw [abs_of_nonpos h, abs_of_nonpos (show (std a : HReal) ≤ 0 from std_le h)]
    exact map_neg Scale.stdRingHom _

theorem bounded {x : HReal} (hx : Grow 2 x 1) : ∃ B : ℝ, |x| ≤ std B := by
  obtain ⟨n, hn⟩ := hx
  rw [abs_of_pos (by norm_num : (0 : HReal) < 2), max_self, abs_one, mul_one] at hn
  refine ⟨2 ^ n, ?_⟩
  change _ ≤ Scale.stdRingHom (2 ^ n)
  rw [map_pow, map_ofNat]
  exact hn

theorem part_close {x : HReal} (hx : Grow 2 x 1) {e : ℝ} (he : 0 < e) :
    |(std (part x) : HReal) - x| < std e := by
  obtain ⟨B, hb⟩ := bounded hx
  let A := {a : ℝ | std a ≤ x}
  have ne : A.Nonempty := by
    refine ⟨-B, ?_⟩
    change Scale.stdRingHom (-B) ≤ x
    rw [map_neg]
    exact (abs_le.mp hb).1
  have ba : BddAbove A := ⟨B, fun _ ha => std_iff.mp (le_trans ha (abs_le.mp hb).2)⟩
  have upper : x < std (part x + e) := by
    apply lt_of_not_ge
    intro h
    have hh : part x + e ≤ part x := le_csSup ba (show part x + e ∈ A from h)
    linarith
  have lower : std (part x - e) < x := by
    apply lt_of_not_ge
    intro h
    have hh : part x ≤ part x - e :=
      csSup_le ne (fun _ ha => std_iff.mp (le_trans ha h))
    linarith
  rw [std_add] at upper
  rw [ssub] at lower
  rw [abs_lt]
  constructor <;> linarith

theorem tiny_of_small {x : HReal} (h : ∀ e : ℝ, 0 < e → |x| < std e) : Much 2 x 1 := by
  rintro ⟨n, hn⟩
  rw [abs_of_pos (by norm_num : (0 : HReal) < 2), max_self, abs_one] at hn
  have bound := h ((2 ^ n : ℝ)⁻¹) (by positivity)
  change _ < Scale.stdRingHom ((2 ^ n)⁻¹) at bound
  rw [map_inv₀, map_pow, map_ofNat] at bound
  have pos : 0 < (2 : HReal) ^ n := by positivity
  have low := mul_lt_mul_of_pos_left bound pos
  rw [mul_inv_cancel₀ pos.ne'] at low
  exact not_lt_of_ge hn low

theorem small_of_tiny {g x : HReal} (h : Much g x 1) {e : ℝ} (he : 0 < e) :
    |x| < std e := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / e) (by norm_num : (1 : ℝ) < 2)
  apply lt_of_not_ge
  intro hle
  apply h
  refine ⟨n, ?_⟩
  rw [abs_one]
  have a := std_le ((div_lt_iff₀ he).mp hn).le
  change Scale.stdRingHom 1 ≤ Scale.stdRingHom (2 ^ n * e) at a
  rw [map_one, map_mul, map_pow, map_ofNat] at a
  exact a.trans (mul_le_mul (pow_le_pow_left₀ (by norm_num) (le_max_left _ _) _) hle
    (std_le he.le) (by positivity))

theorem residue_approx (G : Scale) {x : HReal} (h : ModV4 G x) :
    AlmostEq G.v x (resV4 G x).val := by
  have ok (p : ∃ z ∈ G.coefficient, AlmostEq G.v x z) : AlmostEq G.v x p.choose := p.choose_spec.2
  unfold resV4 Scale.R.val Scale.R
  split
  · generalize_proofs
    apply ok
  · contradiction

theorem diff_mod (G : Scale) {u v : HReal} (hu : Grow 2 u 1) (hv : Grow 2 v 1) :
    ModV4 G |u-v| := by
  obtain ⟨B, hb⟩ := bounded hu
  obtain ⟨D, hd⟩ := bounded hv
  obtain ⟨n, hn⟩ := (G.mod_std (B+D)).1
  refine ⟨n, ?_⟩
  rw [abs_abs]
  have h := (abs_sub u v).trans (add_le_add hb hd)
  rw [← std_add] at h
  exact h.trans ((le_abs_self _).trans hn)

theorem diff_close (G : Scale) {u v : HReal} (hu : Grow 2 u 1) (hv : Grow 2 v 1) :
    AlmostEq 2 (std |part u - part v| : HReal) (resV4 G |u-v|).val := by
  apply tiny_of_small
  intro e he
  have ep : 0 < e / 3 := by positivity
  have a := part_close hu ep
  have b := part_close hv ep
  have c := small_of_tiny (residue_approx G (diff_mod G hu hv)) ep
  have d := abs_abs_sub_abs_le_abs_sub ((std (part u) : HReal) - std (part v)) (u-v)
  have sum : (std (e/3) : HReal) + std (e/3) + std (e/3) = std e := by
    rw [← std_add, ← std_add]
    congr 1
    ring
  rw [sabs, ssub]
  have z : |((std (part u) : HReal) - std (part v)) - (u-v)| < std (e/3) + std (e/3) := by
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans_lt (add_lt_add a b)
  exact (abs_sub_le _ |u-v| _).trans_lt ((add_lt_add (d.trans_lt z) c).trans_eq sum)

end Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6.Line
