import Conjectures.Cuts.Refute9e8c2ffb8ea7d326dff20041.Setup

/- One normalized scale-valued measure seeing every standard coordinate. -/

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open scoped Classical

namespace WriteObstruction
namespace GeometricMass

open GermKit

variable {G : Scale} {I : Obj.{0}}

/-- A finite choice which satisfies every feasible initial segment up to the cap. -/
lemma selectInterval (l u : ℕ → ℝ) (cap : ℕ) :
    ∃ y : ℝ, ∀ n ≤ cap, (∀ a ≤ n, ∀ b ≤ n, l a ≤ u b) → l n ≤ y ∧ y ≤ u n := by
  let good (n : ℕ) := ∀ a ≤ n, ∀ b ≤ n, l a ≤ u b
  let k := Nat.findGreatest good cap
  obtain ⟨a, ha, hmax⟩ := (Finset.range (k + 1)).exists_max_image l
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  refine ⟨l a, fun n hn h => ?_⟩
  have hnk : n ≤ k := Nat.le_findGreatest (P := good) hn h
  have hk : good k := Nat.findGreatest_spec (P := good) hn h
  exact ⟨hmax n (Finset.mem_range.mpr (Nat.lt_succ_of_le hnk)),
    hk a (Nat.le_of_lt_succ (Finset.mem_range.mp ha)) n hnk⟩

lemma getAt {j : Stage} {i : I} {d : Sample → P751.Dyn}
    (r : Reidx j) (hd : g r.stage d = payload i) (t : Sample → P751.Dyn → ℝ) :
    get (g j t) i = germ r.stage (fun s => t (r s) (d s)) := by
  rw [P751.get, ← hd, ← g_reidx r t]
  rfl

/-- Countable interpolation on an entire internal family at one common stage. -/
theorem codedBetween (l u : ℕ → I → Hy ℝ)
    (hl : ∀ n, Coded (l n)) (hu : ∀ n, Coded (u n))
    (h : ∀ a b i, l a i ≤ u b i) :
    ∃ y : I → Hy ℝ, Coded y ∧ ∀ i n, l n i ≤ y i ∧ y i ≤ u n i := by
  choose t ht using fun n => get_rep (hl n)
  choose v hv using fun n => get_rep (hu n)
  obtain ⟨j, hj⟩ := Stage.sequence_bound fun n => (support (t n)).joint (support (v n))
  choose L hL using fun n => support_le ((Stage.le_joint_left _ _).trans (hj n))
  choose U hU using fun n => support_le ((Stage.le_joint_right _ _).trans (hj n))
  choose F hF using fun (s : Sample) (d : P751.Dyn) =>
    selectInterval (fun n => L n s d) (fun n => U n s d) s.idx
  refine ⟨_, get_code I (g j F), fun i n => ?_⟩
  let r := Reidx.grow (Stage.le_joint_left j (support (payload i)))
  obtain ⟨d, hd⟩ := support_le (d := payload i) (j := r.stage) (Stage.le_joint_right ..)
  have lo (a : ℕ) : l a i = germ r.stage (fun s => L a (r s) (d s)) := by
    rw [← ht a i, ← hL a, getAt r hd]
  have hi (b : ℕ) : u b i = germ r.stage (fun s => U b (r s) (d s)) := by
    rw [← hv b i, ← hU b, getAt r hd]
  have cap : ∀ᶠ s in base j, n ≤ s.idx := ShelfModel.idx_ge (fun _ => n)
  have ok : ∀ᶠ s in base r.stage, ∀ a ∈ Finset.range (n + 1), ∀ b ∈ Finset.range (n + 1),
      L a (r s) (d s) ≤ U b (r s) (d s) := by
    apply (Finset.eventually_all _).mpr
    intro a _
    apply (Finset.eventually_all _).mpr
    intro b _
    have hab := h a b i
    rw [lo, hi, gle] at hab
    exact hab
  rw [lo, hi, getAt r hd, gle, gle, ← eventually_and]
  filter_upwards [move r cap, ok] with s hs hgood
  exact hF (r s) (d s) n hs fun a ha b hb =>
    hgood a (Finset.mem_range.mpr (Nat.lt_succ_of_le ha)) b
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hb))

lemma codedEval (f : Arr I HReal) : Coded (fun i : I => ieval f i) := by
  have h := (eval_enc f).map (dyn (fun x : ℝ => x))
  unfold Coded
  convert h using 1
  funext i
  obtain ⟨j, v, hv⟩ := hy_single_germ (ieval f i)
  dsimp only
  rw [payFixed _ hv.symm, ← hv]
  simp only [germ, Equiv.apply_symm_apply, pay, GermKit.G.map_g, dyn_mk]

lemma residueOf {z : Hy ℝ} {x : G.R} (h : G.EqMod z x.val) :
    G.Mod z ∧ res G z = x := by
  have hm : G.Mod z := by
    simpa only [sub_add_cancel] using mod_add
      (mod_of_tiny (show G.Tiny (z - x.val) from h)) (show G.Mod x.val from mod_mem x.property)
  refine ⟨hm, ?_⟩
  apply Subtype.ext
  by_contra hn
  apply nontiny_mem (G.coefficient.sub_mem (res G z).property x.property) (sub_ne_zero.mpr hn)
  change G.Tiny ((res G z).val - x.val)
  rw [show (res G z).val - x.val = z - x.val + -(z - (res G z).val) by ring]
  exact tiny_add h (tiny_neg (res_approx hm))

lemma globalRep {x : I → G.R} (h : Global x) :
    ∃ z : I → Hy ℝ, Coded z ∧ ∀ i, G.Mod (z i) ∧ res G (z i) = x i := by
  obtain ⟨f, hf⟩ := h
  exact ⟨_, codedEval f, fun i => residueOf (hf i)⟩

theorem globalBetween (l u : ℕ → I → G.R)
    (hl : ∀ n, Global (l n)) (hu : ∀ n, Global (u n))
    (h : ∀ a b i, l a i < u b i) :
    ∃ y : I → G.R, Global y ∧ ∀ i n, l n i ≤ y i ∧ y i ≤ u n i := by
  choose L hL eL using fun n => globalRep (hl n)
  choose U hU eU using fun n => globalRep (hu n)
  have hle (a b : ℕ) (i : I) : L a i ≤ U b i := by
    by_contra! hlt
    have he := P751.compare (eU b i).1 (eL a i).1 hlt.le
    rw [(eU b i).2, (eL a i).2] at he
    exact (h a b i).not_ge he
  obtain ⟨z, hz, hb⟩ := codedBetween L U hL hU hle
  have hm (i : I) : G.Mod (z i) := by
    have hsub := mod_le (mod_sub (eU 0 i).1 (eL 0 i).1)
      (sub_nonneg.mpr (hb i 0).1) (sub_le_sub (hb i 0).2 le_rfl)
    simpa only [sub_add_cancel] using mod_add hsub (eL 0 i).1
  refine ⟨fun i => res G (z i), ?_, fun i n => ?_⟩
  · obtain ⟨f, hf⟩ := hz.arr
    exact ⟨f, fun i => by rw [← hf]; exact res_approx (hm i)⟩
  · rw [← (eL n i).2, ← (eU n i).2]
    exact ⟨P751.compare (eL n i).1 (hm i) (hb i n).1,
      P751.compare (hm i) (eU n i).1 (hb i n).2⟩

lemma globalOf {z : I → Hy ℝ} {x : I → G.R} (hz : Coded z)
    (h : ∀ i, G.EqMod (z i) (x i).val) : Global x := by
  obtain ⟨f, hf⟩ := hz.arr
  exact ⟨f, fun i => by rw [← hf]; exact h i⟩

lemma globalConst (I : Obj.{0}) (a : G.R) : Global (fun _ : I => a) :=
  globalOf (Coded.const I a.val) fun _ => eqMod_refl _

lemma globalAdd {x y : I → G.R} (hx : Global x) (hy : Global y) :
    Global (fun i => x i + y i) := by
  obtain ⟨f, hf⟩ := hx
  obtain ⟨g, hg⟩ := hy
  refine globalOf ((codedEval f).map₂ (codedEval g) (fun a b : ℝ => a + b)) fun i => ?_
  change G.Tiny (ieval f i + ieval g i - ((x i).val + (y i).val))
  rw [add_sub_add_comm]
  exact tiny_add (hf i) (hg i)

lemma globalMul (a : G.R) {x : I → G.R} (hx : Global x) :
    Global (fun i => a * x i) := by
  obtain ⟨f, hf⟩ := hx
  refine globalOf ((Coded.const I a.val).map₂ (codedEval f) (fun b c : ℝ => b * c)) fun i => ?_
  change G.Tiny (a.val * ieval f i - a.val * (x i).val)
  rw [← mul_sub, mul_comm]
  exact tiny_mul_mod (hf i) (mod_mem a.property)

end GeometricMass
end WriteObstruction

end

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open scoped Classical

namespace WriteObstruction
namespace GeometricMass

open GermKit

variable {G : Scale} {I : Obj.{0}}

def ratio (G : Scale) : G.R := (res G G.v)⁻¹

lemma scaleMod (G : Scale) : G.Mod G.v :=
  mod_iff.mpr ⟨1, by rw [pow_one, abs_of_pos (v_pos G)]⟩

lemma baseBound (G : Scale) : 2 ≤ (res G G.v).val := by
  have h2 : (2 : Hy ℝ) = (1 + 1 : G.R).val := by
    change (2 : Hy ℝ) = 1 + 1
    norm_num
  rw [h2]
  have h := P751.compare (mod_mem (1 + 1 : G.R).property) (scaleMod G)
    (show (1 + 1 : G.R).val ≤ G.v by rw [← h2]; exact two_le_v G)
  change res G (1 + 1 : G.R).val ≤ res G G.v at h
  rwa [res_val] at h

lemma ratioPos (G : Scale) : 0 < ratio G :=
  inv_pos.mpr (show (0 : Hy ℝ) < (res G G.v).val from lt_of_lt_of_le (by norm_num) (baseBound G))

lemma ratioLt (G : Scale) : ratio G < 1 :=
  inv_lt_one_of_one_lt₀
    (show (1 : Hy ℝ) < (res G G.v).val from lt_of_lt_of_le (by norm_num) (baseBound G))

lemma modPow {x : Hy ℝ} (hx : G.Mod x) (n : ℕ) : G.Mod (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact mod_one G
  | succ n ih => rw [pow_succ]; exact mod_mul ih hx

/-- The powers of the residue base dominate every moderate hyperreal. -/
lemma dominates {a : Hy ℝ} (ha : G.Mod a) :
    ∃ n : ℕ, a < (res G G.v).val ^ n := by
  let b := (res G G.v).val
  have hb : 2 ≤ b := baseBound G
  have h1 : 1 < b := lt_of_lt_of_le (by norm_num) hb
  have hv : G.v ≤ b ^ 2 := by
    have h := (tiny_iff.mp (show G.Tiny (G.v - b) from res_approx (scaleMod G))) 0
    rw [pow_zero, inv_one] at h
    calc
      G.v ≤ 1 + b := (sub_lt_iff_lt_add.mp (abs_lt.mp h).2).le
      _ ≤ b + b := add_le_add h1.le le_rfl
      _ = b * 2 := (mul_two b).symm
      _ ≤ b ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_left hb (zero_le_one.trans h1.le)
  obtain ⟨k, hk⟩ := mod_iff.mp ha
  refine ⟨2 * k + 1, ?_⟩
  have he : a ≤ b ^ (2 * k) := by
    rw [pow_mul]
    exact (le_abs_self a).trans (hk.trans (pow_le_pow_left₀ (v_pos G).le hv k))
  exact he.trans_lt (pow_lt_pow_right₀ h1 (Nat.lt_succ_self _))

lemma decayHy {a : Hy ℝ} (ha : G.Mod a) {b : G.R} (hb : 0 < b) :
    ∃ n : ℕ, a * (ratio G ^ n).val < b.val := by
  have hp : 0 < b.val := hb
  have hm : G.Mod (a / b.val) := by
    rw [div_eq_mul_inv]
    exact mod_mul ha (mod_mem (G.coefficient.inv_mem b.property))
  obtain ⟨n, hn⟩ := dominates hm
  refine ⟨n, ?_⟩
  change a * ((res G G.v).val⁻¹ ^ n) < b.val
  rw [inv_pow, mul_inv_lt_iff₀ (pow_pos (lt_of_lt_of_le (by norm_num) (baseBound G)) n),
    mul_comm b.val]
  exact (div_lt_iff₀ hp).mp hn

lemma decay (a : G.R) {b : G.R} (hb : 0 < b) :
    ∃ n : ℕ, a * ratio G ^ n < b :=
  decayHy (a := a.val) (mod_mem a.property) hb

lemma vanishTest (s : Obs G) {x : G.R} (hx : 0 ≤ x) :
    s.Vanish x ↔ ∀ d : ℕ, s.q.v ^ d * x.val < s.unit.val := by
  have hu : 0 < s.unit.val := s.pos
  have hx' : 0 ≤ x.val := hx
  change (¬ ∃ d : ℕ, |s.unit.val| ≤ max 2 |s.q.v| ^ d * |x.val|) ↔ _
  simp only [abs_of_pos hu, abs_of_pos (v_pos s.q), max_eq_right (two_le_v s.q),
    abs_of_nonneg hx', not_exists, not_le]

/-- Standard truncations determine at most one coefficient-field value. -/
def Fits (S : ℕ → G.R) (m : G.R) : Prop :=
  ∃ c : G.R, ∀ n, S n - c * ratio G ^ n ≤ m ∧ m ≤ S n + c * ratio G ^ n

variable {S T : ℕ → G.R} {x y : G.R}

lemma Fits.sub (hx : Fits S x) (hy : Fits T y) :
    Fits (fun n => S n - T n) (x - y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨a + b, fun n => ?_⟩
  rw [add_mul]
  constructor <;> linarith only [(ha n).1, (ha n).2, (hb n).1, (hb n).2]

lemma Fits.add (hx : Fits S x) (hy : Fits T y) :
    Fits (fun n => S n + T n) (x + y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨a + b, fun n => ?_⟩
  rw [add_mul]
  constructor <;> linarith only [(ha n).1, (ha n).2, (hb n).1, (hb n).2]

lemma Fits.lower (hx : Fits S x) (k : ℕ) (h : ∀ n ≥ k, y ≤ S n) : y ≤ x := by
  obtain ⟨c, hc⟩ := hx
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨n, hn⟩ := decay (c * ratio G ^ k) hε
  rw [mul_assoc, ← pow_add] at hn
  linarith only [h (k + n) (Nat.le_add_right _ _), (hc (k + n)).1, hn]

lemma Fits.mono (hx : Fits S x) (hy : Fits T y) (h : ∀ n, S n ≤ T n) : x ≤ y :=
  sub_nonneg.mp ((hy.sub hx).lower 0 fun n _ => sub_nonneg.mpr (h n))

lemma Fits.unique (hx : Fits S x) (hy : Fits S y) : x = y :=
  le_antisymm (hx.mono hy fun _ => le_rfl) (hy.mono hx fun _ => le_rfl)

/-- Vanishing is closed under limits with a geometric remainder. -/
lemma Fits.vanish (hx : Fits S x) (s : Obs G) (hS : ∀ n, 0 ≤ S n)
    (hv : ∀ n, s.Vanish (S n)) : s.Vanish x := by
  have hx0 := hx.lower 0 (y := 0) fun n _ => hS n
  rw [vanishTest s hx0]
  intro d
  obtain ⟨c, hc⟩ := hx
  have hq : G.Mod s.q.v := s.le
  have hu : 0 < s.unit / (1 + 1) := div_pos s.pos (by positivity)
  obtain ⟨n, hn⟩ := decayHy (mod_mul (modPow hq d) (show G.Mod c.val from mod_mem c.property)) hu
  change s.q.v ^ d * c.val * (ratio G ^ n).val < s.unit.val / (1 + 1) at hn
  have hh := (vanishTest s (hS n)).mp (hv n) (d + 1)
  rw [pow_succ, mul_right_comm] at hh
  have hp := pow_pos (v_pos s.q) d
  have hsn : 0 ≤ (S n).val := hS n
  have hhalf := mul_le_mul_of_nonneg_left (two_le_v s.q) (mul_nonneg hp.le hsn)
  have hub : x.val ≤ (S n).val + c.val * (ratio G ^ n).val := (hc n).2
  have ht := mul_le_mul_of_nonneg_left hub hp.le
  rw [mul_add, ← mul_assoc] at ht
  rw [lt_div_iff₀ (by positivity)] at hn
  linarith only [hh, hhalf, ht, hn]

end GeometricMass
end WriteObstruction

end

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open scoped Classical

namespace WriteObstruction
namespace GeometricMass

open GermKit

variable {G : Scale} {I : Obj.{0}}

def weights (u : ℕ → G.R) (n : ℕ) : G.R :=
  (1 - ratio G) * ratio G ^ n / u n

def trunc (u x : ℕ → G.R) (n : ℕ) : G.R :=
  ∑ k ∈ Finset.range n, weights u k * x k

variable {u x y : ℕ → G.R}

lemma weightsPos (hu : ∀ n, 0 < u n) (n : ℕ) : 0 < weights u n :=
  div_pos (mul_pos (sub_pos.mpr (ratioLt G)) (pow_pos (ratioPos G) n)) (hu n)

lemma weightsUnit (hu : ∀ n, 0 < u n) (n : ℕ) :
    weights u n * u n = (1 - ratio G) * ratio G ^ n :=
  div_mul_cancel₀ _ (hu n).ne'

lemma truncSucc (u x : ℕ → G.R) (n : ℕ) :
    trunc u x (n + 1) = trunc u x n + weights u n * x n :=
  Finset.sum_range_succ _ _

lemma truncUnit (hu : ∀ n, 0 < u n) (n : ℕ) :
    trunc u u n = 1 - ratio G ^ n := by
  induction n with
  | zero => simp [trunc]
  | succ n ih =>
    rw [truncSucc, ih, weightsUnit hu, pow_succ]
    ring

lemma truncMono (hu : ∀ n, 0 < u n) (hx : ∀ n, 0 ≤ x n) :
    Monotone (trunc u x) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [truncSucc]
  exact le_add_of_nonneg_right (mul_nonneg (weightsPos hu n).le (hx n))

lemma truncUpper (hu : ∀ n, 0 < u n) {c : G.R} (hx : ∀ n, x n ≤ c * u n) :
    Antitone (fun n => trunc u x n + c * ratio G ^ n) := by
  apply antitone_nat_of_succ_le
  intro n
  have h := mul_le_mul_of_nonneg_left (hx n) (weightsPos hu n).le
  rw [mul_left_comm (weights u n) c, weightsUnit hu] at h
  rw [truncSucc, pow_succ]
  linarith only [h]

lemma truncBound (hu : ∀ n, 0 < u n) {c : G.R} (hc : 0 ≤ c)
    (hx : ∀ n, 0 ≤ x n ∧ x n ≤ c * u n) (a b : ℕ) :
    trunc u x a ≤ trunc u x b + c * ratio G ^ b := by
  have hm := truncMono hu (x := x) fun n => (hx n).1
  have ha := truncUpper hu (x := x) (c := c) fun n => (hx n).2
  rcases le_total a b with h | h
  · exact (hm h).trans (le_add_of_nonneg_right (mul_nonneg hc (pow_nonneg (ratioPos G).le _)))
  · exact (le_add_of_nonneg_right (mul_nonneg hc (pow_nonneg (ratioPos G).le _))).trans (ha h)

lemma truncGlobal (u : ℕ → G.R) (X : I → ℕ → G.R)
    (g : ∀ n, Global (fun i => X i n)) (n : ℕ) :
    Global (fun i => trunc u (X i) n) := by
  induction n with
  | zero => simpa only [trunc, Finset.range_zero, Finset.sum_empty] using globalConst I (0 : G.R)
  | succ n ih =>
    simp only [truncSucc]
    exact globalAdd ih (globalMul (weights u n) (g n))

/-- A common internal representative for the limits, with standard error bounds. -/
lemma familyFits (hu : ∀ n, 0 < u n) (X : I → ℕ → G.R) (c : G.R) (hc : 0 ≤ c)
    (b : ∀ i n, 0 ≤ X i n ∧ X i n ≤ c * u n)
    (g : ∀ n, Global (fun i => X i n)) :
    ∃ z : I → G.R, Global z ∧ ∀ i, Fits (trunc u (X i)) (z i) := by
  let l (n : ℕ) (i : I) := trunc u (X i) n + -((c + 1) * ratio G ^ n)
  let h (n : ℕ) (i : I) := trunc u (X i) n + (c + 1) * ratio G ^ n
  have gl (n : ℕ) : Global (l n) := globalAdd (truncGlobal u X g n) (globalConst I _)
  have gh (n : ℕ) : Global (h n) := globalAdd (truncGlobal u X g n) (globalConst I _)
  have sep (a d : ℕ) (i : I) : l a i < h d i := by
    have hp := mul_pos (add_pos_of_nonneg_of_pos hc zero_lt_one) (pow_pos (ratioPos G) a)
    have hle := truncBound hu hc (b i) a d
    dsimp only [l, h]
    linarith only [hp, hle, pow_pos (ratioPos G) d]
  obtain ⟨z, gz, hz⟩ := globalBetween l h gl gh sep
  refine ⟨z, gz, fun i => ⟨c + 1, fun n => ?_⟩⟩
  rw [sub_eq_add_neg]
  exact hz i n

def massOf (u x : ℕ → G.R) : G.R :=
  if h : ∃ m, Fits (trunc u x) m then h.choose else 0

lemma massOf_eq {m : G.R} (hm : Fits (trunc u x) m) : massOf u x = m := by
  have h : ∃ a, Fits (trunc u x) a := ⟨_, hm⟩
  rw [massOf, dite_eq_left h]
  exact Fits.unique h.choose_spec hm

lemma massFits (hu : ∀ n, 0 < u n) (hx : Bounded u x) :
    Fits (trunc u x) (massOf u x) := by
  obtain ⟨c, hc, b⟩ := hx
  obtain ⟨z, _, hz⟩ := familyFits (I := fixed Unit) hu (fun _ => x) c hc
    (fun _ => b) (fun n => globalConst _ (x n))
  rw [massOf_eq (hz (std ()))]
  exact hz (std ())

lemma massGlobal (hu : ∀ n, 0 < u n) (X : I → ℕ → G.R) (c : G.R) (hc : 0 ≤ c)
    (b : ∀ i n, 0 ≤ X i n ∧ X i n ≤ c * u n)
    (g : ∀ n, Global (fun i => X i n)) :
    Global (fun i => massOf u (X i)) := by
  obtain ⟨z, gz, hz⟩ := familyFits hu X c hc b g
  have he (i : I) : massOf u (X i) = z i :=
    (massFits hu (x := X i) ⟨c, hc, b i⟩).unique (hz i)
  rwa [funext he]

end GeometricMass
end WriteObstruction

end

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open scoped Classical

namespace WriteObstruction
namespace GeometricMass

open GermKit

variable {G : Scale} {I : Obj.{0}}

variable {u x y : ℕ → G.R}

lemma massUnit (hu : ∀ n, 0 < u n) : massOf u u = 1 := by
  apply massOf_eq
  refine ⟨1, fun n => ?_⟩
  rw [truncUnit hu, one_mul, sub_add_cancel]
  exact ⟨(sub_le_self _ (pow_nonneg (ratioPos G).le n)).trans
    (sub_le_self _ (pow_nonneg (ratioPos G).le n)), le_rfl⟩

lemma massZero (u : ℕ → G.R) : massOf u (fun _ => 0) = 0 := by
  apply massOf_eq
  exact ⟨0, fun n => by simp [trunc]⟩

lemma massAdd (hu : ∀ n, 0 < u n) (hx : Bounded u x) (hy : Bounded u y) :
    massOf u (fun n => x n + y n) = massOf u x + massOf u y := by
  apply massOf_eq
  unfold trunc
  simpa only [trunc, mul_add, Finset.sum_add_distrib] using
    (massFits hu hx).add (massFits hu hy)

lemma massMono (hu : ∀ n, 0 < u n) (hx : Bounded u x) (hy : Bounded u y)
    (h : ∀ n, x n ≤ y n) : massOf u x ≤ massOf u y :=
  (massFits hu hx).mono (massFits hu hy) fun _ =>
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (weightsPos hu i).le

lemma massDetect (hu : ∀ n, 0 < u n) (s : Obs G) (hx : Bounded u x) (hy : Bounded u y)
    (h : ∀ n, x n ≤ y n) :
    s.Vanish (massOf u y - massOf u x) ↔ ∀ n, s.Vanish (weights u n * (y n - x n)) := by
  let z (n : ℕ) := y n - x n
  have hz (n : ℕ) : 0 ≤ z n := sub_nonneg.mpr (h n)
  have hf : Fits (trunc u z) (massOf u y - massOf u x) := by
    unfold trunc
    simpa only [trunc, z, mul_sub, Finset.sum_sub_distrib] using
      (massFits hu hy).sub (massFits hu hx)
  have ht (n : ℕ) : 0 ≤ weights u n * z n := mul_nonneg (weightsPos hu n).le (hz n)
  have hp (n : ℕ) : 0 ≤ trunc u z n := Finset.sum_nonneg fun k _ => ht k
  constructor
  · intro hv n
    have hle : weights u n * z n ≤ massOf u y - massOf u x := by
      apply hf.lower (n + 1)
      intro k hk
      rw [trunc]
      exact Finset.single_le_sum (fun i _ => ht i) (Finset.mem_range.mpr hk)
    exact (P751.vanish s _).mpr
      (small_mono ((P751.vanish s _).mp hv) (ht n) hle)
  · intro hv
    apply hf.vanish s hp
    intro n
    apply (P751.vanish s _).mpr
    induction n with
    | zero =>
      rw [show trunc u z 0 = 0 by simp [trunc]]
      exact small_of_tiny s (by
        change G.Tiny 0
        simpa only [sub_self] using (show G.Tiny (0 - 0) from eqMod_refl 0))
    | succ n ih =>
      rw [truncSucc]
      exact small_add ih ((P751.vanish s _).mp (hv n))

end GeometricMass

open GeometricMass in
theorem weighting_exists (G : Scale) (u : ℕ → G.R) (hu : ∀ n, 0 < u n) :
    Nonempty (Weighting G u) := by
  refine ⟨{
    w := weights u
    pos := weightsPos hu
    mass := massOf u
    unit := massUnit hu
    zero := massZero u
    add := massAdd hu
    mono := massMono hu
    detect := fun s => massDetect hu s
    global := fun X c hc b g => massGlobal hu X c hc b g
  }⟩

end WriteObstruction

end
