import Conjectures.Bsd.ClosureExportRadcomMegaC14C15

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM/C14/Compare/{Constants,Slip,Surrogate,Woven,Bands,Proof}.
   Constants and Slip follow the local precompile port. -/

noncomputable section
namespace Conjectures.Bsd.RankLowerIndependentRational.MixStage.Compare
open Filter
open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedC03.Sheet (Cut)
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.MegaC14C15
open Conjectures.Bsd.MegaC14C15.Sheet (Back)
open Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.MegaC14C15.LitMult
open Conjectures.Bsd.SeedC04 (GoodSet)
open Conjectures.Bsd.SeedC07 (logPrime)
open Conjectures.Bsd.MegaC14C15.Sheet (cutRmul)

def τ : ℝ := 1 / 10^100

/-- Depth fraction on vertical packets in grids. -/
def δ : ℝ := τ^2 / 10

/-- Depth fraction in surrogate. -/
def σ : ℝ := τ - τ^2

/-- Depth fraction per placement in a pack of twenty. -/
def pack : ℝ := (1 - σ) / 20

lemma τ_pos : 0 < τ := by unfold τ; positivity
lemma τ_small : τ < 1 / 10^90 := by norm_num [τ]
lemma δ_pos : 0 < δ := by unfold δ τ; positivity
lemma δ_lt_σ : δ < σ := by norm_num [σ, δ, τ]
lemma σ_pos : 0 < σ := by norm_num [σ, τ]
lemma σ_lt_τ : σ < τ := by norm_num [σ, τ]
lemma τ_lt_pack : τ < pack := by norm_num [pack, σ, τ]
lemma pack_pos : 0 < pack := by norm_num [pack, σ, τ]
lemma pack_small : pack < 1 / 20 := by norm_num [pack, σ, τ]
lemma pack_eq : 20 * pack + σ = 1 := by norm_num [pack, σ, τ]
lemma σ_lt_one : σ < 1 := by norm_num [σ, τ]
lemma δ_lt_one : δ < 1 := by norm_num [δ, τ]

/-- Error tolerance after surrogate replacement. -/
def tol : ℝ := 1 / 10^90

section
variable {L : Type*} [ValLat L] [IsModularLattice L]
variable {d p q w x x' y y' : L}

private lemma one_slip (h : x ≤ (d ⊓ y) ⊔ p) :
    gap (d ⊓ (x ⊔ p)) (y ⊔ q) ≤ gap (d ⊓ p) q := by
  refine (gap_mono_left (y := y ⊔ (d ⊓ p)) ?_ _).trans (gap_sup_left_le ..)
  calc
    d ⊓ (x ⊔ p) ≤ d ⊓ (p ⊔ (d ⊓ y)) :=
      inf_le_inf_left _ <| sup_le (sup_comm _ p ▸ h) le_sup_left
    _ = d ⊓ p ⊔ (d ⊓ y) := (inf_sup_assoc_of_le _ inf_le_left).symm
    _ ≤ _ := sup_le le_sup_right (inf_le_right.trans le_sup_left)

private lemma two_slips (h : x ≤ (d ⊓ y) ⊔ p) (h' : x' ≤ (d ⊓ y') ⊔ p)
    (hw : (y ⊔ q) ⊓ (y' ⊔ q) ≤ w ⊔ q) :
    gap (d ⊓ ((x ⊓ x') ⊔ p)) (d ⊓ (w ⊔ q)) ≤ 2 * gap (d ⊓ p) q := by
  let a := d ⊓ ((x ⊓ x') ⊔ p)
  rw [gap_eq, ← inf_assoc, inf_eq_left.mpr inf_le_left, ← gap_eq, two_mul]
  refine (gap_mono (x := a) (y := _ ⊓ _) ?_ hw).trans <|
    (gap_inf_le ..).trans (add_le_add (one_slip h) (one_slip h'))
  exact le_inf (inf_le_inf_left _ <| sup_le_sup_right inf_le_left _)
    (inf_le_inf_left _ <| sup_le_sup_right inf_le_right _)

theorem slip
    (h : x ≤ (d ⊓ y) ⊔ p)
    (h' : x' ≤ (d ⊓ y') ⊔ p)
    (hw : (y ⊔ q) ⊓ (y' ⊔ q) ≤ w ⊔ q)
    (hspan : w ≤ (d ⊓ w) ⊔ q) :
    gap ((x ⊓ x') ⊔ p) (w ⊔ p) ≤
      2 * gap (d ⊓ p) q + gap (d ⊓ q) p := by
  have hdp : (x ⊓ x') ⊔ p ≤ d ⊔ p := sup_le
    (inf_le_left.trans <| h.trans <| sup_le_sup_right inf_le_left _) le_sup_right
  have hm : gap (d ⊓ ((x ⊓ x') ⊔ p)) (w ⊔ p) ≤ _ :=
    (gap_triangle ..).trans (add_le_add (two_slips h h' hw) (one_slip hspan))
  replace hm := (gap_sup_right_le _ _ p).trans hm
  rwa [sup_assoc, sup_idem, inf_comm d, inf_sup_assoc_of_le _ le_sup_right,
    inf_eq_left.mpr hdp] at hm

end

theorem converge {L : Type*} [ValLat L] {x y z z' w : L} {r : ℝ}
    (hr : 1/10^82 ≤ r) (hx : len x ≤ 0.0013 * r) (hy : x ≤ y)
    (hz : 0.0009 * r ≤ len (x ⊓ z)) (hz' : 0.00081 * r ≤ len (x ⊓ z'))
    (hg : gap (z ⊓ z') w ≤ tol) :
    0.0001 * r ≤ len (y ⊓ w) := by
  let u := x ⊓ z ⊓ (x ⊓ z')
  have h : 0.00041 * r ≤ len u := by
    have hl : len (x ⊓ z ⊔ x ⊓ z') ≤ len x :=
      len_mono (sup_le inf_le_left inf_le_left)
    unfold u
    linarith [len_val (x ⊓ z) (x ⊓ z')]
  have hu : u ≤ z ⊓ z' := inf_le_inf inf_le_right inf_le_right
  have hu' : u ≤ y := inf_le_left.trans (inf_le_left.trans hy)
  have hg' := (gap_mono_left hu w).trans hg
  rw [gap, tol] at hg'
  exact le_trans (by linarith : _ ≤ len (u ⊓ w)) (len_mono (inf_le_inf_right w hu'))


structure Replacement {L : Type*} [ValLat L] (a b w : L) where
  cone : L
  p : L
  q : L
  u : L
  v : L
  left : a ≤ (cone ⊓ u) ⊔ p
  right : b ≤ (cone ⊓ v) ⊔ p
  joint : (u ⊔ q) ⊓ (v ⊔ q) ≤ w ⊔ q
  spectator : w ≤ (cone ⊓ w) ⊔ q
  first : gap (cone ⊓ p) q ≤ σ * tol / 3
  second : gap (cone ⊓ q) p ≤ σ * tol / 3
  ratio : gap ((a ⊓ b) ⊔ p) (w ⊔ p) = σ * gap (a ⊓ b) w

set_option maxRecDepth 4096 in
theorem replace {L : Type*} [ValLat L] [IsModularLattice L] {a b w : L}
    (r : Replacement a b w) : gap (a ⊓ b) w ≤ tol := by
  apply le_of_mul_le_mul_left _ σ_pos
  rw [← r.ratio]
  refine (slip r.left r.right r.joint r.spectator).trans ?_
  linear_combination 2*r.first + r.second

/-- Two intersections measured on a common normalized cut lattice.
    The denominator is the total mass of the host, before restriction. -/
structure Weave (total inside : ℝ) where
  L : Type 1
  [valuation : ValLat L]
  [modular : IsModularLattice L]
  x : L
  y : L
  a : L
  b : L
  w : L
  mass : ℝ
  pos : 0 < mass
  leftLen : ℝ
  rightLen : ℝ
  left : 1 / 10^41 ≤ leftLen
  right : 1 / 10^41 ≤ rightLen
  product : total / mass = leftLen * rightLen
  normalized : len (y ⊓ w) = inside / mass
  bound : len x ≤ 0.0013 * (total / mass)
  subset : x ≤ y
  low : 0.0009 * (total / mass) ≤ len (x ⊓ a)
  high : 0.00081 * (total / mass) ≤ len (x ⊓ b)
  transport : Replacement a b w

theorem woven_hit {total inside : ℝ} (z : Weave total inside) :
    1 / 10000 * total ≤ inside := by
  let _ := z.valuation
  let _ := z.modular
  have lb : 1/10^82 ≤ total / z.mass := by
    rw [z.product]
    calc
      _ = 1/10^41 * (1/10^41 : ℝ) := by norm_num
      _ ≤ _ := mul_le_mul z.left z.right (by positivity) (le_trans (by positivity) z.left)
  apply (div_le_div_iff_of_pos_right z.pos).mp
  rw [mul_div_assoc, ← z.normalized]
  rw [show (1/10000:ℝ) = 0.0001 by norm_num]
  exact converge lb z.bound z.subset z.low z.high (replace z.transport)

variable {T : Tower} {W : Coh} [Coh.Zonal W] {a : ℕ} {gs : GaugeSpec T.E} {M : Mix T W a}

/-- Mass witnesses used before the common-intersection estimate. -/
def AtPrime (gs : GaugeSpec T.E) (M : Mix T W a) (c : ℚ) (x y : Post a)
    (n : ℚ) (q : Nat.Primes) (b : ℝ) (X Y : (Back W.G).Cut) (d : Coord) : Prop :=
  let v := W.place (some q)
  let S := cutRmul (Coh.Place.bar v b (M.host c x n) X)
      (Coh.Place.bar v b (M.host c y ((q.val : ℚ) * n)) Y)
  Nonempty (Weave (Coh.bmass W S) (Coh.bmass W (S ⊓ M.cmpCut gs v b c x y n d q.val)))

theorem hit {c : ℚ} {x y : Post a} {n : ℚ} {q : Nat.Primes} {b : ℝ}
    {X Y : (Back W.G).Cut} {d : Coord} (w : AtPrime gs M c x y n q b X Y d) :
    M.Hit gs c x y n q b X Y d := by
  obtain ⟨z⟩ := w
  exact woven_hit z

def Beams (gs : GaugeSpec T.E) (M : Mix T W a) (Ps : GoodSet) : Prop :=
  ∀ (C R : ℝ), 1 ≤ C → 10^80 * C ≤ 1/10^13 * R →
  ∀ (p p' : Nat.Primes), p ∈ Ps → p' ∈ Ps → p ≠ p' →
  ∀ (c : ℚ) (x y z : Post a), x.Twin y → x.Twin z → y.Twin z →
  ∀ (bank : Translation.Bank W T.E),
    bank.Output gs M Ps C x.lane.1 1 (fun _ : Fin 1 => c) →
    ∀ (n : ℕ), 0 < n → ∃ H : ℝ, 0 < H ∧
    let ρ := min (0.1 * (n : ℝ) * H) 0.0001
    ∀ᶠ q : Nat.Primes in cofinite, q ∈ Ps → ∀ X Y : (Back W.G).Cut,
      M.Admissible gs (W.place (some p)) R c x n X →
      M.Admissible gs (W.place (some p)) R c y ((q.val : ℚ) * (n : ℚ)) Y →
      ∀ d, AtPrime gs M c x y n q (ρ * logPrime q) X Y d

theorem comparison {Ps : GoodSet} [Translates gs M Ps]
    (fresh : ∀ {x y : Post a}, x.Twin y → ∃ z, x.Twin z ∧ y.Twin z)
    (beam : Beams gs M Ps) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ p ∈ Ps, ∀ (c : ℚ) {x y : Post a}, x.Twin y →
      M.Comparable gs (W.place (some p)) R c x y := by
  obtain ⟨C,one,t⟩ := Translates.exists_at (gs := gs) (M := M) (Ps := Ps)
  refine ⟨10^93 * C, ?_⟩
  intro R hR p hp c x y xy
  have big : 10^80 * C ≤ 1/10^13 * R := by
    linear_combination (1/10^13) * hR
  obtain ⟨z,xz,yz⟩ := fresh xy
  obtain ⟨bank,o⟩ := t x.lane.1 (d := 1) (w := 1) zero_lt_one zero_lt_one (fun _ => c)
  obtain ⟨p',hp',ne⟩ := Ps.exists_mem_ne p
  intro n hn
  obtain ⟨H,hH,ev⟩ := beam C R one big p p' hp hp' ne.symm c x y z xy xz yz bank o n hn
  let ρ := min (0.1 * (n : ℝ) * H) 0.0001
  refine ⟨ρ,lt_min (by positivity) (by norm_num), (min_le_right ..).trans (by norm_num),?_⟩
  filter_upwards [ev, Ps.eventually_mem] with q w hq X Y ax ay d
  exact hit (w hq X Y ax ay d)

end Conjectures.Bsd.RankLowerIndependentRational.MixStage.Compare
end
