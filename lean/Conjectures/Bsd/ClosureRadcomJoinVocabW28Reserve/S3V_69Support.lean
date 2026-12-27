import Conjectures.Bsd.WavebC14BackRules
import Conjectures.Bsd.ClosureC15NochainChargeBlocks

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM/C15/{Ranging,Force,ChargeBlocks}. -/

noncomputable section
namespace Conjectures.Bsd.RankLowerIndependentRational.MixStage.Support
open Filter
open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedC03.Sheet (Cut)
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.MegaC14C15
open Conjectures.Bsd.MegaC14C15.Sheet (Back)
open Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.MegaC14C15.LitMult
open Conjectures.Bsd.SeedC07 (logPrime)
open Conjectures.Bsd.MegaC14C15.Sheet (obOrth backKit)

variable {W : Coh}

theorem orth_length {A : W.C.Ob} {U : (Back W.G).Cut} (h : Coh.Regular W A U) :
    len (obOrth (W.η.ob A) U) = W.r A - len U := by
  have L := WavebC14BackRules.mirror_laws W.G
  have e := L.len_perp (L.orth_le (W.η.ob A) U)
  have eq := (L.perp_orth (W.η.ob A) U).trans (inf_eq_left.mpr h.le)
  have eqLen := (congrArg (fun V : (Back W.G).Cut => len V) eq).symm.trans e
  change len U = W.r A - len (obOrth (W.η.ob A) U) at eqLen
  linarith only [eqLen]

theorem slope {A : W.C.Ob} {U : (Back W.G).Cut} {s : ℝ}
    (h : Coh.Regular W A U) (a : W.Semi A s) :
    s * len U ≤ Coh.cost W A U := by
  have b := a.le h.reg
  rw [orth_length h] at b
  rw [Coh.cost, a.eq]
  linarith only [b]

variable {T : Tower} {a : ℕ} {gs : GaugeSpec T.E} {M : Mix T W a}
  {v : W.Place} {R : ℝ} {c : ℚ} {f k x y : Post a}
  (b : M.Found gs v R c f k x y)

def Located (d : Coord) (α : Option KB) : Prop :=
  ∀ {N}, b.n₀ ≤ N →
    b.final N ≤ (M.test gs f ((b.mF N : ℚ) • f.ray c) d α 2).ker

theorem n_pos : 0 < b.n₀ := lt_of_lt_of_le (by decide) b.pos

def shape (l j : ℕ) : HMat ℕ :=
  (b.mK (2*l) : ℚ) • k.ray c - (j : ℚ) • k.sq

def cut (t : LitMult T.E) (l : ℕ) : ℕ → (Back W.G).Cut
  | 0 => b.key (2*l)
  | j+1 => (M.short k.fr (shape b l j) k.sq t).map (cut t l j)

def degree (t : LitMult T.E) (l j : ℕ) : ℝ :=
  -Coh.cost W (M.obj k.fr (shape b l j)) (cut b t l j)

variable [Coh.Zonal W]

def fee (t : LitMult T.E) (ρ : ℝ) (l j : ℕ) (q : Nat.Primes) : ℝ :=
  let w := W.place (some q)
  let h := ρ * logPrime q
  Coh.bmass W (Coh.Place.bar w h (M.obj k.fr (shape b l j)) (cut b t l j) ⊓
    (M.redShort w h k.fr (shape b l j) k.sq t).ker)

def Ranging (ρ : ℝ) (q : Nat.Primes) : Prop :=
  ∀ d, M.Hit gs c x y b.n₀ q (ρ * logPrime q)
    (b.low b.n₀) (b.high (q.val * b.n₀)) d

theorem exists_ranging (cmp : M.Comparable gs v R c x y) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/10000 ∧ ∀ᶠ q in cofinite, Ranging b ρ q := by
  obtain ⟨ρ,pos,le,ev⟩ := cmp b.n₀ (n_pos b)
  refine ⟨ρ,pos,le,?_⟩
  filter_upwards [ev] with q hit
  have hi : b.n₀ ≤ q.val * b.n₀ := Nat.le_mul_of_pos_left _ q.property.pos
  have ay := b.hi_adm hi
  rw [Nat.cast_mul] at ay
  exact hit _ _ (b.lo_adm le_rfl) ay

/-- Local shortening and prime block bounds, before the degree argument. -/
structure Charges (ρ C : ℝ) (S : Finset Nat.Primes) (L l : ℕ) (t : LitMult T.E) : Prop where
  step : ∀ j < l, Coh.Regular W (M.obj k.fr (shape b l j)) (cut b t l j) →
    Coh.Regular W (M.obj k.fr (shape b l (j+1))) (cut b t l (j+1)) ∧
    len (cut b t l (j+1)) = len (cut b t l j) ∧
    degree b t l j + ∑ q ∈ S, fee b t ρ l j q ≤ degree b t l (j+1) + C * len (cut b t l j)
  semi : let m := (b.mK (2*l) : ℝ)
         W.Semi (M.obj k.fr (shape b l l)) (-m*l/(m-l)*(c:ℝ)^2)
  block : ∀ q ∈ S, ∀ j, j+b.n₀*q.val*L ≤ l →
    0.0001 * (len (cut b t l j) * (ρ * logPrime q)) ≤
      ∑ i ∈ Finset.range (b.n₀*q.val*L), fee b t ρ l (j+i) q

/-- Inputs of the trial argument from prime tests and tick shortenings. -/
structure Tests : Prop where
  exclude : ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1/10000 → x.Apart y →
    ∀ {d : Coord} {α}, ¬ RationalLabel α → ∃ᶠ q in cofinite,
      Ranging b ρ q → ∀ N : ℕ, q.val * b.n₀ ≤ N →
      6*((q.val+1)*(b.n₀:ℚ)) < (b.mF N : ℚ) →
      ¬ b.final N ≤ (M.test gs f ((b.mF N : ℚ) • f.ray c) d α 2).ker
  trials : ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1/10000 → 0 < R → x.Apart y →
    ∀ d, (¬ ∃ α, Located b d α) → ∃ C : ℝ,
    ∀ (L : ℕ) (S : Finset Nat.Primes), 4 ≤ L → (∀ q ∈ S, Ranging b ρ q) →
    (L:ℝ)^2 ≤ ∑ q ∈ S, Real.log q.val / q.val →
    (∑ q ∈ S, Real.log q.val / q.val) ≤ (L:ℝ)^2 + 1 →
    ∀ l, b.n₀ ≤ l → (∀ q ∈ S, q.val * b.n₀ ≤ l) →
    ∃ t : LitMult T.E, Charges b ρ C S L l t

theorem rational (tests : Tests b) (xy : x.Apart y) {ρ : ℝ} (hp : 0 < ρ)
    (hs : ρ ≤ 1/10000) (ev : ∀ᶠ q in cofinite, Ranging b ρ q)
    {d α} (loc : Located b d α) : RationalLabel α := by
  by_contra h
  obtain ⟨q,ex,ran⟩ := ((tests.exclude hp hs xy (d := d) h).and_eventually ev).exists
  obtain ⟨N,hN⟩ := exists_nat_gt (6*((q.val+1)*(b.n₀:ℚ)))
  have qn : q.val * b.n₀ ≤ N := by
    have : q.val * (b.n₀:ℚ) ≤ N := by
      have hq : 0 ≤ (q.val : ℚ) * b.n₀ := by positivity
      have hb : 0 ≤ (b.n₀:ℚ) := by positivity
      linarith only [hN,hq,hb]
    exact_mod_cast this
  have hn := (Nat.le_mul_of_pos_left _ q.property.pos).trans qn
  exact ex ran N qn (hN.trans_le (Nat.cast_le.mpr (b.final_cheap hn).lower)) (loc hn)

theorem locate (tests : Tests b) (xy : x.Apart y) (r : 0 < R)
    {ρ : ℝ} (hp : 0 < ρ) (hs : ρ ≤ 1/10000)
    (ev : ∀ᶠ q in cofinite, Ranging b ρ q) (d : Coord) :
    ∃ α, Located b d α := by
  by_contra no
  obtain ⟨C,trials⟩ := tests.trials hp hs r xy d no
  have stop := (ClosureC15NochainChargeBlocks 0.0001 ρ C R ((c:ℝ)^2) b.n₀
    (by norm_num) hp r.le (sq_nonneg _) (n_pos b)).2.2
  obtain ⟨L,S,hL,hS,lo,hi,_,freq⟩ := stop (Ranging b ρ) ev
  obtain ⟨l,hl,_,ban⟩ := freq (max b.n₀ (S.sup fun q => q.val * b.n₀))
  have long : b.n₀ ≤ l := (le_max_left ..).trans hl.le
  have longq : ∀ q ∈ S, q.val * b.n₀ ≤ l := fun q hq =>
    (Finset.le_sup (f := fun z : Nat.Primes => z.val * b.n₀) hq).trans
      ((le_max_right ..).trans hl.le)
  obtain ⟨t,g⟩ := trials L S hL hS lo hi l long longq
  have cheap := b.key_cheap (long.trans (show l ≤ 2*l by omega))
  let m := b.mK (2*l)
  let rank := len (b.key (2*l))
  have positive : 0 < rank := by
    have hx := strictMono_len (bot_lt_iff_ne_bot.mpr cheap.ne_bot)
    rw [Cut.len_bot] at hx
    exact hx
  have reg (j : ℕ) (hj : j ≤ l) :
      Coh.Regular W (M.obj k.fr (shape b l j)) (cut b t l j) ∧ len (cut b t l j) = rank := by
    induction j with
    | zero =>
      simp only [cut,shape,Nat.cast_zero,zero_smul,sub_zero]
      exact ⟨cheap.toRegular,rfl⟩
    | succ j ih =>
      obtain ⟨h1,h2⟩ := ih (by omega)
      have nxt := g.step j (by omega) h1
      exact ⟨nxt.1,nxt.2.1.trans h2⟩
  apply ban rank m (degree b t l) (fee b t ρ l) positive
  · exact cheap.upper.trans (by omega)
  · simp only [degree,cut,shape,Nat.cast_zero,zero_smul,sub_zero,neg_mul,neg_le_neg_iff]
    exact cheap.cost
  · have low : 2*(l:ℝ) ≤ m := by exact_mod_cast cheap.lower
    have lp : 0 < (l:ℝ) := by exact_mod_cast (n_pos b).trans_le long
    have ratio : (m:ℝ)*l/(m-l) ≤ m := by
      rw [div_le_iff₀ (by linarith : 0 < (m:ℝ)-l)]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    obtain ⟨regl,lenl⟩ := reg l le_rfl
    have a1 := slope regl g.semi
    rw [lenl] at a1
    have a2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ratio (sq_nonneg (c:ℝ)))
      positive.le
    change -_ ≤ _
    dsimp [m] at a2 ⊢
    rw [neg_mul,neg_div] at a1
    linarith only [a1,a2]
  · intro j hj
    obtain ⟨regj,lenj⟩ := reg j hj.le
    rw [← lenj]
    exact (g.step j hj regj).2.2
  · intro q hq j hj
    rw [← (reg j (by omega)).2]
    exact g.block q hq j hj

theorem finish (tests : Tests b) (r : 0 < R) (xy : x.Apart y)
    (cmp : M.Comparable gs v R c x y) : M.SupportedAt gs f R c := by
  obtain ⟨ρ,pos,small,ev⟩ := exists_ranging b cmp
  choose α ha using locate b tests xy r pos small ev
  refine ⟨α,fun d => rational b tests xy pos small ev (ha d),?_⟩
  filter_upwards [eventually_ge_atTop b.n₀] with N h
  have fin := b.final_cheap h
  exact ⟨_,fin.lower,fin.upper,_,fin.toRegular,fin.ne_bot,fin.cost,fun d => ha d h⟩

end Conjectures.Bsd.RankLowerIndependentRational.MixStage.Support
end
