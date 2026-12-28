import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalIntegralSampling
-- SPDX-License-Identifier: Apache-2.0

open Ogp01AnglesFixedProof

section
/-! Ramification, separation from the infinite places, and the cell energy budget.
Adapted from Ogp01AnglesFixed and OpenAI math, commit 0364b3e06d1c3b91010358658966a9ae79491f15. -/

open Finset Filter Real
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 Graph
open DeltaShadowAngles
open DeltaShadowAngles.CurveBSD.BSD.P7.Graph
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory GLPrime.Swell GLPrime.Swell.Extension
open HeckeResearch.Sampling
open scoped Classical Topology BigOperators
namespace HeckeResearch.Windows
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {n m B P t M : ℕ}
  {ρ : GLPrime.PlaceTheory.GQ →* M₂ ℚ_[p]} {r : Nat.Primes}
  {R L X C W H δ K : ℝ} {I J Y Z : Type} [Fintype Y] [Fintype Z]

lemma avoid_two (A : Ground ρ B P) (D : Cut A.hr 30 M)
    (hr : r ∉ omitted P 30) (hb : (Graph.size r)^2 ≤ (p:ℝ)^M) (x : D.F.G)
    (he : IsConj (D.res (frob r)) x) : x^2 ≠ 1 := by
  intro h
  have hc := he.pow 2
  rw [h,isConj_one_left,← map_pow,← map_one D.res,D.same] at hc
  have hz : PadicInt.toZModPow M (epsZ p ((frob r)^2)) =
      PadicInt.toZModPow M (epsZ p 1) :=
    reduce_eq (label_agree hc).1.power
  have h₁ : epsZ p 1 = 1 := PadicInt.ext (by change eps p 1 = _;simp)
  have h₂ : epsZ p ((frob r)^2) = epsZ p (frob r)^2 := by
    apply PadicInt.ext
    rw [PadicInt.coe_pow]
    exact map_pow _ _ _
  have h₃ := A.mod_underlying (M:=M) (x:=frob r) (outside hr).1 (arithmetic r) rfl
  rw [h₁,h₂,map_one,map_pow,h₃] at hz
  have hr' := one_lt_pow₀ r.prop.one_lt (by decide : 2 ≠ 0)
  have hd : p^M ∣ r.val^2-1 := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub hr'.le,Nat.cast_pow,hz,Nat.cast_one,sub_self]
  have hx : r.val^2 ≤ p^M := by exact_mod_cast hb
  exact (Nat.sub_lt (zero_lt_one.trans hr') (by decide)).not_ge
    (hx.trans (Nat.le_of_dvd (Nat.sub_pos_of_lt hr') hd))

def EnergyEstimate (K : ℝ) := 0 < K ∧
  ∀ y : TimeCell, y.dur ≤ 1 →
    y.openProfile.energy ≤ K * (y.F.logRootDisc + log (2 + 1/y.dur)) * exp y.b * y.mass

lemma universal : ∃ K, EnergyEstimate K := by
  obtain ⟨K,hK,h⟩ := TimeCell.energy_cutProfile_le
  exact ⟨K,hK,fun y hy => h y hy .open⟩

def cap (p P M : ℕ) (K C X : ℝ) := K * (costDisc p P M + (log 3 + C * log X))

lemma energy_le (A : Ground ρ B P) (D : Cut A.hr 30 M) (hK : EnergyEstimate K)
    (b : Band R L X C) (hw : cap p P M K C X ≤ W)
    (y : TimeCell) (hy : y.F = D.F) (hd : y.dur ∈ Set.Icc (1/X^C) (1/X^6)) :
    y.openProfile.energy ≤ W * exp y.b * y.mass := by
  have hx := b.x0
  have hy1 : y.dur ≤ 1 := hd.2.trans (div_le_self zero_le_one (one_le_pow₀ b.x1))
  have hy2 : 1/y.dur ≤ X^C := by
    rw [div_le_iff₀' y.dur_pos]
    exact (div_le_iff₀ (by positivity)).mp hd.1
  refine (hK.2 y hy1).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_trans ?_ hw) (exp_pos _).le) y.mass_pos.le)
  refine mul_le_mul_of_nonneg_left ?_ hK.1.le
  rw [hy]
  refine add_le_add (A.disc M D) ?_
  calc
    _ ≤ log (3 * X^C) :=
      log_le_log (by have := y.dur_pos; positivity)
        (by linarith only [hy2,one_le_rpow b.x1 b.c0.le])
    _ = _ := by rw [log_mul (by norm_num) (by positivity),log_rpow hx]

theorem scene (A : Ground ρ B P) (D : Cut A.hr 30 M) (hK : EnergyEstimate K)
    {S : Sides D.F I Y} {T : Sides D.F J Z}
    (g : Geom S T R L X C) (b : Budget R L X C W H δ)
    (hw : cap p P M K C X ≤ W) (hcard : (P:ℝ)+30 ≤ √L)
    (hsep : (C*X)^2 ≤ (p:ℝ)^M) :
    Scene S T (omitted P 30) R L X C W H δ where
  g := g
  b := b
  energy := energy_le A D hK b.toBand hw
  card := (card_primes (by positivity : (0:ℝ) ≤ (P:ℝ)+(↑(30:ℕ):ℝ))).trans
    (by simpa using hcard)
  unram := A.unram M D
  noArch q hq hq' := avoid_two A D hq ((pow_le_pow_left₀ (size_pos q).le
    (hq'.trans (mul_le_mul_of_nonneg_left b.upper b.c0.le)) 2).trans hsep)

end
end HeckeResearch.Windows
end

section
/-! Uniform density on narrow intervals. Color densities are paid for by the geometry constant.
Adapted from Ogp01AnglesFixed and OpenAI math, commit 0364b3e06d1c3b91010358658966a9ae79491f15. -/

open Finset Filter Real
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 Graph
open DeltaShadowAngles
open DeltaShadowAngles.CurveBSD.BSD.P7.Graph
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory GLPrime.Swell GLPrime.Swell.Extension
open HeckeResearch.Sampling
open scoped Classical Topology BigOperators
namespace HeckeResearch.Windows
noncomputable section

variable {F : Level} {I J : Type} {c C R L X : ℝ}

structure Narrow (Q : Comb J) (c R L X C : ℝ) : Prop where
  range : ∀ z, ∀ t ∈ (Q.slot z).box, exp t ∈ Set.Icc (2*(L/C)) (C*L/2)
  fine : ∀ z, (Q.slot z).dur ∈ Set.Icc (1/X^C) (1/X^6)
  lower : ∀ j, c ≤ C * Q.width j
  upper : ∀ j, Q.width j ≤ C
  sep : ∀ x y : Q.Index, x.1 ≠ y.1 → Disjoint (Q.slot x).core (Q.slot y).core
  uniform : ∀ z, Q.d z = 1

namespace Narrow
variable {Q : Comb J} (h : Narrow Q c R L X C) (t : Colors F J c)

include h in
lemma density (hC : 0 ≤ C) (z) : (Q.sides t).ρ z ≤ C := by
  change Q.d _ / Q.norming t z.1 ≤ C
  rw [h.uniform,div_le_iff₀ (Q.norming_pos _ _)]
  have he := mul_le_mul_of_nonneg_right (h.lower z.1) (Comb.share_pos t).le
  rw [mul_assoc,mul_comm (Q.width _)] at he
  exact (Comb.enough t).trans (he.trans
    (mul_le_mul_of_nonneg_left (Q.norming_ge _ _) hC))

include h in
lemma square (hC : 0 ≤ C) (j) :
    ∑ z, (Q.sides t).ρ (j,z)^2 * ((Q.sides t).cell (j,z)).vol ≤ C := by
  calc
    _ ≤ ∑ z, C * ((Q.sides t).ρ (j,z) * ((Q.sides t).cell (j,z)).vol) := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [sq,mul_assoc]
      exact mul_le_mul_of_nonneg_right (h.density t hC _) ((Q.sides t).mass_pos _).le
    _ = _ := by rw [← Finset.mul_sum,(Q.sides t).total, mul_one]

include h in
lemma geometry [Fintype J] {P : Comb I} (s : Colors F I c)
    (b : Band R L X C) (hc : c ≤ C) (hp : P.SourceOk R X C)
    (avoid : ∀ x, ∀ a ∈ cuts Q.slot (C*X), a ∉ (P.slot x).box) :
    Geom (P.sides s) (Q.sides t) R L X C where
  band := b
  src _ := hp.range _
  snk _ := h.range _
  fine_src _ := hp.fine _
  fine_snk _ := h.fine _
  sep := by
    rintro ⟨j,y⟩ ⟨j',y'⟩ hn
    by_cases e : j = j'
    · subst j'
      exact (Q.sides t).apart _ _ _ (fun he => hn (by rw [he]))
    · exact fun _ => h.sep _ _ e
  rho_src y := by
    change P.d _ / P.norming s y.1 ≤ _
    rw [hp.trivial, div_le_iff₀ (P.norming_pos _ _)]
    have he := (mul_le_mul_of_nonneg_left (hp.wide y.1)
      (Comb.share_pos s).le).trans (P.norming_ge s _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (mul_nonneg b.c0.le b.r0.le))
    rw [mul_comm (Comb.share s), ← mul_assoc, mul_assoc C, mul_one_div_cancel b.r0.ne', mul_one]
    exact (Comb.enough s).trans (mul_le_mul_of_nonneg_right hc (Comb.share_pos s).le)
  rho_snk z := (h.density t b.c0.le _).trans (le_mul_of_one_le_right b.c0.le
    (one_le_sqrt.mpr b.r1))
  rho_sq j := h.square t b.c0.le j
  vol j := (Q.vol t j).trans (h.upper j)
  align y z q ht := by
    refine avoids_cuts (s:=Q.slot) (z:=Q.strip t z) (avoid (P.strip s y)) ?_ ht
    obtain ⟨_,ht,hz⟩ := ht
    have hi := (b.radius (hp.range _ _ ht) (h.range _ _ hz)).2
    rw [exp_log (size_pos q)] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left b.upper b.c0.le)
end Narrow

end
end HeckeResearch.Windows
end

section
/-! Disjoint logarithmic intervals, including a central interval of primes. -/

open Finset Filter Real
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 Graph
open DeltaShadowAngles
open DeltaShadowAngles.CurveBSD.BSD.P7.Graph
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory GLPrime.Swell GLPrime.Swell.Extension
open HeckeResearch.Sampling
open scoped Classical Topology BigOperators
namespace HeckeResearch.Windows
noncomputable section

variable {F : Level} {I : Type} {r : ℕ} {c C R L X : ℝ}

def cells (u : Grid) (L : ℝ) (r : ℕ) : Comb (Fin r) where
  T := Fin u.n
  slot := u.stop L
  wide i := by rw [Grid.stop_width]; exact u.wpos
  apart i _ _ h := u.apart (u.base L i) h
  d _ := 1
  lower _ := le_rfl

lemma cells_width (u : Grid) (L : ℝ) (i : Fin r) : (cells u L r).width i = u.w :=
  u.stop_width L i

lemma cells_narrow {u : Grid} (b : Band R L X C) (hc : c ≤ C * u.w) (hw : u.w ≤ C)
    (hr : 2 * exp (u.w + 2*u.w*r) ≤ C) (hd : u.d ∈ Set.Icc (1/X^C) (1/X^6)) :
    Narrow (cells u L r) c R L X C where
  range x _ ht := u.stop_range L b.l0 (m:=r) le_rfl hr (x:=x) ht
  fine x := by
    change (u.slot (u.base L x.1) (show Fin u.n from x.2)).dur ∈ _
    rw [u.dur _ _]
    exact hd
  lower _ := by rw [cells_width]; exact hc
  upper _ := by rw [cells_width]; exact hw
  sep x y h := Disjoint.mono (Slot.sub _) (Slot.sub _) (u.disjointStop L x y h)
  uniform _ := rfl

def Center (Q : Comb (Fin 2)) (X : ℝ) : Prop :=
  ∀ z, ∀ t ∈ (Q.slot (0,z)).box, exp t ∈ Set.Icc (X * (2/5)) (X * (3/5))

lemma centered {u : Grid} (hw : u.w = 1/10) (hx : 0 < X) :
    Center (cells u (X/2) 2) X := by
  intro z t ht
  have hb := u.box (u.base (X/2) (0:Fin 2)) z ht
  rw [Grid.base,Fin.val_zero,Nat.cast_zero,mul_zero,add_zero,hw] at hb
  have h₁ : 4/5 ≤ exp (t - log (X/2)) := by
    linarith only [hb.1,add_one_le_exp (t-log (X/2))]
  have h₂ : exp (t - log (X/2)) ≤ 6/5 := by
    refine (exp_le_exp.mpr (show t-log (X/2) ≤ 1/20 by linarith only [hb.2])).trans ?_
    exact (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  rw [exp_sub,exp_log (by positivity),le_div_iff₀ (by positivity)] at h₁
  rw [exp_sub,exp_log (by positivity),div_le_iff₀ (by positivity)] at h₂
  constructor <;> linarith only [h₁,h₂]

lemma center_hit {Q : Comb (Fin 2)} (hq : Center Q X) {v : Slot} {z : Q.T} {q : Nat.Primes}
    (hr : 10 ≤ R) (hx : 0 < X)
    (hs : exp (-v.mid) ∈ Set.Icc (1-1/R) (1+1/R))
    (ht : v.Hit (Q.slot (0,z)) (log (Graph.size q))) :
    X ≤ 3*Graph.size q ∧ 3*Graph.size q ≤ 2*X := by
  have h := hq z _ ((Q.slot _).sub (ht _ v.mid_box))
  have hu := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10) hr
  have e : exp (-v.mid) * exp (v.mid + log (Graph.size q)) = Graph.size q := by
    rw [← exp_add,neg_add_cancel_left,exp_log (size_pos _)]
  have h₁ := mul_le_mul (by linarith only [hs.1,hu] : 9/10 ≤ exp (-v.mid)) h.1
    (by positivity) (exp_pos _).le
  have h₂ := mul_le_mul (by linarith only [hs.2,hu] : exp (-v.mid) ≤ 11/10) h.2
    (exp_pos _).le (by norm_num)
  constructor <;> linarith only [h₁,h₂,e]

end
end HeckeResearch.Windows
end

section
/-! A common fine mesh and the quantitative cost of avoiding both sets of endpoints.
Adapted from Ogp01AnglesFixed and OpenAI math, commit 0364b3e06d1c3b91010358658966a9ae79491f15. -/

open Finset Filter Real
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 Graph
open DeltaShadowAngles
open DeltaShadowAngles.CurveBSD.BSD.P7.Graph
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory GLPrime.Swell GLPrime.Swell.Extension
open HeckeResearch.Sampling
open scoped Classical Topology BigOperators
namespace HeckeResearch.Windows
noncomputable section

variable {F : Level} {I : Type} {r : ℕ} {c C R L X : ℝ}

structure Spacing (r : ℕ) (c R L X C : ℝ) : Prop where
  near : Band R L X C
  far : Band R (X/2) X C
  large : 20 ≤ C
  high : 10 ≤ R
  order : (r:ℝ)+2 ≤ C
  covers : c*10 ≤ C
  terms : 2*exp ((r:ℝ)+2) ≤ C
  rc : C ≤ R
  rx : R ≤ X

namespace Spacing
variable (h : Spacing r c R L X C)
include h

lemma xx : 20 ≤ X := h.large.trans (h.rc.trans h.rx)
lemma six : X ≤ X^6 := le_self_pow₀ h.near.x1 (by decide)
lemma cube : X^6 ≤ (X^6)^3 := le_self_pow₀ (one_le_pow₀ h.near.x1) (by decide)

lemma scale : 2*(X^6)^3 ≤ X^C := by
  calc
    _ ≤ X*(X^6)^3 := by
      have := h.xx
      gcongr
      linarith
    _ = X^(19:ℕ) := by ring
    _ ≤ _ := by
      rw [← rpow_natCast]
      apply rpow_le_rpow_of_exponent_le h.near.x1
      norm_num
      linarith only [h.large]

def regular : Grid where
  w := 1/10
  F := X^6
  wpos := by norm_num
  fpos := pow_pos h.near.x0 _
  wide := by linarith only [h.six,h.xx]

def thin : Grid where
  w := breadth R
  F := (X^6)^3
  wpos := lt_of_lt_of_le (by have := h.near.r0; positivity) (breadth_ge h.near.rr)
  fpos := pow_pos (pow_pos h.near.x0 _) _
  wide := by
    have hr := h.near.r0
    have hx := h.near.x0
    rw [← div_le_iff₀ (by positivity : (0:ℝ) < (X^6)^3)]
    refine le_trans ?_ (breadth_ge h.near.rr)
    exact le_trans (one_div_le_one_div_of_le hr (h.rx.trans (h.six.trans h.cube)))
      (le_add_of_nonneg_right (by positivity))

lemma mesh {g : Grid} (hl : X^6 ≤ g.F) (hu : g.F ≤ (X^6)^3) :
    g.d ∈ Set.Icc (1/X^C) (1/X^6) :=
  ⟨le_trans (one_div_le_one_div_of_le (mul_pos (by norm_num) g.fpos)
    ((mul_le_mul_of_nonneg_left hu (by norm_num)).trans h.scale)) g.d_lower,
   g.d_upper.trans (one_div_le_one_div_of_le (pow_pos h.near.x0 _) hl)⟩

lemma count : (h.regular.n:ℝ) ≤ X^6 := by
  refine h.regular.n_upper.trans ?_
  change 2*(1/10)*X^6 ≤ X^6
  linarith only [show 0 ≤ X^6 by positivity]

lemma loss :
    ((r:ℝ)+2) * X^6 * (C*X) * 2 * 2 * (1 / (X^6)^3) ≤ (1/2) / R := by
  have hr := h.near.r0
  have hc := h.near.c0
  have hx := h.near.x0
  have hcx := h.rc.trans h.rx
  have hrx := h.order.trans hcx
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) hr]
  calc
    _ ≤ X * X^6 * (X*X) * 2 * 2 * X := by gcongr; exact h.rx
    _ = 1/2 * (8 * X^10) := by ring
    _ ≤ 1/2 * (X^8 * X^10) := by
      gcongr
      exact (by linarith only [h.xx] : 8 ≤ X).trans (le_self_pow₀ h.near.x1 (by decide))
    _ = _ := by ring

end Spacing

end
end HeckeResearch.Windows
end

section
/-! Keeping a common source after deleting the endpoints for every relevant prime.
Adapted from Ogp01AnglesFixed and OpenAI math, commit 0364b3e06d1c3b91010358658966a9ae79491f15. -/

open Finset Filter Real
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 Graph
open DeltaShadowAngles
open DeltaShadowAngles.CurveBSD.BSD.P7.Graph
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory GLPrime.Swell GLPrime.Swell.Extension
open HeckeResearch.Sampling
open scoped Classical Topology BigOperators
namespace HeckeResearch.Windows
noncomputable section

variable {F : Level} {I : Type} {r : ℕ} {c C R L X : ℝ}

namespace Spacing
variable (h : Spacing r c R L X C)
include h

def trash :=
  cuts (h.regular.stop L (m:=r)) (C * X) ∪
  cuts (h.regular.stop (X/2) (m:=2)) (C * X)

lemma trash_card : h.trash.card ≤ ((r:ℝ)+2)*X^6*(C*X)*2 := by
  have hc := (mul_pos h.near.c0 h.near.x0).le
  rw [trash]
  refine le_trans (Nat.cast_le.mpr (Finset.card_union_le ..)) ?_
  rw [Nat.cast_add]
  refine (add_le_add (cuts_card _ hc) (cuts_card _ hc)).trans ?_
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,← add_mul]
  gcongr
  exact h.count

def keep := h.thin.keep (left R) h.trash

lemma retained :
    1/R ≤ ∑ i : h.keep, (h.thin.slot (left R) i).dur := by
  have hl : breadth R - h.keep.card * h.thin.d ≤ (1/2) / R := by
    refine (h.thin.loss (left R) h.trash).trans (le_trans ?_ h.loss)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h.trash_card (by norm_num))
      (div_pos zero_lt_one h.thin.fpos).le
  simp only [Grid.dur, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  linarith only [hl,breadth_ge h.near.rr]

def source : Comb (Fin (r+1)) where
  T := h.keep
  slot x := h.thin.slot (left R) x.2
  wide _ := (div_pos zero_lt_one h.near.r0).trans_le h.retained
  apart _ _ _ hn := h.thin.apart _ (fun he => hn (Subtype.ext he))
  d _ := 1
  lower _ := le_rfl

lemma source_ok : h.source.SourceOk R X C where
  range _ _ ht := in_span h.near.rr (h.thin.box _ _ ht)
  fine x := by
    change (h.thin.slot (left R) x.2.val).dur ∈ _
    rw [Grid.dur]
    exact h.mesh (g:=h.thin) h.cube le_rfl
  wide _ := h.retained
  trivial _ := rfl

lemma avoid (x) (t) (ht : t ∈ h.trash) : t ∉ (h.source.slot x).box :=
  h.thin.keeps _ _ x.2 ht

lemma narrow {j : ℕ} (hj : (j:ℝ) ≤ r+2) {Y : ℝ} (b : Band R Y X C) :
    Narrow (cells h.regular Y j) c R Y X C := by
  refine cells_narrow b ?_ ?_ ?_ (h.mesh (g:=h.regular) le_rfl h.cube)
  · change c ≤ C*(1/10)
    linarith only [h.covers]
  · change (1/10:ℝ) ≤ C
    linarith only [h.large]
  apply le_trans _ h.terms
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.mpr
  change 1/10+2*(1/10)*(j:ℝ) ≤ _
  linarith only [hj,Nat.cast_nonneg (α:=ℝ) r]

end Spacing

end
end HeckeResearch.Windows
end

section
/-! A pair of prime graphs on one source, with a central comparison interval. -/

open Finset Filter Real
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 Graph
open DeltaShadowAngles
open DeltaShadowAngles.CurveBSD.BSD.P7.Graph
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory GLPrime.Swell GLPrime.Swell.Extension
open HeckeResearch.Sampling
open scoped Classical Topology BigOperators
namespace HeckeResearch.Windows
noncomputable section

variable {F : Level} {I : Type} {r : ℕ} {c C R L X : ℝ}

structure PairedGrid (r : ℕ) (c R L X C : ℝ) where
  src : Comb (Fin (r+1))
  near : Comb (Fin r)
  far : Comb (Fin 2)
  near_geom : ∀ {F : Level} (s : Colors F (Fin (r+1)) c) (l : Colors F (Fin r) c),
    Geom (src.sides s) (near.sides l) R L X C
  far_geom : ∀ {F : Level} (s : Colors F (Fin (r+1)) c) (f : Colors F (Fin 2) c),
    Geom (src.sides s) (far.sides f) R (X/2) X C
  center : Center far X
  count : (Fintype.card far.T:ℝ) ≤ X^6
  high : 10 ≤ R

theorem Spacing.windows (h : Spacing r c R L X C) : Nonempty (PairedGrid r c R L X C) := by
  have hc : c ≤ C := by linarith only [h.large,h.covers]
  refine ⟨h.source,cells h.regular L r,cells h.regular (X/2) 2,?_,?_,
    centered rfl h.near.x0,?_,h.high⟩
  · intro F s l
    exact (h.narrow (j:=r) (by linarith) h.near).geometry l s h.near hc h.source_ok
      fun x a ha => h.avoid x a (Finset.mem_union_left _ ha)
  · intro F s f
    exact (h.narrow (j:=2) (by push_cast;linarith) h.far).geometry f s h.far hc h.source_ok
      fun x a ha => h.avoid x a (Finset.mem_union_right _ ha)
  change (Fintype.card (Fin h.regular.n):ℝ) ≤ X^6
  rw [Fintype.card_fin]
  exact h.count

namespace PairedGrid
variable (U : PairedGrid r c R L X C)
  (s : Colors F (Fin (r+1)) c) (f : Colors F (Fin 2) c)

lemma inside {y : Fin (r+1) × U.src.Vert s} {z : U.far.Vert f} {q : Nat.Primes}
    {bad : Finset Nat.Primes} (h : (U.far_geom s f).Edge bad y (0,z) q) :
    X ≤ 3*Graph.size q ∧ 3*Graph.size q ≤ 2*X := by
  have g := U.far_geom s f
  exact center_hit (z:=z.1) (v:=(U.src.sides s).cell y) U.center U.high g.band.x0
    (g.src y _ (Slot.mid_box _)) h.hit

lemma common {y : Fin (r+1) × U.src.Vert s} {z z' : U.far.Vert f} {q q' : Nat.Primes}
    {bad : Finset Nat.Primes} (h : (U.far_geom s f).Edge bad y (0,z) q)
    (h' : (U.far_geom s f).Edge bad y (0,z') q') (e : z.1 = z'.1) : q = q' := by
  have ht : ((U.far.sides f).cell (0,z)).toSlot = ((U.far.sides f).cell (0,z')).toSlot :=
    congrArg (fun u => U.far.slot (0,u)) e
  refine (U.far_geom s f).hit_unique h.hit ?_
  rw [ht]
  exact h'.hit

end PairedGrid

end
end HeckeResearch.Windows
end
