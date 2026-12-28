import Mathlib
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.AnglesRangeWords
-- SPDX-License-Identifier: Apache-2.0

open Ogp01AnglesFixedProof.GLPrime.Swell Ogp01AnglesFixedProof.CurveBSD.BSD.P7 Ogp01AnglesFixedProof.CurveBSD.BSD.P7.Graph
open Ogp01AnglesFixedProof Ogp01AnglesFixedProof.CurveBSD
/- Adapted from Conjectures.Goldbach.Ogp01AnglesFixed.RangeTests, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7 CurveBSD.BSD.P7.Graph

namespace Ogp01AnglesFixedProof

-- Swell.Scales
section
/-! Embedding one observed scale into a plan with admissible growth. -/
noncomputable section
open NumberField Finset CurveBSD.BSD P7
open scoped Matrix Classical
namespace GLPrime.Swell
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime]
variable {e : E →+* ℚ_[p]} {B C m k q n : ℕ} [NeZero q] {ρ : GQ →* M₂ ℚ_[p]}
variable (v : LocalBase e) [Places E] (a : Primitive ρ m) (T : Witness ρ B C m k q)

open Real Filter
open scoped Topology

structure Point (z : Radix) where
  x : ℝ
  b : ℝ
  large : z.q ≤ x
  cap : 2 ≤ b
  score : log x / log z.q ≤ b

namespace Point
variable {z : Radix} (s : Point z)

def X : ℕ → ℝ
  | 0 => s.x
  | n+1 => (z.q : ℝ)^(n+2)

def buffer : ℕ → ℝ
  | 0 => s.b
  | n+1 => ((n+2 : ℕ):ℝ)

lemma ge (n) : z.q ≤ s.X n := by
  cases n with
  | zero => exact s.large
  | succ n => exact le_self_pow₀ z.one_lt_real.le (show n+2 ≠ 0 by omega)

lemma gt (n) : 1 < s.X n := z.one_lt_real.trans_le (s.ge n)

lemma buf (n) : 2 ≤ s.buffer n := by
  cases n with
  | zero => exact s.cap
  | succ n => rw [buffer]; norm_cast;omega

lemma tends : Tendsto s.X atTop atTop := by
  have t := (tendsto_pow_atTop_atTop_of_one_lt z.one_lt_real).comp
    (tendsto_add_atTop_nat 1)
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  cases n with
  | zero => exact False.elim (by omega)
  | succ n => rfl

lemma slow : Tendsto (fun n => log (s.buffer n)/log (s.X n)) atTop (𝓝 0) := by
  have t : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have u := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp t).div_const (log z.q)
  rw [zero_div] at u
  apply u.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change log ((l+2:ℕ):ℝ)/((l+2:ℕ):ℝ)/log z.q = log (s.buffer (l+1)) / log (s.X (l+1))
  rw [buffer,X,log_pow,div_div]

lemma score_le (n) : log (s.X n) / log z.q ≤ s.buffer n := by
  cases n with
  | zero => exact s.score
  | succ n =>
    rw [X,buffer,log_pow,mul_div_cancel_right₀ _ z.log_pos.ne']

def ticks (n : ℕ) := log (s.X n)/log z.q

lemma ticks_pos (n) : 0 < s.ticks n :=
  div_pos (log_pos (s.gt n)) z.log_pos

lemma ticks_top : Tendsto s.ticks atTop atTop :=
  (tendsto_log_atTop.comp s.tends).atTop_div_const z.log_pos

def digits {k : ℕ} (i : Fin (k+1)) (n : ℕ) (j : Fin (k+1)) : ℕ :=
  if i=j then ⌊1/8 * s.ticks n⌋₊ else 0

lemma allocated {k : ℕ} (i : Fin (k+1)) (n : ℕ) :
    ∑ j, (s.digits i n j : ℝ) = (⌊1/8 * s.ticks n⌋₊:ℝ) := by
  simp [digits]

lemma count {k : ℕ} (i : Fin (k+1)) (n : ℕ) (j : Fin (k+1)) :
    s.digits i n j ≤ ⌊1/4 * s.ticks n⌋₊ := by
  rw [digits]
  split
  · exact Nat.floor_mono (mul_le_mul_of_nonneg_right (by norm_num) (s.ticks_pos n).le)
  · exact Nat.zero_le _

lemma budget {k : ℕ} (i : Fin (k+1)) {y : ℝ} (hy : y ≤ 1/8) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, (y-ε)*s.ticks n ≤ ∑ j, (s.digits i n j:ℝ) := by
  have t := (tendsto_nat_floor_mul_div_atTop (show 0 ≤ (1:ℝ)/8 by norm_num)).comp s.ticks_top
  filter_upwards [t.eventually (le_mem_nhds (show y-ε < 1/8 by linarith))] with n hn
  rw [s.allocated, ← le_div_iff₀ (s.ticks_pos n)]
  exact hn

end Point

end GLPrime.Swell
end
end

-- Swell.Program
section
/-! Uniform allocation of a single active test row. -/
noncomputable section
open NumberField Finset CurveBSD.BSD P7
open scoped Matrix Classical
namespace GLPrime.Swell
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime]
variable {e : E →+* ℚ_[p]} {B C m k q n : ℕ} [NeZero q] {ρ : GQ →* M₂ ℚ_[p]}
variable (v : LocalBase e) [Places E] (a : Primitive ρ m) (T : Witness ρ B C m k q)

open Real Filter
open scoped Topology

def rank (m : ℕ) := (m+1)^2

def slope (D w m : ℕ) := 1 / (256 * (↑(rank m) * (D:ℝ) * (degree w m + 1) + 1))

lemma slope_pos (D w m) : 0 < slope D w m := by
  have := degree_nn w m
  unfold slope
  positivity

lemma slope_le (D w m) : slope D w m ≤ 1/256 := by
  have := degree_nn w m
  exact one_div_le_one_div_of_le (by norm_num) (by
    rw [mul_add,mul_one]
    exact le_add_of_nonneg_left (by positivity))

lemma cost (E : Type) [Field E] [NumberField E] (w m) :
    (rank m : ℝ) * (∑ j : InfinitePlace E, j.mult *
      (slope (deg E) w m * degree w m + slope (deg E) w m)) + 1/16 ≤ 1/8 := by
  have hdeg : (∑ j : InfinitePlace E, (j.mult:ℝ)) = (deg E:ℝ) := by
    rw [← Nat.cast_sum,InfinitePlace.sum_mult_eq]
  rw [← sum_mul,hdeg]
  let T := (rank m:ℝ) * (deg E:ℝ) * (degree w m + 1)
  have hn : 0 ≤ T := by have := degree_nn w m;unfold T;positivity
  have he : T * slope (deg E) w m ≤ 1/256 := by
    change T * (1 / (256 * (T+1))) ≤ 1/256
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  unfold T at he
  linarith only [he]

def program (v : LocalBase e) (ι : E →+* ℂ) (w B C m : ℕ)
    {k : ℕ} (s : Point v.radix) (i : Fin (k+1)) : Plan where
  toRadix := v.radix
  r := rank m
  u := k+1
  r_pos := by unfold rank; positivity
  u_pos := Nat.succ_pos _
  loss := waste B C m k
  star := InfinitePlace.mk ι
  α := fun _ => degree w m
  α_nonneg := fun _ => degree_nn _ _
  a := slope (deg E) w m
  θ := slope (deg E) w m
  σ := 1/4
  a_pos := slope_pos ..
  a_lt := lt_of_le_of_lt (slope_le ..) (by norm_num)
  θ_pos := slope_pos ..
  θ_le := le_trans (slope_le ..) (by norm_num)
  σ_pos := by norm_num
  σ_lt := by norm_num
  X := s.X
  B := s.buffer
  R := fun n => s.X n ^ slope (deg E) w m
  X_ge := s.ge
  X_tendsto := s.tends
  B_ge := s.buf
  slow := s.slow
  score_le' := s.score_le
  R_ge := fun n => Real.one_le_rpow (s.gt n).le (slope_pos ..).le
  R_tendsto := (tendsto_rpow_atTop (slope_pos ..)).comp s.tends
  R_bound := ⟨1, le_rfl, fun _ => (one_mul _).symm.le⟩
  e := s.digits i
  e_le' := s.count i
  margin := 1/16
  margin_pos := by norm_num
  budget' := s.budget i (cost E w m)

def rowsIndex (m : ℕ) : Fin (rank m) ≃ Ix m :=
  Fintype.equivOfCardEq (by simp only [Fintype.card_fin,Fintype.card_prod,rank,sq])

def colsIndex (m k : ℕ) : Fin (rank m+(k+1)) ≃ Ext m k :=
  Fintype.equivOfCardEq (by simp only [Fintype.card_fin,Fintype.card_sum,Fintype.card_prod,rank,sq])

end GLPrime.Swell
end
end

-- Swell.Height
section
/-! Archimedean control of the normalized trace, including the inverse scalar. -/
noncomputable section
open NumberField Finset CurveBSD.BSD P7
open scoped Matrix Classical
namespace GLPrime.Swell
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime]
variable {e : E →+* ℚ_[p]} {B C m k q n : ℕ} [NeZero q] {ρ : GQ →* M₂ ℚ_[p]}
variable (v : LocalBase e) [Places E] (a : Primitive ρ m) (T : Witness ρ B C m k q)

open Graph Real

def sizeFactor (ι : E →+* ℂ) :=
  max 2 (max ‖(ι v.twist)⁻¹‖ (Finset.univ.sup' Finset.univ_nonempty
    (fun j : InfinitePlace E => j v.twist)))

variable (ι : E →+* ℂ)

lemma sizeFactor_ge : 2 ≤ sizeFactor v ι := le_max_left _ _

lemma scale_bound {c : ℝ} (h : sizeFactor v ι ^ (m+1) * (m+1:ℝ) ≤ c) (j : InfinitePlace E) :
    ‖j.embedding v.twist‖ ^ a.s * (m+1:ℝ) ≤ c := by
  rw [InfinitePlace.norm_embedding_eq]
  have ht : j v.twist ≤ sizeFactor v ι :=
    (Finset.le_sup' (fun j : InfinitePlace E => j v.twist) (mem_univ j)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  exact (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (j.val.nonneg _) ht _).trans
    (pow_le_pow_right₀ ((show (1:ℝ) ≤ 2 by norm_num).trans (sizeFactor_ge v ι))
      (divisor_bound a.bound))) (by positivity)).trans h

lemma inverse_bound :
    ‖(ι v.twist ^ a.s)⁻¹‖ ≤ sizeFactor v ι ^ (m+1) := by
  rw [← inv_pow,norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) ((le_max_left _ _).trans (le_max_right _ _)) _).trans
    (pow_le_pow_right₀ ((show (1:ℝ) ≤ 2 by norm_num).trans (sizeFactor_ge v ι))
      (divisor_bound a.bound))

variable {ι} {f : ℕ → ℂ} {w P : ℕ}

def masked (f : ℕ → ℂ) (m P q b : ℕ) (r : Nat.Primes) :=
  if r ∈ omitted P q then 0 else if r.val % q=b then f (r.val^m) else 0

structure Coefficients (A : Origin ρ e ι f w B P) (v : LocalBase e)
    (a : Primitive ρ m) (q : ℕ) (c : ℝ) where
  val : Nat.Primes → 𝓞 E
  zero : ∀ r ∈ omitted P q, val r = 0
  bound : ∀ r (j : InfinitePlace E), j (val r) ≤ c * size r ^ degree w m
  arch : ∀ r ∉ omitted P q, ι (val r) = ι v.twist ^ a.s * f (r.val^m)
  local_eq : ∀ r ∉ omitted P q, ∀ g, Arithmetic r.val g →
    e (val r) = v.localScale a.s * character ρ m g

lemma coefficients (A : Origin ρ e ι f w B P)
    {c : ℝ} (hc : 0 ≤ c) (h : sizeFactor v ι ^ (m+1) * (m+1:ℝ) ≤ c) :
    Nonempty (Coefficients A v a q c) := by
  choose u hu he hb using (fun r (hr : r ∉ omitted P q) =>
    A.scaled v (r:=r) (outside hr).1 a)
  refine ⟨⟨fun r => if hr : r ∈ omitted P q then 0 else u r hr,?_,?_,?_,?_⟩⟩
  · exact fun r hr => dif_pos hr
  · intro r j
    by_cases hr : r ∈ omitted P q
    · rw [dif_pos hr]
      simp only [ZeroMemClass.coe_zero,map_zero]
      exact mul_nonneg hc (rpow_nonneg (size_pos r).le _)
    rw [dif_neg hr,← InfinitePlace.norm_embedding_eq]
    exact (hb r hr j.embedding).trans (mul_le_mul_of_nonneg_right (scale_bound v a ι h j)
      (rpow_nonneg (size_pos r).le _))
  · intro r hr
    rw [dif_neg hr]
    exact hu r hr
  · intro r hr
    rw [dif_neg hr]
    exact he r hr

end GLPrime.Swell
end
end

-- Swell.Discriminant
section
/-! The ramification budget and the exact number of digits used by the extension. -/
noncomputable section
open NumberField Finset CurveBSD.BSD P7
open scoped Matrix Classical
namespace GLPrime.Swell
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime]
variable {e : E →+* ℚ_[p]} {B C m k q n : ℕ} [NeZero q] {ρ : GQ →* M₂ ℚ_[p]}
variable (v : LocalBase e) [Places E] (a : Primitive ρ m) (T : Witness ρ B C m k q)

open Graph Real Extension
variable {ι : E →+* ℂ} {f : ℕ → ℂ} {w P d M b : ℕ}
variable (A : Origin ρ e ι f w B P)

def width (d B C m k M : ℕ) := sampleAt d B C m k + d * M + (m+1)

structure Allowed (p d B C w m k P q b M : ℕ) (sizeFac c U : ℝ) : Prop where
  pos : 0 < c
  exponent : q ≤ p^C
  lower : waste B C m k ≤ b
  cover : (p : ℝ)^(5*sampleAt d B C m k)*q ≤ c
  values : sizeFac^(m+1)*(m+1:ℝ) ≤ c
  small : (P:ℝ)+q ≤ c*U
  disc : ((P:ℝ)+q)^2 + (5 * (width d B C m k M : ℝ) * Real.log p + Real.log q) ≤ c*U

variable (D : Cut A.hr q n)

lemma cut_unram (r : Nat.Primes) (hr : r ∉ omitted P q) : D.F.Unram r := by
  intro g hg
  exact ((D.same g 1).mpr ((A.unram_label hr hg n).trans
    (map_one (label A.hr q n)).symm)).trans (map_one D.res)

lemma disc_bound :
    D.F.logRootDisc ≤ ((P:ℝ)+q)^2 + (5*(n:ℝ)*Real.log p + Real.log q) := by
  have hd : Module.finrank ℚ D.F ≤ p^(5*n)*q := by
    simpa only [P2.Level.G,IsGalois.card_aut_eq_finrank] using D.size
  refine (D.F.logRootDisc_le _ (cut_unram A D)).trans (add_le_add (omit_cost P q) ?_)
  refine (log_le_log (Nat.cast_pos.mpr Module.finrank_pos) (Nat.cast_le.mpr hd)).trans_eq ?_
  have hp' := hp.out.pos
  have hq := NeZero.pos q
  rw [Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) (by positivity),log_pow]
  norm_num

lemma word_dot {c : ℝ} (F : Coefficients A v a q c) (hn : v.d*M + a.s ≤ n)
    {r : Nat.Primes} (hr : r ∉ omitted P q) {x y : D.F.G}
    (h : IsConj (D.res (frob r)) (x⁻¹*y)) :
    (v.reduce M ∘ basisRow T (D.lift y) ∘ rowsIndex m) ⬝ᵥ
      (v.reduce M ∘ basisCol v a T (D.lift x)⁻¹ ∘ rowsIndex m) =
        v.radix.wd M (F.val r) := by
  obtain ⟨g,hg,hl⟩ := D.solve_conj _ h
  rw [move_dot,pairing]
  exact packet_eq v a (F.val r) _ g hn (F.local_eq r hr g hg)
    ((label_agree hl).1.trace A.hr m)

lemma high (d B C m k M : ℕ) (s : ℕ) (hs : s ≤ m+1) :
    d*M+s ≤ width d B C m k M := by unfold width;omega

lemma low (d B C m k M : ℕ) : sampleAt d B C m k ≤ width d B C m k M :=
  by unfold width;omega

end GLPrime.Swell
end
end

-- Swell.Tags
section
/-! Source representatives, their residues and the two parity conditions. -/
noncomputable section
open NumberField Finset CurveBSD.BSD P7
open scoped Matrix Classical
namespace GLPrime.Swell
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime]
variable {e : E →+* ℚ_[p]} {B C m k q n : ℕ} [NeZero q] {ρ : GQ →* M₂ ℚ_[p]}
variable (v : LocalBase e) [Places E] (a : Primitive ρ m) (T : Witness ρ B C m k q)

open Extension
variable {hr : rich ρ B} (D : Cut hr q n) {c : ℝ} {M : ℕ}

def originTag (i : Fin (rank m+(k+1))) : GQ :=
  (T.source (colsIndex m k i) : GQ)⁻¹

structure SourceTags (d : ℕ) (c : ℝ) where
  colors : Colors D.F (Fin (rank m+(k+1))) c
  eq : ∀ i y, label hr q (sampleAt d B C m k) (D.lift (colors.color i y)) =
    label hr q (sampleAt d B C m k) (originTag T i)

namespace SourceTags
variable {T D} {d : ℕ} (S : SourceTags T D d c)

lemma inverse (i y) :
    label hr q (sampleAt d B C m k) (D.lift (S.colors.color i y))⁻¹ =
      label hr q (sampleAt d B C m k) (T.source (colsIndex m k i)) := by
  rw [map_inv,S.eq,originTag,map_inv,inv_inv]

lemma trivial (i y) : Eich.cycl q (D.lift (S.colors.color i y)) = 1 := by
  have h := (label_agree (S.inverse i y)).2
  rw [map_inv, show Eich.cycl q (T.source (colsIndex m k i)) = 1
    from (T.source (colsIndex m k i)).property,inv_eq_one] at h
  exact h

def point (y : Fin (rank m+(k+1)) × S.colors.idx) : Kernel q :=
  ⟨(D.lift (S.colors.color y.1 y.2))⁻¹,
    by rw [MonoidHom.mem_ker,map_inv,S.trivial,inv_one]⟩

variable (S' : SourceTags T D v.d c)

lemma parity (hm : 0 < m) (hq : q ≤ p^C) (b : ℕ)
    (y : Fin (rank m+(k+1)) × S'.colors.idx) (j : Fin (rank m+(k+1))) :
    v.radix.t b ∣ (v.reduce b ∘ basisCoord T (S'.point y) ∘ colsIndex m k) j -
      if j = y.1 then 1 else 0 := by
  have ht := at_source v T hm hq (S'.point y) (colsIndex m k y.1)
    (S'.inverse y.1 y.2) (colsIndex m k j) b
  simpa only [Function.comp_apply,Equiv.apply_eq_iff_eq] using ht

lemma powers (χ : D.F.G →* (v.radix.W M)ˣ)
    (hχ : ∀ g : GQ, (χ (D.res g)).val = v.reduce M (cyclotomicChar Ω p g).val)
    {b : ℕ} (hb : b ≤ M) (y : Fin (rank m+(k+1)) × S'.colors.idx) (l : Fin (k+1)) :
    v.reduce b (control k (S'.point y) l) =
      v.radix.red hb ((χ (S'.colors.color y.1 y.2))⁻¹).val ^ l.val := by
  have hg : D.res (S'.point y) = (S'.colors.color y.1 y.2)⁻¹ := by
    change D.res (D.lift _)⁻¹ = _
    rw [map_inv,D.lift_res]
  rw [← map_inv,← hg,hχ,v.agreement,control,map_pow]

end SourceTags

lemma sink_parity (hm : 0 < m)
    {x : D.F.G} (i : Fin (rank m))
    (he : label hr q (sampleAt v.d B C m k) (D.lift x) =
      label hr q (sampleAt v.d B C m k) (T.sink (rowsIndex m i)))
    (j : Fin (rank m)) (M : ℕ) :
    v.radix.t M ∣ (v.reduce M ∘ basisRow T (D.lift x) ∘ rowsIndex m) j -
      if j = i then 1 else 0 := by
  have ht := at_sink v T hm (rowsIndex m i) he (rowsIndex m j) M
  simpa only [Function.comp_apply,Equiv.apply_eq_iff_eq] using ht

end GLPrime.Swell
end
end

-- Swell.Palette
section
/-! A progression-masked palette at one scale. -/
noncomputable section
open NumberField Finset CurveBSD.BSD P7
open scoped Matrix Classical
namespace GLPrime.Swell
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime]
variable {e : E →+* ℚ_[p]} {B C m k q n : ℕ} [NeZero q] {ρ : GQ →* M₂ ℚ_[p]}
variable (v : LocalBase e) [Places E] (a : Primitive ρ m) (T : Witness ρ B C m k q)

open Graph Extension
variable {ι : E →+* ℂ} {f : ℕ → ℂ} {w P : ℕ} {c : ℝ}
variable (A : Origin ρ e ι f w B P) (s : Point v.radix) (i : Fin (k+1))

include A in
lemma paint
    (hm : 0 < m)
    (h : Allowed p v.d B C w m k P q ((program v ι w B C m s i).b n)
      ((program v ι w B C m s i).M n) (sizeFactor v ι) c (s.buffer n)) (b : ℕ) :
    ∃ pal : Palette (program v ι w B C m s i) n c,
    ∃ gate : ResidueGate pal,
      ∀ r, gate.value ι r = ι v.twist ^ a.s * masked f m P q b r := by
  let Z := program v ι w B C m s i
  have trim : Z.trim n = waste B C m k := min_eq_left h.lower
  let t := width v.d B C m k (Z.M n)
  have ht : v.d * Z.M n + a.s ≤ t := high _ _ _ _ _ _ _ (divisor_bound a.bound)
  have hl : sampleAt v.d B C m k ≤ t := low ..
  have ht' : 0 < t := lt_of_lt_of_le ((v.pos).trans_le
      (Nat.le_add_right _ _)) hl
  obtain ⟨T⟩ := GLPrime.Fiber.witness A.hr hm h.exponent k
  obtain ⟨F⟩ := coefficients v a A (q:=q) h.pos.le h.values
  obtain ⟨D⟩ := finite_level A.hr q A.odd ht'
  obtain ⟨χ,hχ⟩ := D.cyclotomic v ((Nat.le_add_right _ _).trans ht)
  obtain ⟨U,hU⟩ := D.shades hl h.cover (originTag T)
  let S : SourceTags T D v.d c := ⟨U,hU⟩
  obtain ⟨V,hV⟩ := D.shades hl h.cover (T.sink ∘ rowsIndex m)
  choose pick hpick using chooseRow v a T
  have card : ((omitted P q).card:ℝ) ≤ c * Z.B n :=
    (card_primes (by positivity : (0:ℝ) ≤ (P:ℝ)+q)).trans h.small
  have disc : D.F.logRootDisc ≤ c * Z.B n := (disc_bound A D).trans h.disc
  let source := fun g => v.reduce (Z.M n) ∘ basisCol v a T (D.lift g)⁻¹ ∘ rowsIndex m
  let target := fun g => v.reduce (Z.M n) ∘ basisRow T (D.lift g) ∘ rowsIndex m
  let extra := fun y => v.reduce (Z.b n) ∘ control k (S.point y)
  let hsp : Spread (p:=Z) (n:=n) (fun y : Fin Z.N × S.colors.idx =>
      source (S.colors.color y.1 y.2)) := by
    refine {
      aug := extra
      D := interpret v a T (rowsIndex m) (Equiv.refl _) (colsIndex m k) (Z.b n)
      D_surj := ?_
      k := fun y => v.reduce (Z.b n) ∘ basisCoord T (S.point y) ∘ colsIndex m k
      D_aug := ?_
      parity := ?_
    }
    · rw [trim]
      exact interpret_surj v a T (rowsIndex m) (Equiv.refl _) (colsIndex m k) (Z.b n)
    · intro y
      have er : Z.red (Z.b_le_M n) ∘ source (S.colors.color y.1 y.2) =
          v.reduce (Z.b n) ∘ basisCol v a T (S.point y) ∘ rowsIndex m :=
        funext fun j => v.agreement (Z.b_le_M n) _
      erw [er, trim]
      exact interpret_read v a T (rowsIndex m) (Equiv.refl _) (colsIndex m k) _ (S.point y)
    · exact S.parity v hm h.exponent _
  let pal : Palette Z n c := {
    bad := omitted P q
    bad_card := card
    val := F.val
    zero := F.zero
    bound := F.bound
    F := D.F
    disc := disc
    unram := cut_unram A D
    chi := χ
    cyclo := fun r hr => D.cyclo_prime v (A.good.trans_le (outside hr).1).ne' hχ
    col := source
    pick := fun g => v.reduce (Z.M n) ∘ pick (D.lift g)⁻¹ ∘ rowsIndex m
    pick_dot := fun g => (move_dot v _ (rowsIndex m) _ _).trans
      ((congrArg (v.reduce _) (hpick (D.lift g)⁻¹)).trans (map_one _))
    row := target
    dot := fun r hr x y hg => word_dot v a T A D F ht hr hg
    src := S.colors
    snk := V
    parity := fun j y l => sink_parity v T D hm j (hV j y) l _
    spread := hsp
    aug := fun y j => S.powers v χ hχ (Z.b_le_M n) y j
  }
  refine ⟨pal,{
    accept := fun r => decide (r.val % q=b)
    keep := fun y => decide ((Eich.cycl q (D.lift y)).val.val=b)
    compatible := ?_
  },?_⟩
  · intro r hr j y z hcon
    have he := D.compatible (outside hr).2 (S.trivial j y) hcon
    rw [he]
  · intro r
    change (if decide (r.val % q=b) then ι (F.val r) else 0) = _
    unfold masked
    by_cases hr : r ∈ omitted P q
    · simp [hr,F.zero r hr]
    simp [hr,F.arch r hr]

end GLPrime.Swell
end
end

-- Swell.Charges
section
/-! Finite mass bounds for the prime functional. -/
noncomputable section
open NumberField Finset CurveBSD.BSD P7
open scoped Matrix Classical
namespace GLPrime.Swell
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime]
variable {e : E →+* ℚ_[p]} {B C m k q n : ℕ} [NeZero q] {ρ : GQ →* M₂ ℚ_[p]}
variable (v : LocalBase e) [Places E] (a : Primitive ρ m) (T : Witness ρ B C m k q)

open Real Graph
variable {w P : ℕ} {ι : E →+* ℂ} {f : ℕ → ℂ} {c Y : ℝ}

def scaledValues (u : ℂ) (f : ℕ → ℂ) (m P q b : ℕ) (r : Nat.Primes) :=
  u * masked f m P q b r

lemma score_scale (u : ℂ) (b : ℕ) (x Y : ℝ) (φ : ℝ → ℂ) :
    score (primes Y) (charges (scaledValues u f m P q b)) (site x) φ =
      u * score (primes Y) (charges (masked f m P q b)) (site x) φ := by
  simp only [score,charges,scaledValues,Finset.mul_sum]
  apply sum_congr rfl
  intros
  ring

variable {A : Origin ρ e ι f w B P} (F : Coefficients A v a q c)
include F

lemma scaled_bound (hc : 0 ≤ c) (b : ℕ) (r : Nat.Primes) :
    ‖charges (scaledValues (ι v.twist ^ a.s) f m P q b) r‖ ≤ c * (size r)^degree w m := by
  rw [charges,scaledValues,norm_mul,Complex.norm_real,Real.norm_of_nonneg (weight_pos _).le]
  have hl : weight r ≤ 1 :=
    (div_le_one (size_pos _)).mpr (Real.log_le_self (size_pos _).le)
  refine (mul_le_of_le_one_left (norm_nonneg _) hl).trans ?_
  have hv := F.bound r (InfinitePlace.mk ι)
  have hn := mul_nonneg hc (rpow_nonneg (size_pos r).le (degree w m))
  rw [masked]
  by_cases h : r ∈ omitted P q
  · simpa [h] using hn
  by_cases he : r.val % q=b
  · rw [if_neg h,if_pos he,← F.arch r h]
    exact hv
  simpa [h,he] using hn

lemma weighted_total (hc : 0 ≤ c) (hy : 0 ≤ Y) (b : ℕ) :
    (∑ r ∈ primes Y, ‖charges (scaledValues (ι v.twist ^ a.s) f m P q b) r‖) ≤
      Y * (c * Y ^ degree w m) := by
  refine le_trans (b:=∑ _r ∈ primes Y, c * Y ^ degree w m) (sum_le_sum ?_) ?_
  · intro r hr
    exact (scaled_bound v a F hc b r).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (size_pos r).le (mem_primes.mp hr) (degree_nn w m)) hc)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_primes hy) (by positivity)

lemma charges_real (hι : (InfinitePlace.mk ι).IsReal) (b : ℕ) (r : Nat.Primes) :
    (charges (scaledValues (ι v.twist ^ a.s) f m P q b) r).im = 0 := by
  have hr (x : E) : (ι x).im = 0 := by
    rw [← Complex.conj_eq_iff_im, ← ComplexEmbedding.conjugate_coe_eq]
    rw [ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_of_mk_isReal hι)]
  rw [charges,scaledValues,masked]
  by_cases h : r ∈ omitted P q
  · simp [h]
  by_cases he : r.val % q=b
  · rw [if_neg h,if_pos he,← F.arch r h]
    simp [Complex.mul_im,hr]
  simp [h,he]

end GLPrime.Swell
end
end

-- Swell.Response
section
/-! A pointwise weighted trace estimate under explicit numerical inequalities. -/
noncomputable section
open NumberField Finset CurveBSD.BSD P7
open scoped Matrix Classical
namespace GLPrime.Swell
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime]
variable {e : E →+* ℚ_[p]} {B C m k q n : ℕ} [NeZero q] {ρ : GQ →* M₂ ℚ_[p]}
variable (v : LocalBase e) [Places E] (a : Primitive ρ m) (T : Witness ρ B C m k q)

open Graph Real
variable {w P b t : ℕ} {ι : E →+* ℂ} {f : ℕ → ℂ}
variable {δ y Y c d U D A K l W h ε : ℝ} (s : Point v.radix)

def Barrier (A K : ℝ) :=
  ∀ (p : Plan) (n : ℕ) (c d C k w h ε : ℝ) (u s : Fin p.u → ℝ),
    Clearance p n c d C A K k w h ε u s →
    ∀ (pal : Palette p n d) (g : ResidueGate pal) (ι : p.E →+* ℂ),
    InfinitePlace.mk ι = p.star →
    ¬ Kicks p.star.IsReal u s (p.X n) (p.R n) c (primeTest (g.value ι) (p.X n))

lemma barrier : ∃ A K, 1 ≤ A ∧ 0 < K ∧ Barrier A K := obstruction

def standardSum (f : ℕ → ℂ) (m P q b t : ℕ) (x Y δ y : ℝ) :=
  score (primes Y) (charges (masked f m P q b)) (site x) (profile δ y t)

structure Ready (v : LocalBase e) (ι : E →+* ℂ) (w B C m P q t : ℕ)
    (s : Point v.radix) (Y c d U A K l W h ε : ℝ) : Prop where
  cap : 8 ≤ c
  cost : 32 * t ≤ c
  width : 4 ≤ s.x ^ slope (deg E) w m
  support : exp (c+1) * s.x ≤ Y
  remainder : (Y * (d * Y ^ degree w m)) * (16 / s.x ^ slope (deg E) w m)^t ≤
    s.x ^ (degree w m - 1/8 - 2)
  valid : ∀ i : Fin (2*t+1), let Z := program v ι w B C m s i
    Allowed p v.d B C w m (2*t) P q (Z.b 0) (Z.M 0) (sizeFactor v ι) d s.b
  clear : ∀ i : Fin (2*t+1), let Z := program v ι w B C m s i
    Clearance Z 0 c d U A K l W h ε (wage (1/8) i) (fun _ => degree w m - 1/8)

lemma response_bound (L : Origin ρ e ι f w B P)
    (hb : Barrier A K) (hm : 0 < m) (ht : 0 < t)
    (hg : Ready v ι w B C m P q t s Y c d U A K l W h ε)
    (hd : δ ≤ 1/4) (hp' : 0 ≤ δ) (hl : 1/2 ≤ y) (hy : y ≤ 2) (b : ℕ) :
    ‖standardSum f m P q b t s.x Y δ y‖ ≤
      sizeFactor v ι ^ (m+1) * s.x ^ (degree w m - 1/8) := by
  let i₀ : Fin (2*t+1) := ⟨0,by omega⟩
  have ok := hg.valid i₀
  have hx : 0 < s.x := lt_trans zero_lt_one (s.gt 0)
  have hY := (mul_pos (exp_pos _) hx).le.trans hg.support
  obtain ⟨a⟩ := primitive L.hr m
  obtain ⟨F⟩ := coefficients v a L (q:=q) ok.pos.le ok.values
  let u := ι v.twist ^ a.s
  have hu : u ≠ 0 := pow_ne_zero _ ((map_ne_zero ι).mpr v.twist_ne)
  let f' := scaledValues u f m P q b
  have hu' : ‖u⁻¹‖ ≤ sizeFactor v ι ^ (m+1) := inverse_bound v a ι
  let S := primes Y
  let H := degree w m - 1/8
  let R := s.x ^ slope (deg E) w m
  have he : (∑ r ∈ S, ‖charges f' r‖) * (16 / R)^t ≤ s.x ^ (H - 2) := by
    have hr : 0 < R := by unfold R;positivity
    exact (mul_le_mul_of_nonneg_right (weighted_total v a F ok.pos.le hY b)
      (pow_nonneg (by positivity : 0 ≤ 16/R) t)).trans hg.remainder
  have hb' : ‖score S (charges f') (site s.x) (profile δ y t)‖ < s.x ^ H := by
    by_contra! hh
    have hr : (InfinitePlace.mk ι).IsReal → ∀ r ∈ S, (charges f' r).im = 0 :=
      fun hι r _ => charges_real v a F hι b r
    obtain ⟨i,hi⟩ := witness S (charges f') (site s.x) hr hx ht hd hp' hl hy
      hg.width hg.cap hg.cost he hh (1/8)
    obtain ⟨pal,g,eq⟩ := paint v a L s i hm (hg.valid i) b
    apply hb _ 0 _ _ _ _ _ _ _ _ _ (hg.clear i) pal g ι rfl
    rw [show g.value ι = f' from funext eq]
    exact extend_finite hx hg.width hg.support hi
  change ‖score (primes Y) (charges (scaledValues u f m P q b)) (site s.x) _‖ < _ at hb'
  rw [score_scale] at hb'
  have he' : ‖u * standardSum f m P q b t s.x Y δ y‖ ≤ s.x ^ H := hb'.le
  calc
    _ = ‖u⁻¹ * (u * standardSum f m P q b t s.x Y δ y)‖ := by rw [inv_mul_cancel_left₀ hu]
    _ ≤ _ := (norm_mul_le _ _).trans (mul_le_mul hu' he' (norm_nonneg _)
      ((norm_nonneg _).trans hu'))

end GLPrime.Swell
end
end

end Ogp01AnglesFixedProof
end SignedDelta
