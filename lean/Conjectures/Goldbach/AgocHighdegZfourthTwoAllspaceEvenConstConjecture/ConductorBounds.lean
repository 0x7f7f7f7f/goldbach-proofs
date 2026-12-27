import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.QuadSieve
import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.DualTorus
import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.MetricFacts

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from ConductorBounds in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


section

/-! Exact squarefree ideal conductors. All characters are labeled in a common
finite product. Disjointness of the different conductor strata follows from
surjectivity of the residue map. -/

noncomputable section
open Finset NumberField
open scoped Classical

namespace Qrt2.Band
open Qrt2.Field Sieve

abbrev Factors := Finset (Ideal O)
abbrev Code (P : Factors) := (p : P) → AddChar (O ⧸ p.val) ℂ
abbrev Term (P : Factors) := (_ : Factors) × Code P

variable {P : Factors} (hp : ∀ p ∈ P, Prime p)

def center (a : Code P) : AddChar Triple ℂ where
  toFun y := ∏ p : P, a p (Sieve.reduce P y p)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by simp only [map_add,Pi.add_apply,AddChar.map_add_eq_mul,
    prod_mul_distrib]

lemma center_apply (a : Code P) (y : Triple) :
    center a y = ∏ p : P, a p (Sieve.reduce P y p) := rfl

include hp in
lemma center_unit (a : Code P) (y : Triple) : ‖center a y‖ = 1 := by
  let := residueFintype hp
  rw [center_apply,Qrt2.metric_prod]
  simp [AddChar.norm_apply]

include hp in
lemma center_injective : Function.Injective (center (P := P)) := by
  intro a b he
  funext p
  refine AddChar.ext _ _ fun x => ?_
  obtain ⟨y,hy⟩ := reduce_surjective hp (Pi.single p x)
  have ha (c : Code P) : center c y = c p x := by
    rw [center_apply,hy,prod_eq_single_of_mem p (mem_univ p)]
    · rw [Pi.single_eq_same]
    intro q _ hq
    rw [Pi.single_eq_of_ne hq,AddChar.map_zero_eq_one]
  rw [← ha a,← ha b,he]

def modes (q : Factors) (p : P) : Finset (AddChar (O ⧸ p.val) ℂ) :=
  let := residueFintype hp
  if p.val ∈ q then univ.erase 0 else {0}

def stratum (q : Factors) : Finset (Code P) :=
  Fintype.piFinset (modes hp q)

def band (S : Finset Factors) : Finset (Term P) := S.sigma (fun q => stratum hp q)

lemma mem_stratum {q : Factors} {a : Code P} :
    a ∈ stratum hp q ↔ ∀ p : P, (a p ≠ 0 ↔ p.val ∈ q) := by
  rw [stratum,Fintype.mem_piFinset]
  refine forall_congr' fun p => ?_
  by_cases h : p.val ∈ q <;> simp [modes,h]

lemma stratum_unique {q d : Factors} (hq : q ⊆ P) (hd : d ⊆ P) {a : Code P}
    (h : a ∈ stratum hp q) (h' : a ∈ stratum hp d) : q = d := by
  ext p
  by_cases hP : p ∈ P
  · exact ((mem_stratum hp).mp h ⟨p,hP⟩).symm.trans ((mem_stratum hp).mp h' ⟨p,hP⟩)
  · exact iff_of_false (fun h => hP (hq h)) (fun h => hP (hd h))

lemma band_inj {S : Finset Factors} (hs : ∀ q ∈ S, q ⊆ P) :
    Set.InjOn (fun x : Term P => center x.snd) (band hp S) := by
  rintro ⟨q,a⟩ hq ⟨d,b⟩ hd he
  obtain ⟨hq,ha⟩ := mem_sigma.mp hq
  obtain ⟨hd,hb⟩ := mem_sigma.mp hd
  have he' : a = b := center_injective hp he
  exact congrArg₂ (fun (q : Factors) (x : Code P) => (⟨q,x⟩ : Term P))
    (stratum_unique hp (hs _ hq) (hs _ hd) ha (he'.symm ▸ hb)) he'

lemma center_annihilates {q : Factors} {a : Code P} (ha : a ∈ stratum hp q)
    {v : Triple} (hv : ∀ p ∈ q, ofTriple v ∈ p) : center a v = 1 := by
  rw [center_apply]
  apply prod_eq_one
  intro p _
  by_cases h : p.val ∈ q
  · have h0 : Sieve.reduce P v p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hv p.val h)
    rw [h0,AddChar.map_zero_eq_one]
  · have h0 := not_not.mp (((mem_stratum hp).mp ha p).not.mpr h)
    rw [h0,AddChar.zero_apply]

lemma modes_sum (q : Factors) (y : Triple) (p : P) :
    ∑ ψ ∈ modes hp q p, ψ (Sieve.reduce P y p) =
      if p.val ∈ q then
        ((if ofTriple y ∈ p.val then (p.val.absNorm : ℂ) else 0) - 1) else 1 := by
  let := residueFintype hp
  by_cases h : p.val ∈ q
  · have hc : Fintype.card (O ⧸ p.val) = p.val.absNorm :=
      (Nat.card_eq_fintype_card).symm.trans (Ideal.absNorm_eq_natCard p.val).symm
    have he : Sieve.reduce P y p = 0 ↔ ofTriple y ∈ p.val := Ideal.Quotient.eq_zero_iff_mem
    rw [modes,ite_eq_left h,ite_eq_left h,sum_erase_eq_sub (mem_univ _),
      AddChar.sum_apply_eq_ite,he,hc,AddChar.zero_apply]
  · simp [modes,h]

lemma center_sum {q : Factors} (hq : q ⊆ P) (y : Triple) :
    ∑ a ∈ stratum hp q, center a y = (ramValue q (ofTriple y) : ℂ) := by
  let f (p : Ideal O) : ℂ := (if ofTriple y ∈ p then (p.absNorm : ℂ) else 0) - 1
  calc
    _ = ∏ p : P, ∑ ψ ∈ modes hp q p, ψ (Sieve.reduce P y p) :=
      (prod_univ_sum (modes hp q) (fun p ψ => ψ (Sieve.reduce P y p))).symm
    _ = ∏ p ∈ P, if p ∈ q then f p else 1 := by
      rw [← prod_attach P]
      exact prod_congr rfl fun p _ => modes_sum hp q y p
    _ = _ := by
      rw [prod_ite_mem,inter_eq_right.mpr hq]
      simp only [f,ramValue,Complex.ofReal_prod,Complex.ofReal_sub,Complex.ofReal_one,
        apply_ite Complex.ofReal,Complex.ofReal_natCast,Complex.ofReal_zero]

lemma band_sum {S : Finset Factors} (hs : ∀ q ∈ S, q ⊆ P) (c : Factors → ℂ) (y : Triple) :
    ∑ x ∈ band hp S, c x.fst * center x.snd y =
      ∑ q ∈ S, c q * ramValue q (ofTriple y) := by
  rw [band,sum_sigma]
  refine sum_congr rfl fun q hq => ?_
  simp only [← mul_sum,center_sum hp (hs q hq)]

end Qrt2.Band

end
end

section

/-! A single volume convention for the four-corner estimate. The collision
quantity measures the weighted mass at a prescribed residue at each new prime.
It applies both to small primes admitting pointwise fibre bounds and to large
primes where the size of a nonzero difference controls its prime divisors. -/

noncomputable section
open Finset NumberField
open scoped Classical BigOperators

namespace Qrt2.Band
open Qrt2.Field Sieve Supply

variable {N M T D : ℕ} [NeZero N]

def cell (N M T : ℕ) (x : O) : Finset (Edge.Grid N) :=
  (classBox (3*T) M x).image (Edge.reduce N)

def Lift (T : ℕ) (A : Finset (Edge.Grid N)) (a : Edge.Grid N → Triple) : Prop :=
  ∀ i ∈ A, Edge.reduce N (a i) = i ∧ ‖a i‖ ≤ T

def hit (U : Factors) (y : Triple) : ℝ :=
  ∑ p ∈ U, if ofTriple y ∈ p then 1/(p.absNorm : ℝ) else 0

def Bias (U : Factors) (T : ℕ) (A : Finset (Edge.Grid N)) (a : Edge.Grid N → Triple)
    (δ : ℝ) : Prop :=
  ∀ z : Triple, ‖z‖ ≤ (3:ℝ)*T → (𝔼 i ∈ A, hit U (a i-z)) ≤ δ

def Matches (T : ℕ) (K : Edge.Grid N → ℂ) (S : Finset Factors) (c : Factors → ℂ) : Prop :=
  ∀ y ∈ box3 ((5:ℝ)*T), K (Edge.reduce N y) =
    ∑ q ∈ S, c q * ramValue q (ofTriple y)

structure Short (M D : ℕ) (P U : Factors) (S : Finset Factors) (c : Factors → ℂ)
    (C W : ℝ) : Prop where
  prime : ∀ p ∈ P, Prime p
  away : ∀ p ∈ P, ¬p ∣ modulus M
  small : U ⊆ P
  sub : ∀ q ∈ S, q ⊆ P
  new : ∀ q ∈ S, (q ∩ U).Nonempty
  size : ∀ q ∈ S, Sieve.period q ≤ D
  base : 1 ≤ C
  scale : 0 ≤ W
  coeff : ∀ q ∈ S, ‖c q‖ * Sieve.period q ≤ W * C ^ q.card

def localCost (C : ℝ) := 256 * C^4

def productCost (P : Factors) (C : ℝ) :=
  ∏ p ∈ P, (1 + localCost C / (p.absNorm : ℝ))

def shortPrice (T M D : ℕ) (P U : Factors) (S : Finset Factors) (c : Factors → ℂ)
    (C W δ : ℝ) : ℝ :=
  (6*(T : ℝ)+1)^4 / (Supply.period M : ℝ) *
    (W^4 * productCost P C * localCost C * ((∑ p ∈ U, 1/(p.absNorm : ℝ)^2) + 6*δ)) +
    16*(6*(T : ℝ)+1)^3 * (Supply.period M : ℝ) * (D : ℝ)^4 * (∑ q ∈ S, ‖c q‖ * Sieve.period q)^4

lemma hit_nonneg (U : Factors) (y : Triple) : 0 ≤ hit U y := by
  unfold hit
  exact sum_nonneg fun p _ => by split <;> positivity

lemma hit_neg (U : Factors) (y : Triple) : hit U (-y) = hit U y := by
  simp only [hit,map_neg,neg_mem_iff]

omit [NeZero N] in
theorem bias_of_mass {U : Factors} {A : Finset (Edge.Grid N)} {a : Edge.Grid N → Triple}
    {b : Ideal O → ℝ}
    (hb : ∀ p ∈ U, ∀ z : Triple, (𝔼 i ∈ A, if ofTriple (a i-z) ∈ p then (1:ℝ) else 0) ≤ b p) :
    Bias U T A a (∑ p ∈ U, b p / (p.absNorm : ℝ)) := by
  intro z _
  unfold hit
  rw [expect_sum_comm]
  refine sum_le_sum fun p hp => ?_
  have he := div_le_div_of_nonneg_right (hb p hp z) (Nat.cast_nonneg p.absNorm)
  rw [expect_div] at he
  simpa only [ite_div,zero_div] using he

omit [NeZero N] in
theorem bias_of_quotient {U : Factors} {A : Finset (Edge.Grid N)} {a : Edge.Grid N → Triple}
    {b : Ideal O → ℝ}
    (hb : ∀ p ∈ U, ∀ z : O ⧸ p,
      (𝔼 i ∈ A, if Ideal.Quotient.mk p (ofTriple (a i)) = z then (1:ℝ) else 0) ≤ b p) :
    Bias U T A a (∑ p ∈ U, b p / (p.absNorm : ℝ)) := by
  refine bias_of_mass fun p hp z => ?_
  have he := hb p hp (Ideal.Quotient.mk p (ofTriple z))
  simpa only [Ideal.Quotient.eq,map_sub] using he

end Qrt2.Band

end
end

section

/-! Angular coordinates for additive characters and their separation.
The same argument applies after twisting every center by a fixed character.
Only a short nonzero element of an ideal is needed. -/

noncomputable section
open Finset NumberField
open scoped Classical

namespace Qrt2.Band
open Qrt2.Field Sieve Supply Fejer

abbrev Axis := Fin 4
abbrev Space := Axis → ℝ

abbrev Tone := AddChar Triple ℂ
def Unitary (k : Tone) : Prop := ∀ v, ‖k v‖ = 1

def angular (k : Tone) : Space := fun i => Complex.arg (k (axisVec i))

def phaseForm (w : Space) : Triple →+ ℝ where
  toFun v := (v.1 : ℝ)*w 0 + v.2.1*w 1 + v.2.2.1*w 2 + v.2.2.2*w 3
  map_zero' := by simp
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,Int.cast_add]
    ring

def expI : AddChar ℝ ℂ where
  toFun x := Complex.exp (x * Complex.I)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [Complex.ofReal_add,add_mul,Complex.exp_add]

lemma expI_angle {z : ℂ} (hz : ‖z‖ = 1) : expI z.arg = z := by
  change Complex.exp (z.arg * Complex.I) = z
  simpa only [hz,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I z

lemma expI_small {x : ℝ} (hx : |x| < 1) (he : expI x = 1) : x = 0 := by
  change Complex.exp (x * Complex.I) = 1 at he
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp he
  have hn' := congrArg Complex.im hn
  norm_num [Complex.mul_im] at hn'
  rw [hn',abs_mul,abs_of_pos (by positivity : (0:ℝ)<2*Real.pi)] at hx
  have hlt : |(n:ℝ)| < 1 := by nlinarith [Real.pi_gt_three,abs_nonneg (n:ℝ)]
  have hlt' : |n| < 1 := by exact_mod_cast hlt
  rw [abs_lt] at hlt'
  have h0 : n = 0 := by omega
  simp [hn',h0]

lemma triple_decomp (v : Triple) :
    v = v.1 • axisVec 0 + v.2.1 • axisVec 1 + v.2.2.1 • axisVec 2 + v.2.2.2 • axisVec 3 := by
  have he := entries_expand v
  rw [Fin.sum_univ_four] at he
  exact he.symm

lemma tone_angle {k : Tone} (hu : Unitary k) (v : Triple) :
    expI (phaseForm (angular k) v) = k v := by
  have he (i : Axis) : expI (angular k i) = k (axisVec i) := expI_angle (hu _)
  have hv := congrArg k (triple_decomp v)
  change expI ((v.1:ℝ)*angular k 0 + v.2.1*angular k 1 + v.2.2.1*angular k 2 + v.2.2.2*angular k 3) = _
  rw [hv]
  simp only [← zsmul_eq_mul,AddChar.map_add_eq_mul,AddChar.map_zsmul_eq_zpow,he]

lemma small_form {L : ℕ} (hL : 0 < L) {w : Space}
    (hw : ∀ i, |w i| ≤ 1/(64*L)) {v : Triple} (hv : ‖v‖ ≤ 10*(L:ℝ)) :
    |phaseForm w v| < 1 := by
  obtain ⟨h0,h1,h2,h3⟩ := height_iff.mp hv
  have hh (a : ℤ) (ha : |(a:ℝ)| ≤ 10*(L:ℝ)) (i : Axis) : |(a:ℝ)*w i| ≤ 10/64 := by
    rw [abs_mul]
    refine (mul_le_mul ha (hw i) (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  change |(v.1:ℝ)*w 0 + v.2.1*w 1 + v.2.2.1*w 2 + v.2.2.2*w 3| < 1
  refine (abs_add_le _ _).trans_lt ?_
  linarith [abs_add_le ((v.1:ℝ)*w 0) ((v.2.1:ℝ)*w 1),hh _ h0 0,hh _ h1 1,hh _ h2 2,hh _ h3 3,
    abs_add_le ((v.1:ℝ)*w 0 + v.2.1*w 1) ((v.2.2.1:ℝ)*w 2)]

lemma basis_prod_height {L : ℕ} {y : Triple} (hy : ‖y‖ ≤ 2*(L:ℝ)) (i : Axis) :
    ‖prod y (axisVec i)‖ ≤ 10*(L:ℝ) := by
  obtain ⟨a,b,c,d⟩ := y
  simp only [height_iff,abs_le] at hy ⊢
  fin_cases i <;> simp [axisVec,prod] <;> repeat' apply And.intro
  all_goals linarith

def mulBy (y : Triple) : Triple →+ Triple where
  toFun v := prod y v
  map_zero' := by simpa using prod_sub y 0 0
  map_add' x z := by
    have h := prod_sub y (x+z) z
    rw [add_sub_cancel_right] at h
    exact (eq_sub_iff_add_eq.mp h).symm

lemma form_unique {y : Triple} (hy : y ≠ 0) {f : Triple →+ ℝ}
    (h : ∀ i, f (prod y (axisVec i)) = 0) (v : Triple) : f v = 0 := by
  have hz (x : Triple) : f (prod y x) = 0 := by
    have he (i : Axis) : (f.comp (mulBy y)) (axisVec i) = 0 := h i
    have hs := congrArg (f.comp (mulBy y)) (triple_decomp x)
    simp only [map_add,map_zsmul,he,smul_zero,zero_add] at hs
    exact hs
  let I := Ideal.span {ofTriple y}
  have hI : I ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (by rw [←map_zero ofTriple];exact ofTriple_inj.ne hy)
  have hn := Ideal.absNorm_eq_zero_iff.not.mpr hI
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp
    (Ideal.mul_mem_right (ofTriple v) I (Ideal.absNorm_mem I))
  obtain ⟨u,rfl⟩ := ofTriple_onto w
  have hm : prod y u = I.absNorm • v := by
    apply ofTriple_inj
    rw [ofTriple_mul,map_nsmul,nsmul_eq_mul]
    exact hw.symm
  have ht := hz u
  rw [hm,map_nsmul,nsmul_eq_mul] at ht
  exact (mul_eq_zero.mp ht).resolve_left (Nat.cast_ne_zero.mpr hn)

lemma angle_rigid {L : ℕ} (hL : 0 < L) {y : Triple} (hy : y ≠ 0)
    (hb : ‖y‖ ≤ 2*(L:ℝ)) {k l : Tone} (hk : Unitary k) (hl : Unitary l)
    (he : ∀ i, k (prod y (axisVec i)) = l (prod y (axisVec i)))
    (hs : ∀ i, |angular k i - angular l i| ≤ 1 / (64*L)) : k = l := by
  let f := phaseForm (angular k) - phaseForm (angular l)
  have hf (v : Triple) : f v = phaseForm (angular k - angular l) v := by
    simp only [f,AddMonoidHom.sub_apply,phaseForm,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Pi.sub_apply]
    ring
  have hz (i : Axis) : f (prod y (axisVec i)) = 0 := by
    apply expI_small
    · rw [hf]
      exact small_form hL hs (basis_prod_height hb i)
    · change expI (phaseForm (angular k) (prod y (axisVec i)) -
        phaseForm (angular l) (prod y (axisVec i))) = 1
      rw [sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_inv,tone_angle hk,
        tone_angle hl,he]
      exact mul_inv_cancel₀ (norm_ne_zero_iff.mp ((hl _).trans_ne one_ne_zero))
  refine AddChar.ext _ _ fun v => ?_
  have hu := sub_eq_zero.mp (show phaseForm (angular k) v - phaseForm (angular l) v = 0 from
    form_unique hy hz v)
  rw [← tone_angle hk,hu,tone_angle hl]

lemma short_ideal {A : Factors} (hp : ∀ p ∈ A, Prime p) {L : ℕ}
    (hL : Sieve.period A < L^4) :
    ∃ y : Triple, y ≠ 0 ∧ ‖y‖ ≤ 2*(L:ℝ) ∧ ∀ p ∈ A, ofTriple y ∈ p := by
  let := residueFintype hp
  have hcard : (univ : Finset (Residues A)).card < (box3 L).card := by
    rw [card_univ,residue_card]
    refine lt_of_lt_of_le hL ?_
    have h : (L : ℝ)^4 ≤ ((box3 L).card : ℝ) := by
      rw [cube_card]
      gcongr
      linarith
    exact_mod_cast h
  obtain ⟨x,hx,z,hz,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := Sieve.reduce A) (fun _ _ => mem_univ _)
  refine ⟨x-z,sub_ne_zero.mpr hne,?_,fun p hp' => ?_⟩
  · exact (norm_sub_le _ _).trans (by linarith [box_mem.mp hx,box_mem.mp hz])
  · have hv : Sieve.reduce A (x-z) = 0 := by rw [map_sub,he,sub_self]
    exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hv ⟨p,hp'⟩)

lemma unitary_add {k l : Tone} (hk : Unitary k) (hl : Unitary l) : Unitary (k+l) := by
  intro y
  rw [AddChar.add_apply,norm_mul,hk y,hl y,mul_one]

variable {P : Factors} (hp : ∀ p ∈ P, Prime p)

lemma band_separated {S : Finset Factors} (hs : ∀ q ∈ S, q ⊆ P)
    {L : ℕ} (hL : 0 < L) (hl : ∀ q ∈ S, ∀ d ∈ S, Sieve.period q * Sieve.period d < L^4)
    {ξ : Tone} (hξ : Unitary ξ) {u v : Term P} (hu : u ∈ band hp S) (hv : v ∈ band hp S)
    (he : ∀ i, |angular (center u.snd + ξ) i - angular (center v.snd + ξ) i| ≤ 1/(64*L)) :
    u = v := by
  obtain ⟨hq,ha⟩ := mem_sigma.mp hu
  obtain ⟨hd,hb⟩ := mem_sigma.mp hv
  have hU : u.fst ∪ v.fst ⊆ P := union_subset (hs _ hq) (hs _ hd)
  obtain ⟨y,hne,hsize,hdiv⟩ := short_ideal (A := u.fst ∪ v.fst) (fun p h => hp p (hU h))
    ((period_union_le hp (hs _ hq)).trans_lt (hl _ hq _ hd))
  have hmul (i : Axis) (p : Ideal O) (h : p ∈ u.fst ∪ v.fst) :
      ofTriple (prod y (axisVec i)) ∈ p := by
    rw [ofTriple_mul]
    exact Ideal.mul_mem_right _ p (hdiv p h)
  refine band_inj hp hs hu hv (add_right_cancel (b := ξ) ?_)
  refine angle_rigid hL hne hsize (unitary_add (center_unit hp _) hξ)
    (unitary_add (center_unit hp _) hξ) (fun i => ?_) he
  rw [AddChar.add_apply,AddChar.add_apply,
    center_annihilates hp ha (fun p h => hmul i p (mem_union_left _ h)),
    center_annihilates hp hb (fun p h => hmul i p (mem_union_right _ h))]

end Qrt2.Band

end
end

section

/-! A product packing estimate on each translated family of conductors.
Coarse bins bound incomplete geometric sums. Fine bins remember enough
precision to recover the conductor and all its local characters. -/

noncomputable section
open Finset
open scoped Classical

namespace Qrt2.Band
open Supply

abbrev Bin := ℕ × ℕ × Bool

def coarse (T : ℕ) (x : ℝ) := ⌊T*|x|⌋₊
def fine (T R : ℕ) (x : ℝ) := ⌊(64:ℝ)*R*(T*|x| - coarse T x)⌋₊
def tag (T R : ℕ) (x : ℝ) : Bin := (coarse T x,fine T R x,decide (0 ≤ x))
def bins (T R : ℕ) := range (4*T+1) ×ˢ range (64*R) ×ˢ (univ : Finset Bool)
def fee (T : ℕ) (i : Bin) := ((20*(T:ℝ)) / (i.1 + 1 : ℝ))^2

variable {T R : ℕ}

lemma tag_mem (hR : 0 < R) {x : ℝ} (hx : |x| ≤ Real.pi) : tag T R x ∈ bins T R := by
  have ht : T*|x| < (↑(4*T+1 : ℕ) : ℝ) := by
    push_cast
    nlinarith [Real.pi_lt_four]
  have hr : 64*(R:ℝ) * (T*|x| - coarse T x) < (↑(64*R : ℕ) : ℝ) := by
    push_cast
    have he := Nat.lt_floor_add_one ((T:ℝ)*|x|)
    change (T:ℝ)*|x| < (coarse T x : ℝ) + 1 at he
    exact mul_lt_of_lt_one_right (by positivity) (by linarith)
  exact mem_product.mpr ⟨mem_range.mpr (Nat.floor_lt (by positivity) |>.mpr ht),
    mem_product.mpr ⟨mem_range.mpr ((Nat.floor_lt
      (mul_nonneg (by positivity) (sub_nonneg.mpr (Nat.floor_le (by positivity))))).mpr hr),
      mem_univ _⟩⟩

lemma tag_close (hT : 0 < T) (hR : 0 < R) {x y : ℝ} (he : tag T R x = tag T R y) :
    |x-y| ≤ 1 / (64*((R*T : ℕ):ℝ)) := by
  have hc : coarse T x = coarse T y := congrArg Prod.fst he
  have hf : fine T R x = fine T R y := congrArg (fun i => i.2.1) he
  have hs : (0 ≤ x ↔ 0 ≤ y) := by
    have := congrArg (fun i : Bin => i.2.2) he
    simpa [tag] using this
  have low (z : ℝ) : (fine T R z:ℝ) ≤ 64*(R:ℝ) * (T*|z| - coarse T z) :=
    Nat.floor_le (mul_nonneg (by positivity) (sub_nonneg.mpr (Nat.floor_le (by positivity))))
  have high (z : ℝ) : 64*(R:ℝ) * (T*|z| - coarse T z) < (fine T R z:ℝ)+1 :=
    Nat.lt_floor_add_one _
  have hx := low x
  have hx' := high x
  have hy := low y
  have hy' := high y
  rw [hc,hf] at hx hx'
  have h : |(|x|-|y|)| ≤ 1 / (64*((R*T : ℕ):ℝ)) := by
    rw [Nat.cast_mul,abs_le]
    constructor
    · rw [← neg_div,div_le_iff₀ (by positivity)]
      linarith
    · rw [le_div_iff₀ (by positivity)]
      linarith
  by_cases hx0 : 0 ≤ x
  · rwa [abs_of_nonneg hx0,abs_of_nonneg (hs.mp hx0)] at h
  · rw [abs_of_neg (lt_of_not_ge hx0),abs_of_neg (lt_of_not_ge (hs.not.mp hx0)),
      neg_sub_neg,abs_sub_comm] at h
    exact h

lemma summable_fee (n : ℕ) :
    ∑ i ∈ range n, 1/((i:ℝ)+1)^2 ≤ 2 - 2/((n:ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    apply (add_le_add_left ih _).trans
    field_simp
    nlinarith

lemma fee_total (T R : ℕ) : ∑ i ∈ bins T R, fee T i ≤
    (128:ℝ)*R * ((20*(T:ℝ))^2 * 2) := by
  have he : (∑ i ∈ bins T R, fee T i) =
      128*(R:ℝ) * ((20*(T:ℝ))^2 *
        (∑ i ∈ range (4*T+1), 1/((i:ℝ)+1)^2)) := by
    rw [bins,sum_product,mul_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp [fee,div_pow]
    ring
  rw [he]
  gcongr
  exact (summable_fee _).trans (sub_le_self _ (by positivity))

lemma chord_bound {z : ℂ} (hz : ‖z‖ = 1) : |z.arg| ≤ 2 * ‖z-1‖ := by
  have he : Complex.exp (Complex.I * z.arg) = z := by
    rw [mul_comm]
    exact expI_angle hz
  have hb := Real.mul_abs_le_abs_sin (x := z.arg/2)
    (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith [Complex.abs_arg_le_pi z])
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hb
  have hh := Complex.norm_exp_I_mul_ofReal_sub_one (x := z.arg)
  rw [he] at hh
  field_simp at hb
  simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  nlinarith [Real.pi_lt_four,abs_nonneg (Real.sin (z.arg/2))]

def sideWave (U : ℕ) (z : ℂ) := ∑ j ∈ side U, z ^ j
def wave (U : ℕ) (k : Tone) := ∑ v ∈ box3 U, k v

lemma side_geom (U : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖sideWave U z‖ * ‖z-1‖ ≤ 2 := by
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)
  have he : sideWave U z = (∑ n ∈ range (2*U+1), z^n) / z^U := by
    rw [Finset.sum_div]
    symm
    refine sum_bij' (fun n _ => (n:ℤ)-U) (fun a _ => (a+U).toNat) ?_ ?_ ?_ ?_ ?_
    · intro n hm
      rw [side,Int.floor_natCast,mem_Icc]
      rw [mem_range] at hm
      omega
    · intro a ha
      rw [side,Int.floor_natCast,mem_Icc] at ha
      rw [mem_range]
      omega
    · intro n _
      omega
    · intro a ha
      rw [side,Int.floor_natCast,mem_Icc] at ha
      omega
    · intro n _
      rw [zpow_sub₀ hn,zpow_natCast,zpow_natCast]
  rw [he,← norm_mul,div_mul_eq_mul_div,geom_sum_mul,norm_div,norm_pow,hz,one_pow,div_one]
  exact (norm_sub_le _ _).trans (by rw [norm_pow,hz,one_pow]; norm_num)

lemma side_fee (hT : 0 < T) {U : ℕ} (hU : U ≤ 6*T) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖sideWave U z‖ ^ 2 ≤ fee T (tag T R z.arg) := by
  have hl : ‖sideWave U z‖ ≤ 13*(T:ℝ) := by
    apply (norm_sum_le _ _).trans
    simp only [norm_zpow,hz,one_zpow,sum_const,nsmul_eq_mul,mul_one]
    rw [side_card (by positivity),Int.floor_natCast,Int.cast_natCast]
    have hU' : (U:ℝ) ≤ 6*T := by exact_mod_cast hU
    have hT' : (1:ℝ) ≤ T := by exact_mod_cast hT
    linarith
  have hθ : ‖sideWave U z‖ * |z.arg| ≤ 4 := by
    exact (mul_le_mul_of_nonneg_left (chord_bound hz) (norm_nonneg _)).trans
      (by nlinarith [side_geom U hz])
  have hn : (coarse T z.arg:ℝ) ≤ T * |z.arg| := Nat.floor_le (by positivity)
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  rw [le_div_iff₀ (by positivity)]
  change ‖sideWave U z‖ * ((coarse T z.arg:ℝ)+1) ≤ 20*(T:ℝ)
  nlinarith [mul_le_mul_of_nonneg_left hn (norm_nonneg (sideWave U z)),
    mul_le_mul_of_nonneg_left hθ (Nat.cast_nonneg T)]

lemma wave_prod (U : ℕ) (k : Tone) : wave U k = ∏ i : Axis, sideWave U (k (Fejer.axisVec i)) := by
  have he (a b c d : ℤ) : k (a,b,c,d) = k (Fejer.axisVec 0)^a * k (Fejer.axisVec 1)^b *
      k (Fejer.axisVec 2)^c * k (Fejer.axisVec 3)^d := by
    simpa only [AddChar.map_add_eq_mul,AddChar.map_zsmul_eq_zpow] using
      congrArg k (triple_decomp (a,b,c,d))
  simp only [wave,box3,sum_product,Fin.prod_univ_four,sideWave]
  rw [sum_mul,sum_mul,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  conv_rhs => lhs; lhs; rw [mul_sum]
  rw [sum_mul,sum_mul]
  refine sum_congr rfl fun b _ => ?_
  conv_rhs => lhs; rw [mul_sum]
  rw [sum_mul]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun d _ => he a b c d

lemma wave_fee (hT : 0 < T) {U : ℕ} (hU : U ≤ 6*T) {k : Tone} (hk : Unitary k) :
    ‖wave U k‖^2 ≤ ∏ i : Axis, fee T (tag T R (angular k i)) := by
  rw [wave_prod,Qrt2.metric_prod,← prod_pow]
  exact prod_le_prod₀ (fun _ _ => sq_nonneg _) fun _ _ => side_fee hT hU (hk _)

def packetCost (T R : ℕ) := ((128:ℝ)*R*((20*(T:ℝ))^2*2))^4

theorem packed {ι : Type} (s : Finset ι) (k : ι → Tone) (hT : 0 < T) (hR : 0 < R)
    {U : ℕ} (hU : U ≤ 6*T) (hk : ∀ x ∈ s, Unitary (k x))
    (hsep : ∀ x ∈ s, ∀ y ∈ s, (∀ i, |angular (k x) i - angular (k y) i| ≤
      1/(64*((R*T : ℕ):ℝ))) → x = y) :
    ∑ x ∈ s, ‖wave U (k x)‖^2 ≤ packetCost T R := by
  let B := Fintype.piFinset fun _ : Axis => bins T R
  let e (x : ι) (i : Axis) := tag T R (angular (k x) i)
  let W (b : Axis → Bin) := ∏ i : Axis, fee T (b i)
  have hmem : s.image e ⊆ B := by
    intro b hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp hb
    exact Fintype.mem_piFinset.mpr fun i => tag_mem hR (Complex.abs_arg_le_pi _)
  have hinj : Set.InjOn e s := fun x hx y hy he =>
    hsep x hx y hy fun i => tag_close hT hR (congrFun he i)
  calc
    _ ≤ ∑ x ∈ s, W (e x) := sum_le_sum fun x hx => wave_fee hT hU (hk x hx)
    _ = ∑ b ∈ s.image e, W b := (sum_image hinj).symm
    _ ≤ ∑ b ∈ B, W b := sum_le_sum_of_subset_of_nonneg hmem fun _ _ _ =>
      prod_nonneg fun _ _ => sq_nonneg _
    _ = (∑ b ∈ bins T R, fee T b)^4 := by
      unfold B W
      rw [← prod_univ_sum (fun _ : Axis => bins T R) (fun _ b => fee T b),prod_const,
        card_univ,Fintype.card_fin]
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) (fee_total T R) 4

end Qrt2.Band

end
end

section

/-! A convolution window on the actual grid. No center is rounded to a grid
point. Orthogonality recovers the exact displacement at every short lift. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate BigOperators

namespace Qrt2.Band
open Qrt2.Field Sieve Supply Edge

variable {N T U V D : ℕ} [NeZero N]

def packingConstant : ℝ := 16*(128*20^2*2 : ℝ)^4

lemma packingConstant_pos : 0 < packingConstant := by unfold packingConstant; positivity

lemma choose_radius (D : ℕ) (hT : 0 < T) : ∃ R : ℕ, 0 < R ∧ D*D < (R*T)^4 ∧
    packetCost T R ≤ packingConstant * (T : ℝ)^4 * ((T : ℝ)^4 + (D : ℝ)^2) := by
  have he : ∃ R : ℕ, D*D < (R*T)^4 := by
    refine ⟨D*D+1,(Nat.lt_succ_self _).trans_le ?_⟩
    exact (Nat.le_mul_of_pos_right _ hT).trans (Nat.le_self_pow (by decide) _)
  let R := Nat.find he
  have hR : D*D < (R*T)^4 := Nat.find_spec he
  have h0 : 0 < R := Nat.pos_of_ne_zero fun h => by simp [h] at hR
  refine ⟨R,h0,hR,?_⟩
  have hu : (R*T)^4 ≤ 16*(T^4+D^2) := by
    by_cases h1 : R = 1
    · rw [h1,one_mul]
      omega
    · have ha : ((R-1)*T)^4 ≤ D*D :=
        le_of_not_gt (Nat.find_min he (show R-1 < R by omega))
      calc
        _ ≤ (2*((R-1)*T))^4 := by
          rw [← mul_assoc]
          exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _
        _ = 16*((R-1)*T)^4 := by rw [mul_pow]; norm_num
        _ ≤ _ := by rw [sq]; omega
  have hu' : ((R:ℝ)*T)^4 ≤ 16*((T:ℝ)^4 + (D:ℝ)^2) := by exact_mod_cast hu
  unfold packetCost packingConstant
  calc
    _ = (128*20^2*2 : ℝ)^4 * (T:ℝ)^4 * ((R:ℝ)*T)^4 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hu' (by positivity)).trans_eq (by ring)

def back (ξ : Freq N) : Tone := (-ξ).compAddMonoidHom (Edge.reduce N)

omit [NeZero N] in
lemma back_apply (ξ : Freq N) (x : Triple) : back ξ x = (-ξ) (Edge.reduce N x) := rfl

lemma back_unitary (ξ : Freq N) : Unitary (back ξ) := fun x =>
  AddChar.norm_apply (-ξ) (Edge.reduce N x)

def tile (U V : ℕ) (k : Tone) (ξ : Freq N) :=
  wave U (k + back ξ) * conj (wave V (k + back ξ))

lemma unitary_neg {k : Tone} (hk : Unitary k) (v : Triple) : conj (k v) = k (-v) := by
  rw [AddChar.map_neg_eq_inv]
  apply eq_inv_of_mul_eq_one_right
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hk v,one_pow,Complex.ofReal_one]

lemma tile_expand (U V : ℕ) {k : Tone} (hk : Unitary k) (ξ : Freq N) (y : Grid N) :
    tile U V k ξ * ξ y =
      ∑ a ∈ box3 U, ∑ b ∈ box3 V, k (a-b) * ξ (y - Edge.reduce N (a-b)) := by
  unfold tile wave
  rw [map_sum,sum_mul,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [unitary_neg (unitary_add hk (back_unitary ξ)),← AddChar.map_add_eq_mul,
    ← sub_eq_add_neg,AddChar.add_apply,back_apply,AddChar.neg_apply,mul_assoc,
    ← AddChar.map_add_eq_mul,add_comm,← sub_eq_add_neg]

omit [NeZero N] in
lemma lift_unique (hN : 32*T < N) {x y : Triple} (hx : ‖x‖ ≤ 12*(T:ℝ))
    (hy : ‖y‖ ≤ 6*(T:ℝ)) : Edge.reduce N x = Edge.reduce N y ↔ x = y := by
  refine ⟨fun he => sub_eq_zero.mp (Edge.small_eq_zero (x := x-y) (N := N) ?_ ?_),
    fun he => by rw [he]⟩
  · have hn : 32*(T:ℝ) < N := by exact_mod_cast hN
    exact (norm_sub_le _ _).trans_lt (by linarith)
  · rw [map_sub,he,sub_self]

def overlap (U V : ℕ) (y : Triple) : ℕ := ((box3 V).filter fun b => y+b ∈ box3 U).card

lemma tile_synth (hN : 32*T < N) (hU : U ≤ 6*T) (hV : V ≤ 6*T)
    {k : Tone} (hk : Unitary k) {y : Triple} (hy : ‖y‖ ≤ 6*(T:ℝ)) :
    Rect.superpose (tile U V k) (Edge.reduce N y) =
      (Fintype.card (Grid N) : ℂ) * (overlap U V y : ℂ) * k y := by
  unfold Rect.superpose
  simp_rw [tile_expand U V hk]
  rw [sum_comm]
  have hl {a b : Triple} (ha : a ∈ box3 U) (hb : b ∈ box3 V) :
      Edge.reduce N y - Edge.reduce N (a-b) = 0 ↔ a = y + b := by
    have hu : (U:ℝ) ≤ 6*T := by exact_mod_cast hU
    have hv : (V:ℝ) ≤ 6*T := by exact_mod_cast hV
    rw [sub_eq_zero,eq_comm,
      lift_unique hN ((norm_sub_le a b).trans (by linarith [box_mem.mp ha,box_mem.mp hb])) hy,
      sub_eq_iff_eq_add]
  have hrow (a : Triple) (ha : a ∈ box3 U) :
      (∑ ξ : Freq N, ∑ b ∈ box3 V, k (a-b) * ξ (Edge.reduce N y - Edge.reduce N (a-b))) =
        ∑ b ∈ box3 V, if a = y+b then (Fintype.card (Grid N) : ℂ)*k y else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun b hb => ?_
    rw [← mul_sum,AddChar.sum_apply_eq_ite]
    by_cases he : a = y+b
    · rw [ite_eq_left ((hl ha hb).mpr he),ite_eq_left he,he,add_sub_cancel_right,mul_comm]
    · rw [ite_eq_right ((hl ha hb).not.mpr he),ite_eq_right he,mul_zero]
  rw [sum_congr rfl hrow,sum_comm]
  simp_rw [sum_ite_eq']
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  unfold overlap
  ring

def volume (T : ℕ) := (6*(T:ℝ)+1)^4

lemma volume_pos (T : ℕ) : 0 < volume T := by unfold volume; positivity

lemma volume_lower (T : ℕ) : (T:ℝ)^4 ≤ volume T := by
  unfold volume
  gcongr
  linarith

lemma overlap_full {y : Triple} (hy : ‖y‖ ≤ 3*(T:ℝ)) :
    (overlap (6*T) (3*T) y : ℝ) = volume T := by
  have he (b : Triple) (hb : b ∈ box3 (↑(3*T : ℕ))) : y+b ∈ box3 (↑(6*T : ℕ)) := by
    rw [box_mem] at hb ⊢
    push_cast at hb ⊢
    exact (norm_add_le _ _).trans (by linarith)
  rw [overlap,filter_eq_self.mpr he,cube_card,volume]
  push_cast
  ring

lemma overlap_bound (hU : U ≤ 6*T) (y : Triple) :
    (overlap U U y : ℝ) ≤ 16*volume T := by
  refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
  rw [cube_card,volume,show (16:ℝ) = 2^4 by norm_num,← mul_pow]
  have hu : (U:ℝ) ≤ 6*T := by exact_mod_cast hU
  gcongr
  linarith

variable {P : Factors} (hp : ∀ p ∈ P, Prime p)

lemma peak_sum {S : Finset Factors} (hs : ∀ q ∈ S, q ⊆ P)
    (hd : ∀ q ∈ S, Sieve.period q ≤ D) (hT : 0 < T) (hU : U ≤ 6*T) (ξ : Freq N) :
    ∑ x ∈ band hp S, ‖wave U (center x.snd + back ξ)‖^2 ≤
      packingConstant * volume T * ((T:ℝ)^4+(D:ℝ)^2) := by
  obtain ⟨R,hR,hl,hc⟩ := choose_radius D hT
  have hh (q) (hq : q ∈ S) (d) (he : d ∈ S) : Sieve.period q * Sieve.period d < (R*T)^4 :=
    (Nat.mul_le_mul (hd q hq) (hd d he)).trans_lt hl
  refine (packed (band hp S) (fun x => center x.snd + back ξ) hT hR hU
    (fun x _ => unitary_add (center_unit hp _) (back_unitary ξ))
    (fun _ hx _ hy => band_separated hp hs (Nat.mul_pos hR hT) hh
      (back_unitary ξ) hx hy)).trans (hc.trans ?_)
  have hC := packingConstant_pos
  gcongr
  exact volume_lower _

end Qrt2.Band

end
end

section

/-! A single nonnegative Fourier envelope. On the frequency side, the
two squares of incomplete sums bound the mixed convolution by AM--GM.
On the physical side, its kernel factors exactly as an intersection count
times the sum of Ramanujan values, including at nonzero short displacements. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate BigOperators

namespace Qrt2.Band
open Qrt2.Field Sieve Supply Edge

variable {N T U V D : ℕ} [NeZero N] {P : Factors} (hp : ∀ p ∈ P, Prime p)

def denom (N T : ℕ) [NeZero N] := (Fintype.card (Grid N):ℝ) * volume T

lemma denom_pos (N T : ℕ) [NeZero N] : 0 < denom N T :=
  mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (volume_pos _)

def density (S : Finset Factors) (c : Factors → ℂ) (T U V : ℕ) (ξ : Freq N) : ℂ :=
  (∑ x ∈ band hp S, c x.fst * tile U V (center x.snd) ξ) / denom N T

def energy (S : Finset Factors) (U : ℕ) (ξ : Freq N) : ℝ :=
  ∑ x ∈ band hp S, ‖wave U (center x.snd + back ξ)‖^2

def envelope (S : Finset Factors) (W : ℝ) (T : ℕ) (ξ : Freq N) : ℝ :=
  W * (energy hp S (6*T) ξ + energy hp S (3*T) ξ) / denom N T

def peak (N T D : ℕ) [NeZero N] (W : ℝ) :=
  2 * W * packingConstant * ((T:ℝ)^4+(D:ℝ)^2) / Fintype.card (Grid N)

def ramTotal (S : Finset Factors) (y : Triple) :=
  ∑ q ∈ S, |ramValue q (ofTriple y)|

variable {S : Finset Factors} {W : ℝ}

lemma density_synth (hs : ∀ q ∈ S, q ⊆ P) (c : Factors → ℂ) (hN : 32*T < N)
    (hU : U ≤ 6*T) (hV : V ≤ 6*T) {y : Triple} (hy : ‖y‖ ≤ 6*(T:ℝ)) :
    Rect.superpose (density hp S c T U V) (Edge.reduce N y) =
      ((overlap U V y : ℂ) / volume T) * ∑ q ∈ S, c q * ramValue q (ofTriple y) := by
  have hd : (Fintype.card (Grid N) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← band_sum hp hs c]
  simp only [Rect.superpose,density,div_mul_eq_mul_div,← sum_div,sum_mul,mul_sum]
  rw [sum_comm,Finset.sum_div,Finset.sum_div]
  apply sum_congr rfl
  intro x _
  simp_rw [mul_assoc,← mul_sum]
  rw [show (∑ ξ : Freq N, tile U V (center x.snd) ξ * ξ (Edge.reduce N y)) = _ from
    tile_synth hN hU hV (center_unit hp x.snd) hy,denom,Complex.ofReal_mul,
    Complex.ofReal_natCast]
  field_simp

lemma density_bound {c : Factors → ℂ} (hW : 0 ≤ W) (hc : ∀ q ∈ S, ‖c q‖ ≤ W) (ξ : Freq N) :
    ‖density hp S c T (6*T) (3*T) ξ‖ ≤ envelope hp S W T ξ := by
  rw [density,norm_div,Complex.norm_real,Real.norm_of_nonneg (denom_pos _ _).le,envelope]
  apply div_le_div_of_nonneg_right _ (denom_pos _ _).le
  unfold energy
  rw [← sum_add_distrib,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x hx => ?_)
  rw [norm_mul,tile,norm_mul,RCLike.norm_conj]
  refine (mul_le_mul_of_nonneg_right (hc _ (mem_sigma.mp hx).1) (by positivity)).trans ?_
  apply mul_le_mul_of_nonneg_left _ hW
  nlinarith [sq_nonneg (‖wave (6*T) (center x.snd + back ξ)‖ -
    ‖wave (3*T) (center x.snd + back ξ)‖)]

lemma envelope_bound (hs : ∀ q ∈ S, q ⊆ P) (hd : ∀ q ∈ S, Sieve.period q ≤ D)
    (hW : 0 ≤ W) (hT : 0 < T) (ξ : Freq N) :
    envelope hp S W T ξ ≤ peak N T D W := by
  have ha := peak_sum hp hs hd hT (U := 6*T) le_rfl ξ
  have hb := peak_sum hp hs hd hT (U := 3*T) (by omega) ξ
  have hv := volume_pos T
  have hc : 0 < (Fintype.card (Grid N):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [envelope,peak,denom]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add ha hb) hW)
    (mul_nonneg hc.le hv.le)).trans_eq ?_
  field_simp
  ring

lemma envelope_split (S : Finset Factors) (W : ℝ) (T : ℕ) (ξ : Freq N) :
    (envelope hp S W T ξ : ℂ) = W *
      (density hp S 1 T (6*T) (6*T) ξ + density hp S 1 T (3*T) (3*T) ξ) := by
  simp only [envelope,density,energy,tile,Pi.one_apply,one_mul,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_add,
    Complex.ofReal_sum,← add_div,mul_div_assoc]

lemma kernel_bound (hs : ∀ q ∈ S, q ⊆ P) (hW : 0 ≤ W) (hN : 32*T < N)
    {y : Triple} (hy : ‖y‖ ≤ 6*(T:ℝ)) :
    ‖Rect.kernel (envelope hp S W T) (Edge.reduce N y)‖ ≤ 32 * W * ramTotal S y := by
  let f (U : ℕ) := density (N := N) hp S 1 T U U
  have he : Rect.kernel (envelope hp S W T) (Edge.reduce N y) =
      W * (Rect.superpose (f (6*T)) (Edge.reduce N y) +
        Rect.superpose (f (3*T)) (Edge.reduce N y)) := by
    simp only [Rect.kernel,Rect.superpose,envelope_split,f,mul_assoc,add_mul,
      ← mul_sum,sum_add_distrib]
  have hb (U : ℕ) (hU : U ≤ 6*T) :
      ‖Rect.superpose (f U) (Edge.reduce N y)‖ ≤ 16 * ramTotal S y := by
    unfold f
    rw [density_synth hp hs 1 hN hU hU hy,norm_mul,norm_div,Complex.norm_natCast,
      Complex.norm_real,Real.norm_of_nonneg (volume_pos _).le]
    apply mul_le_mul ((div_le_iff₀ (volume_pos T)).mpr (overlap_bound hU y)) _
      (norm_nonneg _) (by norm_num)
    simpa only [ramTotal,Pi.one_apply,one_mul,Complex.norm_real,Real.norm_eq_abs] using
      norm_sum_le S (fun q => ((ramValue q (ofTriple y) : ℝ) : ℂ))
  rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg hW]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (hb _ le_rfl) (hb _ (by omega)))) hW).trans_eq ?_
  ring

end Qrt2.Band

end
end

section

/-! Absolute Ramanujan sums on a finite squarefree family. The zero
displacement uses only a count of moduli. For every other displacement
a single factor 2 is paid for each prime divisor of its norm. -/

noncomputable section
open Finset NumberField CMGold
open scoped Classical BigOperators

namespace Qrt2.Band
open Qrt2.Field Sieve Supply Edge

variable {N T D : ℕ} [NeZero N] {P : Factors} {S : Finset Factors}

def growth (P : Factors) : ℝ := ∏ p ∈ P, (1+1/(p.absNorm:ℝ))

def DivisorCap (P : Factors) (T : ℕ) (H : ℝ) : Prop :=
  ∀ y : Triple, y ≠ 0 → ‖y‖ ≤ 2*(T:ℝ) → (2:ℝ)^(hitPrimes P (ofTriple y)).card ≤ H

lemma growth_nonneg (P : Factors) : 0 ≤ growth P :=
  prod_nonneg fun _ _ => by positivity

lemma ram_le_period {q : Factors} (hp : ∀ p ∈ q, Prime p) (y : O) :
    |ramValue q y| ≤ (Sieve.period q:ℝ) := by
  rw [ramValue,abs_prod,Sieve.period,Nat.cast_prod]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p h => ?_
  have hn : (1:ℝ) ≤ p.absNorm := by exact_mod_cast absNorm_pos (hp p h).ne_zero
  rw [abs_le]
  split <;> constructor <;> linarith

lemma ram_majorant {q : Factors} (hp : ∀ p ∈ q, Prime p) (y : O) :
    |ramValue q y| ≤ (Sieve.period q:ℝ) *
      ∏ p ∈ q, (if y ∈ p then (1:ℝ) else 1/(p.absNorm:ℝ)) := by
  rw [ramValue,abs_prod,Sieve.period,Nat.cast_prod,← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p h => ?_
  have hn : (1:ℝ) ≤ p.absNorm := by exact_mod_cast absNorm_pos (hp p h).ne_zero
  split
  · rw [abs_le]
    constructor <;> linarith
  · have h0 : (p.absNorm:ℝ) ≠ 0 := by linarith
    rw [← mul_div_assoc,mul_one,div_self h0]
    norm_num

lemma product_sum (hs : ∀ q ∈ S, q ⊆ P) {f : Ideal O → ℝ} (hf : ∀ p, 0 ≤ f p) :
    (∑ q ∈ S, ∏ p ∈ q, f p) ≤ ∏ p ∈ P, (1+f p) := by
  rw [prod_one_add]
  exact sum_le_sum_of_subset_of_nonneg (fun q hq => mem_powerset.mpr (hs q hq))
    (fun _ _ _ => prod_nonneg fun p _ => hf p)

lemma family_card (hp : ∀ p ∈ P, Prime p) (hs : ∀ q ∈ S, q ⊆ P)
    (hd : ∀ q ∈ S, Sieve.period q ≤ D) : (S.card:ℝ) ≤ (D:ℝ) * growth P := by
  have hl := product_sum hs (f:=fun p => 1/(p.absNorm:ℝ)) (fun _ => by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg D))
  rw [mul_sum]
  have he : (S.card:ℝ) = ∑ _q ∈ S, (1:ℝ) := by simp
  rw [he]
  refine sum_le_sum fun q h => ?_
  have hn : (0:ℝ) < Sieve.period q := by
    exact_mod_cast period_pos fun p hq => hp p (hs q h hq)
  rw [prod_div_distrib,prod_const_one,← Nat.cast_prod,← mul_div_assoc,mul_one]
  exact (le_div_iff₀ hn).mpr (by simpa only [one_mul] using (Nat.cast_le.mpr (hd q h)))

lemma ram_zero (hp : ∀ p ∈ P, Prime p) (hs : ∀ q ∈ S, q ⊆ P)
    (hd : ∀ q ∈ S, Sieve.period q ≤ D) : ramTotal S 0 ≤ (D:ℝ)^2 * growth P := by
  have hb (q : Factors) (h : q ∈ S) : |ramValue q (ofTriple 0)| ≤ (D:ℝ) :=
    (ram_le_period (fun p hq => hp p (hs q h hq)) _).trans (Nat.cast_le.mpr (hd q h))
  refine (sum_le_sum hb).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (family_card hp hs hd) (Nat.cast_nonneg D)).trans_eq ?_
  ring

lemma ram_away (hp : ∀ p ∈ P, Prime p) (hs : ∀ q ∈ S, q ⊆ P)
    (hd : ∀ q ∈ S, Sieve.period q ≤ D) {H : ℝ} (hh : DivisorCap P T H)
    {y : Triple} (hne : y ≠ 0) (hy : ‖y‖ ≤ 2*(T:ℝ)) :
    ramTotal S y ≤ (D:ℝ) * growth P * H := by
  let f (p : Ideal O) := if ofTriple y ∈ p then (1:ℝ) else 1/(p.absNorm:ℝ)
  have hf (p : Ideal O) : 0 ≤ f p := by unfold f; split <;> positivity
  have hq (q : Factors) (h : q ∈ S) : |ramValue q (ofTriple y)| ≤ D * ∏ p ∈ q, f p :=
    (ram_majorant (fun p hq => hp p (hs q h hq)) _).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd q h)) (prod_nonneg fun p _ => hf p))
  refine (sum_le_sum hq).trans ?_
  rw [← mul_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (product_sum hs hf).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (hh y hne hy) (growth_nonneg P)))
  rw [growth,hitPrimes,← prod_const, prod_filter,← prod_mul_distrib]
  refine prod_le_prod₀ (fun p _ => add_nonneg zero_le_one (hf p)) fun p _ => ?_
  unfold f
  split
  · linarith [show (0:ℝ) ≤ 1/(p.absNorm:ℝ) by positivity]
  · simp

open Real Filter

lemma hit_count_large (hp : ∀ p ∈ P, Prime p) {m : ℕ} (hm : 0 < m)
    {y : Triple} (hy : y ≠ 0) :
    ((hitPrimes P (ofTriple y) \ idealBall K m).card:ℝ) * log m ≤ log (mass y) := by
  let L := hitPrimes P (ofTriple y) \ idealBall K m
  have hL (p : Ideal O) (h : p ∈ L) : Prime p :=
    hp p (mem_filter.mp (mem_sdiff.mp h).1).1
  have hmul : m^L.card ≤ Sieve.period L := by
    rw [← prod_const]
    refine prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun p h => ?_
    exact le_of_not_gt fun hh => (mem_sdiff.mp h).2
      (mem_idealBall.mpr ⟨(hL p h).ne_zero,hh.le⟩)
  have hb := hmul.trans (prime_hit_period hL hy fun p h => by
    have ha := (mem_sdiff.mp h).1
    unfold hitPrimes at ha
    have hmp := mem_filter.mp ha
    exact hmp.2)
  have hc : (m:ℝ)^L.card ≤ mass y := by unfold mass; exact_mod_cast hb
  rw [← log_pow]
  exact log_le_log (by positivity) hc

theorem eventual_divisor_cap {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ P : Factors, (∀ p ∈ P, Prime p) →
      DivisorCap P T (exp (ε * log T)) := by
  have ht : Tendsto (fun T : ℕ => ε * log T) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hε
  obtain ⟨m,hm,hb⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (ht.eventually (eventually_ge_atTop (16*log 2)))).exists
  filter_upwards [short_height,ht.eventually
    (eventually_ge_atTop (2 * ((idealBall K m).card:ℝ) * log 2))] with T hh hT
  intro P hp y hne hy
  let J := hitPrimes P (ofTriple y)
  let R := idealBall K m
  have hc : (J.card:ℝ) ≤ (J \ R).card + (R.card:ℝ) := by
    exact_mod_cast (card_le_card (show J ⊆ (J \ R) ∪ R from fun p h => by
      by_cases hr : p ∈ R <;> simp [h,hr])).trans (card_union_le _ _)
  have hn : ((J \ R).card:ℝ) * log m ≤ 8*log T :=
    (hit_count_large hp hm hne).trans (hh y hne hy)
  have hl : 16*log 2 ≤ ε * log m := hb
  have hr : 2*(R.card:ℝ)*log 2 ≤ ε * log T := hT
  apply (log_le_log_iff (by positivity) (exp_pos _)).mp
  rw [log_pow,log_exp]
  change (J.card:ℝ)*log 2 ≤ _
  linarith only [hr,mul_le_mul_of_nonneg_right hc (show (0:ℝ) ≤ log 2 by positivity),
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (J \ R).card),
    mul_le_mul_of_nonneg_left hn hε.le]

def harmonicPrice (U : Factors) : ℝ := ∑ p ∈ U, 1/(p.absNorm:ℝ)

lemma harmonicPrice_nonneg (U : Factors) : 0 ≤ harmonicPrice U :=
  sum_nonneg fun _ _ => by positivity

lemma hit_bound (U : Factors) (y : Triple) : hit U y ≤ harmonicPrice U :=
  sum_le_sum fun _ _ => by split <;> first | exact le_rfl | positivity

lemma hit_large {Y : ℝ} (hY : 0 < Y) (hp : ∀ p ∈ P, Prime p)
    (hl : ∀ p ∈ P, Y ≤ p.absNorm) {y : Triple} (hne : y ≠ 0)
    (hy : log (mass y) ≤ 8 * log T) :
    hit P y ≤ 8 * log T / (log 2 * Y) := by
  let L := hitPrimes P (ofTriple y)
  have hb := prime_hit_count (A:=L) (fun p h => hp p (mem_filter.mp h).1)
    hne (fun p h => (mem_filter.mp h).2)
  unfold hit
  rw [← sum_filter]
  refine (sum_le_sum (s:=L) (fun p h => one_div_le_one_div_of_le hY
    (hl p (mem_filter.mp h).1))).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,← div_div]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr (hb.trans hy)) hY.le

omit [NeZero N] in
lemma bias_large {Y : ℝ} (hY : 0 < Y) (hp : ∀ p ∈ P, Prime p)
    (hl : ∀ p ∈ P, Y ≤ p.absNorm) {A : Finset (Grid N)} {a : Grid N → Triple}
    (ha : Lift T A a) (hT : 0 < T)
    (ht : ∀ y : Triple, y ≠ 0 → ‖y‖ ≤ 2*((2*T:ℕ):ℝ) → log (mass y) ≤ 8*log (2*T:ℕ)) :
    Bias P T A a (harmonicPrice P / A.card + 8 * log (2*T:ℕ) / (log 2 * Y)) := by
  intro z hz
  let i₀ := Edge.reduce N z
  let d := 8 * log (2*T:ℕ) / (log 2 * Y)
  have hd : 0 ≤ d := by
    have hh : 0 ≤ log (2*T:ℕ) := log_nonneg (by exact_mod_cast show (1:ℕ) ≤ 2*T by omega)
    unfold d
    positivity
  have hu := harmonicPrice_nonneg P
  rcases A.eq_empty_or_nonempty with h|h
  · simpa [h,d] using hd
  have hh (i : Grid N) (hi : i ∈ A) :
      hit P (a i-z) ≤ (if i=i₀ then harmonicPrice P else 0) + d := by
    split
    · exact (hit_bound _ _).trans (le_add_of_nonneg_right hd)
    rename_i hne
    have hm : a i-z ≠ 0 := sub_ne_zero.mpr fun he => hne ((ha i hi).1.symm.trans
      (congrArg (Edge.reduce N) he))
    rw [zero_add]
    exact hit_large hY hp hl hm (ht _ hm ((norm_sub_le _ _).trans (by
      push_cast; linarith [(ha i hi).2])))
  refine (expect_le_expect hh).trans ?_
  rw [expect_add_distrib,expect_const h,expect_eq_sum_div_card]
  apply add_le_add_left
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  by_cases hh : i₀ ∈ A <;> simp [hh,hu]

end Qrt2.Band

end
end

section

/-! Large conductor estimates with explicit cardinalities. The mixed
fourth moment uses an envelope on the full grid. Its zero displacement
and its off-diagonal displacements have different prices. -/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace Qrt2.Band
open Qrt2.Field Sieve Supply Edge

def scalePrice (T D : ℕ) (W : ℝ) : ℝ :=
  2 * W * packingConstant * ((T:ℝ)^4+(D:ℝ)^2)

def massPrice (D : ℕ) (P : Factors) (W : ℝ) : ℝ :=
  32*W * ((D:ℝ)^2 * growth P)

def pairPrice (D : ℕ) (P : Factors) (W H : ℝ) : ℝ :=
  32*W * ((D:ℝ) * growth P * H)

def bandPrice (T D a b : ℕ) (P : Factors) (W H : ℝ) : ℝ :=
  scalePrice T D W *
    ((massPrice D P W / a + pairPrice D P W H) *
      (massPrice D P W ^ 2 / b + pairPrice D P W H ^ 2))

variable {N T D : ℕ} [NeZero N] {P : Factors} {S : Finset Factors} {W H : ℝ}
  {A B : Finset (Grid N)} {a b : Grid N → Triple}
  {c : Factors → ℂ} {K F G β γ : Grid N → ℂ}

lemma peak_cancel (N T D : ℕ) [NeZero N] (W : ℝ) :
    peak N T D W * Fintype.card (Grid N) = scalePrice T D W := by
  have hh : (Fintype.card (Grid N):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact div_mul_cancel₀ _ hh

lemma energy_zero (hN : 32*T < N) (hp : ∀ p ∈ P, Prime p) (hs : ∀ q ∈ S, q ⊆ P)
    (hd : ∀ q ∈ S, Sieve.period q ≤ D) (hW : 0 ≤ W) :
    (∑ ξ : Freq N, envelope hp S W T ξ) ≤ massPrice D P W := by
  have h := kernel_bound hp hs hW hN (y:=0) (by simp)
  rw [map_zero,Rect.kernel_zero,Complex.norm_real,Real.norm_eq_abs] at h
  exact (le_abs_self _).trans (h.trans
    (mul_le_mul_of_nonneg_left (ram_zero hp hs hd) (by positivity)))

lemma energy_pair (hN : 32*T < N) (ha : Lift T A a)
    (hp : ∀ p ∈ P, Prime p) (hs : ∀ q ∈ S, q ⊆ P)
    (hd : ∀ q ∈ S, Sieve.period q ≤ D) (hW : 0 ≤ W) (hh : DivisorCap P T H)
    (i : Grid N) (hi : i ∈ A) (j : Grid N) (hj : j ∈ A) (hne : i ≠ j) :
    ‖Rect.kernel (envelope hp S W T) (i-j)‖ ≤ pairPrice D P W H := by
  have hi' := ha i hi
  have hj' := ha j hj
  have hy : ‖a i-a j‖ ≤ 2*(T:ℝ) := (norm_sub_le _ _).trans (by linarith [hi'.2,hj'.2])
  have nz : a i-a j ≠ 0 := sub_ne_zero.mpr fun h =>
    hne (hi'.1.symm.trans ((congrArg (Edge.reduce N) h).trans hj'.1))
  have h := kernel_bound hp hs hW hN (y:=a i-a j)
    (by linarith [Nat.cast_nonneg (α:=ℝ) T])
  rw [map_sub,hi'.1,hj'.1] at h
  exact h.trans (mul_le_mul_of_nonneg_left (ram_away hp hs hd hh nz hy) (by positivity))

lemma band_mean (hT : 0 < T) (hN : 32*T < N) (ha : Lift T A a) (hb : Lift T B b)
    (hp : ∀ p ∈ P, Prime p) (hs : ∀ q ∈ S, q ⊆ P)
    (hd : ∀ q ∈ S, Sieve.period q ≤ D) (hW : 0 ≤ W) (hc : ∀ q ∈ S, ‖c q‖ ≤ W)
    (hH : 0 ≤ H) (hh : DivisorCap P T H) :
    (∑ z : Grid N, Rect.rect A B (Rect.translates
      (Rect.superpose (density hp S c T (6*T) (3*T))) z)) ≤
      bandPrice T D A.card B.card P W H := by
  have hn : 0 ≤ pairPrice D P W H := by
    have := growth_nonneg P
    unfold pairPrice
    positivity
  have h := Rect.kernel_bound A B (density_bound hp hW hc) (envelope_bound hp hs hd hW hT)
    hn (energy_pair hN ha hp hs hd hW hh) (energy_pair hN hb hp hs hd hW hh)
  have he := energy_zero hN hp hs hd hW
  have hz : 0 ≤ ∑ ξ : Freq N, envelope hp S W T ξ :=
    sum_nonneg fun ξ _ => (norm_nonneg _).trans (density_bound hp hW hc ξ)
  have hk : 0 ≤ peak N T D W :=
    ((norm_nonneg _).trans (density_bound hp hW hc 0)).trans
      (envelope_bound hp hs hd hW hT 0)
  rw [expect_eq_sum_div_card,card_univ] at h
  have hcard : (0:ℝ) < Fintype.card (Grid N) := Nat.cast_pos.mpr Fintype.card_pos
  refine ((div_le_iff₀ hcard).mp h).trans ?_
  rw [mul_right_comm,peak_cancel]
  have hp' : 0 ≤ scalePrice T D W := by rw [← peak_cancel N]; positivity
  apply mul_le_mul_of_nonneg_left _ hp'
  exact mul_le_mul (add_le_add (div_le_div_of_nonneg_right he (by positivity)) le_rfl)
    (add_le_add (div_le_div_of_nonneg_right (pow_le_pow_left₀ hz he 2)
      (by positivity)) le_rfl) (by positivity) (add_nonneg
      (div_nonneg (hz.trans he) (Nat.cast_nonneg _)) hn)

def InBox (T : ℕ) (G : Grid N → ℂ) : Prop :=
  ∀ u, G u ≠ 0 → ∃ y ∈ box3 (↑(2*T:ℕ)), Edge.reduce N y = u

def supportBox (N T : ℕ) : Finset (Grid N) :=
  (box3 (↑(3*T:ℕ))).image (Edge.reduce N)

lemma support_card (N T : ℕ) : ((supportBox N T).card:ℝ) ≤ volume T := by
  refine (Nat.cast_le.mpr card_image_le).trans_eq ?_
  rw [cube_card,volume]
  push_cast
  ring

omit [NeZero N] in
lemma in_supportBox (ha : Lift T A a) (hg : InBox T G)
    {i : Grid N} (hi : i ∈ A) {z : Grid N} (hne : G (z+i) ≠ 0) :
    z ∈ supportBox N T := by
  obtain ⟨y,hy,he⟩ := hg _ hne
  refine mem_image.mpr ⟨y-a i,?_,?_⟩
  · rw [box_mem] at hy ⊢
    push_cast at hy ⊢
    exact (norm_sub_le _ _).trans (by linarith [(ha i hi).2])
  rw [map_sub,he,(ha i hi).1,add_sub_cancel_right]

lemma shifted_congr (ha : Lift T A a) (hf : InBox T F) (J : Grid N → ℂ)
    (he : ∀ z ∈ supportBox N T, K z = J z) :
    ∑ x, K x * Rect.shifted A β F x * Rect.shifted B γ G x =
      ∑ x, J x * Rect.shifted A β F x * Rect.shifted B γ G x := by
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ supportBox N T
  · rw [he _ hx]
  have hz : Rect.shifted A β F x = 0 := by
    refine expect_eq_zero fun i hi => ?_
    have hn : F (x-i) = 0 := by
      by_contra hne
      obtain ⟨y,hy,h⟩ := hf _ hne
      refine hx (mem_image.mpr ⟨y+a i,?_,?_⟩)
      · rw [box_mem] at hy ⊢
        push_cast at hy ⊢
        exact (norm_add_le _ _).trans (by linarith [(ha i hi).2])
      rw [map_add,h,(ha i hi).1,sub_add_cancel]
    rw [hn,mul_zero]
  simp [hz]

lemma shifted_density (hN : 32*T < N) (ha : Lift T A a)
    (hK : Matches T K S c) (hp : ∀ p ∈ P, Prime p) (hs : ∀ q ∈ S, q ⊆ P)
    (hf : InBox T F) :
    ∑ x, K x * Rect.shifted A β F x * Rect.shifted B γ G x =
      ∑ x, Rect.superpose (density hp S c T (6*T) (3*T)) x *
        Rect.shifted A β F x * Rect.shifted B γ G x := by
  refine shifted_congr ha hf _ fun z hz => ?_
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  rw [box_mem] at hy
  push_cast at hy
  have ht := Nat.cast_nonneg (α:=ℝ) T
  have hv : (volume T:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (volume_pos _).ne'
  rw [density_synth hp hs c hN le_rfl (by omega) (by linarith),
    ← Complex.ofReal_natCast,overlap_full hy,div_self hv,one_mul,
    hK y (box_mem.mpr (by linarith))]

theorem large_second (hT : 0 < T) (hN : 32*T < N) (ha : Lift T A a)
    (hK : Matches T K S c) (hp : ∀ p ∈ P, Prime p) (hs : ∀ q ∈ S, q ⊆ P)
    (hd : ∀ q ∈ S, Sieve.period q ≤ D) (hW : 0 ≤ W) (hc : ∀ q ∈ S, ‖c q‖ ≤ W)
    (hβ : ∀ i, ‖β i‖ = 1) (hγ : ∀ i, ‖γ i‖ = 1) (hf : InBox T F) :
    ‖∑ x, K x * Rect.shifted A β F x * Rect.shifted B γ G x‖^2 ≤
      (scalePrice T D W)^2 * (1/A.card * ∑ x, ‖F x‖^2) *
        (1/B.card * ∑ x, ‖G x‖^2) := by
  rw [shifted_density hN ha hK hp hs hf,← peak_cancel N]
  exact Rect.high_conductor A B F G hβ hγ fun ξ =>
    (density_bound hp hW hc ξ).trans (envelope_bound hp hs hd hW hT ξ)

theorem large_bound (hT : 0 < T) (hN : 32*T < N) (ha : Lift T A a) (hb : Lift T B b)
    (hK : Matches T K S c) (hp : ∀ p ∈ P, Prime p) (hs : ∀ q ∈ S, q ⊆ P)
    (hd : ∀ q ∈ S, Sieve.period q ≤ D) (hW : 0 ≤ W) (hc : ∀ q ∈ S, ‖c q‖ ≤ W)
    (hH : 0 ≤ H) (hh : DivisorCap P T H)
    (hβ : ∀ i, ‖β i‖ = 1) (hγ : ∀ i, ‖γ i‖ = 1) (hf : InBox T F) (hg : InBox T G) :
    ‖∑ x, K x * Rect.shifted A β F x * Rect.shifted B γ G x‖^4 ≤
      (∑ x, ‖G x‖^4) * (∑ x, ‖F x‖^4) * volume T * bandPrice T D A.card B.card P W H := by
  let J := Rect.superpose (density (N:=N) hp S c T (6*T) (3*T))
  have hL (z : Grid N) (hz : z ∉ supportBox N T) (i : Grid N) (hi : i ∈ A)
      (j : Grid N) (_ : j ∈ B) : J (z+i+j) * G (z+i) * F (z+j) = 0 := by
    have hh' : G (z+i) = 0 := by
      by_contra hne
      exact hz (in_supportBox ha hg hi hne)
    simp [hh']
  rw [shifted_density hN ha hK hp hs hf,mul_assoc _ (volume T)]
  refine (Rect.shifted_bound A B (supportBox N T) J β γ F G hβ hγ hL).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine mul_le_mul (support_card N T) ?_ (sum_nonneg fun _ _ => Rect.rect_nonneg _ _ _)
    (volume_pos _).le
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => Rect.rect_nonneg _ _ _)).trans
      (band_mean hT hN ha hb hp hs hd hW hc hH hh)

end Qrt2.Band

end
end
