import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase13
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_RankCircuits_Bose_Jet
import Conjectures.Bsd.ClosureOaiPort07.OAI_NumberTheory_RankCircuits_Chip_Book
import Mathlib.Algebra.Polynomial.Taylor
import Conjectures.Bsd.ClosureDotPort02.HwGeoPriceCore
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase01
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase02
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase05
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase10
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase09

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- OAI_NumberTheory_RankCircuits_Bose_Tap -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Taps -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bose

open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S A B C K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

namespace Device

variable [CommRing A] [Algebra K A]

/-- A tap supplying all powers of a signal with linear score. -/
abbrev tap [Monoid B] (s : S) (b : ℝ) (x : B) : Device S B :=
  atom s (fun n : ℕ => b*n) (fun n => x^n)

lemma here_tap (s : S) (b : ℝ) (x : A) : Here s (tap s b x) :=
  here_atom ..

lemma stock_tap (s : S) (b : ℝ) (x : A) : Stock P (tap s b x) := by
  constructor
  · exact here_le (here_pure ..) (here_tap ..) (fun _ => 0) (by simp) (by simp)
  · exact here_le ((here_tap ..).prod (here_tap ..)) (here_tap ..) (fun z => z.1+z.2)
      (by simp [pow_add]) (by simp [mul_add])

omit [Algebra K A] in
lemma tap_map [CommRing B] [Algebra K B] {H : Type*} [FunLike H A B] [MonoidHomClass H A B]
    (f : H) (s : S) (b : ℝ) (x : A) :
    Same P ((tap s b x).map f) (tap s b (f x)) :=
  same_equiv (.refl _) (fun _ _ _ h => h) (fun _ => map_pow f ..) (fun _ => rfl)

lemma tap_weaken (s : S) {a b : ℝ} (hab : a ≤ b) (x : A) :
    Le P (tap s a x) (tap s b x) :=
  here_le (here_tap ..) (here_tap ..) id (by simp)
    (fun _ => mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg _))

lemma tap_mul (s : S) (a b : ℝ) (x y : A) :
    Le P (tap s (a+b) (x*y)) ((tap s a x).prod (tap s b y)) :=
  here_le (here_tap ..) ((here_tap ..).prod (here_tap ..))
    (fun n => (n,n)) (fun _ => mul_pow ..) (fun _ => (add_mul ..).le)

lemma tap_neg_le (s : S) (b : ℝ) (x : A) :
    Le P (tap s b (-x)) (tap s b x) :=
  here_le_mul (here_tap ..) (here_tap ..) id (fun n => (-1)^n)
    (by simp [Algebra.smul_def, ← mul_pow]) (by simp)

lemma tap_neg (s : S) (b : ℝ) (x : A) :
    Same P (tap s b (-x)) (tap s b x) :=
  (tap_neg_le ..).antisymm (by simpa using tap_neg_le P s b (-x))

lemma tap_add (s : S) (b : ℝ) (x y : A) :
    Le P (tap s b (x+y)) ((tap s b x).prod (tap s b y)) := by
  refine here_le_sum (here_tap ..) ((here_tap ..).prod (here_tap ..))
    (fun n j => (j,n-j)) (fun n j => n.choose j) (fun n => Finset.range (n+1)) ?_ ?_
  · intro n
    simp [Algebra.smul_def, add_pow,mul_comm]
  · intro n j hj _
    rw [Finset.mem_range] at hj
    change _ ≤ b*j+b*(n-j : ℕ)
    rw [← mul_add, ← Nat.cast_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp hj)]
    exact add_le_of_nonpos_right (Real.log_nonpos (v.nonneg _) (P.ultra.apply_natCast_le_one (by simp) (map_one _)))

lemma tap_sub (s : S) (b : ℝ) (x y : A) :
    Le P (tap s b (x-y)) ((tap s b x).prod (tap s b y)) := by
  rw [sub_eq_add_neg]
  exact (tap_add ..).trans ((tap_neg ..).le.prod_right _)

lemma tap_pow_recover (s : S) (a b : ℝ) (x : A) {k : ℕ} (hk : 0 < k) :
    Le P (tap s a x)
      (((tap s (k*a) (x^k)).prod (tap s b x)).bonus (|a-b| * k)) := by
  refine here_le (here_tap ..) (((here_tap ..).prod (here_tap ..)).bonus _)
    (fun n => (n/k,n % k)) ?_ ?_
  · simp [← pow_mul, ← pow_add, Nat.div_add_mod]
  · intro n
    change a*n ≤ k*a*(n/k : ℕ) + b*(n % k : ℕ) + _

    have h := mul_le_mul (le_abs_self (a-b))
      (Nat.cast_le (α:=ℝ) |>.mpr (Nat.mod_lt n hk).le)
      (Nat.cast_nonneg _) (abs_nonneg _)
    conv_lhs => rw [← Nat.div_add_mod n k, Nat.cast_add, Nat.cast_mul]
    linarith

end Device
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Bose_JetMove -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Reader and device inequalities for dyadic splitting -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bose

open Device hiding X
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis Polynomial

variable {S K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

namespace Device

/-- Combining row tests, with pointwise-finite support (row can
see all coefficients of an input polynomial). -/
lemma bill_atom_le {A I J Y : Type} [AddCommMonoid A] [Module K A]
    {r : I → A →ₗ[K] K} {t : J → A →ₗ[K] K} {w : I → ℝ} {u : J → ℝ}
    {s : S} (D : Device S A)
    (f : I → Y → J) (g : I → Y → K)
    (he : ∀ i a, ∃ F : Finset Y, r i a = ∑ y ∈ F, t (f i y) a * g i y ∧
       ∀ y ∉ F, t (f i y) a * g i y = 0)
    (hw : ∀ i y, g i y ≠ 0 → w i + Real.log (v (g i y)) ≤ u (f i y)) :
    bill P (atom s w r) D ≤ bill P (atom s u t) D := by

  unfold bill price
  choose F he hz using he
  have hs i a : Function.support (fun y => t (f i y) a * g i y) ⊆ ↑(F i a) :=
    fun y h => by_contra fun h' => h (hz i a y h')
  refine P.sector_le_of_pull_contract_finsum
    ((Set.finite_singleton _).subset (Layout.supp_atom s Y))
    (fun z => (f z.1.1 z.2,z.1.2)) (fun z => g z.1.1 z.2)
    (read (atom s u t) D).isScore ?_ (Layout.At.pure (s:=s) ?_) ?_ ?_ ?_
  · exact fun _ _ _ h => ⟨fun e => congrArg₂ f (h.1.1 e) (h.2 e), h.1.2⟩
  · exact fun _ _ h => congrArg₂ g (h.1.1 rfl) (h.2 rfl)
  · exact fun z => (F z.1 (D.val z.2)).finite_toSet.subset (hs z.1 (D.val z.2))
  · exact fun z => (he z.1 (D.val z.2)).trans
      (finsum_eq_sum_of_support_subset _ (hs z.1 (D.val z.2))).symm
  · intro i _ h
    change w _ + D.w _ + _ ≤ u _ + _
    rw [add_right_comm]
    exact add_le_add (hw _ _ h) le_rfl

end Device

namespace Jet

abbrev fine (s : S) (b : ℝ) {A : Type} (f : ℕ → A) :=
  atom s (fun n : ℕ => b*n) f

abbrev coarse (s : S) (b : ℝ) {A : Type} (f : Slot → A) :=
  atom s (fun a => 2*b*a.1) f

lemma encode_le (s : S) {b : ℝ} (hb : b ≤ 0) :
    Le P (coarse s b encode) ((fine s b (fun n => (X:K[X])^n)).bonus (-b)) := by
  refine here_le_sum (here_atom ..) ((here_atom ..).bonus _)
    (fun _ n => n) (fun a n => (encode a).coeff n)
    (fun a => Finset.range (2*a.1+2)) ?_ ?_
  · intro a
    change encode a = ∑ n ∈ Finset.range _, _ • (X:K[X])^n
    simp only [smul_eq_C_mul]
    exact as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le (encode_degree _))
  · intro a n hn hv
    have hl := Real.log_nonpos (v.nonneg _) (encode_tight P.ultra a n)
    have hn' : (n:ℝ) ≤ 2*a.1+1 := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    change 2*b*a.1 + _ ≤ b*n + _
    linarith [mul_le_mul_of_nonpos_left hn' hb]


lemma radix_le (s : S) {b : ℝ} (hb : 0 ≤ b) :
    Le P (fine s b (fun n => atPair (radix n))) ((coarse s b (pulse (K:=K))).bonus b) := by
  choose F hF using fun n => decompose (atPair (radix n : K[X]))
  refine here_le_sum (here_atom ..) ((here_atom ..).bonus _)
    (fun _ r => r) (fun n r => read r (atPair (radix n))) F hF ?_
  intro n a _ hv
  change ℕ at n
  change Slot at a
  have hl : Real.log (v (read a (atPair (radix n)))) ≤ 0 :=
    Real.log_nonpos (v.nonneg _) (pair_radix_tight P.ultra n _ _)
  have ha : ¬ a.1 < n/2 := fun h => hv (read_radix a n h)
  have hn : (n:ℝ) ≤ 2*a.1+1 := by exact_mod_cast (show n ≤ 2*a.1+1 by omega)
  change b*n + _ ≤ 2*b*a.1 + b
  linarith [mul_le_mul_of_nonneg_left hn hb]


lemma bill_pair_le (s : S) (D : Device S K[X]) :
    bill P (coarse s 0 (fun r => (read r).comp atPair.toLinearMap)) D ≤
      bill P (fine s 0 (lcoeff K)) D := by
  apply Device.bill_atom_le P D (fun _ n => n) (fun r n => read r (atPair (X ^ n)))
  · intro r p
    let F := Finset.range (p.natDegree+1)
    refine ⟨F, ?_, fun n hn => ?_⟩
    · have e : p = ∑ n ∈ F, p.coeff n • X^n := by
        simp only [smul_eq_C_mul]
        exact p.as_sum_range_C_mul_X_pow
      conv_lhs => rw [e]
      simp only [map_sum,map_smul,smul_eq_mul]
      rfl
    · have := coeff_eq_zero_of_natDegree_lt (show p.natDegree < n from
        Nat.le_of_not_gt (mt Finset.mem_range.mpr hn))
      simp [this]
  · intro r n _
    have hl : v (read r (atPair (X^n))) ≤ 1 := by
      rw [read_apply,map_pow,Pi.pow_apply]
      exact (atPair_X_tight P.ultra _).pow P.ultra _ _
    simpa using Real.log_nonpos (v.nonneg _) hl


theorem bill_radix (s : S) {b : ℝ} (hb : b ≤ 0) :
    ∃ r : ℕ → ((Bool → K[X]) →ₗ[K] K),
      (∀ n p, p.natDegree ≤ n → r n (atPair p) = p.coeff n) ∧
      ∀ D, bill P (fine s b r) D ≤ bill P (coarse s b read) D := by
  choose w hw he using reconstruction P.ultra
  refine ⟨_,he,fun D => ?_⟩
  apply Device.bill_atom_le P D (fun _ => spot)
    (fun n i => if i ≤ n then w n i else 0)
  · intro n f
    refine ⟨Finset.range (n+1), ?_, fun i hi => ?_⟩
    · rw [reconstruct,LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun i hi => by
        rw [ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),
          LinearMap.smul_apply,smul_eq_mul,mul_comm]
    · rw [ite_eq_right (by simpa [Nat.lt_succ_iff] using hi),mul_zero]
  · intro n i
    split
    case isFalse => simp
    rename_i hi
    intro _
    have hl := Real.log_nonpos (v.nonneg _) (hw n i)
    have hai : (2:ℝ) * (spot i).1 ≤ n := by
      dsimp [spot]
      exact_mod_cast (show 2*(i/2) ≤ n by omega)
    linarith [mul_le_mul_of_nonpos_left hai hb]
end Jet
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Bose_Digit -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Comparing fine digits and coarse digits -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bose
open Polynomial OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open Device hiding X

variable {S K I : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v) [Fintype I]

lemma Device.bill_pi_le {A : Type} [CommSemiring A] [Algebra K A]
    (r : Reader S K A)
    (D E : I → Device S A) (c : I → ℝ) (h : ∀ i, Le P (D i) ((E i).bonus (c i))) :
    bill P r (pi D) ≤ bill P r (pi E) + (↑(∑ i, c i) : EReal) := by
  rw [← bill_bonus]
  refine ((pi_le_pi h).test r).trans_eq (Same.test ?_ _)
  exact same_equiv (.refl _) (fun _ _ _ h => h) (fun _ => rfl)
    (fun _ => Finset.sum_add_distrib)

namespace Jet

variable (row : S) (site : I → S)

def thin (d : ℝ) (a : I → ℝ) :=
  bill P (fine row (-d) (lcoeff K))
    (pi fun i => fine (site i) (a i) (fun n => X ^ n))

def thick (d : ℝ) (a : I → ℝ) :=
  bill P (coarse row (-d) Jet.read)
    (pi fun i => coarse (site i) (a i) (pulse (K:=K)))


private lemma deg {B : Type} {L : Layout S B} {u t : B → K} {w d : B → ℝ}
    (hd : L.IsScore d) (he : ∀ b, d b ≤ 0 → u b = t b)
    (hz : ∀ b, d b ≠ 0 → u b = 0) :
    P.sector L w u ≤ P.sector L w t :=
  P.sector_le_deg_zero hd w (fun b h => (he b h.le).symm.trans (hz b h.ne))
    (fun b h => he b h.le) (fun b h => not_not.mp (mt (hz b) h))

lemma thick_le (a : I → ℝ) (ha : ∀ i, a i ≤ 0) :
    thick P row site 0 a ≤ thin P row site 0 a + (↑(∑ i, -a i) : EReal) := by
  unfold thick thin
  rw [neg_zero]
  have h := Device.bill_pi_le P (fine row 0 (lcoeff K)) _ _ _
    (fun i => encode_le P (site i) (ha i))
  refine le_trans ?_ ((bill_pair_le P row _).trans h)
  unfold bill price
  refine deg P ((Layout.isScore_atom row (fun r : Slot => (r.1:ℝ))).prod
    (.pi (fun i => Layout.isScore_atom (site i) (fun r : Slot => -(r.1:ℝ))))) ?_ ?_

  · rintro ⟨r,b⟩ d
    rw [Finset.sum_neg_distrib,← sub_eq_add_neg,sub_nonpos] at d
    exact (prod_pulse b r).trans (prod_encode b r (by exact_mod_cast d)).symm
  · rintro ⟨r,b⟩ d
    rw [Finset.sum_neg_distrib,← sub_eq_add_neg,Ne,sub_eq_zero] at d
    exact (prod_pulse b r).trans (ite_eq_right (by exact_mod_cast d))

lemma thin_le (d : ℝ) (a : I → ℝ) (hd : 0 ≤ d) (ha : ∀ i, 0 ≤ a i) :
    thin P row site d a ≤ thick P row site d a + (↑(∑ i, a i) : EReal) := by
  obtain ⟨r,he,hr⟩ := bill_radix P row (neg_nonpos.mpr hd)
  have h := Device.bill_pi_le P (fine row (-d) r) _ _ _
    (fun i => radix_le P (site i) (ha i))
  refine le_trans ?_ (h.trans (add_le_add (hr _) le_rfl))
  unfold thin bill price
  refine deg P ((Layout.isScore_atom row (fun r : ℕ => -(r:ℝ))).prod
    (.pi (fun i => Layout.isScore_atom (site i) (fun r : ℕ => (r:ℝ))))) ?_ ?_
  · rintro ⟨e,n⟩ hv
    rw [neg_add_eq_sub,sub_nonpos] at hv
    have hv' : ∑ i, n i ≤ e := by exact_mod_cast hv
    change (∏ i, X ^ n i).coeff e = r e (∏ i, atPair (radix (n i)))
    rw [← map_prod,he _ _ (by rwa [prod_radix_degree]),
      prod_radix_coeff _ hv', Finset.prod_pow_eq_pow_sum, coeff_X_pow]

  · rintro ⟨e,n⟩ hv
    rw [neg_add_eq_sub,Ne,sub_eq_zero] at hv
    have he : ∑ i, n i ≠ e := by exact_mod_cast hv
    change (∏ i, X ^ n i : K[X]).coeff e = 0
    rw [Finset.prod_pow_eq_pow_sum, coeff_X_pow, ite_eq_right he.symm]


open scoped Classical

private abbrev bit (row : S) (site : I → S) : Device S K where
  X := Bool × (I → Bool)
  loc := (Layout.atom row Bool).prod (.pi (fun i => .atom (site i) Bool))
  w := fun _ => 0
  isScore := .const _ _
  val := ∑ b, fun p => if p = (b,fun _ => b) then 1 else 0

private lemma bit_val (b : Bool) (u : I → Bool) :
    (bit (K:=K) row site).val (b,u) = ∏ i, (if u i = b then 1 else 0) := by
  unfold bit
  dsimp
  rw [Finset.sum_apply, Finset.sum_eq_single b]
  · by_cases h : u = fun _ => b
    · simp [h]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]
      simp [h]
  · intro c _ h; simp [Ne.symm h]
  · simp

private lemma bit_cost :
    (bit row site).price P =
      (↑(W (insert row (Finset.univ.image site)) * Real.log 2) : EReal) := by
  have hn : (bit (K:=K) row site).val ≠ 0 := fun h => by
    have := congrFun h (true,fun _ => true)
    rw [bit_val] at this
    simp at this
  unfold price
  rw [show (bit (K:=K) row site).w = fun _ => 0 from rfl, P.sector_zero_score _ hn]

  unfold FlexPrice.real
  dsimp only [bit]
  rw [P.val_label_soft (s:=insert row (Finset.univ.image site)) (by simp),soft_const]
  · simp
  · exact (Layout.supp_prod _ _).trans (Set.union_subset
      ((Layout.supp_atom _ _).trans (by simp))
      ((Layout.supp_pi _).trans (Set.iUnion_subset fun i =>
        (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr (by simp)))))
  · intro s hs b c h
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact h.1 rfl
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hs
    exact h.2 i rfl

lemma thick_eq (d : ℝ) (a : I → ℝ) :
    thick P row site d a = thin P row site (2*d) (fun i => 2*a i) +
      (↑(W (insert row (Finset.univ.image site)) * Real.log 2) : EReal) := by
  unfold thick thin bill
  rw [← bit_cost P, ← price_prod]
  let e : Slot × (I → Slot) ≃ (ℕ × (I → ℕ)) × (Bool × (I → Bool)) :=
    { toFun := fun p => ((p.1.1,fun i => (p.2 i).1),p.1.2,fun i => (p.2 i).2)
      invFun := fun p => ((p.1.1,p.2.1),fun i => (p.1.2 i,p.2.2 i))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply price_eq P e
  · exact fun _ _ _ h => ⟨⟨fun g => (congrArg (fun p : Slot => p.1)) (h.1 g),
      fun i g => (congrArg (fun p : Slot => p.1)) (h.2 i g)⟩, ⟨fun g => (congrArg (fun p : Slot => p.2)) (h.1 g),
      fun i g => (congrArg (fun p : Slot => p.2)) (h.2 i g)⟩⟩
  · rintro ⟨r,b⟩
    change Jet.read r (∏ i, pulse (b i)) =
      (∏ i, X^(b i).1).coeff r.1 * (bit row site).val (r.2,fun i => (b i).2)
    rw [prod_pulse, Finset.prod_pow_eq_pow_sum,coeff_X_pow,bit_val]
    split <;> simp
  · rintro ⟨r,b⟩
    change 2 * -d * r.1 + _ = (-(2*d) * r.1 + _) + 0
    rw [mul_neg,add_zero]
    rfl
end Jet
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Bose_Bundle -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # A bundle of taps for one signal -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bose

open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S A B C K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

open Chip

namespace Device
variable [CommRing A] [Algebra K A]

abbrev bundle (F : Finset (Pair S)) (x : A) : Device S A :=
  pi fun p : F => tap p.val.site p.val.score x

lemma bundle_val_pow (F : Finset (Pair S)) (x : A) (d : F → ℕ) :
    (bundle F x).val d = x^(∑ p, d p) := by
  simp [Finset.prod_pow_eq_pow_sum]

lemma stock_bundle (F : Finset (Pair S)) (x : A) : Stock P (bundle F x) :=
  stock_pi fun _ => stock_tap ..

variable {P} {F G : Finset (Pair S)} {x : A}

lemma Stock.bundle_le {D : Device S A} (h : Stock P D)
    (ht : ∀ p ∈ F, Le P (tap p.site p.score x) D) :
    Le P (bundle F x) D :=
  h.pi_le fun p => ht p p.property

lemma tap_le_bundle {p : Pair S} (h : p ∈ F) : Le P (tap p.site p.score x) (bundle F x) :=
  le_pi (D := fun q : F => tap q.val.site q.val.score x) (fun _ => stock_tap ..) ⟨p,h⟩

lemma bundle_fit (h : ∀ p ∈ F, ∃ q ∈ G, Pair.Fits p q) :
    Le P (bundle F x) (bundle G x) := by
  refine (stock_bundle ..).bundle_le (fun p hp => ?_)
  obtain ⟨q,hq,e,i⟩ := h p hp
  rw [e]
  exact (tap_weaken _ _ i _).trans (tap_le_bundle hq)

lemma bundle_mono (h : F ⊆ G) : Le P (bundle F x) (bundle G x) :=
  (stock_bundle ..).bundle_le fun _ hp => tap_le_bundle (h hp)

variable (P F G x)

lemma bundle_union :
    Same P (bundle (F ∪ G) x) ((bundle F x).prod (bundle G x)) := by
  refine Le.antisymm ?_ ((stock_bundle ..).sup (bundle_mono Finset.subset_union_left)
    (bundle_mono Finset.subset_union_right))
  refine ((stock_bundle ..).prod (stock_bundle ..)).bundle_le fun p hp => ?_
  rcases Finset.mem_union.mp hp with hp | hp
  · exact (tap_le_bundle hp).trans ((stock_bundle ..).fst _)
  · exact (tap_le_bundle hp).trans ((stock_bundle ..).snd _)

lemma bundle_empty : Same P (bundle ∅ x) (pure 1) :=
  pi_empty _

lemma bundle_singleton (p : Pair S) :
    Same P (bundle {p} x) (tap p.site p.score x) := by
  refine ((stock_tap ..).bundle_le ?_).antisymm (tap_le_bundle (by simp))
  intro q h
  rw [Finset.mem_singleton.mp h]
  exact Le.refl _

lemma bundle_add (y : A) : Le P (bundle F (x+y)) ((bundle F x).prod (bundle F y)) :=
  ((stock_bundle ..).prod (stock_bundle ..)).bundle_le fun _ hp =>
    (tap_add ..).trans ((tap_le_bundle hp).prod (tap_le_bundle hp))

lemma bundle_neg : Same P (bundle F (-x)) (bundle F x) :=
  same_pi fun _ => tap_neg ..

omit [Algebra K A] in
lemma bundle_map [CommRing B] [Algebra K B] {H : Type*} [FunLike H A B] [MonoidHomClass H A B]
    (f : H) :
    Same P ((bundle F x).map f) (bundle F (f x)) :=
  same_equiv (.refl _) (fun _ _ _ h => h)
    (fun _ => by rw [map_val,bundle_val_pow, bundle_val_pow, map_pow]; rfl) (fun _ => rfl)

lemma bundle_index {I : Type} [Fintype I] (p : I → Pair S)
    (h : ∀ q, q ∈ F ↔ ∃ i, p i = q) :
    Same P (bundle F x) (pi fun i => tap (p i).site (p i).score x) := by
  refine Le.antisymm ((stock_pi (fun _ => stock_tap ..)).bundle_le ?_)
    ((stock_bundle ..).pi_le (fun i => tap_le_bundle ((h _).2 ⟨i,rfl⟩)))
  intro q hq
  obtain ⟨i,rfl⟩ := (h q).1 hq
  exact le_pi (D := fun j => tap (p j).site (p j).score x) (fun _ => stock_tap ..) i

end Device
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Bose_Row -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # A fresh row -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bose

open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S A B K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

open Chip

open Polynomial

namespace Device
variable [CommRing A] [Algebra K A]

abbrev outputLeg (r : Pair S) : Device S ℕ :=
  atom r.site (fun e : ℕ => -(r.score*e)) id

/-- Close the row, turning a polynomial device into a device over A by taking
coefficients; append the row leg. -/
abbrev row (r : Pair S) (D : Device S A[X]) : Device S A :=
  D.join (outputLeg r) fun p n => p.coeff n

abbrev inject (D : Device S A) : Device S A[X] :=
  D.map C

abbrev rowRead (R : Reader S K A) (r : Pair S) : Reader S K A[X] :=
  R.join (outputLeg r) fun l e => l.comp ((lcoeff A e).restrictScalars K)

lemma bill_row (R : Reader S K A) (r) (D : Device S A[X]) :
    bill P R (D.row r) = bill P (rowRead R r) D := by
  let e : R.X × (D.X × ℕ) ≃ (R.X × ℕ) × D.X :=
    (Equiv.prodCongr (.refl _) (.prodComm ..)).trans (Equiv.prodAssoc ..).symm
  unfold bill
  refine price_eq P e (fun _ _ _ h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩) (fun _ => rfl) ?_
  rintro ⟨i,x,n⟩
  exact (add_assoc ..).symm.trans (add_right_comm ..)

variable {P}

lemma Le.row {D E : Device S A[X]} (h : Le P D E) (r) :
    Le P (D.row r) (E.row r) := by
  refine ⟨fun R => ?_⟩
  rw [bill_row,bill_row]
  exact h.test _

lemma Same.row {D E : Device S A[X]} (h : Same P D E) (r) :
    Same P (D.row r) (E.row r) :=
  (h.le.row r).antisymm (h.ge.row r)

lemma row_inject (D : Device S A[X]) (B : Device S A) (r) :
    Same P ((B.inject.prod D).row r) (B.prod (D.row r)) :=
  same_equiv (.prodAssoc ..) (fun _ _ _ h => ⟨h.1.1,h.1.2,h.2⟩)
    (fun _ => Polynomial.coeff_C_mul ..) (fun _ => add_assoc ..)

lemma row_bonus (D : Device S A[X]) (b : ℝ) (r) :
    Same P ((D.bonus b).row r) ((D.row r).bonus b) :=
  same_equiv (.refl _) (fun _ _ _ h => h) (fun _ => rfl) (fun _ => add_right_comm ..)

lemma row_tap (r : Pair S) (D : Device S A[X]) :
    Same P ((D.prod (tap r.site r.score Polynomial.X)).row r) (D.row r) := by
  refine Le.antisymm ?_ (((stock_tap ..).fst D).row _)
  refine le_mul
    (fun p => (p.1.1,p.2-p.1.2))
    (fun p => if p.1.2 ≤ p.2 then 1 else 0)
    (fun i _ _ h => ⟨h.1.1,fun e => congrArg₂ _ (h.2 e) (h.1.2 e)⟩)
    (Layout.At.pure (s:=r.site) ?_) ?_ ?_
  · intro p q h
    simp [h.1.2 rfl,h.2 rfl]
  · rintro ⟨⟨x,n⟩,e⟩
    simp [Polynomial.coeff_mul_X_pow']
  · rintro ⟨⟨x,n⟩,e⟩
    by_cases h : n ≤ e
    · simp [h,Nat.cast_sub h]
      linarith
    · simp [h]

/-- Slide the row variable by a signal tapped at the row pair. -/
lemma row_slide (r : Pair S) (z : A) (D : Device S A[X]) :
    Le P ((D.map (taylorAlgHom z)).row r)
      ((D.row r).prod (tap r.site r.score z)) := by
  let F (x : D.X) (e : ℕ) := Finset.range ((hasseDeriv e (D.val x)).natDegree+1)
  refine le_sum ((Set.finite_singleton _).subset (Layout.supp_atom r.site ℕ))
    (fun p => ((p.1.1,p.2+p.1.2),p.2)) (fun p => (p.2+p.1.2).choose p.1.2)
    (fun i _ _ h => ⟨⟨h.1.1,fun e => congrArg₂ _ (h.2 e) (h.1.2 e)⟩,h.2⟩)
    (Layout.At.pure (s:=r.site) ?_) (fun x => F x.1 x.2)
    ?_ ?_ ?_
  · intro p q h; simp [h.1.2 rfl,h.2 rfl]
  · rintro ⟨x,e⟩ j hj
    simp [F] at hj
    rw [← smul_eq_zero]
    simp [Algebra.smul_def, ← mul_assoc, ← hasseDeriv_coeff,coeff_eq_zero_of_natDegree_lt hj]
  · rintro ⟨x,e⟩
    simp [taylor_coeff, eval_eq_sum_range, F, Algebra.smul_def, hasseDeriv_coeff, mul_assoc]
  · rintro ⟨⟨x,e⟩,j⟩ _ _
    have : Real.log (v ((j+e).choose e)) ≤ 0 :=
      Real.log_nonpos (v.nonneg _) (P.ultra.apply_natCast_le_one (by simp) (map_one _))
    simp
    linarith

/-- Restrict to weight zero when there are no negative weights. -/
lemma le_deg (D E : Device S A) (e : D.X ≃ E.X)
    (hl : D.loc.Local E.loc e) (hw : ∀ x, D.w x = E.w (e x))
    (d : D.X → ℝ) (hd : D.loc.IsScore d)
    (target : ∀ x, d x ≠ 0 → D.val x = 0)
    (source : ∀ x, d x < 0 → E.val (e x) = 0)
    (same : ∀ x, d x = 0 → D.val x = E.val (e x)) :
    Le P D E := by
  let E' : Device S A := { D with val := fun x => E.val (e x) }
  refine Le.trans (E:=E') ?_ (same_equiv (D:=E') e hl (fun _ => rfl) hw).le
  refine ⟨fun R => ?_⟩
  unfold bill price
  apply P.sector_le_deg_zero (hd.pull (R.loc.local_snd D.loc))
  · intro p h
    exact (congrArg (R.val p.1) (source p.2 h)).trans (map_zero _)
  · intro p h
    exact congrArg (R.val p.1) (same p.2 h)
  · intro p h
    by_contra hn
    exact h ((congrArg (R.val p.1) (target p.2 hn)).trans (map_zero _))

end Device
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Bose_Unit -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Scalar fees -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bose

open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S A B C K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

namespace Device

variable [CommRing A] [Algebra K A]

/-- A reader from a linear map. -/
abbrev flat (L : A →ₗ[K] K) : Reader S K A := pure L

lemma bill_flat (L : A →ₗ[K] K) (D : Device S A) :
    bill P (flat L) D = (D.map L).price P := by
  unfold bill
  refine price_eq P (.punitProd _) (fun _ _ _ h => h.2)
    (fun _ => rfl) (fun _ => zero_add _)

variable {P}

lemma Le.price {D E : Device S K} (h : Le P D E) : D.price P ≤ E.price P := by
  have := h.test (flat LinearMap.id)
  rw [bill_flat,bill_flat] at this
  exact this

lemma Same.price {D E : Device S K} (h : Same P D E) : D.price P = E.price P :=
  h.le.price.antisymm h.ge.price

variable (P)

/-- Scalar price-device: has a fixed price in all contexts. -/
structure Scalar (D : Device S A) (c : EReal) : Prop where
  bill : ∀ R, Device.bill P R D = Device.bill P R (pure 1) + c

lemma scalar_one : Scalar P (pure (1:A)) 0 :=
  ⟨fun _ => (add_zero _).symm⟩

lemma scalar_map (D : Device S K) :
    Scalar P (D.map (algebraMap K A)) (D.price P) := by
  refine ⟨fun R => ?_⟩
  unfold bill
  rw [← price_prod]
  let e : (R.X × D.X) ≃ (R.X × Unit) × D.X :=
    Equiv.prodCongr (Equiv.prodPUnit _).symm (.refl _)
  refine price_eq P e (fun _ _ _ h => ⟨⟨h.1,trivial⟩,h.2⟩) ?_ ?_
  · rintro ⟨i,x⟩
    change R.val i (algebraMap K A (D.val x)) = R.val i 1 * D.val x
    simpa [Algebra.smul_def, mul_comm] using map_smul (R.val i) (D.val x) (1:A)
  · rintro ⟨i,x⟩
    exact (congrArg (· + D.w x) (add_zero (R.w i))).symm

variable {P} {D E : Device S A} {a b : EReal}

lemma Scalar.right (h : Scalar P D a) (R) (E : Device S A) :
    Device.bill P R (E.prod D) = Device.bill P R E + a := by
  rw [bill_prod,h.bill, ← bill_prod, (prod_one ..).test]

lemma Scalar.left (h : Scalar P D a) (R) (E : Device S A) :
    Device.bill P R (D.prod E) = Device.bill P R E + a := by
  rw [(prod_comm ..).test,h.right]

lemma Scalar.prod (h : Scalar P D a) (i : Scalar P E b) :
    Scalar P (D.prod E) (a+b) := by
  exact ⟨fun _ => by rw [i.right,h.bill,add_assoc]⟩

lemma Scalar.same (h : Scalar P D a) (i : Same P D E) : Scalar P E a :=
  ⟨fun _ => by rw [← i.test,h.bill]⟩

lemma Scalar.map [CommRing B] [Algebra K B] (h : Scalar P D a) (f : A →ₐ[K] B) :
    Scalar P (D.map f) a := by
  refine ⟨fun R => ?_⟩
  rw [← (show Same P ((pure 1).map f) (pure 1) from
    same_equiv (.refl _) (fun _ _ _ h => h) (fun _ => map_one f) (fun _ => rfl)).test]
  exact h.bill (R.map fun l => l.comp f.toLinearMap)

end Device
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Bose_Model -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # The scalar model -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bose

open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S A B K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

open Chip

open Polynomial

namespace Device
variable [CommRing A] [Algebra K A]

abbrev modelDevice (A : Type) [CommRing A] (r : Pair S) (F : Finset (Pair S)) :
    Device S A :=
  (bundle F Polynomial.X).row r

omit [Algebra K A] in
lemma model_val (r : Pair S) (F : Finset (Pair S)) (d : F → ℕ) (e : ℕ) :
    (modelDevice A r F).val (d,e) = if ∑ p, d p = e then 1 else 0 := by
  simp [Finset.prod_pow_eq_pow_sum,coeff_X_pow, eq_comm]

end Device

open Device

/-- Scalar Bose price: supplying copies of a row variable. -/
def model (r : Pair S) (F : Finset (Pair S)) : EReal :=
  (modelDevice K r F).price P

variable [CommRing A] [Algebra K A]

lemma model_scalar (r : Pair S) (F : Finset (Pair S)) :
    Scalar P (modelDevice A r F) (model P r F) := by
  refine (scalar_map P (modelDevice K r F)).same
    (same_equiv (.refl _) (fun _ _ _ h => h) ?_ (fun _ => rfl))
  rintro ⟨d,e⟩
  simp [Finset.prod_pow_eq_pow_sum,coeff_X_pow]

lemma model_mono (r : Pair S) {F G : Finset (Pair S)} (h : F ⊆ G) :
    model P r F ≤ model P r G :=
  ((bundle_mono h).row r).price

lemma model_fit (r : Pair S) {F G : Finset (Pair S)}
    (h : ∀ p ∈ F, ∃ q ∈ G, Pair.Fits p q) :
    model P r F ≤ model P r G :=
  ((bundle_fit h).row r).price

lemma model_insert (r : Pair S) (F : Finset (Pair S)) :
    model P r (insert r F) = model P r F := by
  rw [← Finset.union_singleton]
  unfold model
  refine Same.price (Same.trans ?_ (row_tap r (bundle F Polynomial.X)))
  exact ((bundle_union ..).trans ((Same.refl _).prod (bundle_singleton ..))).row _

/-- Layout with positive tap legs and one row leg. -/
abbrev modelLayout {I : Type} (row : S) (site : I → S) :
    Layout S ((I → ℕ) × ℕ) :=
  (Layout.pi fun i => .atom (site i) ℕ).prod (.atom row ℕ)

lemma model_index {I : Type} [Fintype I] (r : Pair S) (F : Finset (Pair S)) (p : I → Pair S)
    (h : ∀ q, q ∈ F ↔ ∃ i, p i = q) :
    model P r F = P.sector (modelLayout r.site (fun i => (p i).site))
      (fun (d,e) => ∑ i, (p i).score * d i - r.score * e)
      (fun (d,e) => if ∑ i, d i = e then 1 else 0) := by
  unfold model
  rw [show modelDevice K r F = row r (bundle F Polynomial.X) from rfl]
  rw [((bundle_index P F (Polynomial.X : K[X]) p h).row r).price]
  unfold price
  refine P.sector_equiv (.refl _) (fun _ _ _ h => h) ?_ (fun _ => rfl)
  rintro ⟨d,e⟩
  simp [Finset.prod_pow_eq_pow_sum, coeff_X_pow, eq_comm]
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Bose_Mask -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Masks and universal increment -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bose

open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S A B K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

open Chip

open Polynomial

namespace Device
variable [CommRing A] [Algebra K A]

variable (r : Pair S) (F G : Finset (Pair S))

/-- Encode a split of z. The split parts may be taken as −X (row) and z+X. -/
abbrev mask (r : Pair S) (F G : Finset (Pair S)) (z : A) :=
  ((bundle F Polynomial.X).prod (bundle G (C z + Polynomial.X))).row r

lemma mask_zero :
    Same P (mask r F G (0:A)) (modelDevice A r (F∪G)) := by
  unfold mask
  rw [map_zero,zero_add]
  exact ((bundle_union ..).row _).symm

lemma bundle_inject (z : A) :
    Same P (bundle F (C z)) ((bundle F z).inject) :=
  (bundle_map ..).symm

lemma row_inject_right (D : Device S A[X]) (B : Device S A) :
    Same P ((D.prod B.inject).row r) ((D.row r).prod B) :=
  ((prod_comm ..).row r).trans ((row_inject ..).trans (prod_comm ..))

lemma mask_add_right (z w : A) :
    Le P (mask r F G (z+w)) ((mask r F G z).prod (bundle G w)) := by
  unfold mask
  rw [map_add, add_right_comm (C z) (C w)]
  apply Le.trans _ (row_inject_right ..).le
  apply Le.row
  apply Le.trans _ (prod_assoc ..).ge
  exact ((bundle_add ..).trans ((bundle_inject ..).le.prod_right _)).prod_right _

lemma row_slide' (D : Device S A[X]) (z : A) :
    Le P (D.row r)
      (((D.map (taylorAlgHom (-z))).row r).prod (tap r.site r.score z)) := by
  refine Le.trans ?_ (row_slide r z (D.map (taylorAlgHom (-z))))
  apply Le.row
  refine le_of id (fun _ _ _ h => h) ?_ (fun _ => le_rfl)
  simp [taylor_taylor]

lemma mask_add_left (z w : A) :
    Le P (mask r F G (w+z)) ((bundle (insert r F) w).prod (mask r F G z)) := by
  let y : A[X] := Polynomial.X
  have h : Le P
      (((bundle F y).prod (bundle G (C (w+z) + y))).map (taylorAlgHom (-w)))
      ((bundle F w).inject.prod ((bundle F y).prod (bundle G (C z+y)))) := by
    let φ := (taylorAlgHom (-w)).restrictScalars K
    have h₁ : φ y = C (-w) + y := by simp [φ,y,add_comm]
    have h₂ : φ (C (w+z)+y) = C z + y := by simp [φ,y]; abel
    refine (map_prod_device _ _ φ).le.trans ?_
    refine ((bundle_map ..).le.prod (bundle_map ..).le).trans ?_
    rw [h₁,h₂,map_neg]
    refine ((bundle_add ..).prod_left _).trans ?_
    refine (prod_assoc ..).le.trans ?_
    exact ((bundle_neg ..).trans (bundle_inject ..)).le.prod_left _

  refine (row_slide' P r _ w).trans ?_
  refine (((h.row r).trans (row_inject ..).le).prod_left _).trans ?_
  refine (prod_comm ..).le.trans ((prod_assoc ..).ge.trans ?_)
  exact ((stock_bundle ..).sup (tap_le_bundle (by simp))
    (bundle_mono (Finset.subset_insert ..))).prod_left _

lemma mask_le_left (x : A) :
    Le P (mask r F G x)
      ((bundle (insert r F) x).prod (modelDevice A r (F∪G))) :=
  (by simpa only [add_zero] using
    (mask_add_left P r F G 0 x).trans ((mask_zero ..).le.prod_right _))

omit [Algebra K A] in
lemma mask_val (x : A) (f : F → ℕ) (g : G → ℕ) (e : ℕ) :
    (mask r F G x).val ((f,g),e) =
      (Polynomial.X^(∑ p, f p) * (C x + Polynomial.X)^(∑ p, g p)).coeff e := by
  simp [Finset.prod_pow_eq_pow_sum]

/-- Lowest degree: release the right taps. -/
lemma mask_low (x : A) :
    Le P ((bundle G x).prod (modelDevice A r F)) (mask r F G x) := by
  refine le_deg _ _
    ((Equiv.prodAssoc ..).symm.trans (Equiv.prodCongr (.prodComm ..) (.refl _)))
    (fun _ _ _ h => ⟨⟨h.2.1,h.1⟩,h.2.2⟩) ?_
    (fun p => p.2.2 - (↑(∑ q, p.2.1 q) : ℝ))
    ?_ ?_ ?_ ?_
  · intro p; exact (add_assoc ..).symm.trans (congrArg (· + _) (add_comm ..))

  · refine Layout.IsScore.sub (Layout.At.isScore (s:=r.site) ?_) ?_
    · exact fun _ _ h => congrArg _ (h.2.2 rfl)
    · simp_rw [Nat.cast_sum]
      exact Layout.IsScore.sum fun p _ =>
        Layout.At.isScore (s:=p.val.site) (fun _ _ h => congrArg _ (h.2.1 p rfl))
  · rintro ⟨g,f,e⟩ h
    have ne : e ≠ ∑ q, f q := by
      exact fun he => h (by rw [he,sub_self])
    simp [Finset.prod_pow_eq_pow_sum,coeff_X_pow]
    intro eq; exact (ne eq).elim
  · rintro ⟨g,f,e⟩ h
    have lt : e < ∑ q, f q := Nat.cast_lt.mp (sub_neg.mp h)
    simp [Finset.prod_pow_eq_pow_sum,coeff_X_pow_mul']
    intro ge; exact (lt.not_ge ge).elim
  · rintro ⟨g,f,e⟩ h
    have he : e = ∑ q, f q := Nat.cast_inj.mp (sub_eq_zero.mp h)
    subst e
    simp [Finset.prod_pow_eq_pow_sum,coeff_X_pow_mul',coeff_X_pow]
    rw [← constantCoeff_apply,map_pow]; simp

/-- Highest degree: remove the signal. -/
lemma mask_high (x : A) :
    Le P (modelDevice A r (F∪G)) (mask r F G x) := by
  refine (mask_zero ..).ge.trans ?_
  have criterion := le_deg (P := P) (mask r F G 0) (mask r F G x)
  -- Expose projections before supplying identity equivalence (replay performance).
  dsimp only at criterion
  refine criterion (.refl _) (fun _ _ _ h => h) (fun _ => rfl)
    (fun p => ((↑(∑ q, p.1.1 q) : ℝ) + ↑(∑ q, p.1.2 q)) - p.2)
    ?_ ?_ ?_ ?_
  · simp_rw [Nat.cast_sum]
    exact Layout.IsScore.sub (.add
      (.sum (fun p _ => Layout.At.isScore (s:=p.val.site)
        (fun _ _ h => congrArg _ (h.1.1 p rfl))))
      (.sum (fun p _ => Layout.At.isScore (s:=p.val.site)
        (fun _ _ h => congrArg _ (h.1.2 p rfl)))))
      (Layout.At.isScore (s:=r.site) (fun _ _ h => congrArg _ (h.2 rfl)))
  · rintro ⟨⟨f,g⟩,e⟩ h
    simp only [id_eq, Finset.prod_pow_eq_pow_sum]
    rw [map_zero, zero_add, ← pow_add, coeff_X_pow, ite_eq_right]
    intro eq; exact h (by rw [eq,Nat.cast_add,sub_self])
  · rintro ⟨⟨f,g⟩,e⟩ h
    have h' : ∑ i, f i + ∑ i, g i < e := by exact_mod_cast sub_neg.mp h
    simp only [Equiv.refl_apply, id_eq, Finset.prod_pow_eq_pow_sum]
    rw [coeff_X_pow_mul',ite_eq_left (by omega),add_comm (C x),
      coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,mul_zero]

  · rintro ⟨⟨f,g⟩,e⟩ h
    have h' : ∑ i, f i + ∑ i, g i = e := by exact_mod_cast sub_eq_zero.mp h
    subst e
    simp only [Equiv.refl_apply, id_eq, Finset.prod_pow_eq_pow_sum]
    rw [coeff_X_pow_mul',coeff_X_pow_mul',
      ite_eq_left (Nat.le_add_right ..),ite_eq_left (Nat.le_add_right ..),Nat.add_sub_cancel_left, add_comm (C x),coeff_X_add_C_pow]
    simp

/-- Universal increment. Supply a bundle including the row tap; acquiring
new taps costs at most the model increment. -/
lemma universal (R : Reader S K A) (z : A) :
    bill P R (bundle G z) + model P r F ≤
      bill P R (bundle (insert r F) z) + model P r (F∪G) := by
  have h := ((mask_low P r F G z).trans (mask_le_left ..)).test R
  rwa [(model_scalar ..).right,(model_scalar ..).right] at h

/-- Cost of mask lower bound. -/
lemma mask_bill_ge (R : Reader S K A) (z : A) :
    bill P R (pure 1) + model P r (F∪G) ≤ bill P R (mask r F G z) := by
  rw [← (model_scalar ..).bill]
  exact (mask_high ..).test _

/-- Free split relative to paid supplies. -/
lemma mask_bill_free (R : Reader S K A) (x y : A) :
    bill P R (mask r F G (x+y)) ≤
      bill P R ((bundle (insert r F) x).prod (bundle G y)) + model P r (F∪G) := by
  rw [← (model_scalar ..).right]
  refine ((mask_add_left ..).trans (Le.trans ?_ (prod_assoc ..).ge)).test R
  apply Le.prod_right
  simpa only [zero_add] using (mask_add_right P r F G 0 y).trans
    ((prod_comm ..).le.trans ((mask_zero ..).le.prod_right _))

lemma row_bundle_fold (D : Device S A[X]) :
    Same P (((bundle (insert r F) Polynomial.X).prod D).row r)
      (((bundle F Polynomial.X).prod D).row r) := by
  rw [← Finset.union_singleton]
  let Y : A[X] := Polynomial.X
  refine (((bundle_union P F _ Y).trans
    ((Same.refl _).prod (bundle_singleton ..))).prod (.refl D)).row r |>.trans ?_
  refine (Same.row ?_ _).trans (row_tap ..)
  exact (prod_assoc ..).trans (((Same.refl _).prod (prod_comm ..)).trans (prod_assoc ..).symm)

/-- Split bill, relative to old supplies on H. -/
lemma mask_bill_le (R : Reader S K A) (z : A) (s : Pair S) (H : Finset (Pair S))
    (h : ∀ p ∈ insert s H, ∃ q ∈ insert r F, Pair.Fits p q) :
    bill P R (mask r F G z) + model P s H ≤
      bill P R (bundle (insert s H) z) + model P r F + model P s (H∪G) := by
  let Y : A[X] := Polynomial.X
  let R' := rowRead R r
  have u := universal P s H G (extend R' (bundle (insert r F) Y)) (C z + Y)
  rw [← bill_prod,← bill_prod] at u
  unfold R' at u
  rw [← bill_row,← bill_row,(row_bundle_fold ..).test] at u
  refine u.trans (add_le_add ?_ le_rfl)
  rw [← (model_scalar ..).left]
  refine (Le.trans ?_ ((row_bundle_fold P r F _).trans
    (row_inject_right ..)).le).test R
  apply Le.row
  rw [add_comm (C z)]
  refine ((bundle_add ..).prod_right _).trans ((prod_assoc ..).ge.trans ?_)
  exact ((stock_bundle ..).sup (.refl _) (bundle_fit h)).prod (bundle_inject ..).le

end Device
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Bose_Basic -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Basic estimates of the scalar model -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bose

open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S A B C K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

open Chip
open Device
open Polynomial

lemma price_one : (Device.pure (1:K)).price P = 0 := by
  unfold Device.price

  change P.sector (.subsingle S Unit) (fun _ => 0) (fun _ => 1) = 0
  rw [Price.sector_const_eq,P.val_one]
  simp

lemma model_empty (r : Pair S) : model P r ∅ = 0 := by
  rw [← price_one P]
  refine Same.price (((bundle_empty P (X : K[X])).row r).trans ?_)
  refine Le.antisymm ?_ ?_
  · refine here_le_mul ?_ (here_pure r.site _) (fun _ => ())
      (fun p => (1:K[X]).coeff p.2) ?_ ?_
    · exact ⟨fun _ _ _ => ⟨fun h e => Prod.ext rfl (h.2 e),
        fun h => ⟨trivial,fun e => congrArg Prod.snd (h e)⟩⟩⟩
    · simp
    · rintro ⟨_,n⟩
      cases n <;> simp [coeff_one]
  · exact le_of (fun _ => ((),0)) (Layout.local_const _ _ _) (by simp) (by simp)

lemma model_nonneg (r : Pair S) (F : Finset (Pair S)) : 0 ≤ model P r F := by
  rw [← model_empty P r]
  exact model_mono P r (Finset.empty_subset _)

/-- Geometric wire value. -/
def hingeCost (d c : ℝ) := d * -Real.log (1 - Real.exp (-c/d))

lemma model_wire (r p : Pair S) (h : p.score < r.score ∨ p = r) :
    model P r {p} = hingeCost (P.d p.site r.site) (r.score-p.score) := by
  rcases h with h|rfl
  · let T := (tap p.site p.score (X:K[X])).row r
    refine ((bundle_singleton P (X:K[X]) p).row r).price.trans ?_
    change T.price P = _
    refine Eq.trans ?_ (P.sector_wire_geometric p.site r.site (sub_pos.mpr h))
    have e : T.val = wire ℕ K := by funext ⟨d,e⟩; simp [T,wire,coeff_X_pow,eq_comm]
    unfold price
    rw [e]
    have hw : T.loc.IsScore (fun u => -(r.score-p.score)*u.1) :=
      Layout.At.isScore (s:=p.site) (fun _ _ h => by rw [h.1 rfl])
    refine P.sector_score_congr T.isScore hw ?_
    rintro ⟨d,e⟩ hne
    have de : d=e := by simpa [wire] using hne
    simp [T,de]; ring
  · rw [← Finset.insert_empty,model_insert,model_empty,P.d_self]
    simp [hingeCost]

private lemma model_reader (r : Pair S) (H F : Finset (Pair S)) :
    bill P (extend (rowRead (flat LinearMap.id) r) (bundle H (X:K[X]))) (bundle F X) =
      model P r (H∪F) := by
  rw [← bill_prod, ← (bundle_union ..).test, ← bill_row,bill_flat]
  rfl

lemma model_increment (r q : Pair S) (F G H : Finset (Pair S)) :
    model P r (H∪G) + model P q F ≤
      model P r (H∪insert q F) + model P q (F∪G) := by
  rw [← model_reader, ← model_reader P r]
  exact universal ..

lemma model_subadd (r : Pair S) (F G : Finset (Pair S)) :
    model P r (F∪G) ≤ model P r F + model P r G := by
  simpa [model_empty,model_insert] using model_increment P r r ∅ G F

lemma model_via (r q : Pair S) (H : Finset (Pair S)) (hq : q ∈ H) (G) :
    model P r (H∪G) ≤ model P r H + model P q G := by
  simpa [model_empty,hq] using model_increment P r q ∅ G H

lemma model_attach_many (r : Pair S) (H : Finset (Pair S))
    {I : Type} (s : Finset I) (p q : I → Pair S)
    (hq : ∀ i ∈ s, q i ∈ insert r H) :
    model P r (H ∪ s.image p) ≤ model P r H + ∑ i ∈ s, model P (q i) {p i} := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have qi : q i ∈ insert r (H ∪ s.image p) := by
      simpa [Finset.insert_union] using
        (Finset.mem_union_left (s.image p) (hq i (by simp)))
    have via := model_via P r (q i) _ qi {p i}
    rw [Finset.insert_union,model_insert,model_insert] at via
    rw [Finset.union_assoc,Finset.union_singleton] at via
    rw [Finset.image_insert,Finset.sum_insert hi, add_comm (model P (q i) _),← add_assoc]
    exact via.trans (add_le_add (ih fun _ h => hq _ (by simp [h])) le_rfl)

lemma ereal_coe_sum {I : Type*} (s : Finset I) (f : I → ℝ) :
    (↑(∑ i ∈ s, f i) : EReal) = ∑ i ∈ s, (f i:EReal) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,EReal.coe_add,ih]

lemma model_bound (r : Pair S) (F : Finset (Pair S))
    (h : ∀ p ∈ F, p.score < r.score ∨ p = r) :
    model P r F ≤ (↑(∑ p ∈ F, hingeCost (P.d p.site r.site) (r.score-p.score)) : EReal) := by
  have hm := model_attach_many P r ∅ F id (fun _ => r) (by simp)
  rw [Finset.empty_union, Finset.image_id, model_empty,zero_add] at hm
  rw [ereal_coe_sum]
  exact hm.trans (Finset.sum_le_sum fun p hp => (model_wire P r p (h p hp)).le)

lemma model_real (r : Pair S) (F : Finset (Pair S))
    (h : ∀ p ∈ F, p.score < r.score ∨ p = r) :
    ((model P r F).toReal : EReal) = model P r F :=
  EReal.coe_toReal ((model_bound P _ _ h).trans_lt (EReal.coe_lt_top _)).ne
    (ne_bot_of_le_ne_bot (by simp : (0:EReal) ≠ ⊥) (model_nonneg ..))

def adjust (b : ℝ) (p : Pair S) : Pair S := ⟨p.site,p.score+b⟩

lemma model_adjust (r : Pair S) (F : Finset (Pair S)) (b : ℝ) :
    model P (adjust b r) (F.image (adjust b)) = model P r F := by
  let D (a : ℝ) := (Device.pi fun p : F =>
      tap p.val.site (p.val.score+a) (X:K[X])).row (adjust a r)
  have h : Same P (modelDevice K (adjust b r) (F.image (adjust b))) (D b) := by
    apply Same.row
    exact bundle_index P _ _ (fun p : F => adjust b p.val) (fun q => by simp)
  unfold model
  rw [h.price]
  let M := modelDevice K r F
  refine P.sector_score_congr (T:=M.val) (D b).isScore M.isScore ?_
  rintro ⟨f,e⟩ hn
  have fe : ∑ p, f p = e := by
    change (modelDevice K r F).val (f,e) ≠ 0 at hn
    rw [model_val] at hn
    split at hn <;> simp_all
  change (∑ p : F, (p.val.score+b)*f p) + -((r.score+b)*e) =
    (∑ p : F, p.val.score*f p) + -(r.score*e)
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum, fe]
  ring
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Bose_Motion -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Convexity of sector prices and of the scalar model -/

section

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor WireGeometry OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

variable {S K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} {P : Price W v}
  {S' : Type} {W' : Finset S' → ℝ} {Q : Price W' v}

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

variable {X I : Type}

lemma Extends.sector {f : S → S'} (h : Q.Extends f P)
    {L : Layout S X} (hL : L.supp.Finite) {w : X → ℝ} (hw : L.IsScore w) (T : X → K) :
    Q.sector (L.map f) w T = P.sector L w T := by
  have := Q.sector_scale P hL f id hw T zero_lt_one
    (fun M _ D => by rw [one_mul,Layout.map_id]; exact congrArg (WithBot.unbotD 0) (h M D))
  simpa using this

lemma sector_between (P : Price W v)
    {L : Layout I X} (hL : L.supp.Finite) {w a b : X → ℝ}
    (ha : L.IsScore a) (hb : L.IsScore b) {T : X → K}
    {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (f g h : I → S) (hm : ∀ i, Between P.d (f i) (g i) (h i) t)
    (hw : ∀ x, T x ≠ 0 → w x ≤ (1-t)*a x + t*b x) :
    P.sector (L.map h) w T ≤
      (↑(1-t):EReal)*P.sector (L.map f) a T + t*P.sector (L.map g) b T := by

  exact P.sector_interp P P hL h f g ha hb (sub_nonneg.mpr ht.2) ht.1
    (fun M _ D => P.real_between M D f g h ht (fun i _ => hm i)) hw

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price

namespace OAI.NumberTheory.RankCircuits.Bose
open Chip

lemma modelLayout_map {I : Type} (r : S) (p : I → S) (f : S → S') :
    (modelLayout r p).map f = modelLayout (f r) (fun i => f (p i)) := by
  simp [modelLayout,Layout.map_prod,Layout.map_pi,Layout.map_atom]

def modelScore {I : Type} [Fintype I] (b : ℝ) (a : I → ℝ)
    (x : (I → ℕ) × ℕ) :=
  ∑ i, a i * x.1 i - b * x.2

lemma model_isScore {I : Type} [Fintype I] (r : S) (p : I → S)
    (b : ℝ) (a : I → ℝ) :
    (modelLayout r p).IsScore (modelScore b a) :=
  Layout.IsScore.prod
    (.pi (w:=fun i (d:ℕ) => a i * d) (fun i => Layout.isScore_atom (p i) _))
    (Layout.isScore_atom r (fun d : ℕ => -(b*d)))

lemma model_finite_supp {I : Type} [Finite I] (r : S) (p : I → S) :
    (modelLayout r p).supp.Finite := by
  let f : Option I → S := fun i => i.elim r p
  change (modelLayout (f none) (fun i => f (some i))).supp.Finite
  rw [← modelLayout_map, Layout.supp_map]
  exact Set.toFinite _ |>.image f

lemma model_extend {f : S → S'} (h : Q.Extends f P)
    (r : Pair S) (F : Finset (Pair S)) :
    model Q (r.map f) (F.image (Pair.map f)) = model P r F := by
  rw [model_index P _ _ (fun i : F => i.val) (fun _ => by simp),
    model_index Q _ _ (fun i : F => i.val.map f) (fun _ => by simp)]
  simp only [Pair.map]
  rw [← modelLayout_map]
  exact h.sector (model_finite_supp ..) (model_isScore ..) _

lemma model_convex {I : Type} [Fintype I]
    (r : Pair S)
    (p q m : I → Pair S)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hm : ∀ i, Between P.d (p i).site (q i).site (m i).site t)
    (hb : ∀ i, (m i).score ≤ (1-t)*(p i).score+t*(q i).score) :
    model P r (Finset.univ.image m) ≤
      (↑(1-t):EReal)*model P r (Finset.univ.image p) + t*model P r (Finset.univ.image q) := by
  rw [model_index P _ (Finset.univ.image p) p (fun _ => by simp),
    model_index P _ (Finset.univ.image q) q (fun _ => by simp),
    model_index P _ _ m (fun _ => by simp)]
  let sites (p : I → Pair S) (i : Option I) := i.elim r.site (fun j => (p j).site)
  let L := modelLayout none (@some I)
  have h (p : I → Pair S) :
      modelLayout r.site (fun i => (p i).site) = L.map (sites p) :=
    (modelLayout_map none (@some I) (sites p)).symm

  rw [h m,h p,h q]
  refine P.sector_between (Set.toFinite _)
    (model_isScore _ _ _ (fun i => (p i).score))
    (model_isScore _ _ _ (fun i => (q i).score)) ht _ _ _ ?_ ?_
  · rintro (_|i)
    · simp [sites, Between]
    · exact hm i
  · rintro ⟨d,e⟩ -
    dsimp [modelScore]
    have ha := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_right (hb i) (Nat.cast_nonneg (d i))
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum] at ha
    linarith

lemma model_approx [Price.Geometry] {I : Type} [Fintype I]
    (P : Price W v) (r : Pair S) (p q m : I → Pair S)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (he : ∀ i, (m i).score < (1-t)*(p i).score+t*(q i).score) :
    ∃ d : I → ℝ, (∀ i, 0 ≤ d i ∧
        d i ^ 2 ≤ (1-t)*P.d (p i).site (m i).site^2 +
          t*P.d (q i).site (m i).site^2 -
          t*(1-t)*P.d (p i).site (q i).site^2) ∧
      model P r (Finset.univ.image m) ≤
        (↑(1-t):EReal)*model P r (Finset.univ.image p) +
        t*model P r (Finset.univ.image q) +
        ↑(∑ i, hingeCost (d i) ((1-t)*(p i).score+t*(q i).score-(m i).score)) := by
  obtain ⟨_,Q,hQ,hj⟩ := Price.Geometry.insert_many P
    (fun i => (p i).site) (fun i => (q i).site) _ (fun _ => ht)
  let f : S → S ⊕ I := Sum.inl
  refine ⟨fun i => Q.d (f (m i).site) (.inr i), fun i => ⟨Q.d_nonneg .., ?_⟩, ?_⟩
  · dsimp only
    rw [Q.d_comm]
    simpa only [f,hQ.d] using Price.Geometry.cat Q ht (hj i) (f (m i).site)

  rw [← model_extend hQ, ← model_extend hQ r (Finset.univ.image p),
    ← model_extend hQ r (Finset.univ.image q),
    Finset.image_image,Finset.image_image,Finset.image_image]
  let z (i : I) : Pair (S ⊕ I) := ⟨.inr i,(1-t)*(p i).score+t*(q i).score⟩
  have h := model_attach_many Q (r.map f) (Finset.univ.image z)
    Finset.univ (Pair.map f ∘ m) z
      (fun i hi => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))
  refine (model_mono Q _ Finset.subset_union_right).trans (h.trans
    (add_le_add (model_convex _ _ _ z ht hj (fun _ => le_rfl)) ?_))
  rw [ereal_coe_sum]
  exact Finset.sum_le_sum fun i _ =>
    (model_wire Q (z i) ((m i).map f) (.inl (he i))).le
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Bose_Flat -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Limiting prices on an asymptotic flat -/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bose

open scoped Classical
open OAI.NumberTheory.ExtendedRiemannHypothesis Chip Filter Topology

variable {S K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

variable {E : Type}

/-- Billed placement of a pair, including the temperature factor. -/
def billPair (site : E → S) (t : ℝ) (p : Pair E) : Pair S :=
  ⟨site p.site, p.score / t⟩

def thermal (site : E → S) (t : ℝ) (r : Pair E) (F : Finset (Pair E)) :=
  (model P (billPair site t r) (F.image (billPair site t))).toReal

def Good (r : Pair E) (F : Finset (Pair E)) : Prop :=
  ∀ p ∈ F, p.score < r.score ∨ p = r

lemma Good.image {r : Pair E} {F} (h : Good r F) (site : E → S) {t : ℝ} (ht : 0 < t) :
    Good (billPair site t r) (F.image (billPair site t)) := by
  intro q hq
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
  exact (h p hp).imp (fun hl => div_lt_div_of_pos_right hl ht) (congrArg _)

lemma Good.subset {r : Pair E} {F G} (h : Good r F) (hg : G ⊆ F) : Good r G :=
  fun _ hp => h _ (hg hp)

lemma Good.insert {r : Pair E} {F} (h : Good r F) : Good r (insert r F) :=
  fun _ hp => (Finset.mem_insert.mp hp).elim Or.inr (h _)

lemma coe_thermal {r : Pair E} {F} (h : Good r F) (site : E → S) {t : ℝ} (ht : 0 < t) :
    (thermal P site t r F : EReal) =
      model P (billPair site t r) (F.image (billPair site t)) :=
  model_real _ _ _ (h.image _ ht)

variable {ι : Type*}

lemma hinge_tendsto {u : Ultrafilter ι} {x y : ι → ℝ} {d c : ℝ}
    (hx : Tendsto x u (𝓝 d)) (hy : Tendsto y u (𝓝 c))
    (hx0 : ∀ᶠ i in u, 0 ≤ x i) (hc : 0 < c) :
    Tendsto (fun i => hingeCost (x i) (y i)) u (𝓝 (hingeCost d c)) := by
  have hd : 0 ≤ d := ge_of_tendsto hx hx0
  rcases hd.eq_or_lt with rfl | hd
  · have hz : hingeCost 0 c = 0 := by simp [hingeCost]
    rw [hz]

    rcases Ultrafilter.eventually_or.mp (hx0.mono (fun i hi => hi.eq_or_lt)) with h | h
    · apply tendsto_const_nhds.congr'
      filter_upwards [h] with i hi
      simp [hingeCost,← hi]
    have ha : Tendsto (fun i => -y i / x i) u atBot := by
      refine tendsto_atBot.2 (fun b => ?_)
      filter_upwards [h, hy.neg.eventually_lt (hx.const_mul b)
        (by simpa)] with i hi hb
      exact (div_lt_iff₀ hi).mpr hb |>.le
    have hlog := ((Real.tendsto_exp_atBot.comp ha).const_sub 1).log (by norm_num)
    simpa [Function.comp_def,hingeCost] using hx.mul hlog.neg
  exact hx.mul ((((hy.neg.div hx hd.ne').rexp.const_sub 1).log (sub_ne_zero.mpr
    (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hc) hd)).ne')).neg)

/-- Family tending to a full Euclidean flat. -/
structure Air (ι : Type*) (E K S : Type) [PseudoMetricSpace E] [Field K] where
  u : Ultrafilter ι
  site : ι → E → S
  av : ι → AbsoluteValue K ℝ
  width : ι → Finset S → ℝ
  price : ∀ i, Price (width i) (av i)
  metric (x y) : Tendsto (fun i => (price i).d (site i x) (site i y)) u (𝓝 (dist x y))

/-- Family at temperature tending to a fixed positive temperature. -/
structure Heat (ι : Type*) (E K S : Type) [PseudoMetricSpace E] [Field K]
    extends Air ι E K S where
  t : ι → ℝ
  T : ℝ
  pos : 0 < T
  tendsto : Tendsto t u (𝓝 T)

namespace Heat
section Metric
variable [PseudoMetricSpace E] (L : Heat ι E K S)

lemma tpos : ∀ᶠ i in L.u, 0 < L.t i := L.tendsto.eventually_const_lt L.pos

def pair (i : ι) (p : Pair E) := billPair (L.site i) (L.t i) p

lemma tendsto_score (p : Pair E) :
    Tendsto (fun i => (L.pair i p).score) L.u (𝓝 (p.score / L.T)) :=
  tendsto_const_nhds.div L.tendsto L.pos.ne'

def U (r : Pair E) (F : Finset (Pair E)) :=
  limUnder L.u fun i => thermal (L.price i) (L.site i) (L.t i) r F

private def fee (r p : Pair E) (i : ι) :=
  hingeCost ((L.price i).d (L.site i p.site) (L.site i r.site))
    ((L.pair i r).score - (L.pair i p).score)

private lemma tendsto_fee (r p : Pair E) (h : p.score < r.score ∨ p = r) :
    Tendsto (L.fee r p) L.u
      (𝓝 (hingeCost (dist p.site r.site) ((r.score-p.score)/L.T))) := by
  rcases h with h|rfl
  · rw [sub_div]
    exact hinge_tendsto (L.metric ..) ((L.tendsto_score _).sub (L.tendsto_score _))
      (.of_forall fun i => (L.price i).d_nonneg ..)
      (sub_pos.mpr (div_lt_div_of_pos_right h L.pos))
  · unfold fee
    simp [hingeCost]

lemma tendsto_thermal {r F} (h : Good r F) :
    Tendsto (fun i => thermal (L.price i) (L.site i) (L.t i) r F) L.u (𝓝 (L.U r F)) := by
  obtain ⟨b,hb⟩ := (tendsto_finsetSum F (fun p hp => L.tendsto_fee _ _ (h p hp))).isBoundedUnder_le
  apply tendsto_nhds_limUnder
  refine (isCompact_Icc (a:=0) (b:=b) |>.ultrafilter_le_nhds
    (L.u.map _) (le_principal_iff.mpr ?_)).imp (fun x hx => hx.2)
  change ∀ᶠ i in L.u, thermal (L.price i) (L.site i) (L.t i) r F ∈ Set.Icc 0 b
  filter_upwards [L.tpos, show ∀ᶠ i in L.u, ∑ p ∈ F, L.fee r p i ≤ b from hb] with i hi hbi
  constructor
  · exact EReal.toReal_nonneg (model_nonneg ..)
  refine le_trans ?_ hbi
  rw [← EReal.coe_le_coe_iff, coe_thermal _ h _ hi,ereal_coe_sum]

  have hm := model_attach_many (L.price i) (L.pair i r) ∅ F (L.pair i) (fun _ => L.pair i r)
    (by simp)
  rw [Finset.empty_union,model_empty,zero_add] at hm
  exact hm.trans (Finset.sum_le_sum fun p hp =>
    (model_wire _ (L.pair i r) (L.pair i p)
      ((h p hp).imp (fun hl => div_lt_div_of_pos_right hl hi) (congrArg _))).le)

lemma U_empty (r : Pair E) : L.U r ∅ = 0 :=
  tendsto_nhds_unique (L.tendsto_thermal (by simp [Good]))
    (by simp [thermal,model_empty])

lemma U_wire {r p : Pair E} (h : p.score < r.score ∨ p = r) :
    L.U r {p} = hingeCost (dist p.site r.site) ((r.score-p.score)/L.T) := by
  refine tendsto_nhds_unique (L.tendsto_thermal (by simpa [Good])) ((L.tendsto_fee _ _ h).congr' ?_)
  filter_upwards [L.tpos] with i hi
  unfold thermal
  rw [Finset.image_singleton, model_wire]
  · rw [EReal.toReal_coe]; rfl
  exact h.imp (fun hl => div_lt_div_of_pos_right hl hi) (congrArg _)

lemma U_mono {F G : Finset (Pair E)} {r} (h : Good r G) (hs : F ⊆ G) :
    L.U r F ≤ L.U r G := by
  refine le_of_tendsto_of_tendsto (L.tendsto_thermal (h.subset hs)) (L.tendsto_thermal h) ?_
  filter_upwards [L.tpos] with i hi
  rw [← EReal.coe_le_coe_iff,coe_thermal _ (h.subset hs) _ hi,coe_thermal _ h _ hi]
  exact model_mono _ _ (Finset.image_subset_image hs)

lemma U_insert (r : Pair E) (F : Finset (Pair E)) :
    L.U r (insert r F) = L.U r F := by
  simp [U,thermal,model_insert]

lemma U_increment (r q : Pair E) (F G H : Finset (Pair E))
    (h : insert q F ⊆ H)
    (hr : Good r (H∪G)) (hq : Good q (F∪G)) :
    L.U r (H∪G) + L.U q F ≤ L.U r H + L.U q (F∪G) := by
  have hf := hq.subset Finset.subset_union_left
  have hh := hr.subset Finset.subset_union_left
  refine le_of_tendsto_of_tendsto ((L.tendsto_thermal hr).add (L.tendsto_thermal hf))
    ((L.tendsto_thermal hh).add (L.tendsto_thermal hq)) ?_
  filter_upwards [L.tpos] with i hi
  rw [← EReal.coe_le_coe_iff,EReal.coe_add,EReal.coe_add,coe_thermal _ hr _ hi,
    coe_thermal _ hf _ hi,coe_thermal _ hh _ hi,coe_thermal _ hq _ hi,
    Finset.image_union,Finset.image_union]
  have hm := model_increment (L.price i) (L.pair i r) (L.pair i q)
    (F.image (L.pair i)) (G.image (L.pair i)) (H.image (L.pair i))
  rw [← Finset.image_insert, Finset.union_eq_left.mpr (Finset.image_subset_image h)] at hm
  exact hm

lemma U_attach {I : Type} (s : Finset I)
    (r : Pair E) (H : Finset (Pair E)) (p q : I → Pair E)
    (h : Good r (H ∪ s.image p)) (hq : ∀ i ∈ s, q i ∈ insert r H)
    (hp : ∀ i ∈ s, (p i).score < (q i).score ∨ p i = q i) :
    L.U r (H ∪ s.image p) ≤ L.U r H +
      ∑ i ∈ s, hingeCost (dist (p i).site (q i).site) (((q i).score-(p i).score)/L.T) := by
  have hh := h.subset Finset.subset_union_left
  refine le_of_tendsto_of_tendsto (L.tendsto_thermal h)
    ((L.tendsto_thermal hh).add (tendsto_finsetSum s fun i hi => L.tendsto_fee _ _ (hp i hi))) ?_
  filter_upwards [L.tpos] with i hi
  rw [← EReal.coe_le_coe_iff,EReal.coe_add,coe_thermal _ h _ hi,
    coe_thermal _ hh _ hi,ereal_coe_sum,Finset.image_union,Finset.image_image]
  have hv : ∀ j ∈ s, L.pair i (q j) ∈ insert (L.pair i r) (H.image (L.pair i)) := by
    rw [← Finset.image_insert]
    exact fun j hj => Finset.mem_image_of_mem _ (hq j hj)
  refine (model_attach_many _ _ _ _ _ _ hv).trans (add_le_add le_rfl ?_)
  exact Finset.sum_le_sum fun j hj =>
    (model_wire _ (L.pair i (q j)) (L.pair i (p j))
      ((hp j hj).imp (fun hl => div_lt_div_of_pos_right hl hi) (congrArg _))).le

end Metric
end Heat
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Bose_FlatMix -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Convexity on asymptotic flats -/

section
noncomputable section

open scoped Classical
open OAI.NumberTheory.ExtendedRiemannHypothesis Filter Topology

namespace OAI.NumberTheory.RankCircuits.Bose

open Chip

variable {ι : Type*} {E S K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Field K]

namespace Heat
variable (L : Heat ι E K S) [Price.Geometry]

omit [Price.Geometry] in
private lemma err_tendsto {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (x y z : E) (h : z = (1-t) • x + t • y) :
    Tendsto (fun i =>
      (1-t)*(L.price i).d (L.site i x) (L.site i z)^2 +
      t*(L.price i).d (L.site i y) (L.site i z)^2 -
      t*(1-t)*(L.price i).d (L.site i x) (L.site i y)^2) L.u (𝓝 0) := by
  convert (((L.metric x z).pow 2).const_mul (1-t)).add
      (((L.metric y z).pow 2).const_mul t)
    |>.sub (((L.metric x y).pow 2).const_mul (t*(1-t))) using 2
  rw [dist_eq_norm,dist_eq_norm y,dist_eq_norm x y]
  rw [show x-z = t • (x-y) by rw [h]; module,
    show y-z = -((1-t) • (x-y)) by rw [h]; module,
    norm_smul,norm_neg,norm_smul, Real.norm_of_nonneg ht.1,
    Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  ring

variable {I : Type} [Fintype I]

private lemma mix_strict {r : Pair E} (p q m : I → Pair E)
    (hp : Good r (Finset.univ.image p))
    (hq : Good r (Finset.univ.image q))
    (hm : Good r (Finset.univ.image m))
    {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hmv : ∀ j, (m j).site = (1-t) • (p j).site + t • (q j).site)
    (he : ∀ j, (m j).score < (1-t)*(p j).score+t*(q j).score) :
    L.U r (Finset.univ.image m) ≤
      (1-t)*L.U r (Finset.univ.image p) + t*L.U r (Finset.univ.image q) := by
  choose! d hd hi using fun i (h : 0 < L.t i) =>
    model_approx (L.price i) (L.pair i r) (L.pair i ∘ p) (L.pair i ∘ q)
      (L.pair i ∘ m) ht (fun j => by
        simp only [pair,billPair,Function.comp_apply,← mul_div_assoc,← add_div]
        exact div_lt_div_of_pos_right (he j) h)
  have hd0 (j) : Tendsto (fun i => d i j) L.u (𝓝 0) := by
    have h := L.err_tendsto ht _ _ _ (hmv j)
    have h' := h.sqrt
    rw [Real.sqrt_zero] at h'
    refine squeeze_zero' (L.tpos.mono fun i hi => (hd i hi j).1) ?_ h'
    exact L.tpos.mono fun i hi => Real.le_sqrt_of_sq_le (hd i hi j).2

  have hh (j) : Tendsto (fun i => hingeCost (d i j) ((1-t)*(L.pair i (p j)).score +
      t*(L.pair i (q j)).score-(L.pair i (m j)).score)) L.u (𝓝 0) := by
    convert hinge_tendsto (hd0 j)
      ((((L.tendsto_score (p j)).const_mul (1-t)).add
        ((L.tendsto_score (q j)).const_mul t)).sub (L.tendsto_score (m j)))
      (L.tpos.mono fun i hi => (hd i hi j).1) ?_ using 2
    · simp [hingeCost]
    · rw [← mul_div_assoc, ← mul_div_assoc,← add_div,← sub_div]
      exact div_pos (sub_pos.mpr (he j)) L.pos
  have htend := tendsto_finsetSum Finset.univ fun j _ => hh j
  rw [Finset.sum_const_zero] at htend
  conv_rhs => rw [← add_zero ((1-t)*_+t*_)]
  refine le_of_tendsto_of_tendsto (L.tendsto_thermal hm)
    ((((L.tendsto_thermal hp).const_mul _).add
      ((L.tendsto_thermal hq).const_mul _)).add htend) ?_
  filter_upwards [L.tpos] with i h
  rw [← EReal.coe_le_coe_iff,EReal.coe_add,EReal.coe_add,EReal.coe_mul,EReal.coe_mul,
    coe_thermal _ hp _ h,coe_thermal _ hq _ h,coe_thermal _ hm _ h,
    Finset.image_image,Finset.image_image,Finset.image_image]
  exact hi i h

private lemma mix_eq {r : Pair E} (p q m : I → Pair E)
    (hp : Good r (Finset.univ.image p))
    (hq : Good r (Finset.univ.image q))
    (hm : ∀ j, (m j).score < r.score)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hmv : ∀ j, (m j).site = (1-t) • (p j).site + t • (q j).site)
    (he : ∀ j, (m j).score ≤ (1-t)*(p j).score+t*(q j).score) :
    L.U r (Finset.univ.image m) ≤
      (1-t)*L.U r (Finset.univ.image p) + t*L.U r (Finset.univ.image q) := by
  let gap (j) := (r.score - (m j).score)/2
  have hgap (j) : 0 < gap j := by unfold gap; linarith [hm j]
  let u (e : ℝ) (j) := adjust (e*gap j) (m j)
  have hu (e) (h : e ≤ 1) : Good r (Finset.univ.image (u e)) := by
    rintro x hx
    obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp hx
    left
    change (m j).score + e * gap j < _
    have := mul_le_mul_of_nonneg_right h (hgap j).le
    unfold gap at *
    linarith [hm j]
  let target := (1-t)*L.U r (Finset.univ.image p) + t*L.U r (Finset.univ.image q)

  have htend : Tendsto (fun e : ℝ => (1-e)*target+e*L.U r (Finset.univ.image (u 1)))
      (𝓝[>] 0) (𝓝 target) := by
    have he : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using ((he.const_sub 1).mul_const target).add
      (he.mul_const (L.U r (Finset.univ.image (u 1))))
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with e (he0 : 0 < e) (he1 : e < 1)
  have hlow : L.U r (Finset.univ.image (u (-e))) ≤ target :=
    L.mix_strict p q _ hp hq (hu _ (by linarith)) ht hmv
      (fun j => lt_of_lt_of_le
        (add_lt_of_neg_right _ (mul_neg_of_neg_of_pos (neg_neg_of_pos he0) (hgap j))) (he j))
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hlow (by linarith)) le_rfl)
  refine L.mix_strict _ _ _ (hu _ (by linarith)) (hu 1 le_rfl) ?_
    ⟨he0.le,he1.le⟩ ?_ ?_
  · rintro x hx
    obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp hx
    exact .inl (hm j)
  · simp [u,adjust,← add_smul]
  · intro j
    simp only [u,adjust]
    linarith [mul_pos (mul_pos he0 he0) (hgap j)]

lemma U_mix {r : Pair E} (F G H : Finset (Pair E))
    (hf : Good r F) (hg : Good r G) (hh : Good r H)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hm : ∀ m ∈ H, ∃ p ∈ insert r F, ∃ q ∈ insert r G,
      m.site = (1-t) • p.site + t • q.site ∧ m.score ≤ (1-t)*p.score + t*q.score) :
    L.U r H ≤ (1-t)*L.U r F + t*L.U r G := by
  let m := fun i : ↥(H.erase r) => i.val
  have hmem (i) : m i ∈ H := Finset.mem_of_mem_erase i.property
  choose p hp q hq hsite hscore using fun i => hm _ (hmem i)
  have hp' : Finset.univ.image p ⊆ insert r F := by
    intro x hx
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hx
    exact hp i
  have hq' : Finset.univ.image q ⊆ insert r G := by
    intro x hx
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hx
    exact hq i
  have hum := L.mix_eq p q m (hf.insert.subset hp') (hg.insert.subset hq')
    (fun i => (hh _ (hmem i)).resolve_right (Finset.mem_erase.mp i.property).1)
    ht hsite hscore
  rw [← L.U_insert r F, ← L.U_insert r G]
  have e : insert r (Finset.univ.image m) = insert r H := by
    ext x
    by_cases h : x=r <;> simp [m,h]
  rw [← L.U_insert r (Finset.univ.image m), e, L.U_insert] at hum
  exact hum.trans (add_le_add
    (mul_le_mul_of_nonneg_left (L.U_mono hf.insert hp') (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (L.U_mono hg.insert hq') ht.1))

end Heat
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Bose_Extrusion -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Extrusion by a hinge -/

section
noncomputable section

open scoped Classical
open OAI.NumberTheory.ExtendedRiemannHypothesis Filter Topology

namespace OAI.NumberTheory.RankCircuits.Bose

open Chip

variable {ι : Type*} {E S K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Field K]

/-- Translate a pair by t times a displacement. -/
def sweep (u : Pair E) (t : ℝ) (p : Pair E) : Pair E :=
  ⟨p.site + t • u.site, p.score + t*u.score⟩

@[simp] lemma sweep_zero (u p : Pair E) : sweep u 0 p = p := by simp [sweep]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma Good.union {r : Pair E} {F G} (h : Good r F) (g : Good r G) : Good r (F∪G) :=
  fun p hp => (Finset.mem_union.mp hp).elim (h p) (g p)

lemma Good.sweep {r : Pair E} {F} (h : Good r F) {u : Pair E} (hu : u.score < 0)
    {s t} (ht : s ≤ t) :
    Good (sweep u s r) (F.image (sweep u t)) := by
  rintro _ hp
  obtain ⟨p,hm,rfl⟩ := Finset.mem_image.mp hp
  rcases h p hm with hp | rfl
  · exact .inl (add_lt_add_of_lt_of_le hp (mul_le_mul_of_nonpos_right ht hu.le))
  rcases ht.eq_or_lt with rfl | hlt
  · exact .inr rfl
  · exact .inl (by dsimp [Bose.sweep]; nlinarith)

namespace Heat

variable (L : Heat ι E K S) {r : Pair E} {F H : Finset (Pair E)}

/-- Hinge fee relative to row. -/
def tariff (r p : Pair E) : ℝ :=
  hingeCost (dist p.site r.site) ((r.score - p.score)/L.T)

/-- Fee for extruding. -/
def rate (u : Pair E) : ℝ :=
  hingeCost ‖u.site‖ (-u.score/L.T)

lemma tariff_shift (u : Pair E) (t : ℝ) (p q : Pair E) :
    L.tariff (sweep u t p) (sweep u t q) = L.tariff p q := by simp [tariff,sweep]

lemma tariff_sweep (u : Pair E) {s t : ℝ} (h : s ≤ t) (r : Pair E) :
    L.tariff (sweep u s r) (sweep u t r) = (t-s) * L.rate u := by
  rcases h.eq_or_lt with rfl | h
  · simp [tariff,hingeCost]
  have hp : t-s ≠ 0 := sub_ne_zero.mpr h.ne'
  dsimp [tariff,sweep]
  rw [dist_add_left,dist_eq_norm, ← sub_smul,norm_smul,
    Real.norm_of_nonneg (sub_nonneg.mpr h.le)]

  unfold hingeCost rate
  rw [show -((r.score + s * u.score - (r.score + t * u.score))/L.T) =
      (t-s) * -(-u.score/L.T) by ring, mul_div_mul_left _ _ hp,mul_assoc]
  rfl

omit [NormedSpace ℝ E] in
lemma U_one_attach (p : Pair E) (h : Good r H) (hp : p.score < r.score ∨ p=r) :
    L.U r (insert p H) ≤ L.U r H + L.tariff r p := by
  have h' : Good r (H ∪ ({p} : Finset (Pair E)).image id) :=
    h.union (by simpa [Good])
  have := L.U_attach {p} r H id (fun _ => r) h' (by simp) (by simpa)
  simpa [tariff] using this

lemma U_sweep_le (hr : r ∈ F) (hf : Good r F)
    {u : Pair E} (hu : u.score < 0)
    {s t : ℝ} (hst : s ≤ t) (hh : Good (sweep u s r) H) :
    L.U (sweep u s r) (H ∪ F.image (sweep u t)) ≤
      L.U (sweep u s r) H + (t-s)*L.rate u + ∑ p ∈ F, L.tariff r p := by
  have h := hf.sweep hu hst
  have hr' := Finset.mem_image_of_mem (sweep u t) hr
  have e : insert (sweep u t r) H ∪ F.image (sweep u t) = H ∪ F.image (sweep u t) := by
    rw [Finset.insert_union,Finset.insert_eq_of_mem (Finset.mem_union_right _ hr')]
  rw [← e,← L.tariff_sweep u hst r]

  refine (L.U_attach F _ _ (sweep u t) (fun _ => sweep u t r)
    (e.symm ▸ hh.union h) (by simp) (fun p hp => hf.sweep hu (le_refl t) _
      (Finset.mem_image_of_mem _ hp))).trans
      (add_le_add (L.U_one_attach _ hh (h _ hr'))
        (Finset.sum_le_sum (fun p _ => (L.tariff_shift u t r p).le)))

lemma U_sweep_ge (hr : r ∈ F) (hf : Good r F)
    {u : Pair E} (hu : u.score < 0)
    {s t : ℝ} (hst : s ≤ t) :
    (t-s)*L.rate u ≤ L.U (sweep u s r) (F.image (sweep u t)) := by
  have h := hf.sweep hu hst
  have hr' := Finset.mem_image_of_mem (sweep u t) hr
  rw [← L.tariff_sweep u hst r, tariff, ← L.U_wire (h _ hr')]
  exact L.U_mono h (Finset.singleton_subset_iff.mpr hr')

variable [Price.Geometry]

lemma U_sweep_mix (hf : Good r F) {u : Pair E} (hu : u.score < 0)
    {s a b c t : ℝ} (ha : s ≤ a) (hb : s ≤ b) (ht : t ∈ Set.Icc 0 1)
    (hc : (1-t)*a+t*b=c) (hh : Good (sweep u s r) H) :
    L.U (sweep u s r) (H ∪ F.image (sweep u c)) ≤
      (1-t)*L.U (sweep u s r) (H ∪ F.image (sweep u a)) +
      t*L.U (sweep u s r) (H ∪ F.image (sweep u b)) := by
  have hc' : s ≤ c := by
    rw [← hc]
    linarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha),
      mul_nonneg ht.1 (sub_nonneg.mpr hb)]
  refine L.U_mix _ _ _ (hh.union (hf.sweep hu ha)) (hh.union (hf.sweep hu hb))
    (hh.union (hf.sweep hu hc')) ht ?_
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · exact ⟨x,by simp [hx],x,by simp [hx],by module,by linarith⟩
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  rw [← hc]
  refine ⟨sweep u a p, ?_, sweep u b p, ?_, ?_, ?_⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
  · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
  · dsimp [sweep]; module
  · dsimp [sweep]; linarith

lemma extrusion (hr : r ∈ F) (hf : Good r F)
    {u : Pair E} (hu : u.score < 0) :
    L.U r (F ∪ F.image (sweep u 1)) = L.U r F + L.rate u := by
  have ez : F.image (sweep u 0) = F := by ext; simp
  let c := ∑ p ∈ F, L.tariff r p
  have tc : Tendsto (fun t : ℝ => t*c) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s:=Set.Ioi 0) (a:=(0:ℝ)) tendsto_id).mul_const c
  have ts : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioc 0 1 :=
    Ioc_mem_nhdsGT zero_lt_one
  apply le_antisymm
  · conv_rhs => rw [← add_zero (_+_)]
    refine ge_of_tendsto (tc.const_add _) ?_
    filter_upwards [ts] with t ht
    have hh : Good (sweep u 0 r) F := by simpa
    have hi : 0 ≤ 1 / t := div_nonneg zero_le_one ht.1.le
    have hm := (L.U_sweep_mix hf hu (le_refl 0) hi ⟨ht.1.le,ht.2⟩
      (c:=1) (by field_simp [ht.1.ne']; ring) hh).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (L.U_sweep_le hr hf hu hi hh) ht.1.le))
    rw [sweep_zero, ez, Finset.union_idempotent] at hm
    refine hm.trans_eq ?_
    dsimp [c]
    field_simp [ht.1.ne']
    ring

  · conv_rhs => rw [← add_zero (L.U _ _)]
    refine ge_of_tendsto (tc.const_add _) ?_
    filter_upwards [ts] with t ht
    let s := 1-1/t
    have hs : s ≤ 0 :=
      sub_nonpos.mpr ((le_div_iff₀ ht.1).mpr (by simpa using ht.2))
    have hs1 : s ≤ 1 := hs.trans zero_le_one
    have hi : (1-t)*1+t*s=0 := by unfold s; field_simp [ht.1.ne']; ring
    have hi' : t*((1-s)*L.rate u) = L.rate u := by linear_combination -L.rate u * hi
    have hh : Good (sweep u s r) ∅ := by simp [Good]
    have hm := (L.U_sweep_mix hf hu hs1 (le_refl s) ⟨ht.1.le,ht.2⟩ hi hh).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (L.U_sweep_le hr hf hu (le_refl s) hh) ht.1.le))
    rw [ez,Finset.empty_union,Finset.empty_union,U_empty,sub_self,zero_mul, add_zero,zero_add] at hm
    have hg := mul_le_mul_of_nonneg_left (L.U_sweep_ge hr hf hu hs1) ht.1.le
    rw [hi'] at hg
    have hv := (ez ▸ hf.sweep hu hs : Good (sweep u s r) F).union (hf.sweep hu hs1)
    have hm2 := L.U_mono hv Finset.subset_union_right
    have hm3 := L.U_increment _ r F _ F (by simp [hr]) hv
      (hf.union (by simpa using hf.sweep hu zero_le_one))
    linear_combination hm + hg + hm2 + hm3

end Heat
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Bose_Profile -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Web fees on profiles -/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bose
open Chip OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Homogenized term and profile gain over row, at score weight a. -/
def linear (p : Pair E) (k : E) (a : ℝ) := ⟪p.site,k⟫ + p.score*a

def excess (r : Pair E) (F : Finset (Pair E)) (k : E) (a : ℝ) :=
  (insert r F).sup' (by simp) fun p => linear p k a - linear r k a

def gain (r : Pair E) (F : Finset (Pair E)) (k : E) := excess r F k 1

lemma gain_eq (r : Pair E) (F : Finset (Pair E)) (k : E) :
    gain r F k = ((insert r F).sup' (by simp) fun p => p.profile k) - r.profile k := by
  rw [Finset.apply_sup'_eq_sup'_comp _ (· - r.profile k)
    (fun x y => (show Monotone (· - r.profile k) from fun _ _ h => sub_le_sub h le_rfl).map_sup x y)]
  simp [gain,excess,linear,Pair.profile,add_comm]

variable {r p : Pair E} {F : Finset (Pair E)}

lemma le_excess (hp : p ∈ insert r F) (k : E) (a : ℝ) :
    linear p k a - linear r k a ≤ excess r F k a :=
  Finset.le_sup' (fun q => linear q k a - linear r k a) hp

lemma excess_nonneg (r : Pair E) (F : Finset (Pair E)) (k : E) (a : ℝ) :
    0 ≤ excess r F k a := by
  simpa using le_excess (Finset.mem_insert_self r F) k a

lemma excess_attain (r : Pair E) (F : Finset (Pair E)) (k : E) (a : ℝ) :
    ∃ p ∈ insert r F, excess r F k a = linear p k a - linear r k a :=
  Finset.exists_mem_eq_sup' _ _

@[simp] lemma excess_insert (r : Pair E) (F : Finset (Pair E)) (k : E) (a : ℝ) :
    excess r (insert r F) k a = excess r F k a := by simp [excess]

lemma excess_smul (r : Pair E) (F : Finset (Pair E)) (k : E) (a : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    excess r F (t • k) (t*a) = t * excess r F k a := by
  unfold excess
  rw [Finset.apply_sup'_eq_sup'_comp _ (t * ·)
    ((show Monotone (t * ·) from fun _ _ h => mul_le_mul_of_nonneg_left h ht).map_sup)]
  refine Finset.sup'_congr _ rfl (fun p _ => ?_)
  simp only [Function.comp_apply,linear,real_inner_smul_right]
  ring

lemma excess_continuous {α : Type} [TopologicalSpace α] {k : α → E} {a : α → ℝ}
    (hk : Continuous k) (ha : Continuous a) :
    Continuous fun x => excess r F (k x) (a x) :=
  Continuous.finset_sup'_apply (f := fun p x => linear p (k x) (a x) - linear r (k x) (a x))
    _ (fun _ _ => by unfold linear; fun_prop)

lemma gain_continuous (r : Pair E) (F : Finset (Pair E)) : Continuous (gain r F) :=
  excess_continuous continuous_id continuous_const

lemma Good.cone (hf : Good r F) : ∃ C : ℝ, 0 < C ∧
    ∀ k a, C * ‖k‖ ≤ a → excess r F k a = 0 := by
  let ratio (p : Pair E) := ‖p.site - r.site‖ / (r.score - p.score)
  obtain ⟨C,h0,h⟩ : ∃ C, 0 < C ∧ (Insert.insert r F).sup' (by simp) ratio < C :=
    (exists_gt (max (0:ℝ) _)).imp fun _ => max_lt_iff.mp
  refine ⟨C,h0,fun k a ha => le_antisymm ?_ (excess_nonneg ..)⟩
  obtain ⟨p,hp,e⟩ := excess_attain r F k a
  rw [e]
  rcases hf.insert p hp with hp' | rfl
  · have hv := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (sub_pos.mpr hp')).mp ((Finset.le_sup' ratio hp).trans h.le))
      (norm_nonneg k)
    have hi := real_inner_le_norm (p.site-r.site) k
    rw [inner_sub_left] at hi
    unfold linear
    linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hp'.le)]
  · simp

lemma Good.gain_zero (hf : Good r F) : ∃ ε : ℝ, 0 < ε ∧
    ∀ k, ‖k‖ ≤ ε → gain r F k = 0 :=
  let ⟨C,hC,h⟩ := hf.cone
  ⟨1/C, by positivity, fun k hk => h _ _ (by rw [mul_comm]; exact (le_div_iff₀ hC).mp hk)⟩

namespace Heat

variable {ι : Type*} {K S : Type} [Field K] (L : Heat ι E K S) [Price.Geometry]

private def free (r : Pair E) (F : Finset (Pair E)) (p : Pair E) : Prop :=
  (p.score < r.score ∨ p = r) ∧
  ∀ G, Good r G → F ⊆ G → L.U r (insert p G) ≤ L.U r G

omit [InnerProductSpace ℝ E] [Price.Geometry] in
private lemma free_mem (hf : Good r F) (hp : p ∈ insert r F) : L.free r F p := by
  refine ⟨hf.insert _ hp,fun G _ h => ?_⟩
  rcases Finset.mem_insert.mp hp with rfl | h'
  · rw [L.U_insert]
  · rw [Finset.insert_eq_of_mem (h h')]

private lemma free_mix {q z : Pair E}
    (hp : L.free r F p) (hq : L.free r F q)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (hs : z.site = (1-t) • p.site + t • q.site)
    (he : z.score ≤ (1-t)*p.score + t*q.score) :
    L.free r F z := by
  have hz : z.score < r.score ∨ z = r := by
    obtain ⟨a,b⟩ := ht
    rcases hp.1 with hl|ep <;> rcases hq.1 with hl'|eq
    · left; nlinarith
    · rw [eq] at he; left; nlinarith
    · rw [ep] at he; left; nlinarith
    · rw [ep,eq] at he hs
      rw [← add_smul, sub_add_cancel, one_smul] at hs
      exact (show z.score ≤ r.score by linarith).lt_or_eq.imp_right (fun heq => by
        cases z; cases r; congr 1 <;> assumption)
  refine ⟨hz,fun G hg h => ?_⟩
  have good x (hx : x.score < r.score ∨ x=r) : Good r (insert x G) := by
    simpa [Good,hx] using hg
  refine (L.U_mix _ _ _ (good p hp.1) (good q hq.1) (good z hz) ⟨ht.1.le,ht.2.le⟩ ?_).trans ?_
  · intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hm
    · exact ⟨p,by simp,q,by simp,hs,he⟩
    · exact ⟨w,by simp [hm],w,by simp [hm],by module,by linarith⟩
  · nlinarith [hp.2 G hg h,hq.2 G hg h,ht.1,ht.2]

variable [FiniteDimensional ℝ E]

private lemma free_of_le (hf : Good r F)
    (hle : ∀ k a, 0 ≤ a → linear p k a - linear r k a ≤ excess r F k a) :
    L.free r F p := by
  let J : Set (E × ℝ) := (fun q => (q.site,q.score)) '' (↑(insert r F) : Set (Pair E))
  let R := ({p.site} : Set E) ×ˢ Set.Ici p.score
  suffices h : ¬ Disjoint (convexHull ℝ J) R by
    obtain ⟨⟨x,b⟩,hx,hx',hb⟩ := Set.not_disjoint_iff.mp h
    have e : p.site = x := (Set.mem_singleton_iff.mp hx').symm
    have hc : convexHull ℝ J ⊆ {z | L.free r F ⟨z.1,z.2⟩} := by
      apply convexHull_min
      · rintro _ ⟨q,hq,rfl⟩
        exact L.free_mem hf hq
      · rw [convex_iff_pairwise_pos]
        intro x hx y hy _ s t hs ht hst
        obtain rfl : s = 1-t := by linarith
        exact L.free_mix hx hy ⟨ht, by linarith⟩ rfl le_rfl
    have hq := hc hx
    exact L.free_mix hq hq (t:=1/2) ⟨by norm_num,by norm_num⟩
      (by simpa [← add_smul]) (by simpa [← add_mul] using hb)

  intro hd
  have hJ : J.Finite := (Finset.finite_toSet _).image _
  obtain ⟨f,u,v,hf1,hu,hf2⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ..) (hJ.isCompact_convexHull ℝ)
    ((convex_singleton _).prod (convex_Ici _))
    (isClosed_singleton.prod isClosed_Ici) hd
  have hp := hf2 (p.site,p.score) ⟨rfl,Set.self_mem_Ici⟩
  let a := f (0,1)
  have ha : 0 ≤ a := by
    by_contra! hn
    let b := (v - f (p.site,p.score)) / a
    have hb : 0 ≤ b := div_nonneg_of_nonpos (sub_nonpos.mpr hp.le) hn.le
    have h := hf2 ((p.site,p.score) + b • ((0,1) : E × ℝ)) (by simp [hb])
    rw [map_add,map_smul,smul_eq_mul,show b * _ = _ from div_mul_cancel₀ _ hn.ne] at h
    linarith
  let k := (InnerProductSpace.toDual ℝ E).symm (f.comp (ContinuousLinearMap.inl ℝ E ℝ))
  have e (q) : linear q k a = f (q.site,q.score) := by
    rw [linear,real_inner_comm, InnerProductSpace.toDual_symm_apply]
    change f (q.site,0) + q.score • f (0,1) = _
    rw [← map_smul, ← map_add]; simp
  obtain ⟨q,hq,eq⟩ := excess_attain r F k a
  have h := hle k a ha
  rw [eq,e p,e q] at h
  linarith [hf1 (q.site,q.score) (subset_convexHull ℝ J ⟨q,hq,rfl⟩)]

lemma U_excess_mono {G : Finset (Pair E)} (hf : Good r F) (hg : Good r G)
    (hle : ∀ k a, 0 ≤ a → excess r G k a ≤ excess r F k a) :
    L.U r G ≤ L.U r F := by
  have h (p) (hp : p ∈ G) : L.free r F p :=
    L.free_of_le hf (fun k a ha => (le_excess (Finset.mem_insert_of_mem hp) ..).trans (hle k a ha))
  refine (L.U_mono (hg.union hf) Finset.subset_union_left).trans ?_
  clear hle
  induction G using Finset.induction with
  | empty => exact (by simp)
  | insert p H _ ih =>
    have hh := hg.subset (Finset.subset_insert p H)
    rw [Finset.insert_union]
    exact ((h p (by simp)).2 _ (hh.union hf) Finset.subset_union_right).trans
      (ih hh fun q hq => h q (Finset.mem_insert_of_mem hq))

end Heat


lemma excess_sweep (hr : r ∈ F) (u : Pair E) (k : E) (a : ℝ) :
    excess r (F ∪ F.image (sweep u 1)) k a =
      excess r F k a + max (linear u k a) 0 := by
  let G := F ∪ F.image (sweep u 1)
  have e p : linear (sweep u 1 p) k a = linear p k a + linear u k a := by
    simp [linear,sweep,inner_add_left]; ring
  apply le_antisymm
  · obtain ⟨p,hp,ep⟩ := excess_attain r G k a
    rw [Finset.insert_eq_of_mem (Finset.mem_union_left _ hr)] at hp
    rw [ep]
    rcases Finset.mem_union.mp hp with h | h
    · exact (le_excess (Finset.mem_insert_of_mem h) ..).trans
        (le_add_of_nonneg_right (le_max_right ..))
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
      rw [e]
      have hx := le_excess (r:=r) (Finset.mem_insert_of_mem hq) k a
      linarith [le_max_left (linear u k a) 0]
  · obtain ⟨q,hq,eq⟩ := excess_attain r F k a
    rw [Finset.insert_eq_of_mem hr] at hq
    have h1 : q ∈ G := Finset.mem_union_left _ hq
    have h2 : sweep u 1 q ∈ G := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq)
    rw [eq,add_max,add_zero]

    refine max_le ?_ (le_excess (Finset.mem_insert_of_mem h1) ..)
    rw [sub_add_eq_add_sub, ← e]
    exact le_excess (Finset.mem_insert_of_mem h2) ..
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Bose_Represent -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# Representing measure
Using polar compactification and Riesz-Markov.
-/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bose.Heat
open Chip OAI.NumberTheory.ExtendedRiemannHypothesis Filter Topology MeasureTheory
open scoped Classical RealInnerProductSpace NNReal CompactlySupported

private abbrev Zone (E : Type) [NormedAddCommGroup E] :=
  Metric.sphere (0:E) 1 × ℝ≥0

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {r : Pair E} {F : Finset (Pair E)}

private def cap (hf : Good r F) : Zone E →C_c ℝ where
  toFun z := excess r F z.1 z.2
  continuous_toFun := excess_continuous (by fun_prop) (by fun_prop)
  hasCompactSupport' := by
    obtain ⟨C,hC,h⟩ := hf.cone
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ.prod (isCompact_Icc (a:=(0:ℝ≥0)) (b:=(⟨C,hC.le⟩ : ℝ≥0)))) ?_
    intro z hz
    refine ⟨trivial, bot_le, ?_⟩
    by_contra! hn
    exact hz (h _ _ (by simpa using show C ≤ (z.2:ℝ) from (lt_of_not_ge hn).le))


private theorem cap_mono {G} {hf : Good r F} {hg : Good r G} (h : cap hf ≤ cap hg)
    (k : E) (a : ℝ) (ha : 0 ≤ a) :
    excess r F k a ≤ excess r G k a := by
  by_cases hk : k = 0
  · obtain ⟨C,-,hv⟩ := hf.cone
    rw [hk,hv 0 _ (by simpa)]
    exact excess_nonneg ..
  have ht : 0 < ‖k‖⁻¹ := by positivity
  have hu : ‖k‖⁻¹ • k ∈ Metric.sphere (0:E) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul, Real.norm_of_nonneg ht.le,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hk)]
  apply le_of_mul_le_mul_left _ ht
  rw [← excess_smul _ _ _ _ ht.le, ← excess_smul _ _ _ _ ht.le]
  exact h (⟨_,hu⟩, ⟨_,mul_nonneg ht.le ha⟩)

variable {ι : Type*} {K S : Type} [Field K] (L : Heat ι E K S)

private def graph (r : Pair E) : Set ((Zone E →C_c ℝ) × ℝ) :=
  {y | ∃ (F : Finset (Pair E)), r ∈ F ∧ ∃ h : Good r F, y = (cap h,L.U r F)}

variable [Price.Geometry]


omit [Price.Geometry] in
private theorem graph_zero (r : Pair E) : 0 ∈ L.graph r := by
  refine ⟨insert r ∅,Finset.mem_insert_self ..,by simp [Good],Prod.ext ?_ ?_⟩
  · ext; change 0 = excess _ _ _ _
    simp [excess]
  · exact (L.U_insert _ _ |>.trans (L.U_empty _)).symm

private theorem add_hinge {y} (hy : y ∈ L.graph r) (u : Pair E) (hu : u.score < 0) :
    ∃ x ∈ L.graph r, (∀ z, x.1 z = y.1 z + max 0 (linear u z.1 z.2)) ∧
      x.2 = y.2 + L.rate u := by
  obtain ⟨F,hr,h,rfl⟩ := hy
  have hg := h.union (by simpa using h.sweep hu zero_le_one :
    Good r (F.image (sweep u 1)))
  refine ⟨_,⟨_,Finset.mem_union_left _ hr,hg,rfl⟩,fun z => ?_, L.extrusion hr h hu⟩
  rw [max_comm]
  exact excess_sweep hr u ..

private theorem hinge (r : Pair E) (u : Pair E) (hu : u.score < 0) :
    ∃ x, Extends (L.graph r) x ∧ (∀ z, x.1 z = max 0 (linear u z.1 z.2)) ∧
      x.2 = L.rate u := by
  obtain ⟨x,-,hx,hx'⟩ := L.add_hinge (L.graph_zero r) u hu
  simp only [Prod.fst_zero, Prod.snd_zero, CompactlySupportedContinuousMap.zero_apply,zero_add] at hx hx'

  refine ⟨x,?_,hx,hx'⟩
  intro y hy t ht
  obtain ⟨w,hw,e,e'⟩ := L.add_hinge hy ⟨t • u.site,t*u.score⟩ (mul_neg_of_pos_of_neg ht hu)
  suffices eq : y + t • x = w by rw [eq]; exact hw
  apply Prod.ext
  · ext z
    change y.1 z + t * x.1 z = w.1 z
    rw [hx,e, mul_max_of_nonneg _ _ ht.le,mul_zero]
    simp [linear,real_inner_smul_left,mul_add,mul_assoc]
  · change y.2 + t*x.2 = _
    rw [hx',e']
    simp only [rate,hingeCost,norm_smul, Real.norm_of_nonneg ht.le,
      ← mul_neg, mul_div_assoc]
    rw [← mul_assoc, ← mul_div_assoc t, mul_div_mul_left _ _ ht.ne']

variable [MeasurableSpace E] [BorelSpace E]

private theorem polar (hf : Good r F) :
    ∃ μ : Measure (Zone E), IsLocallyFiniteMeasure μ ∧
      (∫ z, cap hf z ∂μ) = L.U r F ∧
      ∀ u : Pair E, u.score < 0 → ∃ f : Zone E →C_c ℝ,
        (∀ z, f z = max 0 (linear u z.1 z.2)) ∧ (∫ z, f z ∂μ) = L.rate u := by
  have h : (cap hf,L.U r F) ∈ L.graph r := by
    refine ⟨_, Finset.mem_insert_self .., hf.insert, Prod.ext ?_ (L.U_insert ..).symm⟩
    ext; exact (excess_insert ..).symm

  refine (representing (L.graph_zero r) h ?_ ?_).imp ?_
  · rintro _ ⟨G,-,hg,rfl⟩ _ ⟨H,-,hh,rfl⟩ hle
    exact L.U_excess_mono hh hg (cap_mono (hf:=hg) (hg:=hh) hle)
  · intro z
    obtain ⟨x,hx,e,-⟩ := L.hinge r ⟨((z.2 : ℝ)+1) • (z.1:E),-1⟩ (by norm_num)
    refine ⟨_,hx,fun w => (e w).symm ▸ (le_max_left _ _),?_⟩
    rw [e]
    simp [linear, real_inner_smul_left]
  · rintro μ ⟨hm,hg,he⟩
    refine ⟨hm,hg,fun u hu => ?_⟩
    obtain ⟨x,hx,e,e'⟩ := L.hinge r u hu
    exact ⟨_,e,(he x hx).trans e'⟩

omit [Price.Geometry] [InnerProductSpace ℝ E] [BorelSpace E] [MeasurableSpace E] [FiniteDimensional ℝ E] in
private theorem rate_tendsto (x : E) :
    Tendsto (fun a => L.rate ⟨x,a⟩) atBot (𝓝 0) := by
  by_cases hx : x = 0
  · simp [rate,hingeCost,hx]
  simp only [rate, hingeCost, neg_div, neg_neg]
  have ht := Real.tendsto_exp_atBot.comp
    ((tendsto_id.atBot_div_const L.pos).atBot_div_const (norm_pos_iff.mpr hx))
  simpa using (((ht.const_sub 1).log (by norm_num)).neg.const_mul ‖x‖)

open TopologicalSpace

omit [Price.Geometry] in
private theorem boundary {μ : Measure (Zone E)} [IsLocallyFiniteMeasure μ]
    (h : ∀ u : Pair E, u.score < 0 → ∃ f : Zone E →C_c ℝ,
        (∀ z, f z = max 0 (linear u z.1 z.2)) ∧ (∫ z, f z ∂μ) = L.rate u) :
    ∀ᵐ z ∂μ, z.2 ≠ 0 := by
  have each (x : E) : ∀ᵐ z ∂μ, z.2 = 0 → ⟪x,(z.1:E)⟫ ≤ 0 := by
    obtain ⟨f,hf,-⟩ := h ⟨x,-1⟩ (by norm_num)
    have hm : MeasurableSet {z : Zone E | z.2 = 0} := measurableSet_eq_fun measurable_snd measurable_const
    let g := {z : Zone E | z.2 = 0}.indicator (⇑f)
    have hg : 0 ≤ g := Set.indicator_nonneg fun z _ => (hf z).symm ▸ le_max_left ..
    have hi : Integrable g μ := f.integrable.indicator hm
    have hz : (∫ z, g z ∂μ) = 0 := by
      refine le_antisymm (ge_of_tendsto (L.rate_tendsto x) ?_) (integral_nonneg hg)
      filter_upwards [eventually_lt_atBot 0] with a ha
      obtain ⟨w,hw,e⟩ := h ⟨x,a⟩ ha
      rw [← e]
      apply integral_mono hi w.integrable
      intro z
      by_cases ez : z.2 = 0 <;> simp [g,ez,hf,hw,linear]

    filter_upwards [(integral_eq_zero_iff_of_nonneg hg hi).mp hz] with z ez h0
    simpa [g,h0,hf,linear] using ez.le
  filter_upwards [ae_all_iff.mpr fun n => each (denseSeq E n)] with z hz h0
  have h1 : ∀ x : E, ⟪x,(z.1:E)⟫ ≤ 0 :=
    fun x => (denseRange_denseSeq E).induction_on x
      (isClosed_le (by fun_prop) continuous_const) (fun n => hz n h0)
  exact (not_le.mpr zero_lt_one) (show (1:ℝ) ≤ 0 by simpa using h1 z.1)


lemma represent (hf : Good r F) :
    ∃ ν : Measure E, SFinite ν ∧ (∀ᵐ k ∂ν, k ≠ 0) ∧ Integrable (gain r F) ν ∧
      (∫ k, gain r F k ∂ν) = L.U r F ∧ ∀ x a, 0 < a →
        Integrable (fun k => max 0 (⟪x,k⟫ - a)) ν ∧
        (∫ k, max 0 (⟪x,k⟫ - a) ∂ν) = L.rate ⟨x, -a⟩ := by
  obtain ⟨μ,H,hf',hh⟩ := L.polar hf
  have hb := L.boundary hh
  let coord (z : Zone E) := (z.2 : ℝ)⁻¹ • (z.1:E)
  have hm : Measurable coord := by unfold coord; fun_prop
  let ν := (μ.withDensity fun z => (z.2:ENNReal)).map coord
  have hz : ∀ᵐ k ∂ν, k ≠ 0 := by
    unfold ν
    rw [ae_map_iff (p:=fun k => k ≠ 0) hm.aemeasurable (measurableSet_singleton _).compl,
      ae_withDensity_iff (by fun_prop)]
    filter_upwards [hb] with z hz _
    unfold coord
    refine smul_ne_zero (by simpa) ?_
    rw [← norm_ne_zero_iff]
    simp
  have transfer g (hg : Continuous g) (f : Zone E →C_c ℝ) b
      (hf : (∫ z, f z ∂μ) = b)
      (he : ∀ z, z.2 ≠ 0 → (z.2:ℝ) * g (coord z) = f z) :

      Integrable g ν ∧ (∫ k, g k ∂ν) = b := by
    have hae : (fun z => z.2 • g (coord z)) =ᵐ[μ] ⇑f := hb.mono he
    unfold ν
    rw [integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable,
      integrable_withDensity_iff_integrable_smul measurable_snd,
      integral_map hm.aemeasurable hg.aestronglyMeasurable,
      integral_withDensity_eq_integral_smul measurable_snd]
    exact ⟨f.integrable.congr hae.symm,(integral_congr_ae hae).trans hf⟩
  have hv := transfer _ (gain_continuous r F) _ _ hf' (fun z h => by
    rw [gain,← excess_smul _ _ _ _ (NNReal.coe_nonneg z.2)]
    unfold coord
    rw [smul_smul,mul_inv_cancel₀ (by simpa), one_smul,mul_one]
    rfl)
  refine ⟨ν,inferInstance,hz,hv.1,hv.2,fun x a ha => ?_⟩
  obtain ⟨f,hf,hf'⟩ := hh ⟨x,-a⟩ (neg_neg_of_pos ha)
  refine transfer _ (by fun_prop) _ _ hf' (fun z h => ?_)
  rw [hf,mul_max_of_nonneg _ _ (NNReal.coe_nonneg z.2),mul_zero,mul_sub]
  unfold coord
  rw [real_inner_smul_right,← mul_assoc,mul_inv_cancel₀ (by simpa),one_mul]
  simp [linear,mul_comm,sub_eq_add_neg]
end Heat
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Bose_Doubling -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Dyadic growth -/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bose
open Chip OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Fee function with dyadic increments w log 2, error falling as 1/t. -/
def Doubles (f : ℝ → ℝ) (w c : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → |f (2*t) - f t - w * Real.log 2| ≤ c / t

variable {f g : ℝ → ℝ} {w v c d : ℝ}

lemma Doubles.sub (hf : Doubles f w c) (hg : Doubles g v d) :
    Doubles (f - g) (w-v) (c+d) := by
  intro t ht
  dsimp
  rw [add_div]
  convert! (abs_sub _ _).trans (add_le_add (hf t ht) (hg t ht)) using 2
  ring

lemma Doubles.nonneg (hf : Doubles f w c) : 0 ≤ c := by
  simpa only [div_one] using (abs_nonneg _).trans (hf 1 zero_lt_one)

lemma Doubles.iter (hf : Doubles f w c) (n : ℕ) (t : ℝ) (ht : 0 < t) :
    |f (2^n*t) - f t - w * (n * Real.log 2)| ≤ 2*c / t := by
  induction n generalizing t with
  | zero => simpa using div_nonneg (mul_nonneg zero_le_two hf.nonneg) ht.le
  | succ n ih =>
    rw [pow_succ,mul_assoc,Nat.cast_succ]

    convert! (abs_add_le _ _).trans (add_le_add (ih (2*t) (by positivity)) (hf t ht)) using 1
    · congr 1; ring
    · field_simp; ring

open scoped Classical

def sites {X : Type} (r : Pair X) (F : Finset (Pair X)) :=
  (insert r F).image Pair.site

/-- Dyadic estimate input to high temperature analysis. -/
def Doubling (S K : Type) [Field K] : Prop :=
  ∀ {X : Type} (r : Pair X) (F : Finset (Pair X)), Good r F →
    ∃ c, ∀ {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} (p : Price W v) (σ : X → S),
      Doubles (fun t => thermal p σ t r F) (W ((sites r F).image σ)) c
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Gas_Vapor -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open MvPolynomial
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor ScoreSector Chip Bose Bose.Device

variable {S σ K I : Type} [Fintype σ] [Field K]
variable {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}

structure Gas (S σ : Type) where
  row : Pair S
  facets : σ → Finset (Pair S)
  core : S

namespace Gas
variable (g : Gas S σ)

abbrev Fac := (s : σ) → g.facets s → ℕ
abbrev Index (I : Type) := (σ →₀ ℕ) × g.Fac × I

/-- Exponents for all facet taps combined. -/
def flow (a : g.Fac) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun s => ∑ i, a s i)

variable (K)

/-- Reader: coefficient at each monomial, with score equal to negative row score
times total degree. -/
abbrev out : Reader S K (MvPolynomial σ K) :=
  atom g.row.site (linear (fun _ => -g.row.score)) (fun e => lcoeff K e)

/-- Facet legs supplying taps of variables. -/
abbrev facet : Device S (MvPolynomial σ K) :=
  pi fun s => bundle (g.facets s) (X s)

variable {K}

/-- Gas tensor with polynomials and scores on center leg. Multiply
with facet monomial, read coefficient; cf. `scene_val`. -/
abbrev scene (p : I → MvPolynomial σ K) (b : I → ℝ) : Device S K :=
  read (g.out K) ((g.facet K).prod (atom g.core b p))

variable (K)

/-- Monomials at center. -/
abbrev steam (a : I → σ →₀ ℕ) (b : I → ℝ) : Device S K :=
  g.scene (fun i => monomial (a i) 1) b

variable {K}

lemma flow_at (a : g.Fac) (s : σ) : g.flow a s = ∑ i, a s i := rfl

lemma facet_val (a : g.Fac) :
    (g.facet K).val a = monomial (g.flow a) 1 := by
  rw [monomial_eq,map_one,one_mul,Finsupp.prod_fintype _ _ (by simp)]
  exact Finset.prod_congr rfl (fun s _ => bundle_val_pow ..)

lemma scene_val (p : I → MvPolynomial σ K) (b : I → ℝ) (x : g.Index I) :
    (g.scene p b).val x =
      (monomial (g.flow x.2.1) 1 * p x.2.2).coeff x.1 := by
  rw [←facet_val]; rfl

lemma steam_val (a : I → σ →₀ ℕ) (b : I → ℝ) (x : g.Index I) :
    (g.steam K a b).val x =
      if g.flow x.2.1 + a x.2.2 = x.1 then 1 else 0 := by
  unfold steam
  rw [scene_val,MvPolynomial.monomial_mul_monomial,one_mul,coeff_monomial]

variable (K)

lemma flow_score (w : Weight σ) :
    (g.facet K).loc.IsScore (fun x => -(w (g.flow x) : ℝ)) := by
  have expand (x : g.Fac) :
      -(w (g.flow x) : ℝ) = ∑ s, ∑ i, -(w (Finsupp.single s (x s i)) : ℝ) := by
    have eq : g.flow x = ∑ s, ∑ i, Finsupp.single s (x s i) := by
      ext s
      rw [flow_at,Finsupp.finsetSum_apply,Finset.sum_eq_single s]
      · simp [Finsupp.finsetSum_apply]
      · intro t _ ne; simp [Finsupp.finsetSum_apply,ne]
      · simp
    simp [eq]
  simp_rw [expand]
  have slot (s : σ) :
      (bundle (g.facets s) (X s : MvPolynomial σ K)).loc.IsScore
        (fun y => ∑ i, -(w (Finsupp.single s (y i)) : ℝ)) :=
    Layout.IsScore.pi (fun i : g.facets s =>
      Layout.isScore_atom i.val.site (fun n => -(w (Finsupp.single s n) : ℝ)))
  exact Layout.IsScore.pi slot

variable {K}

/-- Degenerate to lead monomials without increasing price. Keeps a face
of support: reader weight minus facet and column (lead) weights
is nonnegative, keep where zero. This weight is itself a score
by additivity. -/
theorem lead (P : Price W v)
    (a : I → σ →₀ ℕ) (p : I → MvPolynomial σ K) (b : I → ℝ)
    (w : Weight σ) (h : ∀ i, Lead w (p i) (a i)) :
    (g.steam K a b).price P ≤ (g.scene p b).price P := by
  let d (x : g.Index I) := (w x.1 : ℝ) + (-(w (g.flow x.2.1) : ℝ) + -(w (a x.2.2) : ℝ))
  have score : (g.scene p b).loc.IsScore d :=
    (Layout.isScore_atom g.row.site (fun x => (w x : ℝ))).prod
      ((g.flow_score K w).prod (Layout.isScore_atom g.core (fun i => -(w (a i) : ℝ))))
  have eq (x : g.Index I) :
      d x = w x.1 - (w (g.flow x.2.1 + a x.2.2) : ℝ) := by
    dsimp [d]
    rw [map_add,Int.cast_add]; ring
  have leader (x : g.Index I) := (Lead.mon w (g.flow x.2.1)).mul (h x.2.2)
  unfold Device.price
  refine P.sector_le_deg_zero score _ ?_ ?_ ?_
  · intro x low
    rw [scene_val]
    rw [eq,sub_neg,Int.cast_lt] at low
    exact (leader x).vanish _ (ne_of_apply_ne w low.ne) low.le
  · intro x zero
    rw [eq,sub_eq_zero,Int.cast_inj] at zero
    rw [steam_val,scene_val,(leader x).coeff_match zero.le,coeff_monomial]
  · intro x nz
    rw [steam_val] at nz
    have eqx := of_not_not (fun h => nz (ite_eq_right h))
    rw [eq,eqx,sub_self]

end Gas
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Gas_Element -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open MvPolynomial
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor ScoreSector Chip Bose Bose.Device

variable {S σ K I : Type} [Fintype σ] [Field K]
variable {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}

namespace Gas
variable (g : Gas S σ)

/-- One-variable baseline gas. -/
abbrev component (K : Type) [Field K] (s : σ) (c : ℝ) : Device S K :=
  Device.row g.row ((bundle (g.facets s) Polynomial.X).prod
    (tap g.core c Polynomial.X))

variable (P : Price W v)

omit [Fintype σ] in
lemma component_price (s : σ) (c : ℝ) :
    (g.component K s c).price P =
      model P g.row (insert ⟨g.core,c⟩ (g.facets s)) := by
  rw [←Finset.union_singleton]
  symm
  unfold model
  exact Same.price (((bundle_union ..).trans ((Same.refl _).prod (bundle_singleton ..))).row _)

omit [Fintype σ] in
lemma component_val (s : σ) (c : ℝ) (n : g.facets s → ℕ) (a b : ℕ) :
    (g.component K s c).val ((n,a),b) = if (∑ i, n i) + a = b then 1 else 0 := by
  simp [Finset.prod_pow_eq_pow_sum, ←pow_add, Polynomial.coeff_X_pow,eq_comm]

def parts : g.Index (σ →₀ ℕ) ≃ ((s : σ) → ((g.facets s → ℕ) × ℕ) × ℕ) where
  toFun x s := ((x.2.1 s,x.2.2 s),x.1 s)
  invFun y :=
    (Finsupp.equivFunOnFinite.symm (fun s => (y s).2),
      fun s => (y s).1.1, Finsupp.equivFunOnFinite.symm (fun s => (y s).1.2))
  left_inv _ := by ext <;> rfl
  right_inv _ := rfl

/-- Linear-score baseline price as sum of scalar model prices:
tensor factors by variable. -/
theorem clean (c : σ → ℝ) :
    (g.steam K id (linear c)).price P =
      ∑ s, model P g.row (insert ⟨g.core,c s⟩ (g.facets s)) := by
  have pi : (Device.pi fun s => g.component K s (c s)).price P =
      ∑ s, (g.component K s (c s)).price P :=
    P.sector_tpi (fun s => (g.component K s (c s)).isScore) _
  simp_rw [←component_price]
  rw [←pi]
  refine price_eq P g.parts ?_ ?_ ?_
  · exact fun _ _ _ h s => ⟨⟨h.2.1 s,
      fun e => DFunLike.congr_fun (h.2.2 e) s⟩,
      fun e => DFunLike.congr_fun (h.1 e) s⟩
  · intro x
    rw [steam_val,id_eq]
    change _ = ∏ s, (g.component K s (c s)).val ((x.2.1 s,x.2.2 s),x.1 s)
    split
    · rename_i h
      symm
      exact Finset.prod_eq_one fun s _ =>
        (component_val ..).trans (ite_eq_left (DFunLike.congr_fun h s))
    · rename_i h
      obtain ⟨s,ne⟩ : ∃ s, (g.flow x.2.1 + x.2.2) s ≠ x.1 s := by
        by_contra! e; exact h (Finsupp.ext e)
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ s) ((component_val ..).trans (ite_eq_right ne))
  · intro x
    change _ = ∑ s, (g.component K s (c s)).w ((x.2.1 s,x.2.2 s),x.1 s)
    simp [steam,scene,out,facet,linear,component,Finset.sum_add_distrib]
    ring

end Gas
end OAI.NumberTheory.EllipticRank.Apex
end
end
end
