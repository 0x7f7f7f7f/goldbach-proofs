import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup068JetFresh
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup000Mapping
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup063HeightOrdinary
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup066CoverPeak

section zJetForget

/-! Forgetting evaluation at zero is summing translated tests over the extra factor. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence Infinity
open scoped InnerProductSpace
variable {R : Type} [CommRing R] [Fintype R] {π : K[X] →+* R} {V : K[X]} {d : ℕ}

lemma translate_joint (x : SL (R×K)) :
    (∑ g : SL K, bias ((Congruence.join 1 g)⁻¹*x)) =
      multiple K * bias (Congruence.split x).1 := by
  have hi (g : SL K) :
      isScalar ((Congruence.join 1 g)⁻¹*x) =
        isScalar (Congruence.split x).1 * isScalar (g⁻¹*(Congruence.split x).2) := by
    rw [binary_scalar]
    change isScalar ((1:SL R)⁻¹*(Congruence.split x).1) * isScalar (g⁻¹*(Congruence.split x).2) = _
    rw [inv_one,one_mul]
  simp only [bias,product_size,product_center,Nat.cast_mul,hi,sum_sub_distrib,
    ← mul_sum,scalar_right,sum_const,card_univ,nsmul_eq_mul,multiple]
  ring

lemma translate_test (π : K[X] →+* R) (hd : M.det=1) :
    (∑ g : SL K, bias ((Congruence.join 1 g)⁻¹ * scaleOff 1 (M.map (Congruence.joint π)))) =
      multiple K * excess (M.map π) := by
  have he := restore_square (1:(R×K)ˣ) (A:=M.map (Congruence.joint π))
    (by rw [det_map,hd,dswRoot_map_one,Units.val_one,one_pow])
  rw [Units.val_one,scalar_one,one_mul] at he
  rw [translate_joint,← excess_mat]
  change multiple K * excess ((mat _).map (RingHom.fst R K)) = _
  rw [he]
  rfl

lemma joint_rate (h : CentralRate (Congruence.joint π) (fun m => box m m 0 0 1) (Real.sqrt (Fintype.card K:ℝ))) :
    CentralRate π (fun m => box m m 0 0 1) (Real.sqrt (Fintype.card K:ℝ)) := by
  intro B hb
  obtain ⟨c,hc,ha⟩ := (realizes_travel (Congruence.joint π)).uniform
    (gram_travel (triple (Congruence.joint π))) (by positivity) h hb
  have hp := multiple_pos K
  refine ⟨Fintype.card (SL K)*c / multiple K,div_pos (by positivity) hp,fun n => ?_⟩
  dsimp only
  rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm, mul_sum,
    sum_congr rfl (fun M hm => (translate_test π (mem_box.mp hm).1).symm),sum_comm,mul_assoc,
    ← nsmul_eq_mul,← card_univ,← sum_const]
  exact sum_le_sum fun g _ => (le_abs_self _).trans (ha n (Congruence.join 1 g))

end DSWBlock.Cover

end

end zJetForget

section zFrobBound

/-! Twisted return estimates under the sharp norm bound, uniform in the chosen Frobenius power. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K}
  {F G : HeckeFamily K R} {T : HeckeFamily K R → HeckeFamily K R} {k r l : ℕ} {L : ℝ}

open Congruence

def frobCost (K : Type) [Field K] [Fintype K] (ρ : R →+* R) :=
  (Fintype.card (SL K):ℝ)*twistedCharge (resPair ρ)

lemma PrimeBound.frob_le (hb : PrimeBound π P) (hp : Irreducible P) (hm : P.Monic)
    (hu : IsUnit (π P)) (r q : ℕ) (ρ : R →+* R) (m : ℕ) :
    |twistedPrime π P r q ρ m| ≤
      ↑(r+m*P.natDegree) * (rootSize P^(2*m)*frobCost K ρ) := by
  have he (s : ℕ) : |∑ g : SL K,
      twistedStep π P (resPair ρ) (frobFrame q (mat g) * mat g⁻¹) s m| ≤
      rootSize P^(2*m)*frobCost K ρ := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have ht := sum_le_sum (s:=(univ:Finset (SL K))) fun g _ =>
      hb.twisted_le hp hm hu (correct_res ρ) (frobFrame q (mat g) * mat g⁻¹) s m
    rw [sum_const,card_univ,nsmul_eq_mul] at ht
    exact ht.trans (le_of_eq (by rw [frobCost,mul_left_comm]))
  have ha := sum_le_sum (s:=range (r+m*P.natDegree)) fun s _ => he s
  rw [sum_const,card_range,nsmul_eq_mul] at ha
  exact (abs_sum_le_sum_abs _ _).trans ha

lemma PrimeBound.frob_rate (hb : PrimeBound π P) (hp : Irreducible P) (hm : P.Monic)
    (hu : IsUnit (π P)) (r q : ℕ) (ρ : R →+* R) : UpperRate (rootSize P) (twistedPrime π P r q ρ) := by
  have hh := rootSize_pos P
  have hc : 0 ≤ frobCost K ρ :=
    mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => by positivity)
  apply slow_rate hh (C:=((r:ℝ)+P.natDegree)*frobCost K ρ) (by positivity)
  intro m
  refine (le_abs_self _).trans ((hb.frob_le hp hm hu r q ρ m).trans ?_)
  have he : (↑(r+m*P.natDegree):ℝ) ≤
      (↑(2*m:ℕ)+1 : ℝ)*((r:ℝ)+P.natDegree) := by
    push_cast
    have h₀ : 0 ≤ (m:ℝ)*r := by positivity
    have h₁ : 0 ≤ (m:ℝ)*P.natDegree := by positivity
    linarith
  refine (mul_le_mul_of_nonneg_right he (by positivity :
    0 ≤ rootSize P^(2*m)*frobCost K ρ)).trans (le_of_eq ?_)
  ring

theorem untwisted_iff (hp : Irreducible P) (hm : P.Monic) (hu : IsUnit (π P)) (r : ℕ) :
    UpperRate (rootSize P) (twistedPrime π P r 1 (RingHom.id R)) ↔ PrimeBound π P := by
  refine ⟨fun ht => (ordinary_prime_iff hp hm hu r).mp ?_,
    fun hb => hb.frob_rate hp hm hu r 1 (RingHom.id R)⟩
  have hc : 0 < (Fintype.card (SL K):ℝ) := by positivity
  simpa only [trivial_frob,inv_mul_cancel_left₀ hc.ne'] using ht.scale (inv_pos.mpr hc)

end DSWBlock.Plane

end

end zFrobBound

section zRootPlace

/-! A prime of degree p gives a rational place over the field of size q^p and the same rate parameter. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock
open Plane
variable {K : Type} [Field K] [Fintype K] {Q H G B : K[X]} {ψ : K → ℂ}
  {i j d s m : ℕ} {ε δ N : ℝ}

variable {P : K[X]} {E : Type} [Field E] [Fintype E] [Algebra K E]

omit [Fintype K] [Fintype E] in
lemma away_at_root {a : E} (hc : IsCoprime Q P) (ha : aeval a P = 0) :
    IsCoprime (Q.map (algebraMap K E)) (X-C a) := by
  have hn : eval a (Q.map (algebraMap K E)) ≠ 0 := by
    rw [eval_map_algebraMap]
    have hx := hc.map (aeval a).toRingHom
    change IsCoprime (aeval a Q) (aeval a P) at hx
    rw [ha,isCoprime_zero_right] at hx
    exact hx.ne_zero
  exact ((irreducible_X_sub_C a).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp hn)).symm

omit [Algebra K E] in
lemma root_size_match (he : Fintype.card E = Fintype.card K ^ P.natDegree) (a : E) :
    rootSize (X-C a) = rootSize P := by
  rw [rootSize,rootSize,natDegree_X_sub_C,pow_one,he,Nat.cast_pow]

def BaseChange (Q P : K[X]) : Prop :=
  ∀ [Fintype (AdjoinRoot Q)], ∀ (E : Type) [Field E] [Fintype E] [Algebra K E],
    Fintype.card E = Fintype.card K ^ P.natDegree → ∀ a : E, aeval a P = 0 →
    ∀ [Fintype (AdjoinRoot (Q.map (algebraMap K E)))],
    let U := Q.map (algebraMap K E)
    ∃ (σ : E →+* E) (ρ : AdjoinRoot U →+* AdjoinRoot U),
      (∀ x : E, σ x=x^(Fintype.card K)) ∧ (∀ f : E[X], ρ (mk U f)=mk U (f.map σ)) ∧ ∀ m : ℕ,
      twistedPrime (mk Q) P Q.natDegree 1 (RingHom.id (AdjoinRoot Q)) m =
      twistedPrime (K:=E) (R:=AdjoinRoot U) (mk U) (Polynomial.X (R:=E) - Polynomial.C a) Q.natDegree (Fintype.card K) ρ m

def LiftedPrime (Q P : K[X]) : Prop :=
  ∀ (E : Type) [Field E] [Fintype E] [Algebra K E],
    Fintype.card E = Fintype.card K ^ P.natDegree → ∀ a : E, aeval a P = 0 →
    ∀ [Fintype (AdjoinRoot (Q.map (algebraMap K E)))],
      PrimeBound (mk (Q.map (algebraMap K E))) (X-C a)

end DSWBlock

end

end zRootPlace

section zPrimeDescent

/-! Reduction at a higher-degree prime to the comparison of fixed-line counts and the norm at a single root. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock
open Plane
variable {K : Type} [Field K] [Fintype K] {Q H G B : K[X]} {ψ : K → ℂ}
  {i j d s m : ℕ} {ε δ N : ℝ}

variable {P : K[X]}

lemma BaseChange.prime [Fintype (AdjoinRoot Q)] (hb : BaseChange Q P)
    (hq : Q.Monic) (hp : Irreducible P) (hm : P.Monic) (hc : IsCoprime Q P)
    (hl : LiftedPrime Q P) : PrimeBound (mk Q) P := by
  let : Fact (Irreducible P) := ⟨hp⟩
  let := Plane.fin hp.ne_zero
  have he := residue_card hp.ne_zero
  let a := root P
  have ha : aeval a P = 0 := by rw [show a = root P from rfl,aeval_eq,mk_self]
  let U := Q.map (algebraMap K (AdjoinRoot P))
  let := Plane.fin (hq.map (algebraMap K (AdjoinRoot P))).ne_zero
  have hu : IsCoprime U (X-C a) := away_at_root hc ha
  obtain ⟨_,ρ,_,_,hρ⟩ := hb (AdjoinRoot P) he a ha
  have ht := (hl (AdjoinRoot P) he a ha).frob_rate (irreducible_X_sub_C a) (monic_X_sub_C a)
    (unit_mk hu) Q.natDegree (Fintype.card K) ρ
  apply (untwisted_iff hp hm (unit_mk hc) Q.natDegree).mp
  rw [← root_size_match he a,funext hρ]
  exact ht

def ChangeLaws (K : Type) [Field K] [Fintype K] : Prop :=
  ∀ Q P : K[X], Q.Monic → 1 ≤ Q.natDegree → Irreducible P → P.Monic →
    2 ≤ P.natDegree → IsCoprime Q P → BaseChange Q P

def RationalPlaces : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], Odd (Fintype.card K) →
    ∀ Q : K[X], Q.Monic → 1 ≤ Q.natDegree → ∀ [Fintype (AdjoinRoot Q)],
    ∀ P : K[X], Irreducible P → P.Monic → P.natDegree = 1 → IsCoprime Q P →
      PrimeBound (mk Q) P

lemma ChangeLaws.primes (hb : ChangeLaws K) (ho : Odd (Fintype.card K))
    (hr : RationalPlaces) (hq : Q.Monic) (hd : 1 ≤ Q.natDegree) : AllPrimes Q := by
  intro _ P hp hm hc
  by_cases he : P.natDegree=1
  · exact hr K ho Q hq hd P hp hm he hc
  have hp' := hp.natDegree_pos
  refine BaseChange.prime (hb Q P hq hd hp hm (by omega) hc) hq hp hm hc ?_
  intro E _ _ _ he a ha _
  have ho' : Odd (Fintype.card E) := by rw [he]; exact ho.pow
  exact hr E ho' _ (hq.map (algebraMap K E)) (by rwa [natDegree_map]) _
    (irreducible_X_sub_C a) (monic_X_sub_C _) (natDegree_X_sub_C _) (away_at_root hc ha)

end DSWBlock

end

end zPrimeDescent

section zChangeBridge

/-! Implications for all levels, and the sharper comparison-only criterion for squarefree quadratic levels. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock
open Plane
variable {K : Type} [Field K] [Fintype K] {Q H G B : K[X]} {ψ : K → ℂ}
  {i j d s m : ℕ} {ε δ N : ℝ}

variable {P : K[X]}

def AllInfinite : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], Odd (Fintype.card K) →
    Congruence.InfiniteCounts K

lemma AllInfinite.rational (h : AllInfinite) : RationalPlaces := by
  intro E _ _ ho Q hq hr _ P hp hm hd hc
  exact (h E ho).prime hq hr hp hm hc hd

theorem target_of_change (hψ : Good ψ) (ho : Odd (Fintype.card K))
    (hi : AllInfinite) (hc : ChangeLaws K) : Target ψ :=
  target_of_primes hψ ho (fun _ hm hd => (hi K ho).level hm hd)
    (fun _ hm hd => ChangeLaws.primes hc ho (AllInfinite.rational hi) hm hd)

lemma lifted_quadratic (ho : Odd (Fintype.card K)) (hq : Q.Monic)
    (hr : Q.natDegree=2) (hf : Squarefree Q) (hc : IsCoprime Q P) :
    LiftedPrime Q P := by
  intro E _ _ _ he a ha _
  have ho' : Odd (Fintype.card E) := by rw [he]; exact ho.pow
  have hs : Squarefree (Q.map (algebraMap K E)) :=
    PerfectField.separable_iff_squarefree.mp
      ((separable_map _).mpr (PerfectField.separable_iff_squarefree.mpr hf))
  exact prime_quadratic ho' (hq.map _) (by rwa [natDegree_map]) hs
    (natDegree_X_sub_C _) (irreducible_X_sub_C a) (monic_X_sub_C _) (away_at_root hc ha)

def Compares (Q H : K[X]) : Prop :=
  ∀ P : K[X], P ∣ H → Irreducible P → P.Monic → 2 ≤ P.natDegree → BaseChange Q P

lemma Compares.tame (h : Compares Q H) (ho : Odd (Fintype.card K)) (hq : Q.Monic)
    (hr : Q.natDegree=2) (hf : Squarefree Q) (hc : IsCoprime Q H) :
    TameAt Q H := by
  intro _ P ht hp hm
  have hu : IsCoprime Q P := by
    obtain ⟨A,ha⟩ := ht
    rw [ha] at hc
    exact hc.of_mul_right_left
  by_cases hd : P.natDegree = 1
  · exact prime_quadratic ho hq hr hf hd hp hm hu
  have := hp.natDegree_pos
  exact BaseChange.prime (h P ht hp hm (by omega)) hq hp hm hu
    (lifted_quadratic ho hq hr hf hu)

end DSWBlock

end

end zChangeBridge

section zCoverPrime

/-! A higher-degree Hecke bound follows from the linear-prime bound over the residue field. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Cover
open Plane Congruence Transfer
open OddEulerRemoval (divs)
variable {K : Type} [Field K] [Fintype K] {P Q H f g : K[X]} {θ : K →+* K}
  {s t n m i r k u v b d : ℕ} {D : Arr K} {a : K}

open AdjoinRoot

theorem prime_descent [Fintype (AdjoinRoot Q)]
    (ho : Odd (Fintype.card K)) (hq : Q.Monic)
    (hp : Irreducible P) (hm : P.Monic) (hd : 2 ≤ P.natDegree)
    (hc : IsCoprime Q P) (hl : LiftedPrime Q P) : PrimeBound (mk Q) P := by
  let : Fact (Irreducible P) := ⟨hp⟩
  let := Plane.fin hp.ne_zero
  have he := residue_card hp.ne_zero
  let κ := algebraMap K (AdjoinRoot P)
  let a := root P
  have ha : aeval a P = 0 := by rw [show a = root P from rfl,aeval_eq,mk_self]
  have ha' : (P.map κ).eval a=0 := by rw [eval_map_algebraMap,ha]
  let := Plane.fin (hq.map κ).ne_zero
  apply prime_of_raw (r:=1) hp hm hc
  apply ordinary_raw_rate κ hq hc hp hm ha' he ho hd (by decide)
  rw [← root_size_match he a]
  exact twisted_raw_rate _ _ (hq.map κ) (irreducible_X_sub_C a) (monic_X_sub_C _)
    (away_at_root hc ha) (hl (AdjoinRoot P) he a ha) 1

theorem all_primes (ho : Odd (Fintype.card K)) (hr : RationalPlaces)
    (hq : Q.Monic) (hd : 1 ≤ Q.natDegree) : AllPrimes Q := by
  intro _ P hp hm hc
  by_cases he : P.natDegree=1
  · exact hr K ho Q hq hd P hp hm he hc
  have hp' := hp.natDegree_pos
  refine prime_descent ho hq hp hm (by omega) hc ?_
  intro E _ _ _ he a ha _
  have ho' : Odd (Fintype.card E) := by rw [he]; exact ho.pow
  exact hr E ho' _ (hq.map (algebraMap K E)) (by rwa [natDegree_map]) _
    (irreducible_X_sub_C a) (monic_X_sub_C _) (natDegree_X_sub_C _) (away_at_root hc ha)

theorem quadratic_primes (ho : Odd (Fintype.card K)) (hq : Q.Monic)
    (hr : Q.natDegree=2) (hf : Squarefree Q) : AllPrimes Q := by
  intro _ P hp hm hc
  by_cases hd : P.natDegree = 1
  · exact prime_quadratic ho hq hr hf hd hp hm hc
  have := hp.natDegree_pos
  exact prime_descent ho hq hp hm (by omega) hc (lifted_quadratic ho hq hr hf hc)

end DSWBlock.Cover

end

end zCoverPrime

section zCoverBlock

/-! The short-block conclusion for every quadratic level and unrestricted determinant.
For general levels it suffices to bound scalar returns at the infinite place. -/
noncomputable section
open Polynomial Finset AdjoinRoot CuspWindow
open scoped Classical
namespace DSWBlock
open Plane Transfer
variable {K : Type} [Field K] [Fintype K] {Q H P : K[X]} {ψ : K → ℂ} {ε : ℝ}

theorem block_quadratic (hψ : Good ψ) (ho : Odd (Fintype.card K)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q H : K[X]) (i j d : ℕ), Q.Monic → Q.natDegree=2 →
      H ≠ 0 → IsCoprime Q H → i ≤ 2 → j ≤ 2 → 2 ≤ d →
      i+j+H.natDegree ≤ 2*d → ∀ f : K[X] → ℂ,
      mass ((V K i).erase 0) (block ψ Q H j d f) ≤
        C*(Fintype.card K:ℝ)^(2*(1+ε)*d)*mass (V K j) f := by
  obtain ⟨C,hC,hc⟩ := block_prime hψ ho hε
  obtain ⟨B,_,hb⟩ := block_repeated hψ ho hε
  refine ⟨max C B,lt_max_of_lt_left hC,?_⟩
  intro Q H i j d hm hr hn hu hi hj hd he f
  by_cases hf : Squarefree Q
  · have ht : TameAt Q H := AllPrimes.at_determinant (Cover.quadratic_primes ho hm hr hf) hu
    exact (hc Q H i j d hm (level_gap_two hm hr) hn hu (by omega) (by omega) (by omega)
      he ht f).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity)) (mass_nonneg _ _))
  obtain ⟨a,rfl⟩ := repeated_form hm hr hf
  exact (hb a H i j d hn hu hi hj hd he f).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by positivity)) (mass_nonneg _ _))

theorem descent_ranges (hψ : Good ψ) (ho : Odd (Fintype.card K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (Q H : K[X]) (r i j d : ℕ), Q.Monic → Q.natDegree = r →
      H ≠ 0 → IsCoprime Q H → 1 ≤ i → i ≤ r → j ≤ r → r ≤ d → i+j+H.natDegree ≤ 2*d →
      (Covered ε r i j d ∨ r=2) → ∀ f : K[X] → ℂ,
      mass ((V K i).erase 0) (block ψ Q H j d f) ≤
        A * (Fintype.card K : ℝ)^(2*(1+ε)*d) * mass (V K j) f := by
  obtain ⟨A,hA,ha⟩ := extended_ranges hψ ho hε
  obtain ⟨B,_,hb⟩ := block_quadratic hψ ho hε
  refine ⟨max A B,lt_max_of_lt_left hA,?_⟩
  intro Q H r i j d hQ hr hn hH hi₀ hi hj hd he hc f
  by_cases h : Covered ε r i j d ∨ r=2 ∧ ¬Squarefree Q
  · exact (ha Q H r i j d hQ hr hn hH hi₀ hi hj hd he h f).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity)) (mass_nonneg _ _))
  obtain hr₂ : r=2 := by tauto
  exact (hb Q H i j d hQ (hr.trans hr₂) hn hH (by omega) (by omega) (by omega) he f).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by positivity)) (mass_nonneg _ _))

theorem target_of_infinite (hψ : Good ψ) (ho : Odd (Fintype.card K))
    (hi : AllInfinite) : Target ψ :=
  target_of_primes hψ ho (fun _ hm hd => (hi K ho).level hm hd)
    (fun _ hm hd => Cover.all_primes ho (AllInfinite.rational hi) hm hd)

end DSWBlock

end

end zCoverBlock
