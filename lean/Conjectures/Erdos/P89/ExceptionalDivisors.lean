import Mathlib
import Conjectures.Erdos.P89.InvariantIdeal
import Conjectures.Erdos.P89.RotationBox

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- ExceptionalDivisors -/
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

namespace Counting
variable {P₀ : Finset (Place L₀)} {p₀ : Place L₀}
    {A₀ : Finset (Ideal (𝓞 L₀))} {I J' : Ideal (𝓞 L₀)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Supported (P₀ : Finset (Place L₀)) (I : Ideal (𝓞 L₀)) : Prop :=
  I ≠ 0 ∧ ∀ p : Place L₀, p.asIdeal ∣ I → p ∈ P₀

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Supported.vanish (hi : Supported P₀ I) (hp : p₀ ∉ P₀) :
    ord p₀ I = 0 := multiplicity_eq_zero_of_not_dvd (mt (hi.2 _) hp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Supported.fact (hi : Supported P₀ I) : ∏ p ∈ P₀, p.asIdeal ^ ord p I = I := by
  refine Eq.trans (finprod_eq_prod_of_mulSupport_subset _ ?_).symm
    (Ideal.finprod_heightOneSpectrum_pow_multiplicity hi.1)
  intro p hp
  by_contra hn
  exact hp (by simp only [hi.vanish hn,pow_zero])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Supported.cost (hi : Supported P₀ I) :
    logN I = ∑ p ∈ P₀, (ord p I:ℝ)*log (primeSize p) := by
  have he := congrArg (fun J : Ideal (𝓞 L₀) => (Ideal.absNorm J:ℝ)) hi.fact
  simp only [map_prod,map_pow,Nat.cast_prod,Nat.cast_pow] at he
  rw [logN,← he,log_prod]
  · simp only [log_pow,primeSize]
  exact fun p _ => pow_ne_zero _ (primeSize_pos p).ne'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Supported.restr (hi : Supported P₀ I) (hj : Supported P₀ J')
    (he : ∀ p ∈ P₀, ord p I = ord p J') : I = J' := by
  rw [← hi.fact,← hj.fact]
  exact prod_congr rfl fun p hp => by rw [he p hp]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem euler (h : ∀ I ∈ A₀, Supported P₀ I) (f : Place L₀ → ℕ → ℝ)
    (hf : ∀ p i, 0 ≤ f p i) (g : Place L₀ → ℝ) (hg : ∀ p ∈ P₀,
      ∀ k, ∑ i ∈ range k, f p i ≤ g p) :
    ∑ I ∈ A₀, ∏ p ∈ P₀, f p (ord p I) ≤ ∏ p ∈ P₀, g p := by
  let K := A₀.sup fun I => P₀.sup fun p => ord p I
  let tag (I : Ideal (𝓞 L₀)) (p : P₀) := ord p.val I
  have ht : Set.InjOn tag A₀ := by
    intro I hi J hj e
    exact (h I hi).restr (h J hj) fun p hp => congrFun e ⟨p,hp⟩
  let weight (c : P₀ → ℕ) := ∏ p, f p.val (c p)
  have he : ∑ I ∈ A₀, ∏ p ∈ P₀, f p (ord p I) = ∑ c ∈ A₀.image tag, weight c := by
    rw [sum_image ht]
    exact sum_congr rfl fun I _ => prod_attach P₀ (fun p => f p (ord p I)) |>.symm
  rw [he, ← prod_attach P₀ g]
  have hs : A₀.image tag ⊆ Fintype.piFinset (fun _ : P₀ => range (K+1)) := by
    intro c hc
    obtain ⟨I,hi,rfl⟩ := mem_image.mp hc
    apply Fintype.mem_piFinset.mpr
    intro p
    exact mem_range.mpr (Nat.lt_succ_of_le
      ((Finset.le_sup (f := fun q => ord q I) p.property).trans (Finset.le_sup (f := fun J => P₀.sup fun q => ord q J) hi)))
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => prod_nonneg fun _ _ => hf _ _)).trans ?_
  have hprod := prod_univ_sum (fun _ : P₀ => range (K+1)) (fun p i => f p.val i)
  rw [← hprod]
  exact prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => hf _ _) (fun p _ => hg _ p.property _)

end Counting

end Descent
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

namespace Counting
variable {P₀ : Finset (Place L₀)} {p₀ : Place L₀}
    {A₀ : Finset (Ideal (𝓞 L₀))} {I J' : Ideal (𝓞 L₀)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def debt (a : ℝ) (p : Place L₀) := 1/(exp (a*log (primeSize p))-1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem log_prime (p : Place L₀) : 1/2 ≤ log (primeSize p) :=
  (show 1/2 ≤ log (2:ℝ) by linarith [log_two_gt_d9]).trans
    (log_le_log (by norm_num) (two_le_primeSize p))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem debt_pos (ha : 0 < a) (p : Place L₀) : 0 < debt a p := by
  have hp := Real.log_pos (one_lt_primeSize p)
  exact one_div_pos.mpr (sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos ha hp)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem geo_bound (hz : 0 < Z) (k : ℕ) :
    ∑ j ∈ range k, exp (-Z)^j ≤ exp (1/(exp Z-1)) := by
  have h₁ := sub_pos.mpr (one_lt_exp_iff.mpr hz)
  have h₂ := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hz))
  have h := geom_sum_mul_neg (exp (-Z)) k
  refine le_trans ?_ (add_one_le_exp _)
  apply le_of_mul_le_mul_right _ h₂
  rw [h]
  refine (sub_le_self _ (by positivity)).trans_eq ?_
  rw [exp_neg]
  have he := exp_pos Z
  field_simp
  <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem harmonic_bound (hs : ∀ I ∈ A₀, Supported P₀ I) (ha : 0 < a) :
    ∑ I ∈ A₀, exp (-a*logN I) ≤ exp (∑ p ∈ P₀, debt a p) := by
  let f (p : Place L₀) (j : ℕ) := exp (-(a*log (primeSize p))) ^ j
  have hg : ∀ p ∈ P₀, ∀ k, ∑ i ∈ range k, f p i ≤ exp (debt a p) :=
    fun p _ k => geo_bound (mul_pos ha (Real.log_pos (one_lt_primeSize p))) k
  rw [exp_sum]
  refine le_trans ?_ (euler hs f (fun _ _ => pow_nonneg (exp_pos _).le _) _ hg)
  refine sum_le_sum fun I hI => le_of_eq ?_
  rw [(hs I hI).cost,Finset.mul_sum,exp_sum]
  exact prod_congr rfl fun p _ => by unfold f; rw [← exp_nat_mul]; congr 1; ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem total_bound (hs : ∀ I ∈ A₀, Supported P₀ I) (ha : 0 < a)
    (hx : ∀ I ∈ A₀, logN I ≤ X) :
    (A₀.card:ℝ) ≤ exp (a*X + ∑ p ∈ P₀, debt a p) := by
  rw [exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_bound hs ha) (exp_pos _).le)
  rw [Finset.mul_sum]
  calc
    _ = ∑ _ ∈ A₀, (1:ℝ) := by simp
    _ ≤ _ := sum_le_sum fun I hi => by
      rw [← exp_add]
      exact one_le_exp (by linarith only [mul_le_mul_of_nonneg_left (hx I hi) ha.le])

end Counting

end Descent
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

namespace Counting
variable {P₀ : Finset (Place L₀)} {p₀ : Place L₀}
    {A₀ : Finset (Ideal (𝓞 L₀))} {I J' : Ideal (𝓞 L₀)}

open Erdos89.FinitePlace

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem small_rational (h : ∀ p ∈ P₀, (prime p:ℝ) ≤ X) (hx : 0 ≤ X) :
    (P₀.card:ℝ) ≤ (X+2)*deg L₀ := by
  have ht := (Levels.multiplicity P₀).count (range (⌈X⌉₊+1))
  have he : P₀.filter (fun p => prime p ∈ range (⌈X⌉₊+1)) = P₀ :=
    filter_true_of_mem fun p hp => mem_range.mpr (Nat.lt_succ_of_le
      (Nat.cast_le (α := ℝ) |>.mp ((h _ hp).trans (Nat.le_ceil X))))
  rw [he,card_range,Nat.cast_add,Nat.cast_one] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (by linarith [Nat.ceil_lt_add_one hx])
    (deg_pos L₀).le)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem interval_prime (h : ∀ p ∈ P₀, Y ≤ log (prime p) ∧ log (prime p) ≤ 2*Y)
    (hy : 0 ≤ Y) : ∑ p ∈ P₀, (prime p:ℝ)⁻¹ ≤ 4*deg L₀ := by
  refine (Levels.multiplicity P₀).weight (deg_pos L₀).le (one_le_exp hy)
    (fun p _ => natPrime p) fun p hp => ?_
  have h0 : (0:ℝ) < prime p := by exact_mod_cast (natPrime p).pos
  rw [sq,← exp_add,← two_mul]
  exact ⟨(le_log_iff_exp_le h0).mp (h p hp).1,(log_le_iff_le_exp h0).mp (h p hp).2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem split_prime (n : ℕ) (h : ∀ p ∈ P₀, log (prime p) ≤ (1/2)*2^n) :
    ∑ p ∈ P₀, (prime p:ℝ)⁻¹ ≤ n*(4*deg L₀) := by
  induction n generalizing P₀ with
  | zero =>
    have he : P₀ = ∅ := eq_empty_of_forall_notMem (fun p hp => by
      have ht := log_le_log (show (0:ℝ) < 2 by norm_num)
        (show (2:ℝ) ≤ prime p by exact_mod_cast (natPrime p).two_le)
      linarith [h p hp,log_two_gt_d9])
    simp [he]
  | succ n ih =>
    rw [← sum_filter_add_sum_filter_not P₀ (fun p => log (prime p) ≤ (1/2)*2^n),
      Nat.cast_succ,add_mul,one_mul]
    refine add_le_add (ih (fun p hp => (mem_filter.mp hp).2))
      (interval_prime (Y := (1/2)*2^n) ?_ (by positivity))
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    refine ⟨(lt_of_not_ge he).le,?_⟩
    rw [pow_succ] at h
    linarith [h p hp]

end Counting

end Descent
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

namespace Counting
variable {P₀ : Finset (Place L₀)} {p₀ : Place L₀}
    {A₀ : Finset (Ideal (𝓞 L₀))} {I J' : Ideal (𝓞 L₀)}

open Erdos89.FinitePlace

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem prime_sum (hx : 0 ≤ X) (h : ∀ p ∈ P₀, log (prime p) ≤ X) :
    ∑ p ∈ P₀, (prime p:ℝ)⁻¹ ≤ (12+8*log (X+1))*deg L₀ := by
  have hl : 0 ≤ log (X+1) := log_nonneg (by linarith)
  let n := ⌈2*(1+log (X+1))⌉₊
  have hn : 2*(1+log (X+1)) ≤ n := Nat.le_ceil _
  have hn' : (n:ℝ) ≤ 2*(1+log (X+1))+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have he : X ≤ 1/2*2^n := by
    have ht : log 2 + log (X+1) ≤ n * log 2 := by
      nlinarith [log_two_gt_d9,log_two_lt_d9]
    apply_fun Real.exp at ht using exp_monotone
    rw [exp_add,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2),exp_log (by positivity)] at ht
    linarith only [ht]
  refine (split_prime n (fun p hp => (h p hp).trans he)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (deg_pos _).le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rat_pos (p : Place L₀) : (0:ℝ) < prime p := by exact_mod_cast (natPrime p).pos

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rat_size (p : Place L₀) : (prime p:ℝ) ≤ primeSize p :=
  Nat.cast_le.mpr (Levels.prime_le_norm p)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem debt_one (p : Place L₀) : debt 1 p ≤ 2*(prime p:ℝ)⁻¹ := by
  rw [debt,one_mul,exp_log (primeSize_pos _),← div_eq_mul_inv,div_le_div_iff₀
    (sub_pos.mpr (one_lt_primeSize _)) (rat_pos p)]
  linarith only [rat_size p,two_le_primeSize p]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def bonus (K : Type) [Field K] [NumberField K] (X : ℝ) := (24+16*log (X+1))*deg K

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ideal_count (hx : 0 ≤ X) (h : ∀ I ∈ A₀, I ≠ 0 ∧ logN I ≤ X) :
    (A₀.card:ℝ) ≤ exp (X + bonus L₀ X) := by
  let B₀ := places L₀ (exp X)
  have hs (I) (hi : I ∈ A₀) : Supported B₀ I := by
    obtain ⟨hne,ht⟩ := h I hi
    refine ⟨hne,fun p hp => mem_places.mpr ?_⟩
    rw [← log_le_iff_le_exp (primeSize_pos _)]
    exact (log_le_log (primeSize_pos p) (Nat.cast_le.mpr (Nat.le_of_dvd
      (Nat.pos_of_ne_zero (norm_nonzero hne)) (map_dvd Ideal.absNorm hp)))).trans ht
  refine (total_bound hs one_pos (fun I hi => (h I hi).2)).trans (exp_le_exp.mpr ?_)
  rw [one_mul]
  apply add_le_add_right
  have ht := prime_sum (P₀ := B₀) hx (fun p hp =>
    (log_le_iff_le_exp (rat_pos p)).mpr ((rat_size p).trans (mem_places.mp hp)))
  refine (sum_le_sum (s := B₀) (fun p _ => debt_one p)).trans ?_
  rw [← Finset.mul_sum,bonus]
  linarith only [ht]

end Counting

end Descent
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

namespace Counting
variable {P₀ : Finset (Place L₀)} {p₀ : Place L₀}
    {A₀ : Finset (Ideal (𝓞 L₀))} {I J' : Ideal (𝓞 L₀)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def overhead (K : Type) [Field K] [NumberField K] := 128*(exp 8192 + 2)*deg K

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem debt_const (p : Place L₀) : debt (1/64) p ≤ 128 := by
  have ht : 1/128 ≤ exp (1/64*log (primeSize p))-1 := by
    linarith only [log_prime p,add_one_le_exp (1/64*log (primeSize p))]
  rw [debt,div_le_iff₀ (by linarith only [ht] : 0 < exp (1/64*log (primeSize p))-1)]
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem divisor_cost (P₀ : Finset (Place L₀)) :
    ∑ p ∈ P₀, debt (1/64) p ≤ overhead L₀ + (∑ p ∈ P₀, log (primeSize p))/64 := by
  let f (p : Place L₀) := log (primeSize p) ≤ 8192
  rw [← sum_filter_add_sum_filter_not P₀ f (debt (1/64))]
  refine add_le_add ?_ ?_
  · refine (sum_le_sum fun p _ => debt_const p).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have ht := small_rational (P₀ := P₀.filter f)
      (fun p hp => (rat_size p).trans
        ((log_le_iff_le_exp (primeSize_pos p)).mp (mem_filter.mp hp).2))
      (exp_pos 8192).le
    rw [overhead, mul_assoc,mul_comm _ (128:ℝ)]
    exact mul_le_mul_of_nonneg_left ht (by norm_num)
  rw [Finset.sum_div]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun p => ¬ f p) P₀)
    (fun p _ _ => by linarith [log_prime p]))
  refine sum_le_sum fun p hp => ?_
  have ht : 8192 < log (primeSize p) := lt_of_not_ge (mem_filter.mp hp).2
  linarith only [ht,debt_const p]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem divisor_bound (hi : I ≠ 0) (h : ∀ J ∈ A₀, J ∣ I) :
    (A₀.card:ℝ) ≤ exp (logN I/32 + overhead L₀) := by
  let J₀ : NZ L₀ := ⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr hi⟩
  have hs (J) (hj : J ∈ A₀) : Supported (large J₀ 0) J :=
    ⟨ne_zero_of_dvd_ne_zero hi (h J hj),fun p hp => mem_large.mpr
      ⟨Real.log_pos (one_lt_primeSize p),dvd_trans hp (h J hj)⟩⟩
  have hb (J) (hj : J ∈ A₀) : logN J ≤ logN I :=
    log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (norm_nonzero (hs J hj).1))
      (sizeI_of_dvd (J := J₀) (h J hj))
  refine (total_bound hs (show (0:ℝ) < 1/64 by norm_num) hb).trans (exp_le_exp.mpr ?_)
  have ht := sum_log_primes_dvd J₀ (large J₀ 0)
  rw [filter_true_of_mem (fun p hp => (mem_large.mp hp).2)] at ht
  change _ ≤ logN I at ht
  linarith only [ht,divisor_cost (large J₀ 0)]

end Counting

end Descent
end Erdos89.Rotation

end
end


/- CountRotations -/
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

open Counting
variable {A₀ : Ideal (Lower F)} {B₀ C₀ : Ideal (𝓞 F.K)} {w₀ : 𝓞 F.K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem nonreal_deg (F : StableField) : (1:ℝ) ≤ F.degree := by exact_mod_cast F.degree_pos

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem drift_le {t : ℝ} (hz : v₀ ≠ 0) (h : ∀ σ, drift σ v₀ ≤ t) : 0 ≤ t := by
  have hh := sum_le_sum (s := univ) (fun σ _ => h σ)
  rw [drift_sum hz,sum_const,nsmul_eq_mul,card_univ,Embeddings.card,← StableField.degree] at hh
  exact nonneg_of_mul_nonneg_right hh (by linarith [nonreal_deg F])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem drift_lower (hz : v₀ ≠ 0) (h : ∀ σ, drift σ v₀ ≤ T) (σ : F.K →+* ℂ) :
    -(F.degree*T) ≤ drift σ v₀ := by
  have ht := drift_le hz h
  have he := sum_le_sum (s := univ.erase σ) (fun τ _ => h τ)
  rw [sum_const,nsmul_eq_mul] at he
  have hc : ((univ.erase σ).card:ℝ) ≤ F.degree := by
    exact_mod_cast (card_le_card (erase_subset σ univ)).trans_eq
      (by rw [card_univ,Embeddings.card]; rfl)
  have hs := sum_erase_add univ (fun τ => drift τ v₀) (mem_univ σ)
  rw [drift_sum hz] at hs
  linarith only [hs,he,mul_le_mul_of_nonneg_right hc ht]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem eval_ne (hv : v₀ ≠ 0) : F.evalC v₀ ≠ 0 :=
  fun h => hv (F.evalC_injective (h.trans (map_zero _).symm))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Spins.inj (hv : v₀ ≠ 0) (h : Spins v₀ u) (h' : Spins v₀ v) : u = v :=
  mul_right_cancel₀ (eval_ne (flip_ne hv)) (h.symm.trans h')

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Spins.raw (h : Spins v₀ u) (hu : u ∈ F.K) :
    (v₀:F.K) = pick F u * (F.flip v₀:F.K) := by
  apply F.K.subtype.injective
  change F.evalC v₀ = _
  rw [map_mul]
  exact h.trans (by rw [show F.K.subtype (pick F u) = u from pick_spec hu]; rfl)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Spins.log_mag (h : Spins v₀ u) (hv : v₀ ≠ 0) (hu : u ∈ F.K) (σ : F.K →+* ℂ) :
    ell σ v₀ = logs F u σ + ell σ (F.flip v₀) := by
  have hn : u ≠ 0 := by
    intro he
    exact eval_ne hv (h.trans (by rw [he,zero_mul]))
  change log ‖σ (v₀:F.K)‖ = _
  rw [h.raw hu,map_mul,norm_mul,log_mul
    (norm_ne_zero_iff.mpr ((map_ne_zero σ).mpr (pick_ne hu hn))) (show ‖σ (F.flip v₀:F.K)‖ ≠ 0 from (ell_pos σ (flip_ne hv)).ne')]
  rfl

end Descent
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

open Counting
variable {A₀ : Ideal (Lower F)} {B₀ C₀ : Ideal (𝓞 F.K)} {w₀ : 𝓞 F.K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Partial (B₀ : Ideal (𝓞 F.K)) (X b : ℝ) (u : ℂ) : Prop :=
  u ∈ F.K ∧ ∃ (z : 𝓞 F.K) (C₀ : Ideal (𝓞 F.K)),
    z ≠ 0 ∧ Spins z u ∧ principal z = overlap z * (B₀*C₀) ∧ X-b ≤ logN C₀ ∧ logN C₀ ≤ X

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def ambient (B₀ : Ideal (𝓞 F.K)) (A₀ : Ideal (Lower F)) (J : Ideal (𝓞 F.K)) :=
  B₀ * above A₀ * pad J

structure Reduced (I : Ideal (𝓞 F.K)) (X b : ℝ) (u : ℂ) (w : 𝓞 F.K) : Prop where
  nz : w ≠ 0
  spin : Spins w u
  field : u ∈ F.K
  mem : w ∈ I
  ne : I ≠ 0
  upper : logN (principal w) ≤ logN I + X
  lower : logN I + X - b ≤ logN (principal w)
  bound : ∀ σ, drift σ w ≤ loss F

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Partial.reduce (hp : Partial B₀ X b u) (h : Nonreal F) :
    ∃ (J : Ideal (𝓞 F.K)) (A₀ : Ideal (Lower F)) (w : 𝓞 F.K),
      J ∣ exceptional F ∧ (A₀ ≠ 0 ∧ logN A₀ ≤ loss F / 2) ∧
        Reduced (ambient B₀ A₀ J) X b u w := by
  obtain ⟨hu,z,C,hz,hs,he,hlo,hhi⟩ := hp
  obtain ⟨J,hJ,A,w,hw⟩ : ∃ J, J ∣ exceptional F ∧ ∃ A : Ideal (Lower F), ∃ w : 𝓞 F.K,
      A ≠ 0 ∧ w ≠ 0 ∧ Spins w u ∧ principal w = B₀*C * above A * pad J ∧
      ∀ σ, drift σ w + 2*logN A ≤ loss F := by
    obtain ⟨J,A,w,hJ,hw⟩ := down h hz hs he
    exact ⟨J,hJ,A,w,hw⟩
  obtain ⟨ha,hw,ht,hwI,hb⟩ := hw
  have hl := drift_le (t := loss F - 2*logN A) hw (fun σ => le_sub_iff_add_le.mpr (hb σ))
  have heq : principal w = ambient B₀ A J*C := by rw [hwI,ambient]; ac_rfl
  have hh : ambient B₀ A J*C ≠ 0 := heq ▸ principal_ne.mpr hw
  have hi := left_ne_zero_of_mul hh
  have hn : logN (principal w) = logN (ambient B₀ A J) + logN C := by
    rw [heq,logN_mul hi (right_ne_zero_of_mul hh)]
  exact ⟨J,A,w,hJ,⟨ha,by linarith⟩,hw,ht,hu,Ideal.dvd_span_singleton.mp ⟨C,heq⟩,hi,
    by linarith,by linarith,fun σ => by linarith [hb σ,logN_nonneg ha]⟩

end Descent
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

open Counting
variable {A₀ : Ideal (Lower F)} {B₀ C₀ : Ideal (𝓞 F.K)} {w₀ : 𝓞 F.K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def kinds (v : 𝓞 F.K) (σ : F.K →+* ℂ) := ⌊drift σ v⌋

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Reduced.near (h : Reduced B₀ X b u v₀) (h' : Reduced B₀ X b v w₀)
    (hk : kinds v₀ = kinds w₀) (hl : logs F u σ ≤ logs F v σ + b) (hb : 0 ≤ b) :
    ell σ v₀ ≤ ell σ w₀ + (1+2*b) := by
  have hf : ⌊drift σ v₀⌋ = ⌊drift σ w₀⌋ := congrFun hk σ
  have he := Int.lt_floor_add_one (drift σ v₀)
  rw [hf] at he
  have hd : drift σ v₀ ≤ drift σ w₀ + 1 := by linarith [Int.floor_le (drift σ w₀)]
  unfold drift at hd
  have hn := nonreal_deg F
  apply le_of_mul_le_mul_right _ (by linarith : 0 < (F.degree:ℝ))
  linarith only [hd,hb, h.upper, h'.lower, hn,mul_le_mul_of_nonneg_right hn hb,
    congrArg (· * (F.degree:ℝ)) (h.spin.log_mag h.nz h.field σ),
    congrArg (· * (F.degree:ℝ)) (h'.spin.log_mag h'.nz h'.field σ),
    mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) F.degree)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def expense (F : StableField) (b : ℝ) := F.degree^2 + (3+2*b)*F.degree

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem slice {w : ℂ → 𝓞 F.K} (hb : 0 ≤ b) (hx : F.degree*delta F.K/2 ≤ X)
    (h : ∀ u ∈ U, Reduced B₀ X b u (w u))
    (hk : ∀ u ∈ U, ∀ v ∈ U, kinds (w u) = kinds (w v))
    (hl : ∀ u ∈ U, ∀ v ∈ U, ∀ σ, logs F u σ ≤ logs F v σ + b) :
    (U.card:ℝ) ≤ exp (X + expense F b - delta F.K/2) := by
  rcases U.eq_empty_or_nonempty with rfl|⟨v,hv⟩
  · simp; positivity
  have hi : Set.InjOn w U := by
    intro x hx y hy he
    exact (h x hx).spin.inj (h x hx).nz (he.symm ▸ (h y hy).spin)
  let f (σ : F.K →+* ℂ) := ell σ (w v)+(1+2*b)
  have hs : Packing.Contained B₀ (U.image w) f := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    exact ⟨(h u hu).mem,fun σ => (log_le_iff_le_exp (ell_pos σ (h u hu).nz)).mp
      ((h u hu).near (h v hv) (hk _ hu _ hv) (hl _ hu _ hv σ) hb)⟩
  have he : ∑ σ, f σ ≤ logN B₀ + (X + F.degree*(1+2*b)) := by
    unfold f
    rw [sum_add_distrib,ell_sum (h v hv).nz,sum_const,nsmul_eq_mul,
      card_univ,Embeddings.card,← StableField.degree]
    linarith [(h v hv).upper]
  have ho := Packing.box_bound (h v hv).ne hs he (by
    change (F.degree:ℝ)*delta F.K/2 ≤ _
    exact hx.trans (le_add_of_nonneg_right (by positivity)))
  rw [card_image_of_injOn hi] at ho
  exact ho.trans_eq (by unfold deg expense StableField.degree; congr 1; ring)

end Descent
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

open Counting
variable {A₀ : Ideal (Lower F)} {B₀ C₀ : Ideal (𝓞 F.K)} {w₀ : 𝓞 F.K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def tagCost (F : StableField) := F.degree * (4 + 2*F.degree + log (delta F.K+1))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem tag_base (h : Nonreal F) :
    (2:ℝ)*⌈F.degree*loss F + 1⌉₊+1 ≤ exp (4 + 2*F.degree + log (delta F.K+1)) := by
  obtain ⟨hl,hu⟩ := loss_bounds h
  have hd := nonreal_deg F
  have hh : 0 ≤ delta F.K := PrimeMass.discr_log_nonneg _
  have ht := Nat.ceil_lt_add_one (by positivity : 0 ≤ F.degree*loss F + 1)
  have he : (16:ℝ) ≤ exp 4 := by
    have hf := pow_le_pow_left₀ (by norm_num)
      (show (2:ℝ) ≤ exp 1 by linarith [add_one_le_exp 1]) 4
    rw [← exp_nat_mul] at hf
    norm_num at hf
    exact hf
  have hf : (F.degree:ℝ) ≤ exp F.degree := by linarith [add_one_le_exp (F.degree:ℝ)]
  rw [exp_add,exp_log (by positivity),exp_add,two_mul (F.degree:ℝ),exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul he (mul_self_le_mul_self (by positivity) hf) (by positivity) (exp_pos _).le)
    (by positivity))
  have h1 : (1:ℝ) ≤ F.degree*F.degree := one_le_mul_of_one_le_of_one_le hd hd
  linarith only [ht,h1,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) F.degree),
    mul_le_mul_of_nonneg_right hd (show 0 ≤ (F.degree:ℝ)*delta F.K by positivity),
    mul_nonneg (show 0 ≤ (F.degree:ℝ) by positivity) hh]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem tags {w : ℂ → 𝓞 F.K} (h : Nonreal F) (hw : ∀ u ∈ U,
    w u ≠ 0 ∧ ∀ σ, drift σ (w u) ≤ loss F) :
    ((U.image (fun u => kinds (w u))).card:ℝ) ≤ exp (tagCost F) := by
  let N := ⌈F.degree*loss F + 1⌉₊
  let I := Fintype.piFinset (fun _ : F.K →+* ℂ => interval N)
  have hi : U.image (fun u => kinds (w u)) ⊆ I := by
    intro f hf
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hf
    apply Fintype.mem_piFinset.mpr
    intro σ
    obtain ⟨hne,hd⟩ := hw u hu
    apply interval_of_abs
    rw [kinds,abs_le]
    exact ⟨by linarith [drift_lower hne hd σ,Int.lt_floor_add_one (drift σ (w u))],
      by linarith [Int.floor_le (drift σ (w u)),hd σ,
        mul_le_mul_of_nonneg_right (nonreal_deg F) (loss_bounds h).1]⟩
  refine (Nat.cast_le.mpr (card_le_card hi)).trans ?_
  unfold I
  rw [Fintype.card_piFinset,prod_const,card_univ,Embeddings.card,
    ← StableField.degree, interval_count,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_one,tagCost,exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (tag_base h) _

end Descent
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

open Counting
variable {A₀ : Ideal (Lower F)} {B₀ C₀ : Ideal (𝓞 F.K)} {w₀ : 𝓞 F.K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem exc_le (h : Nonreal F) : logN (exceptional F) ≤ delta F.K := by
  have he : delta F.K = logN (exceptional F) + 2*delta (base F) := by
    apply exp_injective
    rw [exp_delta,exp_add,exp_logN (exceptional_ne F),two_mul,exp_add,exp_delta,← sq]
    simpa [exceptional] using congrArg (Nat.cast (R := ℝ)) (disc h)
  rw [he]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (PrimeMass.discr_log_nonneg _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def charge (F : StableField) (b : ℝ) :=
  overhead F.K + bonus (base F) (loss F/2) + tagCost F + expense F b + F.degree

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rotation_card (h : Nonreal F) (hb : 0 ≤ b) (hx : F.degree*delta F.K/2 ≤ X)
    (hp : ∀ u ∈ U, Partial B₀ X b u)
    (hl : ∀ u ∈ U, ∀ v ∈ U, ∀ σ, logs F u σ ≤ logs F v σ + b) :
    (U.card:ℝ) ≤ exp (X - delta F.K/5 + charge F b) := by
  choose! J A w hw using fun u hu => (hp u hu).reduce h
  have ht := tags (w := w) (U := U) h
    (fun u hu => ⟨(hw u hu).2.2.nz,(hw u hu).2.2.bound⟩)
  have hj : ((U.image J).card:ℝ) ≤ exp (delta F.K/32 + overhead F.K) := by
    refine le_trans (divisor_bound (exceptional_ne F) ?_) (exp_le_exp.mpr ?_)
    · intro j hj
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
      exact (hw u hu).1
    linarith [exc_le h]
  have ha : ((U.image A).card:ℝ) ≤ exp (loss F/2 + bonus (base F) (loss F/2)) := by
    refine ideal_count (div_nonneg (loss_bounds h).1 (by norm_num)) ?_
    intro a ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    exact (hw u hu).2.1
  refine le_trans ?_ (show exp (delta F.K/32 + overhead F.K) *
    (exp (loss F/2 + bonus (base F) (loss F/2)) *
      (exp (tagCost F) * exp (X + expense F b - delta F.K/2))) ≤ _ from ?_)
  · refine Spatial.count_by (f := J) (fun u hu => mem_image_of_mem J hu) hj (by positivity) ?_
    intro T hT he
    refine Spatial.count_by (f := A) (fun u hu => mem_image_of_mem A (hT hu)) ha (by positivity) ?_
    intro S hS hj
    refine Spatial.count_by (f := fun u => kinds (w u))
      (fun u hu => mem_image_of_mem (fun u => kinds (w u)) (hT (hS hu))) ht (exp_pos _).le ?_
    intro V hV hk
    rcases V.eq_empty_or_nonempty with rfl|⟨v,hv⟩
    · simp; positivity
    refine slice (w := w) (B₀ := ambient B₀ (A v) (J v)) hb hx ?_ hk
      (fun x hx y hy => hl _ (hT (hS (hV hx))) _ (hT (hS (hV hy))))
    intro x hx
    rw [he _ (hS (hV hv)) _ (hS (hV hx)),hj _ (hV hv) _ (hV hx)]
    exact (hw _ (hT (hS (hV hx)))).2.2
  simp only [← exp_add,exp_le_exp,charge]
  linarith only [(loss_bounds h).2,show 0 ≤ delta F.K from PrimeMass.discr_log_nonneg _,
    show 0 ≤ deg F.K from (deg_pos _).le]

end Descent
end Erdos89.Rotation

end
end


/- OverlapFree -/
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

open Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {T₀ S₀ W₀ : Finset (Place F.K)}
    {B₀ C₀ : Ideal (𝓞 F.K)} {w₀ : 𝓞 F.K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem mul_conjugate (hu : ‖u‖ = 1) : u * conj u = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]
  simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem nonfix (h : Nonreal F) : ∃ z ∈ F.K, z ≠ conj z := by
  by_contra! hf
  exact h (AlgEquiv.ext fun z => Subtype.ext (hf z z.property).symm)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem hilbert (h : Nonreal F) (hu : u ∈ F.K) (hn : ‖u‖ = 1) :
    ∃ z ∈ F.K, z ≠ 0 ∧ z = u * conj z := by
  by_cases he : u = -1
  · obtain ⟨z,hz,hz'⟩ := nonfix h
    refine ⟨z - conj z,F.K.sub_mem hz (F.stable _ hz),sub_ne_zero.mpr hz',?_⟩
    rw [he,map_sub,Complex.conj_conj]
    ring
  refine ⟨u+1,F.K.add_mem hu F.K.one_mem,fun hz => he (eq_neg_of_add_eq_zero_left hz),?_⟩
  rw [map_add,map_one,mul_add,mul_conjugate hn,mul_one,add_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem integer_pair (h : z ∈ F.K) :
    ∃ x y : 𝓞 F.K, y ≠ 0 ∧ F.evalC x = z * F.evalC y := by
  obtain ⟨x,y,hy,he⟩ := IsFractionRing.div_surjective (𝓞 F.K) (pick F z)
  have hn := mem_nonZeroDivisors_iff_ne_zero.mp hy
  refine ⟨x,y,hn,?_⟩
  have hh : F.evalC x / F.evalC y = z := by
    change F.K.subtype ((x:F.K)/(y:F.K)) = _
    rw [show (x:F.K)/(y:F.K) = pick F z from he]
    exact pick_spec h
  exact (div_eq_iff (eval_ne hn)).mp hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem spin_exists (h : Nonreal F) (hu : u ∈ F.K) (hn : ‖u‖ = 1) :
    ∃ z : 𝓞 F.K, z ≠ 0 ∧ Spins z u := by
  obtain ⟨z,hz,hz',he⟩ := hilbert h hu hn
  obtain ⟨x,y,hy,hxy⟩ := integer_pair hz
  have hx : x ≠ 0 := by
    rintro rfl
    exact (mul_ne_zero hz' (eval_ne hy)) (hxy.symm.trans (map_zero _))
  refine ⟨x * F.flip y,mul_ne_zero hx (flip_ne hy),?_⟩
  rw [Spins,map_mul F.flip,F.flip_inv,map_mul,map_mul,StableField.eval_flip,
    StableField.eval_flip,hxy,map_mul]
  calc
    _ = u * conj z * F.evalC y * conj (F.evalC y) := by rw [← he]
    _ = _ := by ring

end Descent
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

open Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {T₀ S₀ W₀ : Finset (Place F.K)}
    {B₀ C₀ : Ideal (𝓞 F.K)} {w₀ : 𝓞 F.K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def step (F : StableField) (u : ℂ) (p : Place F.K) : ℤ := -(rates F u p).log
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def plus (F : StableField) (u : ℂ) (p : Place F.K) : ℕ := (step F u p).toNat

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem step_iff (hu : u ∈ F.K) (hv : v ∈ F.K) (hu' : u ≠ 0) (hv' : v ≠ 0) :
    step F u p₀ = step F v p₀ ↔ rates F u p₀ = rates F v p₀ := by
  rw [step,step,neg_inj]
  exact ⟨fun he => by rw [← WithZero.exp_log (rates_ne hu hu' p₀),he,WithZero.exp_log
    (rates_ne hv hv' p₀)],fun he => by rw [he]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem step_mul (hu : u ∈ F.K) (hv : v ∈ F.K) (hu' : u ≠ 0) (hv' : v ≠ 0) (p : Place F.K) :
    step F (u*v) p = step F u p + step F v p := by
  have he : rates F (u*v) p = rates F u p * rates F v p := by
    rw [rates,pick_mul hu hv,map_mul]; rfl
  rw [step,step,step,he,WithZero.log_mul (rates_ne hu hu' p) (rates_ne hv hv' p),neg_add]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem log_mul_coord (hu : u ∈ F.K) (hv : v ∈ F.K) (hu' : u ≠ 0) (hv' : v ≠ 0)
    (σ : F.K →+* ℂ) : logs F (u*v) σ = logs F u σ + logs F v σ := by
  rw [logs,pick_mul hu hv,map_mul,norm_mul,log_mul (norm_ne_zero_iff.mpr
    ((map_ne_zero σ).mpr (pick_ne hu hu'))) (norm_ne_zero_iff.mpr
    ((map_ne_zero σ).mpr (pick_ne hv hv')))]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem step_eval (hz : v₀ ≠ 0) (p : Place F.K) :
    step F (F.evalC v₀) p = (ord p (principal v₀):ℤ) := by
  have he : pick F (F.evalC v₀) = (v₀:F.K) :=
    Subtype.ext (pick_spec (show F.evalC v₀ ∈ F.K from (v₀:F.K).property))
  unfold step rates
  rw [he]
  change -(p.valuation F.K (algebraMap (𝓞 F.K) F.K v₀)).log = _
  rw [p.valuation_of_algebraMap,p.intValuation_eq_exp_neg_multiplicity hz,
    WithZero.log_exp,neg_neg]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem step_eq (hu : u ∈ F.K) (hu' : u ≠ 0) (hx : v₀ ≠ 0)
    (he : F.evalC w₀ = u * F.evalC v₀) (p : Place F.K) :
    step F u p = (ord p (principal w₀):ℤ) - ord p (principal v₀) := by
  have hw : w₀ ≠ 0 := by
    intro h
    exact (mul_ne_zero hu' (eval_ne hx)) (he.symm.trans (by rw [h,map_zero]))
  rw [← step_eval hw,he,step_mul hu (show F.evalC v₀ ∈ F.K from (v₀:F.K).property) hu' (eval_ne hx),step_eval hx,add_sub_cancel_right]

end Descent
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

open Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {T₀ S₀ W₀ : Finset (Place F.K)}
    {B₀ C₀ : Ideal (𝓞 F.K)} {w₀ : 𝓞 F.K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ord_flip (hz : v₀ ≠ 0) (p : Place F.K) :
    ord p (principal (F.flip v₀)) = ord (F.mirror.act p) (principal v₀) := by
  have ht := ord_span_map F.flip (mapped F.flip p) hz
  rw [mapped_twice F.flip_inv] at ht
  exact ht

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem spin_eq (hu : u ∈ F.K) (hn : ‖u‖ = 1) (hz : v₀ ≠ 0) (he : Spins v₀ u)
    (p : Place F.K) :
    step F u p = (ord p (principal v₀):ℤ) - ord (F.mirror.act p) (principal v₀) := by
  rw [step_eq hu (nz_of_unit hn) (flip_ne hz) he p,ord_flip hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem reverse_order (h : Nonreal F) (hu : u ∈ F.K) (hn : ‖u‖ = 1)
    (p : Place F.K) : step F u (F.mirror.act p) = -step F u p := by
  obtain ⟨z,hz,he⟩ := spin_exists h hu hn
  rw [spin_eq hu hn hz he,spin_eq hu hn hz he,F.mirror.inv]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem step_plus (h : Nonreal F) (hu : u ∈ F.K) (hn : ‖u‖ = 1)
    (p : Place F.K) :
    step F u p = (plus F u p:ℤ) - plus F u (F.mirror.act p) := by
  unfold plus
  rw [reverse_order h hu hn]
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ord_overlap (hz : v₀ ≠ 0) (p : Place F.K) :
    ord p (overlap v₀) =
      min (ord p (principal v₀)) (ord (F.mirror.act p) (principal v₀)) := by
  rw [← ord_flip hz]
  have he (m : ℕ) : m ≤ ord p (overlap v₀) ↔
      m ≤ min (ord p (principal v₀)) (ord p (principal (F.flip v₀))) := by
    rw [ord_ge _ (overlap_ne hz),le_min_iff,ord_ge _ (principal_ne.mpr hz),
      ord_ge _ (principal_ne.mpr (flip_ne hz)),Ideal.dvd_iff_le,overlap,sup_le_iff,
      Ideal.dvd_iff_le,Ideal.dvd_iff_le]
  exact le_antisymm ((he _).mp le_rfl) ((he _).mpr le_rfl)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem numerator_ideal (h : Nonreal F) (hu : u ∈ F.K) (hn : ‖u‖ = 1) :
    ∃ (z : 𝓞 F.K) (I : Ideal (𝓞 F.K)), z ≠ 0 ∧ Spins z u ∧
      principal z = overlap z * I ∧ I ≠ 0 ∧ ∀ p, ord p I = plus F u p := by
  obtain ⟨z,hz,he⟩ := spin_exists h hu hn
  have hd : overlap z ∣ principal z := Ideal.dvd_iff_le.mpr le_sup_left
  obtain ⟨I,hI⟩ := hd
  have hi := right_ne_zero_of_mul (hI ▸ principal_ne.mpr hz : overlap z*I ≠ 0)
  refine ⟨z,I,hz,he,hI,hi,fun p => ?_⟩
  have ht := congrArg (ord p) hI
  rw [ord_mul p (overlap_ne hz) hi,ord_overlap hz] at ht
  rw [plus,spin_eq hu hn hz he]
  omega

end Descent
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

open Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {T₀ S₀ W₀ : Finset (Place F.K)}
    {B₀ C₀ : Ideal (𝓞 F.K)} {w₀ : 𝓞 F.K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ord_prime (p q : Place L₀) :
    ord p q.asIdeal = if p = q then 1 else 0 := by
  by_cases h : p = q
  · rw [if_pos h,h,ord,multiplicity_self (FiniteMultiplicity.of_prime_left q.prime q.prime.ne_zero)]
  rw [if_neg h,ord]
  apply multiplicity_eq_zero_of_not_dvd
  exact fun hd => p.prime.not_isUnit ((p.isCoprime_of_ne q h).isUnit_of_dvd hd)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ord_one (p : Place L₀) : ord p 1 = 0 :=
  multiplicity_eq_zero_of_not_dvd fun h => p.prime.not_isUnit (isUnit_of_dvd_one h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ord_pow {I : Ideal (𝓞 L₀)} (hi : I ≠ 0) (p : Place L₀) (n : ℕ) :
    ord p (I ^ n) = n * ord p I := by
  induction n with
  | zero => rw [pow_zero,ord_one,zero_mul]
  | succ n ih =>
    rw [pow_succ,ord_mul _ (pow_ne_zero n hi) hi,ih,Nat.succ_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ord_prod {α : Type} {A₀ : Finset α} {f : α → Ideal (𝓞 L₀)}
    (hf : ∀ i ∈ A₀, f i ≠ 0) (p : Place L₀) :
    ord p (∏ i ∈ A₀, f i) = ∑ i ∈ A₀, ord p (f i) := by
  induction A₀ using Finset.induction_on with
  | empty => rw [prod_empty,ord_one,sum_empty]
  | @insert a s ha ih =>
    rw [forall_mem_insert] at hf
    rw [prod_insert ha, sum_insert ha,ord_mul _ hf.1 (prod_ne_zero_iff.mpr hf.2),ih hf.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ord_factors (p : Place L₀) (A₀ : Finset (Place L₀)) (f : Place L₀ → ℕ) :
    ord p (∏ q ∈ A₀, q.asIdeal ^ f q) = if p ∈ A₀ then f p else 0 := by
  rw [ord_prod (fun q _ => pow_ne_zero _ q.prime.ne_zero)]
  simp only [ord_pow (IsDedekindDomain.HeightOneSpectrum.prime _).ne_zero,ord_prime,
    mul_ite,mul_one,mul_zero,sum_ite_eq]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def factors (S : Finset (Place L₀)) := ∏ p ∈ S, p.asIdeal
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def price (S : Finset (Place L₀)) := ∑ p ∈ S, log (primeSize p)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def bit (S : Finset (Place L₀)) (p : Place L₀) : ℕ := if p ∈ S then 1 else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem factors_ne (S : Finset (Place L₀)) : factors S ≠ 0 :=
  prod_ne_zero_iff.mpr fun p _ => p.prime.ne_zero

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem order_factors (p : Place L₀) (S : Finset (Place L₀)) :
    ord p (factors S) = bit S p := by
  simpa [factors,bit] using ord_factors p S (fun _ => 1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem price_log (S : Finset (Place L₀)) : logN (factors S) = price S := by
  rw [logN,factors,map_prod,Nat.cast_prod]
  exact log_prod fun p _ => (primeSize_pos p).ne'

end Descent
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

open Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {T₀ S₀ W₀ : Finset (Place F.K)}
    {B₀ C₀ : Ideal (𝓞 F.K)} {w₀ : 𝓞 F.K}

structure Profile (B : Ideal (𝓞 F.K)) (u : ℂ) (T : Finset (Place F.K)) : Prop where
  field : u ∈ F.K
  unit : ‖u‖ = 1
  base : B ≠ 0
  balance : ∀ p, plus F u p = ord p B + bit T p

namespace Profile
variable (hf₀ : Nonreal F)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem nz (q : Profile B₀ u T₀) : u ≠ 0 := nz_of_unit q.unit

include hf₀

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem toPartial (q : Profile B₀ u T₀) (hl : X-b ≤ price T₀) (hu : price T₀ ≤ X) :
    Partial B₀ X b u := by
  obtain ⟨z,I,hz,hs,he,hi,hf⟩ := numerator_ideal hf₀ q.field q.unit
  have ht : I = B₀ * factors T₀ := by
    refine ord_ext hi (mul_ne_zero q.base (factors_ne _)) fun p => ?_
    rw [hf,q.balance,ord_mul _ q.base (factors_ne _),order_factors]
  exact ⟨q.field,z,factors T₀,hz,hs,by rw [he,ht],by rwa [price_log],by rwa [price_log]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem same (q : Profile B₀ u T₀) (q' : Profile B₀ v T₀) :
    rates F u = rates F v := by
  funext p
  apply (step_iff q.field q'.field q.nz q'.nz).mp
  simp only [step_plus hf₀ q.field q.unit,step_plus hf₀ q'.field q'.unit,q.balance,q'.balance]

omit hf₀ in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem equal_set (q : Profile B₀ u T₀) (q' : Profile B₀ u S₀) : T₀ = S₀ := by
  ext p
  have he := Nat.add_left_cancel ((q.balance p).symm.trans (q'.balance p))
  by_cases h₁ : p ∈ S₀ <;> by_cases h₂ : p ∈ T₀ <;> simp_all [bit]

omit hf₀ in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem take_out (q : Profile B₀ u T₀) (hs : S₀ ⊆ T₀) :
    Profile (B₀ * factors S₀) u (T₀ \ S₀) := by
  refine ⟨q.field,q.unit,mul_ne_zero q.base (factors_ne _),fun p => ?_⟩
  rw [q.balance,ord_mul p q.base (factors_ne _),order_factors]
  by_cases hp : p ∈ S₀
  · simp [bit,hp,hs hp]
  simp [bit,hp]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem no_mirror (q : Profile B₀ u T₀) (hp : p₀ ∈ T₀) :
    ord (F.mirror.act p₀) B₀ = 0 ∧ F.mirror.act p₀ ∉ T₀ := by
  have ha := q.balance p₀
  rw [bit,if_pos hp,plus] at ha
  have hb := q.balance (F.mirror.act p₀)
  rw [plus,reverse_order hf₀ q.field q.unit,bit] at hb
  split at hb
  · omega
  exact ⟨by omega,by assumption⟩

end Profile

end Descent
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Descent
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}

open Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {T₀ S₀ W₀ : Finset (Place F.K)}
    {B₀ C₀ : Ideal (𝓞 F.K)} {w₀ : 𝓞 F.K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def barred (F : StableField) (S : Finset (Place F.K)) := S ∪ S.image F.mirror.act

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem barred_size (S : Finset (Place F.K)) : (barred F S).card ≤ 2*S.card :=
  (card_union_le ..).trans (by rw [two_mul]; exact Nat.add_le_add le_rfl card_image_le)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem barred_inv (h : p₀ ∈ barred F T₀) : F.mirror.act p₀ ∈ barred F T₀ := by
  rcases mem_union.mp h with h|h
  · exact mem_union_right _ (mem_image_of_mem _ h)
  obtain ⟨q,hq,rfl⟩ := mem_image.mp h
  rw [F.mirror.inv]; exact mem_union_left _ hq

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem banned (h : Nonreal F) (q : Profile (B₀ ^ n) u T₀) (q' : Profile B₀ v S₀)
    (hn : 0 < n) (hd : Disjoint S₀ (barred F T₀))
    (hu : 0 < step F u p₀) (hv : step F v p₀ < 0) : False := by
  have h₁ := q.balance p₀
  have h₂ := q'.balance p₀
  have h₃ := q.balance (F.mirror.act p₀)
  have h₄ := q'.balance (F.mirror.act p₀)
  rw [plus,ord_pow q'.base] at h₁
  rw [plus] at h₂
  rw [plus,reverse_order h q.field q.unit,ord_pow q'.base] at h₃
  rw [plus,reverse_order h q'.field q'.unit] at h₄
  have ha : ord p₀ B₀ = 0 := by omega
  have hb : ord (F.mirror.act p₀) B₀ = 0 := (Nat.mul_eq_zero.mp
    (show n*ord (F.mirror.act p₀) B₀ = 0 by omega)).resolve_left hn.ne'
  rw [ha,mul_zero,bit] at h₁
  rw [hb,bit] at h₄
  have h₅ : p₀ ∈ T₀ := by by_contra he; rw [if_neg he] at h₁; omega
  have h₆ : F.mirror.act p₀ ∈ S₀ := by by_contra he; rw [if_neg he] at h₄; omega
  exact disjoint_left.mp hd h₆ (mem_union_right _ (mem_image_of_mem _ h₅))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Profile.times (h : Nonreal F) (q : Profile (B₀ ^ n) u T₀) (q' : Profile B₀ v S₀)
    (hn : 0 < n) (hd : Disjoint S₀ (barred F T₀)) :
    Profile (B₀ ^ (n+1)) (u*v) (T₀ ∪ S₀) := by
  refine ⟨F.K.mul_mem q.field q'.field,by rw [norm_mul,q.unit,q'.unit,one_mul],
    pow_ne_zero _ q'.base,fun p => ?_⟩
  have he : plus F (u*v) p = plus F u p + plus F v p := by
    have ha := banned (p₀ := p) h q q' hn hd
    have hb := banned (p₀ := F.mirror.act p) h q q' hn hd
    rw [reverse_order h q.field q.unit, reverse_order h q'.field q'.unit] at hb
    unfold plus
    rw [step_mul q.field q'.field q.nz q'.nz]
    rcases le_total 0 (step F u p) with hu|hu <;> rcases le_total 0 (step F v p) with hv|hv
    · omega
    · by_cases hz : step F u p = 0 ∨ step F v p = 0
      · omega
      exact (ha (by omega) (by omega)).elim
    · by_cases hz : step F u p = 0 ∨ step F v p = 0
      · omega
      exact (hb (by omega) (by omega)).elim
    omega
  rw [he,q.balance,q'.balance,pow_succ,ord_mul _ q.base q'.base]
  by_cases hp : p ∈ T₀
  · have hp' : p ∉ S₀ := fun h' => disjoint_left.mp hd h' (mem_union_left _ hp)
    simp [bit,hp,hp']; omega
  simp [bit,hp,add_assoc]

end Descent
end Erdos89.Rotation

end
end
