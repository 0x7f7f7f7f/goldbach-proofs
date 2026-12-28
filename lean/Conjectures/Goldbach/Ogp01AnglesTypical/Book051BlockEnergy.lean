import Conjectures.Goldbach.Ogp01AnglesTypical.Book050PrimitiveMean
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- BlockEnergy.Cut
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
variable {I J : Finset ℕ}
variable {U : ℝ} {ζ : DirichletCharacter ℂ q}
variable {k : ℤ} {S : Finset ℕ}
variable {E : Set ℕ} {d : ℝ}
theorem segment_univ (p : ℕ) (F : (Bool → ℝ → ℂ)) (a x : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q) :
    segmentFilter D p F a Set.univ x q χ = filtered D p F χ (x+a) := by
  simp only [segmentFilter,segmentBeam,spectrum,selected,Set.mem_univ,ite_true,filtered,beam,add_assoc]
theorem segment_finite (p : ℕ) (F : (Bool → ℝ → ℂ)) (a x : ℝ) (I : Finset ℕ)
    (q : ℕ) (χ : DirichletCharacter ℂ q) :
    segmentFilter D p F a I x q χ = partialFilter D p I F χ (x+a) := by
  simp only [segmentFilter,segmentBeam,spectrum,selected,mem_coe,partialFilter,partial_eq,add_assoc]
lemma complementary_beam (p : ℕ) (hv : Valid D F) (E : Set ℕ) (a x : ℝ) (q : ℕ)
    (χ : DirichletCharacter ℂ q) :
    segmentBeam D p F a Eᶜ x q χ + segmentBeam D p F a E x q χ =
      segmentBeam D p F a Set.univ x q χ := by
  simp only [segmentBeam,spectrum]
  rw [← (marked_sum χ (selected_sum D hv p _ Eᶜ _)).tsum_add
    (marked_sum χ (selected_sum D hv p _ E _))]
  refine tsum_congr fun n => ?_
  by_cases hn : n ∈ E <;> simp [selected,hn]
theorem segment_sub (p : ℕ) (hv : Valid D F) (E : Set ℕ) (a x : ℝ) :
    segmentFilter D p F a Set.univ x - segmentFilter D p F a E x =
      segmentFilter D p F a Eᶜ x := by
  rw [sub_eq_iff_eq_add]
  funext q χ
  simp only [Pi.add_apply,segmentFilter,← sum_add_distrib,← mul_add,complementary_beam D p hv]
def paired (p e : ℕ) (T : ℝ) (P R : FamilyL) (q : ℕ) : ℂ :=
  (taxQ b p T q:ℂ) * if h : b^2 ∣ q then
    (∑ χ ∈ primitive q, raw p^e * χ p ^ e *
      (conj (P q χ) * R q (Select.twist h ψ χ))) / (q.totient:ℂ) else 0
def closePair (p e : ℕ) (F : (Bool → ℝ → ℂ)) (T : ℝ) (E J : Set ℕ) (x : ℝ) :=
  paired ψ p e T (segmentFilter D p F (e*Real.log p) E x) (segmentFilter D p F 0 J x)
theorem pair_all (p e : ℕ) (F : (Bool → ℝ → ℂ)) (T x : ℝ) (q : ℕ) :
    closePair D ψ p e F T Set.univ Set.univ x q = response D ψ p e F T x q := by
  simp only [closePair,paired,segment_univ,add_zero,response,averaged,summand]
theorem pair_cut (p e : ℕ) (F : (Bool → ℝ → ℂ)) (T x : ℝ) (I : Finset ℕ) (q : ℕ) :
    closePair D ψ p e F T I I x q = clipped D ψ p e I F T q x := by
  simp only [closePair,paired,segment_finite,add_zero,clipped,piece]
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- BlockEnergy.Product
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
variable {I J : Finset ℕ}
variable {U : ℝ} {ζ : DirichletCharacter ℂ q}
variable {k : ℤ} {S : Finset ℕ}
variable {E : Set ℕ} {d : ℝ}
lemma paired_sub (p e : ℕ) (T : ℝ) (P R U V : FamilyL) (q : ℕ) :
    paired ψ p e T P R q - paired ψ p e T U V q =
      paired ψ p e T (P-U) R q + paired ψ p e T U (R-V) q := by
  by_cases h : b^2 ∣ q
  · simp only [paired,dite_eq_left h,← mul_sub,← mul_add,← sub_div,← add_div,
      ← sum_sub_distrib,← sum_add_distrib,Pi.sub_apply,map_sub]
    congr 2
    refine sum_congr rfl fun χ _ => ?_
    ring
  simp [paired,h]
lemma pair_difference (p e : ℕ) (hv : Valid D F) (T x : ℝ) (I : Finset ℕ) (q : ℕ) :
    response D ψ p e F T x q - clipped D ψ p e I F T q x =
      closePair D ψ p e F T (I:Set ℕ)ᶜ Set.univ x q +
      closePair D ψ p e F T I (I:Set ℕ)ᶜ x q := by
  rw [← pair_all,← pair_cut]
  unfold closePair
  rw [paired_sub,segment_sub D p hv,segment_sub D p hv]
lemma product_cost (p e : ℕ) (χ : DirichletCharacter ℂ q) (u v : ℂ) (a : ℝ) :
    ‖raw p^e * χ p ^ e * (conj u * v)‖ ≤
      ‖raw p^e‖ * (Real.exp a * ‖u‖^2 + Real.exp (-a) * ‖v‖^2) := by
  rw [norm_mul,norm_mul,norm_mul,norm_pow (χ _),norm_conj]
  apply mul_le_mul (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (χ.norm_le_one _))) _ (by positivity) (by positivity)
  apply le_of_mul_le_mul_left _ (Real.exp_pos a)
  rw [mul_add,← mul_assoc,← mul_assoc (Real.exp a) (Real.exp (-a)),← Real.exp_add, add_neg_cancel,Real.exp_zero,one_mul]
  nlinarith [sq_nonneg (Real.exp a * ‖u‖ - ‖v‖),
    mul_nonneg (Real.exp_pos a).le (mul_nonneg (norm_nonneg u) (norm_nonneg v))]
def rowPower (P : FamilyL) (q : ℕ) := ∑ χ ∈ primitive q, ‖P q χ‖^2
lemma twist_real_sum [NeZero q] (hb : b^2 ∣ q) (F : DirichletCharacter ℂ q → ℝ) :
    ∑ χ ∈ primitive q, F (Select.twist hb ψ χ) = ∑ χ ∈ primitive q, F χ := by
  apply Complex.ofReal_injective
  rw [ofReal_sum,ofReal_sum]
  exact twist_sum ψ hb (fun χ => (F χ : ℂ))
lemma paired_cost [NeZero q] (p e : ℕ) (T : ℝ) (P R : FamilyL) (h : b^2 ∣ q) (a : ℝ) :
    ‖paired ψ p e T P R q‖ ≤ taxQ b p T q *
      (‖raw p^e‖ * (Real.exp a * rowPower P q +
        Real.exp (-a) * rowPower R q) / q.totient) := by
  rw [paired,dite_eq_left h,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (taxQ_nonneg _ _ _ _),
    norm_div,norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (taxQ_nonneg _ _ _ _)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun χ _ => product_cost p e χ _ _ a).trans
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,twist_real_sum ψ h (fun χ => ‖R q χ‖^2)]
  exact le_rfl
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Boundary.Level
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
variable {I J : Finset ℕ}
variable {U : ℝ} {ζ : DirichletCharacter ℂ q}
variable {k : ℤ} {S : Finset ℕ}
variable {E : Set ℕ} {d : ℝ}
variable {d₁ d₂ w δ : ℝ} {E₁ E₂ : Set ℕ} {P₁ P₂ : Ensemble}
def levelPrice (T : ℝ) (k : ℤ) :=
  maxWeight * Real.exp (3-3*|(k:ℝ)|-T-k)
def reach (T : ℝ) (k : ℤ) := 2*T+3*max (k:ℝ) 0+3
def spanQ (T : ℝ) (k : ℤ) := Real.exp (T+k+1)
lemma levelPrice_nn (T : ℝ) (k : ℤ) : 0 ≤ levelPrice T k :=
  mul_nonneg maxWeight_pos.le (Real.exp_pos _).le
lemma charge_le (hq : 0 < q) (hk : tick T q = k) (b p : ℕ) :
    taxQ b p T q ≤ levelPrice T k * q := by
  refine (taxQ_le b p T q).trans ?_
  rw [wtq,ite_eq_right hq.ne',levelPrice,mul_assoc]
  apply (W_bound _).trans
  apply mul_le_mul_of_nonneg_left _ maxWeight_pos.le
  rw [← Real.exp_log (by positivity : (0:ℝ) < q),Real.log_exp,← Real.exp_add,Real.exp_le_exp]
  obtain ⟨h₁,h₂⟩ := tick_bounds hk
  rcases le_total (k:ℝ) 0 with hh|hh
  · rw [abs_of_nonpos hh]
    linarith [neg_le_abs (Real.log q - T)]
  rw [abs_of_nonneg hh]
  linarith [le_abs_self (Real.log q - T)]
lemma spanQ_le (hq : 0 < q) (hk : tick T q = k) : (q:ℝ) ≤ spanQ T k := by
  rw [spanQ,← Real.exp_log (by positivity : (0:ℝ) < q),Real.exp_le_exp]
  linarith [(tick_bounds hk).2]
lemma level_save (hT : 0 ≤ T) (k : ℤ) :
    levelPrice T k * (1+Real.exp (reach T k)+(spanQ T k)^2) ≤
      3 * maxWeight * Real.exp 6 * Real.exp T * Real.exp (-|(k:ℝ)|) := by
  let B := maxWeight * Real.exp 6 * Real.exp T * Real.exp (-|(k:ℝ)|)
  have he (x : ℝ) (hx : 3-3*|(k:ℝ)|-T-k+x ≤ 6+T+(-|(k:ℝ)|)) :
      levelPrice T k * Real.exp x ≤ B := by
    rw [levelPrice,mul_assoc,← Real.exp_add]
    unfold B
    rw [mul_assoc maxWeight,← Real.exp_add,mul_assoc maxWeight,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) maxWeight_pos.le
  have h₁ := he 0 (by linarith [neg_le_abs (k:ℝ),abs_nonneg (k:ℝ)])
  rw [Real.exp_zero] at h₁
  have h₂ := he (reach T k) (by
    rw [reach]
    rcases le_total (k:ℝ) 0 with h|h
    · rw [max_eq_right h,abs_of_nonpos h];linarith
    rw [max_eq_left h,abs_of_nonneg h];linarith)
  have h₃ := he (2*(T+k+1)) (by linarith [le_abs_self (k:ℝ),abs_nonneg (k:ℝ)])
  rw [mul_add,mul_add,spanQ,← Real.exp_nat_mul]
  norm_num only [Nat.cast_ofNat]
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by unfold B;ring)
def Aligned (b p : ℕ) (T : ℝ) (k : ℤ) (S : Finset ℕ) :=
  ∀ q ∈ S, 0 < q ∧ allowedModulus b p q ∧ tick T q = k
lemma Aligned.levels (ha : Aligned b p T k S) : Levels b (spanQ T k) S := by
  intro q hq
  obtain ⟨h,a,v⟩ := ha q hq
  exact ⟨h,spanQ_le h v,Select.extendBase (Select.extendBase a.1)⟩
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Boundary.Sum
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
variable {I J : Finset ℕ}
variable {U : ℝ} {ζ : DirichletCharacter ℂ q}
variable {k : ℤ} {S : Finset ℕ}
variable {E : Set ℕ} {d : ℝ}
variable {d₁ d₂ w δ : ℝ} {E₁ E₂ : Set ℕ} {P₁ P₂ : Ensemble}
lemma paired_range (ha : Aligned b p T k S) (e : ℕ) (P R : FamilyL) (a : ℝ) :
    ∑ q ∈ S, ‖paired ψ p e T P R q‖ ≤
      levelPrice T k * ‖raw p^e‖ *
        (Real.exp a * force S P + Real.exp (-a) * force S R) := by
  unfold force
  rw [mul_sum,mul_sum,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hq',had,hk⟩ := ha q hq
  let _ : NeZero q := ⟨hq'.ne'⟩
  apply (paired_cost ψ p e T P R (Select.extendBase had.1) a).trans
  have hu (P : FamilyL) : 0 ≤ rowPower P q := sum_nonneg fun _ _ => sq_nonneg _
  refine (mul_le_mul_of_nonneg_right (charge_le hq' hk b p) ?_).trans_eq ?_
  · have hP := hu P
    have hR := hu R
    positivity
  unfold weightL rowPower
  ring
def feeBlock (p e : ℕ) (A B : ℝ) :=
  3 * maxWeight * Real.exp 6 * ‖raw p^e‖ * (A+B)
lemma feeBlock_nn (p e : ℕ) (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 ≤ feeBlock p e A B := by
  have := maxWeight_pos
  unfold feeBlock
  positivity
lemma balanced (a d₁ d₂ X V A B : ℝ) (ha : a=(d₁-d₂)/8) :
    Real.exp a * (A*priceAt X V d₁) + Real.exp (-a) * (B*priceAt X V d₂) =
      (A+B)*Real.exp (-(d₁+d₂)/8)*(1+Real.exp X+V^2) := by
  have h₁ : Real.exp a * Real.exp (-(1/4)*d₁) = Real.exp (-(d₁+d₂)/8) := by
    rw [← Real.exp_add];congr 1;linarith
  have h₂ : Real.exp (-a) * Real.exp (-(1/4)*d₂) = Real.exp (-(d₁+d₂)/8) := by
    rw [← Real.exp_add];congr 1;linarith
  rw [priceAt,priceAt]
  linear_combination A*(1+Real.exp X+V^2)*h₁ + B*(1+Real.exp X+V^2)*h₂
lemma block_bound (ha : Aligned b p T k S) (hT : 0 ≤ T) (e : ℕ)
    (h₁ : Budget b P₁ A) (h₂ : Budget b P₂ B)
    (hl : Located E₁ x (reach T k) d₁) (hr : Located E₂ x (reach T k) d₂) :
    ∑ q ∈ S, ‖paired ψ p e T (P₁ E₁ x) (P₂ E₂ x) q‖ ≤
      feeBlock p e A B * Real.exp T * Real.exp (-|(k:ℝ)|) * Real.exp (-(d₁+d₂)/8) := by
  have hv : 0 ≤ spanQ T k := (Real.exp_pos _).le
  refine (paired_range ψ ha e _ _ ((d₁-d₂)/8)).trans ?_
  have hq := add_le_add
    (mul_le_mul_of_nonneg_left (h₁.2 hl hv ha.levels) (Real.exp_pos ((d₁-d₂)/8)).le)
    (mul_le_mul_of_nonneg_left (h₂.2 hr hv ha.levels) (Real.exp_pos (-((d₁-d₂)/8))).le)
  rw [balanced _ _ _ _ _ _ _ rfl] at hq
  apply (mul_le_mul_of_nonneg_left hq (mul_nonneg (levelPrice_nn T k) (norm_nonneg _))).trans
  have hh := mul_le_mul_of_nonneg_right (level_save hT k)
    (mul_nonneg (norm_nonneg (raw p^e)) (mul_nonneg (add_nonneg h₁.1 h₂.1)
      (Real.exp_pos (-(d₁+d₂)/8)).le))
  unfold feeBlock
  exact le_trans (le_of_eq (by ring)) (hh.trans_eq (by ring))
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Boundary.Window
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
variable {I J : Finset ℕ}
variable {U : ℝ} {ζ : DirichletCharacter ℂ q}
variable {k : ℤ} {S : Finset ℕ}
variable {E : Set ℕ} {d : ℝ}
variable {d₁ d₂ w δ : ℝ} {E₁ E₂ : Set ℕ} {P₁ P₂ : Ensemble}
variable {a : ℕ → ℝ} {M : ℝ}
def center (T : ℝ) := 3*T/2
def Active (T H : ℝ) (a : ℕ → ℝ) (q : ℕ) (x : ℝ) := |x-center T-a q| ≤ H
def Offset (T M : ℝ) (a : ℕ → ℝ) :=
  ∀ q : ℕ, 0 < q → ∀ k : ℤ, tick T q = k →
    |a q| ≤ 3*(|(k:ℝ)|+1)+M ∧ a q ≤ 3*max (k:ℝ) 0+3
def displacement (p e : ℕ) (T : ℝ) (q : ℕ) :=
  conductor q - 2*center T - e*Real.log p
lemma offset_flat (T : ℝ) : Offset T 0 (fun _ => 0) := by
  intro q _ k _
  constructor <;> simp only [abs_zero] <;> linarith [abs_nonneg (k:ℝ),le_max_right (k:ℝ) 0]
lemma offset_reflected (hp : 0 < p) (e : ℕ) (T : ℝ) :
    Offset T (e*Real.log p) (displacement p e T) := by
  intro q _ k hk
  obtain ⟨h₁,h₂⟩ := tick_bounds hk
  have hl := Real.log_nonneg (by exact_mod_cast hp : (1:ℝ) ≤ p)
  have he : 0 ≤ e*Real.log p := by positivity
  rw [displacement,Adjoint.conductor,center,abs_le]
  refine ⟨⟨?_,?_⟩,?_⟩ <;>
    linarith [le_abs_self (k:ℝ),neg_le_abs (k:ℝ),le_max_left (k:ℝ) 0]
def window (T H : ℝ) : Finset ℕ :=
  (range (⌊Real.exp (center T + H)⌋₊+1)).filter fun n => |Real.log n - center T| ≤ H
lemma window_iff : n ∈ window T H ↔ |Real.log n - center T| ≤ H := by
  rw [window,mem_filter,mem_range,Nat.lt_succ_iff,and_iff_right_iff_imp]
  intro hn
  rcases Nat.eq_zero_or_pos n with rfl|hp
  · exact Nat.zero_le _
  apply Nat.le_floor
  rw [← Real.log_le_iff_le_exp (by positivity : (0:ℝ) < n)]
  linarith [(abs_le.mp hn).2]
def gapAt (T H M : ℝ) (k : ℤ) (x : ℝ) :=
  abs (|x-center T|-H) - (3*(|(k:ℝ)|+1)+M)
lemma center_reach (hH : H ≤ T/2) (k : ℤ) :
    center T + H ≤ reach T k := by
  unfold center reach
  linarith [le_max_right (k:ℝ) 0]
lemma active_le (hH : H ≤ T/2) (ha : Offset T M a) (hq : 0 < q)
    (hk : tick T q = k) (hx : Active T H a q x) : x ≤ reach T k := by
  have hl := (ha q hq k hk).2
  unfold Active center at hx
  unfold reach
  linarith [(abs_le.mp hx).2]
lemma window_located (hH : H ≤ T/2) (k : ℤ) (x : ℝ) :
    Located (window T H : Set ℕ) x (reach T k) 0 := by
  refine ⟨fun n hn => ?_,fun _ _ => abs_nonneg _⟩
  have h := window_iff.mp hn
  linarith [center_reach hH k,(abs_le.mp h).2,le_max_right (Real.log n - x) 0]
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Boundary.Gap
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
variable {I J : Finset ℕ}
variable {U : ℝ} {ζ : DirichletCharacter ℂ q}
variable {k : ℤ} {S : Finset ℕ}
variable {E : Set ℕ} {d : ℝ}
variable {d₁ d₂ w δ : ℝ} {E₁ E₂ : Set ℕ} {P₁ P₂ : Ensemble}
variable {a : ℕ → ℝ} {M : ℝ}
lemma jump_right (x y a : ℝ) : |x-y|-|x-y-a| ≤ |a| := by
  simpa using abs_sub_abs_le_abs_sub (x-y) (x-y-a)
lemma jump_left (x y a : ℝ) : |x-y-a|-|x-y| ≤ |a| := by
  simpa using abs_sub_abs_le_abs_sub (x-y-a) (x-y)
lemma jump_n (x y z : ℝ) : |z-y| - |x-y| ≤ |x-z| := by
  have h := abs_sub_abs_le_abs_sub (z-y) (x-y)
  rwa [sub_sub_sub_cancel_right,abs_sub_comm z x] at h
lemma far_outside (hH : H ≤ T/2) (ha : Offset T M a)
    (hq : 0 < q) (hk : tick T q = k) (hx : Active T H a q x) :
    Located (window T H : Set ℕ)ᶜ x (reach T k) (gapAt T H M k x) := by
  have hl := active_le hH ha hq hk hx
  refine ⟨(Located.center _ hl).position,fun n hn => ?_⟩
  have hn' : H < |Real.log n-center T| := lt_of_not_ge fun h => hn (window_iff.mpr h)
  have hh := (ha q hq k hk).1
  have hp := le_trans (abs_nonneg _) hh
  rw [gapAt,sub_le_iff_le_add,abs_le]
  unfold Active at hx
  constructor
  · linarith [jump_n x (center T) (Real.log n)]
  linarith [jump_right x (center T) (a q),abs_nonneg (x-Real.log n)]
lemma far_inside (hH : H ≤ T/2) (ha : Offset T M a)
    (hq : 0 < q) (hk : tick T q = k) (hx : ¬Active T H a q x) :
    Located (window T H : Set ℕ) x (reach T k) (gapAt T H M k x) := by
  refine ⟨(window_located hH k x).position,fun n hn => ?_⟩
  have hn' := window_iff.mp hn
  have hh := (ha q hq k hk).1
  have hp := le_trans (abs_nonneg _) hh
  rw [gapAt,sub_le_iff_le_add,abs_le]
  unfold Active at hx
  constructor
  · linarith [jump_left x (center T) (a q),abs_nonneg (x-Real.log n)]
  have hm := jump_n (Real.log n) (center T) x
  rw [abs_sub_comm (Real.log n) x] at hm
  linarith
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Boundary.Pieces
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
variable {I J : Finset ℕ}
variable {U : ℝ} {ζ : DirichletCharacter ℂ q}
variable {k : ℤ} {S : Finset ℕ}
variable {E : Set ℕ} {d : ℝ}
variable {d₁ d₂ w δ : ℝ} {E₁ E₂ : Set ℕ} {P₁ P₂ : Ensemble}
variable {a : ℕ → ℝ} {M : ℝ}
def taken (p e : ℕ) (F : (Bool → ℝ → ℂ)) (T H : ℝ) (a : ℕ → ℝ) (q : ℕ) (x : ℝ) :=
  if Active T H a q x then response D ψ p e F T x q else 0
def diffAt (p e : ℕ) (F : (Bool → ℝ → ℂ)) (T H : ℝ) (a : ℕ → ℝ) (q : ℕ) (x : ℝ) :=
  taken D ψ p e F T H a q x - clipped D ψ p e (window T H) F T q x
structure PairBudget (b p e : ℕ) (F : (Bool → ℝ → ℂ)) (A B : ℝ) : Prop where
  valid : Valid D F
  left : Budget b (segmentFilter D p F (e*Real.log p)) A
  right : Budget b (segmentFilter D p F 0) B
lemma pair_budget [NeZero b] (hi : Select.Suitable D b) (hv : Valid D F)
    (hd : ∀ s, Decays (F s)) (p e : ℕ) :
    ∃ A B : ℝ, PairBudget D b p e F A B := by
  obtain ⟨A,hA⟩ := filter_bound D hi hv hd p (e*Real.log p)
  obtain ⟨B,hB⟩ := filter_bound D hi hv hd p 0
  exact ⟨A,B,hv,hA,hB⟩
def lineCost (p e : ℕ) (A B T H M : ℝ) (k : ℤ) (x : ℝ) :=
  feeBlock p e A B * Real.exp T * Real.exp (-|(k:ℝ)|) * Real.exp (-(gapAt T H M k x)/8)
variable {D}
lemma PairBudget.line_nn (hb : PairBudget D b p e F A B) (T H M : ℝ) (k : ℤ) (x : ℝ) :
    0 ≤ lineCost p e A B T H M k x := by
  have := feeBlock_nn p e hb.left.1 hb.right.1
  unfold lineCost
  positivity
lemma bound_active (hb : PairBudget D b p e F A B) (hs : Aligned b p T k S)
    (hT : 0 ≤ T) (hH : H ≤ T/2) (ha : Offset T M a) (x : ℝ)
    (hx : ∀ q ∈ S, Active T H a q x) :
    ∑ q ∈ S, ‖diffAt D ψ p e F T H a q x‖ ≤ 2 * lineCost p e A B T H M k x := by
  rcases S.eq_empty_or_nonempty with rfl|⟨q,hq⟩
  · simpa using mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (hb.line_nn T H M k x)
  obtain ⟨hq',_,hk⟩ := hs q hq
  have hl := far_outside hH ha hq' hk (hx q hq)
  have hr := Located.center Set.univ (active_le hH ha hq' hk (hx q hq))
  have h₁ := block_bound ψ hs hT e hb.left hb.right hl hr
  have h₂ := block_bound ψ hs hT e hb.left hb.right (window_located hH k x) hl
  rw [add_zero] at h₁
  rw [zero_add] at h₂
  rw [two_mul]
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  rw [diffAt,taken,ite_eq_left (hx n hn),pair_difference D ψ p e hb.valid]
  exact norm_add_le _ _
lemma bound_inactive (hb : PairBudget D b p e F A B) (hs : Aligned b p T k S)
    (hT : 0 ≤ T) (hH : H ≤ T/2) (ha : Offset T M a) (x : ℝ)
    (hx : ∀ q ∈ S, ¬Active T H a q x) :
    ∑ q ∈ S, ‖diffAt D ψ p e F T H a q x‖ ≤ lineCost p e A B T H M k x := by
  rcases S.eq_empty_or_nonempty with rfl|⟨q,hq⟩
  · simpa using hb.line_nn T H M k x
  obtain ⟨hq',_,hk⟩ := hs q hq
  have hl := far_inside hH ha hq' hk (hx q hq)
  have h₁ := block_bound ψ hs hT e hb.left hb.right hl (window_located hH k x)
  rw [add_zero] at h₁
  refine le_trans (le_of_eq ?_) h₁
  refine sum_congr rfl fun n hn => ?_
  rw [diffAt,taken,ite_eq_right (hx n hn),zero_sub,norm_neg,← pair_cut]
  rfl
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Boundary.Envelope
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
variable {I J : Finset ℕ}
variable {U : ℝ} {ζ : DirichletCharacter ℂ q}
variable {k : ℤ} {S : Finset ℕ}
variable {E : Set ℕ} {d : ℝ}
variable {d₁ d₂ w δ : ℝ} {E₁ E₂ : Set ℕ} {P₁ P₂ : Ensemble}
variable {a : ℕ → ℝ} {M : ℝ}
def edgeTail (x : ℝ) := tail (1/8*x)
def margin (T H : ℝ) (x : ℝ) :=
  edgeTail (x-(center T+H)) + edgeTail (x-(center T-H))
lemma edgeTail_nn (x : ℝ) : 0 ≤ edgeTail x := Band.tail_nn _
lemma edgeTail_int : Integrable edgeTail :=
  Band.tail_int.comp_mul_left' (by norm_num : (1/8:ℝ) ≠ 0)
lemma margin_nn (T H x : ℝ) : 0 ≤ margin T H x := add_nonneg (edgeTail_nn _) (edgeTail_nn _)
lemma margin_int (T H : ℝ) : Integrable (margin T H) :=
  (edgeTail_int.comp_sub_right _).add (edgeTail_int.comp_sub_right _)
def marginCost := 2 * ∫ t : ℝ, edgeTail t
lemma margin_cost_nn : 0 ≤ marginCost := mul_nonneg (by norm_num) (integral_nonneg edgeTail_nn)
lemma margin_cost (T H : ℝ) : (∫ t, margin T H t) = marginCost := by
  unfold margin marginCost
  rw [integral_add (edgeTail_int.comp_sub_right _) (edgeTail_int.comp_sub_right _),
    integral_sub_right_eq_self,integral_sub_right_eq_self,two_mul]
lemma margin_bound (T H x : ℝ) :
    Real.exp (-(abs (|x-center T|-H))/8) ≤ margin T H x := by
  unfold margin
  rcases le_total (center T) x with hx|hx
  · refine le_trans ?_ (le_add_of_nonneg_right (edgeTail_nn _))
    rw [abs_of_nonneg (sub_nonneg.mpr hx),edgeTail,tail,abs_mul,abs_of_pos (by norm_num : 0 < (1/8:ℝ)),
      ← sub_sub,Real.exp_le_exp]
    linarith
  refine le_trans ?_ (le_add_of_nonneg_left (edgeTail_nn _))
  rw [abs_of_nonpos (sub_nonpos.mpr hx),edgeTail,tail,abs_mul,abs_of_pos (by norm_num : 0 < (1/8:ℝ)),
    show x-(center T-H) = - (-(x-center T)-H) by ring,abs_neg,Real.exp_le_exp]
  linarith
lemma offset_price (T H M : ℝ) (k : ℤ) (x : ℝ) :
    Real.exp (-|(k:ℝ)|) * Real.exp (-(gapAt T H M k x)/8) ≤
      Real.exp ((3+M)/8) * margin T H x * weightZ k := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (margin_bound T H x) (Real.exp_pos _).le) (weightZ_pos k).le)
  rw [weightZ,gapAt,← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith [abs_nonneg (k:ℝ)]
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Boundary.Global
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
variable {I J : Finset ℕ}
variable {U : ℝ} {ζ : DirichletCharacter ℂ q}
variable {k : ℤ} {S : Finset ℕ}
variable {E : Set ℕ} {d : ℝ}
variable {d₁ d₂ w δ : ℝ} {E₁ E₂ : Set ℕ} {P₁ P₂ : Ensemble}
variable {a : ℕ → ℝ} {M : ℝ}
def overall (p e : ℕ) (A B M : ℝ) := 3 * feeBlock p e A B * Real.exp ((3+M)/8)
variable {D}
lemma PairBudget.overall_nn (h : PairBudget D b p e F A B) (M : ℝ) :
    0 ≤ overall p e A B M := by
  have := feeBlock_nn p e h.left.1 h.right.1
  unfold overall
  positivity
lemma bound_aligned (hb : PairBudget D b p e F A B) (hs : Aligned b p T k S)
    (hT : 0 ≤ T) (hH : H ≤ T/2) (ha : Offset T M a) (x : ℝ) :
    ∑ q ∈ S, ‖diffAt D ψ p e F T H a q x‖ ≤
      overall p e A B M * Real.exp T * margin T H x * weightZ k := by
  let R := fun q => Active T H a q x
  have h₁ : Aligned b p T k (S.filter R) := fun q hq => hs q (mem_filter.mp hq).1
  have h₂ : Aligned b p T k (S.filter fun q => ¬R q) := fun q hq => hs q (mem_filter.mp hq).1
  rw [← sum_filter_add_sum_filter_not S R]
  refine (add_le_add (bound_active ψ hb h₁ hT hH ha x fun _ h => (mem_filter.mp h).2)
    (bound_inactive ψ hb h₂ hT hH ha x fun _ h => (mem_filter.mp h).2)).trans ?_
  have hn := feeBlock_nn p e hb.left.1 hb.right.1
  have hh := mul_le_mul_of_nonneg_left (offset_price T H M k x)
    (show 0 ≤ 3 * feeBlock p e A B * Real.exp T by positivity)
  unfold overall lineCost
  exact le_trans (le_of_eq (by ring)) (hh.trans_eq (by ring))
lemma bound_valid (hb : PairBudget D b p e F A B)
    (hs : ∀ q ∈ S, 0 < q ∧ allowedModulus b p q) (hT : 0 ≤ T) (hH : H ≤ T/2)
    (ha : Offset T M a) (x : ℝ) :
    ∑ q ∈ S, ‖diffAt D ψ p e F T H a q x‖ ≤
      overall p e A B M * Real.exp T * margin T H x * ∑' k, weightZ k := by
  have h : ∀ q ∈ S, tick T q ∈ S.image (tick T) := fun q hq => mem_image_of_mem _ hq
  have hn := hb.overall_nn M
  have hx := margin_nn T H x
  rw [← sum_fiberwise_of_maps_to h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (weightZ_sum.sum_le_tsum (S.image (tick T)) (fun k _ => (weightZ_pos k).le)) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun k _ => bound_aligned ψ hb ?_ hT hH ha x
  intro q hq
  obtain ⟨hq,hk⟩ := mem_filter.mp hq
  exact ⟨(hs q hq).1,(hs q hq).2,hk⟩
def amount (p e : ℕ) (A B M : ℝ) := overall p e A B M * ∑' k, weightZ k
lemma PairBudget.amount_nn (hb : PairBudget D b p e F A B) (M : ℝ) :
    0 ≤ amount p e A B M :=
  mul_nonneg (hb.overall_nn M) (tsum_nonneg fun k => (weightZ_pos k).le)
theorem bound_global (hb : PairBudget D b p e F A B) (hT : 0 ≤ T) (hH : H ≤ T/2)
    (ha : Offset T M a) (S : Finset ℕ) (x : ℝ) :
    ∑ q ∈ S, ‖diffAt D ψ p e F T H a q x‖ ≤
      amount p e A B M * Real.exp T * margin T H x := by
  let R := S.filter (fun q => 0 < q ∧ allowedModulus b p q)
  have hs : ∀ q ∈ R, 0 < q ∧ allowedModulus b p q := fun q hq => (mem_filter.mp hq).2
  have hz (q : ℕ) (hq : q ∈ S) (hn : q ∉ R) : taxQ b p T q = 0 := by
    rcases Nat.eq_zero_or_pos q with rfl|hp
    · exact taxQ_zero _ _ _
    have hh : ¬allowedModulus b p q := fun h => hn (mem_filter.mpr ⟨hq,hp,h⟩)
    simp [taxQ,hh]
  refine le_trans (le_of_eq ?_) ((bound_valid ψ hb hs hT hH ha x).trans_eq (by unfold amount;ring))
  symm
  apply sum_subset (show R ⊆ S from filter_subset _ _)
  intro q hq hn
  simp [diffAt,taken,response,clipped,hz q hq hn]
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Integration.Gaussian
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
variable {I J : Finset ℕ}
variable {U : ℝ} {ζ : DirichletCharacter ℂ q}
variable {k : ℤ} {S : Finset ℕ}
variable {E : Set ℕ} {d : ℝ}
variable {d₁ d₂ w δ : ℝ} {E₁ E₂ : Set ℕ} {P₁ P₂ : Ensemble}
variable {a : ℕ → ℝ} {M : ℝ}
lemma gauss_distance (hx : x ≤ X) (n : ℕ) :
    (X-Real.log n)^2 ≤ (x-Real.log n)^2 + X^2 := by
  nlinarith [sq_nonneg x,mul_nonneg (sub_nonneg.mpr hx) (Real.log_natCast_nonneg n)]
lemma gauss_price (hx : x ≤ X) (n : ℕ) :
    gauss (x-Real.log n) ≤ Real.exp (X^2)*gauss (X-Real.log n) := by
  rw [gauss,gauss,← Real.exp_add,Real.exp_le_exp]
  nlinarith [gauss_distance hx n]
lemma sound_le (s : Bool) (hx : x ≤ X) (n : ℕ) :
    ‖sound D initial s x n‖ ≤ Real.exp (X^2)*‖direct D X 0 n‖ := by
  rw [← sound_initial D s]
  simp only [sound,initial,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (gauss_pos _)]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (gauss_price hx n) (abs_nonneg _))
      (norm_nonneg _)) (norm_nonneg _))
  exact le_of_eq (by ring)
lemma marked_le (p : ℕ) (χ : DirichletCharacter ℂ q) (hx : x ≤ X) (n : ℕ) :
    ‖χ n * free D p initial (parity χ) x n‖ ≤ Real.exp (X^2)*‖direct D X 0 n‖ := by
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans ?_
  rw [free]
  split
  · exact sound_le D _ hx n
  rw [norm_zero]; positivity
lemma beam_cont (p : ℕ) (χ : DirichletCharacter ℂ q) :
    Continuous (beam D p initial χ) := by
  rw [continuous_iff_continuousAt]
  intro x
  refine ContinuousOn.continuousAt (continuousOn_tsum
    (f:=fun (n : ℕ) t => χ n * free D p initial (parity χ) t n)
    ?_ ((direct_sum D (x+1) 0).norm.mul_left (Real.exp ((x+1)^2))) ?_)
    (Iic_mem_nhds (lt_add_one x))
  · intro n
    by_cases h : n.Coprime p
    · simp only [free,ite_eq_left h,sound,initial]
      exact (continuous_const.mul (continuous_const.mul (continuous_const.mul
        (continuous_const.mul (continuous_ofReal.comp
          (gauss_cont.comp (continuous_id.sub continuous_const))))))).continuousOn
    simp only [free,ite_eq_right h,mul_zero]
    exact continuousOn_const
  exact fun n _ ht => marked_le D p χ ht n
def beamCap (X : ℝ) := ∑' n, Real.exp (X^2)*‖direct D X 0 n‖
lemma beamCap_nn (X : ℝ) : 0 ≤ beamCap D X := tsum_nonneg fun _ => by positivity
lemma beam_le (p : ℕ) (χ : DirichletCharacter ℂ q) (hx : x ≤ X) :
    ‖beam D p initial χ x‖ ≤ beamCap D X := by
  have hs := (marked_sum χ (free_sum D (valid_initial D) p (parity χ) x)).norm
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum
    (marked_le D p χ hx) ((direct_sum D X 0).norm.mul_left _))
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Integration.Cap
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
variable {I J : Finset ℕ}
variable {U : ℝ} {ζ : DirichletCharacter ℂ q}
variable {k : ℤ} {S : Finset ℕ}
variable {E : Set ℕ} {d : ℝ}
variable {d₁ d₂ w δ : ℝ} {E₁ E₂ : Set ℕ} {P₁ P₂ : Ensemble}
variable {a : ℕ → ℝ} {M : ℝ}
def filterCap (p : ℕ) (X : ℝ) :=
  ∑ i ∈ range 4, (‖localBack D p i‖ * ‖raw p‖^i) * beamCap D (X+i*Real.log p)
lemma filterCap_nn (p : ℕ) (X : ℝ) : 0 ≤ filterCap D p X :=
  sum_nonneg fun _ _ => mul_nonneg (by positivity) (beamCap_nn _ _)
lemma filter_le (p : ℕ) (χ : DirichletCharacter ℂ q) (hx : x ≤ X) :
    ‖filtered D p initial χ x‖ ≤ filterCap D p X := by
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul]
  exact mul_le_mul (coeffAt_price D p i q χ)
    (beam_le D p χ (add_le_add_left hx _)) (norm_nonneg _) (by positivity)
lemma filter_cont (p : ℕ) (χ : DirichletCharacter ℂ q) :
    Continuous (filtered D p initial χ) :=
  continuous_finsetSum (range 4) fun _i _ =>
    continuous_const.mul ((beam_cont D p χ).comp (continuous_id.add continuous_const))
def meanCap (p e : ℕ) (X : ℝ) :=
  ‖raw p ^ e‖ * (filterCap D p (X+e*Real.log p) * filterCap D p X)
lemma meanCap_nn (p e : ℕ) (X : ℝ) : 0 ≤ meanCap D p e X :=
  mul_nonneg (norm_nonneg _) (mul_nonneg (filterCap_nn _ _ _) (filterCap_nn _ _ _))
lemma summand_le (p e : ℕ) (h : b^2 ∣ q) (χ : DirichletCharacter ℂ q) (hx : x ≤ X) :
    ‖summand D ψ p e initial h χ x‖ ≤ meanCap D p e X := by
  rw [summand,meanCap,norm_mul,norm_mul,norm_pow (χ p),norm_mul,norm_conj]
  exact mul_le_mul
    (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (χ.norm_le_one _)))
    (mul_le_mul (filter_le D p χ (add_le_add_left hx _))
      (filter_le D p _ hx) (norm_nonneg _) (filterCap_nn _ _ _))
    (by positivity) (norm_nonneg _)
lemma average_le (p e : ℕ) (q : ℕ) (hx : x ≤ X) :
    ‖averaged D ψ p e initial q x‖ ≤ meanCap D p e X := by
  rw [averaged]
  split
  next h =>
    rw [norm_div,norm_natCast]
    apply (div_le_div_of_nonneg_right
      ((norm_sum_le _ _).trans (sum_le_card_nsmul _ _ (meanCap D p e X)
        (fun χ _ => summand_le D ψ p e h χ hx))) (by positivity)).trans
    rw [nsmul_eq_mul,mul_div_right_comm]
    exact mul_le_of_le_one_left (meanCap_nn _ _ _ _) (share_le q)
  rw [norm_zero];exact meanCap_nn _ _ _ _
lemma response_le (p e : ℕ) (T : ℝ) (q : ℕ) (hx : x ≤ X) :
    ‖response D ψ p e initial T x q‖ ≤ taxQ b p T q * meanCap D p e X := by
  rw [response,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (taxQ_nonneg _ _ _ _)]
  exact mul_le_mul_of_nonneg_left (average_le D ψ p e q hx) (taxQ_nonneg _ _ _ _)
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Integration.Arc
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
variable {I J : Finset ℕ}
variable {U : ℝ} {ζ : DirichletCharacter ℂ q}
variable {k : ℤ} {S : Finset ℕ}
variable {E : Set ℕ} {d : ℝ}
variable {d₁ d₂ w δ : ℝ} {E₁ E₂ : Set ℕ} {P₁ P₂ : Ensemble}
variable {a : ℕ → ℝ} {M : ℝ}
def arc (T H : ℝ) := Set.Icc (center T-H) (center T+H)
lemma mem_arc (T H x : ℝ) :
    x ∈ arc T H ↔ Active T H (fun _ => 0) q x := by
  rw [arc,Set.mem_Icc,Active,sub_zero,abs_le]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
lemma arc_volume (T : ℝ) (hH : 0 ≤ H) : volume.real (arc T H) = 2*H := by
  rw [arc,Real.volume_real_Icc_of_le (by linarith : center T - H ≤ center T + H)]
  ring
lemma summand_cont (p e : ℕ) (h : b^2 ∣ q) (χ : DirichletCharacter ℂ q) :
    Continuous (summand D ψ p e initial h χ) := by
  unfold summand
  exact continuous_const.mul
    ((continuous_star.comp ((filter_cont D p χ).comp (continuous_id.add continuous_const))).mul
      (filter_cont D p _))
lemma response_cont (p e : ℕ) (T : ℝ) (q : ℕ) :
    Continuous (fun x => response D ψ p e initial T x q) := by
  unfold response averaged
  by_cases h : b^2 ∣ q
  · simp only [dite_eq_left h]
    exact continuous_const.mul ((continuous_finsetSum _ fun χ _ =>
      summand_cont D ψ p e h χ).div_const _)
  simp only [dite_eq_right h]
  exact continuous_const
lemma measured_cont (p e : ℕ) (T : ℝ) :
    Continuous (measured D ψ p e initial T) := by
  rw [continuous_iff_continuousAt]
  intro x
  refine ContinuousOn.continuousAt (continuousOn_tsum
    (f:=fun q w => response D ψ p e initial T w q)
    (fun q => (response_cont D ψ p e T q).continuousOn)
    ((taxQ_sum b p T).mul_right (meanCap D p e (x+1))) ?_)
    (Iic_mem_nhds (lt_add_one x))
  exact fun q _ hw => response_le D ψ p e T q hw
lemma taken_eq (p e : ℕ) (F : (Bool → ℝ → ℂ)) (T H : ℝ) (q : ℕ) :
    taken D ψ p e F T H (fun _ => 0) q =
      (arc T H).indicator (fun x => response D ψ p e F T x q) := by
  ext1 x
  simp only [taken,Set.indicator,mem_arc (q:=q)]
lemma taken_int (p e : ℕ) (T H : ℝ) (q : ℕ) :
    Integrable (taken D ψ p e initial T H (fun _ => 0) q) := by
  rw [taken_eq]
  exact ((response_cont D ψ p e T q).integrableOn_Icc).integrable_indicator measurableSet_Icc
def collect (T H : ℝ) (v : ℝ → ℂ) := ∫ x in arc T H, v x
def averageOn (p e : ℕ) (T H : ℝ) := collect T H (measured D ψ p e initial T)
def totalAt (p e : ℕ) (T H : ℝ) (q : ℕ) :=
  ∫ x : ℝ, taken D ψ p e initial T H (fun _ => 0) q x
theorem collected (p e : ℕ) (T H : ℝ) :
    HasSum (totalAt D ψ p e T H) (averageOn D ψ p e T H) := by
  have hi (q : ℕ) : IntegrableOn (fun x => response D ψ p e initial T x q) (arc T H) :=
    (response_cont D ψ p e T q).integrableOn_Icc
  have he : Summable (fun q : ℕ => ∫ x in arc T H, ‖response D ψ p e initial T x q‖) := by
    refine Summable.of_norm_bounded
      (((taxQ_sum b p T).mul_right (meanCap D p e (center T+H))).mul_right
        (volume.real (arc T H))) fun q => ?_
    exact norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top
      (fun x hx => by rw [Real.norm_of_nonneg (norm_nonneg _)]
                      exact response_le D ψ p e T q hx.2)
  refine (hasSum_integral_of_summable_integral_norm hi he).congr_fun fun q => ?_
  rw [totalAt,taken_eq,arc,integral_indicator measurableSet_Icc]
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Integration.Turn
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
variable {I J : Finset ℕ}
variable {U : ℝ} {ζ : DirichletCharacter ℂ q}
variable {k : ℤ} {S : Finset ℕ}
variable {E : Set ℕ} {d : ℝ}
variable {d₁ d₂ w δ : ℝ} {E₁ E₂ : Set ℕ} {P₁ P₂ : Ensemble}
variable {a : ℕ → ℝ} {M : ℝ}
def axisAt (q p e : ℕ) := Adjoint.conductor q - e*Real.log p
lemma active_opposite (T H x : ℝ) (q p e : ℕ) :
    Active T H (displacement p e T) q x ↔
      Active T H (fun _ => 0) q (axisAt q p e-x) := by
  unfold Active displacement axisAt
  rw [show x-center T-(Adjoint.conductor q-2*center T-e*Real.log p) =
    -(Adjoint.conductor q-e*Real.log p-x-center T-0) by ring,abs_neg]
lemma reflect_response [NeZero b] (hi : Select.Suitable D b) (hc : ψ^3 = 1)
    (hp' : p.Prime) (e : ℕ) (T x : ℝ) (q : ℕ) :
    response D ψ⁻¹ p e (reverse D) T x q =
      ψ p ^ e * response D ψ p e initial T (axisAt q p e-x) q := by
  by_cases hq : q=0
  · simp [hq,response,taxQ_zero]
  let _ : NeZero q := ⟨hq⟩
  by_cases ha : allowedModulus b p q
  · have he := reflect_average D ψ hi (Select.extendBase ha.1) hc hp' e (axisAt q p e-x)
    rw [show opposite q p e (axisAt q p e-x) = x by unfold opposite axisAt;ring] at he
    rw [response,response,mul_left_comm,he]
  simp [response,taxQ,ha]
lemma reflect_taken [NeZero b] (hi : Select.Suitable D b) (hc : ψ^3 = 1)
    (hp' : p.Prime) (e : ℕ) (T H : ℝ) (q : ℕ) :
    taken D ψ⁻¹ p e (reverse D) T H (displacement p e T) q =
      fun x => ψ p ^ e * taken D ψ p e initial T H (fun _ => 0) q (axisAt q p e-x) := by
  ext1 x
  simp only [taken,active_opposite,reflect_response D ψ hi hc hp',mul_ite,mul_zero]
lemma reflect_int [NeZero b] (hi : Select.Suitable D b) (hc : ψ^3 = 1)
    (hp' : p.Prime) (e : ℕ) (T H : ℝ) (q : ℕ) :
    Integrable (taken D ψ⁻¹ p e (reverse D) T H (displacement p e T) q) := by
  rw [reflect_taken D ψ hi hc hp']
  exact ((taken_int D ψ p e T H q).comp_sub_left _).const_mul _
lemma reflect_total [NeZero b] (hi : Select.Suitable D b) (hc : ψ^3 = 1)
    (hp' : p.Prime) (e : ℕ) (T H : ℝ) (q : ℕ) :
    (∫ t, taken D ψ⁻¹ p e (reverse D) T H (displacement p e T) q t) =
      ψ p ^ e * totalAt D ψ p e T H q := by
  rw [reflect_taken D ψ hi hc hp',integral_const_mul,integral_sub_left_eq_self,totalAt]
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Integration.Collect
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
variable {I J : Finset ℕ}
variable {U : ℝ} {ζ : DirichletCharacter ℂ q}
variable {k : ℤ} {S : Finset ℕ}
variable {E : Set ℕ} {d : ℝ}
variable {d₁ d₂ w δ : ℝ} {E₁ E₂ : Set ℕ} {P₁ P₂ : Ensemble}
variable {a : ℕ → ℝ} {M : ℝ}
def edgeCost (p e : ℕ) (A B M : ℝ) := amount p e A B M * marginCost
def shortTotal (p e : ℕ) (F : (Bool → ℝ → ℂ)) (T H : ℝ) (q : ℕ) :=
  ∫ t : ℝ, clipped D ψ p e (window T H) F T q t
variable {D}
lemma PairBudget.edgeCost_nn (hb : PairBudget D b p e F A B) (M : ℝ) :
    0 ≤ edgeCost p e A B M := mul_nonneg (hb.amount_nn _) margin_cost_nn
lemma integrated_bound (hb : PairBudget D b p e F A B)
    (hT : 0 ≤ T) (hH : H ≤ T/2) (ha : Offset T M a)
    (hi : ∀ q, Integrable (taken D ψ p e F T H a q))
    (hj : ∀ q, Integrable (clipped D ψ p e (window T H) F T q))
    (S : Finset ℕ) :
    ‖∑ q ∈ S, ((∫ t, taken D ψ p e F T H a q t) - shortTotal D ψ p e F T H q)‖ ≤
      edgeCost p e A B M * Real.exp T := by
  have hd (q : ℕ) (_ : q ∈ S) : Integrable (diffAt D ψ p e F T H a q) := (hi q).sub (hj q)
  have he (q : ℕ) :
      (∫ t, taken D ψ p e F T H a q t) - shortTotal D ψ p e F T H q =
        ∫ t, diffAt D ψ p e F T H a q t := (integral_sub (hi q) (hj q)).symm
  simp_rw [he]
  rw [← integral_finsetSum S hd]
  apply (norm_integral_le_of_norm_le
    ((margin_int T H).const_mul (amount p e A B M * Real.exp T))
    (.of_forall fun x => (norm_sum_le _ _).trans (bound_global ψ hb hT hH ha S x))).trans_eq
  rw [integral_const_mul,margin_cost,edgeCost]
  ring
lemma combine_exact [NeZero b] (hi : Select.Suitable D b) (hc : ψ^3 = 1)
    (hp' : p.Prime) (hT : 0 ≤ T) (hH : H ≤ T/2)
    {A' B' : ℝ}
    (hb : PairBudget D b p e initial A B)
    (hb' : PairBudget D b p e (reverse D) A' B') (S : Finset ℕ) :
    ‖∑ q ∈ S, (ψ p ^ e * totalAt D ψ p e T H q - totalAt D ψ⁻¹ p e T H q)‖ ≤
      (edgeCost p e A' B' (e*Real.log p) + edgeCost p e A B 0) * Real.exp T := by
  have hv : ψ⁻¹ ^ 3 = 1 := by rw [inv_pow,hc,inv_one]
  have hh (q : ℕ) := preserved D ψ⁻¹ hv p e (window T H) T q
  have h₁ := integrated_bound ψ⁻¹ hb' hT hH (offset_reflected hp'.pos e T)
    (reflect_int D ψ hi hc hp' e T H) (fun q => (hh q).dual) S
  have h₂ := integrated_bound ψ⁻¹ hb hT hH (offset_flat T)
    (taken_int D ψ⁻¹ p e T H) (fun q => (hh q).input) S
  have he (q : ℕ) : shortTotal D ψ⁻¹ p e (reverse D) T H q =
    shortTotal D ψ⁻¹ p e initial T H q := (hh q).eq
  simp only [reflect_total D ψ hi hc hp',he] at h₁
  rw [add_mul]
  refine le_trans (le_of_eq ?_) ((norm_sub_le _ _).trans (add_le_add h₁ h₂))
  rw [← sum_sub_distrib]
  exact congrArg norm (sum_congr rfl fun q _ => (sub_sub_sub_cancel_right _ _ _).symm)
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Integration.Reflect
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
variable {I J : Finset ℕ}
variable {U : ℝ} {ζ : DirichletCharacter ℂ q}
variable {k : ℤ} {S : Finset ℕ}
variable {E : Set ℕ} {d : ℝ}
variable {d₁ d₂ w δ : ℝ} {E₁ E₂ : Set ℕ} {P₁ P₂ : Ensemble}
variable {a : ℕ → ℝ} {M : ℝ}
theorem comparison [NeZero b] (hi : Select.Suitable D b) (hc : ψ^3 = 1)
    (hp' : p.Prime) (e : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T H : ℝ, 0 ≤ T → H ≤ T/2 →
      ‖ψ p ^ e * averageOn D ψ p e T H - averageOn D ψ⁻¹ p e T H‖ ≤ C * Real.exp T := by
  obtain ⟨A,B,hb⟩ := pair_budget D hi (valid_initial D) initial_good p e
  obtain ⟨A',B',hb'⟩ := pair_budget D hi (valid_reverse D) (reverse_good D) p e
  refine ⟨edgeCost p e A' B' (e*Real.log p) + edgeCost p e A B 0, add_nonneg (hb'.edgeCost_nn _) (hb.edgeCost_nn _),fun T H hT hH => ?_⟩
  have h := ((collected D ψ p e T H).mul_left (ψ p^e)).sub (collected D ψ⁻¹ p e T H)
  exact le_of_tendsto h.norm (.of_forall (combine_exact ψ hi hc hp' hT hH hb hb'))
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Diagonal.Charge
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
variable {I J : Finset ℕ}
variable {U : ℝ} {ζ : DirichletCharacter ℂ q}
variable {k : ℤ} {S : Finset ℕ}
variable {E : Set ℕ} {d : ℝ}
variable {d₁ d₂ w δ : ℝ} {E₁ E₂ : Set ℕ} {P₁ P₂ : Ensemble}
variable {a : ℕ → ℝ} {M : ℝ}
def wtCost := 4 * maxWeight
lemma wtCost_pos : 0 < wtCost := mul_pos (by norm_num) maxWeight_pos
lemma wtq_quadratic (T : ℝ) (hn : 0 < n) :
    wtq T n * (Real.exp T+n)^2 ≤ wtCost * Real.exp T ^ 2 := by
  have hn' : (0:ℝ) < n := by positivity
  have hw : wtq T n ≤ maxWeight * Real.exp (-3*|Real.log n-T|) := by
    rw [wtq,ite_eq_right hn.ne']; exact W_bound _
  have h₁ : wtq T n ≤ maxWeight := hw.trans
    (mul_le_of_le_one_right maxWeight_pos.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (abs_nonneg _))))
  have h₂ : wtq T n * (n:ℝ)^2 ≤ maxWeight * Real.exp T ^ 2 := by
    apply (mul_le_mul_of_nonneg_right hw (sq_nonneg (n:ℝ))).trans
    conv_lhs => rhs; lhs; rw [← Real.exp_log hn']
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ maxWeight_pos.le
    rw [Real.exp_le_exp]
    push_cast
    linarith [le_abs_self (Real.log n - T),abs_nonneg (Real.log n - T)]
  unfold wtCost
  nlinarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (Real.exp T)),
    mul_nonneg (wtq_nonneg T n) (sq_nonneg (Real.exp T-n))]
def ripple (T : ℝ) (n : ℕ) := wtCost * Real.exp T ^2 / (Real.exp T+n)
lemma ripple_nonneg (T : ℝ) (n : ℕ) : 0 ≤ ripple T n := by
  have := wtCost_pos
  unfold ripple
  positivity
lemma wtq_step (T : ℝ) (n : ℕ) : wtq T (n+1) ≤ ripple T n - ripple T (n+1) := by
  have he : ripple T n - ripple T (n+1) =
      wtCost * Real.exp T ^ 2 / ((Real.exp T+n)*(Real.exp T+(↑(n+1:ℕ):ℝ))) := by
    unfold ripple
    push_cast
    field_simp
    ring
  rw [he,le_div_iff₀ (by positivity)]
  apply le_trans _ (wtq_quadratic T (Nat.succ_pos n))
  rw [sq (Real.exp T+(↑(n+1:ℕ):ℝ))]
  apply mul_le_mul_of_nonneg_left _ (wtq_nonneg _ _)
  gcongr
  omega
lemma window_sum_le (T : ℝ) : ∑' q, wtq T q ≤ wtCost * Real.exp T := by
  rw [← (wtq_sum T).sum_add_tsum_nat_add 1,sum_range_one,
    show wtq T 0 = 0 from rfl,zero_add]
  refine le_of_tendsto (((summable_nat_add_iff 1).mpr (wtq_sum T)).hasSum.tendsto_sum_nat)
    (.of_forall fun N => ?_)
  apply (sum_le_sum fun n _ => wtq_step T n).trans
  rw [sum_range_sub' (ripple T)]
  refine (sub_le_self _ (ripple_nonneg T N)).trans_eq ?_
  rw [ripple,Nat.cast_zero,add_zero]
  field_simp
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Diagonal.Dominate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
variable {I J : Finset ℕ}
variable {U : ℝ} {ζ : DirichletCharacter ℂ q}
variable {k : ℤ} {S : Finset ℕ}
variable {E : Set ℕ} {d : ℝ}
variable {d₁ d₂ w δ : ℝ} {E₁ E₂ : Set ℕ} {P₁ P₂ : Ensemble}
variable {a : ℕ → ℝ} {M : ℝ}
lemma bead_norm (x : ℝ) (n : ℕ) : ‖bead D ψ x n‖ = cleanTerm D b x n := by
  rw [bead_eq,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (round_nn _ _ _),cleanTerm]
  by_cases hn : n.Coprime b
  · rw [unit_at ψ hn,one_mul,ite_eq_left hn]
  rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hn),norm_zero,zero_mul,
    ite_eq_right hn]
lemma sieve_le (l : ℕ) (x : ℝ) :
    ‖sieve D ψ l x‖ ≤ ∑' n, cleanTerm D b x n := by
  have hs := (sieve_sum D ψ l x).norm
  refine (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun n => ?_) (clean_sum D b x))
  split
  · exact (bead_norm D ψ x n).le
  rw [norm_zero];exact clean_nn _ _ _ _
lemma clean_le (b : ℕ) (hx : x ≤ X) (n : ℕ) :
    cleanTerm D b x n ≤ Real.exp (X^2)*cleanTerm D b X n := by
  rw [cleanTerm,cleanTerm]
  split
  · rw [roundTerm,roundTerm]
    have he : Real.exp (-(x-Real.log n)^2) ≤ Real.exp (X^2) * Real.exp (-(X-Real.log n)^2) := by
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith [gauss_distance hx n]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (sq_nonneg mass))
      (grain_nn D n)).trans_eq (by ring)
  rw [mul_zero]
lemma bead_cont (n : ℕ) : Continuous (fun x => bead D ψ x n) := by
  simp only [bead_eq,roundTerm]
  fun_prop
lemma sieve_cont (l : ℕ) : Continuous (sieve D ψ l) := by
  rw [continuous_iff_continuousAt]
  intro x
  refine ContinuousOn.continuousAt (continuousOn_tsum
    (f:=fun (n : ℕ) t => if n.Coprime l then bead D ψ t n else 0)
    ?_ ((clean_sum D b (x+1)).mul_left (Real.exp ((x+1)^2))) ?_)
    (Iic_mem_nhds (lt_add_one x))
  · intro n
    by_cases h : n.Coprime l
    · simp only [ite_eq_left h]
      exact (bead_cont D ψ n).continuousOn
    simp only [ite_eq_right h]
    exact continuousOn_const
  intro n t ht
  refine le_trans ?_ (clean_le D b ht n)
  split
  · exact (bead_norm D ψ t n).le
  rw [norm_zero];exact clean_nn _ _ _ _
def GaussianBound (b : ℕ) (C : ℝ) :=
  0 ≤ C ∧ ∀ x, ∑' n, cleanTerm D b x n ≤ C
lemma bounded_gaussian [NeZero b] (hi : Select.Suitable D b) :
    ∃ C, GaussianBound D b C := clean_bound D hi
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Diagonal.Bounds
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
variable {I J : Finset ℕ}
variable {U : ℝ} {ζ : DirichletCharacter ℂ q}
variable {k : ℤ} {S : Finset ℕ}
variable {E : Set ℕ} {d : ℝ}
variable {d₁ d₂ w δ : ℝ} {E₁ E₂ : Set ℕ} {P₁ P₂ : Ensemble}
variable {a : ℕ → ℝ} {M : ℝ}
variable {D}
lemma residueAt_le (h : GaussianBound D b C) (p : ℕ) (T x : ℝ) (q : ℕ) :
    ‖residueAt D ψ p T x q‖ ≤ wtq T q * C := by
  rw [residueAt,norm_mul,norm_mul,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (taxQ_nonneg _ _ _ _),abs_of_nonneg (share_nn _)]
  exact mul_le_mul (taxQ_le _ _ _ _)
    ((mul_le_of_le_one_left (norm_nonneg _) (share_le _)).trans
      ((sieve_le D ψ _ _).trans (h.2 x)))
    (mul_nonneg (share_nn _) (norm_nonneg _)) (wtq_nonneg _ _)
lemma trace_cont (h : GaussianBound D b C) (p : ℕ) (T : ℝ) :
    Continuous (traceAt D ψ p T) := by
  refine continuous_tsum (f:=fun q x => residueAt D ψ p T x q)
    (fun q => ?_) ((wtq_sum T).mul_right C) (fun q x => residueAt_le ψ h p T x q)
  exact continuous_const.mul (continuous_const.mul (sieve_cont D ψ _))
lemma trace_bound (h : GaussianBound D b C) (p : ℕ) (T x : ℝ) :
    ‖traceAt D ψ p T x‖ ≤ wtCost * C * Real.exp T := by
  have hi := (wtq_sum T).mul_right C
  have hs := (Summable.of_norm_bounded hi (residueAt_le ψ h p T x)).norm
  refine ((norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (residueAt_le ψ h p T x) hi)).trans ?_
  rw [tsum_mul_right,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (window_sum_le T) h.1
lemma expected_cont (h : GaussianBound D b C) (p i j : ℕ) (T a : ℝ) :
    Continuous (fun w => expected D ψ p i j T (w+a)) := by
  by_cases he : i=j
  · simp only [expected,ite_eq_left he]
    exact continuous_const.mul ((trace_cont ψ h p T).comp
      ((continuous_id.add continuous_const).sub continuous_const))
  simp only [expected,ite_eq_right he]
  exact continuous_const
lemma main_cont (h : GaussianBound D b C) (p e : ℕ) (T : ℝ) :
    Continuous (mainAt D ψ p e T) := by
  unfold mainAt middle
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul (expected_cont ψ h p j (e+i) T _)
lemma collect_interval (g : ℝ → ℂ) (T : ℝ) (hH : 0 ≤ H) :
    collect T H g = ∫ x in center T-H..center T+H, g x := by
  rw [collect,arc,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le (by linarith)]
lemma collect_shift {g : ℝ → ℂ} (hc : Continuous g) (hg : ∀ x, ‖g x‖ ≤ C)
    (T a : ℝ) (hH : 0 ≤ H) :
    ‖collect T H (fun x => g (x+a)) - collect T H g‖ ≤ 2*C*|a| := by
  rw [collect_interval _ _ hH,collect_interval _ _ hH,intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_interval_sub_interval_comm'
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have hs (z : ℝ) : ‖∫ x in z..z+a, g x‖ ≤ C * |a| := by
    simpa only [add_sub_cancel_left] using
      intervalIntegral.norm_integral_le_of_norm_le_const (f:=g) (a:=z) (b:=z+a) (fun x _ => hg x)
  exact (norm_sub_le _ _).trans ((add_le_add (hs _) (hs _)).trans_eq (by ring))
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Diagonal.Approx
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
variable {I J : Finset ℕ}
variable {U : ℝ} {ζ : DirichletCharacter ℂ q}
variable {k : ℤ} {S : Finset ℕ}
variable {E : Set ℕ} {d : ℝ}
variable {d₁ d₂ w δ : ℝ} {E₁ E₂ : Set ℕ} {P₁ P₂ : Ensemble}
variable {a : ℕ → ℝ} {M : ℝ}
def Near (f g : ℝ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 ≤ T → ‖f T - g T‖ ≤ C * Real.exp T
namespace Near
variable {f g h i : ℝ → ℂ}
theorem refl (f : ℝ → ℂ) : Near f f :=
  ⟨0,le_rfl,fun T _ => by simp⟩
theorem congr (he : ∀ T, 0 ≤ T → f T = g T) : Near f g :=
  ⟨0,le_rfl,fun T ht => by simp only [he T ht,sub_self,norm_zero,zero_mul,le_refl]⟩
theorem symm (h : Near f g) : Near g f := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun T ht => (norm_sub_rev _ _).le.trans (h T ht)⟩
theorem trans (hf : Near f g) (hg : Near g h) : Near f h := by
  obtain ⟨A,hA,ha⟩ := hf
  obtain ⟨B,hB,hb⟩ := hg
  refine ⟨A+B,add_nonneg hA hB,fun T ht => ?_⟩
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (g T) _).trans (add_le_add (ha T ht) (hb T ht))
theorem scale (hf : Near f g) (c : ℂ) : Near (fun T => c*f T) (fun T => c*g T) := by
  obtain ⟨A,hA,ha⟩ := hf
  refine ⟨‖c‖*A,by positivity,fun T ht => ?_⟩
  rw [← mul_sub,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha T ht) (norm_nonneg _)
theorem cancel {c : ℂ} (hf : Near (fun T => c*f T) (fun T => c*g T)) (hc : c ≠ 0) :
    Near f g := by
  simpa only [inv_mul_cancel_left₀ hc] using hf.scale c⁻¹
theorem add (hf : Near f g) (hh : Near h i) :
    Near (fun T => f T+h T) (fun T => g T+i T) := by
  obtain ⟨A,hA,ha⟩ := hf
  obtain ⟨B,hB,hb⟩ := hh
  refine ⟨A+B,add_nonneg hA hB,fun T ht => ?_⟩
  rw [add_mul,add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add (ha T ht) (hb T ht))
theorem sub (hf : Near f g) (hh : Near h i) :
    Near (fun T => f T-h T) (fun T => g T-i T) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hh.scale (-1))
theorem vanish {c d : ℂ} (hf : Near (fun T => c*f T) (fun T => d*f T)) (hc : c ≠ d) :
    Near f (fun _ => 0) := by
  refine Near.cancel ?_ (sub_ne_zero.mpr hc)
  simpa only [sub_mul,sub_self,mul_zero] using hf.sub (Near.refl fun T => d*f T)
end Near
def centerMean (p e : ℕ) (T : ℝ) := averageOn D ψ p e T (T/10)
def centerMain (p e : ℕ) (T : ℝ) := collect T (T/10) (mainAt D ψ p e T)
def centerTrace (p : ℕ) (a T : ℝ) := collect T (T/10) (fun w => traceAt D ψ p T (w+a))
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Diagonal.Means
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
variable {I J : Finset ℕ}
variable {U : ℝ} {ζ : DirichletCharacter ℂ q}
variable {k : ℤ} {S : Finset ℕ}
variable {E : Set ℕ} {d : ℝ}
variable {d₁ d₂ w δ : ℝ} {E₁ E₂ : Set ℕ} {P₁ P₂ : Ensemble}
variable {a : ℕ → ℝ} {M : ℝ}
lemma short_arc (hT : 0 ≤ T) :
    Real.exp (-(1/16)*T) * (2*(T/10)) ≤ 4 := by
  rw [neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (1/16*T)]
theorem mean_main [NeZero b] (hi : Select.Suitable D b) (hp' : p.Prime) (e : ℕ) :
    Near (centerMean D ψ p e) (centerMain D ψ p e) := by
  obtain ⟨C,hC,hc⟩ := main_bound D ψ hp' (NeZero.pos b) e
  obtain ⟨B,hB⟩ := bounded_gaussian D hi
  refine ⟨C*4,by positivity,fun T hT => ?_⟩
  rw [centerMean,averageOn,centerMain,collect,collect,
    ← integral_sub (μ:=volume.restrict (arc T (T/10)))
      (f:=measured D ψ p e initial T) (g:=mainAt D ψ p e T)
      (measured_cont D ψ p e T).integrableOn_Icc (main_cont ψ hB p e T).integrableOn_Icc]
  have he (w : ℝ) (h : w ∈ arc T (T/10)) :
      ‖measured D ψ p e initial T w - mainAt D ψ p e T w‖ ≤
        C * (Real.exp T * Real.exp (-(1/16)*T)) := by
    have hh := h.2
    unfold center at hh
    exact (hc T w).trans (mul_le_mul_of_nonneg_left
      (baseLine_small hT (by linarith)) hC)
  refine (norm_setIntegral_le_of_norm_le_const (s:=arc T (T/10)) measure_Icc_lt_top he).trans ?_
  rw [arc_volume T (by positivity : 0 ≤ T/10)]
  have hh := mul_le_mul_of_nonneg_left (short_arc hT) (mul_nonneg hC (Real.exp_pos T).le)
  exact le_trans (le_of_eq (by ring)) (hh.trans_eq (by ring))
lemma near_trace [NeZero b] (hi : Select.Suitable D b) (p : ℕ) (a : ℝ) :
    Near (centerTrace D ψ p a) (centerTrace D ψ p 0) := by
  obtain ⟨C,hC⟩ := bounded_gaussian D hi
  have hn := hC.1
  have hW := wtCost_pos
  refine ⟨2 * (wtCost * C) * |a|,by positivity,fun T hT => ?_⟩
  simp only [centerTrace,add_zero]
  exact (collect_shift (trace_cont ψ hC p T) (trace_bound ψ hC p T) T a
    (by positivity : 0 ≤ T/10)).trans_eq (by ring)
lemma near_main [NeZero b] (hi : Select.Suitable D b) (hc : ψ^3 = 1)
    (hp' : p.Prime) (e : ℕ) :
    Near (fun T => ψ p ^ e * centerMain D ψ p e T) (centerMain D ψ⁻¹ p e) := by
  obtain ⟨C,hC,h⟩ := comparison D ψ hi hc hp' e
  have hm : Near (fun T => ψ p ^ e * centerMean D ψ p e T) (centerMean D ψ⁻¹ p e) :=
    ⟨C,hC,fun T ht => h T (T/10) ht (by linarith)⟩
  exact (((mean_main D ψ hi hp' e).symm.scale _).trans hm).trans
    (mean_main D ψ⁻¹ hi hp' e)
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Diagonal.Values
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
variable {I J : Finset ℕ}
variable {U : ℝ} {ζ : DirichletCharacter ℂ q}
variable {k : ℤ} {S : Finset ℕ}
variable {E : Set ℕ} {d : ℝ}
variable {d₁ d₂ w δ : ℝ} {E₁ E₂ : Set ℕ} {P₁ P₂ : Ensemble}
variable {a : ℕ → ℝ} {M : ℝ}
def cThree (p : ℕ) := -((p:ℂ)⁻¹ ^ 3)
def cTwo (p : ℕ) := coeff D p * (ψ p * (p:ℂ)⁻¹^2 + (p:ℂ)⁻¹^3)
theorem center_three [NeZero b] (hi : Select.Suitable D b) (hc : ψ^3 = 1)
    (h : p.Coprime b) (hL : ¬ p ∣ D.L) :
    Near (centerMain D ψ p 3) (fun T => cThree p * centerTrace D ψ p 0 T) := by
  refine Near.trans ?_ ((near_trace D ψ hi p (3*Real.log p)).scale (cThree p))
  refine Near.congr fun T _ => ?_
  simp only [centerMain,centerTrace,collect,main_three D ψ hc h hL,integral_const_mul,cThree]
theorem center_two [NeZero b] (hi : Select.Suitable D b) (hc : ψ^3 = 1)
    (h : p.Coprime b) (hL : ¬ p ∣ D.L) (hp' : p.Prime) :
    Near (centerMain D ψ p 2) (fun T => cTwo D ψ p * centerTrace D ψ p 0 T) := by
  have he := (((near_trace D ψ hi p (2*Real.log p)).scale (ψ p * (p:ℂ)⁻¹^2)).add
    ((near_trace D ψ hi p (3*Real.log p)).scale ((p:ℂ)⁻¹^3))).scale (coeff D p)
  refine Near.trans ?_ (he.trans ?_)
  · refine Near.congr fun T _ => ?_
    obtain ⟨C,hC⟩ := bounded_gaussian D hi
    have ht (a : ℝ) (c : ℂ) : IntegrableOn (fun w => c*traceAt D ψ p T (w+a))
        (arc T (T/10)) :=
      (continuous_const.mul ((trace_cont ψ hC p T).comp
        (continuous_id.add continuous_const))).integrableOn_Icc
    simp only [centerMain,centerTrace,collect,main_two D ψ hc h hL hp',integral_const_mul]
    rw [integral_add (μ:=volume.restrict (arc T (T/10)))
      (ht (2*Real.log p) (ψ p * (p:ℂ)⁻¹^2)) (ht (3*Real.log p) ((p:ℂ)⁻¹^3)),
      integral_const_mul,integral_const_mul]
  refine Near.congr fun T _ => ?_
  rw [cTwo]
  ring
theorem same_trace [NeZero b] (hi : Select.Suitable D b) (hc : ψ^3 = 1)
    (h : p.Coprime b) (hL : ¬ p ∣ D.L) (hp' : p.Prime) :
    Near (centerTrace D ψ p 0) (centerTrace D ψ⁻¹ p 0) := by
  have hv : ψ⁻¹ ^ 3 = 1 := by rw [inv_pow,hc,inv_one]
  have he := near_main D ψ hi hc hp' 3
  have hu := cube_at ψ hc p ((ZMod.isUnit_iff_coprime _ _).mpr h)
  simp only [hu,one_mul] at he
  have hp₀ : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp'.ne_zero
  exact ((((center_three D ψ hi hc h hL).symm.trans he).trans
    (center_three D ψ⁻¹ hi hv h hL))).cancel
      (neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hp₀)))
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Diagonal.Vanish
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
variable {I J : Finset ℕ}
variable {U : ℝ} {ζ : DirichletCharacter ℂ q}
variable {k : ℤ} {S : Finset ℕ}
variable {E : Set ℕ} {d : ℝ}
variable {d₁ d₂ w δ : ℝ} {E₁ E₂ : Set ℕ} {P₁ P₂ : Ensemble}
variable {a : ℕ → ℝ} {M : ℝ}
lemma inv_cube (hc : ψ^3 = 1) : ψ⁻¹ = ψ^2 :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_succ',hc])
lemma cTwo_difference (hc : ψ^3 = 1) (h : p.Coprime b) :
    ψ p ^ 2 * cTwo D ψ p - cTwo D ψ⁻¹ p =
      coeff D p * (1-ψ p ^ 2) * (p:ℂ)⁻¹^2 * (1-(p:ℂ)⁻¹) := by
  have hu := cube_at ψ hc p ((ZMod.isUnit_iff_coprime _ _).mpr h)
  rw [cTwo,cTwo,inv_cube ψ hc,MulChar.pow_apply' _ (by decide : 2 ≠ 0)]
  linear_combination (coeff D p * (p:ℂ)⁻¹^2) * hu
lemma cTwo_ne (hc : ψ^3 = 1) (h : p.Coprime b) (hp' : p.Prime)
    (hn : ψ p ≠ 1) (ha : coeff D p ≠ 0) :
    ψ p ^ 2 * cTwo D ψ p ≠ cTwo D ψ⁻¹ p := by
  apply sub_ne_zero.mp
  rw [cTwo_difference D ψ hc h]
  have h₁ : (1:ℂ) ≠ ψ p ^ 2 := by
    intro he
    have hu := cube_at ψ hc p ((ZMod.isUnit_iff_coprime _ _).mpr h)
    rw [pow_succ,← he,one_mul] at hu
    exact hn hu
  have h₂ : (1:ℂ) ≠ (p:ℂ)⁻¹ := by
    intro he
    exact hp'.ne_one (by exact_mod_cast (inv_eq_one.mp he.symm))
  have hp₀ : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp'.ne_zero
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha (sub_ne_zero.mpr h₁))
    (pow_ne_zero _ (inv_ne_zero hp₀))) (sub_ne_zero.mpr h₂)
theorem vanishing [NeZero b] (hi : Select.Suitable D b) (hc : ψ^3 = 1)
    (h : p.Coprime b) (hL : ¬ p ∣ D.L) (hp' : p.Prime)
    (hn : ψ p ≠ 1) (ha : coeff D p ≠ 0) :
    Near (centerTrace D ψ p 0) (fun _ => 0) := by
  have hv : ψ⁻¹ ^ 3 = 1 := by rw [inv_pow,hc,inv_one]
  have he := near_main D ψ hi hc hp' 2
  have hl := ((center_two D ψ hi hc h hL hp').symm.scale (ψ p ^ 2)).trans he
  have hr := (center_two D ψ⁻¹ hi hv h hL hp').trans
    ((same_trace D ψ hi hc h hL hp').symm.scale (cTwo D ψ⁻¹ p))
  apply Near.vanish (c:=ψ p ^ 2 * cTwo D ψ p) (d:=cTwo D ψ⁻¹ p) _ (cTwo_ne D ψ hc h hp' hn ha)
  simpa only [mul_assoc] using hl.trans hr
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Proportion.Projection
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
variable {S : Finset ℕ} {M : ℕ}
def atomOne (n : ℕ) : ℂ := if n=1 then 1 else 0
lemma atomOne_sum : Summable atomOne :=
  summable_of_ne_finset_zero (s:={1}) (fun n hn => by simp [atomOne,show n ≠ 1 by simpa using hn])
lemma atomOne_reduced (q : ℕ) : Quartic.reduced q atomOne atomOne = 1 := by
  rw [Quartic.reduced,tsum_eq_single (1,1)]
  · simp [Quartic.product,atomOne,Nat.ModEq.refl]
  rintro ⟨m,n⟩ hn
  by_cases hm : m=1
  · subst m
    simp [Quartic.product,atomOne,show n ≠ 1 from fun h => hn (by rw [h])]
  simp [Quartic.product,atomOne,hm]
lemma atomOne_masked (s : ℕ) (χ : DirichletCharacter ℂ q) :
    Select.masked s χ atomOne = 1 := by
  rw [Select.masked,tsum_eq_single 1]
  · simp [atomOne]
  intro n hn
  simp [atomOne,hn]
def part (b : ℕ) := (b.totient:ℝ)/b
lemma part_pos [NeZero b] : 0 < part b := by
  have := NeZero.pos b
  have := Nat.totient_pos.mpr (NeZero.pos b)
  unfold part;positivity
def census (b q : ℕ) (d : ℕ) : ℝ :=
  if b.Coprime (q/d) then (primitive d).card / (q.totient:ℝ) else 0
lemma census_nn (b q d : ℕ) : 0 ≤ census b q d := by
  rw [census]
  split <;> positivity
lemma census_self (b : ℕ) (hq : 0 < q) : census b q q = share q := by
  rw [census,Nat.div_self hq,ite_eq_left (Nat.coprime_one_right _),share]
lemma census_sum [NeZero b] (hq : 0 < q) (hb : b^2 ∣ q) :
    ∑ d ∈ q.divisors, census b q d = part b := by
  have he := Select.projection hq hb atomOne_sum atomOne_sum
  simp only [atomOne_reduced,mul_one,Select.sum_mobius,Select.pairSum,atomOne_masked,
    map_one,sum_const,nsmul_eq_mul] at he
  apply Complex.ofReal_injective
  simp only [ofReal_sum,census,apply_ite Complex.ofReal,ofReal_div,ofReal_natCast,ofReal_zero,part]
  exact he.symm
lemma share_part [NeZero b] (hq : 0 < q) (hb : b^2 ∣ q) : share q ≤ part b := by
  rw [← census_sum hq hb,← census_self b hq]
  exact single_le_sum (f:=census b q) (fun d _ => census_nn b q d) (Nat.mem_divisors_self _ hq.ne')
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Proportion.Drop
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
variable {S : Finset ℕ} {M : ℕ}
def baseQ (b : ℕ) := (b^2)^2
def Covers (b M : ℕ) := ∀ d : ℕ, 0 < d → d ≤ M → d ∣ b
def penaltyAt (M d : ℕ) : ℝ := if M < d then (d.totient:ℝ)⁻¹ else 0
lemma baseQ_pos [NeZero b] : 0 < baseQ b := by have := NeZero.pos b; unfold baseQ;positivity
lemma baseQ_dvd (b v : ℕ) : b^2 ∣ baseQ b * v := by
  exact (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (dvd_mul_right _ _)
lemma penaltyAt_nn (M d : ℕ) : 0 ≤ penaltyAt M d := by
  rw [penaltyAt];split <;> positivity
lemma dropped_census [NeZero b] (hq : 0 < q) (hq' : b^2 ∣ q) (hd : d ∣ q)
    (hc : b.Coprime d) :
    census b q (q/d) ≤ part b * (d.totient:ℝ)⁻¹ := by
  have hp := Nat.pos_of_dvd_of_pos hd hq
  have hu := Nat.div_pos (Nat.le_of_dvd hq hd) hp
  have ht : q/(q/d) = d := by
    calc
      _ = (q/d * d)/(q/d) := by rw [Nat.div_mul_cancel hd]
      _ = d := Nat.mul_div_cancel_left _ hu
  rw [census,ht,ite_eq_left hc]
  have hv := share_part hu (Select.retained hq' hd hc)
  rw [share,div_le_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hu)] at hv
  have hw : (d.totient:ℝ) * (q/d).totient ≤ q.totient := by
    exact_mod_cast (Nat.totient_super_multiplicative d (q/d)).trans_eq (by rw [Nat.mul_div_cancel' hd])
  have h₁ : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hp
  rw [← div_eq_mul_inv,div_le_div_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hq) h₁]
  refine (mul_le_mul_of_nonneg_right hv h₁.le).trans ?_
  rw [mul_assoc,mul_comm _ (d.totient:ℝ)]
  exact mul_le_mul_of_nonneg_left hw part_pos.le
lemma census_bound [NeZero b] (hc : Covers b M) (hv : 0 < v)
    (hd : d ∈ (baseQ b*v).divisors) :
    census b (baseQ b*v) (baseQ b*v/d) ≤
      (if d=1 then share (baseQ b*v) else 0) +
      (if d ∣ v then part b * penaltyAt M d else 0) := by
  have hq := Nat.mul_pos (baseQ_pos (b:=b)) hv
  have hd' := Nat.dvd_of_mem_divisors hd
  have hp := Nat.pos_of_mem_divisors hd
  by_cases he : d=1
  · subst d
    rw [Nat.div_one,census_self b hq,ite_eq_left rfl]
    exact le_add_of_nonneg_right (ite_nonneg (mul_nonneg part_pos.le (penaltyAt_nn M _)) le_rfl)
  rw [ite_eq_right he,zero_add]
  by_cases hu : b.Coprime d
  · have hl : M < d := lt_of_not_ge fun h => he (Nat.eq_one_of_dvd_coprimes hu
      (hc d hp h) (dvd_refl _))
    have hu' : d.Coprime (baseQ b) := (hu.symm.pow_right 2).pow_right 2
    rw [ite_eq_left (hu'.dvd_of_dvd_mul_left hd'),penaltyAt,ite_eq_left hl]
    exact dropped_census hq (baseQ_dvd _ _) hd' hu
  have ht : (baseQ b*v)/(baseQ b*v/d) = d := by
    calc
      _ = (baseQ b*v/d*d)/(baseQ b*v/d) := by rw [Nat.div_mul_cancel hd']
      _ = d := Nat.mul_div_cancel_left _ (Nat.div_pos (Nat.le_of_dvd hq hd') hp)
  rw [census,ht,ite_eq_right hu]
  exact ite_nonneg (mul_nonneg part_pos.le (penaltyAt_nn M _)) le_rfl
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

end Ogp01AnglesTypicalProof
