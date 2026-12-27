import Mathlib
import Conjectures.CenterManuscripts.HqqDenominatorGuard.Congruences
import Conjectures.CenterManuscripts.HqqDenominatorGuard.RationalPoints
import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi

namespace HqqSupport
noncomputable section

def sextic (x : ℚ) := (x^2-1)*(x^2-9)*(x^2-25)
def oddPart (x : ℚ) : ℕ :=
  ∏ p ∈ ((sextic x).num.natAbs.primeFactors.filter fun p =>
    25 < p ∧ Odd ((sextic x).num.natAbs.factorization p)), p

def Cover (T : ℚ → Prop) (x : ℚ) : Prop :=
  ∃ (r : Fin 6 → ℚ) (v : ℚ), v ≠ 0 ∧
    (∀ j, r j ≠ 0 ∧ T (r j)) ∧ ∏ j, r j = sextic x * v^2

variable {ι : Type} {p : ℕ}

lemma even_product [Fact p.Prime] (r : ι → ℚ) (s : Finset ι)
    (h : ∀ i, r i ≠ 0 ∧ Even (padicValRat p (r i))) :
    Even (padicValRat p (∏ i ∈ s, r i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hn : ∏ j ∈ s, r j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => (h j).1
    rw [Finset.prod_insert hi, padicValRat.mul (h i).1 hn]
    exact (h i).2.add ih

lemma odd_num {q : ℚ} (hp : p.Prime) (hm : p ∈ q.num.natAbs.primeFactors)
    (ho : Odd (q.num.natAbs.factorization p)) : Odd (padicValRat p q) := by
  have hn := Nat.dvd_of_mem_primeFactors hm
  have hd : ¬p ∣ q.den := fun h =>
    hp.not_dvd_one (by simpa only [q.reduced] using Nat.dvd_gcd hn h)
  rw [padicValRat_def, padicValInt, Nat.multiplicity_eq_zero_iff.mpr (.inr (.inr hd))]
  rw [Nat.factorization_def _ hp] at ho
  obtain ⟨t,ht⟩ := ho
  exact ⟨t,by omega⟩

theorem divisor {T : ℚ → Prop} {x : ℚ} (h : Cover T x) (n : ℕ)
    (hT : ∀ r, T r → ∀ p : ℕ, p.Prime → 25 < p → Odd (padicValRat p r) → p ∣ n) :
    oddPart x ∣ n := by
  obtain ⟨r,v,hv,hr,he⟩ := h
  refine Finset.prod_primes_dvd n (fun p hp =>
    Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)) ?_
  intro p hp
  obtain ⟨hm,h25,ho⟩ := Finset.mem_filter.mp hp
  have hpr := Nat.prime_of_mem_primeFactors hm
  let _ : Fact p.Prime := ⟨hpr⟩
  have hodd := odd_num hpr hm ho
  have hx : sextic x ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at he
    exact (Finset.prod_ne_zero_iff.mpr fun j _ => (hr j).1) he
  by_contra hn
  have heven : ∀ j, r j ≠ 0 ∧ Even (padicValRat p (r j)) := by
    refine fun j => ⟨(hr j).1, ?_⟩
    by_contra hne
    exact hn (hT _ (hr j).2 p hpr h25 (Int.not_even_iff_odd.mp hne))
  have hprod := even_product r Finset.univ heven
  rw [he,padicValRat.mul hx (pow_ne_zero 2 hv),padicValRat.pow] at hprod
  obtain ⟨u,hu⟩ := hprod
  obtain ⟨t,ht⟩ := hodd
  omega

end
end HqqSupport

namespace HqqSupport
noncomputable section

variable {ι : Type} [Fintype ι]

lemma clear_grid (β : ι → ℚ) :
    ∃ (M B : ℕ) (n : ι → ℕ), 0 < M ∧ ∀ i, (n i : ℚ) = (B : ℚ) + β i * M := by
  classical
  let M := ∏ i, (β i).den
  have hp : 0 < M := Finset.prod_pos fun i _ => (β i).den_pos
  have he (i : ι) : ∃ z : ℤ, (z : ℚ) = β i * M := by
    obtain ⟨a,ha⟩ := (show (β i).den ∣ M from
      Finset.dvd_prod_of_mem (fun j => (β j).den) (Finset.mem_univ i))
    refine ⟨(β i).num*a, ?_⟩
    rw [ha, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num, Int.cast_mul, Int.cast_natCast]
  choose z hz using he
  let B := ∑ i, (z i).natAbs
  refine ⟨M,B,fun i => ((B:ℤ)+z i).toNat,hp,fun i => ?_⟩
  have hle : (z i).natAbs ≤ B := Finset.single_le_sum
    (f := fun j => (z j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h₀ : 0 ≤ (B:ℤ)+z i := by omega
  dsimp only
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h₀, Int.cast_add, hz, Int.cast_natCast]

def Pattern (c : ℕ) : Prop :=
  ∀ k N₀ : ℕ, 3 ≤ k →
    ∃ a d : ℕ, N₀ ≤ a ∧ 1 ≤ d ∧
      ∀ j ∈ Finset.range k, (a+j*d).Prime ∧ (a+j*d) % 312 = c

lemma grid {c : ℕ} (hp : Pattern c) (β : ι → ℚ) :
    ∃ (s D : ℚ), D ≠ 0 ∧ ∀ i, ∃ p : ℕ, p.Prime ∧ 25 < p ∧ p % 312 = c ∧ (s+β i)*D = p := by
  obtain ⟨M,B,n,hM,hn⟩ := clear_grid β
  let k := 3 + ∑ i, n i
  obtain ⟨a,d,ha,hd,h⟩ := hp k 26 (by dsimp [k]; omega)
  have hn₀ : (M:ℚ)*d ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hM.ne')
    (Nat.cast_ne_zero.mpr (by omega))
  refine ⟨(a+B*(d:ℚ))/((M:ℚ)*d), (M:ℚ)*d, hn₀, fun i => ?_⟩
  have hle : n i ≤ ∑ j, n j :=
    Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  obtain ⟨h₁,h₂⟩ := h (n i) (Finset.mem_range.mpr (by dsimp [k]; omega))
  refine ⟨a+n i*d, h₁, by omega, h₂, ?_⟩
  rw [add_mul, div_mul_cancel₀ _ hn₀, Nat.cast_add, Nat.cast_mul, hn]
  ring

def theta : Fin 6 → ℚ := ![-1,1,-3,3,-5,5]

lemma six (x D : ℚ) : (∏ j, ((x + theta j) * D)) = sextic x * (D^3)^2 := by
  simp [Fin.prod_univ_succ,theta,sextic]
  ring

theorem covers {c : ℕ} (hp : Pattern c) (β : ι → ℚ) {T : ℚ → Prop}
    (hT : ∀ p : ℕ, p.Prime → 25 < p → p % 312 = c → T p) :
    ∃ s : ℚ, ∀ i, Cover T (s+β i) := by
  obtain ⟨s,D,hD,he⟩ := grid hp (fun j : ι × Fin 6 => β j.1+theta j.2)
  refine ⟨s, fun i => ⟨fun j => ((s+β i)+theta j)*D, D^3, pow_ne_zero _ hD,
    fun j => ?_, six _ _⟩⟩
  obtain ⟨p,hpr,h25,hm,hp'⟩ := he (i,j)
  dsimp only at hp' ⊢
  rw [add_assoc,hp']
  exact ⟨Nat.cast_ne_zero.mpr hpr.ne_zero,hT _ hpr h25 hm⟩

end
end HqqSupport

namespace HqqPrimes

open Filter Finset
open scoped Topology

/-- Put the prime number theorem for progressions in the counting convention
of the relative Green–Tao theorem, allowing any decision procedure for P. -/
private theorem normalizedCount {q a : ℕ} [NeZero q] (ha : a.Coprime q)
    (P : ℕ → Prop) [DecidablePred P] (hP : ∀ p, P p ↔ p.Prime ∧ p ≡ a [MOD q]) :
    Tendsto (fun X : ℕ => (((Icc 1 X).filter P).card : ℝ) * Real.log X / X)
      atTop (𝓝 (q.totient : ℝ)⁻¹) := by
  refine ((Nat.tendsto_card_prime_modEq_mul_log_div_atTop ha).comp
    tendsto_natCast_atTop_atTop).congr fun X => ?_
  simp only [Function.comp_apply, Nat.floor_natCast]
  have heq : (Ioc 0 X).filter (fun p => p.Prime ∧ p ≡ a [MOD q]) =
      (Icc 1 X).filter P := by
    ext p
    simp only [mem_filter, mem_Ioc, mem_Icc, hP, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
  rw [heq]

/-- Every reduced residue class accounts for at least half its limiting
share of the primes for all sufficiently large counting bounds. -/
theorem relativeDensity {q a : ℕ} [NeZero q] (ha : a.Coprime q) (hlt : a < q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ X₀ : ℕ, ∃ X : ℕ, 2 ≤ X ∧ X₀ ≤ X ∧
      δ * (((Icc 1 X).filter Nat.Prime).card : ℝ) ≤
        (((Icc 1 X).filter (fun p => p.Prime ∧ p % q = a)).card : ℝ) := by
  let δ := (q.totient : ℝ)⁻¹ / 2
  have hφ : 0 < (q.totient : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q)))
  have hall := normalizedCount (q := 1) (a := 0) (by decide) Nat.Prime
    (fun p => by simp [Nat.modEq_one])
  have hclass := normalizedCount ha (fun p => p.Prime ∧ p % q = a)
    (fun p => by simp [Nat.ModEq, Nat.mod_eq_of_lt hlt])
  have hlt' : δ * ((1 : ℕ).totient : ℝ)⁻¹ < (q.totient : ℝ)⁻¹ := by
    simpa [δ, Nat.totient_one] using half_lt_self hφ
  refine ⟨δ, half_pos hφ, fun X₀ => ?_⟩
  obtain ⟨X, hX, hX₀, h⟩ := ((eventually_ge_atTop 2).and
    ((eventually_ge_atTop X₀).and ((hall.const_mul δ).eventually_lt hclass hlt'))).exists
  have hx : 1 < (X : ℝ) := by exact_mod_cast hX
  refine ⟨X, hX, hX₀, ?_⟩
  rw [← mul_div_assoc, ← mul_assoc] at h
  exact (le_of_mul_le_mul_right
    ((div_le_div_iff_of_pos_right (zero_lt_one.trans hx)).mp h.le) (Real.log_pos hx))

end HqqPrimes

namespace HqqPrimes

/-- Arbitrarily long progressions of primes in either selected class modulo 312,
with a prescribed lower bound on the initial term. -/
theorem progression {c : ℕ} (hc : c = 17 ∨ c = 173) (k N₀ : ℕ) (hk : 3 ≤ k) :
    ∃ (a d : ℕ), N₀ ≤ a ∧ 1 ≤ d ∧
      ∀ j ∈ Finset.range k, (a + j * d).Prime ∧ (a + j * d) % 312 = c := by
  refine Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.2
    (fun p => p.Prime ∧ p % 312 = c) (fun _ hp => hp.1) ?_ k N₀ hk
  have hcop : c.Coprime 312 := by rcases hc with rfl|rfl <;> decide
  convert! relativeDensity hcop (by omega)

end HqqPrimes

namespace HqqProjection
noncomputable section

open HqqField HqqGlobal HqqFilter HqqSupport HqqContact HqqSparse
open scoped Classical

def shifts (q : ℚ) (P : G) : Fin 4 → ℚ :=
  ![0, q^15, (P.xRep 0).re, (P.xRep 0).im]

/-- The only quantified variables are curve points and elements of fixed
number fields. In particular the integer index is absent. -/
def Input (τ : Test) (m : ℤ) (Q : G) (q : ℚ) : Prop :=
  ∃ A : G, ∃ s : ℚ, ∀ j : Fin 4,
    Cover (Stage τ m Q (m • A) q) (s + shifts q (m • A) j)

variable {τ : Test} {m n : ℤ} {Q : G}

theorem full {c : ℕ} (hc : c = 17 ∨ c = 173) (hp : Pattern c) (H : Sufficient τ c) (hg : Generated m Q)
    (hq : ¬ IsOfFinAddOrder Q) (hd : ∃ T : G, T+T = Q)
    (hn : n ≠ 0) : Input τ m Q n := by
  obtain ⟨A,hA⟩ := (hg (n • Q)).mpr ⟨n,rfl⟩
  refine ⟨A,?_⟩
  rw [hA]
  exact covers hp _ (fun p hp' h25 hm => complete H hg hq hd hn hp' h25 (by omega) hm)

theorem certificate (hsafe : Safe τ) (hg : Generated m Q) :
    Certified oddPart D Q (Input τ m Q) := by
  rintro q ⟨A,s,h⟩
  obtain ⟨n,hn⟩ := (hg _).mp ⟨A,rfl⟩
  rw [← hn] at h
  have h₁ (j : Fin 4) : Hits oddPart q n (s + shifts q (n • Q) j) := by
    apply divisor (h j)
    intro r hstage p hp h25 ho
    exact Int.natCast_dvd.mp (sound hsafe hg hstage hp h25 ho)
  refine ⟨n,s,_,_, HqqCurve.rational_coordinates ((n • Q).xRep 0), ?_,h₁ 1,h₁ 2,h₁ 3⟩
  simpa only [shifts, Matrix.cons_val_zero, add_zero] using h₁ 0

theorem fixed (hsafe : Safe τ) {B : ℝ} (hm : Price oddPart B) :
    ∃ (m : ℤ) (Q : G), Generated m Q ∧ ¬IsOfFinAddOrder Q ∧
      (∃ T : G, T+T=Q) ∧ {q : ℚ | Input τ m Q q ∧ ¬ ∃ z : ℤ, (z:ℚ) = q}.Finite := by
  obtain ⟨m,P,_,hp,hg⟩ := HqqCurve.rank_one
  have hP : ¬IsOfFinAddOrder ((2:ℤ) • P) := by
    apply injective_zsmul_iff_not_isOfFinAddOrder.mp
    intro a b h
    change a • (2:ℤ) • P = b • (2:ℤ) • P at h
    rw [← mul_smul, ← mul_smul] at h
    exact mul_right_cancel₀ two_ne_zero (injective_zsmul_iff_not_isOfFinAddOrder.mpr hp h)
  obtain ⟨k,hk,he⟩ := certified_errors hm D _ hP
  let Q : G := k • (2:ℤ) • P
  have hgen : Generated ((k*2)*(m:ℤ)) Q := by
    have hg' := HqqCurve.multiply hg (k*2)
    rw [mul_smul k (2:ℤ) P] at hg'
    exact hg'
  refine ⟨_,Q,hgen,?_,⟨k • P,?_⟩, he _ (certificate hsafe hgen)⟩
  · apply injective_zsmul_iff_not_isOfFinAddOrder.mp
    intro a b h
    change a • k • (2:ℤ) • P = b • k • (2:ℤ) • P at h
    rw [← mul_smul a k, ← mul_smul b k] at h
    exact mul_right_cancel₀ hk (injective_zsmul_iff_not_isOfFinAddOrder.mpr hP h)
  · change k • P + k • P = k • (2:ℤ) • P
    rw [two_zsmul, zsmul_add]

end
end HqqProjection
