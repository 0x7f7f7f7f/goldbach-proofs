import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitRow
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchWalkGap

namespace AdjacentPair.Projective
open Finset
open scoped Classical
noncomputable section

/-- One progression mask. Its divisor c may itself be a product c₀*h. -/
structure DualBox (q d Z c : ℕ) (B H U P W Y : ℝ)
    (R L : Finset ℕ) (K I : Finset ℤ) (α : ℕ → ℕ → ℤ → ℂ) : Prop where
  qpos : 0 < q
  cpos : 0 < c
  dunit : d.Coprime q
  zunit : Z.Coprime q
  bscale : 1 ≤ B
  height : 1 ≤ H
  length : 1/2 ≤ U
  scale : 0 < P
  width : 1 ≤ W
  cost : 1 ≤ Y
  b : ∀ b ∈ R, B ≤ b ∧ (b:ℝ) ≤ 2*B ∧ b.Coprime q
  l : ∀ l ∈ L, U/(2*B) ≤ l ∧ (l:ℝ) ≤ 2*U/B ∧ c ∣ l
  k : ∀ k ∈ K, k.natAbs.Coprime q ∧ |(k:ℝ)| ≤ H*W
  i : ∀ i ∈ I, i ≠ 0 ∧ |(i:ℝ)| ≤ U*P/B^2*W
  amp : ∀ b ∈ R, ∀ l ∈ L, ∀ k ∈ K, ‖α b l k‖ ≤ 1
  ltau : ∀ l ∈ L, (l.divisors.card:ℝ) ≤ Y
  itau : ∀ i ∈ I, (i.natAbs.divisors.card:ℝ) ≤ Y

def dualVector (q d Z : ℕ) (R L : Finset ℕ) (K : Finset ℤ)
    (α : ℕ → ℕ → ℤ → ℂ) (i : ℤ) :=
  ∑ b ∈ R, ∑ l ∈ L, ∑ k ∈ K, α b l k * dualSum q l (k*d) (b*Z) i

namespace Dual

variable {q l w : ℕ} {u v : ℤ}

lemma cast_unit (q : ℕ) (u : ℤ) : IsUnit (u:ZMod q) ↔ u.natAbs.Coprime q := by
  rw [← ZMod.isUnit_iff_coprime]
  rcases le_total 0 u with h|h
  · rw [← Int.cast_natCast (R := ZMod q),Int.natCast_natAbs,abs_of_nonneg h]
  rw [← Int.cast_natCast (R := ZMod q),Int.natCast_natAbs,abs_of_nonpos h,Int.cast_neg]
  exact ⟨fun hu => hu.neg,fun hu => by simpa using hu.neg⟩

lemma progression (q w : ℕ) [NeZero q] (z : ZMod q) (g : ℕ → ℂ) :
    (∑ a ∈ range (q*w) with ((a:ℕ):ZMod q) = z, g a) =
      ∑ j ∈ range w, g (z.val+q*j) := by
  have hq := NeZero.pos q
  have hz := z.val_lt
  symm
  apply sum_bij (fun j _ => z.val+q*j)
  · intro j hj
    have h := Nat.mul_le_mul_left q (mem_range.mp hj)
    rw [Nat.mul_succ] at h
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), by simp⟩
  · exact fun i _ j _ h => Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel h)
  · intro a ha
    obtain ⟨hm,he⟩ := mem_filter.mp ha
    have hh : z.val = a % q := by rw [← he,ZMod.val_natCast]
    exact ⟨a/q,mem_range.mpr ((Nat.div_lt_iff_lt_mul hq).mpr
      (by rw [mul_comm];exact mem_range.mp hm)),by rw [hh,Nat.mod_add_div]⟩
  exact fun _ _ => rfl

lemma congruence (hu : IsUnit (u:ZMod q)) (v : ℤ) (a : ℕ) :
    (q:ℤ) ∣ u*a-v ↔ (a:ZMod q) = (u:ZMod q)⁻¹ * v := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
    sub_eq_zero,← hu.mul_right_inj (c := (u:ZMod q)⁻¹ * v),← mul_assoc,
    ZMod.mul_inv_of_unit _ hu,one_mul]


lemma congr_card (q l : ℕ) [NeZero q] (hu : IsUnit (u:ZMod q)) (v : ℤ) :
    (dualResidues q l u v).card ≤ l := by
  let z := (u:ZMod q)⁻¹ * v
  have hs : dualResidues q l u v ⊆ (range (q*l)).filter (fun a : ℕ => (a:ZMod q) = z) := by
    intro d hd
    obtain ⟨hd,h⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_range.mpr (mem_residues.mp hd).1,(congruence hu v d).mp h⟩
  have hh := progression q l z (fun _ => (1:ℂ))
  simp only [sum_const,nsmul_eq_mul,mul_one,card_range] at hh
  exact (card_le_card hs).trans_eq (by exact_mod_cast hh)

end Dual

lemma dual_sum_zero {q l : ℕ} {u : ℤ} (hq : 0 < q) (_hl : 0 < l)
    (hu : u.natAbs.Coprime q) (v : ℤ) : ‖dualSum q l u v 0‖ ≤ (l:ℝ) := by
  have hn : NeZero q := ⟨hq.ne'⟩
  simpa [dualSum] using
    (Nat.cast_le (α := ℝ)).mpr (Dual.congr_card q l ((Dual.cast_unit q u).mpr hu) v)


namespace Dual
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma sum_period (w : ℕ) [NeZero w] (i : ℤ) :
    ∑ j ∈ range w, wave ((i:ℝ)*j/w) = if (w:ℤ) ∣ i then (w:ℂ) else 0 := by
  have hh := Kl.char_sum w (i:ZMod w)
  rw [Kl.full_range] at hh
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd] at hh
  rw [← hh]
  exact sum_congr rfl fun j _ => by simpa using wave_residue w (i*j)

lemma sum_slice (q w : ℕ) [NeZero q] [NeZero w] (z : ZMod q) (i : ℤ) :
    (∑ a ∈ range (q*w) with ((a:ℕ):ZMod q) = z, wave ((i:ℝ)*a/((q*w:ℕ):ℝ))) =
      if (w:ℤ) ∣ i then (w:ℂ)*ZMod.stdAddChar ((↑(i/(w:ℤ)):ZMod q)*z) else 0 := by
  have hh (j : ℕ) : wave ((i:ℝ)*(↑(z.val+q*j:ℕ))/((q*w:ℕ):ℝ)) =
      wave ((i:ℝ)*j/w) * wave ((i:ℝ)*z.val/((q*w:ℕ):ℝ)) := by
    rw [← wave_add]
    congr 1
    push_cast
    field_simp [NeZero.ne q,NeZero.ne w]
    ring
  rw [progression]
  simp_rw [hh]
  rw [← sum_mul,sum_period]
  split
  · rename_i hi
    have he : (i:ℝ) = ↑(i/(w:ℤ))*(w:ℝ) := by exact_mod_cast (Int.ediv_mul_cancel hi).symm
    rw [he,Nat.cast_mul,show (↑(i/(w:ℤ)):ℝ)*w*z.val/((q:ℝ)*w) =
      (↑((i/(w:ℤ))*z.val:ℤ):ℝ)/q by push_cast;field_simp [NeZero.ne w],
      wave_residue,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  exact zero_mul _

variable {q l : ℕ} {u v : ℤ}

lemma unit_of_congr (hv : IsUnit (v:ZMod q)) {d : ℕ} (h : (q:ℤ) ∣ u*d-v) :
    IsUnit (u:ZMod q) ∧ d.Coprime q := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
    sub_eq_zero] at h
  have h' : IsUnit ((u:ZMod q) * d) := h.symm ▸ hv
  exact ⟨isUnit_of_mul_isUnit_left h',
    (ZMod.isUnit_iff_coprime _ _).mp (isUnit_of_mul_isUnit_right h')⟩

lemma unit_sum [NeZero q] [NeZero l] (hv : IsUnit (v:ZMod q)) (u i : ℤ) :
    dualSum q l u v i =
      ∑ a ∈ l.divisors, (μ a:ℂ) *
        ∑ d ∈ range (q*l) with a ∣ d,
          if (q:ℤ) ∣ u*(d:ℤ)-v then wave ((i:ℝ)*d/((q*l:ℕ):ℝ)) else 0 := by
  let g (d : ℕ) := if (q:ℤ) ∣ u*(d:ℤ)-v then wave ((i:ℝ)*d/((q*l:ℕ):ℝ)) else 0
  have ht : dualSum q l u v i =
      ∑ d ∈ range (q*l), (if d.Coprime l then (1:ℂ) else 0) * g d := by
    rw [dualSum,dualResidues,residues,sum_filter,sum_filter]
    apply sum_congr rfl
    intro d _
    unfold g
    by_cases h : (q:ℤ) ∣ u*(d:ℤ)-v
    · have hc := (unit_of_congr hv h).2
      simp only [h,↓reduceIte,Nat.coprime_mul_iff_right,and_iff_right hc,ite_mul,one_mul,zero_mul]
    · simp [h]
  rw [ht]
  simp_rw [Kl.coprime_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [mul_sum,sum_filter]
  apply sum_congr rfl
  intro d _
  unfold g
  split <;> simp

def color (q a : ℕ) (u v : ℤ) := (((u:ZMod q)*a)⁻¹) * v

lemma term_eq [NeZero q] [NeZero l] (hu : IsUnit (u:ZMod q)) (hv : IsUnit (v:ZMod q))
    {a : ℕ} (ha : a ∈ l.divisors) (i : ℤ) :
    (∑ d ∈ range (q*l) with a ∣ d,
      if (q:ℤ) ∣ u*(d:ℤ)-v then wave ((i:ℝ)*d/((q*l:ℕ):ℝ)) else 0) =
      if a.Coprime q ∧ (↑(l/a:ℕ):ℤ) ∣ i then
        (↑(l/a:ℕ):ℂ)*ZMod.stdAddChar ((↑(i/(↑(l/a:ℕ):ℤ)):ZMod q) * color q a u v)
      else 0 := by
  have ha' := Nat.dvd_of_mem_divisors ha
  have hq := NeZero.pos q
  have hp := Nat.pos_of_mem_divisors ha
  have hw : 0 < l/a := Nat.div_pos (Nat.le_of_dvd (NeZero.pos l) ha') hp
  have hw' : NeZero (l/a) := ⟨hw.ne'⟩
  have hd : a ∈ (q*l).divisors :=
    Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right ha' _,NeZero.ne _⟩
  rw [Kl.sum_divisor hd,Nat.mul_div_assoc q ha']
  by_cases h : a.Coprime q
  · have h1 : IsUnit (↑(u*a:ℤ):ZMod q) := by
      rw [Int.cast_mul,Int.cast_natCast]
      exact hu.mul ((ZMod.isUnit_iff_coprime _ _).mpr h)
    simp only [and_iff_right h]
    rw [← sum_slice q (l/a) (color q a u v) i,sum_filter]
    apply sum_congr rfl;intro d _
    have he := congruence h1 v d
    rw [Int.cast_mul,Int.cast_natCast,mul_assoc] at he
    simp only [Nat.cast_mul,he,color]
    split
    · congr 1
      have h2 : (l:ℝ) = (a:ℝ)*(↑(l/a:ℕ):ℝ) := by exact_mod_cast (Nat.mul_div_cancel' ha').symm
      rw [h2]
      field_simp
    rfl
  rw [ite_eq_right (not_and_of_not_left _ h)]
  apply sum_eq_zero
  intro d _
  apply ite_eq_right
  intro hc
  exact h ((unit_of_congr hv hc).2.of_dvd_left (dvd_mul_right _ _))

def layers (q l : ℕ) (i : ℤ) :=
  l.divisors.filter fun a : ℕ => a.Coprime q ∧ (↑(l/a:ℕ):ℤ) ∣ i

theorem expansion [NeZero q] [NeZero l] (hu : IsUnit (u:ZMod q)) (hv : IsUnit (v:ZMod q)) (i : ℤ) :
    dualSum q l u v i =
      ∑ a ∈ layers q l i,
        (μ a:ℂ) * (↑(l/a:ℕ):ℂ) *
          ZMod.stdAddChar ((↑(i/(↑(l/a:ℕ):ℤ)):ZMod q) * color q a u v) := by
  rw [unit_sum hv,layers,sum_filter]
  apply sum_congr rfl
  intro a ha
  rw [term_eq hu hv ha,mul_ite,mul_zero,mul_assoc]

end Dual
end
end AdjacentPair.Projective
