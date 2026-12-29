import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.Complex.Basic
import Conjectures.TriangleLogSaving.Hd03.Sieving
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

-- UnitDef
section
namespace HD03.Unit

/-- A probability law on one good pair of boxes, exactly uniform on small units. -/
structure GoodWeights (B : ℕ) (T U : Finset ℕ) (ht hu : ℝ) (W : ℕ → ℕ → ℝ) : Prop where
  bounds : ∀ t ∈ T, ∀ u ∈ U, 0 ≤ W t u ∧ W t u ≤ 1000 / (ht * hu)
  mass : (∑ t ∈ T, ∑ u ∈ U, W t u) = 1
  uniform : ∀ (k : ℕ) [NeZero k], k ≤ B → ∀ f : ZMod k → ℂ,
    (∑ t ∈ T, ∑ u ∈ U, (W t u : ℂ) * f ((t * u : ℕ) : ZMod k)) =
      (∑ v : (ZMod k)ˣ, f v) / (Nat.totient k : ℂ)

end HD03.Unit
end

-- UnitPeriod
section
open Finset DirichletCharacter
open scoped Classical ComplexConjugate
noncomputable section
namespace HD03.Unit

private theorem zero_block {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (hχ : χ ≠ 1) (a : ℕ) :
    (∑ k ∈ range m, χ ((a + k : ℕ) : ZMod m)) = 0 := by
  rw [← MulChar.sum_eq_zero_of_ne_one hχ]
  refine sum_bij (fun k _ => ((a + k : ℕ) : ZMod m)) (fun _ _ => mem_univ _) ?_ ?_
    (fun _ _ => rfl)
  · intro i hi j hj he
    simp only [Nat.cast_add, add_right_inj] at he
    have hv := congrArg ZMod.val he
    rwa [ZMod.val_natCast_of_lt (mem_range.mp hi), ZMod.val_natCast_of_lt (mem_range.mp hj)] at hv
  · intro b _
    refine ⟨(b - a).val, mem_range.mpr (ZMod.val_lt _), ?_⟩
    rw [Nat.cast_add, ZMod.natCast_zmod_val, add_sub_cancel]

private theorem zero_blocks {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (hχ : χ ≠ 1) (a q : ℕ) :
    (∑ k ∈ range (q * m), χ ((a + k : ℕ) : ZMod m)) = 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, sum_range_add, ih, zero_add]
    simp_rw [← add_assoc]
    exact zero_block χ hχ _

theorem period_bound {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (hχ : χ ≠ 1) (a b : ℕ) :
    ‖∑ n ∈ Ico a b, χ (n : ZMod m)‖ ≤ (m : ℝ) := by
  rw [sum_Ico_eq_sum_range, ← Nat.div_add_mod' (b-a) m, sum_range_add, zero_blocks χ hχ,
    zero_add]
  refine (norm_sum_le _ _).trans ?_
  apply (sum_le_sum (g := fun _ => (1 : ℝ)) (fun _ _ => χ.norm_le_one _)).trans
  simpa using (Nat.cast_le (α := ℝ)).mpr (Nat.mod_lt (b - a) (NeZero.pos m)).le

private theorem ceilDiv_le {d : ℕ} (hd : 0 < d) (a x : ℕ) :
    (a + d - 1) / d ≤ x ↔ a ≤ d * x := by
  rw [Nat.div_le_iff_le_mul hd, Nat.mul_comm x]
  omega

theorem sum_multiple (f : ℕ → ℂ) {d : ℕ} (hd : 0 < d) (a b : ℕ) :
    (∑ n ∈ (Ico a b).filter (d ∣ ·), f n) =
    ∑ k ∈ Ico ((a+d-1)/d) ((b+d-1)/d), f (d*k) := by
  have hcoe (k : ℕ) :
      d*k ∈ (Ico a b).filter (d ∣ ·) ↔ k ∈ Ico ((a+d-1)/d) ((b+d-1)/d) := by
    simp only [mem_filter, mem_Ico, dvd_mul_right, and_true, ceilDiv_le hd, ← not_le]
  symm
  refine sum_bij (fun k _ => d*k) (fun k hk => (hcoe k).mpr hk)
    (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hd he) ?_ (fun _ _ => rfl)
  intro n hn
  obtain ⟨k, rfl⟩ := (mem_filter.mp hn).2
  exact ⟨k, (hcoe k).mp hn, rfl⟩

end HD03.Unit
end
end

-- UnitChars
section
open Finset DirichletCharacter
open scoped Classical ComplexConjugate
noncomputable section
namespace HD03.Unit

variable {P : ℕ} [NeZero P]

def small (P L : ℕ) [NeZero P] : Finset (DirichletCharacter ℂ P) :=
  univ.filter fun χ => χ.conductor ≤ L

theorem mem_small {L : ℕ} {χ : DirichletCharacter ℂ P} :
    χ ∈ small P L ↔ χ.conductor ≤ L := by simp [small]

theorem one_small {L : ℕ} (hL : 1 ≤ L) : (1 : DirichletCharacter ℂ P) ∈ small P L :=
  mem_small.mpr (by rwa [conductor_one])

theorem card_small (P L : ℕ) [NeZero P] : (small P L).card ≤ L^2 := by
  let S (k : ℕ) : Finset (DirichletCharacter ℂ P) :=
    if h : k ∣ P then (univ : Finset (DirichletCharacter ℂ k)).image (changeLevel h) else ∅
  have sub : small P L ⊆ (Icc 1 L).biUnion S := by
    intro χ hχ
    refine mem_biUnion.mpr ⟨χ.conductor, mem_Icc.mpr
      ⟨Nat.pos_of_ne_zero χ.conductor_ne_zero, mem_small.mp hχ⟩, ?_⟩
    dsimp [S]
    rw [dite_eq_left χ.conductor_dvd_level]
    exact mem_image.mpr ⟨χ.primitiveCharacter, mem_univ _, χ.changeLevel_primitiveCharacter⟩
  have hcard : ∀ k ∈ Icc 1 L, (S k).card ≤ L := by
    intro k hk
    have h0 : NeZero k := ⟨Nat.ne_of_gt (mem_Icc.mp hk).1⟩
    dsimp only [S]
    split
    · apply card_image_le.trans
      rw [card_univ, ← Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity]
      exact (Nat.totient_le k).trans (mem_Icc.mp hk).2
    · simp
  calc
    _ ≤ ∑ k ∈ Icc 1 L, (S k).card := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _k ∈ Icc 1 L, L := sum_le_sum hcard
    _ = L^2 := by simp [Nat.card_Icc, pow_two]

theorem coprime_level {L n : ℕ} (h : ∀ k : ℕ, 1 ≤ k → k ≤ L → k.Coprime n) :
    n.Coprime (Nat.factorial L) := by
  apply Nat.coprime_of_dvd
  intro p hp hpn hpf
  have hh := h p hp.pos (hp.dvd_factorial.mp hpf)
  exact hp.not_dvd_one (hh.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hpn)

def rep (χ : DirichletCharacter ℂ P) (n : ℕ) :=
  χ.primitiveCharacter (n : ZMod χ.conductor)

omit [NeZero P] in
theorem rep_eq {n : ℕ} (χ : DirichletCharacter ℂ P) (hn : n.Coprime P) :
    rep χ n = χ (n : ZMod P) := by
  simpa [rep] using χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime

theorem div_small {L : ℕ} {χ ψ : DirichletCharacter ℂ P}
    (hχ : χ ∈ small P L) (hψ : ψ ∈ small P L) : χ * ψ⁻¹ ∈ small P (L^2) := by
  apply mem_small.mpr
  have a := Nat.pos_of_ne_zero χ.conductor_ne_zero
  have b := Nat.pos_of_ne_zero ψ.conductor_ne_zero
  have h := χ.conductor_mul_dvd_lcm_conductor ψ⁻¹
  rw [conductor_inv] at h
  rw [pow_two]
  exact (Nat.le_of_dvd (Nat.lcm_pos a b) h).trans ((Nat.lcm_le_mul a b).trans
    (Nat.mul_le_mul (mem_small.mp hχ) (mem_small.mp hψ)))

end HD03.Unit
end
end

-- UnitCross
section
open Finset DirichletCharacter
open scoped Classical ComplexConjugate
noncomputable section
namespace HD03.Unit

variable {P : ℕ} [NeZero P]

private theorem lifted_pair {m n : ℕ} (χ : DirichletCharacter ℂ m)
    (ψ : DirichletCharacter ℂ n) (x : ℕ) :
    ((changeLevel (Nat.dvd_lcm_left m n) χ * (changeLevel (Nat.dvd_lcm_right m n) ψ)⁻¹)
      (x : ZMod (Nat.lcm m n))) = χ (x : ZMod m) * conj (ψ (x : ZMod n)) := by
  by_cases hx : x.Coprime (Nat.lcm m n)
  · rw [MulChar.mul_apply, ← MulChar.star_apply']
    have hχ := changeLevel_eq_cast_of_dvd' χ (Nat.dvd_lcm_left m n) hx.isCoprime
    have hψ := changeLevel_eq_cast_of_dvd' ψ (Nat.dvd_lcm_right m n) hx.isCoprime
    simp only [Int.cast_natCast] at hχ hψ
    rw [hχ, hψ]
    rfl
  · rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hx)]
    by_cases hm : x.Coprime m
    · have hn : ¬ x.Coprime n := by
        intro h
        exact hx ((hm.mul_right h).of_dvd_right (Nat.lcm_dvd (dvd_mul_right _ _)
          (dvd_mul_left _ _)))
      rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hn), map_zero, mul_zero]
    · rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hm), zero_mul]

omit [NeZero P] in
private theorem primitive_distinct {χ ψ : DirichletCharacter ℂ P} (hne : χ ≠ ψ) :
    (changeLevel (Nat.dvd_lcm_left χ.conductor ψ.conductor) χ.primitiveCharacter *
      (changeLevel (Nat.dvd_lcm_right χ.conductor ψ.conductor) ψ.primitiveCharacter)⁻¹) ≠ 1 := by
  intro h
  have hd := Nat.lcm_dvd χ.conductor_dvd_level ψ.conductor_dvd_level
  have he := congrArg (changeLevel hd) (mul_inv_eq_one.mp h)
  rw [← changeLevel_trans, ← changeLevel_trans, changeLevel_primitiveCharacter,
    changeLevel_primitiveCharacter] at he
  exact hne he

theorem cross_bound {L : ℕ} {χ ψ : DirichletCharacter ℂ P}
    (hχ : χ ∈ small P L) (hψ : ψ ∈ small P L) (hne : χ ≠ ψ)
    {d : ℕ} (hd : 0 < d) (a b : ℕ) :
    ‖∑ n ∈ (Ico a b).filter (d ∣ ·), rep χ n * conj (rep ψ n)‖ ≤ (L:ℝ)^2 := by
  let m := Nat.lcm χ.conductor ψ.conductor
  have hc := Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hp := Nat.pos_of_ne_zero ψ.conductor_ne_zero
  have hm : 0 < m := Nat.lcm_pos hc hp
  let : NeZero m := ⟨hm.ne'⟩
  let ρ : DirichletCharacter ℂ m :=
    changeLevel (Nat.dvd_lcm_left _ _) χ.primitiveCharacter *
      (changeLevel (Nat.dvd_lcm_right _ _) ψ.primitiveCharacter)⁻¹
  have eq (x : ℕ) : rep χ x * conj (rep ψ x) = ρ (x : ZMod m) :=
    (lifted_pair χ.primitiveCharacter ψ.primitiveCharacter x).symm
  simp_rw [eq]
  rw [sum_multiple _ hd]
  simp_rw [Nat.cast_mul, map_mul]
  rw [← Finset.mul_sum, norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (ρ.norm_le_one _)).trans
  apply (period_bound ρ (primitive_distinct hne) _ _).trans
  rw [← Nat.cast_pow, Nat.cast_le, pow_two]
  exact (Nat.lcm_le_mul hc hp).trans (Nat.mul_le_mul (mem_small.mp hχ) (mem_small.mp hψ))

theorem system (P B : ℕ) [NeZero P] :
    Box.CharacterFamily B (fun χ : ↥(small P (B^2)) => rep χ.1) where
  card_le := by
    rw [Fintype.card_coe]
    rw [show (4:ℕ) = 2*2 by rfl, pow_mul]
    exact card_small P (B^2)
  norm_le χ n := χ.1.primitiveCharacter.norm_le_one _
  cross χ ψ hne d hd A H _ _ := by
    rw [show (4:ℕ) = 2*2 by rfl, pow_mul, ← Nat.cast_pow]
    exact cross_bound χ.2 ψ.2 (fun h => hne (Subtype.ext h)) hd _ _

end HD03.Unit
end
end

-- UnitEnergy
section
open Finset DirichletCharacter
open scoped Classical ComplexConjugate
noncomputable section
namespace HD03.Unit

variable {P : ℕ} [NeZero P]

def freq (T : Finset ℕ) (χ : DirichletCharacter ℂ P) : ℂ :=
  (∑ t ∈ T, χ (t : ZMod P)) / (T.card : ℂ)

omit [NeZero P] in
theorem freq_one {T : Finset ℕ} (hT : 0 < T.card)
    (ht : ∀ t ∈ T, t.Coprime P) : freq T (1 : DirichletCharacter ℂ P) = 1 := by
  have eq : (∑ t ∈ T, (1 : DirichletCharacter ℂ P) (t : ZMod P)) = (T.card : ℂ) := by
    calc
      _ = ∑ _t ∈ T, (1 : ℂ) :=
        sum_congr rfl fun t h => MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr (ht t h))
      _ = _ := by simp
  rw [freq, eq, div_self (by exact_mod_cast hT.ne')]

theorem energy {L : ℕ} (hL : 1 ≤ L) {T : Finset ℕ} (ht : ∀ t ∈ T, t.Coprime P)
    {a c d : ℝ} (ha : 0 < a) (hc : 0 < c) (hd : 0 ≤ d)
    (hcard : c*a ≤ (T.card:ℝ))
    (hB : (∑ j : ↥(small P L), ‖∑ t ∈ T, rep j.1 t‖^2) ≤
      (T.card:ℝ) * (d*a)) :
    (∑ χ ∈ (small P L).erase 1, ‖freq T χ‖^2) ≤ d/c - 1 := by
  have ht0 : 0 < (T.card:ℝ) := lt_of_lt_of_le (mul_pos hc ha) hcard
  have ht1 : 0 < T.card := by exact_mod_cast ht0
  have hsum : (∑ χ ∈ small P L, ‖∑ t ∈ T, χ (t : ZMod P)‖^2) ≤
      (T.card:ℝ) * (d*a) := by
    rw [← sum_attach (small P L), attach_eq_univ]
    apply le_trans (le_of_eq _) hB
    exact sum_congr rfl fun χ _ => by
      congr 2
      exact sum_congr rfl fun t h => (rep_eq χ.1 (ht t h)).symm
  rw [le_sub_iff_add_le, ← show ‖freq T (1 : DirichletCharacter ℂ P)‖^2 = (1:ℝ) by
    rw [freq_one ht1 ht, norm_one, one_pow], sum_erase_add _ _ (one_small hL)]
  simp only [freq, norm_div, Complex.norm_natCast, div_pow]
  rw [← Finset.sum_div, div_le_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ hc]
  calc
    _ ≤ (T.card:ℝ) * (d*a) * c := mul_le_mul_of_nonneg_right hsum hc.le
    _ = d * T.card * (c*a) := by ring
    _ ≤ d * T.card * T.card := mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = _ := by ring

def pair (T U : Finset ℕ) (χ : DirichletCharacter ℂ P) := freq T χ * freq U χ

theorem pair_bound {T U : Finset ℕ} {L : ℕ}
    (ht : (∑ χ ∈ (small P L).erase 1, ‖freq T χ‖^2) ≤ 2.02/0.99 - 1)
    (hu : (∑ χ ∈ (small P L).erase 1, ‖freq U χ‖^2) ≤ 1/0.81 - 1) :
    (∑ χ ∈ (small P L).erase 1, ‖pair T U χ‖) ≤ 99/200 := by
  let S := (small P L).erase 1
  have h : (∑ χ ∈ S, ‖freq T χ‖ * ‖freq U χ‖)^2 ≤
      (2.02/0.99 - 1) * (1/0.81 - 1) := by
    apply (sum_mul_sq_le_sq_mul_sq S (fun χ => ‖freq T χ‖) (fun χ => ‖freq U χ‖)).trans
    exact mul_le_mul ht hu (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  simp only [pair, norm_mul]
  change (∑ χ ∈ S, ‖freq T χ‖ * ‖freq U χ‖) ≤ _
  nlinarith

end HD03.Unit
end
end
