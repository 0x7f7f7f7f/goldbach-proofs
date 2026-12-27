import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.LabelsCM
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.ThreeLevels

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from WordLengths and LowPowers in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


namespace NineCM.Word
open Finset
open scoped Classical
noncomputable section

def Residue.real {K : Type*} [Field K] (ρ : Residue K) : Cubic81.Word.Residue K :=
  ⟨ρ.map.comp incl, by rw [AddMonoidHom.comp_apply,incl_one,ρ.one],
    by intro x y; simp only [AddMonoidHom.comp_apply, incl_mul,ρ.mul]⟩

variable {U ι : Type*} [Fintype U] {v : U → Cubic81.Triple} {t : ℝ}
  {q m s n k N l : ℕ} {u : Cubic81.Triple} {z : Triple}

theorem local_scale {K : Type*} [Field K] {ρ : Residue K}
    (h : ρ.real.Long t q m u) (H : Cubic81.Word.Window t q v)
    (hz : ρ.map z ≠ 0) (hm : 0 < m) (hq : Cubic81.Word.scaleGood t q)
    (hb : Cubic81.Word.Budget n q s (Fintype.card U)) (hf : (n+2)^6 * (33275*q^2) ≤ Fintype.card U * m) :
    (H.alphabet hq hb).Local (fun x => ρ.map (prod z (incl (v x)))) := by
  refine ⟨?_,33275*q^2/m,?_,?_⟩
  · intro x y he
    rw [ρ.mul,ρ.mul,← mul_add,← map_add,← map_add,H.true_opp he,map_zero,map_zero,mul_zero]
  · intro b
    apply le_trans _ (h.fiber H (z:=Cubic81.one) (by rw [ρ.real.one];exact one_ne_zero) hm hq.1 (b / ρ.map z))
    apply Finset.card_le_card
    intro x hx
    obtain ⟨h₀,h₁⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨h₀,?_⟩
    rw [Cubic81.one_prod,eq_div_iff hz,← h₁,ρ.mul,mul_comm]
    rfl
  · apply Nat.le_of_mul_le_mul_right _ hm
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans hf

variable {α : Type*} [Nonempty U] {X : ℕ → α → U} {T : Finset α}
variable {K : ι → Type*} [∀ i, Field (K i)] {ρ : ∀ i, Residue (K i)}

def tags (ρ : ∀ i, Residue (K i)) (z : Triple) (v : U → Cubic81.Triple) (x : U) (i : ι) :=
  (ρ i).map (prod z (incl (v x)))

structure Suitable (v : U → Cubic81.Triple) (ρ : ∀ i, Residue (K i)) (z : Triple)
    (t : ℝ) (q s l m : ℕ) (u : Cubic81.Triple) : Prop where
  window : Cubic81.Word.Window t q v
  good : Cubic81.Word.scaleGood t q
  budget : Cubic81.Word.Budget l q s (Fintype.card U)
  long : ∀ i, (ρ i).real.Long t q m u
  displacement : ∀ i, (ρ i).map z ≠ 0
  positive : 0 < m
  room : (l+2)^6 * (33275*q^2) ≤ Fintype.card U * m

open CubicCount

theorem Suitable.compressed [Fintype ι] [DecidableEq ι] [∀ i,Fintype (K i)]
    (h : Suitable v ρ z t q s l m u) (hB : 0 < reciprocalSum K)
    (hN : n ≤ l) (a : ℝ) (hn : n = 2*k)
    (hinj : ∀ x ∈ T, ∀ y ∈ T, (∀ i < n, X i x = X i y) → x = y)
    (hz : ∀ x ∈ T, ∑ i ∈ range n, v (X i x) = 0) :
    a^n * ((∑ x ∈ T, ((origins (tags ρ z v) n (fun i => X i x)).card:ℝ)) /
      Fintype.card (∀ i, K i)) ≤
      ((n:ℝ)+2)^2 * Alphabet.weightMax n (Real.exp (-(reciprocalSum K))) *
        (Alphabet.decay n (Fintype.card U) a (Real.exp (-(reciprocalSum K))))^k := by
  have hf : (n+2)^6 * (33275*q^2) ≤ Fintype.card U * m := by
    apply le_trans _ h.room
    gcongr
  exact (h.window.alphabet h.good (h.budget.mono hN)).normalized_compressed_zero
    (tag:=tags ρ z v) a hB (fun i => local_scale (h.long i) h.window
      (h.displacement i) h.positive h.good (h.budget.mono hN) hf) hn hinj
    (fun x hx => h.window.vanishes h.good _ (hz x hx))


end
end NineCM.Word

namespace NineCM.Low
open Finset CubicCount Cubic81.Small
open scoped Classical
noncomputable section


variable {Γ H U ι : Type*} [AddCommGroup Γ] [Fintype Γ] [Fintype H]
variable [Fintype ι] [DecidableEq ι] {K : ι → Type*} [∀ i, Field (K i)]
  [∀ i, Fintype (K i)] [Fintype U] [Nonempty U]

variable (S : Steps Γ (∀ i, K i) U) {ρ : ∀ i, Word.Residue (K i)} {z : Triple} {u : Cubic81.Triple}
  {n k l q s m : ℕ} {a t : ℝ}

omit [Fintype Γ] [Fintype U] in
theorem starts_eq (htag : ∀ x, S.tag (S.val x) = Word.tags ρ z S.val x)
    (w : Fin n → U) :
    (univ.filter fun x => S.pass (safe K) x w) =
      origins (Word.tags ρ z S.val) n (fun i => atRank (Equiv.refl _) i w) := by
  ext x
  simp [Steps.pass,safe,origins,htag]

theorem compressed_mean (ha : 0 ≤ a) (hw : S.NoWrap l)
    (htag : ∀ x, S.tag (S.val x) = Word.tags ρ z S.val x)
    (hS : Word.Suitable S.val ρ z t q s l m u) (hB : 0 < reciprocalSum K)
    (hn : n ≤ l) (hp : 0 < n) (hk : n = 2*k) :
    diagMean (S.restrict a (safe K) ^ n) ≤
      ((n:ℝ)+2)^2 * Alphabet.weightMax n (Real.exp (-(reciprocalSum K))) *
        (Alphabet.decay n (Fintype.card U) a (Real.exp (-(reciprocalSum K))))^k := by
  unfold diagMean
  simp only [S.diag_coeff_norm ha _ _ hw hn hp,← mul_sum,S.count_starts,starts_eq S htag,
    mul_div_assoc]
  exact hS.compressed (X:=fun i w => atRank (Equiv.refl _) i w)
    hB hn a hk (fun _ _ _ _ => atRank_injective _)
    (fun _ hw' => S.loops_total hw')

variable   (W : Steps Γ (∀ i, K i) U)

theorem test_diag (ha : 0 ≤ a) (hw : W.NoWrap l)
    (htag : ∀ x, W.tag (W.val x) = Word.tags ρ z W.val x)
    (hS : Word.Suitable W.val ρ z t q s l m u) (hB : 0 < reciprocalSum K)
    (P : Test) (hP : P.len ≤ l) :
    diagMean (W.test a P (safe K)) ≤
      P.traceCost (Fintype.card U) a (Real.exp (-(reciprocalSum K))) := by
  have hk : 2*P.k ≤ l := (Nat.mul_le_mul_left 2 (Nat.le_add_right P.k P.J)).trans hP
  have hk' : 0 < 2*P.k := Nat.mul_pos (by decide) P.pos
  exact W.positive_diag ha (safe K) P.radius P.level (P.rate_nn _ _ _)
    (compressed_mean W ha hw htag hS hB hk hk' rfl)
    (W.full_single ha hw hS.window hS.good hS.budget P hP)

theorem select_tests {α : Type*} (I : Finset α) (P : α → Test) (d ε : α → ℝ)
    (ha : 0 ≤ a) (hw : W.NoWrap l)
    (htag : ∀ x, W.tag (W.val x) = Word.tags ρ z W.val x)
    (hS : Word.Suitable W.val ρ z t q s l m u) (hB : 0 < reciprocalSum K)
    (hP : ∀ i ∈ I, (P i).len ≤ l) (hd : ∀ i ∈ I, 0 < d i)
    (hcost : ∀ i ∈ I, (P i).traceCost (Fintype.card U) a (Real.exp (-(reciprocalSum K))) ≤
        d i * ε i) :
    ∃ B ⊆ safe K,
      (((safe K \ B).card:ℝ) ≤ (∑ i ∈ I, ε i) * Fintype.card (∀ i, K i)) ∧
      ∀ i ∈ I, MeanCap (W.test a (P i) B) (d i) := by
  apply common_selection I _ (fun i => W.test a (P i)) d ε hd
  · exact fun i hi => (test_diag W ha hw htag hS hB (P i) (hP i hi)).trans (hcost i hi)
  · exact fun i _ _ h => W.positive_mono ha h _ _ (P i).radius (P i).level
  · exact fun i _ C _ => W.gate_positive a C (P i).pos _ _ _
  intro i hi
  exact ⟨_,_,W.positive_major ha _ _ _ (P i).radius (P i).level,
    W.mean_blend _ _ (P i).radius (P i).level
      (W.full_single ha hw hS.window hS.good hS.budget (P i) (hP i hi))⟩

end
end NineCM.Low
