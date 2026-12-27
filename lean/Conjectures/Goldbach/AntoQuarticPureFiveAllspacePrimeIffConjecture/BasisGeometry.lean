import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.Embeddings
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.MixedOrbitWindow
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Geometry
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Units
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

/-!
# Archimedean height and ideal residue classes
-/

namespace Quartic5
abbrev Level := Ideal Field.O
end Quartic5

section

open NumberField Finset CMGold Filter
open scoped Classical nonZeroDivisors
noncomputable section

namespace Quartic5.Supply
open Quartic5.Field

abbrev nval (v : Quad) := (normForm v).natAbs
def mass (v : Quad) : ℝ := nval v

lemma nrm_eq (v : Quad) : nrm (ofQuad v) = nval v := by rw [nrm,norm_eq]

lemma height_iff {v : Quad} {R : ℝ} :
    ‖v‖ ≤ R ↔ |(v.1:ℝ)| ≤ R ∧ |(v.2.1:ℝ)| ≤ R ∧ |(v.2.2.1:ℝ)| ≤ R ∧ |(v.2.2.2:ℝ)| ≤ R := by
  simp [Prod.norm_def,Int.norm_eq_abs]

def side (R : ℝ) : Finset ℤ := Icc (-⌊R⌋) ⌊R⌋
def box4 (R : ℝ) : Finset Quad := side R ×ˢ side R ×ˢ side R ×ˢ side R

lemma side_mem {z : ℤ} {R : ℝ} : z ∈ side R ↔ |(z:ℝ)| ≤ R := by
  rw [side,mem_Icc,abs_le,neg_le,neg_le (a:=R),← Int.cast_neg,Int.le_floor,Int.le_floor]

lemma box_mem {v : Quad} {R : ℝ} : v ∈ box4 R ↔ ‖v‖ ≤ R := by
  simp only [box4, mem_product, side_mem, height_iff]

lemma side_card {R : ℝ} (hR : 0 ≤ R) : ((side R).card:ℝ) = 2*⌊R⌋+1 := by
  have h := Int.floor_nonneg.mpr hR
  rw [side, ← Int.cast_natCast, Int.card_Icc_of_le _ _ (by omega)]
  push_cast
  ring

lemma box_card {R : ℝ} (hR : 0 ≤ R) : ((box4 R).card:ℝ) = (2*⌊R⌋+1)^4 := by
  simp only [box4,card_product,Nat.cast_mul,side_card hR]
  ring

lemma emb_upper : ∃ C : ℝ, 1 ≤ C ∧ ∀ v : Quad, ‖emb (ofQuad v)‖ ≤ C * ‖v‖ := by
  let A := ht (1:O) + ht root + ht golden + ht (root*golden)
  have hA : 0 ≤ A := add_nonneg (add_nonneg (add_nonneg (ht_nonneg _) (ht_nonneg _)) (ht_nonneg _)) (ht_nonneg _)
  refine ⟨1+geoConst K*A, le_add_of_nonneg_right (mul_nonneg (geoConst_pos _).le hA),?_⟩
  rintro ⟨a,b,c,d⟩
  let v : Quad := (a,b,c,d)
  have hh := (@height_iff v ‖v‖).mp le_rfl
  have he : ofQuad v = a • (1:O) + b • root + c • golden + d • (root*golden) := by
    simp [v,ofQuad_def,zsmul_eq_mul,mul_assoc]
  refine (norm_emb_le (ofQuad v)).trans ?_
  have hw : ht (ofQuad v) ≤ ‖v‖*A := by
    rw [he]
    refine (ht_add_le _ _).trans ((add_le_add_left ((ht_add_le _ _).trans (add_le_add_left (ht_add_le _ _) _)) _).trans ?_)
    rw [ht_zsmul,ht_zsmul,ht_zsmul,ht_zsmul]
    unfold A
    rw [mul_add,mul_add,mul_add]
    exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hh.1 (ht_nonneg _))
      (mul_le_mul_of_nonneg_right hh.2.1 (ht_nonneg _)))
      (mul_le_mul_of_nonneg_right hh.2.2.1 (ht_nonneg _)))
      (mul_le_mul_of_nonneg_right hh.2.2.2 (ht_nonneg _))
  refine (mul_le_mul_of_nonneg_left hw (geoConst_pos K).le).trans ?_
  nlinarith only [norm_nonneg v]

lemma emb_lower : ∃ C : ℝ, 1 ≤ C ∧ ∀ v : Quad, ‖v‖ ≤ C * ‖emb (ofQuad v)‖ := by
  let b := RingOfIntegers.basis K
  let A := ∑ i, ‖coords.symm (b i)‖
  have hA : 0 ≤ A := sum_nonneg (fun i _ => norm_nonneg _)
  refine ⟨1+geoConst K*A, le_add_of_nonneg_right (mul_nonneg (geoConst_pos _).le hA),?_⟩
  intro v
  have h : v = ∑ i, coord (ofQuad v) i • coords.symm (b i) := by
    have he := congrArg coords.symm (sum_coord_basis (ofQuad v))
    rw [map_sum] at he
    simp only [map_zsmul,show ofQuad v = coords v from rfl,AddEquiv.symm_apply_apply] at he
    exact he.symm
  calc
    ‖v‖ ≤ ∑ i, ‖coord (ofQuad v) i • coords.symm (b i)‖ := by
      exact (congrArg norm h).le.trans (norm_sum_le _ _)
    _ ≤ ∑ i, geoConst K * ‖emb (ofQuad v)‖ * ‖coords.symm (b i)‖ := by
      apply sum_le_sum
      intro i _
      apply (norm_zsmul_le _ _).trans
      rw [Int.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((abs_coord_le_ht _ _).trans (ht_le_norm_emb _))
        (norm_nonneg _)
    _ ≤ (1+geoConst K*A) * ‖emb (ofQuad v)‖ := by
      rw [← Finset.mul_sum]
      unfold A
      nlinarith only [norm_nonneg (emb (ofQuad v))]

theorem coordinates_bound : ∃ C : ℝ, 1 ≤ C ∧
    (∀ v : Quad, ‖emb (ofQuad v)‖ ≤ C * ‖v‖) ∧
    (∀ v : Quad, ‖v‖ ≤ C * ‖emb (ofQuad v)‖) ∧
    (∀ v : Quad, mass v ≤ (C * ‖v‖)^4) := by
  obtain ⟨a,ha,hx⟩ := emb_upper
  obtain ⟨b,_,hy⟩ := emb_lower
  have hu (v : Quad) : ‖emb (ofQuad v)‖ ≤ max a b*‖v‖ :=
    (hx v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  refine ⟨max a b,ha.trans (le_max_left ..),hu,
    fun v => (hy v).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)),?_⟩
  intro v
  have hn := nrm_le_norm_emb (ofQuad v)
  rw [nrm_eq,deg_eq,rank] at hn
  exact hn.trans (pow_le_pow_left₀ (norm_nonneg _) (hu v) _)


/-- The affine coordinate interval containing the first coordinates in one strip. -/
private lemma strip_count {g : Quad →+ ℝ}
    (hg : ∀ a : ℤ, g (a,0,0,0) = (a:ℝ)) {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) :
    (((box4 R).filter fun x => |g x| ≤ L).card : ℝ) ≤ (2*R+1)^3 * (2*L+1) := by
  let S := (box4 R).filter fun x => |g x| ≤ L
  let F := fun p : ℤ × ℤ × ℤ => S.filter (fun x => x.2 = p)
  have hcount (p : ℤ × ℤ × ℤ) : ((F p).card:ℝ) ≤ 2*L+1 := by
    let r := g (0,p)
    let I : Finset ℤ := Icc ⌈-L-r⌉ ⌊L-r⌋
    have hc : (F p).card ≤ I.card := by
      apply card_le_card_of_injOn Prod.fst
      · intro x hx
        obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
        have hb := abs_le.mp (mem_filter.mp h₁).2
        have he : g x = x.1+r := by
          rw [← hg,show r=g (0,p) from rfl,← map_add,←h₂]
          change g x = g ((x.1,(0:ℤ × ℤ × ℤ)) + (0,x.2))
          simp
        rw [he] at hb
        unfold I
        rw [mem_coe, mem_Icc, Int.ceil_le,Int.le_floor]
        constructor <;> linarith
      · intro a ha b hb hab
        exact Prod.ext hab ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    refine (Nat.cast_le.mpr hc).trans ?_
    unfold I
    rw [Int.card_Icc,← Int.cast_natCast]
    rcases le_total (0:ℤ) (⌊L-r⌋+1-⌈-L-r⌉) with h|h
    · rw [Int.toNat_of_nonneg h]
      push_cast
      linarith [Int.floor_le (L-r),Int.le_ceil (-L-r)]
    rw [Int.toNat_of_nonpos h]
    positivity
  let P := side R ×ˢ side R ×ˢ side R
  have he : ∑ p ∈ P, (F p).card = S.card := by
    symm
    apply card_eq_sum_card_fiberwise (s:=S) (f:=Prod.snd) (t:=P)
    intro x hx
    exact (mem_product.mp (mem_filter.mp hx).1).2
  change (S.card:ℝ) ≤ _
  rw [←he, Nat.cast_sum]
  refine (sum_le_sum (fun p _ => hcount p)).trans ?_
  unfold P
  rw [sum_const,nsmul_eq_mul]
  simp only [card_product,Nat.cast_mul,side_card hR]
  rw [← pow_two,←pow_succ']
  have hf : (0:ℝ) ≤ ⌊R⌋ := by exact_mod_cast Int.floor_nonneg.mpr hR
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by linarith only [Int.floor_le R]) 3) (by positivity)

def low (R X : ℝ) : Finset Quad := (box4 R).filter fun x => mass x ≤ X


theorem low_card {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) :
    ((low R (L^4)).card:ℝ) ≤ 3 * ((2*R+1)^3 * (2*L+1)) := by
  obtain ⟨t,_,_,ht⟩ := exists_root
  let g : Fin 3 → (Quad →+ ℝ) := fun i => Complex.reAddGroupHom.comp (arch t i)
  let A := fun i : Fin 3 => (box4 R).filter fun x => |g i x| ≤ L
  have hs : low R (L^4) ⊆ univ.biUnion A := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    have he : ∏ i, ‖arch t i x‖^(mult i) = mass x := by
      rw [arch_prod ht,mass,nval,Nat.cast_natAbs,Int.cast_abs]
    have hn : ∃ i, ‖arch t i x‖ ≤ L := by
      by_contra! h
      have hh : L^4 < ∏ i, ‖arch t i x‖^(mult i) := by
        rw [Fin.prod_univ_three,show (4:ℕ)=2+2 by decide,pow_add]
        change L^2 * L^2 < _^1 * _^1 * _^2
        rw [pow_one,pow_one]
        exact mul_lt_mul'' (by rw [sq]; exact mul_lt_mul'' (h 0) (h 1) hL hL)
          (pow_lt_pow_left₀ (h 2) hL (by decide)) (sq_nonneg _) (sq_nonneg _)
      exact (he ▸ hh).not_ge h₂
    obtain ⟨i,hi⟩ := hn
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr
      ⟨h₁,(Complex.abs_re_le_norm (arch t i x)).trans hi⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  have ha (i : Fin 3) : ((A i).card:ℝ) ≤ (2*R+1)^3 * (2*L+1) := by
    apply strip_count _ hR hL
    intro a
    fin_cases i <;> simp [g,ev,evalQ_def,complexPlace_re]
  simpa using (sum_le_sum (s:=univ) (fun i _ => ha i))

/-- An ideal determines a congruence. In this nonnormal extension two primes
above the same rational prime can have different unit periods. -/
abbrev modulus (m : Level) := m
def phiK (m : Level) := Nat.card (O ⧸ modulus m)ˣ
abbrev idx (m : Level) := m.absNorm

theorem modulus_ne {m : Level} (hm : 0 < m) : modulus m ≠ 0 := hm.ne'
theorem level_pos (m : Level) [NeZero m] : 0 < m := bot_lt_iff_ne_bot.mpr (NeZero.ne m)
theorem idx_pos {m : Level} (hm : 0 < m) : 0 < idx m :=
  Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hm.ne')

instance idx_neZero (m : Level) [NeZero m] : NeZero (idx m) := ⟨(idx_pos (level_pos m)).ne'⟩

@[simp] theorem level_one : modulus 1 = ⊤ := Ideal.one_eq_top
theorem one_pos : 0 < (1 : Level) := level_pos 1
@[simp] theorem idx_one : idx 1 = 1 := map_one Ideal.absNorm

def level (q : ℕ) : Level := Ideal.span {(q:O)}

lemma scalar_pos {q : ℕ} (hq : 0 < q) : 0 < level q :=
  bot_lt_iff_ne_bot.mpr (Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hq.ne'))

lemma idx_level (q : ℕ) : idx (level q) = q^4 := by
  rw [idx,level,Ideal.absNorm_span_singleton]
  have H := Algebra.norm_algebraMap (S := O) (q:ℤ)
  rw [RingOfIntegers.rank,rank,map_natCast] at H
  rw [H,Int.natAbs_pow,Int.natAbs_natCast]

def congruent (m : Level) (x a : Quad) :=
  ofQuad x - ofQuad a ∈ modulus m

lemma mod_eq (m : Level) (x a : Quad) :
    Ideal.Quotient.mk (modulus m) (ofQuad x) =
      Ideal.Quotient.mk (modulus m) (ofQuad a) ↔ congruent m x a := Ideal.Quotient.eq

lemma congruent_level (m : ℕ) (x a : Quad) : congruent (level m) x a ↔
    (m:ℤ) ∣ x.1-a.1 ∧ (m:ℤ) ∣ x.2.1-a.2.1 ∧
    (m:ℤ) ∣ x.2.2.1-a.2.2.1 ∧ (m:ℤ) ∣ x.2.2.2-a.2.2.2 := by
  rw [congruent,modulus,level,Ideal.mem_span_singleton,← map_sub]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨⟨b,c,d,e⟩,rfl⟩ := ofQuad_onto y
    rw [← nsmul_eq_mul,← map_nsmul] at hy
    have h := ofQuad_inj hy
    refine ⟨⟨b,?_⟩,⟨c,?_⟩,⟨d,?_⟩,⟨e,?_⟩⟩
    · simpa [nsmul_eq_mul] using congrArg Prod.fst h
    · simpa [nsmul_eq_mul] using congrArg (fun z => z.2.1) h
    · simpa [nsmul_eq_mul] using congrArg (fun z => z.2.2.1) h
    · simpa [nsmul_eq_mul] using congrArg (fun z => z.2.2.2) h
  · rintro ⟨⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩,⟨e,he⟩⟩
    refine ⟨ofQuad (b,c,d,e),?_⟩
    rw [← nsmul_eq_mul,← map_nsmul]
    apply congrArg ofQuad
    ext <;> simp [hb,hc,hd,he]

def admissible (m : Level) (a : Quad) :=
  IsUnit (Ideal.Quotient.mk (modulus m) (ofQuad a))

lemma isUnit_residue {m : Level} {a : Quad} (hc : Nat.Coprime (nval a) (idx m)) :
    IsUnit (Ideal.Quotient.mk (modulus m) (ofQuad a)) := by
  have hd : ofQuad a ∣ ((normForm a:ℤ):O) := by
    refine ⟨ofQuad (inverseNumerator a),?_⟩
    rw [mul_comm,← ofQuad_mul,inv_num]
    simp [ofQuad_def]
  have h : IsCoprime (normForm a) (idx m:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa [nval] using hc
  have h' : IsCoprime (ofQuad a) (idx m:O) :=
    IsCoprime.of_isCoprime_of_dvd_left (by simpa using h.intCast (R:=O)) hd
  have h'' := h'.map (Ideal.Quotient.mk (modulus m))
  rw [show Ideal.Quotient.mk (modulus m) (idx m:O) = 0 from
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.absNorm_mem m)] at h''
  exact isCoprime_zero_right.mp h''

def countSet (m : Level) (a : Quad) (R : ℝ) :=
  (box4 R).filter (fun v => good v ∧ congruent m v a)

end Quartic5.Supply

end
end

