import Conjectures.Goldbach.MomoseSplitCartanIntegrality.PlaceFibres
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.DiskLocations
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.DiskHecke
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.HeckeOperators

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.PrincipalDivisors in the Goldbach archive (Apache-2.0).

section DiskPrincipal

/-! Principal divisors supported on one or both cusp disks. -/

open Curve CuspField
open scoped Classical
noncomputable section
namespace CuspZeros

variable {K : Type} [Field K] [Algebra ℚ K] {ℓ p : ℕ} [Fact ℓ.Prime] [Fact p.Prime]
    {o : Place ℚ K} {E F : Divisor ℚ K}

def isPrincipal (E : Divisor ℚ K) : Prop := ∃ f : K, f ≠ 0 ∧ div ℚ f = E

namespace isPrincipal

variable [IsFunctionField ℚ K]

theorem zero : isPrincipal (0 : Divisor ℚ K) := by
  refine ⟨1,one_ne_zero,?_⟩
  ext P
  simp

theorem add (hE : isPrincipal E) (hF : isPrincipal F) : isPrincipal (E+F) := by
  obtain ⟨f,hf,rfl⟩ := hE
  obtain ⟨g,hg,rfl⟩ := hF
  exact ⟨f*g,mul_ne_zero hf hg,Curve.div_mul hf hg⟩

theorem neg (hE : isPrincipal E) : isPrincipal (-E) := by
  obtain ⟨f,hf,rfl⟩ := hE
  exact ⟨f⁻¹,inv_ne_zero hf,Curve.div_inv _⟩

theorem sub (hE : isPrincipal E) (hF : isPrincipal F) : isPrincipal (E-F) := by
  rw [sub_eq_add_neg]
  exact hE.add hF.neg

theorem nsmul (hE : isPrincipal E) (m : ℕ) : isPrincipal (m • E) := by
  induction m with
  | zero => rw [zero_smul];exact zero
  | succ m ih => rw [succ_nsmul];exact ih.add hE

theorem smul (hE : isPrincipal E) (m : ℤ) : isPrincipal (m • E) := by
  cases m with
  | ofNat n => simpa only [Int.ofNat_eq_natCast,natCast_zsmul] using hE.nsmul n
  | negSucc n =>
    rw [Int.negSucc_eq,← Nat.cast_succ,neg_smul,natCast_zsmul]
    exact (hE.nsmul _).neg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Divisor ℚ K}
    (h : ∀ i ∈ s, isPrincipal (f i)) : isPrincipal (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem degree (hE : isPrincipal E) : E.deg = 0 := by
  obtain ⟨f,_,rfl⟩ := hE
  exact deg_div _

end isPrincipal

theorem centered_add (o : Place ℚ K) (E F : Divisor ℚ K) :
    centered o (E+F) = centered o E + centered o F := by
  rw [centered,centered,centered,map_add,Finsupp.single_add]
  abel

theorem centered_sub (o : Place ℚ K) (E F : Divisor ℚ K) :
    centered o (E-F) = centered o E - centered o F := by
  rw [centered,centered,centered,map_sub,Finsupp.single_sub]
  abel

theorem centered_point {Q : Place ℚ K} (hQ : Q.deg = 1) (m : ℕ) :
    centered o (CuspMove.point Q m) = CuspMove.point Q m - CuspMove.point o m := by
  rw [centered,CuspMove.point_degree hQ]

theorem affine_of_centered [IsFunctionField ℚ K] (hE : 0 ≤ E)
    {f : K} (he : div ℚ f = centered o E) : f ∈ o.affineRing := by
  intro P hP
  apply P.valuation_le_one_iff.mpr
  rw [←Curve.div_apply (k := ℚ),he,centered,Finsupp.sub_apply,Finsupp.single_eq_of_ne hP,sub_zero]
  exact hE P

variable (D : Model p K) (r : Relation p D.x D.y)

theorem Fibres.Full.off_other (hE : (fibres D r ℓ).Full E) : E D.o' = 0 := by
  haveI := D.functionField r
  by_contra hn
  obtain ⟨z,hz⟩ := hE.exists_site (Finsupp.mem_support_iff.mpr hn)
  have hx := ((mem_fibres D r).mp hz).resolve_left (fun h => D.distinct.symm h.1)
  exact ((D.x_regular_iff r _).mp hx.2.1).2 rfl

theorem center_other (hE : (fibres D r ℓ).Full E) : centered D.o E D.o' = 0 := by
  rw [centered,Finsupp.sub_apply,Finsupp.single_eq_of_ne D.distinct.symm,
    Fibres.Full.off_other D r hE,sub_zero]

end CuspZeros

end
end DiskPrincipal

section DiskSplit

/-! Splitting a rational zero divisor by disjoint sets of places.
Coincident parameters within one disk are counted with multiplicity. -/

open Curve ColemanLog
open scoped Classical
noncomputable section
namespace CuspZeros.Fibres

variable {K : Type} [Field K] [Algebra ℚ K] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {o : Place ℚ K} (S : Fibres o p) (T : Fibres o ℓ) {E : Curve.Divisor ℚ K}

theorem degree_lower {u : ColemanLog.Divisor p} (hE : 0 ≤ E) (h : u ≤ S.localize 1 E) :
    u.degree ≤ E.deg := by
  apply (degree_mono h).trans
  rw [degree_localize]
  exact count_le _ _ hE

theorem full_of_degree {u : ColemanLog.Divisor p} (hE : 0 ≤ E) (h : u ≤ S.localize 1 E)
    (hd : E.deg ≤ u.degree) : S.Full E ∧ S.localize 1 E = u := by
  have he : (S.localize 1 E).degree ≤ E.deg := by rw [degree_localize];exact count_le _ _ hE
  have hu := (eq_of_le_of_degree h (he.trans hd)).symm
  refine ⟨(full_iff hE).mpr ?_,hu⟩
  rw [←degree_localize,hu]
  exact (degree_lower S hE h).antisymm hd

theorem filter_nonneg (hE : 0 ≤ E) (P : Place ℚ K → Prop) [DecidablePred P] : 0 ≤ E.filter P := by
  intro Q
  rw [Finsupp.filter_apply]
  split
  · exact hE Q
  · exact le_rfl

theorem filter_lower {u : ColemanLog.Divisor p} (hE : 0 ≤ E) (hu₀ : 0 ≤ u)
    (h : u ≤ S.localize 1 E) {P : Place ℚ K → Prop} [DecidablePred P]
    (hP : ∀ z ∈ u.support, ∀ Q, z ∈ S.atPoint Q → P Q) :
    u ≤ S.localize 1 (E.filter P) := by
  intro z
  by_cases hz : z ∈ u.support
  · have hpos : 0 < u z := lt_of_le_of_ne (hu₀ z) (Ne.symm (Finsupp.mem_support_iff.mp hz))
    obtain ⟨Q,_,hQ⟩ := S.support_localize (Finsupp.mem_support_iff.mpr (hpos.trans_le (h z)).ne')
    rw [S.restrict_one] at hQ
    rw [S.localize_at _ hQ,Finsupp.filter_apply,ite_eq_left (hP z hz _ hQ)]
    exact (h z).trans_eq (S.localize_at E hQ)
  rw [Finsupp.notMem_support_iff.mp hz]
  exact S.localize_pos (filter_nonneg hE P) 1 z

theorem split {u : ColemanLog.Divisor p} {v : ColemanLog.Divisor ℓ}
    (hE : 0 ≤ E) (hu₀ : 0 ≤ u) (hv₀ : 0 ≤ v)
    (hu : u ≤ S.localize 1 E) (hv : v ≤ T.localize 1 E)
    (hd : E.deg = u.degree + v.degree)
    (hdis : ∀ z ∈ v.support, ∀ Q, z ∈ T.atPoint Q → S.atPoint Q = ∅) :
    ∃ A B : Curve.Divisor ℚ K, 0 ≤ A ∧ 0 ≤ B ∧ E = A+B ∧
      S.Full A ∧ T.Full B ∧ S.localize 1 A = u ∧ T.localize 1 B = v := by
  let A := E.filter (fun Q => S.atPoint Q ≠ ∅)
  let B := E.filter (fun Q => S.atPoint Q = ∅)
  have ha : 0 ≤ A := filter_nonneg hE (fun Q => S.atPoint Q ≠ ∅)
  have hb : 0 ≤ B := filter_nonneg hE (fun Q => S.atPoint Q = ∅)
  have he : E = A+B := by
    unfold A B
    ext Q
    rw [Finsupp.add_apply,Finsupp.filter_apply,Finsupp.filter_apply]
    by_cases h : S.atPoint Q = ∅ <;> simp [h]
  have h₁ : u ≤ S.localize 1 A := S.filter_lower hE hu₀ hu (P := fun Q => S.atPoint Q ≠ ∅)
    (fun _ _ _ h => Finset.nonempty_iff_ne_empty.mp ⟨_,h⟩)
  have h₂ : v ≤ T.localize 1 B := T.filter_lower hE hv₀ hv (P := fun Q => S.atPoint Q = ∅) hdis
  have ha' := S.degree_lower ha h₁
  have hb' := T.degree_lower hb h₂
  rw [he,map_add] at hd
  obtain ⟨ha₁,ha₂⟩ := S.full_of_degree ha h₁ (by omega)
  obtain ⟨hb₁,hb₂⟩ := T.full_of_degree hb h₂ (by omega)
  exact ⟨A,B,ha,hb,he,ha₁,hb₁,ha₂,hb₂⟩

end CuspZeros.Fibres

end
end DiskSplit

section DiskWord

/-! Linear operators and their two degree identities. -/

open Curve ColemanLog CuspOperators
open scoped Classical
noncomputable section
namespace CuspZeros

variable {ℓ p : ℕ} [hℓ : Fact ℓ.Prime] [hp : Fact p.Prime]

def act (p : ℕ) : Word → Module.End ℤ (ColemanLog.Divisor ℓ)
  | [] => 1
  | q :: w => (heckeDivisor p (q.val-1)).comp (act p w)

theorem act_word (p : ℕ) (w : Word) (d : ColemanLog.Divisor ℓ) :
    act p w d = DiskHecke.word p w d := by
  induction w with
  | nil => rfl
  | cons q w ih =>
    rw [act,LinearMap.comp_apply,ih]
    rfl

theorem act_disk (p : ℕ) (w : Word) (d : ColemanLog.Divisor ℓ) :
    act p w d = onDivisors (diskPrime p) w d := act_word p w d

def scale (p : ℕ) (w : Word) : ℤ := (w.map (DiskHecke.multiplier p)).prod

omit hp in
theorem scale_cons (q : Nat.Primes) (w : Word) :
    scale p (q :: w) = DiskHecke.multiplier p q * scale p w := by
  rw [scale,List.map_cons,List.prod_cons]; rfl

theorem scale_nonneg (p : ℕ) (w : Word) : 0 ≤ scale p w := by
  induction w with
  | nil => exact zero_le_one
  | cons q w ih =>
    rw [scale_cons]
    refine mul_nonneg ?_ ih
    unfold DiskHecke.multiplier
    split <;> omega

theorem hecke_mono (q : Nat.Primes) : Monotone (heckeDivisor (p := ℓ) p (q.val-1)) := by
  intro x y h
  simpa only [map_sub,sub_nonneg] using DiskHecke.hecke_nonneg hp.out q (sub_nonneg.mpr h)

theorem act_nonneg (w : Word) {d : ColemanLog.Divisor ℓ} (hd : 0 ≤ d) : 0 ≤ act p w d := by
  rw [act_word]
  exact DiskHecke.word_nonneg hp.out w hd

theorem act_monotone (w : Word) : Monotone (act (ℓ := ℓ) p w) := by
  intro d e h
  simpa only [map_sub,sub_nonneg] using act_nonneg (p := p) w (sub_nonneg.mpr h)

theorem degree_act (w : Word) (d : ColemanLog.Divisor ℓ) :
    (act p w d).degree = scale p w * d.degree := by
  rw [act_word,Finsupp.degree_apply,Finsupp.degree_apply,←DiskHecke.degree_eq_sum,
    ←DiskHecke.degree_eq_sum,DiskHecke.word_degree hp.out]
  rfl

theorem act_origin (w : Word) (d : ColemanLog.Divisor ℓ) :
    act p w d (origin ℓ) = scale p w * d (origin ℓ) := by
  induction w with
  | nil => change d _ = 1 * _;rw [one_mul]
  | cons q w ih =>
    rw [act,LinearMap.comp_apply,scale_cons,mul_assoc,←ih]
    exact DiskHecke.hecke_origin hp.out q _

theorem act_origin_one (w : Word) :
    act p w (Finsupp.single (origin ℓ) 1) = Finsupp.single (origin ℓ) (scale p w) := by
  symm
  apply eq_of_le_of_degree
  · intro z
    by_cases he : z = origin ℓ
    · rw [he,act_origin,Finsupp.single_eq_same,Finsupp.single_eq_same,mul_one]
    rw [Finsupp.single_eq_of_ne he]
    exact act_nonneg w (Finsupp.single_nonneg.mpr zero_le_one) z
  · rw [degree_act,Finsupp.degree_single,Finsupp.degree_single,mul_one]

theorem act_origin_single (w : Word) (n : ℤ) :
    act p w (Finsupp.single (origin ℓ) n) = Finsupp.single (origin ℓ) (scale p w * n) := by
  have he : Finsupp.single (origin ℓ) n = n • Finsupp.single (origin ℓ) (1:ℤ) := by
    rw [Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [he,map_smul,act_origin_one,Finsupp.smul_single,smul_eq_mul,mul_comm]

def offset (d : ColemanLog.Divisor ℓ) : ColemanLog.Divisor ℓ :=
  d - Finsupp.single (origin ℓ) d.degree

theorem offset_act (w : Word) (d : ColemanLog.Divisor ℓ) :
    offset (act p w d) = act p w (offset d) := by
  rw [offset,offset,degree_act,map_sub,act_origin_single]

theorem full_center {K : Type} [Field K] [Algebra ℚ K]
    {o : Place ℚ K} {S : Fibres o ℓ} {E : Curve.Divisor ℚ K} (h : S.Full E) :
    S.localize 1 (centered o E) = offset (S.localize 1 E) := by
  rw [localize_centered,offset,h.degree]

end CuspZeros

end
end DiskWord
