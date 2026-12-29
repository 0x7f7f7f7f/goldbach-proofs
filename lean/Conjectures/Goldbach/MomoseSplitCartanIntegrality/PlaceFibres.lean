import Conjectures.Goldbach.MomoseSplitCartanIntegrality.CuspField
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.ColemanLogarithms

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.PlaceFibres in the Goldbach archive (Apache-2.0).

section MoveDivisor

/-!
A rational effective representative of each multiple of x-o, of uniformly
bounded degree. The complementary representatives are chosen simultaneously.
-/

open Curve Module
open scoped Classical
noncomputable section
namespace CuspMove

variable {K : Type} [Field K] [Algebra ℚ K] {p : ℕ} [NeZero p]

abbrev point (x : Place ℚ K) (n : ℕ) : Divisor ℚ K := Finsupp.single x (n : ℤ)

theorem point_nonneg (x : Place ℚ K) (n : ℕ) : 0 ≤ point x n :=
  Finsupp.single_nonneg.mpr (Int.ofNat_nonneg _)

theorem point_mono (x : Place ℚ K) : Monotone (point x) :=
  fun _ _ h => Finsupp.single_le_single.mpr (Int.ofNat_le.mpr h)

theorem point_add (x : Place ℚ K) (m n : ℕ) :
    point x (m+n) = point x m + point x n := by
  rw [point,Nat.cast_add,Finsupp.single_add]

theorem point_degree {x : Place ℚ K} (hx : x.deg = 1) (n : ℕ) :
    (point x n).deg = n := by
  simp [point,hx]

variable [IsFunctionField ℚ K] (D : CuspField.Model p K)

theorem codimension {Z : Divisor ℚ K} (hZ : 0 ≤ Z) {m n : ℕ} (hz : Z.deg = m) :
    finrank ℚ (D.V n) ≤ finrank ℚ (point D.o n - Z).sections + m := by
  have h := Divisor.ell_le_ell_add_deg_sub (sub_le_self (point D.o n) hZ)
  rw [sub_sub_cancel,hz] at h
  change (finrank ℚ (D.V n) : ℤ) ≤ (finrank ℚ (point D.o n-Z).sections : ℤ) + m at h
  exact_mod_cast h

theorem positive_at {Z : Divisor ℚ K} (hZ : 0 ≤ Z) {n : ℕ} (hz : Z.deg = n)
    (r : CuspField.Relation p D.x D.y) :
    ∃ f : K, f ≠ 0 ∧ 0 ≤ div ℚ f + (point D.o (p^2+n) - Z) := by
  have h := D.finrank_V_add r (s := p^2) (by omega) n
  haveI := D.finite_V (p^2)
  have h₀ : 0 < finrank ℚ (D.V (p^2)) := by
    have hh := Submodule.finrank_mono (D.V_mono (Nat.zero_le (p^2)))
    rw [D.V_zero,Submodule.one_eq_span,finrank_span_singleton one_ne_zero] at hh
    exact hh
  have h' := codimension D hZ (n := p^2+n) hz
  have hne : (point D.o (p^2+n) - Z).sections ≠ ⊥ := by
    intro he
    rw [he,finrank_bot] at h'
    omega
  obtain ⟨f,hf,hf₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨f,hf₀,(Divisor.mem_sections_iff_div_add_nonneg hf₀).mp hf⟩

structure Pair (o x : Place ℚ K) (c n : ℕ) where
  g : K
  h : K
  g_ne : g ≠ 0
  h_ne : h ≠ 0
  Z : Divisor ℚ K
  Y : Divisor ℚ K
  pos : 0 ≤ Z
  pos' : 0 ≤ Y
  deg : Z.deg = c
  deg' : Y.deg = c
  left : Z = div ℚ g + (point o (c+n) - point x n)
  pair : Z + Y = div ℚ h + point o (2*c)

theorem pair_exists (r : CuspField.Relation p D.x D.y) (x : Place ℚ K) (hx : x.deg = 1)
    (n : ℕ) : Nonempty (Pair D.o x (p^2) n) := by
  obtain ⟨g,hg,hZ⟩ := positive_at D (point_nonneg x n) (point_degree hx n) r
  let Z := div ℚ g + (point D.o (p^2+n) - point x n)
  have hdeg : Z.deg = p^2 := by
    unfold Z
    rw [map_add,deg_div,map_sub,point_degree D.deg_o,point_degree hx]
    push_cast
    ring
  obtain ⟨h,hh,hY⟩ := positive_at D hZ hdeg r
  let Y := div ℚ h + (point D.o (p^2+p^2) - Z)
  have hdeg' : Y.deg = p^2 := by
    unfold Y
    rw [map_add,deg_div,map_sub,point_degree D.deg_o,hdeg]
    push_cast
    ring
  refine ⟨⟨g,h,hg,hh,Z,Y,hZ,hY,hdeg,hdeg',rfl,?_⟩⟩
  unfold Y
  rw [two_mul]
  abel

end CuspMove

end
end MoveDivisor

section DiskFibres

/-!
The geometric points of a rational divisor that appear in one chosen
open disk. Each point appears at most once over a given closed point.
-/

open Curve ColemanLog
open scoped Classical
noncomputable section
namespace CuspZeros

variable {K : Type} [Field K] [Algebra ℚ K] {ℓ : ℕ} [Fact ℓ.Prime]

def origin (ℓ : ℕ) [Fact ℓ.Prime] : Disk ℓ := ⟨0,by simp⟩

structure Fibres (o : Place ℚ K) (ℓ : ℕ) [Fact ℓ.Prime] where
  atPoint : Place ℚ K → Finset (Disk ℓ)
  atOrigin : atPoint o = {origin ℓ}
  unique : ∀ {P Q : Place ℚ K} {z}, z ∈ atPoint P → z ∈ atPoint Q → P = Q
  size : ∀ P, (atPoint P).card ≤ P.deg

variable {o : Place ℚ K} (S : Fibres o ℓ)

namespace Fibres

def restrict (ρ : ℝ) (P : Place ℚ K) : Finset (Disk ℓ) :=
  (S.atPoint P).filter fun z => ‖z.val‖ < ρ

theorem restrict_le (ρ : ℝ) (P : Place ℚ K) : S.restrict ρ P ⊆ S.atPoint P :=
  Finset.filter_subset _ _

theorem restrict_one : S.restrict 1 = S.atPoint := by
  funext P
  exact Finset.filter_true_of_mem (fun z _ => z.property)

theorem restrict_card (ρ : ℝ) (P : Place ℚ K) : (S.restrict ρ P).card ≤ P.deg :=
  (Finset.card_le_card (S.restrict_le ρ P)).trans (S.size P)

theorem restrict_mono (P : Place ℚ K) {ρ σ : ℝ} (h : ρ ≤ σ) :
    S.restrict ρ P ⊆ S.restrict σ P :=
  fun _ hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
    lt_of_lt_of_le (Finset.mem_filter.mp hx).2 h⟩

theorem restrict_origin {ρ : ℝ} (hρ : 0 < ρ) :
    S.restrict ρ o = {origin ℓ} := by
  simp [restrict,S.atOrigin,origin,hρ]

def count (ρ : ℝ) : Curve.Divisor ℚ K →+ ℤ :=
  Finsupp.weight fun P => ((S.restrict ρ P).card : ℤ)

theorem count_apply (ρ : ℝ) (E : Curve.Divisor ℚ K) :
    S.count ρ E = ∑ P ∈ E.support, E P * ((S.restrict ρ P).card : ℤ) := rfl

theorem count_nonneg (ρ : ℝ) {E : Curve.Divisor ℚ K} (hE : 0 ≤ E) :
    0 ≤ S.count ρ E :=
  Finset.sum_nonneg (fun P _ => mul_nonneg (hE P) (Int.ofNat_nonneg _))

theorem count_le (ρ : ℝ) {E : Curve.Divisor ℚ K} (hE : 0 ≤ E) :
    S.count ρ E ≤ E.deg :=
  Finset.sum_le_sum (fun P _ => mul_le_mul_of_nonneg_left
    (Int.ofNat_le.mpr (S.restrict_card ρ P)) (hE P))

theorem count_eq_iff {ρ : ℝ} {E : Curve.Divisor ℚ K} (hE : 0 ≤ E) :
    S.count ρ E = E.deg ↔ ∀ P ∈ E.support, (S.restrict ρ P).card = P.deg := by
  rw [count_apply,Curve.Divisor.deg_eq_sum]
  constructor
  · intro he P hP
    by_contra hn
    have hp := lt_of_le_of_ne (S.restrict_card ρ P) hn
    have hpos : 0 < E P := lt_of_le_of_ne (hE P) (Ne.symm (Finsupp.mem_support_iff.mp hP))
    exact he.not_lt (Finset.sum_lt_sum (fun Q _ => mul_le_mul_of_nonneg_left
      (Int.ofNat_le.mpr (S.restrict_card ρ Q)) (hE Q))
      ⟨P,hP,mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr hp) hpos⟩)
  · intro he
    exact Finset.sum_congr rfl fun P hP => by rw [he P hP]

theorem count_single (ρ : ℝ) (P : Place ℚ K) (n : ℤ) :
    S.count ρ (Finsupp.single P n) = n * (S.restrict ρ P).card := by
  rw [count,Finsupp.weight_single,smul_eq_mul]

def fibreCycle (ρ : ℝ) (P : Place ℚ K) : ColemanLog.Divisor ℓ :=
  ∑ z ∈ S.restrict ρ P, Finsupp.single z 1

theorem fibreCycle_apply (ρ : ℝ) (P : Place ℚ K) (z : Disk ℓ) :
    S.fibreCycle ρ P z = if z ∈ S.restrict ρ P then 1 else 0 := by
  simp [fibreCycle,Finsupp.finsetSum_apply,Finsupp.single_apply,eq_comm]

def localize (ρ : ℝ) : Curve.Divisor ℚ K →ₗ[ℤ] ColemanLog.Divisor ℓ :=
  Finsupp.linearCombination ℤ (S.fibreCycle ρ)

theorem localize_single (ρ : ℝ) (P : Place ℚ K) (n : ℤ) :
    S.localize ρ (Finsupp.single P n) = n • S.fibreCycle ρ P :=
  Finsupp.linearCombination_single _ _ _

theorem localize_origin {ρ : ℝ} (hρ : 0 < ρ) (n : ℤ) :
    S.localize ρ (Finsupp.single o n) = Finsupp.single (origin ℓ) n := by
  rw [localize_single,fibreCycle,S.restrict_origin hρ,Finset.sum_singleton,
    Finsupp.smul_single,smul_eq_mul,mul_one]

end Fibres
end CuspZeros

end
end DiskFibres

section DiskLocalization

/-! Localizing rational divisors, including the cusp contribution. -/

open Curve ColemanLog
open scoped Classical
noncomputable section
namespace CuspZeros

variable {K : Type} [Field K] [Algebra ℚ K] {ℓ : ℕ} [Fact ℓ.Prime]
  {o : Place ℚ K} {ρ : ℝ} {z : Disk ℓ}

theorem cycle_ext {d d' : ColemanLog.Divisor ℓ} (h : ∀ z, d z = d' z) : d = d' :=
  Finsupp.ext h

theorem degree_mono {d d' : ColemanLog.Divisor ℓ} (h : d ≤ d') : d.degree ≤ d'.degree := by
  rw [←sub_nonneg,←map_sub]
  exact Finset.sum_nonneg fun z _ => sub_nonneg.mpr (h z)

theorem eq_of_le_of_degree {d d' : ColemanLog.Divisor ℓ} (h : d ≤ d')
    (he : d'.degree ≤ d.degree) : d = d' := by
  have hz : (d' - d).degree = 0 := by rw [map_sub,sub_eq_zero];exact he.antisymm (degree_mono h)
  have hn : 0 ≤ d' - d := sub_nonneg.mpr h
  apply Eq.symm
  apply sub_eq_zero.mp
  by_contra hh
  obtain ⟨z,hz'⟩ := Finsupp.support_nonempty_iff.mpr hh
  have hp : 0 < (d'-d) z := lt_of_le_of_ne (hn z) (Ne.symm (Finsupp.mem_support_iff.mp hz'))
  have : 0 < (d'-d).degree := Finset.sum_pos' (fun z _ => hn z) ⟨z,hz',hp⟩
  exact this.ne' hz

namespace Fibres
variable (S : Fibres o ℓ) (E : Curve.Divisor ℚ K)

theorem degree_localize (ρ : ℝ) : (S.localize ρ E).degree = S.count ρ E := by
  induction E using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | single P n =>
    rw [S.localize_single,S.count_single,fibreCycle,map_zsmul,map_sum]
    simp

theorem localize_apply {P : Place ℚ K} (hz : z ∈ S.restrict ρ P) :
    S.localize ρ E z = E P := by
  induction E using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,Finsupp.add_apply,Finsupp.add_apply,hx,hy]
  | single Q n =>
    rw [localize_single,Finsupp.smul_apply,fibreCycle_apply,Finsupp.single_apply]
    by_cases hq : Q = P
    · rw [hq,if_pos hz,if_pos rfl,smul_eq_mul,mul_one]
    rw [if_neg (fun h => hq (S.unique (S.restrict_le _ Q h) (S.restrict_le _ P hz))),
      if_neg hq,smul_zero]

theorem localize_vanish (hz : ∀ P, z ∉ S.restrict ρ P) : S.localize ρ E z = 0 := by
  induction E using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,Finsupp.add_apply,ha,hb,add_zero]
  | single P n =>
    rw [localize_single,Finsupp.smul_apply,fibreCycle_apply,if_neg (hz P),smul_zero]

theorem support_localize {E : Curve.Divisor ℚ K} (hz : z ∈ (S.localize ρ E).support) :
    ∃ P ∈ E.support, z ∈ S.restrict ρ P := by
  have hn := Finsupp.mem_support_iff.mp hz
  by_cases h : ∃ P, z ∈ S.restrict ρ P
  · obtain ⟨P,hP⟩ := h
    exact ⟨P,Finsupp.mem_support_iff.mpr (by rwa [S.localize_apply E hP] at hn),hP⟩
  exact (hn (S.localize_vanish E (not_exists.mp h))).elim

theorem support_inside {E : Curve.Divisor ℚ K} (hz : z ∈ (S.localize ρ E).support) :
    ‖z.val‖ < ρ := by
  obtain ⟨P,_,hP⟩ := S.support_localize hz
  exact (Finset.mem_filter.mp hP).2

theorem localize_pos {E : Curve.Divisor ℚ K} (hE : 0 ≤ E) (ρ : ℝ) :
    0 ≤ S.localize ρ E := by
  intro z
  by_cases h : ∃ P, z ∈ S.restrict ρ P
  · obtain ⟨P,hP⟩ := h
    rw [S.localize_apply E hP]
    exact hE P
  rw [S.localize_vanish E (not_exists.mp h)]
  exact le_rfl

theorem localize_mono (ρ : ℝ) : Monotone (S.localize ρ) := by
  intro D E h
  simpa only [map_sub,sub_nonneg] using S.localize_pos (sub_nonneg.mpr h) ρ

theorem localize_le {E : Curve.Divisor ℚ K} (hE : 0 ≤ E) {σ : ℝ} (h : ρ ≤ σ) :
    S.localize ρ E ≤ S.localize σ E := by
  intro z
  by_cases hz : z ∈ (S.localize ρ E).support
  · obtain ⟨P,_,hP⟩ := S.support_localize hz
    rw [S.localize_apply E hP,S.localize_apply E (S.restrict_mono P h hP)]
  rw [Finsupp.notMem_support_iff.mp hz]
  exact S.localize_pos hE σ z

end Fibres
end CuspZeros

end
end DiskLocalization

section DiskFull

/-! Signed rational divisors supported entirely in one disk. -/

open Curve ColemanLog
open scoped Classical
noncomputable section
namespace CuspZeros

variable {K : Type} [Field K] [Algebra ℚ K] {ℓ : ℕ} [Fact ℓ.Prime]
    {o : Place ℚ K} {S : Fibres o ℓ} {E F : Curve.Divisor ℚ K} {ρ : ℝ}

namespace Fibres

def Full (S : Fibres o ℓ) (E : Curve.Divisor ℚ K) : Prop :=
  ∀ Q ∈ E.support, (S.atPoint Q).card = Q.deg

theorem full_iff (hE : 0 ≤ E) : S.Full E ↔ S.count 1 E = E.deg := by
  rw [S.count_eq_iff hE,S.restrict_one]
  rfl

theorem Full.zero (S : Fibres o ℓ) : S.Full 0 := by simp [Full]

theorem Full.origin (S : Fibres o ℓ) (ho : o.deg = 1) (n : ℤ) :
    S.Full (Finsupp.single o n) := by
  intro Q hQ
  by_cases he : Q = o
  · rw [he,S.atOrigin,Finset.card_singleton,ho]
  exact (Finsupp.mem_support_iff.mp hQ (Finsupp.single_eq_of_ne he)).elim

theorem Full.of_support (h : S.Full E) (hsub : F.support ⊆ E.support) : S.Full F :=
  fun Q hQ => h Q (hsub hQ)

theorem Full.add (hE : S.Full E) (hF : S.Full F) : S.Full (E+F) := by
  intro Q hQ
  rcases Finset.mem_union.mp (Finsupp.support_add hQ) with h|h
  · exact hE _ h
  · exact hF _ h

theorem Full.neg (hE : S.Full E) : S.Full (-E) :=
  hE.of_support (by rw [Finsupp.support_neg])

theorem Full.sub (hE : S.Full E) (hF : S.Full F) : S.Full (E-F) := by
  rw [sub_eq_add_neg]
  exact hE.add hF.neg

theorem Full.smul (hE : S.Full E) (m : ℤ) : S.Full (m • E) := by
  apply hE.of_support
  intro Q hQ
  by_contra hn
  apply Finsupp.mem_support_iff.mp hQ
  rw [Finsupp.smul_apply,Finsupp.notMem_support_iff.mp hn,smul_zero]

theorem Full.sum {ι : Type*} {s : Finset ι} {f : ι → Curve.Divisor ℚ K}
    (h : ∀ i ∈ s, S.Full (f i)) : S.Full (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact Full.zero _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Full.mono (hE : S.Full E) (hF : 0 ≤ F) (hle : F ≤ E) : S.Full F := by
  apply hE.of_support
  intro Q hQ
  have hpos : 0 < F Q := lt_of_le_of_ne (hF Q) (Ne.symm (Finsupp.mem_support_iff.mp hQ))
  exact Finsupp.mem_support_iff.mpr (hpos.trans_le (hle Q)).ne'

theorem Full.degree (hE : S.Full E) : (S.localize 1 E).degree = E.deg := by
  rw [S.degree_localize,S.count_apply,S.restrict_one,Curve.Divisor.deg_eq_sum]
  exact Finset.sum_congr rfl fun P hP => by rw [hE P hP]

theorem localize_at (S : Fibres o ℓ) (E : Curve.Divisor ℚ K)
    {Q : Place ℚ K} {z : Disk ℓ} (hz : z ∈ S.atPoint Q) : S.localize 1 E z = E Q := by
  exact S.localize_apply E (by rwa [S.restrict_one])

theorem localize_at_origin (S : Fibres o ℓ) (E : Curve.Divisor ℚ K) :
    S.localize 1 E (CuspZeros.origin ℓ) = E o :=
  S.localize_at E (Q := o) (by rw [S.atOrigin];exact Finset.mem_singleton_self _)

theorem Full.exists_site [IsFunctionField ℚ K] (hE : S.Full E)
    {Q : Place ℚ K} (hQ : Q ∈ E.support) : (S.atPoint Q).Nonempty :=
  Finset.card_pos.mp (by rw [hE Q hQ];exact Q.deg_pos)

theorem Full.radius (hE : S.Full E)
    (hs : ∀ z ∈ (S.localize 1 E).support, ‖z.val‖ < ρ) :
    ∀ Q ∈ E.support, (S.restrict ρ Q).card = Q.deg := by
  intro Q hQ
  have he : S.restrict ρ Q = S.atPoint Q := by
    refine Finset.filter_true_of_mem fun z hz => hs z ?_
    rw [Finsupp.mem_support_iff,S.localize_at E hz]
    exact Finsupp.mem_support_iff.mp hQ
  rw [he,hE Q hQ]

end Fibres

def centered (o : Place ℚ K) (E : Curve.Divisor ℚ K) : Curve.Divisor ℚ K :=
  E - Finsupp.single o E.deg

theorem degree_centered (ho : o.deg = 1) (E : Curve.Divisor ℚ K) :
    (centered o E).deg = 0 := by simp [centered,ho]

theorem Fibres.Full.centered (hE : S.Full E) (ho : o.deg = 1) :
    S.Full (CuspZeros.centered o E) :=
  hE.sub (Fibres.Full.origin S ho _)

theorem localize_centered (S : Fibres o ℓ) (E : Curve.Divisor ℚ K) :
    S.localize 1 (centered o E) = S.localize 1 E - Finsupp.single (origin ℓ) E.deg := by
  rw [centered,map_sub,S.localize_origin zero_lt_one]

end CuspZeros

end
end DiskFull
