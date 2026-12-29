import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M02
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M03
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M15
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M19
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M20
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M22

noncomputable section

-- === StanleyM3.Obstruction.Leading ===
section
/-! Partial agreement of the two rows at the common labels.
The off-diagonal leading form is the same after rescaling. -/
namespace StanleyM3.Obstruction
open Polynomial Finset RTree
open M3 (cost part tailQ)
open MvPolynomial (pderiv pderiv_mul pderiv_X_of_ne pderiv_X_self)
variable {g : Candidates} {d : ℕ → ℕ} {e : ℕ} {β : ℚ} {u : g.Run d}

theorem line_z (w : Window) (β : ℚ) : pderiv (w.a-w.k) (line w β) = p w.k := by
  have := w.half
  have := w.ra
  simp [line,p,pderiv_X_of_ne (show w.k ≠ w.a-w.k by omega),pderiv_X_of_ne w.ra.ne]

theorem line_ne (w : Window) (β : ℚ) : line w β ≠ 0 := by
  intro hz
  have he := line_z w β
  rw [hz,map_zero] at he
  exact MvPolynomial.X_ne_zero w.k he.symm

theorem sc_ne {c : ℚ} (h : c ≠ 0) : sc c ≠ 0 := by
  simpa [sc] using h

structure Aligned (g : Candidates) (β : ℚ) : Prop where
  shared : ∃ a, ∀ i, g.leftLast i = a + β*g.b i ∧ g.rightLast i = a + β*g.b i

theorem Aligned.ne (h : Aligned g β) : β ≠ 0 := by
  obtain ⟨_,he⟩ := h.shared
  exact (g.limits.affine_bound g.paired g.cmp.toPair he).1

theorem Aligned.pack (h : Aligned g β) (u : g.Run d) : Packing u.w := by
  obtain ⟨_,he⟩ := h.shared
  exact u.packing he

theorem Aligned.form (h : Aligned g β) (u : g.Run d) :
    ∃ b : R, ∀ σ i, lin g (g.branch σ i) = b + sc (g.b i) * line u.w β := by
  obtain ⟨a,ha⟩ := h.shared
  refine ⟨sc a * p g.r,?_⟩
  intro σ i
  have he : (Path.number (g.branch σ i) g.k : ℚ) = g.b i := by
    cases σ
    · exact g.left_label i
    exact g.right_label i
  have hr : (Path.number (g.branch σ i) g.r : ℚ) = a + β*g.b i := by
    cases σ
    · exact (ha i).1
    exact (ha i).2
  have hh (n : ℕ) : (n : R) = sc n := (map_natCast _ _).symm
  change lin g _ = _ + _ * (p g.k * (1+p g.z) + sc β * p g.r)
  rw [lin,hh,hh,he,hr]
  simp only [sc,map_add,map_mul]
  ring

/-- Cost differences start at order e with the common direction L. -/
structure Leading (u : g.Run d) (e : ℕ) (β : ℚ) : Prop where
  dvd : ∀ σ τ i j, X^e ∣ u.A τ j - u.A σ i
  first : ∀ σ τ i j, row d e (g.branch τ j) - row d e (g.branch σ i) =
    sc (g.b j-g.b i) * line u.w β

theorem Aligned.leading (h : Aligned g β) (u : g.Run d) (hd : Direction g d e)
    (hh : ∀ t, 0 < t → t < e → ∀ x ∈ g.B, ∀ y ∈ g.B, row d t x = row d t y) :
    Leading u e β := by
  constructor
  · intro σ τ i j
    apply X_pow_dvd_iff.mpr
    intro t ht
    rw [coeff_sub]
    rcases t.eq_zero_or_pos with rfl|ht'
    · have he := (u.A_zero σ i).trans (u.A_zero τ j).symm
      rw [coeff_neg,coeff_neg,neg_inj] at he
      rw [he,sub_self]
    exact sub_eq_zero.mpr (hh _ ht' ht _ (g.mem τ j) _ (g.mem σ i))
  intro σ τ i j
  obtain ⟨b,he⟩ := h.form u
  rw [row,row,hd.difference (g.mem σ i) (g.mem τ j),he,he]
  unfold sc
  rw [map_sub]
  ring

theorem Aligned.final (h : Aligned g β) (u : g.Run g.finalCost) : Leading u 1 β :=
  h.leading u g.final_direction (by intros; omega)

theorem Aligned.probe (h : Aligned g β) (u : g.Run g.probeCost) : Leading u 4 β := by
  refine h.leading u g.probe_direction ?_
  intro t ht ht' x hx y hy
  by_cases h3 : t = 3
  · subst t; exact g.probe_three hy hx
  rw [row,row,g.probe_small ht (by omega),g.probe_small ht (by omega)]

namespace Candidates.Run
variable (u : g.Run d)

def weight (i : Fin g.m) : ℚ := -∏ j ∈ g.others i, (g.b j - g.b i)

theorem weight_ne (i : Fin g.m) : weight (g := g) i ≠ 0 :=
  neg_ne_zero.mpr (prod_ne_zero_iff.mpr fun _ hj => g.other hj)

def normal (i : Fin g.m) : R[X] := C (sc (weight i)) * (u.A true i - u.A false i)
def off (e : ℕ) (σ : Bool) (i j : Fin g.m) : R[X] :=
  C (sc ((g.b j - g.b i)⁻¹)) * skipCost e (u.A (!σ) j - u.A σ i)
def offProd (e : ℕ) (σ : Bool) (i : Fin g.m) : R[X] :=
  ∏ j ∈ g.others i, u.off e σ i j

theorem normal_coeff (i : Fin g.m) (t : ℕ) :
    (u.normal i).coeff t = sc (weight i) * diag g d i t := by
  rw [normal,coeff_C_mul,coeff_sub]; rfl

theorem off_coeff (e : ℕ) (σ : Bool) (i j : Fin g.m) (t : ℕ) :
    (u.off e σ i j).coeff t = sc ((g.b j-g.b i)⁻¹) *
      (row d (e+t) (g.branch (!σ) j) - row d (e+t) (g.branch σ i)) := by
  rw [off,coeff_C_mul,skipCost_coeff,coeff_sub]; rfl

end Candidates.Run

namespace Leading
variable (h : Leading u e β)

include h in
theorem off_zero (σ : Bool) (i j : Fin g.m) (hj : j ∈ g.others i) :
    (u.off e σ i j).coeff 0 = line u.w β := by
  rw [u.off_coeff,Nat.add_zero,h.first,← mul_assoc]
  simp only [sc,← map_mul,inv_mul_cancel₀ (g.other hj),map_one,one_mul]

include h in
theorem prod_zero (σ : Bool) (i : Fin g.m) :
    (u.offProd e σ i).coeff 0 = line u.w β ^ (g.n+2) := by
  rw [Candidates.Run.offProd,product_0,prod_congr rfl (h.off_zero σ i),prod_const,g.card_others]

include h in
theorem restore (σ : Bool) (i j : Fin g.m) (hj : j ∈ g.others i) :
    u.A (!σ) j - u.A σ i = X^e * C (sc (g.b j-g.b i)) * u.off e σ i j := by
  rw [Candidates.Run.off,mul_assoc,← mul_assoc (C _),← map_mul]
  simp only [sc,← map_mul,mul_inv_cancel₀ (g.other hj),map_one,one_mul]
  exact (skipCost_restore (h.dvd ..)).symm

include h in
theorem expand (σ : Bool) (i : Fin g.m) :
    u.F.eval (-u.A σ i) =
      X^(e*(g.n+2)) * (u.normal i * u.offProd e σ i) := by
  rw [u.F_cross,prod_congr rfl (h.restore σ i),prod_mul_distrib,prod_mul_distrib,prod_const,
    g.card_others,← pow_mul,Candidates.Run.normal,Candidates.Run.weight,Candidates.Run.offProd]
  simp only [sc,map_neg,map_prod]
  ring

end Leading



namespace Candidates.Run
variable (u : g.Run d)
abbrev q (e : ℕ) := u.t - e*(g.n+2)
abbrev J (e : ℕ) (i : Fin g.m) (t : ℕ) := (u.normal i).coeff (u.q e + t)
abbrev D (_u : g.Run d) (σ : Bool) (i : Fin g.m) (t : ℕ) :=
  ∑ j ∈ g.others i, sc ((g.b j-g.b i)⁻¹) *
    (row d t (g.branch (!σ) j) - row d t (g.branch σ i))

theorem J_eq (e : ℕ) (i : Fin g.m) (t : ℕ) :
    u.J e i t = sc (weight i) * diag g d i (u.q e+t) := u.normal_coeff ..

theorem J_block (e : ℕ) (i : Fin g.m) (t : ℕ) : Block u.w (u.J e i t) := by
  rw [u.J_eq]
  exact (diag_block u _ _).scale _

theorem J_grade (e : ℕ) (i : Fin g.m) (t : ℕ) : HasCost d (u.q e+t) (u.J e i t) := by
  rw [u.J_eq]
  exact (diag_grade g d i _).scale _

end Candidates.Run

namespace Leading
variable (h : Leading u e β)
include h

theorem q_eq : u.q e + e*(g.n+2) = u.t := by
  let i : Fin g.m := ⟨0,by have := g.three; omega⟩
  have he : X^(e*(g.n+2)) ∣ u.F.eval (-u.A false i) :=
    ⟨_,h.expand false i⟩
  exact Nat.sub_add_cancel ((HighCol.at_dvd_iff (u.F_at false i) u.F_ne).mp he)

theorem order (σ : Bool) (i : Fin g.m) :
    HighCol.At (u.normal i * u.offProd e σ i) (u.q e) u.S := by
  have hh := u.F_at σ i
  rw [h.expand] at hh
  constructor
  · apply X_pow_dvd_iff.mpr
    intro j hj
    rw [← coeff_X_pow_mul _ (e*(g.n+2))]
    exact X_pow_dvd_iff.mp hh.dvd _ (by rw [← h.q_eq]; omega)
  rw [← coeff_X_pow_mul _ (e*(g.n+2)),h.q_eq,hh.coeff]

theorem raw (i : Fin g.m) :
    HighCol.At (u.normal i) (u.q e) (u.J e i 0) ∧
    u.J e i 0 * line u.w β ^ (g.n+2) = u.S := by
  have he := (h.order false i).cancel_right (by rw [h.prod_zero]; exact pow_ne_zero _ (line_ne u.w β))
  rw [h.prod_zero] at he
  exact he

theorem J_ne (i : Fin g.m) : u.J e i 0 ≠ 0 :=
  left_ne_zero_of_mul ((h.raw i).2.trans_ne u.F_ne)

theorem J_eq (i j : Fin g.m) : u.J e i 0 = u.J e j 0 :=
  mul_right_cancel₀ (pow_ne_zero _ (line_ne u.w β)) ((h.raw i).2.trans (h.raw j).2.symm)

theorem before (i : Fin g.m) (t : ℕ) (ht : t < u.q e) : diag g d i t = 0 := by
  have he := X_pow_dvd_iff.mp (h.raw i).1.dvd _ ht
  rw [u.normal_coeff] at he
  exact (mul_eq_zero.mp he).resolve_left (sc_ne (Candidates.Run.weight_ne i))

theorem J_range (i : Fin g.m) (ν : Exp) (hc : clean u.w ν) (he : (u.J e i 0).coeff ν ≠ 0) :
    0 < orig ν ∧ orig ν < u.w.a := by
  rw [u.J_eq,Nat.add_zero,MvPolynomial.coeff_C_mul] at he
  exact ⟨diag_pos (right_ne_zero_of_mul he),
    diag_lt u hc (right_ne_zero_of_mul he) (h.before i)⟩

theorem coefficient (σ : Bool) (i : Fin g.m) (j : ℕ) :
    (u.F.eval (-u.A σ i)).coeff (u.t+j) =
      (skipCost (u.q e) (u.normal i) * u.offProd e σ i).coeff j := by
  have hh := h.expand σ i
  rw [← skipCost_restore (h.raw i).1.dvd,mul_assoc (X^u.q e),← mul_assoc,← pow_add,
    Nat.add_comm _ (u.q e),h.q_eq] at hh
  rw [hh,Nat.add_comm u.t j,coeff_X_pow_mul]

theorem next_one (σ : Bool) (i : Fin g.m) :
    (u.F.eval (-u.A σ i)).coeff (u.t+1) =
      u.J e i 1 * line u.w β ^ (g.n+2) +
      u.J e i 0 * (line u.w β ^ (g.n+1) * u.D σ i (e+1)) := by
  rw [h.coefficient,mul_1,h.prod_zero,skipCost_coeff,skipCost_coeff,add_comm]
  have hr := product_next (j := 1) one_pos (.inl rfl) (h.off_zero σ i)
  rw [g.card_others] at hr
  simp only [u.off_coeff] at hr
  rw [Candidates.Run.offProd,hr]
  rfl

end Leading


end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.Probe ===
section
/-! The auxiliary costs separate the sixth and seventh layers.
Primality and the missing mixed mark replace a pole calculation. -/
namespace StanleyM3.Obstruction
open Polynomial Finset RTree
open MvPolynomial (pderiv pderiv_mul pderiv_X_of_ne pderiv_X_self)
variable {g : Candidates} {d : ℕ → ℕ} {e : ℕ} {β : ℚ}

theorem line_prime (w : Window) (hβ : β ≠ 0) : Prime (line w β) := by
  apply HighCol.constant_prime (i := w.r) hβ
  simp [line,p,pderiv_X_of_ne w.kr.ne,pderiv_X_of_ne w.ra.ne.symm]

theorem line_fixed (w : Window) (β : ℚ) {F : R} (hh : pderiv (w.a-w.k) F = 0)
    (hd : line w β ∣ F) : F = 0 := by
  by_contra hn
  exact HighCol.missing_mark (line_z w β) (by rw [hh,map_zero]) (by rw [hh,map_zero]) hn hd

namespace Candidates.Run
variable (u : g.Run d)

theorem J_avoids (β : ℚ) (e : ℕ) (i : Fin g.m) (t : ℕ) (hn : u.J e i t ≠ 0) :
    ¬ line u.w β ∣ u.J e i t := by
  refine HighCol.missing_mark (line_z u.w β) ?_ ?_ hn
  · change pderiv g.z (pderiv g.z _) = 0
    rw [u.J_eq,pderiv_mul,scalar_pd,zero_mul,zero_add,pderiv_mul,scalar_pd,zero_mul,zero_add]
    have hh := g.khalf
    have he : pderiv g.z (pderiv g.z (diag g d i (u.q e+t))) = 0 :=
      Connected.pderiv_of_degree ((M3.pd_bound (diag_bound ..) _).trans_lt (by unfold z; omega))
    rw [he,mul_zero]
  change pderiv g.k (pderiv g.z _) = 0
  rw [u.J_eq,pderiv_mul,scalar_pd,zero_mul,zero_add,pderiv_mul,scalar_pd,zero_mul,zero_add,
    diag_mixed,mul_zero]

theorem probe_off (u : g.Run g.probeCost) (σ : Bool) (i j : Fin g.m) :
    (u.off 4 σ i j).coeff 1 = 0 := by
  rw [u.off_coeff,row,row,g.probe_five,g.probe_five,sub_zero,mul_zero]

theorem probe_z (u : g.Run g.probeCost) (σ : Bool) (i : Fin g.m) {t : ℕ}
    (ht : t = 6 ∨ t = 7) : pderiv g.z (u.D σ i t) = 0 := by
  rw [D,map_sum]
  refine sum_eq_zero fun j _ => ?_
  rw [pderiv_mul,scalar_pd,zero_mul,zero_add,map_sub,
    Candidates.no_z_probe ht (g.order ..),Candidates.no_z_probe ht (g.order ..),sub_zero,mul_zero]

end Candidates.Run

namespace Leading
variable {u : g.Run g.probeCost} (h : Leading u 4 β)
include h

theorem probe_common (σ τ : Bool) (i j : Fin g.m) {t : ℕ} (ht : t < 4) :
    (u.F.eval (-u.A σ i)).coeff (u.t+t) = (u.F.eval (-u.A τ j)).coeff (u.t+t) := by
  have he := X_pow_dvd_iff.mp (u.F_increment σ τ i j (h.dvd ..)).dvd (u.t+t)
    (Nat.add_lt_add_left ht _)
  rwa [coeff_sub,sub_eq_zero] at he

omit h in
theorem probe_gap (σ : Bool) (i : Fin g.m) :
    (u.offProd 4 σ i).coeff 1 = 0 := product_gap (fun j _ => u.probe_off σ i j)

theorem probe_coeff (σ : Bool) (i : Fin g.m) {t : ℕ} (ht : t = 2 ∨ t = 3) :
    (u.offProd 4 σ i).coeff t = line u.w β ^ (g.n+1) * u.D σ i (4+t) := by
  have hr := product_next (j := t) (by omega)
    (.inr ⟨by omega,fun j _ => u.probe_off σ i j⟩) (h.off_zero σ i)
  rw [g.card_others] at hr
  simp only [u.off_coeff] at hr
  exact hr

theorem probe_J (i j : Fin g.m) : u.J 4 i 1 = u.J 4 j 1 := by
  have he := h.probe_common false false i j (t := 1) (by decide)
  rw [h.coefficient,h.coefficient,mul_1,mul_1,probe_gap,probe_gap,
    mul_zero,mul_zero,zero_add,zero_add,h.prod_zero,h.prod_zero,
    skipCost_coeff,skipCost_coeff] at he
  exact mul_right_cancel₀ (pow_ne_zero _ (line_ne u.w β)) he

theorem probe_two (σ : Bool) (i : Fin g.m) :
    (u.F.eval (-u.A σ i)).coeff (u.t+2) =
      (u.J 4 i 2 * line u.w β + u.J 4 i 0 * u.D σ i 6) * line u.w β ^ (g.n+1) := by
  rw [h.coefficient,mul_2,h.prod_zero,probe_gap,h.probe_coeff _ _ (.inl rfl),
    skipCost_coeff,skipCost_coeff,skipCost_coeff,pow_succ _ (g.n+1)]
  unfold Candidates.Run.J
  ring

theorem probe_three (σ : Bool) (i : Fin g.m) :
    (u.F.eval (-u.A σ i)).coeff (u.t+3) =
      (u.J 4 i 3 * line u.w β + u.J 4 i 0 * u.D σ i 7 + u.J 4 i 1 * u.D σ i 6) *
        line u.w β ^ (g.n+1) := by
  rw [h.coefficient,mul_3,h.prod_zero,probe_gap,h.probe_coeff _ _ (.inr rfl),
    h.probe_coeff _ _ (.inl rfl),skipCost_coeff,skipCost_coeff,skipCost_coeff,skipCost_coeff,
    pow_succ _ (g.n+1)]
  unfold Candidates.Run.J
  ring

theorem probe_equal (hβ : β ≠ 0) (σ τ : Bool) (i j : Fin g.m) {t : ℕ}
    (ht : t = 6 ∨ t = 7) (A B : R)
    (he : A * line u.w β + u.J 4 i 0 * u.D σ i t =
      B * line u.w β + u.J 4 j 0 * u.D τ j t) : u.D σ i t = u.D τ j t := by
  have hd : line u.w β ∣ u.J 4 i 0 * (u.D σ i t - u.D τ j t) := by
    refine ⟨B-A,?_⟩
    rw [← h.J_eq i j] at he
    linear_combination he
  have hg := ((line_prime u.w hβ).dvd_mul.mp hd).resolve_left
    (u.J_avoids β 4 i 0 (h.J_ne i))
  apply sub_eq_zero.mp
  apply line_fixed u.w β _ hg
  change pderiv g.z _ = 0
  rw [map_sub,u.probe_z _ _ ht,u.probe_z _ _ ht,sub_zero]

theorem probe_six (hβ : β ≠ 0) (σ τ : Bool) (i j : Fin g.m) :
    u.D σ i 6 = u.D τ j 6 := by
  have he := h.probe_common σ τ i j (t := 2) (by decide)
  rw [h.probe_two,h.probe_two] at he
  exact h.probe_equal hβ σ τ i j (.inl rfl) _ _
    (mul_right_cancel₀ (pow_ne_zero _ (line_ne u.w β)) he)

theorem probe_seven (hβ : β ≠ 0) (σ τ : Bool) (i j : Fin g.m) :
    u.D σ i 7 = u.D τ j 7 := by
  have he := h.probe_common σ τ i j (t := 3) (by decide)
  rw [h.probe_three,h.probe_three,h.probe_six hβ σ τ i j,h.probe_J i j] at he
  exact h.probe_equal hβ σ τ i j (.inr rfl) _ _
    (add_right_cancel (mul_right_cancel₀ (pow_ne_zero _ (line_ne u.w β)) he))

theorem probe_const (hβ : β ≠ 0) (σ τ : Bool) (i j : Fin g.m) {t : ℕ} (ht : t = 6 ∨ t = 7) :
    u.D σ i t = u.D τ j t := by
  rcases ht with rfl|rfl
  · exact h.probe_six hβ σ τ i j
  exact h.probe_seven hβ σ τ i j

end Leading


end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.Means ===
section
/-! Averaging the row and column equations forces the means of every
two-cut count above the last column to be affine in the labels. -/
namespace StanleyM3.Obstruction
open Polynomial Finset RTree
open Moments (divided divided_erase divided_affine)
variable {g : Candidates} {d : ℕ → ℕ} {β : ℚ}

def mean (g : Candidates) (f : RTree → ℚ) (i : Fin g.m) : ℚ := (f (g.x i) + f (g.y i)) / 2
def affineMean (g : Candidates) (f : RTree → ℚ) : Prop :=
  ∃ a b : ℚ, ∀ i, mean g f i = a + b*g.b i

namespace Candidates.Run
variable (u : g.Run d)

def avg (i : Fin g.m) (t : ℕ) : R := sc (1/2) * (u.D false i t + u.D true i t)

def bar (_u : g.Run d) (i : Fin g.m) (t : ℕ) : R :=
  sc (1/2) * (row d t (g.x i) + row d t (g.y i))

theorem avg_diff (i : Fin g.m) (t : ℕ) :
    u.avg i t = ∑ j ∈ g.others i, sc ((g.b j-g.b i)⁻¹) * (u.bar j t - u.bar i t) := by
  rw [avg,D,D,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [Candidates.branch,Bool.not_false,Bool.not_true,ite_true,ite_false,Bool.false_eq_true,bar]
  ring

theorem avg_coeff (i : Fin g.m) (t : ℕ) (ν : Exp) :
    (u.avg i t).coeff ν =
      divided g.b (mean g fun x => (row d t x).coeff ν) i := by
  rw [u.avg_diff,MvPolynomial.coeff_sum,divided_erase]
  refine sum_congr rfl fun j _ => ?_
  simp only [mean,bar,MvPolynomial.coeff_C_mul,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,
    AddMonoidAlgebra.coeff_add,Finsupp.add_apply,div_eq_mul_inv]
  ring

theorem avg_pair (i : Fin g.m) {t v w : ℕ} (he : d v + d w = t) (hv : v ≠ g.a) :
    (u.avg i t).coeff (Finsupp.single v 1 + Finsupp.single w 1) =
    divided g.b (mean g (pairAt v w)) i := by
  rw [u.avg_coeff]
  congr 1
  funext j
  rw [mean,mean,row_coeff_pair d (g.left_size j) he hv,row_coeff_pair d (g.right_size j) he hv]

end Candidates.Run

theorem Candidates.probe_pair_cost (g : Candidates) {v w : ℕ} (hw : g.r ≤ w) (hv : w < v)
    (ha : v+w < g.a) : g.probeCost v + g.probeCost w = 6 ∨ g.probeCost v + g.probeCost w = 7 := by
  have := g.kr
  have := g.nk
  unfold Candidates.probeCost Candidates.price Candidates.z
  split_ifs <;> omega

theorem Aligned.aux_pair (h : Aligned g β) (v w : ℕ) (hw : g.r ≤ w) (hv : w < v)
    (ha : v+w < g.a) : affineMean g (pairAt v w) := by
  obtain ⟨u⟩ := g.run g.probe_free
  have hr := h.probe u
  have ht := g.probe_pair_cost hw hv ha
  have he (i : Fin g.m) := u.avg_pair i (w := w) (v := v) rfl (by omega)
  apply divided_affine g.b_inj (c := divided g.b (mean g (pairAt v w)) g.first)
  intro i
  rw [← he,← he,Candidates.Run.avg,Candidates.Run.avg,hr.probe_const h.ne false false i g.first ht,
    hr.probe_const h.ne true true i g.first ht]

theorem Aligned.rule (h : Aligned g β) : Rule g (affineMean g) := by
  refine ⟨?_,?_,?_,?_,?_,?_,h.aux_pair⟩
  · rintro f h ⟨a,b,he⟩ hh
    refine ⟨a,b,fun i => ?_⟩
    rw [← he,mean,mean,hh _ (g.left i),hh _ (g.right i)]
  · intro c
    exact ⟨c,0,fun i => by simp [mean]⟩
  · obtain ⟨a,ha⟩ := h.shared
    refine ⟨a,β,fun i => ?_⟩
    change (g.leftLast i + g.rightLast i)/2 = _
    rw [(ha i).1,(ha i).2]
    ring
  · rintro f h ⟨a,b,he⟩ ⟨c,d,hf⟩
    refine ⟨a+c,b+d,fun i => ?_⟩
    unfold mean at *
    linear_combination he i + hf i
  · rintro f h ⟨a,b,he⟩ ⟨c,d,hf⟩
    refine ⟨a-c,b-d,fun i => ?_⟩
    unfold mean at *
    linear_combination he i - hf i
  rintro c f ⟨a,b,he⟩
  refine ⟨c*a,c*b,fun i => ?_⟩
  unfold mean at *
  linear_combination c * he i

/-- The square term is forced by the equal last counts. -/
theorem Aligned.square (h : Aligned g β) :
    ∃ a b, ∀ i, mean g (pairAt g.r g.r) i = a + b*g.b i + β^2/2 * (g.b i)^2 := by
  obtain ⟨a,b,he⟩ := h.rule.diagonal
  obtain ⟨c,hc⟩ := h.shared
  refine ⟨(a+c^2)/2,b/2+c*β,fun i => ?_⟩
  specialize he i
  change ((2 * pairAt _ _ (g.x i) - (g.leftLast i)^2) +
    (2 * pairAt _ _ (g.y i) - (g.rightLast i)^2))/2 = _ at he
  rw [(hc i).1,(hc i).2] at he
  unfold mean
  linear_combination he/2

end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.SecondForm ===
section
/-! Computing the quadratic in the averaged first correction. -/
namespace StanleyM3.Obstruction
open Polynomial Finset RTree
open Moments (divided divided_erase)
variable {g : Candidates} {β : ℚ}

theorem divided_square {f : Fin g.m → ℚ} {a b c : ℚ}
    (he : ∀ i, f i = a+b*g.b i + c*(g.b i)^2) (i : Fin g.m) :
    divided g.b f i =
      ((g.n+2 : ℕ) : ℚ) * b + c * (∑ j, g.b j) + ((g.n+1 : ℕ) : ℚ) * c * g.b i := by
  rw [divided_erase]
  have h (j : Fin g.m) (hj : j ∈ g.others i) :
      (f j-f i)/(g.b j - g.b i) = (b+c*g.b i) + c*g.b j := by
    rw [he,he,div_eq_iff (g.other hj)]
    ring
  rw [sum_congr rfl h,sum_add_distrib,sum_const,nsmul_eq_mul,g.card_others,← mul_sum,
    ← add_sum_erase _ g.b (mem_univ i)]
  unfold Candidates.others
  push_cast
  ring

namespace Candidates.Run
variable (u : g.Run g.finalCost)

theorem bar_quad (i : Fin g.m) : u.bar i 2 =
    sc (mean g (pairAt g.k g.k) i) * p g.k ^ 2 +
    sc (mean g (pairAt g.k g.r) i) * (p g.k * p g.r) +
    sc (mean g (pairAt g.r g.r) i) * p g.r ^ 2 := by
  rw [bar,final_quad (g.left_size i),final_quad (g.right_size i)]
  have he (x y : ℚ) : sc ((x+y)/2) = (sc x + sc y) * sc (1/2) := by
    rw [show (x+y)/2 = (x+y)*(1/2) by ring]
    simp only [sc,map_add,map_mul]
  simp only [mean,he,quadraticRow,pairAt]
  ring

theorem avg_quad (i : Fin g.m) : u.avg i 2 =
    sc (divided g.b (mean g (pairAt g.k g.k)) i) * p g.k ^ 2 +
    sc (divided g.b (mean g (pairAt g.k g.r)) i) * (p g.k * p g.r) +
    sc (divided g.b (mean g (pairAt g.r g.r)) i) * p g.r ^ 2 := by
  rw [u.avg_diff,divided_erase,divided_erase,divided_erase]
  simp only [sc,map_sum,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [u.bar_quad,u.bar_quad]
  simp only [div_eq_mul_inv,map_mul,map_sub,sc]
  ring

end Candidates.Run

theorem Aligned.correction (h : Aligned g β) (u : g.Run g.finalCost)
    (i j : Fin g.m) (hji : g.b j ≠ g.b i) :
    ∃ δ lam, sc ((g.b j-g.b i)⁻¹) * (u.avg j 2 - u.avg i 2) = quadratic u.w β δ lam := by
  let L v w := divided g.b (mean g (pairAt v w))
  let D v w := (g.b j-g.b i)⁻¹ * (L v w j - L v w i)
  have hrr : D g.r g.r = ((g.n+1:ℕ):ℚ)/2 * β^2 := by
    obtain ⟨a,b,he⟩ := h.square
    unfold D L
    apply mul_left_cancel₀ (sub_ne_zero.mpr hji)
    rw [divided_square he,divided_square he,← mul_assoc,mul_inv_cancel₀ (sub_ne_zero.mpr hji)]
    ring
  refine ⟨D g.k g.k,D g.k g.r / β,?_⟩
  have he : quadratic u.w β (D g.k g.k) (D g.k g.r/β) =
      sc (D g.k g.k) * p g.k^2 + sc (D g.k g.r) * (p g.k * p g.r) +
        sc (D g.r g.r) * p g.r^2 := by
    have hb : sc (D g.k g.r/β) * sc β = sc (D g.k g.r) := by
      simp only [sc,← map_mul,div_mul_cancel₀ _ h.ne]
    rw [hrr,← hb]
    change sc (D g.k g.k) * p g.k^2 + sc (D g.k g.r/β) * p g.k * (sc β * p g.r) +
      sc (((g.n+1:ℕ):ℚ)/2) * (sc β * p g.r)^2 = _
    rw [show sc (((g.n+1:ℕ):ℚ)/2 * β^2) =
        sc (((g.n+1:ℕ):ℚ)/2) * (sc β)^2 by simp only [sc,map_mul,map_pow]]
    ring
  rw [he,u.avg_quad,u.avg_quad]
  simp only [D,L,sc,map_mul,map_sub]
  ring

end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.Forced ===
section
/-! The forced identities at the genuine root, and their obstruction
for every paired array with a common affine last column. -/
namespace StanleyM3.Obstruction
open Polynomial Finset RTree
variable {g : Candidates} {β δ lam : ℚ} {u : g.Run g.finalCost}

theorem half_two : sc (1/2) * 2 = 1 := by
  have hh : (2:R) = sc 2 := (map_ofNat _ _).symm
  rw [hh]
  norm_num [sc,← map_mul]

namespace Leading
variable (h : Leading u 1 β)
include h

theorem final_row (σ : Bool) (i j : Fin g.m) :
    sc (g.b j-g.b i) * u.Tdot =
      (u.J 1 i 1 - u.J 1 j 1) * line u.w β ^ (g.n+1) -
      u.J 1 i 0 * (u.D σ j 2 - u.D σ i 2) * line u.w β ^ g.n := by
  have he := (u.F_increment σ σ i j (h.dvd ..)).coeff
  rw [coeff_sub,h.first,h.next_one,h.next_one,← h.J_eq i j,pow_succ _ (g.n+1),
    pow_succ _ g.n] at he
  apply mul_right_cancel₀ (line_ne u.w β)
  rw [pow_succ _ g.n]
  linear_combination -he

theorem averaged (i j : Fin g.m) :
    sc (g.b j-g.b i) * u.Tdot =
      (u.J 1 i 1 - u.J 1 j 1) * line u.w β ^ (g.n+1) -
      u.J 1 i 0 * (u.avg j 2 - u.avg i 2) * line u.w β ^ g.n := by
  have h₁ := h.final_row false i j
  have h₂ := h.final_row true i j
  have he := congrArg (fun x : R => sc (1/2)*x) (congrArg₂ (· + ·) h₁ h₂)
  simp only [← two_mul,← mul_assoc (sc (1/2)) 2,half_two,one_mul] at he
  rw [he,Candidates.Run.avg,Candidates.Run.avg]
  linear_combination ((u.J 1 i 1 - u.J 1 j 1) * line u.w β ^ (g.n+1)) * half_two

theorem final_deriv (i j : Fin g.m) (hji : g.b j ≠ g.b i)
    (hc : sc ((g.b j-g.b i)⁻¹) * (u.avg j 2 - u.avg i 2) = quadratic u.w β δ lam) :
    u.Tdot = sc ((g.b j-g.b i)⁻¹) * (u.J 1 i 1-u.J 1 j 1) * line u.w β ^ (g.n+1) -
        u.J 1 i 0 * quadratic u.w β δ lam * line u.w β ^ g.n := by
  have he := congrArg (fun x : R => sc ((g.b j-g.b i)⁻¹) * x) (h.averaged i j)
  have hi : sc ((g.b j-g.b i)⁻¹) * sc (g.b j-g.b i) = 1 := by
    simp only [sc,← map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr hji),map_one]
  simp only [← mul_assoc (sc ((g.b j-g.b i)⁻¹)) (sc _),hi,one_mul] at he
  rw [he,← hc]
  ring

end Leading

theorem Aligned.forced (h : Aligned g β) (u : g.Run g.finalCost) :
    ∃ δ lam J E, Forced u.w g.finalCost (u.q 1) β δ lam u.output J E := by
  let i := g.first
  let j := g.second
  have hji : g.b j ≠ g.b i := g.distinct.symm
  obtain ⟨δ,lam,hc⟩ := h.correction u i j hji
  have hs := h.final u
  refine ⟨δ,lam,u.J 1 i 0,sc ((g.b j-g.b i)⁻¹) * (u.J 1 i 1 - u.J 1 j 1),?_,h.ne,
    hs.J_ne i,u.J_block ..,((u.J_block 1 i 1).sub (u.J_block 1 j 1)).scale _,
    u.J_grade 1 i 0,((u.J_grade 1 i 1).sub (u.J_grade 1 j 1)).scale _,hs.J_range i,?_,?_⟩
  · have he := hs.q_eq
    rw [one_mul] at he
    rw [show u.q 1 + (u.w.n + 2) = u.t from he]
    exact u.signal g.final_direction.k g.final_direction.r
  · rw [u.factor_eq]
    exact (hs.raw i).2.symm
  rw [u.factor_eq]
  exact hs.final_deriv i j hji hc

theorem Aligned.impossible (h : Aligned g β) : False := by
  obtain ⟨u⟩ := g.run g.final_free
  obtain ⟨_,_,_,_,hh⟩ := h.forced u
  exact hh.impossible (h.pack u)

end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.Translate ===
section
/-! Translate by the common zero- and first-order terms before taking
the first two coefficients. The translation parameter Z stays free. -/
namespace StanleyM3.Obstruction
open Polynomial Finset RTree
open HighCol (At)
variable {g : Candidates}

namespace Candidates

def common (g : Candidates) := g.f false g.first - row g.lastCost 1 (g.x g.first)
def inputDeriv (g : Candidates) (σ : Bool) := ∑ i, C (g.M σ i) * g.omitAt σ i

theorem common_add (g : Candidates) (σ : Bool) (i : Fin g.m) :
    row g.lastCost 1 (g.branch σ i) + g.common = g.f σ i := by
  rw [common]
  have he : row g.lastCost 1 (g.branch σ i) - row g.lastCost 1 (g.x g.first) =
      g.f σ i - g.f false g.first := g.last_direction.difference (g.left g.first) (g.mem σ i)
  linear_combination he

theorem Peval (g : Candidates) (σ : Bool) (Z : R) :
    (g.P σ).eval Z = ∏ i, (g.f σ i + Z) := by
  simp only [P,eval_prod,eval_add,eval_X,eval_C,add_comm Z]

theorem inputDeriv_eval (g : Candidates) (σ : Bool) (Z : R) :
    (g.inputDeriv σ).eval Z = ∑ i, g.M σ i * ∏ j ∈ g.others i, (g.f σ j + Z) := by
  simp only [inputDeriv,omitAt,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_add,eval_X,add_comm Z]

def weighted (g : Candidates) (B : Bool → Fin g.m → R) :=
  (∑ i, B false i * g.W false i) - (∑ i, B true i * g.W true i)

end Candidates

namespace Candidates.Run
variable (u : g.Run g.lastCost)

def input (Z : R) := C u.base + C (g.common + Z)*X
def layerIn (σ : Bool) (i : Fin g.m) (Z : R) := skipCost 1 (u.A σ i + u.input Z)
def productIn (σ : Bool) (Z : R) := ∏ i, u.layerIn σ i Z

theorem input_zero (Z : R) : (u.input Z).coeff 0 = u.base := by
  simp [input]

theorem input_one (Z : R) : (u.input Z).coeff 1 = g.common + Z := by
  simp [input,coeff_C]

theorem layer_zero (σ : Bool) (i : Fin g.m) (Z : R) :
    (u.layerIn σ i Z).coeff 0 = g.f σ i + Z := by
  rw [layerIn,skipCost_coeff,coeff_add,u.input_one,u.A_coeff,← add_assoc,g.common_add]

theorem layer_one (σ : Bool) (i : Fin g.m) (Z : R) :
    (u.layerIn σ i Z).coeff 1 = g.M σ i := by
  rw [layerIn,skipCost_coeff,coeff_add,input,coeff_add,coeff_C,ite_eq_right (by decide),
    coeff_mul_X,coeff_C,ite_eq_right (by decide),add_zero,add_zero]
  rfl

theorem product_zero (σ : Bool) (Z : R) :
    (u.productIn σ Z).coeff 0 = (g.P σ).eval Z := by
  simp only [productIn,product_0,u.layer_zero,g.Peval]

theorem product_one (σ : Bool) (Z : R) :
    (u.productIn σ Z).coeff 1 = (g.inputDeriv σ).eval Z := by
  simp only [productIn,product_1,u.layer_one,u.layer_zero,g.inputDeriv_eval,Candidates.others]

theorem product_expand (σ : Bool) (Z : R) :
    (∏ i, (u.A σ i + u.input Z)) = X^g.m * u.productIn σ Z := by
  have he (i : Fin g.m) : u.A σ i + u.input Z = X^1 * u.layerIn σ i Z := by
    symm
    apply skipCost_restore
    rw [pow_one,X_dvd_iff,coeff_add,u.input_zero,← u.A_zero σ i,coeff_neg,add_neg_cancel]
  rw [prod_congr rfl (fun i _ => he i),prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,pow_one]
  rfl

theorem F_product (Z : R) : u.F.eval (u.input Z) =
    X^g.m * (u.productIn false Z - u.productIn true Z) := by
  rw [u.F_eval,u.product_expand,u.product_expand,mul_sub]

variable {u : g.Run g.lastCost}

theorem matched (ht : u.t = g.m) : g.P false - g.P true = C u.S := by
  apply Polynomial.funext
  intro Z
  have he := (u.book.signal.evaluate (u.input_zero Z)).coeff
  change (u.F.eval _).coeff u.t = (u.F.eval (C u.base)).coeff u.t at he
  rw [u.F_value,u.F_product,ht,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,
    coeff_sub,u.product_zero,u.product_zero] at he
  rw [eval_sub,eval_C,he]

theorem increment (ht : u.t = g.m) (Z : R) :
    (g.inputDeriv false - g.inputDeriv true).eval Z -
      (g.inputDeriv false - g.inputDeriv true).eval 0 = Z * u.Tdot := by
  have he : X^1 ∣ u.input Z - u.input 0 := by
    rw [pow_one,X_dvd_iff,coeff_sub,u.input_zero,u.input_zero,sub_self]
  have hh := (eval_increment u.book.signal.dvd (u.input_zero Z) (u.input_zero 0) he).coeff
  change (u.F.eval _ - u.F.eval _).coeff _ = _ at hh
  rw [u.F_deriv,u.input_one,u.input_one,add_zero,add_sub_cancel_left,
    u.F_product,u.F_product,← mul_sub,ht,Nat.add_comm,coeff_X_pow_mul,
    coeff_sub,coeff_sub,coeff_sub,u.product_one,u.product_one,u.product_one,u.product_one] at hh
  rw [eval_sub,eval_sub,hh]

theorem derivative_eq (ht : u.t = g.m) : u.Tdot = g.weighted g.M := by
  let G := g.inputDeriv false - g.inputDeriv true
  have hg : G - C (G.eval 0) = X * C u.Tdot := by
    apply Polynomial.funext
    intro Z
    rw [eval_sub,eval_C,eval_mul,eval_C,eval_X]
    exact increment ht Z
  have he := congrArg (fun f : R[X] => f.coeff 1) hg
  change (_ - _ : R[X]).coeff 1 = _ at he
  rw [coeff_sub,coeff_C,ite_eq_right (by decide),sub_zero,coeff_mul_C,coeff_X_one,one_mul] at he
  simp only [G,coeff_sub,Candidates.inputDeriv,finsetSum_coeff,coeff_C_mul] at he
  exact he.symm

end Candidates.Run
end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.TopMoment ===
section
/-! Newton's identity at the first unmatched elementary function.
The omitted products are evaluated by finite descending recurrence. -/
namespace StanleyM3.Obstruction
open Polynomial Finset RTree
open Moments (power elem rootsPoly rootsPoly_coeff powers_of_constant)
variable {m : ℕ} {x y : Fin m → R} {s : R}

theorem top_power (hm : 0 < m) (he : rootsPoly x - rootsPoly y = C s) :
    power x m - power y m = -(m:R)*s := by
  have hh := congrArg (fun f : R[X] => f.coeff 0) he
  simp only [coeff_sub,rootsPoly_coeff _ (Nat.zero_le _),Nat.sub_zero,coeff_C_zero] at hh
  have hs : (∑ a ∈ antidiagonal m with a.1 ∈ Set.Ioo 0 m,
      (-1:R)^a.1 * elem x a.1 * power x a.2) =
      ∑ a ∈ antidiagonal m with a.1 ∈ Set.Ioo 0 m, (-1:R)^a.1 * elem y a.1 * power y a.2 := by
    refine sum_congr rfl fun a ha => ?_
    obtain ⟨ha,hk⟩ := mem_filter.mp ha
    have hp := mem_antidiagonal.mp ha
    obtain ⟨h₁,h₂⟩ := Set.mem_Ioo.mp hk
    have ht : elem x a.1 = elem y a.1 :=
      Moments.elem_of_power (fun k hk => powers_of_constant he (hk.trans_lt h₂))
    rw [ht,powers_of_constant he (show a.2 < m by omega)]
  rw [Moments.newton_power x hm,Moments.newton_power y hm,hs,sub_sub_sub_cancel_right,
    pow_succ,← hh]
  ring

namespace Candidates
variable (g : Candidates)

def roots (σ : Bool) (i : Fin g.m) : R := -g.f σ i

theorem P_eq (σ : Bool) : g.P σ = rootsPoly (g.roots σ) := by
  apply Polynomial.funext
  intro x
  rw [g.Peval,Moments.eval_rootsPoly]
  exact prod_congr rfl (fun _ _ => by rw [roots,sub_neg_eq_add,add_comm])

theorem P_top (σ : Bool) : (g.P σ).coeff g.m = 1 := by
  rw [g.P_eq,rootsPoly_coeff _ le_rfl,Nat.sub_self,Moments.elem_zero,pow_zero,one_mul]

theorem omit_mul (σ : Bool) (i : Fin g.m) :
    (X-C (g.roots σ i)) * g.omitAt σ i = g.P σ := by
  rw [roots,map_neg,sub_neg_eq_add]
  exact mul_prod_erase univ (fun j => X+C (g.f σ j)) (mem_univ i)

theorem omit_step (σ : Bool) (i : Fin g.m) (j : ℕ) :
    (g.omitAt σ i).coeff j =
      (g.P σ).coeff (j+1) + g.roots σ i * (g.omitAt σ i).coeff (j+1) := by
  rw [← g.omit_mul σ i,sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul,sub_add_cancel]

theorem omit_top (σ : Bool) (i : Fin g.m) : (g.omitAt σ i).coeff g.m = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  have he : g.omitAt σ i = Lagrange.nodal (g.others i) (g.roots σ) := by
    simp only [omitAt,Lagrange.nodal,roots,map_neg,sub_neg_eq_add]
  rw [he,Lagrange.natDegree_nodal,g.card_others]
  have := g.n_add
  omega

variable (B : Bool → Fin g.m → R)

def moment (σ : Bool) (n : ℕ) := ∑ i, B σ i * (g.roots σ i)^n
def momentDiff (n : ℕ) := g.moment B false n - g.moment B true n
def tailMoment (σ : Bool) (d j : ℕ) :=
  ∑ i, B σ i * (g.roots σ i)^j * (g.omitAt σ i).coeff d

theorem tail_step (σ : Bool) (d j : ℕ) :
    g.tailMoment B σ d j =
      g.moment B σ j * (g.P σ).coeff (d+1) + g.tailMoment B σ (d+1) (j+1) := by
  rw [tailMoment,moment,tailMoment,sum_mul,← sum_add_distrib]
  exact sum_congr rfl (fun i _ => by rw [g.omit_step σ i d,mul_add,pow_succ]; ring)

theorem tail_zero (σ : Bool) (j : ℕ) : g.tailMoment B σ g.m j = 0 := by
  simp only [tailMoment,g.omit_top,mul_zero,sum_const_zero]

theorem weighted_eq :
    g.weighted B = g.tailMoment B false 1 0 - g.tailMoment B true 1 0 := by
  simp only [weighted,W,tailMoment,pow_zero,mul_one]

end Candidates

namespace Candidates.Run
variable {g : Candidates} {u : g.Run g.lastCost}

theorem commonPower (ht : u.t = g.m) {j : ℕ} (hj : j < g.m) :
    power (g.roots false) j = power (g.roots true) j := by
  have he := matched ht
  rw [g.P_eq,g.P_eq] at he
  exact powers_of_constant he hj

theorem topPower (ht : u.t = g.m) :
    power (g.roots false) g.m - power (g.roots true) g.m = -(g.m:R)*u.S := by
  have he := matched ht
  rw [g.P_eq,g.P_eq] at he
  exact top_power (by have := g.three; omega) he

theorem commonCoeff (ht : u.t = g.m) (j : ℕ) :
    (g.P false).coeff (j+1) = (g.P true).coeff (j+1) := by
  have he := congrArg (fun f : R[X] => f.coeff (j+1)) (matched ht)
  simpa only [coeff_sub,coeff_C,ite_eq_right (Nat.succ_ne_zero j),sub_eq_zero] using he

theorem reduce_moments (ht : u.t = g.m) {B : Bool → Fin g.m → R}
    (hb : ∀ j < g.n+1, g.momentDiff B j = 0) : g.weighted B = g.momentDiff B (g.n+1) := by
  have hs (j : ℕ) (hj : j ≤ g.n+1) :
      g.weighted B = g.tailMoment B false (j+1) j - g.tailMoment B true (j+1) j := by
    induction j with
    | zero => exact g.weighted_eq B
    | succ j ih =>
      have hm := sub_eq_zero.mp (hb j hj)
      rw [ih (by omega),g.tail_step _ false (j+1),g.tail_step _ true (j+1),hm,
        commonCoeff ht,add_sub_add_left_eq_sub]
  rw [hs (g.n+1) le_rfl,g.tail_step,g.tail_step _ true (g.n+1+1),g.n_add,
    g.tail_zero,g.tail_zero,g.P_top,g.P_top,mul_one,mul_one,add_zero,add_zero]
  rfl

end Candidates.Run
end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.Weighted ===
section
/-! First and second derivatives of the matched powers. -/
namespace StanleyM3.Obstruction
open Polynomial Finset RTree
open MvPolynomial (pderiv pderiv_mul pderiv_pow)
open Moments (power)
variable {g : Candidates}

namespace Candidates
variable (g : Candidates)

def cell (f : RTree → ℚ) (σ : Bool) (i : Fin g.m) := sc (f (g.branch σ i))
def L (f : RTree → ℚ) := g.weighted (g.cell f)
def pdiff (j : ℕ) := power (g.roots false) j - power (g.roots true) j

theorem L_add (f h : RTree → ℚ) : g.L (fun x => f x + h x) = g.L f + g.L h := by
  simp only [L,weighted,cell,sc,map_add,add_mul,sum_add_distrib]
  ring

theorem L_sub (f h : RTree → ℚ) : g.L (fun x => f x - h x) = g.L f - g.L h := by
  simp only [L,weighted,cell,sc,map_sub,sub_mul,sum_sub_distrib]
  ring

theorem L_scale (c : ℚ) (f : RTree → ℚ) : g.L (fun x => c * f x) = sc c * g.L f := by
  simp only [L,weighted,cell,sc,map_mul,mul_assoc,mul_sub,mul_sum]

theorem L_congr {f h : RTree → ℚ} (he : ∀ x ∈ g.B, f x = h x) : g.L f = g.L h := by
  have hh : g.cell f = g.cell h := by
    funext σ i
    rw [cell,cell,he _ (g.mem σ i)]
  rw [L,L,hh]

theorem moment_const (j : ℕ) (c : ℚ) : g.momentDiff (g.cell (fun _ => c)) j = sc c * g.pdiff j := by
  simp only [momentDiff,moment,cell,pdiff,power,mul_sub,mul_sum]

theorem pd_first (j : ℕ) :
    pderiv g.r (g.pdiff (j+1)) = -((j+1:ℕ):R) * g.momentDiff (g.cell (countsAt g.r)) j := by
  have he (σ : Bool) (i : Fin g.m) : pderiv g.r ((g.roots σ i)^(j+1)) =
      -((j+1:ℕ):R) * (g.cell (countsAt g.r) σ i * (g.roots σ i)^j) := by
    rw [pderiv_pow,Nat.add_sub_cancel]
    simp only [roots,map_neg,g.f_r,cell,last]
    ring
  simp only [pdiff,power,map_sub,map_sum,he,momentDiff,moment,mul_sub,mul_sum]

theorem pd_squared (j : ℕ) :
    pderiv g.r (g.momentDiff (g.cell (countsAt g.r)) (j+1)) =
      -((j+1:ℕ):R) * g.momentDiff (g.cell fun x => countsAt g.r x ^ 2) j := by
  have he (σ : Bool) (i : Fin g.m) :
      pderiv g.r (g.cell (countsAt g.r) σ i * (g.roots σ i)^(j+1)) =
      -((j+1:ℕ):R) * (g.cell (fun x => countsAt g.r x ^ 2) σ i * (g.roots σ i)^j) := by
    rw [pderiv_mul,pderiv_pow,Nat.add_sub_cancel]
    simp only [cell,scalar_pd,roots,map_neg,g.f_r,last,sc,map_pow]
    ring
  simp only [momentDiff,moment,map_sub,map_sum,he,mul_sub,mul_sum]

theorem pd_second (j : ℕ) :
    pderiv g.r (pderiv g.r (g.pdiff (j+2))) =
      ((j+2:ℕ):R) * (((j+1:ℕ):R) * g.momentDiff (g.cell fun x => countsAt g.r x ^ 2) j) := by
  rw [g.pd_first,pderiv_mul,g.pd_squared]
  have he (n : ℕ) : pderiv g.r (n:R) = 0 := by simp
  rw [map_neg,he,neg_zero,zero_mul,zero_add]
  ring

end Candidates

namespace Candidates.Run
variable {u : g.Run g.lastCost}

theorem vanishPower (ht : u.t = g.m) {j : ℕ} (hj : j < g.m) : g.pdiff j = 0 :=
  sub_eq_zero.mpr (commonPower ht hj)

theorem L_const (ht : u.t = g.m) (c : ℚ) : g.L (fun _ => c) = 0 := by
  have hm := g.n_add
  have hh (j) (hj : j < g.m) : g.momentDiff (g.cell (fun _ => c)) j = 0 := by
    rw [g.moment_const,vanishPower ht hj,mul_zero]
  rw [Candidates.L,reduce_moments ht (fun j hj => hh j (by omega)),hh _ (by omega)]

theorem L_last (ht : u.t = g.m) : g.L (countsAt g.r) = 0 := by
  have hm := g.n_add
  have hh (j : ℕ) (hj : j+1 < g.m) : g.momentDiff (g.cell (countsAt g.r)) j = 0 := by
    have he := g.pd_first j
    rw [vanishPower ht hj,map_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left
      (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))
  rw [Candidates.L,reduce_moments ht (fun j hj => hh j (by omega)),hh _ (by omega)]

theorem L_squared (ht : u.t = g.m) :
    ((g.n+2:ℕ):R) * g.L (fun x => countsAt g.r x ^ 2) =
      -pderiv g.r (pderiv g.r u.S) := by
  have hm := g.n_add
  have hh (j : ℕ) (hj : j < g.n+1) :
      g.momentDiff (g.cell fun x => countsAt g.r x ^ 2) j = 0 := by
    have he := g.pd_second j
    rw [vanishPower ht (show j+2 < g.m by omega),map_zero,map_zero] at he
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left
      (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))).resolve_left
      (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  rw [Candidates.L,reduce_moments ht hh]
  have he := g.pd_second (g.n+1)
  have ht' : g.pdiff g.m = -(g.m:R)*u.S := topPower ht
  have hp (n : ℕ) : pderiv g.r (n:R) = 0 := by simp
  rw [hm,ht',pderiv_mul,map_neg,hp,neg_zero,zero_mul,zero_add,pderiv_mul,map_neg,hp,
    neg_zero,zero_mul,zero_add,neg_mul,← mul_neg] at he
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (show g.m ≠ 0 by omega)) he.symm

end Candidates.Run
end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.UnusedMark ===
section
/-! A nonfree variable above k cannot occur in a coefficient of top
marked degree. If its root value vanishes, every marked coefficient
vanishes, including in the small-product cancellation range. -/
namespace StanleyM3.Obstruction
open Polynomial Finset RTree
open MvPolynomial (pderiv)
variable {w : Window} {F T D : R} {ν : Exp} {v m n : ℕ}

def Guard (w : Window) (v m : ℕ) (F : R) : Prop :=
  ∀ ν : Exp, F.coeff ν ≠ 0 →
    ν w.a + ν (w.a-w.k) ≤ m ∧ (0 < ν v → ν w.a + ν (w.a-w.k) < m)

theorem Guard.sub (hf : Guard w v m F) (ht : Guard w v m T) : Guard w v m (F-T) := by
  intro ν hn
  rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply] at hn
  by_cases he : F.coeff ν = 0
  · exact ht ν (fun hz => hn (by rw [he,hz,sub_zero]))
  exact hf ν he

theorem Guard.mul (hf : Guard w v m F) (ht : Guard w v n T) : Guard w v (m+n) (F*T) := by
  intro ν hn
  rw [MvPolynomial.coeff_mul] at hn
  obtain ⟨⟨μ,κ⟩,hmem,hne⟩ := exists_ne_zero_of_sum_ne_zero hn
  have he : μ+κ = ν := mem_antidiagonal.mp hmem
  have hm := hf μ (left_ne_zero_of_mul hne)
  have hn := ht κ (right_ne_zero_of_mul hne)
  simp only [← he,Finsupp.add_apply]
  omega

theorem Guard.part (hf : Guard w v m F) (d : ℕ → ℕ) (t : ℕ) : Guard w v m (M3.part d t F) := by
  intro ν hn
  apply hf
  intro he
  simp [part_coeff,he] at hn

theorem guard_single (hv : w.k < v) (ha : v ≠ w.a) (hz : v ≠ w.a-w.k)
    (hf : (wt F).natDegree ≤ w.a) : Guard w v 1 F := by
  intro ν hn
  refine ⟨markBound_single hf ν hn,?_⟩
  intro hν
  obtain ⟨μ,he⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr (show 1 ≤ ν v from hν))
  have hw := coeff_weight_le hf hn
  rw [he,map_add,orig_single,mul_one] at hw
  rw [he,Finsupp.add_apply,Finsupp.add_apply,Finsupp.single_eq_of_ne ha.symm,
    Finsupp.single_eq_of_ne hz.symm,zero_add,zero_add]
  by_contra! hh
  have ht := (Nat.le_mul_of_pos_right (w.a-w.k) hh).trans (orig_mark_min w μ)
  omega

theorem guard_forest (hv : w.k < v) (ha : v ≠ w.a) (hz : v ≠ w.a-w.k)
    {l : Multiset RTree} (hl : ∀ x ∈ l, x.order = w.a) : Guard w v l.card (forest l) := by
  induction l using Multiset.induction_on with
  | empty =>
    intro ν hn
    simp [MvPolynomial.coeff_one] at hn
    subst ν
    simp
  | cons x l ih =>
    rw [forest_cons,Multiset.card_cons,Nat.add_comm]
    exact (guard_single hv ha hz ((bounds x).1.trans_eq (hl x (by simp)))).mul
      (ih fun y hy => hl y (Multiset.mem_cons_of_mem hy))

theorem Guard.noTop (hg : Guard w v (w.n+3) T) (hν : clean w ν) (hp : 0 < ν v) :
    NoTop w ν T := by
  intro i hi
  by_contra hn
  have hv : 0 < marked w ν (w.n+3) i v := by
    simp only [marked,Finsupp.add_apply]; omega
  have hh := (hg _ hn).2 hv
  rw [marked_x hν,marked_z hν] at hh
  omega

theorem Equation.zero_low (h : Equation w F T D) (hν : clean w ν) (hk : w.k ≤ orig ν)
    (hw : orig ν ≤ w.s) (he : collected w (pick w ν T) = 0) :
    ∀ d ≤ w.n+2, ∀ i ≤ d, pick w ν T d i = 0 := by
  have hs := h.low_value hν hk hw
  have hn : (w.weightBit : ℚ[X]) ≠ 0 := by unfold Window.weightBit; split <;> simp
  have hd := (mul_eq_zero.mp (hs.symm.trans he)).resolve_right (pow_ne_zero _ hn)
  have hz := (mul_eq_zero.mp (C_eq_zero.mp hd)).resolve_right
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  have hu (d : ℕ) (hh : d ≤ w.n+2) : rowPoly w ν (T*factor w w.η) d = 0 := by
    have hr := h.low_row hw hh
    rw [h.eq,row_add,minor_power hν h.minor hk,hz,map_zero,map_zero,zero_mul,zero_mul, add_zero] at hr
    exact hr
  have ht (d : ℕ) (hh : d ≤ w.n+2) : rowPoly w ν T d = 0 := by
    induction d with
    | zero => rw [← row_factor_zero hν _ w.η,hu 0 hh]
    | succ d ih =>
      have hr := hu (d+1) hh
      rw [row_factor hν,ih (by omega),zero_mul,add_zero] at hr
      exact hr
  intro d hd i hi
  rw [← row_coeff _ _ _ hi,ht d hd,coeff_zero,eval_zero]

theorem Equation.zero_all (h : Equation w F T D) (hν : clean w ν) (hk : w.k ≤ orig ν)
    (ht : MarkBound w (w.n+3) T) (hz : NoTop w ν T) (he : (rootMap w T).coeff ν = 0) :
    ∀ d, ∀ i ≤ d, pick w ν T d i = 0 := by
  rw [ht.value hν,sum_range_succ,piece_zero hz,add_zero] at he
  intro d i hi
  rcases lt_trichotomy d (w.n+3) with hd|hd|hd
  · rcases le_or_gt (orig ν) w.s with hw|hw
    · exact h.zero_low hν hk hw he d (by omega) i hi
    exact interval_injective (w := w) (W := orig ν)
      (fun _ hd _ hi hn => h.allowed hν hk hw hz hd hi hn) he d (by omega) i hi
  · subst d; exact hz i hi
  exact ht.below hν hd hi


theorem absent_root (hv : v ≠ w.a) (hz : v ≠ w.a-w.k) (hν : 0 < ν v)
    (hs : pderiv v (subst w.a (-factor w w.ε) T) = 0) : (rootMap w T).coeff ν = 0 := by
  rw [← rootMap_subst]
  by_contra he
  obtain ⟨i,j,hh⟩ := projectPair_source w.diff he
  have hi := no_var_coeff hs hh
  simp only [tag,Finsupp.add_apply,Finsupp.single_eq_of_ne hv,Finsupp.single_eq_of_ne hz, add_zero] at hi
  exact hν.ne' hi

theorem Signal.absent {c : ℕ → ℕ} {t : ℕ} (h : Signal w c t T)
    (hv : w.k < v) (ha : v ≠ w.a) (hz : v ≠ w.a-w.k)
    (hg : Guard w v (w.n+3) T) (hs : pderiv v (subst w.a (-factor w w.ε) T) = 0) :
    pderiv v T = 0 := by
  obtain ⟨F,D,hE⟩ := h.equation
  by_contra hn
  obtain ⟨μ,hμ⟩ := MvPolynomial.ne_zero_iff.mp hn
  rw [MvPolynomial.coeff_pderiv] at hμ
  let κ := μ + Finsupp.single v 1
  have hk : T.coeff κ ≠ 0 := left_ne_zero_of_mul hμ
  have hp : 0 < κ v := by simp [κ]
  obtain ⟨ν,hν,he⟩ := tag_decompose w.diff κ
  have hp' : 0 < ν v := by
    rw [he] at hp
    simpa only [tag,Finsupp.add_apply,Finsupp.single_eq_of_ne ha,Finsupp.single_eq_of_ne hz, add_zero] using hp
  have hw : w.k ≤ orig ν := by
    obtain ⟨ρ,hρ⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr (show 1 ≤ ν v from hp'))
    rw [hρ,map_add,orig_single,mul_one]
    omega
  have hh := hE.zero_all hν hw h.marks (hg.noTop hν hp') (absent_root ha hz hp' hs)
    (κ w.a + κ (w.a-w.k)) (κ (w.a-w.k)) (by omega)
  rw [pick,marked,Nat.add_sub_cancel] at hh
  exact hk ((congrArg (fun e => T.coeff e) he).trans hh)



theorem pd_substitute {i : ℕ} (hi : v ≠ i) (hf : pderiv v F = 0) (G : R) :
    pderiv v (subst i F G) = subst i F (pderiv v G) := by
  induction G using MvPolynomial.induction_on with
  | C c => simp [subst]
  | add G H hg hh => rw [map_add,map_add,hg,hh,map_add,map_add]
  | mul_X G j hg =>
    rw [map_mul,MvPolynomial.pderiv_mul,hg,MvPolynomial.pderiv_mul,map_add,map_mul,map_mul]
    by_cases e : j = i
    · subst j; rw [subst_at,hf,MvPolynomial.pderiv_X_of_ne hi.symm,map_zero]
    rw [subst_ne _ e]
    by_cases h : j = v
    · subst j; rw [MvPolynomial.pderiv_X_self,map_one]
    rw [MvPolynomial.pderiv_X_of_ne h,map_zero]

theorem pd_prod_zero {ι : Type} (s : Finset ι) (f : ι → R)
    (hf : ∀ i, pderiv v (f i) = 0) : pderiv v (∏ i ∈ s, f i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [prod_insert hi,MvPolynomial.pderiv_mul,hf,ih,zero_mul,mul_zero,zero_add]

namespace Candidates.Run
variable {g : Candidates} {u : g.Run g.lastCost}

theorem S_product (ht : u.t = g.m) :
    u.S = (∏ i, g.f false i) - ∏ i, g.f true i := by
  have he := congrArg (eval 0) (matched ht)
  simpa only [eval_sub,g.Peval,add_zero,eval_C] using he.symm

theorem S_absent (ht : u.t = g.m) (hv : g.r < v) (hz : v ≠ g.z) : pderiv v u.S = 0 := by
  rw [S_product ht,map_sub,pd_prod_zero _ _ (fun i => g.f_other false i hv hz),
    pd_prod_zero _ _ (fun i => g.f_other true i hv hz),sub_zero]

theorem T_absent (ht : u.t = g.m) (hv : g.r < v) (ha : v ≠ g.a) (hz : v ≠ g.z) :
    pderiv v u.output = 0 := by
  apply (u.signal g.last_direction.k g.last_direction.r).absent (v := v) (g.kr.trans hv) ha hz
  · have hl := guard_forest (w := u.w) (v := v) (g.kr.trans hv) ha hz g.cmp.left
    have hh := guard_forest (w := u.w) (v := v) (g.kr.trans hv) ha hz g.cmp.right
    rw [g.cmp.lenL] at hl
    rw [g.cmp.lenR] at hh
    rw [u.first_weight]
    exact (hl.sub hh).part _ _
  rw [u.factor_eq]
  exact S_absent ht hv hz

theorem derivative_absent (ht : u.t = g.m) (hv : g.r < v) (ha : v ≠ g.a) (hz : v ≠ g.z) :
    pderiv v u.Tdot = 0 := by
  have h₀ : pderiv v (-M3.origin g.a g.k u.eps) = 0 := by
    simp [M3.origin,p,MvPolynomial.pderiv_X_of_ne (show g.a-g.k ≠ v from hz.symm)]
  rw [Tdot,atRoot,pd_substitute ha h₀,MvPolynomial.pderiv_comm,T_absent ht hv ha hz,
    map_zero,map_zero]

end Candidates.Run


end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.LastEuler ===
section
/-! Weight one in (1+z,U) for each linear form gives weight m−2 for
the omitted elementary function. This separates P and U without division
of formal series. -/
namespace StanleyM3.Obstruction
open Polynomial Finset RTree
open MvPolynomial (pderiv pderiv_mul)
variable {g : Candidates} {v : ℕ}

namespace Candidates
variable (g : Candidates)

def E (F : R) := p g.r * pderiv g.r F + (1+p g.z) * pderiv g.z F

theorem E_mul (F G : R) : g.E (F*G) = g.E F * G + F * g.E G := by
  rw [E,pderiv_mul,pderiv_mul,E,E]
  ring

theorem E_sum {ι : Type} (s : Finset ι) (F : ι → R) :
    g.E (∑ i ∈ s, F i) = ∑ i ∈ s, g.E (F i) := by
  simp only [E,map_sum,mul_sum,sum_add_distrib]

theorem E_f (σ : Bool) (i : Fin g.m) : g.E (g.f σ i) = g.f σ i := by
  rw [E,g.f_r,g.f_z,g.f_form σ i]
  ring

theorem E_prod (σ : Bool) (s : Finset (Fin g.m)) :
    g.E (∏ i ∈ s, g.f σ i) = s.card * ∏ i ∈ s, g.f σ i := by
  induction s using Finset.induction_on with
  | empty => simp [E]
  | @insert i s hi ih =>
    rw [prod_insert hi,g.E_mul,g.E_f,ih,card_insert_of_notMem hi]
    push_cast
    ring

theorem W_sum (σ : Bool) (i : Fin g.m) :
    g.W σ i = ∑ j ∈ g.others i, ∏ l ∈ (g.others i).erase j, g.f σ l := by
  rw [W,omitAt,product_1]
  simp only [coeff_add,ite_true,coeff_X_zero,zero_add,coeff_X_one,coeff_C,ite_eq_right one_ne_zero, add_zero,one_mul]

theorem E_W (σ : Bool) (i : Fin g.m) : g.E (g.W σ i) = ((g.n+1:ℕ):R)*g.W σ i := by
  rw [g.W_sum,g.E_sum,mul_sum]
  exact sum_congr rfl fun j hj => by rw [g.E_prod,card_erase_of_mem hj,g.card_others]; rfl

theorem W_other (σ : Bool) (i : Fin g.m) (hv : g.r < v) (hz : v ≠ g.z) :
    pderiv v (g.W σ i) = 0 := by
  rw [g.W_sum,map_sum]
  exact sum_eq_zero fun _ _ => pd_prod_zero _ _ (fun j => g.f_other σ j hv hz)

theorem weighted_pd (B : Bool → Fin g.m → R) (hv : g.r < v) (hz : v ≠ g.z) :
    pderiv v (g.weighted B) = g.weighted (fun σ i => pderiv v (B σ i)) := by
  simp only [weighted,map_sub,map_sum,pderiv_mul,g.W_other _ _ hv hz,mul_zero,add_zero]

theorem E_weighted (B : Bool → Fin g.m → R) :
    g.E (g.weighted B) = g.weighted (fun σ i => g.E (B σ i)) +
      ((g.n+1:ℕ):R) * g.weighted B := by
  have hs (F G : R) : g.E (F-G) = g.E F - g.E G := by simp only [E,map_sub]; ring
  have hm (σ : Bool) (i : Fin g.m) :
      g.E (B σ i * g.W σ i) =
        g.E (B σ i) * g.W σ i + ((g.n+1:ℕ):R)*(B σ i * g.W σ i) := by
    rw [g.E_mul,g.E_W]
    ring
  simp only [weighted,hs,g.E_sum,hm,sum_add_distrib,← mul_sum]
  ring

theorem weighted_scale (c : R) (B : Bool → Fin g.m → R) :
    g.weighted (fun σ i => c * B σ i) = c * g.weighted B := by
  simp only [weighted,mul_assoc,mul_sub,mul_sum]

theorem large_cost (hv : g.r ≤ v) (ha : v ≠ g.a) (hz : v ≠ g.z) : g.lastCost v = 1 := by
  unfold lastCost price
  split_ifs <;> omega

theorem M_pair {w : ℕ} (hv : g.r < v) (hw : g.r ≤ w) (ha : v ≠ g.a) (hz : v ≠ g.z)
    (ha' : w ≠ g.a) (hz' : w ≠ g.z) (hne : v ≠ w) (σ : Bool) (i : Fin g.m) :
    pderiv w (pderiv v (g.M σ i)) = g.cell (pairAt v w) σ i := by
  have he : g.lastCost v + g.lastCost w = 2 := by
    rw [g.large_cost hv.le ha hz,g.large_cost hw ha' hz']
  exact row_pair g.last_free (g.order σ i) he ha (by have := g.kr; omega) hne

theorem E_M (hv : g.r < v) (ha : v ≠ g.a) (hz : v ≠ g.z) (σ : Bool) (i : Fin g.m) :
    g.E (pderiv v (g.M σ i)) = p g.r * g.cell (pairAt v g.r) σ i := by
  rw [E,g.M_pair hv le_rfl ha hz (g.rz.trans g.za).ne g.rz.ne hv.ne',
    MvPolynomial.pderiv_comm g.z v]
  have he : pderiv g.z (g.M σ i) = 0 := Candidates.no_z_last (g.order ..)
  rw [he,map_zero,mul_zero,add_zero]

end Candidates

namespace Candidates.Run
variable {u : g.Run g.lastCost}

theorem L_pair (ht : u.t = g.m) (v w : ℕ) (hw : g.r ≤ w) (hvw : w < v)
    (ha : v+w < g.a) : g.L (pairAt v w) = 0 := by
  have hk := g.kr
  have hv : g.r < v := by omega
  have haz : v ≠ g.z := by unfold Candidates.z; omega
  have hv' : v ≠ g.a := by omega
  have hh := derivative_absent ht hv hv' haz
  rw [derivative_eq ht,g.weighted_pd _ hv haz] at hh
  rcases hw.eq_or_lt with rfl|hw
  · have he := congrArg g.E hh
    rw [g.E_weighted,hh,mul_zero,add_zero] at he
    simp only [g.E_M hv hv' haz,g.weighted_scale] at he
    have hz : g.E 0 = 0 := by simp [Candidates.E]
    exact (mul_eq_zero.mp (he.trans hz)).resolve_left (MvPolynomial.X_ne_zero g.r)
  have hwz : w ≠ g.z := by unfold Candidates.z; omega
  have he := congrArg (pderiv w) hh
  rw [g.weighted_pd _ hw hwz,map_zero] at he
  simp only [g.M_pair hv hw.le hv' haz (by omega) hwz hvw.ne'] at he
  exact he

theorem L_rule (ht : u.t = g.m) : Rule g (fun f => g.L f = 0) := by
  refine ⟨?_,L_const ht,L_last ht,?_,?_,?_,L_pair ht⟩
  · intro f h hf he
    exact (g.L_congr he).symm.trans hf
  · intro f h hf hh
    rw [g.L_add,hf,hh,add_zero]
  · intro f h hf hh
    rw [g.L_sub,hf,hh,sub_zero]
  intro c f hf
  rw [g.L_scale,hf,mul_zero]

theorem L_diagonal (ht : u.t = g.m) :
    (2:R)*((g.n+2:ℕ):R) * g.L (pairAt g.r g.r) = -pderiv g.r (pderiv g.r u.S) := by
  have hh := (L_rule ht).diagonal
  rw [g.L_sub,g.L_scale,sub_eq_zero] at hh
  rw [mul_comm (2:R),mul_assoc,← L_squared ht,← hh]
  simp only [sc,map_ofNat]

end Candidates.Run


end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.AtPair ===
section
/-! The coefficient of the empty monomial in the other variables.
Here X is y = 1 + z and Y is U. -/
namespace StanleyM3.Obstruction
open Polynomial Finset RTree
open MvPolynomial (pderiv constantCoeff)
open scoped Polynomial.Bivariate

variable {g : Candidates} {w : Window} {v : ℕ}

def atPair (w : Window) : R →+* ℚ[X][Y] := constantCoeff.comp (gather w 1)

theorem atPair_apply (w : Window) (F : R) : atPair w F = (gather w 1 F).coeff 0 := rfl
theorem atPair_subst (w : Window) (F : R) :
    atPair w (subst w.a (-factor w w.ε) F) = atPair w F := by
  rw [atPair_apply,gather_subst,atPair_apply]

theorem atPair_rat (w : Window) (a : ℚ) : atPair w (sc a) = C (C a) := by
  rw [atPair,RingHom.comp_apply,gather_rat,MvPolynomial.constantCoeff_C]

theorem atPair_k (w : Window) : atPair w (p w.k) = 1 := by
  rw [atPair,RingHom.comp_apply,gather_k,map_one]

theorem atPair_r (w : Window) : atPair w (p w.r) = Y := by
  rw [atPair,RingHom.comp_apply,gather_r,MvPolynomial.constantCoeff_C,inv_one,map_one,map_one,one_mul]

theorem atPair_z (w : Window) : atPair w (p (w.a-w.k)) = C (X-1) := by
  rw [atPair,RingHom.comp_apply,gather_z,MvPolynomial.constantCoeff_C]

theorem atPair_a (w : Window) : atPair w (p w.a) = C (x₀ w.ε) := by
  rw [atPair,RingHom.comp_apply,gather_apply,rootMap_x]
  simp [channel,projectPair]

theorem atPair_other (w : Window) (ha : v ≠ w.a) (hz : v ≠ w.a-w.k)
    (hk : v ≠ w.k) (hr : v ≠ w.r) : atPair w (p v) = 0 := by
  rw [atPair,RingHom.comp_apply,gather_apply,rootMap_fixed w ha hz,channel,projectPair_X,
    ite_eq_right hk,ite_eq_right hr,MvPolynomial.constantCoeff_X]

theorem atPair_pd_var (w : Window) (v : ℕ) :
    atPair w (pderiv w.r (p v)) = derivative (atPair w (p v)) := by
  by_cases hr : v = w.r
  · subst v; rw [atPair_r,derivative_X,p,MvPolynomial.pderiv_X_self,map_one]
  rw [show pderiv w.r (p v) = 0 from MvPolynomial.pderiv_X_of_ne hr,map_zero]
  by_cases ha : v = w.a
  · rw [ha,atPair_a,derivative_C]
  by_cases hz : v = w.a-w.k
  · rw [hz,atPair_z,derivative_C]
  by_cases hk : v = w.k
  · rw [hk,atPair_k,derivative_one]
  rw [atPair_other w ha hz hk hr,map_zero]

theorem atPair_pd (w : Window) (F : R) :
    atPair w (pderiv w.r F) = derivative (atPair w F) := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.pderiv_C,map_zero,atPair_rat,derivative_C]
  | add F G hF hG => rw [map_add,map_add,hF,hG,map_add,map_add]
  | mul_X F v hF =>
    rw [MvPolynomial.pderiv_mul,map_add,map_mul,map_mul,hF,atPair_pd_var,
      map_mul,derivative_mul]

theorem empty_eligible (w : Window) : eligible w 0 := ⟨⟨rfl,rfl⟩,rfl,rfl⟩

namespace Candidates.Run
variable (u : g.Run g.lastCost)

theorem pair_S : atPair u.w u.S = atPair u.w u.output := by
  rw [S,atRoot,← u.factor_eq]
  exact atPair_subst u.w _

theorem pair_Tdot : atPair u.w u.Tdot = atPair u.w (pderiv g.a u.output) := by
  rw [Tdot,atRoot,← u.factor_eq]
  exact atPair_subst u.w _

theorem pair_f (σ : Bool) (i : Fin g.m) : atPair u.w (g.f σ i) =
    C (C (g.last σ i)) * Y + C (C (g.b i)*X) := by
  rw [g.f_form,map_add,map_mul,map_mul,map_add,map_one,map_mul,atPair_rat,atPair_rat]
  change C (C _) * (atPair u.w (p u.w.k) * (1+atPair u.w (p (u.w.a-u.w.k)))) +
    C (C _) * atPair u.w (p u.w.r) = _
  rw [atPair_k,atPair_z,atPair_r,one_mul,map_sub,map_one,map_mul]
  ring

theorem pair_book (ht : u.t = g.m) (j : ℕ) (hw : u.w.k*(u.w.n+2) < original u.w 0 g.m j)
    (hs : ((atPair u.w u.S).coeff j).natDegree ≤ u.w.n+2) :
    Book u.w (original u.w 0 g.m j) ((atPair u.w u.S).coeff j) ((atPair u.w u.Tdot).coeff j) := by
  rw [u.pair_S] at hs ⊢
  rw [u.pair_Tdot]
  exact (u.signal g.last_direction.k g.last_direction.r).book (empty_eligible u.w)
    (m := g.m) (by rw [map_zero,zero_add,ht]) (β := 1) one_ne_zero hw hs

theorem pair_M_coeff (σ : Bool) (i : Fin g.m) (j : ℕ) :
    (atPair u.w (g.M σ i)).coeff j =
      if j ≤ 2 then C ((g.M σ i).coeff (tag g.k g.r 0 (2-j) j)) else 0 := by
  have hx := g.order σ i
  have hz : pderiv (u.w.a-u.w.k) (g.M σ i) = 0 := Candidates.no_z_last hx
  have hm : Block u.w (g.M σ i) := by
    refine block_of_derivatives ?_ (row_no_x _ _ hx) ?_ ?_
    · exact M3.part_upper _ _ (tail_bound hx)
    · rw [hz,map_zero]
    rw [hz,map_zero]
  have hc := (u.signal g.last_direction.k g.last_direction.r).unit
  have hh : HasCost g.lastCost 2 (g.M σ i) := cost_part _ _ _
  rw [atPair_apply,hc.channel_coeff hh (empty_eligible u.w) (m := 2)
    (by rw [map_zero,zero_add])]
  rw [inv_one,one_pow,map_one,one_mul]
  split
  · exact hm.fixed (empty_eligible u.w) (by omega)
  rfl

end Candidates.Run

namespace Candidates.Run
variable (u : g.Run g.lastCost)

theorem pair_M_top (σ : Bool) (i : Fin g.m) :
    (atPair u.w (g.M σ i)).coeff 2 = C (pairAt g.r g.r (g.branch σ i)) := by
  rw [u.pair_M_coeff,ite_eq_left le_rfl,tag,Nat.sub_self,Finsupp.single_zero,zero_add,zero_add,
    show (2:ℕ) = 1+1 by rfl,Finsupp.single_add]
  exact congrArg C (row_coeff_pair g.lastCost (g.order σ i)
    (i := g.r) (j := g.r) (t := 2) (by rw [g.last_direction.r]) (g.rz.trans g.za).ne)

theorem pair_pd (F : R) : atPair u.w (pderiv g.r F) = derivative (atPair u.w F) :=
  atPair_pd u.w F

theorem pair_L_diagonal (ht : u.t = g.m) :
    (2:ℚ[X][Y])*((g.n+2:ℕ):ℚ[X][Y]) * atPair u.w (g.L (pairAt g.r g.r)) =
      -derivative (derivative (atPair u.w u.S)) := by
  have he := congrArg (atPair u.w) (L_diagonal ht)
  rwa [map_mul,map_mul,map_ofNat,map_natCast,map_neg,u.pair_pd,u.pair_pd] at he

end Candidates.Run


end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.PairDegree ===
section
/-! A total-degree bound at P = 1. Only the U² term of each
quadratic row can meet the top diagonal. -/
namespace StanleyM3.Obstruction
open Polynomial Finset
open scoped Polynomial.Bivariate

variable {g : Candidates} {m n : ℕ} {F G : ℚ[X][Y]}

def Total (m : ℕ) (F : ℚ[X][Y]) : Prop :=
  ∀ i j : ℕ, m < i+j → (F.coeff i).coeff j = 0

theorem Total.add (hf : Total m F) (hg : Total m G) : Total m (F+G) :=
  fun i j h => by rw [coeff_add,coeff_add,hf _ _ h,hg _ _ h,zero_add]

theorem Total.sub (hf : Total m F) (hg : Total m G) : Total m (F-G) :=
  fun i j h => by rw [coeff_sub,coeff_sub,hf _ _ h,hg _ _ h,sub_zero]

theorem Total.sum {ι : Type} (s : Finset ι) {f : ι → ℚ[X][Y]}
    (h : ∀ i ∈ s, Total m (f i)) : Total m (∑ i ∈ s, f i) := by
  intro i j hj
  rw [finsetSum_coeff,finsetSum_coeff]
  exact sum_eq_zero fun x hx => h x hx _ _ hj

theorem Total.mul (hf : Total m F) (hg : Total n G) : Total (m+n) (F*G) := by
  intro i j hj
  rw [coeff_mul,finsetSum_coeff]
  refine sum_eq_zero fun a ha => ?_
  rw [coeff_mul]
  refine sum_eq_zero fun b hb => ?_
  have he := mem_antidiagonal.mp ha
  have he' := mem_antidiagonal.mp hb
  rcases show m < a.1+b.1 ∨ n < a.2+b.2 by omega with hm|hn
  · rw [hf _ _ hm,zero_mul]
  rw [hg _ _ hn,mul_zero]

theorem Total.one : Total 0 1 := by
  intro i j hj
  rw [coeff_one]
  split
  · rw [coeff_one,ite_eq_right (by omega)]
  rw [coeff_zero]

theorem Total.prod {ι : Type} (s : Finset ι) {f : ι → ℚ[X][Y]}
    (h : ∀ i, Total 1 (f i)) : Total s.card (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,card_empty]; exact Total.one
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,Nat.add_comm]
    exact (h i).mul ih

theorem Total.linear (a b : ℚ) : Total 1 (C (C a)*Y + C (C b * X)) := by
  intro i j hj
  rw [coeff_add,coeff_C_mul,coeff_X,coeff_C,coeff_add]
  simp only [mul_ite,mul_one,mul_zero]
  split_ifs <;> simp only [coeff_zero,coeff_C,coeff_C_mul,coeff_X] <;>
    (try split_ifs) <;> first | omega | ring

namespace Candidates.Run
variable (u : g.Run g.lastCost)

theorem total_f (σ : Bool) (i : Fin g.m) : Total 1 (atPair u.w (g.f σ i)) := by
  rw [u.pair_f]; exact Total.linear _ _

theorem total_W (σ : Bool) (i : Fin g.m) : Total (g.n+1) (atPair u.w (g.W σ i)) := by
  rw [g.W_sum,map_sum]
  apply Total.sum
  intro j hj
  rw [map_prod]
  have he := Total.prod ((g.others i).erase j) (u.total_f σ)
  rw [card_erase_of_mem hj,g.card_others] at he
  exact he

theorem total_M (σ : Bool) (i : Fin g.m) : Total 1
    (atPair u.w (g.M σ i) - C (C (pairAt g.r g.r (g.branch σ i))) * Y^2) := by
  intro j k hk
  rw [coeff_sub,coeff_C_mul_X_pow]
  by_cases he : j = 2
  · rw [he,ite_eq_left rfl,u.pair_M_top,sub_self,coeff_zero]
  rw [ite_eq_right he,sub_zero,u.pair_M_coeff]
  split
  · rw [coeff_C,ite_eq_right (by omega)]
  rw [coeff_zero]

theorem total_side (σ : Bool) : Total (g.n+2)
    ((∑ i, atPair u.w (g.M σ i) * atPair u.w (g.W σ i)) -
      Y^2 * ∑ i, atPair u.w (g.cell (pairAt g.r g.r) σ i) * atPair u.w (g.W σ i)) := by
  rw [mul_sum,← sum_sub_distrib]
  apply Total.sum
  intro i _
  rw [← mul_assoc,← sub_mul,Candidates.cell,atPair_rat,mul_comm (Y^2:ℚ[X][Y])]
  have he := (u.total_M σ i).mul (u.total_W σ i)
  rw [Nat.add_comm] at he
  exact he

theorem total_T (ht : u.t = g.m) : Total (g.n+2)
    (atPair u.w u.Tdot - Y^2 * atPair u.w (g.L (pairAt g.r g.r))) := by
  rw [derivative_eq ht,Candidates.L,Candidates.weighted,Candidates.weighted]
  simp only [map_sub,map_sum,map_mul,mul_sub]
  rw [sub_sub_sub_comm]
  exact (u.total_side false).sub (u.total_side true)

end Candidates.Run

namespace Candidates.Run
variable (u : g.Run g.lastCost)

/-- The leading diagonal in the U expansion is governed entirely by
the second U derivative of the leading product. -/
theorem pair_ratio (ht : u.t = g.m) (j d : ℕ) (hd : g.n+3 ≤ j+2+d) :
    (2:ℚ) * ((g.n+2:ℕ):ℚ) * (((atPair u.w u.Tdot).coeff (j+2)).coeff d) =
      -(((atPair u.w u.S).coeff (j+2)).coeff d * (j+2:ℕ) * (j+1:ℕ)) := by
  have he := u.total_T ht (j+2) d hd
  rw [coeff_sub,coeff_X_pow_mul,coeff_sub,sub_eq_zero] at he
  rw [he]
  have hh := congrArg (fun P : ℚ[X][Y] => (P.coeff j).coeff d) (u.pair_L_diagonal ht)
  change (((2:ℚ[X][Y]) * _ * _).coeff j).coeff d =
    ((-derivative (derivative (atPair u.w u.S))).coeff j).coeff d at hh
  rw [mul_assoc,two_mul,coeff_add,coeff_natCast_mul,coeff_neg,coeff_derivative,coeff_derivative,
    coeff_add,coeff_natCast_mul,coeff_neg,← Nat.cast_succ,← Nat.cast_succ,coeff_mul_natCast,coeff_mul_natCast,← two_mul,← mul_assoc] at hh
  exact hh

theorem pair_degree (ht : u.t = g.m) (j d : ℕ) (hd : g.n+3 = j+2+d)
    (hs : ((atPair u.w u.S).coeff (j+2)).natDegree ≤ d) :
    ((atPair u.w u.Tdot).coeff (j+2)).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have he := u.pair_ratio ht j i (by omega)
  rw [coeff_eq_zero_of_natDegree_lt (hs.trans_lt hi),zero_mul,zero_mul,neg_zero] at he
  exact (mul_eq_zero.mp he).resolve_left
    (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))

end Candidates.Run


end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.PairMoments ===
section
/-! The two nonzero moments of the last-column alternatives and the
corresponding pure monomials in the upper root value. -/
namespace StanleyM3.Obstruction
open Polynomial Finset
open scoped Polynomial.Bivariate
open Moments (alpha weighted_power)
variable {g : Candidates} {A β γ : ℚ}

def Candidates.columnMoment (g : Candidates) (j : ℕ) :=
  ∑ i, (g.leftLast i ^ j - g.rightLast i ^ j) * g.b i ^ (g.m-j)

theorem Skew.second (h : Skew g A β γ) (hb : β ≠ 0) : g.columnMoment 2 ≠ 0 := by
  have hm := g.three
  have he (i : Fin g.m) :
      (g.leftLast i ^ 2 - g.rightLast i ^ 2) * g.b i ^ (g.m-2) =
        4*γ*A * (alpha g.b i * g.b i ^ (g.m-2)) +
        4*γ*β * (alpha g.b i * g.b i ^ (g.m-1)) := by
    rw [(h.form i).1,(h.form i).2,show g.m-1=g.m-2+1 by omega,pow_succ]
    ring
  rw [Candidates.columnMoment,sum_congr rfl (fun i _ => he i),sum_add_distrib,← mul_sum,← mul_sum,
    weighted_power g.b_inj (show g.m-2 < g.m by omega),ite_eq_right (by omega),
    weighted_power g.b_inj (show g.m-1 < g.m by omega),ite_eq_left rfl,mul_zero,zero_add,mul_one]
  exact mul_ne_zero (mul_ne_zero (by norm_num) h.nonzero) hb

theorem Skew.third (h : Skew g A 0 γ) : g.columnMoment 3 ≠ 0 := by
  have hm := g.three
  have he (i : Fin g.m) :
      (g.leftLast i ^ 3 - g.rightLast i ^ 3) * g.b i ^ (g.m-3) =
        6*A^2*γ * (alpha g.b i * g.b i ^ (g.m-3)) +
        2*γ^3 * (alpha g.b i^3 * g.b i ^ (g.m-3)) := by
    rw [(h.form i).1,(h.form i).2]
    ring
  obtain ⟨Q,hQ⟩ := h.polygon
  have hp : 2*1+1+(g.m-3) = g.m := by omega
  have hh := Moments.odd_moment hQ.inj hQ.degree hQ.values hp.le
  rw [ite_eq_left hp,pow_one] at hh
  rw [Candidates.columnMoment,sum_congr rfl (fun i _ => he i),sum_add_distrib,← mul_sum,← mul_sum,
    weighted_power g.b_inj (show g.m-3 < g.m by omega),ite_eq_right (by omega),hh,mul_zero,zero_add]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h.nonzero)) hQ.top_ne

theorem coeff_affine_ring {K : Type} [CommRing K] (a b : K) {k n : ℕ} (hk : k ≤ n) :
    ((C a * X + C b)^n).coeff k = a^k * b^(n-k) * (n.choose k : K) := by
  have he (j : ℕ) :
      (C a * X)^j * C b^(n-j) * (n.choose j : K[X]) =
        C (a^j * b^(n-j) * (n.choose j : K)) * X^j := by
    rw [map_mul,map_mul,map_pow,map_pow,C_eq_natCast,mul_pow]
    ring
  rw [add_pow,finsetSum_coeff]
  simp_rw [he,coeff_C_mul_X_pow]
  rw [sum_eq_single_of_mem k (mem_range.mpr (by omega)),ite_eq_left rfl]
  exact fun j _ hj => ite_eq_right (Ne.symm hj)

namespace Candidates.Run
variable (u : g.Run g.lastCost) {j : ℕ}

theorem pair_root_power (σ : Bool) (i : Fin g.m) (hj : j ≤ g.m) :
    ((atPair u.w (g.roots σ i))^g.m).coeff j =
      C ((-1:ℚ)^g.m * (g.m.choose j : ℚ) * (g.last σ i ^ j * g.b i ^ (g.m-j))) *
        X^(g.m-j) := by
  rw [Candidates.roots,map_neg,show -atPair u.w (g.f σ i) =
    C (-1:ℚ[X]) * atPair u.w (g.f σ i) by rw [map_neg,map_one]; ring,u.pair_f,mul_pow,← map_pow,
    coeff_C_mul,coeff_affine_ring _ _ hj,mul_pow]
  simp only [map_mul,map_pow,map_neg,map_one,map_natCast]
  ring

theorem pair_power_diff (hj : j ≤ g.m) :
    (atPair u.w (g.pdiff g.m)).coeff j =
      C ((-1:ℚ)^g.m * (g.m.choose j : ℚ) * g.columnMoment j) * X^(g.m-j) := by
  rw [Candidates.pdiff,Moments.power,Moments.power,map_sub,map_sum,map_sum,coeff_sub,
    finsetSum_coeff,finsetSum_coeff,← sum_sub_distrib,Candidates.columnMoment,
    mul_sum,map_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [map_pow,map_pow,u.pair_root_power _ _ hj,u.pair_root_power _ _ hj,← sub_mul,← map_sub]
  congr 2
  change _ * (g.leftLast i^j * _) - _ * (g.rightLast i^j * _) = _
  ring

theorem pair_pure (ht : u.t = g.m) (hj : j ≤ g.m) (hc : g.columnMoment j ≠ 0) :
    ∃ c : ℚ, c ≠ 0 ∧ (atPair u.w u.S).coeff j = C c * X^(g.m-j) := by
  let a := (-1:ℚ)^g.m * (g.m.choose j : ℚ) * g.columnMoment j
  have hm : (g.m:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := g.three; omega)
  have ha : a ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.choose_pos hj).ne')) hc
  refine ⟨a / -(g.m:ℚ),div_ne_zero ha (neg_ne_zero.mpr hm),?_⟩
  have hh := u.pair_power_diff hj
  have he : g.pdiff g.m = -(g.m:R)*u.S := topPower ht
  have hh' : -(g.m:ℚ[X][Y])*atPair u.w u.S = -((g.m:ℚ[X][Y])*atPair u.w u.S) := by ring
  rw [he,map_mul,map_neg,map_natCast,hh',coeff_neg,coeff_natCast_mul] at hh
  apply mul_left_cancel₀ (C_ne_zero.mpr (neg_ne_zero.mpr hm))
  rw [← mul_assoc (C _),← map_mul,mul_div_cancel₀ _ (neg_ne_zero.mpr hm),map_neg,map_natCast]
  linear_combination hh

end Candidates.Run
end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.LastColumn ===
section
/-! The last varying column is common to corresponding labels.
Both moments are compared in the original two-free-mark window. -/
namespace StanleyM3.Obstruction
open Polynomial Finset RTree
open Moments (alpha)
variable {g : Candidates} {A β γ : ℚ}

theorem Skew.two_impossible (h : Skew g A β γ) (hβ : β ≠ 0) : False := by
  obtain ⟨u⟩ := g.run g.last_free
  have ht := h.full u
  obtain ⟨c,hc,hs⟩ := u.pair_pure ht (by have := g.three; omega) (h.second hβ)
  have hm := g.n_add
  rw [show g.m-2=g.n+1 by omega] at hs
  have hd : ((atPair u.w u.S).coeff 2).natDegree ≤ g.n+1 := by
    rw [hs]; exact natDegree_C_mul_X_pow_le _ _
  have hb := u.pair_book ht 2 (u.heavy 2) (hd.trans (Nat.le_succ _))
  refine last_two_impossible hb u.bound_two hc hs (u.pair_degree ht 0 (g.n+1) (by omega) hd) ?_
  have he := u.pair_ratio ht 0 (g.n+1) (by omega)
  rw [show 0+2=2 by rfl,hs,coeff_C_mul_X_pow,ite_eq_left rfl] at he
  change ((g.n:ℚ)+2) * (((atPair u.w u.Tdot).coeff 2).coeff (g.n+1)) = -c
  push_cast at he
  linear_combination he/2

theorem Skew.three_impossible (h : Skew g A 0 γ) : False := by
  obtain ⟨u⟩ := g.run g.last_free
  have ht := h.full u
  obtain ⟨c,hc,hs⟩ := u.pair_pure ht g.three h.third
  have hd : ((atPair u.w u.S).coeff 3).natDegree ≤ g.n := by
    rw [hs]; exact natDegree_C_mul_X_pow_le _ _
  have hb := u.pair_book ht 3 (u.heavy 3) (hd.trans (Nat.le_add_right _ 2))
  refine last_three_impossible hb (u.bound_three h).1 (u.bound_three h).2 hc hs
    (u.pair_degree ht 1 g.n (by omega) hd) ?_
  have he := u.pair_ratio ht 1 g.n (by omega)
  rw [show 1+2=3 by rfl,hs,coeff_C_mul_X_pow,ite_eq_left rfl] at he
  change ((g.n:ℚ)+2) * (((atPair u.w u.Tdot).coeff 3).coeff (g.m-3)) = -3*c
  push_cast at he
  linear_combination he/2

theorem Skew.impossible (h : Skew g A β γ) : False := by
  by_cases hb : β = 0
  · subst β; exact h.three_impossible
  exact h.two_impossible hb

theorem Candidates.gamma_zero (g : Candidates)
    (he : ∀ i, g.leftLast i = A + β*g.b i + γ*alpha g.b i ∧
      g.rightLast i = A + β*g.b i - γ*alpha g.b i)
    (hp : γ ≠ 0 → ∃ Q : ℚ[X], Q.natDegree ≤ 2 ∧ ∀ i, Q.eval (g.b i) = alpha g.b i ^ 2) :
    γ = 0 := by
  by_contra hn
  obtain ⟨Q,hQ,hv⟩ := hp hn
  exact Skew.impossible (g := g) (A := A) (β := β) (γ := γ)
    ⟨hn,he,Q,g.three,g.b_inj,hQ,hv⟩

/-- Lemma lastcol, including the stronger packing bound if ε = 1. -/
theorem Candidates.lastcol (g : Candidates) :
    ∃ β, Aligned g β ∧ β ≠ 0 ∧ (g.m-1)*g.r < g.a ∧
    ((∀ i, Path.number (g.x i) g.z = 1) → (g.m-1)*g.r < g.z) := by
  obtain ⟨A,β,γ,he,hp⟩ := g.paired.affine g.r
  have hh := g.gamma_zero he hp
  rw [hh] at he
  simp only [zero_mul,add_zero,sub_zero] at he
  exact ⟨β,⟨A,he⟩,g.limits.affine_bound g.paired g.cmp.toPair he⟩

end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.OneCut ===
section
/-! The common single-edge table, §2 Theorem onecut. The conclusion
uses the actual proper-descendant counts of every maximal branch on
both sides of an M3 comparison. -/
namespace StanleyM3.Obstruction
open RTree

theorem Candidates.impossible (g : Candidates) : False := by
  obtain ⟨_,h,_⟩ := g.lastcol
  exact h.impossible

/-- In a comparison all 2m largest branches have the same proper
descendant counts in every order 1 ≤ j < a. -/
theorem onecut {a m s c : ℕ} {l h u v : Multiset RTree}
    (q : M3.Comparison a m s c l h u v) : Path.Table (l+h) a := by
  by_contra hn
  obtain ⟨k,r,he,x,y,hp⟩ := HighCol.paired_endpoints q hn
  exact Candidates.impossible ⟨a,m,s,c,k,r,l,h,u,v,x,y,q,he,hp⟩

end StanleyM3.Obstruction
end

-- === StanleyM3.Pairing.Directions ===
section
/-! Directional derivatives for arbitrary linear combinations of free
marks. Multipliers use only the low variables, and include the assigned
cost of their mark. The directions therefore commute, act affinely on
each branch, and preserve the cost precision. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open MvPolynomial (pderiv pderiv_mul)
variable {c : ℕ → ℕ}

abbrev Op := Module.End ℚ R
def part (i : ℕ) : Op := (pderiv i).toLinearMap

theorem part_apply (i : ℕ) (F : R) : part i F = pderiv i F := rfl

def Low (L : ℕ) (F : R) : Prop := ∀ i, L < i → pderiv i F = 0

theorem low_degree (hd : (wt F).natDegree ≤ L) : Low L F :=
  fun _ hi => Connected.pderiv_of_degree (hd.trans_lt hi)

theorem Low.mul (h : Low L A) (g : Low L B) : Low L (A*B) := by
  intro i hi
  rw [pderiv_mul,h i hi,g i hi,zero_mul,mul_zero,add_zero]

theorem Low.add (h : Low L A) (g : Low L B) : Low L (A+B) :=
  fun i hi => by rw [map_add,h i hi,g i hi,zero_add]

theorem Low.sub (h : Low L A) (g : Low L B) : Low L (A-B) :=
  fun i hi => by rw [map_sub,h i hi,g i hi,sub_zero]

theorem low_const (L : ℕ) (c : ℚ) : Low L (MvPolynomial.C c) :=
  fun _ _ => MvPolynomial.pderiv_C

theorem Low.pow (h : Low L F) (n : ℕ) : Low L (F^n) := by
  intro i hi
  rw [MvPolynomial.pderiv_pow,h i hi,mul_zero]

inductive Direction (a L : ℕ) (c : ℕ → ℕ) : Op → Prop
  | zero : Direction a L c 0
  | atom (i : ℕ) (A : R) (lo : L < i) (hi : i ≤ a) (gap : a-i ≤ L)
      (base : Low L A) (price : CostLow c (c i) A) : Direction a L c (A • part i)
  | add {D E : Op} : Direction a L c D → Direction a L c E → Direction a L c (D+E)
  | scale {D : Op} {A : R} : Direction a L c D → Low L A → Direction a L c (A • D)

variable {D E : Op}

namespace Direction

theorem free (lo : L < i) (hi : i ≤ a) (gap : a-i ≤ L) (hc : c i = 0) :
    Direction a L c (part i) := by
  simpa only [one_smul] using Direction.atom (a := a) (c := c) i 1 lo hi gap
    (low_degree (by simp)) (by simp [CostLow,hc])

theorem sub (h : Direction a L c D) (g : Direction a L c E) : Direction a L c (D-E) := by
  have hh := g.scale (low_degree (F := -1) (by simp))
  rw [show (-1:R) • E = -E by apply LinearMap.ext; intro F; simp [smul_eq_mul]] at hh
  rw [sub_eq_add_neg]
  exact h.add hh

theorem leibniz (h : Direction a L c D) (F G : R) : D (F*G) = D F*G + F*D G := by
  induction h with
  | zero => simp
  | atom => simp only [LinearMap.smul_apply,smul_eq_mul,part_apply,pderiv_mul]; ring
  | add _ _ ih ig => simp only [LinearMap.add_apply,ih,ig]; ring
  | scale _ _ ih => simp only [LinearMap.smul_apply,smul_eq_mul,ih]; ring

theorem kill (h : Direction a L c D) (hf : Low L F) : D F = 0 := by
  induction h with
  | zero => simp
  | atom i A lo => simp [part_apply,hf i lo]
  | add _ _ ih ig => simp [ih,ig]
  | scale _ _ ih => simp [ih]

theorem affine (h : Direction a L c D) (hf : (wt F).natDegree ≤ a) : Low L (D F) := by
  induction h with
  | zero => exact low_degree (by simp)
  | atom i A _ _ gap base =>
    rw [LinearMap.smul_apply,smul_eq_mul,part_apply]
    exact base.mul (low_degree ((pd_bound hf i).trans gap))
  | add _ _ ih ig => exact ih.add ig
  | scale _ h ih => exact h.mul ih

theorem cost (h : Direction a L c D) (hf : CostLow c n F) : CostLow c n (D F) := by
  induction h with
  | zero => simp [CostLow]
  | atom i A _ _ _ _ price =>
    rw [LinearMap.smul_apply,smul_eq_mul,part_apply]
    exact (price.mul (hf.pd i)).mono (by omega)
  | add _ _ ih ig => exact ih.add ig
  | scale _ _ ih => exact ih.left _

theorem original (h : Direction a L c D) (hf : Agree (a+n) F 0) : Agree n (D F) 0 := by
  induction h with
  | zero => exact Agree.refl _ _
  | atom i A _ hi =>
    rw [LinearMap.smul_apply,smul_eq_mul,part_apply]
    have e := (hf.pd i).mono (show n ≤ a+n-i by omega)
    rw [map_zero] at e
    simpa using (Agree.refl n A).mul e
  | add _ _ ih ig => exact ih.vanish_add ig
  | scale _ _ ih => simpa using (Agree.refl n _).mul ih

theorem partial_comm (h : Direction a L c D) (hi : L < i) (F : R) :
    D (part i F) = part i (D F) := by
  induction h with
  | zero => simp
  | atom j A _ _ _ base =>
    simp only [LinearMap.smul_apply,smul_eq_mul,part_apply,pderiv_mul,base i hi,
      zero_mul,zero_add,MvPolynomial.pderiv_comm j i]
  | add _ _ ih ig =>
    rw [LinearMap.add_apply,LinearMap.add_apply,map_add,ih,ig]
  | scale _ ha ih =>
    rw [LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,ih]
    rw [part_apply,part_apply,pderiv_mul,ha i hi,zero_mul,zero_add]

theorem commute (h : Direction a L c D) (g : Direction a L c E) : Commute D E := by
  suffices ∀ F, D (E F) = E (D F) by
    show D*E = E*D
    exact LinearMap.ext this
  intro F
  induction g with
  | zero => simp
  | atom i A lo _ _ base =>
    rw [LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,
      h.leibniz,h.kill base,zero_mul,zero_add,h.partial_comm lo]
  | add _ _ ih ig => rw [LinearMap.add_apply,LinearMap.add_apply,map_add,ih,ig]
  | scale _ ha ih =>
    rw [LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,
      h.leibniz,h.kill ha,zero_mul,zero_add,ih]

end Direction
end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.Stage ===
section
/-! Free marks through position L. Only the last position can carry
a positive cost e. Below that position the convolution has a common
kernel, so the slopes agree below k. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open MvPolynomial (pderiv)
variable {e : ℕ}

def price (a L e i : ℕ) :=
  if i = a-L then e else if a-L < i ∧ i ≤ a then 0 else i

theorem price_low (hb : 2*L < a) (e : ℕ) (i : ℕ) (hi : i ≤ L) :
    price a L e i = i := by simp [price,show i ≠ a-L by omega,show ¬a-L < i by omega]

theorem price_mark (hb : 2*L < a) (e : ℕ) (hi : i < L) :
    price a L e (a-i) = 0 := by
  simp [price,show a-i ≠ a-L by omega,show a-L < a-i by omega]

theorem price_last (a L e : ℕ) : price a L e (a-L) = e := by simp [price]

theorem price_changed (hi : price a L e i ≠ i) :
    a-L ≤ i ∧ i ≤ a := by
  unfold price at hi
  split_ifs at hi <;> omega

theorem common_agree (g : Gamma a m s k l h u) (hu : CommonUpper (l+h) L)
    (hb : 2*L < a) (hx : x ∈ l+h) (hy : y ∈ l+h) (hj : j ≤ L) :
    Agree k (slope (a-j) y) (slope (a-j) x) := by
  have hxo := g.maximal x hx
  have hyo := g.maximal y hy
  have hp := hu.same hy hx (hyo.trans hxo.symm)
  rw [slope,slope,← E_eq hyo,← E_eq hxo,convolution _ (by omega),convolution _ (by omega)]
  apply agree_sum
  intro i hi
  rw [hp.K_eq (show j-i ≤ L by omega) (by omega)]
  apply (Agree.refl k _).mul
  by_cases hik : i < k
  · rw [show layer y.P i = layer x.P i from g.failure.pref i hik y hy x hx]
    exact Agree.refl _ _
  exact fun t ht => (upper_low y (show t < i by omega)).trans (upper_low x (by omega)).symm

structure Stage (a m s k L e : ℕ) (l h u : Multiset RTree) : Prop extends Gamma a m s k l h u where
  cover : k ≤ L
  half : 2*L < a
  charge : e ≤ k
  known : CommonUpper (l+h) (L-1)
  last : ∀ x ∈ l+h, ∀ y ∈ l+h, Agree (k-e) (slope (a-L) y) (slope (a-L) x)

theorem Gamma.stage (g : Gamma a m s k l h u) (hc : k ≤ L) (hb : 2*L < a)
    (hu : CommonUpper (l+h) L) : Stage a m s k L 0 l h u :=
  ⟨g,hc,hb,Nat.zero_le _,fun j hj => hu j (by omega),
    fun _ hx _ hy => common_agree g hu hb hx hy le_rfl⟩

theorem tail_no_top (ho : x.order = a) : pderiv a (tailQ x) = 0 := by
  rw [tailQ,map_sub,top_deriv ho,p,ho,MvPolynomial.pderiv_X_self,sub_self]

namespace Stage
variable (w : Stage a m s k L e l h u)
include w

theorem price_le (i : ℕ) : price a L e i ≤ i := by
  have := w.cover
  have := w.half
  have := w.charge
  unfold price
  split_ifs <;> omega

theorem price_a : price a L e a = 0 := by
  simpa using price_mark w.half e (w.positive.trans_le w.cover)

theorem cross (hx : x ∈ l) (hy : y ∈ h) :
    CostLow (price a L e) k (tailQ y-tailQ x) := by
  have ho := w.left x hx
  have ho' := w.right y hy
  have hk := w.short
  have hb := w.half
  have hl : Agree k (tailQ y) (tailQ x) :=
    ((tail_prefix ho').mono (by omega)).trans
      ((w.failure.pref.cross hx hy).symm.trans ((tail_prefix ho).symm.mono (by omega)))
  apply CostLow.of_high (a := a) (agree_sub.mpr hl) _ (price_low hb e)
  · intro i hi
    have hv := price_changed hi
    refine ⟨by omega,?_⟩
    by_cases hia : i = a
    · subst i
      rw [map_sub,tail_no_top ho',tail_no_top ho,sub_zero]
      exact Agree.refl _ _
    rw [map_sub,slope_tail ho' (by omega),slope_tail ho (by omega),agree_sub]
    have hx' := Multiset.mem_add.mpr (Or.inl hx : x ∈ l ∨ x ∈ h)
    have hy' := Multiset.mem_add.mpr (Or.inr hy : y ∈ l ∨ y ∈ h)
    by_cases he : i = a-L
    · subst i; rw [price_last]; exact w.last _ hx' _ hy'
    have hs := common_agree w.toGamma w.known (by omega) hx' hy'
      (show a-i ≤ L-1 by omega)
    rw [Nat.sub_sub_self hv.2] at hs
    exact hs.mono (Nat.sub_le _ _)
  rw [map_sub]
  exact (natDegree_sub_le ..).trans (max_le ((Connected.tail_degree y).trans_eq ho')
    ((Connected.tail_degree x).trans_eq ho))

theorem precision : CostLow (price a L e) (m*k) (forest l-forest h) :=
  w.cost_dvd _ w.price_a (fun _ hx _ hy => w.cross hx hy)

end Stage
end StanleyM3.Pairing
end

-- === StanleyM3.Cross.Moment ===
section
/-! The scaled mixed moments, in the original grading. A power of a
centered slope of common precision L costs k−L, independently for two
arbitrary mutually exclusive columns. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset

variable {a m s c k w ε η : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i j : Fin m} {A B F G : R}

open Pairing (CostLow)
variable {n L J r d e t q : ℕ} {z : RTree}

structure Column (a k r L : ℕ) (l h : Multiset RTree) : Prop where
  high : a < 2*r
  top : r < a
  paid : L ≤ k
  agree : ∀ x ∈ l+h, ∀ y ∈ l+h, Agree L (slope r x) (slope r y)

def charges (a k r d L J i : ℕ) :=
  if i=a then 0 else if i=r then k-L else if i=d then k-J else i

theorem paid_le (hr : a < 2*r) (hd : a < 2*d) (hk : 2*k < a) (L J i : ℕ) :
    charges a k r d L J i ≤ i := by
  unfold charges
  split_ifs <;> omega

theorem pay (hr : Column a k r L l h) (hd : Column a k d J l h)
    (hp : Pair a m s l h u v) (hf : Failure a (l+h) k) :
    CostLow (charges a k r d L J) (m*k) (core l h) := by
  have hk := hf.half
  have hr' := hr.high
  have hd' := hd.high
  have hr'' := hr.top
  have hd'' := hd.top
  apply power_precision hp (by simp [charges])
  intro x hx y hy
  have ho := hp.left x hx
  have ho' := hp.right y hy
  have hv : Agree k (tailQ y) (tailQ x) :=
    ((tail_prefix ho').mono (by omega)).trans
      ((hf.pref.cross hx hy).symm.trans ((tail_prefix ho).symm.mono (by omega)))
  apply CostLow.of_high (a:=a) (L:=max (a-r) (a-d)) (agree_sub.mpr hv)
  · rw [map_sub]
    exact (natDegree_sub_le ..).trans (max_le ((Connected.tail_degree y).trans_eq ho')
      ((Connected.tail_degree x).trans_eq ho))
  · intro i hi
    unfold charges
    split_ifs <;> omega
  intro i hi
  have hx' : x ∈ l+h := by simp [hx]
  have hy' : y ∈ l+h := by simp [hy]
  by_cases ha : i=a
  · subst i
    rw [map_sub,Pairing.tail_no_top ho',Pairing.tail_no_top ho,sub_zero]
    exact ⟨by omega,Agree.refl _ _⟩
  by_cases h₁ : i=r
  · subst i
    rw [map_sub,slope_tail ho' hr'',slope_tail ho hr'',agree_sub]
    refine ⟨by omega,(hr.agree y hy' x hx').mono ?_⟩
    rw [charges,ite_eq_right ha,ite_eq_left rfl]
    omega
  have hi' : i=d := by by_contra h; exact hi (by simp [charges,ha,h₁,h])
  subst i
  rw [map_sub,slope_tail ho' hd'',slope_tail ho hd'',agree_sub]
  refine ⟨by omega,(hd.agree y hy' x hx').mono ?_⟩
  rw [charges,ite_eq_right ha,ite_eq_right h₁,ite_eq_left rfl]
  omega

theorem moments (p₁ : Mixed a m s c k l h u v) (p₀ : Aligned k l h x y)
    (hr : Column a k r L l h) (hd : Column a k d J l h) (he : d=r → J=L)
    (hz : z.order = a) (hi : q+t+e < m) :
    Agree ((m-(q+t+e))*k + (q*k + (e*J + t*L))) (sumDiff x y (fun w =>
      (centered z.Q w)^q * ((grad z d w)^e*(grad z r w)^t))) 0 := by
  have h₁ : charges a k r d L J r = k-L := by simp [charges,hr.top.ne]
  have h₂ : charges a k r d L J d = k-J := by
    by_cases h : d=r
    · rw [charges,ite_eq_right hd.top.ne,ite_eq_left h,he h]
    simp [charges,hd.top.ne,h]
  have hp := normal_moment p₁.toPair p₀ hz hr.high hd.high
    (by simp [charges]) (paid_le hr.high hd.high p₁.half L J)
    (pay hr hd p₁.toPair p₁.failure) hi
  rw [h₁,h₂] at hp
  convert hp using 1
  have hv := Nat.mul_le_mul_left e hd.paid
  have hw := Nat.mul_le_mul_left t hr.paid
  have hx := Nat.mul_le_mul_right k hi.le
  simp only [Nat.add_mul] at hx
  rw [Nat.sub_mul,Nat.add_mul,Nat.add_mul,Nat.mul_sub,Nat.mul_sub]
  omega

end StanleyM3.Cross
end

end
