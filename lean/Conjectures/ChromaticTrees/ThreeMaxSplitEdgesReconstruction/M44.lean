import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M24
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M43

noncomputable section

-- === StanleyM3.Three.ColumnWindow ===
section
/-! Convert nonzero readings of stripped columns into lower and upper
bounds in the original weights. For the monic product the upper bound
does not include the smaller forest. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {z w : ℕ} {S : Finset ℕ}
variable {N : ℕ → R}

open MvPolynomial (pderiv pderiv_mul pderiv_X_of_ne)

theorem mark_absent (a : ℕ) (F : R) (j : ℕ) :
    pderiv a ((mark a F).coeff j) = 0 := by
  induction F using MvPolynomial.induction_on generalizing j with
  | C c =>
    rw [show mark a (MvPolynomial.C c) = C (MvPolynomial.C c) by
      simp [mark,algebraMap_apply,MvPolynomial.algebraMap_eq],coeff_C]
    split <;> simp
  | add _ _ ih ih' => rw [map_add,coeff_add,map_add,ih,ih',add_zero]
  | mul_X F i ih =>
    change pderiv a ((mark a (F*p i)).coeff j) = 0
    by_cases he : i=a
    · rw [he,map_mul,mark_self,mul_comm]
      cases j with
      | zero => rw [coeff_X_mul_zero,map_zero]
      | succ j => rw [coeff_X_mul,ih]
    rw [map_mul,mark_ne he,coeff_mul_C,pderiv_mul,ih,
      show pderiv a (p i)=0 from pderiv_X_of_ne he,zero_mul,mul_zero,add_zero]

theorem layer_hit (he : slice w (pd r t F) ≠ 0) : layer F (t*r+w) ≠ 0 := by
  apply layer_after_pd
  intro hh
  exact he (by rw [slice,geom_coeff,hh,map_zero])

theorem layer_hit_one (he : slice w (pderiv i (pd r t F)) ≠ 0) :
    layer F (t*r+(i+w)) ≠ 0 := by
  apply layer_after_pd
  have hh := layer_hit (r := i) (t := 1) (F := pd r t F) he
  rwa [one_mul] at hh

theorem core_weight (q : Alpha a 3 s c k l h u v)
    (he : layer (coreCol a l h j) i ≠ 0) : j*a+i ≤ 3*a := by
  by_contra! hn
  apply he
  apply coeff_bound _ (by rw [mul_comm a,add_comm i];exact hn)
  rw [M3.core,map_sub]
  apply (natDegree_sub_le ..).trans
  apply max_le
  · exact (forest_bound _).1.trans_eq (by rw [total_equal q.left,q.lenL])
  exact (forest_bound _).1.trans_eq (by rw [total_equal q.right,q.lenR])

namespace Stripped
variable (P : Stripped q r z S x w t G N)
include P

theorem absent (ha : a ∈ S) (j : ℕ) : pderiv a (N j) = 0 := by
  have hh := congrArg (pderiv a) (P.core j)
  rw [free_pd ha (P.above ha),coreCol,mark_absent,map_zero,coeff_zero,
    pd_extra (by have := P.ordered;have := P.top;omega : a ≠ r)] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero _ (MvPolynomial.X_ne_zero _))

theorem core_read (i : ℕ) :
    slice w (pd r t (coreCol a l h i)) = (t.factorial:ℚ[X]) * clearMarks (N i) :=
  full_extraction (fun _ h => P.above h) P.mem (P.core i)

theorem base_read (i : ℕ) :
    slice w (pd r t (col a l h u v i)) = (t.factorial:ℚ[X]) * clearMarks (N i) := by
  rw [full_extraction (fun _ h => P.above h) P.mem (P.whole i),map_mul,
    clear_minor (fun _ h => P.above h),mul_one]

theorem base_hit (he : clearMarks (N i) ≠ 0) : layer (col a l h u v i) (t*r+w) ≠ 0 := by
  apply layer_hit
  rw [P.base_read]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) he

theorem base_only (hi : clearMarks (N i) ≠ 0) (hj : clearMarks (N j) ≠ 0) : i=j :=
  q.unique_column (P.base_hit hi) (P.base_hit hj)

theorem base_bounds (he : clearMarks (N i) ≠ 0) :
    2*a+s < i*a+(t*r+w) ∧ i*a+(t*r+w) ≤ 3*a := by
  refine ⟨(q.original (P.base_hit he)).1,core_weight q ?_⟩
  apply layer_hit
  rw [P.core_read]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) he

theorem hit (hi : i ∈ S) (hi' : i ≠ r) (h₀ : clearMarks (N j) = 0)
    (he : read i (N j) ≠ 0) : layer (col a l h u v j) (t*r+(i+w)) ≠ 0 := by
  apply layer_hit_one
  rw [marked_extraction (fun _ h => P.above h) P.mem (P.whole j) hi hi']
  change _ * read i (N j*minor S u) ≠ 0
  rw [read_mul,h₀,clear_minor (fun _ h => P.above h),mul_one,zero_mul,add_zero]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) he

theorem upper (hi : i ∈ S) (hi' : i ≠ r)
    (he : read i (N j) ≠ 0) : j*a+(t*r+(i+w)) ≤ 3*a := by
  apply core_weight q
  apply layer_hit_one
  rw [marked_extraction (fun _ h => P.above h) P.mem (P.core j) hi hi']
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) he

theorem upper_next (he : read r (N j) ≠ 0) : j*a+((t+1)*r+w) ≤ 3*a := by
  apply core_weight q
  apply layer_hit
  rw [slice,← clear_coeff (S := S) (fun _ h => P.above h),
    ← free_pd_iter P.mem P.big,P.core,clear_next P.big]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) he

end Stripped
end StanleyM3.Three
end

-- === StanleyM3.Three.Placements ===
section
/-! Placement of the lowest new-mark power with respect to the root
variable and to the previous current mark. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {z w : ℕ} {S : Finset ℕ}
variable {N : ℕ → R}

open MvPolynomial (pderiv)
variable {δ : ℚ[X]}

namespace Stripped
variable (P : Stripped q r z S x w t G N)
include P

theorem zero_equation : clearMarks (N 0) - clearMarks (N 1) + clearMarks (N 2) = clearMarks G := by
  have he := congrArg clearMarks P.equation
  rw [map_add,map_add,map_mul,map_mul,map_pow,clear_root (fun _ h => P.above h)] at he
  linear_combination he

theorem zeroth (hz : clearMarks G = 0) (i : ℕ) : clearMarks (N i) = 0 := by
  have hh := P.zero_equation.trans hz
  by_contra hi
  have he (j) (h : j ≠ i) : clearMarks (N j) = 0 :=
    not_not.mp (fun hn => h (P.base_only hn hi))
  have hb : i ≤ 2 := by
    by_contra! h
    exact hi (by rw [P.weight (by have := P.power;omega),map_zero])
  interval_cases i
  · rw [he 1 (by decide),he 2 (by decide),sub_zero,add_zero] at hh
    exact hi hh
  · rw [he 0 (by decide),he 2 (by decide),zero_sub,add_zero,neg_eq_zero] at hh
    exact hi hh
  rw [he 0 (by decide),he 1 (by decide),sub_self,zero_add] at hh
  exact hi hh

theorem charged (hi : i ∈ S) : 1 ≤ charge r z i := by
  rw [charge,ite_eq_right (not_lt.mpr (P.bounded _ hi).1)]
  split <;> decide

theorem vanishing₂ (hi : i ∈ S) : pderiv i (N 2) = 0 :=
  thin_limit (P.bound 2) (by have := P.power;have := P.charged hi;omega)

theorem one_equation (hi : i ∈ S) (hz : clearMarks G = 0) :
    read i (N 0) - read i (N 1) = read i G := by
  have h₂ : read i (N 2) = 0 := by rw [read,P.vanishing₂ hi,map_zero]
  rw [← P.equation,read_add,read_add,read_mul,read_mul,P.zeroth hz 1,P.zeroth hz 2,
    h₂,clear_root (fun _ h => P.above h)]
  ring

theorem two_equation (hi : i ∈ S) (hz : clearMarks G = 0)
    (hr : read z (root S x) = -1) :
    read2 z i (N 0) + read i (N 1)*(-1) +
      read z (N 1) * read i (root S x) = read2 z i G := by
  have h₂ : read i (N 2) = 0 := by rw [read,P.vanishing₂ hi,map_zero]
  have h₂' : read z (N 2) = 0 := by rw [read,P.vanishing₂ P.prev,map_zero]
  have hh : read2 z i (N 2) = 0 := by rw [read2,read,P.vanishing₂ hi,map_zero,map_zero]
  have h₁ : read2 z i (N 1) = 0 := read2_thin (P.bound 1)
    (by rw [P.top_price];have := P.power;have := P.charged hi;omega)
  rw [← P.equation,read2_add,read2_add,read2_mul,read2_mul,P.zeroth hz 1,P.zeroth hz 2,
    h₁,hh,h₂,h₂',hr]
  ring


theorem single_split (hi : i ∈ S) (hi' : i ≠ r) (hz : clearMarks G = 0) :
    read i (N 0) = 0 ∨ read i (N 1) = 0 := by
  by_cases h : read i (N 0) = 0
  · exact .inl h
  exact .inr (not_not.mp (fun hh => (by decide : (0:ℕ) ≠ 1)
    (q.unique_column (P.hit hi hi' (P.zeroth hz 0) h) (P.hit hi hi' (P.zeroth hz 1) hh))))

theorem two_places (hz : clearMarks G = 0) (hr : read z (root S x) = -1)
    (hd : read z G = δ) (hh : read2 z z G = 0) :
    (read z (N 0) = δ ∧ read z (N 1) = 0 ∧ read2 z z (N 0) = 0) ∨
    (read z (N 0) = 0 ∧ read z (N 1) = -δ ∧ read2 z z (N 0) = -2*δ) := by
  have h₁ := (P.one_equation P.prev hz).trans hd
  have h₂ := (P.two_equation P.prev hz hr).trans hh
  rw [hr] at h₂
  rcases P.single_split P.prev P.ordered.ne' hz with h|h
  · right
    rw [h] at h₁
    exact ⟨h,by linear_combination -h₁,by linear_combination h₂ - 2*h₁⟩
  left
  rw [h] at h₁ h₂
  exact ⟨by simpa using h₁,h,by simpa using h₂⟩

theorem cubic_next (ht : t = 3) (i : ℕ) :
    read i (N 0) - read i (N 1) + clearMarks (N 1)*read i (root S x) = read i G := by
  have he := P.equation
  rw [P.weight (show 2*(3-2)<t by omega),zero_mul,add_zero] at he
  rw [← he,read_add,read_mul,clear_root (fun _ h => P.above h)]
  ring

theorem three_places (ht : t = 3) (hr : read z (root S x) = -1)
    (hd : clearMarks G = δ) (hh : read z G = 0) :
    (clearMarks (N 0) = δ ∧ clearMarks (N 1) = 0 ∧ read z (N 0) = 0) ∨
    (clearMarks (N 0) = 0 ∧ clearMarks (N 1) = -δ ∧ read z (N 0) = -δ) := by
  have h₀ := P.zero_equation.trans hd
  rw [P.weight (show 2*(3-2)<t by omega),map_zero,add_zero] at h₀
  have h₁ := (P.cubic_next ht z).trans hh
  rw [hr,read_thin (P.bound 1) (by rw [P.top_price,ht];decide)] at h₁
  by_cases he : clearMarks (N 1) = 0
  · rw [he,sub_zero] at h₀
    rw [he] at h₁
    exact .inl ⟨h₀,he,by simpa using h₁⟩
  have ha : clearMarks (N 0) = 0 :=
    not_not.mp fun e => (by decide : (0:ℕ) ≠ 1) (P.base_only e he)
  rw [ha] at h₀
  exact .inr ⟨ha,by linear_combination -h₀,by linear_combination h₁ - h₀⟩

end Stripped
end StanleyM3.Three
end

-- === StanleyM3.Three.Restore ===
section
/-! Restoring the smaller factor and the original root variable for
completion. Only the constant coefficient of the smaller factor in
the unmarked weights survives. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {z w : ℕ} {S : Finset ℕ}
variable {N : ℕ → R}

open Finset
open MvPolynomial (pderiv)

def plugRoot (a : ℕ) (N : ℕ → R) := N 0 + N 1*p a + N 2*(p a)^2
def restored (a : ℕ) (S : Finset ℕ) (u : Multiset RTree) (N : ℕ → R) :=
  plugRoot a N * minor S u

theorem read_minor (hS : ∀ i ∈ S, 1 < i) (hi : i ∈ S)
    (ht : total u < i) : read i (minor S u) = 0 := by
  rw [minor,read_free hS hi,slice,
    Connected.pderiv_of_degree ((forest_bound u).1.trans_lt ht),map_zero geom,coeff_zero]

theorem plug_const (ha : 1<a) (N : ℕ → R) :
    clearMarks (plugRoot a N) = clearMarks (N 0) := by
  rw [plugRoot,map_add,map_add,map_mul,map_mul,map_pow,clear_high ha]
  ring

theorem plug_first (ha : 1<a) (i : ℕ) (N : ℕ → R) :
    read i (plugRoot a N) = read i (N 0) + clearMarks (N 1) * (if i=a then 1 else 0) := by
  rw [plugRoot,read_add,read_add,read_mul,read_mul,read_sq,read_p,map_pow,clear_high ha]
  ring

theorem plug_second (ha : 1<a) (hz : z < a) (i : ℕ) (N : ℕ → R) :
    read2 i z (plugRoot a N) = read2 i z (N 0) + read z (N 1) * (if i=a then 1 else 0) := by
  have he : pderiv z (p a) = 0 := MvPolynomial.pderiv_X_of_ne hz.ne'
  have hh : pderiv z ((p a)^2) = 0 := by rw [MvPolynomial.pderiv_pow,he,mul_zero]
  rw [read2,plugRoot,map_add,map_add,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_mul,
    he,hh,mul_zero,mul_zero,add_zero,add_zero]
  exact plug_first ha i (fun j => pderiv z (N j))

namespace Stripped
variable (P : Stripped q r z S x w t G N)
include P

theorem a_big : 1<a := P.big.trans (P.ordered.trans_le P.top)

theorem full_factor (ha : a ∈ S) :
    (free S (delta l h u v)).coeff w = p r^t * restored a S u N := by
  let D := transformed a l h u v (free S)
  have he := stage_eval_at D w (free S (p a)) P.precision
  have hb : (stage D w).natDegree < 4 := by
    apply Nat.lt_succ_of_le
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [stage_coeff,show D = (mark a (delta l h u v)).map (free S).toRingHom from rfl,coeff_map,
      coeff_eq_zero_of_natDegree_lt (q.degree.trans_lt hi),map_zero,coeff_zero]
  have hp : (free S (p a)).coeff 0 = p a := by
    rw [free_p,ite_eq_left ha,coeff_add,coeff_C_zero,coeff_C_mul_X_pow,
      ite_eq_right (by have := P.a_big;omega),zero_add]
  have hc i : (stage D w).coeff i = p r^t * (N i*minor S u) := by
    rw [stage_coeff,show D = transformed .. from rfl,transformed_coeff,P.whole]
  rw [hp,eval_eq_sum_range' hb] at he
  simp only [sum_range_succ,sum_range_zero,hc,
    P.weight (show 2*(3-3)<t by have := P.power;omega),mul_zero,zero_mul,add_zero,zero_add,
    pow_zero,pow_one,mul_one] at he
  have ht : D.eval (free S (p a)) = free S (delta l h u v) := cost_full ..
  rw [ht] at he
  rw [← he,restored,plugRoot]
  ring

theorem full_const : clearMarks (restored a S u N) = clearMarks (N 0) := by
  rw [restored,map_mul,plug_const P.a_big,clear_minor (fun _ h => P.above h),mul_one]

theorem full_first (h₀ : clearMarks (N 0) = 0) (i : ℕ) :
    read i (restored a S u N) = read i (N 0) + clearMarks (N 1) * (if i=a then 1 else 0) := by
  rw [restored,read_mul,plug_first P.a_big,plug_const P.a_big,h₀,
    clear_minor (fun _ h => P.above h),mul_one,zero_mul,add_zero]

theorem full_second (hz : z < a) (hi : i ∈ S) (hs : s < i) (hs' : s < z)
    (h₀ : clearMarks (N 0) = 0) :
    read2 i z (restored a S u N) = read2 z i (N 0) + read z (N 1) * (if i=a then 1 else 0) := by
  have hu : total u < i := q.totL.trans_lt hs
  have hv : total u < z := q.totL.trans_lt hs'
  rw [restored,read2_mul,plug_second P.a_big hz,plug_const P.a_big,h₀,
    read_minor (fun _ h => P.above h) hi hu,read_minor (fun _ h => P.above h) P.prev hv,
    clear_minor (fun _ h => P.above h)]
  simp only [read2,read]
  rw [MvPolynomial.pderiv_comm i z]
  ring

end Stripped
end StanleyM3.Three
end

-- === StanleyM3.Three.Packet ===
section
/-! Completion identities for the lowest new-mark power. A further
mark of the same size is allowed in the two-mark identity. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {z w : ℕ} {S : Finset ℕ}
variable {N : ℕ → R}

open MvPolynomial (pderiv pderiv_comm)

structure Packet (n r w t : ℕ) (S : Finset ℕ) (F G : R) : Prop where
  zero : complete n F = 0
  above : ∀ i ∈ S, 1 < i
  mem : r ∈ S
  pos : 0 < t
  low : X^w ∣ free S F
  value : (free S F).coeff w = p r^t * G

theorem Stripped.packet (P : Stripped q r z S x w t G N) (ha : a ∈ S) :
    Packet (3*a+s+1) r w t S (delta l h u v) (restored a S u N) :=
  ⟨zero_delta q.toPair,fun _ h => P.above h,P.mem,by have := P.power;omega,
    P.full_low,P.full_factor ha⟩

theorem low_iter (hh : X^w ∣ free S F) (hi : i ∈ S) (hs : 1 < i) (n : ℕ) :
    X^w ∣ free S (pd i n F) := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [← free_pd_iter hi hs,X_pow_dvd_iff.mp hh j hj,pd_zero_poly]

theorem low_one (hh : X^w ∣ free S F) (hi : i ∈ S) (hs : 1 < i) :
    X^w ∣ free S (pderiv i F) := low_iter hh hi hs 1

theorem low_geom (hh : X^w ∣ free S F) (hs : ∀ i ∈ S, 1 < i) :
    X^w ∣ geom F := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [← clear_coeff hs,X_pow_dvd_iff.mp hh j hj,map_zero]

namespace Packet
variable (P : Packet n r w t S F G)
include P

theorem big : 1 < r := P.above _ P.mem

theorem extend (hi : i ∈ S) (he : i ≠ r) :
    (free S (pderiv i F)).coeff w = p r^t * pderiv i G := by
  rw [← free_pd hi (P.above _ hi),P.value,pd_extra he]

theorem lower (hi : i ∈ S) (he : i ≠ r) :
    slice w (pderiv i (pd r (t-1) F)) = 0 := by
  rw [pd_comm]
  exact lower_extraction P.above P.mem (P.extend hi he) P.pos

theorem lower_two (hi : i ∈ S) (hi' : i ≠ r) (hj : j ∈ S) (hj' : j ≠ r) :
    slice w (pderiv j (pderiv i (pd r (t-1) F))) = 0 := by
  rw [pd_comm,pd_comm]
  exact lower_extraction P.above P.mem
    (by rw [← free_pd hj (P.above _ hj),P.extend hi hi',pd_extra hj']) P.pos

theorem more (hi : i ∈ S) :
    slice w (pderiv i (pd r t F)) =
      (if i = r then ((t+1).factorial:ℚ[X]) else (t.factorial:ℚ[X])) * read i G := by
  by_cases h : i = r
  · subst i
    rw [ite_eq_left rfl,← pd_succ,slice,← clear_coeff P.above,
      ← free_pd_iter P.mem P.big,P.value,clear_next P.big];rfl
  rw [ite_eq_right h]
  exact marked_extraction P.above P.mem P.value hi h

theorem one (hi : i ∈ S) (hi' : i ≠ r) (hn : n=t*r+i+w) : clearMarks G = 0 := by
  have h₁ := P.big
  have h₂ := P.above _ hi
  have hh := mixed_completion P.zero (by omega : 0 < r) (by omega : 0 < i) hn
  have hl := low_geom (low_one (low_iter P.low P.mem P.big t) hi h₂) P.above
  have he := congrArg (fun H => (geom H).coeff w) hh
  rw [map_add,map_nsmul,map_add,early_complete hl,add_zero,geom_layer,geom_layer,coeff_add,
    nsmul_eq_mul,coeff_natCast_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow,ite_eq_left rfl,
    ite_eq_left rfl,map_zero geom,coeff_zero] at he
  change (t:ℚ[X])*slice w (pderiv i (pd r (t-1) F)) + slice w (pd r t F) = 0 at he
  rw [P.lower hi hi',mul_zero,zero_add,full_extraction P.above P.mem P.value] at he
  exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem two (hi : i ∈ S) (hi' : i ≠ r) (hj : j ∈ S) (hn : n = t*r+i+j+w) :
    read i G + read j G = 0 := by
  have h₁ := P.big
  have h₂ := P.above _ hi
  have h₃ := P.above _ hj
  have hl := low_geom (low_one (low_one (low_iter P.low P.mem P.big t) hi h₂) hj h₃) P.above
  have he := completion_two P.zero (by omega : 0 < r) (by omega : 0 < i) (by omega : 0 < j) hn hl
  by_cases hh : j = r
  · subst j
    rw [pderiv_comm r i,← pd_succ,Nat.sub_add_cancel P.pos,P.more hi,P.more P.mem,
      ite_eq_left rfl,ite_eq_right hi',Nat.factorial_succ t,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at he
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (t+1)) :
      ((t+1).factorial:ℚ[X]) ≠ 0)
    rw [Nat.factorial_succ t,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_zero]
    linear_combination he
  rw [P.lower_two hi hi' hj hh,mul_zero,zero_add,P.more hi,P.more hj,
    ite_eq_right hi',ite_eq_right hh,← mul_add,add_comm (read j G)] at he
  exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

end Packet
end StanleyM3.Three
end

-- === StanleyM3.Three.ThirdTest ===
section
/-! Completion with two copies of the previous mark. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {z w : ℕ} {S : Finset ℕ}
variable {N : ℕ → R}

open MvPolynomial (pderiv pderiv_comm)

theorem extra_two (hS : ∀ i ∈ S, 1 < i) (hr : r ∈ S)
    (he : (free S F).coeff w = p r ^ t * G) (hi : i ∈ S) (hi' : i ≠ r)
    (hj : j ∈ S) (hj' : j ≠ r) :
    slice w (pderiv j (pderiv i (pd r t F))) = (t.factorial:ℚ[X]) * read2 j i G := by
  rw [pd_comm,pd_comm]
  exact full_extraction hS hr (by rw [← free_pd hj (hS _ hj),← free_pd hi (hS _ hi),
    he,pd_extra hi',pd_extra hj'])

theorem Packet.three (P : Packet n r w t S F G)
    (hz : z ∈ S) (hz' : z ≠ r) (hi : i ∈ S) (hi' : i ≠ r)
    (hn : n = t*r+2*z+i+w) :
    2*read2 i z G + read2 z z G = 0 := by
  have h₁ := P.big
  have h₂ := P.above _ hz
  have h₃ := P.above _ hi
  have hl := low_geom (low_one (low_iter (low_iter P.low P.mem P.big t) hz h₂ 2) hi h₃) P.above
  have he := completion_geo P.zero (by omega : 0 < r) (by omega : 0 < z) (by omega : 0 < i) hn hl
  have hh : slice w (pderiv i (pderiv z (pderiv z (pd r (t-1) F)))) = 0 := by
    rw [pd_comm,pd_comm,pd_comm]
    exact lower_extraction P.above P.mem
      (by rw [← free_pd hi h₃,← free_pd hz h₂,P.extend hz hz',pd_extra hz',pd_extra hi']) P.pos
  simp only [M3.mix,pd_succ,pd_zero,show 2-1=1 by decide,hh,mul_zero,zero_add,
    Nat.cast_ofNat] at he
  rw [extra_two P.above P.mem P.value hz hz' hi hi',
    extra_two P.above P.mem P.value hz hz' hz hz',mul_left_comm,← mul_add] at he
  exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem Stripped.lower_two (P : Stripped q r z S x w t G N)
    (h₀ : clearMarks (N 0) = 0) (hz : read z (N 0) = 0)
    (hh : read2 z z (N 0) ≠ 0) : 2*a+s < t*r+2*z+w := by
  have hh' : slice w (pderiv z (pderiv z (pd r t (col a l h u v 0)))) ≠ 0 := by
    rw [extra_two (fun _ h => P.above h) P.mem (P.whole 0) P.prev P.ordered.ne'
      P.prev P.ordered.ne',read2_mul,h₀,hz,clear_minor (fun _ h => P.above h)]
    simp only [zero_mul,add_zero,mul_one]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hh
  have he : layer (col a l h u v 0) (t*r+(z+(z+w))) ≠ 0 := by
    apply layer_after_pd
    have ht := layer_hit_one (r := z) (t := 1) (F := pd r t (col a l h u v 0)) hh'
    rwa [one_mul] at ht
  have ht := (q.original he).1
  omega

end StanleyM3.Three
end

-- === StanleyM3.Three.OffCase ===
section
/-! Algebraic tests at the lowest v³ term of a disjoint new cut. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {z w : ℕ} {S : Finset ℕ}
variable {N : ℕ → R}

variable {δ : ℚ[X]}

structure OffCase (q : Alpha a 3 s c k l h u v) (r z : ℕ) (S : Finset ℕ)
    (x : RTree) (w : ℕ) (G : R) (N : ℕ → R) (δ : ℚ[X]) : Prop
    extends Stripped q r z S x w 3 G N where
  all : a ∈ S
  z_lt : z < a
  origin : read z (root S x) = -1
  base : clearMarks G = δ
  no_z : read z G = 0
  ne : δ ≠ 0

namespace OffCase
variable (P : OffCase q r z S x w G N δ)
include P

theorem no_base (hh : ∀ i, z < i → i ≤ a → 3*a+s+1=3*r+i+w → i ∈ S)
    (hb : 3*r+w < 2*a+s+1+(a-z)) : clearMarks (N 0) = 0 := by
  by_contra hz
  have ha := (P.base_bounds hz).1
  have he : 3*a+s+1 = 3*r+(3*a+s+1-(3*r+w))+w := by
    have := P.z_lt
    omega
  let i := 3*a+s+1-(3*r+w)
  have hi : z < i := by unfold i;omega
  have ht := (P.packet P.all).one (hh i hi (by unfold i;omega) he)
    (P.ordered.trans hi).ne' he
  rw [P.full_const] at ht
  exact hz ht

theorem second (hz : clearMarks (N 0) = 0) :
    clearMarks (N 1) = -δ ∧ read z (N 0) = -δ := by
  rcases P.three_places rfl P.origin P.base P.no_z with h|h
  · exact (P.ne (h.1.symm.trans hz)).elim
  exact h.2

theorem restored_z (hz : clearMarks (N 0) = 0) :
    read z (restored a S u N) = -δ := by
  rw [P.full_first hz,ite_eq_right P.z_lt.ne,mul_zero,add_zero,(P.second hz).2]

theorem old_vanish (hz : clearMarks (N 0) = 0) (hi : z ≤ i) (he : i < a)
    (hg : read i G = 0) (hr : read i (root S x) = 0) :
    read i (restored a S u N) = 0 := by
  have hp : charge r z i = 2 := by
    rw [charge,ite_eq_right (not_lt.mpr (P.ordered.le.trans hi)),ite_eq_right (not_lt.mpr hi)]
  have hh := P.cubic_next rfl i
  rw [hr,hg,mul_zero,add_zero,read_thin (P.bound 1) (by rw [hp];decide),sub_zero] at hh
  rw [P.full_first hz,hh,ite_eq_right he.ne,mul_zero,add_zero]

theorem complement (hz : clearMarks (N 0) = 0)
    (hi : z ≤ i) (hu : i ∈ S) (hg : read i G = 0)
    (hr : i < a → read i (root S x) = 0 ∨ read i (root S x) = -1)
    (he : 3*a+s+1 = 3*r+z+i+w) : False := by
  have hh := (P.packet P.all).two P.prev P.ordered.ne' hu he
  rw [P.restored_z hz] at hh
  rcases (P.bounded i hu).2.eq_or_lt with e|e
  · subst i
    rw [P.full_first hz,read,P.absent P.all,map_zero,zero_add,ite_eq_left rfl,mul_one,
      (P.second hz).1] at hh
    exact mul_ne_zero (by norm_num : (-2:ℚ[X]) ≠ 0) P.ne (by linear_combination hh)
  rcases hr e with h|h
  · rw [P.old_vanish hz hi e hg h,add_zero] at hh
    exact P.ne (neg_eq_zero.mp hh)
  have hp : charge r z i = 2 := by
    rw [charge,ite_eq_right (not_lt.mpr (P.ordered.le.trans hi)),ite_eq_right (not_lt.mpr hi)]
  have ht := P.cubic_next rfl i
  rw [h,hg,read_thin (P.bound 1) (by rw [hp];decide),sub_zero,(P.second hz).1] at ht
  rw [P.full_first hz,ite_eq_right e.ne,mul_zero,add_zero] at hh
  exact mul_ne_zero (by norm_num : (2:ℚ[X]) ≠ 0) P.ne (by linear_combination ht - hh)

end OffCase
end StanleyM3.Three
end

-- === StanleyM3.Three.OnCase ===
section
/-! The corresponding completion tests at the lowest zv² term when
the new cut matches. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {z w : ℕ} {S : Finset ℕ}
variable {N : ℕ → R}

variable {δ : ℚ[X]}

structure OnCase (q : Alpha a 3 s c k l h u v) (r z : ℕ) (S : Finset ℕ)
    (x : RTree) (w : ℕ) (G : R) (N : ℕ → R) (δ : ℚ[X]) : Prop
    extends Stripped q r z S x w 2 G N where
  all : a ∈ S
  z_lt : z < a
  origin : read z (root S x) = -1
  empty : clearMarks G = 0
  first : read z G = δ
  second : read2 z z G = 0
  ne : δ ≠ 0

namespace OnCase
variable (P : OnCase q r z S x w G N δ)
include P

theorem old_absent (hi : i ∈ S) (hi' : i ≠ r) (hg : read i G = 0) :
    read i (restored a S u N) = 0 := by
  have he := P.one_equation hi P.empty
  rw [hg,sub_eq_zero] at he
  have hh : read i (N 0) = 0 :=
    (P.single_split hi hi' P.empty).elim id (fun h => he.trans h)
  rw [P.full_first (P.zeroth P.empty _),hh,P.zeroth P.empty _,zero_mul,zero_add]

theorem lone_forbidden (hi : i ∈ S) (hi' : i ≠ r) (hg : read i G = 0)
    (he : 3*a+s+1 = 2*r+z+i+w) : read z (N 0) = 0 := by
  have hh := (P.packet P.all).two P.prev P.ordered.ne' hi he
  rwa [P.old_absent hi hi' hg,add_zero,P.full_first (P.zeroth P.empty _),
    P.zeroth P.empty _,zero_mul,add_zero] at hh

theorem lone_limit (hz : read z (N 0) ≠ 0) : 2*a+s < 2*r+z+w := by
  have hh := (q.original (P.hit P.prev P.ordered.ne' (P.zeroth P.empty 0) hz)).1
  omega

theorem shifted (hz : read z (N 0) = 0) :
    read z (N 1) = -δ ∧ read2 z z (N 0) = -2*δ := by
  rcases P.two_places P.empty P.origin P.first P.second with h|h
  · exact (P.ne (h.1.symm.trans hz)).elim
  exact h.2

theorem shifted_limit (hz : read z (N 0) = 0) :
    2*a+s < 2*r+2*z+w ∧ 2*r+z+w ≤ 2*a := by
  have hh := P.shifted hz
  have he := P.upper P.prev P.ordered.ne' (j := 1) (hh.1.trans_ne (neg_ne_zero.mpr P.ne))
  exact ⟨P.lower_two (P.zeroth P.empty _) hz (hh.2.trans_ne
    (mul_ne_zero (by norm_num) P.ne)),by omega⟩

theorem restored_zz (hs : s < z) (hz : read z (N 0) = 0) :
    read2 z z (restored a S u N) = -2*δ := by
  rw [P.full_second P.z_lt P.prev hs hs (P.zeroth P.empty _),ite_eq_right P.z_lt.ne,
    mul_zero,add_zero,(P.shifted hz).2]


theorem forbidden (hs : s < z) (hz : read z (N 0) = 0)
    (hi : i ∈ S) (hi' : i ≠ r) (hs' : s < i)
    (hg : read i G = 0 ∨ read i G = δ) (hg' : read2 z i G = 0)
    (hr : i < a → read i (root S x) = 0 ∨ read i (root S x) = -1)
    (he : 3*a+s+1 = 2*r+2*z+i+w) : False := by
  have hh := (P.packet P.all).three P.prev P.ordered.ne' hi hi' he
  rw [P.restored_zz hs hz,P.full_second P.z_lt hi hs' hs (P.zeroth P.empty _),
    (P.shifted hz).1] at hh
  rcases (P.bounded i hi).2.eq_or_lt with e|e
  · subst i
    rw [read2,P.absent P.all,read,map_zero,map_zero,ite_eq_left rfl] at hh
    exact mul_ne_zero (by norm_num : (-4:ℚ[X]) ≠ 0) P.ne (by linear_combination hh)
  rw [ite_eq_right e.ne,mul_zero,add_zero] at hh
  have ht := (P.two_equation hi P.empty P.origin).trans hg'
  rw [(P.shifted hz).1] at ht
  have hv : read i (N 1) = 0 ∨ read i (N 1) = -δ := by
    rcases P.single_split hi hi' P.empty with h|h
    · have hj := P.one_equation hi P.empty
      rw [h,zero_sub] at hj
      rcases hg with h|h
      · exact .inl (neg_eq_zero.mp (hj.trans h))
      exact .inr (by linear_combination -hj - h)
    exact .inl h
  rcases hv with h|h <;> rcases hr e with h'|h' <;> rw [h,h'] at ht
  · exact mul_ne_zero (by norm_num : (-2:ℚ[X]) ≠ 0) P.ne (by linear_combination hh - 2*ht)
  · exact mul_ne_zero (by norm_num : (-4:ℚ[X]) ≠ 0) P.ne (by linear_combination hh - 2*ht)
  · exact mul_ne_zero (by norm_num : (-4:ℚ[X]) ≠ 0) P.ne (by linear_combination hh - 2*ht)
  exact mul_ne_zero (by norm_num : (-6:ℚ[X]) ≠ 0) P.ne (by linear_combination hh - 2*ht)

end OnCase
end StanleyM3.Three
end

-- === StanleyM3.Three.Frame ===
section
/-! An adjacent pair of marks, described by their sizes z and r.
The new position may have reached or crossed the half-order cutoff. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

open Finset

structure Frame (P : Record q) (e r z : ℕ) : Prop where
  trail : Trail q true P
  disjoint : P.disjoint
  next : P.Next e
  newSize : r = a-(P.b+e)
  oldSize : z = a-P.b

namespace Frame
variable (H : Frame P e r z)
include H

theorem room : LocalBudget a P.b e :=
  local_budget H.trail H.disjoint H.next.pos H.next.bounded

theorem band : Band a r z (Icc r a) := by
  have := H.newSize
  have := H.oldSize
  have := H.room.outer
  have := H.room.third
  have := H.next.pos
  have := P.b_pos
  refine ⟨?_,?_,?_,?_,?_,mem_Icc.mpr ?_,mem_Icc.mpr ?_,fun _ hi => mem_Icc.mp hi⟩ <;> omega

theorem prev_lt : z < a := by have := H.oldSize; have := P.b_pos; have := P.half; omega
theorem new_lt : r < a := H.band.ordered.trans H.prev_lt
theorem offset : r + e = z := by have := H.oldSize; have := H.newSize; have := H.room.outer; omega
theorem twice : z < 2*r := by have := H.offset; have := H.oldSize; have := H.room.inner; omega

theorem late (hh : k < P.b) : s < r := by
  have := budget H.trail H.disjoint
  have := H.trail.segment
  have := H.next.bounded
  have := P.geo_lt
  have := H.newSize
  omega

theorem small (he : u ≠ v) : s < z ∧ s < 2*r := by
  suffices s < z from ⟨this,this.trans H.twice⟩
  rcases P.lower.eq_or_lt with h|h
  · rw [H.oldSize,← h]
    exact q.below he
  exact (H.late h).trans H.band.ordered

theorem first_equal (hb : P.b = k) (hr : 2*r ≤ a) : u = v := by
  by_contra he
  have := (q.room q.failure.pref).1
  have := (q.gap_small he).1
  have := q.below he
  have := H.next.bounded
  have := H.trail.geo_lt
  have := H.newSize
  omega

theorem top : a ∈ Icc r a := mem_Icc.mpr ⟨H.new_lt.le,le_rfl⟩

theorem prev (hx : x ∈ l+h) : deriv z x = P.slope x := by
  rw [H.oldSize,Record.slope,markAt,E_eq (q.maximal _ hx)];rfl

theorem subsequent (hx : x ∈ l+h) : deriv r x = P.B e x := by
  rw [H.newSize,Record.B,markAt,E_eq (q.maximal _ hx)];rfl

end Frame

end StanleyM3.Three
end

-- === StanleyM3.Three.Bits ===
section
/-! Constant terms of earlier marks and of marks inside the descendant. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

open Finset

theorem mark_bit (hx : 2*i < x.order) :
    (markAt x i).coeff 0 = HFT.High.barR (scalar (bit x i)) := by
  rw [markAt,geom_coeff]
  exact congrArg _ (slope_at_zero (x := x) rfl hx)

theorem mark_bit_actual (hx : 2*i < x.order) (hp : Present x i) :
    (markAt x i).coeff 0 = 1 := by rw [mark_bit hx,bit,ite_eq_left hp,scalar,map_one,map_one]

theorem mark_bit_choice (hx : 2*i < x.order) :
    (markAt x i).coeff 0 = 0 ∨ (markAt x i).coeff 0 = 1 := by
  rw [mark_bit hx,bit,scalar]
  split <;> simp

namespace Frame
variable (H : Frame P e r z)
include H

theorem local_bit (hx : x ∈ l+h) (hi : i ≤ e) :
    (deriv (a-(P.b+i)) x).coeff 0 = (markAt (Path.lower x P.b) i).coeff 0 := by
  have := H.room.outer
  have := P.geo_lt
  have hv := (P.transfer_geom hx (e := i) (by omega)).coeff (show 0<P.d+i by omega)
  rw [Record.B,markAt,E_eq (q.maximal _ hx),Record.L,coeff_zero_eq_eval_zero (pathProd _ _ * _),eval_mul,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,path_zero,one_mul] at hv
  exact hv

theorem old_read (hx : x ∈ l+h) :
    read z (root (Icc r a) x) = -1 := by
  rw [read_root (fun _ => H.band.above) H.band.prev (q.maximal _ hx) H.prev_lt,H.prev hx,Record.slope,
    mark_bit_actual (by rw [q.maximal _ hx]; exact P.half) (P.present hx)]

theorem new_read (hx : x ∈ l+h) :
    read r (root (Icc r a) x) = -1 := by
  rw [read_root (fun _ => H.band.above) H.band.mem (q.maximal _ hx) H.new_lt,H.newSize,
    H.local_bit hx le_rfl,mark_bit_actual (by rw [P.lower_order hx];exact H.next.inner)
      (H.next.actual (by have := H.room.outer; omega) hx)]

theorem root_choices (hx : x ∈ l+h) (hr : r ≤ i) (hi : i < a) :
    read i (root (Icc r a) x) = 0 ∨ read i (root (Icc r a) x) = -1 := by
  rw [read_root (fun _ => H.band.above) (mem_Icc.mpr ⟨hr,hi.le⟩) (q.maximal _ hx) hi,neg_eq_zero,
    neg_inj]
  have := H.oldSize
  have := H.newSize
  rcases le_or_gt z i with hv|hv
  · have hh := mark_bit_choice (x := x) (i := a-i) (by rw [q.maximal _ hx];have := P.half;omega)
    rwa [markAt,E_eq (q.maximal _ hx),Nat.sub_sub_self hi.le] at hh
  rw [show i = a-(P.b+(a-i-P.b)) by omega,H.local_bit hx (by omega)]
  apply mark_bit_choice
  rw [P.lower_order hx]
  have := H.next.inner
  omega

theorem gap_zero (hx : x ∈ l+h) (hi : z < i) (hi' : i < z+P.d) :
    read i (root (Icc r a) x) = 0 := by
  have := H.oldSize
  have := P.half
  have := P.size
  have hv : ¬ Present x (a-i) := (P.cut _ hx).2.2.2 _ (by omega) (by omega)
  have hh := mark_bit (x := x) (i := a-i) (by rw [q.maximal _ hx];omega)
  rw [markAt,E_eq (q.maximal _ hx),Nat.sub_sub_self (show i ≤ a by omega),bit,ite_eq_right hv,
    scalar,map_zero MvPolynomial.C,map_zero HFT.High.barR] at hh
  rw [read_root (fun _ => H.band.above) (mem_Icc.mpr ⟨H.band.ordered.le.trans hi.le,by omega⟩)
    (q.maximal _ hx) (by omega),neg_eq_zero]
  exact hh

end Frame

end StanleyM3.Three
end

-- === StanleyM3.Three.Marks ===
section
/-! The intermediate slopes are products of the preceding path with
a common local slope. Their possible leading jumps are binary. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

open Finset
namespace Frame
variable (H : Frame P e r z)
include H

theorem before_old (hx : x ∈ l+h) (hy : y ∈ l+h) (hi : z < i) (hi' : i ≤ a) :
    Close P.d (deriv i y) (deriv i x) := by
  have := H.oldSize
  have hv := Record.earlier_mark H.trail hy hx (j := a-i) (by omega)
  rw [markAt,markAt,E_eq (q.maximal _ hy),E_eq (q.maximal _ hx),Nat.sub_sub_self hi'] at hv
  exact hv

theorem inside_eq (hx : x ∈ l+h) (hy : y ∈ l+h) (hi : i < e) :
    markAt (Path.lower x P.b) i = markAt (Path.lower y P.b) i := by
  have := H.next.inner
  have he := hi.trans_le H.next.bounded
  have hv := P.corrected_common H.trail (H.next.earlier i hi) he.le (by omega) _ hx _ hy
  simpa only [Record.corrected,Record.defect,ite_eq_right he.ne,add_zero] using hv

theorem middle (hx : x ∈ l+h) (hy : y ∈ l+h) (hi : r < i) (hi' : i ≤ z) :
    Close P.d (deriv i y - deriv i x)
      ((P.L y-P.L x) * markAt (Path.lower x P.b) (a-i-P.b)) := by
  have := H.oldSize
  have := H.newSize
  have := H.room.outer
  have hs : a-(P.b+(a-i-P.b)) = i := by omega
  have hv := (P.transfer_geom hy (e := a-i-P.b) (by omega)).sub
    (P.transfer_geom hx (e := a-i-P.b) (by omega))
  rw [H.inside_eq hy hx (by omega),← sub_mul,Record.B,Record.B,markAt,markAt,
    E_eq (q.maximal _ hy),E_eq (q.maximal _ hx),hs] at hv
  exact hv.mono (Nat.le_add_right ..)

theorem middle_old (ht : Touch P x y n) (hi : r < i) (hi' : i ≤ a) :
    Close n (deriv i y) (deriv i x) := by
  have := ht.high
  rcases le_or_gt i z with hv|hv
  · exact ((H.middle ht.left ht.right hi hv).mono (by omega)).dvd
      (dvd_mul_of_dvd_left (ht.L_close H.trail) _)
  exact (H.before_old ht.left ht.right hv hi').mono (by omega)

theorem middle_head (ht : Touch P x y n) (hi : r < i) (hi' : i ≤ a) :
    (deriv i y-deriv i x).coeff n =
      (P.slope y-P.slope x).coeff n * (deriv i x).coeff 0 ∨
      (deriv i y-deriv i x).coeff n = 0 := by
  have := ht.high
  rcases le_or_gt i z with hv|hv
  · left
    rw [(H.middle ht.left ht.right hi hv).coeff (by omega),edge _ _ (ht.L_close H.trail),
      ht.L_head H.trail]
    have := H.newSize
    have := H.oldSize
    have := H.room.outer
    have he := H.local_bit ht.left (i := a-i-P.b) (by omega)
    rw [show a-(P.b+(a-i-P.b)) = i by omega] at he
    rw [he]
  right
  exact X_pow_dvd_iff.mp (H.before_old ht.left ht.right hv hi') _ (by omega)

theorem middle_all (hx : x ∈ l+h) (hy : y ∈ l+h) (hi : r < i) (hi' : i ≤ a) :
    Close e (deriv i y) (deriv i x) := by
  have := H.next.bounded
  have := P.geo_lt
  rcases le_or_gt i z with hv|hv
  · exact ((H.middle hx hy hi hv).mono (by omega)).dvd
      (dvd_mul_of_dvd_left ((P.current H.trail.prior hy hx).product.mono H.next.bounded) _)
  exact (H.before_old hx hy hv hi').mono (by omega)

end Frame

end StanleyM3.Three
end

-- === StanleyM3.Three.MixedMarks ===
section
/-! Two-mark variations can occur only if one mark is new. The
second mark is bounded by the remaining weight after the contact. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

open Finset
namespace Frame
variable (H : Frame P e r z)
include H

theorem zero_mix (hx : x ∈ l+h) (hi : r ≤ i) (hi' : i ≤ a) (hj : z ≤ j) :
    Disjoint.mix i j x = 0 := by
  have := H.band.high
  rw [Disjoint.mix,quadratic_zero (q.maximal _ hx) (by omega) hi',map_zero]

theorem inside_close (hx : x ∈ l+h) (hy : y ∈ l+h) (hi : r ≤ i) (hi' : i ≤ z)
    (hn : n ≤ e) (hc : Close n (P.corrected e y) (P.corrected e x)) :
    Close n (deriv i (Path.lower y P.b)) (deriv i (Path.lower x P.b)) := by
  rcases hi.eq_or_lt with rfl|hi
  · rw [H.newSize]
    exact corr_local P hx hy hn hc
  have := H.oldSize
  have := H.newSize
  have := H.room.outer
  have he := H.inside_eq hy hx (i := a-i-P.b) (by omega)
  rw [← local_deriv P hy,← local_deriv P hx,show a-(P.b+(a-i-P.b))=i by omega] at he
  rw [he]
  exact Close.refl ..

theorem mixed_close (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hi : i ∈ Icc r a) (hj : j ∈ Icc r a)
    (hn : n ≤ e) (hc : Close n (P.corrected e y) (P.corrected e x)) :
    Close n (Disjoint.mix i j y) (Disjoint.mix i j x) := by
  have ⟨hi,hi'⟩ := mem_Icc.mp hi
  have ⟨hj,hj'⟩ := mem_Icc.mp hj
  by_cases hi'' : z ≤ i
  · rw [Disjoint.mix,Disjoint.mix,MvPolynomial.pderiv_comm j i,MvPolynomial.pderiv_comm j i,
      quadratic_zero (q.maximal _ hx) (by have := H.band.high; omega) hj',
      quadratic_zero (q.maximal _ hy) (by have := H.band.high; omega) hj']
    exact Close.refl ..
  by_cases hj'' : z ≤ j
  · rw [H.zero_mix hx hi hi' hj'',H.zero_mix hy hi hi' hj'']
    exact Close.refl ..
  have := H.twice
  have := H.oldSize
  have := H.newSize
  have := H.room.outer
  exact twohigh_order H.trail hy hx (by omega) (by omega) (by omega) (by omega)
    (by omega) (hn.trans H.next.bounded) (H.inside_close hx hy hi (by omega) hn hc)
    (H.inside_close hx hy hj (by omega) hn hc)

theorem mixed_equal (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hi : i ∈ Icc r a) (hj : j ∈ Icc r a)
    (hn : n ≤ e) (hc : Close n (P.corrected e y) (P.corrected e x))
    (hg : a-(i+j)<n) : Disjoint.mix i j y = Disjoint.mix i j x := by
  ext b : 2
  rcases lt_or_ge b n with hb|hb
  · exact (H.mixed_close hx hy hi hj hn hc).coeff hb
  rw [coeff_eq_zero_of_natDegree_lt ((mix_bound (q.maximal _ hx) i j).trans_lt (hg.trans_le hb)),
    coeff_eq_zero_of_natDegree_lt ((mix_bound (q.maximal _ hy) i j).trans_lt (hg.trans_le hb))]

theorem old_mixed (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hi : r < i) (hi' : i ≤ a) (hj : r < j) (hj' : j ≤ a) : Disjoint.mix i j y = Disjoint.mix i j x := by
  by_cases hi'' : z ≤ i
  · rw [Disjoint.mix,Disjoint.mix,MvPolynomial.pderiv_comm j i,MvPolynomial.pderiv_comm j i,
      quadratic_zero (q.maximal _ hx) (by have := H.band.high; omega) hj',
      quadratic_zero (q.maximal _ hy) (by have := H.band.high; omega) hj']
  by_cases hj'' : z ≤ j
  · rw [H.zero_mix hx hi.le hi' hj'',H.zero_mix hy hi.le hi' hj'']
  have := H.twice
  have := H.oldSize
  have := H.newSize
  have := H.room.outer
  have := H.room.second
  apply twohigh_eq H.trail hy hx (n := e) _ _ _ _ _ H.next.bounded _
  · have he := H.inside_eq hy hx (i := a-i-P.b) (by omega)
    rw [← local_deriv P hy,← local_deriv P hx,show a-(P.b+(a-i-P.b))=i by omega] at he
    rw [he]
    exact Close.refl ..
  · have he := H.inside_eq hy hx (i := a-j-P.b) (by omega)
    rw [← local_deriv P hy,← local_deriv P hx,show a-(P.b+(a-j-P.b))=j by omega] at he
    rw [he]
    exact Close.refl ..
  all_goals omega

end Frame

end StanleyM3.Three
end

-- === StanleyM3.Three.EdgeMix ===
section
/-! At the top weight of a double marking its two possible host
terms are read from the corresponding single markings. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

open Finset
open MvPolynomial (pderiv)

theorem lower_deriv (hx : x.order = a) (hr : 0 < r) (hn : n+r < a) :
    (geom (pderiv r x.P)).coeff n = (deriv r x).coeff n := by
  have he := Connected.pderiv_Q_below x (i := n) (j := a-r) (by omega) (by omega)
  rw [hx,Nat.sub_sub_self (by omega : r ≤ a)] at he
  rw [deriv,geom_coeff,geom_coeff,he]

theorem mix_prefix (hx : x.order = a) (hr : 0 < r) (hi : 0 < i) (ha : n+r+i = a) :
    Close n (Disjoint.mix r i x) (geom (pderiv i (pderiv r x.P))) := by
  rw [Disjoint.mix,double_host x hr hi (by omega),hx,show a-(r+i)=n by omega,map_add,
    Close,add_sub_cancel_left,map_add,map_add,geom_layer,geom_layer,geo_complete]
  exact dvd_add (dvd_mul_left _ _) (dvd_add (dvd_mul_left _ _) (dvd_mul_left _ _))

theorem mix_top (hx : x.order = a) (hr : 0 < r) (hi : 0 < i) (hn : 0 < n)
    (ha : n+r+i = a) :
    (Disjoint.mix r i x).coeff n =
      (deriv i x).coeff n + ((deriv r x).coeff n +
        X * ∑ j ∈ range n, (Disjoint.mix r i x).coeff j) := by
  have hv := pd_bound (pd_bound (show (wt x.P).natDegree ≤ a-1 by have := x.P_degree;omega) r) i
  have hz : (geom (pderiv i (pderiv r x.P))).coeff n = 0 := by
    rw [geom_coeff,layer,coeff_eq_zero_of_natDegree_lt (hv.trans_lt (by omega)),map_zero]
  conv_lhs =>
    rw [Disjoint.mix,double_host x hr hi (by omega),hx,show a-(r+i)=n by omega,map_add,
      map_add,map_add,geom_layer,geom_layer,geo_complete,coeff_add,hz,zero_add,coeff_add,coeff_add,
      coeff_C_mul_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X_pow,ite_eq_left rfl,ite_eq_left rfl,
      ite_eq_left rfl,lower_deriv hx hi (by omega),lower_deriv hx hr (by omega)]
  rw [sum_congr rfl (fun j (hj : j ∈ range n) => (mix_prefix hx hr hi ha).coeff (mem_range.mp hj))]

theorem mix_edge (hx : x.order = a) (hy : y.order = a) (hr : 0 < r) (hi : 0 < i)
    (hn : 0 < n) (ha : n+r+i = a) (hc : Close n (Disjoint.mix r i y) (Disjoint.mix r i x)) :
    (Disjoint.mix r i y - Disjoint.mix r i x).coeff n =
      (deriv i y-deriv i x).coeff n + (deriv r y-deriv r x).coeff n := by
  rw [coeff_sub,mix_top hx hr hi hn ha,mix_top hy hr hi hn ha,
    sum_congr rfl (fun j (hj : j ∈ range n) => hc.coeff (mem_range.mp hj)),coeff_sub,coeff_sub]
  ring

end StanleyM3.Three
end

-- === StanleyM3.Three.Quadratic ===
section
/-! Divisibility of the free expansion through degree two. An
increment absent from the leading face can be removed by congruence. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

open Finset
open MvPolynomial (pderiv)

variable {T : R →ₐ[ℚ] R[X]} {D : ℕ → R[X]}

theorem ray_affine (hD : ∀ i ∉ S, D i = 0)
    (hh : ∀ i ∈ S, ∀ j ∈ S, pderiv j (pderiv i F) = 0) :
    ray T D F = C (T F) + X*C (∑ i ∈ S, D i*T (pderiv i F)) := by
  let b := ∑ i ∈ S, D i*T (pderiv i F)
  have hz : derivative (ray T D F-X*C b) = 0 := by
    rw [derivative_sub,ray_derivative T hD,derivative_mul,derivative_X,derivative_C,mul_zero,
      one_mul,add_zero,sub_eq_zero]
    unfold b
    rw [map_sum]
    apply sum_congr rfl
    intro i hi
    rw [ray_const hD (fun j hj => by rw [hh i hi j hj,map_zero]),map_mul]
  have he := eq_C_of_derivative_eq_zero hz
  rw [coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_X,zero_mul,sub_zero,ray_zero] at he
  exact sub_eq_iff_eq_add.mp he

theorem moved_double (hD : ∀ i ∉ S, D i = 0)
    (hh : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, pderiv k (pderiv j (pderiv i F)) = 0) :
    2 * moved T D F = 2 * (T F + ∑ i ∈ S, D i*T (pderiv i F)) +
      ∑ i ∈ S, D i * ∑ j ∈ S, D j*T (pderiv j (pderiv i F)) := by
  rw [← ray_one,← ray_zero T D F]
  apply affine_eval
  rw [ray_derivative T hD,map_sum,map_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [ray_affine hD (hh i hi),map_mul,map_mul]
  ring

theorem free_order (h₀ : X^n ∣ geom F) (h₁ : ∀ i ∈ S, X^n ∣ geom (pderiv i F))
    (h₂ : ∀ i ∈ S, ∀ j ∈ S, X^n ∣ geom (pderiv j (pderiv i F)))
    (h₃ : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, pderiv k (pderiv j (pderiv i F)) = 0) :
    X^n ∣ free S F := by
  have he : X^n ∣ 2 * free S F := by
    rw [free,moved_double (pay_zero S _ _) h₃]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_add (encode_order h₀)
      (dvd_sum fun i hi => dvd_mul_of_dvd_right (encode_order (h₁ _ hi)) _)) _)
      (dvd_sum fun i hi => dvd_mul_of_dvd_right
        (dvd_sum fun j hj => dvd_mul_of_dvd_right (encode_order (h₂ _ hi _ hj)) _) _)
  have ht := dvd_mul_of_dvd_right he (C Disjoint.half)
  rwa [← mul_assoc,← map_ofNat C 2,← map_mul,half_mul,map_one,one_mul] at ht

theorem erase_free (r : ℕ) (S : Finset ℕ) (F : R) :
    C (p r) ∣ free S F - free (S.erase r) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [free,moved]
  | add F G hF hG =>
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add hF hG
  | mul_X F j hF =>
    have hm : C (p r) ∣ free S (p j)-free (S.erase r) (p j) := by
      rw [free_p,free_p,add_sub_add_left_eq_sub]
      by_cases he : j=r
      · subst j; simp; split <;> simp
      simp [he]
    rw [map_mul,map_mul,← sub_add_sub_cancel _ (free (S.erase r) F * free S (p j)),
      ← sub_mul,← mul_sub]
    exact dvd_add (dvd_mul_of_dvd_left hF _) (dvd_mul_of_dvd_right hm _)

theorem factor_at (r : ℕ) (h : X^(n+1) ∣ free (S.erase r) F) :
    p r ∣ (free S F).coeff n := by
  obtain ⟨G,hG⟩ := erase_free r S F
  have he := congrArg (fun Q : R[X] => Q.coeff n) hG
  rw [coeff_sub,X_pow_dvd_iff.mp h _ (by omega),sub_zero,coeff_C_mul] at he
  exact ⟨_,he⟩

end StanleyM3.Three
end

-- === StanleyM3.Three.EntryOrder ===
section
/-! First-order agreement of the whole free difference follows
from the linear and mixed bounds in the selected window. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

open Finset
namespace Frame
variable (H : Frame P e r z)
include H

theorem free_order_of_marks (hx : x ∈ l+h) (hy : y ∈ l+h) (hn : n ≤ k)
    (hs : S ⊆ Icc r a)
    (hl : ∀ i ∈ S, Close n (deriv i y) (deriv i x))
    (hm : ∀ i ∈ S, ∀ j ∈ S, Close n (Disjoint.mix i j y) (Disjoint.mix i j x)) :
    X^n ∣ free S (y.Q-x.Q) := by
  apply free_order
  · rw [map_sub]
    exact geom_close ((q.failure.pref.qagree q.toPair (by have := q.half;omega) hy hx).mono hn)
  · intro i hi
    rw [map_sub,map_sub]
    exact hl i hi
  · intro i hi j hj
    rw [map_sub,map_sub,map_sub]
    exact hm i hi j hj
  intro i hi j hj b hb
  have := (mem_Icc.mp (hs hi)).1
  have := (mem_Icc.mp (hs hj)).1
  have := (mem_Icc.mp (hs hb)).1
  have := H.band.triple
  have := H.band.big
  rw [map_sub,map_sub,map_sub,cubic_zero (q.maximal _ hy) (by omega) (by omega),
    cubic_zero (q.maximal _ hx) (by omega) (by omega),sub_zero]

theorem erase_new (hx : x ∈ l+h) (hy : y ∈ l+h) :
    X^e ∣ free ((Icc r a).erase r) (y.Q-x.Q) := by
  have hn := (H.next.bounded.trans_lt H.trail.geo_lt).le
  apply H.free_order_of_marks hx hy hn (erase_subset ..)
  · intro i hi
    obtain ⟨hi,hi'⟩ := mem_erase.mp hi
    have := mem_Icc.mp hi'
    exact H.middle_all hx hy (by omega) this.2
  intro i hi j hj
  obtain ⟨hi,hi'⟩ := mem_erase.mp hi
  obtain ⟨hj,hj'⟩ := mem_erase.mp hj
  have := mem_Icc.mp hi'
  have := mem_Icc.mp hj'
  rw [H.old_mixed hx hy (i := i) (j := j) (by omega) (by omega) (by omega) (by omega)]
  exact Close.refl ..

omit H in
theorem difference (q : Alpha a 3 s c k l h u v) (hx : x ∈ l+h) (hy : y ∈ l+h) (S : Finset ℕ) :
    entries S y-entries S x = free S (y.Q-x.Q) := by
  rw [entries,HighCol.scaled,HighCol.scaled,← map_sub,tailQ,tailQ,q.maximal _ hx,
    q.maximal _ hy,sub_sub_sub_cancel_right]

theorem off_dvd (hx : x ∈ l+h) (hy : y ∈ l+h) (hn : n < e) :
    p r ∣ (free (Icc r a) (y.Q-x.Q)).coeff n :=
  factor_at r (mono_dvd (H.erase_new hx hy) hn)

theorem derivative_of_close (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hn : n ≤ e) (hc : Close n (P.corrected e y) (P.corrected e x)) :
    Close n (deriv r y) (deriv r x) := by
  rw [H.subsequent hx,H.subsequent hy]
  exact ((B_difference H.trail H.room H.next.bounded hx hy).mono hn).dvd
    (dvd_mul_of_dvd_right hc _)

theorem all_close (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hn : n ≤ e) (hc : Close n (P.corrected e y) (P.corrected e x)) :
    X^n ∣ free (Icc r a) (y.Q-x.Q) := by
  refine H.free_order_of_marks hx hy (hn.trans (H.next.bounded.trans_lt H.trail.geo_lt).le)
    (Subset.refl _) ?_ (fun _ hi _ hj => H.mixed_close hx hy hi hj hn hc)
  intro i hi
  have hi := mem_Icc.mp hi
  rcases hi.1.eq_or_lt with rfl|hh
  · exact H.derivative_of_close hx hy hn hc
  exact (H.middle_all hx hy hh hi.2).mono hn

end Frame

end StanleyM3.Three
end

-- === StanleyM3.Three.OffTerm ===
section
/-! Off-diagonal factors. Once the first power is removed, the
coefficient of a second mark on the boundary is exactly the constant
coefficient, also when the two marks coincide. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

open Finset

structure OffTerm (a r n : ℕ) (F : R) : Prop where
  ne : clearMarks F ≠ 0
  past : ∀ i, r ≤ i → i ≤ a → a < r+i+n → read i F = 0
  edge : ∀ i, r ≤ i → i ≤ a → a = r+i+n → read i F = clearMarks F

structure NewJump (P : Record q) (e : ℕ) (x y : RTree) (n : ℕ) : Prop where
  left : x ∈ l+h
  right : y ∈ l+h
  pos : 0 < n
  high : n+2 ≤ e
  close : Close n (P.corrected e y) (P.corrected e x)
  hit : (P.corrected e y - P.corrected e x).coeff n ≠ 0

namespace Frame
variable (H : Frame P e r z)
include H

theorem jump (hx : x ∈ l+h) (hy : y ∈ l+h) (hne : P.new e x ≠ P.new e y) :
    ∃ n, NewJump P e x y n := by
  obtain ⟨n,hn,hn',hc,hh⟩ := H.next.contact_pos H.trail H.room.outer hx hy
    (mt (H.next.label_iff H.trail H.room.outer hx hy).mp hne.symm)
  exact ⟨n,hx,hy,hn,by omega,hc,hh⟩

theorem jump_deriv (J : NewJump P e x y n) :
    (deriv r y - deriv r x).coeff n = (P.corrected e y-P.corrected e x).coeff n := by
  rw [H.subsequent J.left,H.subsequent J.right,
    (B_difference H.trail H.room H.next.bounded J.left J.right).coeff (by have := J.high;omega),
    left_edge _ _ J.close,Record.L,path_zero,one_mul]

theorem first_read (hF : (free (Icc r a) (y.Q-x.Q)).coeff n = p r*F) :
    clearMarks F = (deriv r y - deriv r x).coeff n := by
  have he := read_free (fun _ => H.band.above) H.band.mem (y.Q-x.Q) n
  rw [hF,read_mul,read_p,ite_eq_left rfl,one_mul,clear_high H.band.big,zero_mul,add_zero,
    slice,map_sub,map_sub] at he
  exact he

theorem second_read (hF : (free (Icc r a) (y.Q-x.Q)).coeff n = p r*F)
    (hi : r ≤ i) (hi' : i ≤ a) :
    read i F + (if i=r then read r F else 0) =
      (Disjoint.mix r i y-Disjoint.mix r i x).coeff n := by
  have he := read2_free (fun _ => H.band.above) (mem_Icc.mpr ⟨hi,hi'⟩) H.band.mem (y.Q-x.Q) n
  have hz : read2 i r (p r) = 0 := by
    simp [read2,read,p]
  rw [hF,read2_mul,hz,zero_mul,zero_add,read_p,ite_eq_left rfl,one_mul,read_p,clear_high H.band.big,
    zero_mul,add_zero,ite_mul,one_mul,zero_mul,slice,map_sub,map_sub,map_sub] at he
  exact he

theorem leading_term (J : NewJump P e x y n) (hF : (free (Icc r a) (y.Q-x.Q)).coeff n = p r*F) :
    OffTerm a r n F := by
  have hn : n < e := by have := J.high;omega
  refine ⟨by rw [H.first_read hF,H.jump_deriv J];exact J.hit,?_,?_⟩
  · intro i hi hi' ha
    have hh := H.second_read hF hi hi'
    have he := H.mixed_equal J.left J.right H.band.mem (mem_Icc.mpr ⟨hi,hi'⟩) hn.le J.close
      (by have := J.pos;omega)
    rw [he,sub_self,coeff_zero] at hh
    by_cases h : i=r
    · rw [h,ite_eq_left rfl,← two_mul,mul_eq_zero] at hh
      exact h.symm ▸ hh.resolve_left (by norm_num)
    rwa [ite_eq_right h,add_zero] at hh
  intro i hi hi' ha
  have hh := H.second_read hF hi hi'
  have hc := H.mixed_close J.left J.right H.band.mem (mem_Icc.mpr ⟨hi,hi'⟩) hn.le J.close
  have := H.band.big
  rw [mix_edge (q.maximal _ J.left) (q.maximal _ J.right) (by omega) (by omega) J.pos
    (by omega) hc,← H.first_read hF] at hh
  rcases hi.eq_or_lt with rfl|hi
  · rw [ite_eq_left rfl,← H.first_read hF,← two_mul,← two_mul] at hh
    exact mul_left_cancel₀ (by norm_num : (2 : ℚ[X]) ≠ 0) hh
  rwa [ite_eq_right hi.ne',add_zero,X_pow_dvd_iff.mp (H.middle_all J.left J.right hi hi') _ hn,
    zero_add] at hh

theorem off_term (J : NewJump P e x y n) :
    ∃ F, OffTerm a r n F ∧
      HighCol.At (entries (Icc r a) y-entries (Icc r a) x) n (p r*F) := by
  have hn : n < e := by have := J.high;omega
  obtain ⟨F,hF⟩ := H.off_dvd J.left J.right hn
  rw [difference q J.left J.right]
  exact ⟨F,H.leading_term J hF,H.all_close J.left J.right hn.le J.close,hF⟩

end Frame

end StanleyM3.Three
end

-- === StanleyM3.Three.OnTerm ===
section
/-! The paired factor has a linear leading form. Its earlier
coefficients vanish, and the intermediate coefficients record the
actual positions of the descendant. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

open Finset

structure OnTerm (a r z : ℕ) (F : R) : Prop where
  constant : clearMarks F = 0
  ne : read z F ≠ 0
  past : ∀ i, z < i → i ≤ a → read i F = 0
  choices : ∀ i, r < i → i ≤ a → read i F = 0 ∨ read i F = read z F
  pair : ∀ i, r ≤ i → i ≤ a → read2 z i F = 0

namespace Frame
variable (H : Frame P e r z)
include H

theorem same_type (hx : x ∈ l+h) (hy : y ∈ l+h) (he : P.new e y = P.new e x) :
    P.corrected e y = P.corrected e x :=
  curve_inj ((H.next.label_iff H.trail H.room.outer hx hy).mpr he)

theorem on_mixed (hx : x ∈ l+h) (hy : y ∈ l+h) (he : P.new e y = P.new e x)
    (hi : i ∈ Icc r a) (hj : j ∈ Icc r a) :
    Disjoint.mix i j y = Disjoint.mix i j x := by
  have := H.room.second
  have := H.newSize
  have := mem_Icc.mp hi
  have := mem_Icc.mp hj
  apply H.mixed_equal hx hy hi hj le_rfl _ (by omega)
  rw [H.same_type hx hy he]
  exact Close.refl ..

theorem on_close (J : Touch P x y n) (he : P.new e y = P.new e x) :
    X^n ∣ free (Icc r a) (y.Q-x.Q) := by
  apply H.free_order_of_marks J.left J.right (J.bound H.trail).le (Subset.refl _)
  · intro i hi
    have hi := mem_Icc.mp hi
    rcases hi.1.eq_or_lt with rfl|h
    · rw [H.subsequent J.left,H.subsequent J.right]
      exact J.B_close H.trail H.room (H.same_type J.left J.right he)
    exact H.middle_old J h hi.2
  intro i hi j hj
  rw [H.on_mixed J.left J.right he hi hj]
  exact Close.refl ..

theorem on_term (J : Touch P x y n) (he : P.new e y = P.new e x) :
    ∃ F, OnTerm a r z F ∧ read z F = (P.slope y-P.slope x).coeff n ∧
      HighCol.At (entries (Icc r a) y-entries (Icc r a) x) n F := by
  let F := (free (Icc r a) (y.Q-x.Q)).coeff n
  have hi (i : ℕ) (h : r ≤ i) (h' : i ≤ a) : read i F = (deriv i y-deriv i x).coeff n := by
    rw [show F = _ from rfl,read_free (fun _ => H.band.above) (mem_Icc.mpr ⟨h,h'⟩),slice,
      map_sub,map_sub]
    rfl
  have hz : read z F = (P.slope y-P.slope x).coeff n := by
    rw [hi _ H.band.ordered.le H.prev_lt.le,H.prev J.left,H.prev J.right]
  rw [difference q J.left J.right]
  refine ⟨F,⟨?_,by rw [hz];exact J.hit,?_,?_,?_⟩,hz,H.on_close J he,rfl⟩
  · unfold F
    rw [clear_coeff (fun _ => H.band.above),map_sub]
    exact X_pow_dvd_iff.mp (geom_close
      (q.failure.pref.qagree q.toPair (by have := q.half;omega) J.right J.left)) _ (J.bound H.trail)
  · intro i hv hv'
    rw [hi i (H.band.ordered.trans hv).le hv']
    exact X_pow_dvd_iff.mp (H.before_old J.left J.right hv hv') _ (by have := J.high;omega)
  · intro i hv hv'
    rw [hi i hv.le hv',hz]
    rcases H.middle_head J hv hv' with hh|hh
    · rw [hh]
      rcases hv'.eq_or_lt with rfl|hb
      · have hc := H.before_old J.left J.right H.prev_lt le_rfl
        left;rw [← hh]
        exact X_pow_dvd_iff.mp hc _ (by have := J.high;omega)
      have hu := H.root_choices J.left hv.le hb
      rw [read_root (fun _ => H.band.above) (mem_Icc.mpr ⟨hv.le,hv'⟩) (q.maximal _ J.left) hb,
        neg_eq_zero,neg_inj] at hu
      rcases hu with hu|hu <;> simp [hu]
    exact Or.inl hh
  intro i hv hv'
  unfold F
  rw [read2_free (fun _ => H.band.above) H.band.prev (mem_Icc.mpr ⟨hv,hv'⟩),slice,map_sub,
    map_sub,map_sub]
  change (Disjoint.mix i z y-Disjoint.mix i z x).coeff n = 0
  rw [H.on_mixed J.left J.right he (mem_Icc.mpr ⟨hv,hv'⟩) H.band.prev,sub_self,coeff_zero]

end Frame

end StanleyM3.Three
end

-- === StanleyM3.Three.Residue ===
section
/-! The first differing coefficient among the corrected local
slopes, and reversal of the two branch lists. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

open scoped Classical

def newHead (P : Record q) (e σ : ℕ) (x : RTree) := (P.corrected e x).coeff σ

structure Change (P : Record q) (e σ : ℕ) : Prop where
  pos : 0 < σ
  high : σ+2 ≤ e
  before : ∀ x ∈ l+h, ∀ y ∈ l+h, Close σ (P.corrected e y) (P.corrected e x)
  varies : ¬Common (l+h) (newHead P e σ)

theorem Frame.change (H : Frame P e r z) : ∃ σ, Change P e σ := by
  have he : ∃ n, n < e-1 ∧ ¬Common (l+h) (newHead P e n) := by
    by_contra! hn
    apply H.next.label_varies H.trail H.room.outer
    intro x hx y hy
    by_contra hh
    exact H.next.contact_range H.trail H.room.outer hy hx
      (mt (H.next.label_iff H.trail H.room.outer hy hx).mpr hh)
      (Close.of_coeff fun i hi => hn i hi _ hx _ hy)
  let σ := Nat.find he
  obtain ⟨hσ,hv⟩ := Nat.find_spec he
  change σ < e-1 at hσ
  refine ⟨σ,?_,by omega,?_,hv⟩
  · by_contra! hz
    apply hv
    intro x hx y hy
    change newHead P e σ x = newHead P e σ y
    rw [newHead,newHead,Nat.eq_zero_of_le_zero hz,H.next.corrected_zero H.room.outer hx,
      H.next.corrected_zero H.room.outer hy]
  intro x hx y hy
  apply Close.of_coeff
  intro j hj
  have hu : Common (l+h) (newHead P e j) :=
    not_not.mp fun hh => Nat.find_min he hj ⟨by omega,hh⟩
  exact hu _ hy _ hx

theorem Change.jump (C : Change P e σ) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (he : newHead P e σ x ≠ newHead P e σ y) : NewJump P e x y σ := by
  refine ⟨hx,hy,C.pos,C.high,C.before _ hx _ hy,?_⟩
  rw [coeff_sub]
  exact sub_ne_zero.mpr he.symm

theorem Change.le (C : Change P e σ) (J : NewJump P e x y n) : σ ≤ n :=
  le_of_not_gt fun hi => J.hit (X_pow_dvd_iff.mp (C.before _ J.left _ J.right) _ hi)

def opposite (P : Record q) : Record q.swap :=
  ⟨P.b,P.d,P.raw,P.geo,P.lower,P.half,P.size,by rw [add_comm];exact P.cut,
    by rw [add_comm];exact P.vary,P.raw_pos,P.raw_le,P.geo_le,
    by rw [add_comm];exact P.raw_common,by rw [add_comm];exact P.geo_common,
    by rw [add_comm];exact P.raw_change,by rw [add_comm];exact P.geo_change⟩

theorem next_opposite (J : P.Next e) : (opposite P).Next e := by
  refine ⟨J.pos,J.bounded,J.inner,?_,?_⟩
  · rw [add_comm h l];exact J.before
  rw [add_comm h l];exact J.vary

theorem trail_opposite (tr : Trail q true P) : Trail q.swap true (opposite P) := by
  induction tr with
  | initial P h => exact .initial _ h
  | step old adj hs ih => exact .step ih (next_opposite adj) hs

theorem Frame.opposite (H : Frame P e r z) : Frame (Three.opposite P) e r z :=
  ⟨trail_opposite H.trail,fun _ hy _ hx => (H.disjoint _ hx _ hy).symm,
    next_opposite H.next,H.newSize,H.oldSize⟩

theorem Change.opposite (C : Change P e σ) : Change (Three.opposite P) e σ := by
  refine ⟨C.pos,C.high,?_,?_⟩
  · rw [add_comm h l]; exact C.before
  rw [add_comm h l]; exact C.varies

end StanleyM3.Three
end

-- === StanleyM3.Three.TwoOther ===
section
/-! In a nonconstant two-sided triple, one row differs from at least
two opposite rows. If the types match, either side can be used. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

variable {f : RTree → ℚ[X]}

def TwoOther (l h : Multiset RTree) (f : RTree → ℚ[X]) : Prop :=
  ∃ x ∈ l, ∃ y₁ y₂ y₃, h = y₁ ::ₘ y₂ ::ₘ y₃ ::ₘ 0 ∧ f x ≠ f y₁ ∧ f x ≠ f y₂

theorem triple_list (hh : h.card = 3) : ∃ b c d, h = b ::ₘ c ::ₘ d ::ₘ 0 := by
  obtain ⟨b,hb⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < h.card by omega)
  obtain ⟨t,ht⟩ := Multiset.exists_cons_of_mem hb
  rw [ht,Multiset.card_cons] at hh
  obtain ⟨c,d,hd⟩ := Multiset.card_eq_two.mp (show t.card = 2 by omega)
  exact ⟨b,c,d,by rw [ht,hd];rfl⟩

theorem no_two (hn : ¬TwoOther l h f) (hx : x ∈ l)
    {b c d : RTree} (ht : h = b ::ₘ c ::ₘ d ::ₘ 0) :
    (f x = f b ∨ f x = f c) ∧ (f x = f b ∨ f x = f d) ∧ (f x = f c ∨ f x = f d) := by
  refine ⟨?_,?_,?_⟩
  · by_contra! hv; exact hn ⟨x,hx,b,c,d,ht,hv⟩
  · by_contra! hv; exact hn ⟨x,hx,b,d,c,by rw [ht,Multiset.cons_swap d c],hv⟩
  by_contra! hv
  exact hn ⟨x,hx,c,d,b,by rw [ht,Multiset.cons_swap b c,Multiset.cons_swap b d],hv⟩

theorem no_two_common (hn : ¬TwoOther l h f) (hh : h.card = 3) : Common l f := by
  obtain ⟨b,c,d,ht⟩ := triple_list hh
  intro x hx y hy
  have := no_two hn hx ht
  have := no_two hn hy ht
  grind

theorem two_other (hl : l.card = 3) (hh : h.card = 3) (hv : ¬Common (l+h) f) :
    TwoOther l h f ∨ TwoOther h l f := by
  by_contra! hn
  obtain ⟨b,c,d,ht⟩ := triple_list hh
  have hb : b ∈ h := by simp [ht]
  have hc := no_two_common hn.2 hl
  have he (x) (hx : x ∈ l+h) : f x = f b := by
    rcases Multiset.mem_add.mp hx with hx|hx
    · rcases (no_two hn.1 hx ht).1 with he|he
      · exact he
      exact he.trans (hc _ (by simp [ht]) _ hb)
    exact hc _ hx _ hb
  exact hv fun x hx y hy => (he x hx).trans (he y hy).symm

theorem Frame.choose_matched (H : Frame P e r z) (C : Change P e σ)
    (he : l.map (P.new e) = h.map (P.new e)) : TwoOther l h (newHead P e σ) := by
  by_contra hn
  have hl := no_two_common hn q.lenR
  have hr (y) (hy : y ∈ l+h) : ∃ x ∈ l, newHead P e σ y = newHead P e σ x := by
    rcases Multiset.mem_add.mp hy with hy|hy
    · exact ⟨y,hy,rfl⟩
    obtain ⟨x,hx,he⟩ := Multiset.mem_map.mp
      (show P.new e y ∈ l.map (P.new e) by rw [he];exact Multiset.mem_map_of_mem _ hy)
    exact ⟨x,hx,by rw [newHead,newHead,H.same_type (by simp [hx]) (by simp [hy]) he.symm]⟩
  apply C.varies
  intro x hx y hy
  obtain ⟨b,hb,hh⟩ := hr x hx
  obtain ⟨d,hd,hg⟩ := hr y hy
  exact hh.trans ((hl _ hb _ hd).trans hg.symm)

end StanleyM3.Three
end

-- === StanleyM3.Three.TermProducts ===
section
/-! The coefficient of the three-factor product, including the
count of minimal contacts. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}


theorem read_neg (i : ℕ) (A : R) : read i (-A) = -read i A := by rw [read,map_neg,map_neg];rfl
theorem read2_neg (i j : ℕ) (A : R) : read2 i j (-A) = -read2 i j A := by
  rw [read2,map_neg,read_neg];rfl

structure OffProduct (a r z σ : ℕ) (G : R) : Prop where
  ne : clearMarks G ≠ 0
  old : ∀ i, z ≤ i → i ≤ a → read i G = 0
  edge : ∀ i, r ≤ i → i ≤ a → a = r+i+σ →
    read i G = 2*clearMarks G ∨ read i G = 3*clearMarks G

theorem off_product (hb : z+r > a) (hr : r < z)
    (hA : OffTerm a r σ A) (hB : OffTerm a r σ B) (hF : OffTerm a r t F)
    (ht : σ ≤ t) : OffProduct a r z σ (-(A*(B*F))) := by
  constructor
  · rw [map_neg,map_mul,map_mul]
    exact neg_ne_zero.mpr (mul_ne_zero hA.ne (mul_ne_zero hB.ne hF.ne))
  · intro i hi hi'
    rw [read_neg,read_mul,read_mul,hA.past i (by omega) hi' (by omega),
      hB.past i (by omega) hi' (by omega),hF.past i (by omega) hi' (by omega)]
    ring
  intro i hi hi' he
  rw [read_neg,read_mul,read_mul,hA.edge i hi hi' he,hB.edge i hi hi' he,
    map_neg,map_mul,map_mul,map_mul]
  rcases ht.eq_or_lt with rfl|ht
  · right;rw [hF.edge i hi hi' he];ring
  left;rw [hF.past i hi hi' (by omega)];ring

structure OnProduct (a r z σ : ℕ) (G : R) : Prop where
  constant : clearMarks G = 0
  ne : read z G ≠ 0
  old : ∀ i, z < i → i ≤ a → read i G = 0
  choices : ∀ i, r < i → i ≤ a → read i G = 0 ∨ read i G = read z G
  pair : ∀ i, r < i → i ≤ a → a < i+r+σ → read2 z i G = 0

theorem on_product (hb : z+r > a) (hr : r < z) (hz : z < a)
    (hA : OffTerm a r σ A) (hB : OffTerm a r σ B) (hF : OnTerm a r z F) :
    OnProduct a r z σ (-(A*(B*F))) := by
  have h (i : ℕ) : read i (-(A*(B*F))) = -(clearMarks A*(clearMarks B*read i F)) := by
    rw [read_neg,read_mul,read_mul,map_mul,hF.constant]
    ring
  constructor
  · rw [map_neg,map_mul,map_mul,hF.constant];ring
  · rw [h];exact neg_ne_zero.mpr (mul_ne_zero hA.ne (mul_ne_zero hB.ne hF.ne))
  · intro i hi hi';rw [h,hF.past i hi hi'];ring
  · intro i hi hi'
    rw [h,h]
    rcases hF.choices _ hi hi' with he|he
    · left;rw [he];ring
    right;rw [he]
  intro i hi hi' hv
  rw [read2_neg,read2_mul,read2_mul,map_mul,hF.constant,hA.past i hi.le hi' (by omega),
    hB.past i hi.le hi' (by omega),hA.past z hr.le hz.le (by omega),
    hB.past z hr.le hz.le (by omega),hF.pair i hi.le hi']
  ring

theorem array_three {y₁ y₂ y₃ : RTree} (ht : h = y₁ ::ₘ y₂ ::ₘ y₃ ::ₘ 0)
    (h₁ : HighCol.At (entries S y₁-entries S x) σ A)
    (h₂ : HighCol.At (entries S y₂-entries S x) σ B)
    (h₃ : HighCol.At (entries S y₃-entries S x) t F) :
    HighCol.At (array S h x) (t+2*σ) (A*(B*F)) := by
  rw [ht,array,HighCol.cross_cons,HighCol.cross_cons,HighCol.cross_cons,
    show HighCol.cross (entries S) 0 x = 1 by simp [HighCol.cross],mul_one,
    show t+2*σ = σ+(σ+t) by omega]
  exact h₁.mul (h₂.mul h₃)

end StanleyM3.Three
end

-- === StanleyM3.Three.Select ===
section
/-! Selecting the useful row. In a matched triple the unselected
opposite occurrence carries the matching type. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

open Finset
namespace Frame
variable (H : Frame P e r z)
include H

theorem off_row (C : Change P e σ)
    (hd : ∀ x ∈ l, ∀ y ∈ h, P.new e x ≠ P.new e y)
    (ho : TwoOther l h (newHead P e σ)) :
    ∃ x w G N, OffCase q r z (Icc r a) x w G N (clearMarks G) ∧
      OffProduct a r z σ G ∧ w+2 ≤ 2*σ+e := by
  obtain ⟨x,hx,y₁,y₂,y₃,ht,h₁,h₂⟩ := ho
  have hx' : x ∈ l+h := by simp [hx]
  have hy : y₃ ∈ h := by simp [ht]
  obtain ⟨n,J⟩ := H.jump hx' (by simp [hy]) (hd _ hx _ hy)
  obtain ⟨A,hA,hA'⟩ := H.off_term (C.jump hx' (by simp [ht]) h₁)
  obtain ⟨B,hB,hB'⟩ := H.off_term (C.jump hx' (by simp [ht]) h₂)
  obtain ⟨F,hF,hF'⟩ := H.off_term J
  let G := -(A*(B*F))
  have hG : OffProduct a r z σ G :=
    off_product H.band.high H.band.ordered hA hB hF (C.le J)
  have hR : Front q r z (Icc r a) x (n+2*σ) 3 G := by
    refine ⟨H.band,hx,by have := J.pos;omega,by decide,H.small,?_⟩
    rw [show -(p r^3*G) = p r*A*(p r*B*(p r*F)) by unfold G; ring]
    exact array_three ht hA' hB' hF'
  obtain ⟨N,hN⟩ := hR.strip
  refine ⟨x,n+2*σ,G,N,⟨hN,H.top,H.prev_lt,H.old_read hx',rfl,
    hG.old _ le_rfl H.prev_lt.le,hG.ne⟩,hG,?_⟩
  have := J.high
  omega

theorem matched_row (C : Change P e σ) (he : l.map (P.new e) = h.map (P.new e)) :
    ∃ x y n G N, x ∈ l ∧ y ∈ h ∧ P.new e y = P.new e x ∧ Touch P x y n ∧
      OnCase q r z (Icc r a) x (n+2*σ) G N (read z G) ∧ OnProduct a r z σ G ∧
      (∃ b d, h = b ::ₘ d ::ₘ y ::ₘ 0 ∧ NewJump P e x b σ ∧ NewJump P e x d σ) := by
  obtain ⟨x,hx,y₁,y₂,y,ht,h₁,h₂⟩ := H.choose_matched C he
  have hx' : x ∈ l+h := by simp [hx]
  have hy : y ∈ h := by simp [ht]
  have hs : P.new e y = P.new e x := by
    have hu : P.new e x ∈ h.map (P.new e) := he ▸ Multiset.mem_map_of_mem _ hx
    simp only [ht,Multiset.map_cons,Multiset.map_zero,Multiset.mem_cons,Multiset.notMem_zero,
      or_false] at hu
    rcases hu with hv|hv|hv
    · exact (h₁ (by rw [newHead,newHead,H.same_type (by simp [ht]) hx' hv])).elim
    · exact (h₂ (by rw [newHead,newHead,H.same_type (by simp [ht]) hx' hv])).elim
    exact hv.symm
  have h₁' := C.jump hx' (by simp [ht]) h₁
  have h₂' := C.jump hx' (by simp [ht]) h₂
  obtain ⟨n,J⟩ := cross_contact H.trail H.disjoint hx hy
  obtain ⟨A,hA,hA'⟩ := H.off_term h₁'
  obtain ⟨B,hB,hB'⟩ := H.off_term h₂'
  obtain ⟨F,hF,_,hF'⟩ := H.on_term J hs
  let G := -(A*(B*F))
  have hG : OnProduct a r z σ G :=
    on_product H.band.high H.band.ordered H.prev_lt hA hB hF
  have hR : Front q r z (Icc r a) x (n+2*σ) 2 G := by
    refine ⟨H.band,hx,by have := J.pos;omega,by decide,H.small,?_⟩
    rw [show -(p r^2*G) = p r*A*(p r*B*F) by unfold G;ring]
    exact array_three ht hA' hB' hF'
  obtain ⟨N,hN⟩ := hR.strip
  exact ⟨x,y,n,G,N,hx,hy,hs,J,⟨hN,H.top,H.prev_lt,H.old_read hx',hG.constant,rfl,
    hG.pair _ H.band.ordered H.prev_lt.le (by have := H.band.high;omega),hG.ne⟩,
    hG,y₁,y₂,ht,h₁',h₂'⟩

end Frame

end StanleyM3.Three
end

-- === StanleyM3.Three.PowerRows ===
section
/-! The first two power sums at the leading cost. Newton's identity
lets us read mixed moments directly from the two root columns. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

open HighCol (At)

theorem mark_tails (hh : ∀ x ∈ l, x.order = a) :
    mark a (forest l) = linProd tailQ (fun _ => 1) l := by
  induction l using Multiset.induction_on with
  | empty => simp [linProd]
  | cons x l ih =>
    rw [forest_cons,map_mul,marked_Q (hh _ (by simp)),lin_cons,map_one,mul_one,add_comm,
      ih (by intro x hx; exact hh _ (by simp [hx]))]

theorem core_sel (q : Alpha a 3 s c k l h u v) (hi : i ≤ 3) :
    coreCol a l h i = sel tailQ l (3-i) - sel tailQ h (3-i) := by
  rw [coreCol,M3.core,map_sub,mark_tails q.left,mark_tails q.right,coeff_sub,
    lin_sel _ _ (hi.trans_eq q.lenL.symm),lin_sel _ _ (hi.trans_eq q.lenR.symm),q.lenL,q.lenR]

theorem constant_bracket {K : Type} [AddCommGroup K] (q : Alpha a 3 s c k l h u v) (A : K) :
    bracket l h (fun _ => A) = 0 := by simp [bracket,q.lenL,q.lenR]

theorem linear_row (q : Alpha a 3 s c k l h u v) :
    bracket l h Q = coreCol a l h 2 := by
  rw [bracket_eq (g := fun x => tailQ x + p a)
    (fun x hx => by rw [tailQ,q.maximal _ hx,sub_add_cancel]),
    Disjoint.bracket_add,constant_bracket q,add_zero,core_sel q (by decide)]
  change _ = sel _ _ 1 - sel _ _ 1
  rw [sel_one,sel_one];rfl

def sumShift (a : ℕ) (l h : Multiset RTree) : R := (l.map tailQ).sum + (h.map tailQ).sum + 2*p a

theorem square_row (q : Alpha a 3 s c k l h u v) :
    bracket l h (fun x => x.Q^2) = coreCol a l h 2 * sumShift a l h - 2 * coreCol a l h 1 := by
  rw [bracket_eq (g := fun x => tailQ x^2 + (2*p a)*tailQ x + p a^2)
    (fun x hx => by rw [tailQ,q.maximal _ hx];ring),Disjoint.bracket_add,constant_bracket q, add_zero,Disjoint.bracket_add,bracket_mul,core_sel q (by decide),core_sel q (by decide)]
  simp only [show 3-2=1 by decide,show 3-1=2 by decide,sel_one,bracket,sumShift,mul_sub,
    sel_two]
  ring

namespace Stripped
variable (V : Stripped q r z S x w t G N)
include V

theorem core_low (i : ℕ) : X^w ∣ free S (coreCol a l h i) := by
  have he := remove_minor q.toPair (free_graded S) V.precision i
  refine X_pow_dvd_iff.mpr fun j hj => ?_
  rw [coreCol,← Front.main_direct q]
  exact X_pow_dvd_iff.mp he _ hj

theorem first_row : At (free S (bracket l h Q)) w (p r ^ t * N 2) := by
  rw [linear_row q]
  exact ⟨V.core_low 2,V.core 2⟩

theorem second_row :
    At (free S (bracket l h (fun x => x.Q^2))) w
      (p r ^ t * (N 2 * (free S (sumShift a l h)).coeff 0 - 2*N 1)) := by
  rw [square_row q,map_sub,map_mul,map_mul,map_ofNat]
  refine ⟨dvd_sub (dvd_mul_of_dvd_left (V.core_low 2) _) (dvd_mul_of_dvd_right (V.core_low 1) _),?_⟩
  rw [coeff_sub,edge _ _ (V.core_low 2),← map_ofNat C 2,coeff_C_mul,V.core 2,V.core 1]
  ring

end Stripped

end StanleyM3.Three
end

-- === StanleyM3.Three.MomentIdentities ===
section
/-! Ordered pderiv_zero derivatives of the square sum. The repeated-mark
cases have the same formula as the distinct-mark cases. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

open MvPolynomial (pderiv pderiv_mul)

def sqSum (l h : Multiset RTree) := bracket l h fun x => x.Q ^ 2
def sourceQ (x : RTree) := geom x.Q

theorem pd_bracket (l h : Multiset RTree) (f : RTree → R) (i : ℕ) :
    pderiv i (bracket l h f) = bracket l h (fun x => pderiv i (f x)) := by
  simp only [bracket,map_sub,map_multiset_sum,Multiset.map_map,Function.comp_def]

theorem first_pd (l h : Multiset RTree) (i : ℕ) :
    geom (pderiv i (bracket l h Q)) = bracket l h (deriv i) := by
  rw [pd_bracket,bracket_map];rfl

theorem square_zero (l h : Multiset RTree) :
    geom (sqSum l h) = bracket l h (fun x => sourceQ x * sourceQ x) := by
  rw [sqSum,bracket_map]
  exact bracket_eq fun _ _ => by rw [sq,map_mul];rfl

theorem square_single (l h : Multiset RTree) (i : ℕ) :
    geom (pderiv i (sqSum l h)) = 2*bracket l h (fun x => deriv i x * sourceQ x) := by
  rw [sqSum,pd_bracket,bracket_map,← bracket_mul]
  exact bracket_eq fun _ _ => by rw [sq,pderiv_mul,map_add,map_mul,map_mul,deriv,sourceQ];ring

theorem square_double (l h : Multiset RTree) (i j : ℕ) :
    geom (pderiv j (pderiv i (sqSum l h))) =
      2*(bracket l h (fun x => deriv i x * deriv j x) +
        bracket l h (fun x => Disjoint.mix i j x * sourceQ x)) := by
  rw [sqSum,pd_bracket,pd_bracket,bracket_map,← Disjoint.bracket_add,← bracket_mul]
  apply bracket_eq
  intro x _
  simp only [sq,pderiv_mul,map_add,map_mul,deriv,sourceQ,Disjoint.mix]
  ring

theorem triple_single (q : Alpha a 3 s c k l h u v)
    (ht : a < 3*r) (hr : 0 < r) :
    geom (pd r 3 (sqSum l h)) = 6 * bracket l h (fun x => Disjoint.mix r r x * deriv r x) := by
  change geom (pderiv r (pderiv r (pderiv r _))) = _
  rw [sqSum,pd_bracket,pd_bracket,pd_bracket,bracket_map,← bracket_mul]
  apply bracket_eq
  intro x hx
  have hh := cubic_zero (q.maximal _ hx) (i := r) (j := r) (by omega) hr
  simp only [sq,pderiv_mul,map_add,map_mul,hh,map_zero,deriv,Disjoint.mix]
  ring

theorem triple_mixed (q : Alpha a 3 s c k l h u v)
    (hi : i+z > a) (hj : j+z > a) (hz : z ≤ a) :
    geom (pderiv j (pderiv i (pderiv z (sqSum l h)))) =
      2*bracket l h (fun x => Disjoint.mix i j x * deriv z x) := by
  rw [sqSum,pd_bracket,pd_bracket,pd_bracket,bracket_map,← bracket_mul]
  apply bracket_eq
  intro x hx
  have hi' := quadratic_zero (q.maximal _ hx) (j := i) (by omega) hz
  have hj' := quadratic_zero (q.maximal _ hx) (j := j) (by omega) hz
  simp only [sq,pderiv_mul,map_add,map_mul,hi',hj',map_zero,deriv,Disjoint.mix]
  ring

end StanleyM3.Three
end

-- === StanleyM3.Three.MomentFaces ===
section
/-! Extract the first and second moments up to the cost cutoff.
The third derivative measures the moment of one quadratic and one
linear term. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

open MvPolynomial (pderiv)
open HighCol (At)

theorem face_zero (hs : ∀ i ∈ S, 1 < i) (hr : r ∈ S)
    (hF : At (free S F) w (p r^t*G)) (ht : 0 < t) : X^(w+1) ∣ geom F := by
  have he := low_geom hF.dvd hs
  apply X_pow_dvd_iff.mpr
  intro i hi
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|hi
  · rw [← clear_coeff hs,hF.coeff,map_mul,map_pow,clear_high (hs _ hr),zero_pow ht.ne',zero_mul]
  exact X_pow_dvd_iff.mp he _ hi

theorem face_single (hs : ∀ i ∈ S, 1 < i) (hr : r ∈ S) (hi : i ∈ S)
    (hF : At (free S F) w (p r^t*G)) (ht : 2 ≤ t) : X^(w+1) ∣ geom (pderiv i F) := by
  have he := low_geom (low_one hF.dvd hi (hs _ hi)) hs
  apply X_pow_dvd_iff.mpr
  intro j hj
  rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|hj
  · rw [← clear_coeff hs,← free_pd hi (hs _ hi),hF.coeff]
    change read i (p r^t * G) = 0
    have hz : read i (p r^t) = 0 := by
      rw [read,MvPolynomial.pderiv_pow,map_mul,map_mul,map_pow,clear_high (hs _ hr),
        zero_pow (by omega : t-1 ≠ 0)]
      ring
    rw [read_mul,hz,map_pow,clear_high (hs _ hr),zero_pow (by omega : t ≠ 0)]
    ring
  exact X_pow_dvd_iff.mp he _ hj

theorem face_double (hs : ∀ i ∈ S, 1 < i) (hr : r ∈ S) (hi : i ∈ S) (hj : j ∈ S)
    (hF : At (free S F) w (p r^2*G)) :
    X^w ∣ geom (pderiv j (pderiv i F)) ∧
      (geom (pderiv j (pderiv i F))).coeff w = (if i=r ∧ j=r then 2*clearMarks G else 0) := by
  refine ⟨low_geom (low_one (low_one hF.dvd hi (hs _ hi)) hj (hs _ hj)) hs,?_⟩
  rw [← clear_coeff hs,← free_pd hj (hs _ hj),← free_pd hi (hs _ hi),hF.coeff]
  change read2 j i (p r^2 * G) = _
  have hv : read2 j i (p r) = 0 := by
    by_cases h : i = r
    · simp [read2,read,p,h]
    rw [read2,read,show pderiv i (p r) = 0 from MvPolynomial.pderiv_X_of_ne (Ne.symm h),
      map_zero,map_zero]
  rw [read2_mul,read_sq,read_sq,sq,read2_mul,read_p,read_p,hv,clear_high (hs _ hr),
    map_mul,clear_high (hs _ hr)]
  split_ifs <;> first | ring1 | grind

theorem cancel_two {K : Type} [CommRing K] [IsDomain K] [CharZero K] {H : K[X]}
    (h : X^w ∣ 2*H) : X^w ∣ H := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  have he := X_pow_dvd_iff.mp h i hi
  rw [← map_ofNat Polynomial.C 2,coeff_C_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

def secondHead (a : ℕ) (l h : Multiset RTree) (S : Finset ℕ) (N : ℕ → R) :=
  N 2 * (free S (sumShift a l h)).coeff 0 - 2*N 1

theorem clear_second (hc : clearMarks (N 2) = 0) :
    clearMarks (secondHead a l h S N) = -(2*clearMarks (N 1)) := by
  rw [secondHead,map_sub,map_mul,hc,zero_mul,zero_sub,map_mul,map_ofNat]

theorem read_second (hc : clearMarks (N 2) = 0) (hz : pderiv z (N 2) = 0) :
    read z (secondHead a l h S N) = -(2*read z (N 1)) := by
  rw [secondHead,read,map_sub,map_sub,MvPolynomial.pderiv_mul,hz,zero_mul,zero_add,map_mul clearMarks,hc,zero_mul,
    zero_sub,two_mul,map_add,map_add,read,two_mul]

end StanleyM3.Three
end

-- === StanleyM3.Three.ForcedMoments ===
section
/-! Moment equations at orders strictly below the first product
order, together with the extra coefficients available at that order. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

open MvPolynomial (pderiv)
open HighCol (At)

theorem lift_dvd {K : Type} [CommRing K] {U : K[X]}
    (h : X^w ∣ U) (he : U.coeff w = 0) : X^(w+1) ∣ U := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|hi
  · exact he
  exact X_pow_dvd_iff.mp h _ hi

namespace Stripped
variable (V : Stripped q r z S x w t G N)
include V

theorem force_base : X^(w+1) ∣ bracket l h sourceQ := by
  have he := face_zero (fun _ => V.above) V.mem V.first_row (by have := V.power;omega)
  rw [bracket_map] at he
  exact he

theorem force_slope (hi : i ∈ S) : X^(w+1) ∣ bracket l h (deriv i) := by
  have he := face_single (fun _ => V.above) V.mem hi V.first_row V.power
  rwa [first_pd] at he

theorem force_square : X^(w+1) ∣ bracket l h (fun x => sourceQ x*sourceQ x) := by
  have he := face_zero (fun _ => V.above) V.mem V.second_row (by have := V.power;omega)
  rw [← square_zero]
  exact he

theorem force_single (hi : i ∈ S) :
    X^(w+1) ∣ bracket l h (fun x => deriv i x*sourceQ x) := by
  have he := face_single (fun _ => V.above) V.mem hi V.second_row V.power
  apply cancel_two
  rw [← square_single]
  exact he

end Stripped

namespace OnCase
variable (V : OnCase q r z S x w G N δ)
include V

theorem force_double (hi : i ∈ S) (hj : j ∈ S) :
    X^(w+1) ∣ bracket l h (fun x => deriv i x * deriv j x) +
      bracket l h (fun x => Disjoint.mix i j x * sourceQ x) := by
  have he := face_double (fun _ => V.above) V.mem hi hj V.second_row
  apply cancel_two
  rw [← square_double]
  refine lift_dvd he.1 ?_
  have hz : clearMarks (secondHead a l h S N) = 0 := by
    rw [clear_second (V.zeroth V.empty 2),V.zeroth V.empty 1,mul_zero,neg_zero]
  change (geom (pderiv j (pderiv i _))).coeff w = _
  exact he.2.trans (by change (if i=r ∧ j=r then 2*clearMarks (secondHead a l h S N) else 0) = 0
                       rw [hz,mul_zero,ite_self])

theorem force_old (hi : i ∈ S) : X^(w+1) ∣ bracket l h (fun x => deriv z x * deriv i x) := by
  have he := V.force_double V.prev hi
  have hv : bracket l h (fun x => Disjoint.mix z i x * sourceQ x) = 0 := by
    rw [bracket_eq (g := fun _ => 0) ?_,constant_bracket q]
    intro y hy
    rw [Disjoint.mix,quadratic_zero (q.maximal _ hy) (by
      have := V.high
      have := V.bounded _ hi
      omega) V.top,map_zero,zero_mul]
  rwa [hv,add_zero] at he

theorem force_three (hi : i ∈ S) (hj : j ∈ S) :
    X^w ∣ bracket l h (fun x => Disjoint.mix i j x * deriv z x) ∧
      (bracket l h (fun x => Disjoint.mix i j x * deriv z x)).coeff w =
        (if i=r ∧ j=r then -(2*read z (N 1)) else 0) := by
  have hz : At (free S (pderiv z (sqSum l h))) w
      (p r^2 * pderiv z (secondHead a l h S N)) := by
    refine ⟨low_one V.second_row.dvd V.prev (V.above V.prev),?_⟩
    rw [sqSum,← free_pd V.prev (V.above V.prev),V.second_row.coeff,pd_extra V.ordered.ne']
    rfl
  have he := face_double (fun _ => V.above) V.mem hi hj hz
  have := V.high
  have := V.bounded _ hi
  have := V.bounded _ hj
  rw [triple_mixed q (by omega) (by omega) V.top] at he
  refine ⟨cancel_two he.1,?_⟩
  apply mul_left_cancel₀ (by norm_num : (2 : ℚ[X]) ≠ 0)
  rw [← coeff_C_mul,map_ofNat,he.2]
  have hh := read_second (a:=a) (l:=l) (h:=h) (S:=S)
    (V.zeroth V.empty 2) (V.vanishing₂ V.prev)
  rw [read] at hh
  rw [hh,mul_ite,mul_zero]

end OnCase

end StanleyM3.Three
end

end
