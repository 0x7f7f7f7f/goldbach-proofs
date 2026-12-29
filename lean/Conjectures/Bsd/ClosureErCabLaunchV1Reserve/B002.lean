import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B001
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2

-- OAI.NumberTheory.RankCircuits.Torque.Probe.Diagonal
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Spectral.Shift
open Finset EC
open scoped Classical

variable {G L B K : Type*} [AddCommGroup G] (s : Shift G L B)

private def orbit : Setoid L where
  r i j := ∃ z, s.go z i = j
  iseqv := ⟨fun i => ⟨0,s.zero _⟩,
    by rintro _ _ ⟨z,rfl⟩; exact ⟨-z,s.undo ..⟩,
    by rintro _ _ _ ⟨z,rfl⟩ ⟨w,rfl⟩; exact ⟨w+z,s.add ..⟩⟩

private def root (i : L) := (Quotient.mk s.orbit i).out

private lemma reached (i : L) : ∃ z, s.go z (s.root i) = i :=
  Quotient.exact (Quotient.out_eq (Quotient.mk s.orbit i))

private def addr (i : L) := (s.reached i).choose

private lemma act (i : L) : s.go (s.addr i) (s.root i) = i :=
  (s.reached i).choose_spec

private lemma root_go (i : L) (z) : s.root (s.go z i) = s.root i :=
  congrArg Quotient.out ((Quotient.sound (s:=s.orbit) (a:=i) ⟨z,rfl⟩).symm)

private lemma fixed (i : L) : s.root (s.root i) = s.root i := by
  have h := s.root_go (s.root i) (s.addr i)
  rw [s.act] at h
  exact h.symm

variable [Field K] [DecidableEq L] (χ : Bichar G K)

private def rowFn (r : L) (p : G) (i : L) :=
  if r = s.root i then χ p (s.addr i) else 0

variable [Fintype G]

private def colFn (i r : L) (p : G) :=
  ∑ z, if i = s.go z r then χ z p else 0

private lemma col_go (i r : L) (p z : G) :
    s.colFn χ (s.go z i) r p = χ z p * s.colFn χ i r p := by
  unfold colFn
  rw [mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.addLeft z) _ _ (fun w => ?_)
  rw [Equiv.coe_addLeft,s.add,χ.add_left]
  simp only [s.eq z (s.go z i), s.undo]
  split <;> simp

private def active (q : L × G) :=
  s.root q.1 = q.1 ∧ s.colFn χ q.1 q.1 q.2 ≠ 0

private lemma col_origin {i r : L} {p} (h : s.colFn χ i r p ≠ 0) :
    s.color i = s.color r ∧ s.colFn χ r r p ≠ 0 := by
  obtain ⟨z,_,hz⟩ := exists_ne_zero_of_sum_ne_zero h
  split at hz
  · subst i
    exact ⟨s.inv ..,fun e => h (by rw [col_go,e,mul_zero])⟩
  · contradiction

private lemma inactive {r p} (h : ¬s.active χ (r,p)) (i j) :
    s.colFn χ i r p * s.rowFn χ r p j = 0 := by
  unfold rowFn
  split
  · subst r
    apply mul_eq_zero_of_left
    by_contra! u
    exact h ⟨s.fixed _,(s.col_origin χ u).2⟩
  · rw [mul_zero]

private abbrev Ix := {q // s.active χ q}
private def E (i : L) (q : s.Ix χ) := s.colFn χ i q.1.1 q.1.2
private def R (q : s.Ix χ) (i : L) := s.rowFn χ q.1.1 q.1.2 i

variable [Fintype L] {χ} (hp : χ.Perfect)
include hp

private lemma ER (i j : L) :
    ∑ q, s.E χ i q * s.R χ q j = if i = j then (Fintype.card G : K) else 0 := by
  calc
    _ = ∑ q : L × G, s.colFn χ i q.1 q.2 * s.rowFn χ q.1 q.2 j := by
      rw [← Fintype.sum_subtype_add_sum_subtype (s.active χ)]
      exact (add_eq_left.mpr (sum_eq_zero fun q _ => s.inactive χ q.2 ..)).symm
    _ = ∑ p, s.colFn χ i (s.root j) p * χ p (s.addr j) := by
      rw [Fintype.sum_prod_type, sum_comm]
      simp [rowFn]
    _ = _ := by
      simp only [colFn, sum_mul, ite_mul, zero_mul]
      rw [sum_comm]
      rw [sum_eq_single (s.addr j)]
      · rw [s.act]
        split <;> simp [hp.orthogonal]
      · intro z _ h
        split <;> simp [hp.orthogonal,h]
      · simp

omit [Fintype L] in
private lemma row_value {r p} (h : s.active χ (r,p)) (r' : L) (f : s.root r' = r') (z : G) :
    s.rowFn χ r p (s.go z r') = if r = r' then χ p z else 0 := by
  rw [rowFn,s.root_go,f]
  split
  · subst r'
    have t := s.act (s.go z r)
    rw [s.root_go,f] at t
    have d := s.col_go χ r r p (s.addr (s.go z r))
    rw [t,s.col_go] at d
    rw [hp.swap p z,hp.swap p (s.addr _),mul_right_cancel₀ h.2 d]
  · rfl

private lemma RE (q q' : s.Ix χ) :
    ∑ i, s.R χ q i * s.E χ i q' = if q = q' then (Fintype.card G : K) else 0 := by
  rcases q with ⟨⟨r,p⟩,h⟩
  rcases q' with ⟨⟨r',p'⟩,h'⟩
  simp only [R,E,colFn,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  have f : s.root r' = r' := h'.1
  simp [s.row_value hp h r' f,hp.orthogonal,ite_and]

variable [CharZero K]

private lemma card_eq : Fintype.card L = Fintype.card (s.Ix χ) := by
  have t : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  apply Nat.cast_injective (R:=K)
  apply mul_right_cancel₀ t
  calc
    _ = ∑ i : L, ∑ q, s.E χ i q * s.R χ q i := by simp [s.ER hp]
    _ = ∑ q, ∑ i : L, s.R χ q i * s.E χ i q := by rw [sum_comm]; simp [mul_comm]
    _ = _ := by simp [s.RE hp]

private lemma mult (u : B × G → K) (i : L) (q : s.Ix χ) :
    ∑ j, s.mat χ u i j * s.E χ j q =
      s.E χ i q * u (s.color q.1.1,q.1.2) := by
  rcases q with ⟨⟨r,p⟩,_⟩
  change ∑ j, s.mat χ u i j * s.colFn χ j r p = s.colFn χ i r p * u (s.color r,p)
  rw [s.vec χ u (fun j => s.colFn χ j r p)]
  have w z : χ (-z) p = χ p z := by rw [χ.neg_left, hp.swap p z]
  simp only [s.col_go, w, ← mul_assoc, ← sum_mul]
  rw [kern_inv hp]
  by_cases h : s.colFn χ i r p = 0
  · rw [h,mul_zero,zero_mul]
  · rw [(s.col_origin χ h).1,mul_comm]

theorem diagonalize :
    ∃ d : L → B × G, ∃ M N : Matrix L L K,
      (∀ u, s.mat χ u * M = M * Matrix.diagonal (u ∘ d)) ∧
      M * N = (Fintype.card G : K) • (1 : Matrix L L K) ∧
      N * M = (Fintype.card G : K) • (1 : Matrix L L K) ∧
      ∀ v : AbsoluteValue K ℝ, IsNonarchimedean v →
        ∀ i j, v (M i j) ≤ 1 ∧ v (N i j) ≤ 1 := by
  let e := Fintype.equivOfCardEq (s.card_eq hp)
  refine ⟨fun i => (s.color (e i).1.1,(e i).1.2),
    .of (fun i j => s.E χ i (e j)), .of (fun i j => s.R χ (e i) j), ?_, ?_, ?_, ?_⟩
  · intro u
    ext i j
    rw [Matrix.mul_diagonal]
    exact s.mult hp u i (e j)
  · ext i j
    rw [Matrix.mul_apply]
    have h := e.sum_comp (fun q => s.E χ i q * s.R χ q j)
    simp only [Matrix.of_apply,h, s.ER hp]
    simp [Matrix.one_apply]
  · ext i j
    simp [Matrix.mul_apply, s.RE hp, Matrix.one_apply]
  · intro v hv i j
    constructor
    · unfold Matrix.of E colFn
      change v (∑ z, _) ≤ _
      refine (hv.apply_sum_le_sup univ_nonempty).trans (sup'_le _ _ fun z _ => ?_)
      split <;> simp [abs_chi]
    · rw [Matrix.of_apply, R, rowFn]
      split <;> simp [abs_chi]

end OAI.NumberTheory.RankCircuits.Spectral.Shift
end

-- OAI.NumberTheory.EllipticRank.ANG.Slice
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind Set
variable {ι : Type} [Fintype ι]

structure Split (k : Sector ι) (f : Face ι) where
  l : Sector ι
  r : Sector ι
  ne : f ≠ 0
  left : (l : Set (Slope ι)) = k.carrier ∩ side f
  right : (r : Set (Slope ι)) = k.carrier ∩ side (-f)

inductive Slice (k : Sector ι) (f : Face ι) where
  | all (h : k.carrier ⊆ side f)
  | none (ne : f ≠ 0) (h : k.carrier ⊆ side (-f))
  | split (s : Split k f)

variable {k : Sector ι} {f : Face ι}

lemma mem_side_neg (s : Slope ι) : s ∈ side (-f) ↔ 0 ≤ f (dir s) := by simp [side]

lemma reg (k : Sector ι) : closure (interior k.carrier) = k.carrier := by
  exact (k.convex.closure_interior_eq_closure_of_nonempty_interior k.solid).trans
    k.compact.isClosed.closure_eq

lemma thick (h : ¬ k.carrier ⊆ side (-f)) :
    ∃ l : Sector ι, l.carrier = k.carrier ∩ side f := by
  refine ⟨⟨_,k.poly.inter (.side f), k.compact.inter_right (Poly.side f).isClosed, ?_⟩, rfl⟩
  have : ¬ interior k.carrier ⊆ side (-f) :=
    fun s => h (reg k ▸ closure_minimal s (Poly.side _).isClosed)
  obtain ⟨x,m,j⟩ := not_subset.mp this
  rw [interior_inter]
  exact ⟨x,m, interior_maximal (t := {z | f (dir z) < 0})
    (by simp +contextual [side]; exact fun _ h => le_of_lt h)
    (isOpen_lt (show Continuous (fun z => f (dir z)) from f.continuous.comp continuous_dir) continuous_const)
    (not_le.mp (mt (mem_side_neg _).mpr j))⟩

instance (k : Sector ι) (f : Face ι) : Nonempty (Slice k f) := by
  by_cases h : k.carrier ⊆ side f
  · exact ⟨.all h⟩
  have ne : f ≠ 0 := by
    rintro rfl
    exact h fun _ _ => by simp [side]
  by_cases j : k.carrier ⊆ side (-f)
  · exact ⟨.none ne j⟩
  obtain ⟨l,hl⟩ := thick j
  obtain ⟨r,hr⟩ := thick (k := k) (f := -f) (by simpa)
  exact ⟨.split ⟨l,r,ne,hl,hr⟩⟩

def slice (k : Sector ι) (f : Face ι) : Slice k f := Classical.ofNonempty

namespace Split
variable (s : Split k f)

lemma l_le : s.l ≤ k := fun _ h => (s.left.subset h).1
lemma r_le : s.r ≤ k := fun _ h => (s.right.subset h).1
lemma low : s.l.carrier ⊆ side f := fun _ h => (s.left.subset h).2
lemma high : s.r.carrier ⊆ side (-f) := fun _ h => (s.right.subset h).2

end Split
end OAI.NumberTheory.EllipticRank.ANG
end
end

-- OAI.NumberTheory.EllipticRank.Apex.Burke.Badge
section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Burke
namespace Route

variable {l m n : ℕ}
variable (r : Route l m n)

abbrev Node := {i : Fin l // ∃ k, r.y i k}

def row (i : r.Node) : Fin m := i.property.choose

theorem row_mem (i : r.Node) : r.y i (r.row i) := i.property.choose_spec

theorem row_eq (i : r.Node) (k : Fin m) : r.y i k ↔ r.row i = k := by
  constructor
  · intro h
    rcases le_total k (r.row i) with le|le
    · exact (r.ychain (r.row_mem i) h le_rfl le).2
    · exact (r.ychain h (r.row_mem i) le_rfl le).2.symm
  · rintro rfl
    apply row_mem

def Mark (i : r.Node) := ∃ j, r.x i j

variable {r}

def lane {i : r.Node} (h : r.Mark i) : Fin n := h.choose

theorem lane_mem {i : r.Node} (h : r.Mark i) : r.x i (lane h) := h.choose_spec

theorem lane_eq {i : r.Node} (h : r.Mark i) (j : Fin n) : r.x i j ↔ lane h = j := by
  constructor
  · intro hj
    rcases le_total (lane h) j with le|le
    · exact (r.xchain (lane_mem h) hj le_rfl le).2
    · exact (r.xchain hj (lane_mem h) le_rfl le).2.symm
  · rintro rfl
    apply lane_mem

def base (l : ℕ) : ℤ := 2*((l:ℤ)^2+1)

private theorem priority_aux (cost : r.Node → Fin l → ℤ)
    (f : r.Node → Fin l) (inj : Function.Injective f)
    (wt : r.Node → ℕ)
    (lin : ∀ i, f i ≠ i → ∀ j, cost i j = base l ^ wt i * j.val)
    (strict : ∀ i j, f i ≠ i → f j ≠ j → i.val < j.val → wt j < wt i)
    (ne : f ≠ Subtype.val) :
    ∑ i, cost i i < ∑ i, cost i (f i) := by
  have bad : (Finset.univ.filter fun i => f i ≠ i).Nonempty := by
    obtain ⟨i,h⟩ := Function.ne_iff.mp ne
    exact ⟨i, by simp [h]⟩
  obtain ⟨a,ha,first⟩ := Finset.exists_min_image _ Subtype.val bad
  simp only [Finset.mem_filter, Finset.mem_univ,true_and] at ha first
  have gt : a.val < f a := by
    by_contra! le
    let b : r.Node := ⟨f a,r.closed (r.row_mem a) le⟩
    have e : f b = f a := by
      by_contra h; exact ha (le.antisymm (first b h))
    exact ha (congrArg Subtype.val (inj e))
  have bp : 1 ≤ base l := by unfold base; nlinarith
  have wp : ∀ k : ℕ, 0 < base l ^ k := fun k => pow_pos (by omega) k
  let w := base l ^ wt a
  have pos : 0 < w := wp _
  have test (i : r.Node) :
      (if i = a then base l * w else 0) ≤
        w * l + base l * (cost i (f i) - cost i i) := by
    have bn : 0 ≤ base l := by omega
    split
    · subst i
      have le : w ≤ cost a (f a) - cost a a := by
        rw [lin a ha,lin a ha, ←mul_sub]
        exact le_mul_of_one_le_right pos.le (by omega)
      exact (mul_le_mul_of_nonneg_left le bn).trans
        (le_add_of_nonneg_left (by positivity))
    · rename_i h
      by_cases eq : f i = i
      · rw [eq,sub_self,mul_zero,add_zero]; positivity
      rw [lin i eq,lin i eq]
      have small : base l * base l ^ wt i ≤ w := by
        rw [←pow_succ']
        apply pow_le_pow_right₀ bp
        exact strict _ _ ha eq ((first i eq).lt_of_ne (fun e => h (Subtype.ext e.symm)))
      rw [←mul_sub,←mul_assoc, ←neg_le_iff_add_nonneg, neg_mul_eq_mul_neg,neg_sub]
      exact le_trans (mul_le_mul_of_nonneg_left
        (show ((i.val.val:ℤ)-(f i).val) ≤ (l:ℤ) from by omega)
        (mul_nonneg bn (wp _).le)) (mul_le_mul_of_nonneg_right small (by positivity))
  have q := Finset.sum_le_sum (s := Finset.univ) (fun i _ => test i)
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ←Finset.mul_sum, Finset.sum_sub_distrib] at q
  have count : Fintype.card r.Node ≤ l := by
    simpa using Fintype.card_le_of_injective
      (Subtype.val : r.Node → Fin l) Subtype.val_injective
  have area : (Fintype.card r.Node:ℤ) * l < base l := by
    unfold base; norm_cast; nlinarith
  by_contra! le
  nlinarith [mul_lt_mul_of_pos_right area pos]

def cx (i : Fin l) (j : Fin n) : ℤ := base l ^ j.val * i.val
def cy (k : Fin m) (i : Fin l) : ℤ := base l ^ (m-k.val) * i.val

variable (r)

def cx' (i : r.Node) (a : Fin l) :=
  if h : r.Mark i then cx a (lane h) else 0

def charge (f : r.Node → Fin l) (p : Equiv.Perm r.Node) :=
  ∑ i, (r.cx' i (f i) + cy (r.row (p i)) (f i))

theorem priority (f : r.Node → Fin l) (p : Equiv.Perm r.Node)
    (inj : Function.Injective f)
    (rule : ∀ i, ¬ r.Mark i → f i = i)
    (low : r.charge f p ≤ r.charge Subtype.val 1) :
    f = Subtype.val ∧ p = 1 := by
  have x (ne : f ≠ Subtype.val) :
      ∑ i, r.cx' i i < ∑ i, r.cx' i (f i) := by
    have mark i (ne : f i ≠ i) : r.Mark i :=
      of_not_not fun h => ne (rule i h)
    refine priority_aux _ f inj
      (fun i => if h : r.Mark i then (lane h).val else 0)
      (fun i h _ => by rw [cx',dite_eq_left (mark i h),dite_eq_left (mark i h)]; rfl) ?_ ne
    intro i j hi hj lt
    rw [dite_eq_left (mark i hi),dite_eq_left (mark j hj)]
    exact Fin.val_fin_lt.mpr (lt_of_not_ge fun le =>
      lt.ne (r.xchain (lane_mem (mark i hi)) (lane_mem (mark j hj)) lt.le le).1)
  have y (ne : f ∘ p.symm ≠ Subtype.val) :
      ∑ i, cy (r.row i) i.val < ∑ i, cy (r.row i) ((f ∘ p.symm) i) := by
    refine priority_aux (fun i => cy (r.row i)) _ (inj.comp p.symm.injective)
      (fun i => m-(r.row i).val) (fun _ _ _ => rfl) ?_ ne
    intro i j _ _ lt
    have : r.row i < r.row j := lt_of_not_ge fun le =>
      lt.ne (r.ychain (r.row_mem i) (r.row_mem j) lt.le le).1
    omega
  have reindex : (∑ i, cy (r.row (p i)) (f i)) =
      ∑ i, cy (r.row i) ((f ∘ p.symm) i) := by
    conv => rhs; rw [←Equiv.sum_comp p]
    simp
  simp only [charge, Finset.sum_add_distrib, Equiv.Perm.one_apply,reindex] at low
  by_cases hp : f ∘ p.symm = Subtype.val
  · rw [hp,add_le_add_iff_right] at low
    have hf : f = Subtype.val := by_contra fun ne => (x ne).not_ge low
    rw [hf] at hp
    refine ⟨hf,Equiv.ext fun i => Subtype.ext ?_⟩
    simpa using (congrFun hp (p i)).symm
  · have ylt := y hp
    by_cases hf : f = Subtype.val
    · subst f; omega
    · have := x hf; omega

end Route
end Burke
end OAI.NumberTheory.EllipticRank.Apex
end
end

-- OAI.NumberTheory.EllipticRank.Apex.Burke.Geom
section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Burke
open Die

def ratio (a : ℝ) : ℝ := max a 0 / (max a 0 + 1)

theorem ratio_nonneg (a : ℝ) : 0 ≤ ratio a :=
  div_nonneg (le_max_right _ _) (add_nonneg (le_max_right _ _) zero_le_one)

theorem ratio_lt (a : ℝ) : |ratio a| < 1 := by
  rw [abs_of_nonneg (ratio_nonneg a),ratio]
  have h : 0 ≤ max a 0 := le_max_right _ _
  exact (div_lt_one (by linarith)).mpr (by linarith)

def geom (a : ℝ) : Die ℕ where
  w n := (1-ratio a) * ratio a ^ n
  nn n := mul_nonneg (sub_nonneg.mpr (abs_lt.mp (ratio_lt a)).2.le) (pow_nonneg (ratio_nonneg a) _)
  total := by
    have h := (hasSum_geometric_of_abs_lt_one (ratio_lt a)).mul_left (1-ratio a)
    rwa [mul_inv_cancel₀ (sub_pos.mpr (abs_lt.mp (ratio_lt a)).2).ne'] at h

variable {a : ℝ}

theorem geom_first (ha : 0 ≤ a) : (geom a).Mean (fun n => n) a := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖ratio a‖ < 1 by simpa using ratio_lt a)).mul_left (1-ratio a)
  simp only [Mean,geom]
  convert! h using 1
  · ext; ring
  · rw [show 1-ratio a = 1/(a+1) by
            rw [ratio, max_eq_left ha]
            field_simp <;> ring, ratio, max_eq_left ha]
    field_simp <;> ring

theorem geom_second (ha : 0 ≤ a) : (geom a).Mean (fun n => ((n:ℝ)-a)^2) (a*(a+1)) := by
  have h := hasSum_choose_mul_geometric_of_norm_lt_one 2
    (show ‖ratio a‖ < 1 by simpa using ratio_lt a)
  have k : (geom a).Mean (fun n => ((n:ℝ)+2)*(n+1)) (2*(a+1)^2) := by
    simp only [Mean,geom]
    convert! h.mul_left (2*(1-ratio a)) using 1
    · ext n
      have eq : (n+2).choose 2 * 2 = (n+2)*(n+1) := by
        simpa [mul_comm] using (Nat.add_one_mul_choose_eq (n+1) 1).symm
      rw [← show (((n+2).choose 2:ℕ):ℝ)*2 = ((n:ℝ)+2)*(n+1) by exact_mod_cast eq]
      ring
    · rw [show 1-ratio a = 1/(a+1) by rw [ratio, max_eq_left ha]; field_simp <;> ring]
      norm_num
      field_simp
  convert! (k.sub ((geom_first ha).scale (3+2*a))).add (mean_const _ (a^2-2)) using 1
  · ext; ring
  · ring

variable {I J : Type} [Fintype I] [Fintype J] {A : I → ℝ}

def iid (A : I → ℝ) := Die.pi (geom ∘ A)

theorem iid_first (h : ∀ i, 0 ≤ A i) (s : J → I) :
    (iid A).Mean (fun z => ∑ j, (z (s j):ℝ)) (∑ j, A (s j)) :=
  Mean.sum fun _ => at_mean (p := geom ∘ A) _ (geom_first (h _))

theorem iid_second (h : ∀ i, 0 ≤ A i) {s : J → I} (inj : Function.Injective s) :
    (iid A).Mean (fun z => ((∑ j, (z (s j):ℝ)) - ∑ j, A (s j))^2)
      (∑ j, A (s j) * (A (s j)+1)) := by
  have zero (i : I) : (geom (A i)).Mean (fun n => (n:ℝ) - A i) 0 := by
    simpa using (geom_first (h i)).sub (mean_const _ (A i))
  have step (j k : J) : (iid A).Mean
      (fun z => ((z (s j):ℝ)-A (s j))*((z (s k):ℝ)-A (s k)))
      (if j=k then A (s j)*(A (s j)+1) else 0) := by
    split
    · subst k
      simpa only [pow_two,iid] using at_mean (p := geom ∘ A) _ (geom_second (h (s j)))
    · simpa [iid] using at2_mean (p := geom ∘ A) (inj.ne ‹_›) (zero (s j)) (zero (s k))
  simp only [←Finset.sum_sub_distrib, pow_two, Finset.sum_mul_sum]
  simpa using Mean.sum fun j => Mean.sum (step j)

theorem geom_tail (a : ℝ) (k : ℕ) :
    (geom a).Mean (fun n => if k ≤ n then 1 else 0) (ratio a ^ k) := by
  unfold Mean
  rw [←hasSum_nat_add_iff' k]
  have e : ∑ n ∈ Finset.range k,
      (geom a).w n * (if k ≤ n then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun n hn => by simp [(Finset.mem_range.mp hn).not_ge]
  rw [e]
  simpa [geom, pow_add, ←mul_assoc] using (geom a).total.mul_right (ratio a ^ k)

end Burke
end OAI.NumberTheory.EllipticRank.Apex
end
end

-- OAI.NumberTheory.EllipticRank.Apex.Burke.Paint
section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Burke
open Finset

variable {l m n : ℕ} {x : Fin l → Fin n → ℕ} {y : Fin l → Fin m → ℕ}

structure Colors (x : Fin l → Fin n → ℕ) (y : Fin l → Fin m → ℕ) where
  before : Fin (m+1) → Fin (l+1) → ℤ
  after : Fin (n+1) → Fin (l+1) → ℤ
  mid i : before (Fin.last m) i = after 0 i
  origin : before 0 0 = 0
  bDown k : Antitone (before k)
  aDown j : Antitone (after j)
  bNext i : Monotone (fun k => before k i)
  aNext i : Antitone (fun j => after j i)
  bStep (i : Fin l) (k : Fin m) :
    before k.succ i.succ =
      min (before k.castSucc i.castSucc) (before k.castSucc i.succ + y i k)
  aStep (i : Fin l) (j : Fin n) :
    after j.succ i.succ =
      min (after j.succ i.castSucc) (after j.castSucc i.succ) - x i j

namespace Colors

variable (c : Colors x y)

def top := c.after 0 0
def bot := c.after (Fin.last n) (Fin.last l)

def mark (i : Fin l) (j : Fin n) (u : ℤ) :=
  c.after j.succ i.succ < u ∧ u ≤ c.after j.succ i.succ + x i j

def node (i : Fin l) (k : Fin m) (u : ℤ) :=
  c.before k.castSucc i.succ < u ∧ u ≤ c.before k.succ i.succ
variable {i i' : Fin l} {j j' : Fin n} {k k' : Fin m} {u : ℤ}

theorem mark_row (h : c.mark i j u) : u ≤ c.after j.castSucc i.succ := by
  have := c.aStep i j; exact h.2.trans (by omega)

theorem mark_col (h : c.mark i j u) : u ≤ c.after j.succ i.castSucc := by
  have := c.aStep i j; exact h.2.trans (by omega)

theorem xchain (h : c.mark i j u) (h' : c.mark i' j' u)
    (ir : i ≤ i') (jr : j ≤ j') : i=i' ∧ j=j' := by
  constructor
  · refine ir.eq_or_lt.resolve_right fun hi => h.1.not_ge ((c.mark_col h').trans ?_)
    exact (c.aDown _ (show i.succ ≤ i'.castSucc from hi)).trans
      (c.aNext _ (Nat.succ_le_succ jr))
  · refine jr.eq_or_lt.resolve_right fun hj => h.1.not_ge ((c.mark_row h').trans ?_)
    exact (c.aDown _ (show i.succ ≤ i'.succ from Nat.succ_le_succ ir)).trans
      (c.aNext _ hj)

theorem ychain (h : c.node i k u) (h' : c.node i' k' u)
    (ir : i ≤ i') (kr : k' ≤ k) : i=i' ∧ k=k' := by
  have e : k' = k := by
    refine kr.eq_or_lt.resolve_right fun hk => h.1.not_ge (h'.2.trans ?_)
    exact (c.bDown _ (show i.succ ≤ i'.succ from Nat.succ_le_succ ir)).trans
      (c.bNext _ hk)
  subst k'
  refine ⟨ir.eq_or_lt.resolve_right (fun hi => h.1.not_ge (h'.2.trans ?_)),rfl⟩
  rw [c.bStep]
  exact (min_le_left ..).trans (c.bDown _ hi)

theorem hit (hs : 0 < u) {a} (h : u ≤ c.before a i.succ) :
    ∃ k, c.node i k u := by
  induction a using Fin.induction with
  | zero =>
    rw [←c.origin] at hs
    exact absurd (h.trans (c.bDown _ (Fin.zero_le _))) hs.not_ge
  | succ k ih =>
    rcases lt_or_ge (c.before k.castSucc i.succ) u with hu|hu
    · exact ⟨k,hu,h⟩
    · exact ih hu

def route (hs : 0 < u) : Route l m n where
  x i j := c.mark i j u
  y i k := c.node i k u
  xchain := c.xchain
  ychain := c.ychain
  closed h le := c.hit hs (h.2.trans (c.bDown _ (Nat.succ_le_succ le)))
  link h := c.hit hs (a := Fin.last m) (by
    rw [c.mid]; exact (c.mark_row h).trans (c.aNext _ (Fin.zero_le _)))

def count (u : ℤ) : ℕ := ∑ i, ∑ j, if c.mark i j u then 1 else 0

theorem win_count (s : Finset ℤ) (hs : ∀ u ∈ s, 0 < u) :
    ∑ u ∈ s, c.count u ≤ bonus x y := by
  refine Packs.wins ⟨↥s,inferInstance,fun u => c.route (hs u u.2),?_,?_,?_⟩
  · intro i j
    rw [sum_boole, Nat.cast_id]
    refine (card_le_card_of_injOn Subtype.val (t :=
      Ioc (c.after j.succ i.succ) (c.after j.succ i.succ + x i j))
      (fun _ h => by have hu := (mem_filter.mp h).2; exact mem_Ioc.mpr hu)
      Subtype.val_injective.injOn).trans ?_
    simp
  · intro i k
    rw [sum_boole, Nat.cast_id]
    refine (card_le_card_of_injOn Subtype.val (t :=
      Ioc (c.before k.castSucc i.succ) (c.before k.succ i.succ))
      (fun _ h => by have hu := (mem_filter.mp h).2; exact mem_Ioc.mpr hu)
      Subtype.val_injective.injOn).trans ?_
    rw [Int.card_Ioc, c.bStep]
    omega
  · rw [←sum_attach]
    refine sum_congr (by simp) ?_
    intro u _
    unfold count Route.marks route
    congr!

theorem count_le (u) : c.count u ≤ n := by
  unfold count; rw [sum_comm]
  calc
    _ ≤ ∑ _ : Fin n, 1 := by
      refine sum_le_sum fun j _ => ?_
      rw [sum_boole,Nat.cast_id,card_le_one]
      intro i hi r hr
      rcases le_total i r with h|h
      · exact (c.xchain (mem_filter.mp hi).2 (mem_filter.mp hr).2 h le_rfl).1
      · exact (c.xchain (mem_filter.mp hr).2 (mem_filter.mp hi).2 h le_rfl).1.symm
    _ = _ := by simp

theorem tally : ∑ u ∈ Ioc c.bot c.top, c.count u = ∑ i, ∑ j, x i j := by
  unfold count
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have e : {u ∈ Ioc c.bot c.top | c.mark i j u} =
      Ioc (c.after j.succ i.succ) (c.after j.succ i.succ + x i j) := by
    ext u
    rw [mem_filter,mem_Ioc,mem_Ioc]
    change (_ ∧ c.mark i j u) ↔ c.mark i j u
    refine and_iff_right_of_imp (fun h => ⟨lt_of_le_of_lt ?_ h.1,
      (c.mark_row h).trans ?_⟩)
    · exact (c.aNext _ (Fin.le_last _)).trans (c.aDown _ (Fin.le_last _))
    · exact (c.aNext _ (Fin.zero_le _)).trans (c.aDown _ (Fin.zero_le _))
  rw [sum_boole,e]
  simp

theorem earned : ∑ i, ∑ j, x i j ≤ bonus x y + (-c.bot).toNat * n := by
  rw [←c.tally,←sum_filter_add_sum_filter_not _ (0 < ·)]
  refine add_le_add (c.win_count _ (by simp)) ?_
  calc
    _ ≤ ∑ _ ∈ Ioc c.bot 0, n := by
      refine (sum_le_sum (fun _ _ => c.count_le _)).trans ?_
      gcongr
      intro u hu; simp at hu ⊢; omega
    _ = _ := by simp

end Colors
end Burke
end OAI.NumberTheory.EllipticRank.Apex
end
end

-- OAI.NumberTheory.EllipticRank.Apex.Twist
section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open MvPolynomial Finset

variable {K I σ : Type} [Fintype I]

namespace Reg

def grade : ((I × σ) →₀ ℕ) →+ (σ → ℕ) where
  toFun a s := ∑ i, a (i,s)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [sum_add_distrib]

lemma grade_unit {s : σ} (i j : I) :
    grade (Finsupp.single (i,s) 1) = grade (Finsupp.single (j,s) 1) := by
  ext t
  by_cases e : s = t <;> simp [grade, Finsupp.single_apply, e]

variable {D : σ → ℕ} [Fintype σ]

@[simp] lemma grade_expo (m : Reg I D) : grade m.expo = D := by
  ext s; simpa [grade] using (m s).total

lemma range_expo {a : (I × σ) →₀ ℕ} (h : grade a = D) :
    ∃ m : Reg I D, m.expo = a := by
  refine ⟨fun s => ⟨fun i => a (i,s), congrFun h s⟩, ?_⟩
  ext ⟨i, s⟩; rw [expo_apply]

variable [CommSemiring K]

def mon (m : Reg I D) : MvPolynomial (I × σ) K :=
  monomial m.expo 1

lemma coeff_mon (m n : Reg I D) :
    (m.mon (K := K)).coeff n.expo = if n = m then 1 else 0 := by
  by_cases h : n = m
  · simp [mon, coeff_monomial, h]
  simp [mon, coeff_monomial, expo_inj.eq_iff, h, Ne.symm h]

lemma mon_prod (m : Reg I D) :
    m.mon (K := K) = ∏ s, ∏ i, X (i,s) ^ (m s i) := by
  rw [mon, monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_prod_type, prod_comm]
  simp

lemma mon_pure (o : I) :
    (pure D o).mon (K := K) = ∏ s, X (o,s) ^ (D s) := by
  rw [mon_prod]
  refine prod_congr rfl fun s _ => ?_
  rw [prod_eq_single_of_mem o (mem_univ _) (fun i _ h => by
    rw [pure, Parts.whole_ne (Ne.symm h), pow_zero]), pure, Parts.whole_self]

end Reg

lemma exp_induction {P : (σ →₀ ℕ) → Prop} (a)
    (zero : P 0) (step : ∀ a i, P a → P (a + Finsupp.single i 1)) : P a := by
  induction a using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i n a _ h ih =>
    clear h
    induction n with
    | zero => simpa
    | succ n h =>
      rw [Finsupp.single_add, ← add_assoc]
      exact step _ _ h

structure Tilt (I : Type) where
  o : I
  pos : Bool

namespace Tilt

variable (t : Tilt I) [Field K]

def rule (i : I) (s : σ) : (MvPolynomial (I × σ) K) :=
  if t.pos then
    if i = t.o then ∑ j, X (j,s) else -X (i,s)
  else
    if i = t.o then X (t.o,s) else X (t.o,s) + -X (i,s)

def act : (MvPolynomial (I × σ) K) →ₐ[K] (MvPolynomial (I × σ) K) := MvPolynomial.aeval fun a => t.rule a.1 a.2

lemma var (i : I) (s : σ) : t.act (X (i,s) : (MvPolynomial (I × σ) K)) = t.rule i s := by
  rw [act, MvPolynomial.aeval_X]

lemma closed (P : (MvPolynomial (I × σ) K) → Prop) (add : ∀ x y, P x → P y → P (x + y))
    (neg : ∀ x, P x → P (-x))
    (i : I) (s : σ) (ok : ∀ j, P (X (j,s))) : P (t.act (X (i,s))) := by
  rw [var, rule]
  have z : P 0 := by simpa using add _ _ (ok i) (neg _ (ok i))
  split_ifs
  · exact sum_induction _ _ add z fun j _ => ok j
  · exact neg _ (ok i)
  · exact ok _
  · exact add _ _ (ok _) (neg _ (ok i))

lemma act_act (p : (MvPolynomial (I × σ) K)) : t.act (t.act p) = p := by
  suffices t.act.comp t.act = AlgHom.id K (MvPolynomial (I × σ) K) from DFunLike.congr_fun this p
  apply MvPolynomial.algHom_ext
  rintro ⟨i,s⟩
  rw [AlgHom.id_apply, AlgHom.comp_apply]
  by_cases h : t.pos ∧ i = t.o
  · rcases h with ⟨hp, rfl⟩
    rw [var, rule, ite_eq_left hp, ite_eq_left rfl, map_sum, ← add_sum_erase _ _ (mem_univ t.o)]
    rw [sum_congr rfl (g := fun j => -X (j,s)) (fun j hj => by
      rw [var, rule, ite_eq_left hp, ite_eq_right (mem_erase.mp hj).1])]
    rw [var, rule, ite_eq_left hp, ite_eq_left rfl, ← add_sum_erase _ _ (mem_univ t.o),
      sum_neg_distrib]
    simp
  · by_cases hp : t.pos
    · simp [var, rule, hp, show i ≠ t.o from fun e => h ⟨hp, e⟩]
    by_cases e : i = t.o <;> simp [var, rule, hp, e]

open Reg

lemma coeff_guard (a b : (I × σ) →₀ ℕ) :
    (grade a ≠ grade b → (t.act (monomial a 1 : (MvPolynomial (I × σ) K))).coeff b = 0) ∧
    ∀ v : AbsoluteValue K ℝ, IsNonarchimedean v → v ((t.act (monomial a 1)).coeff b) ≤ 1 := by
  induction a using exp_induction generalizing b with
  | zero =>
    rw [show (monomial 0 1 : (MvPolynomial (I × σ) K)) = 1 by rfl, map_one, coeff_one]
    split
    · subst b; simp
    · simp
  | step a k ih =>
    rcases k with ⟨i,s⟩
    rw [show (monomial (a + Finsupp.single (i,s) 1) 1 : (MvPolynomial (I × σ) K)) =
      monomial a 1 * X (i,s) by rw [X, MvPolynomial.monomial_mul_monomial, one_mul], map_mul]
    let p : (MvPolynomial (I × σ) K) := t.act (monomial a 1)
    let G := grade (a + Finsupp.single (i,s) 1)
    refine t.closed (fun q =>
      (G ≠ grade b → (p * q).coeff b = 0) ∧
      ∀ v : AbsoluteValue K ℝ, IsNonarchimedean v → v ((p * q).coeff b) ≤ 1)
      ?_ ?_ i s ?_
    · intro x y X Y
      simp only [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact ⟨fun ne => by rw [X.1 ne, Y.1 ne, add_zero],
        fun v hv => (hv ..).trans (max_le (X.2 v hv) (Y.2 v hv))⟩
    · intro x X
      rw [mul_neg, coeff_neg]
      exact ⟨fun ne => by rw [X.1 ne, neg_zero],
        fun v hv => by rw [v.map_neg]; exact X.2 v hv⟩
    · intro j
      rw [coeff_mul_X']
      split
      next h =>
        refine ⟨fun ne => (ih _).1 ?_, (ih _).2⟩
        intro e
        apply ne
        rw [show G = grade a + grade (Finsupp.single (i,s) 1) by exact map_add ..,
          e, grade_unit i j, ← map_add, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr
            (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h)))]

      · simp

variable [Fintype σ] {D : σ → ℕ}

def entry (m n : Reg I D) : K := (t.act n.mon).coeff m.expo

lemma act_mon (m : Reg I D) :
    t.act m.mon = ∑ n, (t.entry n m : K) • n.mon (K := K) := by
  ext a
  rw [coeff_sum]
  by_cases h : grade a = D
  · obtain ⟨n, rfl⟩ := range_expo h
    simp [coeff_mon, entry]
  rw [Reg.mon, (t.coeff_guard _ _).1 (by simpa using Ne.symm h)]
  symm
  refine sum_eq_zero fun n _ => ?_
  rw [coeff_smul, Reg.mon, coeff_monomial, ite_eq_right, smul_zero]
  rintro rfl; exact h (grade_expo n)

lemma square (m n : Reg I D) :
    ∑ l, t.entry m l * t.entry l n = if m = n then (1 : K) else 0 := by
  rw [← coeff_mon, ← t.act_act (n.mon (K := K)), t.act_mon n, map_sum, coeff_sum]
  exact sum_congr rfl fun l _ => by rw [map_smul, coeff_smul, smul_eq_mul, mul_comm]; rfl

omit [Fintype σ] in
lemma off_axis (o : I) {n : Reg I D} (h : n ≠ Reg.pure D o) :
    ∃ s i, o ≠ i ∧ n s i ≠ 0 := by
  by_contra! hn
  apply h; funext s; apply Parts.ext; funext i
  by_cases hi : o = i
  · subst i
    rw [Reg.pure, Parts.whole_self]
    exact (sum_eq_single_of_mem o (mem_univ _) (fun j _ ne =>
      hn s j (Ne.symm ne))).symm.trans (n s).total
  rw [Reg.pure, Parts.whole_ne hi, hn s i hi]

lemma ones (h : t.pos = false) (m : Reg I D) :
    (t.entry (Reg.pure D t.o) m : K) = 1 := by
  let f : (MvPolynomial (I × σ) K) →ₐ[K] K := MvPolynomial.aeval fun j => if t.o = j.1 then 1 else 0
  have collapse (s i) : f (t.act (X (i,s))) = 1 := by
    by_cases hi : i = t.o <;> simp [var, rule, h, hi, f, eq_comm]
  have hit : f ((Reg.pure D t.o).mon) = 1 := by simp [mon_pure, f]
  have miss (n : Reg I D) (ne : n ≠ Reg.pure D t.o) : f n.mon = 0 := by
    obtain ⟨s, i, hi, hz⟩ := off_axis _ ne
    rw [mon_prod, map_prod]
    apply prod_eq_zero (mem_univ s)
    rw [map_prod]
    apply prod_eq_zero (mem_univ i)
    simp [f, hi, zero_pow hz]
  have lhs : f (t.act m.mon) = 1 := by simp [mon_prod, collapse]
  rw [t.act_mon, map_sum, sum_eq_single_of_mem (Reg.pure D t.o) (mem_univ _) (fun n _ ne => by
    rw [map_smul, miss n ne, smul_zero]), map_smul, hit, smul_eq_mul, mul_one] at lhs
  exact lhs

private lemma parts_sum {S : Type} [CommSemiring S] (x : I → S) (n : ℕ) :
    (∑ i, x i) ^ n = ∑ p : Parts I n, (Nat.multinomial univ p : S) * ∏ i, x i ^ p i := by
  rw [sum_pow_eq_sum_piAntidiag]
  symm
  exact sum_bij (fun p _ => p.val)
    (fun p _ => mem_piAntidiag.mpr ⟨p.total, by simp⟩)
    (fun _ _ _ _ => Parts.ext)
    (fun f hf => ⟨⟨f,(mem_piAntidiag.mp hf).1⟩, mem_univ _, rfl⟩)
    (fun _ _ => rfl)

lemma expands (h : t.pos) (m : Reg I D) :
    (t.entry m (Reg.pure D t.o) : K) = m.mult := by
  have action (s : σ) : t.act (X (t.o,s) : (MvPolynomial (I × σ) K)) = ∑ i, X (i,s) := by simp [var, rule, h]
  have whole : t.act ((Reg.pure D t.o).mon) =
      ∑ n : Reg I D, (n.mult : K) • n.mon (K := K) := by
    rw [mon_pure, map_prod]
    simp_rw [map_pow, action, parts_sum]
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun n _ => by
      rw [prod_mul_distrib, smul_eq_C_mul, mon_prod, map_natCast, Reg.mult, Nat.cast_prod]
  rw [entry, whole, coeff_sum]
  simp [coeff_mon]

end Tilt
end OAI.NumberTheory.EllipticRank.Apex
end
end

-- OAI.NumberTheory.EllipticRank.Apex.Wind.Angular
section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Wind

open MeasureTheory Set
open scoped ENNReal
variable {ι : Type} [Fintype ι]

def radius (p : Mom ι) : ℝ := ‖(WithLp.toLp 2 p : EuclideanSpace ℝ (Option ι))‖

def rootTau : ℝ := Real.sqrt (2 * Real.pi)

def normalizer (n : ℕ) : ℝ :=
  (∫⁻ r in Ioi (0 : ℝ),
    ENNReal.ofReal ((r / rootTau)^n *
      ((rootTau⁻¹)^n * Real.exp (-((r / rootTau)^2 / 2))))).toReal

abbrev dim (ι : Type) [Fintype ι] := Fintype.card (Option ι)

def dens (ι : Type) [Fintype ι] (r : ℝ) : ℝ :=
  normalizer (dim ι) / r ^ (dim ι + 1)

def angular (ι : Type) [Fintype ι] : Measure (Slope ι) :=
  volume.withDensity (fun x => ENNReal.ofReal (dens ι (radius (dir x))))

def Sector.mass (K : Sector ι) : ℝ := (angular ι).real K

theorem radius_sq (p : Mom ι) : radius p ^ 2 = ∑ i, p i ^ 2 := by
  simp [radius, EuclideanSpace.norm_sq_eq]

theorem continuous_radius : Continuous (radius (ι := ι)) := by
  unfold radius; fun_prop

theorem radius_nonneg (p : Mom ι) : 0 ≤ radius p := norm_nonneg _

theorem radius_smul (a : ℝ) (p : Mom ι) : radius (a • p) = |a| * radius p :=
  (norm_smul a (WithLp.toLp 2 p : EuclideanSpace ℝ _)).trans (by rw [Real.norm_eq_abs]; rfl)

theorem abs_le_radius (p : Mom ι) (i) : |p i| ≤ radius p := by
  refine le_of_sq_le_sq ?_ (radius_nonneg p)
  rw [radius_sq, sq_abs]
  exact Finset.single_le_sum (f := fun j => (p j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

theorem one_le_radius_dir (x : Slope ι) : 1 ≤ radius (dir x) := by
  simpa using abs_le_radius (dir x) none

theorem rootTau_pos : 0 < rootTau := by unfold rootTau; positivity

theorem normalizer_nonneg (n : ℕ) : 0 ≤ normalizer n := ENNReal.toReal_nonneg

variable (ι)
theorem dens_nonneg {r : ℝ} (h : 0 ≤ r) : 0 ≤ dens ι r :=
  div_nonneg (normalizer_nonneg _) (pow_nonneg h _)

theorem dens_antitone {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) : dens ι t ≤ dens ι r :=
  div_le_div_of_nonneg_left (normalizer_nonneg _) (pow_pos hr _) (pow_le_pow_left₀ hr.le hrt _)

theorem measurable_dens : Measurable (dens ι) := by unfold dens; fun_prop

end OAI.NumberTheory.EllipticRank.Wind
end
end

-- OAI.NumberTheory.EllipticRank.Apex.Wind.Faces
section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Wind

open Set Filter
open scoped Topology

variable {ι : Type} [Fintype ι]

namespace Sector

def faces (K : Sector ι) : Finset (Face ι) :=
  insert (-coord none) (K.poly.choose.erase 0)

@[simp] theorem back_mem_faces (K : Sector ι) : -coord none ∈ K.faces :=
  Finset.mem_insert_self ..

theorem faces_nonempty (K : Sector ι) : K.faces.Nonempty :=
  ⟨_, K.back_mem_faces⟩

@[simp] theorem zero_notMem_faces (K : Sector ι) : 0 ∉ K.faces := by
  simp [faces, eq_comm]
  intro e
  simpa using DFunLike.congr_fun e (dir 0)

variable {K : Sector ι} {p : Mom ι}

theorem mem_iff_faces {x : Slope ι} : x ∈ K ↔ ∀ f ∈ K.faces, f (dir x) ≤ 0 := by
  change x ∈ K.carrier ↔ _
  rw [K.poly.choose_spec x]
  simp [faces]
  constructor
  · exact fun h f _ => h f
  · intro h f
    by_cases e : f = 0
    · simp [e]
    · exact h f e

theorem facets_le (hp : p ∈ K.cone) : ∀ f ∈ K.faces, f p ≤ 0 := by
  obtain ⟨r,hr,x,hx,rfl⟩ := hp
  intro f hf
  rw [map_smul]
  exact mul_nonpos_of_nonneg_of_nonpos hr (mem_iff_faces.mp hx _ hf)

theorem cone_slice_compact (K : Sector ι) (r : ℝ) :
    IsCompact {p ∈ K.cone | p none ≤ r} := by
  have : {p ∈ K.cone | p none ≤ r} =
      (fun t : ℝ × Slope ι => t.1 • dir t.2) '' (Icc 0 r ×ˢ (K : Set (Slope ι))) := by
    ext p
    constructor
    · rintro ⟨⟨t,ht,x,hx,rfl⟩,tr⟩
      exact ⟨(t,x), ⟨⟨ht,by simpa using tr⟩,hx⟩, rfl⟩
    · rintro ⟨⟨t,x⟩,⟨⟨ht,tr⟩,hx⟩,rfl⟩
      exact ⟨⟨_,ht,_,hx,rfl⟩, by simpa using tr⟩
  rw [this]
  exact (isCompact_Icc.prod K.compact).image (continuous_fst.smul (continuous_dir.comp continuous_snd))

theorem cone_faces : p ∈ K.cone ↔ ∀ f ∈ K.faces, f p ≤ 0 := by
  refine ⟨facets_le, fun h => ?_⟩
  have p0 : 0 ≤ p none := by simpa using h _ K.back_mem_faces
  obtain ⟨x,hx⟩ := K.nonempty
  have lim : Tendsto (fun t : ℝ => p + t • dir x) (𝓝[>] 0) (𝓝 p) :=
    by
      have ct : Continuous (fun t : ℝ => p + t • dir x) :=
        continuous_const.add (continuous_id'.smul continuous_const)
      have ht : Tendsto (fun t : ℝ => p + t • dir x) (𝓝[>] 0) (𝓝 (p + (0 : ℝ) • dir x)) :=
        ct.continuousWithinAt
      rwa [zero_smul, add_zero] at ht
  refine ((K.cone_slice_compact (p none + 1)).isClosed.mem_of_tendsto lim ?_).1

  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have tp : 0 < (p + t • dir x) none := by simpa using add_pos_of_nonneg_of_pos p0 ht.1
  refine ⟨(cone_iff tp).mpr (mem_iff_faces.mpr ?_), by simpa using ht.2⟩
  intro f hf
  apply nonpos_of_mul_nonpos_right _ tp
  rw [← smul_eq_mul, ← map_smul, smul_dir_slope tp.ne', map_add, map_smul]
  exact add_nonpos (h _ hf) (mul_nonpos_of_nonneg_of_nonpos ht.1.le (mem_iff_faces.mp hx _ hf))

theorem cone_closed (K : Sector ι) : IsClosed K.cone := by
  rw [show K.cone = ⋂ f ∈ K.faces, {p | f p ≤ 0} by ext; simp [cone_faces]]
  exact isClosed_iInter fun f => isClosed_iInter fun _ => isClosed_le f.continuous continuous_const

theorem add {q : Mom ι} (hp : p ∈ K.cone) (hq : q ∈ K.cone) : p + q ∈ K.cone :=
  cone_faces.mpr fun f hf => by
    rw [map_add]
    exact add_nonpos (facets_le hp _ hf) (facets_le hq _ hf)

theorem cone_convex (K : Sector ι) : Convex ℝ K.cone :=
  fun _ hp _ hq _ _ ha hb _ => add (smul ha hp) (smul hb hq)

end Sector

theorem interior_half {f : Face ι} (hf : f ≠ 0) (r : ℝ) :
    interior (f ⁻¹' Iic r) = f ⁻¹' Iio r := by
  have e : f.toLinearMap ≠ 0 := fun e => hf (DFunLike.ext _ _ (fun x => by
    have := DFunLike.congr_fun e x; exact this))
  have o := f.isOpenMap (LinearMap.surjective_of_ne_zero e)
  rw [← o.preimage_interior_eq_interior_preimage f.continuous, interior_Iic]

namespace Sector
variable {K : Sector ι} {p : Mom ι}

theorem interior_cone_faces : p ∈ interior K.cone ↔ ∀ f ∈ K.faces, f p < 0 := by
  constructor
  · intro h f hf
    have ne : f ≠ 0 := by rintro rfl; simp at hf
    have sub : K.cone ⊆ f ⁻¹' Iic 0 := fun _ h => facets_le h _ hf
    simpa [interior_half ne] using interior_mono sub h
  · intro h
    rw [mem_interior_iff_mem_nhds]
    have : ∀ᶠ q in 𝓝 p, ∀ f ∈ K.faces, f q ≤ 0 :=
      (eventually_all_finset K.faces).mpr fun f hf =>
        (f.continuous.tendsto p).eventually (ge_mem_nhds (h _ hf))
    exact this.mono fun _ => cone_faces.mpr

theorem pos (hp : p ∈ interior K.cone) : 0 < p none := by
  simpa using interior_cone_faces.mp hp _ K.back_mem_faces

theorem smul_interior {r : ℝ} (hr : 0 < r) (hp : p ∈ interior K.cone) :
    r • p ∈ interior K.cone :=
  interior_cone_faces.mpr fun f hf => by
    rw [map_smul]
    exact mul_neg_of_pos_of_neg hr (interior_cone_faces.mp hp _ hf)

theorem interior_add {q : Mom ι} (hp : p ∈ interior K.cone) (hq : q ∈ K.cone) :
    p + q ∈ interior K.cone :=
  interior_cone_faces.mpr fun f hf => by
    rw [map_add]
    exact add_neg_of_neg_of_nonpos (interior_cone_faces.mp hp _ hf) (facets_le hq _ hf)

theorem interior_cone_iff :
    p ∈ interior K.cone ↔ 0 < p none ∧ slope p ∈ interior (K : Set (Slope ι)) := by
  constructor
  · intro hp
    refine ⟨pos hp, ?_⟩
    have h := smul_interior (inv_pos.mpr (pos hp)) hp
    rw [← show dir (slope p) = (p none)⁻¹ • p by
      conv_rhs => rhs; rw [← smul_dir_slope (pos hp).ne']
      rw [inv_smul_smul₀ (pos hp).ne']] at h
    exact interior_mono (show dir ⁻¹' K.cone ⊆ (K : Set (Slope ι)) from fun _ =>
      (dir_mem_cone _).mp) (preimage_interior_subset_interior_preimage continuous_dir h)
  · rintro ⟨hp,hq⟩
    rw [mem_interior_iff_mem_nhds] at hq ⊢
    filter_upwards [(continuousAt_slope hp.ne') hq,
      (continuous_apply none).continuousAt (lt_mem_nhds hp)] with q hq' hq0
    exact (cone_iff hq0).mpr hq'

@[simp] theorem dir_mem_interior_cone (x : Slope ι) :
    dir x ∈ interior K.cone ↔ x ∈ interior (K : Set (Slope ι)) := by
  simp [interior_cone_iff]

theorem interior_faces {x : Slope ι} :
    x ∈ interior (K : Set (Slope ι)) ↔ ∀ f ∈ K.faces, f (dir x) < 0 := by
  rw [← dir_mem_interior_cone, interior_cone_faces]

end Sector
end OAI.NumberTheory.EllipticRank.Wind
end
end

-- OAI.NumberTheory.EllipticRank.FQ.GhostSpace
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ.Space
open OAI.NumberTheory.RankCircuits Cardinal

variable {n : ℕ}

set_option synthInstance.maxSize 2048 in
theorem cp (p : Nat.Primes) : Space (n+1) (Cp p) := by
  unfold Space
  rw [EC.mk_Cp, ← mk_real]
  exact real

set_option synthInstance.maxSize 2048 in
theorem ainf (p : Nat.Primes) : Space (n+2) (Ainf p) :=
  inj (fun x i => W.ghost i x) (.arrow .countable (cp p)) fun _ _ h => W.ext (congrFun h)
end Space
end FQ
end EllipticRank
end NumberTheory
end OAI
end
end

-- OAI.NumberTheory.EllipticRank.Gate.Dial
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

structure Dial extends Housing.Env where
  I : Inv.Scale
  N : ℕ
  n : ℕ
  k : ℕ
  d_large : 1000000 ≤ (d : ℝ)
  s_pos : 0 < s
  eps_pos : 0 < eps
  d_N : (d : ℝ) ^ 10000 ≤ N
  G_N : (I.G : ℝ) ^ 10000 ≤ N
  eps_N : (Real.log eps⁻¹) ^ 10000 ≤ N
  N_n : (N : ℝ) ^ 10000 ≤ n
  n_H : (n : ℝ) ≤ I.H
  H_s : I.H ^ 10000 ≤ s⁻¹
  s_z : s⁻¹ ^ 1000 ≤ zmin
  z_M : zmin ≤ M
  M_eps : M ^ (100000 * d) ≤ eps⁻¹
  width_ge : 1 ≤ k * Real.log 2 / n
  width_le : k * Real.log 2 / n ≤ I.G

namespace Dial

variable (d : Dial)

def width : ℝ := d.k * Real.log 2 / d.n

theorem N_large : 1000000 ≤ (d.N : ℝ) := 
  d.d_large.trans ((le_self_pow₀ ((by norm_num : (1:ℝ) ≤ 1000000).trans d.d_large)
    (by decide : (10000:ℕ) ≠ 0)).trans d.d_N)

theorem n_large : 1000000 ≤ (d.n : ℝ) := 
  d.N_large.trans ((le_self_pow₀ ((by norm_num : (1:ℝ) ≤ 1000000).trans d.N_large)
    (by decide : (10000:ℕ) ≠ 0)).trans d.N_n)

theorem H_large : 1000000 ≤ d.I.H := d.n_large.trans d.n_H

theorem k_large : (d.n : ℝ) ≤ d.k := by
  have hn : 0 < (d.n : ℝ) := lt_of_lt_of_le (by norm_num) d.n_large
  have hl : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans (by norm_num)
  exact ((one_le_div hn).mp d.width_ge).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hl)

instance : NeZero d.k := ⟨by
  intro he
  have h := d.n_large.trans d.k_large
  rw [he, Nat.cast_zero] at h
  norm_num at h⟩
instance : NeZero d.n := ⟨by
  intro he
  have h := d.n_large
  rw [he, Nat.cast_zero] at h
  norm_num at h⟩
instance : NeZero d.N := ⟨by
  intro he
  have h := d.N_large
  rw [he, Nat.cast_zero] at h
  norm_num at h⟩

theorem s_small : d.s ≤ 1 / 1000000 := by
  rw [one_div]
  apply (le_inv_comm₀ d.s_pos (by norm_num : (0:ℝ) < 1000000)).mpr
  exact d.H_large.trans ((le_self_pow₀ ((by norm_num : (1:ℝ) ≤ 1000000).trans d.H_large)
    (by decide : (10000:ℕ) ≠ 0)).trans d.H_s)

theorem M_large : 1000000 ≤ d.M := by
  have h := d.s_small
  rw [one_div] at h
  have hs := (le_inv_comm₀ d.s_pos (by norm_num : (0:ℝ) < 1000000)).mp h
  exact hs.trans ((le_self_pow₀ ((by norm_num : (1:ℝ) ≤ 1000000).trans hs)
    (by decide : (1000:ℕ) ≠ 0)).trans (d.s_z.trans d.z_M))

theorem M_eps' : d.M ^ 10000 ≤ d.eps⁻¹ := by
  have hd : 1 ≤ d.d := Nat.one_le_cast.mp ((by norm_num : (1:ℝ) ≤ 1000000).trans d.d_large)
  exact (pow_le_pow_right₀ ((by norm_num : (1:ℝ) ≤ 1000000).trans d.M_large)
    (show 10000 ≤ 100000 * d.d by omega)).trans d.M_eps

theorem eps_s : d.eps ≤ d.s ^ 1000000 := by
  apply (inv_le_inv₀ (pow_pos d.s_pos _) d.eps_pos).mp
  rw [← inv_pow]
  have hs : 1 ≤ d.s⁻¹ := (one_le_inv₀ d.s_pos).mpr (d.s_small.trans (by norm_num))
  calc
    _ ≤ d.s⁻¹ ^ (1000 * 10000 : ℕ) := pow_le_pow_right₀ hs (by decide)
    _ = (d.s⁻¹ ^ 1000) ^ 10000 := pow_mul _ _ _
    _ ≤ d.M ^ 10000 := pow_le_pow_left₀ (pow_nonneg (inv_nonneg.mpr d.s_pos.le) _)
      (d.s_z.trans d.z_M) _
    _ ≤ _ := d.M_eps'

def half : ℝ := d.eps / d.s ^ 100

set_option maxRecDepth 4096 in
theorem half_range : 0 < d.half ∧ d.half ≤ 1 := by
  constructor
  · exact div_pos d.eps_pos (pow_pos d.s_pos 100)
  apply (div_le_one (pow_pos d.s_pos 100)).mpr
  exact d.eps_s.trans (pow_le_pow_of_le_one d.s_pos.le (d.s_small.trans (by norm_num))
    (by decide : 100 ≤ (1000000 : ℕ)))

end Dial

theorem Dial.valid (d : Dial) : d.toEnv.Valid where
  d_lo := (by norm_num : (1000:ℝ) ≤ 1000000).trans d.d_large
  s_pos := d.s_pos
  s_hi := by
    have up {x : ℝ} (h : 1000000 ≤ x) : x ≤ x^10000 :=
      le_self_pow₀ ((by norm_num : (1:ℝ) ≤ 1000000).trans h) (by decide)
    have hd : (d.d : ℝ)^2 ≤ (d.d : ℝ)^10000 :=
      pow_le_pow_right₀ ((by norm_num : (1:ℝ) ≤ 1000000).trans d.d_large) (by decide)
    have h := hd.trans (d.d_N.trans ((up d.N_large).trans
      (d.N_n.trans (d.n_H.trans ((up d.H_large).trans d.H_s)))))
    rw [← one_div] at h
    exact (le_div_iff₀ d.s_pos).mp h
  z_lo := by simpa [one_div,inv_pow] using d.s_z
  m_lo := d.z_M
  eps_pos := d.eps_pos
  eps_hi := by
    have h : d.M ^ 10 ≤ d.eps⁻¹ :=
      (pow_le_pow_right₀ ((by norm_num : (1:ℝ) ≤ 1000000).trans d.M_large)
        (by decide : (10 : ℕ) ≤ 10000)).trans d.M_eps'
    rw [← one_div] at h
    exact (le_div_iff₀' d.eps_pos).mp h
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end

-- OAI.NumberTheory.EllipticRank.Geo.Clock
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq Filter NSA.Lift

open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog

def phase : (fixed ℕ) := 2 ^ (bit * idx ^ 3)

private theorem idx_bits_est (k : ℕ) : (idx : (fixed ℝ))^k ≤ (Qbits 510000000:(fixed ℝ)) := by
  have e : (idx : (fixed ℝ))^k ≤ hlog (Q 0) := by
    by_contra! h
    apply idx_growth.2.2
    refine ⟨k,?_⟩
    rw [abs_of_pos (logQ_large 0).1,abs_one,mul_one]
    exact h.le.trans (pow_le_pow_left₀ idx_growth.1.le
      ((le_abs_self _).trans (le_max_right _ _)) _)
  exact e.trans (((Qbits_cmp 0).1).trans (hnatCast_le.mpr
    (Qbits_strictMono.monotone (Nat.zero_le _))))

private theorem bit_le_bits : (bit : (fixed ℝ)) ≤ Qbits 510000000 := by
  linarith [bit_trigger,trop_hnatCast bit]

private theorem geo_pow_le (u v : (fixed ℕ)) (h : (u:(fixed ℝ)) ≤ v) : (2:(fixed ℕ))^u ≤ 2^v := by
  obtain ⟨j₀,u₀,u₁,hu₀,hu₁⟩ := pair_rep_hy (u) (v)
  have two := rep_std j₀ (2:ℕ)
  apply (ple (ppow two hu₀) (ppow two hu₁)).mpr
  filter_upwards [(ple (phnat (α:=ℝ) hu₀) (phnat hu₁)).mp h] with k₀ h
  exact pow_le_pow_right₀ (by decide) (by exact_mod_cast h)

theorem phase_bound : phase ≤ EjN 1 := by
  apply geo_pow_le
  rw [hnatCast_mul,hnatCast_pow,Ejbits_def,hnatCast_pow]
  simpa only [show (1:ℕ)+1 = 2 from rfl,sq] using mul_le_mul bit_le_bits (idx_bits_est 3)
    (pow_nonneg idx_growth.1.le _) (trop_hnatCast _)

private theorem gossip_bound : (2 : (fixed ℕ)) ^ ((bit * idx)^2) ≤ EjN 2 := by
  apply geo_pow_le
  rw [hnatCast_pow,hnatCast_mul,Ejbits_def,hnatCast_pow,mul_pow]
  have e := mul_le_mul (pow_le_pow_left₀ (trop_hnatCast bit) bit_le_bits 2)
    (idx_bits_est 2) (sq_nonneg _) (sq_nonneg _)
  simpa only [pow_succ] using e

private theorem spare : (n : (fixed ℝ)) ^ 11 ≤ logHorizonCore := by
  have np := n_trigger.1
  have h : 11 * hlog (n : (fixed ℝ)) ≤ 57 / 100000 * hlog (Q 510000000) := by
    linarith [hlog_n_trigger,(logQ_large 510000000).1]
  unfold logHorizonCore
  generalize (n:(fixed ℝ)) = x at np h ⊢
  generalize Q 510000000 = y at h ⊢
  obtain ⟨j₀,u₀,u₁,hu₀,hu₁⟩ := pair_rep_hy (x) (y)
  have l := pm (rep_std j₀ (11:ℝ)) (rep_map Real.log hu₀)
  have m := pm (pd (rep_std j₀ (57:ℝ)) (rep_std j₀ (100000:ℝ))) (rep_map Real.log hu₁)
  apply (ple (pnp 11 hu₀) (rep_map Real.exp m)).mpr
  filter_upwards [(plt (pz j₀) hu₀).mp np, (ple l m).mp h] with k₀ np h
  let x := u₀ k₀
  rw [←Real.log_le_log_iff (pow_pos np _) (Real.exp_pos _),Real.log_exp,Real.log_pow]
  norm_num
  exact h

theorem room : (2 : (fixed ℕ)) ^ (n ^ 10) ≤ horizonN := by
  have one : 1 ≤ (n:(fixed ℝ)) := by
    by_contra! hn
    have t := pow_le_one₀ n_trigger.1.le hn.le (n := 1048576)
    rw [n_trigger.2] at t
    have u := OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much.abs_lt (Q_large 510000000).2
    rw [abs_of_pos (Q_pos _),abs_one] at u
    exact u.not_ge t
  have h := (pow_le_pow_right₀ one (show 10 ≤ 11 by decide)).trans spare
  have hb := horizonH_bounds.1
  change hexp _ ≤ (horizonN : (fixed ℝ)) at hb
  have h2 : (2:(fixed ℝ)) ^ (n ^ 10 : (fixed ℕ)) ≤ hexp logHorizonCore := by
    generalize logHorizonCore = y at h ⊢
    obtain ⟨j₀,u₀,u₁,hu₀,hu₁⟩ := pair_rep_hy (n) (y)
    apply (ple (ppow (rep_std j₀ (2:ℝ)) (pnp 10 hu₀)) (rep_map Real.exp hu₁)).mpr
    filter_upwards [(ple (pnp 10 (phnat (α:=ℝ) hu₀)) hu₁).mp h] with k₀ h
    let n := u₀ k₀
    let y := u₁ k₀
    refine (pow_le_pow_left₀ zero_le_two (show 2 ≤ Real.exp 1 by
      linarith [Real.add_one_le_exp (1:ℝ)]) _).trans ?_
    rw [←Real.exp_nat_mul, Real.exp_le_exp]
    push_cast
    simpa using h
  apply (hnatCast_le (α:=ℝ)).mp
  rw [hnatCast_hpow,hnatCast_ofNat]
  exact h2.trans hb

variable {G : Scale}

private theorem at_ej (h : EjS 2 ≤ G) (x : (fixed ℕ)) (u : (x:(fixed ℝ)) ≤ Ej 2) : G.Mod x := by
  apply Scale.Mod.mono _ h
  apply OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans _ (EjS_cmp 2).2
  apply OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le
  rw [abs_of_nonneg (trop_hnatCast _)]
  exact u.trans (le_abs_self _)

def clock (h : EjS 2 ≤ G) : SAM.Clock G where
  L := bit
  g := idx
  g_inf := idx_growth.2.1
  g_le := by
    have ht : (1048576:(fixed ℝ)) ≤ idx := by
      have hu := (hnatCast_le (α:=ℝ)).mpr (std_lt_idx 1048576).le
      rw [hnatCast_std] at hu
      norm_num at hu
      exact hu
    have hu := mul_le_mul_of_nonneg_left ht idx_growth.1.le
    rw [← sq] at hu
    exact hnatCast_le.mp (show (idx:(fixed ℝ)) ≤ bit by linarith [idx_bits_est 2,bit_trigger])
  N_mod := by
    have u' : Ej 1 ≤ Ej 2 := by
      by_contra! v
      apply Ej_gap (show 1 < 2 by decide)
      exact ⟨1,by rw [pow_one,abs_one,mul_one,abs_of_pos (zero_lt_two.trans_le (Ej_two_le _))]
                  exact v.le.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    exact at_ej h phase ((hnatCast_le.mpr phase_bound).trans u')
  room := room

instance (h : EjS 2 ≤ G) : (clock h).Fast :=
  ⟨at_ej h _ (hnatCast_le.mpr gossip_bound)⟩

theorem q_clock (h : EjS 2 ≤ G) : (clock h).q = n := rfl
theorem N_clock (h : EjS 2 ≤ G) : (clock h).N = phase := rfl

end OAI.NumberTheory.EllipticRank.Geo
end
end

-- OAI.NumberTheory.EllipticRank.Geo.Envelope
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

def envelope (q : ℕ) (L : ℝ) : Housing.Env where
  d := q ^ 200
  s := Real.exp (- (q : ℝ)^40)
  zmin := Real.exp L
  M := Real.exp (L^20)
  eps := Real.exp (-L^30)

end OAI.NumberTheory.EllipticRank.Geo
end
end

-- OAI.NumberTheory.EllipticRank.Housing.MCash

-- OAI.NumberTheory.EllipticRank.Housing.Ops
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing

abbrev Stock.Scalar {d} (S : Stock d) := S.slot → S.slot → ℤ

section Scalar
variable {d : ℕ} (S : Stock d)

structure Scalar (u : S.Scalar) : Prop where
  trit (z x) : |u z x| ≤ 1
  row {z x x'} : u z x ≠ 0 → u z x' ≠ 0 → x = x'
  col {z z' x} : u z x ≠ 0 → u z' x ≠ 0 → z = z'
  color {z x} : u z x ≠ 0 → S.color z = S.color x

def Stock.identity : S.Scalar := fun z x => if z = x then 1 else 0

def Stock.mul (u v : S.Scalar) : S.Scalar := fun z x => ∑ᶠ i, u z i * v i x

def Stock.post (u : S.Scalar) (G : S.Table) : S.Table :=
  fun z x y => ∑ᶠ i, u z i * G i x y

def Stock.pre (G : S.Table) (u : S.Scalar) : S.Table :=
  fun z x y => ∑ᶠ i, G z i y * u i x
end Scalar

def Rect.Apart {d} (R T : Rect d) : Prop :=
  ∃ i, (R.w i + T.w i) / 2 ≤ |R.c i - T.c i|

variable (e : Env) (S : Stock e.d)

def Missing (G : S.Table) : Prop :=
  ∀ z x y h, |h| ≤ 1 →
  ∀ p q, CellCone e ((S.place x).withH h) p →
    BrickCone e (S.brick y) q →
    CellCone e ((S.place z).withH h) (p + q) → (p + q) none = 1 →
    G z x y = 0

structure Vote (F G : S.Table) (z x : S.slot) (v y : S.Y) (c : ℤ) : Prop where
  agrees i : F z i v ≠ 0 → G i x y ≠ 0 → F z i v * G i x y = c
  apart i j : i ≠ j → F z i v ≠ 0 → G i x y ≠ 0 → F z j v ≠ 0 → G j x y ≠ 0 →
    (S.place i).box.Apart (S.place j).box
  cover : c ≠ 0 → ∀ h, |h| ≤ 1 →
    ∀ p q r, CellCone e ((S.place x).withH h) p e.guard →
      BrickCone e (S.brick y) q → BrickCone e (S.brick v) r →
      CellCone e ((S.place z).withH h) (p + q + r) e.guard →
      (p + q + r) none = 1 →
      ∃ i, F z i v ≠ 0 ∧ G i x y ≠ 0 ∧ CellCone e ((S.place i).withH h) (p + q)

def Square (F G F' G' : S.Table) : Prop :=
  ∀ z x v y, ∃ c, Vote e S F G z x v y c ∧ Vote e S F' G' z x y v c

end OAI.NumberTheory.EllipticRank.Housing
end
end

-- OAI.NumberTheory.EllipticRank.Housing.Region
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing
open OAI.NumberTheory.EllipticRank.Wind

def zoneOf {ι : Type} [Fintype ι] (P : Mom ι → Prop) : Sector ι :=
  if h : ∃ K : Sector ι, ∀ p, p ∈ K.cone ↔ P p then h.choose
  else Classical.ofNonempty

def cellSector (e : Env) (x : Cell e.d) (t : ℝ := 0) : Sector (Axis e.d) :=
  zoneOf (fun p => CellCone e x p t)

def brickSector (e : Env) (b : Brick e.d) : Sector (Axis e.d) :=
  zoneOf (BrickCone e b)

end OAI.NumberTheory.EllipticRank.Housing
end
end

-- OAI.NumberTheory.EllipticRank.SAM.Port
section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth

open HX.Obj

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
variable {I J : NSA.Obj.{0}}

set_option synthInstance.maxSize 2048 in
abbrev Net (I J : NSA.Obj.{0}) := Arr J (HPerm I)

section
variable [Testable I] [Testable J] [Nonempty I] [Nonempty J]

set_option synthInstance.maxSize 2048 in
def variance (F : I → V.Flag) := ravg fun i => ravg fun i' => (F i).d (F i') ^ 2
set_option synthInstance.maxSize 2048 in
def edge (p : Net I J) (F : I → V.Flag) :=
  ravg fun j => ravg fun i => (F i).d (F (p j i)) ^ 2

open NSA.Transfer.Prog
private theorem saMean {P : Probe} {K : P → NSA.Obj} (u : Plot K)
    (t : ∀ i, Testable (K i)) (n : ∀ i, Nonempty (K i)) :
    Plot (fun i => @ravg G (K i) (@Testable.finite _ (t i)) (n i)) :=
  (((legal_ravg.map u).app (plot_proof t)).app
    (plot_proof fun i => @Testable.finite _ (t i))).app (plot_proof n)
private theorem saPerm {P : Probe} {K : P → NSA.Obj} (u : Plot K) :
    Plot (fun i => HPerm (K i)) := by
  unfold HPerm HEquiv
  exact plot_readType _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty P) u) u)
private theorem saPermEl {P : Probe} {K : P → NSA.Obj} (u : Plot K)
    {e : ∀ i, HPerm (K i)} (a : Plot e) {x : ∀ i, K i} (b : Plot x) :
    Plot (fun i => e i (x i)) := by
  unfold HEquiv.eval
  exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
    (legal_auto empty P) u) u) a) b)
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxSize 2048 in
theorem legal_variance : Legal (@variance G kx C) := by
  unfold variance
  refine legal_fun fun _ V hV =>
    plot_fun fun _ rI I hI =>
    plot_fun fun _ rti ti hti =>
    plot_fun fun _ rni ni hni =>
    plot_fun fun _ rF F hF =>
    (saMean (G:=G) (((hI.reindex rti).reindex rni).reindex rF) (fun i => ti (rni (rF i))) (fun i => ni (rF i))).app (plot_fun fun _ ry y hy =>
    (saMean (G:=G) ((((hI.reindex rti).reindex rni).reindex rF).reindex ry) (fun i => ti (rni (rF (ry i)))) (fun i => ni (rF (ry i)))).app (plot_fun fun _ rw w hw => ?_))
  have v := ((((((hV.reindex rI).reindex rti).reindex rni).reindex rF).reindex ry).reindex rw)
  have f := ((hF.reindex ry).reindex rw)
  exact (Scale.legal_pow 2).map (((Flag.legal_d.map v).app
    (f.app (hy.reindex rw))).app (f.app hw))
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxSize 2048 in
theorem legal_edge : Legal (@edge G kx C) := by
  unfold edge
  refine legal_fun fun _ V hV =>
    plot_fun fun _ rI I hI =>
    plot_fun fun _ rJ J hJ =>
    plot_fun fun _ rti ti hti =>
    plot_fun fun _ rtj tj htj =>
    plot_fun fun _ rni ni hni =>
    plot_fun fun _ rnj nj hnj =>
    plot_fun fun _ rp p hp =>
    plot_fun fun _ rF F hF =>
    (saMean (G:=G) ((((((hJ.reindex rti).reindex rtj).reindex rni).reindex rnj).reindex rp).reindex rF) (fun i => tj (rni (rnj (rp (rF i))))) (fun i => nj (rp (rF i)))).app (plot_fun fun _ ry y hy =>
    (saMean (G:=G) ((((((((hI.reindex rJ).reindex rti).reindex rtj).reindex rni).reindex rnj).reindex rp).reindex rF).reindex ry) (fun i => ti (rtj (rni (rnj (rp (rF (ry i))))))) (fun i => ni (rnj (rp (rF (ry i)))))).app (plot_fun fun _ rw w hw => ?_))
  have v := ((((((((((hV.reindex rI).reindex rJ).reindex rti).reindex rtj).reindex rni).reindex rnj).reindex rp).reindex rF).reindex ry).reindex rw)
  have f := ((hF.reindex ry).reindex rw)
  have i := (((((((((hI.reindex rJ).reindex rti).reindex rtj).reindex rni).reindex rnj).reindex rp).reindex rF).reindex ry).reindex rw)
  have j := ((((((((hJ.reindex rti).reindex rtj).reindex rni).reindex rnj).reindex rp).reindex rF).reindex ry).reindex rw)
  have a := (((hp.reindex rF).reindex ry).reindex rw)
  have e := (((legal_ieval.map j).app (saPerm i)).app a).app (hy.reindex rw)
  have u := saPermEl i e hw
  exact (Scale.legal_pow 2).map (((Flag.legal_d.map v).app (f.app hw)).app (f.app u))

set_option synthInstance.maxSize 2048 in
def Expands (d : G.R) (V : C.Obj) (p : Net I J) : Prop :=
  ∀ (F : I → V.Flag), Legal F → (∀ i, (F i).Within 0 1) →
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE d (variance F) (100 * edge p F))
end

set_option synthInstance.maxSize 2048 in
def Port (c : Clock G) (V : C.Obj) : Prop :=
  ∃ (I J : NSA.Obj.{0}) (_ : Testable I) (_ : Testable J)
    (_ : Nonempty I) (_ : Nonempty J)
    (h s : (fixed ℕ)), 2^50 ≤ h ∧ h ≤ c.q ∧ 2^40 * s ≤ h ∧
      hcard I = 2^h ∧ hcard J = 2^s ∧
      ∃ p : Net I J, Expands c.d V p

end OAI.NumberTheory.EllipticRank.SAM
end
end

-- OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Valuation
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

variable {p : ℕ}

section
variable {K : Type*} [Field K]

lemma av_natCast_of_not_dvd (hp : p.Prime) {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (hv' : v p < 1) {n : ℕ} (hn : ¬p ∣ n) : v n = 1 := by
  refine le_antisymm (hv.apply_natCast_le_one (by simp) (map_one v)) ?_
  by_contra! hvn
  obtain ⟨a, b, hab⟩ := (hp.coprime_iff_not_dvd.mpr hn).isCoprime
  have h : (a : K) * p + (b : K) * n = 1 := by
    simpa using congrArg (fun z : ℤ => (z : K)) hab
  apply lt_irrefl (1 : ℝ)
  calc
    1 = v ((a : K) * p + (b : K) * n) := by rw [h, map_one]
    _ ≤ max (v ((a : K) * p)) (v ((b : K) * n)) := hv _ _
    _ < 1 := by
      simp only [map_mul, max_lt_iff]
      have hbnd (z : ℤ) : v z ≤ 1 :=
        hv.apply_intCast_le_one (by simp) (map_one v) v.map_neg
      exact ⟨(mul_le_of_le_one_left (v.nonneg _) (hbnd a)).trans_lt hv',
        (mul_le_of_le_one_left (v.nonneg _) (hbnd b)).trans_lt hvn⟩

variable [hp : Fact p.Prime]

lemma av_natCast {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (hv' : v p < 1)
    {n : ℕ} (hn : n ≠ 0) : v n = v p ^ padicValNat p n := by
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
  rw [Nat.cast_mul, map_mul, av_natCast_of_not_dvd hp.out hv hv'
    (Nat.not_dvd_ordCompl hp.out hn), mul_one, Nat.cast_pow, map_pow,
    Nat.factorization_def _ hp.out, Nat.padicValNat_def]

end

variable [hp : Fact p.Prime]

def defect (p j : ℕ) : ℝ := (j : ℝ) / ((p : ℝ) - 1) - padicValNat p j.factorial

lemma defect_nonneg (j : ℕ) : 0 ≤ defect p j := by
  by_cases hj : j = 0
  · simp [hj, defect, Nat.padicValNat_def]
  unfold defect
  rw [sub_nonneg, le_div_iff₀' (sub_pos.mpr (by exact_mod_cast hp.out.one_lt) :
    0 < (p : ℝ) - 1)]
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp.out.one_lt.le, Nat.padicValNat_def]
  exact_mod_cast (sub_one_mul_multiplicity_factorial_lt_of_ne_zero p hj).le

lemma defect_div (j : ℕ) :
    defect p j = defect p (j / p) + ((j % p : ℕ) : ℝ) / ((p : ℝ) - 1) := by
  unfold defect
  simp only [Nat.padicValNat_def]
  rw [← multiplicity_mul_div_factorial (p := p) j, multiplicity_factorial_mul,
    Nat.cast_add]
  have h : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hj : (j : ℝ) = p * ((j / p : ℕ) : ℝ) + ((j % p : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod j p).symm
  field_simp [(sub_pos.mpr h).ne']
  linarith

lemma defect_le (ε : ℝ) (hε : 0 < ε) (j : ℕ) :
    defect p j ≤ ε * j + 2 / ε := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases le_or_gt (j : ℝ) (2 / ε) with hj | hj
    · refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hε.le (Nat.cast_nonneg _)))
      exact ((sub_le_self _ (Nat.cast_nonneg _)).trans
        (div_le_self (Nat.cast_nonneg _) (by linarith))).trans hj
    have hj0 : 0 < j := by exact_mod_cast lt_trans (by positivity : 0 < 2 / ε) hj
    have hm : ((j % p : ℕ) : ℝ) + 1 ≤ p := by exact_mod_cast Nat.mod_lt j hp.out.pos
    have hdiv : 2 * ((j / p : ℕ) : ℝ) ≤ j := by
      refine (mul_le_mul_of_nonneg_right hp2 (Nat.cast_nonneg _)).trans ?_
      exact_mod_cast Nat.mul_div_le j p
    rw [defect_div]
    calc
      _ ≤ (ε * ((j / p : ℕ) : ℝ) + 2 / ε) + 1 :=
        (add_le_add) (ih _ (Nat.div_lt_self hj0 hp.out.one_lt))
          ((div_le_one (by linarith)).mpr (by linarith))
      _ ≤ _ := by
        have hk := mul_le_mul_of_nonneg_left hdiv hε.le
        linarith only [hk, (div_lt_iff₀ hε).mp hj]

variable {R K : Type} [CommRing R] [Field K] (D : LocalData R K p)

lemma log_pi (v : AbsoluteValue K ℝ) :
    Real.log (v D.pi) = Real.log (v p) / ((p : ℝ) - 1) := by
  have h : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  apply (eq_div_iff (sub_pos.mpr h).ne').mpr
  rw [mul_comm]
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp.out.one_lt.le,
    ← Real.log_pow, ← map_pow, D.pi_spec, v.map_neg]

lemma log_s (v : AbsoluteValue K ℝ) :
    Real.log (v D.s) = -Real.log (v p) * (((p : ℝ) - 1) / (p : ℝ) ^ 2) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have h := congrArg (fun x => Real.log (v x)) D.s_spec
  simp only [map_pow, Real.log_pow, map_inv₀, Real.log_inv, Nat.cast_sub hp.out.one_lt.le,
    Nat.cast_one, Nat.cast_pow] at h
  field_simp
  linarith only [h]

lemma log_coeff [CharZero K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (hv' : v p < 1)
    (j : ℕ) :
    Real.log (v (D.coeff j)) = defect p j * Real.log (v p) := by
  rw [coeff, map_div₀, Real.log_div (v.pos (pow_ne_zero _ D.pi_ne_zero)).ne'
    (v.pos (Nat.cast_ne_zero.mpr j.factorial_ne_zero)).ne', map_pow,
    av_natCast hv hv' j.factorial_ne_zero, Real.log_pow, Real.log_pow, log_pi, defect]
  ring

lemma av_coeff [CharZero K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (hv' : v p < 1)
    (j : ℕ) :
    v (D.coeff j) ≤ 1 := by
  rw [← Real.log_nonpos_iff (v.nonneg _), D.log_coeff hv hv']
  exact mul_nonpos_of_nonneg_of_nonpos (defect_nonneg _) (Real.log_nonpos (v.nonneg _) hv'.le)

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
end

-- OAI.NumberTheory.RankCircuits.Analytic.DES.Pairs
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DES

open Leaf Tally

def pairs (t : Finset ℝ) := (t ×ˢ t).filter fun p => p.1 < p.2

lemma mem_pairs {t : Finset ℝ} {p} :
    p ∈ pairs t ↔ p.1 ∈ t ∧ p.2 ∈ t ∧ p.1 < p.2 := by simp [pairs,and_assoc]

lemma pairs_empty : pairs ∅ = ∅ := by simp [pairs]

lemma pairs_singleton (a) : pairs {a} = ∅ := by simp [pairs]

lemma pairs_add {t : Finset ℝ} {a} (ha : ∀ i ∈ t, i < a)
    {A : Type*} [AddCommMonoid A] (f : ℝ × ℝ → A) :
    ∑ p ∈ pairs (insert a t), f p =
      (∑ i ∈ t, f (i,a)) + ∑ p ∈ pairs t, f p := by
  have han : a ∉ t := fun h => (ha a h).false
  have u : pairs (insert a t) = (t ×ˢ {a}) ∪ pairs t := by
    ext ⟨i,j⟩
    simp only [mem_pairs, Finset.mem_insert, Finset.mem_union, Finset.mem_product,
      Finset.mem_singleton]
    grind
  rw [u, Finset.sum_union (by
    simp only [Finset.disjoint_left, Finset.mem_product, Finset.mem_singleton, mem_pairs]
    grind), Finset.sum_product]
  simp

lemma pairs_expand (t : Finset ℝ) {A : Type*} [AddCommMonoid A] (f : ℝ → ℝ → A) :
    (∑ p ∈ pairs t, (f p.1 p.2 + f p.2 p.1)) + ∑ i ∈ t, f i i =
      ∑ i ∈ t, ∑ j ∈ t, f i j := by
  induction t using Finset.induction_on_max with
  | empty => simp [pairs_empty]
  | insert a t ha ih =>
    have han : a ∉ t := fun h => (ha a h).false
    rw [pairs_add ha]
    simp only [Finset.sum_insert han]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib (s := t), ← ih]
    abel

lemma pairs_cross (t : Finset ℝ) (a b : ℝ → ℝ) :
    (∑ p ∈ pairs t, (a p.1 * b p.2 + a p.2 * b p.1)) =
      ∑ i ∈ t, a i * ((∑ j ∈ t, b j) - b i) := by
  simp_rw [mul_sub, Finset.mul_sum]
  rw [Finset.sum_sub_distrib, eq_sub_iff_add_eq]
  exact pairs_expand t (fun i j => a i * b j)

lemma pairs_cost (t : Finset ℝ) (a : ℝ → ℝ) (ha : ∀ i ∈ t, 0 ≤ a i) :
    (∑ p ∈ pairs t, a p.1 * a p.2) ≤ (∑ i ∈ t, a i)^2 := by
  rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun p hp _ =>
    mul_nonneg (ha _ (Finset.mem_product.mp hp).1) (ha _ (Finset.mem_product.mp hp).2)

private lemma realization {A : Type*} (t : Finset ℝ) (q : ℝ → Prob A) :
    ∃ P : Prob (ℝ → A),
      (∀ i ∈ t, ∀ f : A → ℝ, P.avg (fun x => f (x i)) = (q i).avg f) ∧
      (∀ i ∈ t, ∀ j ∈ t, i < j → ∀ f : A → A → ℝ,
        P.avg (fun x => f (x i) (x j)) = (q i).avg (fun a => (q j).avg (f a))) := by
  induction t using Finset.induction_on_max with
  | empty => exact ⟨(q 0).map fun a _ => a, by simp⟩
  | insert a t ha ih =>
    obtain ⟨P,h,g⟩ := ih
    refine ⟨(P.prod (q a)).map (fun z j => if j = a then z.2 else z.1 j), ?_, ?_⟩
    · intro i hi f
      rw [Prob.avg_map, Prob.avg_prod]
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp [Prob.avg_const]
      · simpa [(ha _ hi).ne, Prob.avg_const] using h _ hi f
    · intro i hi j hj lt f
      have hi' : i ∈ t := (Finset.mem_insert.mp hi).resolve_left
        (lt.trans_le ((Finset.mem_insert.mp hj).elim Eq.le (fun h => (ha _ h).le))).ne
      rw [Prob.avg_map, Prob.avg_prod]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa [(ha _ hi').ne] using h _ hi' (fun x => (q j).avg (f x))
      · simpa [(ha _ hi').ne,(ha _ hj).ne, Prob.avg_const] using g _ hi' _ hj lt f

lemma mix_pairs {A : Type*} (t : Finset ℝ) (q : ℝ → Prob A)
    (f : ℝ → ℝ → A → A → ℝ) {c : ℝ}
    (h : ∀ x : ℝ → A, c ≤ ∑ p ∈ pairs t, f p.1 p.2 (x p.1) (x p.2)) :
    c ≤ ∑ p ∈ pairs t, (q p.1).avg (fun a => (q p.2).avg (f p.1 p.2 a)) := by
  obtain ⟨P,_,g⟩ := realization t q
  refine (P.le_avg h).trans_eq ((P.avg_sum _ _).trans ?_)
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hi,hj,lt⟩ := mem_pairs.mp hp
  exact g _ hi _ hj lt _

end OAI.NumberTheory.RankCircuits.DES
end
end

-- OAI.NumberTheory.RankCircuits.Leaf.RV
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Leaf

variable {P A B C D I : Type*}

def Factors (X : P → A) (Y : P → B) : Prop :=
  ∀ ⦃x y⦄, Y x = Y y → X x = X y

theorem Factors.refl (X : P → A) : Factors X X := fun _ _ h => h

theorem Factors.trans {X : P → A} {Y : P → B} {Z : P → C}
    (hX : Factors X Y) (hY : Factors Y Z) : Factors X Z :=
  fun _ _ h => hX (hY h)

theorem Factors.extract [Nonempty P] {X : P → A} {Y : P → B}
    (h : Factors X Y) : ∃ f : B → A, X = fun p => f (Y p) := by
  refine ⟨X ∘ Function.invFun Y, funext fun p => ?_⟩
  exact h (Function.invFun_eq ⟨p,rfl⟩).symm

def Same (X : P → A) (Y : P → B) : Prop :=
  Factors X Y ∧ Factors Y X

theorem Factors.comp {X : P → A} {Y : P → B} (h : Factors X Y) (f : A → C) :
    Factors (fun p => f (X p)) Y :=
  fun _ _ h' => congrArg f (h h')

theorem Factors.pair {X : P → A} {Y : P → B} {Z : P → C}
    (hX : Factors X Z) (hY : Factors Y Z) : Factors (fun p => (X p, Y p)) Z :=
  fun _ _ h => Prod.ext (hX h) (hY h)

theorem Factors.pi {T : I → Type*} {X : (i : I) → P → T i} {Y : P → A}
    (h : ∀ i, Factors (X i) Y) : Factors (fun p i => X i p) Y :=
  fun _ _ h' => funext fun i => h i h'

variable [Finite P] [Nonempty P]

def law (X : P → A) : Prob A := (unif P).map X

def H (X : P → A) : ℝ := (law X).entropy

def Indep (X : P → A) (Y : P → B) : Prop :=
  law (fun p => (X p,Y p)) = (law X).prod (law Y)

def Uniform [Finite A] [Nonempty A] (X : P → A) : Prop :=
  law X = unif A

theorem Uniform.equiv (e : P ≃ A) [Finite A] [Nonempty A] : Uniform (e : P → A) :=
  map_unif e

theorem Uniform.comp [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    {X : P → A} (hx : Uniform X) {f : A → B} (hf : Uniform f) :
    Uniform (fun p => f (X p)) := by
  change (law X).map f = unif B
  rw [show law X = _ from hx]
  exact hf

theorem Uniform.fst [Finite A] [Nonempty A] [Finite B] [Nonempty B] :
    Uniform (@Prod.fst A B) := by
  rw [Uniform, law, ← prod_unif, Prob.map_fst]

theorem Uniform.snd [Finite A] [Nonempty A] [Finite B] [Nonempty B] :
    Uniform (@Prod.snd A B) := by
  rw [Uniform, law, ← prod_unif, Prob.map_snd]

theorem Uniform.map [Finite A] [Nonempty A]
    {X : P → A} (h : Uniform X) (Y : A → B) :
    law (fun p => Y (X p)) = law Y := by
  change (law X).map Y = (unif A).map Y
  exact congrArg (·.map Y) h

theorem Indep.symm {X : P → A} {Y : P → B}
    (h : Indep X Y) : Indep Y X := by
  change (law (fun p => (X p,Y p))).map Prod.swap = _
  rw [show law _ = _ from h]
  apply Prob.ext
  intro f
  exact (unif P).avg_comm (unif P) (fun p q => f (Y q,X p))

theorem Indep.of {X : P → A} {Y : P → B} (h : Indep X Y)
    {Z : P → C} {W : P → D}
    (hz : Factors Z X) (hw : Factors W Y) : Indep Z W := by
  obtain ⟨f,rfl⟩ := hz.extract
  obtain ⟨g,rfl⟩ := hw.extract
  change (law (fun p => (X p,Y p))).map (fun z => (f z.1, g z.2)) = _
  rw [show law _ = _ from h]
  rfl

theorem Indep.pull {X : P → A} {Y : P → B} (h : Indep X Y)
    {S : C → P} [Finite C] [Nonempty C] (hs : Uniform S) :
    Indep (fun p => X (S p)) (fun p => Y (S p)) := by
  rw [Indep, hs.map, hs.map, hs.map (fun p => (X p, Y p))]
  exact h

theorem Indep.uniform_pair [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    {X : P → A} {Y : P → B} (h : Indep X Y) (hx : Uniform X) (hy : Uniform Y) :
    Uniform (fun p => (X p,Y p)) := by
  rw [Uniform, show law _ = _ from h, show law X = _ from hx, show law Y = _ from hy,
    prod_unif]

theorem Indep.of_uniform [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    {X : P → A} {Y : P → B} (h : Uniform (fun p => (X p,Y p))) :
    Indep X Y := by
  have hx : Uniform X := h.comp Uniform.fst
  have hy : Uniform Y := h.comp Uniform.snd
  rw [Indep, show law _ = _ from h, show law X = _ from hx, show law Y = _ from hy, prod_unif]

theorem Indep.fst_snd [Finite A] [Nonempty A] [Finite B] [Nonempty B] :
    Indep (@Prod.fst A B) (@Prod.snd A B) :=
  Indep.of_uniform (Uniform.equiv (Equiv.refl _))

variable {T : I → Type*}

omit [Finite P] [Nonempty P] in

def join (X : ∀ i, P → T i) (s : Set I) (p : P) (i : s) : T i := X i p

def Mutual (X : ∀ i, P → T i) : Prop :=
  ∀ s, Indep (join X s) (join X sᶜ)

theorem Mutual.pull {X : ∀ i, P → T i} (h : Mutual X)
    {S : C → P} [Finite C] [Nonempty C] (hs : Uniform S) :
    Mutual (fun i p => X i (S p)) :=
  fun s => (h s).pull hs

theorem Mutual.of {X : ∀ i, P → T i} (h : Mutual X)
    {U : I → Type*} {Y : ∀ i, P → U i} (hy : ∀ i, Factors (Y i) (X i)) :
    Mutual Y := by
  have a (s) : Factors (join Y s) (join X s) :=
    fun _ _ h' => funext fun i => hy i (congrFun h' i)
  exact fun s => (h s).of (a s) (a sᶜ)

variable [Finite I] [∀ i, Finite (T i)] [∀ i, Nonempty (T i)]

theorem Mutual.pi : Mutual (fun i (p : ∀ i, T i) => p i) := by
  classical
  intro s
  apply Indep.of_uniform
  exact Uniform.equiv (Equiv.piEquivPiSubtypeProd (· ∈ s) T)

theorem Mutual.of_uniform {X : ∀ i, P → T i} (h : Uniform (fun p i => X i p)) :
    Mutual X :=
  .pull Mutual.pi h

end OAI.NumberTheory.RankCircuits.Leaf
end
end

-- OAI.NumberTheory.RankCircuits.Momentum.Homogeneous
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Momentum
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal RealInnerProductSpace Topology

def homogeneousLaw : Measure ℝ :=
  (volume.restrict (Ioi 0)).map scaleInv

lemma measurable_scaleInv : Measurable scaleInv := by
  unfold scaleInv
  fun_prop

lemma scaleInv_pos {r : ℝ} (hr : 0 < r) : 0 < scaleInv r := by
  unfold scaleInv
  positivity

lemma lt_scaleInv_iff {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    s < scaleInv r ↔ r < scaleInv s := by
  unfold scaleInv
  rw [lt_div_iff₀ hr, lt_div_iff₀ hs, mul_comm]

lemma homogeneousLaw_tail {s : ℝ} (hs : 0 < s) :
    homogeneousLaw (Ioi s) = ENNReal.ofReal (scaleInv s) := by
  rw [homogeneousLaw, Measure.map_apply measurable_scaleInv measurableSet_Ioi,
    Measure.restrict_apply (measurableSet_Ioi.preimage measurable_scaleInv)]
  have : scaleInv ⁻¹' Ioi s ∩ Ioi 0 = Ioo 0 (scaleInv s) := by
    ext r
    simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioo]
    rw [and_comm]
    exact and_congr_right fun hr => lt_scaleInv_iff hr hs
  rw [this, volume_Ioo, sub_zero]

lemma ae_pos_homogeneousLaw : ∀ᵐ r ∂homogeneousLaw, 0 < r := by
  rw [homogeneousLaw, ae_map_iff measurable_scaleInv.aemeasurable measurableSet_Ioi]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] using fun _ hr => scaleInv_pos hr

lemma eq_of_tail {μ ρ : Measure ℝ}
    (hμ : ∀ᵐ r ∂μ, 0 < r) (hρ : ∀ᵐ r ∂ρ, 0 < r)
    (hf : ∀ s, 0 < s → μ (Ioi s) < ∞)
    (he : ∀ s, 0 < s → μ (Ioi s) = ρ (Ioi s)) : μ = ρ := by
  let r (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have rpos n : 0 < r n := by unfold r; positivity
  have aux : Ioi 0 = ⋃ n, Ioi (r n) := by
    ext x
    simp only [mem_Ioi, mem_iUnion]
    exact ⟨exists_nat_one_div_lt, fun ⟨n,h⟩ => (rpos n).trans h⟩
  rw [← Measure.restrict_eq_self_of_ae_mem (s := Ioi 0) hμ,
    ← Measure.restrict_eq_self_of_ae_mem (s := Ioi 0) hρ,
    aux, Measure.restrict_iUnion_congr]
  intro n
  refine Measure.ext_of_generateFrom_of_cover (borel_eq_generateFrom_Ioi ℝ)
    (countable_singleton univ) isPiSystem_Ioi (by simp) ?_ ?_ ?_
  · rintro _ rfl; simpa using (hf _ (rpos n)).ne
  · rintro _ rfl _ ⟨s, rfl⟩
    simp [Ioi_inter_Ioi, he _ ((rpos n).trans_le (le_max_right s _))]
  · rintro _ rfl; simp [he _ (rpos n)]

lemma ae_pos_smul {μ : Measure ℝ} (c : ℝ≥0∞)
    (h : ∀ᵐ r ∂μ, 0 < r) : ∀ᵐ r ∂(c • μ), 0 < r := by
  rw [ae_iff] at *
  rw [Measure.smul_apply, h, smul_zero]

lemma tail_map {μ : Measure ℝ} {a : ℝ} (ha : 0 < a) (s : ℝ) :
    (μ.map (a * ·)) (Ioi s) = μ (Ioi (s / a)) := by
  rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]
  congr 1
  ext x; simp [div_lt_iff₀' ha]

lemma ae_pos_map {μ : Measure ℝ} {a : ℝ} (ha : 0 < a)
    (h : ∀ᵐ r ∂μ, 0 < r) : ∀ᵐ r ∂(μ.map (a * ·)), 0 < r := by
  rw [ae_map_iff (by fun_prop) measurableSet_Ioi]
  filter_upwards [h] using fun _ => mul_pos ha

instance : SFinite homogeneousLaw := by unfold homogeneousLaw; infer_instance

lemma map_homogeneousLaw {a : ℝ} (ha : 0 < a) :
    homogeneousLaw.map (a * ·) = ENNReal.ofReal a • homogeneousLaw := by
  refine eq_of_tail (ae_pos_map ha ae_pos_homogeneousLaw)
    (ae_pos_smul _ ae_pos_homogeneousLaw) ?_ ?_
  · intro s hs; rw [tail_map ha, homogeneousLaw_tail (div_pos hs ha)]; exact ENNReal.ofReal_lt_top
  · intro s hs
    rw [tail_map ha, homogeneousLaw_tail (div_pos hs ha), Measure.smul_apply,
      homogeneousLaw_tail hs, smul_eq_mul, ← ENNReal.ofReal_mul ha.le]
    congr 1
    unfold scaleInv
    field_simp

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma blend_map (μ : Measure ℝ) [SFinite μ] {f : ℝ → ℝ} (hf : Measurable f) :
    blend E (μ.map f) =
      (((stdGaussian E).prod μ).map
        (fun p : E × ℝ => f p.2 • p.1)).restrict {0}ᶜ := by
  unfold blend
  rw [← Measure.map_id (μ := stdGaussian E), Measure.map_prod_map _ _ measurable_id hf,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_id]
  rfl

lemma blend_smul (μ : Measure ℝ) [SFinite μ] (c : ℝ≥0∞) :
    blend E (c • μ) = c • blend E μ := by
  rw [blend, Measure.prod_smul_right, Measure.map_smul, Measure.restrict_smul, blend]
  exact (by fun_prop : Measurable (fun p : E × ℝ => p.2 • p.1)).aemeasurable

lemma map_blend {a : ℝ} (ha : a ≠ 0) (μ : Measure ℝ) [SFinite μ] :
    (blend E μ).map (a • ·) = blend E (μ.map (a * ·)) := by
  rw [blend_map E _ (by fun_prop), blend]
  have h : (a • ·) ⁻¹' {(0:E)}ᶜ = {0}ᶜ := by ext; simp [ha]
  conv => lhs; rw [← h, ← Measure.restrict_map (by fun_prop) (measurableSet_singleton _).compl]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def, mul_smul]

lemma Λ_eq_blend : Λ E = blend E homogeneousLaw :=
  (blend_map E _ measurable_scaleInv).symm

lemma map_Λ {a : ℝ} (ha : 0 < a) :
    (Λ E).map (a • ·) = ENNReal.ofReal a • Λ E := by
  rw [Λ_eq_blend, map_blend E ha.ne', map_homogeneousLaw ha, blend_smul]

lemma Λ_tail {s : ℝ} (hs : 0 < s) :
    Λ E {x | s < ‖x‖} =
      ENNReal.ofReal (∫ x : E, scaleInv s * ‖x‖ ∂stdGaussian E) := by
  have hm : MeasurableSet {x : E | s < ‖x‖} := measurableSet_lt measurable_const measurable_norm
  have hsub : {x : E | s < ‖x‖} ⊆ {0}ᶜ := by
    intro x hx h
    change x = 0 at h
    change s < ‖x‖ at hx
    rw [h, norm_zero] at hx
    exact hs.not_gt hx
  rw [Λ, Measure.restrict_apply hm, inter_eq_self_of_subset_left hsub,
    Measure.map_apply (by unfold scaleInv; fun_prop) hm,
    Measure.prod_apply (hm.preimage (by unfold scaleInv; fun_prop)), ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    ext x
    rw [Measure.restrict_apply ((hm.preimage (by unfold scaleInv; fun_prop)).preimage (by fun_prop)),
      ← sub_zero (scaleInv s * ‖x‖), ← volume_Ioo]
    congr 1
    ext r
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Ioi, mem_Ioo]
    rw [and_comm]
    refine and_congr_right fun hr => ?_
    rw [norm_smul, Real.norm_of_nonneg (scaleInv_pos hr).le]
    unfold scaleInv
    rw [div_mul_eq_mul_div, lt_div_iff₀ hr, div_mul_eq_mul_div, lt_div_iff₀ hs, mul_comm s]
  · exact IsGaussian.integrable_id.norm.const_mul _
  · exact Eventually.of_forall fun x => mul_nonneg (scaleInv_pos hs).le (norm_nonneg x)

lemma Λ_tail_lt_top {s : ℝ} (hs : 0 < s) :
    Λ E {x | s < ‖x‖} < ∞ := by
  rw [Λ_tail E hs]
  exact ENNReal.ofReal_lt_top

lemma Λ_singleton_zero : Λ E {0} = 0 := by
  rw [Λ, Measure.restrict_apply (measurableSet_singleton _)]
  simp

instance : SigmaFinite (Λ E) := by
  refine ⟨⟨⟨fun n => {0} ∪ {x | 1 / ((n:ℝ) + 1) < ‖x‖}, fun _ => trivial, ?_, ?_⟩⟩⟩
  · intro n
    refine (measure_union_le _ _).trans_lt ?_
    rw [Λ_singleton_zero, zero_add]
    exact Λ_tail_lt_top _ (by positivity)
  · refine eq_univ_of_forall fun x => mem_iUnion.mpr ?_
    by_cases hx : x = 0
    · exact ⟨0, Or.inl hx⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hx)
      exact ⟨n, Or.inr hn⟩

end OAI.NumberTheory.RankCircuits.Momentum
end
end

-- OAI.NumberTheory.RankCircuits.Momentum.Theta
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Momentum
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal RealInnerProductSpace Topology
namespace Theta

def c (n : ℕ) : ℝ := π * ((n:ℝ) + 1) ^ 2
def f (x : ℝ) (n : ℕ) : ℝ := exp (-(c n * x^2))
def T (x : ℝ) : ℝ := ∑' n, f x n
def D (x : ℝ) : ℝ := x⁻¹ - 2 * T x

variable {x : ℝ}

lemma three_le_c (n : ℕ) : 3 ≤ c n := by
  unfold c
  exact (pi_gt_three.le.trans <| le_mul_of_one_le_right pi_pos.le
    (one_le_pow₀ (by simp)))

lemma f_nonneg (x : ℝ) (n) : 0 ≤ f x n := (exp_pos _).le

lemma T_nonneg (x : ℝ) : 0 ≤ T x := tsum_nonneg (f_nonneg x)

lemma sum_f (hx : 0 < x) : HasSum (f x) (T x) := by
  suffices h : Summable (f x) from h.hasSum
  have h : exp (-(x^2)) < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  refine (summable_geometric_of_lt_one (exp_pos _).le h).of_nonneg_of_le (f_nonneg x) ?_
  intro n
  rw [f, ← exp_nat_mul, exp_le_exp, mul_neg, neg_le_neg_iff]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg x)
  calc (n:ℝ) ≤ (n + 1 : ℝ)^2 := by nlinarith
    _ ≤ c n := le_mul_of_one_le_left (sq_nonneg _) (by linarith [pi_gt_three])

lemma T_cont (hx : 0 < x) : ContinuousAt T x := by
  obtain ⟨y,hy,hyx⟩ := exists_between hx
  refine ContinuousOn.continuousAt (continuousOn_tsum (f := fun n x => f x n)
    (by intro n; unfold f; fun_prop) (sum_f hy).summable ?_) (Ici_mem_nhds hyx)
  intro n z hyz
  rw [Real.norm_of_nonneg (f_nonneg ..), f, f, exp_le_exp, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.le hyz _) (by linarith [three_le_c n])

lemma D_cont (hx : 0 < x) : ContinuousAt D x :=
  (continuousAt_id.inv₀ hx.ne').sub (continuousAt_const.mul (T_cont hx))

private lemma sum_ℤ (hx : 0 < x) :
    ∑' n : ℤ, exp (-π * x^2 * (n:ℝ)^2) = 1 + 2 * T x := by
  rw [two_mul, ← add_assoc]
  refine (HasSum.of_nat_of_neg_add_one ?_ ?_).tsum_eq
  · apply (hasSum_nat_add_iff' 1).mp
    simp
    convert! sum_f hx using 1
    ext n; unfold f c; ring_nf
  · push_cast
    convert! sum_f hx using 1
    ext n; unfold f c; ring_nf

lemma D_dual (hx : 0 < x) : D x = 1 - 2 * x⁻¹ * T x⁻¹ := by
  have h := tsum_exp_neg_mul_int_sq (show 0 < x^2 by positivity)
  rw [← sqrt_eq_rpow, sqrt_sq hx.le, show -π / x^2 = -π * x⁻¹^2 by ring,
    sum_ℤ hx, sum_ℤ (by positivity), one_div] at h
  unfold D
  linear_combination -h

private lemma deriv_f (x : ℝ) (n) : HasDerivAt (fun t => f t n) (-(2*c n*x*f x n)) x := by
  unfold f
  convert! (((hasDerivAt_pow 2 x).const_mul (c n)).neg.exp) using 1
  push_cast; simp only [Pi.neg_apply]; ring

private lemma anti_dual (n) : AntitoneOn (fun x => x * f x n) (Ici (1/2)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) (by unfold f; fun_prop) (by unfold f; fun_prop)
  intro x hx
  rw [((hasDerivAt_id' x).fun_mul (deriv_f x n)).deriv]
  have hx2 : 1/2 ≤ x := interior_subset hx
  have h : 1 ≤ 2*c n*x^2 := by
    calc (1:ℝ) ≤ 2*3*(1/2)^2 := by norm_num
      _ ≤ _ := by gcongr <;> linarith [three_le_c n]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (f_nonneg x n)]

private lemma D_small : AntitoneOn D (Ioc 0 2) := by
  intro x hx y hy h
  rw [D_dual hx.1, D_dual hy.1, mul_assoc, mul_assoc]
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine hasSum_le (fun n => anti_dual n ?_ ?_ (inv_anti₀ hx.1 h))
    ((sum_f (inv_pos.mpr hx.1)).mul_left _) ((sum_f (inv_pos.mpr hy.1)).mul_left _)
  · rw [mem_Ici, one_div]; exact inv_anti₀ hy.1 hy.2
  · rw [mem_Ici, one_div]; exact inv_anti₀ hx.1 hx.2

private def w (n : ℕ) : ℝ := (1/2) ^ (n + 1)
private lemma sum_w : HasSum w 1 := by
  unfold w
  simp_rw [pow_succ]
  convert! (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_right (1/2)
    using 1
  norm_num

private lemma exp_lower {y : ℝ} (hy : 0 ≤ y) : 2*y ≤ exp y := by
  calc 2*y ≤ exp 1 * exp (y-1) :=
          mul_le_mul (by linarith [add_one_le_exp 1]) (by linarith [add_one_le_exp (y-1)])
            hy (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

private lemma f_large (hx : 2 ≤ x) (n) :
    4 * x * (c n * x^2) * f x n ≤ exp (-x) * w n := by
  have xp : 0 < x := by linarith
  set A := c n * x^2
  have hA : 2 * (2*x + (n:ℝ) + 2) ≤ A := by
    unfold A c
    calc _ ≤ 6 * x * ((n:ℝ)+1) := by nlinarith [show (0:ℝ) ≤ n by positivity]
      _ = 3 * ((n:ℝ)+1) * (2*x) := by ring
      _ ≤ _ := by
        gcongr
        · exact pi_gt_three.le
        · nlinarith
        · nlinarith
  have Ap : 0 ≤ A := by linarith [show (0:ℝ) ≤ n by positivity]
  have h4 : 4 * x ≤ exp (1+x) := by
    rw [exp_add]
    nlinarith [exp_lower xp.le, exp_lower (by norm_num : (0:ℝ) ≤ 1)]
  calc 4 * x * A * exp (-A)
      ≤ exp (1+x) * exp (A/2) * exp (-A) := by
        gcongr
        linarith [exp_lower (by positivity : 0 ≤ A/2)]
    _ ≤ exp (-x) * exp (((n+1:ℕ):ℝ)*(-1)) := by
        rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]
        push_cast; linarith
    _ ≤ _ := by
        rw [exp_nat_mul, w]
        gcongr
        rw [exp_neg, one_div]
        exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp 1])

private lemma anti_w (n) : AntitoneOn (fun x => x⁻¹ * w n - 2 * f x n) (Ici 2) := by
  have d (x : ℝ) (hx : x ∈ Ici 2) :=
    ((hasDerivAt_inv (show x ≠ 0 by linarith [mem_Ici.mp hx])).mul_const (w n)).fun_sub
      ((deriv_f x n).const_mul 2)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    (fun x hx => (d x hx).continuousAt.continuousWithinAt)
    (fun x hx => (d x (interior_subset hx)).hasDerivWithinAt) ?_
  intro x hx
  have hx2 : 2 ≤ x := interior_subset hx
  have xp : 0 < x := by linarith
  have h := (f_large hx2 n).trans (mul_le_of_le_one_left
    (show 0 ≤ w n by unfold w; positivity) (exp_le_one_iff.mpr (neg_nonpos.mpr xp.le)))
  field_simp
  linarith only [h]

private lemma D_large : AntitoneOn D (Ici 2) := by
  have sum {x} (hx : x ∈ Ici 2) : HasSum (fun n => x⁻¹ * w n - 2 * f x n) (D x) := by
    simpa [D] using (sum_w.mul_left x⁻¹).sub
      ((sum_f (show 0 < x by linarith [mem_Ici.mp hx])).mul_left 2)
  exact fun _ hx _ hy h => hasSum_le (fun n => anti_w n hx hy h) (sum hy) (sum hx)

lemma D_anti : AntitoneOn D (Ioi 0) := by
  intro x hx y hy h
  rcases le_total 2 x with hx2 | hx2
  · exact D_large hx2 (hx2.trans h) h
  rcases le_total y 2 with hy2 | hy2
  · exact D_small ⟨hx,hx2⟩ ⟨hy,hy2⟩ h
  exact (D_large (show 2 ∈ Ici (2:ℝ) by simp) hy2 hy2).trans
    (D_small ⟨hx,hx2⟩ ⟨by norm_num,le_rfl⟩ hx2)

lemma T_large (hx : 2 ≤ x) : 2 * x * T x ≤ exp (-x) := by
  have xp : 0 < x := by linarith
  conv => rhs; rw [← mul_one (exp (-x))]
  refine hasSum_le ?_ ((sum_f xp).mul_left _) (sum_w.mul_left _)
  intro n
  apply le_trans _ (f_large hx n)
  apply mul_le_mul_of_nonneg_right _ (f_nonneg ..)
  have h : 1 ≤ c n * x^2 := one_le_mul_of_one_le_of_one_le
    (by linarith [three_le_c n]) (by nlinarith)
  nlinarith

lemma D_le_one (hx : 0 < x) : D x ≤ 1 := by
  rw [D_dual hx]
  exact sub_le_self _ (mul_nonneg (by positivity) (T_nonneg _))

lemma D_error (hx : 0 < x) (hx2 : 2 ≤ x⁻¹) :
    1 - D x ≤ exp (-x⁻¹) := by
  rw [D_dual hx, sub_sub_cancel]
  exact T_large hx2

lemma D_atTop : Tendsto D atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_inv_atTop_zero ?_ ?_
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
    unfold D
    rw [sub_nonneg, ← one_div, le_div_iff₀ (show 0 < x by linarith)]
    linarith [T_large hx, exp_le_one_iff.mpr (show -x ≤ 0 by linarith)]
  · exact Eventually.of_forall fun x => sub_le_self _ (mul_nonneg (by norm_num) (T_nonneg _))

lemma D_atZero : Tendsto D (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => exp (-x⁻¹)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp tendsto_inv_nhdsGT_zero
  have h' := (tendsto_const_nhds (x := (1:ℝ))).sub h
  rw [sub_zero] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h' tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,
      tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop (2:ℝ))]
      with x hx hx2 using sub_le_comm.mp (D_error hx hx2)
  · filter_upwards [self_mem_nhdsWithin] with x hx using D_le_one hx

end Theta
end OAI.NumberTheory.RankCircuits.Momentum
end
end

-- OAI.NumberTheory.RankCircuits.Over
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open scoped TensorProduct NumberField
open Module

abbrev Over (K R : Type*) [Field K] [CommRing R] := R ⊗[ℤ] 𝓞 K

namespace Over

variable {K R S T ι : Type*} [Field K] [CommRing R] [CommRing S] [CommRing T]

variable (K) in
def ofL : R →+* Over K R := algebraMap R (Over K R)

variable (R) in
def ofR : 𝓞 K →+* Over K R :=
  Algebra.TensorProduct.includeRight.toRingHom

def lift (f : R →+* S) (g : 𝓞 K →+* S) : Over K R →+* S :=
  (Algebra.TensorProduct.lift f.toIntAlgHom g.toIntAlgHom fun _ _ =>
    Commute.all _ _).toRingHom

lemma ofL_apply (x : R) : ofL K x = x ⊗ₜ 1 := by rfl
lemma ofR_apply (x : 𝓞 K) : ofR R x = 1 ⊗ₜ x := by rfl

@[simp] lemma lift_tmul (f : R →+* S) (g : 𝓞 K →+* S) (x y) :
    lift f g (x ⊗ₜ y) = f x * g y := by simp [lift]

@[simp] lemma lift_ofL (f : R →+* S) (g : 𝓞 K →+* S) (x) :
    lift f g (ofL K x) = f x := by simp [ofL_apply]

@[simp] lemma lift_ofR (f : R →+* S) (g : 𝓞 K →+* S) (y) :
    lift f g (ofR R y) = g y := by simp [ofR_apply]

lemma ofL_mul_ofR (x : R) (y : 𝓞 K) : ofL K x * ofR R y = x ⊗ₜ y := by
  simp [ofL_apply,ofR_apply]

def map (f : R →+* S) : Over K R →+* Over K S :=
  lift ((ofL K).comp f) (ofR S)

@[simp] lemma map_ofL (f : R →+* S) (x : R) : map f (ofL K x) = ofL K (f x) := by
  simp [map]

@[simp] lemma map_ofR (f : R →+* S) (y : 𝓞 K) : map f (ofR R y) = ofR S y := by
  simp [map]

@[simp] lemma map_tmul (f : R →+* S) (x : R) (y : 𝓞 K) :
    map f (x ⊗ₜ y) = f x ⊗ₜ y := by simp [map, ofL_mul_ofR]

lemma map_map (f : R →+* S) (g : S →+* T) (x : Over K R) :
    map g (map f x) = map (g.comp f) x := by
  induction x using OAI_S2Pin.TensorProduct.inductionWithZero <;> simp_all

@[simp] lemma map_id (x : Over K R) : map (RingHom.id _) x = x := by
  induction x using OAI_S2Pin.TensorProduct.inductionWithZero <;> simp_all

variable (b : Basis ι ℤ (𝓞 K))

def coord (i : ι) : Over K R →ₗ[R] R := (b.baseChange R).coord i

lemma coord_apply (i) (x : Over K R) :
    coord b i x = (b.baseChange R).repr x i := by rfl

lemma ext {x y : Over K R} (h : ∀ i, coord b i x = coord b i y) : x = y :=
  (b.baseChange R).repr.injective (Finsupp.ext h)

@[simp] lemma coord_tmul (i) (x : R) (y : 𝓞 K) :
    coord b i (x ⊗ₜ y) = x * (b.repr y i : R) := by
  rw [coord_apply,Basis.baseChange_repr_tmul,zsmul_eq_mul,mul_comm]

@[simp] lemma coord_ofR (i) (y : 𝓞 K) :
    coord b i (ofR R y) = (b.repr y i : R) := by simp [ofR_apply]

@[simp] lemma coord_ofL_mul (i) (r : R) (x : Over K R) :
    coord b i (ofL K r * x) = r * coord b i x := by
  rw [ofL, ← Algebra.smul_def,map_smul,smul_eq_mul]

@[simp] lemma coord_map (i) (f : R →+* S) (x : Over K R) :
    coord b i (map f x) = f (coord b i x) := by
  induction x using OAI_S2Pin.TensorProduct.inductionWithZero <;> simp_all

lemma surj [Finite ι] (c : ι → R) : ∃ x, ∀ i, coord b i x = c i := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨x,h⟩ := (b.baseChange R).equivFun.surjective c
  exact ⟨x,fun i => by simpa [coord_apply] using congrFun h i⟩

lemma expand [Fintype ι] (x : Over K R) :
    ∑ i, ofL K (coord b i x) * ofR R (b i) = x := by
  simpa only [Basis.baseChange_apply, coord_apply,ofR_apply,ofL, ← Algebra.smul_def]
    using (b.baseChange R).sum_repr x

lemma ofL_dvd [Finite ι] (r : R) (x : Over K R) :
    ofL K r ∣ x ↔ ∀ i, r ∣ coord b i x := by
  constructor
  · rintro ⟨x,rfl⟩
    simp
  · intro h
    choose c hc using h
    obtain ⟨y,hy⟩ := surj b c
    exact ⟨y,ext b (fun i => by rw [coord_ofL_mul,hy,hc])⟩

variable {α : Type*} [NumberField K]

private lemma pi_bijective : Function.Bijective
    (RingHom.pi (fun a : α => map (K := K) (Pi.evalRingHom (fun _ => R) a))) := by
  let b := Module.Free.chooseBasis ℤ (𝓞 K)
  constructor
  · intro x y h
    apply ext b
    intro i
    ext a
    have ha : map (Pi.evalRingHom _ a) x = map (Pi.evalRingHom _ a) y := congrFun h a
    replace ha := congrArg (coord b i) ha
    rw [coord_map,coord_map] at ha
    exact ha
  · intro x
    obtain ⟨y,hy⟩ := surj b (fun i a => coord b i (x a))
    refine ⟨y,funext fun a => ext b (fun i => ?_)⟩
    change coord b i (map _ y) = _
    rw [coord_map,hy]
    rfl

variable (K R α) in
def pi : Over K (α → R) ≃+* (α → Over K R) :=
  RingEquiv.ofBijective _ pi_bijective

lemma pi_apply (x : Over K (α → R)) (a : α) :
    (pi K R α) x a = map (Pi.evalRingHom _ a) x := by rfl

@[simp] lemma coord_pi_symm (x : α → Over K R) (i) :
    coord b i ((pi K R α).symm x) = fun a => coord b i (x a) := by
  obtain ⟨y,rfl⟩ := (pi K R α).surjective x
  ext a
  rw [RingEquiv.symm_apply_apply,pi_apply,coord_map]
  rfl

def lmap (f : R →+ S) : Over K R →+ Over K S :=
  (TensorProduct.map f.toIntLinearMap (.id : 𝓞 K →ₗ[ℤ] 𝓞 K)).toAddMonoidHom

omit [NumberField K] in
@[simp] lemma lmap_tmul (f : R →+ S) (x : R) (y : 𝓞 K) :
    lmap f (x ⊗ₜ y) = f x ⊗ₜ y := by simp [lmap]

omit [NumberField K] in
@[simp] lemma coord_lmap (f : R →+ S) (x : Over K R) (i) :
    coord b i (lmap f x) = f (coord b i x) := by
  induction x using OAI_S2Pin.TensorProduct.inductionWithZero with
  | tmul r y =>
    rw [lmap_tmul,coord_tmul,coord_tmul,mul_comm,mul_comm r,
      ← zsmul_eq_mul, ← zsmul_eq_mul,map_zsmul]
  | _ => simp_all

end Over

end OAI.NumberTheory.RankCircuits
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.Local.Box
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

variable {R : Type} [CommRing R] {x y z a b : R}

def box (x y : R) : Ideal R := Ideal.span {x, y}

lemma box_comm (x y : R) : box x y = box y x := by
  unfold box; rw [Set.pair_comm]

lemma box_left (x y : R) : x ∈ box x y := Ideal.subset_span (by simp)
lemma box_right (x y : R) : y ∈ box x y := Ideal.subset_span (by simp)

lemma box_le {I : Ideal R} (hx : x ∈ I) (hy : y ∈ I) : box x y ≤ I :=
  by rw [box, Ideal.span_le]; exact Set.pair_subset_iff.mpr ⟨hx,hy⟩

lemma box_of_dvd (y : R) (h : x ∣ z) : z ∈ box x y :=
  Ideal.mem_of_dvd (box x y) h (box_left x y)

lemma box_of_dvd_right (x : R) (h : y ∣ z) : z ∈ box x y :=
  box_comm y x ▸ box_of_dvd x h

lemma box_mono (h : x ∣ a) (k : y ∣ b) : box a b ≤ box x y :=
  box_le (box_of_dvd _ h) (box_of_dvd_right _ k)

lemma mem_box : z ∈ box x y ↔ ∃ a b, z = x*a + y*b := by
  simp only [box, Ideal.mem_span_pair, mul_comm _ x, mul_comm _ y, eq_comm]

lemma mul_box (a : R) (h : z ∈ box x y) : a*z ∈ box x (a*y) := by
  obtain ⟨b,c,rfl⟩ := mem_box.mp h
  exact mem_box.mpr ⟨a*b,c,by ring⟩

structure Bi (x y : R) : Prop where
  left : IsRegular x
  right : IsRegular y
  cancel {z : R} : x ∣ y*z → x ∣ z

lemma Bi.symm (h : Bi x y) : Bi y x := by
  refine ⟨h.right,h.left,?_⟩
  rintro z ⟨a,e⟩
  obtain ⟨b,rfl⟩ := h.cancel (show x ∣ y*a from e ▸ dvd_mul_right ..)
  exact ⟨b, h.left.left (by linear_combination e)⟩

lemma Bi.dvd (h : Bi x y) (hx : x ∣ z) (hy : y ∣ z) : x*y ∣ z := by
  obtain ⟨a,rfl⟩ := hx
  exact mul_dvd_mul dvd_rfl (h.symm.cancel hy)

lemma Bi.box_cancel (h : Bi x y) : y*z ∈ box x (y*a) ↔ z ∈ box x a := by
  refine ⟨fun H => ?_, mul_box y⟩
  obtain ⟨b,c,e⟩ := mem_box.mp H
  obtain ⟨d,ed⟩ := h.cancel (show x ∣ y*(z-a*c) from ⟨b,by linear_combination e⟩)
  exact mem_box.mpr ⟨d,c,by linear_combination ed⟩

lemma bi_prime (p : Prime x) (hx : IsRegular x) (hy : IsRegular y) (h : ¬ x ∣ y) :
    Bi x y :=
  ⟨hx,hy,fun k => (p.dvd_or_dvd k).resolve_left h⟩

lemma Bi.mul (h : Bi x y) (k : Bi x z) : Bi x (y*z) :=
  ⟨h.left,h.right.mul k.right, fun e => k.cancel (h.cancel (by rwa [← mul_assoc]))⟩

lemma bi_one (hx : IsRegular x) : Bi x 1 :=
  ⟨hx,isRegular_one,fun e => by simpa using e⟩

lemma Bi.pow (h : Bi x y) (n : ℕ) : Bi x (y^n) := by
  induction n with
  | zero => rw [pow_zero]; exact bi_one h.left
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma Bi.powers (h : Bi x y) (n m : ℕ) : Bi (x^n) (y^m) :=
  (h.symm.pow n).symm.pow m

variable {ι : Type} {s : Finset ι} {f : ι → R}

lemma bi_prod (hx : IsRegular x) (h : ∀ i ∈ s, Bi x (f i)) :
    Bi x (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact bi_one hx
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact h.1.mul (ih h.2)

def mult (x y : R) := rix (box x y) ⊤

lemma mult_comm (x y : R) : mult x y = mult y x := by
  unfold mult; rw [box_comm]

lemma mult_one (x : R) : mult x 1 = 1 :=
  rix_of_le fun a _ => box_of_dvd_right x (one_dvd a)

lemma Bi.mult_mul (h : Bi x y) (z : R) :
    mult x (y*z) = mult x y * mult x z := by
  unfold mult
  have k := box_mono (dvd_refl x) (dvd_mul_right y z)
  rw [← rix_mul k le_top, mul_comm]
  refine congrArg (_ * ·) ?_
  symm
  refine rix_via (y • LinearMap.id) (fun _ _ => h.box_cancel.symm)
    (fun a _ => box_of_dvd_right _ (dvd_mul_right y a)) ?_
  intro w hw
  obtain ⟨a,b,rfl⟩ := mem_box.mp hw
  exact ⟨b, trivial, show x*a+y*b-y*b ∈ _ by
    rw [add_sub_cancel_right]; exact box_of_dvd _ (dvd_mul_right ..)⟩

lemma Bi.mult_pow (h : Bi x y) (n : ℕ) : mult x (y^n) = mult x y ^ n := by
  induction n with
  | zero => simp [mult_one]
  | succ n ih => rw [pow_succ', h.mult_mul, ih, pow_succ']

lemma Bi.mult_powers (h : Bi x y) (n m : ℕ) :
    mult (x^n) (y^m) = mult x y ^ (n*m) := by
  rw [(h.symm.pow n).symm.mult_pow, mult_comm, h.symm.mult_pow, mult_comm, pow_mul]

lemma mult_prod (h : ∀ i ∈ s, Bi x (f i)) :
    mult x (∏ i ∈ s, f i) = ∏ i ∈ s, mult x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mult_one]
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hi, Finset.prod_insert hi, h.1.mult_mul, ih h.2]

end OAI.NumberTheory.RankCircuits.WPrism
end
end

-- OAI.NumberTheory.RankCircuits.Spectrum.Action
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectrum

open Set Scene
open scoped RealInnerProductSpace Pointwise

structure Frame (S : Scene) where
  E : Type
  [nag : NormedAddCommGroup E]
  [ips : InnerProductSpace ℝ E]
  [fd : FiniteDimensional ℝ E]
  [ms : MeasurableSpace E]
  [bs : BorelSpace E]
  apt : S.Apt E

instance cabLaunchInst0029x1 : (fun {t : Sort _} (_ : t) => t) (@Frame.nag) := @Frame.nag
instance cabLaunchInst0029x2 : (fun {t : Sort _} (_ : t) => t) (@Frame.ips) := @Frame.ips
instance cabLaunchInst0029x3 : (fun {t : Sort _} (_ : t) => t) (@Frame.fd) := @Frame.fd
instance cabLaunchInst0029x4 : (fun {t : Sort _} (_ : t) => t) (@Frame.ms) := @Frame.ms
instance cabLaunchInst0029x5 : (fun {t : Sort _} (_ : t) => t) (@Frame.bs) := @Frame.bs

variable {S : Scene}

def Frame.ofApt {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (a : S.Apt E) : Frame S where
  E := E
  apt := a

instance : Nonempty (Frame S) := ⟨Frame.ofApt (Classical.ofNonempty : S.Apt ℝ)⟩

abbrev Frame.M (F : Frame S) := FloorSpace F.E
abbrev Frame.H (F : Frame S) : F.M := Scene.up F.E
abbrev Frame.site (F : Frame S) (x : F.M) := F.apt.site x

structure IsCut {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Set E) (x : E) (b : ℝ) : Prop where
  cell : IsCell U
  dir : x ≠ 0
  allowed : 0 ∈ U → b ≠ 0

namespace IsCut

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set E} {x : E} {b : ℝ}

lemma left (h : IsCut U x b) : IsCell (U ∩ half x b) :=
  h.cell.cut _ _ h.dir h.allowed

lemma flip (h : IsCut U x b) : IsCut U (-x) (-b) :=
  ⟨h.cell, neg_ne_zero.mpr h.dir, fun h0 => neg_ne_zero.mpr (h.allowed h0)⟩

lemma smul (h : IsCut U x b) {t : ℝ} (ht : 0 < t) : IsCut (t • U) x (t * b) := by
  refine ⟨h.cell.smul ht, h.dir, fun h0 => mul_ne_zero ht.ne' (h.allowed ?_)⟩
  rw [← smul_mem_smul_set_iff₀ ht.ne', smul_zero]
  exact h0

end IsCut

inductive Tandem (both : Bool) (F G : Frame S) :
    Set F.M → Set G.M → Prop
| univ : Tandem both F G univ univ
| cut {U V} (h : Tandem both F G U V) {x y b}
    (lx : IsCut U x b) (ly : IsCut V y b)
    (e : F.site x = G.site y)
    (e' : both = true → F.site (-x) = G.site (-y)) :
    Tandem both F G (U ∩ half x b) (V ∩ half y b)

namespace Tandem

variable {both : Bool} {F G : Frame S} {U : Set F.M} {V : Set G.M}

lemma symm (h : Tandem both F G U V) : Tandem both G F V U := by
  induction h with
  | univ => exact .univ
  | cut _ hx hy e e' ih => exact ih.cut hy hx e.symm (fun b => (e' b).symm)

lemma cell (h : Tandem both F G U V) : IsCell U := by
  cases h with
  | univ => exact .univ
  | cut _ hx => exact hx.left

lemma oneSided (h : Tandem both F G U V) : Tandem false F G U V := by
  induction h with
  | univ => exact .univ
  | cut _ hx hy e _ ih => exact ih.cut hx hy e (by simp)

lemma smul (h : Tandem both F G U V) {t : ℝ} (ht : 0 < t) :
    Tandem both F G (t • U) (t • V) := by
  induction h with
  | univ => rw [smul_set_univ₀ ht.ne', smul_set_univ₀ ht.ne']; exact .univ
  | cut _ hx hy e e' ih =>
    rw [smul_set_inter₀ ht.ne', smul_set_inter₀ ht.ne',
        half_smul _ _ ht, half_smul _ _ ht]
    exact ih.cut (hx.smul ht) (hy.smul ht) e e'

end Tandem

structure Action (S : Scene) (K : Type*) (A : Type*) [CommRing K] [CommRing A] [Algebra K A] where

  e (F : Frame S) (U : Set F.M) : A →ₗ[K] A
  univ (F : Frame S) (a) : e F univ a = a
  empty (F : Frame S) (a) : e F ∅ a = 0
  cut (F : Frame S) {U : Set F.M} {x b} (h : IsCut U x b) (a) :
    e F (U ∩ half x b) a + e F (U ∩ half (-x) (-b)) a = e F U a
  inter (F : Frame S) {U V : Set F.M} (hU : IsCell U) (hV : IsCell V) (a) :
    e F U (e F V a) = e F (U ∩ V) a
  one (F : Frame S) {U : Set F.M} (hU : IsCell U) (h0 : 0 ∈ U) : e F U 1 = 1
  one_zero (F : Frame S) {U : Set F.M} (hU : IsCell U) (h0 : 0 ∉ U) : e F U 1 = 0
  mul (F : Frame S) {U V W : Set F.M} (hU : IsCell U) (hV : IsCell V)
      (hW : IsCell W) (h : U + V ⊆ W)
      {a b} (ha : e F U a = a) (hb : e F V b = b) :
    e F W (a*b) = a*b
  cross {F G : Frame S} {U : Set F.M} {V : Set G.M} (h : Tandem false F G U V)
      {a} (ha : e F U a = a) : e G V a = a

namespace Action

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
  (p : Action S K A) (F : Frame S) {U V : Set F.M}

lemma idempotent (h : IsCell U) (a) : p.e F U (p.e F U a) = p.e F U a := by
  rw [p.inter F h h, inter_self]

lemma disjoint_range (hU : IsCell U) (hV : IsCell V)
    (h : Disjoint U V) {a : A} (ha : p.e F V a = a) :
    p.e F U a = 0 := by
  rw [← ha, p.inter F hU hV, disjoint_iff_inter_eq_empty.mp h, p.empty]

lemma cross_eq {F G : Frame S} {U : Set F.M} {V : Set G.M}
    (h : Tandem true F G U V) (a) : p.e F U a = p.e G V a := by
  induction h with
  | univ => rw [p.univ, p.univ]
  | @cut U V h x y b hx hy e e' ih =>
    have h1 := (h.cut hx hy e e').oneSided
    have h2 := h.oneSided.cut hx.flip hy.flip (e' rfl) (by simp)
    have aux : p.e F (U ∩ half x b) a = p.e F (U ∩ half x b) (p.e F U a) := by
      rw [p.inter F hx.left hx.cell, inter_eq_left.mpr inter_subset_left]
    rw [aux, ih, ← p.cut G hy, map_add, p.cross h1.symm (p.idempotent G hy.left a)]
    have hd : Disjoint (U ∩ half x b) (U ∩ half (-x) (-b)) :=
      disjoint_left.mpr (by simp; exact fun _ _ h _ => h.le)
    rw [p.disjoint_range F hx.left hx.flip.left hd (p.cross h2.symm (p.idempotent G hy.flip.left a)),
        (add_zero)]

end Action
end OAI.NumberTheory.RankCircuits.Spectrum
end
end

-- OAI.NumberTheory.RankCircuits.Torque.Probe.Spin
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze

open NSA Growth Square EC

namespace Keys
open Matrix

lemma chip_norm {E : Env} (j : Job E) (q b : Board j) {p} (v : FinEmb j.K p) :
    ‖v (chip j q b)‖ = 1 :=
  Spectral.abs_chi (tone j) (Place.fin ⟨_,v⟩).abs b q

lemma chip_spin {E : Env} {j : Job E} {S L : Type}
    [Fintype S] [Fintype L] [DecidableEq (S × L)] [ff : Fintype (S × L)] (a : Action j L)
    (p : Nat.Primes) :
    ∃ (d : L → Board j) (M N : Matrix (S × L) (S × L) j.K),
      (∀ (v : FinEmb j.K p) i j, ‖v (M i j)‖ ≤ 1) ∧
      (∀ (v : FinEmb j.K p) i j, ‖v (N i j)‖ ≤ 1) ∧
      M * N = ((Nat.card (Board j) : j.K) • (1 : Matrix _ _ _)) ∧
      (∀ (q : Board j) (k : S → ℤ),
        Pas.bundle (fun s => mat a (chip j (k s • q))) * M =
          M * diagonal (fun i : S × L => chip j q (d i.2) ^ k i.1)) ∧
      (∀ B, Pas.strand L B * M = M * Pas.strand L B) := by
  classical
  obtain rfl : ff = instFintypeProd S L := Subsingleton.elim ..
  obtain ⟨d,M,N,h,u,_,w⟩ := a.diagonalize (tone_perfect j)
  have vn (v : FinEmb j.K p) : IsNonarchimedean (Place.fin ⟨_,v⟩).abs := by
    intro x y
    change ‖v (x+y)‖ ≤ max ‖v x‖ ‖v y‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max _ _
  refine ⟨fun i => (d i).2,Pas.bundle (fun _ => M),Pas.bundle (fun _ => N), ?_,?_,?_,?_,?_⟩
  · intro v i j
    rw [Pas.bundle_apply]
    split
    · exact (w _ (vn v) ..).1
    · simp
  · intro v i j
    rw [Pas.bundle_apply]
    split
    · exact (w _ (vn v) ..).2
    · simp
  · rw [← Pas.bundle_mul, Nat.card_eq_fintype_card]
    ext ⟨s,i⟩ ⟨t,k⟩
    by_cases hst : s = t <;> by_cases hik : i = k <;> simp [Pas.bundle_apply,u,Matrix.one_apply,hst,hik]
  · intro q k
    have e (s) := h (fun u => chip j (k s • q) u.2)
    simp only [Function.comp_def, chip, Bichar.zsmul_right] at e
    rw [← Pas.bundle_mul]
    ext ⟨s,i⟩ ⟨t,k⟩
    rw [Pas.bundle_apply, mul_diagonal, Pas.bundle_apply]
    simp only [mat_eq, chip, Bichar.zsmul_right,e]
    split
    · subst t; rw [mul_diagonal]
    · rw [zero_mul]
  · intro B; exact Pas.strand_slide _ _ _ (by intros; rfl)

end Keys

variable (z : Archive)

def core : Arr z.main.L (Rest z) := ipack (fun i => isnd i)

def charge (k : Steps z) : Arr z.main.L (fixed ℤ) := ipack (fun i => k (ifst i))

namespace Torch
variable {z}
variable (T : Torch z)

def wave (d : Arr (Rest z) (Sensor z.E)) :
    Arr (Rest z) (Arr z.main.k.Gal z.main.k.K) :=
  ipack (fun i => ipack (fun σ => chip (gauge T.y σ) (d i)))

open NSA.Pin21
private theorem packeq {A B : Obj} {f : A → B} (g : Arr A B)
    (e : ∀ i, f i = g i) : ipack f = g := by
  apply arr_ext
  intro i
  exact (ipack_apply_of_internal (show IsInternal f from ⟨g,funext e⟩) i).trans (e i)
private def line (z : Archive) : Arr z.main.L (Rest z) := by
  refine (im (ad (ad start z.Spect) (Rest z)) _).pick ?_
  rintro ⟨⟨_,S⟩,L⟩
  exact fun i => i.2
private def volt (z : Archive) (k : Steps z) : Arr z.main.L (fixed ℤ) := by
  refine (im (ad (ad (ad start z.Spect) (Rest z)) k) _).pick ?_
  rintro ⟨⟨⟨_,S⟩,L⟩,a⟩
  exact fun i => a i.1
private def signal (d : Arr (Rest z) (Sensor z.E)) :
    Arr (Rest z) (Arr z.main.k.Gal z.main.k.K) := by
  refine (im (ad (ad (ad (ad start (job z.E)) (Rest z)) T.y) d) _).pick ?_
  rintro ⟨⟨⟨⟨_,j⟩,L⟩,y⟩,a⟩
  exact fun i σ => Keys.chip j (Keys.gauge j y σ) (a i)
private lemma eq_line (z : Archive) : core z = line z := by
  apply packeq
  intro i
  exact (ask (ad (ad (ad start z.Spect) (Rest z)) i) _).use fun _ => rfl
private lemma eq_volt (z : Archive) (k : Steps z) : charge z k = volt z k := by
  apply packeq
  intro i
  exact (ask (ad (ad (ad (ad start z.Spect) (Rest z)) k) i) _).use fun _ => rfl
set_option maxHeartbeats 2000000 in
private lemma eq_signal (d : Arr (Rest z) (Sensor z.E)) : T.wave d = T.signal d := by
  apply packeq
  intro i
  apply packeq
  intro σ
  exact (ask (ad (ad (ad (ad (ad (ad start (job z.E)) (Rest z)) T.y) d) i) σ) _).use fun _ => rfl
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
open Square.NF
set_option maxHeartbeats 1500000 in
private theorem rep_spin_brMul {j : Stage}
    {k : Hy StationField} {ak : (i : Sample) → StationField} (hk : Rep j k ak)
    {P : Obj.{0}} {aP : (i : Sample) → Type 0} (hP : Rep j P aP)
    {I : Obj.{0}} {aI : (i : Sample) → Type 0} (hI : Rep j I aI)
    {x : Arr P (NF.mat k I I)} {ax : (i : Sample) → (aP i) → Matrix (aI i) (aI i) (ak i).K} (hx : Rep j x ax)
    {y : Arr P (NF.mat k I I)} {ay : (i : Sample) → (aP i) → Matrix (aI i) (aI i) (ak i).K} (hy : Rep j y ay)
    (h : IsHFinite I) (ah : ∀ i, Finite (aI i)) :
    Rep j (brMul k P I x y h) (fun i => (letI := (ah i); letI := Fintype.ofFinite (aI i); (ax i)*(ay i))) :=
  rep_read _ _ _ _ _ _ _ (models_assumeProof ((ρ : ((ρ : ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Type 0))) × (ρ.1.2 → Matrix ρ.2 ρ.2 ρ.1.1.2.K))) × (ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K)) (fun ρ => Finite ρ.1.1.2) (IsHFinite I) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk) hP) hI) hx) hy))
open Filter
private def fiber {E:EC.Env} (j:Job E) (S L:Type) (s:Finite S) (l:Finite L)
    (a:Keys.Action j L) (y:Fin E.r → Z) (p:Nat.Primes) : Prop := by
  letI := s
  letI := l
  letI := Fintype.ofFinite (S × L)
  letI := Classical.typeDecidableEq (S × L)
  exact ∃ (d:L → Keys.Board j) (M N : Matrix (S × L) (S × L) j.K),
    (∀ (v : FinEmb j.K p) i j, ‖v (M i j)‖ ≤ 1) ∧
    (∀ (v : FinEmb j.K p) i j, ‖v (N i j)‖ ≤ 1) ∧
    M * N = (Nat.card (Keys.Board j) : j.K) • (1 : Matrix _ _ _) ∧
    (∀ k:S → ℤ,
      (fun σ => Pas.bundle (fun i => Keys.mat a (Keys.chip j (k i • Keys.gauge j y σ)))) *
        (fun _ : j.Gal => M) =
        (fun _ : j.Gal => M) *
          fun σ => Matrix.diagonal (fun i : S × L => Keys.chip j (Keys.gauge j y σ) (d i.2) ^ k i.1)) ∧
    ∀ B:Matrix S S ℤ, Pas.strand L (Pas.icast j.K B) * M = M * Pas.strand L (Pas.icast j.K B)
private lemma fiberOk {E:EC.Env} (j:Job E) (S L:Type) (s:Finite S) (l:Finite L)
    (a:Keys.Action j L) (y:Fin E.r → Z) (p:Nat.Primes) : fiber j S L s l a y p := by
  letI := s
  letI := l
  letI := Fintype.ofFinite S
  letI := Fintype.ofFinite L
  letI := Classical.typeDecidableEq (S × L)
  obtain ⟨d,M,N,h,e,D,F,G⟩ := Keys.chip_spin (S:=S) (ff:=Fintype.ofFinite (S × L)) a p
  refine ⟨d,M,N,h,e,D,?_,fun B => G (Pas.icast j.K B)⟩
  intro k
  funext σ
  exact F (Keys.gauge j y σ) k
private lemma seenField {j:Stage} {J:Sample → Job z.E} (h:Rep j (job z.E) J) :
    Rep j (field z.E) (fun i => Job.nf (J i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h)
private lemma seenSensor {j:Stage} {J:Sample → Job z.E} (h:Rep j (job z.E) J) :
    Rep j (Sensor z.E) (fun i => Keys.Board (J i)) := by
  have r : Rep j (masterN z.E) (fun i => (J i).d) := rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h)
  exact rep_arr (rep_std j (Keys.Button z.E)) (rep_hgrid r)
set_option maxHeartbeats 1150000 in
private lemma seenKeys {j:Stage} {J:Sample → Job z.E} {L:Sample → Type}
    (h:Rep j (job z.E) J) (l:Rep j (Rest z) L) :
    Rep j (console z.E (Rest z)) (fun i => Keys.Action (J i) (L i)) :=
  rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) l)
set_option maxHeartbeats 1150000 in
private lemma seenIntegral {j:Stage} {k:NF} {K:Sample → StationField}
    {p:HPrime} {P:Sample → Nat.Primes} {U:Obj.{0}} {L:Sample → Type}
    {M:k.mat U U} {A:∀ i,Matrix (L i) (L i) (K i).K}
    (g:Rep j k K) (u:Rep j U L) (r:Rep j p P) (a:Rep j M A) :
    Tr j (k.IntegralAt p M) (fun i => ∀ (v:FinEmb (K i).K (P i)) m n, ‖v (A i m n)‖ ≤ 1) :=
  tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty g) r) u) u) a)

section
variable {j:Stage} {J:Sample → Job z.E} {S L:Sample → Type}
   {A:∀ i, Keys.Action (J i) (L i)}
   {Y:Sample → (Fin z.E.r → Z)}
   {d:Arr (Rest z) (Sensor z.E)} {D:∀ i,L i → Keys.Board (J i)}
   {k:Steps z} {R:∀ i,S i → ℤ}
   {B:Pas.zMat z.Spect} {Q:∀ i,Matrix (S i) (S i) ℤ}
set_option maxHeartbeats 1150000 in
private lemma seenBranch
   (g:Rep j (job z.E) J) (s:Rep j z.Spect S) (l:Rep j (Rest z) L)
   (a:Rep j T.keys A) (y:Rep j T.y Y) (r:Rep j k R) :
   Rep j (T.branch (T.pivot k))
    (fun i (σ:(J i).Gal) => Pas.bundle (fun m => Keys.mat (A i)
      (Keys.chip (J i) (R i m • Keys.gauge (J i) (Y i) σ)))) := by
  have w:Rep j (T.pivot k) (fun i (σ:(J i).Gal) m =>
      Keys.chip (J i) (R i m • Keys.gauge (J i) (Y i) σ)) :=
    rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty g) s) y) r)
  exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty g) s) l) a) w)
set_option maxHeartbeats 1150000 in
private lemma seenSpin
   (g:Rep j (job z.E) J) (s:Rep j z.Spect S) (l:Rep j (Rest z) L)
   (y:Rep j T.y Y) (b:Rep j d D) (r:Rep j k R) :
   Rep j (z.main.spin (T.signal d) (line z) (volt z k))
    (fun i (σ:(J i).Gal) => by
      letI := Classical.typeDecidableEq (S i × L i)
      exact Matrix.diagonal (fun m:S i × L i =>
        Keys.chip (J i) (Keys.gauge (J i) (Y i) σ) (D i m.2) ^ R i m.1)) := by
  have w:Rep j (T.signal d) (fun i m (σ:(J i).Gal) =>
      Keys.chip (J i) (Keys.gauge (J i) (Y i) σ) (D i m)) :=
    rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty g) l) y) b)
  have v:Rep j (volt z k) (fun i (m:S i × L i) => R i m.1) :=
    rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty s) l) r)
  have u:Rep j (line z) (fun i (m:S i × L i) => m.2) :=
    rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty s) l)
  have h := seenField (z:=z) g
  have m := rep_prod s l
  unfold Square.Params.spin
  refine rep_read ((ρ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × ((ρ.2) → Gal((((ρ.1).1).2).K/ℚ) → (((ρ.1).1).2).K)) × ((((ρ.1).1).2) → ((ρ.1).2))) × (((((ρ.1).1).1).2) → ℤ)) _ _ _ _ _ (fun i =>
    ⟨⟨⟨⟨⟨⟨(),Job.nf (J i)⟩,S i × L i⟩,L i⟩,
      fun n (σ:(J i).Gal) => Keys.chip (J i) (Keys.gauge (J i) (Y i) σ) (D i n)⟩,
      fun n:S i × L i => n.2⟩,fun n:S i × L i => R i n.1⟩) ?_
  exact (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) m) l) w) u) v)
set_option maxHeartbeats 1150000 in
private lemma seenHawser
   (g:Rep j (job z.E) J) (s:Rep j z.Spect S) (l:Rep j (Rest z) L)
   (b:Rep j B Q) :
   Rep j (z.k.hawser (Rest z) B)
    (fun i => Pas.strand (L i) (Pas.icast (J i).K (Q i))) := by
  have h := seenField (z:=z) g
  let U : z.k.mat z.Spect z.Spect := by
    refine (im (ad (ad (ad start z.k) z.Spect) B) _).pick ?_
    rintro ⟨⟨⟨_,k⟩,S⟩,P⟩
    exact Pas.icast k.K P
  have f: Rep j U (fun i => Pas.icast (J i).K (Q i)) := by
    unfold U Image.pick
    refine rep_read ((ρ : (_ : (_ : Unit) × StationField) × Type) × Matrix ρ.2 ρ.2 ℤ)
      _ _ _ _ _ (fun i => ⟨⟨⟨(),Job.nf (J i)⟩,S i⟩,Q i⟩) ?_
    exact (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) s) b)
  change Rep j (z.k.strand (Rest z) U) _
  unfold Square.NF.strand Image.pick
  refine rep_read ((ρ : (_ : (_ : (_ : Unit) × StationField) × Type) × Type) ×
    Matrix ρ.1.2 ρ.1.2 ρ.1.1.2.K) _ _ _ _ _
    (fun i => ⟨⟨⟨⟨(),Job.nf (J i)⟩,S i⟩,L i⟩,Pas.icast (J i).K (Q i)⟩) ?_
  exact (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) s) l) f)
end

set_option maxHeartbeats 1800000 in
private lemma spinTr (p:HPrime)
    {j:Stage} {J:Sample → Job z.E} {S L:Sample → Type}
    {A:∀ i, Keys.Action (J i) (L i)} {Y:Sample → (Fin z.E.r → Z)} {P:Sample → Nat.Primes}
    (g:Rep j (job z.E) J) (hs:Rep j z.Spect S) (hl:Rep j (Rest z) L)
    (ha:Rep j T.keys A) (hy:Rep j T.y Y) (hp:Rep j p P)
    (ss:∀ i,Finite (S i)) (ll:∀ i,Finite (L i)) :
    Tr j (
    ∃ d, ∃ M N : z.main.mat,
      z.main.k.IntegralAt p M ∧
      z.main.k.IntegralAt p N ∧
      M * N = z.main.natMat (groupOrder z.E) ∧
      (∀ k,
        T.branch (T.pivot k) * z.main.vert M =
          z.main.vert M * z.main.spin (T.signal d) (line z) (volt z k)) ∧
      (∀ B : Pas.zMat z.Spect, z.k.hawser (Rest z) B * M = M * z.k.hawser (Rest z) B))
    (fun i => fiber (J i) (S i) (L i) (ss i) (ll i) (A i) (Y i) (P i)) := by
  have hm := rep_mat (seenField (z:=z) g) (rep_prod hs hl) (rep_prod hs hl)
  unfold fiber
  refine tr_ex _ _ _ _ (rep_arr hl (seenSensor (z:=z) g)) ?_
  intro d r D hd
  refine tr_ex _ _ _ _ (hm.reidx r) ?_
  intro M u X hx
  refine tr_ex _ _ _ _ ((hm.reidx r).reidx u) ?_
  intro N v W hw
  replace g := g.reidx r
  replace hs := hs.reidx r
  replace hl := hl.reidx r
  replace ha := ha.reidx r
  replace hy := hy.reidx r
  replace hp := hp.reidx r
  replace g := g.reidx u
  replace hs := hs.reidx u
  replace hl := hl.reidx u
  replace ha := ha.reidx u
  replace hy := hy.reidx u
  replace hp := hp.reidx u
  replace g := g.reidx v
  replace hs := hs.reidx v
  replace hl := hl.reidx v
  replace ha := ha.reidx v
  replace hy := hy.reidx v
  replace hp := hp.reidx v
  replace hd := hd.reidx u
  replace hd := hd.reidx v
  replace hx := hx.reidx v

  have hk := seenField (z:=z) g
  have hL := rep_prod hs hl
  have fin i := finPair23 (ss (r (u (v i)))) (ll (r (u (v i))))
  have b := (inferInstance : HFinite z.main.L).out
  refine tr_and _ _ _ _ (seenIntegral hk hL hp hx) ?_
  refine tr_and _ _ _ _ (seenIntegral hk hL hp hw) ?_
  refine tr_and _ _ _ _ ?_ ?_
  · exact (rep_mmul hk hL hL hL hx hw b fin).eq_iff
      (rep_matrixSMul hk hL hL (rep_nn hk (rep_hcard (seenSensor (z:=z) g))) (rep_matrixOne hk hL))
  refine tr_and _ _ _ _ ?_ ?_
  · refine tr_all _ _ _ _ (rep_arr hs (rep_std v.stage ℤ)) ?_
    intro k w R hr
    have a := T.seenBranch (g.reidx w) (hs.reidx w) (hl.reidx w) (ha.reidx w) (hy.reidx w) hr
    have c := T.seenSpin (g.reidx w) (hs.reidx w) (hl.reidx w) (hy.reidx w) (hd.reidx w) hr
    have e := hk.reidx w
    have o := hL.reidx w
    have t := rep_iconst (rep_Gal e) (rep_mat e o o) (hx.reidx w)
    exact (rep_spin_brMul e (rep_Gal e) o a t b (fun i => fin (w i))).eq_iff
      (rep_spin_brMul e (rep_Gal e) o t c b (fun i => fin (w i)))
  · have mat : Rep v.stage (Pas.zMat z.Spect)
       (fun i => Matrix (S (r (u (v i)))) (S (r (u (v i)))) ℤ) :=
      rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty hs) hs)
    refine tr_all _ _ _ _ mat ?_
    intro B w Q hQ
    have a := seenHawser (z:=z) (g.reidx w) (hs.reidx w) (hl.reidx w) hQ
    have e := hk.reidx w
    have o := hL.reidx w
    exact (rep_mmul e o o o a (hx.reidx w) b (fun i => fin (w i))).eq_iff
      (rep_mmul e o o o (hx.reidx w) a b (fun i => fin (w i)))
set_option maxHeartbeats 1200000 in
lemma spin_frame (p : HPrime) :
    ∃ d, ∃ M N : z.main.mat,
      z.main.k.IntegralAt p M ∧
      z.main.k.IntegralAt p N ∧
      M * N = z.main.natMat (groupOrder z.E) ∧
      (∀ k,
        T.branch (T.pivot k) * z.main.vert M =
          z.main.vert M * z.main.spin (T.wave d) (core z) (charge z k)) ∧
      (∀ B : Pas.zMat z.Spect, z.k.hawser (Rest z) B * M = M * z.k.hawser (Rest z) B) := by
  simp only [eq_line,eq_volt,eq_signal]
  obtain ⟨j,J,g⟩ := exists_rep_hy (job z.E)
  obtain ⟨r,S,hs⟩ := (rep_std j (Type 0)).exists_rep z.Spect
  obtain ⟨u,L,hl⟩ := (rep_std r.stage (Type 0)).exists_rep (Rest z)
  replace g := (g.reidx r).reidx u
  replace hs := hs.reidx u
  obtain ⟨v,A,ha⟩ := (seenKeys (z:=z) g hl).exists_rep T.keys
  obtain ⟨w,Y,hy⟩ := (rep_arr (rep_std v.stage (Fin z.E.r)) (rep_std v.stage Z)).exists_rep T.y
  obtain ⟨m,P,hp⟩ := (rep_std w.stage Nat.Primes).exists_rep p
  replace g := g.reidx v
  replace hs := hs.reidx v
  replace hl := hl.reidx v
  replace g := g.reidx w
  replace hs := hs.reidx w
  replace hl := hl.reidx w
  replace ha := ha.reidx w
  replace g := g.reidx m
  replace hs := hs.reidx m
  replace hl := hl.reidx m
  replace ha := ha.reidx m
  replace hy := hy.reidx m

  have f := (rep_finite hs).mp (inferInstance : HFinite z.Spect).out
  have l := (rep_finite hl).mp (inferInstance : HFinite (Rest z)).out
  obtain ⟨q,_,e⟩ := reindex_of_eventually (f.and l)
  refine (T.spinTr p (g.reidx q) (hs.reidx q) (hl.reidx q) (ha.reidx q)
    (hy.reidx q) (hp.reidx q) (fun i => (e i).1) (fun i => (e i).2)).mpr ?_
  exact .of_forall fun _ => fiberOk .. 
end Torch
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
end
end
