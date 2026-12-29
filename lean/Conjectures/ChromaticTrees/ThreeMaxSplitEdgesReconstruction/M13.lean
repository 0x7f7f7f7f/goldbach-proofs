import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M01
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M02
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M04
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M05
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M07
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M12
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

noncomputable section

-- === StanleyM3.HFT.ProfileField ===
section
namespace StanleyM3.HFT.Profiles
open PowerSeries RTree IntegralTree
variable {A B : Type} [CommRing A] [CommRing B]
variable {x y z : RTree} {r i n : ℕ}

open Unused
theorem cut_strict (x : RTree) : cut (x.order-1) x.P = x.P := by
  rw [P_eq,map_multiset_prod,Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro y hy
  have h := Nat.le_sub_one_of_lt (child_lt hy)
  change cut (x.order-1) y.Q = y.Q
  rw [Q_eq,map_add,cut_P y h,U,cut_complete (cut_P y h) h]

theorem entries_low (v : Bool) (x : RTree) (i : ℕ) :
    cut (x.order-1) (embed (entries v x i)) = embed (entries v x i) := by
  let φ := (cut (x.order-1)).toRingHom
  have h : φ ∘ (embed ∘ parts x) = embed ∘ parts x := by
    funext i
    simp only [Function.comp_apply,embed_parts,layer]
    rw [← Polynomial.coeff_map]
    have he : (wt x.P).map φ = wt x.P := (cut_wt x.P).symm.trans (congrArg wt (cut_strict x))
    rw [he]
  cases v
  · exact congrFun h i
  change φ (embed (invSeq _ _)) = embed (invSeq _ _)
  rw [inv_natural,inv_natural φ,h]

abbrev incl := algebraMap R (FractionRing R)
abbrev K (b : ℕ) := lower incl (b-1)

/-- Profiles with exactly the coordinates 1,...,b-1, over ℚ(p₁,...,p_{b-1}). -/
def vector (v : Bool) (b : ℕ) (x : RTree) (hx : x.order = b) :
    Set.Ico 1 b → K b := fun i =>
  ⟨incl (embed (entries v x i)),by
    have h := low_mem incl (x.order-1) (embed (entries v x i))
    rw [entries_low,hx] at h
    exact h⟩

theorem component (v : Bool) (hx : x.order = n) (i : Set.Ico 1 n) :
    (vector v n x hx i : FractionRing R) =
      incl (if v then coeff i ((wt x.P : R⟦X⟧).invOfUnit 1) else layer x.P i) :=
  congrArg incl (embed_entries v x i)

theorem minor_zero {ι L : Type} [Field L] {a b c : ι → L}
    (h : Collinear L ({a,b,c} : Set (ι → L))) (i j : ι) :
    (b i-a i)*(c j-a j) = (c i-a i)*(b j-a j) := by
  obtain ⟨p,v,h⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp h
  obtain ⟨r,hr⟩ := h a (by simp)
  obtain ⟨s,hs⟩ := h b (by simp)
  obtain ⟨t,ht⟩ := h c (by simp)
  rw [hr,hs,ht]
  simp only [vadd_eq_add,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem not_collinear (v : Bool) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x.order = n) (hy : y.order = n) (hz : z.order = n) :
    ¬Collinear (K n) ({vector v n x hx,vector v n y hy,vector v n z hz} : Set (Set.Ico 1 n → K n)) := by
  subst n
  intro h
  obtain ⟨i,j,hn⟩ := nonzero_minor v hxy hxz hyz hy.symm hz.symm
  have hh := congrArg (K x.order).val (minor_zero h i j)
  simp only [map_mul,map_sub] at hh
  apply hn
  apply injective
  apply IsFractionRing.injective R (FractionRing R)
  simp only [map_mul,map_sub]
  exact hh

end StanleyM3.HFT.Profiles

namespace StanleyM3.HFT
open Profiles

/-- Corollary 3.17. The two choices of vector are identified with the
ordinary weight profile and the truncated formal inverse by component. -/
theorem noncol {x y z : RTree} {b : ℕ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x.order = b) (hy : y.order = b) (hz : z.order = b) :
    ¬Collinear (K b) ({vector false b x hx,vector false b y hy,vector false b z hz} :
      Set (Set.Ico 1 b → K b)) ∧
    ¬Collinear (K b) ({vector true b x hx,vector true b y hy,vector true b z hz} :
      Set (Set.Ico 1 b → K b)) :=
  ⟨not_collinear false hxy hxz hyz hx hy hz, not_collinear true hxy hxz hyz hx hy hz⟩

end StanleyM3.HFT
end

-- === StanleyM3.M3.Layers ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

/-- Equality of all original layers of weights strictly below n. -/
def Agree (n : ℕ) (F G : R) := ∀ i < n, layer F i = layer G i

def Starts (n : ℕ) (F : R) := Agree n F 0 ∧ layer F n ≠ 0

def first (F : R) : ℕ := (wt F).natTrailingDegree

theorem wt_ne (h : F ≠ 0) : wt F ≠ 0 := fun e => h (by rw [← wt_one F,e,eval_zero])

theorem starts (h : F ≠ 0) : Starts (first F) F := by
  refine ⟨fun i hi => ?_,trailingCoeff_ne_zero.mpr (wt_ne h)⟩
  rw [layer,layer,map_zero,coeff_zero]
  exact coeff_eq_zero_of_lt_natTrailingDegree hi

theorem agree_iff : Agree n F G ↔ X^n ∣ wt (F-G) := by
  simp only [Agree,layer,X_pow_dvd_iff,map_sub,coeff_sub,sub_eq_zero]

theorem Agree.refl (n : ℕ) (F : R) : Agree n F F := fun _ _ => rfl
theorem Agree.symm (h : Agree n F G) : Agree n G F := fun i hi => (h i hi).symm
theorem Agree.trans (h : Agree n F G) (k : Agree n G H) : Agree n F H :=
  fun i hi => (h i hi).trans (k i hi)
theorem Agree.mono (h : Agree n F G) (le : k ≤ n) : Agree k F G :=
  fun i hi => h i (hi.trans_le le)

theorem Agree.add (h : Agree n F G) (k : Agree n A B) : Agree n (F+A) (G+B) := by
  intro i hi
  simp only [layer,map_add,coeff_add]
  exact congrArg₂ (· + ·) (h i hi) (k i hi)

theorem Agree.sub (h : Agree n F G) (k : Agree n A B) : Agree n (F-A) (G-B) := by
  intro i hi
  simp only [layer,map_sub,coeff_sub]
  exact congrArg₂ (· - ·) (h i hi) (k i hi)

theorem Agree.mul (h : Agree n F G) (k : Agree n A B) : Agree n (F*A) (G*B) := by
  rw [agree_iff,show F*A-G*B = (F-G)*A+G*(A-B) by ring,map_add,map_mul,map_mul]
  exact dvd_add (dvd_mul_of_dvd_left (agree_iff.mp h) _) (dvd_mul_of_dvd_right (agree_iff.mp k) _)

theorem agree_zero : Agree n F 0 ↔ ∀ i < n, layer F i = 0 := by
  simp [Agree,layer]

theorem agree_sub : Agree n (F-G) 0 ↔ Agree n F G := by simp [agree_iff]

theorem Agree.eq_of_bound (h : Agree n F G) (hF : (wt F).natDegree < n)
    (hG : (wt G).natDegree < n) : F = G := by
  rw [StanleyM3.expand hF,StanleyM3.expand hG]
  exact Finset.sum_congr rfl fun i hi => h i (Finset.mem_range.mp hi)

theorem Agree.le_first (h : Agree n F 0) (hf : F ≠ 0) : n ≤ first F :=
  le_of_not_gt fun lt => (starts hf).2 (agree_zero.mp h _ lt)

theorem Starts.ne (h : Starts n F) : F ≠ 0 := by
  rintro rfl
  exact h.2 (by simp [layer])

theorem Starts.first_eq (h : Starts n F) : first F = n :=
  le_antisymm (natTrailingDegree_le_of_ne_zero h.2) (h.1.le_first h.ne)

theorem starts_iff : Starts n F ↔ F ≠ 0 ∧ first F = n := by
  exact ⟨fun h => ⟨h.ne,h.first_eq⟩, fun ⟨h,e⟩ => e ▸ starts h⟩

theorem starts_zero : Starts 0 F ↔ layer F 0 ≠ 0 :=
  ⟨And.right,fun h => ⟨fun _ hi => (Nat.not_lt_zero _ hi).elim,h⟩⟩

theorem Starts.mul (h : Starts n F) (k : Starts m G) : Starts (n+m) (F*G) := by
  refine starts_iff.mpr ⟨mul_ne_zero h.ne k.ne,?_⟩
  rw [← h.first_eq,← k.first_eq,first,map_mul,natTrailingDegree_mul (wt_ne h.ne) (wt_ne k.ne)]
  rfl

theorem Starts.neg (h : Starts n F) : Starts n (-F) := by
  rw [starts_iff,neg_ne_zero,first,map_neg,natTrailingDegree_neg]
  exact ⟨h.ne,h.first_eq⟩

theorem Starts.congr (h : Starts n F) (g : Agree (n+1) F G) : Starts n G :=
  ⟨(g.symm.mono (Nat.le_succ _)).trans h.1,by rw [← g n (by omega)]; exact h.2⟩

theorem Starts.pow (h : Starts n F) (k : ℕ) : Starts (n*k) (F^k) := by
  induction k with
  | zero => simp [starts_zero,layer]
  | succ k ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul h

theorem Agree.cancel (h : Agree n (F*H) (G*H)) (hH : Starts 0 H) : Agree n F G := by
  by_cases e : F = G
  · exact e ▸ Agree.refl _ _
  have he := starts (sub_ne_zero.mpr e)
  have hi := he.mul hH
  exact agree_sub.mp (he.1.mono (by
    have h₀ := agree_sub.mpr h
    rw [← sub_mul] at h₀
    have := h₀.le_first hi.ne
    rwa [hi.first_eq,add_zero] at this))

theorem forest_start (l : Multiset RTree) : Starts 0 (forest l) :=
  starts_zero.mpr (by rw [(forest_bound l).2];exact one_ne_zero)

theorem forest_add (l u : Multiset RTree) : forest (l+u) = forest l * forest u := by
  simp [forest]

theorem total_add (l u : Multiset RTree) : total (l+u) = total l + total u := by
  simp [total]

theorem total_equal (h : ∀ x ∈ l, x.order = a) : total l = l.card*a := by
  induction l using Multiset.induction_on with
  | empty => simp
  | @cons x l ih =>
    rw [total_cons,h _ (by simp),ih (fun y hy => h y (by simp [hy])),Multiset.card_cons,
      Nat.succ_mul,add_comm]

end StanleyM3.M3
end

-- === StanleyM3.M3.Window ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open HFT

theorem forest_cut (ha : ∀ x ∈ l, x.order ≤ a) : cut a (forest l) = forest l := by
  unfold forest
  rw [map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl ?_
  intro x hx
  change cut a x.Q = x.Q
  rw [Q_eq,map_add,cut_P x (ha _ hx),U,cut_complete (cut_P x (ha _ hx)) (ha _ hx)]

theorem layer_cut (he : cut a F = F) (i : ℕ) : cut a (layer F i) = layer F i := by
  have e := congrArg (fun q : R[X] => q.coeff i) (cut_wt (r:=a) F)
  rw [he] at e
  rw [coeff_map] at e
  exact e.symm

theorem subst_low (he : cut a F = F) (lt : a < b) (A : R) : subst b A F = F := by
  have h : (subst b A).comp (cut a) = cut a := by
    apply MvPolynomial.algHom_ext
    intro i
    change subst b _ (cut a (p i)) = cut a (p i)
    by_cases hi : 1 ≤ i ∧ i ≤ a
    · rw [cut_p hi.1 hi.2,subst_ne _ (by omega)]
    have hz : cut a (p i) = 0 := by simp [cut,p,hi]
    rw [hz,map_zero]
  exact (congrArg (subst b A) he.symm).trans ((DFunLike.congr_fun h F).trans he)

/-- Isolate the unique component larger than all branches. -/
theorem complete_mark (he : cut a F = F) (hi : i < n-a) :
    subst (n-i) 1 (complete n F) - subst (n-i) 0 (complete n F) = layer F i := by
  have hb : a < n-i := by omega
  rw [complete,map_sum,map_sum,← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
  · rw [map_mul,map_mul,subst_at,subst_at,one_mul,zero_mul,sub_zero,
      subst_low (layer_cut he i) hb]
  intro j hj hji
  have : n-j ≠ n-i := by have := Finset.mem_range.mp hj; omega
  rw [map_mul,map_mul,subst_ne _ this,subst_ne _ this,
    subst_low (layer_cut he j) hb,subst_low (layer_cut he j) hb,sub_self]

theorem window (ha : ∀ x ∈ l, x.order ≤ a) (hb : ∀ x ∈ h, x.order ≤ a)
    (he : total l = total h) (hu : (node l).U = (node h).U) :
    Agree (total l + 1 - a) (forest l) (forest h) := by
  rw [U,U,P_node,P_node,order_node,order_node,← he] at hu
  intro i hi
  rw [← complete_mark (forest_cut ha) hi,← complete_mark (forest_cut hb) hi,hu]

structure Pair (a m s : ℕ) (l h u v : Multiset RTree) : Prop where
  pos : 0 < a
  three : 3 ≤ m
  lenL : l.card = m
  lenR : h.card = m
  left : ∀ x ∈ l, x.order = a
  right : ∀ x ∈ h, x.order = a
  smallL : ∀ x ∈ u, x.order < a
  smallR : ∀ x ∈ v, x.order < a
  totL : total u = s
  totR : total v = s
  eqU : (node (l+u)).U = (node (h+v)).U
  diff : l+u ≠ h+v

variable (q : Pair a m s l h u v)
include q

theorem Pair.swap : Pair a m s h l v u :=
  ⟨q.pos,q.three,q.lenR,q.lenL,q.right,q.left,q.smallR,q.smallL,q.totR,q.totL,
    q.eqU.symm,q.diff.symm⟩

theorem Pair.maximal : ∀ x ∈ l+h, x.order = a := by
  intro x hx
  exact (Multiset.mem_add.mp hx).elim (q.left _) (q.right _)

theorem Pair.upper : ∀ x ∈ l+u, x.order ≤ a := by
  intro x hx
  exact (Multiset.mem_add.mp hx).elim (fun h => (q.left _ h).le) (fun h => (q.smallL _ h).le)

theorem Pair.size : total (l+u) = m*a+s := by
  rw [total_add,total_equal q.left,q.lenL,q.totL]

theorem Pair.precision : total (l+u) + 1 - a = (m-1)*a+s+1 := by
  have hp := q.three
  rw [q.size,Nat.sub_mul,one_mul]
  have : a ≤ m*a := by simpa using Nat.mul_le_mul_right a (show 1 ≤ m by omega)
  omega

theorem Pair.interval :
    Agree ((m-1)*a+s+1) (forest l*forest u) (forest h*forest v) := by
  rw [← q.precision,← forest_add,← forest_add]
  exact window q.upper q.swap.upper (q.size.trans q.swap.size.symm) q.eqU

theorem Pair.distinct : forest l*forest u ≠ forest h*forest v := by
  rw [← forest_add,← forest_add]
  exact fun e => q.diff (forest_injective e)

theorem Pair.cancel (he : u = v) :
    l ≠ h ∧ Agree ((m-1)*a+s+1) (forest l) (forest h) := by
  subst v
  exact ⟨fun e => q.diff (by rw [e]), (q.interval).cancel (forest_start _)⟩

theorem Pair.small_of_eq (he : u = v) : s < a := by
  by_contra! hsa
  obtain ⟨hne,hag⟩ := q.cancel he
  have hlt : total l < (m-1)*a+s+1 := by
    rw [← q.precision,q.size,total_equal q.left,q.lenL]; omega
  have hlt' : total h = total l := by rw [total_equal q.left,total_equal q.right,q.lenL,q.lenR]
  exact hne (forest_injective (hag.eq_of_bound ((forest_bound _).1.trans_lt hlt)
    ((forest_bound _).1.trans_lt (hlt'.trans_lt hlt))))

end StanleyM3.M3
end

-- === StanleyM3.M3.Mark ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

/-- Give one variable a separate exponent. The coefficients still live in R. -/
def mark (a : ℕ) : R →ₐ[ℚ] R[X] :=
  MvPolynomial.aeval fun i => if i = a then X else C (p i)

@[simp] theorem mark_self (a : ℕ) : mark a (p a) = X := by simp [mark,p]

theorem mark_ne (h : i ≠ a) : mark a (p i) = C (p i) := by simp [mark,p,h]

theorem mark_eval (F b : R) : (mark a F).eval b = subst a b F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [mark,subst,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | add _ _ h k => rw [map_add,eval_add,h,k,map_add]
  | mul_X F i h =>
    rw [map_mul,eval_mul,h,map_mul]
    by_cases hi : i = a
    · subst i; rw [mark_self,eval_X,subst_at]
    rw [mark_ne hi,eval_C,subst_ne _ hi]

theorem mark_low (h : Below a F) : mark a F = C F := by
  apply Polynomial.funext
  intro b
  rw [mark_eval,h.subst_eq,eval_C]

theorem mark_layer (F : R) (a n k : ℕ) :
    (mark a (layer F n)).coeff k =
      if a*k ≤ n then layer ((mark a F).coeff k) (n-a*k) else 0 := by
  induction F using MvPolynomial.induction_on generalizing n k with
  | C c =>
    cases k <;> cases n <;>
      simp [layer,wt,mark,algebraMap_apply,MvPolynomial.algebraMap_eq,coeff_C]
  | add F G h g =>
    rw [show layer (F+G) n = layer F n + layer G n by simp [layer],map_add,coeff_add,h,g]
    split <;> simp [layer]
  | mul_X F i ih =>
    rw [layer_mul_p,map_mul]
    by_cases hi : i = a
    · subst i
      rw [mark_self]
      cases k with
      | zero =>
        rw [coeff_mul_X_zero]
        split <;> simp [layer]
      | succ k =>
        rw [coeff_mul_X,Nat.mul_succ]
        split
        · rename_i hn
          rw [map_mul,mark_self,coeff_mul_X,ih]
          congr 1
          · exact propext (by omega)
          · congr 1; omega
        rename_i hn
        rw [map_zero,coeff_zero,ite_eq_right (by omega)]
    rw [mark_ne hi,coeff_mul_C]
    by_cases hn : i ≤ n
    · rw [ite_eq_left hn,map_mul,mark_ne hi,coeff_mul_C,ih]
      by_cases hh : a*k ≤ n
      · rw [ite_eq_left hh,layer_mul_p]
        split_ifs <;> first | omega | (congr 2; omega) | exact zero_mul _
      rw [ite_eq_right hh,ite_eq_right (by omega),zero_mul]
    rw [ite_eq_right hn,map_zero,coeff_zero]
    split
    · rw [layer_mul_p,ite_eq_right (by omega)]
    rfl

theorem layer_coeff (F : R) (a i j : ℕ) :
    layer ((mark a F).coeff j) i = (mark a (layer F (i+a*j))).coeff j := by
  rw [mark_layer,ite_eq_left (by omega),Nat.add_sub_cancel]

theorem Agree.marked (h : Agree n F G) (a j : ℕ) :
    Agree (n-a*j) ((mark a F).coeff j) ((mark a G).coeff j) := by
  intro i hi
  rw [layer_coeff,layer_coeff,h _ (by omega)]

theorem coeff_bound (h : (wt F).natDegree ≤ n) (hl : n < i+a*j) :
    layer ((mark a F).coeff j) i = 0 := by
  rw [layer_coeff,show layer F (i+a*j) = 0 from coeff_eq_zero_of_natDegree_lt (h.trans_lt hl),
    map_zero,coeff_zero]

end StanleyM3.M3
end

-- === StanleyM3.M3.Rows ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

def tailQ (x : RTree) : R := x.Q - p x.order

theorem tail_low (x : RTree) : Below x.order (tailQ x) := by
  obtain ⟨A,h,e⟩ := x.Q_monic_linear
  rwa [tailQ,e,add_sub_cancel_left]

theorem marked_Q (h : x.order = a) : mark a x.Q = X + C (tailQ x) := by
  subst a
  have e := mark_low (tail_low x)
  rw [tailQ,map_sub,mark_self] at e
  rw [tailQ,← e,add_comm,sub_add_cancel]

theorem tail_prefix (h : x.order = a) : Agree a (tailQ x) x.P := by
  subst a
  intro i hi
  rw [tailQ,layer,map_sub,wt_Q,wt_p,coeff_sub,coeff_add,coeff_mul_X_pow',
    coeff_mul_X_pow',ite_eq_right hi.not_ge,ite_eq_right hi.not_ge,sub_zero,add_zero]
  rfl

theorem tail_start (x : RTree) : Starts 0 (tailQ x) :=
  starts_zero.mpr (by rw [tail_prefix (x:=x) rfl _ x.order_pos,P_zero]; exact one_ne_zero)

theorem marked_forest_deg (ha : ∀ x ∈ l, x.order = a) :
    (mark a (forest l)).natDegree ≤ l.card := by
  induction l using Multiset.induction_on with
  | empty => simp
  | @cons x l ih =>
    rw [forest_cons,map_mul,marked_Q (ha _ (by simp)),Multiset.card_cons]
    apply natDegree_mul_le.trans
    have h := ih (fun y hy => ha y (by simp [hy]))
    have : (X + C (tailQ x)).natDegree ≤ 1 :=
      natDegree_add_le_of_degree_le (by simp) (by simp)
    omega

theorem marked_top (ha : ∀ x ∈ l, x.order = a) :
    (mark a (forest l)).coeff l.card = 1 := by
  induction l using Multiset.induction_on with
  | empty => simp
  | @cons x l ih =>
    have hb : ∀ y ∈ l, y.order = a := fun y hy => ha y (by simp [hy])
    rw [forest_cons,map_mul,marked_Q (ha _ (by simp)),Multiset.card_cons,add_mul,
      coeff_add,coeff_X_mul,coeff_C_mul,ih hb,coeff_eq_zero_of_natDegree_lt
        (Nat.lt_succ_of_le (marked_forest_deg hb)),mul_zero,add_zero]

theorem marked_second (ha : ∀ x ∈ l, x.order = a) (hp : 0 < l.card) :
    (mark a (forest l)).coeff (l.card-1) = (l.map tailQ).sum := by
  induction l using Multiset.induction_on with
  | empty => simp at hp
  | @cons x l ih =>
    have hb : ∀ y ∈ l, y.order = a := fun y hy => ha y (by simp [hy])
    rw [forest_cons,map_mul,marked_Q (ha _ (by simp)),Multiset.card_cons,
      Nat.add_sub_cancel,add_mul,coeff_add,coeff_C_mul,marked_top hb,mul_one,
      Multiset.map_cons,Multiset.sum_cons,add_comm]
    by_cases h : l = 0
    · subst l; simp
    have he := Multiset.card_pos.mpr h
    rw [← ih hb he]
    congr 1
    exact (congrArg (fun i => (X * mark a (forest l)).coeff i)
      (show l.card = l.card-1+1 by omega)).trans (coeff_X_mul ..)

theorem sum_tail_prefix (ha : ∀ x ∈ l, x.order = a) :
    Agree a (l.map tailQ).sum (l.map P).sum := by
  induction l using Multiset.induction_on with
  | empty => exact Agree.refl _ _
  | @cons x l ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons]
    exact (tail_prefix (ha _ (by simp))).add (ih fun y hy => ha y (by simp [hy]))

theorem sum_P_degree (ha : ∀ x ∈ l, x.order = a) (hp : 0 < a) :
    (wt (l.map P).sum).natDegree < a := by
  induction l using Multiset.induction_on with
  | empty => simpa
  | @cons x l ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,map_add]
    apply natDegree_add_le _ _ |>.trans_lt
    exact max_lt_iff.mpr ⟨x.P_degree.trans_eq (ha _ (by simp)),ih fun y hy => ha y (by simp [hy])⟩

theorem sum_tail_constant (ha : ∀ x ∈ l, x.order = a) :
    layer (l.map tailQ).sum 0 = (l.card : R) := by
  induction l using Multiset.induction_on with
  | empty => simp [layer]
  | @cons x l ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one,
      show layer (tailQ x + (l.map tailQ).sum) 0 = layer (tailQ x) 0 + layer (l.map tailQ).sum 0 by simp [layer],
      ih (fun y hy => ha y (by simp [hy])),tail_prefix (x:=x) rfl _ x.order_pos,P_zero,add_comm]

theorem marked_product (ha : ∀ x ∈ u, x.order < a) (l : Multiset RTree) (i : ℕ) :
    (mark a (forest l * forest u)).coeff i = (mark a (forest l)).coeff i * forest u := by
  rw [map_mul,mark_low (HFT.forest_low ha),coeff_mul_C]

end StanleyM3.M3
end

-- === StanleyM3.M3.First ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

theorem sum_tail_expansion (ha : ∀ x ∈ l, x.order = a) :
    (l.map tailQ).sum = (l.map P).sum + complete a (l.map P).sum - l.card • p a := by
  rw [← Connected.sum_U ha]
  induction l using Multiset.induction_on with
  | empty => simp
  | @cons x l ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,add_smul,one_smul]
    rw [ih (fun y hy => ha y (by simp [hy])),tailQ,Q_eq,ha _ (by simp)]
    ring

variable (q : Pair a m s l h u v)
include q

theorem Pair.second :
    Agree (s+1) ((l.map tailQ).sum * forest u) ((h.map tailQ).sum * forest v) := by
  have hp := q.three
  have hL := marked_second q.left (by rw [q.lenL];omega)
  have hR := marked_second q.right (by rw [q.lenR];omega)
  rw [q.lenL] at hL
  rw [q.lenR] at hR
  have e := q.interval.marked a (m-1)
  rw [marked_product q.smallL,marked_product q.smallR,hL,hR,mul_comm a,
    show (m-1)*a+s+1-(m-1)*a=s+1 by omega] at e
  exact e

theorem Pair.big_first (he : u = v) :
    (l.map P).sum ≠ (h.map P).sum ∧ first ((l.map P).sum-(h.map P).sum) < a := by
  have hn := Connected.sum_P_ne q.maximal q.eqU (congrArg forest he)
    (fun e => q.diff (by simpa using congrArg children e))
  refine ⟨hn,?_⟩
  by_contra! bad
  exact hn ((agree_sub.mp ((starts (sub_ne_zero.mpr hn)).1.mono bad)).eq_of_bound
    (sum_P_degree q.left q.pos) (sum_P_degree q.right q.pos))

theorem Pair.small_first (he : u ≠ v) :
    forest u ≠ forest v ∧ first (forest u-forest v) < s ∧ first (forest u-forest v) < a := by
  have hn : forest u ≠ forest v := fun h => he (forest_injective h)
  have heq := agree_sub.mp (starts (sub_ne_zero.mpr hn)).1
  have hs : first (forest u-forest v) < s := by
    by_contra! ge
    exact he (Connected.forest_prefix (q.totL.trans q.totR.symm) (heq.mono (q.totL.trans_le ge)))
  refine ⟨hn,hs,?_⟩
  by_contra! ge
  have hh : Agree a ((l.map tailQ).sum * forest v) ((h.map tailQ).sum * forest v) :=
    ((Agree.refl _ _).mul (heq.mono ge).symm).trans (q.second.mono (by omega))
  have hp := ((sum_tail_prefix q.left).symm.trans (hh.cancel (forest_start v))).trans
    (sum_tail_prefix q.right)
  have hp' := hp.eq_of_bound (sum_P_degree q.left q.pos) (sum_P_degree q.right q.pos)
  have eq : (l.map tailQ).sum = (h.map tailQ).sum := by
    rw [sum_tail_expansion q.left,sum_tail_expansion q.right,q.lenL,q.lenR,hp']
  have ht : Starts 0 (h.map tailQ).sum := by
    have := q.three
    rw [starts_zero,sum_tail_constant q.right,q.lenR]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hh' := q.second
  rw [eq,mul_comm,mul_comm _ (forest v)] at hh'
  exact he (Connected.forest_prefix (q.totL.trans q.totR.symm)
    ((hh'.cancel ht).mono (by rw [q.totL];omega)))


open scoped Classical
def discrepancy (l h u v : Multiset RTree) : R :=
  if u = v then (l.map P).sum - (h.map P).sum else forest u - forest v

abbrev gap (l h u v : Multiset RTree) : ℕ := first (discrepancy l h u v)

theorem Pair.gap_lt : gap l h u v < a := by
  unfold gap discrepancy
  split
  · exact (q.big_first ‹_›).2
  exact (q.small_first ‹_›).2.2

theorem Pair.gap_swap : gap h l v u = gap l h u v := by
  have hd : discrepancy l h u v ≠ 0 := by
    unfold discrepancy
    split
    · exact sub_ne_zero.mpr (q.big_first ‹_›).1
    exact sub_ne_zero.mpr (q.small_first ‹_›).1
  have he : discrepancy h l v u = -discrepancy l h u v := by
    unfold discrepancy
    by_cases hh : u = v
    · rw [ite_eq_left hh,ite_eq_left hh.symm,neg_sub]
    rw [ite_eq_right hh,ite_eq_right (Ne.symm hh),neg_sub]
  exact (congrArg first he).trans (starts hd).neg.first_eq

end StanleyM3.M3
end

-- === StanleyM3.M3.Genuine ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

theorem agree_sum {ι : Type} {s : Finset ι} {f g : ι → R}
    (h : ∀ i ∈ s, Agree n (f i) (g i)) :
    Agree n (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro j hj
  simp only [layer,map_sum,finsetSum_coeff]
  exact Finset.sum_congr rfl fun i hi => h i hi j hj

theorem agree_sum_zero {ι : Type} {s : Finset ι} {f : ι → R}
    (h : ∀ i ∈ s, Agree n (f i) 0) : Agree n (∑ i ∈ s, f i) 0 := by
  simpa using agree_sum (g:=fun _ => (0:R)) h

theorem eval_isolate {f : R[X]} (hd : f.natDegree ≤ m)
    (hl : ∀ j < m, Agree n (f.coeff j) 0) (A : R) :
    Agree n (f.eval A) (f.coeff m*A^m) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd),Finset.sum_range_succ]
  have h : Agree n (∑ i ∈ Finset.range m, f.coeff i*A^i) 0 := by
    apply agree_sum_zero
    intro i hi
    simpa using (hl i (Finset.mem_range.mp hi)).mul (Agree.refl n (A^i))
  simpa using h.add (Agree.refl n (f.coeff m*A^m))

theorem isolate {f : R} (hd : (mark a f).natDegree ≤ m)
    (hl : Agree ((m-1)*a+n) f 0) (A : R) :
    Agree n (subst a A f) ((mark a f).coeff m*A^m) := by
  rw [← mark_eval]
  refine eval_isolate hd (fun j hj => ?_) _
  have e := hl.marked a j
  rw [map_zero,coeff_zero] at e
  have hh := Nat.mul_le_mul_right a (show j ≤ m-1 by omega)
  rw [mul_comm a] at e
  exact e.mono (by omega)

theorem marked_degree (ha : ∀ x ∈ l, x.order = a) (hb : ∀ x ∈ u, x.order < a) :
    (mark a (forest l * forest u)).natDegree ≤ l.card := by
  rw [map_mul,mark_low (HFT.forest_low hb)]
  exact natDegree_mul_le.trans (by rw [natDegree_C,add_zero];exact marked_forest_deg ha)

variable (q : Pair a m s l h u v)
include q

theorem Pair.mark_head (he : u ≠ v) (hA : Starts 0 A) :
    Starts (gap l h u v) (subst a A (forest l*forest u - forest h*forest v)) := by
  have hd : (mark a (forest l*forest u - forest h*forest v)).natDegree ≤ m := by
    rw [map_sub]
    exact (natDegree_sub_le ..).trans (max_le
      ((marked_degree q.left q.smallL).trans_eq q.lenL)
      ((marked_degree q.right q.smallR).trans_eq q.lenR))
  obtain ⟨hne,hs,_⟩ := q.small_first he
  have hh := agree_sub.mpr q.interval
  rw [add_assoc] at hh
  have e := isolate hd hh A
  have h₁ := marked_top q.left
  have h₂ := marked_top q.right
  rw [q.lenL] at h₁
  rw [q.lenR] at h₂
  rw [map_sub (mark a),coeff_sub,marked_product q.smallL,marked_product q.smallR,h₁,h₂,
    one_mul,one_mul] at e
  unfold gap discrepancy
  rw [ite_eq_right he]
  have t := (starts (sub_ne_zero.mpr hne)).mul (hA.pow m)
  rw [zero_mul,add_zero] at t
  exact t.congr (e.symm.mono (by omega))

theorem Pair.mark_next (he : u = v) (hA : Starts 0 A) :
    Starts (gap l h u v) (subst a A (forest l - forest h)) := by
  have hm := q.three
  have hl := marked_top q.left
  have hr := marked_top q.right
  rw [q.lenL] at hl
  rw [q.lenR] at hr
  have hd : (mark a (forest l - forest h)).natDegree ≤ m-1 := by
    rw [map_sub]
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    by_cases e : i = m
    · rw [e,coeff_sub,hl,hr,sub_self]
    apply coeff_eq_zero_of_natDegree_lt
    exact (natDegree_sub_le ..).trans_lt (max_lt
      ((marked_forest_deg q.left).trans_lt (by rw [q.lenL];omega))
      ((marked_forest_deg q.right).trans_lt (by rw [q.lenR];omega)))
  obtain ⟨hne,hs⟩ := q.big_first he
  have hh := agree_sub.mpr (q.cancel he).2
  have e := isolate (n:=a) hd (hh.mono (by
    rw [← Nat.succ_mul,show (m-1-1).succ = m-1 by omega];omega)) A
  have h₁ := marked_second q.left (by rw [q.lenL];omega)
  have h₂ := marked_second q.right (by rw [q.lenR];omega)
  rw [q.lenL] at h₁
  rw [q.lenR] at h₂
  rw [map_sub (mark a),coeff_sub,h₁,h₂] at e
  have ee := e.trans (((sum_tail_prefix q.left).sub (sum_tail_prefix q.right)).mul
    (Agree.refl a (A^(m-1))))
  unfold gap discrepancy
  rw [ite_eq_left he]
  have t := (starts (sub_ne_zero.mpr hne)).mul (hA.pow (m-1))
  rw [zero_mul,add_zero] at t
  exact t.congr (ee.symm.mono hs)

end StanleyM3.M3
end

-- === StanleyM3.M3.Terminal ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

theorem true_root (hx : x ∈ l) (ha : x.order = a) :
    subst a (-tailQ x) (forest l) = 0 := by
  obtain ⟨l,rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [forest_cons,map_mul,← mark_eval,marked_Q ha,eval_add,eval_X,eval_C,neg_add_cancel,zero_mul]

theorem other_product (ha : ∀ y ∈ h, y.order = a) (x : RTree) :
    subst a (-tailQ x) (forest h) = (h.map fun y => tailQ y-tailQ x).prod := by
  unfold forest
  rw [map_multiset_prod,Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl ?_
  intro y hy
  change subst a _ y.Q = _
  rw [← mark_eval,marked_Q (ha y hy),eval_add,eval_X,eval_C,sub_eq_add_neg,add_comm]

theorem starts_prod {ι : Type} {s : Multiset ι} {f : ι → R} {n : ι → ℕ}
    (h : ∀ i ∈ s, Starts (n i) (f i)) :
    Starts (s.map n).sum (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [starts_zero,layer]
  | cons i s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.map_cons,Multiset.prod_cons]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

theorem starts_cancel (h : Starts e (F*G)) (hg : Starts 0 G) : Starts e F := by
  have hh := starts (left_ne_zero_of_mul h.ne)
  have hv := (hh.mul hg).first_eq.symm.trans h.first_eq
  rw [add_zero] at hv
  rwa [← hv]

def rho (x y : RTree) := first (y.P-x.P)

theorem rho_lt (hx : x.order = a) (hy : y.order = a) (hn : x ≠ y) : rho x y < a := by
  by_contra! hh
  have h := (starts (sub_ne_zero.mpr (show y.P ≠ x.P from fun e => hn (P_injective e.symm)))).1
  exact hn (P_injective ((agree_sub.mp (h.mono hh)).eq_of_bound
    (y.P_degree.trans_eq hy) (x.P_degree.trans_eq hx)).symm)

theorem rho_start (hx : x.order = a) (hy : y.order = a) (hn : x ≠ y) :
    Starts (rho x y) (tailQ y-tailQ x) := by
  have h := starts (sub_ne_zero.mpr (show y.P ≠ x.P from fun e => hn (P_injective e.symm)))
  exact h.congr ((((tail_prefix hy).sub (tail_prefix hx)).symm).mono (rho_lt hx hy hn))

variable (q : Pair a m s l h u v)
include q

theorem Pair.genuine (hx : x ∈ l) :
    Starts (gap l h u v) (h.map fun y => tailQ y - tailQ x).prod := by
  rw [← other_product q.right x]
  have ht := (tail_start x).neg
  have hz := true_root hx (q.left x hx)
  by_cases he : u = v
  · have e := (q.mark_next he ht).neg
    rwa [map_sub,hz,zero_sub,neg_neg] at e
  have e := (q.mark_head he ht).neg
  rw [map_sub,map_mul,hz,zero_mul,zero_sub,neg_neg,map_mul,
    (HFT.forest_low q.smallR).subst_eq] at e
  exact starts_cancel e (forest_start _)

theorem Pair.separate (hx : x ∈ l) (hy : y ∈ h) : x ≠ y := by
  rintro rfl
  have hh := q.genuine hx
  obtain ⟨h',e⟩ := Multiset.exists_cons_of_mem hy
  rw [e,Multiset.map_cons,Multiset.prod_cons,sub_self,zero_mul] at hh
  exact hh.ne rfl

theorem Pair.row_sum (hx : x ∈ l) : (h.map (rho x)).sum = gap l h u v := by
  have hρ := starts_prod (s:=h) (f:=fun y => tailQ y-tailQ x) (n:=rho x)
    (fun y hy => rho_start (q.left x hx) (q.right y hy) (q.separate hx hy))
  exact hρ.first_eq.symm.trans (q.genuine hx).first_eq

theorem Pair.column_sum (hy : y ∈ h) : (l.map (rho y)).sum = gap l h u v :=
  (q.swap.row_sum hy).trans q.gap_swap

theorem Pair.exists_left : ∃ x, x ∈ l := by
  apply Multiset.card_pos_iff_exists_mem.mp
  rw [q.lenL]; have := q.three; omega

theorem Pair.floor (hx : x ∈ l) (hp : ∀ y ∈ h, Agree k x.P y.P) :
    m*k ≤ gap l h u v := by
  rw [← q.row_sum hx,← q.lenR]
  have h₀ : ∀ y ∈ h, k ≤ rho x y := fun y hy =>
    (agree_sub.mpr (hp y hy).symm).le_first
      (sub_ne_zero.mpr fun e => q.separate hx hy (P_injective e.symm))
  clear q hp
  induction h using Multiset.induction_on with
  | empty => simp
  | cons y h ih =>
    rw [Multiset.card_cons,Nat.succ_mul,Multiset.map_cons,Multiset.sum_cons,add_comm]
    exact Nat.add_le_add (h₀ y (by simp)) (ih fun z hz => h₀ z (by simp [hz]))

theorem Pair.terminal (hp : ∀ x ∈ l, ∀ y ∈ h, Agree k x.P y.P) : m*k < a := by
  obtain ⟨x,hx⟩ := q.exists_left
  exact (q.floor hx (hp x hx)).trans_lt q.gap_lt

theorem Pair.failure : ∃ x ∈ l, ∃ y ∈ h, ∃ k ≤ (a-1)/m,
    layer x.P k ≠ layer y.P k := by
  by_contra! hh
  have hm := q.three
  have e := q.terminal (k:=(a-1)/m+1) (fun x hx y hy i hi => hh x hx y hy i (by omega))
  have : (a-1)/m+1 ≤ (a-1)/m := (Nat.le_div_iff_mul_le (by omega)).mpr
    (by rw [mul_comm]; omega)
  omega

end StanleyM3.M3
end

-- === StanleyM3.Moments.PolygonSize ===
section
/-! A primitive m-th root lies in the extension obtained by adjoining
a square root of the top coefficient. Irreducibility of the cyclotomic
polynomial then leaves only m = 3, 4 or 6. -/
namespace StanleyM3.Moments
open Polynomial
variable {K E : Type*} [Field K] [Field E] {m : ℕ}
variable {b : Fin m → K} {q : K[X]} {t ζ : E}

theorem slope_map (φ : K →+* E) (b : Fin m → K) (i j : Fin m) :
    φ (slope b i j) = slope (φ ∘ b) i j := by
  rw [slope,map_div₀,map_add,map_sub,alpha_map,alpha_map]
  rfl

variable [CharZero K] [CharZero E]

omit [CharZero K] in
theorem Quadratic.primitive_expression (h : Quadratic b q) (φ : K →+* E)
    (ht : t^2 = φ (q.coeff 2)) (hζ : IsPrimitiveRoot ζ m) :
    ∃ s : K, s^2 ≠ q.coeff 2 ∧ φ s - t ≠ 0 ∧ ζ = (φ s + t) / (φ s - t) := by
  have hm := h.size
  let i : Fin m := ⟨0,by omega⟩
  have ht' : t^2 = (q.map φ).coeff 2 := by rw [coeff_map,ht]
  obtain ⟨j,hj⟩ := (h.map φ).turn_onto ht' i hζ.pow_eq_one
  have hij : i ≠ j := fun he => hζ.ne_one (by omega)
    (hj.symm.trans (((h.map φ).turn_eq_one ht').mpr he))
  have hs : slope b i j ^ 2 ≠ q.coeff 2 := by
    intro he
    apply (h.map φ).slope_sq_ne hij
    rw [coeff_map,← slope_map,← map_pow,he]
  refine ⟨slope b i j,hs,?_,?_⟩
  · rw [slope_map]
    exact (h.map φ).den_ne ht' hij
  rw [slope_map,← hj,turn,ite_eq_right hij]

omit [CharZero K] in
theorem Quadratic.primitive_degree [Algebra K E] (h : Quadratic b q)
    (ht : t^2 = algebraMap K E (q.coeff 2)) (hζ : IsPrimitiveRoot ζ m) :
    (minpoly K ζ).natDegree ≤ 2 := by
  obtain ⟨s,hs,hd,he⟩ := h.primitive_expression (algebraMap K E) ht hζ
  let a := s^2 - q.coeff 2
  let c := -2 * (s^2 + q.coeff 2)
  let P : K[X] := C a * X^2 + C c * X + C a
  have hp : P.natDegree = 2 := natDegree_quadratic (sub_ne_zero.mpr hs)
  have hz : aeval ζ P = 0 := by
    simp only [P,a,c,map_add,map_mul,map_sub,map_neg,map_pow,map_ofNat,aeval_C,aeval_X,← ht]
    generalize hx : algebraMap K E s = x at *
    have hh : (x-t) * ζ = x+t := by rw [he,mul_div_cancel₀ _ hd]
    linear_combination ((x+t)*ζ - (x-t)) * hh
  have hne : P ≠ 0 := ne_zero_of_natDegree_gt (show 0 < P.natDegree by rw [hp]; omega)
  exact (natDegree_le_of_dvd (minpoly.dvd K ζ hz) hne).trans hp.le

theorem small_totient (hm : 3 ≤ m) (hp : m.totient ≤ 2) :
    m = 3 ∨ m = 4 ∨ m = 6 := by
  have h8 : m ≤ 8 := (HFT.half_phi m).trans (by
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hp 2))
  have h5 : Nat.totient 5 = 4 := Nat.totient_prime (by norm_num)
  have h7 : Nat.totient 7 = 6 := Nat.totient_prime (by norm_num)
  have hne5 : m ≠ 5 := by rintro rfl; omega
  have hne7 : m ≠ 7 := by rintro rfl; omega
  have hne8 : m ≠ 8 := by rintro rfl; rw [HFT.phi8] at hp; omega
  omega

theorem Quadratic.classify (h : Quadratic b q) (hc : Irreducible (cyclotomic m K)) :
    m = 3 ∨ m = 4 ∨ m = 6 := by
  have hm := h.size
  let : NeZero m := ⟨by omega⟩
  let F := AlgebraicClosure K
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot F m
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K F (q.coeff 2)) zero_lt_two
  have hp := h.primitive_degree ht hζ
  rw [← hζ.minpoly_eq_cyclotomic_of_irreducible hc,natDegree_cyclotomic] at hp
  exact small_totient hm hp

/-- Lemma polygon over the rationals, including the degree assertion. -/
theorem polygon_rat {b : Fin m → ℚ} {q : ℚ[X]} (h : Quadratic b q) :
    q.natDegree = 2 ∧ (m = 3 ∨ m = 4 ∨ m = 6) :=
  ⟨h.exact_degree,h.classify (cyclotomic.irreducible_rat (by have := h.size; omega))⟩

/-- The same conclusion over a purely transcendental extension, with
no restriction on the number of variables. -/
theorem polygon_pure (σ : Type) {F : Type} [Field F] [CharZero F]
    [Algebra (MvPolynomial σ ℚ) F] [IsFractionRing (MvPolynomial σ ℚ) F]
    {b : Fin m → F} {q : F[X]} (h : Quadratic b q) :
    q.natDegree = 2 ∧ (m = 3 ∨ m = 4 ∨ m = 6) :=
  ⟨h.exact_degree,h.classify (HFT.cyclotomic_pure σ F (by have := h.size; omega))⟩

end StanleyM3.Moments
end

-- === StanleyM3.Many.Chords ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}

/-- The residues of the two crossed directions, after subtracting
the common mean slope. The secant identities include coincident abscissae. -/
structure Chords (x y : Fin m → ℚ) (s : Fin m → Fin m → ℚ) (A B : ℚ) : Prop where
  size : 4 ≤ m
  live : ∃ i, y i ≠ 0
  shift : ∀ {i j}, i ≠ j → ∀ l, ∃ t, l ≠ t ∧ s l t = s i j
  neg : ∀ {i j}, i ≠ j → s j i = -s i j
  chord : ∀ {i j}, i ≠ j → s i j * (x i-x j) = y i+y j
  dual : ∀ {i j}, i ≠ j → s i j * (y i-y j) = A*(x i+x j)+B

variable {x y : Fin m → ℚ} {s : Fin m → Fin m → ℚ} {A B : ℚ}

theorem translation_zero {ι : Type} [Fintype ι] (D : ι → ℚ) (i : ι) (c : ℚ)
    (hs : ∀ t, ∃ u, D t-D u=c) : c=0 := by
  obtain ⟨a,_,ha⟩ := exists_max_image univ D ⟨i,mem_univ _⟩
  obtain ⟨b,_,hb⟩ := exists_min_image univ D ⟨i,mem_univ _⟩
  obtain ⟨u,hu⟩ := hs a
  obtain ⟨v,hv⟩ := hs b
  linarith [ha u (mem_univ _),hb v (mem_univ _)]

variable (p : Chords x y s A B)
include p

theorem Chords.active : ∃ i j, i ≠ j ∧ s i j ≠ 0 := by
  obtain ⟨i,hi⟩ := p.live
  by_contra! h
  have hn (a b : Fin m) (hab : a ≠ b) : y a+y b=0 := by rw [← p.chord hab,h a b hab,zero_mul]
  have hh := p.size
  have hs := Fintype.card_fin m
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < (univ.erase i).card by
    rw [card_erase_of_mem (mem_univ _),card_univ,hs];omega)
  apply hi
  linarith [hn a i (mem_erase.mp ha).1,hn b i (mem_erase.mp hb).1,hn a b hab]

theorem Chords.nondegenerate : A ≠ 0 := by
  rintro rfl
  obtain ⟨i,j,hij,hs⟩ := p.active
  have h := translation_zero (fun l => s i j*y l) i B fun l => by
    obtain ⟨t,ht,he⟩ := p.shift hij l
    exact ⟨t,by rw [← mul_sub,← he,p.dual ht,zero_mul,zero_add]⟩
  subst B
  have hh : ∀ l, ∃ t, y t=y l ∧ s i j*x l-s i j*x t=2*y l := by
    intro l
    obtain ⟨t,ht,he⟩ := p.shift hij l
    have hd := p.dual ht
    rw [he,zero_mul,add_zero] at hd
    have hy := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hs)
    exact ⟨t,hy.symm,by rw [← mul_sub,← he,p.chord ht,hy,two_mul]⟩
  obtain ⟨l,hl⟩ := p.live
  have hr := translation_zero (fun t : {t // y t=y l} => s i j*x t) ⟨l,rfl⟩ (2*y l)
    (fun t => by
      obtain ⟨u,hu,h⟩ := hh t
      exact ⟨⟨u,hu.trans t.property⟩,h.trans (by rw [t.property])⟩)
  exact hl (by linarith)

theorem Chords.den (h : i ≠ j) : (s i j)^2 ≠ A := by
  intro he
  have hs (i j : Fin m) (h : i ≠ j) (he : (s i j)^2 = A) (l : Fin m) :
      2*s i j*y l=2*A*x l+B := by
    obtain ⟨t,ht,hv⟩ := p.shift h l
    have hc := p.chord ht
    have hd := p.dual ht
    rw [hv] at hc hd
    linear_combination hd - s i j*hc + (x l-x t)*he
  obtain ⟨l,hl⟩ := p.live
  have h₁ := hs i j h he l
  have h₂ := hs j i h.symm (by rw [p.neg h,neg_sq,he]) l
  rw [p.neg h] at h₂
  have hz' : 2*s i j*y l=0 := by linarith
  exact p.nondegenerate (by
    rw [← he,(mul_eq_zero.mp ((mul_eq_zero.mp hz').resolve_right hl)).resolve_left (by norm_num)]
    ring)

end StanleyM3.Many
end

-- === StanleyM3.Many.Secants ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {x y : Fin m → ℚ} {s : Fin m → Fin m → ℚ} {A B : ℚ}
variable (p : Chords x y s A B)
include p

theorem Chords.separate (h : i ≠ j) (hx : x i=x j) : y i ≠ y j := by
  intro hy
  have h₁ := p.chord h
  have h₂ := p.dual h
  rw [← hx,← hy,sub_self,mul_zero] at h₁ h₂
  have hz : y i=0 := by linarith
  obtain ⟨l,hl⟩ := p.live
  have hil : i ≠ l := fun e => hl (e ▸ hz)
  have h₃ := p.chord hil
  have h₄ := p.dual hil
  have hh : (s i l^2-A)*(x i-x l)=0 := by
    linear_combination s i l*h₃ - h₄ + h₂ + 2*s i l*hz
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (p.den hil)))
  rw [he,sub_self,mul_zero] at h₃
  exact hl (by linarith)

theorem Chords.distinct (hj : i ≠ j) (hl : i ≠ l) (he : s i j=s i l) : j=l := by
  have h₁ := p.chord hj
  have h₂ := p.dual hj
  rw [he] at h₁ h₂
  have hh : (s i l^2-A)*(x l-x j)=0 := by
    linear_combination s i l*(h₁-p.chord hl) - (h₂-p.dual hl)
  have hx := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (p.den hl)))
  rw [← hx,p.chord hl] at h₁
  exact Classical.byContradiction fun h => p.separate h hx.symm (add_left_cancel h₁.symm)

theorem Chords.transport (h : i ≠ j) (l : Fin m) :
    ∃! t, l ≠ t ∧ s l t = s i j := by
  obtain ⟨t,ht,he⟩ := p.shift h l
  exact ⟨t,⟨ht,he⟩,fun a h₀ => p.distinct h₀.1 ht (h₀.2.trans he.symm)⟩


theorem Chords.permutation (h : i ≠ j) :
    ∃ e : Equiv.Perm (Fin m), ∀ l, l ≠ e l ∧ s l (e l)=s i j := by
  choose f hf hg using p.shift h
  have hh : Function.Injective f := by
    intro l t he
    have h' := p.neg (hf l)
    rw [hg,he] at h'
    exact p.distinct (by rw [← he]; exact (hf l).symm) (hf t).symm
      (by rw [h',p.neg (hf t),hg])
  exact ⟨Equiv.ofBijective f ⟨hh,Finite.injective_iff_surjective.mp hh⟩,fun l => ⟨hf l,hg l⟩⟩

end StanleyM3.Many
end

-- === StanleyM3.Many.Circle ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {x y : Fin m → ℚ} {s : Fin m → Fin m → ℚ} {A B : ℚ}
variable (p : Chords x y s A B)
variable {K : Type} [Field K] [CharZero K] {t : K}
def ray (x y : Fin m → ℚ) (B : ℚ) (t : K) (i : Fin m) : K :=
  2*t^2*x i+B+2*t*y i
include p


theorem Chords.sqrt_ne (ht : t^2=A) : t ≠ 0 := by
  rintro rfl
  exact p.nondegenerate (by exact_mod_cast (show (A:K)=0 by rw [← ht];ring))

theorem Chords.shift_ne (ht : t^2=A) (h : i ≠ j) : (s i j:K)-t ≠ 0 := by
  intro he
  exact p.den h (by exact_mod_cast (show (s i j:K)^2 = A by rw [sub_eq_zero.mp he,ht]))

theorem Chords.rotate (ht : t^2=A) (h : i ≠ j) :
    ((s i j:K)-t) * ray x y B t i = ((s i j:K)+t) * ray x y B t j := by
  have hx : (s i j:K)*(x i-x j)=y i+y j := by exact_mod_cast p.chord h
  have hy : (s i j:K)*(y i-y j)=A*((x i:K)+x j)+B := by exact_mod_cast p.dual h
  unfold ray
  linear_combination 2*t^2*hx + 2*t*hy - 2*t*(x i+x j)*ht

theorem Chords.turn_pow_helper (ht : t^2=A) (h : i ≠ j)
    (hu : ∃ l, ray x y B t l ≠ 0) : ((s i j:K)+t)^m=((s i j:K)-t)^m := by
  obtain ⟨b,hb⟩ := hu
  have hn : ∀ l, ray x y B t l ≠ 0 := by
    intro l hl
    by_cases e : b=l
    · exact hb (e.symm ▸ hl)
    have hh := p.rotate ht e
    rw [hl,mul_zero] at hh
    exact mul_ne_zero (p.shift_ne ht e) hb hh
  obtain ⟨e,he⟩ := p.permutation h
  have hv (l : Fin m) :
      ((s i j:K)+t) * ray x y B t (e l) = ((s i j:K)-t) * ray x y B t l := by
    rw [← (he l).2]
    exact (p.rotate ht (he l).1).symm
  have ho := prod_congr (s₁:=univ) rfl (fun l _ => hv l)
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,card_univ,Fintype.card_fin,
    Equiv.prod_comp e (ray x y B t)] at ho
  exact mul_right_cancel₀ (prod_ne_zero_iff.mpr fun l _ => hn l) ho

theorem Chords.turn_pow (ht : t^2=A) (h : i ≠ j) :
    ((s i j:K)+t)^m=((s i j:K)-t)^m := by
  obtain ⟨l,hl⟩ := p.live
  by_cases hh : ray x y B t l = 0
  · have ht' : (-t)^2=A := (neg_sq t).trans ht
    have hv : ray x y B (-t) l ≠ 0 := by
      intro he
      unfold ray at he hh
      apply mul_ne_zero (p.sqrt_ne ht) (Rat.cast_ne_zero.mpr hl)
      linear_combination (hh-he)/4
    simpa only [sub_neg_eq_add,← sub_eq_add_neg] using (p.turn_pow_helper ht' h ⟨l,hv⟩).symm
  exact p.turn_pow_helper ht h ⟨l,hh⟩

end StanleyM3.Many
end

-- === StanleyM3.Many.Turn ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {x y : Fin m → ℚ} {s : Fin m → Fin m → ℚ} {A B : ℚ}
variable (p : Chords x y s A B)
variable {K : Type} [Field K] [CharZero K] {t : K}

def turn (s : Fin m → Fin m → ℚ) (t : K) (i j : Fin m) : K :=
  if i=j then 1 else ((s i j:K)+t)/((s i j:K)-t)
include p

theorem Chords.turn_power (ht : t^2=A) (i j : Fin m) : turn s t i j ^ m = 1 := by
  by_cases h : i=j
  · rw [turn,ite_eq_left h,one_pow]
  rw [turn,ite_eq_right h,div_pow,p.turn_pow ht h,div_self (pow_ne_zero _ (p.shift_ne ht h))]

theorem Chords.turn_one (ht : t^2=A) : turn s t i j = 1 ↔ i=j := by
  by_cases h : i=j
  · simp [turn,h]
  rw [turn,ite_eq_right h,div_eq_one_iff_eq (p.shift_ne ht h)]
  exact iff_of_false (fun he => p.sqrt_ne ht (by linear_combination he/2)) h

theorem Chords.turn_inj (ht : t^2=A) (i : Fin m) : Function.Injective (turn s t i) := by
  intro j l he
  by_cases hj : i=j
  · exact hj.symm.trans ((p.turn_one ht).mp (he.symm.trans ((p.turn_one ht).mpr hj)))
  by_cases hl : i=l
  · exact ((p.turn_one ht).mp (he.trans ((p.turn_one ht).mpr hl))).symm.trans hl
  rw [turn,turn,ite_eq_right hj,ite_eq_right hl,
    div_eq_div_iff (p.shift_ne ht hj) (p.shift_ne ht hl)] at he
  apply p.distinct hj hl
  apply Rat.cast_injective (α:=K)
  apply mul_left_cancel₀ (p.sqrt_ne ht)
  linear_combination -he/2

theorem Chords.turn_onto (ht : t^2=A) (i : Fin m) {ζ : K} (hz : ζ^m=1) :
    ∃ j, turn s t i j = ζ := by
  have hm : 0 < m := by have := p.size; omega
  have he : univ.image (turn s t i) = nthRootsFinset m 1 := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro a ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp ha
      exact (mem_nthRootsFinset hm _).mpr (p.turn_power ht i j)
    rw [card_image_of_injective _ (p.turn_inj ht i),card_univ,Fintype.card_fin,nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)
  have hmζ := (mem_nthRootsFinset hm _).mpr hz
  rw [← he] at hmζ
  obtain ⟨j,_,h⟩ := mem_image.mp hmζ
  exact ⟨j,h⟩

end StanleyM3.Many
end

-- === StanleyM3.Many.Opposite ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {x y : Fin m → ℚ} {s : Fin m → Fin m → ℚ} {A B : ℚ}
variable (p : Chords x y s A B)
variable {K : Type} [Field K] [CharZero K] {t : K}
include p


theorem Chords.degree (ht : t^2=A) {ζ : K} (hz : IsPrimitiveRoot ζ m) :
    (minpoly ℚ ζ).natDegree ≤ 2 := by
  have hm := p.size
  let i : Fin m := ⟨0,by omega⟩
  obtain ⟨j,hj⟩ := p.turn_onto ht i hz.pow_eq_one
  have h : i ≠ j := fun he => hz.ne_one (by omega) (hj.symm.trans ((p.turn_one ht).mpr he))
  let a := s i j ^ 2 - A
  let c := -2 * (s i j ^ 2 + A)
  let P : ℚ[X] := C a * X^2 + C c * X + C a
  have hp : P.natDegree = 2 := natDegree_quadratic (sub_ne_zero.mpr (p.den h))
  have h₁ : ((s i j:K)-t)*ζ=(s i j:K)+t := by
    rw [← hj,turn,ite_eq_right h,mul_div_cancel₀ _ (p.shift_ne ht h)]
  have h₂ : aeval ζ P = 0 := by
    simp only [P,a,c,map_add,map_mul,map_sub,map_neg,map_pow,map_ofNat,aeval_C,aeval_X]
    have h₃ : t^2=algebraMap ℚ K A := ht
    rw [← h₃,show algebraMap ℚ K (s i j) = (s i j:K) from rfl]
    linear_combination (((s i j:K)+t)*ζ - ((s i j:K)-t))*h₁
  have hne := ne_zero_of_natDegree_gt (show 0 < P.natDegree by rw [hp];omega)
  exact (natDegree_le_of_dvd (minpoly.dvd ℚ ζ h₂) hne).trans hp.le

theorem Chords.classify : m=4 ∨ m=6 := by
  have hm := p.size
  let : NeZero m := ⟨by omega⟩
  let F := AlgebraicClosure ℚ
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot F m
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (A:F) zero_lt_two
  have hp := p.degree ht hζ
  rw [← hζ.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat (by omega)),
    natDegree_cyclotomic] at hp
  exact (Moments.small_totient (by omega) hp).resolve_left (by omega)

theorem Chords.opposite (i : Fin m) : ∃ j, i ≠ j ∧ s i j = 0 := by
  let F := AlgebraicClosure ℚ
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (A:F) zero_lt_two
  have hv : Even m := by rcases p.classify with rfl|rfl <;> decide
  obtain ⟨j,hj⟩ := p.turn_onto ht i (hv.neg_one_pow (α:=F))
  have h : i ≠ j := by
    intro he
    rw [(p.turn_one ht).mpr he] at hj
    norm_num at hj
  refine ⟨j,h,?_⟩
  rw [turn,ite_eq_right h,div_eq_iff (p.shift_ne ht h)] at hj
  have he : (s i j:F)=0 := by linear_combination hj/2
  exact_mod_cast he

end StanleyM3.Many
end

-- === StanleyM3.Many.Setup ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}

abbrev T := Polynomial ℚ

def pencil (A E B : Fin m → T) (w z v : T) : T :=
  ∏ i, (w + A i + z * E i + v * B i)

def spread (A A' E B B' : Fin m → T) (w z v : T) : T :=
  pencil A E B w z v - pencil A' E B' w z v

/-- The strip of allowed original weights recovers the product on freeing the
largest variable. The other two marks have costs 1 and g+1 respectively. -/
def Strip (d : ℕ) (A A' E B B' : Fin m → T) : Prop :=
  ∀ (i : Fin m) (g n : ℕ), g+1 < d →
    (∀ z v : T, X^n ∣ ∏ j, (A i-A' j + X*z*(E i-E j) + X^(g+1)*v*(B i-B' j))) →
    ∀ w z v : T, X^n ∣ spread A A' E B B' w (X*z) (X^(g+1)*v)

/-- The input is over one rational evaluation of the unmarked variables.
The polynomial J may have degree e. Its constant term must vanish. -/
structure Sheet (d e u : ℕ) (A A' E B B' Z J : Fin m → T)
    (ρ : Fin m → Fin m → ℕ) : Prop where
  size : 4 ≤ m
  pos : 0 < e
  low : e ≤ u
  wide : u < d
  symm : ∀ i j, ρ i j = ρ j i
  between : ∀ i j, i ≠ j → u ≤ ρ i j ∧ ρ i j < d
  achieved : ∃ i j, i ≠ j ∧ ρ i j = u
  e_order : ∀ i j, i ≠ j →
    X^(ρ i j) ∣ E i-E j ∧ (E i-E j).coeff (ρ i j) ≠ 0
  z_order : ∀ i j, i ≠ j →
    X^(ρ i j) ∣ Z i-Z j ∧ (Z i-Z j).coeff (ρ i j) ≠ 0
  z_unit : ∀ i, (Z i).coeff 0 ≠ 0
  raw : ∀ i j, X^d ∣ A i-A' j
  diagonal : ∀ i, X^(d+e) ∣ A i-A' i
  common : ∀ i j, X ∣ B i-B' j
  attach : ∀ i, X^(d+e) ∣ (B i-B' i)-Z i*J i
  short : ∀ i, (J i).natDegree ≤ e
  wrong : ∃ i, J i ≠ 0
  strip : Strip d A A' E B B'

end StanleyM3.Many
end

-- === StanleyM3.Many.Order ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}

def Van (n : ℕ) (p : T) : Prop := X^n ∣ p

structure Term (n : ℕ) (p : T) (t : ℚ) : Prop where
  low : Van n p
  coeff : p.coeff n=t

variable {p q r' v w z : T} {s t : ℚ}

theorem Van.dvd (h : Van n p) : X^n ∣ p := h

theorem Van.zero (n : ℕ) : Van n 0 := dvd_zero _

theorem Van.bottom (p : T) : Van 0 p := by simp [Van]

theorem Van.down (h : Van n p) (he : k ≤ n) : Van k p :=
  (pow_dvd_pow X he).trans h.dvd

theorem Van.at_zero (h : Van n p) (he : k < n) : p.coeff k = 0 :=
  X_pow_dvd_iff.mp h.dvd k he

theorem Van.add (h : Van n p) (h' : Van n q) : Van n (p+q) := dvd_add h.dvd h'.dvd

theorem Van.sub (h : Van n p) (h' : Van n q) : Van n (p-q) := dvd_sub h.dvd h'.dvd

theorem Van.opp (h : Van n p) : Van n (-p) := dvd_neg.mpr h.dvd

theorem Van.symm (h : Van n (p-q)) : Van n (q-p) := by simpa only [neg_sub] using h.opp

theorem Van.trans (h : Van n (p-q)) (h' : Van n (q-v)) : Van n (p-v) := by
  simpa only [sub_add_sub_cancel] using h.add h'

theorem Van.right (h : Van n p) (q : T) : Van n (p*q) := dvd_mul_of_dvd_left h.dvd _

theorem Van.left (h : Van n p) (q : T) : Van n (q*p) := dvd_mul_of_dvd_right h.dvd _

theorem Van.mul (h : Van n p) (h' : Van k q) : Van (n+k) (p*q) := by
  rw [Van,pow_add];exact mul_dvd_mul h.dvd h'.dvd

theorem Van.scale (h : Van n p) (k : ℕ) : Van (k+n) (X^k*p) :=
  (show Van k (X^k) from dvd_refl _).mul h

theorem Van.unscale (h : Van (k+n) (X^k*p)) : Van n p := by
  rw [Van,pow_add] at h
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp h

theorem Van.step (h : Van n p) (he : p.coeff n=0) : Van (n+1) p := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|hh
  · exact he
  exact h.at_zero hh

theorem Van.same (h : Van n (p-q)) (he : k<n) : p.coeff k=q.coeff k :=
  sub_eq_zero.mp (by rw [← coeff_sub]; exact h.at_zero he)

theorem Van.kill (h : Van n p) (he : p.natDegree < n) : p=0 := by
  ext i
  rw [coeff_zero]
  by_cases hi : i<n
  · exact h.at_zero hi
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem Van.sum {ι : Type} {f : ι → T} {S : Finset ι}
    (h : ∀ i ∈ S, Van n (f i)) : Van n (∑ i ∈ S,f i) :=
  Finset.dvd_sum (fun i hi => (h i hi).dvd)

theorem Van.prod {ι : Type} {f : ι → T} {S : Finset ι} {k : ι → ℕ}
    (h : ∀ i ∈ S, Van (k i) (f i)) : Van (∑ i ∈ S,k i) (∏ i ∈ S,f i) := by
  rw [Van,← prod_pow_eq_pow_sum]
  exact prod_dvd_prod_of_dvd _ _ (fun i hi => (h i hi).dvd)

end StanleyM3.Many
end

-- === StanleyM3.Many.Terms ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {p q r' v w z : T} {s t : ℚ}

theorem Term.zero (p : T) : Term 0 p (p.coeff 0) := ⟨.bottom _,rfl⟩

theorem Van.term (h : Van n p) : Term n p (p.coeff n) := ⟨h,rfl⟩

theorem first_term (hp : p ≠ 0) : ∃ n t, Term n p t ∧ t ≠ 0 := by
  refine ⟨p.natTrailingDegree,_,⟨?_,rfl⟩,coeff_natTrailingDegree_ne_zero.mpr hp⟩
  exact X_pow_dvd_iff.mpr (fun k hk => coeff_eq_zero_of_lt_natTrailingDegree hk)

theorem Term.le (h : Term n p t) (ht : t ≠ 0) (h' : Van k p) : k ≤ n :=
  le_of_not_gt (fun he => ht (h.coeff.symm.trans (h'.at_zero he)))

theorem Term.mul (h : Term n p t) (h' : Term k q s) : Term (n+k) (p*q) (t*s) := by
  refine ⟨h.low.mul h'.low,?_⟩
  rw [← h.coeff,← h'.coeff]
  obtain ⟨P,hP⟩ := h.low.dvd
  obtain ⟨Q,hQ⟩ := h'.low.dvd
  rw [hP,hQ,mul_mul_mul_comm,← pow_add]
  simp only [coeff_X_pow_mul',le_refl,ite_true,Nat.sub_self,← constantCoeff_apply,map_mul]

theorem Term.scale (h : Term n p t) (k : ℕ) : Term (k+n) (X^k*p) t :=
  ⟨h.low.scale k,by rw [add_comm,coeff_X_pow_mul,h.coeff]⟩

theorem Term.unscale (h : Term (k+n) (X^k*p) t) : Term n p t :=
  ⟨h.low.unscale,by rw [← h.coeff,add_comm,coeff_X_pow_mul]⟩

theorem Term.add (h : Term n p s) (h' : Term n q t) : Term n (p+q) (s+t) :=
  ⟨h.low.add h'.low,by rw [coeff_add,h.coeff,h'.coeff]⟩

theorem Term.sub (h : Term n p s) (h' : Term n q t) : Term n (p-q) (s-t) :=
  ⟨h.low.sub h'.low,by rw [coeff_sub,h.coeff,h'.coeff]⟩

theorem Term.replace (h : Term n p t) (h' : Van (n+1) (q-p)) : Term n q t := by
  have hh := (h'.down (show n ≤ n+1 by omega)).add h.low
  rw [sub_add_cancel] at hh
  exact ⟨hh,(h'.same (Nat.lt_succ_self n)).trans h.coeff⟩

theorem Term.prod {ι : Type} {f : ι → T} {S : Finset ι} {k : ι → ℕ} {b : ι → ℚ}
    (h : ∀ i ∈ S,Term (k i) (f i) (b i)) :
    Term (∑ i ∈ S,k i) (∏ i ∈ S,f i) (∏ i ∈ S,b i) := by
  induction S using Finset.induction_on with
  | empty => simp; exact ⟨.bottom _,by simp⟩
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Term.cancel (h : Term n p t) (ht : t ≠ 0) (h' : Van (n+k) (p*q)) : Van k q := by
  by_cases hq : q=0
  · rw [hq]; exact .zero _
  obtain ⟨d,s,hd,hs⟩ := first_term hq
  exact hd.low.down (Nat.le_of_add_le_add_left ((h.mul hd).le (mul_ne_zero ht hs) h'))

end StanleyM3.Many
end

-- === StanleyM3.Many.Sampling ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {p q r' v w z : T} {s t : ℚ}

/-- Pointwise accuracy at rational arguments detects all coefficients.
No division by any nonconstant polynomial in the parameter is used. -/
theorem sample {F : T[X]} (h : ∀ r : ℚ, Van n (F.eval (C r))) :
    C (X^n : T) ∣ F := by
  induction n generalizing F with
  | zero => simp
  | succ n ih =>
    have h₀ : F.map constantCoeff = (0:T) := by
      apply Polynomial.funext
      intro r
      have hh := congrArg id (eval_map_apply (p:=F) constantCoeff (C r))
      simp only [id_eq,constantCoeff_apply,coeff_C_zero] at hh
      rw [hh,eval_zero]
      exact (h r).at_zero (by omega)
    have hd : C (X:T) ∣ F := (C_dvd_iff_dvd_coeff _ _).mpr fun i => by
      rw [X_dvd_iff,← constantCoeff_apply,← coeff_map,h₀,coeff_zero]
    obtain ⟨G,rfl⟩ := hd
    rw [pow_succ',map_mul]
    refine mul_dvd_mul (dvd_refl _) (ih ?_)
    intro r
    have hh := h r
    rw [eval_mul,eval_C,Van,pow_succ'] at hh
    exact (mul_dvd_mul_iff_left X_ne_zero).mp hh

theorem sampled {F : T[X]} (h : ∀ r : T, Van n (F.eval r)) (k : ℕ) :
    Van n (F.coeff k) := (C_dvd_iff_dvd_coeff _ _).mp (sample (fun r => h (C r))) k

theorem lipschitz {F : T[X]} (h : ∀ r : T, Van n (F.eval r)) (hp : Van k (p-q)) :
    Van (n+k) (F.eval p-F.eval q) := by
  obtain ⟨G,rfl⟩ := sample (fun r => h (C r))
  rw [eval_mul,eval_mul,eval_C,eval_C,← mul_sub]
  apply Van.scale
  exact hp.dvd.trans (sub_dvd_eval_sub _ _ _)

end StanleyM3.Many
end

-- === StanleyM3.Many.Congruence ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {p q r' v w z : T} {s t : ℚ}

theorem Van.combine (h : Van n (p-q)) (h' : Van n (v-w)) : Van n (p*v-q*w) := by
  rw [show p*v-q*w=(p-q)*v+q*(v-w) by ring]
  exact (h.right _).add (h'.left _)

theorem Van.cancel_unit (h : Van n (p*q)) (hp : p.coeff 0 ≠ 0) : Van n q :=
  (Term.zero p).cancel hp (by rw [zero_add]; exact h)

theorem Van.nat {l : ℕ} (h : Van n (↑l * q)) (hl : 0 < l) : Van n q := by
  apply h.cancel_unit
  rw [← constantCoeff_apply,map_natCast]
  exact Nat.cast_ne_zero.mpr hl.ne'

theorem Van.scale_right (h : Van n p) (k : ℕ) : Van (n+k) (p*X^k) := by
  rw [add_comm,mul_comm];exact h.scale k

theorem Van.equal {ι : Type} {S : Finset ι} {a b : ι → T}
    (h : ∀ i ∈ S, Van n (a i-b i)) : Van n ((∑ i ∈ S,a i)-∑ i ∈ S,b i) := by
  rw [← sum_sub_distrib]
  exact .sum h

open Moments
variable {x y : Fin m → T}

theorem elem_low (h : ∀ j, j ≤ k → Van n ((rootsPoly x-rootsPoly y).coeff (m-j))) :
    Van n (elem x k-elem y k) := by
  by_cases hk : k ≤ m
  · have hh := h k le_rfl
    rw [coeff_sub,rootsPoly_coeff _ (Nat.sub_le ..),rootsPoly_coeff _ (Nat.sub_le ..),
      Nat.sub_sub_self hk,← mul_sub] at hh
    exact hh.cancel_unit (by simp [← constantCoeff_apply])
  rw [elem_vanish _ (by rw [Fintype.card_fin];omega),elem_vanish _ (by rw [Fintype.card_fin];omega),
    sub_zero]
  exact .zero _

theorem newton_error (hk : 0 < k) (h : ∀ j, j < k → Van n (elem x j-elem y j))
    (hp : ∀ j, j < k → Van n (power x j-power y j)) :
    Van n ((power x k-power y k)-(-1)^(k+1)*k*(elem x k-elem y k)) := by
  rw [newton_power x hk,newton_power y hk,mul_sub,show ∀ a b c d : T, a-b-(c-d)-(a-c) = -(b-d) from by intros; ring]
  apply Van.opp
  apply Van.equal
  intro a ha
  obtain ⟨ha,ht⟩ := mem_filter.mp ha
  have := mem_antidiagonal.mp ha
  obtain ⟨h₁,h₂⟩ := Set.mem_Ioo.mp ht
  exact (Van.combine (by rw [← mul_sub];exact (h _ h₂).left _) (hp _ (by omega)))

theorem power_low (h : ∀ j, j ≤ k → Van n (elem x j-elem y j)) :
    Van n (power x k-power y k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k.eq_zero_or_pos with rfl|hk
    · rw [power_zero,power_zero,sub_self];exact .zero _
    have hh := newton_error hk (fun j hj => h j hj.le)
      (fun j hj => ih j hj (fun i hi => h i (hi.trans hj.le)))
    simpa only [sub_add_cancel] using hh.add ((h k le_rfl).left ((-1)^(k+1)*(k:T)))

end StanleyM3.Many
end

-- === StanleyM3.GeoRows.RestoreBasis ===
section
/-! All integral polynomials in the scaled labels pass the weighted
moment test.  A polynomial in the unscaled labels can be added at
order n so long as its degree is at most n/u. -/
namespace StanleyM3.GeoRows.Restore
open Polynomial Finset Many
open scoped Classical
variable {m n u r s : ℕ} {L Z J : Fin m → T} {γ : Fin m → ℚ} {Q U : T}


def label (u : ℕ) (x : ℚ) : T := X^u*C x

theorem label_term (u : ℕ) (x : ℚ) : Term u (label u x) x := by
  have he := (Term.zero (C x)).scale u
  rwa [add_zero,coeff_C_zero] at he

theorem weighted (hJ : ∀ i, Van s (J i))
    (hα : ∀ r, r+1<m → (∑ i,J i*C (γ i)^r)=0) (u : ℕ) (P : T[X]) :
    Van (s+(m-1)*u) (∑ i, J i * P.eval (label u (γ i))) := by
  simp only [eval_eq_sum_range,mul_sum]
  rw [sum_comm]
  apply Van.sum
  intro j _
  by_cases hj : j+1<m
  · have he (i) : J i * (P.coeff j * label u (γ i)^j) =
        P.coeff j * X^(u*j) * (J i*C (γ i)^j) := by
      rw [label,mul_pow,← pow_mul];ring
    simp only [he,← mul_sum,hα _ hj,mul_zero]
    exact Van.zero _
  apply Van.sum
  intro i _
  have ht := (hJ i).scale_right (j*u)
  apply Van.down _ (Nat.add_le_add_left (Nat.mul_le_mul_right u (by omega : m-1 ≤ j)) s)
  rw [label,mul_pow,← pow_mul,Nat.mul_comm u j,
    show J i*(P.coeff j*(X^(j*u)*C (γ i)^j)) = J i*X^(j*u)*(P.coeff j*C (γ i)^j) by ring]
  exact ht.right _

def lift (u n : ℕ) (R : T) : T[X] :=
  ∑ j ∈ range (R.natDegree+1), C (X^(n-j*u)*C (R.coeff j)) * X^j

theorem eval_lift (hu : 0<u) {R : T} (hd : R.natDegree ≤ n/u) (x : ℚ) :
    (lift u n R).eval (label u x) = X^n*C (R.eval x) := by
  rw [lift,eval_finsetSum,eval_eq_sum_range,map_sum,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hb : j*u ≤ n := (Nat.le_div_iff_mul_le hu).mp
    ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hd)
  rw [eval_mul,eval_C,eval_pow,eval_X,label,mul_pow,← pow_mul,Nat.mul_comm u j,
    mul_mul_mul_comm,← pow_add,Nat.sub_add_cancel hb,map_mul,map_pow]

theorem weights (hγ : Function.Injective γ)
    (hα : ∀ r, r+1<m → (∑ i,J i*C (γ i)^r)=0) (hj : ∃ i,(J i).coeff s ≠ 0) :
    ∃ c : ℚ, c ≠ 0 ∧ ∀ i, (J i).coeff s = c * Moments.alpha γ i := by
  have hh (r : ℕ) (hr : r+0+1<m) : ∑ i,(J i).coeff s*γ i^r=0 := by
    have h := congrArg (fun A : T => A.coeff s) (hα r hr)
    simpa only [finsetSum_coeff,← map_pow,coeff_mul_C,coeff_zero] using h
  obtain ⟨P,hP,hv⟩ := (Moments.low_moments_iff (d:=0) hγ (fun i => (J i).coeff s)).mp hh
  have he (i) : (J i).coeff s=P.coeff 0*Moments.alpha γ i := by
    rw [hv i,eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hP),eval_C,coeff_C_zero,mul_comm]
  obtain ⟨i,hi⟩ := hj
  exact ⟨P.coeff 0,left_ne_zero_of_mul ((he i).symm.trans_ne hi),he⟩

end StanleyM3.GeoRows.Restore
end

-- === StanleyM3.GeoRows.RestoreLayer ===
section
/-! Compare a branch with its current approximation.  The first
possible error in the (r+1)st power is the linear term in the error.
The simultaneous change of the factor Z costs at least u more. -/
namespace StanleyM3.GeoRows.Restore
open Polynomial Finset Many
open scoped Classical
variable {m n u r s : ℕ} {L Z J : Fin m → T} {γ : Fin m → ℚ} {Q U : T}

variable {A B D G : T} {v : ℚ}

theorem power_term (ha : Term u A v) (r : ℕ) : Term (r*u) (A^r) (v^r) := by
  induction r with
  | zero => simp only [pow_zero,zero_mul];exact ⟨.bottom _,by simp⟩
  | succ r ih => rw [Nat.succ_mul,pow_succ,pow_succ];exact ih.mul ha

theorem diff_term (ha : Term u A v) (hb : Term u B v) (h : Van n (A-B)) (r : ℕ) :
    Term (r*u+n) (A^(r+1)-B^(r+1)) (((r+1 : ℕ) : ℚ)*v^r*(A-B).coeff n) := by
  induction r with
  | zero => simpa using h.term
  | succ r ih =>
    have hh := ih.mul ha
    rw [add_right_comm,← Nat.succ_mul] at hh
    have he := hh.add ((power_term hb (r+1)).mul h.term)
    convert he using 1
    · ring
    push_cast
    ring

theorem row_edge (hu : 0<u) (hn : u<n) (hQ : Q.coeff 0 = 0)
    (ha : Term u A v) (h : Van n (A-B)) (hD : Van s D) (U G : T) (r : ℕ) :
    ((U+A-Q*G)*D*A^(r+1)-D*((U+B-Q*G)*B^(r+1))).coeff (s+(r*u+n)) =
      U.coeff 0 * ((r+1 : ℕ) : ℚ) * (D.coeff s * (A-B).coeff n * v^r) := by
  have hb := ha.replace (h.symm.down hn)
  have hz : Term 0 (U+A-Q*G) (U.coeff 0) := by
    refine ⟨.bottom _,?_⟩
    rw [coeff_sub,coeff_add,ha.low.at_zero hu,add_zero]
    simp only [← constantCoeff_apply,map_mul]
    rw [show constantCoeff Q=0 from hQ,zero_mul,sub_zero]
  have he := (hD.term.mul hz).mul (diff_term ha hb h r)
  rw [Nat.add_zero] at he
  have hh := (hD.mul h).mul (power_term hb (r+1)).low
  have hl : s+(r*u+n)<s+n+(r+1)*u := by rw [Nat.succ_mul];omega
  rw [show (U+A-Q*G)*D*A^(r+1)-D*((U+B-Q*G)*B^(r+1)) =
      D*(U+A-Q*G)*(A^(r+1)-B^(r+1)) + D*(A-B)*B^(r+1) by ring,
    coeff_add,he.coeff,hh.at_zero hl,add_zero]
  ring

theorem moment_bound (hu : 0<u) (hr : r+n/u+1<m) : r*u+n < (m-1)*u := by
  have he := (Nat.div_lt_iff_lt_mul hu).mp (by omega : n/u < m-1-r)
  have hh : (m-1-r)*u+r*u=(m-1)*u := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (Nat.le_sub_one_of_lt
      ((Nat.le_add_right r (n/u)).trans_lt (Nat.lt_of_succ_lt hr)))]
  omega

theorem layer_moment (hu : 0<u) (hn : u<n) (hQ : Q.coeff 0=0)
    (hL : ∀ i, Van u (L i) ∧ (L i).coeff u=γ i)
    (hZ : ∀ i, Z i=U+L i-Q*(X^u*C (γ i))) (hJ : ∀ i, Van s (J i))
    (hα : ∀ r, r+1<m → (∑ i,J i*C (γ i)^r)=0)
    (hM : ∀ r, r+1<m → Van (s+(m-1)*u+1) (∑ i,Z i*J i*L i^r))
    (hU : U.coeff 0≠0) {P : T[X]} (hP : ∀ i, Van n (L i-P.eval (label u (γ i))))
    (hr : r+n/u+1<m) :
    ∑ i,(J i).coeff s*(L i-P.eval (label u (γ i))).coeff n*γ i^r = 0 := by
  have hd := (Nat.le_div_iff_mul_le hu).mpr
    (by rw [one_mul];exact hn.le : 1*u≤n)
  let F : T[X] := (C U+P-C Q*X)*P^(r+1)
  have hm := ((hM (r+1) (by omega)).down (Nat.le_succ _)).sub (weighted hJ hα u F)
  have hv := hm.at_zero (Nat.add_lt_add_left (moment_bound hu hr) s)
  rw [← sum_sub_distrib,finsetSum_coeff] at hv
  apply mul_left_cancel₀ (mul_ne_zero hU
    (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r) : ((r+1 : ℕ) : ℚ)≠0))
  rw [mul_zero,mul_sum,← hv]
  refine sum_congr rfl fun i _ => ?_
  simp only [F,eval_mul,eval_sub,eval_add,eval_C,eval_X,eval_pow,hZ i]
  exact (row_edge hu hn hQ ⟨(hL i).1,(hL i).2⟩ (hP i) (hJ i) U (label u (γ i)) r).symm

end StanleyM3.GeoRows.Restore
end

-- === StanleyM3.GeoRows.Restore ===
section
/-! The distinct-residue step of rigidity.  At order n the low
moments force a polynomial of degree at most n/u on the label column.
Lifting it successively constructs a common integral polynomial for L
to every requested finite precision. -/
namespace StanleyM3.GeoRows.Restore
open Polynomial Finset Many
open scoped Classical
variable {m n u r s : ℕ} {L Z J : Fin m → T} {γ : Fin m → ℚ} {Q U : T}

theorem approximate (hu : 0<u)
    (hγ : Function.Injective γ) (hQ : Q.coeff 0=0)
    (hL : ∀ i, Van u (L i) ∧ (L i).coeff u=γ i)
    (hZ : ∀ i, Z i=U+L i-Q*(X^u*C (γ i))) (hJ : ∀ i, Van s (J i))
    (hα : ∀ r, r+1<m → (∑ i,J i*C (γ i)^r)=0)
    (hM : ∀ r, r+1<m → Van (s+(m-1)*u+1) (∑ i,Z i*J i*L i^r))
    (hU : U.coeff 0≠0) (hj : ∃ i,(J i).coeff s≠0)
    (hn : u+1≤n) :
    ∃ P : T[X], ∀ i, Van n (L i-P.eval (label u (γ i))) := by
  obtain ⟨c,hc,he⟩ := weights hγ hα hj
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨X,fun i => ?_⟩
    rw [eval_X]
    exact ((hL i).1.sub (label_term u (γ i)).low).step
      (by rw [coeff_sub,(label_term u (γ i)).coeff,(hL i).2,sub_self])
  | succ n hn ih =>
    obtain ⟨P,hP⟩ := ih
    let H (i : Fin m) := (L i-P.eval (label u (γ i))).coeff n
    have hh (r : ℕ) (hr : r+n/u+1<m) :
        ∑ i, Moments.alpha γ i*H i*γ i^r=0 := by
      apply mul_left_cancel₀ hc
      rw [mul_zero,mul_sum]
      refine Eq.trans (sum_congr rfl ?_) (layer_moment hu hn hQ hL hZ hJ hα hM hU hP hr)
      intro i _
      rw [he i];unfold H;ring
    obtain ⟨R,hR,hr⟩ := Moments.poly_of_low_moments hγ hh
    refine ⟨P+lift u n R,fun i => ?_⟩
    rw [eval_add,eval_lift hu hR,hr,← sub_sub]
    exact ((hP i).sub (label_term n (H i)).low).step
      (by rw [coeff_sub,(label_term n (H i)).coeff];exact sub_self _)

theorem pow_close {A B : T} (h : Van n (A-B)) (r : ℕ) : Van n (A^r-B^r) := by
  induction r with
  | zero => rw [pow_zero,pow_zero,sub_self];exact .zero _
  | succ r ih => rw [pow_succ,pow_succ];exact ih.combine h

theorem recover (hJ : ∀ i, Van s (J i))
    (hα : ∀ r, r+1<m → (∑ i,J i*C (γ i)^r)=0)
    {P : T[X]} (hP : ∀ i, Van ((m-1)*u) (L i-P.eval (label u (γ i)))) (r : ℕ) :
    Van (s+(m-1)*u) (∑ i,J i*(X^u*C (γ i))*L i^r) := by
  have he := weighted hJ hα u (X*P^r)
  have hv : Van (s+(m-1)*u) ((∑ i,J i*(X^u*C (γ i))*L i^r)-
      ∑ i, J i * (X*P^r).eval (label u (γ i))) := by
    apply Van.equal
    intro i _
    rw [eval_mul,eval_X,eval_pow,← mul_assoc (J i) (label _ _),label,← mul_sub]
    exact ((hJ i).right _).mul (pow_close (hP i) r)
  simpa only [sub_add_cancel] using hv.add he

end StanleyM3.GeoRows.Restore

namespace StanleyM3.GeoRows
open Polynomial Finset Many
variable {m u s : ℕ} {L Z J : Fin m → T} {γ : Fin m → ℚ} {Q U : T}

theorem restore (hm : 4≤m) (hu : 0<u)
    (hγ : Function.Injective γ) (hQ : Q.coeff 0=0)
    (hL : ∀ i, Van u (L i) ∧ (L i).coeff u=γ i)
    (hZ : ∀ i, Z i=U+L i-Q*(X^u*C (γ i))) (hJ : ∀ i, Van s (J i))
    (hα : ∀ r, r+1<m → (∑ i,J i*C (γ i)^r)=0)
    (hM : ∀ r, r+1<m → Van (s+(m-1)*u+1) (∑ i,Z i*J i*L i^r))
    (hU : U.coeff 0≠0) (hj : ∃ i,(J i).coeff s≠0) :
    ∀ r, r+1<m → Van (s+(m-1)*u) (∑ i,J i*(X^u*C (γ i))*L i^r) := by
  have hb := Nat.mul_le_mul_right u (show 2≤m-1 by omega)
  obtain ⟨P,hP⟩ := Restore.approximate hu hγ hQ hL hZ hJ hα hM hU hj
    (by omega : u+1≤(m-1)*u)
  exact fun r _ => Restore.recover hJ hα hP r

end StanleyM3.GeoRows
end

-- === StanleyM3.Many.Projection ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {x y z : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {a₀ b₀ w w' : T}
open Moments

def line (x y : Fin m → T) (a b : T) (i : Fin m) := a*x i+b*y i

def gap (x y z : Fin m → T) (a b : T) :=
  rootsPoly (line x y a b) - rootsPoly (line x z a b)

/-- The two symmetric products agree to order f. At the next n
layers only the term independent of the translated variable remains. -/
structure Projective (x y z : Fin m → T) (f n : ℕ) : Prop where
  low : ∀ a b w : T, Van f ((gap x y z a b).eval w)
  stable : ∀ a b w w' : T, Van (f+n) ((gap x y z a b).eval w-(gap x y z a b).eval w')

theorem gap_eval (x y z : Fin m → T) (a b w : T) :
    (gap x y z a b).eval w = spread 0 0 x y z w (-a) (-b) := by
  rw [gap,eval_sub,eval_rootsPoly,eval_rootsPoly]
  simp only [line,spread,pencil,Pi.zero_apply,add_zero,
    neg_mul,sub_eq_add_neg,neg_add,add_assoc]

variable (p : Projective x y z f n)
include p

theorem Projective.all (a b : T) (k : ℕ) :
    Van f (power (line x y a b) k-power (line x z a b) k) := by
  apply power_low
  intro j _
  exact elem_low (fun i _ => sampled (p.low a b) _)

theorem Projective.early (a b : T) (hk : k<m) :
    Van (f+n) (elem (line x y a b) k-elem (line x z a b) k) := by
  let F := gap x y z a b
  have h : ∀ w, Van (f+n) ((F-C (F.eval 0)).eval w) := fun w => by
    rw [eval_sub,eval_C]; exact p.stable a b w 0
  apply elem_low
  intro j hj
  have hv := sampled h (m-j)
  rw [coeff_sub,coeff_C,ite_eq_right (by omega),sub_zero] at hv
  exact hv

theorem Projective.lower (a b : T) (hk : k<m) :
    Van (f+n) (power (line x y a b) k-power (line x z a b) k) :=
  power_low (fun _ hj => p.early a b (hj.trans_lt hk))

theorem Projective.front (a b : T) (hm : 0<m) :
    Van (f+n) ((power (line x y a b) m-power (line x z a b) m) +
      m * (gap x y z a b).eval w) := by
  have he := newton_error hm (fun _ => p.early a b) (fun _ => p.lower a b)
  have hv := p.stable a b w 0
  let F := gap x y z a b
  have h₀ : F.eval 0=(-1)^m*(elem (line x y a b) m-elem (line x z a b) m) := by
    unfold F gap
    rw [← coeff_zero_eq_eval_zero,coeff_sub,rootsPoly_coeff _ (Nat.zero_le _),
      rootsPoly_coeff _ (Nat.zero_le _),tsub_zero,← mul_sub]
  change Van _ ((gap x y z a b).eval w - F.eval 0) at hv
  rw [h₀] at hv
  convert he.add (hv.left m) using 1
  rw [pow_succ];ring

end StanleyM3.Many
end

-- === StanleyM3.Many.Tests ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {x y z : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {a₀ b₀ w w' : T}
open Moments

def moments (x d : Fin m → T) (k : ℕ) := ∑ i, d i * (x i)^k

def polyPower (x y z : Fin m → T) (k : ℕ) : T[X] :=
  ∑ i, ((X*C (y i) + C (x i))^k - (X*C (z i) + C (x i))^k)

def jump (y z : Fin m → T) (l : ℕ) (i : Fin m) := y i ^ l-z i ^ l

theorem poly_eval (x y z : Fin m → T) (k : ℕ) (b : T) :
    (polyPower x y z k).eval b = power (line x y 1 b) k-power (line x z 1 b) k := by
  simp only [polyPower,eval_finsetSum,eval_sub,eval_pow,eval_add,eval_mul,eval_C,eval_X,
    line,power,one_mul,add_comm (b*_ : T),sum_sub_distrib]

theorem linear_coeff (p q : T) (h : r ≤ k) :
    ((X*C q+C p)^k).coeff r = k.choose r * (q^r*p^(k-r)) := by
  rw [add_pow,finsetSum_coeff,sum_eq_single_of_mem r (mem_range.mpr (by omega))]
  · rw [mul_pow,mul_assoc,mul_assoc,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self]
    rw [← constantCoeff_apply,map_mul,map_pow,map_mul,map_pow,map_natCast]
    simp only [constantCoeff_apply,coeff_C_zero]
    ring
  intro j _ hj
  rw [mul_pow,mul_assoc,mul_assoc,← map_pow,← map_pow,← map_natCast C,
    ← map_mul,← map_mul,mul_comm,coeff_C_mul_X_pow,ite_eq_right (Ne.symm hj)]

theorem poly_coeff (x y z : Fin m → T) (h : r ≤ k) :
    (polyPower x y z k).coeff r = k.choose r * moments x (jump y z r) (k-r) := by
  rw [polyPower,finsetSum_coeff,moments,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [coeff_sub,linear_coeff _ _ h,linear_coeff _ _ h,jump,sub_mul,mul_sub]

structure Tests (x d : Fin m → T) (f n r : ℕ) : Prop where
  all : ∀ k, Van f (moments x d k)
  low : ∀ k, k+r<m → Van (f+n) (moments x d k)

theorem Projective.tests (p : Projective x y z f n) (r : ℕ) :
    Tests x (jump y z r) f n r := by
  constructor
  · intro k
    have hh := sampled (F:=polyPower x y z (k+r)) (n:=f) (fun b => by
      rw [poly_eval]; exact p.all ..) r
    rw [poly_coeff _ _ _ (by omega),Nat.add_sub_cancel] at hh
    exact hh.nat (Nat.choose_pos (by omega))
  intro k hk
  have hh := sampled (F:=polyPower x y z (k+r)) (n:=f+n) (fun b => by
    rw [poly_eval]; exact p.lower _ _ hk) r
  rw [poly_coeff _ _ _ (by omega),Nat.add_sub_cancel] at hh
  exact hh.nat (Nat.choose_pos (by omega))

end StanleyM3.Many
end

-- === StanleyM3.Many.Eliminate ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {x D y z : Fin m → T} {S : Finset (Fin m)}

def eraseSum (x D : Fin m → T) (S : Finset (Fin m)) (k : ℕ) :=
  ∑ i, D i*x i^k*∏ j ∈ S,(x i-x j)

def value (x : Fin m → T) (i : Fin m) := (x i).coeff 0

def edge (x D : Fin m → T) (f r : ℕ) := (moments x D (m-r)).coeff f

theorem erase_empty (x D : Fin m → T) (k : ℕ) : eraseSum x D ∅ k=moments x D k := by
  simp [eraseSum,moments]

theorem erase_step (x D : Fin m → T) (k : ℕ) (hi : i ∉ S) :
    eraseSum x D (insert i S) k=eraseSum x D S (k+1)-x i*eraseSum x D S k := by
  rw [eraseSum,eraseSum,eraseSum,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [prod_insert hi,pow_succ];ring

theorem coeff_low_mul {p q : T} (h : Van f p) :
    (q*p).coeff f=q.coeff 0*p.coeff f := by
  simpa only [zero_add] using ((Term.zero q).mul h.term).coeff

variable (p : Tests x D f n r)
include p

theorem Tests.erase_all (S : Finset (Fin m)) (k : ℕ) : Van f (eraseSum x D S k) := by
  induction S using Finset.induction_on generalizing k with
  | empty => rw [erase_empty];exact p.all _
  | @insert i S hi ih => rw [erase_step _ _ _ hi];exact (ih _).sub ((ih _).left _)

theorem Tests.erase_low (h : k+S.card+r<m) : Van (f+n) (eraseSum x D S k) := by
  induction S using Finset.induction_on generalizing k with
  | empty => rw [erase_empty];exact p.low _ (by simp at h; exact h)
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at h
    rw [erase_step _ _ _ hi]
    exact (ih (by omega)).sub ((ih (by omega)).left _)

theorem Tests.erase_front (hn : 0<n) (h : k+S.card+r=m) :
    (eraseSum x D S k).coeff f = edge x D f r := by
  induction S using Finset.induction_on generalizing k with
  | empty => rw [erase_empty,edge,show m-r=k by simp at h;omega]
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at h
    rw [erase_step _ _ _ hi,coeff_sub,ih (by omega),
      coeff_low_mul (p.erase_all ..),(p.erase_low (by omega : k+S.card+r<m)).at_zero
        (show f<f+n by omega),mul_zero,sub_zero]

theorem Tests.erase_second (hn : 0<n) (h : k+S.card+r=m+1) (hr : 0<r) :
    (eraseSum x D S k).coeff f = edge x D f (r-1) -
      (∑ i ∈ S,value x i)*edge x D f r := by
  induction S using Finset.induction_on generalizing k with
  | empty =>
    rw [erase_empty,edge,show m-(r-1)=k by simp at h;omega,sum_empty,zero_mul,sub_zero]
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at h
    rw [erase_step _ _ _ hi,coeff_sub,ih (by omega),
      coeff_low_mul (p.erase_all ..),p.erase_front hn (by omega),sum_insert hi,value]
    ring

end StanleyM3.Many
end

-- === StanleyM3.Many.Divided ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {x D y z : Fin m → T} {S : Finset (Fin m)}

def den (x D : Fin m → T) (i : Fin m) := D i * ∏ j ∈ univ.erase i,(x i-x j)

def omitTwo (i j : Fin m) := (univ.erase i).erase j

theorem erase_den (x D : Fin m → T) (i : Fin m) :
    eraseSum x D (univ.erase i) 0 = den x D i := by
  simp only [eraseSum,pow_zero,mul_one]
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · rfl
  intro b hb he
  rw [prod_eq_zero (mem_erase.mpr ⟨he,hb⟩) (sub_self (x b)),mul_zero]

theorem Tests.node (p : Tests x D f n 1) (hn : 0<n) (i : Fin m) :
    Term f (den x D i) (edge x D f 1) := by
  rw [← erase_den]
  exact ⟨p.erase_all _ _,p.erase_front hn (by
    have h := i.isLt
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin];omega)⟩

theorem card_omit (h : i ≠ j) : (omitTwo i j).card+2=m := by
  have hm := Fintype.one_lt_card_iff_nontrivial.mpr (show Nontrivial (Fin m) from ⟨i,j,h⟩)
  rw [Fintype.card_fin] at hm
  rw [omitTwo,card_erase_of_mem (mem_erase.mpr ⟨h.symm,mem_univ _⟩),
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  omega

theorem sum_omit (f : Fin m → ℚ) (h : i ≠ j) :
    ∑ l ∈ omitTwo i j,f l = (∑ l,f l)-f i-f j := by
  rw [omitTwo,eq_sub_iff_add_eq,sum_erase_add _ f (mem_erase.mpr ⟨h.symm,mem_univ _⟩),
    eq_sub_iff_add_eq,sum_erase_add _ f (mem_univ _)]

theorem split_secant (x D L : Fin m → T) (h : i ≠ j) :
    (x i-x j) * (eraseSum x (fun l => D l*L l) (omitTwo i j) 0 -
      L j * eraseSum x D (omitTwo i j) 0) = (L i-L j)*den x D i := by
  simp only [eraseSum,pow_zero,mul_one,mul_sum,← sum_sub_distrib]
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · rw [den,← mul_prod_erase _ _ (mem_erase.mpr ⟨h.symm,mem_univ j⟩ : j ∈ univ.erase i),omitTwo]
    ring
  intro l hl hli
  by_cases he : l=j
  · subst l; ring
  rw [omitTwo,prod_eq_zero (mem_erase.mpr ⟨he,mem_erase.mpr ⟨hli,hl⟩⟩) (sub_self (x l))]
  ring

theorem Tests.secant {L : Fin m → T} (p : Tests x D f n 1)
    (q : Tests x (fun l => D l*L l) f n r)
    (hn : 0<n) (h : i ≠ j) {t : ℚ}
    (hx : Term a (x i-x j) t) {b : ℚ} (hv : Term a (L i-L j) b) :
    t*(eraseSum x (fun l => D l*L l) (omitTwo i j) 0).coeff f = b*edge x D f 1 := by
  have he := p.erase_low (show 0+(omitTwo i j).card+1<m by have := card_omit h;omega)
  have hh := (hx.mul ((q.erase_all (omitTwo i j) 0).sub
    ((he.down (show f≤f+n by omega)).left (L j))).term).coeff
  rw [split_secant x D L h,(hv.mul (p.node hn i)).coeff,coeff_sub,
    (he.left (L j)).at_zero (show f<f+n by omega),sub_zero] at hh
  exact hh.symm

end StanleyM3.Many
end

-- === StanleyM3.GeoRows.GroupSlice ===
section
/-! A restricted sum over one residue group.  Reverse the factors
outside the group so the recursion across the gap is additive. -/
namespace StanleyM3.GeoRows.Group
open Polynomial Finset Many
open scoped Classical
variable {m n k : ℕ} {x V Z J : Fin m → T} {G A : Finset (Fin m)} {l j : Fin m} {P : T}


def sign (G : Finset (Fin m)) (j : Fin m) : ℚ := if j ∈ G then 1 else -1

def part (x V : Fin m → T) (G A : Finset (Fin m)) :=
  ∑ i ∈ G,V i * ∏ j ∈ A, C (sign G j)*(x i-x j)

def front (x V : Fin m → T) (n : ℕ) (G : Finset (Fin m)) :=
  (∏ j,sign G j)*edge x V n 1

theorem front_ne (G : Finset (Fin m)) (hβ : edge x V n 1 ≠ 0) : front x V n G≠0 :=
  mul_ne_zero (prod_ne_zero_iff.mpr fun j _ => by unfold sign;split <;> simp) hβ

theorem part_zero (x V : Fin m → T) (h : G ⊆ A) : part x V G A=0 := by
  apply sum_eq_zero
  intro i hi
  rw [prod_eq_zero (h hi) (by rw [sub_self,mul_zero]),mul_zero]

theorem part_full (x V : Fin m → T) (h : Gᶜ ⊆ A) :
    part x V G A=C (∏ j,sign G j)*eraseSum x V A 0 := by
  have he : (∏ j ∈ A,sign G j)=∏ j,sign G j :=
    prod_subset (subset_univ A) fun j _ hj => by
      rw [sign,ite_eq_left (by_contra fun hn => hj (h (mem_compl.mpr hn)))]
  rw [← he,map_prod,eraseSum,mul_sum,part]
  refine Eq.trans (sum_congr rfl ?_) (sum_subset (subset_univ G) ?_)
  · intro i _
    rw [prod_mul_distrib,pow_zero]; ring
  intro i _ hi
  rw [prod_eq_zero (f:=fun j => x i-x j) (h (mem_compl.mpr hi)) (sub_self (x i)),mul_zero,mul_zero]

theorem part_add (x V : Fin m → T) (hl : l∈G) (hj : j∉G) (hl' : l∉A) (hj' : j∉A) :
    (x j-x l)*part x V G A=part x V G (insert l A)+part x V G (insert j A) := by
  rw [part,part,part,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [prod_insert hl',prod_insert hj',sign,sign,ite_eq_left hl,ite_eq_right hj,map_neg,map_one]
  ring

theorem part_mark (hl : l∈G) (hl' : l∉A)
    (hZ : ∀ i ∈ G, Z i-Z l=P*(x i-x l)) (J : Fin m → T) :
    part x (fun i => Z i*J i) G A =
      Z l*part x J G A+P*part x J G (insert l A) := by
  rw [part,part,part,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [prod_insert hl',sign,ite_eq_left hl,map_one]
  linear_combination J i * (∏ j ∈ A, C (sign G j)*(x i-x j)) * hZ i hi

theorem part_empty (x V : Fin m → T) (G : Finset (Fin m)) : part x V G ∅=∑ i ∈ G,V i := by
  simp [part]

theorem part_bound (A : Finset (Fin m)) : A.card ≤ m := by
  simpa using card_le_univ A

theorem part_small (h : ¬G ⊆ A) : A.card < m := by
  obtain ⟨j,_,hj⟩ := not_subset.mp h
  have he := part_bound (insert j A)
  rw [card_insert_of_notMem hj] at he
  exact he

end StanleyM3.GeoRows.Group
end

end
