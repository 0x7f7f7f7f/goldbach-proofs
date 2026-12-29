import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M03
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Lattice
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.UniqueFactorization

noncomputable section

-- === StanleyM3.Polynomials ===
section
namespace StanleyM3.RTree
open Polynomial

/-- Compute the order and attachment polynomial in a single tree fold. -/
def attach (s : Multiset (ℕ × R)) : ℕ × R :=
  let n := (s.map Prod.fst).sum + 1
  let a := (s.map Prod.snd).prod
  (n, a + complete n a)

def Q (x : RTree) : R := (fold attach x).2
def forest (s : Multiset RTree) : R := (s.map Q).prod
def P (x : RTree) : R := forest x.children
def U (x : RTree) : R := complete x.order x.P
def D (x : RTree) : R[X] := reflect x.order (wt x.Q)
def L (x : RTree) : R[X] := reflect x.order (wt x.P)

theorem fold_order (x : RTree) : (fold attach x).1 = x.order := by
  induction x using RTree.induction with
  | h s ih =>
    rw [fold_node, order_node]
    simp only [attach, total, Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl ih

theorem P_eq (x : RTree) : x.P = (x.children.map Q).prod := rfl
@[simp] theorem P_node (s : Multiset RTree) : (node s).P = forest s := by simp [P]
@[simp] theorem forest_zero : forest 0 = 1 := by simp [forest]
@[simp] theorem forest_cons (x : RTree) (s : Multiset RTree) :
    forest (x ::ₘ s) = x.Q * forest s := by simp [forest]

theorem Q_eq (x : RTree) : x.Q = x.P + x.U := by
  rw [← node_children x]
  unfold U
  rw [P_node, order_node]
  unfold Q
  rw [fold_node]
  simp only [attach, Multiset.map_map, Function.comp_def, fold_order, total, forest]
  rfl

theorem U_pure (x : RTree) : Pure x.order x.U := complete_pure _ _
theorem wt_Q (x : RTree) : wt x.Q = wt x.P + C x.U * X ^ x.order := by
  rw [Q_eq, map_add, U_pure]

theorem forest_bound_aux (s : Multiset RTree)
    (h : ∀ x ∈ s, (wt x.Q).natDegree ≤ x.order ∧ layer x.Q 0 = 1) :
    (wt (forest s)).natDegree ≤ total s ∧ layer (forest s) 0 = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp [layer]
  | @cons x s ih =>
    obtain ⟨h1, h2⟩ := h x (by simp)
    obtain ⟨h3, h4⟩ := ih (fun y hy => h y (by simp [hy]))
    rw [forest_cons, total_cons]
    constructor
    · rw [map_mul]
      exact natDegree_mul_le.trans (Nat.add_le_add h1 h3)
    · unfold layer at *
      simp [map_mul, coeff_mul, h2, h4]

theorem bounds (x : RTree) :
    (wt x.Q).natDegree ≤ x.order ∧ layer x.Q 0 = 1 := by
  induction x using RTree.induction with
  | h s ih =>
    obtain ⟨h1,h2⟩ := forest_bound_aux s ih
    unfold layer at *
    rw [wt_Q, order_node, P_node]
    constructor
    · exact (natDegree_add_le _ _).trans
        (max_le (Nat.le_succ_of_le h1) (natDegree_C_mul_X_pow_le _ _))
    · simp [h2]

theorem forest_bound (s : Multiset RTree) :
    (wt (forest s)).natDegree ≤ total s ∧ layer (forest s) 0 = 1 :=
  forest_bound_aux s (fun x _ => bounds x)

theorem P_degree (x : RTree) : (wt x.P).natDegree < x.order := by
  rw [← node_children x, P_node, order_node]
  exact Nat.lt_succ_of_le (forest_bound _).1

theorem P_zero (x : RTree) : layer x.P 0 = 1 := (forest_bound _).2
theorem Q_ne_zero (x : RTree) : x.Q ≠ 0 := by
  intro h
  have := (bounds x).2
  simp [h, layer] at this

theorem U_top (x : RTree) : ∃ a : R, Below x.order a ∧ x.U = p x.order + a := by
  let f := fun i => p (x.order-i) * layer x.P i
  refine ⟨∑ i ∈ (Finset.range x.order).erase 0, f i, ?_, ?_⟩
  · intro φ hφ
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hne,hlt⟩ := Finset.mem_erase.mp hi
    have ilt := Finset.mem_range.mp hlt
    dsimp only [f]
    rw [map_mul, hφ _ (by omega), layer_below _ ilt φ hφ]
  · change (∑ i ∈ Finset.range x.order, f i) = _
    rw [← Finset.add_sum_erase _ f (Finset.mem_range.mpr x.order_pos)]
    simp [f, P_zero]

/-- Monic linear form in the highest variable, with the tail fixed by
every substitution fixing the variables of strictly smaller index. -/
theorem Q_monic_linear (x : RTree) : ∃ a : R, Below x.order a ∧ x.Q = p x.order + a := by
  obtain ⟨a,h,e⟩ := x.U_top
  refine ⟨x.P + a, fun φ hφ => ?_, ?_⟩
  · rw [map_add, below_of_degree x.P_degree φ hφ, h φ hφ]
  · rw [Q_eq, e, add_left_comm]

theorem Q_prime (x : RTree) : Prime x.Q := by
  obtain ⟨a,h,e⟩ := x.Q_monic_linear
  rw [e]
  exact prime_linear h

theorem Q_irreducible (x : RTree) : Irreducible x.Q := x.Q_prime.irreducible

theorem D_eq (x : RTree) : x.D = x.L + C x.U := by
  unfold D L
  rw [wt_Q, reflect_add, reflect_C_mul_X_pow, revAt_le (le_refl _), Nat.sub_self,
    pow_zero, mul_one]

theorem D_coeff (x : RTree) {i : ℕ} (h : i ≤ x.order) :
    x.D.coeff i = layer x.Q (x.order - i) := by
  rw [D, coeff_reflect, revAt_le h]; rfl

theorem D_monic (x : RTree) : x.D.Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one x.order
  · exact natDegree_reflect_le.trans (max_le le_rfl (bounds x).1)
  · rw [D_coeff x le_rfl, Nat.sub_self, (bounds x).2]

theorem D_degree (x : RTree) : x.D.natDegree = x.order := by
  refine le_antisymm (natDegree_reflect_le.trans (max_le le_rfl (bounds x).1)) ?_
  by_contra! h
  have he := coeff_eq_zero_of_natDegree_lt h
  rw [D_coeff x le_rfl, Nat.sub_self, (bounds x).2] at he
  exact one_ne_zero he

theorem forest_D (s : Multiset RTree) :
    reflect (total s) (wt (forest s)) = (s.map D).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [reflect_one]
  | @cons x s ih =>
    rw [forest_cons, total_cons, map_mul, reflect_mul _ _ (bounds x).1 (forest_bound s).1,
      ih, Multiset.map_cons, Multiset.prod_cons]
    rfl

theorem L_eq (x : RTree) : x.L = X * (x.children.map D).prod := by
  unfold L P
  have e := order_node x.children
  rw [node_children] at e
  rw [e, Nat.add_comm, ← forest_D]
  simpa [reflect_one] using
    (reflect_mul (1 : R[X]) (wt (forest x.children)) (F := 1) (by simp)
      (forest_bound x.children).1)

theorem L_degree (x : RTree) : x.L.natDegree = x.order := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_reflect_le.trans (max_le le_rfl x.P_degree.le)
  · rw [L, coeff_reflect, revAt_le le_rfl, Nat.sub_self]
    exact ne_of_eq_of_ne x.P_zero one_ne_zero

theorem L_monic (x : RTree) : x.L.Monic := by
  change x.L.coeff x.L.natDegree = 1
  rw [L_degree, L, coeff_reflect, revAt_le le_rfl, Nat.sub_self]
  exact x.P_zero

theorem P_congr {S : Type} [CommRing S] (π : R →+* S)
    (graded : ∀ a b, π a = π b → ∀ i, π (layer a i) = π (layer b i))
    {x y : RTree} (he : x.order = y.order) (h : π x.Q = π y.Q) : π x.P = π y.P := by
  have h1 := expand x.P_degree
  have h2 := expand y.P_degree
  rw [h1, h2, he, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hh := graded _ _ h i
  simp only [layer, wt_Q, coeff_add, coeff_C_mul_X_pow, he, ite_eq_right hi'.ne, add_zero] at hh
  exact hh

/-- Substitute the root of a highest-variable factor. This pairs high
children over the ground ring and, later, modulo a homogeneous factor. -/
theorem partner {S : Type} [CommRing S] [IsDomain S] (π : R →+* S)
    (nz : ∀ z : RTree, π z.Q ≠ 0)
    {x : RTree} {s t : Multiset RTree} (hx : x ∈ s)
    (bound : ∀ z ∈ t, z.order ≤ x.order)
    (stable : ∀ b, π (subst x.order b (forest s)) = π (subst x.order b (forest t))) :
    ∃ y ∈ t, x.order = y.order ∧ π x.Q = π y.Q := by
  obtain ⟨a,ha,he⟩ := Q_monic_linear x
  let ev := subst x.order (-a)
  have kill : ev x.Q = 0 := by rw [he, map_add, ha.subst_eq, subst_at, neg_add_cancel]
  have zero : π (ev (forest t)) = 0 := by
    rw [← show π (ev (forest s)) = π (ev (forest t)) from stable (-a)]
    obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem hx
    rw [forest_cons, map_mul, kill, zero_mul, map_zero]
  unfold forest at zero
  rw [map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map,
      Multiset.prod_eq_zero_iff, Multiset.mem_map] at zero
  obtain ⟨y,hy,ey⟩ := zero
  change π (ev y.Q) = 0 at ey
  have hy' := bound y hy
  have eq : x.order = y.order := by
    by_contra hne
    have low := below_of_degree ((bounds y).1.trans_lt (lt_of_le_of_ne hy' (Ne.symm hne)))
    rw [show ev y.Q = y.Q from low.subst_eq _] at ey
    exact nz y ey
  refine ⟨y,hy,eq,?_⟩
  obtain ⟨b,hb,eb⟩ := Q_monic_linear y
  rw [← eq] at hb eb
  rw [eb, map_add, show ev b = b from hb.subst_eq _, show ev (p x.order) = -a from subst_at _ _,
    map_add, map_neg] at ey
  rw [he, eb, map_add, map_add, (neg_add_eq_zero.mp ey)]

theorem forest_injective : Function.Injective forest := by
  suffices ∀ n : ℕ, ∀ s t : Multiset RTree, total s + total t < n →
      forest s = forest t → s = t by
    exact fun s t h => this _ s t (Nat.lt_succ_self _) h
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    have aux : ∀ s t : Multiset RTree, total s + total t < n+1 → forest s = forest t →
        ∀ x ∈ s, (∀ y ∈ t, y.order ≤ x.order) → s = t := by
      intro s t hn he x hx hmax
      obtain ⟨y,hy,ho,hq⟩ := partner (RingHom.id R) Q_ne_zero hx hmax
        (fun b => congrArg (subst x.order b) he)
      have hp := P_congr (RingHom.id R) (fun a b hab i => congrArg (fun f => layer f i) hab)
        ho hq
      have hs := order_le_total hx
      have ht := order_le_total hy
      have a := order_node x.children
      have b := order_node y.children
      rw [node_children] at a b
      have hc := ih x.children y.children (by omega) hp
      have hxy : x = y := by simpa using congrArg node hc
      subst y
      obtain ⟨s',rfl⟩ := Multiset.exists_cons_of_mem hx
      obtain ⟨t',rfl⟩ := Multiset.exists_cons_of_mem hy
      rw [forest_cons, forest_cons] at he
      rw [total_cons, total_cons] at hn
      have hxpos := order_pos x
      rw [ih s' t' (by omega) (mul_left_cancel₀ (Q_ne_zero x) he)]
    intro s t hn he
    by_cases hz : s + t = 0
    · simp at hz
      exact hz.1.trans hz.2.symm
    obtain ⟨x,hx,hmax⟩ := Multiset.exists_max_image order hz
    rcases Multiset.mem_add.mp hx with hs|ht
    · exact aux s t hn he x hs (fun y h => hmax y (Multiset.mem_add.mpr (.inr h)))
    · exact (aux t s (by omega) he.symm x ht
        (fun y h => hmax y (Multiset.mem_add.mpr (.inl h)))).symm

theorem P_injective : Function.Injective P := by
  intro x y h
  have eq : x.children = y.children := forest_injective h
  simpa using congrArg node eq

theorem Q_injective : Function.Injective Q := by
  intro x y h
  have he : forest (x ::ₘ 0) = forest (y ::ₘ 0) := by rw [forest_cons, forest_cons, h]
  simpa using forest_injective he

end StanleyM3.RTree
end

-- === StanleyM3.Centroid.Descendants ===
section
/-! Proper descendants are a multiset of rooted trees. Their order counts
are precisely the single-variable coefficients of the root-omitted polynomial. -/
namespace StanleyM3.Centroid

open RTree MvPolynomial

/-- Fold the tree and its proper descendants together, retaining multiplicity. -/
def descStep (s : Multiset (RTree × Multiset RTree)) : RTree × Multiset RTree :=
  (node (s.map Prod.fst), s.map Prod.fst + (s.map Prod.snd).join)

def descendants (x : RTree) : Multiset RTree := (fold descStep x).2

theorem desc_fst (x : RTree) : (fold descStep x).1 = x := by
  induction x using RTree.induction with
  | h s ih =>
    rw [fold_node]
    change node ((s.map (fold descStep)).map Prod.fst) = node s
    rw [Multiset.map_map]
    exact congrArg node ((Multiset.map_congr (g := id) rfl ih).trans (Multiset.map_id _))

theorem descendants_node (s : Multiset RTree) :
    descendants (node s) = s + s.bind descendants := by
  rw [descendants, fold_node]
  simp only [descStep, Multiset.map_map, Function.comp_def]
  simp only [desc_fst, Multiset.map_id']
  rfl

theorem descendants_eq (x : RTree) :
    descendants x = x.children + x.children.bind descendants := by
  simpa only [node_children] using descendants_node x.children

variable {x y z : RTree}

theorem child_mem (hy : y ∈ x.children) : y ∈ descendants x := by
  rw [descendants_eq]
  exact Multiset.mem_add.mpr (.inl hy)

theorem below_child (hy : y ∈ x.children) (hz : z ∈ descendants y) : z ∈ descendants x := by
  rw [descendants_eq]
  exact Multiset.mem_add.mpr (.inr (Multiset.mem_bind.mpr ⟨y, hy, hz⟩))

theorem descendant_lt (hy : y ∈ descendants x) : y.order < x.order := by
  induction x using RTree.induction with
  | h s ih =>
    rw [descendants_node, Multiset.mem_add] at hy
    have lt {z : RTree} (hz : z ∈ s) : z.order < (node s).order :=
      child_lt (by rwa [children_node])
    rcases hy with h | h
    · exact lt h
    obtain ⟨z, hz, h⟩ := Multiset.mem_bind.mp h
    exact (ih z hz h).trans (lt hz)

theorem card_descendants (x : RTree) : (descendants x).card + 1 = x.order := by
  induction x using RTree.induction with
  | h s ih =>
    rw [descendants_node, Multiset.card_add, order_node]
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons z s h =>
      have hz := ih z (Multiset.mem_cons_self ..)
      have hs := h fun w hw => ih w (Multiset.mem_cons_of_mem hw)
      rw [Multiset.card_cons, Multiset.cons_bind, Multiset.card_add, total_cons]
      omega

theorem constant_layer (f : R) (i : ℕ) :
    constantCoeff (layer f i) = if i = 0 then constantCoeff f else 0 := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    cases i <;> simp [layer, wt, Polynomial.algebraMap_apply, algebraMap_eq]
  | add a b ha hb =>
    rw [show layer (a + b) i = layer a i + layer b i by simp [layer], map_add, ha, hb, map_add]
    split <;> simp
  | mul_X a k _ =>
    rw [layer_mul_p]
    split <;> simp [p]

theorem constant_P (x : RTree) : constantCoeff x.P = 1 := by
  simpa [P_zero] using (constant_layer x.P 0).symm

theorem constant_U (x : RTree) : constantCoeff x.U = 0 := by
  simp [U, complete, p]

theorem constant_Q (x : RTree) : constantCoeff x.Q = 1 := by
  rw [Q_eq, map_add, constant_P, constant_U, add_zero]

theorem single_deriv (f : R) (j : ℕ) :
    constantCoeff (pderiv j f) = f.coeff (Finsupp.single j 1) := by
  rw [constantCoeff_eq, coeff_pderiv]
  simp

theorem single_mul (f g : R) (j : ℕ) :
    (f * g).coeff (Finsupp.single j 1) =
      f.coeff (Finsupp.single j 1) * constantCoeff g +
      constantCoeff f * g.coeff (Finsupp.single j 1) := by
  rw [← single_deriv, pderiv_mul, map_add, map_mul, map_mul, single_deriv, single_deriv]

theorem coeff_U (x : RTree) (j : ℕ) :
    x.U.coeff (Finsupp.single j 1) = if j = x.order then 1 else 0 := by
  rw [U, complete, MvPolynomial.coeff_sum, Finset.sum_eq_single_of_mem 0
    (Finset.mem_range.mpr x.order_pos)]
  · simp [P_zero, p, eq_comm]
  intro i _ hi
  rw [single_mul, constant_layer, ite_eq_right hi, mul_zero, constantCoeff_X, zero_mul, add_zero]

theorem coeff_P (x : RTree) (j : ℕ) :
    x.P.coeff (Finsupp.single j 1) = (((descendants x).map order).count j : ℚ) := by
  induction x using RTree.induction with
  | h s ih =>
    rw [descendants_node, P_node, Multiset.map_add, Multiset.count_add]
    induction s using Multiset.induction_on with
    | empty => rw [forest_zero, ← single_deriv]; simp
    | @cons z s h =>
      have hz := ih z (Multiset.mem_cons_self ..)
      have hs := h fun w hw => ih w (Multiset.mem_cons_of_mem hw)
      have hf : constantCoeff (forest s) = 1 := by simpa using constant_P (node s)
      rw [forest_cons, single_mul, constant_Q, hf, Q_eq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hz,
        coeff_U, hs, Multiset.map_cons, Multiset.count_cons, Multiset.cons_bind,
        Multiset.map_add, Multiset.count_add]
      split <;> simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] <;> ring

theorem coeff_Q (x : RTree) (j : ℕ) :
    x.Q.coeff (Finsupp.single j 1) = (((x ::ₘ descendants x).map order).count j : ℚ) := by
  rw [Q_eq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_P, coeff_U, Multiset.map_cons, Multiset.count_cons]
  split <;> simp

end StanleyM3.Centroid
end

-- === StanleyM3.Connected.Layers ===
section
/-! A pderiv_zero derivative lowers weight by the index of the marked variable.
The top layer of an attachment factor records precisely its completion. -/
namespace StanleyM3.Connected
open Polynomial RTree
open MvPolynomial (pderiv pderiv_mul pderiv_X_of_ne pderiv_X_self)

theorem layer_add (F G : R) (i : ℕ) : layer (F+G) i = layer F i + layer G i := by
  simp [layer]

theorem pderiv_layer (F : R) (i v : ℕ) :
    pderiv v (layer F i) = if v ≤ i then layer (pderiv v F) (i-v) else 0 := by
  induction F using MvPolynomial.induction_on generalizing i with
  | C a =>
    cases i <;> simp [layer,wt,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | add F G hf hg =>
    rw [layer_add,map_add (pderiv v),hf,hg,map_add (pderiv v),layer_add]
    split <;> simp
  | mul_X F k hf =>
    change pderiv v (layer (F * p k) i) = _
    rw [layer_mul_p,pderiv_mul]
    by_cases hk : k = v
    · subst k
      rw [pderiv_X_self,mul_one,layer_add,layer_mul_p]
      by_cases hi : v ≤ i
      · rw [ite_eq_left hi,ite_eq_left hi,pderiv_mul,hf,p,pderiv_X_self,mul_one]
        split <;> simp
      rw [ite_eq_right hi,ite_eq_right hi,map_zero]
    rw [pderiv_X_of_ne hk,mul_zero,add_zero,layer_mul_p]
    by_cases hki : k ≤ i
    · rw [ite_eq_left hki,pderiv_mul,p,pderiv_X_of_ne hk,mul_zero,add_zero,hf]
      split_ifs <;> first | omega | simp [show i-k-v = i-v-k by omega]
    rw [ite_eq_right hki,map_zero,ite_eq_right (show ¬ k ≤ i-v by omega)]
    simp

theorem layer_Q_top (x : RTree) : layer x.Q x.order = x.U := by
  rw [layer,wt_Q,coeff_add,coeff_eq_zero_of_natDegree_lt x.P_degree,
    coeff_C_mul_X_pow,ite_eq_left rfl,zero_add]

theorem pderiv_U (x : RTree) (v : ℕ) :
    pderiv v x.U = if v ≤ x.order then layer (pderiv v x.Q) (x.order-v) else 0 := by
  rw [← layer_Q_top,pderiv_layer]

theorem pderiv_of_degree {F : R} {v : ℕ} (hv : (wt F).natDegree < v) :
    pderiv v F = 0 := by
  conv_lhs => rw [expand hv,map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [pderiv_layer,ite_eq_right (not_le_of_gt (Finset.mem_range.mp hi))]

theorem pderiv_forest {s : Multiset RTree} {v : ℕ} (h : ∀ x ∈ s, x.order < v) :
    pderiv v (forest s) = 0 := by
  induction s using Multiset.induction_on with
  | empty => rw [forest_zero,MvPolynomial.pderiv_one]
  | @cons x s ih =>
    rw [forest_cons,pderiv_mul,pderiv_of_degree ((bounds x).1.trans_lt
      (h x (Multiset.mem_cons_self ..))),ih (fun y hy => h y (Multiset.mem_cons_of_mem hy)),
      zero_mul,mul_zero,add_zero]

theorem pderiv_P {x : RTree} {v : ℕ} (h : ∀ y ∈ x.children, y.order < v) :
    pderiv v x.P = 0 := pderiv_forest h

/-- The mark can be supplied by completion itself or by the omitted part.
The latter terms start at weight v before differentiation. -/
theorem pderiv_complete (F : R) {v a : ℕ} (hv : 0 < v) (ha : v ≤ a) :
    pderiv v (complete a F) = layer F (a-v) + complete (a-v) (pderiv v F) := by
  rw [complete,map_sum]
  simp only [pderiv_mul,Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single_of_mem (a-v) (Finset.mem_range.mpr (by omega))]
    · rw [Nat.sub_sub_self ha,p,pderiv_X_self,one_mul]
    · intro i hi hne
      have := Finset.mem_range.mp hi
      rw [p,pderiv_X_of_ne (by omega),zero_mul]
  · rw [← Finset.sum_range_add_sum_Ico _ ha,Finset.sum_Ico_eq_sum_range,complete]
    have hz : (∑ i ∈ Finset.range v, p (a-i) * pderiv v (layer F i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [pderiv_layer,ite_eq_right (not_le_of_gt (Finset.mem_range.mp hi)),mul_zero]
    rw [hz,zero_add]
    apply Finset.sum_congr rfl
    intro i _
    rw [pderiv_layer,ite_eq_left (by omega),show v+i-v = i by omega,
      show a-(v+i) = a-v-i by omega]

/-- Equation (deriv) in §2, also valid at j = 0. -/
theorem pderiv_Q (x : RTree) {j : ℕ} (hj : j < x.order) :
    pderiv (x.order-j) x.Q = layer x.P j + pderiv (x.order-j) x.P +
      complete j (pderiv (x.order-j) x.P) := by
  rw [Q_eq,map_add (pderiv _),U,pderiv_complete _ (by omega) (by omega),
    Nat.sub_sub_self hj.le]
  ring

theorem pderiv_Q_short {x : RTree} {j : ℕ} (hj : j < x.order)
    (h : ∀ y ∈ x.children, y.order < x.order-j) :
    pderiv (x.order-j) x.Q = layer x.P j := by
  rw [pderiv_Q x hj,pderiv_P h]
  simp [complete,layer]

theorem pderiv_Q_below (x : RTree) {i j : ℕ} (hi : i < j) (hj : j < x.order) :
    layer (pderiv (x.order-j) x.Q) i = layer (pderiv (x.order-j) x.P) i := by
  rw [pderiv_Q x hj,layer_add,layer_add]
  have low {F : R} (h : Pure j F) : layer F i = 0 := by
    rw [layer,h,coeff_C_mul_X_pow,ite_eq_right hi.ne]
  rw [low (layer_pure _ _),low (complete_pure _ _),zero_add,add_zero]

end StanleyM3.Connected
end

-- === StanleyM3.Connected.High ===
section
/-! Differentiating the weight-a layer directly gives the high-variable
identity used in the connected-set bound. At all smaller weights each
factor has zero derivative, so only the two endpoints of the convolution
contribute. This avoids passing to a formal logarithm. -/
namespace StanleyM3.Connected
open Polynomial RTree
open MvPolynomial (pderiv pderiv_mul)
variable {i v a : ℕ} {F G : R} {s t l h : Multiset RTree}

theorem pderiv_layer_mul (hF0 : layer F 0 = 1) (hG0 : layer G 0 = 1)
    (hF : ∀ j < i, pderiv v (layer F j) = 0)
    (hG : ∀ j < i, pderiv v (layer G j) = 0) :
    pderiv v (layer (F*G) i) = pderiv v (layer F i) + pderiv v (layer G i) := by
  have h : layer (F*G) i =
      ∑ b ∈ Finset.antidiagonal i, layer F b.1 * layer G b.2 := by
    rw [layer,map_mul,coeff_mul]
    rfl
  rw [h,map_sum]
  simp only [pderiv_mul,Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single_of_mem (i,0) (by simp),hG0,mul_one]
    rintro ⟨j,k⟩ hj hne
    simp only [Finset.mem_antidiagonal,ne_eq,Prod.mk.injEq] at hj hne
    rw [hF j (by omega),zero_mul]
  · rw [Finset.sum_eq_single_of_mem (0,i) (by simp),hF0,one_mul]
    rintro ⟨j,k⟩ hj hne
    simp only [Finset.mem_antidiagonal,ne_eq,Prod.mk.injEq] at hj hne
    rw [hG k (by omega),mul_zero]

theorem pderiv_layer_Q {x : RTree} (ho : x.order = a)
    (hc : ∀ y ∈ x.children, y.order < v) (i : ℕ) :
    pderiv v (layer x.Q i) = if i = a then pderiv v x.U else 0 := by
  have h : layer x.U i = if i = a then x.U else 0 := by
    rw [layer,U_pure,coeff_C_mul_X_pow,ho]
  rw [Q_eq,layer_add,map_add (pderiv v),pderiv_layer,pderiv_P hc,h]
  split_ifs <;> simp [layer]

theorem high_product (ha : ∀ x ∈ s, x.order = a)
    (hc : ∀ x ∈ s, ∀ y ∈ x.children, y.order < v)
    (hl : ∀ x ∈ l, x.order < v) (hi : i ≤ a) :
    pderiv v (layer (forest (s+l)) i) =
      if i = a then pderiv v (s.map U).sum else 0 := by
  induction s using Multiset.induction_on generalizing i with
  | empty =>
    rw [zero_add,pderiv_layer,pderiv_forest hl]
    simp [layer]
  | @cons x s ih =>
    have hm := Multiset.mem_cons_self x s
    have hx := pderiv_layer_Q (ha x hm) (hc x hm)
    have hs := fun {j} (hj : j ≤ a) => ih (fun y hy => ha y (Multiset.mem_cons_of_mem hy))
      (fun y hy => hc y (Multiset.mem_cons_of_mem hy)) hj
    rw [Multiset.cons_add,forest_cons,pderiv_layer_mul (bounds x).2 (forest_bound _).2
      (fun j hj => by rw [hx,ite_eq_right (by omega)])
      (fun j hj => by rw [hs (hj.le.trans hi),ite_eq_right (by omega)]),
      hx,hs hi,Multiset.map_cons,Multiset.sum_cons,map_add (pderiv v)]
    split <;> simp

/-- Only equality in weight a is required from the centroid window. -/
theorem high_sum_U (ha : ∀ x ∈ s+t, x.order = a)
    (hc : ∀ x ∈ s+t, ∀ y ∈ x.children, y.order < v)
    (hl : ∀ x ∈ l+h, x.order < v)
    (hw : layer (node (s+l)).P a = layer (node (t+h)).P a) :
    pderiv v (s.map U).sum = pderiv v (t.map U).sum := by
  have e := congrArg (pderiv v) hw
  rw [P_node,P_node,high_product (s := s) (l := l)
      (fun x hx => ha x (Multiset.mem_add.mpr (.inl hx)))
      (fun x hx => hc x (Multiset.mem_add.mpr (.inl hx)))
      (fun x hx => hl x (Multiset.mem_add.mpr (.inl hx))) le_rfl,
    high_product (s := t) (l := h)
      (fun x hx => ha x (Multiset.mem_add.mpr (.inr hx)))
      (fun x hx => hc x (Multiset.mem_add.mpr (.inr hx)))
      (fun x hx => hl x (Multiset.mem_add.mpr (.inr hx))) le_rfl,
    ite_eq_left rfl,ite_eq_left rfl] at e
  exact e

end StanleyM3.Connected
end

-- === StanleyM3.Cuts.Components ===
section
namespace StanleyM3.Cuts
open SimpleGraph Finset RTree
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]

def block (G : SimpleGraph V) (v : V) := univ.filter (G.Reachable v)
def blocks (G : SimpleGraph V) := univ.image (block G)
def others (G : SimpleGraph V) (v : V) := (blocks G).erase (block G v)
def mon (s : Finset (Finset V)) : R := ∏ c ∈ s, p c.card

variable {G : SimpleGraph V} {v u : V} {c : Finset V}

@[simp] theorem mem_block : u ∈ block G v ↔ G.Reachable v u := by simp [block]

@[simp] theorem block_mem (G : SimpleGraph V) (v : V) : block G v ∈ blocks G := by
  exact mem_image.mpr ⟨v,mem_univ _,rfl⟩

theorem mem_blocks : c ∈ blocks G ↔ ∃ x, block G x = c := by simp [blocks]

theorem eq_block : block G v = block G u ↔ G.Reachable v u := by
  constructor
  · intro h
    exact mem_block.mp (h.symm ▸ (show u ∈ block G u from mem_block.mpr .rfl))
  intro h
  ext x
  simp only [mem_block]
  exact ⟨h.symm.trans,h.trans⟩

theorem mem_others : c ∈ others G v ↔ ∃ x, ¬ G.Reachable x v ∧ block G x = c := by
  rw [others,mem_erase,mem_blocks]
  constructor
  · rintro ⟨hne,x,rfl⟩
    exact ⟨x,mt eq_block.mpr hne,rfl⟩
  rintro ⟨x,h,rfl⟩
  exact ⟨mt eq_block.mp h,_,rfl⟩

theorem size_blocks (G : SimpleGraph V) :
    ∑ c ∈ blocks G, c.card = Fintype.card V := by
  have h : (↑(blocks G) : Set (Finset V)).PairwiseDisjoint id := by
    intro a ha b hb hne
    obtain ⟨x,rfl⟩ := mem_blocks.mp ha
    obtain ⟨y,rfl⟩ := mem_blocks.mp hb
    exact disjoint_left.mpr fun z hx hy =>
      hne (eq_block.mpr ((mem_block.mp hx).trans (mem_block.mp hy).symm))
  have e : (blocks G).biUnion id = univ := by
    apply eq_univ_of_forall
    exact fun x => mem_biUnion.mpr ⟨_,block_mem G x,mem_block.mpr .rfl⟩
  rw [← card_univ,e.symm,card_biUnion h]; rfl

omit [Fintype V] in
theorem mon_pure (s : Finset (Finset V)) : Pure (∑ c ∈ s, c.card) (mon s) := by
  unfold Pure mon
  rw [map_prod,map_prod,Finset.prod_congr rfl (fun c _ => wt_p c.card),
    Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]

theorem complete_mon (G : SimpleGraph V) (v : V) :
    complete (Fintype.card V) (mon (others G v)) = mon (blocks G) := by
  let n := ∑ c ∈ others G v, c.card
  have he : (block G v).card + n = Fintype.card V :=
    (add_sum_erase _ _ (block_mem G v)).trans (size_blocks G)
  have hp := card_pos.mpr (show (block G v).Nonempty from ⟨v,mem_block.mpr .rfl⟩)
  have h : n < Fintype.card V := by omega
  rw [complete,Finset.sum_eq_single_of_mem n (mem_range.mpr h)]
  · rw [layer,mon_pure,Polynomial.coeff_C_mul_X_pow,ite_eq_left (rfl : n = _),
      show Fintype.card V - n = (block G v).card by omega,mul_comm]
    exact Finset.prod_erase_mul _ (fun c : Finset V => p c.card) (block_mem G v)
  intro i _ hi
  rw [layer,mon_pure,Polynomial.coeff_C_mul_X_pow,ite_eq_right hi,mul_zero]

theorem complete_sum {ι : Type} (s : Finset ι) (n : ℕ) (f : ι → R) :
    complete n (∑ i ∈ s, f i) = ∑ i ∈ s, complete n (f i) := by
  simp only [complete,layer,map_sum,Polynomial.finsetSum_coeff,Finset.mul_sum]
  rw [Finset.sum_comm]

end StanleyM3.Cuts
end

-- === StanleyM3.Cuts.Model ===
section
namespace StanleyM3.Cuts
open SimpleGraph Finset RTree
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]

/-- Edge indices distinguish actual copies, including isomorphic branches.
For realizations of trees we prove that these indices biject with the
graph's ordinary unordered edges. -/
structure Model where
  V : Type
  E : Type
  [fv : Fintype V]
  [fe : Fintype E]
  root : V
  src : E → V
  dst : E → V
  proper : ∀ e, src e ≠ dst e

instance instFintypeModelV (M : Model) : Fintype M.V := M.fv
instance instFintypeModelE (M : Model) : Fintype M.E := M.fe

abbrev leaf : Model where
  V := Unit
  E := Empty
  root := ()
  src := Empty.elim
  dst := Empty.elim
  proper e := e.elim

abbrev graft (G H : Model) : Model where
  V := G.V ⊕ H.V
  E := Option (G.E ⊕ H.E)
  root := Sum.inl G.root
  src
    | none => Sum.inl G.root
    | some (.inl e) => Sum.inl (G.src e)
    | some (.inr e) => Sum.inr (H.src e)
  dst
    | none => Sum.inr H.root
    | some (.inl e) => Sum.inl (G.dst e)
    | some (.inr e) => Sum.inr (H.dst e)
  proper e := by
    rcases e with _|e|e
    · simp
    · exact fun h => G.proper e (Sum.inl.inj h)
    · exact fun h => H.proper e (Sum.inr.inj h)

abbrev Mask (G : Model) := G.E → Bool
def edge (G : Model) (e : G.E) : Sym2 G.V := s(G.src e,G.dst e)
def kept (G : Model) (A : Mask G) := fromEdgeSet (edge G '' {e | A e = true})
def whole (G : Model) := kept G (fun _ => true)

variable {G H : Model} {A : Mask G} {B : Mask H} {b : Bool}
def combine (b : Bool) (A : Mask G) (B : Mask H) : Mask (graft G H)
  | none => b
  | some (.inl e) => A e
  | some (.inr e) => B e

def masks (G H : Model) : (Bool × Mask G × Mask H) ≃ Mask (graft G H) where
  toFun x := combine x.1 x.2.1 x.2.2
  invFun f := (f none,fun e => f (some (.inl e)),fun e => f (some (.inr e)))
  left_inv _ := rfl
  right_inv f := by funext i; rcases i with _|e|e <;> rfl

theorem active {e : G.E} (h : A e = true) : (kept G A).Adj (G.src e) (G.dst e) :=
  (fromEdgeSet_adj _).mpr ⟨⟨e,h,rfl⟩,G.proper e⟩

theorem reachable_ind {x y : G.V} {P : G.V → G.V → Prop}
    (refl : ∀ v, P v v) (symm : ∀ {a b}, P a b → P b a)
    (trans : ∀ {a b c}, P a b → P b c → P a c)
    (step : ∀ e, A e = true → P (G.src e) (G.dst e))
    (h : (kept G A).Reachable x y) : P x y := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact refl _
  | tail _ he ih =>
    apply trans ih
    obtain ⟨⟨e,h,e'⟩,_⟩ := (fromEdgeSet_adj _).mp he
    rcases Sym2.eq_iff.mp e' with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [← h₁,← h₂]; exact step e h
    rw [← h₁,← h₂]; exact symm (step e h)

theorem move_reach (f : G.V → H.V)
    (step : ∀ e, A e = true → (kept H B).Reachable (f (G.src e)) (f (G.dst e)))
    {x y : G.V} (h : (kept G A).Reachable x y) : (kept H B).Reachable (f x) (f y) :=
  reachable_ind (P := fun x y => (kept H B).Reachable (f x) (f y)) (fun _ => .rfl)
    (fun h => h.symm) (fun h h' => h.trans h') step h


abbrev joined (b : Bool) (A : Mask G) (B : Mask H) := kept (graft G H) (combine b A B)

abbrev left (G H : Model) (x : G.V) : (graft G H).V := Sum.inl x
abbrev right (G H : Model) (x : H.V) : (graft G H).V := Sum.inr x

def retrL (G H : Model) : (graft G H).V → G.V := Sum.elim id (fun _ => G.root)
def retrR (G H : Model) : (graft G H).V → H.V := Sum.elim (fun _ => H.root) id

theorem projectL {x y} (h : (joined b A B).Reachable x y) :
    (kept G A).Reachable (retrL G H x) (retrL G H y) := by
  refine move_reach _ ?_ h
  intro i hi
  rcases i with _|e|e
  · exact .rfl
  · exact (active (G := G) (A := A) (e := e) hi).reachable
  exact .rfl

theorem projectR {x y} (h : (joined b A B).Reachable x y) :
    (kept H B).Reachable (retrR G H x) (retrR G H y) := by
  refine move_reach _ ?_ h
  intro i hi
  rcases i with _|e|e
  · exact .rfl
  · exact .rfl
  exact (active (G := H) (A := B) (e := e) hi).reachable

theorem insideL {x y} :
    (joined b A B).Reachable (left G H x) (left G H y) ↔ (kept G A).Reachable x y := by
  refine ⟨fun h => projectL h,move_reach _ ?_⟩
  intro e he
  exact (active (G := graft G H) (A := combine b A B) (e := some (.inl e)) he).reachable

theorem insideR {x y} :
    (joined b A B).Reachable (right G H x) (right G H y) ↔ (kept H B).Reachable x y := by
  refine ⟨fun h => projectR h,move_reach _ ?_⟩
  intro e he
  exact (active (G := graft G H) (A := combine b A B) (e := some (.inr e)) he).reachable

theorem across {x y} :
    (joined b A B).Reachable (left G H x) (right G H y) ↔
      b = true ∧ (kept G A).Reachable x G.root ∧ (kept H B).Reachable H.root y := by
  constructor
  · intro h
    refine ⟨?_,projectL h,projectR h⟩
    by_contra hb
    let tag : (graft G H).V → Bool := Sum.elim (fun _ => false) (fun _ => true)
    have hh : tag (left G H x) = tag (right G H y) := by
      refine reachable_ind (P := fun x y => tag x = tag y) (fun _ => rfl)
        (fun e => e.symm) (fun e e' => e.trans e') ?_ h
      intro i hi
      rcases i with _|e|e
      · exact (hb hi).elim
      · rfl
      rfl
    exact Bool.false_ne_true hh
  rintro ⟨h,h₁,h₂⟩
  have ht := (active (G := graft G H) (A := combine b A B) (e := none) h).reachable
  exact (insideL.mpr h₁).trans (ht.trans (insideR.mpr h₂))

end StanleyM3.Cuts
end

-- === StanleyM3.Cuts.Graft ===
section
namespace StanleyM3.Cuts
open SimpleGraph Finset RTree
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]
variable {G H : Model} {A : Mask G} {B : Mask H} {b : Bool}

def inL (G H : Model) : Finset G.V ↪ Finset (graft G H).V :=
  ⟨Finset.map Function.Embedding.inl, map_injective _⟩
def inR (G H : Model) : Finset H.V ↪ Finset (graft G H).V :=
  ⟨Finset.map Function.Embedding.inr, map_injective _⟩

def side (b : Bool) (B : Mask H) :=
  if b then others (kept H B) H.root else blocks (kept H B)

theorem side_mem {c : Finset H.V} : c ∈ side b B ↔
    ∃ y, (b = true → ¬(kept H B).Reachable y H.root) ∧ block (kept H B) y = c := by
  cases b <;> simp [side,mem_others,mem_blocks]

theorem left_block {x : G.V} (hx : ¬(kept G A).Reachable x G.root) :
    block (joined b A B) (left G H x) = inL G H (block (kept G A) x) := by
  ext z
  rcases z with u|v
  · rw [mem_block,insideL]
    simp [inL,Finset.mem_map]
  rw [mem_block,across]
  simp [inL,hx,Finset.mem_map]

theorem right_block {y : H.V} (hy : b = true → ¬(kept H B).Reachable y H.root) :
    block (joined b A B) (right G H y) = inR G H (block (kept H B) y) := by
  ext z
  rcases z with u|v
  · rw [mem_block,reachable_comm,across]
    simp [inR,Finset.mem_map]
    exact fun h _ hv => hy h hv.symm
  rw [mem_block,insideR]
  simp [inR,Finset.mem_map]

theorem right_omit {y : H.V} :
    ¬(joined b A B).Reachable (right G H y) (left G H G.root) ↔
    (b = true → ¬(kept H B).Reachable y H.root) := by
  rw [reachable_comm,across]
  simp [reachable_comm (G := kept H B) (u := H.root) (v := y)]

theorem other_union (b : Bool) (A : Mask G) (B : Mask H) :
    others (joined b A B) (left G H G.root) =
      (others (kept G A) G.root).map (inL G H) ∪ (side b B).map (inR G H) := by
  ext c
  rw [mem_others,mem_union,mem_map,mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rcases x with x|y
    · have h : ¬(kept G A).Reachable x G.root := mt insideL.mpr hx
      exact Or.inl ⟨_,mem_others.mpr ⟨x,h,rfl⟩,(left_block h).symm⟩
    have h := right_omit.mp hx
    exact Or.inr ⟨_,side_mem.mpr ⟨y,h,rfl⟩,(right_block h).symm⟩
  rintro (⟨d,hd,rfl⟩|⟨d,hd,rfl⟩)
  · obtain ⟨x,hx,rfl⟩ := mem_others.mp hd
    exact ⟨left G H x,mt insideL.mp hx,left_block hx⟩
  obtain ⟨y,hy,rfl⟩ := side_mem.mp hd
  exact ⟨right G H y,right_omit.mpr hy,right_block hy⟩

theorem other_disjoint (b : Bool) (A : Mask G) (B : Mask H) :
    Disjoint ((others (kept G A) G.root).map (inL G H)) ((side b B).map (inR G H)) := by
  apply Finset.disjoint_left.mpr
  intro c hc hc'
  obtain ⟨d,hd,rfl⟩ := mem_map.mp hc
  obtain ⟨e,_,he⟩ := mem_map.mp hc'
  obtain ⟨x,_,rfl⟩ := mem_others.mp hd
  have hm : left G H x ∈ inL G H (block (kept G A) x) := by simp [left,inL,Finset.mem_map]
  rw [← he] at hm
  simp [left,inR,Finset.mem_map] at hm

theorem mon_join (b : Bool) (A : Mask G) (B : Mask H) :
    mon (others (joined b A B) (left G H G.root)) =
      mon (others (kept G A) G.root) * mon (side b B) := by
  rw [other_union,mon,prod_union (other_disjoint b A B),prod_map,prod_map]
  simp [inL,inR,mon]


def partialSum (G : Model) : R := ∑ A : Mask G, mon (others (kept G A) G.root)
def fullSum (G : Model) : R := ∑ A : Mask G, mon (blocks (kept G A))

theorem restore (G : Model) : complete (Fintype.card G.V) (partialSum G) = fullSum G := by
  rw [partialSum,complete_sum,fullSum]
  exact sum_congr rfl fun _ _ => complete_mon _ _

theorem graft_sum (G H : Model) :
    partialSum (graft G H) = partialSum G * (partialSum H + fullSum H) := by
  let : DecidableEq (graft G H).E := Classical.typeDecidableEq _
  rw [partialSum]
  let F := fun A : Mask (graft G H) => mon (others (kept (graft G H) A) (graft G H).root)
  refine (Equiv.sum_comp (masks G H) F).symm.trans ?_
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [Fintype.sum_prod_type]
  change (∑ A : Mask G, ∑ B : Mask H, mon (others (joined true A B) (left G H G.root))) +
    (∑ A : Mask G, ∑ B : Mask H, mon (others (joined false A B) (left G H G.root))) = _
  rw [mul_add,partialSum,partialSum,fullSum,Finset.sum_mul,Finset.sum_mul]
  congr 1
  · refine sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun b _ => mon_join true a b
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun b _ => mon_join false a b

theorem leaf_sum : partialSum leaf = 1 := by
  have he (A : Mask leaf) : others (kept leaf A) leaf.root = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro c hc
    obtain ⟨v,hv,_⟩ := mem_others.mp hc
    exact hv ((Subsingleton.elim leaf.root v) ▸ (Reachable.rfl (G := kept leaf A) (u := leaf.root)))
  have hu : Unique (Mask leaf) :=
    ⟨⟨fun _ => true⟩,fun a => by funext i; exact i.elim⟩
  simp [partialSum,he,mon]

end StanleyM3.Cuts
end

-- === StanleyM3.Cuts.Realization ===
section
namespace StanleyM3.Cuts
open SimpleGraph Finset RTree
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]
variable {G H : Model} {A : Mask G} {B : Mask H} {b : Bool}

/-- A structural realization. Grafting attaches one new child to the
old root by exactly one edge. Any enumeration of a child multiset works. -/
inductive Realizes : Model → RTree → Prop
  | single : Realizes leaf (node 0)
  | attach {G H : Model} {s : Multiset RTree} {x : RTree} :
      Realizes G (node s) → Realizes H x → Realizes (graft G H) (node (x ::ₘ s))

variable {x : RTree}

theorem exists_model (x : RTree) : ∃ G, Realizes G x := by
  induction x using RTree.induction with
  | h s ih =>
    induction s using Multiset.induction_on with
    | empty => exact ⟨_,.single⟩
    | cons x s h =>
      obtain ⟨G,hG⟩ := h (fun y hy => ih _ (Multiset.mem_cons_of_mem hy))
      obtain ⟨H,hH⟩ := ih x (Multiset.mem_cons_self ..)
      exact ⟨_,.attach hG hH⟩

theorem Realizes.sizes (h : Realizes G x) :
    Fintype.card G.V = x.order ∧ Fintype.card G.E + 1 = x.order := by
  induction h with
  | single => simp [leaf]
  | @attach G H s y _ _ hg hh =>
    change Fintype.card (G.V ⊕ H.V) = _ ∧ Fintype.card (Option (G.E ⊕ H.E)) + 1 = _
    rw [Fintype.card_sum,Fintype.card_option,Fintype.card_sum,order_node,total_cons]
    rw [order_node] at hg
    omega

theorem Realizes.all_reach (h : Realizes G x) :
    ∀ v, (whole G).Reachable G.root v := by
  induction h with
  | single => intro v; cases v; exact .rfl
  | @attach G H s y _ _ hg hh =>
    have e : whole (graft G H) = joined true (G := G) (H := H) (fun _ => true) (fun _ => true) := by
      unfold whole joined
      congr 1
      funext i
      rcases i with _|e|e <;> rfl
    rw [e]
    rintro (v|v)
    · exact insideL.mpr (hg v)
    exact across.mpr ⟨rfl,.rfl,hh v⟩

def edgeIndex (G : Model) (e : G.E) : (whole G).edgeSet :=
  ⟨edge G e,(whole G).mem_edgeSet.mpr (active (G := G) (A := fun _ => true) (e := e) rfl)⟩

theorem onto_edges (G : Model) : Function.Surjective (edgeIndex G) := by
  rintro ⟨e,he⟩
  rw [whole,kept,edgeSet_fromEdgeSet] at he
  obtain ⟨i,_,hi⟩ := he.1
  exact ⟨i,Subtype.ext hi⟩

theorem Realizes.connected (h : Realizes G x) : (whole G).Connected :=
  (connected_iff _).mpr ⟨fun u v => (h.all_reach u).symm.trans (h.all_reach v),⟨G.root⟩⟩

theorem Realizes.edge_card (h : Realizes G x) : Nat.card (whole G).edgeSet = Nat.card G.E := by
  have hn := h.connected.card_vert_le_card_edgeSet_add_one
  have he := Nat.card_le_card_of_surjective _ (onto_edges G)
  rw [Nat.card_eq_fintype_card,h.sizes.1] at hn
  rw [Nat.card_eq_fintype_card (α := G.E)] at he ⊢
  have := h.sizes.2
  omega

theorem Realizes.tree (h : Realizes G x) : (whole G).IsTree := by
  apply isTree_iff_connected_and_card.mpr
  exact ⟨h.connected,by rw [h.edge_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    h.sizes.1,h.sizes.2]⟩

theorem Realizes.bijective (h : Realizes G x) : Function.Bijective (edgeIndex G) :=
  (Nat.bijective_iff_surjective_and_card _).mpr ⟨onto_edges G,h.edge_card.symm⟩

theorem Realizes.recursion (h : Realizes G x) :
    partialSum G = x.P ∧ fullSum G = x.U := by
  induction h with
  | single =>
    constructor
    · simp [leaf_sum]
    rw [← restore,leaf_sum,U]
    simp [leaf]
  | @attach G H s y hG hH hg hh =>
    have he : partialSum (graft G H) = (node (y ::ₘ s)).P := by
      rw [graft_sum,hg.1,hh.1,hh.2,← Q_eq,P_node,P_node,forest_cons,mul_comm]
    exact ⟨he,by rw [← restore,he,(Realizes.attach hG hH).sizes.1]; rfl⟩

end StanleyM3.Cuts
end

-- === StanleyM3.Cuts.EdgeSubsets ===
section
namespace StanleyM3.Cuts
open SimpleGraph Finset RTree
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]
variable {G H : Model} {A : Mask G} {B : Mask H} {b : Bool}

variable {x : RTree}

def removed (G : Model) (A : Mask G) : Finset (Sym2 G.V) :=
  (whole G).edgeFinset.filter (fun e => e ∉ edge G '' {i | A i = true})

theorem Realizes.edge_injective (h : Realizes G x) : Function.Injective (edge G) :=
  fun _ _ he => h.bijective.injective (Subtype.ext he)

theorem removed_subset (G : Model) (A : Mask G) : removed G A ⊆ (whole G).edgeFinset :=
  filter_subset _ _

theorem delete_eq (G : Model) (A : Mask G) :
    (whole G).deleteEdges ↑(removed G A) = kept G A := by
  apply SimpleGraph.ext
  funext u v
  apply propext
  rw [deleteEdges_adj,Finset.mem_coe,removed,mem_filter,mem_edgeFinset,mem_edgeSet,
    kept,fromEdgeSet_adj]
  constructor
  · rintro ⟨h,hn⟩
    exact ⟨by_contra fun h' => hn ⟨h,h'⟩,h.ne⟩
  rintro ⟨⟨e,ha,he⟩,hn⟩
  exact ⟨(fromEdgeSet_adj _).mpr ⟨⟨e,rfl,he⟩,hn⟩,fun h => h.2 ⟨e,ha,he⟩⟩

theorem Realizes.index_removed (h : Realizes G x) (A : Mask G) (i : G.E) :
    edge G i ∈ removed G A ↔ A i = false := by
  rw [removed,mem_filter,mem_edgeFinset]
  have hm : edge G i ∈ (whole G).edgeSet := (edgeIndex G i).property
  constructor
  · intro he
    exact Bool.eq_false_iff.mpr (fun hh => he.2 ⟨i,hh,rfl⟩)
  intro hh
  refine ⟨hm,?_⟩
  rintro ⟨j,hj,he⟩
  have := h.edge_injective he
  subst j
  exact Bool.false_ne_true (hh.symm.trans hj)

theorem Realizes.removed_injective (h : Realizes G x) : Function.Injective (removed G) := by
  intro A B he
  funext i
  have hh := h.index_removed A i
  rw [he,h.index_removed] at hh
  cases e : A i <;> cases e' : B i <;> simp_all

theorem Realizes.removed_onto (h : Realizes G x) {s : Finset (Sym2 G.V)}
    (hs : s ⊆ (whole G).edgeFinset) : ∃ A, removed G A = s := by
  let A := fun i => if edge G i ∈ s then false else true
  refine ⟨A,?_⟩
  ext e
  by_cases he : e ∈ (whole G).edgeFinset
  · obtain ⟨i,hi⟩ := onto_edges G ⟨e,mem_edgeFinset.mp he⟩
    have hi' : edge G i = e := congrArg Subtype.val hi
    rw [← hi',h.index_removed]
    simp [A]
  exact iff_of_false (mt (fun he => removed_subset _ _ he) he) (mt (fun h => hs h) he)

theorem Realizes.sum_subsets (h : Realizes G x) (f : SimpleGraph G.V → R) :
    ∑ A : Mask G, f (kept G A) =
      ∑ s ∈ (whole G).edgeFinset.powerset, f ((whole G).deleteEdges ↑s) := by
  refine sum_bij (fun A _ => removed G A) (fun A _ => mem_powerset.mpr (removed_subset G A))
    (fun _ _ _ _ he => h.removed_injective he) ?_ (fun A _ => by rw [delete_eq])
  intro s hs
  obtain ⟨A,he⟩ := h.removed_onto (mem_powerset.mp hs)
  exact ⟨A,mem_univ A,he⟩

end StanleyM3.Cuts
end

-- === StanleyM3.CutSum ===
section
namespace StanleyM3.Cuts
open SimpleGraph Finset RTree
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]

/-- Enumerate *deleted* edge sets. Each connected component occurs once
in the image of block, including isolated vertices. -/
def cutU (G : SimpleGraph V) : R :=
  ∑ S ∈ G.edgeFinset.powerset, mon (blocks (G.deleteEdges ↑S))

/-- The root component is omitted before taking the product. -/
def cutP (G : SimpleGraph V) (r : V) : R :=
  ∑ S ∈ G.edgeFinset.powerset, mon (others (G.deleteEdges ↑S) r)

variable {G : Model} {x : RTree}

theorem Realizes.cut_P (h : Realizes G x) : cutP (whole G) G.root = x.P :=
  (h.sum_subsets (fun g => mon (others g G.root))).symm.trans h.recursion.1

theorem Realizes.cut_U (h : Realizes G x) : cutU (whole G) = x.U :=
  (h.sum_subsets (fun g => mon (blocks g))).symm.trans h.recursion.2

/-- Every abstract rooted tree has a realization as a finite simple
tree. Its order and both polynomials agree with the graph definitions. -/
theorem cut_sum (x : RTree) :
    ∃ G, Realizes G x ∧ (whole G).IsTree ∧ Fintype.card G.V = x.order ∧
      cutP (whole G) G.root = x.P ∧ cutU (whole G) = x.U := by
  obtain ⟨G,h⟩ := exists_model x
  exact ⟨G,h,h.tree,h.sizes.1,h.cut_P,h.cut_U⟩

theorem cut_complete (G : SimpleGraph V) (r : V) :
    complete (Fintype.card V) (cutP G r) = cutU G := by
  rw [cutP,cutU,complete_sum]
  exact sum_congr rfl (fun _ _ => complete_mon _ _)

end StanleyM3.Cuts
end

-- === StanleyM3.Cuts.Relabelling ===
section
namespace StanleyM3.Cuts
open SimpleGraph Finset RTree
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

def moveBlock (e : G ≃g H) : Finset V ↪ Finset W :=
  ⟨Finset.map e.toEquiv.toEmbedding,map_injective _⟩

theorem iso_block (e : G ≃g H) (x : V) : moveBlock e (block G x) = block H (e x) := by
  ext y
  obtain ⟨z,rfl⟩ := e.surjective y
  change e.toEquiv.toEmbedding z ∈ (block G x).map e.toEquiv.toEmbedding ↔ _
  rw [Finset.mem_map',mem_block,mem_block]
  exact Iso.reachable_iff.symm

theorem iso_other (e : G ≃g H) (x : V) :
    (others G x).map (moveBlock e) = others H (e x) := by
  ext c
  rw [mem_map,mem_others]
  constructor
  · rintro ⟨d,hd,rfl⟩
    obtain ⟨u,h,rfl⟩ := mem_others.mp hd
    exact ⟨e u,mt Iso.reachable_iff.mp h,(iso_block e u).symm⟩
  rintro ⟨v,h,rfl⟩
  obtain ⟨u,rfl⟩ := e.surjective v
  exact ⟨_,mem_others.mpr ⟨u,mt Iso.reachable_iff.mpr h,rfl⟩,iso_block e u⟩

theorem iso_mon (e : G ≃g H) (x : V) :
    mon (others G x) = mon (others H (e x)) := by
  rw [← iso_other,mon,mon,prod_map]
  simp [moveBlock]

omit [Fintype V] [Fintype W] in
theorem edge_back (e : G ≃g H) (s : Sym2 V) : Sym2.map e.symm (Sym2.map e s) = s := by
  induction s using Sym2.inductionOn with
  | _ x y => rw [Sym2.map_mk,Sym2.map_mk,e.symm_apply_apply,e.symm_apply_apply]

def edgeMove (e : G ≃g H) : Sym2 V ↪ Sym2 W :=
  ⟨Sym2.map e,Function.LeftInverse.injective (g := Sym2.map e.symm) (edge_back e)⟩

omit [Fintype V] [Fintype W] in
theorem edge_inverse (e : G ≃g H) (S : Finset (Sym2 W)) :
    (S.map (edgeMove e.symm)).map (edgeMove e) = S := by
  rw [Finset.map_map]
  have he : (edgeMove e.symm).trans (edgeMove e) = Function.Embedding.refl _ :=
    Function.Embedding.ext (edge_back e.symm)
  rw [he,map_refl]

theorem moves_subset (e : G ≃g H) {S : Finset (Sym2 V)} (h : S ∈ G.edgeFinset.powerset) :
    S.map (edgeMove e) ∈ H.edgeFinset.powerset := by
  apply mem_powerset.mpr
  intro a ha
  obtain ⟨s,hs,rfl⟩ := mem_map.mp ha
  exact mem_edgeFinset.mpr (e.map_mem_edgeSet_iff.mpr (mem_edgeFinset.mp (mem_powerset.mp h hs)))

def cutIso (e : G ≃g H) (S : Finset (Sym2 V)) :
    G.deleteEdges ↑S ≃g H.deleteEdges ↑(S.map (edgeMove e)) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro a b
    change (H.deleteEdges _).Adj (e a) (e b) ↔ _
    rw [deleteEdges_adj,deleteEdges_adj,e.map_adj_iff,Finset.mem_coe,Finset.mem_coe]
    change _ ∧ (edgeMove e) s(a,b) ∉ S.map (edgeMove e) ↔ _
    rw [Finset.mem_map']

theorem iso_P (e : G ≃g H) (x : V) : cutP G x = cutP H (e x) := by
  refine sum_bij (fun S _ => S.map (edgeMove e)) (fun _ h => moves_subset e h)
    (fun _ _ _ _ h => map_injective _ h) ?_ (fun S _ => iso_mon (cutIso e S) x)
  exact fun S h => ⟨_,moves_subset e.symm h,edge_inverse e S⟩

theorem iso_U (e : G ≃g H) (x : V) : cutU G = cutU H := by
  rw [← cut_complete G x,← cut_complete H (e x),iso_P e,Fintype.card_congr e.toEquiv]

end StanleyM3.Cuts
end

-- === StanleyM3.Cuts.SplitTree ===
section
namespace StanleyM3.Cuts
open SimpleGraph Finset RTree
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]

variable {G : SimpleGraph V} {u v : V}
omit [Fintype V] in
theorem component_tree (h : G.IsAcyclic) {F : SimpleGraph V} (hf : F ≤ G)
    (s : Set V) (hs : ∀ w, w ∈ s ↔ F.Reachable u w) :
    (G.induce s).IsTree := by
  have he : s = (F.connectedComponentMk u).supp := by
    ext w
    rw [hs,ConnectedComponent.mem_supp_iff,eq_comm]
    exact ⟨ConnectedComponent.sound,ConnectedComponent.exact⟩
  rw [he]
  refine ⟨?_,h.induce _⟩
  apply (F.connectedComponentMk u).connected_toSimpleGraph.mono
  intro a b hab
  exact hf (show F.Adj a.val b.val from hab)

omit [Fintype V] in
theorem fork (h : G.Connected) (u v w : V) :
    (G.deleteEdges {s(u,v)}).Reachable u w ∨ (G.deleteEdges {s(u,v)}).Reachable v w := by
  have hh := h.preconnected u w
  rw [reachable_iff_reflTransGen] at hh
  induction hh with
  | refl => exact Or.inl .rfl
  | @tail a b _ he ih =>
    by_cases hd : s(a,b) = s(u,v)
    · rcases Sym2.eq_iff.mp hd with ⟨_,h⟩|⟨_,h⟩
      · exact .inr (by rw [h])
      exact .inl (by rw [h])
    have hr := (deleteEdges_adj.mpr ⟨he,show s(a,b) ∉ ({s(u,v)} : Set (Sym2 V)) from hd⟩).reachable
    exact ih.imp (fun h => h.trans hr) (fun h => h.trans hr)

omit [Fintype V] in
theorem split_tree (h : G.IsTree) (he : G.Adj u v) :
    ∃ s : Set V, u ∈ s ∧ v ∈ sᶜ ∧ (G.induce s).IsTree ∧ (G.induce sᶜ).IsTree ∧
      ∀ a ∈ s, ∀ b ∈ sᶜ, (G.Adj a b ↔ a = u ∧ b = v) := by
  let F := G.deleteEdges {s(u,v)}
  have hn : ¬ F.Reachable u v :=
    isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp h.isAcyclic he)
  let S := {a | F.Reachable u a}
  have hS : ∀ w, w ∈ Sᶜ ↔ F.Reachable v w := by
    intro w
    exact ⟨fun hh => (fork h.connected u v w).resolve_left hh,fun hh h' => hn (h'.trans hh.symm)⟩
  refine ⟨S,Reachable.rfl,hn,component_tree h.isAcyclic (deleteEdges_le {s(u,v)}) S
    (u := u) (fun _ => Iff.rfl),component_tree h.isAcyclic (deleteEdges_le _) _ hS,?_⟩
  intro a ha b hb
  constructor
  · intro had
    have eq : s(a,b) = s(u,v) := by
      by_contra hne
      have h' : F.Adj a b := deleteEdges_adj.mpr ⟨had,hne⟩
      exact hb ((show F.Reachable u a from ha).trans h'.reachable)
    exact (Sym2.eq_iff.mp eq).resolve_right (fun hh => hn (hh.1 ▸ (show F.Reachable u a from ha)))
  rintro ⟨rfl,rfl⟩
  exact he

omit [Fintype V] in
theorem neighbor_or_single (h : G.Connected) (u : V) :
    (∃ v, G.Adj u v) ∨ (∀ v, v = u) := by
  by_cases hs : ∃ v, G.Adj u v
  · exact Or.inl hs
  right
  intro v
  obtain ⟨w⟩ := h.preconnected u v
  cases w with
  | nil => rfl
  | cons h _ => exact (hs ⟨_,h⟩).elim

end StanleyM3.Cuts
end

-- === StanleyM3.Cuts.GlueIso ===
section
namespace StanleyM3.Cuts
open SimpleGraph Finset RTree
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]

variable {G H : Model} {F : SimpleGraph V} {s : Set V} {u v : V}

theorem adj_index {x y : G.V} : (whole G).Adj x y ↔ ∃ e, edge G e = s(x,y) := by
  rw [← mem_edgeSet]
  constructor
  · intro he
    obtain ⟨i,hi⟩ := onto_edges G ⟨_,he⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  rintro ⟨e,he⟩
  rw [← he]
  exact (edgeIndex G e).property

theorem left_adj (x y : G.V) :
    (whole (graft G H)).Adj (left G H x) (left G H y) ↔ (whole G).Adj x y := by
  rw [adj_index,adj_index]
  constructor
  · rintro ⟨(_|e|e),he⟩ <;> simp [edge,graft,left] at he
    exact ⟨e,Sym2.eq_iff.mpr he⟩
  rintro ⟨e,he⟩
  exact ⟨some (.inl e),congrArg (Sym2.map (left G H)) he⟩

theorem right_adj (x y : H.V) :
    (whole (graft G H)).Adj (right G H x) (right G H y) ↔ (whole H).Adj x y := by
  rw [adj_index,adj_index]
  constructor
  · rintro ⟨(_|e|e),he⟩ <;> simp [edge,graft,right] at he
    exact ⟨e,Sym2.eq_iff.mpr he⟩
  rintro ⟨e,he⟩
  exact ⟨some (.inr e),congrArg (Sym2.map (right G H)) he⟩

theorem bridge_adj (x : G.V) (y : H.V) :
    (whole (graft G H)).Adj (left G H x) (right G H y) ↔ x = G.root ∧ y = H.root := by
  rw [adj_index]
  constructor
  · rintro ⟨(_|e|e),he⟩ <;> simp [edge,graft,right,left] at he
    exact ⟨he.1.symm,he.2.symm⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨none,rfl⟩

omit [Fintype V] in
theorem glue (a : whole G ≃g F.induce s) (b : whole H ≃g F.induce sᶜ)
    (ha : (a G.root).val = u) (hb : (b H.root).val = v)
    (hc : ∀ x ∈ s, ∀ y ∈ sᶜ, (F.Adj x y ↔ x = u ∧ y = v)) :
    ∃ e : whole (graft G H) ≃g F, e (graft G H).root = u := by
  let e : (graft G H).V ≃ V :=
    (Equiv.sumCongr a.toEquiv b.toEquiv).trans (Equiv.Set.sumCompl s)
  have el (x : G.V) : e (left G H x) = (a x).val := rfl
  have er (y : H.V) : e (right G H y) = (b y).val := rfl
  have cross (x : G.V) (y : H.V) :
      F.Adj (e (left G H x)) (e (right G H y)) ↔
        (whole (graft G H)).Adj (left G H x) (right G H y) := by
    rw [el,er,hc _ (a x).property _ (b y).property,bridge_adj,← ha,← hb,
      Subtype.val_inj,Subtype.val_inj,a.injective.eq_iff,b.injective.eq_iff]
  refine ⟨⟨e,?_⟩,ha⟩
  rintro (x|x) (y|y)
  · exact (a.map_adj_iff).trans (left_adj _ _).symm
  · exact cross x y
  · exact (F.adj_comm _ _).trans ((cross y x).trans ((whole _).adj_comm _ _))
  exact (b.map_adj_iff).trans (right_adj _ _).symm

end StanleyM3.Cuts
end

-- === StanleyM3.Cuts.FromGraph ===
section
namespace StanleyM3.Cuts
open SimpleGraph Finset RTree
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]

/-- A rooted isomorphism, with no auxiliary labels on the abstract tree. -/
def Represents (F : SimpleGraph V) (u : V) (x : RTree) :=
  ∃ G, Realizes G x ∧ ∃ e : whole G ≃g F, e G.root = u

variable {F : SimpleGraph V} {u : V} {x : RTree}

omit [Fintype V] in
theorem isolated (h : ∀ v, v = u) : Represents F u (node 0) := by
  let f : leaf.V ≃ V := {
    toFun := fun _ => u
    invFun := fun _ => ()
    left_inv := fun x => by cases x; rfl
    right_inv := fun x => (h x).symm }
  refine ⟨leaf,.single,⟨f,?_⟩,rfl⟩
  rintro ⟨⟩ ⟨⟩
  exact iff_of_false (F.loopless.irrefl _) ((whole leaf).loopless.irrefl _)

theorem from_graph (F : SimpleGraph V) (u : V) (h : F.IsTree) :
    ∃ x, Represents F u x := by
  suffices ∀ n : ℕ, ∀ (W : Type) [Fintype W], Fintype.card W < n →
      ∀ (J : SimpleGraph W) (v : W), J.IsTree → ∃ x, Represents J v x by
    exact this _ V (Nat.lt_succ_self _) F u h
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro W inst hw J r ht
    rcases neighbor_or_single ht.connected r with ⟨v,hv⟩|hs
    · obtain ⟨s,hr,hv',hl,hr',hc⟩ := split_tree ht hv
      have h₁ : Fintype.card s < Fintype.card W :=
        Fintype.card_subtype_lt (p := fun x => x ∈ s) (x := v) hv'
      have h₂ : Fintype.card (sᶜ : Set W) < Fintype.card W :=
        Fintype.card_subtype_lt (p := fun x => x ∈ sᶜ) (x := r) (fun h => h hr)
      obtain ⟨x,G,hG,a,ha⟩ := ih s (by omega) (J.induce s) ⟨r,hr⟩ hl
      obtain ⟨y,H,hH,b,hb⟩ := ih (sᶜ : Set W) (by omega) (J.induce sᶜ) ⟨v,hv'⟩ hr'
      obtain ⟨e,he⟩ := glue a b (congrArg Subtype.val ha) (congrArg Subtype.val hb) hc
      have hg : Realizes G (node x.children) := by rwa [node_children]
      exact ⟨_,_,.attach hg hH,e,he⟩
    exact ⟨_,isolated hs⟩

theorem Represents.agrees (h : Represents F u x) :
    F.IsTree ∧ Fintype.card V = x.order ∧ cutP F u = x.P ∧ cutU F = x.U := by
  obtain ⟨G,hG,e,rfl⟩ := h
  refine ⟨?_,(Fintype.card_congr e.toEquiv).symm.trans hG.sizes.1,
    (iso_P e G.root).symm.trans hG.cut_P,(iso_U e G.root).symm.trans hG.cut_U⟩
  exact e.isTree_iff.mp hG.tree

/-- Converse to cut_sum, including uniqueness of the unordered tree. -/
theorem graph_cut_sum (F : SimpleGraph V) (u : V) (h : F.IsTree) :
    ∃! x : RTree, Represents F u x ∧ Fintype.card V = x.order ∧
      cutP F u = x.P ∧ cutU F = x.U := by
  obtain ⟨x,hx⟩ := from_graph F u h
  refine ⟨x,⟨hx,hx.agrees.2⟩,fun y hy => ?_⟩
  exact P_injective (hy.2.2.1.symm.trans hx.agrees.2.2.1)

end StanleyM3.Cuts
end

-- === StanleyM3.Centroid.Branches ===
section
/-! Single-edge splits and centroid vertices in an arbitrary finite simple tree.
The two endpoint components are taken in the actual graph after deleting the edge. -/
namespace StanleyM3.Centroid

open SimpleGraph Finset Cuts
open scoped Classical

variable {V : Type} [Fintype V] {F : SimpleGraph V} {u v w x y z : V}

/-- The component at the second endpoint after deleting the edge. -/
def branch (F : SimpleGraph V) (u v : V) : Finset V :=
  block (F.deleteEdges {s(u,v)}) v

/-- Smaller component size for an unordered edge. -/
def split (F : SimpleGraph V) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun u v => min (branch F u v).card (branch F v u).card,
    fun _ _ => min_comm ..⟩

theorem split_mk (F : SimpleGraph V) (u v : V) :
    split F s(u,v) = min (branch F u v).card (branch F v u).card := rfl

/-- One entry for each edge, including repetitions of the same order. -/
def splits (F : SimpleGraph V) : Multiset ℕ := F.edgeFinset.val.map (split F)
def a (F : SimpleGraph V) : ℕ := (splits F).sup
def m (F : SimpleGraph V) : ℕ := (splits F).count (a F)
def c (F : SimpleGraph V) : ℕ := ((splits F).filter (· < a F)).sup

/-- Every branch at the vertex has order at most half the total order. -/
def IsCentroid (F : SimpleGraph V) (u : V) : Prop :=
  ∀ v, F.Adj u v → 2 * (branch F u v).card ≤ Fintype.card V

theorem count_splits (F : SimpleGraph V) (j : ℕ) :
    (splits F).count j = (F.edgeFinset.filter fun e => j = split F e).card := by
  rw [splits, Multiset.count_map]
  rfl

theorem split_mem {e : Sym2 V} (he : e ∈ F.edgeSet) : split F e ∈ splits F :=
  Multiset.mem_map.mpr ⟨e, mem_edgeFinset.mpr he, rfl⟩

theorem split_le {e : Sym2 V} (he : e ∈ F.edgeSet) : split F e ≤ a F :=
  Multiset.le_sup (split_mem he)

theorem mem_branch : z ∈ branch F x y ↔ (F.deleteEdges {s(x,y)}).Reachable y z :=
  mem_block

theorem tip_mem (F : SimpleGraph V) (x y : V) : y ∈ branch F x y :=
  mem_branch.mpr .rfl

theorem branch_pos (F : SimpleGraph V) (x y : V) : 0 < (branch F x y).card :=
  card_pos.mpr ⟨y, tip_mem ..⟩

theorem a_pos (_hF : F.IsTree) (hm : 3 ≤ m F) : 0 < a F := by
  have hm' : a F ∈ splits F := Multiset.count_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) hm)
  obtain ⟨e, _, he⟩ := Multiset.mem_map.mp hm'
  rw [← he]
  induction e using Sym2.inductionOn with
  | _ x y => exact lt_min (branch_pos ..) (branch_pos ..)

theorem c_lt (hF : F.IsTree) (hm : 3 ≤ m F) : c F < a F := by
  have ha := a_pos hF hm
  suffices c F ≤ a F - 1 by omega
  exact Multiset.sup_le.mpr fun _ hj => Nat.le_sub_one_of_lt (Multiset.mem_filter.mp hj).2

theorem base_notMem (hF : F.IsTree) (hxy : F.Adj x y) : x ∉ branch F x y := by
  have hn := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hF.isAcyclic hxy)
  exact fun h => hn (mem_branch.mp h).symm

theorem opposite (hF : F.IsTree) (hxy : F.Adj x y) :
    u ∈ branch F y x ↔ u ∉ branch F x y := by
  rw [mem_branch, mem_branch, Sym2.eq_swap (a := y) (b := x)]
  refine ⟨fun hx hy => base_notMem hF hxy (mem_branch.mpr (hy.trans hx.symm)), ?_⟩
  exact fun h => (fork hF.connected x y u).resolve_right h

theorem branches_ne (hF : F.IsTree) (hxy : F.Adj x y) :
    branch F x y ≠ branch F y x := by
  intro h
  exact base_notMem hF hxy (h.symm ▸ tip_mem F y x)

theorem blocks_pair (hF : F.IsTree) (_hxy : F.Adj x y) :
    blocks (F.deleteEdges {s(x,y)}) = {branch F x y, branch F y x} := by
  ext d
  rw [mem_blocks, mem_insert, mem_singleton]
  unfold branch
  rw [Sym2.eq_swap (a := y) (b := x)]
  constructor
  · rintro ⟨w, rfl⟩
    rcases fork hF.connected x y w with hx | hy
    · exact Or.inr (eq_block.mpr hx.symm)
    · exact Or.inl (eq_block.mpr hy.symm)
  rintro (rfl | rfl)
  · exact ⟨y, rfl⟩
  · exact ⟨x, rfl⟩

theorem branch_add (hF : F.IsTree) (hxy : F.Adj x y) :
    (branch F x y).card + (branch F y x).card = Fintype.card V := by
  have h := size_blocks (F.deleteEdges {s(x,y)})
  rw [blocks_pair hF hxy, sum_insert (by simpa using branches_ne hF hxy), sum_singleton] at h
  exact h

theorem others_single (hF : F.IsTree) (hxy : F.Adj x y) (hu : u ∉ branch F x y) :
    others (F.deleteEdges {s(x,y)}) u = {branch F x y} := by
  have h : block (F.deleteEdges {s(x,y)}) u = branch F y x := by
    unfold branch
    rw [Sym2.eq_swap (a := y) (b := x)]
    exact eq_block.mpr ((fork hF.connected x y u).resolve_right (mt mem_branch.mpr hu)).symm
  rw [others, h, blocks_pair hF hxy]
  ext d
  simp only [mem_erase, mem_insert, mem_singleton]
  exact ⟨fun hd => hd.2.resolve_right hd.1, fun he =>
    ⟨he ▸ branches_ne hF hxy, Or.inl he⟩⟩

theorem orient (hF : F.IsTree) (u : V) {e : Sym2 V} (he : e ∈ F.edgeSet) :
    ∃ x y, F.Adj x y ∧ e = s(x,y) ∧ u ∉ branch F x y := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hxy := F.mem_edgeSet.mp he
    by_cases h : u ∈ branch F x y
    · exact ⟨y, x, hxy.symm, Sym2.eq_swap, (opposite hF hxy.symm).mp h⟩
    exact ⟨x, y, hxy, rfl, h⟩

end StanleyM3.Centroid
end

-- === StanleyM3.Centroid.Center ===
section
/-! Descending into an overweight branch strictly decreases its size.
At a centroid, every edge points away into a smaller side, even in the
case where the edge itself is a bisection. -/
namespace StanleyM3.Centroid

open SimpleGraph Finset Cuts
open scoped Classical

variable {V : Type} [Fintype V] {F : SimpleGraph V} {u v w x y z : V}

omit [Fintype V] in
theorem avoid_edge {H : SimpleGraph V} (h : H ≤ F) (hu : ¬ H.Reachable y u)
    (hyz : H.Reachable y z) (v : V) : (F.deleteEdges {s(u,v)}).Reachable y z := by
  rw [reachable_iff_reflTransGen] at hyz
  induction hyz with
  | refl => exact .rfl
  | @tail z w hz hzw ih =>
    have hr : H.Reachable y z := by rwa [reachable_iff_reflTransGen]
    have hne : s(z,w) ≠ s(u,v) := by
      intro he
      rcases Sym2.eq_iff.mp he with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact hu hr
      exact hu (hr.trans hzw.reachable)
    exact ih.trans (deleteEdges_adj.mpr ⟨h hzw, hne⟩).reachable

theorem toward (hF : F.Connected) (hx : x ≠ u) :
    ∃ v, F.Adj u v ∧ x ∈ branch F u v := by
  have hr := hF.preconnected u x
  rw [reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact (hx rfl).elim
  | @tail z w _ hzw ih =>
    by_cases hz : z = u
    · exact ⟨w, hz ▸ hzw, tip_mem ..⟩
    obtain ⟨v, huv, hv⟩ := ih hz
    have hne : s(z,w) ≠ s(u,v) := fun he =>
      (Sym2.eq_iff.mp he).elim (fun h => hz h.1) (fun h => hx h.2)
    exact ⟨v, huv, mem_branch.mpr ((mem_branch.mp hv).trans
      (deleteEdges_adj.mpr ⟨hzw, hne⟩).reachable)⟩

theorem branch_strict (hF : F.IsTree) (hxy : F.Adj x y)
    (hu : u ∉ branch F x y) (hx : x ≠ u) (hv : x ∈ branch F u v) :
    (branch F x y).card < (branch F u v).card := by
  apply card_lt_card
  refine ⟨?_, fun hh => base_notMem hF hxy (hh hv)⟩
  intro z hz
  have hne : s(x,y) ≠ s(u,v) := by
    intro he
    rcases Sym2.eq_iff.mp he with h | h
    · exact hx h.1
    exact hu (h.2 ▸ tip_mem F x y)
  have hr := avoid_edge (deleteEdges_le _) (mt mem_branch.mpr hu) (mem_branch.mp hz) v
  exact mem_branch.mpr (((mem_branch.mp hv).trans
    (deleteEdges_adj.mpr ⟨hxy, hne⟩).reachable).trans hr)

theorem branch_next (hF : F.IsTree) (huv : F.Adj u v) (hvw : F.Adj v w) (hw : w ≠ u) :
    (branch F v w).card < (branch F u v).card := by
  refine branch_strict hF hvw ?_ huv.ne.symm (tip_mem ..)
  apply (opposite hF hvw).mp
  have hne : s(v,u) ≠ s(w,v) := fun he =>
    (Sym2.eq_iff.mp he).elim (fun h => hvw.ne h.1) (fun h => hw h.2.symm)
  exact mem_branch.mpr (deleteEdges_adj.mpr ⟨huv.symm, hne⟩).reachable

/-- Choosing the least possible oversized branch makes a second step impossible. -/
theorem exists_centroid (hF : F.IsTree) : ∃ u, IsCentroid F u := by
  by_contra! h
  unfold IsCentroid at h
  push Not at h
  let large (n : ℕ) := ∃ u v, F.Adj u v ∧ Fintype.card V < 2 * n ∧
    (branch F u v).card = n
  have hl : ∃ n, large n := by
    obtain ⟨u⟩ := hF.connected.nonempty
    obtain ⟨v, huv, hv⟩ := h u
    exact ⟨_, u, v, huv, hv, rfl⟩
  obtain ⟨u, v, huv, hv, hs⟩ := Nat.find_spec hl
  obtain ⟨w, hvw, hw⟩ := h v
  have hne : w ≠ u := by
    intro he
    subst w
    have := branch_add hF huv
    omega
  have hmin := Nat.find_min' hl (show large (branch F v w).card from ⟨v, w, hvw, hw, rfl⟩)
  exact (branch_next hF huv hvw hne).not_ge (hs.trans_le hmin)

theorem incident_split (hF : F.IsTree) (ho : IsCentroid F u) (huv : F.Adj u v) :
    split F s(u,v) = (branch F u v).card := by
  have := branch_add hF huv
  have := ho v huv
  rw [split_mk, min_eq_left (by omega)]

/-- A nonincident edge cuts off strictly fewer vertices than a branch at the centroid. -/
theorem nonincident_lt (hF : F.IsTree) (ho : IsCentroid F u) (hxy : F.Adj x y)
    (hu : u ∉ branch F x y) (hx : x ≠ u) :
    (branch F x y).card < a F ∧ 2 * (branch F x y).card < Fintype.card V := by
  obtain ⟨v, huv, hv⟩ := toward hF.connected hx
  have hs := branch_strict hF hxy hu hx hv
  have ha := split_le (F.mem_edgeSet.mpr huv)
  rw [incident_split hF ho huv] at ha
  have := ho v huv
  exact ⟨hs.trans_le ha, by omega⟩

theorem outward_split (hF : F.IsTree) (ho : IsCentroid F u) (hxy : F.Adj x y)
    (hu : u ∉ branch F x y) : split F s(x,y) = (branch F x y).card := by
  by_cases hx : x = u
  · subst x
    exact incident_split hF ho hxy
  have hl := (nonincident_lt hF ho hxy hu hx).2
  have := branch_add hF hxy
  rw [split_mk, min_eq_left (by omega)]

theorem maximizing_incident (hF : F.IsTree) (ho : IsCentroid F u) {e : Sym2 V}
    (he : e ∈ F.edgeSet) (ha : split F e = a F) :
    ∃ v, F.Adj u v ∧ e = s(u,v) ∧ (branch F u v).card = a F := by
  obtain ⟨x, y, hxy, rfl, hu⟩ := orient hF u he
  rw [outward_split hF ho hxy hu] at ha
  have hx : x = u := by
    by_contra hne
    exact (nonincident_lt hF ho hxy hu hne).1.ne ha
  subst x
  exact ⟨y, hxy, rfl, ha⟩

/-- Two distinct centroid vertices would have to span every maximizing edge. -/
theorem unique_centroid (hF : F.IsTree) (hm : 3 ≤ m F) : ∃! u, IsCentroid F u := by
  obtain ⟨u, hu⟩ := exists_centroid hF
  refine ⟨u, hu, ?_⟩
  intro v hv
  by_contra hne
  have hs : (F.edgeFinset.filter fun e => a F = split F e) ⊆ {s(u,v)} := by
    intro e he
    obtain ⟨he, ha⟩ := mem_filter.mp he
    obtain ⟨y, _, hy, _⟩ := maximizing_incident hF hu (mem_edgeFinset.mp he) ha.symm
    obtain ⟨z, _, hz, _⟩ := maximizing_incident hF hv (mem_edgeFinset.mp he) ha.symm
    have h := (Sym2.eq_iff.mp (hy.symm.trans hz)).resolve_left (fun h => hne h.1.symm)
    rw [mem_singleton, hy, h.2]
  have h := card_le_card hs
  rw [card_singleton, ← count_splits] at h
  unfold m at hm
  omega

end StanleyM3.Centroid
end

-- === StanleyM3.Cuts.RootIso ===
section
namespace StanleyM3.Cuts
open SimpleGraph Finset RTree
open scoped Classical
variable {G H J L : Model} {x : RTree}

def Same (G H : Model) : Prop := ∃ e : whole G ≃g whole H, e G.root = H.root

theorem Same.refl (G : Model) : Same G G := ⟨Iso.refl,rfl⟩

theorem Same.trans (h : Same G H) (h' : Same H J) : Same G J := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  exact ⟨RelIso.trans a b,(congrArg b ha).trans hb⟩

theorem Same.symm (h : Same G H) : Same H G := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a.symm,by rw [← ha]; exact a.toEquiv.symm_apply_apply _⟩

theorem Same.attach (h : Same G J) (h' : Same H L) : Same (graft G H) (graft J L) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  let e := Equiv.sumCongr a.toEquiv b.toEquiv
  have cross (x : G.V) (y : H.V) :
      (whole (graft J L)).Adj (left J L (a x)) (right J L (b y)) ↔
        (whole (graft G H)).Adj (left G H x) (right G H y) := by
    rw [bridge_adj,bridge_adj,← ha,← hb,a.injective.eq_iff,b.injective.eq_iff]
  refine ⟨⟨e,?_⟩,congrArg (left J L) ha⟩
  rintro (x|x) (y|y)
  · exact (left_adj (G:=J) (H:=L) (a x) (a y)).trans (a.map_adj_iff.trans (left_adj _ _).symm)
  · exact cross x y
  · exact (adj_comm _ _ _).trans ((cross y x).trans (adj_comm _ _ _))
  exact (right_adj (G:=J) (H:=L) (b x) (b y)).trans (b.map_adj_iff.trans (right_adj _ _).symm)

def switch (G H J : Model) : (graft (graft G H) J).V ≃ (graft (graft G J) H).V where
  toFun
    | .inl (.inl x) => .inl (.inl x)
    | .inl (.inr x) => .inr x
    | .inr x => .inl (.inr x)
  invFun
    | .inl (.inl x) => .inl (.inl x)
    | .inl (.inr x) => .inr x
    | .inr x => .inl (.inr x)
  left_inv := by rintro ((x|x)|x) <;> rfl
  right_inv := by rintro ((x|x)|x) <;> rfl

theorem switch_adj {a b : (graft (graft G H) J).V}
    (h : (whole (graft (graft G H) J)).Adj a b) :
    (whole (graft (graft G J) H)).Adj (switch G H J a) (switch G H J b) := by
  obtain ⟨i,hi⟩ := adj_index.mp h
  rw [adj_index]
  change ∃ e, edge _ e = Sym2.map (switch G H J) s(a,b)
  rw [← hi]
  rcases i with _|(_|e|e)|e
  · exact ⟨some (.inl none),rfl⟩
  · exact ⟨none,rfl⟩
  · exact ⟨some (.inl (some (.inl e))),rfl⟩
  · exact ⟨some (.inr e),rfl⟩
  exact ⟨some (.inl (some (.inr e))),rfl⟩

theorem Same.swap (G H J : Model) :
    Same (graft (graft G H) J) (graft (graft G J) H) := by
  refine ⟨⟨switch G H J,?_⟩,rfl⟩
  intro a b
  refine ⟨fun h => ?_, switch_adj⟩
  have hs := switch_adj (G:=G) (H:=J) (J:=H) h
  have he (x : (graft (graft G H) J).V) : switch G J H (switch G H J x) = x := by
    rcases x with (x|x)|x <;> rfl
  rwa [he,he] at hs


/-- Extract a prescribed child, independently of the enumeration used to graft. -/
theorem Realizes.extract (h : Realizes G x) :
    ∀ (y : RTree) (s : Multiset RTree), x = node (y ::ₘ s) →
      ∃ A B, Realizes A (node s) ∧ Realizes B y ∧ Same G (graft A B) := by
  induction h with
  | single =>
    intro y s e
    have h := congrArg children e
    simp at h
  | @attach G H l z hg hh ih _ =>
    intro y s e
    have hs := congrArg children e
    rw [children_node,children_node] at hs
    rcases Multiset.cons_eq_cons.mp hs with ⟨rfl,rfl⟩|⟨_,m,rfl,rfl⟩
    · exact ⟨_,_,hg,hh,Same.refl _⟩
    obtain ⟨A,B,ha,hb,hs⟩ := ih y m rfl
    exact ⟨_,_,.attach ha hh,hb,(hs.attach (Same.refl H)).trans (Same.swap ..)⟩

theorem Realizes.unique (h : Realizes G x) (h' : Realizes H x) : Same G H := by
  induction h generalizing H with
  | single =>
    have hr : ∀ A t, Realizes A t → t = node 0 → Same leaf A := by
      intro A t ht he
      cases ht with
      | single => exact Same.refl _
      | attach _ _ => have h := congrArg children he; simp at h
    exact hr _ _ h' rfl
  | @attach G J s y _ _ ih ij =>
    obtain ⟨A,B,ha,hb,hs⟩ := h'.extract y s rfl
    exact ((ih ha).attach (ij hb)).trans hs.symm

variable {V W : Type} {F : SimpleGraph V} {U : SimpleGraph W} {v : V} {u : W}

theorem Represents.iso (h : Represents F v x) (h' : Represents U u x) :
    ∃ e : F ≃g U, e v = u := by
  obtain ⟨G,hg,a,rfl⟩ := h
  obtain ⟨H,hh,b,rfl⟩ := h'
  obtain ⟨c,hc⟩ := hg.unique hh
  refine ⟨RelIso.trans (RelIso.trans a.symm c) b,?_⟩
  change b (c (a.toEquiv.symm (a.toEquiv G.root))) = b _
  rw [Equiv.symm_apply_apply,hc]

variable [Fintype V] [Fintype W]

/-- A graph-level rooted invariant, without a chosen order of the branches. -/
theorem cutP_eq_iff_iso (hF : F.IsTree) (hU : U.IsTree) :
    cutP F v = cutP U u ↔ ∃ e : F ≃g U, e v = u := by
  constructor
  · obtain ⟨x,hx⟩ := from_graph F v hF
    obtain ⟨y,hy⟩ := from_graph U u hU
    rw [hx.agrees.2.2.1,hy.agrees.2.2.1]
    intro he
    cases P_injective he
    exact hx.iso hy
  rintro ⟨e,rfl⟩
  exact iso_P e v

end StanleyM3.Cuts
end

-- === StanleyM3.HFT.Reduction ===
section
/-! Reduction to two disjoint bags. Calculations before localization take
place in the full polynomial ring, so that contraction of an ideal from
a field of fractions is never assumed. -/
namespace StanleyM3.HFT
open RTree Polynomial

structure Factor (f : R) (r : ℕ) : Prop where
  irr : Irreducible f
  homogeneous : ∃ d : ℕ, 0 < d ∧ Pure d f
  top : r ∈ f.vars
  indices : ∀ i ∈ f.vars, 1 ≤ i ∧ i ≤ r

variable {f : R} {r : ℕ}

theorem Factor.layer_dvd (hf : Factor f r) {a : R} (h : f ∣ a) (i : ℕ) :
    f ∣ layer a i := by
  obtain ⟨d, _, hd⟩ := hf.homogeneous
  obtain ⟨b, rfl⟩ := h
  rw [mul_comm, layer, map_mul, hd, ← mul_assoc, coeff_mul_X_pow']
  split
  · rw [coeff_mul_C]; exact dvd_mul_left _ _
  · exact dvd_zero _

theorem Factor.not_dvd_Q (hf : Factor f r) (x : RTree) : ¬f ∣ x.Q := by
  intro h
  have he := hf.layer_dvd h 0
  rw [(bounds x).2] at he
  exact hf.irr.not_isUnit (isUnit_of_dvd_one he)

theorem Factor.lower (hf : Factor f r) {a : R} (ha : Below r a) (hd : f ∣ a) :
    a = 0 := by
  by_contra hne
  have hmem : r ∈ a.vars := by
    obtain ⟨b,rfl⟩ := hd
    rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero,
        MvPolynomial.degreeOf_mul_eq hf.irr.ne_zero (right_ne_zero_of_mul hne)]
    have := MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hf.top
    omega
  rw [← ha.subst_eq 0, subst, MvPolynomial.aeval_eq_bind₁] at hmem
  obtain ⟨i,_,hi⟩ := MvPolynomial.mem_vars_bind₁ _ _ hmem
  by_cases h : i = r <;> simp [h, p, Ne.symm] at hi

theorem unchanged {a : R} (g : ℕ → R) (h : ∀ i ∈ a.vars, g i = p i) :
    MvPolynomial.aeval g a = a := by
  calc
    _ = MvPolynomial.aeval p a := by
      rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.aeval_eq_eval₂Hom]
      exact MvPolynomial.eval₂Hom_congr' rfl (fun i hi _ => h i hi) rfl
    _ = a := MvPolynomial.aeval_X_left_apply _

theorem Factor.high (hf : Factor f r) {n : ℕ} (hn : r < n) (b : R) :
    subst n b f = f := by
  apply unchanged
  intro i hi
  have := (hf.indices i hi).2
  simp [show i ≠ n by omega]

abbrev ideal (f : R) := Ideal.span ({f} : Set R)
abbrev residue (f : R) := Ideal.Quotient.mk (ideal f)

theorem residue_eq (f a b : R) : residue f a = residue f b ↔ f ∣ a-b :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

theorem residue_zero (f a : R) : residue f a = 0 ↔ f ∣ a :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem Factor.grading (hf : Factor f r) (a b : R) (h : residue f a = residue f b) (i : ℕ) :
    residue f (layer a i) = residue f (layer b i) := by
  rw [residue_eq] at h ⊢
  simpa only [layer, map_sub, coeff_sub] using hf.layer_dvd h i

theorem Factor.partner (hf : Factor f r) {x : RTree} {s t : Multiset RTree}
    (hx : x ∈ s) (ht : ∀ z ∈ t, z.order ≤ x.order)
    (high : r < x.order) (eq : residue f (forest s) = residue f (forest t)) :
    ∃ y ∈ t, x.order = y.order ∧ residue f x.P = residue f y.P := by
  let _ : (ideal f).IsPrime := (Ideal.span_singleton_prime hf.irr.ne_zero).mpr hf.irr.prime
  have nz : ∀ z : RTree, residue f z.Q ≠ 0 :=
    fun z h => hf.not_dvd_Q z ((residue_zero _ _).mp h)
  have hs : ∀ b, residue f (subst x.order b (forest s)) =
      residue f (subst x.order b (forest t)) := by
    intro b
    rw [residue_eq, ← map_sub]
    have hd := map_dvd (subst x.order b) ((residue_eq _ _ _).mp eq)
    rw [hf.high high] at hd
    exact hd
  obtain ⟨y,hy,ho,hq⟩ := RTree.partner (residue f) nz hx ht hs
  exact ⟨y,hy,ho,P_congr _ hf.grading ho hq⟩

theorem forest_low {s : Multiset RTree} (hs : ∀ x ∈ s, x.order < r) : Below r (forest s) := by
  intro φ hφ
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x t ih =>
    have h := below_of_degree ((bounds x).1.trans_lt (hs x (by simp)))
    rw [forest_cons, map_mul, h φ hφ, ih (fun y hy => hs y (by simp [hy]))]

structure Reduced (f : R) (r : ℕ) (s t : Multiset RTree) : Prop where
  left_ne : s ≠ 0
  right_ne : t ≠ 0
  disjoint : Disjoint s t
  same : total s = total t
  bound : ∀ x ∈ s + t, x.order ≤ r
  occurs : ∃ x ∈ s + t, x.order = r
  eq : residue f (forest s) = residue f (forest t)

theorem total_pos {s : Multiset RTree} (h : s ≠ 0) : 0 < total s := by
  obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero h
  exact x.order_pos.trans_le (order_le_total hx)

/-- Induction on total order unifies deletion of a common factor and
descent to a smaller counterexample under a high child. -/
theorem reduce (hf : Factor f r) (n : ℕ) (s t : Multiset RTree)
    (hn : total s < n) (same : total s = total t) (ne : s ≠ t)
    (eq : residue f (forest s) = residue f (forest t)) :
    ∃ a b, Reduced f r a b := by
  induction n generalizing s t with
  | zero => omega
  | succ n ih =>
    by_cases hd : Disjoint s t
    · have ns : s ≠ 0 := by
        intro hs
        have := total_pos (show t ≠ 0 from fun ht => ne (hs.trans ht.symm))
        rw [hs, total_zero] at same
        omega
      have nt : t ≠ 0 := by
        intro ht
        have := total_pos ns
        rw [ht, total_zero] at same
        omega
      obtain ⟨x,hx,hmax⟩ := Multiset.exists_max_image order
        (show s + t ≠ 0 by simp [ns])
      rcases lt_trichotomy x.order r with hl|he|hh
      · have ls := forest_low (s := s) (r := r) fun y hy =>
          (hmax y (Multiset.mem_add.mpr (.inl hy))).trans_lt hl
        have lt := forest_low (s := t) (r := r) fun y hy =>
          (hmax y (Multiset.mem_add.mpr (.inr hy))).trans_lt hl
        have low : Below r (forest s - forest t) :=
          fun φ hφ => by rw [map_sub, ls φ hφ, lt φ hφ]
        exact (ne (forest_injective (sub_eq_zero.mp
          (hf.lower low ((residue_eq _ _ _).mp eq))))).elim
      · exact ⟨s,t,ns,nt,hd,same,fun y hy => (hmax y hy).trans he.le,⟨x,hx,he⟩,eq⟩
      · have down : ∀ (a b : Multiset RTree), x ∈ a → total a < n+1 →
            Disjoint a b → (∀ y ∈ b, y.order ≤ x.order) →
            residue f (forest a) = residue f (forest b) → ∃ u v, Reduced f r u v := by
          intro a b ha hna hab hb heq
          obtain ⟨y,hy,ho,hp⟩ := hf.partner ha hb hh heq
          have hxy : x ≠ y := fun e => Multiset.disjoint_left.mp hab ha (e.symm ▸ hy)
          have hx' := order_node x.children
          have hy' := order_node y.children
          rw [node_children] at hx' hy'
          have := order_le_total ha
          refine ih x.children y.children (by omega) (by omega) ?_ hp
          intro hc
          exact hxy (by simpa using congrArg node hc)
        rcases Multiset.mem_add.mp hx with h|h
        · exact down s t h hn hd (fun y hy => hmax y (Multiset.mem_add.mpr (.inr hy))) eq
        · exact down t s h (by omega) hd.symm
            (fun y hy => hmax y (Multiset.mem_add.mpr (.inl hy))) eq.symm
    · rw [Multiset.disjoint_left] at hd
      push Not at hd
      obtain ⟨x,hs,ht⟩ := hd
      obtain ⟨a,rfl⟩ := Multiset.exists_cons_of_mem hs
      obtain ⟨b,rfl⟩ := Multiset.exists_cons_of_mem ht
      rw [total_cons] at hn
      rw [total_cons,total_cons] at same
      rw [forest_cons,forest_cons,map_mul,map_mul] at eq
      have := order_pos x
      let _ : (ideal f).IsPrime := (Ideal.span_singleton_prime hf.irr.ne_zero).mpr hf.irr.prime
      have nz : residue f x.Q ≠ 0 := fun hz => hf.not_dvd_Q x ((residue_zero _ _).mp hz)
      exact ih a b (by omega) (by omega) (fun e => ne (e ▸ rfl)) (mul_left_cancel₀ nz eq)

/-- Send unused indices (including 0) to zero. The image of this map
followed by reduction is precisely the low-variable quotient. -/
def cut (r : ℕ) : R →ₐ[ℚ] R :=
  MvPolynomial.aeval fun i => if 1 ≤ i ∧ i ≤ r then p i else 0

theorem cut_p {i : ℕ} (h : 1 ≤ i) (hi : i ≤ r) : cut r (p i) = p i := by
  simp [cut, p, h, hi]

theorem cut_wt (a : R) : wt (cut r a) = (wt a).map (cut r).toRingHom := by
  induction a using MvPolynomial.induction_on with
  | C q => simp [wt, cut, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  | add _ _ ha hb => rw [map_add, map_add, map_add, Polynomial.map_add, ha, hb]
  | mul_X a i ha =>
    rw [map_mul, map_mul, ha, map_mul, Polynomial.map_mul, wt_p,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    change _ * wt (cut r (p i)) = _ * (C (cut r (p i)) * X ^ i)
    by_cases h : 1 ≤ i ∧ i ≤ r
    · rw [cut_p h.1 h.2, wt_p]
    · have hz : cut r (p i) = 0 := by simp [cut,p,h]
      simp [hz]

theorem cut_complete {a : R} {n : ℕ} (h : cut r a = a) (hn : n ≤ r) :
    cut r (complete n a) = complete n a := by
  unfold complete
  rw [map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have e := congrArg (fun q : R[X] => q.coeff i) (cut_wt (r := r) a)
  rw [h] at e
  rw [coeff_map] at e
  rw [map_mul, cut_p (by omega) (by omega), show cut r (layer a i) = _ from e.symm]
  rfl

theorem cut_P (x : RTree) (hx : x.order ≤ r) : cut r x.P = x.P := by
  induction x using RTree.induction with
  | h s ih =>
    rw [P_eq,children_node]
    rw [map_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro y hy
    have hlt := order_le_total hy
    rw [order_node] at hx
    have le : y.order ≤ r := by omega
    change cut r y.Q = y.Q
    rw [Q_eq, map_add, ih y hy le, U, cut_complete (ih y hy le) le]

abbrev projected (f : R) (r : ℕ) := (residue f).comp (cut r).toRingHom
abbrev Base (f : R) (r : ℕ) := (projected f r).range
abbrev Kf (f : R) (r : ℕ) := FractionRing (Base f r)
def toK (f : R) (r : ℕ) : R →+* Kf f r :=
  (algebraMap (Base f r) (Kf f r)).comp (projected f r).rangeRestrict

theorem Factor.base_domain (hf : Factor f r) : IsDomain (Base f r) := by
  let _ : (ideal f).IsPrime := (Ideal.span_singleton_prime hf.irr.ne_zero).mpr hf.irr.prime
  infer_instance

theorem Factor.isField (hf : Factor f r) : IsField (Kf f r) := by
  let _ := hf.base_domain
  exact Field.toIsField _

theorem Factor.toK_zero (hf : Factor f r) (a : R) :
    toK f r a = 0 ↔ f ∣ cut r a := by
  let _ := hf.base_domain
  change algebraMap (Base f r) (Kf f r) ((projected f r).rangeRestrict a) = 0 ↔ _
  rw [← map_zero (algebraMap (Base f r) (Kf f r)), (IsFractionRing.injective _ _).eq_iff]
  rw [← Subtype.coe_inj, RingHom.coe_rangeRestrict]
  exact residue_zero _ _

theorem Factor.toK_self (hf : Factor f r) : toK f r f = 0 := by
  rw [hf.toK_zero, show cut r f = f from unchanged _ (fun i hi => by
    simp [hf.indices i hi])]

theorem Reduced.D_eq {s t : Multiset RTree} (hd : Reduced f r s t) (hf : Factor f r) :
    ((s.map D).prod).map (toK f r) = ((t.map D).prod).map (toK f r) := by
  rw [← forest_D, ← forest_D, hd.same]
  ext i
  rw [coeff_map, coeff_map, coeff_reflect, coeff_reflect, ← sub_eq_zero, ← map_sub]
  have h := hf.grading _ _ hd.eq (revAt (total t) i)
  obtain ⟨q,hq⟩ := (residue_eq _ _ _).mp h
  unfold layer at hq
  rw [hq,map_mul,hf.toK_self,zero_mul]

theorem U_irreducible (x : RTree) : Irreducible x.U := by
  obtain ⟨a,h,e⟩ := x.U_top
  rw [e]
  exact (prime_linear h).irreducible

structure Bags (f : R) (r : ℕ) (s t : Multiset RTree) : Prop extends Reduced f r s t where
  product : ((s.map D).prod).map (toK f r) = ((t.map D).prod).map (toK f r)
  nonzero : ∀ x : RTree, x.order = r → toK f r x.U ≠ 0

/-- Paper §3, Lemma 'Reduction to two multisets'. -/
theorem bags (hf : Factor f r) {x y : RTree} (hne : x ≠ y)
    (he : x.order = y.order) (hd : f ∣ x.P - y.P)
    (fail : ∀ z : RTree, z.order = r → ¬ Associated f z.U) :
    ∃ s t, Bags f r s t := by
  have hx := order_node x.children
  have hy := order_node y.children
  rw [node_children] at hx hy
  have ne : x.children ≠ y.children := fun e => hne (by simpa using congrArg node e)
  obtain ⟨s,t,h⟩ := reduce hf x.order x.children y.children (by omega) (by omega) ne
    ((residue_eq _ _ _).mpr hd)
  refine ⟨s,t,h,h.D_eq hf,?_⟩
  intro z hz hz0
  rw [hf.toK_zero, U, cut_complete (cut_P z hz.le) hz.le] at hz0
  exact fail z hz (hf.irr.associated_of_dvd (U_irreducible z) hz0)

end StanleyM3.HFT
end

end
