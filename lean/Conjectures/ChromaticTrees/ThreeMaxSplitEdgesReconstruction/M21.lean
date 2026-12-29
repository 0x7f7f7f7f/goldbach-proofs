import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M02
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M03
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M19
import Mathlib.Data.Finsupp.Weight

noncomputable section

-- === StanleyM3.HighCol.Ray ===
section
/-! A one-variable section of the two free marks. For a scalar z set
p_a = -(1+εz)u, p_(a-k) = zu, p_k = 1 and all other labels to zero
after assigning costs. The two-variable bookkeeping becomes a bound on
the powers of u in the coefficient at each t-degree. -/
namespace StanleyM3.HighCol
open Polynomial RTree
open M3 (Free Book)
variable {a k i j n m w ε η s c : ℕ} {d : ℕ → ℕ} {Z : ℚ} {F : R}
variable {l h u v : Multiset RTree}

def ray (a k ε : ℕ) (Z : ℚ) : R →ₐ[ℚ] ℚ[X] :=
  MvPolynomial.aeval fun i =>
    if i = a then C (-(1+ε*Z))*X
    else if i = a-k then C Z * X
    else if i = k then 1 else 0

def beam (a k ε : ℕ) (d : ℕ → ℕ) (Z : ℚ) : R →+* ℚ[X][X] :=
  (mapRingHom (ray a k ε Z).toRingHom).comp (M3.cost d).toRingHom

theorem beam_coeff (F : R) (i : ℕ) :
    (beam a k ε d Z F).coeff i = ray a k ε Z (M3.part d i F) := coeff_map ..

theorem ray_p (a k ε : ℕ) (Z : ℚ) (i : ℕ) : ray a k ε Z (p i) =
    if i = a then C (-(1+ε*Z))*X
    else if i = a-k then C Z * X
    else if i = k then 1 else 0 := MvPolynomial.aeval_X ..

theorem ray_a (a k ε : ℕ) (Z : ℚ) :
    ray a k ε Z (p a) = C (-(1+ε*Z))*X := by rw [ray_p, ite_eq_left rfl]

theorem ray_b (hp : 0 < k) (hh : 2*k < a) (ε : ℕ) (Z : ℚ) :
    ray a k ε Z (p (a-k)) = C Z * X := by
  rw [ray_p, ite_eq_right (by omega), ite_eq_left rfl]

theorem ray_k (hh : 2*k < a) (ε : ℕ) (Z : ℚ) :
    ray a k ε Z (p k) = 1 := by
  rw [ray_p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

theorem ray_origin (hp : 0 < k) (hh : 2*k < a) (ε η : ℕ) (Z : ℚ) :
    ray a k ε Z (M3.origin a k η) = 1 + C ((η:ℚ)*Z)*X := by
  rw [M3.origin, map_add, map_one, map_mul, map_natCast, ray_b hp hh, map_mul,
    map_natCast, mul_assoc]

theorem ray_zero (a k ε : ℕ) (Z : ℚ) (F : R) :
    (ray a k ε Z F).coeff 0 = (ray a k ε 0 F).coeff 0 := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [ray]
  | add F G hf hg => rw [map_add, map_add, coeff_add, coeff_add, hf, hg]
  | mul_X F i h =>
    rw [map_mul, map_mul, ray_p, ray_p]
    split_ifs <;> simp [← mul_assoc, h]

/-- A monomial at t-degree n and radial degree j has original weight
between nk + j(a-k) and nk + ja, inclusively. -/
theorem ray_layer (hd : Free a k d) (hk : d k = 1) (ε : ℕ) (Z : ℚ) (F : R)
    (hi : i < n*k + j*(a-k) ∨ n*k + j*a < i) :
    ((beam a k ε d Z (layer F i)).coeff n).coeff j = 0 := by
  have hp := hd.pos
  have hh := hd.half
  induction F using MvPolynomial.induction_on generalizing n i j with
  | C q =>
    cases i with
    | succ i => simp [layer, wt, algebraMap_apply, MvPolynomial.algebraMap_eq]
    | zero =>
      cases n <;> cases j
      · simp at hi
      all_goals simp [beam_coeff, M3.part, layer, wt, M3.cost, ray, algebraMap_apply,
        MvPolynomial.algebraMap_eq, coeff_C]
  | add F G hf hg =>
    rw [Connected.layer_add, map_add, coeff_add, coeff_add, hf hi, hg hi, zero_add]
  | mul_X F r ih =>
    rw [layer_mul_p]
    split
    · next hr =>
      rw [beam_coeff, M3.part, Pairing.cost_mul_p]
      split
      · next hcost =>
        rw [map_mul]
        by_cases ha : r = a
        · subst r
          rw [hd.x, Nat.sub_zero, ray_a, ← mul_assoc]
          cases j with
          | zero => exact coeff_mul_X_zero _
          | succ j =>
            rw [coeff_mul_X, coeff_mul_C]
            rw [Nat.succ_mul, Nat.succ_mul] at hi
            exact mul_eq_zero_of_left ((beam_coeff ..) ▸ ih (i := i-a) (n := n) (j := j)
              (by omega)) _
        by_cases hb : r = a-k
        · subst r
          rw [hd.z, Nat.sub_zero, ray_b hp hh, ← mul_assoc]
          cases j with
          | zero => exact coeff_mul_X_zero _
          | succ j =>
            rw [coeff_mul_X, coeff_mul_C]
            rw [Nat.succ_mul, Nat.succ_mul] at hi
            exact mul_eq_zero_of_left ((beam_coeff ..) ▸ ih (i := i-(a-k)) (n := n) (j := j)
              (by omega)) _
        by_cases he : r = k
        · subst r
          rw [hk] at hcost
          obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
          rw [hk, Nat.succ_sub_one, ray_k hh, mul_one]
          rw [Nat.succ_mul] at hi
          exact (beam_coeff ..) ▸ ih (i := i-k) (n := n) (j := j) (by omega)
        rw [ray_p, ite_eq_right ha, ite_eq_right hb, ite_eq_right he, mul_zero, coeff_zero]
      rw [map_zero, coeff_zero]
    simp


theorem ray_lower (hd : Free a k d) (hk : d k = 1) (ε : ℕ) (Z : ℚ)
    (hF : M3.Agree i F 0) (hj : n*k+j*a < i) :
    ((beam a k ε d Z F).coeff n).coeff j = 0 := by
  rw [StanleyM3.expand (Nat.lt_succ_self (wt F).natDegree), map_sum,
    finsetSum_coeff, finsetSum_coeff]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases ht : t < i
  · rw [M3.layers_agree hF ht, map_zero, coeff_zero, coeff_zero]
  exact ray_layer hd hk ε Z _ (Or.inr (by omega))

theorem ray_upper (hd : Free a k d) (hk : d k = 1) (ε : ℕ) (Z : ℚ)
    (hF : (wt F).natDegree ≤ i) (hj : i < n*k+j*(a-k)) :
    ((beam a k ε d Z F).coeff n).coeff j = 0 := by
  rw [StanleyM3.expand (Nat.lt_succ_self (wt F).natDegree), map_sum,
    finsetSum_coeff, finsetSum_coeff]
  refine Finset.sum_eq_zero fun t ht => ?_
  have := Finset.mem_range.mp ht
  exact ray_layer hd hk ε Z _ (Or.inl (by omega))

theorem ray_degree (hd : Free a k d) (hk : d k = 1) (ε : ℕ) (Z : ℚ)
    (hF : (wt F).natDegree ≤ a) (n : ℕ) :
    ((beam a k ε d Z F).coeff n).natDegree ≤ 1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  have hh := hd.half
  have := Nat.mul_le_mul_right (a-k) (show 2 ≤ j by omega)
  exact ray_upper hd hk ε Z hF (by omega)

theorem ray_tail (hd : Free a k d) (hk : d k = 1) (ε : ℕ) (Z : ℚ)
    (hF : (wt F).natDegree ≤ a) (hn : 1 < n) :
    ((beam a k ε d Z F).coeff n).coeff 1 = 0 := by
  have hh := hd.half
  have hp := hd.pos
  have := Nat.mul_le_mul_right k (show 2 ≤ n by omega)
  exact ray_upper hd hk ε Z hF (by rw [one_mul]; omega)

end StanleyM3.HighCol
end

-- === StanleyM3.HighCol.RayFactors ===
section
/-! Explicit first two cost coefficients along the radial substitution
and the top radial coefficient of a product of branch polynomials. -/
namespace StanleyM3.HighCol
open Polynomial RTree StanleyM3.Path
open M3 (Free Book)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)

variable {a k i j n m w ε η s c : ℕ} {d : ℕ → ℕ} {Z : ℚ} {F : R}
variable {l h u v : Multiset RTree} {x : RTree}

theorem ray_one_deriv (hd : Free a k d) (hk : d k = 1) (ε : ℕ) (Z : ℚ) (F : R) :
    ray a k ε Z (M3.part d 1 F) = ray a k ε Z (pderiv k (M3.part d 1 F)) := by
  have hh := hd.half
  induction F using MvPolynomial.induction_on with
  | C c => simp [M3.part, M3.cost, algebraMap_apply, MvPolynomial.algebraMap_eq]
  | add F G hf hg =>
    have he : M3.part d 1 (F+G) = M3.part d 1 F + M3.part d 1 G := by simp [M3.part]
    rw [he, map_add, map_add, map_add, hf, hg]
  | mul_X F i ih =>
    rw [M3.part, Pairing.cost_mul_p]
    split
    · next hi =>
      rw [pderiv_mul, map_add, map_mul, map_mul, map_mul]
      by_cases hki : i = k
      · subst i
        rw [hk, Nat.sub_self, Pairing.cost_partial, hk, ite_eq_right (by decide), pderiv_X_self,
          ray_k hh, map_zero (ray a k ε Z), mul_one, zero_mul, zero_add, map_one, mul_one]
      rw [pderiv_X_of_ne hki, map_zero, mul_zero, add_zero]
      by_cases hfree : i = a ∨ i = a-k
      · have he : d i = 0 := hfree.elim (fun h => h ▸ hd.x) (fun h => h ▸ hd.z)
        rw [he, Nat.sub_zero]
        exact congrArg (· * _) ih
      rw [ray_p, ite_eq_right (not_or.mp hfree).1, ite_eq_right (not_or.mp hfree).2,
        ite_eq_right hki, mul_zero, mul_zero]
    simp

theorem beam_zero (hd : Free a k d) (hx : x.order = a) (hn : number x (a-k) = ε) (Z : ℚ) :
    (beam a k ε d Z x.Q).coeff 0 = 1-X := by
  have e : x.Q = p a + M3.tailQ x := by rw [M3.tailQ, hx, add_comm, sub_add_cancel]
  rw [beam_coeff, e, show M3.part d 0 (p a + M3.tailQ x) =
    p a + M3.part d 0 (M3.tailQ x) by
      rw [M3.part, map_add, coeff_add, M3.cost_p, hd.x, pow_zero, mul_one, coeff_C_zero]; rfl,
    hd.tail hx, hn, map_add, ray_a, ray_origin hd.pos hd.half, map_neg, map_add, map_one]
  ring

theorem beam_one (hd : Free a k d) (hk : d k = 1) (hx : x.order = a)
    (hn : number x (a-k) = ε) (Z : ℚ) :
    (beam a k ε d Z x.Q).coeff 1 =
      C (label k x : ℚ) + C (((label k x : ℚ) + ε) * Z)*X := by
  have e : x.Q = p a + M3.tailQ x := by rw [M3.tailQ, hx, add_comm, sub_add_cancel]
  rw [beam_coeff, e, show M3.part d 1 (p a + M3.tailQ x) = M3.part d 1 (M3.tailQ x) by
    simp [M3.part, M3.cost_p, hd.x], ray_one_deriv hd hk]
  change ray a k ε Z (pderiv k ((scaled (M3.cost d) x).coeff 1)) = _
  rw [marked_k hd hk hx, hn, map_add, map_natCast, map_mul, map_add, map_natCast, map_natCast,
    ray_b hd.pos hd.half, map_mul, map_add, map_natCast, map_natCast, mul_assoc]
  rfl

theorem beam_forest_degree (hd : Free a k d) (hk : d k = 1)
    (ha : ∀ x ∈ l, x.order = a) (ε : ℕ) (Z : ℚ) (n : ℕ) :
    ((beam a k ε d Z (forest l)).coeff n).natDegree ≤ l.card := by
  induction l using Multiset.induction_on generalizing n with
  | empty =>
    rw [forest_zero, map_one, coeff_one]
    split <;> simp
  | @cons x l ih =>
    rw [forest_cons, map_mul, coeff_mul, Multiset.card_cons, add_comm]
    refine natDegree_sum_le_of_forall_le _ _ fun b _ => natDegree_mul_le_of_le ?_ ?_
    · exact ray_degree hd hk ε Z ((bounds x).1.trans_eq (ha x (Multiset.mem_cons_self ..))) _
    exact ih (fun y hy => ha _ (Multiset.mem_cons_of_mem hy)) _

theorem beam_forest_edge (hd : Free a k d) (hk : d k = 1)
    (ha : ∀ x ∈ l, x.order = a) (hc : ∀ x ∈ l, number x (a-k) = ε)
    (Z : ℚ) (hn : l.card ≤ n) :
    ((beam a k ε d Z (forest l)).coeff n).coeff l.card =
      if n = l.card then (l.map fun x => ((label k x : ℚ) + ε) * Z).prod else 0 := by
  induction l using Multiset.induction_on generalizing n with
  | empty =>
    rw [forest_zero, map_one, coeff_one, Multiset.card_zero, Multiset.map_zero, Multiset.prod_zero]
    split <;> simp
  | @cons x l ih =>
    have hx := ha x (Multiset.mem_cons_self ..)
    have hx' := hc x (Multiset.mem_cons_self ..)
    have ha' : ∀ y ∈ l, y.order = a := fun y hy => ha _ (Multiset.mem_cons_of_mem hy)
    have hc' : ∀ y ∈ l, number y (a-k) = ε := fun y hy => hc _ (Multiset.mem_cons_of_mem hy)
    rw [Multiset.card_cons] at hn
    rw [forest_cons, map_mul, coeff_mul, finsetSum_coeff, Multiset.card_cons,
      Multiset.map_cons, Multiset.prod_cons]
    have hd' := (bounds x).1.trans_eq hx
    have hs (i j : ℕ) :
        ((beam a k ε d Z x.Q).coeff i *
          (beam a k ε d Z (forest l)).coeff j).coeff (l.card+1) =
        ((beam a k ε d Z x.Q).coeff i).coeff 1 *
          ((beam a k ε d Z (forest l)).coeff j).coeff l.card := by
      rw [add_comm]
      exact coeff_mul_add_eq_of_natDegree_le (ray_degree hd hk ε Z hd' i)
        (beam_forest_degree hd hk ha' ε Z j)
    have hp : (1,n-1) ∈ Finset.antidiagonal n := by rw [Finset.mem_antidiagonal]; dsimp; omega
    rw [Finset.sum_eq_single_of_mem (1,n-1) hp, hs, beam_one hd hk hx hx' Z,
      coeff_add, coeff_C, ite_eq_right (by decide), coeff_mul_X, coeff_C_zero, zero_add,
      ih ha' hc' (by omega)]
    · split_ifs <;> first | omega | rfl | exact mul_zero _
    rintro ⟨i, j⟩ hij hne
    simp only [Finset.mem_antidiagonal, ne_eq, Prod.mk.injEq] at hij hne
    rw [hs]
    by_cases hi : 1 < i
    · rw [ray_tail hd hk ε Z hd' hi, zero_mul]
    rw [ih ha' hc' (by omega), ite_eq_right (by omega), mul_zero]

end StanleyM3.HighCol
end

-- === StanleyM3.HighCol.Trajectory ===
section
/-! Evaluation along u = 1 + βt. At the first surviving cost, changing
β does not change the answer. Applied to a product this recovers the
entire polynomial of its linear labels up to its constant term. -/
namespace StanleyM3.HighCol
open Polynomial RTree StanleyM3.Path
open M3 (Free Book)
variable {a k i j n m w ε η s c : ℕ} {d : ℕ → ℕ} {Z β : ℚ} {F : R}
variable {l h u v : Multiset RTree} {x : RTree}

def travel (β : ℚ) : ℚ[X][X] →+* ℚ[X] := eval₂RingHom (compRingHom (1+C β*X)) X

theorem travel_C (F : ℚ[X]) (β : ℚ) :
    travel β (C F) = F.comp (1+C β*X) := eval₂_C _ _

theorem travel_X (β : ℚ) : travel β X = X := eval₂_X _ _

theorem travel_zero (F : ℚ[X][X]) (β : ℚ) :
    (travel β F).coeff 0 = (F.coeff 0).eval 1 := by
  have e := congrArg (travel β) (X_mul_divX_add F)
  rw [← e, map_add, map_mul, travel_X, travel_C, coeff_add, coeff_X_mul_zero, zero_add,
    coeff_zero_eq_eval_zero, eval_comp]
  simp

theorem travel_linear {F : ℚ[X][X]} (h : F.coeff 0 = 1-X) (β : ℚ) :
    (travel β F).coeff 1 = (F.coeff 1).eval 1 - β := by
  have e := congrArg (travel β) (X_mul_divX_add F)
  rw [← e, map_add, map_mul, travel_X, travel_C, coeff_add, coeff_X_mul, travel_zero,
    coeff_divX, h, sub_comp, one_comp, X_comp, show (1:ℚ[X]) - (1+C β*X) = -(C β*X) by ring,
    coeff_neg, coeff_mul_X, coeff_C_zero, sub_eq_add_neg]

theorem travel_initial {F : ℚ[X][X]} (h : X^n ∣ F) (β : ℚ) :
    (travel β F).coeff n = (F.coeff n).eval 1 := by
  obtain ⟨G, rfl⟩ := h
  rw [map_mul, map_pow, travel_X, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, travel_zero]

theorem beam_dvd (a k ε : ℕ) (Z : ℚ) (h : X^n ∣ M3.cost d F) :
    X^n ∣ beam a k ε d Z F := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [beam_coeff, show M3.part d i F = 0 from X_pow_dvd_iff.mp h i hi, map_zero]

def branchLin (k ε : ℕ) (Z β : ℚ) (x : RTree) : ℚ :=
  (label k x : ℚ) + ((label k x : ℚ)+ε)*Z - β

theorem single_travel (hd : Free a k d) (hk : d k = 1) (hx : x.order = a)
    (hn : number x (a-k) = ε) (Z β : ℚ) :
    X ∣ travel β (beam a k ε d Z x.Q) ∧
    (travel β (beam a k ε d Z x.Q)).coeff 1 = branchLin k ε Z β x := by
  constructor
  · rw [X_dvd_iff, travel_zero, beam_zero hd hx hn]
    simp
  rw [travel_linear (beam_zero hd hx hn Z), beam_one hd hk hx hn Z]
  simp [branchLin]

theorem edge_coeff {F G : ℚ[X]} (hf : X ∣ F) (hg : X^n ∣ G) :
    (F*G).coeff (n+1) = F.coeff 1 * G.coeff n := by
  obtain ⟨F, rfl⟩ := hf
  obtain ⟨G, rfl⟩ := hg
  rw [mul_mul_mul_comm, ← pow_succ', coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    coeff_X_mul, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
  simp [coeff_mul]

theorem travel_forest (hd : Free a k d) (hk : d k = 1)
    (ha : ∀ x ∈ l, x.order = a) (hc : ∀ x ∈ l, number x (a-k) = ε) (Z β : ℚ) :
    X^l.card ∣ travel β (beam a k ε d Z (forest l)) ∧
    (travel β (beam a k ε d Z (forest l))).coeff l.card = (l.map (branchLin k ε Z β)).prod := by
  induction l using Multiset.induction_on with
  | empty => simp
  | @cons x l ih =>
    obtain ⟨hf, he⟩ := single_travel hd hk (ha x (Multiset.mem_cons_self ..))
      (hc x (Multiset.mem_cons_self ..)) Z β
    obtain ⟨hg, hh⟩ := ih (fun y hy => ha _ (Multiset.mem_cons_of_mem hy))
      (fun y hy => hc _ (Multiset.mem_cons_of_mem hy))
    rw [forest_cons, map_mul, map_mul, Multiset.card_cons, pow_succ', Multiset.map_cons,
      Multiset.prod_cons, edge_coeff hf hg, he, hh]
    exact ⟨mul_dvd_mul hf hg, rfl⟩

def sectionPoly (a k ε : ℕ) (d : ℕ → ℕ) (m : ℕ) (l h : Multiset RTree) (Z : ℚ) : ℚ[X] :=
  (beam a k ε d Z (M3.core l h)).coeff m

theorem section_value (q : M3.Pair a m s l h u v)
    (b : Book a m s k l h u v d m ε η) (hk : d k = 1) (Z β : ℚ) :
    (sectionPoly a k ε d m l h Z).eval 1 =
      (l.map (branchLin k ε Z β)).prod - (h.map (branchLin k ε Z β)).prod := by
  have hl := (travel_forest b.free hk q.left
    (fun x hx => b.counts x (Multiset.mem_add.mpr (.inl hx))) Z β).2
  have hr := (travel_forest b.free hk q.right
    (fun x hx => b.counts x (Multiset.mem_add.mpr (.inr hx))) Z β).2
  rw [q.lenL] at hl
  rw [q.lenR] at hr
  rw [sectionPoly, ← travel_initial (beam_dvd a k ε Z b.big) β, M3.core,
    map_sub, map_sub, coeff_sub, hl, hr]

theorem section_degree (q : M3.Pair a m s l h u v)
    (b : Book a m s k l h u v d m ε η) (hk : d k = 1) (Z : ℚ) :
    (sectionPoly a k ε d m l h Z).natDegree ≤ m := by
  rw [sectionPoly, M3.core, map_sub, coeff_sub]
  exact (natDegree_sub_le ..).trans (max_le
    ((beam_forest_degree b.free hk q.left _ _ _).trans_eq q.lenL)
    ((beam_forest_degree b.free hk q.right _ _ _).trans_eq q.lenR))

end StanleyM3.HighCol
end

-- === StanleyM3.HighCol.LabelPoly ===
section
/-! The label polynomials differ by a constant. If all labels lie in
{0,…,m−1}, their common derivative times the product over these m possible
labels is divisible by both polynomials. A nonzero constant difference
would make the polynomials coprime, contradicting the degree bound. -/
namespace StanleyM3.HighCol
open Polynomial RTree StanleyM3.Path
open M3 (Free Book)
variable {a k i j n m w ε η s c : ℕ} {d : ℕ → ℕ} {Z β α : ℚ}
variable {l h u v : Multiset RTree}

def labels (k : ℕ) (l : Multiset RTree) : ℚ[X] :=
  (l.map fun x => X + C (label k x : ℚ)).prod

theorem labels_cons (k : ℕ) (x : RTree) (l : Multiset RTree) :
    labels k (x ::ₘ l) = (X + C (label k x : ℚ)) * labels k l := by simp [labels]

theorem labels_degree (k : ℕ) (l : Multiset RTree) :
    (labels k l).natDegree = l.card ∧ labels k l ≠ 0 := by
  induction l using Multiset.induction_on with
  | empty => simp [labels]
  | cons x l ih =>
    rw [labels_cons, natDegree_mul (X_add_C_ne_zero _) ih.2, natDegree_X_add_C, ih.1,
      Multiset.card_cons, add_comm]
    exact ⟨rfl, mul_ne_zero (X_add_C_ne_zero _) ih.2⟩

theorem labels_eval (k : ℕ) (l : Multiset RTree) (β : ℚ) :
    (labels k l).eval β = (l.map fun x => (label k x : ℚ) + β).prod := by
  induction l using Multiset.induction_on with
  | empty => simp [labels]
  | cons x l ih =>
    rw [labels_cons, eval_mul, eval_add, eval_X, eval_C, add_comm, ih,
      Multiset.map_cons, Multiset.prod_cons]

theorem labels_constant (q : M3.Pair a m s l h u v)
    (b : Book a m s k l h u v d m ε η) (hk : d k = 1) :
    labels k l - labels k h = C ((sectionPoly a k ε d m l h 0).eval 1) := by
  apply Polynomial.funext
  intro β
  rw [eval_sub, eval_C, section_value q b hk 0 (-β), labels_eval, labels_eval]
  rw [show branchLin k ε 0 (-β) = fun x => (label k x : ℚ) + β by
    funext x; simp [branchLin]]

theorem constant_ne (hx : ∃ x, x ∈ l)
    (hd : ∀ x ∈ l, ∀ y ∈ h, label k y ≠ label k x)
    (he : labels k l - labels k h = C α) : α ≠ 0 := by
  intro h0
  obtain ⟨x, hx⟩ := hx
  rw [h0, map_zero, sub_eq_zero] at he
  have hv := congrArg (eval (-(label k x : ℚ))) he
  rw [labels_eval, labels_eval] at hv
  have ht : (h.map fun y => (label k y : ℚ) + -(label k x : ℚ)).prod = 0 := by
    rw [← hv, Multiset.prod_eq_zero_iff]
    exact Multiset.mem_map.mpr ⟨x, hx, add_neg_cancel _⟩
  obtain ⟨y, hy, hxy⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp ht)
  rw [← sub_eq_add_neg, sub_eq_zero] at hxy
  exact hd x hx y hy (Nat.cast_injective hxy)

def cover (m : ℕ) : ℚ[X] := ∏ i ∈ Finset.range m, (X + C (i : ℚ))

theorem cover_degree (m : ℕ) : (cover m).natDegree = m ∧ cover m ≠ 0 := by
  induction m with
  | zero => simp [cover]
  | succ m ih =>
    rw [show cover (m+1) = cover m * (X+C (m : ℚ)) by simp [cover, Finset.prod_range_succ],
      natDegree_mul ih.2 (X_add_C_ne_zero _), ih.1, natDegree_X_add_C]
    exact ⟨rfl, mul_ne_zero ih.2 (X_add_C_ne_zero _)⟩

theorem labels_dvd (hm : ∀ x ∈ l, label k x < m) :
    labels k l ∣ cover m * derivative (labels k l) := by
  induction l using Multiset.induction_on with
  | empty => simp [labels]
  | @cons x l ih =>
    have hx := hm x (Multiset.mem_cons_self ..)
    have hd : X+C (label k x : ℚ) ∣ cover m :=
      Finset.dvd_prod_of_mem (fun i : ℕ => X+C (i : ℚ)) (Finset.mem_range.mpr hx)
    have hs := ih (fun z hz => hm _ (Multiset.mem_cons_of_mem hz))
    rw [labels_cons, derivative_mul, mul_add]
    apply dvd_add
    · rw [← mul_assoc]
      exact mul_dvd_mul (dvd_mul_of_dvd_left hd _) dvd_rfl
    rw [mul_left_comm]
    exact mul_dvd_mul dvd_rfl hs

theorem labels_room (q : M3.Pair a m s l h u v)
    (he : labels k l - labels k h = C α) (hn : α ≠ 0) : m*k < a := by
  by_contra! hmk
  have hb (x : RTree) (hx : x ∈ l+h) : label k x < m := by
    have h₀ := packing x k
    rw [q.maximal _ hx] at h₀
    by_contra! hh
    exact h₀.not_ge (hmk.trans (Nat.mul_le_mul_right k hh))
  have hd : derivative (labels k l) = derivative (labels k h) := by
    have := congrArg derivative he
    rwa [map_sub, derivative_C, sub_eq_zero] at this
  have hc : IsCoprime (labels k l) (labels k h) := by
    refine ⟨C α⁻¹, -C α⁻¹, ?_⟩
    rw [show C α⁻¹ * labels k l + -C α⁻¹ * labels k h = C α⁻¹ * (labels k l-labels k h)
      by ring, he, ← map_mul, inv_mul_cancel₀ hn, map_one]
  have hv := hc.mul_dvd (labels_dvd (fun x hx => hb x (Multiset.mem_add.mpr (.inl hx))))
    (by rw [hd]; exact labels_dvd fun x hx => hb x (Multiset.mem_add.mpr (.inr hx)))
  have hl := labels_degree k l
  have hr := labels_degree k h
  have h₀ : (labels k l).natDegree ≠ 0 := by rw [hl.1, q.lenL]; have := q.three; omega
  have hdeg := natDegree_le_of_dvd hv
    (mul_ne_zero (cover_degree m).2 (derivative_ne_zero.mpr h₀))
  rw [natDegree_mul hl.2 hr.2, natDegree_mul (cover_degree m).2 (derivative_ne_zero.mpr h₀),
    natDegree_derivative, hl.1, hr.1, q.lenL, q.lenR, (cover_degree m).1] at hdeg
  have := q.three
  omega

theorem labels_values (he : labels k l - labels k h = C α) (β : ℚ) :
    (l.map fun x => (label k x : ℚ) + β).prod -
      (h.map fun x => (label k x : ℚ) + β).prod = α := by
  have := congrArg (eval β) he
  rwa [eval_sub, eval_C, labels_eval, labels_eval] at this

theorem labels_scale (q : M3.Pair a m s l h u v) (he : labels k l - labels k h = C α)
    (β Z : ℚ) :
    (l.map fun x => ((label k x : ℚ)+β)*Z).prod -
      (h.map fun x => ((label k x : ℚ)+β)*Z).prod = α*Z^m := by
  rw [Multiset.prod_map_mul, Multiset.prod_map_mul, Multiset.map_const', Multiset.map_const',
    Multiset.prod_replicate, Multiset.prod_replicate, q.lenL, q.lenR, ← sub_mul, labels_values he]

theorem section_eval (q : M3.Pair a m s l h u v)
    (b : Book a m s k l h u v d m ε η) (hk : d k = 1)
    (he : labels k l - labels k h = C α) (Z : ℚ) :
    (sectionPoly a k ε d m l h Z).eval 1 = α * (1+Z)^m := by
  have hf : branchLin k ε Z (ε*Z) = fun x => ((label k x : ℚ)+0)*(1+Z) := by
    funext x
    unfold branchLin
    ring
  rw [section_value q b hk Z (ε*Z), hf, labels_scale q he]

theorem section_top (q : M3.Pair a m s l h u v)
    (b : Book a m s k l h u v d m ε η) (hk : d k = 1)
    (he : labels k l - labels k h = C α) (Z : ℚ) :
    (sectionPoly a k ε d m l h Z).coeff m = α * Z^m := by
  have hl := beam_forest_edge b.free hk q.left
    (fun x hx => b.counts x (Multiset.mem_add.mpr (.inl hx))) Z q.lenL.le
  have hr := beam_forest_edge b.free hk q.right
    (fun x hx => b.counts x (Multiset.mem_add.mpr (.inr hx))) Z q.lenR.le
  rw [q.lenL, ite_eq_left rfl] at hl
  rw [q.lenR, ite_eq_left rfl] at hr
  rw [sectionPoly, M3.core, map_sub, coeff_sub, coeff_sub, hl, hr, labels_scale q he]

end StanleyM3.HighCol
end

-- === StanleyM3.HighCol.Radial ===
section
/-! At z = −1 the translated branch factors vanish through first order.
Taking the derivative along the ray leaves m−1 such factors, so the
derivative of the cost-m section vanishes at u = 1. -/
namespace StanleyM3.HighCol
open Polynomial RTree StanleyM3.Path
open M3 (Free Book)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
variable {a k i j n m w ε η s c : ℕ} {d : ℕ → ℕ} {Z β α : ℚ}
variable {l h u v : Multiset RTree} {x : RTree}

def radial (a k ε : ℕ) (Z : ℚ) (F : R) : R :=
  MvPolynomial.C (-(1+ε*Z)) * pderiv a F + MvPolynomial.C Z * pderiv (a-k) F

theorem radial_add (a k ε : ℕ) (Z : ℚ) (F G : R) :
    radial a k ε Z (F+G) = radial a k ε Z F + radial a k ε Z G := by
  simp only [radial, map_add]
  ring

theorem radial_sub (a k ε : ℕ) (Z : ℚ) (F G : R) :
    radial a k ε Z (F-G) = radial a k ε Z F - radial a k ε Z G := by
  simp only [radial, map_sub]
  ring

theorem radial_mul (a k ε : ℕ) (Z : ℚ) (F G : R) :
    radial a k ε Z (F*G) = radial a k ε Z F * G + F * radial a k ε Z G := by
  simp only [radial, pderiv_mul]
  ring

theorem ray_C (a k ε : ℕ) (Z q : ℚ) : ray a k ε Z (MvPolynomial.C q) = C q := by
  simp [ray]

theorem radial_p (hp : 0 < k) (hh : 2*k < a) (ε : ℕ) (Z : ℚ) (i : ℕ) :
    derivative (ray a k ε Z (p i)) = ray a k ε Z (radial a k ε Z (p i)) := by
  rw [radial, map_add, map_mul, map_mul, ray_C, ray_C]
  by_cases hi : i = a
  · subst i
    rw [ray_a, p, pderiv_X_self, pderiv_X_of_ne (by omega), map_one, map_zero,
      derivative_mul, derivative_C, derivative_X, zero_mul, zero_add, mul_zero, add_zero]
  by_cases hi' : i = a-k
  · subst i
    rw [ray_b hp hh, p, pderiv_X_self, pderiv_X_of_ne (by omega), map_one, map_zero,
      derivative_mul, derivative_C, derivative_X, zero_mul, zero_add, mul_zero, zero_add]
  rw [ray_p, ite_eq_right hi, ite_eq_right hi', p, pderiv_X_of_ne hi, pderiv_X_of_ne hi']
  split <;> simp

theorem derivative_ray (hp : 0 < k) (hh : 2*k < a) (ε : ℕ) (Z : ℚ) (F : R) :
    derivative (ray a k ε Z F) = ray a k ε Z (radial a k ε Z F) := by
  induction F using MvPolynomial.induction_on with
  | C q => simp [radial]
  | add F G hf hg => rw [radial_add, map_add, map_add, map_add, hf, hg]
  | mul_X F i ih =>
    rw [radial_mul, map_mul, derivative_mul, ih, radial_p hp hh, map_add, map_mul, map_mul]

theorem radial_part (hd : Free a k d) (ε : ℕ) (Z : ℚ) (F : R) (n : ℕ) :
    radial a k ε Z (M3.part d n F) = M3.part d n (radial a k ε Z F) := by
  have hc (q : ℚ) : M3.cost d (MvPolynomial.C q) = C (MvPolynomial.C q) := by
    simp [M3.cost, algebraMap_apply, MvPolynomial.algebraMap_eq]
  simp only [radial, M3.part, Pairing.cost_partial, hd.x, hd.z, Nat.zero_le, ↓reduceIte,
    Nat.sub_zero, map_add, map_mul, hc, coeff_add, coeff_C_mul]

theorem radial_beam (hd : Free a k d) (ε : ℕ) (Z : ℚ) (F : R) (n : ℕ) :
    (beam a k ε d Z (radial a k ε Z F)).coeff n = derivative ((beam a k ε d Z F).coeff n) := by
  rw [beam_coeff, beam_coeff, derivative_ray hd.pos hd.half, radial_part hd]

theorem branch_double (hd : Free a k d) (hk : d k = 1) (hx : x.order = a)
    (hn : number x (a-k) = ε) :
    X^2 ∣ travel (-(ε : ℚ)) (beam a k ε d (-1) x.Q) := by
  obtain ⟨h1, h2⟩ := single_travel hd hk hx hn (-1) (-(ε : ℚ))
  apply X_pow_dvd_iff.mpr
  intro j hj
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · exact X_dvd_iff.mp h1
  rw [h2, branchLin]
  ring

theorem forest_double (hd : Free a k d) (hk : d k = 1)
    (ha : ∀ x ∈ l, x.order = a) (hc : ∀ x ∈ l, number x (a-k) = ε) :
    X^(2*l.card) ∣ travel (-(ε : ℚ)) (beam a k ε d (-1) (forest l)) ∧
    X^(2*(l.card-1)) ∣ travel (-(ε : ℚ))
      (beam a k ε d (-1) (radial a k ε (-1) (forest l))) := by
  induction l using Multiset.induction_on with
  | empty => simp
  | @cons x l ih =>
    obtain ⟨hl, hr⟩ := ih (fun y hy => ha y (Multiset.mem_cons_of_mem hy))
      (fun y hy => hc y (Multiset.mem_cons_of_mem hy))
    have hx := branch_double hd hk (ha x (Multiset.mem_cons_self ..)) (hc x (Multiset.mem_cons_self ..))
    rw [forest_cons, Multiset.card_cons, Nat.add_sub_cancel, Nat.mul_succ, pow_add, map_mul, map_mul,
      radial_mul, map_add, map_add, map_mul, map_mul, map_mul, map_mul]
    refine ⟨by rw [mul_comm (X^_ : ℚ[X])]; exact mul_dvd_mul hx hl,
      dvd_add (dvd_mul_of_dvd_right hl _) ?_⟩
    apply dvd_trans (pow_dvd_pow X (show 2*l.card ≤ 2 + 2*(l.card-1) by omega))
    rw [pow_add]
    exact mul_dvd_mul hx hr

theorem section_derivative (q : M3.Pair a m s l h u v)
    (b : Book a m s k l h u v d m ε η) (hk : d k = 1) :
    (derivative (sectionPoly a k ε d m l h (-1))).eval 1 = 0 := by
  have hl := (forest_double b.free hk q.left
    (fun x hx => b.counts x (Multiset.mem_add.mpr (.inl hx)))).2
  have hr := (forest_double b.free hk q.right
    (fun x hx => b.counts x (Multiset.mem_add.mpr (.inr hx)))).2
  rw [q.lenL] at hl
  rw [q.lenR] at hr
  have he : X^m ∣ beam a k ε d (-1) (radial a k ε (-1) (M3.core l h)) := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [radial_beam b.free, X_pow_dvd_iff.mp (beam_dvd a k ε (-1) b.big) i hi, map_zero]
  rw [sectionPoly, ← radial_beam b.free, ← travel_initial he (-(ε:ℚ)),
    M3.core, radial_sub, map_sub, map_sub]
  exact X_pow_dvd_iff.mp (dvd_sub hl hr) m (by have := q.three; omega)

end StanleyM3.HighCol
end

-- === StanleyM3.HighCol.RayInterval ===
section
/-! Original weights impose a lower bound on radial degree. The smaller
product contributes at most a scalar, independent of the chosen ray. -/
namespace StanleyM3.HighCol
open Polynomial RTree
open M3 (Free Book)
variable {a k i j n m w ε η s c : ℕ} {d : ℕ → ℕ} {Z β α : ℚ}
variable {l h u v : Multiset RTree}

def minorValue (a k ε : ℕ) (d : ℕ → ℕ) (m : ℕ) (u v : Multiset RTree) : ℚ :=
  ((beam a k ε d 0 (M3.minor u v)).coeff m).coeff 0

theorem minor_scalar (q : M3.Comparison a m s c l h u v)
    (b : Book a m s k l h u v d m ε η) (hk : d k = 1) (Z : ℚ) :
    (beam a k ε d Z (M3.minor u v)).coeff m = C (minorValue a k ε d m u v) := by
  have hp := b.free.pos
  have hh := b.free.half
  have hm := q.three
  have hs := q.small_lt.trans q.smaller
  ext j
  by_cases hj : j = 0
  · subst j
    rw [coeff_C_zero, minorValue, beam_coeff, beam_coeff, ray_zero]
  rw [coeff_C, ite_eq_right hj]
  have h₁ := Nat.mul_le_mul_right k (show 1 ≤ m by omega)
  have h₂ := Nat.mul_le_mul_right (a-k) (Nat.pos_of_ne_zero hj)
  exact ray_upper b.free hk ε Z q.minor_high (by omega)

theorem minor_vanish (q : M3.Pair a m s l h u v)
    (b : Book a m s k l h u v d m ε η) (hk : d k = 1) (hs : s < m*k) :
    minorValue a k ε d m u v = 0 :=
  ray_upper b.free hk ε 0 q.minor_high (by omega)

theorem focus_section (q : M3.Comparison a m s c l h u v)
    (b : Book a m s k l h u v d m ε η) (hk : d k = 1) (Z : ℚ) :
    (beam a k ε d Z (M3.focus l h u v)).coeff m =
      (1 + C ((η:ℚ)*Z)*X)*sectionPoly a k ε d m l h Z +
      C (minorValue a k ε d m u v)*(1-X)^m := by
  have hm := minor_scalar q b hk Z
  rw [beam_coeff] at hm
  rw [beam_coeff, b.equation, map_add, map_mul, map_mul, map_pow, map_add,
    hm, ray_a, ray_origin b.free.pos b.free.half, ray_origin b.free.pos b.free.half, sectionPoly,
    beam_coeff, map_neg, map_add, map_one]
  ring

theorem focus_low (q : M3.Pair a m s l h u v)
    (b : Book a m s k l h u v d m ε η) (hk : d k = 1) (hs : m*k ≤ s) (Z : ℚ) :
    X^m ∣ (beam a k ε d Z (M3.focus l h u v)).coeff m := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  have := Nat.mul_le_mul_right a (Nat.le_sub_one_of_lt hj)
  exact ray_lower b.free hk ε Z q.focus_low (by omega)

theorem focus_high (q : M3.Pair a m s l h u v)
    (b : Book a m s k l h u v d m ε η) (hk : d k = 1) (ha : m*k < a) (Z : ℚ) :
    X^(m-1) ∣ (beam a k ε d Z (M3.focus l h u v)).coeff m := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  have h := Nat.mul_le_mul_right a (Nat.succ_le_of_lt hj)
  rw [Nat.succ_mul] at h
  exact ray_lower b.free hk ε Z q.focus_low (by omega)

theorem strip_linear (c : ℚ) {F : ℚ[X]} (h : X^n ∣ (1+C c*X)*F) : X^n ∣ F := by
  have he : IsCoprime (X : ℚ[X]) (1+C c*X) := ⟨-C c, 1, by ring⟩
  exact he.pow_left.dvd_of_dvd_mul_left h

theorem section_high (q : M3.Comparison a m s c l h u v)
    (b : Book a m s k l h u v d m ε η) (hk : d k = 1)
    (ha : m*k < a) (hs : s < m*k) (Z : ℚ) :
    X^(m-1) ∣ sectionPoly a k ε d m l h Z := by
  have he := focus_high q.toPair b hk ha Z
  rw [focus_section q b hk, minor_vanish q.toPair b hk hs, map_zero, zero_mul, add_zero] at he
  exact strip_linear _ he

end StanleyM3.HighCol
end

-- === StanleyM3.HighCol.Shared ===
section
/-! Exclusion of disjoint least labels. In the low-weight case compare
the rays at 0 and 1, or remove the extra linear factor at −1. In the
high-weight case the two allowed radial degrees cannot have a double
zero at the nonzero point u = 1. -/
namespace StanleyM3.HighCol
open Polynomial RTree
open M3 (Free Book)
variable {a k i j n m w ε η s c : ℕ} {d : ℕ → ℕ} {Z β α : ℚ}
variable {l h u v : Multiset RTree}

theorem mono_value {F : ℚ[X]} (hf : X^m ∣ F) (hd : F.natDegree ≤ m) :
    F.eval 1 = F.coeff m := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.sum_eq_single_of_mem m
    (Finset.mem_range.mpr (Nat.lt_succ_self _)), one_pow, mul_one]
  intro j hj hn
  have := Finset.mem_range.mp hj
  rw [X_pow_dvd_iff.mp hf _ (by omega), zero_mul]

theorem no_double_root {F : ℚ[X]} (hf : X^(m-1) ∣ F) (hd : F.natDegree ≤ m)
    (he : F.eval 1 = 0) (ht : (derivative F).eval 1 = 0) : F = 0 := by
  obtain ⟨G, rfl⟩ := hf
  by_cases hg : G = 0
  · rw [hg, mul_zero]
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hg, natDegree_X_pow] at hd
  rw [eval_mul, eval_pow, eval_X, one_pow, one_mul] at he
  rw [derivative_mul, eval_add, eval_mul, he, mul_zero, zero_add, eval_mul, eval_pow, eval_X,
    one_pow, one_mul] at ht
  have hz : (derivative G).natDegree = 0 := by rw [natDegree_derivative]; omega
  rw [eq_C_of_natDegree_eq_zero hz, eval_C] at ht
  have h0 : derivative G = 0 := by rw [eq_C_of_natDegree_eq_zero hz, ht, map_zero]
  rw [eq_C_of_derivative_eq_zero h0, eval_C] at he
  rw [eq_C_of_derivative_eq_zero h0, he, map_zero, mul_zero]

theorem low_absent (q : M3.Comparison a m s c l h u v)
    (b : Book a m s k l h u v d m ε 0) (hk : d k = 1) (hs : m*k ≤ s)
    (he : labels k l - labels k h = C α) (hn : α ≠ 0) : False := by
  have hv := dvd_sub (focus_low q.toPair b hk hs 1) (focus_low q.toPair b hk hs 0)
  rw [focus_section q b hk, focus_section q b hk, add_sub_add_right_eq_sub] at hv
  simp only [Nat.cast_zero, zero_mul, map_zero, add_zero, one_mul] at hv
  have hd := (natDegree_sub_le ..).trans (max_le
    (section_degree q.toPair b hk 1) (section_degree q.toPair b hk 0))
  have hh := mono_value hv hd
  have hm := q.three
  rw [eval_sub, section_eval q.toPair b hk he, section_eval q.toPair b hk he,
    coeff_sub, section_top q.toPair b hk he, section_top q.toPair b hk he,
    zero_pow (show m ≠ 0 by omega), add_zero, one_pow, mul_one, mul_zero, sub_zero,
    one_add_one_eq_two, sub_eq_iff_eq_add, ← mul_two] at hh
  have hpow : (2:ℚ)^1 < 2^m := pow_lt_pow_right₀ (by decide) (by omega)
  rw [pow_one] at hpow
  exact hpow.ne' (mul_left_cancel₀ hn hh)

theorem low_present (q : M3.Comparison a m s c l h u v)
    (b : Book a m s k l h u v d m ε 1) (hk : d k = 1) (hs : m*k ≤ s)
    (he : labels k l - labels k h = C α) (hn : α ≠ 0) : False := by
  let D := C (minorValue a k ε d m u v)
  let T := sectionPoly a k ε d m l h (-1)
  have hm := q.three
  have hv := focus_low q.toPair b hk hs (-1)
  rw [focus_section q b hk] at hv
  have hpow : (1-X : ℚ[X])^m = (1-X)*(1-X)^(m-1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hx : 1 + C (((1:ℕ):ℚ)*(-1))*X = (1-X : ℚ[X]) := by simp [sub_eq_add_neg]
  have hlow : X^m ∣ T + D * (1-X)^(m-1) := by
    apply strip_linear (((1:ℕ):ℚ)*(-1))
    rw [hx, mul_add, mul_left_comm _ D, ← hpow]
    rwa [hx] at hv
  have hdeg : (D*(1-X)^(m-1)).natDegree < m := by
    have hb : (1-X : ℚ[X]).natDegree ≤ 1 := (natDegree_sub_le ..).trans (max_le (by simp) (by simp))
    apply natDegree_mul_le.trans_lt
    have hh := natDegree_pow_le (p := (1-X:ℚ[X])) (n := m-1)
    have hi := Nat.mul_le_mul_left (m-1) hb
    rw [show D.natDegree = 0 from natDegree_C _]
    omega
  have hh := mono_value hlow ((natDegree_add_le ..).trans
    (max_le (section_degree q.toPair b hk (-1)) hdeg.le))
  rw [eval_add, eval_mul, eval_pow, eval_sub, eval_one, eval_X, sub_self,
    zero_pow (show m-1 ≠ 0 by omega), mul_zero, add_zero, coeff_add,
    coeff_eq_zero_of_natDegree_lt hdeg, add_zero] at hh
  unfold T at hh
  rw [section_eval q.toPair b hk he, section_top q.toPair b hk he, add_neg_cancel, zero_pow (show m ≠ 0 by omega), mul_zero] at hh
  exact mul_ne_zero hn (pow_ne_zero m (neg_ne_zero.mpr one_ne_zero)) hh.symm

theorem large_weight (q : M3.Comparison a m s c l h u v)
    (b : Book a m s k l h u v d m ε η) (hk : d k = 1) (hs : s < m*k)
    (he : labels k l - labels k h = C α) (hn : α ≠ 0) : False := by
  have ha := labels_room q.toPair he hn
  have ht := section_eval q.toPair b hk he (-1)
  rw [add_neg_cancel, zero_pow (show m ≠ 0 by have := q.three; omega), mul_zero] at ht
  have hz := no_double_root (section_high q b hk ha hs (-1)) (section_degree q.toPair b hk (-1))
    ht (section_derivative q.toPair b hk)
  have hh := section_top q.toPair b hk he (-1)
  rw [hz, coeff_zero] at hh
  exact mul_ne_zero hn (pow_ne_zero m (neg_ne_zero.mpr one_ne_zero)) hh.symm

theorem shared_label (q : M3.Comparison a m s c l h u v) (hmin : Least a k (l+h))
    (b : Book a m s k l h u v (labelCost a k) w ε η) :
    ∃ x ∈ l, ∃ y ∈ h, label k x = label k y := by
  by_contra! hn0
  have hd : ∀ x ∈ l, ∀ y ∈ h, label k y ≠ label k x := fun x hx y hy => Ne.symm (hn0 x hx y hy)
  have hw := disjoint_weight q.toPair hmin b hd
  subst w
  have hk := label_at hmin.pos hmin.half
  have he := labels_constant q.toPair b hk
  have hn := constant_ne q.exists_left hd he
  rcases le_or_gt (m*k) s with hs | hs
  · have := b.eta
    rcases (show η=0 ∨ η=1 by omega) with rfl | rfl
    · exact low_absent q b hk hs he hn
    exact low_present q b hk hs he hn
  exact large_weight q b hk hs he hn

end StanleyM3.HighCol
end

-- === StanleyM3.HighCol.CountPair ===
section
/-! Entry points for the matched counts lemma and the reduction from a
varying single-edge table to the least and greatest varying indices. -/
namespace StanleyM3.HighCol
open RTree StanleyM3.Path
open M3 (Comparison Common)
open scoped Classical

variable {a m s c k r j : ℕ} {l h u v t : Multiset RTree}

/-- Lemma (countpair). The paired arrays retain both input multisets.
The ratio law holds for every coordinate, including constant columns. -/
theorem countpair (q : Comparison a m s c l h u v) (hmin : Least a k (l+h)) :
    ∃ x y : Fin m → RTree, Paired k l h x y := by
  obtain ⟨w, ε, η, b⟩ := q.book (label_free hmin.pos hmin.half) hmin.complement
  exact countpair_of_shared q.toPair hmin b (shared_label q hmin b)

/-- A varying table must have distinct extremal varying positions. -/
structure Endpoints (a k r : ℕ) (t : Multiset RTree) : Prop extends Least a k t where
  distinct : k < r
  last : r < a-k
  varying : ¬ Common t (label r)
  above : ∀ j, r < j → Common t (label j)

theorem varying_pair (hn : ¬Common t (label r)) :
    ∃ x ∈ t, ∃ y ∈ t, number y r < number x r := by
  by_contra! h
  exact hn (fun x hx y hy => le_antisymm (h x hx y hy) (h y hy x hx))

theorem endpoints (q : Comparison a m s c l h u v) (hn : ¬Table (l+h) a) :
    ∃ k r, Endpoints a k r (l+h) := by
  let bad := fun i => ¬Common (l+h) (label i)
  let S := (Finset.Ico 1 a).filter bad
  have hs : S.Nonempty := by
    unfold Table at hn
    push Not at hn
    obtain ⟨j, hj, hj', he⟩ := hn
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj, hj'⟩, he⟩⟩
  let k := S.min' hs
  let r := S.max' hs
  have hk : k ∈ S := S.min'_mem hs
  have hr : r ∈ S := S.max'_mem hs
  obtain ⟨hk', hvk⟩ := Finset.mem_filter.mp hk
  obtain ⟨hr', hvr⟩ := Finset.mem_filter.mp hr
  obtain ⟨hp, hka⟩ := Finset.mem_Ico.mp hk'
  obtain ⟨_, hra⟩ := Finset.mem_Ico.mp hr'
  have out (j : ℕ) (hj : j < k ∨ r < j) : Common (l+h) (label j) := by
    by_cases hz : j = 0
    · subst j
      exact fun x _ y _ => (number_at_zero x).trans (number_at_zero y).symm
    by_cases hv : a ≤ j
    · exact fun x hx y hy =>
        (number_eq_zero ((q.maximal x hx).trans_le hv)).trans
        (number_eq_zero ((q.maximal y hy).trans_le hv)).symm
    by_contra h
    have he : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, h⟩
    exact hj.elim (fun h => h.not_ge (S.min'_le _ he)) (fun h => h.not_ge (S.le_max' _ he))
  obtain ⟨x, hx, y, hy, hxy⟩ := varying_pair hvr
  obtain ⟨i, hi, hi', _⟩ := negative_index ((q.maximal x hx).trans (q.maximal y hy).symm)
    (hra.trans_eq (q.maximal x hx).symm) hxy (fun j hj => out j hj x hx y hy)
  have hlast : r < a-k := by
    by_contra! h0
    exact highcol_impossible q hra (by omega) (show a-r ≤ k by omega)
      (fun j _ hj => out j (.inl hj)) (fun j hj _ => out j (.inr hj)) hvr
  exact ⟨k, r, ⟨⟨hp, by omega, q.maximal, fun j hj => out j (.inl hj),
    out _ (.inr hlast), hvk⟩, by omega, hlast, hvr, fun j hj => out j (.inr hj)⟩⟩

theorem paired_endpoints (q : Comparison a m s c l h u v) (hn : ¬Table (l+h) a) :
    ∃ k r, Endpoints a k r (l+h) ∧ ∃ x y : Fin m → RTree, Paired k l h x y := by
  obtain ⟨k,r,he⟩ := endpoints q hn
  exact ⟨k,r,he,countpair q he.toLeast⟩

end StanleyM3.HighCol
end

-- === StanleyM3.HighCol.BinaryLimit ===
section
/-! A count column taking at most two values is constant. Otherwise an
affine law would inject at least three nodes into two values, or the
squares of all interpolation weights would be equal. -/
namespace StanleyM3.HighCol
open Polynomial RTree StanleyM3.Path
open M3 (Comparison Common)
variable {a m s c k r j : ℕ} {l h u v : Multiset RTree} {x y : Fin m → RTree}

theorem not_two_injective {z : Fin m → ℚ} {A B : ℚ} (hm : 3 ≤ m)
    (h : ∀ i, z i = A ∨ z i = B) : ¬Function.Injective z := by
  intro hi
  let f (i : Fin m) := decide (z i = A)
  have hf : Function.Injective f := by
    intro i j he
    apply hi
    have hh : z i = A ↔ z j = A := by simpa [f] using he
    rcases h i with he | he
    · exact he.trans (hh.mp he).symm
    rcases h j with he' | he'
    · exact (hh.mpr he').trans he'.symm
    exact he.trans he'.symm
  have := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin, Fintype.card_bool] at this
  omega

theorem binary_affine {b u v : Fin m → ℚ} {A B C β γ : ℚ} (hm : 3 ≤ m)
    (hb : Function.Injective b) (hu : ∀ i, u i = A ∨ u i = B) (hv : ∀ i, v i = A ∨ v i = B)
    (he : ∀ i, u i = C + β*b i + γ*Moments.alpha b i ∧
      v i = C + β*b i - γ*Moments.alpha b i) :
    ∀ i, u i = C ∧ v i = C := by
  by_cases hg : γ = 0
  · subst γ
    have ht : β = 0 := by
      by_contra hn
      apply not_two_injective hm hu
      intro i j hij
      rw [(he i).1, (he j).1, zero_mul, zero_mul, add_zero, add_zero, add_right_inj] at hij
      exact hb (mul_left_cancel₀ hn hij)
    intro i
    simp [(he i).1, (he i).2, ht]
  have h₂ : 2*γ ≠ 0 := mul_ne_zero two_ne_zero hg
  have hc (i : Fin m) : u i - v i = 2*γ * Moments.alpha b i := by
    rw [(he i).1, (he i).2]
    ring
  have heq (i : Fin m) :
      (Polynomial.C (((A-B)/(2*γ))^2)).eval (b i) = (Moments.alpha b i)^2 := by
    have hd : u i ≠ v i := sub_ne_zero.mp ((hc i).trans_ne
      (mul_ne_zero h₂ (Moments.alpha_ne hb i)))
    have hratio : Moments.alpha b i = (u i - v i) / (2*γ) := by
      rw [eq_div_iff h₂, mul_comm, hc]
    rw [eval_C, hratio]
    rcases hu i with ha | ha <;> rcases hv i with hb | hb
    · exact (hd (ha.trans hb.symm)).elim
    · rw [ha, hb]
    · rw [ha, hb, ← neg_sub A B, neg_div, neg_sq]
    exact (hd (ha.trans hb.symm)).elim
  exact False.elim ((Moments.quadratic_nonzero hm hb (by simp) heq) (by rw [coeff_C, ite_eq_right (by decide)]))

theorem Listing.exists_left {z : RTree} (p : Listing (label k) l h x y) (hz : z ∈ l) :
    ∃ i, x i = z := by
  rw [← p.left] at hz
  obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hz
  exact ⟨i, hi⟩

theorem Paired.two_values (p : Paired k l h x y) (hm : 3 ≤ m) {A B : ℚ}
    (hh : ∀ z ∈ l+h, (number z j : ℚ) = A ∨ (number z j : ℚ) = B) :
    Common (l+h) (label j) := by
  obtain ⟨C, β, γ, he, _⟩ := p.affine j
  have hs := binary_affine hm p.counts_injective
    (u := counts x j) (v := counts y j)
    (fun i => hh _ (Multiset.mem_add.mpr (.inl (p.mem_left i))))
    (fun i => hh _ (Multiset.mem_add.mpr (.inr (p.mem_right i)))) he
  have hc (z : RTree) (hz : z ∈ l+h) : (label j z : ℚ) = C := by
    rcases Multiset.mem_add.mp hz with hl | hr
    · obtain ⟨i, rfl⟩ := p.exists_left hl
      exact (hs i).1
    obtain ⟨i, rfl⟩ := p.swap.exists_left hr
    exact (hs i).2
  exact fun z hz t ht => Nat.cast_injective ((hc z hz).trans (hc t ht).symm)

theorem Endpoints.half_last (he : Endpoints a k r (l+h)) (q : Comparison a m s c l h u v) :
    2*r < a := by
  by_contra! hn
  obtain ⟨x, y, p⟩ := countpair q he.toLeast
  apply he.varying (p.two_values q.three (A := 0) (B := 1) ?_)
  intro z hz
  have ht := at_most_one ((q.maximal z hz).trans_le hn)
  rcases (show number z r = 0 ∨ number z r = 1 by omega) with h0 | h1
  · exact .inl (by rw [h0, Nat.cast_zero])
  exact .inr (by rw [h1, Nat.cast_one])

end StanleyM3.HighCol
end

-- === StanleyM3.HighCol.Packing ===
section
/-! Packing bounds for the first and last varying columns. In the presence
of the complementary position, every last-column subtree lies in that
unique large subtree. -/
namespace StanleyM3.HighCol
open RTree StanleyM3.Path Centroid
open M3 (Pair Comparison Common)
variable {a m s c k r j b : ℕ} {l h u v : Multiset RTree} {x y : Fin m → RTree}
variable {z : RTree} {A β : ℚ}

theorem single_outer (h : number z b = 1) (j : ℕ) :
    ∃ w ∈ descendants z, w.order = b ∧ nested z b j = number w j := by
  obtain ⟨w, hw, ho⟩ := number_pos.mp (h.symm ▸ Nat.zero_lt_one)
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hw
  have hn : (s.map order).count b = 0 := by
    rw [number, countOrder, hs, Multiset.map_cons, ho, Multiset.count_cons_self] at h
    omega
  have hz : pairsIn s b j = 0 := by
    apply Multiset.sum_eq_zero
    intro n hn'
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hn'
    exact ite_eq_right fun he => Multiset.count_eq_zero.mp hn (Multiset.mem_map.mpr ⟨t, ht, he.symm⟩)
  refine ⟨w, hw, ho, ?_⟩
  rw [nested, hs, pairsIn, Multiset.map_cons, Multiset.sum_cons, ite_eq_left ho.symm]
  exact (congrArg (number w j + ·) hz).trans (add_zero _)

theorem packed_inside (h : number z b = 1) (hr : 0 < r) (hrb : r < b)
    (ha : z.order ≤ b+r) : number z r * r < b := by
  obtain ⟨w, _, ho, he⟩ := single_outer h r
  rw [forced_nesting hr hrb ha, h, one_mul] at he
  rw [he]
  exact (packing w r).trans_eq ho

theorem rank_member (hm : 0 < m) (hi : Function.Injective (counts x j)) :
    ∃ i, m-1 ≤ number (x i) j := by
  by_contra! hh
  let f : Fin m → Fin (m-1) := fun i => ⟨number (x i) j, hh i⟩
  have hf : Function.Injective f :=
    fun i i' he => hi (congrArg Nat.cast (show number (x i) j = number (x i') j from
      congrArg Fin.val he))
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin, Fintype.card_fin] at hc
  omega

theorem Paired.k_bound (p : Paired k l h x y) (q : Pair a m s l h u v) :
    (m-1)*k < a := by
  obtain ⟨i, hi⟩ := rank_member (by have := q.three; omega) p.counts_injective
  exact (Nat.mul_le_mul_right k hi).trans_lt
    ((packing (x i) k).trans_eq (q.left _ (p.mem_left i)))

theorem Paired.r_bound (p : Paired k l h x y) (q : Pair a m s l h u v)
    (hkr : k < r) (hra : r < a-k) (hβ : β ≠ 0)
    (he : ∀ i, counts x r i = A + β * counts x k i) :
    (m-1)*r < a ∧ ((∀ i, number (x i) (a-k) = 1) → (m-1)*r < a-k) := by
  have hi : Function.Injective (counts x r) := by
    intro i j hh
    rw [he i, he j, add_right_inj] at hh
    exact p.counts_injective (mul_left_cancel₀ hβ hh)
  obtain ⟨i, hh⟩ := rank_member (by have := q.three; omega) hi
  have ho := q.left _ (p.mem_left i)
  exact ⟨(Nat.mul_le_mul_right r hh).trans_lt ((packing (x i) r).trans_eq ho),
    fun hn => (Nat.mul_le_mul_right r hh).trans_lt
      (packed_inside (hn i) (by omega) hra (by omega))⟩

theorem Endpoints.affine_bound (e : Endpoints a k r (l+h))
    (p : Paired k l h x y) (q : Pair a m s l h u v)
    (he : ∀ i, counts x r i = A + β * counts x k i ∧ counts y r i = A + β * counts x k i) :
    β ≠ 0 ∧ (m-1)*r < a ∧ ((∀ i, number (x i) (a-k) = 1) → (m-1)*r < a-k) := by
  have hβ : β ≠ 0 := by
    intro hz
    have ha (z) (hz' : z ∈ l+h) : (label r z : ℚ) = A := by
      rcases Multiset.mem_add.mp hz' with hl | hr
      · obtain ⟨i, rfl⟩ := p.exists_left hl
        exact (he i).1.trans (by rw [hz, zero_mul, add_zero])
      obtain ⟨i, rfl⟩ := p.swap.exists_left hr
      exact (he i).2.trans (by rw [hz, zero_mul, add_zero])
    exact e.varying fun z hz w hw => Nat.cast_injective ((ha z hz).trans (ha w hw).symm)
  exact ⟨hβ, p.r_bound q e.distinct e.last hβ (fun i => (he i).1)⟩

end StanleyM3.HighCol
end

-- === StanleyM3.Obstruction.Monomial ===
section
/-! Original weights and assigned costs of actual monomials in the
ambient ring. The two free indices are a and a−k. -/
namespace StanleyM3.Obstruction
open Polynomial Finset
open M3 (cost part cost_p)
open scoped Classical
abbrev Exp := ℕ →₀ ℕ
def orig : Exp →+ ℕ := Finsupp.weight id

variable {w : Window} {ν μ : Exp} {f g : R} {d i j k : ℕ}

theorem cost_monomial (c : ℕ → ℕ) (ν : Exp) (a : ℚ) :
    cost c (MvPolynomial.monomial ν a) =
      C (MvPolynomial.monomial ν a) * X^(Finsupp.weight c ν) := by
  induction ν using Finsupp.induction with
  | zero =>
    rw [← MvPolynomial.C_apply]
    simp [cost,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | single_add i n μ _ _ ih =>
    rw [MvPolynomial.monomial_single_add,map_mul,map_pow,cost_p,ih,
      map_mul,map_pow,map_add,Finsupp.weight_single,smul_eq_mul,mul_pow,
      ← pow_mul,mul_comm n (c i),pow_add]
    ring

theorem part_coeff (c : ℕ → ℕ) (d : ℕ) (f : R) (ν : Exp) :
    (part c d f).coeff ν = if Finsupp.weight c ν = d then f.coeff ν else 0 := by
  unfold part
  induction f using MvPolynomial.induction_on' with
  | monomial μ a =>
    rw [cost_monomial,coeff_C_mul_X_pow]
    by_cases he : μ = ν
    · subst μ; split <;> simp_all [eq_comm]
    simp only [MvPolynomial.coeff_monomial,ite_eq_right he]
    split <;> simp [he]
  | add f g hf hg =>
    rw [map_add,coeff_add]
    simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hf,hg]
    split <;> simp

theorem layer_coeff (f : R) (d : ℕ) (ν : Exp) :
    (layer f d).coeff ν = if orig ν = d then f.coeff ν else 0 :=
  part_coeff id d f ν

theorem coeff_weight_le (hf : (wt f).natDegree ≤ k) (h : f.coeff ν ≠ 0) : orig ν ≤ k := by
  apply le_trans _ hf
  apply le_natDegree_of_ne_zero
  intro he
  have hh := layer_coeff f (orig ν) ν
  rw [layer,he,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,ite_eq_left rfl] at hh
  exact h hh.symm

theorem coeff_weight_ge (hf : M3.Agree k f 0) (h : f.coeff ν ≠ 0) : k ≤ orig ν := by
  by_contra! he
  have hh := layer_coeff f (orig ν) ν
  rw [M3.agree_zero.mp hf _ he,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,ite_eq_left rfl] at hh
  exact h hh.symm

theorem orig_single (i j : ℕ) : orig (Finsupp.single i j) = i*j := by
  rw [orig,Finsupp.weight_single,smul_eq_mul,id_eq,mul_comm]

def clean (w : Window) (ν : Exp) : Prop := ν w.a = 0 ∧ ν (w.a-w.k) = 0
def marked (w : Window) (ν : Exp) (d i : ℕ) : Exp :=
  ν + Finsupp.single w.a (d-i) + Finsupp.single (w.a-w.k) i

def pick (w : Window) (ν : Exp) (f : R) (d i : ℕ) : ℚ :=
  f.coeff (marked w ν d i)

theorem Window.diff (w : Window) : w.a ≠ w.a-w.k := by
  have := w.pos
  have := w.ra
  omega

theorem Window.half (w : Window) : 2*w.k < w.a := by
  have := w.kr
  have := w.ra
  omega

theorem marked_weight (w : Window) (ν : Exp) (hi : i ≤ d) :
    orig (marked w ν d i) + w.k*i = orig ν + w.a*d := by
  rw [marked,map_add,map_add,orig_single,orig_single,Nat.mul_sub,Nat.sub_mul]
  have := Nat.mul_le_mul_left w.a hi
  have := Nat.mul_le_mul_right i (show w.k ≤ w.a by have := w.half; omega)
  omega

theorem marked_cost {c : ℕ → ℕ} (ha : c w.a = 0) (hz : c (w.a-w.k) = 0)
    (ν : Exp) (d i : ℕ) :
    Finsupp.weight c (marked w ν d i) = Finsupp.weight c ν := by
  rw [marked,map_add,map_add,Finsupp.weight_single,Finsupp.weight_single,ha,hz]
  simp

theorem marked_x (hν : clean w ν) (d i : ℕ) : marked w ν d i w.a = d-i := by
  simp [marked,hν.1,w.diff]

theorem marked_z (hν : clean w ν) (d i : ℕ) : marked w ν d i (w.a-w.k) = i := by
  simp [marked,hν.2,w.diff.symm]

theorem pick_zero (w : Window) (ν : Exp) (f : R) : pick w ν f 0 0 = f.coeff ν := by
  simp [pick,marked]

theorem pick_add (w : Window) (ν : Exp) (f g : R) (d i : ℕ) :
    pick w ν (f+g) d i = pick w ν f d i + pick w ν g d i := by
  simp only [pick,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]

theorem pick_sub (w : Window) (ν : Exp) (f g : R) (d i : ℕ) :
    pick w ν (f-g) d i = pick w ν f d i - pick w ν g d i := by
  simp only [pick,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply]

theorem pick_x (w : Window) (ν : Exp) (f : R) (hi : i ≤ d) :
    pick w ν (f * p w.a) (d+1) i = pick w ν f d i := by
  have he : marked w ν (d+1) i = marked w ν d i + Finsupp.single w.a 1 := by
    unfold marked
    rw [show d+1-i=d-i+1 by omega,Finsupp.single_add]
    ac_rfl
  rw [pick,he,MvPolynomial.coeff_mul_X]
  rfl

theorem pick_x_zero (hν : clean w ν) (f : R) (d : ℕ) : pick w ν (f*p w.a) d d = 0 := by
  rw [pick,MvPolynomial.coeff_mul_X',ite_eq_right]
  simp [Finsupp.mem_support_iff,marked_x hν]

theorem pick_z (w : Window) (ν : Exp) (f : R) (d i : ℕ) :
    pick w ν (f * p (w.a-w.k)) (d+1) (i+1) = pick w ν f d i := by
  have he : marked w ν (d+1) (i+1) = marked w ν d i + Finsupp.single (w.a-w.k) 1 := by
    unfold marked
    rw [Nat.add_sub_add_right,Finsupp.single_add,← add_assoc]
  rw [pick,he,MvPolynomial.coeff_mul_X]
  rfl

theorem pick_z_zero (hν : clean w ν) (f : R) (d : ℕ) :
    pick w ν (f * p (w.a-w.k)) d 0 = 0 := by
  rw [pick,MvPolynomial.coeff_mul_X',ite_eq_right]
  simp [Finsupp.mem_support_iff,marked_z hν]

end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.Grid ===
section
/-! Extracting a fixed nonfree monomial and a fixed total degree in x,z
from the original ring. The bivariate result uses X=y=1+z, Y=x. -/
namespace StanleyM3.Obstruction
open Polynomial Finset
open scoped Polynomial.Bivariate
variable {w : Window} {ν : Exp} {d i : ℕ} {f g : R}

def rowPoly (w : Window) (ν : Exp) (f : R) (d : ℕ) : ℚ[X][Y] :=
  ∑ i ∈ range (d+1), C (C (pick w ν f d i)) * Y^(d-i) * C ((X-1)^i)

theorem row_eval (w : Window) (ν : Exp) (f : R) (d : ℕ) :
    (rowPoly w ν f d).eval (x₀ w.ε) = piece w.ε d (pick w ν f d) := by
  simp only [rowPoly,eval_finsetSum,eval_mul,eval_pow,eval_C,eval_X,piece,term]

theorem row_deriv (w : Window) (ν : Exp) (f : R) (d : ℕ) :
    (derivative (rowPoly w ν f d)).eval (x₀ w.ε) = pieceDx w.ε d (pick w ν f d) := by
  simp only [rowPoly,map_sum,eval_finsetSum,pieceDx]
  refine sum_congr rfl fun i _ => ?_
  rw [derivative_mul,derivative_C, mul_zero,add_zero,derivative_C_mul,derivative_pow,
    derivative_X,mul_one,eval_mul,eval_mul,eval_C,eval_mul,eval_C,eval_pow,eval_X,eval_C,
    termDx]
  simp only [mul_assoc]

theorem row_const (w : Window) (ν : Exp) (f : R) :
    rowPoly w ν f 0 = C (C (f.coeff ν)) := by simp [rowPoly,pick_zero]

theorem row_add (w : Window) (ν : Exp) (f g : R) (d : ℕ) :
    rowPoly w ν (f+g) d = rowPoly w ν f d + rowPoly w ν g d := by
  simp only [rowPoly,pick_add,map_add,add_mul,sum_add_distrib]

theorem row_sub (w : Window) (ν : Exp) (f g : R) (d : ℕ) :
    rowPoly w ν (f-g) d = rowPoly w ν f d - rowPoly w ν g d := by
  simp only [rowPoly,pick_sub,map_sub,sub_mul,sum_sub_distrib]

theorem row_zero (h : ∀ i ≤ d, pick w ν f d i = 0) : rowPoly w ν f d = 0 := by
  refine sum_eq_zero fun i hi => ?_
  rw [h i (Nat.le_of_lt_succ (mem_range.mp hi)),map_zero,map_zero,zero_mul,zero_mul]

theorem row_mul_x_zero (hν : clean w ν) (f : R) : rowPoly w ν (f*p w.a) 0 = 0 := by
  apply row_zero
  intro i hi
  rw [Nat.eq_zero_of_le_zero hi,pick_x_zero hν]

theorem row_mul_x (hν : clean w ν) (f : R) (d : ℕ) :
    rowPoly w ν (f*p w.a) (d+1) = rowPoly w ν f d * Y := by
  rw [rowPoly,rowPoly,sum_range_succ,pick_x_zero hν,map_zero,map_zero,zero_mul,zero_mul, add_zero,Finset.sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hh := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [pick_x w ν f hh,show d+1-i=d-i+1 by omega,pow_succ]
  ring

theorem row_mul_z_zero (hν : clean w ν) (f : R) : rowPoly w ν (f*p (w.a-w.k)) 0 = 0 := by
  apply row_zero
  intro i hi
  rw [Nat.eq_zero_of_le_zero hi,pick_z_zero hν]

theorem row_mul_z (hν : clean w ν) (f : R) (d : ℕ) :
    rowPoly w ν (f*p (w.a-w.k)) (d+1) = rowPoly w ν f d * C (X-1) := by
  rw [rowPoly,rowPoly,sum_range_succ',pick_z_zero hν,map_zero,map_zero,zero_mul,zero_mul, add_zero,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [pick_z,Nat.add_sub_add_right,pow_succ,map_mul]
  simp only [mul_assoc]

/-- The constant plus the optional free mark. -/
def factor (w : Window) (ε : Bool) : R :=
  1 + if ε then p (w.a-w.k) else 0

def marker (ε : Bool) : ℚ[X][Y] := if ε then C (X-1) else 0

theorem row_factor_zero (hν : clean w ν) (f : R) (ε : Bool) :
    rowPoly w ν (f*factor w ε) 0 = rowPoly w ν f 0 := by
  cases ε <;> simp [factor,mul_add,row_add,row_mul_z_zero hν]

theorem row_factor (hν : clean w ν) (f : R) (d : ℕ) (ε : Bool) :
    rowPoly w ν (f*factor w ε) (d+1) =
      rowPoly w ν f (d+1) + rowPoly w ν f d * marker ε := by
  cases ε <;> simp [factor,marker,mul_add,row_add,row_mul_z hν]

theorem row_base_zero (hν : clean w ν) (f : R) :
    rowPoly w ν (f*(p w.a + factor w w.ε)) 0 = rowPoly w ν f 0 := by
  rw [mul_add,row_add,row_mul_x_zero hν,row_factor_zero hν,zero_add]

theorem row_base (hν : clean w ν) (f : R) (d : ℕ) :
    rowPoly w ν (f*(p w.a + factor w w.ε)) (d+1) =
      rowPoly w ν f (d+1) + rowPoly w ν f d * (Y + marker w.ε) := by
  rw [mul_add,row_add,row_mul_x hν,row_factor hν]
  ring

end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.Projection ===
section
/-! Exact coefficient transport under a substitution of two variables
by scalars in an extension ring. All other labels stay independent. -/
namespace StanleyM3.Obstruction
open Finset
open scoped Classical
variable {B A : Type} [CommRing B] [CommRing A] [Algebra B A]
variable {a z d i : ℕ} {ν μ : Exp}

def bare (a z : ℕ) (ν : Exp) : Prop := ν a = 0 ∧ ν z = 0

def tag (a z : ℕ) (ν : Exp) (x y : ℕ) : Exp :=
  ν + Finsupp.single a x + Finsupp.single z y

theorem tag_a (haz : a ≠ z) (hν : bare a z ν) (x y : ℕ) :
    tag a z ν x y a = x := by simp [tag,haz,hν.1]

theorem tag_z (haz : a ≠ z) (hν : bare a z ν) (x y : ℕ) :
    tag a z ν x y z = y := by simp [tag,haz.symm,hν.2]

theorem tag_eq (haz : a ≠ z) (hν : bare a z ν) (hμ : bare a z μ) (x y x' y' : ℕ) :
    tag a z ν x y = tag a z μ x' y' ↔ ν = μ ∧ x = x' ∧ y = y' := by
  constructor
  · intro h
    have hx := (tag_a haz hν x y).symm.trans ((congrFun (congrArg DFunLike.coe h) a).trans
      (tag_a haz hμ x' y'))
    have hy := (tag_z haz hν x y).symm.trans ((congrFun (congrArg DFunLike.coe h) z).trans
      (tag_z haz hμ x' y'))
    subst x' y'
    exact ⟨add_right_cancel (add_right_cancel h),rfl,rfl⟩
  rintro ⟨rfl,rfl,rfl⟩
  rfl

theorem tag_decompose (haz : a ≠ z) (ν : Exp) :
    ∃ μ : Exp, bare a z μ ∧ ν = tag a z μ (ν a) (ν z) := by
  refine ⟨(ν.erase a).erase z,⟨by simp [Finsupp.erase_ne haz],by simp⟩,?_⟩
  ext j
  by_cases ha : j = a
  · subst j
    simp [tag,haz,Finsupp.erase_ne]
  by_cases hz : j = z
  · subst j
    simp [tag,haz.symm]
  simp [tag,Finsupp.erase_ne ha,Finsupp.erase_ne hz,ha,hz]

def projectPair (a z : ℕ) (x y : A) :
    MvPolynomial ℕ B →ₐ[B] MvPolynomial ℕ A :=
  MvPolynomial.aeval fun j =>
    if j = a then MvPolynomial.C x else if j = z then MvPolynomial.C y else MvPolynomial.X j

theorem projectPair_X (x y : A) (j : ℕ) :
    projectPair a z x y (MvPolynomial.X j : MvPolynomial ℕ B) =
      if j = a then MvPolynomial.C x else if j = z then MvPolynomial.C y else MvPolynomial.X j :=
  MvPolynomial.aeval_X _ _

theorem projectPair_clean (h : bare a z ν) (x y : A) (c : B) :
    projectPair a z x y (MvPolynomial.monomial ν c) =
      MvPolynomial.monomial ν (algebraMap B A c) := by
  induction ν using Finsupp.induction with
  | zero =>
    rw [← MvPolynomial.C_apply,← MvPolynomial.C_apply]
    simp [projectPair]
  | single_add j n μ _ hn ih =>
    have ha : j ≠ a := by
      rintro rfl
      have := h.1
      simp [hn] at this
    have hz : j ≠ z := by
      rintro rfl
      have := h.2
      simp [hn] at this
    have hμ : bare a z μ := by simpa [bare,ha,hz] using h
    rw [MvPolynomial.monomial_single_add,map_mul,map_pow,projectPair_X,ite_eq_right ha,
      ite_eq_right hz,ih hμ,MvPolynomial.monomial_single_add]

theorem projectPair_tag (haz : a ≠ z) (h : bare a z ν) (x y : A) (c : B) (j k : ℕ) :
    projectPair a z x y (MvPolynomial.monomial (tag a z ν j k) c) =
      MvPolynomial.monomial ν (algebraMap B A c * x^j * y^k) := by
  rw [tag,MvPolynomial.monomial_add_single,MvPolynomial.monomial_add_single,
    map_mul,map_mul,map_pow,map_pow,projectPair_X,projectPair_X,ite_eq_left rfl,
    ite_eq_right haz.symm,ite_eq_left rfl,projectPair_clean h,← map_pow,← map_pow,
    mul_comm _ (MvPolynomial.C (x^j)),MvPolynomial.C_mul_monomial,mul_comm (x^j),
    mul_comm _ (MvPolynomial.C (y^k)),MvPolynomial.C_mul_monomial,mul_comm (y^k)]

/-- Additive facts can be checked on the monomials actually occurring in f. -/
theorem monomial_check {f : MvPolynomial ℕ B} {P : MvPolynomial ℕ B → Prop}
    (hz : P 0) (ha : ∀ f g, P f → P g → P (f+g))
    (hm : ∀ ν ∈ f.support, P (MvPolynomial.monomial ν (f.coeff ν))) : P f := by
  rw [MvPolynomial.as_sum f]
  exact Finset.sum_induction _ _ ha hz hm

def select (a z : ℕ) (x y : A) (ν : Exp) (f : MvPolynomial ℕ B) (d : ℕ) : A :=
  ∑ i ∈ range (d+1), algebraMap B A (f.coeff (tag a z ν (d-i) i)) * x^(d-i) * y^i

theorem select_monomial (haz : a ≠ z) (hν : bare a z ν) (hμ : bare a z μ)
    (x y : A) (c : B) (j k d : ℕ) :
    select a z x y ν (MvPolynomial.monomial (tag a z μ j k) c) d =
    if μ = ν ∧ j+k = d then algebraMap B A c * x^j * y^k else 0 := by
  unfold select
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    rw [Finset.sum_eq_single_of_mem k (mem_range.mpr (by omega)),Nat.add_sub_cancel,
      MvPolynomial.coeff_monomial,ite_eq_left rfl]
    intro i _ hi
    rw [MvPolynomial.coeff_monomial,ite_eq_right (by rw [tag_eq haz hμ hμ]; exact fun h => hi h.2.2.symm),
      map_zero,zero_mul,zero_mul]
  rename_i h
  apply sum_eq_zero
  intro i hi
  rw [MvPolynomial.coeff_monomial,ite_eq_right, map_zero,zero_mul,zero_mul]
  rw [tag_eq haz hμ hν]
  have := mem_range.mp hi
  exact fun he => h ⟨he.1,by omega⟩

theorem select_add (a z : ℕ) (x y : A) (ν : Exp) (f g : MvPolynomial ℕ B) (d : ℕ) :
    select a z x y ν (f+g) d = select a z x y ν f d + select a z x y ν g d := by
  simp only [select,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,map_add,add_mul,sum_add_distrib]

theorem projectPair_coeff (haz : a ≠ z) (hν : bare a z ν)
    (x y : A) (f : MvPolynomial ℕ B) (m : ℕ)
    (hbound : ∀ j k, f.coeff (tag a z ν j k) ≠ 0 → j+k ≤ m) :
    (projectPair a z x y f).coeff ν =
      ∑ d ∈ range (m+1), select a z x y ν f d := by
  apply monomial_check (f := f)
  · simp [select]
  · intro f g hf hg
    simp only [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,select_add,sum_add_distrib,hf,hg]
  intro μ hμ
  obtain ⟨u,hu,he⟩ := tag_decompose haz μ
  have hne := MvPolynomial.mem_support_iff.mp hμ
  generalize hk : μ a = k at he
  generalize hj : μ z = j at he
  rw [he,projectPair_tag haz hu,MvPolynomial.coeff_monomial]
  simp_rw [select_monomial haz hν hu]
  by_cases hn : u = ν
  · subst u
    have hb := hbound k j (by rw [← he]; exact hne)
    simp [Finset.sum_ite_eq,mem_range.mpr (show k+j < m+1 by omega)]
  simp [hn]

theorem projectPair_clean_coeff {x y : A} {f : MvPolynomial ℕ B} (haz : a ≠ z)
    (hf : (projectPair a z x y f).coeff ν ≠ 0) : bare a z ν := by
  by_contra hn
  apply hf
  apply monomial_check (f := f)
  · simp
  · intro f g h₁ h₂
    simp only [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,h₁,h₂,add_zero]
  intro μ _
  obtain ⟨u,hu,he⟩ := tag_decompose haz μ
  have hne : u ≠ ν := by rintro rfl; exact hn hu
  rw [he,projectPair_tag haz hu,MvPolynomial.coeff_monomial,ite_eq_right hne]

theorem projectPair_source {x y : A} {f : MvPolynomial ℕ B} (haz : a ≠ z)
    (hf : (projectPair a z x y f).coeff ν ≠ 0) :
    ∃ j k, f.coeff (tag a z ν j k) ≠ 0 := by
  by_contra! hn
  apply hf
  rw [projectPair_coeff haz (projectPair_clean_coeff haz hf) x y f 0
    (fun j k he => (he (hn j k)).elim)]
  simp [select,hn]

theorem select_zero (x y : A) {f : MvPolynomial ℕ B}
    (h : ∀ i ≤ d, f.coeff (tag a z ν (d-i) i) = 0) : select a z x y ν f d = 0 := by
  refine sum_eq_zero fun i hi => ?_
  rw [h i (Nat.le_of_lt_succ (mem_range.mp hi)),map_zero,zero_mul,zero_mul]

theorem projectPair_homogeneous (haz : a ≠ z) (hν : bare a z ν)
    (x y : A) (f : MvPolynomial ℕ B) (m : ℕ)
    (hbound : ∀ j k, f.coeff (tag a z ν j k) ≠ 0 → j+k = m) :
    (projectPair a z x y f).coeff ν = select a z x y ν f m := by
  rw [projectPair_coeff haz hν x y f m (fun j k h => (hbound j k h).le),
    sum_eq_single_of_mem m (mem_range.mpr (Nat.lt_succ_self m))]
  intro d _ hd
  apply select_zero
  intro i hi
  by_contra hn
  exact hd ((Nat.sub_add_cancel hi).symm.trans (hbound _ _ hn))

end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.ReverseSum ===
section
/-! The omitted smaller-forest term at weights W ≤ s. A reversed
homogeneous sum lets us evaluate the truncation without coefficient
divisions or a rational function substitution. -/
namespace StanleyM3.Obstruction
open Finset Polynomial
open scoped Polynomial.Bivariate

section
variable {A : Type*} [CommRing A]

def rev (f : ℕ → A) (m : ℕ) (u : A) : A :=
  ∑ d ∈ range (m+1), f d * u^(m-d)

theorem rev_one (f : ℕ → A) (m : ℕ) : rev f m 1 = ∑ d ∈ range (m+1), f d := by
  simp [rev]

theorem rev_succ (f : ℕ → A) (m : ℕ) (u : A) :
    rev f (m+1) u = rev f m u * u + f (m+1) := by
  rw [rev,rev,sum_range_succ,Nat.sub_self,pow_zero,mul_one,Finset.sum_mul]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [show m+1-i=m-i+1 by have := mem_range.mp hi; omega,pow_succ,mul_assoc]

theorem rev_top {f : ℕ → A} {m : ℕ} (hf : ∀ d < m, f d = 0) (u : A) :
    rev f m u = f m := by
  rw [rev,sum_eq_single_of_mem m (mem_range.mpr (by omega)),Nat.sub_self,pow_zero,mul_one]
  intro i hi hne
  rw [hf i (by have := mem_range.mp hi; omega),zero_mul]

theorem rev_linear {f g : ℕ → A} {h : A} (hf : g 0 = f 0)
    (hg : ∀ d, g (d+1) = f (d+1) + f d * h) (m : ℕ) (u : A) :
    rev g (m+1) u = rev f m u * (u+h) + f (m+1) := by
  have hh : rev g (m+1) u = rev f (m+1) u + rev f m u * h := by
    rw [rev,rev,rev,sum_range_succ',sum_range_succ' _ (m+1),hf,Finset.sum_mul]
    simp only [hg,add_mul,Nat.add_sub_add_right,sum_add_distrib]
    simp_rw [mul_right_comm (f _) h]
    ring
  rw [hh,rev_succ]
  ring

theorem rev_binomial (a B : A) (m : ℕ) (u : A) :
    rev (fun d => a * B^d * (m.choose d : A)) m u = a * (B+u)^m := by
  rw [rev,add_pow,mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem rev_add (f g : ℕ → A) (m : ℕ) (u : A) :
    rev (fun d => f d + g d) m u = rev f m u + rev g m u := by
  simp only [rev,add_mul,sum_add_distrib]

/-- Evaluate the reversed identity at 1 and at −h. -/
theorem reverse_identity {f g : ℕ → A} {h : A} (hf : g 0 = f 0)
    (hg : ∀ d, g (d+1) = f (d+1) + f d * h) {m : ℕ} {a B : A}
    (hz : ∀ d < m+1, g d + a * B^d * ((m+1).choose d : A) = 0) :
    (1+h) * (∑ d ∈ range (m+1), f d) = a * ((B-h)^(m+1) - (B+1)^(m+1)) := by
  let F := fun d => g d + a * B^d * ((m+1).choose d : A)
  have he : rev F (m+1) 1 = rev F (m+1) (-h) :=
    (rev_top hz _).trans (rev_top hz _).symm
  unfold F at he
  rw [rev_add,rev_add,rev_binomial,rev_binomial,rev_linear hf hg,rev_linear hf hg,
    rev_one,neg_add_cancel,mul_zero,zero_add,← sub_eq_add_neg] at he
  linear_combination he

end

variable {w : Window} {ν : Exp} {D : R} {d i : ℕ}

theorem marked_lower (w : Window) (ν : Exp) (hd : 0 < d) (hi : i ≤ d) :
    orig ν + (w.a-w.k) ≤ orig (marked w ν d i) := by
  have hh := marked_weight w ν hi
  have hf := Nat.mul_le_mul_left w.k hi
  have hk := w.half
  have h₁ : w.a-w.k ≤ (w.a-w.k)*d := Nat.le_mul_of_pos_right _ hd
  rw [Nat.sub_mul] at h₁
  have h₂ := Nat.mul_le_mul_right d (show w.k ≤ w.a by omega)
  omega

theorem minor_pick (hD : (wt D).natDegree ≤ w.s) (hW : w.k ≤ orig ν)
    (hd : 0 < d) (hi : i ≤ d) : pick w ν D d i = 0 := by
  by_contra hne
  have he := coeff_weight_le hD (show D.coeff (marked w ν d i) ≠ 0 from hne)
  have hl := marked_lower w ν hd hi
  have := w.sa
  omega

theorem minor_power (hν : clean w ν) (hD : (wt D).natDegree ≤ w.s) (hW : w.k ≤ orig ν)
    (m d : ℕ) :
    rowPoly w ν (D * (p w.a + factor w w.ε)^m) d =
      C (C (D.coeff ν)) * (Y+marker w.ε)^d * (m.choose d : ℚ[X][Y]) := by
  induction m generalizing d with
  | zero =>
    rw [pow_zero,mul_one]
    cases d with
    | zero => simp [row_const]
    | succ d =>
      rw [row_zero (fun i hi => minor_pick hD hW (by omega) hi)]
      simp
  | succ m ih =>
    rw [pow_succ,← mul_assoc]
    cases d with
    | zero => rw [row_base_zero hν,ih]; simp
    | succ d =>
      rw [row_base hν,ih,ih,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
      ring

end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.Equation ===
section
/-! The first cost equation with two free marks, and its restriction to
one nonfree monomial of given original weight. -/
namespace StanleyM3.Obstruction
open Polynomial Finset
open scoped Polynomial.Bivariate
variable {w : Window} {ν : Exp} {D T F : R} {d i : ℕ}

/-- The exact two-free-mark relation and original weight bounds. -/
structure Equation (w : Window) (F T D : R) : Prop where
  eq : F = T * factor w w.η + D * (p w.a + factor w w.ε)^(w.n+3)
  low : M3.Agree (w.a*(w.n+2)+w.s+1) F 0
  high : (wt F).natDegree ≤ w.a*(w.n+3)+w.s₀
  minor : (wt D).natDegree ≤ w.s

def raw (w : Window) (ν : Exp) (T : R) : ℚ[X][Y] :=
  ∑ j ∈ range (w.n+3), rowPoly w ν T j

theorem raw_eval (w : Window) (ν : Exp) (T : R) :
    (raw w ν T).eval (x₀ w.ε) = collected w (pick w ν T) := by
  simp only [raw,eval_finsetSum,row_eval,collected]

theorem raw_deriv (w : Window) (ν : Exp) (T : R) :
    (derivative (raw w ν T)).eval (x₀ w.ε) = collectedDx w (pick w ν T) := by
  simp only [raw,map_sum,eval_finsetSum,row_deriv,collectedDx]

theorem Equation.lower_of_pick (h : Equation w F T D) (hi : i ≤ d)
    (hne : pick w ν F d i ≠ 0) :
    w.a*(w.n+2)+w.s+w.k*i < orig ν+w.a*d := by
  rw [← marked_weight w ν hi]
  exact Nat.add_lt_add_right (coeff_weight_ge h.low hne) _

theorem Equation.upper_of_pick (h : Equation w F T D) (hi : i ≤ d)
    (hne : pick w ν F d i ≠ 0) :
    orig ν+w.a*d ≤ w.a*(w.n+3)+w.s₀+w.k*i := by
  rw [← marked_weight w ν hi]
  exact Nat.add_le_add_right (coeff_weight_le h.high hne) _

theorem Equation.low_row (h : Equation w F T D) (hw : orig ν ≤ w.s) (hd : d ≤ w.n+2) :
    rowPoly w ν F d = 0 := by
  apply row_zero
  intro i hi
  by_contra hn
  have := h.lower_of_pick hi hn
  have := Nat.mul_le_mul_left w.a hd
  omega

theorem marker_add_one (w : Window) :
    1 + marker w.η = C (w.weightBit : ℚ[X]) := by
  cases he : w.η <;> simp [Window.weightBit,marker,he]

theorem marker_eval (w : Window) :
    (Y + marker w.ε).eval (x₀ w.ε) = -1 := by
  cases w.ε <;> simp [x₀,marker]
  ring

theorem Equation.reverse (h : Equation w F T D) (hν : clean w ν)
    (hk : w.k ≤ orig ν) (hs : orig ν ≤ w.s) :
    C (w.weightBit : ℚ[X]) * raw w ν T = C (C (D.coeff ν)) *
      (((Y+marker w.ε)+1-C w.weightBit)^(w.n+3) - ((Y+marker w.ε)+1)^(w.n+3)) := by
  have hz (d : ℕ) (hd : d < w.n+3) :
      rowPoly w ν (T*factor w w.η) d +
        C (C (D.coeff ν)) * (Y+marker w.ε)^d * ((w.n+3).choose d : ℚ[X][Y]) = 0 := by
    rw [← minor_power hν h.minor hk,← row_add,← h.eq]
    exact h.low_row hs (by omega)
  rw [← marker_add_one,show (Y+marker w.ε)+1-(1+marker w.η)=Y+marker w.ε-marker w.η by ring]
  exact reverse_identity (row_factor_zero hν _ _) (fun d => row_factor hν _ d _) hz

theorem Equation.low_value (h : Equation w F T D) (hν : clean w ν)
    (hk : w.k ≤ orig ν) (hs : orig ν ≤ w.s) :
    collected w (pick w ν T) =
      C ((D.coeff ν) * (-1)^(w.n+3)) * w.weightBit^(w.n+2) := by
  have he := congrArg (eval (x₀ w.ε)) (h.reverse hν hk hs)
  rw [eval_mul,eval_C,raw_eval,eval_mul,eval_C,eval_sub,eval_pow,eval_sub,eval_add,
    marker_eval,eval_one,neg_add_cancel,zero_sub,eval_C,eval_pow,eval_add,marker_eval,
    eval_one,neg_add_cancel,zero_pow (by omega),sub_zero] at he
  have hn : (w.weightBit : ℚ[X]) ≠ 0 := by unfold Window.weightBit; split <;> simp
  apply mul_left_cancel₀ hn
  rw [neg_pow] at he
  rw [he,map_mul,map_pow,map_neg,map_one,pow_succ _ (w.n+2)]
  ring

theorem Equation.low_derivative (h : Equation w F T D) (hν : clean w ν)
    (hk : w.k ≤ orig ν) (hs : orig ν ≤ w.s) :
    collectedDx w (pick w ν T) =
      -((w.n+3:ℕ) : ℚ[X]) * C ((D.coeff ν) * (-1)^(w.n+3)) * w.weightBit^(w.n+1) := by
  have he := congrArg (fun Q : ℚ[X][Y] => (derivative Q).eval (x₀ w.ε)) (h.reverse hν hk hs)
  have hm : derivative (marker w.ε) = 0 := by unfold marker; split <;> simp
  have hv := marker_eval w
  rw [eval_add] at hv
  simp only [derivative_C_mul,derivative_sub,derivative_pow_succ,derivative_add,
    derivative_X,hm,derivative_C,derivative_one,add_zero,sub_zero,mul_one,
    eval_mul,eval_C,raw_deriv,eval_sub,eval_pow,eval_add,hv,eval_one,
    neg_add_cancel,zero_sub,zero_pow (show w.n+2 ≠ 0 by omega)] at he
  have hn : (w.weightBit : ℚ[X]) ≠ 0 := by unfold Window.weightBit; split <;> simp
  apply mul_left_cancel₀ hn
  rw [neg_pow] at he
  rw [he,map_mul,map_pow,map_neg,map_one]
  push_cast
  ring

end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.BookInterval ===
section
/-! Original weight bounds for T after cancelling the small factor.
When η=1 the upper bound is sharpened by one occurrence of p_(a−k). -/
namespace StanleyM3.Obstruction
open Polynomial Finset
open scoped Polynomial.Bivariate
variable {w : Window} {ν : Exp} {D T F : R} {d i : ℕ}

theorem row_coeff (w : Window) (ν : Exp) (f : R) (hi : i ≤ d) :
    ((rowPoly w ν f d).coeff (d-i)).eval 2 = pick w ν f d i := by
  rw [rowPoly,finsetSum_coeff,sum_eq_single_of_mem i (mem_range.mpr (by omega))]
  · rw [coeff_mul_C,coeff_C_mul_X_pow,ite_eq_left rfl,eval_mul,eval_C,eval_pow,eval_sub,eval_X,
      eval_one,show (2:ℚ)-1=1 by norm_num,one_pow,mul_one]
  intro j hj hj'
  have := mem_range.mp hj
  rw [coeff_mul_C,coeff_C_mul_X_pow,ite_eq_right (by omega),zero_mul]

theorem Equation.high_eq (h : Equation w F T D) (hν : clean w ν)
    (hk : w.k ≤ orig ν) (hs : w.s < orig ν) (hi : i ≤ d) :
    pick w ν F d i = pick w ν (T*factor w w.η) d i := by
  have he : D.coeff ν = 0 := by
    by_contra he
    exact hs.not_ge (coeff_weight_le h.minor he)
  rw [← row_coeff _ _ _ hi,← row_coeff _ _ _ hi,h.eq,row_add,minor_power hν h.minor hk,
    he,map_zero,map_zero,zero_mul,zero_mul,add_zero]

theorem Equation.high_noextra (h : Equation w F T D) (hν : clean w ν)
    (hk : w.k ≤ orig ν) (hs : w.s < orig ν) (hi : i ≤ d) (hη : w.η = false) :
    pick w ν F d i = pick w ν T d i := by
  rw [h.high_eq hν hk hs hi,factor,hη]
  simp

theorem Equation.high_bottom (h : Equation w F T D) (hν : clean w ν)
    (hk : w.k ≤ orig ν) (hs : w.s < orig ν) (d : ℕ) :
    pick w ν F d 0 = pick w ν T d 0 := by
  rw [h.high_eq hν hk hs (Nat.zero_le d)]
  cases he : w.η <;> simp [factor,mul_add,pick_add,pick_z_zero hν]

theorem Equation.high_step (h : Equation w F T D) (hν : clean w ν)
    (hk : w.k ≤ orig ν) (hs : w.s < orig ν) (hi : i ≤ d) (hη : w.η = true) :
    pick w ν F (d+1) (i+1) = pick w ν T (d+1) (i+1) + pick w ν T d i := by
  rw [h.high_eq hν hk hs (Nat.succ_le_succ hi),factor,ite_eq_left hη,mul_add,mul_one,
    pick_add,pick_z]

theorem Equation.high_lower (h : Equation w F T D) (hν : clean w ν)
    (hk : w.k ≤ orig ν) (hs : w.s < orig ν) (hi : i ≤ d) (hn : pick w ν T d i ≠ 0) :
    w.a*(w.n+2) + w.s + w.k*i < orig ν + w.a*d := by
  induction i generalizing d with
  | zero => exact h.lower_of_pick hi ((h.high_bottom hν hk hs d).trans_ne hn)
  | succ i ih =>
    by_cases hf : pick w ν F d (i+1) = 0
    · cases he : w.η with
      | false => exact (hn ((h.high_noextra hν hk hs hi he).symm.trans hf)).elim
      | true =>
        obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
        have hi' : i ≤ d := by omega
        rw [h.high_step hν hk hs hi' he] at hf
        have hz : pick w ν T d i ≠ 0 := by intro hz; rw [hz,add_zero] at hf; exact hn hf
        have := ih hi' hz
        rw [Nat.mul_succ w.k i,Nat.mul_succ w.a d]
        have := w.half
        omega
    exact h.lower_of_pick hi hf

/-- Vanishing of all degree-m terms at the specified nonfree monomial. -/
def NoTop (w : Window) (ν : Exp) (T : R) : Prop :=
  ∀ i ≤ w.n+3, pick w ν T (w.n+3) i = 0

theorem Equation.tight_upper (h : Equation w F T D) (hν : clean w ν)
    (hk : w.k ≤ orig ν) (hs : w.s < orig ν) (hη : w.η = true) (hz : NoTop w ν T)
    (hd : d ≤ w.n+2) (hi : i ≤ d) (hn : pick w ν T d i ≠ 0) :
    orig ν + w.a*(d+1) ≤ w.a*(w.n+3) + w.s₀ + w.k*(i+1) := by
  suffices ∀ t d i, d+t=w.n+3 → i ≤ d → pick w ν T d i ≠ 0 →
      orig ν + w.a*(d+1) ≤ w.a*(w.n+3) + w.s₀ + w.k*(i+1) by
    exact this (w.n+3-d) d i (by omega) hi hn
  intro t
  induction t with
  | zero =>
    intro l j hl hj hne
    rw [Nat.add_zero] at hl
    exact (hne (by rw [hl]; exact hz _ (by omega))).elim
  | succ t ih =>
    intro l j hl hj hne
    by_cases hf : pick w ν F (l+1) (j+1) = 0
    · rw [h.high_step hν hk hs hj hη] at hf
      have hh : pick w ν T (l+1) (j+1) ≠ 0 := by intro he; rw [he,zero_add] at hf; exact hne hf
      have he := ih (l+1) (j+1) (by omega) (by omega) hh
      rw [Nat.mul_succ w.a (l+1),Nat.mul_succ w.k (j+1)] at he
      have := w.half
      omega
    exact h.upper_of_pick (Nat.succ_le_succ hj) hf

theorem Equation.allowed (h : Equation w F T D) (hν : clean w ν)
    (hk : w.k ≤ orig ν) (hs : w.s < orig ν) (hz : NoTop w ν T)
    (hd : d ≤ w.n+2) (hi : i ≤ d) (hn : pick w ν T d i ≠ 0) :
    w.allowed (orig ν) d i := by
  refine ⟨h.high_lower hν hk hs hi hn,?_⟩
  cases he : w.η with
  | false => exact ⟨h.upper_of_pick hi ((h.high_noextra hν hk hs hi he).trans_ne hn),by simp⟩
  | true =>
    have hh := h.tight_upper hν hk hs he hz hd hi hn
    rw [Nat.mul_succ w.a d,Nat.mul_succ w.k i] at hh
    have := w.half
    refine ⟨by omega,fun _ => ?_⟩
    rw [Nat.mul_succ w.a (w.n+2)] at hh
    have := w.s₀s
    omega

/-- Full small-branch bookkeeping for a fixed nonfree monomial. -/
theorem Equation.book (h : Equation w F T D) (hν : clean w ν)
    (hk : w.k ≤ orig ν) (hz : NoTop w ν T) :
    Book w (orig ν) (collected w (pick w ν T)) (collectedDx w (pick w ν T)) :=
  ⟨fun hs => ⟨_,h.low_value hν hk hs,h.low_derivative hν hk hs⟩,
    fun hs => ⟨_,fun _ hd _ hi hn => h.allowed hν hk hs hz hd hi hn,rfl,rfl⟩⟩

end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.FromComparison ===
section
/-! The homogeneous bookkeeping window attached to the two candidate
forests. It is constructed using the actual smaller forest on each side. -/
namespace StanleyM3.Obstruction
open Polynomial RTree
open M3 (Comparison part focus core minor Free Common)
open scoped Classical
variable {a m s c k r t ε η : ℕ} {l h u v : Multiset RTree} {d : ℕ → ℕ}

theorem kept_total_le (q : Comparison a m s c l h u v) :
    total (M3.kept u v) ≤ s := by
  rw [M3.kept]
  split
  · simp
  exact q.totL.le

def window (q : Comparison a m s c l h u v) (b : M3.Book a m s k l h u v d t ε η)
    (hkr : k < r) (hra : r < a-k) : Window where
  a := a
  n := m-3
  k := k
  r := r
  s := s
  s₀ := total (M3.kept u v)
  ε := decide (ε ≠ 0)
  η := decide (η ≠ 0)
  pos := b.free.pos
  kr := hkr
  ra := hra
  sa := q.small_lt.trans q.smaller
  s₀s := kept_total_le q
  extra he := (b.extra (of_decide_eq_true he)).2

theorem factor_origin (w : Window) {e : ℕ} (he : e ≤ 1) :
    factor w (decide (e ≠ 0)) = M3.origin w.a w.k e := by
  rcases show e = 0 ∨ e = 1 by omega with rfl|rfl <;> simp [factor,M3.origin]

theorem equation_of_book (q : Comparison a m s c l h u v)
    (b : M3.Book a m s k l h u v d t ε η)
    (hkr : k < r) (hra : r < a-k) :
    Equation (window q b hkr hra) (part d t (focus l h u v))
      (part d t (core l h)) (part d t (minor u v)) := by
  let w := window q b hkr hra
  have hm := q.three
  refine ⟨?_,?_,?_,b.small_degree⟩
  · change _ = _ * factor w (decide (η ≠ 0)) + _ * (p a + factor w (decide (ε ≠ 0)))^(m-3+3)
    rw [Nat.sub_add_cancel hm,factor_origin w b.eta,factor_origin w b.eps,mul_comm]
    exact b.equation
  · change M3.Agree (a*(m-3+2)+s+1) _ _
    rw [Nat.mul_comm,show m-3+2 = m-1 by omega]
    exact b.lower
  change _ ≤ a*(m-3+3)+total (M3.kept u v)
  rw [Nat.sub_add_cancel hm,Nat.mul_comm]
  exact b.upper

theorem exists_window (q : Comparison a m s c l h u v)
    (hd : Free a k d) (hc : Common (l+h) (fun x => Path.number x (a-k)))
    (hkr : k < r) (hra : r < a-k) :
    ∃ t ε η, ∃ b : M3.Book a m s k l h u v d t ε η,
      Equation (window q b hkr hra) (part d t (focus l h u v))
        (part d t (core l h)) (part d t (minor u v)) := by
  obtain ⟨t,ε,η,b⟩ := q.book hd hc
  exact ⟨t,ε,η,b,equation_of_book q b hkr hra⟩

end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.Bounds ===
section
/-! Bounds in the total degree of the free marks. Each factor Q has at
most one of them because 2(a−k) > a. -/
namespace StanleyM3.Obstruction
open Polynomial Finset RTree
variable {w : Window} {f g : R} {m n : ℕ} {ν : Exp} {l h : Multiset RTree}

def MarkBound (w : Window) (m : ℕ) (f : R) : Prop :=
  ∀ ν : Exp, f.coeff ν ≠ 0 → ν w.a + ν (w.a-w.k) ≤ m

theorem MarkBound.sub (hf : MarkBound w m f) (hg : MarkBound w m g) :
    MarkBound w m (f-g) := by
  intro ν hn
  by_contra hh
  rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,
    not_ne_iff.mp (mt (hf ν) hh),not_ne_iff.mp (mt (hg ν) hh),sub_self] at hn
  exact hn rfl

theorem MarkBound.mul (hf : MarkBound w m f) (hg : MarkBound w n g) :
    MarkBound w (m+n) (f*g) := by
  intro ν hn
  rw [MvPolynomial.coeff_mul] at hn
  obtain ⟨⟨μ,κ⟩,hmem,hne⟩ := exists_ne_zero_of_sum_ne_zero hn
  have he : μ+κ = ν := mem_antidiagonal.mp hmem
  have hm := hf μ (left_ne_zero_of_mul hne)
  have hn := hg κ (right_ne_zero_of_mul hne)
  rw [← he,Finsupp.add_apply,Finsupp.add_apply]
  omega

theorem MarkBound.part (hf : MarkBound w m f) (d : ℕ → ℕ) (t : ℕ) :
    MarkBound w m (M3.part d t f) := by
  intro ν hn
  apply hf
  intro h
  rw [part_coeff,h] at hn
  simp at hn

theorem orig_mark_min (w : Window) (ν : Exp) :
    (w.a-w.k) * (ν w.a + ν (w.a-w.k)) ≤ orig ν := by
  obtain ⟨μ,hμ,hm⟩ := tag_decompose w.diff ν
  conv_rhs => rw [hm,tag,map_add,map_add,orig_single,orig_single]
  rw [Nat.mul_add]
  have := Nat.mul_le_mul_right (ν w.a) (Nat.sub_le w.a w.k)
  omega

theorem markBound_single (hf : (wt f).natDegree ≤ w.a) : MarkBound w 1 f := by
  intro ν hn
  have he := (orig_mark_min w ν).trans (coeff_weight_le hf hn)
  by_contra! hh
  have ht : (w.a-w.k)*2 ≤ w.a := (Nat.mul_le_mul_left _ hh).trans he
  have := w.half
  omega

theorem markBound_forest (hl : ∀ x ∈ l, x.order = w.a) :
    MarkBound w l.card (forest l) := by
  induction l using Multiset.induction_on with
  | empty =>
    intro ν hn
    simp [MvPolynomial.coeff_one] at hn
    subst ν
    simp
  | cons x l ih =>
    rw [forest_cons,Multiset.card_cons,Nat.add_comm]
    apply MarkBound.mul
    · exact markBound_single ((bounds x).1.trans_eq (hl x (by simp)))
    exact ih fun y hy => hl y (Multiset.mem_cons_of_mem hy)

theorem forest_weight (hl : ∀ x ∈ l, x.order = w.a) (hm : l.card = m) :
    (wt (forest l)).natDegree ≤ w.a*m := by
  have h := (forest_bound l).1
  rwa [M3.total_equal hl,hm,Nat.mul_comm] at h

theorem core_bounds (hl : ∀ x ∈ l, x.order = w.a) (hh : ∀ x ∈ h, x.order = w.a)
    (hm : l.card = w.n+3) (hm' : h.card = w.n+3) (d : ℕ → ℕ) (t : ℕ) :
    MarkBound w (w.n+3) (M3.part d t (M3.core l h)) ∧
      (wt (M3.part d t (M3.core l h))).natDegree ≤ w.a*(w.n+3) := by
  have h₁ := markBound_forest hl
  have h₂ := markBound_forest hh
  rw [hm] at h₁
  rw [hm'] at h₂
  refine ⟨(h₁.sub h₂).part _ _,M3.part_upper _ _ ?_⟩
  rw [M3.core,map_sub]
  exact (natDegree_sub_le _ _).trans (max_le (forest_weight hl hm) (forest_weight hh hm'))

theorem MarkBound.tag (hf : MarkBound w m f) (hν : clean w ν) {i j : ℕ}
    (he : f.coeff (tag w.a (w.a-w.k) ν i j) ≠ 0) : i+j ≤ m := by
  have h := hf _ he
  rwa [tag_a w.diff hν,tag_z w.diff hν] at h

theorem MarkBound.below (hf : MarkBound w m f) (hν : clean w ν) {d i : ℕ}
    (hd : m < d) (hi : i ≤ d) : pick w ν f d i = 0 := by
  by_contra he
  exact hd.not_ge ((Nat.sub_add_cancel hi).symm.le.trans (hf.tag hν he))

theorem MarkBound.pderiv (hf : MarkBound w (m+1) f) :
    MarkBound w m (MvPolynomial.pderiv w.a f) := by
  intro ν hn
  rw [MvPolynomial.coeff_pderiv] at hn
  have h := hf _ (left_ne_zero_of_mul hn)
  simp only [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne w.diff.symm] at h
  omega

end StanleyM3.Obstruction
end

end
