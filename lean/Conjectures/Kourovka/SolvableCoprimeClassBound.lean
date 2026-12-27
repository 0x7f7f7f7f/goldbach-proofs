import Mathlib

/-!
# Coprime factorisations of finite solvable groups

The solvable case of the class number question of L. S. Kazarin and
J. Sangroniz, Kourovka Notebook, 14.44. For earlier criteria and examples
concerning centralizers, see C. D. Reid, arXiv:0810.5494. We develop a
comparison of orbit counts for labelled actions. The argument applies to
arbitrary prime blocks, with neither factor assumed normal.

The proof of the comparison is by induction. An abelian normal subgroup
on one side allows descent of that side's labels. An affine fibre can
lose orbits relative to the corresponding differences, which accounts for
the direction of the inequality. The final application records both
coprime parts of a group element.
-/

namespace SolvableClassProduct

/-!
For a finite group acting on a set of points and a set of differences,
compute the exact loss of orbits under passage from the difference action
to the point action. No module, abelian group, or choice of a global origin
is needed. The intended point sets include affine fibres in equivariant
counting problems.
-/

open MulAction

namespace OrbitDefect

variable (G : Type*) [Group G] (X : Type*) [MulAction G X]

/-- The number of orbits in a finite group action. -/
noncomputable def count := Nat.card (Quotient (orbitRel G X))

theorem burnside [Fintype G] [Finite X] :
    (∑ g : G, Nat.card (fixedBy X g)) = count G X * Nat.card G := by
  classical
  let : ∀ g : G, Fintype ↥(fixedBy X g) := fun _ => Fintype.ofFinite _
  let := Fintype.ofFinite (Quotient (orbitRel G X))
  simpa only [count, Nat.card_eq_fintype_card] using
    sum_card_fixedBy_eq_card_orbits_mul_card_group G X

variable {G X} {V : Type*} [MulAction G V]

/-- Equivariant images cannot have more orbits than the source. -/
theorem image_le [Finite X] (f : X → V) (hf : Function.Surjective f)
    (eqv : ∀ (g : G) x, f (g • x) = g • f x) :
    count G V ≤ count G X := by
  have lift : ∀ x y, orbitRel G X x y → orbitRel G V (f x) (f y) := by
    intro x y h
    obtain ⟨g, rfl⟩ := orbitRel_apply.mp h
    exact orbitRel_apply.mpr ⟨g, (eqv g y).symm⟩
  apply Nat.card_le_card_of_surjective (Quotient.map f lift)
  intro q
  induction q using Quotient.inductionOn with
  | _ v =>
    obtain ⟨x, rfl⟩ := hf v
    exact ⟨Quotient.mk _ x, rfl⟩

/-- Differences from a fixed origin identify the two fixed sets exactly. -/
noncomputable def fixedEquiv (δ : X → X → V)
    (free : ∀ o, Function.Bijective (δ o))
    (eqv : ∀ (g : G) o x, δ (g • o) (g • x) = g • δ o x)
    {g : G} (o : fixedBy X g) : ↥(fixedBy X g) ≃ ↥(fixedBy V g) := by
  classical
  apply Equiv.subtypeEquiv (Equiv.ofBijective (δ o) (free o))
  intro x
  change g • x = x ↔ g • δ o x = δ o x
  rw [← eqv, mem_fixedBy.mp o.property]
  exact ((free o).1.eq_iff).symm

variable [Finite X] [Finite V]

/-- Each element that acts without a fixed point costs the full size of
its fixed set on differences. There is no loss from any other element. -/
theorem defect [Fintype G] (δ : X → X → V)
    (free : ∀ o, Function.Bijective (δ o))
    (eqv : ∀ (g : G) o x, δ (g • o) (g • x) = g • δ o x) :
    count G X * Nat.card G +
      (∑ g : G, if Nat.card (fixedBy X g) = 0 then Nat.card (fixedBy V g) else 0) =
    count G V * Nat.card G := by
  rw [← burnside, ← burnside, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g _
  by_cases h : Nat.card (fixedBy X g) = 0
  · simp [h]
  obtain ⟨o⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero h)).1
  rw [ite_eq_right h, add_zero, Nat.card_congr (fixedEquiv δ free eqv o)]

theorem count_le [Finite G] (δ : X → X → V)
    (free : ∀ o, Function.Bijective (δ o))
    (eqv : ∀ (g : G) o x, δ (g • o) (g • x) = g • δ o x) :
    count G X ≤ count G V := by
  let := Fintype.ofFinite G
  exact Nat.le_of_mul_le_mul_right (Nat.le.intro (defect δ free eqv)) Nat.card_pos

section Fibres

variable {B : Type*} [MulAction G B] (f : X →ₑ[(id : G → G)] B)

abbrev Fibre (b : B) := {x : X // f x = b}

/-- The stabilizer acts on each fibre. -/
instance fibreAction (b : B) : MulAction (stabilizer G b) (Fibre f b) where
  smul g x := ⟨g.val • x.val, by rw [f.map_smul, x.property, mem_stabilizer_iff.mp g.property]⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g h x := Subtype.ext (mul_smul g.val h.val x.val)

/-- The map induced on orbits by an equivariant map. -/
def push : Quotient (orbitRel G X) → Quotient (orbitRel G B) :=
  Quotient.map f fun _ _ h => by
    obtain ⟨g, rfl⟩ := orbitRel_apply.mp h
    exact orbitRel_apply.mpr ⟨g, (f.map_smul g _).symm⟩

/-- Local orbits over b are the global orbits lying over the orbit of b. -/
def includeFibre (b : B) :
    Quotient (orbitRel (stabilizer G b) (Fibre f b)) →
      {q // push f q = Quotient.mk (orbitRel G B) b} :=
  Quotient.lift (fun x : Fibre f b =>
    ⟨Quotient.mk _ x.val, congrArg (Quotient.mk (orbitRel G B)) x.property⟩)
    fun x y h => by
      obtain ⟨g, rfl⟩ := orbitRel_apply.mp h
      exact Subtype.ext (Quotient.sound (orbitRel_apply.mpr ⟨g.val, rfl⟩))

omit [Finite X] in
theorem include_bijective (b : B) : Function.Bijective (includeFibre f b) := by
  constructor
  · intro q r
    induction q using Quotient.inductionOn with
    | _ x =>
      induction r using Quotient.inductionOn with
      | _ y =>
        intro h
        have e : Quotient.mk (orbitRel G X) x.val = Quotient.mk _ y.val :=
          congrArg Subtype.val h
        obtain ⟨g, hg⟩ := orbitRel_apply.mp (Quotient.exact e)
        change g • y.val = x.val at hg
        have hs : g ∈ stabilizer G b := by
          rw [mem_stabilizer_iff, ← y.property, ← f.map_smul, hg, x.property, y.property]
        exact Quotient.sound (orbitRel_apply.mpr ⟨⟨g, hs⟩, Subtype.ext hg⟩)
  · rintro ⟨q, h⟩
    induction q using Quotient.inductionOn with
    | _ x =>
      change Quotient.mk (orbitRel G B) (f x) = Quotient.mk _ b at h
      obtain ⟨g, hg⟩ := orbitRel_apply.mp (Quotient.exact h.symm)
      refine ⟨Quotient.mk _ ⟨g • x, (f.map_smul g x).trans hg⟩, ?_⟩
      exact Subtype.ext (Quotient.sound (orbitRel_apply.mpr ⟨g, rfl⟩))

/-- Count one stabilizer action per base orbit. No surjectivity is needed. -/
theorem count_fibres [Fintype (Quotient (orbitRel G B))] :
    count G X = ∑ q : Quotient (orbitRel G B),
      count (stabilizer G q.out) (Fibre f q.out) := by
  unfold count
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (push f)), Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro q _
  have e := Nat.card_congr (Equiv.ofBijective _ (include_bijective f q.out))
  rw [Quotient.out_eq] at e
  exact e.symm

theorem fibre_comparison [Finite B] (h : V →ₑ[(id : G → G)] B)
    (local_le : ∀ b, count (stabilizer G b) (Fibre f b) ≤
                        count (stabilizer G b) (Fibre h b)) :
    count G X ≤ count G V := by
  let := Fintype.ofFinite (Quotient (orbitRel G B))
  rw [count_fibres f, count_fibres h]
  exact Finset.sum_le_sum fun q _ => local_le q.out

end Fibres

omit [Finite X] in
/-- Replacing the group and space by quotient data preserves the orbit
count when each fibre lies in a single orbit. -/
theorem change_group {H : Type*} [Group H] {Y : Type*} [MulAction H Y]
    (π : G → H) (f : X → Y) (hπ : Function.Surjective π) (hf : Function.Surjective f)
    (eqv : ∀ (g : G) x, f (g • x) = π g • f x)
    (same : ∀ x y, f x = f y → x ∈ orbit G y) :
    count G X = count H Y := by
  have lift : ∀ x y, orbitRel G X x y → orbitRel H Y (f x) (f y) := by
    intro x y h
    obtain ⟨g, rfl⟩ := orbitRel_apply.mp h
    exact orbitRel_apply.mpr ⟨π g, (eqv g y).symm⟩
  apply Nat.card_congr (Equiv.ofBijective (Quotient.map f lift) ?_)
  constructor
  · intro p q
    induction p using Quotient.inductionOn with
    | _ x =>
      induction q using Quotient.inductionOn with
      | _ y =>
        intro h
        change Quotient.mk (orbitRel H Y) (f x) = Quotient.mk _ (f y) at h
        obtain ⟨k, hk⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact h))
        obtain ⟨g, rfl⟩ := hπ k
        have e := same (g • y) x ((eqv g y).trans hk)
        exact (Quotient.sound (orbitRel_apply.mpr e)).symm.trans
          (Quotient.sound (orbitRel_apply.mpr ⟨g, rfl⟩))
  · intro q
    induction q using Quotient.inductionOn with
    | _ y =>
      obtain ⟨x, rfl⟩ := hf y
      exact ⟨Quotient.mk _ x, rfl⟩

end OrbitDefect

open MulAction

namespace OrbitDefect

variable {G H : Type*} [Group G] [Group H]
variable {X : Type*} [MulAction G X] {Y : Type*} [MulAction H Y]

/-- A transversal up to orbits gives an upper bound even when only
elements of a smaller acting group can move its points. -/
theorem cover [Finite Y] (i : Y → X)
    (meets : ∀ x : X, ∃ y : Y, x ∈ orbit G (i y))
    (preserves : ∀ (h : H) y, i (h • y) ∈ orbit G (i y)) :
    count G X ≤ count H Y := by
  have lift : ∀ x y, orbitRel H Y x y → orbitRel G X (i x) (i y) := by
    intro x y h
    obtain ⟨g, rfl⟩ := orbitRel_apply.mp h
    exact orbitRel_apply.mpr (preserves g y)
  apply Nat.card_le_card_of_surjective (Quotient.map i lift)
  intro q
  induction q using Quotient.inductionOn with
  | _ x =>
    obtain ⟨y, hy⟩ := meets x
    exact ⟨Quotient.mk _ y, (Quotient.sound (orbitRel_apply.mpr hy)).symm⟩

/-- The points may be normalized under H, provided that all orbits
on the difference set are retained under the change of group. -/
theorem section_le [Finite H] [Finite Y] {V : Type*}
    [Finite V] [MulAction G V] [MulAction H V]
    (i : Y → X)
    (meets : ∀ x : X, ∃ y : Y, x ∈ orbit G (i y))
    (preserves : ∀ (h : H) y, i (h • y) ∈ orbit G (i y))
    (complete : ∀ (g : G) (v : V), g • v ∈ orbit H v)
    (δ : Y → Y → V)
    (free : ∀ o, Function.Bijective (δ o))
    (eqv : ∀ (h : H) o y, δ (h • o) (h • y) = h • δ o y) :
    count G X ≤ count G V := by
  refine (cover i meets preserves).trans ((count_le δ free eqv).trans ?_)
  apply cover (id : V → V) (fun v => ⟨v, mem_orbit_self v⟩)
  exact complete

end OrbitDefect

/-! Coprime factorisations of a solvable group. The quotient argument applies
to every normal subgroup, and the power criterion to every abelian normal subgroup. -/

namespace HallPair

section Factorisation

variable {G : Type*} [Group G]

/-- The two factors have trivial intersection, so the given factorisation is unique. -/
theorem card_eq_mul (A B : Subgroup G) (cp : Nat.Coprime (Nat.card A) (Nat.card B))
    (fac : ∀ g : G, ∃ x ∈ A, ∃ y ∈ B, x * y = g) :
    Nat.card G = Nat.card A * Nat.card B := by
  have h : A.IsComplement' B := Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    (Subgroup.disjoint_of_coprime_natCard cp) (Set.eq_univ_iff_forall.mpr fac)
  exact h.card_mul_card.symm

/-- The images of the two factors in the quotient have coprime orders.
Consequently a product in the kernel already has both factors in the kernel. -/
theorem factors_mem_normal {A B : Subgroup G} (cp : Nat.Coprime (Nat.card A) (Nat.card B))
    (D : Subgroup G) [D.Normal] {x y : G} (hx : x ∈ A) (hy : y ∈ B)
    (hxy : x * y ∈ D) : x ∈ D ∧ y ∈ D := by
  let f := QuotientGroup.mk' D
  have hd : Disjoint (A.map f) (B.map f) :=
    Subgroup.disjoint_of_coprime_natCard (cp.of_dvd (A.card_map_dvd f) (B.card_map_dvd f))
  have h : f x * f y = 1 := by
    rw [← map_mul]
    exact (QuotientGroup.eq_one_iff _).mpr hxy
  have hfx : f x = 1 := Subgroup.disjoint_def.mp hd
    (Subgroup.mem_map_of_mem f hx) (by
      rw [eq_inv_of_mul_eq_one_left h]
      exact (B.map f).inv_mem (Subgroup.mem_map_of_mem f hy))
  have hxD : x ∈ D := (QuotientGroup.eq_one_iff _).mp hfx
  exact ⟨hxD, (D.mul_mem_cancel_left hxD).mp hxy⟩

private theorem pow_card_of_mem {H : Subgroup G} {x : G} (hx : x ∈ H) :
    x ^ Nat.card H = 1 := by
  exact congrArg H.subtype (pow_card_eq_one' (x := (⟨x, hx⟩ : H)))

/-- Inside an abelian normal subgroup, membership in the first factor
is intrinsic. This description is invariant under conjugation by the ambient group. -/
theorem mem_factor_iff_pow (A B : Subgroup G) (cp : Nat.Coprime (Nat.card A) (Nat.card B))
    (fac : ∀ g : G, ∃ x ∈ A, ∃ y ∈ B, x * y = g)
    (D : Subgroup G) [D.Normal] [IsMulCommutative D] {g : G} (hg : g ∈ D) :
    g ∈ A ↔ g ^ Nat.card A = 1 := by
  refine ⟨fun h => pow_card_of_mem h, fun h => ?_⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := fac g
  obtain ⟨hxD, hyD⟩ := factors_mem_normal cp D hx hy hg
  have hc : Commute x y := setLike_mul_comm hxD hyD
  rw [hc.mul_pow, pow_card_of_mem hx, one_mul] at h
  have hy1 : y = 1 := orderOf_eq_one_iff.mp <| Nat.eq_one_of_dvd_coprimes cp
    (orderOf_dvd_of_pow_eq_one h) (orderOf_dvd_of_pow_eq_one (pow_card_of_mem hy))
  rwa [hy1, mul_one]

theorem normal_inf_factor (A B : Subgroup G) (cp : Nat.Coprime (Nat.card A) (Nat.card B))
    (fac : ∀ g : G, ∃ x ∈ A, ∃ y ∈ B, x * y = g)
    (D : Subgroup G) [hD : D.Normal] [IsMulCommutative D] : (D ⊓ A).Normal := by
  constructor
  intro x hx g
  have hc := hD.conj_mem x hx.1 g
  refine ⟨hc, (mem_factor_iff_pow A B cp fac D hc).mpr ?_⟩
  rw [conj_pow, pow_card_of_mem hx.2, mul_one, mul_inv_cancel]

end Factorisation

/-- The last nontrivial term of a terminating derived series is abelian. -/
theorem exists_abelian_normal (G : Type*) [Group G] [Group.IsSolvable G] [Nontrivial G] :
    ∃ D : Subgroup G, D.Normal ∧ IsMulCommutative D ∧ D ≠ ⊥ := by
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := G)
  induction n with
  | zero => exact False.elim (top_ne_bot (α := Subgroup G) hn)
  | succ n ih =>
    by_cases h : Subgroup.derivedSeries G n = ⊥
    · exact ih h
    exact ⟨Subgroup.derivedSeries G n, Subgroup.derivedSeries_normal G n,
      Subgroup.commutator_self_eq_bot_iff.mp hn, h⟩

theorem exists_piece {G : Type} [Group G] [Finite G] [Group.IsSolvable G] [Nontrivial G]
    (A B : Subgroup G) (cp : Nat.Coprime (Nat.card A) (Nat.card B))
    (fac : ∀ g : G, ∃ x ∈ A, ∃ y ∈ B, x * y = g) :
    ∃ N : Subgroup G, N.Normal ∧ IsMulCommutative N ∧ N ≠ ⊥ ∧ (N ≤ A ∨ N ≤ B) := by
  obtain ⟨D, hD, hcomm, hne⟩ := exists_abelian_normal G
  by_cases h : D ⊓ A = ⊥
  · refine ⟨D, hD, hcomm, hne, Or.inr ?_⟩
    intro g hg
    obtain ⟨x, hx, y, hy, rfl⟩ := fac g
    have hxD := (factors_mem_normal cp D hx hy hg).1
    have hx1 := (Subgroup.eq_bot_iff_forall _).mp h x ⟨hxD, hx⟩
    rwa [hx1, one_mul]
  · exact ⟨D ⊓ A, normal_inf_factor A B cp fac D, inferInstance, h, Or.inl inf_le_right⟩

end HallPair
namespace HallPair

/-- Multiply the first b terms of the sequence g^i a^i in the abelian
kernel and take the b-th root there. The endpoint term records the drift
when g^b is trivial but a^b may only fix a point of an action. -/
private theorem average {G : Type} [Group G] {g a : G}
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] (S : Subgroup G)
    {b : ℕ} (cop : Nat.Coprime b (Nat.card N)) (hg : g ^ b = 1)
    (hga : g * a ∈ N) (gs : g ∈ S) (as' : a ∈ S) :
    ∃ t : G, t ∈ N ∧ t ∈ S ∧ g * t * a = t * (a ^ b) ^ (Nat.card N).gcdB b := by
  have step (i : ℕ) : g ^ i * a ^ i ∈ N ∧ ∃ u : G, u ∈ N ∧ u ∈ S ∧
      g * u * g⁻¹ * (g * a) ^ i = u * (g ^ i * a ^ i) := by
    induction i with
    | zero => exact ⟨by simp, 1, N.one_mem, S.one_mem, by simp⟩
    | succ i ih =>
      obtain ⟨hv, u, hu, hus, he⟩ := ih
      let v := g ^ i * a ^ i
      have hv' : g * v * g⁻¹ ∈ N := Subgroup.Normal.conj_mem _ hv g
      have shift : g ^ (i + 1) * a ^ (i + 1) = g * v * g⁻¹ * (g * a) := by
        unfold v
        rw [pow_succ' g, pow_succ a]
        simp only [mul_assoc, inv_mul_cancel_left]
      have comm : Commute (g * v * g⁻¹) ((g * a) ^ i) :=
        setLike_mul_comm hv' (N.pow_mem hga i)
      refine ⟨shift.symm ▸ N.mul_mem hv' hga, u * v, N.mul_mem hu hv,
        S.mul_mem hus (S.mul_mem (S.pow_mem gs i) (S.pow_mem as' i)), ?_⟩
      rw [shift, ← conj_mul, pow_succ, comm.mul_mul_mul_comm, he]
  obtain ⟨hv, u, hu, hus, he⟩ := step b
  rw [hg, one_mul] at hv he
  let q := (Nat.card N).gcdB b
  have root : ((g * a) ^ b) ^ q = g * a :=
    congrArg Subtype.val ((powCoprime cop.symm).symm_apply_apply (⟨g * a, hga⟩ : N))
  have h₁ : Commute (g * u * g⁻¹) ((g * a) ^ b) :=
    setLike_mul_comm (Subgroup.Normal.conj_mem _ hu g) (N.pow_mem hga b)
  have h₂ : Commute u (a ^ b) := setLike_mul_comm hu hv
  refine ⟨u ^ q, N.zpow_mem hu q, S.zpow_mem hus q, ?_⟩
  have h := congrArg (fun w : G => w ^ q) he
  rw [h₁.mul_zpow, h₂.mul_zpow, conj_zpow, root, mul_assoc (g * u ^ q),
    inv_mul_cancel_left] at h
  exact h

/-- Two lifts in a subgroup whose orders divide a fixed integer coprime
to the kernel size are conjugate within the intersection with that kernel. -/
theorem align {G : Type} [Group G] [Finite G] {x y : G}
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] (S : Subgroup G)
    {b : ℕ} (cop : Nat.Coprime b (Nat.card N)) (hx : x ^ b = 1) (hy : y ^ b = 1)
    (hyx : y * x⁻¹ ∈ N) (xs : x ∈ S) (ys : y ∈ S) :
    ∃ t : G, t ∈ N ∧ t ∈ S ∧ t * y * t⁻¹ = x := by
  have hxy : x * y⁻¹ ∈ N := by simpa only [mul_inv_rev, inv_inv] using N.inv_mem hyx
  obtain ⟨t, ht, hs, he⟩ := average N S cop hx hxy xs (S.inv_mem ys)
  rw [inv_pow, hy, inv_one, one_zpow, mul_one] at he
  exact ⟨t, ht, hs, mul_inv_eq_iff_eq_mul.mpr (mul_inv_eq_iff_eq_mul.mp he).symm⟩

/-- A coprime cyclic action stabilizing an orbit of an abelian normal
subgroup fixes a point in that orbit. -/
theorem fixed_translate_in {G Z : Type} [Group G] [Finite G] [MulAction G Z]
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] {b : ℕ} {g n : G} {z : Z}
    (cop : Nat.Coprime b (Nat.card N)) (hg : g ^ b = 1) (hn : n ∈ N)
    (S : Subgroup G) (gs : g ∈ S) (ns : n ∈ S) (hz : g • z = n • z) :
    ∃ t : G, t ∈ N ∧ t ∈ S ∧ g • (t • z) = t • z := by
  have ha : g⁻¹ * n ∈ MulAction.stabilizer G z := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, ← hz, inv_smul_smul]
  have hga : g * (g⁻¹ * n) ∈ N := by simpa only [mul_inv_cancel_left] using hn
  obtain ⟨t, ht, hs, he⟩ := average N S cop hg hga gs (S.mul_mem (S.inv_mem gs) ns)
  have hb := (MulAction.stabilizer G z).zpow_mem
    ((MulAction.stabilizer G z).pow_mem ha b) ((Nat.card N).gcdB b)
  refine ⟨t, ht, hs, ?_⟩
  simpa only [mul_smul, MulAction.mem_stabilizer_iff.mp ha,
    MulAction.mem_stabilizer_iff.mp hb] using congrArg (fun w : G => w • z) he

end HallPair

namespace HallPair

open MulAction OrbitDefect

/-- A finite group set with an equivariant label fixing its own point.
The chosen exponent is constant through the induction on quotients. -/
structure Label (G : Type) [Group G] (a : ℕ) where
  space : Type
  [fin : Finite space]
  [act : MulAction G space]
  tag : space → G
  conj : ∀ (g : G) x, tag (g • x) = g * tag x * g⁻¹
  fix : ∀ x, tag x • x = x
  pow : ∀ x, tag x ^ a = 1

local instance labelFinite {H : Type} [Group H] {n : ℕ} (X : Label H n) :
    Finite X.space := X.fin

local instance labelAction {H : Type} [Group H] {n : ℕ} (X : Label H n) :
    MulAction H X.space := X.act

variable {G : Type} [Group G] {a b : ℕ}

def Compatible (X : Label G a) (Y : Label G b) (p : X.space × Y.space) : Prop :=
  X.tag p.1 • p.2 = p.2 ∧ Y.tag p.2 • p.1 = p.1

abbrev Pairs (X : Label G a) (Y : Label G b) := {p // Compatible X Y p}
abbrev Local (A : Subgroup G) (X : Label G a) := {x // X.tag x ∈ A}

variable (X : Label G a) (Y : Label G b)

theorem Compatible.smul {p : X.space × Y.space} (h : Compatible X Y p) (g : G) :
    Compatible X Y (g • p) := by
  change X.tag (g • p.1) • (g • p.2) = g • p.2 ∧ Y.tag (g • p.2) • (g • p.1) = g • p.1
  rw [X.conj, Y.conj]
  simp only [mul_smul, inv_smul_smul, h.1, h.2, and_self]

instance pairAction : MulAction G (Pairs X Y) where
  smul g x := ⟨g • x.val, Compatible.smul X Y x.property g⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

instance localAction (A : Subgroup G) : MulAction A (Local A X) where
  smul g x := ⟨g.val • x.val, by
    rw [X.conj]
    exact A.mul_mem (A.mul_mem g.property x.property) (A.inv_mem g.property)⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g h x := Subtype.ext (mul_smul g.val h.val x.val)

section Normal

variable (N : Subgroup G) {Z : Type} [MulAction G Z]

/-- The space of N-orbits. -/
def Nc (U : Type) [MulAction G U] := Quotient (orbitRel N U)

def cls (z : Z) : Nc N Z := Quotient.mk _ z

theorem cls_surj : Function.Surjective (cls N (Z := Z)) := by
  intro q
  exact Quotient.exists_rep q

theorem cls_eq {z w : Z} :
    cls N z = cls N w ↔ ∃ n : G, n ∈ N ∧ n • w = z := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := orbitRel_apply.mp (Quotient.exact h)
    exact ⟨n.val, n.property, hn⟩
  · rintro ⟨n, hn, rfl⟩
    exact Quotient.sound (orbitRel_apply.mpr ⟨⟨n, hn⟩, rfl⟩)

theorem cls_smul {n : G} (hn : n ∈ N) (z : Z) : cls N (n • z) = cls N z :=
  (cls_eq N).2 ⟨n, hn, rfl⟩

instance finiteNc [Finite Z] : Finite (Nc N Z) :=
  Finite.of_surjective _ (cls_surj N)

variable [N.Normal]

instance ncAction : MulAction G (Nc N Z) where
  smul g := Quotient.map (g • ·) fun x y h => by
    obtain ⟨⟨n,hn⟩, rfl⟩ := orbitRel_apply.mp h
    refine orbitRel_apply.mpr ⟨⟨g * n * g⁻¹, Subgroup.Normal.conj_mem n hn g⟩, ?_⟩
    change (g * n * g⁻¹) • (g • y) = g • (n • y)
    simp only [mul_smul, inv_smul_smul]
  one_smul q := by
    obtain ⟨z,rfl⟩ := cls_surj N q
    exact congrArg (cls N) (one_smul G z)
  mul_smul g h q := by
    obtain ⟨z,rfl⟩ := cls_surj N q
    exact congrArg (cls N) (mul_smul g h z)

theorem smul_cls (g : G) (z : Z) : g • cls N z = cls N (g • z) := rfl

theorem trivial_smul {n : G} (hn : n ∈ N) (u : Nc N Z) : n • u = u := by
  obtain ⟨z,rfl⟩ := cls_surj N u
  exact cls_smul N hn z

instance ncQAction : MulAction (G ⧸ N) (Nc N Z) :=
  MulAction.compHom _ (QuotientGroup.lift N (toPermHom G (Nc N Z)) fun g hg => by
    ext u
    exact trivial_smul N hg u)

theorem mk_smul (g : G) (q : Nc N Z) : QuotientGroup.mk' N g • q = g • q := rfl

end Normal

variable (N : Subgroup G) [N.Normal]

def downTag : Nc N X.space → G ⧸ N :=
  Quotient.lift (fun x => QuotientGroup.mk' N (X.tag x)) fun x y h => by
    obtain ⟨⟨n,hn⟩, rfl⟩ := orbitRel_apply.mp h
    change QuotientGroup.mk' N (X.tag (n • y)) = _
    have en : QuotientGroup.mk' N n = 1 := (QuotientGroup.eq_one_iff n).2 hn
    rw [X.conj, map_mul, map_mul, map_inv, en, inv_one, one_mul, mul_one]

/-- Divide out the normal subgroup on the space and on the labels. -/
def down : Label (G ⧸ N) a where
  space := Nc N X.space
  tag := downTag X N
  conj g u := by
    obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective N g
    obtain ⟨x,rfl⟩ := cls_surj N u
    change QuotientGroup.mk' N (X.tag (t • x)) = _
    rw [X.conj, map_mul, map_mul, map_inv]
    rfl
  fix u := by
    obtain ⟨x,rfl⟩ := cls_surj N u
    exact congrArg (cls N) (X.fix x)
  pow u := by
    obtain ⟨x,rfl⟩ := cls_surj N u
    change QuotientGroup.mk' N (X.tag x) ^ a = _
    rw [← map_pow, X.pow, map_one]

theorem down_tag (x : X.space) :
    (down X N).tag (cls N x) = QuotientGroup.mk' N (X.tag x) := rfl

/-- Two points joined by a kernel translation that leaves their label
unchanged. A simultaneous N-orbit on such pairs represents a difference. -/
abbrev Match := {p : Y.space × Y.space //
  cls N p.1 = cls N p.2 ∧ Y.tag p.1 = Y.tag p.2}

instance matchAction : MulAction G (Match Y N) where
  smul g u := ⟨g • u.val, by
    refine ⟨congrArg (g • ·) u.property.1, ?_⟩
    change Y.tag (g • u.val.1) = Y.tag (g • u.val.2)
    rw [Y.conj, Y.conj, u.property.2]⟩
  one_smul u := Subtype.ext (one_smul G u.val)
  mul_smul g h u := Subtype.ext (mul_smul g h u.val)

def arrows : Label G b where
  space := Match Y N
  tag u := Y.tag u.val.1
  conj g u := Y.conj g _
  fix u := by
    apply Subtype.ext
    exact Prod.ext (Y.fix _) (by
      change Y.tag u.val.1 • u.val.2 = u.val.2
      rw [u.property.2, Y.fix])
  pow u := Y.pow _

abbrev delta := down (arrows Y N) N

def source : Nc N (Match Y N) → Nc N Y.space :=
  Quotient.lift (fun p : Match Y N => cls N p.val.1) fun p q h => by
    obtain ⟨⟨n,hn⟩, rfl⟩ := orbitRel_apply.mp h
    exact cls_smul N hn q.val.1

theorem source_smul (g : G) (d : Nc N (Match Y N)) :
    source Y N (g • d) = g • source Y N d := by
  obtain ⟨v,rfl⟩ := cls_surj N d
  rfl

def link (y z : Y.space) (e : cls N y = cls N z) (a : Y.tag y = Y.tag z) :
    Nc N (Match Y N) := cls N (⟨(y,z),e,a⟩ : Match Y N)

theorem link_source {y z : Y.space} {e a} :
    source Y N (link Y N y z e a) = cls N y := rfl

theorem link_tag {y z : Y.space} {e a} :
    (delta Y N).tag (link Y N y z e a) = QuotientGroup.mk' N (Y.tag y) := rfl

theorem link_smul (g : G) {y z : Y.space} {e a} :
    g • link Y N y z e a =
      link Y N (g • y) (g • z) (congrArg (g • ·) e) (by rw [Y.conj, Y.conj, a]) := rfl

theorem link_rep (y : Y.space) (d : Nc N (Match Y N)) (h : source Y N d = cls N y) :
    ∃ z, ∃ e a, link Y N y z e a = d := by
  obtain ⟨p,rfl⟩ := cls_surj N d
  obtain ⟨n,hn,hy⟩ := (cls_eq N).mp h.symm
  change n • p.val.1 = y at hy
  subst y
  exact ⟨n • p.val.2, (n • p).property.1, (n • p).property.2, cls_smul N hn p⟩

section
variable [IsMulCommutative N]

theorem link_inj {y z w : Y.space} {e a f c}
    (h : link Y N y z e a = link Y N y w f c) : z = w := by
  obtain ⟨n,hn,he⟩ := (cls_eq N).mp h
  have h₁ : n • y = y := congrArg (fun p : Match Y N => p.val.1) he
  have h₂ : n • w = z := congrArg (fun p : Match Y N => p.val.2) he
  obtain ⟨t,ht,hw⟩ := (cls_eq N).mp f.symm
  have heq : n * t = t * n := congrArg Subtype.val (mul_comm' (⟨n,hn⟩ : N) ⟨t,ht⟩)
  rw [← h₂, ← hw, ← mul_smul, heq, mul_smul, h₁]

theorem link_fixed (g : G) {y z : Y.space} {e a}
    (hy : g • y = y) (hd : g • link Y N y z e a = link Y N y z e a) :
    g • z = z := by
  rw [link_smul] at hd
  simp only [hy] at hd
  exact link_inj Y N hd

end

/-- Base on which the two compatibility problems will be compared. -/
abbrev Base := Nc N X.space × Nc N Y.space

abbrev Reduced := Pairs (down X N) (delta Y N)

instance reducedAction : MulAction G (Reduced X Y N) :=
  MulAction.compHom _ (QuotientGroup.mk' N)

theorem count_reduced :
    count G (Reduced X Y N) = count (G ⧸ N) (Reduced X Y N) := by
  apply change_group (QuotientGroup.mk' N) id (QuotientGroup.mk'_surjective N)
    Function.surjective_id (fun _ _ => rfl)
  rintro x _ rfl
  exact mem_orbit_self x

def oldBase : Pairs X Y →ₑ[(id : G → G)] Base X Y N where
  toFun p := (cls N p.val.1, cls N p.val.2)
  map_smul' _ _ := rfl

def newBase : Reduced X Y N →ₑ[(id : G → G)] Base X Y N where
  toFun p := (p.val.1, source Y N p.val.2)
  map_smul' g p := Prod.ext rfl (source_smul Y N g p.val.2)

abbrev Old (b₀ : Base X Y N) := Fibre (oldBase X Y N) b₀
abbrev New (b₀ : Base X Y N) := Fibre (newBase X Y N) b₀

theorem new_ext {b₀ : Base X Y N} {p q : New X Y N b₀}
    (hd : p.val.val.2 = q.val.val.2) : p = q :=
  Subtype.ext (Subtype.ext (Prod.ext
    (congrArg (fun b : Base X Y N => b.1) (p.property.trans q.property.symm)) hd))

theorem new_trivial {b₀ : Base X Y N} (n : stabilizer G b₀)
    (hn : n.val ∈ N) (p : New X Y N b₀) : n • p = p :=
  new_ext X Y N (trivial_smul N hn (p.val.val.2 : Nc N (Match Y N)))

section Slice

variable {X Y N} {b₀ : Base X Y N}
abbrev first (p : Old X Y N b₀) := p.val.val.1
abbrev last (p : Old X Y N b₀) := p.val.val.2
abbrev head (p : Old X Y N b₀) := Y.tag (last p)

theorem same_first (p q : Old X Y N b₀) : cls N (first p) = cls N (first q) :=
  congrArg (fun b : Base X Y N => b.1) (p.property.trans q.property.symm)

theorem same_last (p q : Old X Y N b₀) : cls N (last p) = cls N (last q) :=
  congrArg (fun b : Base X Y N => b.2) (p.property.trans q.property.symm)

def keep (p : Old X Y N b₀) : Subgroup (stabilizer G b₀) :=
  (stabilizer G (first p) ⊓ Subgroup.centralizer {head p}).comap (stabilizer G b₀).subtype

abbrev Slice (p : Old X Y N b₀) :=
  {q : Old X Y N b₀ // first q = first p ∧ head q = head p}

variable (p : Old X Y N b₀)

theorem mem_keep (g : stabilizer G b₀) : g ∈ keep p ↔
    first (g • p) = first p ∧ head (g • p) = head p := by
  rw [keep, Subgroup.mem_comap, Subgroup.mem_inf, mem_stabilizer_iff,
    Subgroup.mem_centralizer_singleton_iff]
  change _ ∧ Commute g.val (head p) ↔ _ ∧ Y.tag (g.val • last p) = head p
  rw [Y.conj, mul_inv_eq_iff_eq_mul]
  rfl

instance sliceAction : MulAction (keep p) (Slice p) where
  smul h q := ⟨h.val • q.val, by
    have e := (mem_keep p h.val).mp h.property
    constructor
    · change h.val.val • first q.val = first p
      rw [q.property.1]
      exact e.1
    · change Y.tag (h.val.val • last q.val) = _
      rw [Y.conj, show Y.tag (last q.val) = Y.tag (last p) from q.property.2, ← Y.conj]
      exact e.2⟩
  one_smul q := Subtype.ext (one_smul (stabilizer G b₀) q.val)
  mul_smul g h q := Subtype.ext (mul_smul g.val h.val q.val)

theorem last_fixed (o : Slice p) : X.tag (first p) • last o.val = last o.val := by
  exact (congrArg (fun x => X.tag x • last o.val) o.property.1.symm).trans o.val.val.property.1

def diff (o q : Slice p) : New X Y N b₀ := by
  let l := link Y N (last o.val) (last q.val) (same_last o.val q.val)
    (o.property.2.trans q.property.2.symm)
  refine ⟨⟨(cls N (first p), l), ?_⟩, ?_⟩
  · constructor
    · change X.tag (first p) • l = l
      unfold l
      rw [link_smul]
      simp only [last_fixed]
    · change cls N (head o.val • first p) = cls N (first p)
      rw [o.property.2]
      exact congrArg (cls N) p.val.property.2
  · change (cls N (first p), cls N (last o.val)) = b₀
    rw [same_last o.val p]
    exact p.property

theorem diff_equiv (h : keep p) (o q : Slice p) :
    diff p (h • o) (h • q) = h • diff p o q :=
  new_ext X Y N rfl

variable [IsMulCommutative N]

theorem diff_inj (o : Slice p) : Function.Injective (diff p o) := by
  intro q r h
  have he := congrArg (fun z : New X Y N b₀ => z.val.val.2) h
  simp only [diff] at he
  have hu : last q.val = last r.val := link_inj Y N he
  exact Subtype.ext (Subtype.ext (Subtype.ext
    (Prod.ext (q.property.1.trans r.property.1.symm) hu)))

theorem diff_surj (o : Slice p) : Function.Surjective (diff p o) := by
  intro u
  have ex : u.val.val.1 = cls N (first p) :=
    congrArg (fun b : Base X Y N => b.1) (u.property.trans p.property.symm)
  have ey : source Y N u.val.val.2 = cls N (last o.val) :=
    congrArg (fun b : Base X Y N => b.2) (u.property.trans o.val.property.symm)
  obtain ⟨z, e, h, hd⟩ := link_rep Y N (last o.val) u.val.val.2 ey
  have hx : X.tag (first p) • z = z := by
    apply link_fixed Y N (X.tag (first p)) (last_fixed p o) (e := e) (a := h)
    have hk : (down X N).tag u.val.val.1 • u.val.val.2 = u.val.val.2 :=
      u.val.property.1
    rw [ex, down_tag] at hk
    rw [hd]
    exact hk
  have hy : Y.tag z = head p := h.symm.trans o.property.2
  have hc : Compatible X Y (first p,z) := by
    refine ⟨hx, ?_⟩
    change Y.tag z • first p = first p
    rw [hy]
    exact p.val.property.2
  have hb : oldBase X Y N ⟨(first p,z),hc⟩ = b₀ := by
    change (cls N (first p), cls N z) = b₀
    rw [← e, same_last o.val p]
    exact p.property
  exact ⟨⟨⟨⟨(first p,z),hc⟩,hb⟩,rfl,hy⟩, new_ext X Y N hd⟩

variable [Finite G]

omit [Finite G] [IsMulCommutative N] in
theorem kernel_base {n : G} (hn : n ∈ N) (u : Base X Y N) :
    n ∈ stabilizer G u :=
  Prod.ext (trivial_smul N hn u.1) (trivial_smul N hn u.2)

theorem normalize_pair (cp : Nat.Coprime b (Nat.card N)) (q : Old X Y N b₀) :
    ∃ n : stabilizer G b₀, n.val ∈ N ∧ first (n • q) = first p ∧ head (n • q) = head p := by
  obtain ⟨r, hr, hx⟩ := (cls_eq N).mp (same_first p q)
  let u : stabilizer G b₀ := ⟨r, kernel_base hr _⟩
  let w := u • q
  have h₁ : first w = first p := hx
  have h₂ : head w * (head p)⁻¹ ∈ N := by
    rw [← div_eq_mul_inv]
    exact QuotientGroup.eq_iff_div_mem.mp
      (congrArg (down Y N).tag (same_last w p))
  have hs : head w ∈ stabilizer G (first p) := by
    rw [← h₁]
    exact w.val.property.2
  obtain ⟨t, ht, hf, he⟩ := align N (stabilizer G (first p)) cp
    (Y.pow (last p)) (Y.pow (last w)) h₂ p.val.property.2 hs
  let v : stabilizer G b₀ := ⟨t, kernel_base ht _⟩
  refine ⟨v * u, N.mul_mem ht hr, ?_, ?_⟩
  · rw [mul_smul]
    change t • first w = first p
    rw [h₁]
    exact hf
  · rw [mul_smul]
    change Y.tag (t • last w) = head p
    rw [Y.conj]
    exact he

include p in
theorem slice_bound (cp : Nat.Coprime b (Nat.card N)) :
    count (stabilizer G b₀) (Old X Y N b₀) ≤ count (stabilizer G b₀) (New X Y N b₀) := by
  refine section_le (fun v : Slice p => v.val) ?_ ?_ ?_
    (diff p) (fun o => ⟨diff_inj p o, diff_surj p o⟩) (diff_equiv p)
  · intro q
    obtain ⟨n, _, hn⟩ := normalize_pair p cp q
    exact ⟨⟨n • q, hn⟩, n⁻¹, inv_smul_smul n q⟩
  · exact fun h _ => ⟨h.val, rfl⟩
  · intro g v
    obtain ⟨n, hn, hh⟩ := normalize_pair p cp (g • p)
    have e : n * g ∈ keep p := by
      rw [mem_keep, mul_smul]
      exact hh
    exact ⟨⟨n * g, e⟩, (mul_smul n g v).trans (new_trivial X Y N n hn _)⟩

end Slice

/-- Passing to the quotient cannot decrease the number of simultaneous
orbits of compatible pairs, provided the second label has coprime order. -/
theorem global_step [Finite G] [IsMulCommutative N] (cp : Nat.Coprime b (Nat.card N)) :
    count G (Pairs X Y) ≤ count (G ⧸ N) (Reduced X Y N) := by
  rw [← count_reduced]
  apply fibre_comparison (oldBase X Y N) (newBase X Y N)
  intro b₀
  rcases isEmpty_or_nonempty (Old X Y N b₀) with empty | p
  · change Nat.card (Quotient (orbitRel _ (Old X Y N b₀))) ≤ _
    simp
  exact slice_bound (Classical.choice p) cp

/-- Interchanging the two blocks interchanges the coordinates. -/
theorem swap_le : count G (Pairs X Y) ≤ count G (Pairs Y X) := by
  let i : Pairs Y X → Pairs X Y :=
    fun q => ⟨q.val.swap, q.property.2, q.property.1⟩
  apply image_le i
  · intro p
    exact ⟨⟨p.val.swap, p.property.2, p.property.1⟩, rfl⟩
  · exact fun _ _ => rfl

abbrev bar (A : Subgroup G) := A.map (QuotientGroup.mk' N)

theorem local_kernel (A : Subgroup G) (hN : N ≤ A) :
    count A (Local A X) = count (bar N A) (Local (bar N A) (down X N)) := by
  let f : Local A X → Local (bar N A) (down X N) := fun x =>
    ⟨cls N x.val, Subgroup.mem_map_of_mem (QuotientGroup.mk' N) x.property⟩
  refine change_group _ f (MonoidHom.subgroupMap_surjective (QuotientGroup.mk' N) A)
    ?_ (fun _ _ => rfl) ?_
  · rintro ⟨u,hu⟩
    obtain ⟨z,rfl⟩ := cls_surj N (Z := X.space) u
    obtain ⟨r, hr, he⟩ := Subgroup.mem_map.mp hu
    have e : r⁻¹ * X.tag z ∈ N := QuotientGroup.eq.mp he
    have hz : X.tag z ∈ A := by
      simpa only [mul_inv_cancel_left] using A.mul_mem hr (hN e)
    exact ⟨⟨z,hz⟩,rfl⟩
  · intro u v h
    have e : cls N u.val = cls N v.val := congrArg Subtype.val h
    obtain ⟨n,hn,he⟩ := (cls_eq N).mp e
    exact ⟨⟨n,hN hn⟩, Subtype.ext he⟩

section LocalComparison

variable (B : Subgroup G)

abbrev ArrowsAt := Local (bar N B) (delta Y N)

instance arrowsAction : MulAction B (ArrowsAt Y N B) :=
  MulAction.compHom _ ((QuotientGroup.mk' N).subgroupMap B)

theorem count_arrows :
    count B (ArrowsAt Y N B) = count (bar N B) (ArrowsAt Y N B) := by
  apply change_group _ id (MonoidHom.subgroupMap_surjective (QuotientGroup.mk' N) B)
    Function.surjective_id (fun _ _ => rfl)
  rintro x _ rfl
  exact mem_orbit_self x

def oldProj : Local B Y →ₑ[(id : B → B)] Nc N Y.space where
  toFun u := cls N u.val
  map_smul' _ _ := rfl

def newProj : ArrowsAt Y N B →ₑ[(id : B → B)] Nc N Y.space where
  toFun u := source Y N u.val
  map_smul' g _ := source_smul Y N g.val _

abbrev Yold (u : Nc N Y.space) := Fibre (oldProj Y N B) u
abbrev Ynew (u : Nc N Y.space) := Fibre (newProj Y N B) u

variable {Y N B} {u : Nc N Y.space}

abbrev pt (v : Yold Y N B u) := v.val.val
abbrev vec (v : Ynew Y N B u) : Nc N (Match Y N) := v.val.val

theorem same_pt (v w : Yold Y N B u) : cls N (pt v) = cls N (pt w) :=
  v.property.trans w.property.symm

theorem vec_ext {v w : Ynew Y N B u} (h : vec v = vec w) : v = w :=
  Subtype.ext (Subtype.ext h)

theorem tag_unique (cp : Nat.Coprime (Nat.card B) (Nat.card N)) (v w : Yold Y N B u) :
    Y.tag (pt v) = Y.tag (pt w) := by
  have hd : Disjoint B N := Subgroup.disjoint_of_coprime_natCard cp
  have hn : Y.tag (pt v) / Y.tag (pt w) ∈ N :=
    QuotientGroup.eq_iff_div_mem.mp (congrArg (down Y N).tag (same_pt v w))
  exact div_eq_one.mp (Subgroup.disjoint_def.mp hd
    (B.div_mem v.val.property w.val.property) hn)

variable (cp : Nat.Coprime (Nat.card B) (Nat.card N))

def difference (cp : Nat.Coprime (Nat.card B) (Nat.card N)) (v w : Yold Y N B u) :
    Ynew Y N B u :=
  ⟨⟨link Y N (pt v) (pt w) (same_pt v w) (tag_unique cp v w),
    Subgroup.mem_map_of_mem (QuotientGroup.mk' N) v.val.property⟩, v.property⟩

theorem equiv_diff (h : stabilizer B u) (v w : Yold Y N B u) :
    difference cp (h • v) (h • w) = h • difference cp v w :=
  vec_ext rfl

variable [IsMulCommutative N]

theorem bij_diff (v : Yold Y N B u) : Function.Bijective (difference cp v) := by
  constructor
  · intro w z e
    have he := congrArg vec e
    simp only [vec, difference] at he
    exact Subtype.ext (Subtype.ext (link_inj Y N he))
  · intro d
    have hd : source Y N (vec d) = cls N (pt v) := d.property.trans v.property.symm
    obtain ⟨z,e,hz,he⟩ := link_rep Y N (pt v) (vec d) hd
    have hmem : Y.tag z ∈ B := hz ▸ show Y.tag (pt v) ∈ B from v.val.property
    exact ⟨⟨⟨z,hmem⟩,e.symm.trans v.property⟩, vec_ext he⟩

variable [Finite G] (cop : Nat.Coprime b (Nat.card N)) (dvd : Nat.card B ∣ b)

omit [Finite G] in
theorem power_in_block (dvd : Nat.card B ∣ b) {g : G} (hg : g ∈ B) : g ^ b = 1 := by
  have h : (⟨g,hg⟩ : B) ^ b = 1 := orderOf_dvd_iff_pow_eq_one.mp
    (dvd_trans (orderOf_dvd_natCard _) dvd)
  exact congrArg Subtype.val h

include cop dvd in
theorem lift_in_block (w : Ynew Y N B u) : Nonempty (Yold Y N B u) := by
  obtain ⟨p, hp⟩ := cls_surj N (vec w)
  have hy : QuotientGroup.mk' N (Y.tag p.val.1) ∈ bar N B := by
    have et : QuotientGroup.mk' N (Y.tag p.val.1) = (delta Y N).tag w.val.val :=
      congrArg (delta Y N).tag hp
    exact et.symm ▸ w.val.property
  obtain ⟨x, hx, he⟩ := Subgroup.mem_map.mp hy
  have hn : Y.tag p.val.1 * x⁻¹ ∈ N :=
    by rw [← div_eq_mul_inv]; exact QuotientGroup.eq_iff_div_mem.mp he.symm
  obtain ⟨n, hn, _, e⟩ := align N ⊤ cop (power_in_block dvd hx) (Y.pow p.val.1)
    hn (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hw : cls N p.val.1 = u :=
    (congrArg (source Y N) hp).trans w.property
  exact ⟨⟨⟨n • p.val.1, by rw [Y.conj, e]; exact hx⟩, (cls_smul N hn _).trans hw⟩⟩

include cp cop dvd in
theorem point_fixed (v : Yold Y N B u) (h : stabilizer B u) :
    ∃ z : Yold Y N B u, h • z = z := by
  let g : G := h.val.val
  obtain ⟨n,hn,he⟩ := (cls_eq N).mp (same_pt (h • v) v)
  change n • pt v = g • pt v at he
  have hfix : Y.tag (g • pt v) = Y.tag (pt v) := tag_unique cp (h • v) v
  let S := Subgroup.centralizer ({Y.tag (pt v)} : Set G)
  have hs {r : G} (hr : Y.tag (r • pt v) = Y.tag (pt v)) : r ∈ S := by
    rw [Y.conj, mul_inv_eq_iff_eq_mul] at hr
    exact Subgroup.mem_centralizer_singleton_iff.mpr hr
  obtain ⟨t,ht,hts,hf⟩ := fixed_translate_in N cop (power_in_block dvd h.val.property)
    hn S (hs hfix) (hs (by rw [he, hfix])) he.symm
  have hmem : Y.tag (t • pt v) ∈ B := by
    rw [Y.conj, mul_inv_eq_iff_eq_mul.mpr
      (Subgroup.mem_centralizer_singleton_iff.mp hts).eq]
    exact v.val.property
  exact ⟨⟨⟨t • pt v,hmem⟩, (cls_smul N ht _).trans v.property⟩, Subtype.ext (Subtype.ext hf)⟩

include cp cop dvd in
theorem local_point (u : Nc N Y.space) :
    count (stabilizer B u) (Ynew Y N B u) ≤ count (stabilizer B u) (Yold Y N B u) := by
  by_cases non : Nonempty (Ynew Y N B u)
  · let v := Classical.choice (lift_in_block cop dvd (Classical.choice non))
    let := Fintype.ofFinite (stabilizer B u)
    apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := stabilizer B u))
    rw [← burnside, ← burnside]
    apply Finset.sum_le_sum
    intro g _
    obtain ⟨z, hz⟩ := point_fixed cp cop dvd v g
    exact (Nat.card_congr (fixedEquiv (difference cp) (bij_diff cp) (equiv_diff cp)
      (g := g) ⟨z,hz⟩)).symm.le
  · have : IsEmpty (Ynew Y N B u) := not_nonempty_iff.mp non
    simp [count]

end LocalComparison

theorem local_coprime [Finite G] [IsMulCommutative N] (B : Subgroup G)
    (cop : Nat.Coprime b (Nat.card N)) (dvd : Nat.card B ∣ b) :
    count (bar N B) (Local (bar N B) (delta Y N)) ≤ count B (Local B Y) := by
  rw [← count_arrows]
  exact fibre_comparison (newProj Y N B) (oldProj Y N B)
    (local_point (cop.of_dvd_left dvd) cop dvd)

/-- The orbit comparison, keeping the two exponent bounds independent
of the orders of the factors in later quotients. -/
def Bound (A B : Subgroup G) (a b : ℕ) : Prop :=
  ∀ (X : Label G a) (Y : Label G b),
    count G (Pairs X Y) ≤ count A (Local A X) * count B (Local B Y)

theorem Bound.flip {A B : Subgroup G} (h : Bound A B a b) : Bound B A b a := by
  intro Y X
  rw [Nat.mul_comm]
  exact (swap_le Y X).trans (h X Y)

theorem descend [Finite G] [IsMulCommutative N]
    {A B : Subgroup G} (incl : N ≤ A) (cp : Nat.Coprime a b)
    (da : Nat.card A ∣ a) (db : Nat.card B ∣ b)
    (ih : Bound (bar N A) (bar N B) a b) : Bound A B a b := by
  intro X Y
  have cop := cp.symm.of_dvd_right (dvd_trans (Subgroup.card_dvd_of_le incl) da)
  apply (global_step X Y N cop).trans
  apply (ih (down X N) (delta Y N)).trans
  rw [local_kernel X N A incl]
  exact Nat.mul_le_mul_left _ (local_coprime Y N B cop db)

theorem local_trivial [Subsingleton G] (A : Subgroup G) :
    Nat.card X.space ≤ count A (Local A X) := by
  have all (x : X.space) : X.tag x ∈ A := Subsingleton.elim (1 : G) (X.tag x) ▸ A.one_mem
  let f : X.space → Quotient (orbitRel A (Local A X)) :=
    fun x => Quotient.mk _ ⟨x,all x⟩
  apply Nat.card_le_card_of_injective f
  intro x y h
  obtain ⟨g,hg⟩ := orbitRel_apply.mp (Quotient.exact h)
  change g • (⟨y,all y⟩ : Local A X) = ⟨x,all x⟩ at hg
  rw [Subsingleton.elim g 1, one_smul] at hg
  exact (congrArg Subtype.val hg).symm

theorem trivial_bound [Subsingleton G] (A B : Subgroup G) : Bound A B a b := by
  intro X Y
  apply (Nat.card_le_card_of_surjective _ Quotient.mk_surjective).trans
  apply (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
  rw [Nat.card_prod]
  exact Nat.mul_le_mul (local_trivial X A) (local_trivial Y B)

/-- Orbit bound for arbitrary compatible labelled sets in the solvable case. -/
theorem solvable_bound {G : Type} [Group G] [Finite G] [Group.IsSolvable G] (A B : Subgroup G)
    (cp : Nat.Coprime a b) (da : Nat.card A ∣ a) (db : Nat.card B ∣ b)
    (fac : ∀ g : G, ∃ x ∈ A, ∃ y ∈ B, x * y = g) : Bound A B a b := by
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | ind m ind =>
  rcases subsingleton_or_nontrivial G with sub | non
  · exact trivial_bound A B
  obtain ⟨D,hD,hc,hd,hside⟩ := exists_piece A B (cp.of_dvd da db) fac
  have hfac : ∀ g : G ⧸ D, ∃ x ∈ bar D A, ∃ y ∈ bar D B, x * y = g := by
    intro g
    obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective D g
    obtain ⟨x,hx,y,hy,rfl⟩ := fac z
    exact ⟨_, Subgroup.mem_map_of_mem (QuotientGroup.mk' D) hx, _,
      Subgroup.mem_map_of_mem (QuotientGroup.mk' D) hy, (map_mul _ _ _).symm⟩
  have hm : Nat.card (G ⧸ D) < m := by
    rw [← hn, D.card_eq_card_quotient_mul_card_subgroup]
    simpa only [mul_one] using mul_lt_mul_of_pos_left
      ((D.one_lt_card_iff_ne_bot).mpr hd) (Nat.card_pos (α := G ⧸ D))
  have ih := ind _ hm (bar D A) (bar D B)
    ((A.card_map_dvd _).trans da) ((B.card_map_dvd _).trans db) hfac rfl
  rcases hside with h | h
  · exact descend D h cp da db ih
  · exact (descend D h cp.symm db da ih.flip).flip

section Application

/-- Project orbits to conjugacy classes using a conjugation-equivariant map. -/
private def classProjection {H U : Type} [Group H] [MulAction H U]
    (f : U → H) (hf : ∀ (h : H) u, f (h • u) = h * f u * h⁻¹) :
    Quotient (orbitRel H U) → ConjClasses H :=
  Quotient.lift (fun u => ConjClasses.mk (f u)) fun x y e => by
    obtain ⟨h, rfl⟩ := orbitRel_apply.mp e
    exact (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨h, (hf h y).symm⟩)).symm

private theorem classProjection_surj {H U : Type} [Group H] [MulAction H U]
    (f : U → H) (hf : ∀ (h : H) u, f (h • u) = h * f u * h⁻¹)
    (surj : Function.Surjective f) : Function.Surjective (classProjection f hf) := by
  intro q
  obtain ⟨h, rfl⟩ := ConjClasses.mk_surjective q
  obtain ⟨u, rfl⟩ := surj h
  exact ⟨Quotient.mk _ u, rfl⟩

private abbrev rootAction (G : Type) [Group G] (a : ℕ) :
    MulAction G {x : G // x ^ a = 1} where
  smul g x := ⟨g * x.val * g⁻¹, by rw [conj_pow, x.property, mul_one, mul_inv_cancel]⟩
  one_smul x := Subtype.ext (by change (1 : G) * x.val * 1⁻¹ = x.val; simp)
  mul_smul g h x := Subtype.ext (by
    change g * h * x.val * (g*h)⁻¹ = g * (h * x.val * h⁻¹) * g⁻¹
    simp only [mul_inv_rev, mul_assoc])

private def rootLabel (G : Type) [Group G] [Finite G] (a : ℕ) : Label G a where
  space := {x : G // x ^ a = 1}
  act := rootAction G a
  tag := Subtype.val
  conj _ _ := rfl
  fix x := Subtype.ext (mul_inv_cancel_right x.val x.val)
  pow x := x.property

/-- On the subgroup every element satisfies its own cardinality bound. -/
private theorem localRootCount {G : Type} [Group G] [Finite G] (A : Subgroup G) :
    count A (Local A (rootLabel G (Nat.card A))) = Nat.card (ConjClasses A) := by
  let f : Local A (rootLabel G (Nat.card A)) → A := fun x => ⟨x.val.val, x.property⟩
  have equiv (g : A) (x) : f (g • x) = g * f x * g⁻¹ := rfl
  have surj : Function.Surjective f := by
    intro x
    have hp : x.val ^ Nat.card A = 1 :=
      congrArg Subtype.val (pow_card_eq_one' (x := x))
    exact ⟨⟨⟨x.val, hp⟩, x.property⟩, rfl⟩
  have inj : Function.Injective f := by
    intro x y e
    exact Subtype.ext (Subtype.ext (congrArg (fun u : A => u.val) e))
  refine Nat.card_congr (Equiv.ofBijective (classProjection f equiv)
    ⟨?_, classProjection_surj f equiv surj⟩)
  intro p q
  induction p using Quotient.inductionOn with
  | _ x =>
    induction q using Quotient.inductionOn with
    | _ y =>
      intro h
      change ConjClasses.mk (f x) = ConjClasses.mk (f y) at h
      obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h.symm)
      exact Quotient.sound (orbitRel_apply.mpr ⟨g, inj ((equiv g y).trans hg)⟩)

/-- Bézout powers give a commuting lift of every element of the ambient group. -/
private theorem classCount_le_pairs {G : Type} [Group G] [Finite G] {a b : ℕ}
    (hcard : Nat.card G = a * b) (cop : Nat.Coprime a b) :
    Nat.card (ConjClasses G) ≤ count G (Pairs (rootLabel G a) (rootLabel G b)) := by
  let f : Pairs (rootLabel G a) (rootLabel G b) → G := fun p => p.val.1.val * p.val.2.val
  have equiv (g : G) (p) : f (g • p) = g * f p * g⁻¹ := conj_mul
  apply Nat.card_le_card_of_surjective (classProjection f equiv)
  apply classProjection_surj f equiv
  intro g
  let x := (g ^ b) ^ b.gcdA a
  let y := (g ^ a) ^ b.gcdB a
  have hx : x ^ a = 1 := by
    unfold x
    rw [← zpow_natCast, zpow_comm, zpow_natCast, ← pow_mul, Nat.mul_comm b a,
      ← hcard, pow_card_eq_one', one_zpow]
  have hy : y ^ b = 1 := by
    unfold y
    rw [← zpow_natCast, zpow_comm, zpow_natCast, ← pow_mul, ← hcard,
      pow_card_eq_one', one_zpow]
  have commute : Commute x y := ((Commute.refl g).pow_pow b a).zpow_zpow _ _
  have prod : x * y = g := by
    have e := congrArg (fun m : ℤ => g ^ m) (b.gcd_eq_gcd_ab a)
    rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, zpow_natCast,
      cop.symm.gcd_eq_one, pow_one] at e
    exact e.symm
  exact ⟨⟨(⟨x, hx⟩, ⟨y, hy⟩), Subtype.ext (mul_inv_eq_iff_eq_mul.mpr commute.eq),
    Subtype.ext (mul_inv_eq_iff_eq_mul.mpr commute.symm.eq)⟩, prod⟩

/-- The universal two-label orbit bound implies the subgroup class bound. -/
theorem class_bound {G : Type} [Group G] [Finite G] (A B : Subgroup G)
    (hcard : Nat.card G = Nat.card A * Nat.card B)
    (cop : Nat.Coprime (Nat.card A) (Nat.card B))
    (step : ∀ (X : Label G (Nat.card A)) (Y : Label G (Nat.card B)),
      count G (Pairs X Y) ≤ count A (Local A X) * count B (Local B Y)) :
    Nat.card (ConjClasses G) ≤ Nat.card (ConjClasses A) * Nat.card (ConjClasses B) := by
  have h := step (rootLabel G (Nat.card A)) (rootLabel G (Nat.card B))
  rw [localRootCount A, localRootCount B] at h
  exact (classCount_le_pairs hcard cop).trans h

end Application

/-- Kazarin–Sangroniz, Kourovka 14.44, for all finite solvable groups. -/
theorem solvable_classes {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    (A B : Subgroup G) (cop : Nat.Coprime (Nat.card A) (Nat.card B))
    (fac : ∀ g : G, ∃ x ∈ A, ∃ y ∈ B, x * y = g) :
    Nat.card (ConjClasses G) ≤ Nat.card (ConjClasses A) * Nat.card (ConjClasses B) :=
  class_bound A B (card_eq_mul A B cop fac) cop (solvable_bound A B cop dvd_rfl dvd_rfl fac)

end HallPair

end SolvableClassProduct

theorem Conjectures.Kourovka.SolvableCoprimeClassBound : (by
  classical
  exact
    ∀ (G : Type) [Group G] [Finite G] [Group.IsSolvable G] (A B : Subgroup G),
      Nat.Coprime (Nat.card A) (Nat.card B) →
      (∀ g : G, ∃ x ∈ A, ∃ y ∈ B, x * y = g) →
      Nat.card (ConjClasses G) ≤ Nat.card (ConjClasses A) * Nat.card (ConjClasses B)) := by
  exact fun G _ _ _ => SolvableClassProduct.HallPair.solvable_classes (G := G)
