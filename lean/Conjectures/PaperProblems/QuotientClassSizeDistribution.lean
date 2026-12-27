import Mathlib

/-!
# Conjugacy class multiplicities under a surjection

Background on fibre sums: Marco Damele, arXiv:2612.05453v1, Lemma 6.
For general fixed point principles compare D. G. Higman, Remarks on splitting
extensions (1954), Theorem 4, and M. C. Burkhart, arXiv:2308.12286, Theorem 1.
For the question of controlling all quotient multiplicities see H. N. Nguyen,
arXiv:1102.4107, Theorem D. The distribution bound here is an independent
derivation. We prove the coprime lifting step directly.
-/

noncomputable section

namespace QuotientProfile

open ConjClasses Finset

variable {G H : Type*} [Group G] [Group H]

abbrev classSize (g : G) : ℕ := Nat.card (conjugatesOf g)

abbrev cen (g : G) := Subgroup.centralizer ({g} : Set G)

theorem classSize_eq_index (x : G) : classSize x = (cen x).index := by
  rw [classSize, Nat.card_coe_set_eq, cen, Subgroup.index_centralizer_eq_ncard]

section
variable (f : G →* H) (hf : Function.Surjective f)

/-- Choose coordinates on every fibre of a surjection, keeping the image as first coordinate. -/
def split (hf : Function.Surjective f) : G ≃ H × f.ker :=
  (Subgroup.groupEquivQuotientProdSubgroup (s := f.ker)).trans
    (Equiv.prodCongr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv (Equiv.refl _))

/-- The source classes mapping to a given target class. -/
abbrev Above (c : ConjClasses H) := {a : ConjClasses G // ConjClasses.map f a = c}

/-- The source elements in the union of these classes have product coordinates. -/
def aboveEquiv (hf : Function.Surjective f) (c : ConjClasses H) :
    (Σ a : Above f c, a.val.carrier) ≃ c.carrier × f.ker := by
  let p : (Σ a : Above f c, a.val.carrier) → c.carrier × f.ker := fun z =>
    (⟨f z.2.val, mem_carrier_iff_mk_eq.mpr
      ((congrArg (ConjClasses.map f) (mem_carrier_iff_mk_eq.mp z.2.property)).trans
        z.1.property)⟩, (split f hf z.2.val).2)
  apply Equiv.ofBijective p
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨x, hx⟩⟩ ⟨⟨b, hb⟩, ⟨y, hy⟩⟩ e
    have hxy : x = y := (split f hf).injective (Prod.ext
      (congrArg (fun t : c.carrier × f.ker => t.1.val) e)
      (congrArg (fun t : c.carrier × f.ker => t.2) e))
    subst y
    have hab : a = b :=
      (mem_carrier_iff_mk_eq.mp hx).symm.trans (mem_carrier_iff_mk_eq.mp hy)
    subst b
    rfl
  · rintro ⟨y, k⟩
    let x := (split f hf).symm (y.val, k)
    have eq : split f hf x = (y.val, k) := (split f hf).apply_symm_apply _
    have hx : f x = y.val := congrArg Prod.fst eq
    have h : ConjClasses.map f (ConjClasses.mk x) = c := by
      change ConjClasses.mk (f x) = c
      rw [hx]
      exact mem_carrier_iff_mk_eq.mp y.property
    exact ⟨⟨⟨ConjClasses.mk x, h⟩, ⟨x, mem_carrier_mk⟩⟩,
      Prod.ext (Subtype.ext hx) (congrArg (fun z : H × f.ker => z.2) eq)⟩

variable [Finite G]

/-- Integral version of the quotient class identity. -/
theorem sum_classSizes (hf : Function.Surjective f) (c : ConjClasses H)
    [Fintype (Above f c)] :
    ∑ a : Above f c, Nat.card a.val.carrier = Nat.card c.carrier * Nat.card f.ker := by
  have e := Nat.card_congr (aboveEquiv f hf c)
  rwa [Nat.card_sigma, Nat.card_prod] at e

end

/-- A normal subgroup whose order is coprime to a relative index lies inside
the corresponding subgroup. The ambient group need not be the whole group. -/
theorem normal_le_of_coprime [Finite G] (A N K : Subgroup G) [N.Normal]
    (ha : A ≤ K) (hn : N ≤ K) (hc : Nat.Coprime (A.relIndex K) (Nat.card N)) :
    N ≤ A := by
  have h : A.relIndex N ∣ A.relIndex K := by
    have eq := Subgroup.relIndex_mul_relIndex N (A ⊔ N) K le_sup_right (sup_le ha hn)
    rw [Subgroup.relIndex_sup_right] at eq
    have swap := (A.relIndex_inf_mul_relIndex N K).trans (by
      rw [inf_comm, ← N.relIndex_inf_mul_relIndex A K])
    rw [inf_of_le_left hn, inf_of_le_left ha, ← eq] at swap
    refine ⟨(A ⊔ N).relIndex K, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos (N.relIndex_dvd_card A) Nat.card_pos)
    exact swap.symm.trans (by ac_rfl)
  exact Subgroup.relIndex_eq_one.mp
    ((Nat.Coprime.of_dvd_left h hc).eq_one_of_dvd (A.relIndex_dvd_card N))

private theorem conj_fixed {g z : G} : MulAut.conj g z = z ↔ Commute g z := by
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
  rfl

private theorem conjs_fixed_prod {ι : Type*} [Fintype ι]
    (p : ι → G) (hc : ((univ : Finset ι) : Set ι).Pairwise (Function.onFun Commute p))
    (e : Equiv.Perm ι) (a : G) (he : ∀ i, MulAut.conj a (p i) = p (e i)) :
    Commute a (univ.noncommProd p hc) := by
  apply conj_fixed.mp
  unfold Finset.noncommProd
  rw [Multiset.map_noncommProd]
  have hm : (univ.val.map p).map (MulAut.conj a) = univ.val.map p := by
    have h : univ.val.map e = univ.val := congrArg Finset.val (map_univ_equiv e)
    rw [Multiset.map_map, show (MulAut.conj a) ∘ p = p ∘ e from funext he,
        ← Multiset.map_map, h]
  congr 1

abbrev localGroup (f : G →* H) (g : G) := (cen (f g)).comap f

abbrev ratio (f : G →* H) (g : G) := (cen g).relIndex (localGroup f g)

lemma cen_le_local (f : G →* H) (g : G) : cen g ≤ localGroup f g := by
  intro a ha
  exact Subgroup.mem_centralizer_singleton_iff.mpr
    ((Subgroup.mem_centralizer_singleton_iff.mp ha).map f)

lemma ker_le_local (f : G →* H) (g : G) : f.ker ≤ localGroup f g := by
  intro a ha
  change f a ∈ cen (f g)
  rw [show f a = 1 from ha]
  exact Subgroup.one_mem _

theorem ratio_mul (f : G →* H) (hf : Function.Surjective f) (g : G) :
    ratio f g * classSize (f g) = classSize g := by
  rw [classSize_eq_index, classSize_eq_index, ← (cen (f g)).index_comap_of_surjective hf]
  exact Subgroup.relIndex_mul_index (cen_le_local f g)

private theorem conj_proj (f : G →* H) (g : G) (a : localGroup f g) :
    f (MulAut.conj a.val g) = f g := by
  rw [MulAut.conj_apply, map_mul, map_mul, map_inv]
  exact conj_fixed.mpr (Subgroup.mem_centralizer_singleton_iff.mp a.property)

private theorem fixed_ker_conj (f : G →* H) (g a : G) (hk : f.ker ≤ cen g) :
    f.ker ≤ cen (MulAut.conj a g) := by
  intro z hz
  have hx : a⁻¹ * z * a ∈ f.ker := by
    change f _ = 1
    rw [map_mul, map_mul, map_inv, show f z = 1 from hz, mul_one, inv_mul_cancel]
  have eq := (Subgroup.mem_centralizer_singleton_iff.mp (hk hx)).map (MulAut.conj a)
  rwa [show MulAut.conj a (a⁻¹ * z * a) = z by rw [MulAut.conj_apply]; group,
    ← Subgroup.mem_centralizer_singleton_iff] at eq

/-- All these orbit elements commute. Their quotients belong to the kernel. -/
private theorem commute_lifts (f : G →* H) {x y : G}
    (hx : f.ker ≤ cen x) (e : f x = f y) : Commute x y := by
  have h : x⁻¹ * y ∈ f.ker := by
    change f _ = 1
    rw [map_mul, map_inv, e, inv_mul_cancel]
  have c := (Subgroup.mem_centralizer_singleton_iff.mp (hx h)).symm
  simpa only [mul_inv_cancel_left] using (Commute.refl x).mul_right c

private theorem fixed_power (f : G →* H) (g : G) (hk : f.ker ≤ cen g)
    (a : localGroup f g) : Commute a.val (g ^ Nat.card f.ker) := by
  apply conj_fixed.mp
  let u := MulAut.conj a.val g * g⁻¹
  have hu : u ∈ f.ker := by
    change f (_ * _) = 1
    rw [map_mul, conj_proj, map_inv, mul_inv_cancel]
  have pow : u ^ Nat.card f.ker = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (f.ker.orderOf_dvd_natCard hu)
  have h := (Subgroup.mem_centralizer_singleton_iff.mp (hk hu)).mul_pow (Nat.card f.ker)
  rw [show u * g = MulAut.conj a.val g by unfold u; group, pow, one_mul] at h
  rw [map_pow, h]

abbrev liftSpace (f : G →* H) (g : G) :=
  localGroup f g ⧸ (cen g).subgroupOf (localGroup f g)

private def orbitTerm (f : G →* H) (g : G) (i : liftSpace f g) : G :=
  MulAut.conj (Quotient.out i).val g

private theorem orbitTerm_mk (f : G →* H) (g : G) (a : localGroup f g) :
    orbitTerm f g (QuotientGroup.mk a) = MulAut.conj a.val g := by
  let b := Quotient.out (QuotientGroup.mk a : liftSpace f g)
  have h : a⁻¹ * b ∈ (cen g).subgroupOf (localGroup f g) :=
    QuotientGroup.eq.mp (Quotient.out_eq (QuotientGroup.mk a : liftSpace f g)).symm
  have k : Commute (a.val⁻¹ * b.val) g := Subgroup.mem_centralizer_singleton_iff.mp h
  apply (MulAut.conj a.val⁻¹).injective
  change MulAut.conj a.val⁻¹ (MulAut.conj b.val g) = _
  simp only [MulAut.conj_apply]
  calc
    _ = MulAut.conj (a.val⁻¹ * b.val) g := by simp only [MulAut.conj_apply]; group
    _ = g := conj_fixed.mpr k
    _ = _ := by group

private theorem orbitTerm_action (f : G →* H) (g : G) (a : localGroup f g)
    (i : liftSpace f g) :
    MulAut.conj a.val (orbitTerm f g i) = orbitTerm f g (a • i) := by
  refine QuotientGroup.induction_on i fun b => ?_
  change MulAut.conj a.val (orbitTerm f g (QuotientGroup.mk b)) =
    orbitTerm f g (QuotientGroup.mk (a * b))
  rw [orbitTerm_mk, orbitTerm_mk]
  simp only [Subgroup.coe_mul, MulAut.conj_apply]
  group

private theorem orbit_norm [Finite G] (f : G →* H) (g : G) (hk : f.ker ≤ cen g) :
    ∃ y : G, f y = f g ^ ratio f g ∧ localGroup f g ≤ cen y := by
  classical
  let _ : Fintype (liftSpace f g) := Fintype.ofFinite _
  have hc : ((univ : Finset (liftSpace f g)) : Set (liftSpace f g)).Pairwise
      (Function.onFun Commute (orbitTerm f g)) := by
    intro i _ j _ _
    exact commute_lifts f (fixed_ker_conj f g (Quotient.out i).val hk)
      ((conj_proj f g (Quotient.out i)).trans (conj_proj f g (Quotient.out j)).symm)
  refine ⟨univ.noncommProd (orbitTerm f g) hc, ?_, ?_⟩
  · rw [Finset.map_noncommProd]
    erw [Finset.noncommProd_eq_pow_card univ (fun i => f (orbitTerm f g i)) _ (f g)
        (fun i _ => conj_proj f g (Quotient.out i)), card_univ, ← Nat.card_eq_fintype_card]
    rfl
  · intro a ha
    exact Subgroup.mem_centralizer_singleton_iff.mpr (conjs_fixed_prod (orbitTerm f g)
      hc (MulAction.toPerm (⟨a, ha⟩ : localGroup f g)) a (orbitTerm_action f g ⟨a, ha⟩))

/-- A coprime orbit above a given element implies a fixed point in that fibre.
No structural assumption on the kernel is required. -/
theorem fixed_lift_of_coprime [Finite G] (f : G →* H) (g : G)
    (cop : Nat.Coprime (ratio f g) (Nat.card f.ker)) :
    ∃ z : G, f z = f g ∧ cen z = localGroup f g := by
  have hk := normal_le_of_coprime (cen g) f.ker (localGroup f g)
    (cen_le_local f g) (ker_le_local f g) cop
  obtain ⟨y, hy, hc⟩ := orbit_norm f g hk
  let b := ratio f g
  let n := Nat.card f.ker
  let z := y ^ b.gcdA n * (g ^ n) ^ b.gcdB n
  have hz : f z = f g := by
    have h : (1 : ℤ) = (b : ℤ) * b.gcdA n + (n : ℤ) * b.gcdB n := by
      rw [← Nat.gcd_eq_gcd_ab, show b.gcd n = 1 from cop, Int.natCast_one]
    unfold z
    rw [map_mul, map_zpow, map_zpow, map_pow, hy, ← zpow_natCast, ← zpow_natCast,
        ← zpow_mul, ← zpow_mul, ← zpow_add]
    change f g ^ ((b : ℤ) * b.gcdA n + (n : ℤ) * b.gcdB n) = _
    rw [← h, zpow_one]
  refine ⟨z, hz, le_antisymm ?_ ?_⟩
  · have h := cen_le_local f z
    unfold localGroup at *
    rwa [hz] at h
  · intro a ha
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    exact ((Subgroup.mem_centralizer_singleton_iff.mp (hc ha)).zpow_right _).mul_right
      ((fixed_power f g hk ⟨a, ha⟩).zpow_right _)

theorem same_size_lift_of_coprime [Finite G] (f : G →* H)
    (hf : Function.Surjective f) (g : G) (cop : Nat.Coprime (ratio f g) (Nat.card f.ker)) :
    ∃ z : G, f z = f g ∧ classSize z = classSize (f g) := by
  obtain ⟨z, hz, eq⟩ := fixed_lift_of_coprime f g cop
  refine ⟨z, hz, ?_⟩
  rw [classSize_eq_index, classSize_eq_index, eq]
  exact (cen (f g)).index_comap_of_surjective hf

/-- Multiplicity of the given conjugacy class size. -/
def multiplicity (G : Type*) [Group G] (s : ℕ) :=
  Nat.card {c : ConjClasses G // Nat.card c.carrier = s}

/-- The only intermediate ratios which need to be counted. -/
def badRatios (n : ℕ) := ((range n).filter fun k => ¬ n.Coprime k).erase 0

lemma mem_badRatios {n k : ℕ} (hnz : k ≠ 0) (hl : k < n) (hb : ¬ n.Coprime k) :
    k ∈ badRatios n :=
  mem_erase.mpr ⟨hnz, mem_filter.mpr ⟨mem_range.mpr hl, hb⟩⟩

theorem badRatios_card {n : ℕ} (hn : 1 < n) :
    (badRatios n).card + n.totient + 1 = n := by
  have h := card_filter_add_card_filter_not (s := range n) n.Coprime
  rw [← Nat.totient_eq_card_coprime, card_range] at h
  have h0 : 0 ∈ (range n).filter (fun k => ¬n.Coprime k) :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), by rw [Nat.coprime_zero_right]; omega⟩
  rw [badRatios, card_erase_of_mem h0]
  have := card_pos.mpr ⟨0, h0⟩
  omega

private def charge (s n : ℕ) (a : ConjClasses G) : ℕ :=
  2 * (if Nat.card a.carrier = s then 1 else 0) +
  2 * (if Nat.card a.carrier = s*n then 1 else 0) +
    ∑ k ∈ badRatios n, if Nat.card a.carrier = s*k then 1 else 0

private theorem charge_of_size {a : ConjClasses G} {s n : ℕ}
    (h : Nat.card a.carrier = s ∨ Nat.card a.carrier = s*n) : 2 ≤ charge s n a := by
  unfold charge
  rcases h with h|h <;> rw [ite_eq_left h] <;> omega

private theorem charge_of_ratio (a : ConjClasses G) {s n k : ℕ}
    (h : Nat.card a.carrier = s*k) (hk : k ∈ badRatios n) : 1 ≤ charge s n a := by
  have e := single_le_sum
    (f := fun j => if Nat.card a.carrier = s*j then (1 : ℕ) else 0)
    (fun _ _ => Nat.zero_le _) hk
  rw [ite_eq_left h] at e
  unfold charge
  exact e.trans (Nat.le_add_left _ _)

variable [Finite G] [Finite H]


omit [Finite H] in
private theorem small_no_coprime (f : G →* H) (hf : Function.Surjective f)
    (s : ℕ) (c : ConjClasses H) (g : G) (hfg : ConjClasses.mk (f g) = c)
    (sizes : classSize (f g) = s)
    (small : ∀ a : Above f c, charge s (Nat.card f.ker) a.val < 2) :
    ¬ (Nat.card f.ker).Coprime (ratio f g) := by
  intro cop
  have cop' : Nat.Coprime (ratio f g) (Nat.card f.ker) := Nat.Coprime.symm cop
  obtain ⟨z, hz, ez⟩ := same_size_lift_of_coprime f hf g cop'
  have hm : ConjClasses.map f (ConjClasses.mk z) = c := by
    change ConjClasses.mk (f z) = c
    rwa [hz]
  have es : Nat.card (ConjClasses.mk z).carrier = s := by
    change classSize z = s
    exact ez.trans sizes
  have ne := small ⟨ConjClasses.mk z, hm⟩
  have ge := charge_of_size (n := Nat.card f.ker) (a := ConjClasses.mk z) (s := s) (Or.inl es)
  exact (Nat.not_le_of_lt ne) ge

omit [Finite H] in
private theorem above_lt (f : G →* H) (hf : Function.Surjective f)
    (c : ConjClasses H) [Fintype (Above f c)] (s : ℕ) (hs : Nat.card c.carrier = s)
    (a : Above f c) (small : charge s (Nat.card f.ker) a.val < 2) :
    Nat.card a.val.carrier < s * Nat.card f.ker := by
  have e := single_le_sum (f := fun i : Above f c => Nat.card i.val.carrier)
    (fun _ _ => Nat.zero_le _) (mem_univ a)
  rw [sum_classSizes f hf c, hs] at e
  exact lt_of_le_of_ne e fun t =>
    small.not_ge (charge_of_size (s := s) (n := Nat.card f.ker) (a := a.val) (Or.inr t))

omit [Finite H] in
private theorem above_ratio (f : G →* H) (hf : Function.Surjective f)
    (c : ConjClasses H) (s : ℕ) (hs : Nat.card c.carrier = s)
    (small : ∀ a : Above f c, charge s (Nat.card f.ker) a.val < 2)
    (a : Above f c) :
    ∃ k : ℕ, Nat.card a.val.carrier = s * k ∧ k ≠ 0 ∧ ¬(Nat.card f.ker).Coprime k := by
  obtain ⟨g, hg⟩ := exists_rep a.val
  have hfg : ConjClasses.mk (f g) = c := by
    change ConjClasses.map f (ConjClasses.mk g) = c
    rw [hg, a.property]
  have sizes : classSize (f g) = s :=
    (congrArg (fun t : ConjClasses H => Nat.card t.carrier) hfg).trans hs
  have nz : ratio f g ≠ 0 :=
    (Nat.pos_of_dvd_of_pos ((cen g).relIndex_dvd_card (localGroup f g)) Nat.card_pos).ne'
  refine ⟨ratio f g, ?_, nz, small_no_coprime f hf s c g hfg sizes small⟩
  have h := (ratio_mul f hf g).symm
  rw [sizes, mul_comm] at h
  exact (congrArg (fun t : ConjClasses G => Nat.card t.carrier) hg.symm).trans h

omit [Finite G] in
private theorem charge_pos {s n : ℕ} (y : ConjClasses G)
    (hi : Nat.card y.carrier < s * n)
    (r : ∃ k : ℕ, Nat.card y.carrier = s*k ∧ k ≠ 0 ∧ ¬n.Coprime k) : 1 ≤ charge s n y := by
  obtain ⟨k, eq, nz, bad⟩ := r
  have lt : k < n := Nat.lt_of_mul_lt_mul_left (eq.symm.trans_lt hi)
  exact charge_of_ratio (s := s) (k := k) (n := n) y eq (mem_badRatios nz lt bad)

omit [Finite H] in
private theorem above_charge_pos (f : G →* H) (hf : Function.Surjective f)
    (c : ConjClasses H) [Fintype (Above f c)] (s : ℕ) (hs : Nat.card c.carrier = s)
    (small : ∀ a : Above f c, charge s (Nat.card f.ker) a.val < 2)
    (a : Above f c) : 1 ≤ charge s (Nat.card f.ker) a.val := by
  exact charge_pos (n := Nat.card f.ker) (s := s) a.val
    (above_lt f hf c s hs a (small a)) (above_ratio f hf c s hs small a)

omit [Finite H] in
private theorem above_charge (f : G →* H) (hf : Function.Surjective f)
    (c : ConjClasses H) [Fintype (Above f c)] (s : ℕ) (hs : Nat.card c.carrier = s) :
    2 ≤ ∑ a : Above f c, charge s (Nat.card f.ker) a.val := by
  classical
  let w (a : Above f c) := charge s (Nat.card f.ker) a.val
  by_cases big : ∃ a : Above f c, 2 ≤ w a
  · obtain ⟨a, ha⟩ := big
    exact ha.trans (single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ a))
  push Not at big
  obtain ⟨x, hx⟩ := exists_rep c
  obtain ⟨g, hg⟩ := hf x
  let a : Above f c := ⟨ConjClasses.mk g, (congrArg ConjClasses.mk hg).trans hx⟩
  by_cases one : ∀ b : Above f c, b = a
  · have h := sum_classSizes f hf c
    rw [sum_eq_single_of_mem a (mem_univ a)
      (fun b _ ne => False.elim (ne (one b))), hs] at h
    exfalso
    exact (big a).not_ge (charge_of_size (.inr h))
  push Not at one
  obtain ⟨b, hb⟩ := one
  have pos (i : Above f c) : 1 ≤ w i := above_charge_pos f hf c s hs big i
  calc
    2 ≤ w b + w a := Nat.add_le_add (pos b) (pos a)
    _ = ∑ i ∈ ({b, a} : Finset (Above f c)), w i := (sum_pair hb).symm
    _ ≤ ∑ i : Above f c, w i := sum_le_sum_of_subset (subset_univ _)

omit [Finite G] in
private theorem charge_sum_aux [Fintype (ConjClasses G)] (t : ℕ) :
    (∑ a : ConjClasses G, if Nat.card a.carrier = t then 1 else 0) = multiplicity G t := by
  classical
  unfold multiplicity
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

omit [Finite G] in
private theorem charge_sum [Fintype (ConjClasses G)] (s n : ℕ) :
    (∑ a : ConjClasses G, charge s n a) =
      2 * multiplicity G s + 2 * multiplicity G (s*n) +
      ∑ k ∈ badRatios n, multiplicity G (s*k) := by
  unfold charge
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, charge_sum_aux,
    charge_sum_aux, sum_comm]
  simp only [charge_sum_aux]

/-- The quotient distribution is controlled at each size by only two endpoints
and those proper ratios which share a prime with the kernel order. -/
theorem quotient_distribution (f : G →* H) (hf : Function.Surjective f) (s : ℕ) :
    2 * multiplicity H s ≤
      2 * multiplicity G s + 2 * multiplicity G (s * Nat.card f.ker) +
      ∑ k ∈ badRatios (Nat.card f.ker), multiplicity G (s*k) := by
  classical
  let I := {c : ConjClasses H // Nat.card c.carrier = s}
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite _
  let _ : Fintype I := Fintype.ofFinite _
  let _ (i : I) : Fintype (Above f i.val) := Fintype.ofFinite _
  let J := Σ i : I, Above f i.val
  let ι (j : J) := j.2.val
  have inj : Function.Injective ι := by
    rintro ⟨i, a, ha⟩ ⟨j, b, hb⟩ (h : a = b)
    subst b
    have e : i = j := Subtype.ext (ha.symm.trans hb)
    subst j
    rfl
  let w : ConjClasses G → ℕ := charge s (Nat.card f.ker)
  calc
    2 * multiplicity H s = ∑ _ : I, (2 : ℕ) := by
      change 2 * Nat.card I = _
      rw [Nat.card_eq_fintype_card, sum_const, card_univ, smul_eq_mul, mul_comm]
    _ ≤ ∑ i : I, ∑ a : Above f i.val, w a.val :=
      sum_le_sum fun i _ => above_charge f hf i.val s i.property
    _ = ∑ j : J, w (ι j) := (Fintype.sum_sigma (fun j : J => w (ι j))).symm
    _ = ∑ a ∈ univ.image ι, w a := (sum_image inj.injOn).symm
    _ ≤ ∑ a : ConjClasses G, w a := sum_le_sum_of_subset (subset_univ _)
    _ = _ := charge_sum _ _

end QuotientProfile

end

theorem Conjectures.PaperProblems.QuotientClassSizeDistribution : (by
  classical
  let m := fun (U : Type) [Group U] (d : ℕ) =>
    Nat.card {c : ConjClasses U // Nat.card c.carrier = d}
  exact ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H]
    (f : G →* H), Function.Surjective f → 1 < Nat.card f.ker →
    ∀ s : ℕ, 0 < s →
      let n := Nat.card f.ker
      2 * m H s ≤ 2 * m G s + 2 * m G (s * n) +
        ∑ b ∈ ((Finset.range n).filter fun b => ¬ n.Coprime b).erase 0, m G (s * b)) := by
  exact fun _ _ _ _ _ _ f hf _ s _ => QuotientProfile.quotient_distribution f hf s
