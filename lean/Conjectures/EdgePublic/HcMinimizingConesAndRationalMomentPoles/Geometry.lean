import Conjectures.EdgePublic.HcMinimizingConesAndRationalMomentPoles.Defs
import Conjectures.EdgePublic.HcMinimizingConesAndRationalMomentPoles.BoxGeom

noncomputable section
namespace ConeGF

open Finset
variable {r : ℕ}

private def generated (s : Finset (N r)) (x : E r) : Prop :=
  ∃ a : N r → ℝ, (∀ i ∈ s, 0 ≤ a i) ∧ ∑ i ∈ s, a i • X i = x

private theorem gsum {ι : Type} {s : Finset (N r)} (t : Finset ι)
    (f : ι → E r) (h : ∀ i ∈ t, generated s (f i)) : generated s (∑ i ∈ t, f i) := by
  have hh : ∀ i, ∃ a : N r → ℝ, ∀ _ : i ∈ t,
      (∀ j ∈ s, 0 ≤ a j) ∧ ∑ j ∈ s, a j • X j = f i := by
    intro i
    by_cases hi : i ∈ t
    · obtain ⟨a, ha⟩ := h i hi
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun hi' => (hi hi').elim⟩
  choose a ha using hh
  refine ⟨fun j => ∑ i ∈ t, a i j, fun j hj => sum_nonneg fun i hi => (ha i hi).1 j hj, ?_⟩
  simp_rw [sum_smul]
  rw [sum_comm]
  exact sum_congr rfl fun i hi => (ha i hi).2

private theorem gscale {s : Finset (N r)} {x : E r} {c : ℝ} (hc : 0 ≤ c)
    (hx : generated s x) : generated s (c • x) := by
  obtain ⟨a, ha, rfl⟩ := hx
  refine ⟨fun j => c * a j, fun j hj => mul_nonneg hc (ha j hj), ?_⟩
  simp_rw [mul_smul, smul_sum]

private theorem gadd {s : Finset (N r)} {x y : E r}
    (hx : generated s x) (hy : generated s y) : generated s (x + y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  refine ⟨fun j => a j + b j, fun j hj => add_nonneg (ha j hj) (hb j hj), ?_⟩
  simp_rw [add_smul, sum_add_distrib]

private theorem gmem {s : Finset (N r)} {n : N r} (hn : n ∈ s) : generated s (X n) := by
  refine ⟨fun j => if j = n then 1 else 0, fun j _ => by dsimp; split <;> simp, ?_⟩
  simp [ite_smul, hn]

private theorem cut_gen {s t : Finset (N r)} (g : E r →ₗ[ℝ] ℝ)
    (pos : ∀ n ∈ s, 0 ≤ g (X n) → generated t (X n))
    (mix : ∀ n ∈ s, 0 ≤ g (X n) → ∀ m ∈ s, g (X m) < 0 →
      generated t ((-g (X m)) • X n + (g (X n)) • X m))
    {x : E r} (hx : generated s x) (hg : 0 ≤ g x) : generated t x := by
  obtain ⟨a, ha, hax⟩ := hx
  let P := s.filter fun i => 0 ≤ g (X i)
  let M := s.filter fun i => ¬ 0 ≤ g (X i)
  let y := ∑ i ∈ P, a i • X i
  let z := ∑ i ∈ M, a i • X i
  have hyz : y + z = x :=
    (sum_filter_add_sum_filter_not s (fun i => 0 ≤ g (X i)) (fun i => a i • X i)).trans hax
  have hy : generated t y := by
    apply gsum
    intro i hi
    obtain ⟨hi, hgi⟩ := mem_filter.mp hi
    exact gscale (ha i hi) (pos i hi hgi)
  have hn : ∀ i ∈ M, a i * g (X i) ≤ 0 := by
    intro i hi
    obtain ⟨hi, hgi⟩ := mem_filter.mp hi
    exact mul_nonpos_of_nonneg_of_nonpos (ha i hi) (le_of_not_ge hgi)
  have hgz : g z = ∑ i ∈ M, a i * g (X i) := by simp [z, map_sum]
  rw [← hyz, map_add] at hg
  rw [← hyz]
  by_cases hp : 0 < g y
  · have hcomb : generated t ((-g z) • y + g y • z) := by
      have he : (-g z) • y + g y • z =
          ∑ i ∈ P, a i • (∑ j ∈ M, a j • ((-g (X j)) • X i + g (X i) • X j)) := by
        rw [hgz, ← sum_neg_distrib]
        simp only [y, z, map_sum, map_smul, smul_eq_mul, sum_smul, smul_sum, smul_add,
          sum_add_distrib]
        rw [sum_comm (s := M)]
        congr 1
        · apply sum_congr rfl
          intro i _
          apply sum_congr rfl
          intro j _
          module
        · apply sum_congr rfl
          intro i _
          apply sum_congr rfl
          intro j _
          module
      rw [he]
      apply gsum
      intro i hi
      obtain ⟨hi, hgi⟩ := mem_filter.mp hi
      apply gscale (ha i hi)
      apply gsum
      intro j hj
      obtain ⟨hj, hgj⟩ := mem_filter.mp hj
      exact gscale (ha j hj) (mix i hi hgi j hj (lt_of_not_ge hgj))
    have hh := gadd (gscale hg hy) hcomb
    rw [show (g y + g z) • y + ((-g z) • y + g y • z) = g y • (y + z) by module] at hh
    simpa [inv_smul_smul₀ hp.ne'] using gscale (inv_nonneg.mpr hp.le) hh
  · have hz : z = 0 := by
      have hle := sum_nonpos hn
      rw [hgz] at hg
      have hzero : (∑ i ∈ M, a i * g (X i)) = 0 := by linarith
      apply sum_eq_zero
      intro i hi
      have hgi := lt_of_not_ge (mem_filter.mp hi).2
      have hai := (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonpos hn).mp hzero i hi)).resolve_right hgi.ne
      rw [hai, zero_smul]
    rwa [hz, add_zero]

private theorem cut_finite (s : Finset (N r)) (g : E r →ₗ[ℝ] ℝ)
    (hg : ∀ n, ∃ a b : ℕ, g (X n) = (a : ℝ) - b)
    (R : E r → Prop) (hs : ∀ n ∈ s, R (X n))
    (hR : ∀ u v (a b : ℝ), R u → R v → 0 ≤ a → 0 ≤ b → R (a • u + b • v)) :
    ∃ t : Finset (N r), (∀ n ∈ t, R (X n) ∧ 0 ≤ g (X n)) ∧
      ∀ x, generated s x → 0 ≤ g x → generated t x := by
  classical
  choose a b hab using hg
  let J : N r → N r → N r := fun n m i => (b m - a m) * n i + (a n - b n) * m i
  let t := (s ∪ (s ×ˢ s).image (fun p => J p.1 p.2)).filter
    (fun n => R (X n) ∧ 0 ≤ g (X n))
  refine ⟨t, fun n hn => (mem_filter.mp hn).2, fun _ hx hy => cut_gen g ?_ ?_ hx hy⟩
  · intro n hn hgn
    exact gmem (mem_filter.mpr ⟨mem_union_left _ hn, hs n hn, hgn⟩)
  · intro n hn hgn m hm hgm
    have hn' : b n ≤ a n := by exact_mod_cast sub_nonneg.mp ((hab n) ▸ hgn : (0:ℝ) ≤ a n - (b n:ℝ))
    have hm' : a m ≤ b m := by
      rw [hab] at hgm
      exact_mod_cast (sub_neg.mp hgm).le
    have hj : X (J n m) = (-g (X m)) • X n + g (X n) • X m := by
      ext i
      simp [X, J, Nat.cast_sub hn', Nat.cast_sub hm', hab n, hab m]
    rw [← hj]
    apply gmem
    apply mem_filter.mpr
    refine ⟨mem_union_right _ (mem_image.mpr ⟨(n,m), mem_product.mpr ⟨hn,hm⟩, rfl⟩), ?_⟩
    rw [hj]
    refine ⟨hR _ _ _ _ (hs n hn) (hs m hm) (neg_nonneg.mpr hgm.le) hgn, ?_⟩
    simp only [map_add, map_smul, smul_eq_mul]
    exact le_of_eq (by ring)

private abbrev Tests (r K : ℕ) := (Fin r × Fin K) × (Fin r × Fin K)

private def slack (p : ℕ) {K : ℕ} (i : Tests r K) : E r →ₗ[ℝ] ℝ :=
  (p : ℝ)^i.1.2.val • LinearMap.proj i.2.1 - (p : ℝ)^i.2.2.val • LinearMap.proj i.1.1

private theorem slack_iff {p K : ℕ} (hp : 2 ≤ p) (x : E r) (i : Tests r K) :
    0 ≤ slack p i x ↔ B p K x i.1 ≤ B p K x i.2 := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  simp only [slack, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
    sub_nonneg, B, div_le_div_iff₀ (pow_pos hp' _) (pow_pos hp' _)]
  rw [mul_comm, mul_comm ((p:ℝ)^i.1.2.val)]

private def cell (p : ℕ) {K : ℕ} (T : Finset (Tests r K)) (x : E r) :=
  ∀ i ∈ T, 0 ≤ slack p i x

private theorem rays (p : ℕ) {K : ℕ} (T : Finset (Tests r K)) :
    ∃ s : Finset (N r), (∀ n ∈ s, cell p T (X n)) ∧
      ∀ x ∈ Q r, cell p T x → generated s x := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    let f : Fin r → N r := fun i => Pi.single i 1
    refine ⟨univ.image f, fun _ _ i hi => by simp at hi, ?_⟩
    intro x hx _
    have he : x = ∑ i, x i • X (f i) := by
      ext j
      simp [X, f, Pi.single_apply]
    conv => rhs; rw [he]
    apply gsum
    intro i hi
    exact gscale (hx i) (gmem (mem_image_of_mem f hi))
  | @insert i T _ ih =>
    obtain ⟨s, hs, hh⟩ := ih
    have hint : ∀ n, ∃ a b : ℕ, slack p i (X n) = (a : ℝ) - b := by
      intro n
      refine ⟨p^i.1.2.val * n i.2.1, p^i.2.2.val * n i.1.1, ?_⟩
      simp [slack, X]
    have hR : ∀ u v (a b : ℝ), cell p T u → cell p T v → 0 ≤ a → 0 ≤ b →
        cell p T (a • u + b • v) := by
      intro u v a b hu hv ha hb j hj
      simp only [map_add, map_smul, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hu j hj)) (mul_nonneg hb (hv j hj))
    obtain ⟨t, ht, ht'⟩ := cut_finite s (slack p i) hint (cell p T) hs hR
    refine ⟨t, ?_, ?_⟩
    · intro n hn j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact (ht n hn).2
      · exact (ht n hn).1 j hj
    · intro x hx hc
      exact ht' x (hh x hx (fun j hj => hc j (mem_insert_of_mem hj))) (hc _ (mem_insert_self ..))

private def listing (s : Finset (N r)) (i : Fin s.card) : N r :=
  (s.equivFin.symm i).val

private theorem listing_mem (s : Finset (N r)) (i : Fin s.card) :
    listing s i ∈ s := (s.equivFin.symm i).property

private theorem gen_comb {s : Finset (N r)} {x : E r} (hx : generated s x) :
    ∃ z : Fin s.card → ℝ, (∀ i, 0 ≤ z i) ∧ comb (listing s) z = x := by
  obtain ⟨a, ha, rfl⟩ := hx
  refine ⟨fun i => a (listing s i), fun i => ha _ (listing_mem s i), ?_⟩
  rw [← sum_coe_sort, ← Equiv.sum_comp s.equivFin.symm]
  ext j
  simp [comb, listing]

private theorem erase_gen {s : Finset (N r)} {z : Fin s.card → ℝ}
    (hz : ∀ i, 0 ≤ z i) {i : Fin s.card} (hi : z i = 0) :
    generated (s.erase (listing s i)) (comb (listing s) z) := by
  let a : N r → ℝ := fun n => if hn : n ∈ s then z (s.equivFin ⟨n, hn⟩) else 0
  have ha (j : Fin s.card) : a (listing s j) = z j := by
    simp [a, listing]
  refine ⟨a, fun n hn => ?_, ?_⟩
  · simp only [a, dite_eq_left (mem_of_mem_erase hn)]
    exact hz _
  · have he : ∑ n ∈ s.erase (listing s i), a n • X n = ∑ n ∈ s, a n • X n := by
      apply sum_subset (erase_subset ..)
      intro n hn h
      have : n = listing s i := by simpa [hn] using h
      rw [this, ha, hi, zero_smul]
    rw [he, ← sum_coe_sort, ← Equiv.sum_comp s.equivFin.symm]
    change ∑ j, a (listing s j) • X (listing s j) = _
    ext j
    simp [ha, comb]

private def cmb {k : ℕ} (u : Fin k → N r) : (Fin k → ℝ) →ₗ[ℝ] E r where
  toFun := comb u
  map_add' z z' := by ext; simp [comb, add_mul, sum_add_distrib]
  map_smul' a z := by ext; simp [comb, mul_sum, mul_assoc]

private theorem ind_of_pos {k : ℕ} (u : Fin k → N r) (z : Fin k → ℝ)
    (hz : ∀ i, 0 ≤ z i)
    (hpos : ∀ y, (∀ i, 0 ≤ y i) → comb u y = comb u z → ∀ i, 0 < y i) :
    Function.Injective (comb u) := by
  classical
  have no : ∀ d : Fin k → ℝ, cmb u d = 0 → ∀ j, d j ≤ 0 := by
    intro d hd j
    by_contra! hj
    obtain ⟨i, hi, hmin⟩ := exists_min_image (univ.filter (fun l => 0 < d l))
      (fun l => z l / d l) ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
    let c := z i / d i
    have hi' := (mem_filter.mp hi).2
    have hc : 0 ≤ c := div_nonneg (hz i) hi'.le
    have hl : ∀ l, 0 ≤ (z - c • d) l := by
      intro l
      change 0 ≤ z l - c * d l
      apply sub_nonneg.mpr
      by_cases hp : 0 < d l
      · exact (le_div_iff₀ hp).mp (hmin l (mem_filter.mpr ⟨mem_univ _, hp⟩))
      · exact (mul_nonpos_of_nonneg_of_nonpos hc (le_of_not_gt hp)).trans (hz l)
    have he : cmb u (z - c • d) = cmb u z := by rw [map_sub, map_smul, hd, smul_zero, sub_zero]
    have h := hpos _ hl he i
    change 0 < z i - (z i / d i) * d i at h
    rw [div_mul_cancel₀ _ hi'.ne', sub_self] at h
    exact (lt_irrefl _ h)
  intro a b he
  change cmb u a = cmb u b at he
  have hab : cmb u (a - b) = 0 := by rw [map_sub, he, sub_self]
  have hba : cmb u (b - a) = 0 := by rw [map_sub, he, sub_self]
  ext j
  exact le_antisymm (sub_nonpos.mp (no _ hab j)) (sub_nonpos.mp (no _ hba j))

private theorem small_gen {s : Finset (N r)} {x : E r} (hx : generated s x) :
    ∃ t : Finset (N r), t ⊆ s ∧ Function.Injective (comb (listing t)) ∧
      ∃ z : Fin t.card → ℝ, (∀ i, 0 < z i) ∧ comb (listing t) z = x := by
  classical
  obtain ⟨t, ht, hmin⟩ := exists_min_image (s.powerset.filter fun t => generated t x)
    card ⟨s, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hx⟩⟩
  obtain ⟨ht, hg⟩ := mem_filter.mp ht
  have hts := mem_powerset.mp ht
  obtain ⟨z, hz, he⟩ := gen_comb hg
  have hpos : ∀ y : Fin t.card → ℝ, (∀ i, 0 ≤ y i) → comb (listing t) y = x → ∀ i, 0 < y i := by
    intro y hy hyx i
    by_contra! hi
    have hgen := erase_gen hy (le_antisymm hi (hy i))
    rw [hyx] at hgen
    exact (card_erase_lt_of_mem (listing_mem t i)).not_ge
      (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset ..).trans hts), hgen⟩))
  exact ⟨t, hts, ind_of_pos _ z hz (by rw [he]; exact hpos), z, hpos z hz he, he⟩

private theorem x_nonneg (n : N r) : X n ∈ Q r :=
  fun _ => Nat.cast_nonneg _

private theorem cmb_q {k : ℕ} (u : Fin k → N r) (z : Fin k → ℝ) (hz : ∀ i, 0 ≤ z i) :
    comb u z ∈ Q r :=
  fun i => sum_nonneg fun j _ => mul_nonneg (hz j) (x_nonneg _ i)

private theorem dot_comb {k : ℕ} (w : E r) (u : Fin k → N r) (z : Fin k → ℝ) :
    ∑ i, w i * comb u z i = ∑ j, z j * ∑ i, w i * X (u j) i := by
  simp only [comb, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem L_comb {k : ℕ} (w : N r) (D : ℕ) (u : Fin k → N r) (z : Fin k → ℝ) :
    L w D (comb u z) = ∑ j, z j * L w D (X (u j)) := by
  simp only [L, dot_comb (fun i => (w i : ℝ)), sum_div, mul_div_assoc]

private def nice (H : E r → ℝ) (t : Finset (N r)) : Prop :=
  Function.Injective (comb (listing t)) ∧
  ∀ z : Fin t.card → ℝ, (∀ j, 0 ≤ z j) →
    H (comb (listing t) z) = ∑ j, z j * H (X (listing t j))

private theorem good_cones {p K : ℕ} (hp : 2 ≤ p) {H : E r → ℝ} (hH : piece p K H) :
    ∃ S : Finset (Finset (N r)), (∀ t ∈ S, nice H t) ∧ ∀ x ∈ Q r, ∃ t ∈ S,
      ∃ z : Fin t.card → ℝ, (∀ i, 0 < z i) ∧ comb (listing t) z = x := by
  classical
  choose s hs hgen using (fun T : Finset (Tests r K) => rays p T)
  let U := univ.biUnion fun T => (s T).powerset
  refine ⟨U.filter (nice H), fun t ht => (mem_filter.mp ht).2, ?_⟩
  intro x hx
  let T : Finset (Tests r K) := univ.filter (fun i => 0 ≤ slack p i x)
  have hxT : cell p T x := fun _ hi => (mem_filter.mp hi).2
  obtain ⟨t, ht, hinj, z, hz, he⟩ := small_gen (hgen T x hx hxT)
  refine ⟨t, mem_filter.mpr ⟨mem_biUnion.mpr ⟨T, mem_univ _, mem_powerset.mpr ht⟩,
    hinj, ?_⟩, z, hz, he⟩
  obtain ⟨v, hv⟩ := hH x hx
  have hval (y : E r) (hy : y ∈ Q r) (hc : cell p T y) : H y = ∑ i, (v i : ℝ) * y i := by
    apply hv y hy
    intro i j h
    exact (slack_iff hp y (i,j)).mp (hc (i,j)
      (mem_filter.mpr ⟨mem_univ _, (slack_iff hp x (i,j)).mpr h⟩))
  have hray (l : Fin t.card) := hs T _ (ht (listing_mem t l))
  intro b hb
  have hcell : cell p T (comb (listing t) b) := by
    intro i hi
    have e : comb (listing t) b = ∑ l, b l • X (listing t l) := by ext; simp [comb]
    rw [e, map_sum]
    apply sum_nonneg
    intro j _
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg (hb j) (hray j i hi)
  rw [hval _ (cmb_q _ _ hb) hcell, dot_comb (fun i => (v i : ℝ))]
  exact sum_congr rfl fun j _ => by rw [hval _ (x_nonneg _) (hray j)]

private theorem ray_face {t : Finset (N r)} {n w : N r} (hn : face w n)
    {z : Fin t.card → ℝ} (hz : ∀ i, 0 < z i) (he : comb (listing t) z = X n)
    (j : Fin t.card) : face w (listing t j) := by
  intro i hi
  have hle : z j * X (listing t j) i ≤ comb (listing t) z i :=
    single_le_sum (f := fun l => z l * X (listing t l) i)
      (fun l _ => mul_nonneg (hz l).le (x_nonneg _ i)) (mem_univ _)
  rw [he] at hle
  by_contra h
  have hpos : 0 < X (listing t j) i := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
  have hni : X n i = 0 := by simp [X, hn i hi]
  exact (mul_pos (hz j) hpos).not_ge (hni ▸ hle)

private theorem mk_cover {H : E r → ℝ} (w : N r) (S : Finset (Finset (N r)))
    (hS : ∀ t ∈ S, nice H t)
    (hh : ∀ x ∈ Q r, ∃ t ∈ S, ∃ z : Fin t.card → ℝ,
      (∀ i, 0 < z i) ∧ comb (listing t) z = x) : cover w H := by
  classical
  let F := S.filter fun t => ∀ i, face w (listing t i)
  let f (j : Fin F.card) := (F.equivFin.symm j).val
  have hf (j : Fin F.card) := mem_filter.mp (F.equivFin.symm j).property
  choose P hP ht using fun j : Fin F.card => boxGeom (listing (f j))
  refine ⟨F.card, fun j => (f j).card, fun j => listing (f j), P, ?_, ?_⟩
  · intro j
    have h := hS (f j) (hf j).1
    exact ⟨h.1, (hf j).2, h.2, hP j⟩
  · intro n hn
    obtain ⟨t, htS, z, hz, he⟩ := hh (X n) (x_nonneg n)
    have htF : t ∈ F := mem_filter.mpr ⟨htS, ray_face hn hz he⟩
    obtain ⟨j, hf'⟩ : ∃ j, f j = t := ⟨F.equivFin ⟨t, htF⟩, by simp [f]⟩
    subst t
    exact ⟨j, ht j n z (fun i => (hz i).le) he.symm⟩

private theorem min_int {w : N r} {H : E r → ℝ} {D : ℕ} {c : ℚ}
    (hlo : ∀ x ∈ Q r, (c : ℝ) * L w D x ≤ H x)
    {x : E r} (hl : L w D x = 1) (he : H x = (c : ℝ))
    {t : Finset (N r)} (ht : nice H t) {z : Fin t.card → ℝ}
    (hz : ∀ i, 0 < z i) (hex : comb (listing t) z = x) :
    ∃ n : N r, L w D (X n) ≠ 0 ∧ H (X n) = (c : ℝ) * L w D (X n) := by
  subst x
  rw [L_comb] at hl
  rw [ht.2 z (fun j => (hz j).le)] at he
  have hd : ∑ j, z j * (H (X (listing t j)) - (c : ℝ) * L w D (X (listing t j))) = 0 := by
    simp only [mul_sub, sum_sub_distrib, he, mul_left_comm (z _) (c : ℝ), ← mul_sum, hl]
    ring
  obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero (hl.trans_ne one_ne_zero)
  have hnn (i : Fin t.card) (_ : i ∈ univ) :
      0 ≤ z i * (H (X (listing t i)) - (c : ℝ) * L w D (X (listing t i))) :=
    mul_nonneg (hz i).le (sub_nonneg.mpr (hlo _ (x_nonneg _)))
  have hzero := (sum_eq_zero_iff_of_nonneg hnn).mp hd j (mem_univ _)
  exact ⟨listing t j, right_ne_zero_of_mul hj, sub_eq_zero.mp
    ((mul_eq_zero.mp hzero).resolve_left (hz j).ne')⟩

private theorem project_min {w : N r} {H : E r → ℝ} {D : ℕ} {c : ℚ}
    (hm : Monotone (fun n : N r => H (X n)))
    (hlo : ∀ x ∈ Q r, (c : ℝ) * L w D x ≤ H x)
    {n : N r} (hn : L w D (X n) ≠ 0) (he : H (X n) = (c : ℝ) * L w D (X n)) :
    ∃ m : N r, face w m ∧ L w D (X m) ≠ 0 ∧ H (X m) = (c : ℝ) * L w D (X m) := by
  let m := fun i => if w i = 0 then 0 else n i
  have hle : m ≤ n := by intro i; by_cases h : w i = 0 <;> simp [m, h]
  have hL : L w D (X m) = L w D (X n) := by
    unfold L
    congr 1
    apply sum_congr rfl
    intro i _
    by_cases hi : w i = 0 <;> simp [X, m, hi]
  refine ⟨m, fun i hi => by simp [m, hi], hL.trans_ne hn, le_antisymm ?_ (hlo _ (x_nonneg m))⟩
  rw [hL, ← he]
  exact hm hle

private theorem flat_one {w : N r} {H : E r → ℝ} {D p K : ℕ} {c : ℚ}
    (hpiece : piece p K H)
    {m : N r} (hf : face w m) (hne : L w D (X m) ≠ 0)
    (he : H (X m) = (c : ℝ) * L w D (X m)) :
    flat w D H c (fun _ : Fin 1 => m) := by
  let u : Fin 1 → N r := fun _ => m
  have hcomb (z : Fin 1 → ℝ) : comb u z = z 0 • X m := by
    ext i
    simp [comb, u]
  have hl (z : Fin 1 → ℝ) : L w D (comb u z) = z 0 * L w D (X m) := by
    rw [L_comb]
    simp [u]
  refine ⟨fun _ => hf, ?_, ?_⟩
  · intro a b h
    have hh := congrArg (L w D) (show comb u a = comb u b from h)
    rw [hl, hl] at hh
    ext j
    rw [Subsingleton.elim j (0 : Fin 1)]
    exact mul_right_cancel₀ hne hh
  · intro z hz
    obtain ⟨v, hv⟩ := hpiece _ (x_nonneg m)
    have h1 := hv _ (x_nonneg m) (fun _ _ h => h)
    have h2 : ∀ i j, B p K (X m) i ≤ B p K (X m) j →
        B p K (comb u z) i ≤ B p K (comb u z) j := by
      intro i j hij
      rw [hcomb]
      simp only [B, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hij (hz 0)
    change H (comb u z) = (c : ℝ) * L w D (comb u z)
    rw [hv _ (cmb_q u z hz) h2, hl, hcomb, mul_left_comm, ← he, h1, mul_sum]
    exact sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

private theorem largest {w : N r} {H : E r → ℝ} {D : ℕ} {c : ℚ}
    (h : ∃ u : Fin 1 → N r, flat w D H c u) :
    ∃ a : ℕ, 0 < a ∧ (∃ u : Fin a → N r, flat w D H c u) ∧
      (∀ k (u : Fin k → N r), flat w D H c u → k ≤ a) := by
  classical
  let P (k : ℕ) := ∃ u : Fin k → N r, flat w D H c u
  have hle (k : ℕ) (hk : P k) : k ≤ r := by
    obtain ⟨u, hu⟩ := hk
    have hlin := LinearMap.finrank_le_finrank_of_injective (f := cmb u) hu.2.1
    simpa [E, Module.finrank_pi] using hlin
  let m := Nat.findGreatest P r
  have hmax (k : ℕ) (hk : P k) : k ≤ m := by
    by_contra! ha
    exact Nat.findGreatest_is_greatest ha (hle k hk) hk
  exact ⟨m, hmax 1 h, Nat.findGreatest_spec (P := P) (hle 1 h) h,
    fun k u hu => hmax k ⟨u, hu⟩⟩

theorem geometry : ∀ (r p K D : ℕ), 2 ≤ p → 0 < K → 0 < D → ∀ (w : N r) (H : E r → ℝ) (c : ℚ),
 (∃ i, 0 < w i) → ContinuousOn H (Q r) → (∀ x ∈ Q r, x ≠ 0 → 0 < H x) →
 piece p K H → Monotone (fun n : N r => H (X n)) → 0 < c →
 (∀ x ∈ Q r, (c : ℝ) * L w D x ≤ H x) → (∃ x ∈ Q r, L w D x = 1 ∧ H x = (c : ℝ)) →
 cover w H ∧ ∃ a : ℕ, 0 < a ∧ (∃ u : Fin a → N r, flat w D H c u) ∧
 (∀ k (u : Fin k → N r), flat w D H c u → k ≤ a) := by
  intro r p K D hp _ _ w H c _ _ _ hpiece hm _ hlo hmin
  obtain ⟨S, hS, hcones⟩ := good_cones hp hpiece
  refine ⟨mk_cover w S hS hcones, largest ?_⟩
  obtain ⟨x, hx, hl, he⟩ := hmin
  obtain ⟨t, ht, z, hz, hzx⟩ := hcones x hx
  obtain ⟨n, hn, hne⟩ := min_int hlo hl he (hS t ht) hz hzx
  obtain ⟨m, hf, hmn, hme⟩ := project_min hm hlo hn hne
  exact ⟨_, flat_one hpiece hf hmn hme⟩

end ConeGF
