import Mathlib
import Conjectures.EdgePublic.TothPuncturedLatticeNashExtension

/-!
# Section 8.1: Multi-Particle Interchange Nash Inequality on `X_r`

Establishes the Nash inequality for `r` distinct labelled particles on `ℤ^d` (`d ≥ 3, r ≥ 1`)
under the interchange Dirichlet energy:
  `(∑' x, (f x)^2)^(1 + 2/(r*d)) ≤ C_{d,r} * energyXr d r f * (∑' x, |f x|)^(4/(r*d))`.

Proof strategy (Section 8.1):
1. Coordinate-0 greedy projection `projXr : (Fin r → ℤ^d) → X_r` with `projXr = id` on `X_r`,
   displacement `< r`, and fiber size `≤ r^r`.
2. Pigeonhole scale separation + backward-slide + conjugated-swap path connecting any two
   configurations `y, y' ∈ X_r` with `∀ u, ‖y'_u - y_u‖₁ ≤ 2r` in `≤ L_r` swaps, keeping
   every intermediate state within `M_r` of `y`.
3. Transfer the full-lattice Nash inequality on `ℤ^{rd}` (from the verified theorem
   `Conjectures.EdgePublic.TothPuncturedLatticeNashExtension` with empty obstacle set `∅`)
   via `f ↦ f ∘ projXr`.
-/

namespace TothPTL

open Classical

noncomputable section

/-! ## Section 1: Lattice, `X_r`, interchange swaps, and Dirichlet energy -/

abbrev Lat (d : ℕ) := Fin d → ℤ
abbrev Edge (d : ℕ) := Lat d × Fin d

def edgeTip {d : ℕ} (e : Edge d) : Lat d :=
  fun j => e.1 j + if j = e.2 then 1 else 0

def edgeTouches {d : ℕ} (e : Edge d) (x : Lat d) : Prop :=
  x = e.1 ∨ x = edgeTip e

def l1Dist {d : ℕ} (x y : Lat d) : ℕ :=
  ∑ i : Fin d, (x i - y i).natAbs

def linfDist {d : ℕ} (x y : Lat d) : ℕ :=
  Finset.univ.sup (fun i : Fin d => (x i - y i).natAbs)

lemma l1Dist_self {d : ℕ} (x : Lat d) : l1Dist x x = 0 := by
  simp [l1Dist]

lemma l1Dist_comm {d : ℕ} (x y : Lat d) : l1Dist x y = l1Dist y x := by
  unfold l1Dist
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Int.natAbs_neg, neg_sub]

lemma l1Dist_triangle {d : ℕ} (x y z : Lat d) : l1Dist x z ≤ l1Dist x y + l1Dist y z := by
  unfold l1Dist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have : x i - z i = (x i - y i) + (y i - z i) := by ring
  rw [this]
  exact Int.natAbs_add_le _ _

lemma l1Dist_eq_zero_iff {d : ℕ} {x y : Lat d} : l1Dist x y = 0 ↔ x = y := by
  constructor
  · intro h
    funext i
    have hi : (x i - y i).natAbs = 0 :=
      (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)
    omega
  · rintro rfl; exact l1Dist_self x

lemma linfDist_le_l1Dist {d : ℕ} (x y : Lat d) : linfDist x y ≤ l1Dist x y := by
  unfold linfDist l1Dist
  refine Finset.sup_le fun i _ => ?_
  exact Finset.single_le_sum (f := fun j => (x j - y j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

lemma l1Dist_le_mul_linfDist {d : ℕ} (x y : Lat d) : l1Dist x y ≤ d * linfDist x y := by
  unfold l1Dist linfDist
  calc ∑ i : Fin d, (x i - y i).natAbs
      ≤ ∑ _i : Fin d, Finset.univ.sup (fun j : Fin d => (x j - y j).natAbs) :=
        Finset.sum_le_sum fun i _ => Finset.le_sup (f := fun j : Fin d => (x j - y j).natAbs) (Finset.mem_univ i)
    _ = d * Finset.univ.sup (fun j : Fin d => (x j - y j).natAbs) := by simp

/-- Space of `r` ordered distinct lattice sites in `ℤ^d`. -/
abbrev Xr (d r : ℕ) := {x : Fin r → Lat d // Function.Injective x}

/-- Transposition of the two endpoints of edge `e` on `ℤ^d`. -/
def swapSite {d : ℕ} (e : Edge d) : Equiv.Perm (Lat d) :=
  Equiv.swap e.1 (edgeTip e)

lemma edgeTip_ne {d : ℕ} (e : Edge d) : edgeTip e ≠ e.1 := by
  intro h
  have := congrFun h e.2
  simp [edgeTip] at this

lemma swapSite_apply_of_not_touches {d : ℕ} {e : Edge d} {x : Lat d} (h : ¬ edgeTouches e x) :
    swapSite e x = x := by
  unfold edgeTouches at h
  push Not at h
  exact Equiv.swap_apply_of_ne_of_ne h.1 h.2

/-- Apply edge swap `e` simultaneously to all `r` particles in `X_r`. -/
def swapXr {d r : ℕ} (e : Edge d) (x : Xr d r) : Xr d r :=
  ⟨fun u => swapSite e (x.1 u), (swapSite e).injective.comp x.2⟩

lemma swapXr_involutive {d r : ℕ} (e : Edge d) (x : Xr d r) :
    swapXr e (swapXr e x) = x := by
  ext u j; simp [swapXr, swapSite]

lemma l1Dist_swapSite_le {d : ℕ} (e : Edge d) (x : Lat d) :
    l1Dist (swapSite e x) x ≤ 1 := by
  by_cases h1 : x = e.1
  · subst h1
    simp only [swapSite, Equiv.swap_apply_left, l1Dist, edgeTip]
    have hterm : ∀ i : Fin d, (e.1 i + (if i = e.2 then 1 else 0) - e.1 i).natAbs =
        if i = e.2 then 1 else 0 := fun i => by split_ifs <;> simp
    simp_rw [hterm]; simp
  · by_cases h2 : x = edgeTip e
    · subst h2
      simp only [swapSite, Equiv.swap_apply_right, l1Dist, edgeTip]
      have hterm : ∀ i : Fin d, (e.1 i - (e.1 i + if i = e.2 then 1 else 0)).natAbs =
          if i = e.2 then 1 else 0 := fun i => by split_ifs <;> simp
      simp_rw [hterm]; simp
    · unfold swapSite; rw [Equiv.swap_apply_of_ne_of_ne h1 h2, l1Dist_self]; omega

/-- Interchange Dirichlet energy on `X_r`: `(1/2) ∑_x ∑_e (f(swap_e x) - f(x))^2`. -/
def energyXr (d r : ℕ) (f : Xr d r → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑' x : Xr d r, ∑' e : Edge d, (f (swapXr e x) - f x) ^ 2

/-- Finite set of edges touching a single site `x : Lat d`. -/
def incidentEdges {d : ℕ} (x : Lat d) : Finset (Edge d) :=
  (Finset.univ.image (fun j : Fin d => (x, j))) ∪
  (Finset.univ.image (fun j : Fin d => (fun i => x i - if i = j then 1 else 0, j)))

lemma mem_incidentEdges_iff {d : ℕ} {x : Lat d} {e : Edge d} :
    e ∈ incidentEdges x ↔ edgeTouches e x := by
  unfold incidentEdges edgeTouches
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · left; rfl
    · right; funext i; simp only [edgeTip]; split_ifs <;> ring
  · rintro (rfl | hx)
    · left; exact ⟨e.2, Prod.ext rfl rfl⟩
    · right; refine ⟨e.2, Prod.ext ?_ rfl⟩
      funext i; rw [hx]; simp only [edgeTip]; split_ifs <;> ring

lemma swapXr_eq_self_of_not_touches {d r : ℕ} {e : Edge d} {x : Xr d r}
    (h : ∀ u : Fin r, ¬ edgeTouches e (x.1 u)) : swapXr e x = x := by
  ext u j
  exact congrFun (swapSite_apply_of_not_touches (h u)) j

/-- Finite set of edges touching at least one particle of `x : Xr d r`. -/
def activeEdges {d r : ℕ} (x : Xr d r) : Finset (Edge d) :=
  Finset.univ.biUnion (fun u : Fin r => incidentEdges (x.1 u))

lemma swapXr_eq_self_of_not_mem_activeEdges {d r : ℕ} {x : Xr d r} {e : Edge d}
    (h : e ∉ activeEdges x) : swapXr e x = x := by
  apply swapXr_eq_self_of_not_touches
  intro u hu
  exact h (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, mem_incidentEdges_iff.mpr hu⟩)

lemma energyXr_inner_tsum {d r : ℕ} (f : Xr d r → ℝ) (x : Xr d r) :
    (∑' e : Edge d, (f (swapXr e x) - f x) ^ 2) =
      ∑ e ∈ activeEdges x, (f (swapXr e x) - f x) ^ 2 := by
  refine tsum_eq_sum fun e he => ?_
  rw [swapXr_eq_self_of_not_mem_activeEdges he, sub_self, zero_pow two_ne_zero]

lemma energyXr_inner_summable {d r : ℕ} (f : Xr d r → ℝ) (x : Xr d r) :
    Summable (fun e : Edge d => (f (swapXr e x) - f x) ^ 2) := by
  refine summable_of_ne_finset_zero (s := activeEdges x) fun e he => ?_
  rw [swapXr_eq_self_of_not_mem_activeEdges he, sub_self, zero_pow two_ne_zero]

lemma energyXr_nonneg {d r : ℕ} (f : Xr d r → ℝ) : 0 ≤ energyXr d r f := by
  unfold energyXr
  exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => tsum_nonneg fun _ => sq_nonneg _)

/-- Finite set of all `x : Xr d r` where `f(swapXr e x) ≠ f x` for some `e`, given finite support. -/
lemma energyXr_outer_summable {d r : ℕ} {f : Xr d r → ℝ} (hf : (Function.support f).Finite) :
    Summable (fun x : Xr d r => ∑' e : Edge d, (f (swapXr e x) - f x) ^ 2) := by
  let S : Finset (Xr d r) := hf.toFinset
  let T : Finset (Xr d r) := S ∪ S.biUnion (fun y => (activeEdges y).image (fun e => swapXr e y))
  refine summable_of_ne_finset_zero (s := T) fun x hx => ?_
  rw [energyXr_inner_tsum]
  refine Finset.sum_eq_zero fun e he => ?_
  have hx0 : f x = 0 := by
    by_contra hne
    exact hx (Finset.mem_union_left _ (hf.mem_toFinset.mpr hne))
  have hxe0 : f (swapXr e x) = 0 := by
    by_contra hne
    have hyS : swapXr e x ∈ S := hf.mem_toFinset.mpr hne
    have he_act : e ∈ activeEdges (swapXr e x) := by
      rw [activeEdges, Finset.mem_biUnion] at he ⊢
      rcases he with ⟨u, _, hu⟩
      refine ⟨u, Finset.mem_univ u, mem_incidentEdges_iff.mpr ?_⟩
      have hu' := mem_incidentEdges_iff.mp hu
      rcases hu' with h1 | h2
      · right; simp [swapXr, swapSite, h1]
      · left; simp [swapXr, swapSite, h2]
    apply hx
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨swapXr e x, hyS, ?_⟩)
    exact Finset.mem_image.mpr ⟨e, he_act, swapXr_involutive e x⟩
  rw [hx0, hxe0, sub_self, zero_pow two_ne_zero]

/-! ## Section 2: Coordinate-0 greedy projection `(Fin r → ℤ^d) → X_r` -/

/-- Shift site `x : Lat d` by `+k` along coordinate `0`. -/
def shift0 {d : ℕ} (hd : 1 ≤ d) (x : Lat d) (k : ℤ) : Lat d :=
  Function.update x ⟨0, by omega⟩ (x ⟨0, by omega⟩ + k)

lemma shift0_zero {d : ℕ} (hd : 1 ≤ d) (x : Lat d) : shift0 hd x 0 = x := by
  funext j; unfold shift0 Function.update; split_ifs with h <;> simp [h]

lemma shift0_add {d : ℕ} (hd : 1 ≤ d) (x : Lat d) (a b : ℤ) :
    shift0 hd (shift0 hd x a) b = shift0 hd x (a + b) := by
  funext j; unfold shift0; by_cases h : j = ⟨0, by omega⟩ <;> simp [h, add_assoc]

lemma shift0_injective {d : ℕ} (hd : 1 ≤ d) (x : Lat d) :
    Function.Injective (shift0 hd x) := by
  intro a b hab
  have := congrFun hab ⟨0, by omega⟩
  simp [shift0] at this
  exact this

lemma l1Dist_shift0 {d : ℕ} (hd : 1 ≤ d) (x : Lat d) (k : ℤ) :
    l1Dist (shift0 hd x k) x = k.natAbs := by
  unfold l1Dist shift0
  have hterm : ∀ i : Fin d, (Function.update x ⟨0, by omega⟩ (x ⟨0, by omega⟩ + k) i - x i).natAbs =
      if i = ⟨0, by omega⟩ then k.natAbs else 0 := fun i => by
    by_cases h : i = ⟨0, by omega⟩
    · subst h; simp
    · simp [Function.update, h]
  simp [hterm]

/-- Given a finite set `used : Finset (Lat d)` of size `< r`, find the smallest `k < r`
such that `shift0 hd x k ∉ used`. -/
lemma exists_free_shift {d r : ℕ} (hd : 1 ≤ d) (x : Lat d) (used : Finset (Lat d))
    (hcard : used.card < r) : ∃ k : ℕ, k < r ∧ shift0 hd x (k : ℤ) ∉ used := by
  let S : Finset (Lat d) := (Finset.range r).image (fun k : ℕ => shift0 hd x (k : ℤ))
  have hScard : S.card = r := by
    rw [Finset.card_image_of_injective _ (fun a b hab => by
      exact_mod_cast shift0_injective hd x hab), Finset.card_range]
  have hlt : used.card < S.card := by omega
  obtain ⟨z, hzS, hzU⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hzS
  exact ⟨k, Finset.mem_range.mp hk, hzU⟩

/-- Recursive initial-segment builder for `projXr`: places coordinates `0, ..., m - 1` greedily. -/
def projPrefix {d r : ℕ} (hd : 1 ≤ d) (x : Fin r → Lat d) : (m : ℕ) → m ≤ r → (Fin m → Lat d)
  | 0, _ => Fin.elim0
  | m + 1, hm =>
      let prev := projPrefix hd x m (by omega)
      let used : Finset (Lat d) := Finset.univ.image prev
      let hcard : used.card < r := by
        have h1 : used.card ≤ m := Finset.card_image_le.trans (by simp)
        omega
      let k := Nat.find (exists_free_shift hd (x ⟨m, by omega⟩) used hcard)
      Fin.snoc prev (shift0 hd (x ⟨m, by omega⟩) (k : ℤ))

lemma projPrefix_lt {d r : ℕ} (hd : 1 ≤ d) (x : Fin r → Lat d) (m : ℕ) (hm : m ≤ r)
    (i : Fin m) :
    ∃ k < r, projPrefix hd x m hm i = shift0 hd (x ⟨i.1, by omega⟩) (k : ℤ) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    unfold projPrefix
    dsimp only
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]
      let prev := projPrefix hd x m (by omega)
      let used : Finset (Lat d) := Finset.univ.image prev
      let hcard : used.card < r := by
        have h1 : used.card ≤ m := Finset.card_image_le.trans (by simp)
        omega
      exact ⟨Nat.find (exists_free_shift hd (x ⟨m, by omega⟩) used hcard),
        (Nat.find_spec (exists_free_shift hd (x ⟨m, by omega⟩) used hcard)).1, rfl⟩
    · rw [Fin.snoc_castSucc]
      exact ih (by omega) j

lemma projPrefix_injective {d r : ℕ} (hd : 1 ≤ d) (x : Fin r → Lat d) (m : ℕ) (hm : m ≤ r) :
    Function.Injective (projPrefix hd x m hm) := by
  induction m with
  | zero => intro a; exact Fin.elim0 a
  | succ m ih =>
    intro a b
    unfold projPrefix
    dsimp only
    let prev := projPrefix hd x m (by omega)
    let used : Finset (Lat d) := Finset.univ.image prev
    let hcard : used.card < r := by
      have h1 : used.card ≤ m := Finset.card_image_le.trans (by simp)
      omega
    have hnot : shift0 hd (x ⟨m, by omega⟩) (Nat.find (exists_free_shift hd (x ⟨m, by omega⟩) used hcard) : ℤ) ∉ used :=
      (Nat.find_spec (exists_free_shift hd (x ⟨m, by omega⟩) used hcard)).2
    refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b <;> intro hab
    · rfl
    · rw [Fin.snoc_last, Fin.snoc_castSucc] at hab
      exfalso; exact hnot (Finset.mem_image.mpr ⟨b', Finset.mem_univ b', hab.symm⟩)
    · rw [Fin.snoc_castSucc, Fin.snoc_last] at hab
      exfalso; exact hnot (Finset.mem_image.mpr ⟨a', Finset.mem_univ a', hab⟩)
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hab
      exact congrArg Fin.castSucc (ih (by omega) hab)

lemma projPrefix_eq_of_injective {d r : ℕ} (hd : 1 ≤ d) {x : Fin r → Lat d}
    (hx : Function.Injective x) (m : ℕ) (hm : m ≤ r) (i : Fin m) :
    projPrefix hd x m hm i = x ⟨i.1, by omega⟩ := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    unfold projPrefix
    dsimp only
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]
      let prev := projPrefix hd x m (by omega)
      let used : Finset (Lat d) := Finset.univ.image prev
      let hcard : used.card < r := by
        have h1 : used.card ≤ m := Finset.card_image_le.trans (by simp)
        omega
      have h0 : 0 < r ∧ shift0 hd (x ⟨m, by omega⟩) (0 : ℤ) ∉ used := by
        refine ⟨by omega, ?_⟩
        rw [shift0_zero]
        intro hmem
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
        have hj' : prev j = x ⟨j.1, by omega⟩ := ih (by omega) j
        have heq := hx (hj'.symm.trans hj)
        have : j.1 = m := congrArg Fin.val heq
        omega
      have hfind0 : Nat.find (exists_free_shift hd (x ⟨m, by omega⟩) used hcard) = 0 :=
        Nat.eq_zero_of_le_zero (Nat.find_min' _ h0)
      rw [hfind0, Nat.cast_zero, shift0_zero]; rfl
    · rw [Fin.snoc_castSucc]
      exact ih (by omega) j

/-- Greedy projection `(Fin r → ℤ^d) → X_r`. -/
def projXr {d r : ℕ} (hd : 1 ≤ d) (x : Fin r → Lat d) : Xr d r :=
  ⟨projPrefix hd x r le_rfl, projPrefix_injective hd x r le_rfl⟩

lemma projXr_of_injective {d r : ℕ} (hd : 1 ≤ d) (y : Xr d r) :
    projXr hd y.1 = y := by
  ext u j
  exact congrFun (projPrefix_eq_of_injective hd y.2 r le_rfl u) j

lemma projXr_shift {d r : ℕ} (hd : 1 ≤ d) (x : Fin r → Lat d) (u : Fin r) :
    ∃ k < r, (projXr hd x).1 u = shift0 hd (x u) (k : ℤ) :=
  projPrefix_lt hd x r le_rfl u

lemma projXr_l1Dist_lt {d r : ℕ} (hd : 1 ≤ d) (x : Fin r → Lat d) (u : Fin r) :
    l1Dist ((projXr hd x).1 u) (x u) < r := by
  obtain ⟨k, hkr, hk⟩ := projXr_shift hd x u
  rw [hk, l1Dist_shift0]; simpa using hkr

/-- Explicit finite superset of the fiber `projXr⁻¹({y})` of size `≤ r^r`. -/
def projFiberBox {d r : ℕ} (hd : 1 ≤ d) (y : Xr d r) : Finset (Fin r → Lat d) :=
  Finset.univ.image (fun k : Fin r → Fin r => fun u => shift0 hd (y.1 u) (-(k u).1 : ℤ))

lemma mem_projFiberBox {d r : ℕ} (hd : 1 ≤ d) {x : Fin r → Lat d} {y : Xr d r}
    (h : projXr hd x = y) : x ∈ projFiberBox hd y := by
  unfold projFiberBox
  have hsh : ∀ u : Fin r, ∃ k : Fin r, (projXr hd x).1 u = shift0 hd (x u) (k.1 : ℤ) := fun u => by
    obtain ⟨k, hkr, hk⟩ := projXr_shift hd x u
    exact ⟨⟨k, hkr⟩, hk⟩
  choose k hk using hsh
  refine Finset.mem_image.mpr ⟨k, Finset.mem_univ k, ?_⟩
  funext u
  rw [← h, hk u, shift0_add, add_neg_cancel, shift0_zero]

lemma card_projFiberBox_le {d r : ℕ} (hd : 1 ≤ d) (y : Xr d r) :
    (projFiberBox hd y).card ≤ r ^ r := by
  calc (projFiberBox hd y).card
      ≤ (Finset.univ : Finset (Fin r → Fin r)).card := Finset.card_image_le
    _ = r ^ r := by simp

/-! ## Section 3: Manhattan paths, backward-slide, and conjugated-swap -/

/-- Step `a` one unit toward `b` in the first differing coordinate. -/
lemma exists_step_toward {d : ℕ} {a b : Lat d} (hne : a ≠ b) :
    ∃ e : Edge d, l1Dist (swapSite e a) b + 1 = l1Dist a b ∧ l1Dist (swapSite e a) a = 1 := by
  have hex : ∃ i : Fin d, a i ≠ b i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨i, hi⟩ := hex
  by_cases hlt : a i < b i
  · let e : Edge d := (a, i)
    refine ⟨e, ?_, ?_⟩
    · have hsw : swapSite e a = edgeTip e := Equiv.swap_apply_left _ _
      rw [hsw]
      unfold l1Dist edgeTip
      have hterm : ∀ j : Fin d, (a j + (if j = i then 1 else 0) - b j).natAbs +
          (if j = i then 1 else 0) = (a j - b j).natAbs := fun j => by
        by_cases hj : j = i
        · subst hj; simp only [↓reduceIte]; omega
        · simp [hj]
      have hsum := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => hterm j
      rw [Finset.sum_add_distrib] at hsum
      simpa using hsum
    · rw [show swapSite e a = edgeTip e from Equiv.swap_apply_left _ _]
      unfold l1Dist edgeTip
      dsimp only [e]
      have hterm : ∀ j : Fin d, (a j + (if j = i then 1 else 0) - a j).natAbs =
          if j = i then 1 else 0 := fun j => by split_ifs <;> omega
      rw [Finset.sum_congr rfl fun j _ => hterm j]
      simp
  · have hgt : b i < a i := lt_of_le_of_ne (not_lt.mp hlt) hi.symm
    let a' : Lat d := fun j => a j - if j = i then 1 else 0
    let e : Edge d := (a', i)
    have htip : edgeTip e = a := by funext j; simp only [edgeTip, e, a']; split_ifs <;> ring
    have hsw : swapSite e a = a' := by rw [← htip]; exact Equiv.swap_apply_right _ _
    refine ⟨e, ?_, ?_⟩
    · rw [hsw]
      unfold l1Dist a'
      have hterm : ∀ j : Fin d, (a j - (if j = i then 1 else 0) - b j).natAbs +
          (if j = i then 1 else 0) = (a j - b j).natAbs := fun j => by
        by_cases hj : j = i
        · subst hj; simp only [↓reduceIte]; omega
        · simp [hj]
      have hsum := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => hterm j
      rw [Finset.sum_add_distrib] at hsum
      simpa using hsum
    · rw [hsw]
      unfold l1Dist a'
      have hterm : ∀ j : Fin d, (a j - (if j = i then 1 else 0) - a j).natAbs =
          if j = i then 1 else 0 := fun j => by split_ifs <;> simp
      simp_rw [hterm]; simp

/-- Simple geodesic lattice path from `a` to `b` of length `l1Dist a b`. -/
lemma exists_manhattan_path {d : ℕ} (a b : Lat d) :
    ∃ (k : ℕ) (p : Fin (k + 1) → Lat d) (es : Fin k → Edge d),
      k = l1Dist a b ∧
      p 0 = a ∧ p (Fin.last k) = b ∧
      Function.Injective p ∧
      (∀ i : Fin k, swapSite (es i) (p i.castSucc) = p i.succ) ∧
      (∀ i : Fin (k + 1), l1Dist (p i) a = i.1 ∧ l1Dist (p i) b = k - i.1) := by
  suffices h : ∀ n : ℕ, ∀ a b : Lat d, l1Dist a b = n →
      ∃ (p : Fin (n + 1) → Lat d) (es : Fin n → Edge d),
        p 0 = a ∧ p (Fin.last n) = b ∧
        Function.Injective p ∧
        (∀ i : Fin n, swapSite (es i) (p i.castSucc) = p i.succ) ∧
        (∀ i : Fin (n + 1), l1Dist (p i) a = i.1 ∧ l1Dist (p i) b = n - i.1) by
    obtain ⟨p, es, hp⟩ := h (l1Dist a b) a b rfl
    exact ⟨l1Dist a b, p, es, rfl, hp⟩
  intro n
  induction n with
  | zero =>
    intro a b hab
    have heq : a = b := l1Dist_eq_zero_iff.mp hab
    subst heq
    refine ⟨fun _ => a, Fin.elim0, rfl, rfl, fun i j _ => Fin.ext (by omega),
      fun i => Fin.elim0 i, fun i => ?_⟩
    simp [l1Dist_self]
  | succ n ih =>
    intro a b hab
    have hne : a ≠ b := by intro h; subst h; rw [l1Dist_self] at hab; omega
    obtain ⟨e₀, hstep, hdist1⟩ := exists_step_toward hne
    let a₁ := swapSite e₀ a
    have hab1 : l1Dist a₁ b = n := by dsimp only [a₁]; omega
    obtain ⟨p', es', hp0, hplast, hpinj, hpswap, hpdist⟩ := ih a₁ b hab1
    let p : Fin (n + 2) → Lat d := Fin.cons a p'
    let es : Fin (n + 1) → Edge d := Fin.cons e₀ es'
    have hdist_all : ∀ i : Fin (n + 2), l1Dist (p i) a = i.1 ∧ l1Dist (p i) b = n + 1 - i.1 := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [p, l1Dist_self, hab]
      · simp only [p, Fin.cons_succ, Fin.val_succ]
        have ⟨hja, hjb⟩ := hpdist j
        have hle1 : l1Dist (p' j) a ≤ j.1 + 1 := by
          calc l1Dist (p' j) a ≤ l1Dist (p' j) a₁ + l1Dist a₁ a := l1Dist_triangle _ _ _
            _ = j.1 + 1 := by rw [hja, hdist1]
        have hge1 : n + 1 ≤ l1Dist (p' j) a + l1Dist (p' j) b := by
          calc n + 1 = l1Dist a b := hab.symm
            _ ≤ l1Dist a (p' j) + l1Dist (p' j) b := l1Dist_triangle _ _ _
            _ = l1Dist (p' j) a + l1Dist (p' j) b := by rw [l1Dist_comm]
        omega
    refine ⟨p, es, rfl, ?_, ?_, ?_, hdist_all⟩
    · rw [show Fin.last (n + 1) = (Fin.last n).succ from rfl]
      simp [p, hplast]
    · intro i j hij
      have hi := (hdist_all i).1
      have hj := (hdist_all j).1
      rw [hij] at hi
      exact Fin.ext (by omega)
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [p, es, hp0, a₁]
      · simp [p, es, hpswap j]

/-- Apply a list of edge swaps sequentially to `w : Xr d r`. -/
def applyEdges {d r : ℕ} (es : List (Edge d)) (w : Xr d r) : Xr d r :=
  es.foldl (fun cur e => swapXr e cur) w

lemma applyEdges_nil {d r : ℕ} (w : Xr d r) : applyEdges [] w = w := rfl

lemma applyEdges_cons {d r : ℕ} (e : Edge d) (es : List (Edge d)) (w : Xr d r) :
    applyEdges (e :: es) w = applyEdges es (swapXr e w) := rfl

lemma applyEdges_append {d r : ℕ} (es₁ es₂ : List (Edge d)) (w : Xr d r) :
    applyEdges (es₁ ++ es₂) w = applyEdges es₂ (applyEdges es₁ w) := by
  unfold applyEdges; exact List.foldl_append

/-- All intermediate states along `es` keep particles outside `S` fixed and particles inside `S` in `S`. -/
def StaysInSet {d r : ℕ} (S : Set (Lat d)) (es : List (Edge d)) (w : Xr d r) : Prop :=
  ∀ k ≤ es.length, ∀ u : Fin r,
    (w.1 u ∉ S → (applyEdges (es.take k) w).1 u = w.1 u) ∧
    (w.1 u ∈ S → (applyEdges (es.take k) w).1 u ∈ S)

lemma staysInSet_nil {d r : ℕ} (S : Set (Lat d)) (w : Xr d r) : StaysInSet S [] w := by
  intro k hk u; simp [Nat.le_zero.mp hk, applyEdges]

lemma staysInSet_of_edges_in {d r : ℕ} {S : Set (Lat d)} {es : List (Edge d)}
    (hS : ∀ e ∈ es, e.1 ∈ S ∧ edgeTip e ∈ S) (w : Xr d r) : StaysInSet S es w := by
  have hstep : ∀ (e : Edge d), e.1 ∈ S ∧ edgeTip e ∈ S → ∀ (z : Lat d),
      (z ∉ S → swapSite e z = z) ∧ (z ∈ S → swapSite e z ∈ S) := fun e ⟨h1, h2⟩ z => by
    constructor
    · intro hz
      exact swapSite_apply_of_not_touches (by rintro (rfl | rfl) <;> contradiction)
    · intro hz
      by_cases h1' : z = e.1
      · subst h1'; simpa [swapSite] using h2
      · by_cases h2' : z = edgeTip e
        · subst h2'; simpa [swapSite] using h1
        · unfold swapSite; rwa [Equiv.swap_apply_of_ne_of_ne h1' h2']
  intro k _
  induction k with
  | zero => intro u; simp [applyEdges]
  | succ k ih =>
    by_cases hk : k < es.length
    · rw [List.take_succ_eq_append_getElem hk, applyEdges_append]
      intro u
      have ⟨h1, h2⟩ := ih (by omega) u
      have ⟨hs1, hs2⟩ := hstep es[k] (hS es[k] (List.getElem_mem hk)) ((applyEdges (es.take k) w).1 u)
      simp only [applyEdges_cons, applyEdges_nil, swapXr]
      exact ⟨fun hu => by rw [hs1 (by rwa [h1 hu]), h1 hu], fun hu => hs2 (h2 hu)⟩
    · have heq : es.take (k + 1) = es.take k := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      rw [heq]; exact ih (by omega)

/-- Sliding a single particle along an empty suffix `p[a], p[a+1], ..., p[k]`. -/
lemma slide_empty_suffix {d r k : ℕ} (p : Fin (k + 1) → Lat d) (es : Fin k → Edge d)
    (hpinj : Function.Injective p)
    (hswap : ∀ i : Fin k, swapSite (es i) (p i.castSucc) = p i.succ)
    (w : Xr d r) {a : ℕ} (hak : a < k)
    (hocc : ∃ u0 : Fin r, w.1 u0 = p ⟨a, by omega⟩)
    (hempty : ∀ j : Fin (k + 1), a < j.1 → p j ∉ Set.range w.1) :
    let chain : List (Edge d) := (List.finRange k).drop a |>.map es
    chain.length = k - a ∧
    (∀ e ∈ chain, e.1 ∈ Set.range p ∧ edgeTip e ∈ Set.range p) ∧
    (∀ u : Fin r, w.1 u ≠ p ⟨a, by omega⟩ → (applyEdges chain w).1 u = w.1 u) ∧
    (∀ u : Fin r, w.1 u = p ⟨a, by omega⟩ → (applyEdges chain w).1 u = p (Fin.last k)) := by
  have hmem_e : ∀ i : Fin k, (es i).1 ∈ Set.range p ∧ edgeTip (es i) ∈ Set.range p := by
    intro i
    have hsw := hswap i
    have hne : p i.castSucc ≠ p i.succ := fun heq => by
      have := congrArg Fin.val (hpinj heq); simp at this
    by_cases h1 : p i.castSucc = (es i).1
    · rw [h1, swapSite, Equiv.swap_apply_left] at hsw
      exact ⟨⟨i.castSucc, h1⟩, ⟨i.succ, hsw.symm⟩⟩
    · by_cases h2 : p i.castSucc = edgeTip (es i)
      · rw [h2, swapSite, Equiv.swap_apply_right] at hsw
        exact ⟨⟨i.succ, hsw.symm⟩, ⟨i.castSucc, h2⟩⟩
      · exfalso; rw [swapSite, Equiv.swap_apply_of_ne_of_ne h1 h2] at hsw; exact hne hsw
  have hstep_seq : ∀ m : ℕ, (hm : a + m ≤ k) →
      let seg := ((List.finRange k).drop a |>.take m).map es
      (∀ u : Fin r, w.1 u ≠ p ⟨a, by omega⟩ → (applyEdges seg w).1 u = w.1 u) ∧
      (∀ u : Fin r, w.1 u = p ⟨a, by omega⟩ → (applyEdges seg w).1 u = p ⟨a + m, by omega⟩) := by
    intro m
    induction m with
    | zero =>
      intro _; simp [applyEdges]
    | succ m ih =>
      intro hm
      have ⟨hother, hme⟩ := ih (by omega)
      have htake : ((List.finRange k).drop a).take (m + 1) =
          ((List.finRange k).drop a).take m ++ [⟨a + m, by omega⟩] := by
        have hlt : m < ((List.finRange k).drop a).length := by simp; omega
        rw [List.take_succ_eq_append_getElem hlt]
        congr 2; simp
      dsimp only
      rw [htake, List.map_append, applyEdges_append]
      simp only [List.map_singleton, applyEdges_cons, applyEdges_nil, swapXr]
      let i0 : Fin k := ⟨a + m, by omega⟩
      have hsw0 : swapSite (es i0) (p i0.castSucc) = p i0.succ := hswap i0
      have he_eq : (es i0).1 = p i0.castSucc ∧ edgeTip (es i0) = p i0.succ ∨
          (es i0).1 = p i0.succ ∧ edgeTip (es i0) = p i0.castSucc := by
        have hne : p i0.castSucc ≠ p i0.succ := fun h => by
          have := congrArg Fin.val (hpinj h); simp [i0] at this
        by_cases h1 : p i0.castSucc = (es i0).1
        · rw [h1, swapSite, Equiv.swap_apply_left] at hsw0; left; exact ⟨h1.symm, hsw0⟩
        · by_cases h2 : p i0.castSucc = edgeTip (es i0)
          · rw [h2, swapSite, Equiv.swap_apply_right] at hsw0; right; exact ⟨hsw0, h2.symm⟩
          · exfalso; rw [swapSite, Equiv.swap_apply_of_ne_of_ne h1 h2] at hsw0; exact hne hsw0
      constructor
      · intro u hu
        rw [hother u hu]
        apply swapSite_apply_of_not_touches
        intro htouch
        have hwu : w.1 u = p i0.castSucc ∨ w.1 u = p i0.succ := by
          rcases he_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases htouch with ht | ht
          · left; exact ht.trans h1
          · right; exact ht.trans h2
          · right; exact ht.trans h1
          · left; exact ht.trans h2
        rcases hwu with h1 | h2
        · by_cases hm0 : m = 0
          · subst hm0; exact hu (by simpa [i0] using h1)
          · exact hempty i0.castSucc (by simp [i0]; omega) ⟨u, h1⟩
        · exact hempty i0.succ (by dsimp [i0]; omega) ⟨u, h2⟩
      · intro u hu
        rw [hme u hu]
        exact hsw0
  have hfull := hstep_seq (k - a) (by omega)
  have htake_all : ((List.finRange k).drop a).take (k - a) = (List.finRange k).drop a := by
    apply List.take_of_length_le; simp
  dsimp only
  rw [htake_all] at hfull
  refine ⟨by simp, fun e he => ?_, hfull.1, fun u hu => ?_⟩
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp he; exact hmem_e i
  · rw [hfull.2 u hu]; congr 1; exact Fin.ext (by dsimp; omega)

/-- Backward-slide lemma: given a simple path `p` from an occupied site `p[0]` to an empty site `p[k]`,
there is a sequence of `k` swaps along edges of `p` that empties `p[0]`, fills `p[k]`, preserves
occupancy of every other site, and keeps all swapped edges inside `Set.range p`. -/
lemma backward_slide {d r : ℕ} :
    ∀ k : ℕ, 1 ≤ k →
      ∀ (p : Fin (k + 1) → Lat d) (es : Fin k → Edge d),
        Function.Injective p →
        (∀ i : Fin k, swapSite (es i) (p i.castSucc) = p i.succ) →
        ∀ (w : Xr d r), p 0 ∈ Set.range w.1 → p (Fin.last k) ∉ Set.range w.1 →
        ∃ chain : List (Edge d),
          chain.length = k ∧
          (∀ e ∈ chain, e.1 ∈ Set.range p ∧ edgeTip e ∈ Set.range p) ∧
          Set.range (applyEdges chain w).1 = insert (p (Fin.last k)) ((Set.range w.1) \ {p 0}) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk p es hpinj hswap w hp0 hpk
    let occ : Finset (Fin (k + 1)) := Finset.univ.filter (fun j => p j ∈ Set.range w.1)
    have h0mem : (0 : Fin (k + 1)) ∈ occ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp0⟩
    have hne : occ.Nonempty := ⟨0, h0mem⟩
    let jmax : Fin (k + 1) := occ.max' hne
    have hjmax_occ : p jmax ∈ Set.range w.1 := (Finset.mem_filter.mp (Finset.max'_mem occ hne)).2
    have hjmax_lt : jmax.1 < k := by
      by_contra hge
      have hlt' : jmax.1 < k + 1 := jmax.2
      have heq : jmax = Fin.last k := Fin.ext (by simp only [Fin.val_last]; omega)
      rw [heq] at hjmax_occ; exact hpk hjmax_occ
    have hempty : ∀ j : Fin (k + 1), jmax.1 < j.1 → p j ∉ Set.range w.1 := by
      intro j hj hmem
      have hle : j ≤ jmax := Finset.le_max' occ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
      exact absurd hle (not_le.mpr (Fin.mk_lt_mk.mpr hj))
    have hslide := slide_empty_suffix p es hpinj hswap w hjmax_lt hjmax_occ hempty
    let c1 : List (Edge d) := (List.finRange k).drop jmax.1 |>.map es
    let w1 : Xr d r := applyEdges c1 w
    have hw1_range : Set.range w1.1 = insert (p (Fin.last k)) ((Set.range w.1) \ {p jmax}) := by
      obtain ⟨u0, hu0⟩ := hjmax_occ
      ext z; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨u, rfl⟩
        by_cases hu : u = u0
        · rw [hu]; left; exact hslide.2.2.2 u0 hu0
        · right
          have hne' : w.1 u ≠ p jmax := fun h => hu (w.2 (h.trans hu0.symm))
          rw [hslide.2.2.1 u hne']; exact ⟨⟨u, rfl⟩, hne'⟩
      · rintro (rfl | ⟨⟨u, rfl⟩, hne'⟩)
        · exact ⟨u0, hslide.2.2.2 u0 hu0⟩
        · exact ⟨u, hslide.2.2.1 u hne'⟩
    by_cases ha0 : jmax.1 = 0
    · have hj0 : jmax = 0 := Fin.ext ha0
      rw [hj0] at hw1_range
      refine ⟨c1, by rw [hslide.1, ha0, Nat.sub_zero], hslide.2.1, hw1_range⟩
    · have ha_pos : 1 ≤ jmax.1 := by omega
      let p' : Fin (jmax.1 + 1) → Lat d := fun j => p ⟨j.1, by omega⟩
      let es' : Fin jmax.1 → Edge d := fun i => es ⟨i.1, by omega⟩
      have hp'inj : Function.Injective p' := fun a b hab =>
        Fin.ext (congrArg (Fin.val : Fin (k + 1) → ℕ) (hpinj hab))
      have hp'swap : ∀ i : Fin jmax.1, swapSite (es' i) (p' i.castSucc) = p' i.succ := fun i =>
        hswap ⟨i.1, by omega⟩
      have hp0_w1 : p' 0 ∈ Set.range w1.1 := by
        rw [hw1_range]
        right
        refine ⟨hp0, fun heq => ha0 (congrArg (Fin.val : Fin (k + 1) → ℕ) (hpinj heq)).symm⟩
      have hpj_w1 : p' (Fin.last jmax.1) ∉ Set.range w1.1 := by
        rw [hw1_range]; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_or]
        have heq_j : p' (Fin.last jmax.1) = p jmax := by simp [p', Fin.last]
        rw [heq_j]
        refine ⟨fun heq => by have := congrArg Fin.val (hpinj heq); simp at this; omega, fun h => h.2 rfl⟩
      obtain ⟨c2, hc2_len, hc2_in, hc2_ran⟩ :=
        ih jmax.1 hjmax_lt ha_pos p' es' hp'inj hp'swap w1 hp0_w1 hpj_w1
      refine ⟨c1 ++ c2, ?_, ?_, ?_⟩
      · rw [List.length_append, hslide.1, hc2_len]; omega
      · intro e he
        rcases List.mem_append.mp he with h1 | h2
        · exact hslide.2.1 e h1
        · obtain ⟨⟨i1, hi1⟩, ⟨i2, hi2⟩⟩ := hc2_in e h2
          exact ⟨⟨⟨i1.1, by omega⟩, hi1⟩, ⟨⟨i2.1, by omega⟩, hi2⟩⟩
      · rw [applyEdges_append]
        change Set.range (applyEdges c2 w1).1 = _
        rw [hc2_ran, hw1_range]
        have heq_j : p' (Fin.last jmax.1) = p jmax := by simp [p', Fin.last]
        have heq_0 : p' 0 = p 0 := rfl
        rw [heq_j, heq_0]
        have hpj_ne_pk : p jmax ≠ p (Fin.last k) := fun h => by
          have := congrArg Fin.val (hpinj h); simp at this; omega
        have hp0_ne_pk : p 0 ≠ p (Fin.last k) := fun h => by
          have := congrArg Fin.val (hpinj h); simp at this; omega
        have hp0_ne_pj : p 0 ≠ p jmax := fun h => by
          have := congrArg Fin.val (hpinj h); simp at this; omega
        ext z
        simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro (rfl | ⟨(rfl | ⟨hz, hnej⟩), hne0⟩)
          · right; exact ⟨hjmax_occ, hp0_ne_pj.symm⟩
          · left; rfl
          · right; exact ⟨hz, hne0⟩
        · rintro (rfl | ⟨hz, hne0⟩)
          · right; exact ⟨Or.inl rfl, hp0_ne_pk.symm⟩
          · by_cases hzj : z = p jmax
            · left; exact hzj
            · right; exact ⟨Or.inr ⟨hz, hzj⟩, hne0⟩

/-- Conjugated swap along a simple path `p[0], ..., p[k]`: swaps `p[0]` and `p[k]`
and fixes EVERY other site in `ℤ^d`! -/
lemma conjugated_swap {d r : ℕ} :
    ∀ k : ℕ, 1 ≤ k →
      ∀ (p : Fin (k + 1) → Lat d) (es : Fin k → Edge d),
        Function.Injective p →
        (∀ i : Fin k, swapSite (es i) (p i.castSucc) = p i.succ) →
        ∃ chain : List (Edge d),
          chain.length = 2 * k - 1 ∧
          (∀ e ∈ chain, e.1 ∈ Set.range p ∧ edgeTip e ∈ Set.range p) ∧
          ∀ (w : Xr d r) (u : Fin r),
            (applyEdges chain w).1 u = Equiv.swap (p 0) (p (Fin.last k)) (w.1 u) := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ p es hpinj hswap
    have hmem_e : ∀ i : Fin (k + 1), (es i).1 ∈ Set.range p ∧ edgeTip (es i) ∈ Set.range p := by
      intro i
      have hsw := hswap i
      have hne : p i.castSucc ≠ p i.succ := fun h => by
        have := congrArg Fin.val (hpinj h); simp at this
      by_cases h1 : p i.castSucc = (es i).1
      · rw [h1, swapSite, Equiv.swap_apply_left] at hsw
        exact ⟨⟨i.castSucc, h1⟩, ⟨i.succ, hsw.symm⟩⟩
      · by_cases h2 : p i.castSucc = edgeTip (es i)
        · rw [h2, swapSite, Equiv.swap_apply_right] at hsw
          exact ⟨⟨i.succ, hsw.symm⟩, ⟨i.castSucc, h2⟩⟩
        · exfalso; rw [swapSite, Equiv.swap_apply_of_ne_of_ne h1 h2] at hsw; exact hne hsw
    have hsw_eq : ∀ i : Fin (k + 1), swapSite (es i) = Equiv.swap (p i.castSucc) (p i.succ) := by
      intro i
      have hsw := hswap i
      have hne : p i.castSucc ≠ p i.succ := fun h => by
        have := congrArg Fin.val (hpinj h); simp at this
      by_cases h1 : p i.castSucc = (es i).1
      · rw [h1, swapSite, Equiv.swap_apply_left] at hsw
        rw [swapSite, ← h1, ← hsw]
      · by_cases h2 : p i.castSucc = edgeTip (es i)
        · rw [h2, swapSite, Equiv.swap_apply_right] at hsw
          rw [swapSite, Equiv.swap_comm, ← h2, ← hsw]
        · exfalso; rw [swapSite, Equiv.swap_apply_of_ne_of_ne h1 h2] at hsw; exact hne hsw
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨[es 0], rfl, fun e he => by rw [List.mem_singleton.mp he]; exact hmem_e 0, fun w u => ?_⟩
      simp only [applyEdges_cons, applyEdges_nil, swapXr, hsw_eq 0]; rfl
    · have hk1 : 1 ≤ k := by omega
      let p' : Fin (k + 1) → Lat d := fun j => p j.succ
      let es' : Fin k → Edge d := fun i => es i.succ
      have hp'inj : Function.Injective p' := fun a b hab => Fin.succ_injective _ (hpinj hab)
      have hp'swap : ∀ i : Fin k, swapSite (es' i) (p' i.castSucc) = p' i.succ := fun i => hswap i.succ
      obtain ⟨c', hc'_len, hc'_in, hc'_act⟩ := ih hk1 p' es' hp'inj hp'swap
      let chain : List (Edge d) := es 0 :: (c' ++ [es 0])
      refine ⟨chain, ?_, ?_, ?_⟩
      · simp [chain, hc'_len]; omega
      · intro e he
        simp only [chain, List.mem_cons, List.mem_append] at he
        rcases he with rfl | h1 | h2
        · exact hmem_e 0
        · obtain ⟨⟨j1, hj1⟩, ⟨j2, hj2⟩⟩ := hc'_in e h1
          exact ⟨⟨j1.succ, hj1⟩, ⟨j2.succ, hj2⟩⟩
        · simp only [List.not_mem_nil, or_false] at h2; rw [h2]; exact hmem_e 0
      · intro w u
        dsimp only [chain]
        rw [applyEdges_cons, applyEdges_append, applyEdges_cons, applyEdges_nil]
        change swapSite (es 0) ((applyEdges c' (swapXr (es 0) w)).1 u) = _
        rw [hc'_act (swapXr (es 0) w) u]
        simp only [swapXr, hsw_eq 0]
        change Equiv.swap (p 0) (p 1) (Equiv.swap (p 1) (p (Fin.last (k + 1))) (Equiv.swap (p 0) (p 1) (w.1 u))) =
          Equiv.swap (p 0) (p (Fin.last (k + 1))) (w.1 u)
        have h01 : p 0 ≠ p 1 := fun h => by have := congrArg Fin.val (hpinj h); simp at this
        have h0k : p 0 ≠ p (Fin.last (k + 1)) := fun h => by have := congrArg Fin.val (hpinj h); simp at this
        have h1k : p 1 ≠ p (Fin.last (k + 1)) := fun h => by
          have := congrArg Fin.val (hpinj h); simp at this; omega
        by_cases hw0 : w.1 u = p 0
        · rw [hw0, Equiv.swap_apply_left, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne h0k.symm h1k.symm, Equiv.swap_apply_left]
        · by_cases hwk : w.1 u = p (Fin.last (k + 1))
          · rw [hwk, Equiv.swap_apply_of_ne_of_ne h0k.symm h1k.symm,
              Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_right]
          · by_cases hw1 : w.1 u = p 1
            · rw [hw1, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne h01 h0k, Equiv.swap_apply_left,
                Equiv.swap_apply_of_ne_of_ne h01.symm h1k]
            · rw [Equiv.swap_apply_of_ne_of_ne hw0 hw1,
                Equiv.swap_apply_of_ne_of_ne hw1 hwk,
                Equiv.swap_apply_of_ne_of_ne hw0 hw1,
                Equiv.swap_apply_of_ne_of_ne hw0 hwk]

/-! ## Section 4: Pigeonhole scale separation and bounded swap chain `y ⇝ y'` -/

/-- Radius scale `R_k = 2 * r * (r + 4)^k`. -/
def scaleRad (r k : ℕ) : ℕ := 2 * r * (r + 4) ^ k

/-- Pigeonhole scale separation on `r` sites: there exists `k < r` whose equivalence classes
under `l1Dist ≤ R_k` are identical to those under `l1Dist ≤ R_{k+1} = (r + 4) * R_k`. -/
lemma exists_separated_scale {d r : ℕ} (hr : 1 ≤ r) (y : Fin r → Lat d) :
    ∃ k < r,
      let R := scaleRad r k
      let rel : Fin r → Fin r → Prop := Relation.EqvGen (fun u v => l1Dist (y u) (y v) ≤ R)
      (∀ u v : Fin r, rel u v → l1Dist (y u) (y v) ≤ r * R) ∧
      (∀ u v : Fin r, ¬ rel u v → (r + 4) * R < l1Dist (y u) (y v)) := by
  let relOf : ℕ → Fin r → Fin r → Prop := fun k =>
    Relation.EqvGen (fun u v => l1Dist (y u) (y v) ≤ scaleRad r k)
  let setoidOf : ℕ → Setoid (Fin r) := fun k =>
    ⟨relOf k, Relation.EqvGen.is_equivalence _⟩
  let nClass : ℕ → ℕ := fun k => Nat.card (Quotient (setoidOf k))
  have hmono : ∀ k : ℕ, ∀ u v : Fin r, relOf k u v → relOf (k + 1) u v := by
    intro k u v huv
    induction huv with
    | rel a b hab =>
      refine Relation.EqvGen.rel a b (hab.trans ?_)
      unfold scaleRad; rw [pow_succ, ← mul_assoc]
      exact Nat.le_mul_of_pos_right _ (by omega)
    | refl a => exact Relation.EqvGen.refl a
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have hle_card : ∀ k : ℕ, nClass (k + 1) ≤ nClass k := fun k => by
    let f : Quotient (setoidOf k) → Quotient (setoidOf (k + 1)) :=
      Quotient.lift (fun u => Quotient.mk (setoidOf (k + 1)) u)
        (fun a b hab => Quotient.sound (hmono k a b hab))
    have hsurj : Function.Surjective f := fun q => by
      obtain ⟨u, rfl⟩ := Quotient.exists_rep q
      exact ⟨Quotient.mk (setoidOf k) u, rfl⟩
    exact Nat.card_le_card_of_surjective f hsurj
  have hle_r : nClass 0 ≤ r := by
    have hsurj : Function.Surjective (Quotient.mk (setoidOf 0)) := Quotient.exists_rep
    exact (Nat.card_le_card_of_surjective _ hsurj).trans_eq (by simp)
  have hpos : ∀ k, 1 ≤ nClass k := fun k => by
    have : Nonempty (Quotient (setoidOf k)) := ⟨Quotient.mk (setoidOf k) ⟨0, hr⟩⟩
    exact Nat.card_pos
  have hex_eq : ∃ k < r, nClass (k + 1) = nClass k := by
    by_contra hall; push Not at hall
    have hdec : ∀ k ≤ r, nClass k + k ≤ nClass 0 := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hlt : nClass (k + 1) < nClass k := lt_of_le_of_ne (hle_card k) (hall k (by omega))
        have hprev := ih (by omega)
        omega
    have h1 := hdec r le_rfl
    have h2 := hpos r
    omega
  obtain ⟨k, hkr, hcard_eq⟩ := hex_eq
  have hrel_eq : ∀ u v : Fin r, relOf (k + 1) u v ↔ relOf k u v := by
    let f : Quotient (setoidOf k) → Quotient (setoidOf (k + 1)) :=
      Quotient.lift (fun u => Quotient.mk (setoidOf (k + 1)) u)
        (fun a b hab => Quotient.sound (hmono k a b hab))
    have hsurj : Function.Surjective f := fun q => by
      obtain ⟨u, rfl⟩ := Quotient.exists_rep q
      exact ⟨Quotient.mk (setoidOf k) u, rfl⟩
    have hinj : Function.Injective f := by
      let f1 := Fintype.ofFinite (Quotient (setoidOf k))
      let f2 := Fintype.ofFinite (Quotient (setoidOf (k + 1)))
      have hcard' : @Fintype.card _ f1 = @Fintype.card _ f2 := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
        exact hcard_eq.symm
      exact (@Fintype.bijective_iff_surjective_and_card _ _ f1 f2 f).mpr ⟨hsurj, hcard'⟩ |>.1
    intro u v
    constructor
    · intro h
      have hf : f (Quotient.mk (setoidOf k) u) = f (Quotient.mk (setoidOf k) v) := Quotient.sound h
      exact Quotient.exact (hinj hf)
    · exact hmono k u v
  refine ⟨k, hkr, ?_, ?_⟩
  · -- Shortest chain between two elements in the same `relOf k` class has `< r` edges
    intro u v huv
    let R := scaleRad r k
    have hstep_symm : ∀ a b, l1Dist (y a) (y b) ≤ R → l1Dist (y b) (y a) ≤ R := fun a b h => by
      rwa [l1Dist_comm]
    have hrev : ∀ a b, Relation.ReflTransGen (fun p q => l1Dist (y p) (y q) ≤ R) a b →
        Relation.ReflTransGen (fun p q => l1Dist (y p) (y q) ≤ R) b a := fun a b h => by
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih' =>
        exact (@Relation.ReflTransGen.single _ (fun p q => l1Dist (y p) (y q) ≤ R) _ _
          (hstep_symm _ _ hbc)).trans ih'
    have hchain : Relation.ReflTransGen (fun a b => l1Dist (y a) (y b) ≤ R) u v := by
      induction huv with
      | rel a b hab => exact Relation.ReflTransGen.single hab
      | refl a => exact Relation.ReflTransGen.refl
      | symm a b _ ih => exact hrev _ _ ih
      | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
    have hpath : ∃ (l : List (Fin r)), l.length ≤ r ∧ l.head? = some u ∧ l.getLast? = some v ∧
        l.IsChain (fun a b => l1Dist (y a) (y b) ≤ R) := by
      have hraw : ∀ w : Fin r, Relation.ReflTransGen (fun a b => l1Dist (y a) (y b) ≤ R) u w →
          ∃ (l : List (Fin r)), l.head? = some u ∧ l.getLast? = some w ∧
            l.IsChain (fun a b => l1Dist (y a) (y b) ≤ R) := by
        intro w hw
        induction hw with
        | refl => exact ⟨[u], rfl, rfl, List.isChain_singleton u⟩
        | @tail b c _ hbc ih =>
          obtain ⟨l, hlh, hlt, hlc⟩ := ih
          refine ⟨l ++ [c], ?_, ?_, ?_⟩
          · cases l with
            | nil => simp at hlh
            | cons a t => simpa using hlh
          · simp
          · refine List.isChain_append.mpr ⟨hlc, List.isChain_singleton c, ?_⟩
            intro x hx y' hy'
            rw [hlt, Option.mem_some_iff] at hx; subst hx
            simp at hy'; subst hy'
            exact hbc
      have hraw_v := hraw v hchain
      obtain ⟨l, hlen, hlh, hlt, hlc⟩ := Nat.find_spec (show ∃ n : ℕ, ∃ l : List (Fin r), l.length = n ∧
          l.head? = some u ∧ l.getLast? = some v ∧ l.IsChain (fun a b => l1Dist (y a) (y b) ≤ R) from by
        obtain ⟨l, h1, h2, h3⟩ := hraw_v; exact ⟨l.length, l, rfl, h1, h2, h3⟩)
      have hnodup : l.Nodup := by
        by_contra hnd
        rw [List.nodup_iff_injective_getElem] at hnd
        unfold Function.Injective at hnd
        push Not at hnd
        obtain ⟨i, j, hij, hne⟩ := hnd
        wlog hlt_ij : i.1 < j.1 generalizing i j
        · exact this j i hij.symm hne.symm (by omega)
        let l' := l.take i.1 ++ l.drop j.1
        have hl'_len : l'.length < l.length := by
          simp only [l', List.length_append, List.length_take, List.length_drop]; omega
        have hl'_head : l'.head? = some u := by
          by_cases hi0 : i.1 = 0
          · have hdrop : l.drop j.1 = l[j.1] :: l.drop (j.1 + 1) := List.drop_eq_getElem_cons j.2
            have h0 : l[0]'(by omega) = u := by
              cases l with
              | nil => exact absurd i.2 (by simp)
              | cons a t => simpa using hlh
            have h0j : l[j.1] = u := by rw [← hij, ← h0]; congr 1
            simp [l', hi0, hdrop, h0j]
          · have : (l.take i.1).head? = some u := by
              cases l with
              | nil => exact absurd i.2 (by simp)
              | cons a t =>
                have hi' : ∃ t', i.1 = t' + 1 := ⟨i.1 - 1, by omega⟩
                rcases hi' with ⟨t', ht'⟩
                simp only [ht', List.take_succ_cons, List.head?_cons]
                simpa using hlh
            rw [List.head?_append_of_ne_nil _ (by intro h; have := congrArg List.length h; simp at this; omega)]
            exact this
        have hl'_last : l'.getLast? = some v := by
          have hne_drop : l.drop j.1 ≠ [] := by
            intro h; have := congrArg List.length h; simp at this; omega
          rw [List.getLast?_append_of_ne_nil _ hne_drop]
          have : (l.drop j.1).getLast? = l.getLast? := by
            have hlen_l : l.length ≠ 0 := by omega
            rw [List.getLast?_eq_getElem?, List.getLast?_eq_getElem?]
            simp only [List.length_drop, List.getElem?_drop]
            congr 1; omega
          rw [this, hlt]
        have hl'_chain : l'.IsChain (fun a b => l1Dist (y a) (y b) ≤ R) := by
          refine List.isChain_append.mpr ⟨hlc.take i.1, hlc.drop j.1, ?_⟩
          intro x hx z hz
          have hi0 : 0 < i.1 := by
            by_contra h0
            have hi_eq : i.1 = 0 := by omega
            rw [hi_eq, List.take_zero, List.getLast?_nil] at hx
            exact Option.not_mem_none x hx
          have hlast_take : (l.take i.1).getLast? = some (l[i.1 - 1]'(by omega)) := by
            rw [List.getLast?_eq_getElem?]
            simp only [List.length_take, Nat.min_eq_left (by omega : i.1 ≤ l.length), List.getElem?_take]
            have hlt' : i.1 - 1 < i.1 := by omega
            simp only [hlt', ↓reduceIte]
            exact List.getElem?_eq_getElem (by omega)
          have hhead_drop : (l.drop j.1).head? = some l[j.1] := by
            rw [List.drop_eq_getElem_cons j.2]; rfl
          rw [hlast_take, Option.mem_some_iff] at hx
          rw [hhead_drop, Option.mem_some_iff] at hz
          rw [← hx, ← hz, ← hij]
          have hrel := List.isChain_iff_getElem.mp hlc (i.1 - 1) (by omega)
          simpa [Nat.sub_add_cancel hi0] using hrel
        exact Nat.find_min (show ∃ n : ℕ, ∃ l : List (Fin r), l.length = n ∧ l.head? = some u ∧
            l.getLast? = some v ∧ l.IsChain (fun a b => l1Dist (y a) (y b) ≤ R) from by
          obtain ⟨l0, h1, h2, h3⟩ := hraw_v; exact ⟨l0.length, l0, rfl, h1, h2, h3⟩)
          (hlen ▸ hl'_len) ⟨l', rfl, hl'_head, hl'_last, hl'_chain⟩
      have hlen_le : l.length ≤ r := by
        have h1 := hnodup.length_le_card
        simpa using h1
      exact ⟨l, hlen_le, hlh, hlt, hlc⟩
    obtain ⟨l, hlen, hlh, hlt, hlc⟩ := hpath
    have hdist_chain : ∀ (l : List (Fin r)) (a b : Fin r),
        l.head? = some a → l.getLast? = some b →
        l.IsChain (fun x1 x2 => l1Dist (y x1) (y x2) ≤ R) →
        l1Dist (y a) (y b) ≤ (l.length - 1) * R := by
      intro l; induction l with
      | nil => intro a b ha; simp at ha
      | cons x t ih =>
        intro a b ha hb hc
        simp only [List.head?_cons, Option.some.injEq] at ha; subst ha
        cases t with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hb; subst hb
          simp [l1Dist_self]
        | cons x2 t2 =>
          have h1 : l1Dist (y x) (y x2) ≤ R := (List.isChain_cons_cons.mp hc).1
          have h2 : l1Dist (y x2) (y b) ≤ ((x2 :: t2).length - 1) * R :=
            ih x2 b rfl (by simpa using hb) (List.isChain_cons_cons.mp hc).2
          have htri := l1Dist_triangle (y x) (y x2) (y b)
          have hmul : R + ((x2 :: t2).length - 1) * R = ((x :: x2 :: t2).length - 1) * R := by
            simp only [List.length_cons, Nat.add_sub_cancel]; ring
          omega
    exact (hdist_chain l u v hlh hlt hlc).trans (Nat.mul_le_mul_right R (by omega))
  · intro u v hnot
    by_contra hle; push Not at hle
    have hrel1 : relOf (k + 1) u v := by
      refine Relation.EqvGen.rel u v ?_
      have hsc : scaleRad r (k + 1) = (r + 4) * scaleRad r k := by
        unfold scaleRad; rw [pow_succ]; ring
      omega
    exact hnot ((hrel_eq u v).mp hrel1)

/-- Main connectedness lemma on `X_r`: any `y, y' ∈ X_r` with `∀ u, l1Dist (y'_u) (y_u) ≤ 2 * r`
are connected by a sequence of at most `chainLenBound r` swaps such that every intermediate state
`w` stays within `chainDispBound r` of `y` in every coordinate! -/
def chainLenBound (r : ℕ) : ℕ := 6 * r * (r + 2) * scaleRad r r
def chainDispBound (r : ℕ) : ℕ := (3 * r + 4) * scaleRad r r

lemma exists_swap_chain_Xr {d r : ℕ} (hr : 1 ≤ r) (y y' : Xr d r)
    (hclose : ∀ u : Fin r, l1Dist (y'.1 u) (y.1 u) ≤ 2 * r) :
    ∃ es : List (Edge d),
      es.length ≤ chainLenBound r ∧
      applyEdges es y = y' ∧
      ∀ k ≤ es.length, ∀ u : Fin r,
        l1Dist ((applyEdges (es.take k) y).1 u) (y.1 u) ≤ chainDispBound r := by
  obtain ⟨kscale, hkscale, hdiam, hsep⟩ := exists_separated_scale hr y.1
  let R := scaleRad r kscale
  let rel : Fin r → Fin r → Prop := Relation.EqvGen (fun u v => l1Dist (y.1 u) (y.1 v) ≤ R)
  have hrel_refl : ∀ u, rel u u := Relation.EqvGen.refl
  have hrel_symm : ∀ u v, rel u v → rel v u := fun _ _ h => Relation.EqvGen.symm _ _ h
  have hrel_trans : ∀ u v w, rel u v → rel v w → rel u w := fun _ _ _ h1 h2 => Relation.EqvGen.trans _ _ _ h1 h2
  have hR_ge : 2 * r ≤ R := by
    dsimp only [R, scaleRad]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have hR_le : R ≤ scaleRad r r := by
    dsimp only [R, scaleRad]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hkscale.le)
  -- For each class `C : Finset (Fin r)` of `rel`, define its safe zone `Z(C)`:
  -- sites within `(r + 2) * R` of some `y.1 u` (`u ∈ C`).
  let zone : Finset (Fin r) → Set (Lat d) := fun C =>
    {z : Lat d | ∃ u ∈ C, l1Dist z (y.1 u) ≤ (r + 2) * R}
  -- Any Manhattan path between two sites in `y(C) ∪ y'(C)` lies inside `zone C` and has length ≤ (r + 2) * R.
  have hpath_in_zone : ∀ (C : Finset (Fin r)),
      (∀ u ∈ C, ∀ v ∈ C, rel u v) →
      ∀ a b : Lat d,
        (∃ u ∈ C, a = y.1 u ∨ a = y'.1 u) →
        (∃ v ∈ C, b = y.1 v ∨ b = y'.1 v) →
        l1Dist a b ≤ (r + 2) * R ∧
        ∀ z : Lat d, l1Dist z a + l1Dist z b = l1Dist a b → z ∈ zone C := by
    intro C hC a b ⟨u, huC, ha⟩ ⟨v, hvC, hb⟩
    have ha_y : l1Dist a (y.1 u) ≤ R := by
      rcases ha with rfl | rfl
      · rw [l1Dist_self]; omega
      · exact (hclose u).trans hR_ge
    have hb_y : l1Dist b (y.1 v) ≤ R := by
      rcases hb with rfl | rfl
      · rw [l1Dist_self]; omega
      · exact (hclose v).trans hR_ge
    have huv : l1Dist (y.1 u) (y.1 v) ≤ r * R := hdiam u v (hC u huC v hvC)
    have hab : l1Dist a b ≤ (r + 2) * R := by
      have h1 := l1Dist_triangle a (y.1 u) b
      have h2 := l1Dist_triangle (y.1 u) (y.1 v) b
      rw [l1Dist_comm (y.1 v) b] at h2
      nlinarith
    refine ⟨hab, fun z hz => ?_⟩
    have h2R : 2 * R ≤ (r + 2) * R := Nat.mul_le_mul_right R (by omega)
    by_cases hhalf : 2 * l1Dist z a ≤ l1Dist a b
    · refine ⟨u, huC, ?_⟩
      have h1 := l1Dist_triangle z a (y.1 u)
      omega
    · refine ⟨v, hvC, ?_⟩
      have h1 := l1Dist_triangle z b (y.1 v)
      omega
  -- Key separation: if `C` is a full equivalence class of `rel`, then no `y.1 v` or `y'.1 v` (`v ∉ C`) lies in `zone C`!
  have houtside_disj : ∀ (C : Finset (Fin r)),
      (∀ u ∈ C, ∀ v : Fin r, rel u v ↔ v ∈ C) →
      ∀ v ∉ C, y.1 v ∉ zone C ∧ y'.1 v ∉ zone C := by
    intro C hC v hv
    constructor
    · rintro ⟨u, huC, hle⟩
      have hnot : ¬ rel u v := fun h => hv ((hC u huC v).mp h)
      have hgt := hsep u v hnot
      rw [l1Dist_comm] at hle
      nlinarith
    · rintro ⟨u, huC, hle⟩
      have hnot : ¬ rel u v := fun h => hv ((hC u huC v).mp h)
      have hgt := hsep u v hnot
      have htri := l1Dist_triangle (y.1 u) (y'.1 v) (y.1 v)
      rw [l1Dist_comm (y.1 u) (y'.1 v)] at htri
      have hcv : l1Dist (y'.1 v) (y.1 v) ≤ R := (hclose v).trans hR_ge
      nlinarith
  -- Single-cluster routing: given a full class `C` and state `w` matching `y` on `C` and outside `zone C` for `v ∉ C`,
  -- we can move `C` from `y` to `y'` using ≤ 3 * C.card * (r + 2) * R swaps, all inside `zone C`!
  have hcluster_route : ∀ (C : Finset (Fin r)),
      (∀ u ∈ C, ∀ v : Fin r, rel u v ↔ v ∈ C) →
      ∀ w : Xr d r,
        (∀ u ∈ C, w.1 u = y.1 u) →
        (∀ v ∉ C, w.1 v ∉ zone C) →
        ∃ es : List (Edge d),
          es.length ≤ 3 * C.card * ((r + 2) * R) ∧
          (∀ e ∈ es, e.1 ∈ zone C ∧ edgeTip e ∈ zone C) ∧
          (∀ u ∈ C, (applyEdges es w).1 u = y'.1 u) ∧
          (∀ v ∉ C, (applyEdges es w).1 v = w.1 v) := by
    intro C hC w hwC hwOut
    have hC_rel : ∀ u ∈ C, ∀ v ∈ C, rel u v := fun u hu v hv => (hC u hu v).mpr hv
    have hphase1 : ∀ (m : ℕ), ∀ (w1 : Xr d r),
        (∀ u ∈ C, w1.1 u ∈ C.image y.1 ∪ C.image y'.1) →
        (∀ v ∉ C, w1.1 v = w.1 v) →
        (C.image y'.1 \ C.image w1.1).card ≤ m →
        ∃ es1 : List (Edge d),
          es1.length ≤ m * ((r + 2) * R) ∧
          (∀ e ∈ es1, e.1 ∈ zone C ∧ edgeTip e ∈ zone C) ∧
          C.image (applyEdges es1 w1).1 = C.image y'.1 ∧
          (∀ v ∉ C, (applyEdges es1 w1).1 v = w.1 v) := by
      intro m
      induction m with
      | zero =>
        intro w1 _ hw1Out hcard0
        have h0 : (C.image y'.1 \ C.image w1.1).card = 0 := Nat.le_zero.mp hcard0
        have hsub : C.image y'.1 ⊆ C.image w1.1 := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
        have heq : C.image w1.1 = C.image y'.1 := by
          refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
          rw [Finset.card_image_of_injective _ w1.2, Finset.card_image_of_injective _ y'.2]
        exact ⟨[], by simp, fun _ h => by simp at h, heq, hw1Out⟩
      | succ m ih =>
        intro w1 hw1In hw1Out hcard_m
        by_cases hle_m : (C.image y'.1 \ C.image w1.1).card ≤ m
        · obtain ⟨es1, hlen, hzn, himg, hout⟩ := ih w1 hw1In hw1Out hle_m
          exact ⟨es1, hlen.trans (Nat.mul_le_mul_right _ (by omega)), hzn, himg, hout⟩
        have hne_miss : (C.image y'.1 \ C.image w1.1).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨b, hb⟩ := hne_miss
        have hb_y' : b ∈ C.image y'.1 := (Finset.mem_sdiff.mp hb).1
        have hb_nw1 : b ∉ C.image w1.1 := (Finset.mem_sdiff.mp hb).2
        have hcard_eq : (C.image w1.1).card = (C.image y'.1).card := by
          rw [Finset.card_image_of_injective _ w1.2, Finset.card_image_of_injective _ y'.2]
        have hne_extra : (C.image w1.1 \ C.image y'.1).Nonempty := by
          by_contra hem
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hem
          have heq := Finset.eq_of_subset_of_card_le hem hcard_eq.ge
          rw [heq] at hb_nw1; exact hb_nw1 hb_y'
        obtain ⟨a, ha⟩ := hne_extra
        have ha_w1 : a ∈ C.image w1.1 := (Finset.mem_sdiff.mp ha).1
        have ha_ny' : a ∉ C.image y'.1 := (Finset.mem_sdiff.mp ha).2
        obtain ⟨u_a, hu_aC, hua_eq⟩ := Finset.mem_image.mp ha_w1
        obtain ⟨u_b, hu_bC, hub_eq⟩ := Finset.mem_image.mp hb_y'
        have ha_in_C : ∃ u ∈ C, a = y.1 u ∨ a = y'.1 u := by
          have := hw1In u_a hu_aC
          rw [hua_eq, Finset.mem_union, Finset.mem_image, Finset.mem_image] at this
          rcases this with ⟨u, hu, huq⟩ | ⟨u, hu, huq⟩
          · exact ⟨u, hu, Or.inl huq.symm⟩
          · exact ⟨u, hu, Or.inr huq.symm⟩
        have hb_in_C : ∃ v ∈ C, b = y.1 v ∨ b = y'.1 v := ⟨u_b, hu_bC, Or.inr hub_eq.symm⟩
        have ⟨hab_le, hzone_p⟩ := hpath_in_zone C hC_rel a b ha_in_C hb_in_C
        obtain ⟨kp, p, esp, hkp, hp0, hplast, hpinj, hpswap, hpdist⟩ := exists_manhattan_path a b
        have hkp_pos : 1 ≤ kp := by
          by_contra h0
          have : a = b := l1Dist_eq_zero_iff.mp (by omega)
          subst this; exact ha_ny' hb_y'
        have hp_in_zone : ∀ z ∈ Set.range p, z ∈ zone C := by
          rintro z ⟨i, rfl⟩
          exact hzone_p (p i) (by have ⟨h1, h2⟩ := hpdist i; omega)
        have ha_ran : p 0 ∈ Set.range w1.1 := ⟨u_a, hua_eq.trans hp0.symm⟩
        have hb_nran : p (Fin.last kp) ∉ Set.range w1.1 := by
          rw [hplast]
          rintro ⟨v, hv⟩
          by_cases hvC : v ∈ C
          · exact hb_nw1 (Finset.mem_image.mpr ⟨v, hvC, hv⟩)
          · have hbv : w.1 v = b := (hw1Out v hvC).symm.trans hv
            exact hwOut v hvC (hbv ▸ hp_in_zone b ⟨Fin.last kp, hplast⟩)
        obtain ⟨c1, hc1_len, hc1_in, hc1_ran⟩ := backward_slide kp hkp_pos p esp hpinj hpswap w1 ha_ran hb_nran
        have hc1_zone : ∀ e ∈ c1, e.1 ∈ zone C ∧ edgeTip e ∈ zone C := fun e he =>
          ⟨hp_in_zone _ (hc1_in e he).1, hp_in_zone _ (hc1_in e he).2⟩
        let w2 := applyEdges c1 w1
        have hw2_out : ∀ v ∉ C, w2.1 v = w.1 v := fun v hv => by
          have hst := staysInSet_of_edges_in hc1_zone w1 c1.length le_rfl v
          rw [List.take_length] at hst
          have hv_nzone : w1.1 v ∉ zone C := by rw [hw1Out v hv]; exact hwOut v hv
          rw [hst.1 hv_nzone, hw1Out v hv]
        have hw2_img : C.image w2.1 = insert b ((C.image w1.1).erase a) := by
          ext z
          simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨u, huC, rfl⟩
            have hz_ran : w2.1 u ∈ Set.range w2.1 := ⟨u, rfl⟩
            rw [hc1_ran, hp0, hplast] at hz_ran
            rcases hz_ran with rfl | ⟨⟨v, hv⟩, hne_a⟩
            · left; rfl
            · right; refine ⟨hne_a, ?_⟩
              by_cases hvC : v ∈ C
              · exact ⟨v, hvC, hv⟩
              · exfalso
                have hv_eq : w2.1 v = w1.1 v := (hw2_out v hvC).trans (hw1Out v hvC).symm
                have : u = v := w2.2 (hv.symm.trans hv_eq.symm)
                exact hvC (this ▸ huC)
          · rintro (hzb | ⟨hne_a, u, huC, rfl⟩)
            · rw [hzb]
              have hb_ran : b ∈ Set.range w2.1 := by rw [hc1_ran, hplast]; exact Set.mem_insert _ _
              obtain ⟨v, hv⟩ := hb_ran
              by_cases hvC : v ∈ C
              · exact ⟨v, hvC, hv⟩
              · exfalso
                have hv_eq : w.1 v = b := (hw2_out v hvC).symm.trans hv
                exact hwOut v hvC (hv_eq ▸ hp_in_zone b ⟨Fin.last kp, hplast⟩)
            · have hu_ran : w1.1 u ∈ Set.range w2.1 := by
                rw [hc1_ran, hp0]; exact Or.inr ⟨⟨u, rfl⟩, hne_a⟩
              obtain ⟨v, hv⟩ := hu_ran
              by_cases hvC : v ∈ C
              · exact ⟨v, hvC, hv⟩
              · exfalso
                have hv_eq : w1.1 v = w1.1 u := (hw1Out v hvC).trans ((hw2_out v hvC).symm.trans hv)
                exact hvC ((w1.2 hv_eq) ▸ huC)
        have hw2_in : ∀ u ∈ C, w2.1 u ∈ C.image y.1 ∪ C.image y'.1 := fun u huC => by
          have : w2.1 u ∈ C.image w2.1 := Finset.mem_image.mpr ⟨u, huC, rfl⟩
          rw [hw2_img, Finset.mem_insert, Finset.mem_erase] at this
          rcases this with rfl | ⟨_, hmem⟩
          · exact Finset.mem_union_right _ hb_y'
          · obtain ⟨v, hvC, hv⟩ := Finset.mem_image.mp hmem
            rw [← hv]; exact hw1In v hvC
        have hw2_sdiff : C.image y'.1 \ C.image w2.1 = (C.image y'.1 \ C.image w1.1).erase b := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, hw2_img, Finset.mem_insert]
          constructor
          · rintro ⟨hz1, hz2⟩
            push Not at hz2
            refine ⟨hz2.1, hz1, fun hzw1 => ?_⟩
            by_cases hza : z = a
            · subst hza; exact ha_ny' hz1
            · exact hz2.2 hza hzw1
          · rintro ⟨hzb, hz1, hznw1⟩
            refine ⟨hz1, ?_⟩
            rintro (rfl | ⟨_, hzw1⟩)
            · exact hzb rfl
            · exact hznw1 hzw1
        have hw2_card : (C.image y'.1 \ C.image w2.1).card ≤ m := by
          rw [hw2_sdiff, Finset.card_erase_of_mem hb]; omega
        obtain ⟨es2, hes2_len, hes2_zone, hes2_img, hes2_out⟩ := ih w2 hw2_in hw2_out hw2_card
        refine ⟨c1 ++ es2, ?_, ?_, ?_, ?_⟩
        · rw [List.length_append, hc1_len, hkp]; nlinarith
        · intro e he; rcases List.mem_append.mp he with h1 | h2
          · exact hc1_zone e h1
          · exact hes2_zone e h2
        · rw [applyEdges_append]; exact hes2_img
        · intro v hv; rw [applyEdges_append]; exact hes2_out v hv
    have hm1_le : (C.image y'.1 \ C.image w.1).card ≤ C.card :=
      (Finset.card_le_card Finset.sdiff_subset).trans Finset.card_image_le
    obtain ⟨es1, hes1_len, hes1_zone, hes1_img, hes1_out⟩ :=
      hphase1 C.card w
        (fun u hu => Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, hu, (hwC u hu).symm⟩))
        (fun _ _ => rfl) hm1_le
    let w1 := applyEdges es1 w
    have hphase2 : ∀ (m : ℕ), ∀ (w2 : Xr d r),
        C.image w2.1 = C.image y'.1 →
        (∀ v ∉ C, w2.1 v = w.1 v) →
        (C.filter (fun u => w2.1 u ≠ y'.1 u)).card ≤ m →
        ∃ es2 : List (Edge d),
          es2.length ≤ m * (2 * ((r + 2) * R)) ∧
          (∀ e ∈ es2, e.1 ∈ zone C ∧ edgeTip e ∈ zone C) ∧
          (∀ u ∈ C, (applyEdges es2 w2).1 u = y'.1 u) ∧
          (∀ v ∉ C, (applyEdges es2 w2).1 v = w.1 v) := by
      intro m
      induction m with
      | zero =>
        intro w2 _ hw2Out hcard0
        have h0 : (C.filter (fun u => w2.1 u ≠ y'.1 u)).card = 0 := Nat.le_zero.mp hcard0
        refine ⟨[], by simp, fun _ h => by simp at h, fun u hu => ?_, hw2Out⟩
        by_contra hne
        have : u ∈ C.filter (fun u => w2.1 u ≠ y'.1 u) := Finset.mem_filter.mpr ⟨hu, hne⟩
        rw [Finset.card_eq_zero.mp h0] at this; exact Finset.notMem_empty u this
      | succ m ih =>
        intro w2 hw2Img hw2Out hcard_m
        by_cases hle_m : (C.filter (fun u => w2.1 u ≠ y'.1 u)).card ≤ m
        · obtain ⟨es2, hlen, hzn, himg, hout⟩ := ih w2 hw2Img hw2Out hle_m
          exact ⟨es2, hlen.trans (Nat.mul_le_mul_right _ (by omega)), hzn, himg, hout⟩
        have hne_bad : (C.filter (fun u => w2.1 u ≠ y'.1 u)).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨u, hu_filt⟩ := hne_bad
        have huC : u ∈ C := (Finset.mem_filter.mp hu_filt).1
        have hu_ne : w2.1 u ≠ y'.1 u := (Finset.mem_filter.mp hu_filt).2
        have hy'u_mem : y'.1 u ∈ C.image w2.1 := by
          rw [hw2Img]; exact Finset.mem_image.mpr ⟨u, huC, rfl⟩
        obtain ⟨v, hvC, hv_eq⟩ := Finset.mem_image.mp hy'u_mem
        have ha_in : ∃ u1 ∈ C, w2.1 u = y.1 u1 ∨ w2.1 u = y'.1 u1 := by
          have : w2.1 u ∈ C.image y'.1 := by rw [← hw2Img]; exact Finset.mem_image.mpr ⟨u, huC, rfl⟩
          obtain ⟨u1, hu1C, hu1q⟩ := Finset.mem_image.mp this
          exact ⟨u1, hu1C, Or.inr hu1q.symm⟩
        have hb_in : ∃ v1 ∈ C, y'.1 u = y.1 v1 ∨ y'.1 u = y'.1 v1 := ⟨u, huC, Or.inr rfl⟩
        have ⟨hab_le, hzone_p⟩ := hpath_in_zone C hC_rel (w2.1 u) (y'.1 u) ha_in hb_in
        obtain ⟨kp, p, esp, hkp, hp0, hplast, hpinj, hpswap, hpdist⟩ := exists_manhattan_path (w2.1 u) (y'.1 u)
        have hkp_pos : 1 ≤ kp := by
          by_contra h0
          have : w2.1 u = y'.1 u := l1Dist_eq_zero_iff.mp (by omega)
          exact hu_ne this
        have hp_in_zone : ∀ z ∈ Set.range p, z ∈ zone C := by
          rintro z ⟨i, rfl⟩
          exact hzone_p (p i) (by have ⟨h1, h2⟩ := hpdist i; omega)
        obtain ⟨c2, hc2_len, hc2_in, hc2_act⟩ := conjugated_swap (r := r) kp hkp_pos p esp hpinj hpswap
        have hc2_zone : ∀ e ∈ c2, e.1 ∈ zone C ∧ edgeTip e ∈ zone C := fun e he =>
          ⟨hp_in_zone _ (hc2_in e he).1, hp_in_zone _ (hc2_in e he).2⟩
        let w3 := applyEdges c2 w2
        have hw3_val : ∀ z : Fin r, w3.1 z = Equiv.swap (w2.1 u) (y'.1 u) (w2.1 z) := fun z => by
          simpa [w3, hp0, hplast] using hc2_act w2 z
        have hw3_out : ∀ z ∉ C, w3.1 z = w.1 z := fun z hz => by
          rw [hw3_val z]
          have hzn : w2.1 z ∉ zone C := by rw [hw2Out z hz]; exact hwOut z hz
          have h1 : w2.1 z ≠ w2.1 u := fun h => hzn (h ▸ hp_in_zone _ ⟨0, hp0⟩)
          have h2 : w2.1 z ≠ y'.1 u := fun h => hzn (h ▸ hp_in_zone _ ⟨Fin.last kp, hplast⟩)
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2, hw2Out z hz]
        have hw3_img : C.image w3.1 = C.image y'.1 := by
          rw [← hw2Img]
          ext s; simp only [Finset.mem_image]
          constructor
          · rintro ⟨z, hzC, rfl⟩
            rw [hw3_val z]
            by_cases hzu : z = u
            · subst hzu; rw [Equiv.swap_apply_left]; exact ⟨v, hvC, hv_eq⟩
            · by_cases hzv : z = v
              · subst hzv; rw [hv_eq, Equiv.swap_apply_right]; exact ⟨u, huC, rfl⟩
              · rw [Equiv.swap_apply_of_ne_of_ne (fun h => hzu (w2.2 h)) (fun h => hzv (w2.2 (h.trans hv_eq.symm)))]
                exact ⟨z, hzC, rfl⟩
          · rintro ⟨z, hzC, rfl⟩
            by_cases hzu : z = u
            · rw [hzu]; refine ⟨v, hvC, ?_⟩; rw [hw3_val v, hv_eq, Equiv.swap_apply_right]
            · by_cases hzv : z = v
              · rw [hzv]; refine ⟨u, huC, ?_⟩; rw [hw3_val u, Equiv.swap_apply_left, hv_eq]
              · refine ⟨z, hzC, ?_⟩
                rw [hw3_val z, Equiv.swap_apply_of_ne_of_ne (fun h => hzu (w2.2 h))
                  (fun h => hzv (w2.2 (h.trans hv_eq.symm)))]
        have hbad_sub : C.filter (fun z => w3.1 z ≠ y'.1 z) ⊆ (C.filter (fun z => w2.1 z ≠ y'.1 z)).erase u := by
          intro z hz
          have ⟨hzC, hzne⟩ := Finset.mem_filter.mp hz
          have hzu : z ≠ u := by
            intro h; apply hzne; rw [h, hw3_val u, Equiv.swap_apply_left]
          refine Finset.mem_erase.mpr ⟨hzu, Finset.mem_filter.mpr ⟨hzC, fun h2 => ?_⟩⟩
          apply hzne
          rw [hw3_val z]
          by_cases hzv : z = v
          · rw [hzv] at h2
            have : y'.1 u = y'.1 v := hv_eq.symm.trans h2
            exact absurd (y'.2 this) (hzv ▸ hzu.symm)
          · rw [Equiv.swap_apply_of_ne_of_ne (fun h => hzu (w2.2 h))
              (fun h => hzv (w2.2 (h.trans hv_eq.symm))), h2]
        have hbad_lt : (C.filter (fun z => w3.1 z ≠ y'.1 z)).card ≤ m := by
          have h1 := Finset.card_le_card hbad_sub
          rw [Finset.card_erase_of_mem hu_filt] at h1
          omega
        obtain ⟨es3, hes3_len, hes3_zone, hes3_eq, hes3_out⟩ := ih w3 hw3_img hw3_out hbad_lt
        refine ⟨c2 ++ es3, ?_, ?_, ?_, ?_⟩
        · rw [List.length_append, hc2_len, hkp]
          have h2le : 2 * l1Dist (w2.1 u) (y'.1 u) - 1 ≤ 2 * ((r + 2) * R) := by omega
          have hmul : (m + 1) * (2 * ((r + 2) * R)) = 2 * ((r + 2) * R) + m * (2 * ((r + 2) * R)) := by ring
          omega
        · intro e he; rcases List.mem_append.mp he with h1 | h2
          · exact hc2_zone e h1
          · exact hes3_zone e h2
        · intro z hz; rw [applyEdges_append]; exact hes3_eq z hz
        · intro z hz; rw [applyEdges_append]; exact hes3_out z hz
    obtain ⟨es2, hes2_len, hes2_zone, hes2_eq, hes2_out⟩ :=
      hphase2 C.card w1 hes1_img hes1_out (Finset.card_filter_le _ _)
    refine ⟨es1 ++ es2, ?_, ?_, ?_, ?_⟩
    · rw [List.length_append]; nlinarith
    · intro e he; rcases List.mem_append.mp he with h1 | h2
      · exact hes1_zone e h1
      · exact hes2_zone e h2
    · intro u hu; rw [applyEdges_append]; exact hes2_eq u hu
    · intro v hv; rw [applyEdges_append]; exact hes2_out v hv
  -- Strong induction on `rem.card` to iterate over all equivalence classes:
  have hiter : ∀ (m : ℕ), ∀ (rem : Finset (Fin r)),
      rem.card = m →
      (∀ u ∈ rem, ∀ v : Fin r, rel u v → v ∈ rem) →
      ∀ w : Xr d r,
        (∀ u ∈ rem, w.1 u = y.1 u) →
        (∀ u ∉ rem, w.1 u = y'.1 u) →
        ∃ es : List (Edge d),
          es.length ≤ 3 * m * ((r + 2) * R) ∧
          applyEdges es w = y' ∧
          ∀ k ≤ es.length, ∀ u : Fin r,
            l1Dist ((applyEdges (es.take k) w).1 u) (y.1 u) ≤ (3 * r + 4) * R := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro rem hcard hclosed w hrem_eq hdone_eq
      by_cases hem : rem = ∅
      · refine ⟨[], by simp, ?_, fun k hk u => ?_⟩
        · ext u j; rw [applyEdges_nil]; exact congrFun (hdone_eq u (by simp [hem])) j
        · rw [Nat.le_zero.mp hk, List.take_zero, applyEdges_nil, hdone_eq u (by simp [hem])]
          exact (hclose u).trans (hR_ge.trans (Nat.le_mul_of_pos_left R (by omega)))
      obtain ⟨u0, hu0⟩ := Finset.nonempty_iff_ne_empty.mpr hem
      let C : Finset (Fin r) := Finset.univ.filter (fun v => rel u0 v)
      have hC_sub : C ⊆ rem := fun v hv => hclosed u0 hu0 v (Finset.mem_filter.mp hv).2
      have hu0C : u0 ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ u0, hrel_refl u0⟩
      have hC_pos : 1 ≤ C.card := Finset.card_pos.mpr ⟨u0, hu0C⟩
      have hC_full : ∀ u ∈ C, ∀ v : Fin r, rel u v ↔ v ∈ C := fun u hu v => by
        have hu' : rel u0 u := (Finset.mem_filter.mp hu).2
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun huv => hrel_trans u0 u v hu' huv, fun hv => hrel_trans u u0 v (hrel_symm _ _ hu') hv⟩
      have hwOut : ∀ v ∉ C, w.1 v ∉ zone C := fun v hv => by
        have ⟨h1, h2⟩ := houtside_disj C hC_full v hv
        by_cases hvrem : v ∈ rem
        · rw [hrem_eq v hvrem]; exact h1
        · rw [hdone_eq v hvrem]; exact h2
      obtain ⟨esC, hesC_len, hesC_zone, hesC_eq, hesC_out⟩ :=
        hcluster_route C hC_full w (fun u hu => hrem_eq u (hC_sub hu)) hwOut
      let w' := applyEdges esC w
      let rem' := rem \ C
      have hsum_card : rem'.card + C.card = m := by
        rw [Finset.card_sdiff_add_card_eq_card hC_sub, hcard]
      have hrem'_lt : rem'.card < m := by omega
      have hrem'_closed : ∀ u ∈ rem', ∀ v : Fin r, rel u v → v ∈ rem' := fun u hu v huv => by
        have ⟨hurem, huC⟩ := Finset.mem_sdiff.mp hu
        refine Finset.mem_sdiff.mpr ⟨hclosed u hurem v huv, fun hvC => huC ?_⟩
        exact (hC_full v hvC u).mp (hrel_symm u v huv)
      have hw'_rem : ∀ u ∈ rem', w'.1 u = y.1 u := fun u hu => by
        have ⟨hurem, huC⟩ := Finset.mem_sdiff.mp hu
        rw [hesC_out u huC, hrem_eq u hurem]
      have hw'_done : ∀ u ∉ rem', w'.1 u = y'.1 u := fun u hu => by
        by_cases huC : u ∈ C
        · exact hesC_eq u huC
        · have hurem : u ∉ rem := fun h => hu (Finset.mem_sdiff.mpr ⟨h, huC⟩)
          rw [hesC_out u huC, hdone_eq u hurem]
      obtain ⟨esRest, hesRest_len, hesRest_eq, hesRest_disp⟩ :=
        ih rem'.card hrem'_lt rem' rfl hrem'_closed w' hw'_rem hw'_done
      refine ⟨esC ++ esRest, ?_, ?_, ?_⟩
      · rw [List.length_append]
        have : 3 * C.card * ((r + 2) * R) + 3 * rem'.card * ((r + 2) * R) =
            3 * m * ((r + 2) * R) := by rw [← hsum_card]; ring
        omega
      · rw [applyEdges_append]; exact hesRest_eq
      · intro k hk u
        by_cases hk1 : k ≤ esC.length
        · rw [List.take_append_of_le_length hk1]
          have hst := staysInSet_of_edges_in hesC_zone w k hk1 u
          by_cases huC : u ∈ C
          · have hu_zone : w.1 u ∈ zone C := ⟨u, huC, by rw [hrem_eq u (hC_sub huC), l1Dist_self]; omega⟩
            obtain ⟨v, hvC, hvdist⟩ := hst.2 hu_zone
            have huv : l1Dist (y.1 v) (y.1 u) ≤ r * R := hdiam v u ((hC_full v hvC u).mpr huC)
            have htri := l1Dist_triangle ((applyEdges (esC.take k) w).1 u) (y.1 v) (y.1 u)
            nlinarith
          · rw [hst.1 (hwOut u huC)]
            by_cases hurem : u ∈ rem
            · rw [hrem_eq u hurem, l1Dist_self]; omega
            · rw [hdone_eq u hurem]
              exact (hclose u).trans (hR_ge.trans (Nat.le_mul_of_pos_left R (by omega)))
        · rw [List.take_append, List.take_of_length_le (by omega), applyEdges_append]
          exact hesRest_disp (k - esC.length) (by rw [List.length_append] at hk; omega) u
  obtain ⟨es, hes_len, hes_eq, hes_disp⟩ :=
    hiter r Finset.univ (by simp) (fun _ _ _ _ => Finset.mem_univ _) y (fun _ _ => rfl) (fun _ h => absurd (Finset.mem_univ _) h)
  refine ⟨es, ?_, hes_eq, fun k hk u => ?_⟩
  · unfold chainLenBound
    calc es.length ≤ 3 * r * ((r + 2) * R) := hes_len
      _ ≤ 3 * r * ((r + 2) * scaleRad r r) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hR_le)
      _ ≤ 6 * r * (r + 2) * scaleRad r r := by nlinarith
  · exact (hes_disp k hk u).trans (Nat.mul_le_mul_left _ hR_le)

/-! ## Section 5: Dirichlet energy comparison and Nash inequality on `X_r` -/

/-- Equivalence between `Fin r → Lat d` and `Lat (r * d)` via `finProdFinEquiv`. -/
def flatEquiv (d r : ℕ) : (Fin r → Lat d) ≃ Lat (r * d) where
  toFun x k := x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun z u i := z (finProdFinEquiv (u, i))
  left_inv x := by funext u i; simp
  right_inv z := by funext k; exact congrArg z (finProdFinEquiv.apply_symm_apply k)

lemma flatEquiv_step {d r : ℕ} (z : Lat (r * d)) (k : Fin (r * d)) :
    let ui := finProdFinEquiv.symm k
    let x := (flatEquiv d r).symm z
    let x' := (flatEquiv d r).symm (Function.update z k (z k + 1))
    ∀ u : Fin r, l1Dist (x' u) (x u) ≤ 1 := by
  intro ui x x' u
  by_cases hu : u = ui.1
  · subst hu
    unfold l1Dist
    dsimp only [x, x']
    simp only [flatEquiv, Equiv.coe_fn_symm_mk]
    have hterm : ∀ i : Fin d,
        (Function.update z k (z k + 1) (finProdFinEquiv (ui.1, i)) - z (finProdFinEquiv (ui.1, i))).natAbs =
        if i = ui.2 then 1 else 0 := fun i => by
      by_cases hi : i = ui.2
      · subst hi
        have heq : finProdFinEquiv (ui.1, ui.2) = k := finProdFinEquiv.apply_symm_apply k
        simp [heq]
      · have hne : finProdFinEquiv (ui.1, i) ≠ k := fun h => by
          have h1 : (ui.1, i) = ui := by
            have := congrArg finProdFinEquiv.symm h
            simpa [ui] using this
          exact hi (congrArg Prod.snd h1)
        simp [Function.update, hne, hi]
    rw [Finset.sum_congr rfl fun i _ => hterm i]; simp
  · unfold l1Dist
    dsimp only [x, x']
    simp only [flatEquiv, Equiv.coe_fn_symm_mk]
    have hterm : ∀ i : Fin d,
        (Function.update z k (z k + 1) (finProdFinEquiv (u, i)) - z (finProdFinEquiv (u, i))).natAbs = 0 := fun i => by
      have hne : finProdFinEquiv (u, i) ≠ k := fun h => by
        have h1 : (u, i) = ui := by
          have := congrArg finProdFinEquiv.symm h
          simpa [ui] using this
        exact hu (congrArg Prod.fst h1)
      simp [Function.update, hne]
    rw [Finset.sum_congr rfl fun i _ => hterm i]; simp

/-- Ball of `l1Dist ≤ R` around `a : Lat d` is finite of size `≤ (2R + 1)^d`. -/
def l1Ball {d : ℕ} (a : Lat d) (R : ℕ) : Finset (Lat d) :=
  Fintype.piFinset (fun i : Fin d => Finset.Icc (a i - (R : ℤ)) (a i + (R : ℤ)))

lemma mem_l1Ball_of_l1Dist_le {d : ℕ} {a x : Lat d} {R : ℕ} (h : l1Dist x a ≤ R) :
    x ∈ l1Ball a R := by
  unfold l1Ball; rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have hi : (x i - a i).natAbs ≤ R :=
    (Finset.single_le_sum (f := fun j => (x j - a j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h
  omega

lemma card_l1Ball {d : ℕ} (a : Lat d) (R : ℕ) :
    (l1Ball a R).card = (2 * R + 1) ^ d := by
  unfold l1Ball
  rw [Fintype.card_piFinset]
  have h1 : ∀ i : Fin d, (Finset.Icc (a i - (R : ℤ)) (a i + (R : ℤ))).card = 2 * R + 1 := fun i => by
    rw [Int.card_Icc, show a i + (R : ℤ) + 1 - (a i - (R : ℤ)) = ((2 * R + 1 : ℕ) : ℤ) by push_cast; ring,
      Int.toNat_natCast]
  simp_rw [h1]; simp

/-- Full-lattice Nash inequality on `ℤ^D` (`D ≥ 3`) extracted from `TothPuncturedLatticeNashExtension`
with empty obstacle set `B = ∅`. -/
lemma full_lattice_nash (D : ℕ) (hD : 3 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Lat D → ℝ, (Function.support v).Finite →
      (∑' z : Lat D, |v z| ^ 2) ^ ((1 : ℝ) + 2 / (D : ℝ)) ≤
        C * (∑' e : Lat D × Fin D, (v (Function.update e.1 e.2 (e.1 e.2 + 1)) - v e.1) ^ 2) *
          (∑' z : Lat D, |v z|) ^ ((4 : ℝ) / (D : ℝ)) := by
  rcases Conjectures.EdgePublic.TothPuncturedLatticeNashExtension D hD with
    ⟨M, A₀, C, _, hA₀, hC, _, hnash⟩
  refine ⟨C, hC, fun v hv => ?_⟩
  let S : Finset (Lat D) := hv.toFinset
  let A : ℝ := max A₀ ((∑ z ∈ S, ∑ i : Fin D, |(z i : ℝ)|) + 1)
  have hA_ge : A₀ ≤ A := le_max_left _ _
  have hres := (hnash ∅ 0 A v hA_ge
    (fun _ _ => by rw [Finset.filter_empty, Finset.card_empty]; omega)
    hv
    (fun _ hz => absurd hz (Finset.notMem_empty _))
    (fun z hz => by
      by_contra hne
      have hzS : z ∈ S := hv.mem_toFinset.mpr hne
      have hnorm : ‖fun i : Fin D => (z i : ℝ) - ((0 : Fin D → ℤ) i : ℝ)‖ ≤ ∑ i : Fin D, |(z i : ℝ)| := by
        refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr fun i => ?_
        have h0 : ((0 : Fin D → ℤ) i : ℝ) = 0 := by simp
        rw [h0, sub_zero, Real.norm_eq_abs]
        exact Finset.single_le_sum (f := fun j : Fin D => |(z j : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      have hsum : (∑ i : Fin D, |(z i : ℝ)|) ≤ ∑ w ∈ S, ∑ i : Fin D, |(w i : ℝ)| :=
        Finset.single_le_sum (f := fun w : Lat D => ∑ i : Fin D, |(w i : ℝ)|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hzS
      have hlt : ‖fun i : Fin D => (z i : ℝ) - ((0 : Fin D → ℤ) i : ℝ)‖ < A := by
        have h1 : (∑ w ∈ S, ∑ i : Fin D, |(w i : ℝ)|) + 1 ≤ A := le_max_right _ _
        linarith
      linarith)).2
  refine hres.trans_eq ?_
  apply congrArg (· * (∑' z : Lat D, |v z|) ^ ((4 : ℝ) / (D : ℝ)))
  apply congrArg (C * ·)
  refine tsum_congr fun e => ?_
  simp only [Finset.notMem_empty, not_false_eq_true, and_self, ↓reduceIte]

/-- Cauchy-Schwarz inequality along a swap chain `es` of length `L`. -/
lemma sq_sub_applyEdges_le {d r : ℕ} (f : Xr d r → ℝ) (y : Xr d r) (es : List (Edge d)) :
    (f (applyEdges es y) - f y) ^ 2 ≤
      (es.length : ℝ) * ∑ k : Fin es.length,
        (f (swapXr es[k.1] (applyEdges (es.take k.1) y)) - f (applyEdges (es.take k.1) y)) ^ 2 := by
  have htele : f (applyEdges es y) - f y =
      ∑ k : Fin es.length,
        (f (swapXr es[k.1] (applyEdges (es.take k.1) y)) - f (applyEdges (es.take k.1) y)) := by
    have hgen : ∀ n ≤ es.length,
        f (applyEdges (es.take n) y) - f y =
          ∑ k ∈ Finset.range n,
            if hk : k < es.length then
              f (swapXr es[k] (applyEdges (es.take k) y)) - f (applyEdges (es.take k) y)
            else 0 := by
      intro n
      induction n with
      | zero => intro _; simp [applyEdges]
      | succ n ih =>
        intro hn
        have hlt : n < es.length := by omega
        rw [Finset.sum_range_succ, ← ih (by omega), dite_eq_left_of_eq_true (eq_true hlt)]
        rw [List.take_succ_eq_append_getElem hlt, applyEdges_append]
        simp only [applyEdges_cons, applyEdges_nil]
        ring
    have hfull := hgen es.length le_rfl
    rw [List.take_length] at hfull
    rw [hfull, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dite_eq_left_of_eq_true (eq_true k.2)]
  rw [htele]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin es.length)))
    (f := fun k : Fin es.length =>
      f (swapXr es[k.1] (applyEdges (es.take k.1) y)) - f (applyEdges (es.take k.1) y))
  simpa using hcs

/-- **Section 8.1 Main Theorem**: Full-lattice Nash inequality on `X_r` (`d ≥ 3, r ≥ 1`)
for the `r`-particle interchange Dirichlet energy! -/
theorem nash_Xr (d r : ℕ) (hd : 3 ≤ d) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Xr d r → ℝ, (Function.support f).Finite →
      (∑' x : Xr d r, (f x) ^ 2) ^ ((1 : ℝ) + 2 / ((r * d : ℕ) : ℝ)) ≤
        C * energyXr d r f * (∑' x : Xr d r, |f x|) ^ ((4 : ℝ) / ((r * d : ℕ) : ℝ)) := by
  have hd1 : 1 ≤ d := by omega
  have hD3 : 3 ≤ r * d := by nlinarith
  obtain ⟨CN, hCN_pos, hN_lat⟩ := full_lattice_nash (r * d) hD3
  let L : ℕ := chainLenBound r
  let M : ℕ := chainDispBound r
  let Ccong : ℝ := (L : ℝ) * (L : ℝ) * ((r * d : ℕ) : ℝ) * ((2 * (M + r) + 1 : ℕ) : ℝ) ^ (r * d)
  let Cfib : ℝ := ((r ^ r : ℕ) : ℝ) ^ ((4 : ℝ) / ((r * d : ℕ) : ℝ))
  let C : ℝ := CN * (2 * Ccong + 1) * Cfib
  have hC_pos : 0 < C := by
    dsimp only [C, Ccong, Cfib]
    have : 0 < ((r ^ r : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by omega))
    positivity
  refine ⟨C, hC_pos, fun f hf => ?_⟩
  let g : (Fin r → Lat d) → ℝ := fun x => f (projXr hd1 x)
  let v : Lat (r * d) → ℝ := fun z => g ((flatEquiv d r).symm z)
  -- Finite support of `g` and `v`
  have hg_supp : (Function.support g).Finite := by
    let S : Finset (Fin r → Lat d) := hf.toFinset.biUnion (projFiberBox hd1)
    refine S.finite_toSet.subset fun x hx => ?_
    simp only [Function.mem_support, g] at hx
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨projXr hd1 x, hf.mem_toFinset.mpr hx,
      mem_projFiberBox hd1 rfl⟩)
  have hv_supp : (Function.support v).Finite := by
    have heq : Function.support v = (flatEquiv d r) '' Function.support g := by
      ext z; simp only [Function.mem_support, Set.mem_image, v]
      constructor
      · intro h; exact ⟨(flatEquiv d r).symm z, h, Equiv.apply_symm_apply _ _⟩
      · rintro ⟨x, hx, rfl⟩; simpa using hx
    rw [heq]; exact hg_supp.image _
  -- Step 1: L^2 comparison `∑' y : Xr, (f y)^2 ≤ ∑' z, |v z|^2`
  have hL2 : (∑' y : Xr d r, (f y) ^ 2) ≤ ∑' z : Lat (r * d), |v z| ^ 2 := by
    have hv_eq : (∑' z : Lat (r * d), |v z| ^ 2) = ∑' x : Fin r → Lat d, (g x) ^ 2 := by
      rw [← Equiv.tsum_eq (flatEquiv d r)]
      refine tsum_congr fun x => by simp [v, sq_abs]
    rw [hv_eq]
    calc ∑' y : Xr d r, (f y) ^ 2
        = ∑' y : Xr d r, (g y.1) ^ 2 := tsum_congr fun y => by simp [g, projXr_of_injective hd1 y]
      _ ≤ ∑' x : Fin r → Lat d, (g x) ^ 2 := by
          rw [tsum_eq_sum (s := hf.toFinset) (fun y hy => by
            have : f y = 0 := by by_contra hne; exact hy (hf.mem_toFinset.mpr hne)
            simp [g, projXr_of_injective hd1 y, this])]
          rw [tsum_eq_sum (s := hg_supp.toFinset) (fun x hx => by
            have : g x = 0 := by by_contra hne; exact hx (hg_supp.mem_toFinset.mpr hne)
            simp [this])]
          have hsub : hf.toFinset.image Subtype.val ⊆ hg_supp.toFinset := by
            intro x hx
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
            rw [hg_supp.mem_toFinset, Function.mem_support]
            simpa [g, projXr_of_injective hd1 y] using hf.mem_toFinset.mp hy
          calc ∑ y ∈ hf.toFinset, (g y.1) ^ 2
              = ∑ x ∈ hf.toFinset.image Subtype.val, (g x) ^ 2 :=
                (Finset.sum_image (f := fun x => (g x) ^ 2) (fun a _ b _ hab => Subtype.val_injective hab)).symm
            _ ≤ ∑ x ∈ hg_supp.toFinset, (g x) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  -- Step 2: L^1 comparison `∑' z, |v z| ≤ r^r * ∑' y : Xr, |f y|`
  have hL1 : (∑' z : Lat (r * d), |v z|) ≤ ((r ^ r : ℕ) : ℝ) * ∑' y : Xr d r, |f y| := by
    have hv_eq : (∑' z : Lat (r * d), |v z|) = ∑' x : Fin r → Lat d, |g x| := by
      rw [← Equiv.tsum_eq (flatEquiv d r)]
      refine tsum_congr fun x => by simp [v]
    rw [hv_eq]
    rw [tsum_eq_sum (s := hg_supp.toFinset) (fun x hx => by
      have : g x = 0 := by by_contra hne; exact hx (hg_supp.mem_toFinset.mpr hne)
      simp [this])]
    rw [tsum_eq_sum (s := hf.toFinset) (fun y hy => by
      have : f y = 0 := by by_contra hne; exact hy (hf.mem_toFinset.mpr hne)
      simp [this])]
    have hmem_fib : ∀ x ∈ hg_supp.toFinset,
        |g x| = ∑ y ∈ hf.toFinset, if projXr hd1 x = y then |f y| else 0 := fun x hx => by
      have hmem : projXr hd1 x ∈ hf.toFinset := hf.mem_toFinset.mpr (hg_supp.mem_toFinset.mp hx)
      simp only [Finset.sum_ite_eq, hmem, ↓reduceIte]; rfl
    calc ∑ x ∈ hg_supp.toFinset, |g x|
        = ∑ x ∈ hg_supp.toFinset, ∑ y ∈ hf.toFinset, if projXr hd1 x = y then |f y| else 0 :=
          Finset.sum_congr rfl hmem_fib
      _ = ∑ y ∈ hf.toFinset, ∑ x ∈ hg_supp.toFinset, if projXr hd1 x = y then |f y| else 0 :=
          Finset.sum_comm
      _ ≤ ∑ y ∈ hf.toFinset, ∑ x ∈ projFiberBox hd1 y, |f y| := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => mem_projFiberBox hd1 (Finset.mem_filter.mp hx).2)
            (fun _ _ _ => abs_nonneg _)
      _ = ∑ y ∈ hf.toFinset, ((projFiberBox hd1 y).card : ℝ) * |f y| := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ hf.toFinset, ((r ^ r : ℕ) : ℝ) * |f y| :=
          Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_projFiberBox_le hd1 y)) (abs_nonneg _)
      _ = ((r ^ r : ℕ) : ℝ) * ∑ y ∈ hf.toFinset, |f y| := (Finset.mul_sum _ _ _).symm
  -- Step 3: Dirichlet energy comparison `E_{ℤ^{rd}}(v) ≤ 2 * Ccong * energyXr d r f`
  have hEn : (∑' e : Lat (r * d) × Fin (r * d),
        (v (Function.update e.1 e.2 (e.1 e.2 + 1)) - v e.1) ^ 2) ≤
      (2 * Ccong) * energyXr d r f := by
    let stepD : Lat (r * d) → Fin (r * d) → Lat (r * d) := fun z k => Function.update z k (z k + 1)
    let backD : Lat (r * d) → Fin (r * d) → Lat (r * d) := fun z k => Function.update z k (z k - 1)
    let Edom : Finset (Lat (r * d) × Fin (r * d)) :=
      (hv_supp.toFinset ×ˢ Finset.univ) ∪
        ((hv_supp.toFinset ×ˢ Finset.univ).image (fun p => (backD p.1 p.2, p.2)))
    have hEdom_eq : (∑' e : Lat (r * d) × Fin (r * d), (v (stepD e.1 e.2) - v e.1) ^ 2) =
        ∑ e ∈ Edom, (v (stepD e.1 e.2) - v e.1) ^ 2 := by
      refine tsum_eq_sum fun e he => ?_
      have h1 : v e.1 = 0 := by
        by_contra hne
        exact he (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hv_supp.mem_toFinset.mpr hne, Finset.mem_univ _⟩))
      have h2 : v (stepD e.1 e.2) = 0 := by
        by_contra hne
        apply he
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(stepD e.1 e.2, e.2),
          Finset.mem_product.mpr ⟨hv_supp.mem_toFinset.mpr hne, Finset.mem_univ _⟩, ?_⟩)
        refine Prod.ext ?_ rfl
        funext j; simp only [backD, stepD, Function.update]; split_ifs with hj <;> simp [hj]
      rw [h1, h2, sub_self, zero_pow two_ne_zero]
    -- Choose a swap chain for every `e ∈ Edom`!
    have hchain_ex : ∀ e : Lat (r * d) × Fin (r * d),
        ∃ es : List (Edge d),
          es.length ≤ L ∧
          applyEdges es (projXr hd1 ((flatEquiv d r).symm e.1)) =
            projXr hd1 ((flatEquiv d r).symm (stepD e.1 e.2)) ∧
          ∀ k ≤ es.length, ∀ u : Fin r,
            l1Dist ((applyEdges (es.take k) (projXr hd1 ((flatEquiv d r).symm e.1))).1 u)
              ((projXr hd1 ((flatEquiv d r).symm e.1)).1 u) ≤ M := by
      intro e
      let x := (flatEquiv d r).symm e.1
      let x' := (flatEquiv d r).symm (stepD e.1 e.2)
      refine exists_swap_chain_Xr hr (projXr hd1 x) (projXr hd1 x') (fun u => ?_)
      have h1 := projXr_l1Dist_lt hd1 x' u
      have h2 : l1Dist (x' u) (x u) ≤ 1 := flatEquiv_step e.1 e.2 u
      have h3 := projXr_l1Dist_lt hd1 x u
      have ht1 := l1Dist_triangle ((projXr hd1 x').1 u) (x' u) ((projXr hd1 x).1 u)
      have ht2 := l1Dist_triangle (x' u) (x u) ((projXr hd1 x).1 u)
      rw [l1Dist_comm (x u) ((projXr hd1 x).1 u)] at ht2
      omega
    choose ch hch_len hch_end hch_disp using hchain_ex
    -- Finite set of all visited states `w : Xr d r` across all `e ∈ Edom`
    let Wset : Finset (Xr d r) :=
      Edom.biUnion (fun e => Finset.univ.image (fun k : Fin (ch e).length =>
        applyEdges ((ch e).take k.1) (projXr hd1 ((flatEquiv d r).symm e.1))))
    have hstep_bd : ∀ e ∈ Edom,
        (v (stepD e.1 e.2) - v e.1) ^ 2 ≤
          (L : ℝ) * ∑ k : Fin (ch e).length,
            (f (swapXr ((ch e)[k.1]) (applyEdges ((ch e).take k.1) (projXr hd1 ((flatEquiv d r).symm e.1)))) -
              f (applyEdges ((ch e).take k.1) (projXr hd1 ((flatEquiv d r).symm e.1)))) ^ 2 := by
      intro e _
      have hve : v (stepD e.1 e.2) - v e.1 =
          f (applyEdges (ch e) (projXr hd1 ((flatEquiv d r).symm e.1))) -
          f (projXr hd1 ((flatEquiv d r).symm e.1)) := by
        simp only [v, g, hch_end e]
      rw [hve]
      have hcs := sq_sub_applyEdges_le f (projXr hd1 ((flatEquiv d r).symm e.1)) (ch e)
      refine hcs.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hch_len e))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    -- Bound the congestion at each pair `(w, eSw) : Xr d r × Edge d`
    have hcong : ∀ w ∈ Wset, ∀ eSw ∈ activeEdges w,
        ((Edom.filter (fun e => ∃ k : Fin (ch e).length,
            applyEdges ((ch e).take k.1) (projXr hd1 ((flatEquiv d r).symm e.1)) = w ∧
            (ch e)[k.1] = eSw)).card : ℝ) ≤
          ((r * d : ℕ) : ℝ) * ((2 * (M + r) + 1 : ℕ) : ℝ) ^ (r * d) := by
      intro w _ eSw _
      let boxX : Finset (Fin r → Lat d) :=
        Fintype.piFinset (fun u : Fin r => l1Ball (w.1 u) (M + r))
      let boxE : Finset (Lat (r * d) × Fin (r * d)) :=
        (boxX.image (flatEquiv d r)) ×ˢ Finset.univ
      have hsub : Edom.filter (fun e => ∃ k : Fin (ch e).length,
          applyEdges ((ch e).take k.1) (projXr hd1 ((flatEquiv d r).symm e.1)) = w ∧
          (ch e)[k.1] = eSw) ⊆ boxE := by
        intro e he
        obtain ⟨k, hwk, _⟩ := (Finset.mem_filter.mp he).2
        refine Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨(flatEquiv d r).symm e.1, ?_,
          Equiv.apply_symm_apply _ _⟩, Finset.mem_univ _⟩
        rw [Fintype.mem_piFinset]
        intro u
        apply mem_l1Ball_of_l1Dist_le
        have h1 := projXr_l1Dist_lt hd1 ((flatEquiv d r).symm e.1) u
        have h2 := hch_disp e k.1 k.2.le u
        rw [hwk, l1Dist_comm] at h2
        have htri := l1Dist_triangle ((flatEquiv d r).symm e.1 u)
          ((projXr hd1 ((flatEquiv d r).symm e.1)).1 u) (w.1 u)
        rw [l1Dist_comm ((flatEquiv d r).symm e.1 u) ((projXr hd1 ((flatEquiv d r).symm e.1)).1 u)] at htri
        omega
      have hcard_boxX : boxX.card = ((2 * (M + r) + 1 : ℕ) ^ d) ^ r := by
        dsimp only [boxX]
        rw [Fintype.card_piFinset]
        simp [card_l1Ball, Finset.prod_const]
      have hcard_boxE : boxE.card ≤ (r * d) * (2 * (M + r) + 1) ^ (r * d) := by
        dsimp only [boxE]
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
        calc (boxX.image (flatEquiv d r)).card * (r * d)
            ≤ boxX.card * (r * d) := Nat.mul_le_mul_right _ Finset.card_image_le
          _ = (r * d) * ((2 * (M + r) + 1) ^ d) ^ r := by rw [hcard_boxX, mul_comm]
          _ = (r * d) * (2 * (M + r) + 1) ^ (r * d) := by rw [← pow_mul, mul_comm d r]
      exact_mod_cast (Finset.card_le_card hsub).trans hcard_boxE
    -- Double-count the sum of squared swap differences over `(e ∈ Edom, k : Fin (ch e).length)`!
    have hdouble : ∑ e ∈ Edom, ∑ k : Fin (ch e).length,
          (f (swapXr ((ch e)[k.1]) (applyEdges ((ch e).take k.1) (projXr hd1 ((flatEquiv d r).symm e.1)))) -
            f (applyEdges ((ch e).take k.1) (projXr hd1 ((flatEquiv d r).symm e.1)))) ^ 2 ≤
        (L : ℝ) * (((r * d : ℕ) : ℝ) * ((2 * (M + r) + 1 : ℕ) : ℝ) ^ (r * d)) *
          ∑ w ∈ Wset, ∑ eSw ∈ activeEdges w, (f (swapXr eSw w) - f w) ^ 2 := by
      have hterm_eq : ∀ e ∈ Edom, ∑ k : Fin (ch e).length,
            (f (swapXr ((ch e)[k.1]) (applyEdges ((ch e).take k.1) (projXr hd1 ((flatEquiv d r).symm e.1)))) -
              f (applyEdges ((ch e).take k.1) (projXr hd1 ((flatEquiv d r).symm e.1)))) ^ 2 ≤
          ∑ w ∈ Wset, ∑ eSw ∈ activeEdges w,
            if ∃ k : Fin (ch e).length,
              applyEdges ((ch e).take k.1) (projXr hd1 ((flatEquiv d r).symm e.1)) = w ∧
              (ch e)[k.1] = eSw
            then (L : ℝ) * (f (swapXr eSw w) - f w) ^ 2 else 0 := by
        intro e he
        let wk : Fin (ch e).length → Xr d r := fun k =>
          applyEdges ((ch e).take k.1) (projXr hd1 ((flatEquiv d r).symm e.1))
        have h1 : ∀ k : Fin (ch e).length,
            (f (swapXr ((ch e)[k.1]) (wk k)) - f (wk k)) ^ 2 =
            ∑ w ∈ Wset, ∑ eSw ∈ activeEdges w,
              if wk k = w ∧ (ch e)[k.1] = eSw then (f (swapXr eSw w) - f w) ^ 2 else 0 := by
          intro k
          have hw_mem : wk k ∈ Wset := Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩
          by_cases he_act : (ch e)[k.1] ∈ activeEdges (wk k)
          · rw [Finset.sum_eq_single (wk k) (fun w _ hne => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne])
              (fun h => absurd hw_mem h)]
            rw [Finset.sum_eq_single ((ch e)[k.1]) (fun eSw _ hne => by simp [Ne.symm hne])
              (fun h => absurd he_act h)]
            simp
          · rw [swapXr_eq_self_of_not_mem_activeEdges he_act, sub_self, zero_pow two_ne_zero]
            symm
            refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun eSw heSw => ?_
            split_ifs with h
            · exfalso; exact he_act (h.1.symm ▸ h.2.symm ▸ heSw)
            · rfl
        calc ∑ k : Fin (ch e).length, (f (swapXr ((ch e)[k.1]) (wk k)) - f (wk k)) ^ 2
            = ∑ k : Fin (ch e).length, ∑ w ∈ Wset, ∑ eSw ∈ activeEdges w,
                if wk k = w ∧ (ch e)[k.1] = eSw then (f (swapXr eSw w) - f w) ^ 2 else 0 :=
              Finset.sum_congr rfl fun k _ => h1 k
          _ = ∑ w ∈ Wset, ∑ eSw ∈ activeEdges w, ∑ k : Fin (ch e).length,
                if wk k = w ∧ (ch e)[k.1] = eSw then (f (swapXr eSw w) - f w) ^ 2 else 0 := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ => Finset.sum_comm
          _ ≤ ∑ w ∈ Wset, ∑ eSw ∈ activeEdges w,
                if ∃ k : Fin (ch e).length, wk k = w ∧ (ch e)[k.1] = eSw
                then (L : ℝ) * (f (swapXr eSw w) - f w) ^ 2 else 0 := by
              refine Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun eSw _ => ?_
              split_ifs with hex
              · calc ∑ k : Fin (ch e).length,
                      (if wk k = w ∧ (ch e)[k.1] = eSw then (f (swapXr eSw w) - f w) ^ 2 else 0)
                    ≤ ∑ _k : Fin (ch e).length, (f (swapXr eSw w) - f w) ^ 2 :=
                      Finset.sum_le_sum fun k _ => by split_ifs; exact le_rfl; exact sq_nonneg _
                  _ = ((ch e).length : ℝ) * (f (swapXr eSw w) - f w) ^ 2 := by simp
                  _ ≤ (L : ℝ) * (f (swapXr eSw w) - f w) ^ 2 :=
                      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hch_len e)) (sq_nonneg _)
              · push Not at hex
                have hzero : ∀ k : Fin (ch e).length, ¬ (wk k = w ∧ (ch e)[k.1] = eSw) := fun k ⟨h1, h2⟩ =>
                  hex k h1 h2
                simp [hzero]
      calc ∑ e ∈ Edom, ∑ k : Fin (ch e).length,
              (f (swapXr ((ch e)[k.1]) (applyEdges ((ch e).take k.1) (projXr hd1 ((flatEquiv d r).symm e.1)))) -
                f (applyEdges ((ch e).take k.1) (projXr hd1 ((flatEquiv d r).symm e.1)))) ^ 2
          ≤ ∑ e ∈ Edom, ∑ w ∈ Wset, ∑ eSw ∈ activeEdges w,
              if ∃ k : Fin (ch e).length,
                applyEdges ((ch e).take k.1) (projXr hd1 ((flatEquiv d r).symm e.1)) = w ∧
                (ch e)[k.1] = eSw
              then (L : ℝ) * (f (swapXr eSw w) - f w) ^ 2 else 0 := Finset.sum_le_sum hterm_eq
        _ = ∑ w ∈ Wset, ∑ eSw ∈ activeEdges w, ∑ e ∈ Edom,
              if ∃ k : Fin (ch e).length,
                applyEdges ((ch e).take k.1) (projXr hd1 ((flatEquiv d r).symm e.1)) = w ∧
                (ch e)[k.1] = eSw
              then (L : ℝ) * (f (swapXr eSw w) - f w) ^ 2 else 0 := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ => Finset.sum_comm
        _ = ∑ w ∈ Wset, ∑ eSw ∈ activeEdges w,
              ((Edom.filter (fun e => ∃ k : Fin (ch e).length,
                applyEdges ((ch e).take k.1) (projXr hd1 ((flatEquiv d r).symm e.1)) = w ∧
                (ch e)[k.1] = eSw)).card : ℝ) * ((L : ℝ) * (f (swapXr eSw w) - f w) ^ 2) := by
            refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun eSw _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ w ∈ Wset, ∑ eSw ∈ activeEdges w,
              (((r * d : ℕ) : ℝ) * ((2 * (M + r) + 1 : ℕ) : ℝ) ^ (r * d)) *
                ((L : ℝ) * (f (swapXr eSw w) - f w) ^ 2) := by
            refine Finset.sum_le_sum fun w hw => Finset.sum_le_sum fun eSw heSw =>
              mul_le_mul_of_nonneg_right (hcong w hw eSw heSw) (by positivity)
        _ = (L : ℝ) * (((r * d : ℕ) : ℝ) * ((2 * (M + r) + 1 : ℕ) : ℝ) ^ (r * d)) *
              ∑ w ∈ Wset, ∑ eSw ∈ activeEdges w, (f (swapXr eSw w) - f w) ^ 2 := by
            simp_rw [← mul_assoc, ← Finset.mul_sum]; ring
    have hW_le : ∑ w ∈ Wset, ∑ eSw ∈ activeEdges w, (f (swapXr eSw w) - f w) ^ 2 ≤
        2 * energyXr d r f := by
      unfold energyXr
      have hrew : 2 * ((1 / 2 : ℝ) * ∑' x : Xr d r, ∑' e : Edge d, (f (swapXr e x) - f x) ^ 2) =
          ∑' x : Xr d r, ∑' e : Edge d, (f (swapXr e x) - f x) ^ 2 := by ring
      rw [hrew]
      simp_rw [← energyXr_inner_tsum f]
      exact (energyXr_outer_summable hf).sum_le_tsum Wset (fun _ _ => tsum_nonneg fun _ => sq_nonneg _)
    rw [hEdom_eq]
    calc ∑ e ∈ Edom, (v (stepD e.1 e.2) - v e.1) ^ 2
        ≤ ∑ e ∈ Edom, (L : ℝ) * ∑ k : Fin (ch e).length,
            (f (swapXr ((ch e)[k.1]) (applyEdges ((ch e).take k.1) (projXr hd1 ((flatEquiv d r).symm e.1)))) -
              f (applyEdges ((ch e).take k.1) (projXr hd1 ((flatEquiv d r).symm e.1)))) ^ 2 :=
          Finset.sum_le_sum hstep_bd
      _ = (L : ℝ) * ∑ e ∈ Edom, ∑ k : Fin (ch e).length,
            (f (swapXr ((ch e)[k.1]) (applyEdges ((ch e).take k.1) (projXr hd1 ((flatEquiv d r).symm e.1)))) -
              f (applyEdges ((ch e).take k.1) (projXr hd1 ((flatEquiv d r).symm e.1)))) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (L : ℝ) * ((L : ℝ) * (((r * d : ℕ) : ℝ) * ((2 * (M + r) + 1 : ℕ) : ℝ) ^ (r * d)) *
            ∑ w ∈ Wset, ∑ eSw ∈ activeEdges w, (f (swapXr eSw w) - f w) ^ 2) :=
          mul_le_mul_of_nonneg_left hdouble (Nat.cast_nonneg L)
      _ ≤ Ccong * (2 * energyXr d r f) := by
          have hCeq : (L : ℝ) * ((L : ℝ) * (((r * d : ℕ) : ℝ) * ((2 * (M + r) + 1 : ℕ) : ℝ) ^ (r * d)) *
              ∑ w ∈ Wset, ∑ eSw ∈ activeEdges w, (f (swapXr eSw w) - f w) ^ 2) =
              Ccong * ∑ w ∈ Wset, ∑ eSw ∈ activeEdges w, (f (swapXr eSw w) - f w) ^ 2 := by
            dsimp only [Ccong]; ring
          rw [hCeq]
          exact mul_le_mul_of_nonneg_left hW_le (by dsimp only [Ccong]; positivity)
      _ = (2 * Ccong) * energyXr d r f := by ring
  -- Step 4: Combine with `hN_lat v hv_supp`!
  have hlat := hN_lat v hv_supp
  have hL2_nn : 0 ≤ ∑' y : Xr d r, (f y) ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  have hL1_nn : 0 ≤ ∑' y : Xr d r, |f y| := tsum_nonneg fun _ => abs_nonneg _
  have hvL1_nn : 0 ≤ ∑' z : Lat (r * d), |v z| := tsum_nonneg fun _ => abs_nonneg _
  have hEn_nn : 0 ≤ energyXr d r f := energyXr_nonneg f
  have hexp1 : (0 : ℝ) ≤ 1 + 2 / ((r * d : ℕ) : ℝ) := by positivity
  have hexp2 : (0 : ℝ) ≤ 4 / ((r * d : ℕ) : ℝ) := by positivity
  calc (∑' x : Xr d r, (f x) ^ 2) ^ ((1 : ℝ) + 2 / ((r * d : ℕ) : ℝ))
      ≤ (∑' z : Lat (r * d), |v z| ^ 2) ^ ((1 : ℝ) + 2 / ((r * d : ℕ) : ℝ)) :=
        Real.rpow_le_rpow hL2_nn hL2 hexp1
    _ ≤ CN * (∑' e : Lat (r * d) × Fin (r * d),
          (v (Function.update e.1 e.2 (e.1 e.2 + 1)) - v e.1) ^ 2) *
          (∑' z : Lat (r * d), |v z|) ^ ((4 : ℝ) / ((r * d : ℕ) : ℝ)) := hlat
    _ ≤ CN * ((2 * Ccong) * energyXr d r f) *
          (((r ^ r : ℕ) : ℝ) * ∑' x : Xr d r, |f x|) ^ ((4 : ℝ) / ((r * d : ℕ) : ℝ)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hEn hCN_pos.le)
          (Real.rpow_le_rpow hvL1_nn hL1 hexp2) (Real.rpow_nonneg hvL1_nn _)
          (mul_nonneg hCN_pos.le (mul_nonneg (by dsimp only [Ccong]; positivity) hEn_nn))
    _ = CN * (2 * Ccong) * Cfib * energyXr d r f *
          (∑' x : Xr d r, |f x|) ^ ((4 : ℝ) / ((r * d : ℕ) : ℝ)) := by
        rw [Real.mul_rpow (Nat.cast_nonneg _) hL1_nn]; dsimp only [Cfib]; ring
    _ ≤ C * energyXr d r f * (∑' x : Xr d r, |f x|) ^ ((4 : ℝ) / ((r * d : ℕ) : ℝ)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hEn_nn) (Real.rpow_nonneg hL1_nn _)
        dsimp only [C]
        have hCfib_nn : 0 ≤ Cfib := by dsimp only [Cfib]; positivity
        have : CN * (2 * Ccong) * Cfib ≤ CN * (2 * Ccong + 1) * Cfib :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hCN_pos.le) hCfib_nn
        exact this

end
end TothPTL
