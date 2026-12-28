import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Join
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Module.Basic

section
noncomputable section
namespace ContrastSeparation

open Set
open scoped Pointwise

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {L : ℝ}

private def upper (L : ℝ) : Set (Y × ℝ) := {p | L * ‖p.1‖ < p.2}

private theorem upper_convex (hL : 0 ≤ L) : Convex ℝ (upper (Y := Y) L) := by
  intro x hx y hy a b ha hb hab
  change L * ‖x.1‖ < x.2 at hx
  change L * ‖y.1‖ < y.2 at hy
  change L * ‖a • x.1 + b • y.1‖ < a*x.2 + b*y.2
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (norm_add_le _ _) hL) ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
  rcases ha.eq_or_lt with ha | ha
  · subst a
    have e : b = 1 := by simpa using hab
    simpa [e] using hy
  have h := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha) (mul_le_mul_of_nonneg_left hy.le hb)
  linarith only [h]

private theorem safe_hull {D : Set (Y × ℝ)} (hd : Convex ℝ D) (hn : D.Nonempty)
    (h : ∀ p ∈ D, p.2 ≤ L * ‖p.1‖) :
    Disjoint (upper L) (convexHull ℝ (insert (0 : Y × ℝ) D)) := by
  rw [convexHull_insert hn, hd.convexHull_eq, convexJoin_singleton_left]
  refine disjoint_left.mpr ?_
  intro x hx he
  obtain ⟨p, ep⟩ := mem_iUnion.mp he
  obtain ⟨hp, a, b, _, hb, _, rfl⟩ := mem_iUnion.mp ep
  rw [smul_zero, zero_add] at hx
  change L * ‖b • p.1‖ < b * p.2 at hx
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb] at hx
  linarith only [hx, mul_le_mul_of_nonneg_left (h p hp) hb]

theorem dominate {D : Set (Y × ℝ)} (hd : Convex ℝ D) (hn : D.Nonempty)
    (hL : 0 ≤ L) (h : ∀ p ∈ D, p.2 ≤ L * ‖p.1‖) :
    ∃ q : Y →ₗ[ℝ] ℝ, (∀ y, |q y| ≤ L * ‖y‖) ∧ ∀ p ∈ D, p.2 ≤ q p.1 := by
  have hop : IsOpen (upper (Y := Y) L) :=
    isOpen_lt (continuous_const.mul continuous_fst.norm) continuous_snd
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_open (upper_convex hL) hop
    (convex_convexHull ℝ _) (safe_hull hd hn h)
  have hu0 : u ≤ 0 := by
    have e := hu 0 (subset_convexHull ℝ _ (mem_insert _ _))
    simpa using e
  let c := -f (0, 1)
  have hc : 0 < c := neg_pos.mpr ((hf (0, 1) (by simp [upper])).trans_le hu0)
  have rep (y : Y) (t : ℝ) : f (y, t) = f (y, 0) - c*t := by
    have e : (y, t) = (y, 0) + t • ((0, 1) : Y × ℝ) := by simp
    conv => lhs; rw [e, map_add, map_smul]
    simp only [c, smul_eq_mul]
    ring
  have huz : 0 ≤ u := by
    by_contra! he
    have ht : 0 < (-u)/c := div_pos (neg_pos.mpr he) hc
    have hs := hf (0, (-u)/c) (by simpa [upper] using ht)
    rw [rep, show f (0, 0) = 0 from map_zero f, mul_div_cancel₀ _ hc.ne'] at hs
    linarith only [hs]
  let q : Y →ₗ[ℝ] ℝ := c⁻¹ • (f.toLinearMap.comp (LinearMap.inl ℝ Y ℝ))
  have hq (y : Y) : c*q y = f (y, 0) := by
    change c*(c⁻¹*f (y, 0)) = _
    exact mul_inv_cancel_left₀ hc.ne' _
  have bound (y : Y) : q y ≤ L * ‖y‖ := by
    by_contra! he
    have hs := (hf (y, q y) he).trans_le hu0
    rw [rep, hq, sub_self] at hs
    exact lt_irrefl _ hs
  refine ⟨q, fun y => abs_le.mpr ⟨?_, bound y⟩, ?_⟩
  · have e := bound (-y)
    rw [map_neg, norm_neg] at e
    exact neg_le.mp e
  rintro ⟨y,t⟩ ht
  have e := huz.trans (hu (y,t) (subset_convexHull ℝ _ (mem_insert_of_mem _ ht)))
  rw [rep] at e
  apply le_of_mul_le_mul_left _ hc
  rw [hq]
  exact sub_nonneg.mp e

theorem affine_pair {A B : Set (Y × ℝ)} (ha : Convex ℝ A) (hb : Convex ℝ B)
    (na : A.Nonempty) (nb : B.Nonempty) (hL : 0 ≤ L)
    (h : ∀ x ∈ A, ∀ z ∈ B, x.2-z.2 ≤ L * ‖x.1-z.1‖) :
    ∃ (q : Y →ₗ[ℝ] ℝ) (d : ℝ), (∀ y, |q y| ≤ L * ‖y‖) ∧
       (∀ x ∈ A, x.2 ≤ q x.1+d) ∧ ∀ z ∈ B, q z.1+d ≤ z.2 := by
  obtain ⟨q, hq, bound⟩ := dominate (ha.sub hb) (na.sub nb) hL (by
    intro p hp
    obtain ⟨x, hx, z, hz, rfl⟩ := Set.mem_sub.mp hp
    exact h x hx z hz)
  let S := (fun x : Y × ℝ => x.2-q x.1) '' A
  have upperBound (z) (hz : z ∈ B) : ∀ t ∈ S, t ≤ z.2-q z.1 := by
    rintro _ ⟨x, hx, rfl⟩
    have e := bound (x-z) (Set.mem_sub.mpr ⟨x, hx, z, hz, rfl⟩)
    change x.2-z.2 ≤ q (x.1-z.1) at e
    rw [map_sub] at e
    linarith only [e]
  have bdd : BddAbove S := ⟨_, upperBound _ nb.choose_spec⟩
  refine ⟨q, sSup S, hq, ?_, ?_⟩
  · intro x hx
    have e : x.2-q x.1 ≤ sSup S := le_csSup bdd ⟨x, hx, rfl⟩
    linarith only [e]
  intro z hz
  have e : sSup S ≤ z.2-q z.1 := csSup_le (na.image _) (upperBound z hz)
  linarith only [e]

end ContrastSeparation
end
end

section
noncomputable section
namespace ContrastCut

open Finset
open scoped Classical

variable {V E : Type} [Fintype E] [Fintype V]

def mark (s : Finset V) (x : V) : ℝ := if x ∈ s then 1 else 0

def energy (a b : E → V) (w z : E → ℝ) (p g : V → ℝ) : ℝ :=
  (∑ e, (w e * |g (b e)-g (a e)| + z e * (g (b e)-g (a e)))) + ∑ v, p v * g v

variable (a b : E → V) (w z : E → ℝ) (p : V → ℝ)

theorem translate (hp : ∑ v, p v = 0) (g : V → ℝ) (c : ℝ) :
    energy a b w z p (fun x => g x - c) = energy a b w z p g := by
  simp only [energy, sub_sub_sub_cancel_right, mul_sub (p _) _ _, sum_sub_distrib, ← sum_mul, hp,
    zero_mul, sub_zero]

private theorem peel (g : V → ℝ) (h : ∀ x, 0 ≤ g x)
    (s : Finset V) (hs : ∀ x, x ∈ s ↔ 0 < g x) (c : ℝ) (hc : 0 ≤ c)
    (hm : ∀ x ∈ s, c ≤ g x) :
    energy a b w z p g = energy a b w z p (fun x => max 0 (g x-c)) +
      c*energy a b w z p (mark s) := by
  let r := fun x => max 0 (g x-c)
  have eq (x) : g x = r x+c*mark s x := by
    by_cases hx : x ∈ s
    · simp [r, mark, hx, max_eq_right (sub_nonneg.mpr (hm x hx))]
    have e := le_antisymm (le_of_not_gt (mt (hs x).mpr hx)) (h x)
    simp [r, mark, hx, e, max_eq_left (neg_nonpos.mpr hc)]
  have mono : Monotone (fun x : ℝ => max 0 (x-c)) :=
    fun _ _ hxy => max_le_max le_rfl (sub_le_sub hxy le_rfl)
  have ord (x y) (he : g x ≤ g y) : mark s x ≤ mark s y := by
    by_cases hx : x ∈ s
    · have hy := (hs y).mpr (((hs x).mp hx).trans_le he)
      simp [mark, hx, hy]
    simp [mark, hx]
    split <;> norm_num
  have splitAbs (x y) : |g y-g x| = |r y-r x|+c*|mark s y-mark s x| := by
    rcases le_total (g x) (g y) with e | e
    · rw [abs_of_nonneg (sub_nonneg.mpr e),
        abs_of_nonneg (sub_nonneg.mpr (show r x ≤ r y from mono e)),
        abs_of_nonneg (sub_nonneg.mpr (ord x y e))]
      rw [eq x, eq y]
      ring
    rw [abs_of_nonpos (sub_nonpos.mpr e),
      abs_of_nonpos (sub_nonpos.mpr (show r y ≤ r x from mono e)),
      abs_of_nonpos (sub_nonpos.mpr (ord y x e))]
    rw [eq x, eq y]
    ring
  unfold energy
  rw [mul_add, add_add_add_comm, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun e _ => ?_
    rw [splitAbs, eq (b e), eq (a e)]
    dsimp [r]
    ring
  refine sum_congr rfl fun v _ => ?_
  rw [eq v]
  dsimp [r]
  ring

theorem layers (hc : ∀ s : Finset V, s.Nonempty → s ≠ univ → 0 < energy a b w z p (mark s))
    (g : V → ℝ) (h : ∀ x, 0 ≤ g x) (root : V) (h0 : g root = 0) (h1 : ∃ v, 0 < g v) :
    0 < energy a b w z p g := by
  let s := univ.filter fun x => 0 < g x
  have hs (x) : x ∈ s ↔ 0 < g x := by simp [s]
  obtain ⟨v, hv⟩ := h1
  have hn : s.Nonempty := ⟨v, (hs v).mpr hv⟩
  have proper : s ≠ univ := fun e =>
    (lt_irrefl _) (h0 ▸ (hs root).mp (e.symm ▸ mem_univ root))
  obtain ⟨u, hu, small⟩ := exists_min_image s g hn
  have pos := (hs u).mp hu
  let r := fun x => max 0 (g x-g u)
  have hr (x) : 0 ≤ r x := le_max_left _ _
  have hroot : r root = 0 := by simp [r, h0, max_eq_left (neg_nonpos.mpr pos.le)]
  have dec : (univ.filter (fun x => 0 < r x)).card < s.card := by
    apply card_lt_card
    have sub : univ.filter (fun x => 0 < r x) ⊆ s := by
      intro x hx
      have e : 0 < max 0 (g x-g u) := (mem_filter.mp hx).2
      exact (hs x).mpr (pos.trans (sub_pos.mp ((lt_max_iff.mp e).resolve_left (lt_irrefl _))))
    exact (ssubset_iff_of_subset sub).mpr ⟨u, hu, by simp [r]⟩
  rw [peel a b w z p g h s hs (g u) pos.le small]
  refine add_pos_of_nonneg_of_pos ?_ (mul_pos pos (hc s hn proper))
  by_cases e : ∃ v, 0 < r v
  · exact (layers hc r hr root hroot e).le
  have hz : r = fun _ => 0 :=
    funext fun i => le_antisymm (le_of_not_gt fun hi => e ⟨i, hi⟩) (hr i)
  change 0 ≤ energy a b w z p r
  simp [hz, energy]
termination_by (univ.filter (fun x => 0 < g x)).card
decreasing_by exact dec

theorem positive (hp : ∑ v, p v = 0)
    (hc : ∀ s : Finset V, s.Nonempty → s ≠ univ → 0 < energy a b w z p (mark s))
    (g : V → ℝ) (u v : V) (hne : g u ≠ g v) : 0 < energy a b w z p g := by
  obtain ⟨x, _, h⟩ := exists_min_image univ g ⟨u, mem_univ u⟩
  rw [← translate a b w z p hp g (g x)]
  refine layers a b w z p hc _ (fun i => sub_nonneg.mpr (h i (mem_univ i))) x (sub_self _) ?_
  by_contra! e
  exact hne ((le_antisymm (sub_nonpos.mp (e u)) (h u (mem_univ _))).trans
    (le_antisymm (sub_nonpos.mp (e v)) (h v (mem_univ _))).symm)

end ContrastCut
end
end

section
noncomputable section
namespace ContrastGraph

open Finset ContrastCut
open scoped Classical

variable {V E : Type} [Fintype E] [Fintype V]

def diff (a b : E → V) (g : V → ℝ) (e : E) := g (b e)-g (a e)

def obj (a b : E → V) (p g : V → ℝ) (y : E → ℝ) :=
  (∑ e, |y e-diff a b g e|) + ∑ x, p x*g x

def slope (s : ℝ) := if s = 0 then (1 : ℝ) else 0

def label (s : ℝ) := s = 0 ∨ s = 1 ∨ s = -1

def allowed (s u : ℝ) := (s = 0 ∧ u = 0) ∨ (s = 1 ∧ 0 ≤ u) ∨ (s = -1 ∧ u ≤ 0)

theorem gain {s u : ℝ} (d : ℝ) (h : allowed s u) :
    slope s*|d|+(-s)*d ≤ |u-d|-|u| := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,he⟩ | ⟨rfl,he⟩
  · simp [slope]
  · rw [abs_of_nonneg he]
    norm_num [slope]
    linarith only [le_abs_self (u-d)]
  rw [abs_of_nonpos he]
  norm_num [slope]
  linarith only [neg_le_abs (u-d)]

theorem lower_edit (u d : ℝ) : -|d| ≤ |u-d|-|u| := by
  have h := abs_sub_le u d 0
  rw [sub_zero, sub_zero] at h
  linarith only [h]

theorem old_max {s : ℝ} (d : ℝ) (h : label s) :
    slope s*|d|+(-s)*d ≤ |d| := by
  rcases h with rfl | rfl | rfl <;> norm_num [slope] <;>
    linarith only [le_abs_self d, neg_le_abs d]

variable (a b : E → V) (p : V → ℝ) (z : E → ℝ) (bad : Finset E)

def paid (e : E) : ℝ := if e ∈ bad then -1 else slope (z e)
def signCost (e : E) : ℝ := if e ∈ bad then 0 else -z e

theorem cut_edit (hz : ∀ e, label (z e)) (s : Finset V) :
    energy a b (slope ∘ z) (-z) p (mark s) - 2*(bad.card : ℝ) ≤
      energy a b (paid z bad) (signCost z bad) p (mark s) := by
  have h (e) :
      (slope ∘ z) e*|diff a b (mark s) e|+(-z) e*diff a b (mark s) e -
        (if e ∈ bad then 2 else 0) ≤
      paid z bad e*|diff a b (mark s) e|+signCost z bad e*diff a b (mark s) e := by
    by_cases he : e ∈ bad
    · have d : |diff a b (mark s) e| ≤ 1 := by
        unfold diff mark
        split <;> split <;> norm_num
      simp only [paid, signCost, ite_eq_left he, Function.comp_apply, Pi.neg_apply]
      linarith only [old_max (diff a b (mark s) e) (hz e), d]
    simp [paid, signCost, he]
  have hsum := sum_le_sum (s := univ) (fun e _ => h e)
  have n : (∑ e : E, if e ∈ bad then (2 : ℝ) else 0) = 2*(bad.card : ℝ) := by
    rw [← sum_filter, show univ.filter (fun e => e ∈ bad) = bad by ext; simp]
    simp [mul_comm]
  rw [sum_sub_distrib, n] at hsum
  unfold energy
  unfold diff at hsum
  linarith only [hsum]

theorem change (g v : V → ℝ) (u : E → ℝ) (hu : ∀ e ∉ bad, allowed (z e) (u e)) :
    energy a b (paid z bad) (signCost z bad) p v ≤
    obj a b p (g+v) (diff a b g+u) - obj a b p g (diff a b g+u) := by
  have h (e) :
      paid z bad e*|diff a b v e|+signCost z bad e*diff a b v e ≤
       |(diff a b g+u) e-diff a b (g+v) e|-|(diff a b g+u) e-diff a b g e| := by
    rw [show (diff a b g+u) e-diff a b (g+v) e = u e-diff a b v e by
      simp only [diff, Pi.add_apply]; ring]
    simp only [Pi.add_apply, add_sub_cancel_left]
    by_cases he : e ∈ bad
    · simpa [paid, signCost, he] using lower_edit (u e) (diff a b v e)
    simpa [paid, signCost, he] using gain (diff a b v e) (hu e he)
  have hsum := sum_le_sum (s := univ) (fun e _ => h e)
  rw [sum_sub_distrib] at hsum
  unfold energy obj
  simp only [Pi.add_apply, mul_add (p _) _ _, sum_add_distrib]
  simp only [diff, Pi.add_apply, sum_add_distrib] at hsum
  simp only [diff, Pi.add_apply]
  linarith only [hsum]

theorem exact (hp : ∑ x, p x = 0) (hz : ∀ e, label (z e)) (r : ℕ) (hr : bad.card ≤ r)
    (hc : ∀ s : Finset V, s.Nonempty → s ≠ univ →
      2*(r : ℝ) < energy a b (slope ∘ z) (-z) p (mark s))
    (g h : V → ℝ) (root : V) (h0 : h root = g root) (ne : h ≠ g)
    (u : E → ℝ) (hu : ∀ e ∉ bad, allowed (z e) (u e)) :
    obj a b p g (diff a b g+u) < obj a b p h (diff a b g+u) := by
  have good (s : Finset V) (hs : s.Nonempty) (ht : s ≠ univ) :
      0 < energy a b (paid z bad) (signCost z bad) p (mark s) := by
    have e : (bad.card : ℝ) ≤ r := by exact_mod_cast hr
    linarith only [hc s hs ht, cut_edit a b p z bad hz s, e]
  obtain ⟨v, hv⟩ := Function.ne_iff.mp ne
  have nonconst : (h-g) v ≠ (h-g) root := by simp [h0, sub_ne_zero.mpr hv]
  have strict := positive a b _ _ p hp good (h-g) v root nonconst
  have gap := change a b p z bad g (h-g) u hu
  rw [add_sub_cancel] at gap
  exact sub_pos.mp (strict.trans_le gap)

end ContrastGraph
end
end

theorem Conjectures.AiFoundations.SignedCutRecovery :
  (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] (a b : E → V) (p : V → ℝ)
    (z : E → ℝ) (r : ℕ) (B : Finset E),
    let D := fun (v : V → ℝ) (e : E) => v (b e) - v (a e)
    let I := fun (s : Finset V) (x : V) => if x ∈ s then (1 : ℝ) else 0
    let F := fun (y : E → ℝ) (v : V → ℝ) =>
      (∑ e, |y e - D v e|) + ∑ x, p x * v x
    (∑ x, p x) = 0 → (∀ e, z e = 0 ∨ z e = 1 ∨ z e = -1) → B.card ≤ r →
    (∀ s : Finset V, s.Nonempty → s ≠ Finset.univ →
      2*(r : ℝ) < (∑ e, ((if z e = 0 then (1 : ℝ) else 0)*|D (I s) e| +
       (-z e)*D (I s) e)) + ∑ x, p x*I s x) →
    ∀ (g h : V → ℝ) (root : V), h root = g root → h ≠ g →
      ∀ u : E → ℝ, (∀ e ∉ B, (z e = 0 ∧ u e = 0) ∨
        (z e = 1 ∧ 0 ≤ u e) ∨ (z e = -1 ∧ u e ≤ 0)) →
          F (D g + u) g < F (D g + u) h) := by
  classical
  intro V E _ _ a b p z r B D I F hp hz hr hc g h root he ne u hu
  exact ContrastGraph.exact a b p z B hp hz r hr hc g h root he ne u hu
