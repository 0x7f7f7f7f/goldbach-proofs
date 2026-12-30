import Conjectures.Bsd.PortErStripZeroFree.L104
import Conjectures.Bsd.PortErStripZeroFree.L107
import Conjectures.Bsd.PortErStripZeroFree.L109

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Motives/GaloisMarks/MidpointPairing.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Marks
open MeasureTheory Set Real Filter Topology
open Integers (PrimePlace placesOver window primesIn log_prime_pos prime_pos weight_pos)
open scoped BigOperators
variable {L : Lin} [World L] {I : Type*} {N X Y : L.Sub Unit} {S : Set Site}

theorem inf_sup_indep (x : Indep X N) (y : Indep Y N) : X ⊓ Y ⊔ N = (X ⊔ N) ⊓ (Y ⊔ N) := by simpa using inf_sup_pow x y

theorem dist_sup_indep (x : Indep X N) (y : Indep Y N) : dist (X ⊔ N) (Y ⊔ N) = dist X Y * (1 - rk N) := by simpa using dist_sup_pow x y

theorem abs_rk_sub_le_of {L' : Lin} [Ranked L'] (φ : Spec L L') {x y : L'.Sub Unit} {r} (h : dist x y ≤ r) : |rk X - rk Y| ≤ dist x (φ X) + dist y (φ Y) + r := by
  rw [← φ.rk_eq X, ← φ.rk_eq Y]; linarith [abs_rk_sub_le (φ X) (φ Y), dist_triangle4 (φ X) x y (φ Y), dist_comm (φ X) x]

theorem shares_sup {x : I → L.Sub Unit} (h : ∀ i, On S (x i)) (n : On S N) (o : On Sᶜ Y) (p : rk Y < 1) (t) : shares (N ⊔ Y) x t = shares N x t := by
  have k i := (On S).sup (h i) n
  simp only [shares, ← sup_assoc]
  rw [← t.map_eval (Flag.isLat_class (On S)) k (· ⊔ Y) (fun _ _ _ _ => sup_sup_distrib_right ..)
    fun _ _ a b => inf_sup_indep (On.indep_compl a o) (On.indep_compl b o), (On.indep_compl n o).rk_sup,
    (On.indep_compl (t.eval_mem (Flag.isLat_class (On S)) k) o).rk_sup, ← mul_div_mul_right _ (1 - rk N) (sub_pos.2 p).ne']
  congr 1 <;> ring

variable [Sheaves L] [Places L] [Locals L] {D : PrimeDivisors L Nat.Primes} {G : Type} [Group G] [Fintype G]
  {w : ℕ} {e h H ℓ ξ P : ℝ} {ω : PrimePlace L}

namespace Setup
variable (A : Setup D G)

structure Copy where
  ϖ : Equiv.Perm Site
  fix : ∀ s ∈ A.S, ϖ s = s
  disjoint : Disjoint (A.C.sites ∪ A.S) (ϖ '' A.C.sites)

instance : Nonempty A.Copy := let ⟨ϖ, a, b⟩ := exists_copy A.countable A.C.countable (A.C.countable.union A.countable) A.disjoint.symm; ⟨ϖ, a, b⟩

variable {A} (U : A.Copy) (B : Leaves L)

namespace Copy

def K (w : ℕ) (ξ ℓ H : ℝ) (g : G) : L.Sub Unit := A.K w ξ ℓ H g ⊔ perm U.ϖ (A.StripKernel w (w ^ 5) ξ g)

@[simp] def leaves (w : ℕ) (δ h ξ : ℝ) (g : G) : Kind × ℕ → L.Sub Unit
  | (.lower, k) => perm U.ϖ (B.X k)
  | i => A.onStrips B w δ h ξ g i

def σ (w : ℕ) (δ h : ℝ) (E : Term (Kind × ℕ)) (ξ : ℝ) (g : G) : ℝ := shares (U.K w ξ (δ * (1 + δ)) (h * (1 + δ)) g) (U.leaves B w δ h ξ g) E

omit [Locals L] [Fintype G] in
theorem indep {ξ' ℓ' H' g g'} : Indep (A.K w ξ ℓ H g) (perm U.ϖ (A.K w ξ' ℓ' H' g')) := On.indep (On.inl (A.on_K ..)) (On.image (A.on_K ..) _) U.disjoint

omit [Locals L] in
theorem rk_K (k : A.BoundsData w) (f : Fits w ℓ H) (ξ g) : rk (U.K w ξ ℓ H g) = 1 - co G w ℓ H * cop G w := by
  simp [K, U.indep.rk_sup, A.rk_K _ _ f, A.rk_K _ _ (k.fits (k.pow 5))]

theorem near (k : A.BoundsData w) (f : Fits w ℓ H) (l : ((w : ℝ) ^ 25)⁻¹ ≤ ℓ) (l' : ((w : ℝ) ^ 25)⁻¹ ≤ H) (o : A.Fine ω)
    (m : log ω.1 ∈ Ico P (P + ((w : ℝ) ^ 26)⁻¹)) (g) :
    dist (redAt ω.2 (D.thick ((w : ℝ) ^ 26)⁻¹ (ξ - P - A.t) ω) (U.K w ξ ℓ H (g * A.F ω))) (redAt _ _ (U.K w (ξ - P) ℓ H g)) ≤
      8 / w * (co G w ℓ H * cop G w) := by
  have pw := k.pos
  obtain ⟨r, hr⟩ : ∃ r, ((w : ℝ) ^ 26)⁻¹ = r := ⟨_, rfl⟩
  have pr : 0 < r := by rw [← hr]; positivity
  have eq : ((w : ℝ) ^ 25)⁻¹ = w * r := by rw [← hr]; field_simp
  rw [hr] at m ⊢
  have a := thick_pos o.1 pr (ξ - P - A.t)
  have key {ℓ H} (f : Fits w ℓ H) (l : ((w : ℝ) ^ 25)⁻¹ ≤ ℓ) (l' : ((w : ℝ) ^ 25)⁻¹ ≤ H) :
      let N := A.K w (ξ + r) (ℓ - r) (H - r) (g * A.F ω)
      A.K w ξ ℓ H (g * A.F ω) ≤ N ∧ ReductionLE ω.2 (D.thick r (ξ - P - A.t) ω) (A.K w (ξ - P) ℓ H g) N ∧ (1 - 2 / w) * co G w ℓ H ≤ 1 - rk N := by
    rw [eq] at l l'
    have f' : Fits w (ℓ - r) (H - r) := by obtain ⟨⟩ := f; constructor <;> nlinarith [k.big]
    refine ⟨A.K_le _ _ f f'.thick.le (by linarith) (by linarith) (by linarith),
      o.crosses g f f'.thick.le pr (by linarith) (by linarith [m.2]) (by linarith [m.1]), ?_⟩
    rw [A.rk_K _ _ f', sub_sub_cancel]; unfold co; field_simp; nlinarith [f.pos, f.thick, mul_pos pw (mul_pos pr pr)]
  obtain ⟨x, y, z⟩ := key f l l'
  obtain ⟨x', y', z'⟩ := key (k.fits (k.pow 5)) (by grw [← pow_mul, k.pow_le 10 25]) (by rw [← pow_mul])
  have u := (redAt ω.2 (D.thick r (ξ - P - A.t) ω)).mono (sup_le_sup x ((perm U.ϖ).mono x'))
  have v := sup_le_sup (y.le o.regular a) (ReductionLE.le (R := perm U.ϖ _) (Q := perm U.ϖ _) (by simpa only [ReductionLE, Integers.locDist_perm, Emb.rk_eq] using y') o.regular a)
  rw [← redAt_sup_indep U.indep, ← redAt_sup_indep U.indep] at v
  have := f.co_pos (G := G); have : 0 < cop G w := (k.fits (k.pow 5)).co_pos
  have : 0 ≤ 1 - 2 / (w : ℝ) := sub_nonneg.2 ((div_le_one pw).2 (by linarith [k.big]))
  refine ((dist_triangle_right ..).trans (add_le_add (dist_of_le u).le (dist_of_le v).le)).trans ?_
  simp only [Spec.rk_eq]; rw [← K, ← K, U.rk_K k f, U.rk_K k f, U.indep.rk_sup, Emb.rk_eq]
  grw [← mul_le_mul z z' (by positivity) (sub_nonneg.2 (rk_le_one _))]
  have : 0 ≤ 8 / (w : ℝ) ^ 2 * (co G w ℓ H * cop G w) := by positivity
  linear_combination this

end Copy

namespace Scale
variable {B} {s : ℕ → ℝ} (c : A.Scale w e) (m : h ∈ Icc e e⁻¹) (x : ∀ k, A.Level w e (B.τ k) (s k) (B.X k))
include c m x

theorem light_leaves (ξ g i) : Light (w ^ 9 * exp (-A.t) + 2 * w ^ 4 * exp (ξ - A.t)) (U.K w ξ (e ^ 5 * (1 + e ^ 5)) (h * (1 + e ^ 5)) g)
    (U.leaves B w (e ^ 5) h ξ g i) := by
  have k := c.le; have f := (c.short m).fits; have f' := k.fits (k.pow 5); have := c.pos; have := (c.short m).thick
  have K {H} (p : 0 < H) (l : H ≤ h * (1 + e ^ 5)) : Bdl (U.K w ξ (e ^ 5 * (1 + e ^ 5)) H g) ∧
      ht (U.K w ξ (e ^ 5 * (1 + e ^ 5)) H g) ≤ 2 * w ^ 4 * exp (ξ - A.t) * (1 - rk (U.K w ξ (e ^ 5 * (1 + e ^ 5)) (h * (1 + e ^ 5)) g)) := by
    obtain ⟨a, b⟩ := k.ht_K f (c.flat m) p l ξ g
    obtain ⟨a', b'⟩ := k.ht_K f' c.inv_pow_five_pow_five_le f'.thick le_rfl ξ g
    refine ⟨Bdl.sup a (by simpa), ?_⟩
    rw [Copy.K, Copy.K, U.indep.ht_sup a (by simpa), U.indep.rk_sup, ht_perm _ a', Emb.rk_eq]
    linarith [mul_le_mul_of_nonneg_left b (sub_nonneg.2 (rk_le_one (A.StripKernel w (w ^ 5) ξ g))),
      mul_le_mul (sub_le_sub_left (rk_mono (A.K_le ξ g f p.le l le_rfl le_rfl)) 1) b' (ht_nonneg a') (sub_nonneg.2 (rk_le_one _))]
  have T {X} (x : Trimmed (w ^ 9 * exp (-A.t)) X) := Light.of_trimmed x (by positivity) (K f.thick le_rfl).1 (K f.thick le_rfl).2
  obtain ⟨_ | _ | _ | _, j⟩ := i
  · have t := (x j).trimmed
    exact T ⟨by simpa using t.bdl, fun {Y} b l => by
      simpa [ht_perm _ b, ht_perm _ t.bdl] using t.le (Y := perm U.ϖ⁻¹ Y) (by simpa) (by simpa using (perm U.ϖ⁻¹).mono l)⟩
  · exact T (x j).trimmed
  · exact T ⟨(B.neutral j).1, fun b l => (sub_nonpos.2 ((B.neutral j).2.trans_le (ht_nonneg b))).trans (mul_nonneg (by positivity) (sub_nonneg.2 (rk_mono l)))⟩
  obtain ⟨r, r'⟩ := B.mem j
  have le : B.r j * h + h * e ^ 5 ≤ h * (1 + e ^ 5) := by nlinarith
  have l := A.K_le ξ g f (by positivity) le le_rfl le_rfl
  have := (Light.of_le (sup_le_sup_right l _) (K (by positivity) le).1 (K (by positivity) le).2).mono
    (le_add_of_nonneg_left (b := w ^ 9 * exp (-A.t)) (by positivity))
  simp only [Light, Copy.K, redAt_sup_indep U.indep, ← sup_sup_distrib_right] at this
  simpa only [Light, Copy.leaves, onStrips, Copy.K, redAt_sup_indep U.indep, sup_assoc] using this

omit x in
theorem near_leaves (o : A.Fine ω) (mem : log ω.1 ∈ Ico P (P + ((w : ℝ) ^ 26)⁻¹)) (g i) :
    letI r := redAt ω.2 (D.thick ((w : ℝ) ^ 26)⁻¹ (ξ - P - A.t) ω)
    dist (r (U.leaves B w (e ^ 5) h ξ (g * A.F ω) i) ⊔ r (U.K w ξ (e ^ 5 * (1 + e ^ 5)) (h * (1 + e ^ 5)) (g * A.F ω)))
      (r (U.leaves B w (e ^ 5) h (ξ - P) g i) ⊔ r (U.K w (ξ - P) (e ^ 5 * (1 + e ^ 5)) (h * (1 + e ^ 5)) g)) ≤
        8 / w * (co G w (e ^ 5 * (1 + e ^ 5)) (h * (1 + e ^ 5)) * cop G w) := by
  have k := c.le; have S := c.short m; have pw := k.pos; have := c.pos; have := S.thick
  have pc : 0 < cop G w := (k.fits (k.pow 5)).co_pos
  have small : ((w : ℝ) ^ 25)⁻¹ ≤ e * e ^ 5 := by grw [← k.le_pow 25]; linarith [c.inv, c.gap 6 7]
  have near {H} (a : h * e ^ 5 ≤ H) (b : H ≤ h * (1 + e ^ 5)) := (U.near (ξ := ξ) k ⟨S.fits.pos, S.fits.le, lt_of_lt_of_le (by positivity) a, b.trans S.fits.thin⟩
    (by linarith [c.gap 5 6, c.gap 0 10]) (by grw [small, ← a, ← m.1]) o mem g).trans
      (show _ ≤ 8 / w * (co G w (e ^ 5 * (1 + e ^ 5)) (h * (1 + e ^ 5)) * cop G w) by gcongr _ * (?_ * _); unfold co; gcongr)
  obtain ⟨_ | _ | _ | _, j⟩ := i <;> simp only [Copy.leaves, onStrips]
  iterate 3 exact (dist_sup_sup ..).trans (by simpa only [Copy.leaves, onStrips, dist_self, zero_add] using near (by linarith) le_rfl)
  obtain ⟨r, r'⟩ := B.mem j
  have le : B.r j * h + h * e ^ 5 ≤ h * (1 + e ^ 5) := by nlinarith
  simpa only [Copy.leaves, onStrips, Copy.K, redAt_sup_indep U.indep, ← sup_assoc,
    fun a ξ g => sup_eq_left.2 ((redAt ω.2 a).mono (A.K_le ξ g S.fits (by positivity) le le_rfl le_rfl))] using near (by nlinarith) le

theorem compare_low (f : Beyond (w ^ 6) ξ) (E) :
    ∀ᶠ P in atTop, 𝔼 g', 𝔼 g, |U.σ B w (e ^ 5) h E ξ g - U.σ B w (e ^ 5) h E (ξ - P) g'| ≤ E.size * e := by
  classical
  have k := c.le; have S := c.short m; have pw := k.pos; have := c.pos; have := S.thick; have := E.size_pos
  have pr : 0 < ((w : ℝ) ^ 26)⁻¹ := by positivity
  have pc : 0 < cop G w := (k.fits (k.pow 5)).co_pos
  have pm := mul_pos (S.fits.co_pos (G := G)) pc
  have T ξ := cost_lengthBound_expect fun g => sub_sub_cancel (1 : ℝ) _ ▸ U.rk_K k S.fits ξ g ▸ (Light.tracks (c.light_leaves U m x ξ g) E).hasTotalLengthLeCost_dist_of_tracks
  filter_upwards [mean_remote (D := D) (T ξ) pr (ξ - A.t) ((w : ℝ) ^ 26)⁻¹ (mul_pos (by positivity : 0 < E.size / w ^ 27) pm), eventually_ge_atTop ξ,
    eventually_beyond (w ^ 13), eventually_all.2 (A.eventually_colour pr)] with P high l far col
  have low := mean_thick (D := D) (T (ξ - P)) pr (ξ - P - A.t) ((w : ℝ) ^ 26)⁻¹ P
  rw [sub_right_comm] at high
  set u := fun (y : G) => 𝔼 g, |U.σ B w (e ^ 5) h E ξ (g * y) - U.σ B w (e ^ 5) h E (ξ - P) g| with hu
  have main : MeanLE (window D ((w : ℝ) ^ 26)⁻¹ P) (18 * E.size / w ^ 27) fun ω => u (A.F ω) := by
    refine (((high.add low).div pm.le).add (.const _ (E.size * (8 / w)))).mono ?_
      ((k.ae_fine (far.of_le (by positivity) (k.pow_le 5 13))).mono fun ω ⟨mem, o⟩ => ?_)
    · generalize co G w _ _ * cop G w = μ at *
      have : w ^ 9 * exp (-A.t) + 2 * w ^ 4 * exp (ξ - P - A.t) ≤ w ^ 19 * exp (-A.t) := by
        grw [show ξ - P - A.t ≤ -A.t by linarith, ← add_mul]; gcongr; linarith [k.gap 9 19, k.gap 4 19, (k.pow 19).pos]
      grw [this, mul_assoc _ _ (exp P), ← exp_add, show ξ - P - A.t + P = ξ + -A.t by ring, exp_add, ← show _ ≤ exp ξ from f, real_window,
        ((k.pow 13).weight far pr.le le_rfl).2]
      field_simp; norm_num
    rw [← expect_mul_right _ (A.F ω), ← Finset.expect_add_distrib, Finset.expect_div, ← Fintype.expect_const (ι := G) (E.size * (8 / w)), ← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun g _ => ?_
    simp only [Copy.σ, shares, U.rk_K k S.fits, sub_sub_cancel]
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos pm, div_add' _ _ _ pm.ne', mul_assoc E.size]; gcongr ?_ / _
    have near := E.sum_le (c.near_leaves (B := B) (ξ := ξ) U m o mem g)
    with_reducible exact abs_rk_sub_le_of (redAt ω.2 _) ((E.dist_le _ _).trans near)
  have eq (ω) : u (A.F ω) = ∑ y, (A.F ⁻¹' {y}).indicator (fun _ => u y) ω := by simp [indicator_apply]
  have int (y) (_ : y ∈ Finset.univ) := (integrable_const (μ := window D ((w : ℝ) ^ 26)⁻¹ P) (u y)).indicator (A.measurableSet_F {y})
  simp only [eq] at main
  replace main := main.integral_le (integrable_finsetSum _ int)
  simp only [integral_finsetSum _ int, integral_indicator_const _ (A.measurableSet_F _), smul_eq_mul] at main
  grw [← Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (col y) (by positivity : 0 ≤ u y), ← Finset.mul_sum, ← Fintype.card_mul_expect] at main
  have swap : 𝔼 y, u y = 𝔼 g', 𝔼 g, |U.σ B w (e ^ 5) h E ξ g - U.σ B w (e ^ 5) h E (ξ - P) g'| :=
    (Finset.expect_comm ..).trans (Finset.expect_congr rfl fun g _ => Fintype.expect_equiv (.mulLeft g) _ _ fun _ => rfl)
  grw [← swap, ← show 36 * (w : ℝ)⁻¹ ≤ e by linarith [c.inv, c.gap 1 7]]
  generalize 𝔼 y, u y = a at *; field_simp at main ⊢; linarith

theorem exists_share (E) : ∃ a, ∀ ξ, Beyond (w ^ 6) ξ → 𝔼 g, |U.σ B w (e ^ 5) h E ξ g - a| ≤ 2 * (E.size * e) := by
  obtain ⟨ξ₁, f₁⟩ := (eventually_beyond (w ^ 6)).exists
  refine ⟨𝔼 g, U.σ B w (e ^ 5) h E ξ₁ g, fun ξ f => ?_⟩
  have low {ξ} f := (tendsto_atTop_add_const_left _ ξ tendsto_id).eventually (c.compare_low (ξ := ξ) U m x f E)
  obtain ⟨P, a, b⟩ := ((low f).and (low f₁)).exists
  simp only [id, sub_add_cancel_left] at a b
  generalize U.σ B w (e ^ 5) h E = σ at *
  refine le_trans ?_ ((add_le_add a b).trans_eq (two_mul _).symm)
  rw [← Finset.expect_add_distrib]; refine Finset.le_expect Finset.univ_nonempty fun y _ => ?_
  grw [Finset.expect_le_expect fun g _ => abs_sub_le (σ ξ g) (σ (-P) y) _, Finset.expect_add_distrib, Fintype.expect_const]; gcongr _ + ?_
  grw [← Finset.abs_expect_le, Finset.expect_sub_distrib, Fintype.expect_const, abs_sub_comm]

variable [Averages L] (z : ∀ k, On A.S (B.z k))
include z

omit [Locals L] in
theorem remove_average (f : Beyond (w ^ 5) ξ) (E) :
    𝔼 g, |shares (A.Kb w (e ^ 5) h ξ g) (A.onStrips B w (e ^ 5) h ξ g) E - U.σ B w (e ^ 5) h E ξ g| ≤ E.size * (9 * e) := by
  have k := c.le; have fit := (c.short m).fits; have fit' := k.fits (k.pow 5); have := c.pos
  have pc : 0 < cop G w := fit'.co_pos; have pb := fit.co_pos (G := G)
  set K := U.K w ξ (e ^ 5 * (1 + e ^ 5)) (h * (1 + e ^ 5))
  refine le_trans (Finset.expect_le_expect fun g _ => ?_) (E.expect_sum_le (f := fun g i =>
    dist (A.onStrips B w (e ^ 5) h ξ g i ⊔ K g) (U.leaves B w (e ^ 5) h ξ g i ⊔ K g) / (co G w (e ^ 5 * (1 + e ^ 5)) (h * (1 + e ^ 5)) * cop G w)) fun i => ?_)
  · rw [← shares_sup (S := A.C.sites ∪ A.S) (Y := perm U.ϖ (A.StripKernel w (w ^ 5) ξ g)) ?_ (On.inl (A.on_K ..)) (On.compl (On.image (A.on_K ..) _) U.disjoint)
      (by simpa [A.rk_K _ _ fit']), ← Copy.K]
    · simp only [Copy.σ, shares, U.rk_K k fit, sub_sub_cancel]
      grw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos (mul_pos pb pc), abs_rk_sub_le, E.dist_le, E.sum_div]
    · rintro ⟨_ | _ | _ | _, j⟩
      exacts [On.inr (A.on_Y ..), (x j).on, On.inr (z j), On.inl (A.on_K ..)]
  obtain ⟨_ | _ | _ | _, j⟩ := i
  rotate_left; iterate 3 simp [this.le]
  have key (g) : dist (A.Y ξ g (B.τ j) ⊔ K g) (perm U.ϖ (B.X j) ⊔ K g) = (2 * exc (B.X j) (A.StripKernel w (w ^ 5) ξ g ⊔ A.Y ξ g (B.τ j)) +
      rk (A.Y ξ 1 (B.τ j)) * cop G w - exc (B.X j) (A.StripKernel w (w ^ 5) ξ g)) * co G w (e ^ 5 * (1 + e ^ 5)) (h * (1 + e ^ 5)) := by
    have i {X : L.Sub Unit} (o : On (A.C.sites ∪ A.S) X) : Indep (perm U.ϖ (X ⊔ A.StripKernel w (w ^ 5) ξ g)) (A.Kb w (e ^ 5) h ξ g) :=
      On.indep (On.copy (On.mono ((On _).sup o (On.inl (A.on_K ..))) (union_comm ..).le) U.fix) (A.on_K ..)
        (A.disjoint.union_right (disjoint_union_left.1 U.disjoint).1).symm
    conv_lhs => rw [← On.fixed (A.on_Y ξ g (B.τ j)) U.fix]; simp only [K, Copy.K, sup_comm _ (perm U.ϖ (A.StripKernel ..)), ← sup_assoc]
    simp only [sup_comm (perm U.ϖ (A.StripKernel ..)), ← Hom.map_sup]
    have r := (On.indep (A.on_K w ξ (((w : ℝ) ^ 5) ^ 2)⁻¹ (((w : ℝ) ^ 5) ^ 5)⁻¹ g) (A.on_Y ξ g (B.τ j)) A.disjoint).rk_sup
    rw [dist_sup_indep (i (On.inr (A.on_Y ..))) (i (x j).on), Emb.dist_eq, A.rk_K _ _ fit, dist_comm, dist_eq_two_mul_excess, sup_comm (A.Y ξ g _)]
    simp only [exc, sup_assoc, sup_left_idem, r, A.rk_K _ _ fit', A.rk_Y ξ g]; ring
  simp only [onStrips, Copy.leaves, key, ← Finset.expect_div, ← Finset.expect_mul, Finset.expect_sub_distrib, Finset.expect_add_distrib,
    ← Finset.mul_expect, Fintype.expect_const]
  grw [c.expect_excess_le₂ (x j).steady (x j).toBelow ((k.pow 5).far_pos f) f f (by simp [this.le]), ← (x j).probe f, (c.rk_mem (x j).steady f 1).2]
  generalize co G w (e ^ 5 * _) _ = μ at *; field_simp; linarith

variable [Stepanov L]

theorem any_window (f : Beyond (w ^ 5) ξ) (f' : Beyond (w ^ 5) P) (E : Term _) (n : E.size ≤ w) :
    𝔼 g, |∫ ω, shares (A.Kb w (e ^ 5) h ξ g) (A.onStrips B w (e ^ 5) h ξ g) E - rk (E.eval (A.atPlace B h ξ g ω)) ∂window D (e ^ 5) P| ≤
      E.size ^ 3 * (21 * e ^ 6) := by
  have k := c.le; have S := c.short m; have pe := c.pos; have ph := S.thick; have pb := S.fits.co_pos (G := G)
  have far := c.far_leaves B m f f' ((k.pow 5).far_pos f').le (fun j => (x j).steady) (fun j => (x j).toBelow) z
  have int (g) (E : Term _) : Integrable (fun ω => shares (A.Kb w (e ^ 5) h ξ g) (A.onStrips B w (e ^ 5) h ξ g) E - rk (E.eval (A.atPlace B h ξ g ω)))
      (window D (e ^ 5) P) := (integrable_const _).sub (integrable_rk (meas_eval (A.meas_atPlace B h ξ g) E) ph)
  have rem := E.remark (e := 7 * e ^ 6) (d := fun E => -𝔼 g, ∫ ω,
    shares (A.Kb w (e ^ 5) h ξ g) (A.onStrips B w (e ^ 5) h ξ g) E - rk (E.eval (A.atPlace B h ξ g ω)) ∂window D (e ^ 5) P) (by positivity) (fun a b => ?_) (fun i => ?_)
    fun t l => neg_le_neg (by grw [Finset.expect_le_expect fun _ _ => le_max_left _ 0, far t (l.trans n), ← le_self_pow₀ t.one_le_size two_ne_zero])
  · simp only [show ∀ x : ℝ, |x| = 2 * max x 0 - x by grind, Finset.expect_sub_distrib, ← Finset.mul_expect]
    nlinarith [far E n, le_self_pow₀ E.one_le_size three_ne_zero, c.gap 0 6]
  · simp only [← neg_add, ← Finset.expect_add_distrib, ← integral_add (int _ _) (int _ _)]
    congr! 4 with g - ω
    simp only [shares, Term.eval]
    linear_combination rk_sup_add_inf (a.eval fun i => A.onStrips B w (e ^ 5) h ξ g i ⊔ A.Kb w (e ^ 5) h ξ g)
      (b.eval fun i => A.onStrips B w (e ^ 5) h ξ g i ⊔ A.Kb w (e ^ 5) h ξ g) / (1 - rk (A.Kb w (e ^ 5) h ξ g)) -
        rk_sup_add_inf (a.eval (A.atPlace B h ξ g ω)) (b.eval (A.atPlace B h ξ g ω))
  rw [← integral_expect fun g => int g _, ← integral_neg]
  refine ((MeanLE.const _ (3 * e)).mono (by grw [(k.window_mem S f').2]; linarith [c.gap 6 11]) (ae_lies.mono fun ω o => ?_)).integral_le
    (integrable_expect fun g => int g _).neg
  have ind {Y : L.Sub Unit} (o : On A.S Y) (g) : (rk (Y ⊔ A.Kb w (e ^ 5) h ξ g) - rk (A.Kb w (e ^ 5) h ξ g)) / (1 - rk (A.Kb w (e ^ 5) h ξ g)) = rk Y := by
    rw [(On.indep o (A.on_K ..) A.disjoint.symm).rk_sup, A.rk_K _ _ S.fits, sub_sub_cancel, div_eq_iff pb.ne']; ring
  obtain ⟨_ | _ | _ | _, j⟩ := i <;> simp only [shares, Term.eval, onStrips, atPlace, Spec.rk_eq]
  · simp [ind (A.on_Y ..), pe.le]
  · have := (le_div_iff₀ pb).2 ((x j).strips f m)
    have u := Finset.expect_le Finset.univ_nonempty fun g _ => (c.rk_mem (x j).steady (f.mono (le_add_of_nonneg_right (log_prime_pos ω.1).le)) (g * A.F ω)).2
    simp only [exc, A.rk_K _ _ S.fits, sub_sub_cancel, Finset.expect_sub_distrib, ← Finset.expect_div] at this ⊢; linarith
  · simp [ind (z j), pe.le]
  obtain ⟨r, r'⟩ := B.mem j
  have a := thick_pos o ph (ξ - A.t); have := k.pos
  have fit : Fits w (e ^ 5 * (1 + e ^ 5)) (B.r j * h + h * e ^ 5) := ⟨S.fits.pos, S.fits.le, by positivity, by nlinarith [S.fits.thin]⟩
  rw [show D.thick (B.r j * h) (ξ - A.t) ω = B.r j * D.thick h (ξ - A.t) ω by simp [PrimeDivisors.thick, mul_assoc],
    rk_twistAt _ (by positivity) (mul_le_of_le_one_left a.le r')]
  simp only [fun g => sup_eq_left.2 (A.K_le ξ g S.fits fit.thick.le (by nlinarith) le_rfl le_rfl)]
  simp only [A.rk_K _ _ S.fits, A.rk_K _ _ fit, sub_sub_cancel, sub_sub_sub_cancel_left, Fintype.expect_const, co]; field_simp
  nlinarith [c.gap 1 5, c.gap 0 6]

theorem one_share (E : Term _) (n : E.size ≤ w) : ∃ a, ∀ ξ P, Beyond (w ^ 6) ξ → Beyond (w ^ 6) P →
    𝔼 g, |∫ ω, rk (E.eval (A.atPlace B h ξ g ω)) - a ∂window D (e ^ 5) P| ≤ E.size ^ 3 * (43 * e ^ 6) := by
  obtain ⟨U⟩ : Nonempty A.Copy := inferInstance
  obtain ⟨a, ha⟩ := c.exists_share U m x E
  have k := c.le; have S := c.short m; have pe := c.pos; have := E.size_pos
  have low {ξ} (f : Beyond (w ^ 6) ξ) := f.of_le (by positivity) (k.pow_le 5 6)
  refine ⟨a, fun ξ P f f' => ?_⟩
  have W : (window D (e ^ 5) P).real univ ≤ 2 * e ^ 5 := by linarith [k.window_mem S (low f'), c.gap 5 10]
  have u := add_le_add (c.any_window m x z (low f) (low f') E n)
    (mul_le_mul_of_nonneg_left (add_le_add (c.remove_average U m x z (low f) E) (ha ξ f)) (by positivity : 0 ≤ 2 * e ^ 5))
  rw [← Finset.expect_add_distrib, Finset.mul_expect, ← Finset.expect_add_distrib] at u
  refine le_trans (Finset.expect_le_expect fun g _ => ?_) (u.trans (by nlinarith [le_self_pow₀ E.one_le_size three_ne_zero, c.gap 0 6]))
  have i := integrable_rk (ℓ := e ^ 5) (P := P) (meas_eval (A.meas_atPlace B h ξ g) E) S.thick
  rw [integral_sub i (integrable_const _), integral_sub (integrable_const _) i, integral_const, integral_const]
  grw [← abs_sub_le, ← W, ← abs_of_nonneg (measureReal_nonneg (μ := window D (e ^ 5) P) (s := univ)), ← abs_mul, abs_sub_comm (_ • _), mul_sub,
    abs_of_nonneg measureReal_nonneg]
  exact abs_sub_le ..

end Scale
end Setup
end GaussianFoundations.Motives.Marks
end
end

-- SlidingFunctions/Values/Models/Strips.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Motives.Values (surplus)
open Integers (PrimePlace)
open Rules (IsOpenProfile mass comass)
open scoped Pointwise
variable {L : Lin} [World L]

theorem sub_mul_exc_le_dist (y z : L.SubspaceFlag) {s t : ℝ} (l : s ≤ t) : (t - s) * exc (y t) (z s) ≤ dist y z := by
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => abs_nonneg _) ((memLp_sub y z).integrable one_le_two).abs (t - s))
  rw [← joint_real_eq_excess]
  exact mul_le_mul_of_nonneg_left (measureReal_mono fun p h => (sub_le_sub h.1 h.2.le).trans (le_abs_self _)) (sub_nonneg.2 l)

theorem surplus_le_dist (y z : L.SubspaceFlag) (τ) : surplus y τ ≤ surplus z τ + dist y z := by
  have i := ((memLp_sub y z).integrable one_le_two).abs
  have j : Integrable (fun p => max (p.2 - τ) 0) (joint y z) := ((integrable_snd y z).sub (integrable_const τ)).pos_part
  rw [surplus, surplus, ← integral_fst y z _, ← integral_snd y z _, Flag.dist_def, ← integral_add j i]
  exact integral_mono_of_nonneg (.of_forall fun _ => le_max_right ..) (j.add i) (.of_forall fun _ => by grind)

namespace Probed
variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {A : Stage D Z} {κ : ℝ → ℝ} (P : Probed A κ) {Q : Z → Prop}
  {ξ u F F' τ a a' : ℝ} {X X' : L.Sub Unit} {U U' : Set ℝ}

def x (_ : Probed A κ) : ℝ := A.ε / A.w

theorem x_pos : 0 < P.x := div_pos A.ε_pos A.w_pos
theorem x_mul : P.x * A.w = A.ε := div_mul_cancel₀ _ A.w_pos.ne'
theorem x_le : P.x ≤ A.ε := div_le_self A.ε_pos.le (by linarith [A.four_le_w])
theorem x_small : P.x ≤ 1 / 10000 := P.x_le.trans A.small
theorem pos (n : ℕ) : 0 < P.x ^ n := pow_pos P.x_pos n
theorem gap (m n : ℕ) (l : m < n := by norm_num) : 10000 * P.x ^ n ≤ P.x ^ m := by
  grw [pow_le_pow_of_le_one P.x_pos.le (by linarith [P.x_small]) (Nat.succ_le_of_lt l), pow_succ]; nlinarith [P.pos m, P.x_small]
theorem le_pow (m n : ℕ) (l : m < n := by norm_num) : P.x ^ n ≤ P.x ^ m := by linarith [P.gap m n l, P.pos n]
theorem mul_w (n : ℕ) : P.x ^ (n + 1) * A.w ≤ P.x ^ n := by rw [pow_succ, mul_assoc, P.x_mul]; nlinarith [P.pos n, A.small]
theorem δ_le' : P.δ ≤ P.x ^ 20 := P.δ_le
theorem δ_mul : P.δ * A.w ≤ P.x ^ 19 := by grw [P.δ_le', P.mul_w]
theorem δ_small : P.δ ≤ 1 / 10000 := by linarith [P.δ_le', P.gap 0 20]
theorem big : 10000 ≤ P.M := le_trans (by have := P.δ_pos; grw [P.δ_small]; norm_num) P.inv_le
theorem M_pos : 0 < P.M := by linarith [P.big]
theorem inv_le' : P.M⁻¹ ≤ P.δ := inv_le_of_inv_le₀ P.δ_pos P.inv_le

theorem le_mul_R : P.M ^ 2 ≤ P.δ ^ 2 * A.R := by
  have := P.M_pos; have := A.R_pos; grw [← P.inv_le', ← P.le_R]; field_simp; exact one_le_pow₀ (by linarith [P.big])

theorem nearly_of_strips {m : ℝ} (p : 0 < m) (h : ∀ ξ' ≥ ξ, ∀ s : Finset Z, s.Nonempty → A.Apart s → (∀ z ∈ s, ¬Q z ∧ Z.pos z ∈ Icc ξ' (ξ' + P.M⁻¹)) →
    s.card * mass A.inner ∉ Icc m (m + mass A.inner)) : Nearly (onBand Z ξ) (2 * P.M ^ 2 * m) Q := by
  classical
  have pM := P.M_pos; have μ := A.mass_pos
  obtain ⟨z₀, hz⟩ : ∃ z, 0 < A.outer z := by by_contra! n; exact μ.not_ge (integral_nonpos fun z => (A.inner_le z).trans (n z))
  have one (i : ℕ) : Nearly (onBand Z ξ) (P.M * m) fun z => Z.pos z ∈ Icc (ξ + i / P.M) (ξ + i / P.M + P.M⁻¹) → Q z := by
    rw [Nearly.iff_le (by positivity)]; by_contra bad
    have all (n : ℕ) (l : n ≤ ⌈m / mass A.inner⌉₊) : ∃ s : Finset Z, s.card = n ∧ A.Apart s ∧
        ∀ z ∈ s, ¬Q z ∧ Z.pos z ∈ Icc (ξ + i / P.M) (ξ + i / P.M + P.M⁻¹) := by
      induction n with
      | zero => exact ⟨∅, by simp [Stage.Apart]⟩
      | succ n ih =>
        obtain ⟨s, rfl, a, b⟩ := ih (by omega)
        have : volume (⋃ z ∈ s, (· * z⁻¹) ⁻¹' ({z | 0 < A.outer z}⁻¹ * {z | 0 < A.outer z})) ≤ .ofReal (P.M * m) := by
          grw [measure_biUnion_finset_le]; simp only [measure_preimage_mul_right, Finset.sum_const]
          grw [P.doubling, ← ENNReal.ofReal_nsmul, nsmul_eq_mul, Nat.lt_ceil.1 l]; field_simp; rw [mul_comm]
        obtain ⟨z, c, d⟩ := not_subset.1 fun k => bad ((Measure.restrict_apply_le ..).trans ((measure_mono k).trans this))
        replace d (z') (m : z' ∈ s) (x) (u : 0 < A.outer (x * z⁻¹)) (v : 0 < A.outer (x * z'⁻¹)) : False :=
          d (mem_biUnion m ⟨(x * z⁻¹)⁻¹, by simpa, _, v, by group⟩)
        refine ⟨insert z s, Finset.card_insert_of_notMem fun m => d z m (z₀ * z) (by simpa) (by simpa), ?_,
          Finset.forall_mem_insert _ _ _ |>.2 ⟨(Classical.not_imp.1 c).symm, b⟩⟩
        unfold Stage.Apart at *; clear * - a d; grind
    obtain ⟨s, e, a, b⟩ := all _ le_rfl
    refine h _ (le_add_of_nonneg_right (by positivity)) s (Finset.card_pos.1 (by rw [e]; positivity)) a b ⟨?_, ?_⟩
    · rw [e, ← div_le_iff₀ μ]; exact Nat.le_ceil _
    · grw [e, Nat.ceil_lt_add_one (by positivity)]; field_simp; rfl
  refine (Nearly.all (.range ⌈P.M⌉₊) fun i _ => one i).mono_ae ?_ ((ae_restrict_mem (band_measurableSet Z ξ)).mono fun z m k => ?_)
  · grw [Finset.card_range, Nat.ceil_le_two_mul (by linarith [P.big])]; linarith
  have n : 0 ≤ (Z.pos z - ξ) * P.M := mul_nonneg (sub_nonneg.2 m.1) pM.le
  refine k ⌊(Z.pos z - ξ) * P.M⌋₊ (Finset.mem_range.2 (Nat.lt_ceil.2 ((Nat.floor_le n).trans_lt (by nlinarith [m.2])))) ⟨?_, ?_⟩ <;> field_simp <;>
    linarith [Nat.floor_le n, Nat.lt_floor_add_one ((Z.pos z - ξ) * P.M), congrArg (fun x : ℝ => (⌊x⌋₊ : ℝ)) (mul_comm (Z.pos z - ξ) P.M)]

theorem strips_le {m : ℝ} (l : m ≤ A.R⁻¹) : 2 * P.M ^ 2 * m ≤ P.δ := by
  have := A.R_pos; have := P.δ_pos; grw [l, P.le_mul_R]; field_simp; linarith [P.δ_small]

structure Strip (u ξ : ℝ) (s : Finset Z) (l : Nat.Primes →₀ ℝ) (m : s → PrimePlace L → L.SubspaceFlag) : Prop where
  nonempty : s.Nonempty
  nonneg : 0 ≤ ξ
  thin : u ∈ Ioc 0 A.R⁻¹
  sees : P.B.Sees (ξ - A.t) P.δ (fun g : s => Z.shift g.1 (u • A.inner)) l m
  support : ∀ p ∈ l.support, |log p - ξ| ≤ P.M
  near (g) : dist (average D l (exp (ξ - A.t)) (m g)) (A.Y g.1) ≤ P.δ
  far : A.R ^ 4 * exp (-A.t) ≤ (3 * P.δ) ^ 2 * (∑ g : s, mass (Z.shift g.1 (u • A.inner))) * exp (ξ - A.t)

theorem nearly_of_sees (thin : u ≤ A.R⁻¹) (far : A.R ^ 6 ≤ u * exp ξ) (h : ∀ ξ' ≥ ξ, ∀ s l m, P.Strip u ξ' s l m → ∃ g : s, Q g) :
    Nearly (onBand Z ξ) (P.x ^ 18) Q := by
  have pR := A.R_pos; have := P.δ_pos
  have pu : 0 < u := pos_of_mul_pos_left (far.trans_lt' (by positivity)) (exp_pos _).le
  have f : A.R ≤ exp ξ := by grw [A.le_pow 6, far, thin, inv_le_one_of_one_le₀ A.one_le_R, one_mul]
  refine ((P.nearly f).and ((P.nearly_of_strips (Q := fun z => P.Good z → Q z) (inv_pos.2 pR) fun ξ' le s n a b c => ?_).le (P.strips_le le_rfl))).mono
    (by linarith [P.δ_le', P.gap 18 20]) fun _ k => k.2 k.1
  replace f := f.trans (exp_le_exp.2 le)
  obtain ⟨l, m, x, y, z⟩ := P.sees f ⟨pu, thin⟩ n a fun z m => (b z m).imp_left fun k => (Classical.not_imp.1 k).1
  refine (h ξ' le s l m ⟨n, one_le_exp_iff.1 (A.one_le_R.trans f), ⟨pu, thin⟩, x, y, z, ?_⟩).elim fun g q => (b g g.2).1 fun _ => q
  calc _ ≤ 9 * (P.δ ^ 2 * A.R) * (A.R ^ 4 * exp (-A.t)) := le_mul_of_one_le_left (by positivity) (by nlinarith [P.le_mul_R, P.big])
    _ = (3 * P.δ) ^ 2 * A.R⁻¹ * A.R ^ 6 * exp (-A.t) := by field_simp; ring
    _ ≤ _ := by grw [far, le.le, c.1]; simp [sub_eq_add_neg, exp_add]; linarith

def Zeros (F : ℝ) (U : Set ℝ) (a : ℝ) (X : L.Sub Unit) : Prop := ∀ ξ ≥ F, 0 ≤ ξ → ∀ (ι : Type) [Fintype ι] (α : ι → Z → ℝ) (g),
  A.C.IsLocalizedTestProfile (ξ - A.t) (P.δ ^ 2) α → (∀ z, α g z ≤ A.R⁻¹) → Vanishes D {p | log p - ξ ∈ U} (a * exp (ξ - A.t)) X (A.C.K A.w (α g))

abbrev Deep (F τ : ℝ) (X : L.Sub Unit) : Prop := P.Zeros F (Icc (-P.M) P.M)ᶜ (A.w - P.B.top + τ - (3 * P.δ) ^ 2 * A.w) X

variable {P}

theorem Zeros.mono (h : P.Zeros F U a X) (f : F ≤ F') (s : U ⊆ U') (l : a' ≤ a) : P.Zeros F' U' a' X :=
  fun ξ x y ι _ α g p t => (h ξ (f.trans x) y ι α g p t).mono (fun _ k => s k) (by gcongr)
theorem Zeros.of_le (h : P.Zeros F U a X) (b : Bdl X') (l : X' ≤ X) : P.Zeros F U a X' := fun ξ x y ι _ α g p t => (h ξ x y ι α g p t).of_le b l
theorem Zeros.inf (h : P.Zeros F U a X) (k : P.Zeros 0 U' a' X') (d : Disjoint U U') : P.Zeros F (U ∪ U') (a + a') (X ⊓ X') :=
  fun ξ x y ι _ α g p t => add_mul a a' _ ▸ (h ξ x y ι α g p t).inf (k ξ y y ι α g p t) (d.preimage _)

namespace Strip
variable {s : Finset Z} {l m} (h : P.Strip u ξ s l m)
include h

theorem sees' : P.B.Sees (ξ - A.t) (3 * P.δ) (fun g : s => Z.shift g.1 (u • A.inner)) l m := h.sees.mono (by linarith [P.δ_pos]) (by linarith [P.δ_small])

theorem deep (d : P.Deep F τ X) (f : F ≤ ξ) : P.B.Deep (ξ - A.t) (3 * P.δ) (fun g : s => Z.shift g.1 (u • A.inner)) l τ X := fun g =>
  (d ξ f h.nonneg _ _ g h.sees.probe fun _ => (mul_le_of_le_one_right h.thin.1.le ((A.inner_le _).trans (A.outer_le _))).trans h.thin.2).mono
    (fun p k => by_contra fun n => k (abs_le.1 (h.support p (Finsupp.mem_support_iff.2 n)))) le_rfl

theorem exists_le {f g : s → ℝ} (k : ∑ i, f i ≤ ∑ i, g i) : ∃ i, f i ≤ g i := by
  have := h.nonempty.to_subtype; simpa only [Finset.mem_univ, true_and] using Finset.exists_le_of_sum_le Finset.univ_nonempty k

theorem sum_mean (Y : s → L.SubspaceFlag) (τ) : ∑ _ : s, meanAbove (fun g : s => Z.shift g.1 (u • A.inner)) Y τ = ∑ g, surplus (Y g) τ := by
  have := h.nonempty.card_pos; have := h.thin.1; have := A.mass_pos
  simp [meanAbove, ← Finset.mul_sum, surplus]; field_simp

end Strip

theorem Zeros.under (d : P.Deep F τ X) (le : X ≤ P.B.sections) (t : Trimmed (A.R ^ 4 * exp (-A.t)) X) (thin : u ≤ A.R⁻¹) (far : A.R ^ 6 ≤ u * exp ξ)
    (f : F ≤ ξ) : Nearly (onBand Z ξ) (P.x ^ 18) fun z => exc X (A.K' u z ⊔ A.Y z (τ - P.x ^ 4)) ≤ P.x ^ 14 * (u * A.μ') := by
  refine P.nearly_of_sees thin far fun ξ' k s l m h => ?_
  have := A.w_pos; have pu := h.thin.1; have := A.μ'_pos
  refine (h.exists_le (g := fun _ => 54 * P.δ * (u * A.μ')) (le_of_mul_le_mul_left ((h.sees'.below le (h.deep d (f.trans k)) (t.mono h.far)).trans_eq
    (by simp [Stage.μ']; field_simp; ring)) A.w_pos)).imp fun g e => ?_
  have a : exc (average D l (exp (ξ' - A.t)) (m g) (τ - 3 * P.δ * A.w)) (A.Y g (τ - P.x ^ 4)) ≤ P.x ^ 15 := by
    have : P.x ^ 5 ≤ τ - 3 * P.δ * A.w - (τ - P.x ^ 4) := by linarith [P.δ_mul, P.gap 4 19, P.gap 4 5, P.pos 4]
    refine le_of_mul_le_mul_left ?_ (P.pos 5)
    grw [← pow_add, ← P.δ_le', ← h.near g, this, sub_mul_exc_le_dist _ _ (by linarith [P.pos 5])]; simp
  have b := Marks.dist_sup_indep (N := A.K' u g) (On.indep_compl (A.C.on_K ..) ((On _).sup (h.sees.on g (τ - 3 * P.δ * A.w))
    (On.mono (A.on_Y g (τ - P.x ^ 4)) A.disjoint.subset_compl_right))).symm (On.indep_compl (A.on_Y g (τ - P.x ^ 4)) (A.on_K' ..))
  rw [dist_comm, GaussianFoundations.dist_of_le (sup_le_sup_right le_sup_right _), dist_comm, GaussianFoundations.dist_of_le le_sup_right, ← exc,
    A.rk_K' pu.le (thin.trans ((inv_le_one_of_one_le₀ A.one_le_R).trans A.one_le_R)), sub_sub_cancel, sup_sup_distrib_right, ← exc] at b
  simp only [sup_comm _ (A.K' u g)] at b
  refine (excess_triangle₄ ..).trans ((add_le_add e b.le).trans ?_)
  grw [a, ← add_mul]; gcongr; linarith [P.δ_le', P.gap 14 15, P.gap 14 20, P.pos 14]

private theorem far_thin (far : A.R ^ 7 ≤ exp ξ) : A.R ^ 6 ≤ A.R⁻¹ * exp ξ := by rwa [le_inv_mul_iff₀ A.R_pos, ← pow_succ']

theorem Zeros.rk_le (d : P.Deep F τ X) (le : X ≤ P.B.sections) (t : ht X ≤ 2 * (A.R ^ 4 * exp (-A.t))) (far : A.R ^ 7 ≤ exp ξ) (f : F ≤ ξ) :
    Nearly (onBand Z ξ) (P.x ^ 18) fun z => A.w * rk X ≤ surplus (A.Y z) τ + P.x ^ 18 := by
  refine P.nearly_of_sees le_rfl (far_thin far) fun ξ' k s l m h => (h.exists_le (h.sum_mean (fun g => average D l (exp (ξ' - A.t)) (m g)) τ).le).imp fun g e => ?_
  have := h.sees.probe.mass_pos
  linarith [h.sees'.rk_le le (h.deep d (f.trans k)) (by grw [t, h.far, ← mul_assoc, ← mul_assoc]; gcongr ?_ * _ * _; nlinarith [P.δ_pos, P.δ_small]),
    surplus_le_dist (average D l (exp (ξ' - A.t)) (m g)) (A.Y g) τ, h.near g, P.δ_mul, P.δ_le', P.gap 18 19, P.gap 18 20, P.pos 18]

theorem le_rk {Q : ℝ → L.Sub Unit} (c : P.B.IsChain (A.R ^ 4 * exp (-A.t)) (3 * P.δ) Q) (d : ∀ τ ∈ Icc (-P.B.top) P.B.top, P.Deep F τ (Q τ))
    (t : τ ∈ Icc (-P.B.top) P.B.top) (far : A.R ^ 7 ≤ exp ξ) (f : F ≤ ξ) : Nearly (onBand Z ξ) (P.x ^ 18) fun z =>
      surplus (A.Y z) τ ≤ A.w * rk (trim (A.R ^ 4 * exp (-A.t)) (P.B.sections ⊓ Q τ)) + P.x ^ 18 := by
  refine P.nearly_of_sees le_rfl (far_thin far) fun ξ' k s l m h => (h.exists_le (h.sum_mean (fun g => average D l (exp (ξ' - A.t)) (m g)) τ).ge).imp fun g e => ?_
  linarith [h.sees'.le_rk c (fun τ t => h.deep (d τ t) (f.trans k)) h.far t, surplus_le_dist (A.Y g) (average D l (exp (ξ' - A.t)) (m g)) τ,
    (dist_comm ..).trans_le (h.near g), P.δ_mul, P.δ_le', P.gap 18 19, P.gap 18 20, P.pos 18]

variable (P) in
theorem ends (far : A.R ^ 7 ≤ exp ξ) : Nearly (onBand Z ξ) (P.x ^ 18) fun z => ∀ τ ∉ Ioo (-P.B.top) P.B.top, |surplus (A.Y z) τ - κ τ| ≤ P.x ^ 18 := by
  refine P.nearly_of_sees le_rfl (far_thin far) fun ξ' k s l m h => ?_
  obtain ⟨g⟩ := h.nonempty.to_subtype
  refine ⟨g, fun τ n => ?_⟩
  have := mul_pos (pow_pos P.δ_pos 2) A.w_pos
  have : P.δ ^ 2 * A.w ≤ P.x ^ 19 := le_trans (by gcongr; nlinarith [P.δ_pos, P.δ_small]) P.δ_mul
  have : P.δ + P.δ ^ 2 * A.w ≤ P.x ^ 18 := by linarith [P.δ_le', P.gap 18 19, P.gap 18 20, P.pos 18]
  have near := h.near g
  set y := average D l (exp (ξ' - A.t)) (m g)
  have a := surplus_le_dist y (A.Y g) τ; have b := surplus_le_dist (A.Y g) y τ
  rw [dist_comm] at b; rw [mem_Ioo, not_and_or, not_lt, not_lt] at n
  obtain n | n := n
  · have c : surplus y (τ - P.δ ^ 2 * A.w) = _ := h.sees.surplus_low g (by linarith)
    have d : -τ ≤ surplus y τ := by linarith [Motives.Values.surplus_le_add y (a := τ - P.δ ^ 2 * A.w) (b := τ) (by linarith)]
    rw [P.counts.low n, abs_le]; constructor <;> linarith [Motives.Values.surplus_anti y (a := τ - P.δ ^ 2 * A.w) (b := τ) (by linarith)]
  · have c : surplus y (τ + P.δ ^ 2 * A.w) = _ := h.sees.surplus_high g (by linarith)
    rw [P.counts.high n, abs_le]; constructor <;>
      linarith [Motives.Values.surplus_le_add y (b := τ + P.δ ^ 2 * A.w) (a := τ) (by linarith), Motives.Values.surplus_nonneg y τ]

end GaussianFoundations.SlidingFunctions.Cells.Probed
end
end

-- SlidingFunctions/Values/Models/Chains.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Probed
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Motives.Values (surplus)
open Rules (IsOpenProfile mass comass)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {A : Stage D Z} {κ : ℝ → ℝ} (P : Probed A κ)
  {ξ F τ a a' c : ℝ} {X E E' : L.Sub Unit} {U : Set ℝ} {Q : ℝ → L.Sub Unit}

structure Cut (F : ℝ) (U : Set ℝ) (a : ℝ) (E : L.Sub Unit) : Prop where
  bdl : Bdl E
  ht_le : ht E ≤ exp (-A.t)
  on : On A.C.sites E
  le_rk : A.w - a ≤ A.w * rk E
  zeros : P.Zeros F U (a - 4 * (P.δ ^ 2 * A.w)) E

theorem loss_pos : 0 < P.δ ^ 2 * A.w := mul_pos (pow_pos P.δ_pos 2) A.w_pos

theorem cut_top : P.Cut 0 ∅ 0 ⊤ := ⟨by simp, by simp [exp_nonneg], by simp, by simp, fun _ _ _ _ _ _ g h _ =>
  .zero Bdl.top (h.bundle_kernel_jets (h.mass_lt (mod_cast A.w_pos)) g) (mul_nonpos_of_nonpos_of_nonneg (by linarith [P.loss_pos]) (exp_nonneg _))⟩

theorem exists_zeros (p : 0 ≤ c) : ∃ Q : ℝ → L.Sub Unit, Antitone Q ∧ (∀ a ∈ Icc (0 : ℝ) A.w, P.Cut 0 (Ioi c) a (Q a)) ∧
    ∃ ϑ, IsOpenProfile ϑ ∧ mass ϑ = 1 ∧ (∀ z, 0 < ϑ z → Z.pos z < -(c + A.t)) ∧ ∀ a ∈ Ioo (0 : ℝ) A.w, Q a = A.C.K A.w (a • ϑ) := by
  obtain ⟨Q, anti, b, e, k⟩ := A.C.exists_zeros (w := A.w) (c + A.t) (mod_cast A.w_pos) (lt_min (exp_pos (-A.t)) P.loss_pos)
  exact ⟨Q, anti, fun a m => ⟨(b a).1, (b a).2.1.trans (min_le_left ..), (b a).2.2, (k a m).1, fun ξ _ _ ι _ α g h _ =>
    ((k a m).2 ι α _ _ g h (by linarith)).mono (fun _ l => by simp at l ⊢; linarith)
      (by gcongr ?_ * _; linarith [P.loss_pos, min_le_right (exp (-A.t)) (P.δ ^ 2 * A.w)])⟩, e⟩

theorem exists_second_band_chain : ∃ c ≥ P.M, ∃ Q : ℝ → L.Sub Unit, AntitoneOn Q (Ico (0 : ℝ) A.w) ∧ ∀ a ∈ Ico (0 : ℝ) A.w, P.Cut 0 (Ioc P.M c) a (Q a) := by
  have hw := A.w_pos; have pδ := pow_pos P.δ_pos 2
  let ϑ := constIndicatorProfile 1 (Z.pos ⁻¹' Ioo (-1) 0)
  have o : IsOpenProfile ϑ := Local.isOpenProfile_constIndicatorProfile_Icc zero_le_one (isOpen_Ioo.preimage Z.continuous_pos) (preimage_mono Ioo_subset_Icc_self)
  have m : mass ϑ = 1 := by simp [ϑ, Motives.Values.mass_constIndicatorProfile_preimage]
  obtain ⟨W, hW, pnt⟩ := PrimeWeights.out
  have t1 := (tendsto_exp_neg_atTop_nhds_zero.mul_const (A.w * comass ϑ + A.w ^ 2 * (A.C.energy ϑ).toReal / A.w)).eventually_le_const
    (u := exp (-A.t)) (by simp [exp_pos])
  have t2 := ((tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_atTop_add_const_left _ (-A.t) tendsto_id).atTop_div_const four_pos)).const_mul
    W).eventually_le_const (u := P.δ ^ 2) (by simpa)
  obtain ⟨s, ⟨t1, t2⟩, t3, t4⟩ := ((t1.and t2).and ((eventually_gt_atTop (P.M + A.t)).and (eventually_gt_atTop (log A.R + A.t)))).exists
  have fits {a} (h : a ∈ Ico (0 : ℝ) A.w) : mass (Z.shift (Z.real (-s)) (a • ϑ)) < A.w := by simpa [m] using h.2
  refine ⟨s - A.t + 1, by linarith, fun a => A.C.K A.w (Z.shift (Z.real (-s)) (a • ϑ)), fun a h b k l =>
    A.C.K_anti ((o.smul h.1).shift _) ((o.smul k.1).shift _) (fits k) fun _ => mul_le_mul_of_nonneg_right l (o.1 _), fun a ha => ?_⟩
  obtain ⟨b, hb, -⟩ := A.C.K_smul (w := A.w) o (A.C.energy_band (-1) 0 one_pos) ⟨ha.1, le_rfl⟩ (by simpa [m] using ha.2)
  have ma : mass (a • ϑ) < A.w := by simpa [m] using ha.2
  obtain ⟨b, eb⟩ := A.C.ht_K_shift (o.smul ha.1) ma ((A.C.bdl_K (o.smul ha.1) ma).1 b) (Z.real (-s))
  refine ⟨b, eb.trans_le (le_trans ?_ t1), A.C.on_K .., ?_, fun ξ _ n ι _ α g h _ => ?_⟩
  · have ⟨⟨_, _⟩, _⟩ := And.intro ha (Rules.comass_nonneg o.profile)
    rw [Z.exp_real]; grw [hb]; gcongr
  · rw [A.C.rk_K ((o.smul ha.1).shift _) (fits ha), Rules.mass_shift, Rules.mass_smul, m]; field_simp; rfl
  have bK := h.bundle_kernel_jets (h.mass_lt (w := A.w) (mod_cast hw)) g
  have := mul_le_mul_of_nonneg_left A.four_le_w pδ.le
  rcases le_or_gt a (P.δ ^ 2) with k | k
  · exact .zero b bK (mul_nonpos_of_nonpos_of_nonneg (by linarith) (exp_nonneg _))
  let S := (Integers.primesIn 1 (ξ - A.t + s)).filter fun p : Nat.Primes => ξ - A.t + s + P.δ ^ 2 < log p
  have mem p : p ∈ S ↔ log p ∈ Ioo (ξ - A.t + s + P.δ ^ 2) (ξ - A.t + s + 1) := by
    simp only [S, Finset.mem_filter, Integers.mem_primesIn]; clear * - pδ; grind
  have wt := pnt _ _ S (by linarith [h.small]) (fun p => (mem p).2) fun p m => Ioo_subset_Icc_self ((mem p).1 m)
  replace wt := (abs_le.1 (wt.trans (le_trans (by dsimp; gcongr; linarith) t2))).1
  refine (Vanishes.of_primes b bK S (fun p => (a - P.δ ^ 2) * exp (ξ - A.t) * (log p / p)) fun p hp _ => ?_).mono
    (fun p m => ⟨by linarith [((mem p).1 m).1], by linarith [((mem p).1 m).2]⟩) ?_
  · rw [mem] at hp
    refine (A.C.crossing_above (A.good p ((log_le_log_iff A.R_pos (Integers.prime_pos p)).1 (by linarith [hp.1])))).mono fun v r =>
      r ((o.smul ha.1).shift _) (h.isOpen g) (h.isShort g) (fits ha) (sub_pos.2 k) fun z q => ⟨(h.pos_mem q).1, ?_⟩
    change _ ≤ a * indicator _ _ _
    rw [indicator_of_mem]
    · linarith [h.thin g z]
    · simp only [mem_preimage, Z.pos_mul, Z.pos_inv, A.C.pos_frob, Z.pos_real]; constructor <;> linarith [hp.1, hp.2, (h.pos_mem q).1, (h.pos_mem q).2]
  · rw [← Finset.mul_sum, mul_right_comm]; gcongr
    linarith [mul_le_mul_of_nonneg_left wt (sub_pos.2 k).le, mul_le_mul_of_nonneg_left ha.2.le pδ.le, mul_pos pδ pδ]

theorem cut_multiples {p : Nat.Primes} {T} (small : log p ≤ A.ε⁻¹) (h : A.IsMultiples p T) (m : a ∈ Icc (0 : ℝ) A.w) :
    P.Cut (log p + P.M + 1) (Iio (-P.M)) a (T a) := by
  obtain ⟨-, n, r, k⟩ := h
  have hw := A.w_pos; have pR := A.R_pos; have := P.loss_pos
  refine ⟨(n a).1.1, (n a).1.2.trans_le (exp_nonneg _), (n a).2, by rw [r a m]; field_simp; rfl, fun ξ f _ ι _ α g h thin => ?_⟩
  have fits := h.mass_lt (w := A.w) (mod_cast hw)
  have : A.R⁻¹ * log p ≤ P.δ ^ 2 * A.w := by
    have := A.ε_pos; have := P.δ_pos
    grw [small, ← show P.δ ≤ A.ε by linarith [P.δ_le', P.le_pow 1 20, P.x_le], P.inv_le, ← A.four_le_w, inv_mul_le_iff₀ pR]
    nlinarith [P.le_mul_R, P.big]
  obtain l | l := le_or_gt a (A.R⁻¹ * log p)
  · exact .zero (n a).1.1 (h.bundle_kernel_jets fits g) (mul_nonpos_of_nonpos_of_nonneg (by linarith) (exp_nonneg _))
  refine (Vanishes.of_primes (n a).1.1 (h.bundle_kernel_jets fits g) {p} (fun _ => (a - A.R⁻¹ * log p) * exp (-P.δ ^ 2 + (ξ - A.t))) fun q e _ => ?_).mono
    (by simp; linarith) ?_
  · obtain rfl := Finset.mem_singleton.1 e
    exact k.mono fun v k => k _ _ _ _ (h.isOpen g) ((h.mass_le g).trans_lt fits) (by positivity) (fun z => le_indicator_apply (fun _ => thin z)
      fun n => not_lt.1 fun q => n ⟨by linarith [(h.pos_mem q).1, h.error_pos], by linarith [(h.pos_mem q).2, P.δ_small, mul_le_mul_of_nonneg_left P.δ_small P.δ_pos.le]⟩) ⟨l, m.2⟩
  · rw [Finset.sum_singleton, exp_add, ← mul_assoc (a - _)]; gcongr
    have := mul_pos (mul_pos (inv_pos.2 pR) (Integers.log_prime_pos p)) h.error_pos
    linarith [mul_le_mul_of_nonneg_left (add_one_le_exp (-P.δ ^ 2)) (sub_pos.2 l).le, mul_le_mul_of_nonneg_left m.2 h.error_pos.le]

structure Avoids (U : Set ℝ) (c : ℝ) : Prop where
  le : P.M ≤ c
  subset : U ⊆ Iic c \ Icc (-P.M) P.M

structure Piece (F τ : ℝ) (X : L.Sub Unit) : Prop where
  trimmed : Trimmed (A.R ^ 4 * exp (-A.t)) X
  on : On (A.C.sites ∪ A.S) X
  le : X ≤ P.B.sections
  deep : P.Deep F τ X
  le_rk {ξ : ℝ} : A.R ^ 7 ≤ exp ξ → F ≤ ξ → Nearly (onBand Z ξ) (P.x ^ 18) fun z => surplus (A.Y z) τ ≤ A.w * rk X + P.x ^ 18

variable {P}

theorem Piece.ht_le (h : P.Piece F τ X) : ht X ≤ A.R ^ 4 * exp (-A.t) := h.trimmed.ht_le (by positivity)

theorem Cut.deep (h : P.Cut F U a E) (v : P.Avoids U c) (k : P.Cut 0 (Ioi c) a' E') (e : a + a' = A.w - P.B.top + τ) : P.Deep F τ (E ⊓ E') :=
  (h.zeros.inf k.zeros (disjoint_left.2 fun _ m => notMem_Ioi.2 (v.subset m).1)).mono le_rfl
    (union_subset (fun _ m => (v.subset m).2) fun _ m n => not_lt.2 (n.2.trans v.le) m) (by linarith [P.loss_pos])

theorem Cut.piece (h : P.Cut F U a E) (v : P.Avoids U c) (m : a ∈ Icc 0 (A.w - 4 * A.b)) (anti : Antitone Q)
    (k : ∀ a ∈ Icc (0 : ℝ) A.w, P.Cut 0 (Ioi c) a (Q a)) (t : τ ∈ Icc (-P.B.top) P.B.top) :
    P.Piece F τ (trim (A.R ^ 4 * exp (-A.t)) (P.B.sections ⊓ (E ⊓ Q (A.w - P.B.top + τ - a)))) := by
  replace k {τ} (t : τ ∈ Icc (-P.B.top) P.B.top) := k (A.w - P.B.top + τ - a) (by constructor <;> linarith [t.1, t.2, m.1, m.2, P.top_le, A.b_pos])
  have b := Bdl.inf P.B.isSections.bdl (Bdl.inf h.bdl (k t).bdl)
  have d (τ) (t : τ ∈ Icc (-P.B.top) P.B.top) := h.deep (τ := τ) v (k t) (by ring)
  have := A.R_pos
  have cost : P.M * exp (-A.t) ≤ (3 * P.δ) ^ 2 * (A.R ^ 4 * exp (-A.t)) := by grw [← A.le_pow 4, ← mul_assoc]; gcongr; nlinarith [P.le_mul_R, P.big]
  have chain : P.B.IsChain (A.R ^ 4 * exp (-A.t)) (3 * P.δ) fun τ => E ⊓ Q (A.w - P.B.top + τ - a) := by
    refine ⟨by positivity, P.cost_le.trans cost, fun _ _ _ _ l => inf_le_inf_left _ (anti (by linarith)), fun τ t => ⟨Bdl.inf h.bdl (k t).bdl, ?_⟩, fun τ t => ?_⟩
    · linarith [ht_inf_le h.bdl (k t).bdl, h.ht_le, (k t).ht_le, mul_le_mul_of_nonneg_right P.big (exp_nonneg (-A.t)), exp_pos (-A.t)]
    · have := A.w_pos
      linear_combination h.le_rk + (k t).le_rk - (A.w : ℝ) * rk_sup_add_inf E (Q (A.w - P.B.top + τ - a)) + (A.w : ℝ) * rk_le_one (E ⊔ Q (A.w - P.B.top + τ - a))
  exact ⟨trimmed_trim b _, on_trim b ((On _).inf (P.B.isSections.on P.on) (On.inl ((On _).inf h.on (k t).on))) _, (trim_le b _).trans inf_le_left,
    (d τ t).of_le (trimmed_trim b _).bdl ((trim_le b _).trans inf_le_right), fun x y => (Probed.le_rk chain d t x y :)⟩

variable (P)

theorem exists_base (t : τ ∈ Ioo (-P.B.top) P.B.top) : ∃ X, P.Piece 0 τ X ∧ A.w * rk X ∈ Icc (κ τ - P.δ / A.R ^ 2) (κ τ) ∧ ∀ φ, IsOpenProfile φ →
    (∀ z, 0 < φ z → ∃ ξ ∈ A.free, Z.pos z + A.t ∈ Ioo ξ (ξ + A.ι)) → ∀ n : ℕ, τ + n * mass φ < P.B.top →
      κ τ - κ (τ + n * mass φ) ≤ n * (A.w * exc X (A.C.K A.w φ) + P.δ / A.R ^ 2) := by
  have pR := A.R_pos; have hw := A.w_pos; have wide := P.B.two_top_lt
  obtain ⟨l, hl⟩ := P.bddBelow
  have low (i) : ∀ᶠ c in atTop, ∀ z, 0 < P.B.ψ i z → -(c + A.t) ≤ Z.pos z :=
    let ⟨l, k⟩ := (P.B.profiles.1 i).compact.bddBelow_image Z.continuous_pos.continuousOn
    (eventually_ge_atTop (-l - A.t)).mono fun c h z p => by linarith [k ⟨z, subset_tsupport _ p.ne', rfl⟩]
  obtain ⟨c, low, hc, lc⟩ := ((eventually_all.2 low).and ((eventually_ge_atTop P.M).and (eventually_ge_atTop (-l)))).exists
  obtain ⟨Q, anti, k, ϑ, o, m, pos, e⟩ := P.exists_zeros (P.M_pos.le.trans hc)
  have mem : A.w - P.B.top + τ ∈ Ioo (0 : ℝ) A.w := by constructor <;> linarith [t.1, t.2]
  have p := P.cut_top.piece ⟨hc, by simp⟩ ⟨le_rfl, sub_nonneg.2 A.wide⟩ anti k (Ioo_subset_Icc_self t)
  replace k := k _ (Ioo_subset_Icc_self mem)
  rw [sub_zero, top_inf_eq] at p
  rw [e _ mem] at p k
  have b := Bdl.inf P.B.isSections.bdl k.bdl
  have lost := (rk_sub_trim_le b (A.R ^ 4 * exp (-A.t))).trans ((ht_inf_le P.B.isSections.bdl k.bdl).trans
    (add_le_add (P.B.isSections.ht_le.trans P.cost_le) k.ht_le))
  have le := trim_le b (A.R ^ 4 * exp (-A.t))
  generalize trim (L := L) _ _ = X at p lost le
  replace lost : A.w * exc (P.B.sections ⊓ A.C.K A.w ((A.w - P.B.top + τ) • ϑ)) X ≤ P.δ / A.R ^ 2 := by
    rw [← excess_of_ge₂ le, ← le_div_iff₀' (by positivity)] at lost
    have := P.M_pos
    grw [lost, A.w_le]; field_simp; nlinarith [P.le_mul_R, P.big, mul_le_mul_of_nonneg_left P.δ_small (mul_pos P.δ_pos pR).le]
  have free {a : ℝ} (p : 0 ≤ a) : P.B.Free (a • ϑ) := fun i z z' x y => ((pos z' (pos_of_mul_pos_right y p)).trans_le (low i z x)).ne'
  have count {σ} (s : σ ∈ Ioo (-P.B.top) P.B.top) : A.w * rk (P.B.sections ⊓ A.C.K A.w ((A.w - P.B.top + σ) • ϑ)) = κ σ :=
    P.counts.eq s (o.smul (by linarith [s.1])) (free (by linarith [s.1])) (by simp [m])
  refine ⟨X, p, ⟨by rw [excess_of_ge₂ le] at lost; linarith [count t], by grw [← count t, rk_mono le]⟩, fun φ o' f n s => ?_⟩
  have μ := Rules.mass_nonneg o'.profile
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at s ⊢; specialize ih (by linarith)
    have nμ : 0 ≤ n * mass φ := by positivity
    have p : 0 ≤ A.w - P.B.top + (τ + n * mass φ) := by linarith [t.1]
    have x := P.counts.eq (τ := τ + (n + 1) * mass φ) ⟨by linarith [t.1], s⟩ ((o.smul p).add o') (fun i z z' x y e =>
      (lt_or_ge 0 (φ z')).elim (fun q => let ⟨ξ, a, b⟩ := f z' q; P.free x a (e ▸ b)) fun q => free p i z z' x (y.trans_le (add_le_of_nonpos_right q)) e)
      (by rw [Rules.mass_add (o.smul p).profile o'.profile, Rules.mass_smul, m]; ring)
    rw [(A.C.K_add (o.smul p) o' (fun z x y => let ⟨ξ, a, b⟩ := f z y; by linarith [pos z (pos_of_mul_pos_right x p), hl a, b.1])
      (by rw [Rules.mass_smul, m]; linarith)).1, ← inf_assoc] at x
    have y := (excess_mono₃ (inf_le_inf_left P.B.sections (A.C.K_anti (w := A.w) (o.smul mem.1.le) (o.smul p) (by rw [Rules.mass_smul, m]; linarith)
      (smul_le_smul_of_nonneg_right (by linarith) o.1))) le_rfl).trans (excess_triangle₄ _ X (A.C.K A.w φ))
    rw [excess_eq_rank_sub_rank_inf₂] at y
    linarith [mul_le_mul_of_nonneg_left y hw.le, count (σ := τ + n * mass φ) ⟨by linarith [t.1], by linarith⟩]

theorem law_at (far : A.R ^ 7 ≤ exp ξ) (τ) : Nearly (onBand Z ξ) (P.x ^ 17) fun z => |surplus (A.Y z) τ - κ τ| ≤ P.x ^ 17 := by
  have := P.gap 17 18; have := P.pos 18
  by_cases t : τ ∈ Ioo (-P.B.top) P.B.top; swap
  · exact (P.ends far).mono (by linarith) fun z k => by linarith [k τ t]
  obtain ⟨X, p, m, -⟩ := P.exists_base t
  have := (div_le_self P.δ_pos.le (one_le_pow₀ (n := 2) A.one_le_R)).trans (P.δ_le'.trans (P.le_pow 18 20))
  have f : 0 ≤ ξ := one_le_exp_iff.1 ((one_le_pow₀ A.one_le_R).trans far)
  exact ((p.le_rk far f).and (p.deep.rk_le p.le (by linarith [p.ht_le, ht_nonneg p.trimmed.bdl]) far f)).mono (by linarith) fun z k =>
    abs_le.2 ⟨by linarith [m.1], by linarith [m.2]⟩

theorem exists_far (A : Stage D Z) (F : ℝ) : ∃ ξ, A.R ^ 7 ≤ exp ξ ∧ F ≤ ξ := ((tendsto_exp_atTop.eventually_ge_atTop _).and (eventually_ge_atTop F)).exists

theorem law (far : A.R ^ 7 ≤ exp ξ) : Nearly (onBand Z ξ) (P.x ^ 7) fun z => ∀ τ, |surplus (A.Y z) τ - κ τ| ≤ P.x ^ 7 := by
  have px := P.x_pos; have p := P.pos 8; have := P.gap 7 8; have := P.le_pow 8 17; have := P.le_pow 8 18
  refine ((P.ends far).and ((Nearly.all (.range ⌈A.w / P.x ^ 8⌉₊) fun i _ => P.law_at far (-P.B.top + i * P.x ^ 8)).le (η := 2 * P.x ^ 8) ?_)).mono
    (by linarith) fun z k τ => ?_
  · grw [Finset.card_range, Nat.ceil_le_two_mul (by rw [le_div_iff₀ p]; linarith [A.four_le_w, P.gap 0 8])]
    exact le_of_eq_of_le (by field_simp) (mul_le_mul_of_nonneg_left (P.mul_w 8) two_pos.le)
  by_cases t : τ ∈ Ioo (-P.B.top) P.B.top; swap
  · linarith [k.1 τ t]
  have a := Nat.floor_le (a := (τ + P.B.top) / P.x ^ 8) (div_nonneg (by linarith [t.1]) p.le)
  have b := Nat.lt_floor_add_one ((τ + P.B.top) / P.x ^ 8)
  generalize ⌊(τ + P.B.top) / P.x ^ 8⌋₊ = i at a b
  have c := k.2 i (Finset.mem_range.2 (Nat.lt_ceil.2 (a.trans_lt (by gcongr; linarith [t.2, P.B.two_top_lt]))))
  rw [le_div_iff₀ p] at a; rw [div_lt_iff₀ p] at b
  obtain ⟨y, d, e⟩ := ((P.law_at far τ).and (P.law_at far (-P.B.top + i * P.x ^ 8))).existsModel (by rw [probReal_univ]; linarith [P.gap 0 8])
  have l : -P.B.top + i * P.x ^ 8 ≤ τ := by linarith
  rw [abs_le] at *
  open Motives.Values in constructor <;> linarith [surplus_anti (A.Y z) l, surplus_anti (A.Y y) l, surplus_le_add (A.Y z) l, surplus_le_add (A.Y y) l]

end GaussianFoundations.SlidingFunctions.Cells.Probed
end
end

-- SlidingFunctions/Values/Models/Levels.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Probed
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Motives.Values (surplus le_surplus_sub surplus_sub_le antitone_rk)
open Rules (IsOpenProfile mass comass)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {A : Stage D Z} {κ : ℝ → ℝ} (P : Probed A κ)
  {ξ F τ r e e' c a : ℝ} {X X' : L.Sub Unit} {U : Set ℝ}

structure Flat (τ r : ℝ) : Prop where
  mem : r ∈ Icc 0 1
  near (σ σ') : τ - 8 * P.x ^ 4 ≤ σ → σ ≤ σ' → σ' ≤ τ + 8 * P.x ^ 4 → |κ σ - κ σ' - (σ' - σ) * r| ≤ P.x ^ 6

theorem exists_flat (c) : ∃ τ ∈ Icc c (c + A.ε), ∃ r, P.Flat τ r := by
  have px := P.x_pos
  obtain ⟨ξ, far, -⟩ := exists_far A 0
  obtain ⟨z, h⟩ := (P.law far).existsModel (by rw [probReal_univ]; linarith [P.gap 0 7])
  obtain ⟨τ, m, k⟩ := Marks.exists_flat (n := ⌈32 / P.x ^ 2⌉₊) (θ := 8 * P.x ^ 4) (by simp) (A.Y z) c (by positivity) (by positivity)
  refine ⟨τ, ⟨m.1, m.2.trans (add_le_add_right ?_ _)⟩, rk (A.Y z τ), ⟨rk_nonneg _, rk_le_one _⟩, fun σ σ' a l b => ?_⟩
  · grw [Nat.ceil_le_two_mul (by rw [le_div_iff₀ (P.pos 2)]; linarith [P.gap 0 2]), ← P.x_le]; field_simp; linarith [P.x_small]
  have := P.pos 4; have n := sub_nonneg.2 l
  have : (σ' - σ) * (rk (A.Y z (τ - 8 * P.x ^ 4)) - rk (A.Y z (τ + 8 * P.x ^ 4))) ≤ P.x ^ 6 / 2 := by
    grw [k, ← Nat.le_ceil, show σ' - σ ≤ 16 * P.x ^ 4 by linarith]; field_simp; norm_num
  have le {s t} (k : s ≤ t) := mul_le_mul_of_nonneg_left (antitone_rk (A.Y z) k) n
  rw [abs_le]; constructor <;> linarith [abs_le.1 (h σ), abs_le.1 (h σ'), le_surplus_sub (A.Y z) l, surplus_sub_le (A.Y z) l, le a, le b,
    le (show τ - 8 * P.x ^ 4 ≤ τ by linarith), le (show τ ≤ τ + 8 * P.x ^ 4 by linarith), P.gap 6 7, P.pos 6]

structure Lower (A : Stage D Z) (e F τ : ℝ) (X : L.Sub Unit) : Prop where
  trimmed : Trimmed (A.R ^ 4 * exp (-A.t)) X
  on : On (A.C.sites ∪ A.S) X
  under {u ξ : ℝ} : u ≤ A.R⁻¹ → A.R ^ 6 ≤ u * exp ξ → F ≤ ξ → Nearly (onBand Z ξ) e fun z => exc X (A.K' u z ⊔ A.Y z τ) ≤ e * (1 - rk (A.K' u z))

namespace Lower

theorem bot : Lower A 0 F τ ⊥ := ⟨⟨Bdl.bot, fun _ l => by simp [bot_unique l]⟩, by simp, fun _ _ _ => .of_forall (by simp [exc]) le_rfl⟩

theorem sup (h : Lower A e F τ X) (k : Lower A e' F τ X') : Lower A (e + e') F τ (X ⊔ X') :=
  ⟨Marks.trimmed_sup h.1 k.1, (On _).sup h.2 k.2, fun a b c => ((h.3 a b c).and (k.3 a b c)).imp fun _ l => (excess_sup_le₂ ..).trans (by linarith)⟩

theorem low (h : Lower A e F τ X) (l : e ≤ P.x ^ 2) : A.Low F τ X :=
  ⟨h.1, h.2, fun a b c => (h.3 a b c).mono (l.trans (pow_le_pow_left₀ P.x_pos.le P.x_le 2)) fun _ k =>
    k.trans (mul_le_mul_of_nonneg_right (by linarith [P.le_pow 1 2, P.x_le]) (sub_nonneg.2 (rk_le_one _)))⟩

end Lower

variable {P}

theorem Piece.lower (h : P.Piece F (τ + P.x ^ 4) X) : Lower A (P.x ^ 14) F τ X := ⟨h.1, h.2, fun {u ξ} a b c =>
  (h.deep.under h.le h.1 a b c).mono (P.le_pow 14 18) fun z k => by
    rwa [A.rk_K' (pos_of_mul_pos_left (b.trans_lt' (pow_pos A.R_pos 6)) (exp_nonneg _)).le
      (a.trans ((inv_le_one_of_one_le₀ A.one_le_R).trans A.one_le_R)), sub_sub_cancel, ← add_sub_cancel_right τ (P.x ^ 4)]⟩

namespace Flat
variable (h : P.Flat τ r)
include h

theorem rk_eq (far : A.R ^ 7 ≤ exp ξ) : Nearly (onBand Z ξ) (A.ε ^ 2) fun z => |rk (A.Y z τ) - r| ≤ 2 * P.x ^ 2 := by
  refine (P.law far).mono ((P.le_pow 2 7).trans (pow_le_pow_left₀ P.x_pos.le P.x_le 2)) fun z k => ?_
  have p := P.pos 4; have := P.gap 6 7; have := P.pos 7
  have a : τ - P.x ^ 4 ≤ τ := by linarith
  have b : τ ≤ τ + P.x ^ 4 := by linarith
  refine abs_le.2 ⟨le_of_mul_le_mul_left ?_ p, le_of_mul_le_mul_left ?_ p⟩
  · linarith [surplus_sub_le (A.Y z) b, abs_le.1 (h.near _ _ (by linarith) b (by linarith)), abs_le.1 (k τ), abs_le.1 (k (τ + P.x ^ 4))]
  · linarith [le_surplus_sub (A.Y z) a, abs_le.1 (h.near _ _ (by linarith) a (by linarith)), abs_le.1 (k τ), abs_le.1 (k (τ - P.x ^ 4))]

variable (low : -P.B.top < τ + P.x ^ 4) (high : τ + 5 * P.x ^ 4 < P.B.top)
include low high

theorem chain {E : ℝ → L.Sub Unit} (anti : AntitoneOn E (Icc 0 a)) (k : ∀ x ∈ Icc 0 a, P.Cut F U x (E x)) (v : P.Avoids U c)
    (m : a ∈ Icc 0 (A.w - 4 * A.b)) : ∃ e ≤ P.x ^ 9, ∃ Ξ, Lower A e F τ Ξ ∧ r * a - A.ε ≤ A.w * exc Ξ (E a) := by
  have p := P.pos 4; have px := P.x_pos; have hw := A.w_pos
  obtain ⟨Q, mono, z, -⟩ := P.exists_zeros (P.M_pos.le.trans v.le)
  have all (n : ℕ) (l : n * P.x ^ 4 ≤ a) : ∃ Ξ, Lower A (n * P.x ^ 14) F τ Ξ ∧ n * P.x ^ 4 * (r - 2 * P.x ^ 2) ≤ A.w * exc Ξ (E (n * P.x ^ 4)) := by
    induction n with
    | zero => exact ⟨⊥, by simpa using .bot, by simp [exc]⟩
    | succ n ih =>
      rw [Nat.cast_succ, add_one_mul] at l; simp only [Nat.cast_succ, add_one_mul]
      have i : n * P.x ^ 4 ∈ Icc 0 a := ⟨by positivity, by linarith⟩
      have j : n * P.x ^ 4 + P.x ^ 4 ∈ Icc 0 a := ⟨by positivity, l⟩
      obtain ⟨Ξ, u, s⟩ := ih i.2
      have x := (k _ i).piece v ⟨i.1, i.2.trans m.2⟩ mono z ⟨low.le, by linarith⟩
      specialize z (A.w - P.B.top + (τ + P.x ^ 4) - n * P.x ^ 4) (by constructor <;> linarith [i.1, i.2, m.2, P.top_le, A.b_pos])
      have le := (trim_le (Bdl.inf P.B.isSections.bdl (Bdl.inf (k _ i).bdl z.bdl)) (A.R ^ 4 * exp (-A.t))).trans inf_le_right
      generalize trim (L := L) _ _ = X at x le
      rw [le_inf_iff] at le
      refine ⟨_, u.sup x.lower, ?_⟩
      obtain ⟨ξ, far, f⟩ := exists_far A F
      have d := ((k _ j).deep (τ := τ + 2 * P.x ^ 4) v z (by ring)).of_le (Bdl.inf x.1.1 (k _ j).bdl) (le_inf inf_le_right (inf_le_of_left_le le.2))
      obtain ⟨y, ⟨a₁, a₂⟩, law⟩ := (((x.le_rk far f).and (d.rk_le (inf_le_of_left_le x.le) (by
        nlinarith [ht_inf_le x.1.1 (k _ j).bdl, x.ht_le, (k _ j).ht_le, exp_pos (-A.t), A.pow_le 0 4]) far f)).and (P.law far)).existsModel
        (by rw [probReal_univ]; linarith [P.gap 0 7, P.gap 0 18])
      have b := excess_mono₃ (le_refl Ξ) (sup_le le.1 (anti i j (by linarith)))
      have c := rk_sup_add_inf X (E (n * P.x ^ 4 + P.x ^ 4))
      simp only [exc, ← sup_assoc] at *
      linarith [mul_le_mul_of_nonneg_left b hw.le, congrArg ((A.w : ℝ) * ·) c, abs_le.1 (law (τ + P.x ^ 4)), abs_le.1 (law (τ + 2 * P.x ^ 4)),
        abs_le.1 (h.near (τ + P.x ^ 4) (τ + 2 * P.x ^ 4) (by linarith) (by linarith) (by linarith)), P.gap 6 7, P.gap 6 18, P.pos 6]
  have x := (le_div_iff₀ p).1 (Nat.floor_le (div_nonneg m.1 p.le))
  have y := (div_lt_iff₀ p).1 (Nat.lt_floor_add_one (a / P.x ^ 4))
  generalize ⌊a / P.x ^ 4⌋₊ = n at x y
  have w : n * P.x ^ 4 ≤ A.w := by linarith [m.2, A.b_pos]
  obtain ⟨Ξ, u, s⟩ := all n x
  refine ⟨n * P.x ^ 14, by linarith [mul_le_mul_of_nonneg_left w (P.pos 10).le, show P.x ^ 10 * A.w ≤ P.x ^ 9 from P.mul_w 9], Ξ, u, ?_⟩
  grw [← excess_mono₃ (le_refl Ξ) (anti ⟨by positivity, x⟩ ⟨m.1, le_rfl⟩ x), ← s, ← P.x_mul]
  linarith [mul_le_mul_of_nonneg_left y.le h.mem.1, mul_le_mul_of_nonneg_left h.mem.2 p.le, mul_le_mul_of_nonneg_left w (P.pos 2).le,
    mul_le_mul_of_nonneg_left (P.gap 1 2) hw.le, mul_le_mul_of_nonneg_left A.four_le_w px.le, P.gap 1 4]

theorem base : ∃ X, P.Piece 0 (τ + P.x ^ 4) X ∧ ∀ u ∈ Icc A.R⁻¹ A.R, ∀ ξ, Nearly (onBand Z ξ) A.ε fun z => Z.pos z ∈ A.free → r - A.ε ≤ share (A.K u z) X := by
  have p := P.pos 4; have pR := A.R_pos; have hw := A.w_pos
  obtain ⟨X, x, -, k⟩ := P.exists_base ⟨low, by linarith⟩
  refine ⟨X, x, fun u hu ξ => ?_⟩
  have pu := (inv_pos.2 pR).trans_le hu.1
  refine (P.nearly_of_strips (m := (A.R ^ 2)⁻¹ / u) (by positivity) fun _ _ s ne apart bad size => ?_).le
    ((P.strips_le (by grw [← hu.1]; field_simp; rfl)).trans (by linarith [P.δ_le', P.le_pow 1 20, P.x_le]))
  simp only [Classical.not_imp, not_le] at bad
  have o : A.C.Profiles fun g : s => Z.shift g.1 (u • A.outer) := ⟨fun _ => A.isOpen_outer pu.le _,
    fun _ => (A.C.bdl_K (A.isOpen_outer pu.le _) (A.fits hu.2 _)).1 (A.ht_K pu.le hu.2 _).1,
    fun {g g' _} a b => Subtype.ext (apart _ g.2 _ g'.2 _ (pos_of_mul_pos_right a pu.le) (pos_of_mul_pos_right b pu.le))⟩
  specialize k _ (o.isOpen_sum .univ) fun z q => let ⟨g, _, q, _⟩ := o.sum_apply q; ⟨_, (bad g g.2).1.1, by
    have := A.pos_mem (pos_of_mul_pos_right q pu.le); simp at this; constructor <;> linarith⟩
  obtain ⟨μ, e⟩ : ∃ μ, s.card * (u * mass A.outer) = μ := ⟨_, rfl⟩
  have sum : ∑ g : s, mass (Z.shift g.1 (u • A.outer)) = μ := by simpa
  have ge : (A.R ^ 2)⁻¹ ≤ μ := by grw [← e, ← A.mass_inner_le, mul_left_comm, ← size.1]; field_simp; rfl
  have le : μ ≤ P.x ^ 4 := by
    have a : μ ≤ 2 * (u * (s.card * mass A.inner)) := by
      grw [← e, show mass A.outer ≤ 2 * mass A.inner by nlinarith [A.mass_le, A.small, A.mass_pos]]; linarith
    grw [size.2, mul_add, mul_div_cancel₀ _ pu.ne', A.mass_inner_le, A.mul_outer_le hu.2, ← A.le_pow 2] at a
    nlinarith [P.strips_le le_rfl, P.δ_le', P.le_pow 4 20, pow_le_pow_left₀ (by norm_num) P.big 2, inv_pos.2 pR]
  have pμ : 0 < μ := ge.trans_lt' (by positivity)
  have a := (div_le_iff₀ pμ).1 (Nat.le_ceil (P.x ^ 4 / μ))
  have b := (lt_div_iff₀ pμ).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (div_pos p pμ).le))
  generalize ⌈P.x ^ 4 / μ⌉₊ = n at a b
  rw [o.mass_sum, sum, o.K_sum (by linarith [P.gap 0 4, A.four_le_w])] at k
  specialize k n (by linarith)
  have c : A.w * exc X (Finset.univ.inf fun g : s => A.C.K A.w (Z.shift g.1 (u • A.outer))) ≤ μ * (r - A.ε) := by
    grw [Motives.Values.exc_finsetInf_le_sum₃, Finset.sum_le_card_nsmul _ _ ((r - A.ε) * (u * A.μ)) fun g _ => by
      have := (bad g g.2).1.2.le; rwa [share, A.rk_K pu.le hu.2, sub_sub_cancel, div_le_iff₀ (mul_pos pu A.μ_pos)] at this]
    apply le_of_eq; simp [← e, Stage.μ]; field_simp
  have := P.δ_pos
  grw [c, div_eq_mul_inv, ge] at k
  have d : P.x ^ 2 + P.δ < A.ε := by linarith [P.gap 1 2, P.gap 1 20, P.δ_le', P.x_le, P.x_pos]
  linarith [abs_le.1 (h.near (τ + P.x ^ 4) (τ + P.x ^ 4 + n * μ) (by linarith) (by linarith) (by linarith)),
    mul_lt_mul_of_pos_left d (p.trans_le a), mul_le_mul_of_nonneg_left a (P.pos 2).le]

end Flat

variable (P) in
include P in
theorem hasLevels : A.HasLevels := fun c => by
  obtain ⟨τ, m, r, h⟩ := P.exists_flat c
  refine ⟨τ, m, r, ?_⟩
  have p := P.pos 4; have hw := A.w_pos; have pε := A.ε_pos; have pR := A.R_pos; have pb := A.b_pos; have ⟨r0, r1⟩ := h.mem
  have small : 3 * P.x ^ 2 ≤ A.ε := by linarith [P.gap 1 2, P.x_le]
  have rk_eq {ξ} (far : A.R ^ 7 ≤ exp ξ) : Nearly (onBand Z ξ) (A.ε ^ 2) fun z => |rk (A.Y z τ) - r| ≤ A.ε := (h.rk_eq far).imp fun _ _ => by linarith
  obtain high | high := le_or_gt P.B.top (τ + 5 * P.x ^ 4)
  · have a := h.near (τ + 5 * P.x ^ 4) (τ + 6 * P.x ^ 4) (by linarith) (by linarith) (by linarith)
    rw [P.counts.high high, P.counts.high (by linarith), abs_le] at a
    replace a : r ≤ P.x ^ 2 := le_of_mul_le_mul_left (by linarith) p
    have b {c : ℝ} (l : c ≤ A.w - 4 * A.b) : r * c ≤ A.ε := by grw [show c ≤ A.w by linarith, a, P.mul_w, pow_one, P.x_le]
    exact ⟨⊥, Lower.bot.low P (P.pos 2).le, h.mem, rk_eq, fun _ _ => .of_forall (fun _ _ => le_trans (by linarith) (share_nonneg ..)) pε.le,
      by simpa [rk_bot] using b le_rfl, fun _ _ l => ⟨0, ⊥, Lower.bot.low P (P.pos 2).le, by simpa [exc] using b l.2⟩⟩
  obtain low | low := le_or_gt (τ + P.x ^ 4) (-P.B.top)
  · have a := h.near τ (τ + P.x ^ 4) (by linarith) (by linarith) (by linarith)
    rw [P.counts.low low, P.counts.low (by linarith), abs_le] at a
    replace a : 1 - P.x ^ 2 ≤ r := le_of_mul_le_mul_left (by linarith) p
    have top : A.Low 0 τ ⊤ := ⟨⟨Bdl.top, fun b l => le_trans (by simpa using ht_nonneg b) (mul_nonneg (by positivity) (sub_nonneg.2 (rk_mono l)))⟩, by simp,
      fun {u ξ} x y _ => (h.rk_eq (by grw [x, le_inv_mul_iff₀ pR] at y; linarith)).imp fun z k => by
        rw [Stage.Under, exc, top_sup_eq, (On.indep_compl (A.on_Y z τ) (A.on_K' u z)).symm.rk_sup]
        simp only [rk_top, Nat.card_unique, Nat.cast_one]; nlinarith [abs_le.1 k, rk_le_one (A.K' u z)]⟩
    refine ⟨⊤, top, h.mem, rk_eq, fun {u} _ l => .of_forall (fun z _ => ?_) pε.le, by simp; nlinarith, fun {_ T c} _ t l => ⟨0, ⊤, top, ?_⟩⟩
    · have := (inv_pos.2 pR).trans_le l.1
      simp [share, exc, A.rk_K this.le l.2, this.ne', A.μ_pos.ne']; linarith
    · simp [exc, t.2.2.1 c ⟨l.1, by linarith [l.2]⟩, mul_div_cancel₀ _ hw.ne']; nlinarith [l.1]
  obtain ⟨X, x, s⟩ := h.base low high
  obtain ⟨d, le, E, anti, k⟩ := P.exists_second_band_chain
  have sub : Icc 0 (A.w - 4 * A.b) ⊆ Ico 0 A.w := Icc_subset_Ico_right (by linarith)
  obtain ⟨e, he, Ξ, u, v⟩ := h.chain low high (anti.mono sub) (fun x m => k x (sub m)) ⟨le, fun _ m => ⟨m.2, fun n => m.1.not_ge n.2⟩⟩
    ⟨sub_nonneg.2 A.wide, le_rfl⟩
  refine ⟨_, (u.sup x.lower).low P (by linarith [P.gap 2 9, P.gap 2 14, P.pos 2]), h.mem, rk_eq,
    fun ξ m => (s _ m ξ).imp fun _ k f => (k f).trans (share_mono le_sup_right), by grw [v, excess_le_rk₂, ← rk_mono le_sup_left], fun l t m => ?_⟩
  obtain ⟨e, he, Ξ, u, v⟩ := h.chain low high (t.1.antitoneOn _) (fun x k => P.cut_multiples l t ⟨k.1, by linarith [k.2, m.2]⟩)
    ⟨le_rfl, fun _ (m : _ < _) => ⟨mem_Iic.2 (by linarith [P.M_pos]), fun n => m.not_ge n.1⟩⟩ m
  exact ⟨_, Ξ, u.low P (he.trans (P.le_pow 2 9)), v⟩

end GaussianFoundations.SlidingFunctions.Cells.Probed
end
end

-- SlidingFunctions/Values/Models/Norm.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Motives.Values (surplus)
variable {L : Lin} [World L] {y y' : L.SubspaceFlag} {b e : ℝ}

theorem integral_surplus (s : y.LawSupportedIn (Icc (-b) b)) (m : y.mean = 0) :
    IntegrableOn (fun a => surplus y (a - b)) (Ioi 0) ∧ ∫ a in Ioi 0, surplus y (a - b) = (‖y‖ ^ 2 + b ^ 2) / 2 := by
  have := integral_posPart_sq (P := y.law) (X := (· + b)) (by fun_prop) (y.memLp.add (memLp_const b))
  have e : ∫ x, max (x + b) 0 ^ 2 ∂y.law = ‖y.shift b‖ ^ 2 :=
    (integral_congr_ae (Eventually.mono s fun x k => by rw [max_eq_left (by linarith [k.1])])).trans (norm_comp_sq ..).symm
  simpa [surplus, e, norm_shift_sq, m, sub_sub_eq_add_sub] using this

theorem sq_norm_le_of_surplus (s : y.LawSupportedIn (Icc (-b) b)) (m : y.mean = 0) (s' : y'.LawSupportedIn (Icc (-b) b)) (m' : y'.mean = 0) (p : 0 ≤ b)
    (h : ∀ τ, surplus y τ ≤ surplus y' τ + e) : ‖y‖ ^ 2 ≤ ‖y'‖ ^ 2 + 4 * b * e := by
  obtain ⟨⟨i, a⟩, i', a'⟩ := And.intro (integral_surplus s m) (integral_surplus s' m')
  have j : IntegrableOn ((Ioc 0 (2 * b)).indicator fun _ => e) (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)).integrableOn
  have := setIntegral_mono_on i (i'.add j) measurableSet_Ioi fun x (k : 0 < x) => by
    by_cases l : x ≤ 2 * b
    · simpa [k, l] using h _
    · simpa [l, Motives.Values.surplus_of_ge (a := x - b) (s.mono fun _ m => m.2.trans (by linarith))] using Motives.Values.surplus_nonneg ..
  rw [integral_add' i' j, a, a', integral_indicator_const _ measurableSet_Ioc] at this
  simp [p] at this; linarith

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z Z' : Flow} (T : Tower D Z) {m : Z → L.SubspaceFlag}

variable {T} in
theorem Probes.models {t η S κ} {q : Onto Z Z'} {A} (h : Probes T m t η S κ q A) : Models T m t η S q A :=
  ⟨h.probed.some.hasLevels, h.frob, h.t_eq, h.subset, h.near⟩

instance [h : HasPreliminaryModels T] : HasModels T where
  fine a := (h.fine a).imp fun _ k c l e p => (k c l e p).imp fun _ k => k.mono fun _ k H m f t S s =>
    let ⟨_, k⟩ := k H m f S s; let ⟨Z', q, A, k, r⟩ := k t; ⟨Z', q, A, k.models, r⟩
  steady B η p := let ⟨b, δ, d, k⟩ := h.steady B η p; ⟨b, δ, d, fun w l ε e U u => (k w l ε e U u).imp fun _ k => ⟨k.1, k.2.mono
    fun _ k H m a b c t S p s => let ⟨_, Z', q, A, k, r⟩ := k H m a b c t S p s; ⟨Z', q, A, k.models, r⟩⟩⟩
  fixed i z η p := (h.fixed i z η p).imp fun _ k ε e t S s => let ⟨_, _, k⟩ := k ε e S s; let ⟨Z', q, A, k, _, r⟩ := k t; ⟨Z', q, A, k.models, r⟩

variable [Averaging L]

theorem mean_sq_norm {N ε : ℝ} (h : Marked m) (bound : ∀ t z, ‖T.avg m t z‖ ≤ N) (one : 1 ≤ N) (κ) (p : 0 < e) (l : b * ε ≤ e) (small : e ≤ 1) :
    ∃ a, ∀ {Z' t S} {q : Onto Z Z'} {A}, Probes T m t (e ^ 2) S κ q A → A.b = b → A.ε = ε → ∀ {ξ}, A.R ^ 7 ≤ exp ξ →
      ∫ z in unitBand Z ξ, |‖T.avg m t z‖ ^ 2 - a| ≤ 13 * N ^ 2 * e := by
  let Q (y : L.SubspaceFlag) := y.LawSupportedIn (Icc (-b) b) ∧ y.mean = 0 ∧ ∀ τ, |surplus y τ - κ τ| ≤ ε
  refine ⟨min (‖Classical.epsilon Q‖ ^ 2) (N ^ 2), ?_⟩
  rintro Z' t S q A k rfl rfl ξ far
  obtain ⟨P⟩ := k.probed
  have x : P.x ^ 7 ≤ A.ε := by linarith [P.le_pow 1 7, P.x_le]
  have sqz (z) : ‖T.avg m t z‖ ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (Flag.norm_nonneg _) (bound t z) 2
  have := A.bddFlags_Y.comp q.hom.continuous.measurable
  refine (Nearly.integral_le (c := 11 * N * e) (ε := 2 * e) ((((P.law far).onto q).and (Nearly.of_integral (c := e) (ε := e)
    (this.d2 (T.bddFlags_avg h (measurable_const (a := t)) measurable_id')).integrable (.of_forall fun _ => d2_nonneg ..) p ((k.near ξ).trans_eq (sq e)))).mono
    (by nlinarith [A.one_le_b, A.ε_pos]) fun z ⟨a, d⟩ => ?_) (by positivity) (sq_nonneg N)
    fun z => abs_sub_le_of_nonneg_of_le (by positivity) (sqz z) (by positivity) (min_le_right ..)).trans
    (by rw [probReal_univ]; nlinarith [mul_le_mul_of_nonneg_left one (by positivity : 0 ≤ N * e)])
  have u : Q (A.Y (q z)) := ⟨A.cellLawSupportedInIcc _, A.mean_Y _, fun τ => (a τ).trans x⟩
  have v := Classical.epsilon_spec ⟨_, u⟩
  have le {y y'} (u : Q y) (v : Q y') := sq_norm_le_of_surplus (e := 2 * A.ε) u.1 u.2.1 v.1 v.2.1 A.b_pos.le fun τ => by
    linarith [abs_le.1 (u.2.2 τ), abs_le.1 (v.2.2 τ)]
  have n := abs_le.1 ((Flag.abs_norm_sub_le (A.Y (q z)) (T.avg m t z)).trans d)
  have c : |‖T.avg m t z‖ ^ 2 - ‖A.Y (q z)‖ ^ 2| ≤ 3 * N * e := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (Flag.norm_nonneg _) (Flag.norm_nonneg _)), abs_sub_comm]
    exact mul_le_mul (by linarith [bound t z]) (abs_le.2 n) (abs_nonneg _) (by positivity)
  rw [← min_eq_left (sqz z)]; refine (abs_min_sub_min_le_max ..).trans (max_le (abs_le.2 ?_) (by simp; positivity))
  constructor <;> linarith [le u v, le v u, abs_le.1 c, mul_le_mul_of_nonneg_right one p.le]

theorem norm_avg_le_of_marking {B ξ : ℝ} (h : IsMarking B ξ m) (t z) : ‖T.avg m t z‖ ≤ (|B| + 1) * (8 * |ξ| + 4) :=
  (T.norm_avg_le h.marked t z).trans (T.total_le (fun ζ => abs_le_of_sq_le_sq (by
    nlinarith [Averages.sq_norm_le (h.moment ζ), max_le (le_abs_self B) (abs_nonneg B), abs_nonneg B]) (by positivity)) (abs_nonneg ξ)
    (fun ζ n => (h.support (by simpa using n)).trans (le_abs_self _)) z)

variable [HasPreliminaryModels T]

theorem norm_eq : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ H m, T.Fine j H m → ∃ a, ∀ t, ∀ ξ ≥ log j ^ 2, ∫ z in unitBand Z ξ, |‖T.avg m t z‖ ^ 2 - a| ≤ ε j := by
  refine (exists_tiny (P := fun j ε => ∀ H m, T.Fine j H m → ∃ a, ∀ t, ∀ ξ ≥ log j ^ 2, ∫ z in unitBand Z ξ, |‖T.avg m t z‖ ^ 2 - a| ≤ ε) fun n => ?_).imp
    fun _ h => ⟨h.1, h.2.mono fun _ h => h.2⟩
  obtain ⟨k, h⟩ := HasPreliminaryModels.fine (T := T) ((n + 7) * 2)
  obtain ⟨K, h⟩ := h (k + 1) (by omega) (k + (n + 7)) (by omega)
  filter_upwards [h, eventually_cast_ge 100, eventually_log_ge (K * 7)] with j h big far H m f
  obtain ⟨κ, h⟩ := h H m f ∅ countable_empty
  have one : (1 : ℝ) ≤ j := by linarith
  have := log_nonneg one
  obtain ⟨a, near⟩ := mean_sq_norm T (N := j ^ 3) (b := j ^ k) (ε := ((j : ℝ) ^ (k + (n + 7)))⁻¹) (e := ((j : ℝ) ^ (n + 7))⁻¹) f.marked (fun t z => by
    grw [norm_avg_le_of_marking T f.toIsMarking, Nat.abs_cast, abs_of_nonneg this, log_le_self j.cast_nonneg]; nlinarith [sq_nonneg (j : ℝ)])
    (one_le_pow₀ one) κ (by positivity) (by rw [pow_add _ k]; field_simp; rfl) (inv_le_one_of_one_le₀ (one_le_pow₀ one))
  refine ⟨a, fun t ξ l => ?_⟩
  obtain ⟨Z', q, A, p, b, -, e, R, -⟩ := h t
  rw [pow_mul, ← inv_pow] at p
  refine (near p b e ?_).trans (by rw [pow_add]; field_simp; linarith)
  rw [R, ← pow_mul, ← log_le_iff_le_exp (by positivity), log_pow]; push_cast; nlinarith

theorem norm_limit {B ξ₀} (h : IsMarking B ξ₀ m) : ∃ a, ∀ ε > 0, ∀ᶠ ξ in atTop, ∀ t, ∫ z in unitBand Z ξ, |‖T.avg m t z‖ ^ 2 - a| ≤ ε := by
  have marked := h.marked
  have key (ε) (p : 0 < ε) : ∃ a, ∀ᶠ ξ in atTop, ∀ t, ∫ z in unitBand Z ξ, |‖T.avg m t z‖ ^ 2 - a| ≤ ε := by
    obtain ⟨N, l, one⟩ := exists_ge_ge ((|B| + 1) * (8 * |ξ₀| + 4)) 1
    obtain ⟨e, pe, le⟩ := exists_between (by positivity : 0 < min 1 (ε / (13 * N ^ 2)))
    obtain ⟨b, k⟩ := HasPreliminaryModels.fixed (T := T) (x := 1) (y := 0) h (by simp) (e ^ 2) (by positivity)
    obtain ⟨η, pη, lη⟩ := exists_between (by positivity : 0 < min (1 / 10000) (e / (|b| + 1)))
    rw [lt_min_iff, lt_div_iff₀' (by positivity)] at le; rw [lt_min_iff, lt_div_iff₀' (c := |b| + 1) (by positivity)] at lη
    obtain ⟨κ, R, k⟩ := k η ⟨pη, lη.1.le⟩ ∅ countable_empty
    obtain ⟨a, near⟩ := mean_sq_norm T (b := b) (ε := η) marked (fun t z => (norm_avg_le_of_marking T h t z).trans l) one κ pe
      (by nlinarith [le_abs_self b]) le.1.le
    exact ⟨a, (tendsto_exp_atTop.eventually_ge_atTop (R ^ 7)).mono fun ξ far t => let ⟨_, _, _, p, r, b, e, _⟩ := k t; (near p b e (r ▸ far)).trans le.2.le⟩
  have mean (a ξ) : |(∫ z in unitBand Z ξ, ‖T.avg m 0 z‖ ^ 2) - a| ≤ ∫ z in unitBand Z ξ, |‖T.avg m 0 z‖ ^ 2 - a| :=
    le_of_eq_of_le (by rw [integral_sub ((T.bddFlags_avg marked (measurable_const (a := (0:ℝ))) measurable_id').norm.pow 2).integrable (integrable_const a), integral_const, probReal_univ, one_smul]) abs_integral_le_integral_abs
  obtain ⟨c, lim⟩ := RampLaws.exists_limit (f := fun ξ => ∫ z in unitBand Z ξ, ‖T.avg m 0 z‖ ^ 2) fun ε p =>
    (key _ (half_pos p)).imp fun a k => k.mono fun ξ k => by linarith [mean a ξ, k 0]
  refine ⟨c, fun ε p => ?_⟩
  obtain ⟨a, k⟩ := key _ (half_pos p)
  have := le_of_tendsto (lim.sub_const a).abs (k.mono fun ξ k => (mean a ξ).trans (k 0))
  filter_upwards [k] with ξ k t
  have i (a) : Integrable (fun z => |‖T.avg m t z‖ ^ 2 - a|) (onBand Z ξ) := (((T.bddFlags_avg marked (measurable_const (a := t)) measurable_id').norm.pow 2).sub (.const a)).abs.integrable
  refine (integral_mono (i c) ((i a).add (integrable_const |a - c|)) fun _ => abs_sub_le ..).trans ?_
  rw [integral_add' (i a) (integrable_const _), integral_const, probReal_univ, one_smul, abs_sub_comm]; linarith [k t]

end GaussianFoundations.SlidingFunctions.Cells
end
end

-- Motives/Boxes/ThinAverages.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Boxes
open GaussianFoundations.Flag MeasureTheory Set Filter Real
open Integers (PrimePlace placesOver window mem_primesIn)
variable {L : Lin} [World L] {ℓ r : ℕ} [hℓ : Fact ℓ.Prime] {R : Readings L ℓ Digit} (M : Lead R) (S : GaloisData ℓ r)

theorem sqTail_le {y : L.SubspaceFlag} {c b : ℝ} (h : y.MomentLE (b * c)) (p : 0 < b) (q : 0 ≤ c) : y.sqTail b ≤ c := by
  refine le_of_mul_le_mul_left ?_ p
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), sqTail, ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal ((y.integrable_sqTail b).const_mul b) (.of_forall fun _ => by positivity)]
  refine le_trans (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_) h
  rw [mul_max_of_nonneg _ _ p.le]; exact max_le (by nlinarith [sq_nonneg (x ^ 2 - b), sq_nonneg x]) (by rw [mul_zero]; positivity)

theorem tiny_mix : ∃ ε, Tiny ε ∧ ∀ᶠ j : ℕ in atTop, ∀ N : ℕ, N ≤ log j ^ 2 → ∀ n ∈ Icc j (2 * j), mixError M S N n ≤ ε j := by
  have l1 : (1 : ℝ) < ℓ := mod_cast hℓ.out.one_lt
  have T := Tiny.rpow_neg l1 (c := 8⁻¹) (by simp)
  have := M.C_pos
  refine ⟨fun j => 2 * (M.C * (2 * (ℓ : ℝ) ^ (-(8⁻¹ * j : ℝ))) ^ (3⁻¹ : ℝ)) * √(j * (2 * j)), by (repeat' with_reducible first | assumption | exact Tiny.zero | apply Tiny.add | apply Tiny.sub | apply Tiny.max | apply Tiny.sqrt | apply Tiny.abs | apply Tiny.neg | refine Tiny.rpow ?_ (by with_unfolding_all positivity) | refine Tiny.pow ?_ (by with_unfolding_all positivity) | (refine Tiny.mul_left ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.mul_right ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.div ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done)), ?_⟩
  filter_upwards [eventually_bounded L S, eventually_ge_atTop 8] with j h hj N hN n ⟨a, b⟩
  have := (h N hN).1
  rw [mixError, slack, rpow_neg (by positivity), ← rpow_natCast]
  gcongr
  · exact l1.le
  · rw [inv_mul_le_iff₀ (by simp)]; norm_cast; omega
  · omega
  · norm_cast

variable [Sheaves L] [Places L] [Averages L] {D : PrimeDivisors L Nat.Primes} (F : Frobenii D) {ι : ℝ}

variable {M S} in
theorem abs_rampDist_low (B : Box M S) (v a) {j n t ξ ξ' A A' g g' y y' ε} (h : d2 y (B.gal j g • B.thin F ι t j ξ A + B.low j n) ≤ ε)
    (h' : d2 y' (B.gal j g' • B.thin F ι t j ξ' A' + B.low j n) ≤ ε) :
    |rampDist v a y y' - rampDist v a (B.gal j g • B.thin F ι t j ξ A) (B.gal j g' • B.thin F ι t j ξ' A')| ≤ 2 * ε := by
  rw [← R.rampDist_add (B.disjoint_low j n) v a (B.from_gal_thin F ι t j ξ A g) (B.from_gal_thin F ι t j ξ' A' g') (B.from_low j n)]
  generalize B.gal j g • _ + B.low j n = z, B.gal j g' • _ + B.low j n = z' at *
  replace h := (rampDist_le_l2Dist v a ..).trans h
  replace h' := (rampDist_le_l2Dist v a ..).trans h'
  have T := rampDist_triangle (L := L) v a
  rw [abs_le]; constructor <;> linarith [T y z y', T z z' y', T z y z', T y y' z', rampDist_comm v a y z, rampDist_comm v a y' z']

variable [PrimeWeights] [GaloisMarks F S.Good] (hι : ι ∈ Ioc 0 (1 / 2))
include hι

theorem thin_flat : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ B : Box M S, B.Fits j → ∀ n ∈ Icc j (2 * j), ∀ t ξ A g, Far j ξ →
    pair (B.gal n g • B.thin F ι t n ξ A) (B.low j n) ≤ ε j := by
  obtain ⟨ε, hε, h⟩ := wideBox_flat R S F hι
  obtain ⟨δ, hδ, k⟩ := tiny_mix M S
  refine ⟨_, hε.add hδ, ?_⟩
  filter_upwards [h, k, eventually_gt_atTop 0] with j h k hj B f n hn t ξ A g far
  exact (pair_le_wide B F ι t ξ A g (hj.trans_le hn.1).ne' hn.1).trans (add_le_add (h _ f n hn t ξ g far) (k _ f n hn))

theorem lower : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ B : Box M S, B.Fits j → ∀ n ∈ Icc j (2 * j), ∀ t ξ A g, Far j ξ →
    d2 (B.gal n g • B.thin F ι t n ξ A + B.low j n) (B.gal j g • B.thin F ι t j ξ A + B.low j n) ≤ ε j := by
  obtain ⟨ε, hε, h⟩ := thin_flat M S F hι
  have T : Tiny fun j => (ℓ ^ j : ℝ)⁻¹ := by simpa using Tiny.rpow_neg (ℓ := ℓ) (mod_cast hℓ.out.one_lt) one_pos
  refine ⟨fun j => √(2 * ε j) + M.C * (ℓ ^ j : ℝ)⁻¹ ^ (3⁻¹ : ℝ), by (repeat' with_reducible first | assumption | exact Tiny.zero | apply Tiny.add | apply Tiny.sub | apply Tiny.max | apply Tiny.sqrt | apply Tiny.abs | apply Tiny.neg | refine Tiny.rpow ?_ (by with_unfolding_all positivity) | refine Tiny.pow ?_ (by with_unfolding_all positivity) | (refine Tiny.mul_left ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.mul_right ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.div ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done)), ?_⟩
  filter_upwards [h, (eventually_degree_windowLoads hι.1).far, eventually_gt_atTop 0] with j h k hj B f n hn t ξ A g far
  grw [d2_thin_low B F ι t ξ A g hj.ne' hn.1 (k ξ far), h B f n hn t ξ A g far]

theorem project : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ B : Box M S, B.Fits j → ∀ n ∈ Icc j (2 * j), ∀ t ξ A g, Far j ξ →
    d2 (B.gal n g • B.thin F ι t n ξ A + B.low j n + B.negLow j n) (B.gal j g • B.thin F ι t j ξ A) ≤ ε j := by
  obtain ⟨ε, hε, h⟩ := lower M S F hι
  refine ⟨ε, hε, h.mono fun j h B f n hn t ξ A g far => ?_⟩
  rw [← (R.factors (B.disjoint_low j n)).add_cancel (B.from_gal_thin F ι t j ξ A g) (B.from_low j n) (R.from_neg_ones _) (R.q_add_neg _)]
  exact (d2_add_add_le ..).trans (by simpa [Box.negLow] using h B f n hn t ξ A g far)

theorem energy_step : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ B : Box M S, B.Fits j → ∀ n ∈ Icc j (2 * j), ∀ t ξ A, Far j ξ →
    |‖B.thin F ι t n ξ A‖ ^ 2 - ‖B.thin F ι t j ξ A‖ ^ 2| ≤ ε j := by
  obtain ⟨ε, hε, h⟩ := lower M S F hι
  obtain ⟨δ, hδ, k⟩ := thin_flat M S F hι
  refine ⟨fun j => 2 * (1 + √(j * j)) * ε j + 2 * δ j, by (repeat' with_reducible first | assumption | exact Tiny.zero | apply Tiny.add | apply Tiny.sub | apply Tiny.max | apply Tiny.sqrt | apply Tiny.abs | apply Tiny.neg | refine Tiny.rpow ?_ (by with_unfolding_all positivity) | refine Tiny.pow ?_ (by with_unfolding_all positivity) | (refine Tiny.mul_left ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.mul_right ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.div ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done)), ?_⟩
  filter_upwards [h, k, eventually_bounded L S, eventually_gt_atTop 0] with j h k size hj B f n ⟨b, c⟩ t ξ A far
  replace h := h B f n ⟨b, c⟩ t ξ A 1 far
  replace k := k B f n ⟨b, c⟩ t ξ A 1 far
  have pos := B.pair_thin_low F ι t ξ A 1 hj.ne' b
  simp only [map_one, one_smul] at h k pos
  have norm (i) : ‖B.thin F ι t i ξ A + B.low j n‖ ≤ 1 + √(j * j) := by
    have := (size _ f).1
    grw [Flag.norm_add_le, B.norm_thin_le, Box.low, R.norm_ones, card_block, Nat.cast_mul]; gcongr <;> omega
  have := mul_le_mul (add_le_add (norm n) (norm j)) ((abs_norm_sub_le ..).trans h) (abs_nonneg _) (by positivity)
  rw [← abs_of_nonneg (add_nonneg (Flag.norm_nonneg _) (Flag.norm_nonneg _)), ← abs_mul, ← sq_sub_sq, Flag.norm_add_sq, Flag.norm_add_sq,
    (R.factors (B.disjoint_low j n)).pair_eq (B.from_thin F ι t j ξ A) (B.from_low j n), B.mean_low] at this
  rw [abs_le] at this ⊢; constructor <;> linarith

theorem energy : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ B : Box M S, B.Fits j → ∀ n ≥ j, ∀ t ξ A, Far n ξ →
    |‖B.thin F ι t n ξ A‖ ^ 2 - ‖B.thin F ι t j ξ A‖ ^ 2| ≤ ε j := by
  obtain ⟨ε, hε, h⟩ := energy_step M S F hι
  obtain ⟨η, hη, sum⟩ := hε.levels
  refine ⟨η, hη, ?_⟩
  filter_upwards [sum, eventually_forall_ge_atTop.2 h] with j sum h B f n hn t ξ A far
  refine sum n hn (fun l x => |‖B.thin F ι t n ξ A‖ ^ 2 - ‖B.thin F ι t l ξ A‖ ^ 2| ≤ x) (by simp) fun l a m b c d x y ih le => ?_
  exact (abs_sub_le ..).trans ((add_le_add ih (h l a B (f.mono a) m ⟨b, c⟩ t ξ A (far.of_le (by omega)))).trans (by linarith))

theorem le_energy : ∀ᶠ J in atTop, ∀ B : Box M S, B.Fits J → B.κ ≤ J → ∀ n ≥ J, ∀ t ξ, Far n ξ → 2 * ((J : ℝ) ^ 2)⁻¹ ≤ ‖B.box F ι t n ξ‖ ^ 2 := by
  obtain ⟨ε, hε, h⟩ := energy M S F hι
  filter_upwards [h, hε 2, eventually_bounded L S, (eventually_degree_windowLoads hι.1).far, eventually_ge_atTop 48]
    with J h small size one hJ B f hκ n hn t ξ far
  have J0 : J ≠ 0 := by omega
  have half := (B.avg_thin F ι t J ξ .plain).le_pair (C := 2⁻¹) (R.neutral_q (ones (B.digits J))) <| .of_forall fun ω => by
    simpa [B.mark_eq _ _ J0, Style.plain, Style.ofShift] using M.half_le_mark (B.variesOn (F ω) 0 J0) (.digits (B.digits J))
      (fun _ _ e => B.dependsOn_arg J _ _ (restrict_eq_iff_eqOn.1 e)) fun _ _ e => B.dependsOn_u J (restrict_eq_iff_eqOn.1 e)
  grw [one ξ (far.of_le hn), one_mul, pair_le, R.norm_ones] at half
  have card : ((B.digits J).card : ℝ) ≤ J ^ 2 / 12 := by
    have : (B.digits J).card ≤ B.κ + S.rank B.N * J := (Finset.card_union_le ..).trans (by simp)
    rw [le_div_iff₀ (by simp)]; norm_cast; nlinarith [(size _ f).1]
  have : 3 * ((J : ℝ) ^ 2)⁻¹ ≤ ‖B.box F ι t J ξ‖ ^ 2 := by
    have := pow_le_pow_left₀ (by simp) half 2
    grw [mul_pow, sq_sqrt (by positivity), card] at this
    rw [mul_inv_le_iff₀ (by positivity), Box.box, Box.thin]; linarith
  linarith [neg_le_of_abs_le (h B f n hn t ξ .plain far), le_of_abs_le small]

theorem far_ramps (B : Box M S) {c : ℝ} (hc : 0 < c) : ∃ h > 0, ∀ᶠ n in atTop, ∀ t ξ P, Far n ξ → Far n P →
    ∫ ω, rampDist ω.2 (D.thick h (ξ - t) ω) (B.box F ι t n ξ) (B.upper F ι t n ξ ω 1) ∂window D 1 P ≤ c := by
  obtain ⟨C, first⟩ := GaloisMarks.ramps (F := F) (ok := S.Good) hι (Moderate.index.pow 10) 1
  obtain ⟨ε, hε, low⟩ := lower M S F hι
  obtain ⟨δ, hδ, flat⟩ := midMean_flat R S F hι (Moderate.index.pow C)
  obtain ⟨μ, hμ, mix⟩ := tiny_mix M S
  obtain ⟨s, hs, sq⟩ := exists_tiny_sq (hδ.max hμ)
  obtain ⟨η, hη, sum⟩ := Tiny.levels (f := fun j => 2 * s j + 2 * (3 * s j + 2 * |ε j|)) (by (repeat' with_reducible first | assumption | exact Tiny.zero | apply Tiny.add | apply Tiny.sub | apply Tiny.max | apply Tiny.sqrt | apply Tiny.abs | apply Tiny.neg | refine Tiny.rpow ?_ (by with_unfolding_all positivity) | refine Tiny.pow ?_ (by with_unfolding_all positivity) | (refine Tiny.mul_left ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.mul_right ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.div ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done)))
  obtain ⟨j, first, sum, H, bounded, good, f, small, j1, hj⟩ := (first.and <| sum.and <|
    (eventually_forall_ge_atTop.2 (low.and <| flat.and <| mix.and <| sq.and (eventually_window D))).and <| (Box.eventually_bounded M S).and <|
    (eventually_good S).and <| B.eventually_fits.and <| (hη.eventually_le (half_pos hc)).and <| (eventually_ge_atTop 1).and (eventually_cast_ge (c / 4)⁻¹)).exists
  refine ⟨((j : ℝ) ^ C)⁻¹, by positivity, (eventually_ge_atTop j).mono fun n hn t ξ P hξ hP => ?_⟩
  set a := D.thick ((j : ℝ) ^ C)⁻¹ (ξ - t)
  let W (l) := ∫ ω, rampDist ω.2 (a ω) (B.box F ι t l ξ) (B.upper F ι t l ξ ω 1) ∂window D 1 P
  have I (l) : Integrable (fun ω => rampDist ω.2 (a ω) (B.box F ι t l ξ) (B.upper F ι t l ξ ω 1)) (window D 1 P) := by
    simpa using integrable_rampDist₂ F (B.marking l) ι t _ ξ P
  have start : W j ≤ 2 * (c / 4) := by
    refine (integral_window_le (I j) fun p m => ?_).trans (mul_le_mul_of_nonneg_right ((H j le_rfl).2.2.2.2 P (hP.of_le hn)).2 (by positivity))
    refine withError_mono (first _ (bounded B f j (by omega)) t p (let g := good p ((hP.of_le hn).mono (mem_primesIn.1 m).1); ⟨g.inertia_le _ _, g⟩) ξ (hξ.of_le hn))
      (by rw [pow_one]; exact inv_le_of_inv_le₀ (by positivity) hj) ?_
    filter_upwards [ae_thick_pos D p] with v o η h
    simpa using h 1 _ (o _ _ (by positivity)) le_rfl
  suffices W n ≤ W j + η j by linarith
  refine sum n hn (fun l x => W n ≤ W l + x) (by simp) fun l jl m lm ml mn x y ih le => ?_
  obtain ⟨low, flat, mix, ⟨s0, sq⟩, mass⟩ := H l jl
  replace hξ := hξ.of_le (lm.trans mn); replace hP := hP.of_le (lm.trans mn)
  replace low (ξ g k) := (low B (f.mono jl) m ⟨lm, ml⟩ t ξ .plain g k).trans (le_abs_self _)
  replace mix := (mix _ (f.mono jl) m ⟨lm, ml⟩).trans (le_of_max_le_right sq)
  have big : (j : ℝ) ^ C ≤ l ^ C := by gcongr
  have one : 1 ≤ (j : ℝ) ^ C := one_le_pow₀ (mod_cast j1)
  replace flat := (flat _ (f.mono jl) m ⟨lm, ml⟩ t ξ P ((j : ℝ) ^ C)⁻¹ ⟨by positivity, (inv_le_one_of_one_le₀ one).trans (one.trans big)⟩
    (by simpa) hξ hP).trans (le_of_max_le_left sq)
  have J := (integrable_mid F (wide R S B.N m) ι t ((j : ℝ) ^ C)⁻¹ ξ P (lowWide R S B.N l m)).const_mul (2 * (s l)⁻¹)
  have e : (s l)⁻¹ * s l ^ 2 = s l := by field_simp
  have := integral_mono_ae (I m) (((I l).fun_add J).fun_add (integrable_const (3 * s l + 2 * |ε l|))) ?_
  · rw [integral_add ((I l).fun_add J) (integrable_const _), integral_add (I l) J, integral_const_mul, integral_const, smul_eq_mul] at this
    rw [Marking.midMean] at flat
    grw [flat, (mass P hP).2] at this
    linarith
  rw [Marks.window_eq_loads]
  refine ae_loads.2 fun p _ => ?_
  filter_upwards [midRampPairing_le_wide B F ι t (by omega) lm p] with v wide
  have sq := sq_rampDist_sub_le v (a (p, v)) (B.pair_thin_low F ι t ξ .plain 1 (by omega) lm)
    (B.pair_thin_low F ι t (ξ + log p) .plain (F (p, v)) (by omega) lm)
  grw [wide, mix, show (8 : ℝ) = 4 * 2 by norm_num, mul_assoc] at sq
  replace sq := (le_sqrt_of_sq_le sq).trans (sqrt_le_affine (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans sq) (by simp)) s0)
  have down := le_of_abs_le (abs_rampDist_low F B v (a (p, v)) (low ξ 1 hξ) (low (ξ + log p) (F (p, v)) (hξ.mono (by simp [log_natCast_nonneg]))))
  simp only [wideBox, map_one, one_smul, Box.upper, Marking.upper, Box.box, pow_one, Nat.cast_one, one_mul] at sq down ⊢
  linarith

theorem crossing (B : Box M S) (ε) (hε : ε > 0) : ∃ h > 0, ∀ᶠ n in atTop, ∀ (t ξ) (p : Nat.Primes), S.Good p → Far n ξ → WithError D p ε fun v η =>
    ∀ k, flagDist v (D.thick h (ξ - t) (p, v)) (B.box F ι t n ξ) (B.upper F ι t n ξ (p, v) k) ≤ η := by
  obtain ⟨h, h0, H⟩ := far_ramps M S F hι B (c := ε / 10) (by positivity)
  refine ⟨ε / 80 * h, by positivity, ?_⟩
  have big (c : ℝ) : ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ) ^ 10 := ((tendsto_pow_atTop (by simp)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c
  filter_upwards [H, GaloisMarks.crossing (F := F) (ok := S.Good) hι (Moderate.index.pow 10), Box.eventually_bounded M S, B.eventually_fits, eventually_window D,
    big (ε / 80 * h), big (ε / 80 * h)⁻¹, big (ε / 5)⁻¹] with n H cross bounded f mass a b c t ξ p g far
  refine withError_mono (cross _ (bounded B f n (by omega)) t _ _ (by positivity) a b (by positivity) c (fun ξ far => ?_) p ⟨g.inertia_le _ _, g⟩ ξ far)
    (by linarith) (by simp)
  refine ((eventually_ge_atTop (log n ^ 4)).mono fun P hP => ?_).frequently
  have I := integrable_rampDist₂ F (B.marking n) ι t h ξ P
  refine (em _).elim (fun i => ?_) fun i => (integral_undef i).trans_le (by positivity)
  refine (integral_mono_ae i ((integrable_const (ε / 20)).fun_add I) ?_).trans ?_
  · rw [Marks.window_eq_loads]
    refine ae_loads.2 fun p _ => ?_
    filter_upwards [ae_liesOver D p, ae_thick_pos D p] with v o pos
    refine (reduced_le_rampDist₁ o.regular _ _ (pos h (ξ - t) h0) (pos _ _ (by positivity))).trans (add_le_add ?_ (rampDist₁_le ..))
    rw [div_le_iff₀ (pos _ _ h0)]; unfold PrimeDivisors.thick; linarith
  · rw [integral_add (integrable_const _) I, integral_const, smul_eq_mul]
    simp only [Box.avg_marking, Box.upper_marking]
    grw [H t ξ P far hP, (mass P hP).2]; linarith

theorem exists_rampDist_box_upper_le (B : Box M S) (ε) (hε : ε > 0) : ∃ h > 0, ∀ᶠ n in atTop, ∀ (t ξ) (p : Nat.Primes), S.Good p → Far n ξ → WithError D p ε fun v η =>
    ∀ k, ∀ a > 0, a ≤ D.thick h (ξ - t) (p, v) → rampDist v a (B.box F ι t n ξ) (B.upper F ι t n ξ (p, v) k) ≤ η := by
  obtain ⟨b, b0, hb⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (((tendsto_pow_atTop two_ne_zero).atTop_mul_const (r := (ε / 4) ^ 2) (by positivity)).eventually_ge_atTop gauss4)).exists
  have tail {y : L.SubspaceFlag} (h : y.MomentLE gauss4) : √(y.sqTail (b ^ 2)) ≤ ε / 4 :=
    (sqrt_le_left (by positivity)).2 (sqTail_le (momentLE_mono h hb) (by positivity) (by positivity))
  obtain ⟨h, h0, H⟩ := crossing M S F hι B ((ε / 4) ^ 2 / b) (by positivity)
  refine ⟨h / (4 * b), by positivity, H.mono fun n H t ξ p g far => ?_⟩
  refine withError_affine (H t ξ p g far) ((ε / 4)⁻¹ * b) (3 * (ε / 4)) (by positivity) (le_of_eq (by field_simp; norm_num)) ?_
  filter_upwards [ae_liesOver D p, ae_thick_pos D p] with v o pos η near k a a0 le
  have η0 := (flagDist_nonneg ..).trans (near 0)
  refine (rampDist_le_reduced o.regular (b := D.thick h (ξ - t) (p, v)) _ _ a0 b0 (by grw [le]; unfold PrimeDivisors.thick; field_simp; rfl)).trans ?_
  grw [tail (B.momentLE_thin ..), tail (by simpa [MomentLE] using B.momentLE_thin F ι t n _ .plain), ← flagDist, near, mul_assoc,
    sqrt_le_affine (s := ε / 4) (by positivity) (by positivity)]
  linarith

end GaussianFoundations.Motives.Boxes
end
end

-- SlidingFunctions/Box/Crossing.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window)
variable {L : Lin} [World L] {ℓ N n : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  (T : Tower D Z) (c : Lead R) {M : Coefs ℓ} (B : Frame M) {ε : ℝ}

namespace Box

theorem eventually_good (M : Coefs ℓ) : ∀ᶠ p : Nat.Primes in cofinite, M.Good p :=
  eventually_primes_iff.2 (M.unramified.mp ((eventually_ne_atTop ℓ).mono fun _ n u p => ⟨p, n, u p⟩))

theorem eventually_log_pow (k : ℕ) {a : ℝ} (p : 0 < a) (C : ℝ) : ∀ᶠ n : ℕ in atTop, C * log n ^ k ≤ n ^ a :=
  (tendsto_natCast_atTop_atTop.eventually ((isLittleO_log_rpow_rpow_atTop k p).const_mul_left C).eventuallyLE).mono fun n h =>
    le_of_abs_le (by rwa [norm_of_nonneg (rpow_nonneg n.cast_nonneg a), rpow_natCast] at h)

theorem high_far : ∀ᶠ n in atTop, ∀ ξ, High n ξ → log n ^ 3 ≤ ξ :=
  (eventually_log_pow 3 (a := 1 / 4) (by simp) 1).mono fun _ h _ => le_trans (by rwa [one_mul] at h)

theorem eventually_high {Q : ℝ → Prop} (h : ∀ᶠ ξ in atTop, Q ξ) : ∀ᶠ n in atTop, ∀ ξ, High n ξ → Q ξ :=
  ((tendsto_rpow_atTop (y := 1 / 4) (by simp)).comp tendsto_natCast_atTop_atTop).eventually_forall_ge_atTop h

theorem far_cube : ∀ᶠ n : ℕ in atTop, log (n ^ 3 : ℕ) ^ 2 ≤ log n ^ 3 :=
  (eventually_log_ge 9).mono fun n h => by simp only [Nat.cast_pow, log_pow, Nat.cast_ofNat]; nlinarith [sq_nonneg (log n)]

theorem cube {Q : ℕ → Prop} (h : ∀ᶠ j in atTop, Q j) : ∀ᶠ n in atTop, Q (n ^ 3) := (tendsto_pow_atTop (by simp)).eventually h

abbrev gap (m : Z → L.SubspaceFlag) (h t : ℝ) (k : ℕ) (z : Z) (ω : PrimePlace L) : ℝ :=
  rampDist ω.2 (D.thick h (Z.pos z - t) ω) (T.avg m t z) (T.avg m t (z * T.θ ω ^ k))

theorem mean_gap_nonneg (m h t k z p) : 0 ≤ ∫ v, gap T m h t k z (p, v) ∂placesOver D p := integral_nonneg fun _ => rampDist_nonneg ..

variable [Averaging L]

theorem bdd_slice {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {F : α × (β × γ) → ℝ}
    (b : BddReal F) (p : β) : BddReal fun x : α × γ => F (x.1, p, x.2) :=
  b.comp (g := fun x : α × γ => (x.1, p, x.2)) (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))

theorem bdd_at_left {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {F : α × β → ℝ}
    (b : BddReal F) (p : α) : BddReal fun x : β => F (p,x) :=
  b.comp (g := fun x : β => (p,x)) measurable_prodMk_left

theorem bdd_gap {m : Z → L.SubspaceFlag} (a : Marked m) (h t : ℝ) (k : ℕ) :
    BddReal fun x : Z × PrimePlace L => gap T m h t k x.1 x.2 :=
  (T.bddFlags_avg a (measurable_const (a := t)) measurable_fst).rampDist
    (T.bddFlags_avg a (measurable_const (a := t)) (measurable_fst.mul ((T.measurable_θ.comp measurable_snd).pow_const k)))
    (measurable_snd.comp measurable_snd)
    (measurable_thick_comp (D := D) (measurable_const (a := h)) ((Z.measurable_pos.comp measurable_fst).sub_const t) measurable_snd)

theorem bdd_gap_at {m : Z → L.SubspaceFlag} (a : Marked m) (h t : ℝ) (k : ℕ) (p : Nat.Primes) :
    BddReal fun x : Z × L.Place => gap T m h t k x.1 (p, x.2) :=
  bdd_slice (bdd_gap T a h t k) p

theorem bdd_flag_gap {m : Z → L.SubspaceFlag} (a : Marked m) (h t : ℝ) (k : ℕ) :
    BddReal fun x : Z × PrimePlace L => flagDist x.2.2 (D.thick h (Z.pos x.1 - t) x.2) (T.avg m t x.1)
      (T.avg m t (x.1 * T.θ x.2 ^ k)) :=
  (T.bddFlags_avg a (measurable_const (a := t)) measurable_fst).flagDist
    (T.bddFlags_avg a (measurable_const (a := t)) (measurable_fst.mul ((T.measurable_θ.comp measurable_snd).pow_const k)))
    (measurable_snd.comp measurable_snd)
    (measurable_thick_comp (D := D) (measurable_const (a := h)) ((Z.measurable_pos.comp measurable_fst).sub_const t) measurable_snd)

set_option maxHeartbeats 1000000 in
theorem gap_le_mean : ∃ C > 0, ∀ N > 0, ∀ n, N + M.slack ≤ n → ∀ h > 0, ∀ t z p k, ∀ x ∈ Ioc 0 1,
    let f (z) := ∫ v, gap T (T.main c B N n 0) h t k z (p, v) ∂placesOver D p
    f z ≤ C * ((∫ z in unitBand Z (Z.pos z), f z) / x + x + exp (-Z.pos z / 4)) := by
  obtain ⟨C, C0, lip⟩ := T.lipschitz_box c B
  have i0 := index_pos M B.a
  refine ⟨(M.level B.a).index + 2 * C, by positivity, fun N N0 n l h h0 t z p k x ⟨x0, x1⟩ => ?_⟩
  intro f
  have m := T.marked_main c B N0 l .zero
  have b : BddReal f := BddReal.integral (f := fun z v => gap T (T.main c B N n 0) h t k z (p, v)) (bdd_gap_at T m h t k p)
  let S := {w | Z.pos w ∈ Ico (Z.pos z) (Z.pos z + x) ∧ (T.galois z)⁻¹ * T.galois w ∈ M.level B.a}
  have s : S ⊆ unitBand Z (Z.pos z) := fun w k => ⟨k.1.1, by linarith [k.1.2]⟩
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_of_le _ (Measure.restrict_mono s le_rfl)
  suffices ∀ w ∈ S, f z - 2 * C * (x + exp (-Z.pos z / 4)) ≤ f w by
    have := (mean_mono (μ := volume.restrict S) (ae_restrict_of_forall_mem ((Z.measurable_pos measurableSet_Ico).inter
      (isClopen_coset _ M _ _).2.measurableSet) this) (.const _) b).trans (setIntegral_mono_set b.integrable (.of_forall fun _ => mean_gap_nonneg ..) (.of_forall s))
    rw [setIntegral_const, volume_coset T.surjective _ _ _ measurableSet_Ico, volume_real_Ico_of_le (by linarith), add_sub_cancel_left, smul_eq_mul,
      ← le_div_iff₀' (by positivity), div_div_eq_mul_div, mul_div_right_comm] at this
    have n : 0 ≤ ∫ z in unitBand Z (Z.pos z), f z := integral_nonneg fun _ => mean_gap_nonneg ..
    linarith [show 0 ≤ C * ((∫ z in unitBand Z (Z.pos z), f z) / x) by positivity, show 0 ≤ (M.level B.a).index * (x + exp (-Z.pos z / 4)) by positivity]
  rintro w ⟨⟨a, a'⟩, g⟩
  obtain ⟨r, u, o, rfl⟩ : ∃ r u, Z.pos u = 0 ∧ u * (Z.real r * z) = w :=
    ⟨Z.pos (w * z⁻¹), Z.phase (w * z⁻¹), Z.pos_phase _, by rw [← mul_assoc, ← Z.real_comm, Z.real_mul_phase, inv_mul_cancel_right]⟩
  replace g : T.galois u ∈ M.level B.a := by simpa [map_real] using (M.normal_level _).mem_comm g
  have e : Z.pos (u * (Z.real r * z)) = r + Z.pos z := by simp [Z.pos_mul, o]
  have near (w) (k : Z.pos z ≤ Z.pos w) : d2 (T.box c B N n 0 t w) (T.box c B N n 0 t (Z.real r * w)) ≤ C * (x + exp (-Z.pos z / 4)) := by
    rw [Z.real_comm]; refine (lip N N0 n l t w r (by linarith)).trans ?_; gcongr; linarith
  have v (u' : Z) : BddReal fun v => gap T (T.main c B N n 0) h t k u' (p, v) :=
    bdd_at_left (bdd_gap_at T m h t k p) u'
  unfold f
  refine le_trans (by rw [mean_sub (v z) (.const _), integral_const, probReal_univ, one_smul]) (mean_mono (f := fun v => gap T (T.main c B N n 0) h t k z (p, v) - 2 * C * (x + exp (-Z.pos z / 4)))
    ((ae_ord_pos D p).mono fun v v0 => ?_) ((v z).sub (.const _)) (v (u * (Z.real r * z))))
  have := Integers.log_prime_pos p
  refine le_trans ?_ (rampDist_mono v _ _ (thick_pos (ω := (p, v)) v0 h0 (Z.pos z - t)) (by unfold PrimeDivisors.thick; gcongr))
  simp only [gap, mul_assoc, T.box_zero_mul c B N0 l o g, rampDist_aut]
  grw [rampDist_triangle _ _ _ (T.box c B N n 0 t (Z.real r * z)), rampDist_le_l2Dist, near z le_rfl,
    rampDist_triangle _ _ _ (T.box c B N n 0 t (Z.real r * (z * T.θ (p, v) ^ k))), rampDist_le_l2Dist _ _ _ (T.box c B N n 0 t (z * _)), d2_comm,
    near _ (by simp [Z.pos_mul, T.pos_θ]; positivity)]
  linarith

variable [Values T]

set_option maxHeartbeats 1500000 in
theorem crossing_ramps (K : ℝ) (e : 0 < ε) : ∃ Λ > 0, ∃ η > 0, ∀ h > 0, ∀ᶠ j : ℕ in atTop, ∀ H m, T.Fine j H m → ∀ t, (∀ z, (T.avg m t z).MomentLE K) →
    ∀ ξ ≥ log j ^ 2, (∀ᶠ P in atTop, ∀ z, ξ ≤ Z.pos z → ∫ ω, gap T m (Λ * h) t 1 z ω ∂window D 1 P ≤ η) →
      ∀ p : Nat.Primes, inertia p ≤ H → ∀ k, ∫ z in unitBand Z ξ, ∫ v, gap T m h t k z (p, v) ∂placesOver D p ≤ ε := by
  obtain ⟨b, b0, tail⟩ := ((eventually_gt_atTop (0 : ℝ)).and (((tendsto_pow_atTop two_ne_zero).atTop_mul_const (r := (ε / 4) ^ 2) (by positivity)).eventually_ge_atTop K)).exists
  obtain ⟨d, d0, small⟩ := exists_pos_mul_lt (show 0 < ε / 4 by positivity) (4 * b / ε * 100)
  refine ⟨128 * b / d, by positivity, d / 2, by positivity, fun h h0 => ?_⟩
  filter_upwards [Values.crossing (T := T), eventually_cast_ge (4 * b * h), (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const (show 0 < min d (4 * b * h) by positivity)]
    with j cross j1 j2 H m f t mom ξ far defect p g k
  have := f.1.marked
  rw [le_min_iff] at j2
  replace cross := cross H m f t _ ⟨j2.2, j1⟩ d j2.1 ξ far fun ξ' l => defect.frequently.mono fun P defect => by
    have af := bdd_flag_gap T f.1.marked (4 * (4 * b * h)) t 1
    simp only [pow_one] at af
    have ab : BddReal fun z => ∫ ω, flagDist ω.2 (D.thick (4 * (4 * b * h)) (Z.pos z - t) ω) (T.avg m t z)
        (T.avg m t (z * T.θ ω)) ∂window D 1 P :=
      BddReal.integral (f := fun z ω => flagDist ω.2 (D.thick (4 * (4 * b * h)) (Z.pos z - t) ω) (T.avg m t z) (T.avg m t (z * T.θ ω))) af
    refine mean_le (fun _ => d) (ae_restrict_of_forall_mem (band_measurableSet ..) fun z k => ?_) (by (simp (disch := fun_prop) only [Box.mean_add, Box.mean_sub, integral_const_mul, integral_mul_const, integral_div, integral_const, probReal_univ, smul_eq_mul, one_mul]); rfl) ab (.const _)
    have bk : BddReal (gap T m (128 * b / d * h) t 1 z) :=
      bdd_at_left (bdd_gap T f.1.marked (128 * b / d * h) t 1) z
    refine mean_le (fun ω => d / 8 + gap T m (128 * b / d * h) t 1 z ω) (window_ae fun p => (ae_liesOver D p).mono fun v o => ?_) ?_
      (bdd_at_left af z) ((BddReal.const (d / 8)).add bk)
    · have := Integers.log_prime_pos p; have := o.pos
      refine (reduced_le_rampDist₁ o.regular _ _ (thick_pos (ω := (p, v)) (a := 128 * b / d * h) this (by positivity) (Z.pos z - t))
        (thick_pos this (by positivity) _)).trans (add_le_add ?_ (by rw [gap, pow_one]; exact rampDist₁_le ..))
      simp only [PrimeDivisors.thick]; field_simp; norm_num
    · rw [mean_add (.const _) bk, integral_const, smul_eq_mul]; grw [mass_le, defect z (l.le.trans k.1)]; linarith
  let R (z) (v) := flagDist v (D.thick (4 * b * h) (Z.pos z - t) (p, v)) (T.avg m t z) (T.avg m t (z * T.θ (p, v) ^ k))
  have bu : BddReal fun x : Z × L.Place => R x.1 x.2 :=
    bdd_slice (bdd_flag_gap T f.1.marked (4 * b * h) t k) p
  have bu' := (BddReal.const (3 / 4 * ε)).add ((BddReal.const (4 * b / ε)).mul bu)
  have bv := bdd_gap_at T f.1.marked h t k p
  refine mean_le (fun z => ∫ v, 3 / 4 * ε + 4 * b / ε * flagDist v (D.thick (4 * b * h) (Z.pos z - t) (p, v)) (T.avg m t z)
    (T.avg m t (z * T.θ (p, v) ^ k)) ∂placesOver D p) (.of_forall fun z => mean_mono ((ae_liesOver D p).mono fun v o => ?_)
        (bdd_at_left bv z) (bdd_at_left bu' z)) ?_
    (BddReal.integral (f := fun z v => gap T m h t k z (p, v)) bv)
    (BddReal.integral (f := fun z v => 3 / 4 * ε + 4 * b / ε * R z v) bu')
  · have tail (z) : √((T.avg m t z).sqTail (b ^ 2)) ≤ ε / 4 :=
      sqrt_le_iff.2 ⟨by positivity, Boxes.sqTail_le ((mom z).trans (by gcongr)) (by positivity) (by positivity)⟩
    have root (x) (p : 0 ≤ x) : √(4 * b * x) ≤ ε / 4 + 4 * b / ε * x := sqrt_le_iff.2 ⟨by positivity, le_trans (by field_simp; rfl) (four_mul_le_sq_add ..)⟩
    refine (rampDist_le_reduced o.regular _ _ (b := D.thick (4 * b * h) (Z.pos z - t) (p, v)) (thick_pos o.pos h0 _) b0 (by simp only [PrimeDivisors.thick, mul_assoc]; rfl)).trans ?_
    grw [tail, tail, ← flagDist, root _ (flagDist_nonneg ..)]; linarith
  · have eq (z) : (∫ v, 3 / 4 * ε + 4 * b / ε * R z v ∂placesOver D p) =
        3 / 4 * ε + 4 * b / ε * ∫ v, R z v ∂placesOver D p := by
      have zc : BddReal (R z) := bdd_at_left bu z
      rw [mean_add (.const _) ((BddReal.const _).mul zc), integral_const, probReal_univ, one_smul, integral_const_mul]
    have zc : BddReal fun z => ∫ v, R z v ∂placesOver D p := BddReal.integral (f := R) bu
    change (∫ z in unitBand Z ξ, ∫ v, 3 / 4 * ε + 4 * b / ε * R z v ∂placesOver D p) ≤ ε
    simp only [eq]
    rw [mean_add (.const _) ((BddReal.const _).mul zc), integral_const, probReal_univ, one_smul, integral_const_mul]
    dsimp only [R]
    grw [cross p g k]; linarith

theorem crossing_box (e : 0 < ε) : ∃ Λ > 0, ∃ η > 0, ∀ h > 0, ∀ᶠ n in atTop, ∀ N > 0, 10 * N ≤ n → ∀ t,
    (∀ z P, High n (Z.pos z) → High n P → ∫ ω, gap T (T.main c B N n 0) (Λ * h) t 1 z ω ∂window D 1 P ≤ η) →
      ∀ z, High n (Z.pos z) → ∀ p : Nat.Primes, M.Good p → ∀ k, ∫ v, gap T (T.main c B N n 0) h t k z (p, v) ∂placesOver D p ≤ ε := by
  obtain ⟨C, C0, point⟩ := gap_le_mean T c B
  obtain ⟨x, x0, small⟩ := exists_between (show 0 < min 1 (ε / C / 3) by positivity)
  obtain ⟨Λ, Λ0, η, η0, cross⟩ := crossing_ramps T ((8 * B.top) ^ 4 * gauss4) (mul_pos x0 x0)
  refine ⟨Λ, Λ0, η, η0, fun h h0 => ?_⟩
  filter_upwards [cube (cross h h0), T.fine_main c B, M.eventually_slack, high_far, far_cube, eventually_high (eventually_ge_atTop (-4 * log x))]
    with n cross fine l far cube tiny N N0 ten t defect z high p g k
  rw [lt_min_iff] at small
  refine (point N N0 n (l N ten) h h0 t z p k x ⟨x0, small.1.le⟩).trans ?_
  grw [cross _ _ (fine N N0 ten 0 .zero (isPlain_zero n) _ le_rfl) t (T.momentLE_box c B N0 (l N ten) .zero t) _ (cube.trans (far _ high))
    ((eventually_ge_atTop _).mono fun P k w l => defect w P (le_trans high l) k) p (g.inertia_le_level n) k,
    (le_log_iff_exp_le x0).1 (show -Z.pos z / 4 ≤ _ by linarith [tiny _ high]), mul_self_div_self, ← le_div_iff₀' C0]
  linarith

omit [Values T] in
theorem climb [Ladder T c M] (C : ℕ) (e : 0 < ε) : ∀ᶠ j : ℕ in atTop, ∀ N > 0, 10 * N ≤ j → ∀ h ∈ Icc ((j : ℝ) ^ C)⁻¹ (j ^ C), ∀ t,
    (∀ z, High j (Z.pos z) → ∀ p : Nat.Primes, M.Good p → ∫ v, gap T (T.main c B N j 0) h t 1 z (p, v) ∂placesOver D p ≤ ε / 5) →
      ∀ n ≥ j, ∀ z P, High n (Z.pos z) → High n P → ∫ ω, gap T (T.main c B N n 0) h t 1 z ω ∂window D 1 P ≤ ε := by
  obtain ⟨η, tiny, ladder⟩ := Ladder.window (T := T) (c := c) (M := M) B.top C
  filter_upwards [ladder, tiny.eventually_le (show 0 < ε / 5 by positivity), M.eventually_slack,
    eventually_high (Integers.eventually_primesIn (eventually_good M) 1)] with j ladder tiny l good N N0 ten h m t k n o z P a b
  have := T.marked_main c B N0 (l N ten) .zero
  have := T.marked_main c B N0 ((l N ten).trans o) .zero
  have down {ξ} : High n ξ → High j ξ := le_trans (by gcongr)
  have bj := (bdd_gap T (T.marked_main c B N0 (l N ten) .zero) h t 1).comp (measurable_prodMk_left (x := z))
  have bn := (bdd_gap T (T.marked_main c B N0 ((l N ten).trans o) .zero) h t 1).comp (measurable_prodMk_left (x := z))
  have x := window_le (f := gap T (T.main c B N j 0) h t 1 z) bj fun p m => k z (down a) p (good P (down b) p m)
  have y := ladder N N0 ten n o _ _ (B.fits_style T.galois (by omega)) (B.fits_style T.galois (by omega)) h m t z P a b
  grw [mass_le] at x
  simp only [Tower.narrow, T.marks_style, gap, pow_one] at x y ⊢
  replace y := le_of_abs_le (abs_integral_le_integral_abs.trans y)
  simp only [gap, pow_one] at bj bn
  rw [mean_sub bn bj] at y; linarith

end Box

namespace Tower
open Box
variable [Averaging L] [Values T]

theorem thin_box (A : ℕ) : ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ N > 0, 10 * N ≤ n → ∀ t z, log n ^ 3 ≤ Z.pos z → ∀ p : Nat.Primes, M.Good p → ∀ k : ℕ,
    ∫ v, rampDist v (D.thick ((n : ℝ) ^ C)⁻¹ (Z.pos z - t) (p, v)) (T.box c B N n 0 t z) (T.box c B N n 0 t (z * T.θ (p, v) ^ k)) ∂placesOver D p ≤
      ((n : ℝ) ^ A)⁻¹ := by
  obtain ⟨K, K0, point⟩ := gap_le_mean T c B
  obtain ⟨C, thin⟩ := Values.thin (T := T) (A + 1)
  use 3 * C
  filter_upwards [cube thin, T.fine_main c B, M.eventually_slack, far_cube, eventually_cast_ge (3 * K + 1), eventually_log_ge (4 * (A + 1))]
    with n thin fine l cube big log N N0 ten t z far p g k
  have n1 : (1 : ℝ) ≤ n := by linarith
  have := thin _ _ (fine N N0 ten 0 .zero (isPlain_zero n) _ le_rfl) t _ (cube.trans far) p (g.inertia_le_level n) k
  simp only [Nat.cast_pow, ← pow_mul] at this
  refine (point N N0 n (l N ten) _ (by positivity) t z p k ((n : ℝ) ^ (A + 1))⁻¹ ⟨by positivity, by bound⟩).trans ?_
  have e : exp (-Z.pos z / 4) ≤ ((n : ℝ) ^ (A + 1))⁻¹ := by
    have : 1 ≤ Real.log n := by linarith [A.cast_nonneg (α := ℝ)]
    rw [← le_log_iff_exp_le (by positivity), log_inv, log_pow]; push_cast; nlinarith [pow_le_pow_right₀ this (show 2 ≤ 3 by simp)]
  dsimp only [gap]
  grw [this, e, ← pow_le_pow_right₀ n1 (show A + 1 + (A + 1) ≤ 3 * (A + 1) by omega)]
  simp only [pow_add, pow_one]; field_simp; linarith

theorem fixed_box [Ladder T c M] (N0 : 0 < N) (e : 0 < ε) : ∃ h > 0, ∀ᶠ n in atTop, ∀ t z, High n (Z.pos z) → ∀ p : Nat.Primes, M.Good p → ∀ k : ℕ,
    ∫ v, rampDist v (D.thick h (Z.pos z - t) (p, v)) (T.box c B N n 0 t z) (T.box c B N n 0 t (z * T.θ (p, v) ^ k)) ∂placesOver D p ≤ ε := by
  obtain ⟨Λ, Λ0, η, η0, cross⟩ := crossing_box T c B e
  obtain ⟨C, thin⟩ := T.thin_box c B 1
  obtain ⟨j, thin, climb, far, ten, small⟩ := (thin.and <| (climb T c B C η0).and <| high_far.and <| (eventually_ge_atTop (10 * N)).and <|
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const (show 0 < η / 5 by positivity)).exists
  have j1 : (1 : ℝ) ≤ j ^ C := one_le_pow₀ (by norm_cast; omega)
  have h0 : 0 < ((j : ℝ) ^ C)⁻¹ / Λ := by positivity
  refine ⟨_, h0, (cross _ h0).mp ((eventually_ge_atTop j).mono fun n o cross t => cross N N0 (ten.trans o) t ?_)⟩
  rw [mul_div_cancel₀ _ Λ0.ne']
  exact climb N N0 ten _ ⟨le_rfl, (inv_le_one_of_one_le₀ j1).trans j1⟩ t (fun z h p g => (thin N N0 ten t z (far _ h) p g 1).trans (by rwa [pow_one])) n o

end GaussianFoundations.SlidingFunctions.Tower
end
end

-- SlidingFunctions/Curves/LawInCovers.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Curves
open Filter Topology MeasureTheory Set Metric Motives
open Integers (placesOver Acts)
variable {Z Z' : Flow}

instance : IsProbabilityMeasure (volume.restrict (unitBand Z 0)) := ⟨by simp [unitBand, Z.volume_preimage_pos]⟩

theorem conj_phase (g c : Z) : Z.phase g * c * (Z.phase g)⁻¹ = g * c * g⁻¹ := by
  rw [Z.phase_apply, Z.real_comm, mul_assoc g, Z.real_comm]; group

theorem isClosed_isConj (c : Z) : IsClosed {z | IsConj c z} := by
  convert (Z.isCompact_ker.image (f := fun u => u * c * u⁻¹) (by fun_prop)).isClosed using 1
  exact Subset.antisymm (fun z m => (isConj_iff.1 m).elim fun g e => ⟨_, Z.pos_phase g, (conj_phase g c).trans e⟩) (image_subset_iff.2 fun u _ => isConj_iff.2 ⟨u, rfl⟩)

def uniform (c : Z) : Measure Z := (volume.restrict (unitBand Z 0)).map fun g => g * c * g⁻¹

instance (c : Z) : IsProbabilityMeasure (uniform c) := ⟨by rw [uniform, Measure.map_apply (by fun_prop) .univ, preimage_univ, measure_univ]⟩

theorem map_uniform (q : Onto Z Z') (c : Z) : (uniform c).map q = uniform (q c) := by
  have m := q.measurePreserving.measurable
  rw [uniform, uniform, ← (q.measurePreserving.restrict_preimage (s := unitBand Z' 0) (Z'.measurable_pos measurableSet_Ico)).map_eq,
    Measure.map_map m (by fun_prop), Measure.map_map (by fun_prop) m]
  simp [Function.comp_def, unitBand, preimage, q.pos_hom]

theorem uniform_eq {c z : Z} (h : IsConj c z) : uniform c = uniform z := by
  obtain ⟨g, rfl⟩ := isConj_iff.1 h
  rw [← conj_phase, uniform, ← ((measurePreserving_mul_right volume (Z.phase g)).restrict_preimage (s := unitBand Z 0) (Z.measurable_pos measurableSet_Ico)).map_eq,
    Measure.map_map (by fun_prop) (by fun_prop)]
  simp [uniform, Function.comp_def, unitBand, preimage, mul_assoc]

theorem eq_uniform {μ : Measure Z} [IsProbabilityMeasure μ] {c : Z} (i : ∀ g, μ.map (g * · * g⁻¹) = μ) (h : ∀ᵐ z ∂μ, IsConj c z) : μ = uniform c := by
  ext U m
  have k : MeasurableSet {x : Z × Z | x.1 * x.2 * x.1⁻¹ ∈ U} := m.preimage (by fun_prop)
  calc μ U = ∫⁻ g in unitBand Z 0, μ.map (g * · * g⁻¹) U := by simp only [i, lintegral_const, measure_univ, mul_one]
    _ = (volume.restrict (unitBand Z 0)).prod μ _ := (lintegral_congr fun g => Measure.map_apply (by fun_prop) m).trans (Measure.prod_apply k).symm
    _ = ∫⁻ z, uniform z U ∂μ := (Measure.prod_apply_symm k).trans (lintegral_congr fun z => (Measure.map_apply (by fun_prop) m).symm)
    _ = _ := lintegral_eq_const (h.mono fun z h => by rw [uniform_eq h])

theorem eq_of_lie {μ ν : Measure Z} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : ∀ (Z' : Flow) (q : Onto Z Z'), Z'.Lie → μ.map q = ν.map q) : μ = ν :=
  GaloisCurveConstruction.measure_eq_of_le fun S c => ge_of_tendsto (tendsto_measure_thickening_of_isClosed ⟨1, one_pos, measure_ne_top ν _⟩ c) <|
    eventually_nhdsWithin_of_forall fun δ (d : 0 < δ) => by
      obtain ⟨Z', q, lie, k⟩ := Integers.exists_lie_hom (ball_mem_nhds (1 : Z) d)
      have m := (q.isProperMap.isClosedMap S c).measurableSet
      have e : μ.map q _ = ν.map q _ := (let hCongr1 := h Z' (.ofHom q) lie; congr(($hCongr1) (q '' S)))
      simp only [Measure.map_apply q.measurePreserving.measurable m] at e
      refine (measure_mono (subset_preimage_image q S)).trans (e.trans_le (measure_mono fun z ⟨y, i, e⟩ => mem_thickening_iff.2 ⟨y, i, ?_⟩))
      simpa [← dist_mul_left y (y⁻¹ * z)] using k (y⁻¹ * z) (by simp [e])

theorem isProbability_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β} (m : Measurable f) :
    IsProbabilityMeasure (μ.map f) := ⟨by rw [Measure.map_apply m .univ, preimage_univ, measure_univ]⟩

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {F : Frobenii D} {N : Galois.SubField L} {ρ : Acts Z N}

theorem exists_class (M : Motives.Tower F ρ) (p) [(M.inertia p).Normal] (cl : IsClosed (M.inertia p : Set Z)) : ∃ c, Z.pos c = Real.log p ∧
    ∀ U, MeasurableSet U → (∀ z ∈ U, ∀ u ∈ M.inertia p, z * u ∈ U) → placesOver D p {v | M.frob (p, v) ∈ U} = volume {g ∈ unitBand Z 0 | g * c * g⁻¹ ∈ U} := by
  have m : Measurable fun v => M.frob (p, v) := M.measurable_frob.comp measurable_prodMk_left
  have := isProbability_map (placesOver D p) m
  set μ := (placesOver D p).map fun v => M.frob (p, v)
  obtain ⟨c, s⟩ := Filter.nonempty_of_mem μ.support_mem_ae
  have mem {S : Set Z} (k : IsClosed S) (h : ∀ᵐ v ∂placesOver D p, M.frob (p, v) ∈ S) : c ∈ S :=
    Measure.support_subset_of_isClosed k ((mem_ae_map_iff m.aemeasurable k.measurableSet).2 h) s
  refine ⟨c, mem (isClosed_eq Z.continuous_pos continuous_const) (.of_forall fun _ => M.pos_frob _), fun U u inv => ?_⟩
  let π := Z.toQuotient _ cl (M.pos_inertia p)
  have k := π.measurePreserving.measurable
  have := isProbability_map μ k; have := isProbability_map (uniform c) k
  have e : μ.map π = (uniform c).map π := eq_of_lie fun Z' r lie => by
    let q := r.comp (.ofHom π)
    have j := q.measurePreserving.measurable
    have good := (M.good_iff q lie p).2 fun u m => (congrArg r (Flow.toQuotient_eq_one.2 m)).trans (map_one _)
    obtain ⟨g, h⟩ := (M.curve q lie).one_class p good
    have conj := (M.curve q lie).conj_frob p good
    simp only [M.frob_curve] at h conj
    have := isProbability_map μ j
    rw [Measure.map_map r.measurePreserving.measurable k, Measure.map_map r.measurePreserving.measurable k]
    refine (eq_uniform (μ := μ.map q) (fun g => ?_) ?_).trans
      ((uniform_eq (mem ((isClosed_isConj g).preimage q.hom.continuous) h)).trans (map_uniform q c).symm) <;> rw [Measure.map_map j m]
    exacts [(Measure.map_map (by fun_prop) (j.comp m)).trans (conj g), (ae_map_iff (j.comp m).aemeasurable (isClosed_isConj g).measurableSet).2 h]
  have sat : π ⁻¹' (π '' U) = U := (subset_preimage_image ..).antisymm' fun z ⟨y, i, e⟩ => by simpa using inv y i _ (Flow.toQuotient_eq.1 e)
  have w := (k.measurableSet_preimage_iff_of_surjective π.surjective).1 (sat.symm ▸ u)
  replace e := congr($e (π '' U))
  rw [Measure.map_apply k w, Measure.map_apply k w, sat, Measure.map_apply m u, uniform, Measure.map_apply (by fun_prop) u,
    Measure.restrict_apply (u.preimage (by fun_prop)), inter_comm] at e
  exact e

open scoped Matrix.Norms.Frobenius in
theorem eventually_good (M : Motives.Tower F ρ) {n : ℕ} (π : Z →ₜ* Matrix (Fin n) (Fin n) ℂ) : ∀ᶠ p in cofinite, ∀ u ∈ M.inertia p, π u = 1 := by
  obtain ⟨Z', q, _, lie, -, k, -⟩ := Onto.exists_lie ⟨π.toMonoidHom.toHomUnits, Units.continuous_iff.2 ⟨π.continuous, π.continuous.comp continuous_inv⟩⟩
    (Galois.noSmallSubgroups_of_injective (A := Matrix (Fin n) (Fin n) ℂ) (Units.coeHom _) Units.continuous_val Units.val_injective)
  exact (M.curve q lie).eventually_good.mono fun p g u m => congrArg Units.val ((k u).1 ((M.good_iff q lie p).1 g u m)).2

def tower (M : Motives.Tower F ρ) (normal : ∀ p, (M.inertia p).Normal) (closed : ∀ p, IsClosed (M.inertia p : Set Z))
    (isPart : ∀ p {U}, MeasurableSet U → IsPart D p {v | M.frob (p, v) ∈ U}) : Tower D Z := { M with
  θ := M.frob, measurable_θ := M.measurable_frob, pos_θ := M.pos_frob, isPart, normal, isClosed_inertia := closed, eventually_good := eventually_good M
  isFrobenius p := by filter_upwards [M.galois_frob p, F.isFrobenius p] with v e h using e ▸ h
  cls p := (exists_class M p (closed p)).choose
  pos_cls p := (exists_class M p (closed p)).choose_spec.1
  law p := (exists_class M p (closed p)).choose_spec.2 _ }

theorem ae_isConj (T : Tower D Z) (q : Onto Z Z') {p} (h : ∀ u ∈ T.inertia p, q u = 1) : ∀ᵐ v ∂placesOver D p, IsConj (q (T.cls p)) (q (T.θ (p, v))) :=
  (T.law p ((isClosed_isConj (q (T.cls p))).preimage q.hom.continuous).measurableSet.compl fun z m u i => by simpa [h u i] using m).trans <|
    measure_mono_null (fun g m => m.2 (isConj_iff.2 ⟨q g, by simp⟩)) measure_empty

end GaussianFoundations.SlidingFunctions.Curves
end
end

