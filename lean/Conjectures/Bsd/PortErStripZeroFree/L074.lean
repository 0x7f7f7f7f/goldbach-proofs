import Conjectures.Bsd.PortErStripZeroFree.L043
import Conjectures.Bsd.PortErStripZeroFree.L045
import Conjectures.Bsd.PortErStripZeroFree.L048
import Conjectures.Bsd.PortErStripZeroFree.L055
import Conjectures.Bsd.PortErStripZeroFree.L056

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- CurveSquare/Smoothing/SlopeAdditivityPrice.lean
section
noncomputable section
namespace GaussianFoundations.Rules
open Lin.Sub Sheaf Filter Topology
variable {L : Lin} [World L] [Sheaves L] {A N X Y Y' : L.Sub Unit} {F G G' I : L.Sheaf Unit} {b ε : ℝ}

omit [Sheaves L] in
theorem mem_closure_subbundles_on_compl {ι : Type} [Finite ι] {A : L.Sub ι} {S : Set Site} (c : S.Countable) (o : On Sᶜ A) : A ∈ closure {B | Bdl B ∧ On Sᶜ B} := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨B, hB, near⟩ := Degrees.dense.exists_dist_lt A hε
  obtain ⟨T, sub, cT, oA⟩ := On.exists_countable o
  obtain ⟨U, cU, dU, oB⟩ := exists_on_union T B
  obtain ⟨g, fix, dg⟩ := exists_copy cT cU c dU
  rw [← (perm g).dist_eq, On.fixed oA fix] at near
  exact ⟨_, ⟨(subbundle_perm_iff g).2 hB, On.mono (On.copy oB fix) (Set.union_subset sub dg.subset_compl_left)⟩, near⟩

theorem exists_induced (x : Bdl X) (n : Bdl N) (i : Sheaf.Apart I (sheaf X)) (i' : Sheaf.Apart I (sheaf N)) (r : 1 - ε ≤ rk (sat I))
    (h : height I ≤ |b| + ε) : ∃ G, sheaf (X ⊓ N) ≤ G ∧ G ≤ sheaf X ∧ G ≤ sheaf N ⊔ I ∧ rk X - ε ≤ rk (sat G) ∧
      ∀ w, -ht X - |b| * exc X N + w * rk X - ε * (1 + ht N + |w|) ≤ -height G + w * rk (sat G) := by
  have y := Bdl.inf x n
  have j : Sheaf.Apart I (sheaf (X ⊓ N)) := sheaf_inf x n ▸ i.inf_right i'
  have e : sheaf (X ⊓ N) ⊓ I • sheaf X = I • sheaf (X ⊓ N) := by rw [smul_sheaf i, smul_sheaf j, sheaf_inf x n]; order
  have h₁ := height_sup_add_inf (sheaf (X ⊓ N)) (I • sheaf X)
  have h₂ := rk_sup_add_inf (sat (sheaf (X ⊓ N))) (sat (I • sheaf X))
  rw [e, height_smul i, height_smul j] at h₁; rw [← Hom.map_sup, ← Hom.map_inf, e, rk_smul i, rk_smul j] at h₂
  simp only [sat_sheaf, height_sheaf, x, y] at h₁ h₂
  have l := smul_le_self I (sheaf X); have l' := pow_unit I ▸ smul_le_pow I (sheaf X); have s := sheaf_inf x n
  refine ⟨sheaf (X ⊓ N) ⊔ I • sheaf X, le_sup_left, by order, by order, ?_⟩
  generalize sheaf (X ⊓ N) ⊔ I • sheaf X = G at *
  have r₁ := sub_nonneg.2 (rk_le_one (sat I)); have e₀ := exc_nonneg X N; have e₁ := (excess_le_rk₂ X N).trans (rk_le_one X)
  have d : rk X - rk (sat G) = (1 - rk (sat I)) * exc X N := by rw [excess_eq_rank_sub_rank_inf₂]; linarith
  have d₁ : rk X - rk (sat G) ≤ ε := by nlinarith
  refine ⟨by linarith, fun w => ?_⟩
  have d₂ := mul_le_mul (le_abs_self w) d₁ (by nlinarith) (abs_nonneg w)
  have d₃ : (1 - rk (sat I)) * (ht (X ⊓ N) - ht X) ≤ ε * ht N := by nlinarith [ht_inf_le x n, ht_nonneg n]
  have d₄ : exc X N * height I ≤ |b| * exc X N + ε := by nlinarith
  rw [excess_eq_rank_sub_rank_inf₂] at d₄ ⊢; linarith

theorem H0_layer_le {S} (h : IsSubbundlePair Y' Y) (y' : On S Y') (y : On S Y) (f : Lies Sᶜ F) (v w : ℝ) :
    H0 (sheaf Y') (sheaf Y ⊓ F ⊔ sheaf Y') (v + w) ≤ h0 Y' Y v + (rk Y - rk Y') * H0 ⊥ F w := by
  have l := sheaf_mono h.2 h.3
  have a {Y : L.Sub Unit} (y : On S Y) := Lies.apart_compl (lies_sheaf y) f
  have k := H0_quotProduct_le (G' := ⊥) (lies_sheaf y') (lies_sheaf y) (Class.bot _) f (by simpa [h.1]) (by simp) v w
  rw [product_bot, sup_bot_eq, ← H0_reindex (.punitProd Unit) (product_mono_left (a y) l), ← smul_def, ← smul_def, sheaf_smul (a y), sheaf_smul (a y')] at k
  simp [h.1, h.2, H0_sheaf h] at k
  rw [H0_sup, inf_comm _ F, inf_assoc, inf_eq_right.2 l]; nlinarith [h0_nonneg h v, rk_le_one (sat F)]

theorem mul_exc_sat_le_H0_sub_add (h : G ≤ F) (h' : G' ≤ F) (v w : ℝ) :
    (w - v) * exc (sat G) (sat G') ≤ (H0 ⊥ F v - (-height G + v * rk (sat G))) + (H0 ⊥ F w - (-height G' + w * rk (sat G'))) := by
  have h₁ := le_H0 bot_le (inf_le_of_left_le (b := G') h) v; have h₂ := le_H0 bot_le (sup_le h h') w
  simp only [height_bot, Lax.map_bot, rk_bot, Hom.map_inf, Hom.map_sup, exc] at *
  linarith [height_sup_add_inf G G', congrArg (v * ·) (rk_sup_add_inf (sat G) (sat G'))]

variable [Places L]

theorem HasManyDisjointDivisors.prices {P : Class (Core.lin L)} (s : HasManyDisjointDivisors P) : SmoothingHypothesisPrice L := by
  intro Y' Y A X₀ h i' i l' l b v w
  obtain ⟨S, T, c, -, d, o, oA⟩ := (show Indep (Y'.prod Y) A by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))).exists_countable
  have y' : On S Y' := by simpa using (On S).map (f := .fst) o
  have y : On S Y := by simpa using (On S).map (f := .snd) o
  refine h0_le' h.1 l' fun X x l' l₀ => ?_
  grw [← excess_mono₃ l₀ le_rfl]; replace l := l₀.trans l
  have r₀ := sub_nonneg.2 (rk_mono h.3); have r₁ := (sub_le_self _ (rk_nonneg Y')).trans (rk_le_one Y)
  suffices k : ∀ A, Bdl A → On Sᶜ A → ht Y' - ht X + (v + w) * (rk X - rk Y') ≤ h0 Y' Y v + (rk Y - rk Y') * hp b A w + |b| * exc X (Y' ⊔ A) by
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt hη |b|
    obtain ⟨B, hB, near⟩ := Metric.mem_closure_iff.1 (mem_closure_subbundles_on_compl c (On.compl oA d)) ε hε
    have k := k B hB.1 hB.2
    rw [dist_eq_excess_add_excess] at near
    grw [hp_le_hp_add_mul_exc b _ A, excess_triangle₄ X (Y' ⊔ A), excess_sup_sup, excess_self₃] at k
    nlinarith [abs_nonneg b, mul_nonneg (abs_nonneg b) (exc_nonneg B A)]
  clear! A
  refine fun A a oA => le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt hη (2 + ht (Y' ⊔ A) + |v + w|)
  obtain ⟨I, -, r, hI, up⟩ := s.collect a b hε
  obtain ⟨U, cU, sub, oX, oN⟩ := Site.exists_large ((Site.eventually_subset c).and ((eventually_on X).and (eventually_on (Y' ⊔ A))))
  obtain ⟨V, cV, oI⟩ := exists_lies I
  obtain ⟨g, dg⟩ := Site.exists_disjoint cV cU
  replace oI := Lies.image oI g
  obtain ⟨G, g₁, g₂, g₃, -, low⟩ := exists_induced (b := b) (ε := ε) x (Bdl.sup h.1 a) (Lies.apart oI (lies_sheaf oX) dg.symm)
    (Lies.apart oI (lies_sheaf oN) dg.symm) (by simpa using r) (by simpa using hI)
  have i := On.indep_compl y' oA
  have e : sheaf (Y' ⊔ A) = sheaf Y' ⊔ sheaf A := by
    simpa [h.1, a] using (sheaf_sat_eq_iff (F := sheaf Y' ⊔ sheaf A)).2 (by simp [h.1, a, height_sheaf_sup, i.ht_sup, i.ht_inf]; linarith)
  have k := (le_H0 ((sheaf_mono (by have := h.1; (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (le_inf l' le_sup_left)).trans g₁) (by
    rw [inf_sup_assoc_of_le _ (sheaf_mono h.2 h.3)]; exact le_inf (g₂.trans (sheaf_mono h.2 l)) (by order)) _).trans
    (H0_layer_le h y' y (Class.sup _ (lies_sheaf oA) (Lies.compl oI (dg.mono_left sub))) v w)
  grw [up, height_sheaf h.1, sat_sheaf h.1] at k
  nlinarith [low (v + w)]

theorem HasManyDisjointDivisors.smoothing {P : Class L} (s : HasManyDisjointDivisors (images P)) (c : P.IsCopyClosedClass) (steps : P.HasSteps)
    (dense : ∀ ε > 0, ∃ B, (P B ∧ Bdl B) ∧ dist A B < ε) (b w : ℝ) : P (smoothing b A w) := by
  suffices k : ∀ A : L.Sub Unit, P A → Bdl A → ∀ w, P (Rules.smoothing b A w) by
    refine (c.closed _).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨v, -, η, hη, h⟩ := ((inside ⊤).price A b).exists_dist_best w hε
    obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt hη |b|
    obtain ⟨B, m, near⟩ := dense δ hδ
    refine ⟨_, k B m.1 m.2 v, (dist_comm ..).trans_lt (h _ ⟨subbundle_smoothing .., le_top⟩ ?_)⟩
    change hp b A v - (-ht _ - |b| * exc _ A + _) ≤ η
    grw [hp_le_hp_add_mul_exc b A B, excess_triangle₄ (Rules.smoothing b B v) B A, hp_eq]; nlinarith [abs_nonneg b, dist_eq_excess_add_excess A B]
  clear! A w
  refine fun A m a w => (c.closed _).closure_subset (Metric.mem_closure_iff.2 fun η hη => ?_)
  obtain ⟨u, close, (lt : w < u)⟩ := (((Metric.tendsto_nhds.1 (tendsto_smoothing_right b A w) _ (half_pos hη)).filter_mono
    (nhdsWithin_mono w Set.Ioi_subset_Ici_self)).and self_mem_nhdsWithin).exists
  obtain ⟨t, ht', rfl⟩ : ∃ t > 0, u = w + 2 * t := ⟨(u - w) / 2, by linarith, by ring⟩
  obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt (mul_pos ht' (half_pos hη)) (4 + 2 * ht A + |w| + |w + 2 * t| + t)
  obtain ⟨I, p, r, hI, up⟩ := s.collect a b hε
  obtain ⟨U, cU, oA⟩ := exists_on A
  obtain ⟨V, cV, oI⟩ := exists_lies I
  obtain ⟨g, dg⟩ := Site.exists_disjoint cV cU
  replace oI := Lies.image oI g
  choose G _ g₁ g₂ g₃ low using fun w => exists_induced (b := b) (ε := ε) (subbundle_smoothing b A w) a
    (Lies.apart oI (lies_sheaf (on_smoothing oA ..)) dg.symm) (Lies.apart oI (lies_sheaf oA) dg.symm) (by simpa using r) (by simpa using hI)
  replace g₁ w := (le_sheaf_iff (subbundle_smoothing ..)).1 (g₁ w)
  have l := bot_le (a := sheaf A ⊔ move g I)
  refine ⟨_, sat_of_images (images_Step (a := -(w + t)) (fun h y' y => steps h y' y _) l (by simp)
    (Class.sup _ (images_sheaf m) (images_move (fun _ => c.perm g) p))), ?_⟩
  have e := H0_Step l (-(w + t)); have le := Step_le l (-(w + t))
  generalize Step ⊥ (sheaf A ⊔ move g I) (-(w + t)) = H at *
  simp only [neg_neg, height_bot, Lax.map_bot, rk_bot] at e
  grw [dist_eq_excess_add_excess, excess_triangle₄ _ (sat (G w)) (sat H), excess_triangle₄ (sat H) (sat (G (w + 2 * t))) (Rules.smoothing b A w), excess_of_ge₂ (g₁ w),
    (excess_mono₃ (g₁ _) (le_refl (Rules.smoothing b A w))).trans (excess_le_dist₂ ..)]
  refine lt_of_mul_lt_mul_left ?_ ht'.le
  linear_combination mul_exc_sat_le_H0_sub_add (g₂ w) le w (w + t) + mul_exc_sat_le_H0_sub_add le (g₂ (w + 2 * t)) (w + t) (w + 2 * t) + 2 * e + low w w +
    low (w + 2 * t) (w + 2 * t) + up g w + up g (w + 2 * t) + t * (g₃ w + close.le) + small +
    hp_eq b A w + hp_eq b A (w + 2 * t)

end GaussianFoundations.Rules
end
end

-- CurveSquare/Curve/RegularSections.lean
section
noncomputable section
namespace GaussianFoundations.Rules
open Lin.Sub Sheaf Places Graphs Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {J : L.Place → ℝ}

theorem excMod_perm (i : Integrable J) (p : 0 ≤ᵐ[volume] J) (g) (X Y : L.Sub ι) : excMod J (perm g X) (perm g Y) = excMod J X Y := by
  have c {X Y : L.Sub ι → L.Sub ι} := continuous_excMod i p (X := X) (Y := Y)
  revert X; refine eq_of_eq_on_bundle₂ (fun X x => ?_) (c (by (have mathRule0 := @GaussianFoundations.Emb.continuous; fun_prop)) (by (have mathRule0 := @GaussianFoundations.Emb.continuous; fun_prop))) (c (by (have mathRule0 := @GaussianFoundations.Emb.continuous; fun_prop)) (by (have mathRule0 := @GaussianFoundations.Emb.continuous; fun_prop)))
  revert Y; refine eq_of_eq_on_bundle₂ (fun Y y => ?_) (c (by (have mathRule0 := @GaussianFoundations.Emb.continuous; fun_prop)) (by (have mathRule0 := @GaussianFoundations.Emb.continuous; fun_prop))) (c (by (have mathRule0 := @GaussianFoundations.Emb.continuous; fun_prop)) (by (have mathRule0 := @GaussianFoundations.Emb.continuous; fun_prop)))
  rw [excMod_eq i p x y, excMod_eq i p (by simpa) (by simpa), ← move_sheaf, ← move_sheaf, ← Hom.map_sup, lenMod_move, Emb.rk_eq]

theorem excMod_pack (i : Integrable J) (p : 0 ≤ᵐ[volume] J) {Φ : L.Sub (ι ⊕ Unit)} (h : IsPacking Φ) (n : Neutral Φ) {S : Set Site} (cS : S.Countable)
    (o : On S Φ) {X Y : L.Sub ι} (oX : On Sᶜ X) (oY : On Sᶜ Y) (y : Bdl Y) : excMod J (pack Φ X) (pack Φ Y) = excMod J X Y / Nat.card ι := by
  refine closure_minimal (s := {B | Bdl B ∧ On Sᶜ B}) (t := {X | excMod J (pack Φ X) (pack Φ Y) = excMod J X Y / Nat.card ι}) (fun X ⟨x, oX⟩ => ?_)
    (isClosed_eq (continuous_excMod i p (by (have mathRule0 := @GaussianFoundations.continuous_pack; fun_prop)) (by (have mathRule0 := @GaussianFoundations.continuous_pack; fun_prop))) ((continuous_excMod i p (by (have mathRule0 := @GaussianFoundations.continuous_pack; fun_prop)) (by (have mathRule0 := @GaussianFoundations.continuous_pack; fun_prop))).div_const _))
    (mem_closure_subbundles_on_compl cS oX)
  have ind {X : L.Sub ι} (k : On Sᶜ X) := (On.indep_compl o k).symm
  have b {X : L.Sub ι} (x : Bdl X) := Bdl.pack n.1 x
  have e {X : L.Sub ι} (x : Bdl X) (k : On Sᶜ X) : sheaf (pack Φ X) = pack (sheaf Φ) (sheaf X) := by
    simpa [x, n.1] using (sheaf_sat_eq_iff (F := pack (sheaf Φ) (sheaf X))).2 (by simp [h.height_pack n (apart_sheaf (ind k)), x, n.1, h.ht_pack n x (ind k)])
  have : sheaf (pack Φ X) ⊔ sheaf (pack Φ Y) = pack (sheaf Φ) (sheaf X ⊔ sheaf Y) := Sheaf.eq_of_le
    (by rw [e x oX, e y oY]; exact sup_le (pack_mono le_sup_left) (pack_mono le_sup_right))
    (by simp [x, y, b, n.1, h.packs.pack_sup (ind oX).base (ind oY).base]) (by
      rw [h.height_pack n ((apart_sheaf (ind oX)).sup_left (apart_sheaf (ind oY))), height_sheaf_sup x y, height_sheaf_sup (b x) (b y), ← h.packs.pack_inf,
        h.ht_pack n x (ind oX), h.ht_pack n y (ind oY), h.ht_pack n (Bdl.inf x y) (ind (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))), sub_div, add_div])
  rw [Set.mem_ofPred_eq, excMod_eq i p x y, excMod_eq i p (b x) (b y), this, h.lenMod_pack n ((apart_sheaf (ind oX)).sup_left (apart_sheaf (ind oY))),
    h.rk_pack (ind oY)]; ring

variable [RegularDivisors L] {c : Curve L Z} {A B X : L.Sub Unit} {F G : L.Sheaf Unit} {w : ℝ}

theorem rk_Γ_van (σ : Sections c.C c.A) (d : σ.Dom (sheaf B)) (b : Bdl B) (r : c.Regular J) {k : ℕ} (l : w ≤ k) :
    rk (σ.Γ k (sheaf B) ⊓ (σ.van k J).left Unit ⊓ (σ.T k w).left Unit) = h0 ⊥ B (w - ∫ v, J v) := by
  obtain ⟨S, cS, o⟩ := exists_on B
  obtain ⟨I, dom, t, off⟩ := Vanishing.exists_dom σ r cS
  obtain p | p := le_total w 0
  · simp [σ.T_eq_bot p, h0_of_nonpos B (sub_nonpos.2 (p.trans (integral_nonneg_of_ae t.nonneg)))]
  have a n {X : L.Sub Unit} (o : On S X) := (Lies.apart_compl (lies_sheaf o) (off n)).symm
  have lim : Tendsto (fun n => H0 ⊥ (I n • sheaf B) w) atTop (𝓝 (rk (σ.Γ k (sheaf B) ⊓ (σ.van k J).left Unit ⊓ (σ.T k w).left Unit))) :=
    ((continuous_rk.tendsto _).comp ((tendsto_const_nhds.inf_nhds (σ.vanLaws.tendsto dom t k)).inf_nhds tendsto_const_nhds)).congr fun n => by
      rw [smul_sheaf (a n o), pow_unit, ← σ.rk_inf_T (Class.inf _ d (dom n)) p l, σ.Γ_inf k d (dom n)]; rfl
  apply le_antisymm
  · refine le_of_tendsto_of_tendsto' lim (by simpa using (t.H0 (∫ v, J v)).add_const (h0 ⊥ B (w - ∫ v, J v))) fun n => ?_
    have := H0_product_le (I n) (sheaf B) (∫ v, J v) (w - ∫ v, J v)
    rw [← H0_reindex (.punitProd Unit) bot_le, ← smul_def, reindex_bot, add_sub_cancel, H0_bot_sheaf b] at this
    nlinarith [rk_le_one (sat (sheaf B)), rk_le_one (sat (I n)), h0_bot_nonneg B (w - ∫ v, J v), H0_nonneg (bot_le (a := I n)) (∫ v, J v)]
  · have x := subbundle_peak B (w - ∫ v, J v); have le := sheaf_mono b (peak_le B (w - ∫ v, J v)); have oX := on_peak o (w - ∫ v, J v)
    rw [h0_eq_peak]; generalize peak B (w - ∫ v, J v) = X at *
    refine le_trans (le_of_eq (by ring)) (le_of_tendsto_of_tendsto' (((t.cork.const_sub 1).mul_const (w * rk X - ht X)).sub (t.height.const_mul (rk X))) lim
      fun n => le_trans (le_of_eq ?_) (le_H0 bot_le (smul_le_smul_right (a n o) le) w))
    rw [rk_smul (a n oX), height_smul (a n oX)]; simp [x, sheafCorank]; ring

variable (c) in
structure Frame where
  k : ℕ
  Φ : L.Sub (Fin k ⊕ Unit)
  S : Set Site
  packing : IsPacking Φ
  const : c.C Φ
  countable : S.Countable
  on : On S Φ
  disjoint : Disjoint S c.σ.sites

omit [RegularDivisors L]

variable (c) in
theorem exists_frame {k : ℕ} (p : 0 < k) {R : Set Site} (n : R.Countable) : ∃ f : Frame c, f.k = k ∧ Disjoint f.S R := by
  have := Fin.pos_iff_nonempty.1 p
  obtain ⟨Φ, h, const, o⟩ := c.C.ample.exists_packing (Fin k) (c.σ.countable.union n)
  obtain ⟨S, d, cS, o⟩ := On.exists_countable o
  rw [Set.subset_compl_iff_disjoint_right, Set.disjoint_union_right] at d
  exact ⟨⟨k, Φ, S, h, const, cS, o, d.1⟩, rfl, d.2⟩

namespace Frame
variable (f : Frame c) {U V : L.Sub (Fin f.k × Unit)}

def sites : Set Site := c.σ.sites ∪ f.S

def put (U : L.Sub (Fin f.k × Unit)) : L.Sub Unit := pack f.Φ (U.reindex (.prodPUnit _))

theorem pos : (0 : ℝ) < f.k := Nat.cast_pos.2 (Fin.pos_iff_nonempty.2 f.packing.nonempty)
theorem indep {X : L.Sub ι} (o : On f.Sᶜ X) : Indep X f.Φ := (On.indep_compl f.on o).symm
theorem off {X : L.Sub ι} (o : On c.σ.sites X) : On f.Sᶜ X := On.compl o f.disjoint
theorem sub_σ : f.sitesᶜ ⊆ c.σ.sitesᶜ := Set.compl_subset_compl.2 Set.subset_union_left
theorem sub_S : f.sitesᶜ ⊆ f.Sᶜ := Set.compl_subset_compl.2 Set.subset_union_right
theorem on_pack {X} (o : On c.σ.sites X) : On f.sites (pack f.Φ X) := Class.pack _ (On.inr f.on) (On.inl o)

theorem place_left_eq_pack (X : L.Sub (Fin f.k)) : f.put (X.left Unit) = pack f.Φ X := by unfold put; congr 1; apply GaussianFoundations.Lin.Sub.ext; intro; simp
theorem place_right_eq_self (o : On f.sitesᶜ X) : f.put (X.right _) = X := by
  refine .trans ?_ ((f.packing.packs.pack_pow (f.indep (On.mono o f.sub_S)).symm).trans (pow_unit X))
  unfold put; congr 1; apply GaussianFoundations.Lin.Sub.ext; intro; simp

theorem place_inf₂ : f.put (U ⊓ V) = f.put U ⊓ f.put V := f.packing.packs.pack_inf (U.reindex _) (V.reindex _)
theorem place_sup (u : On f.Sᶜ U) (v : On f.Sᶜ V) : f.put (U ⊔ V) = f.put U ⊔ f.put V := by
  simp only [put, reindex_eq_map, Lin.Sub.map_sup]; exact f.packing.packs.pack_sup (f.indep (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))).base (f.indep (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))).base

theorem rank_place (u : On f.Sᶜ U) : f.k * rk (f.put U) = rk U := by rw [put, f.packing.rk_pack (f.indep (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))))]; simp [mul_div_cancel₀ _ f.pos.ne']
theorem mul_exc_put_put (u : On f.Sᶜ U) (v : On f.Sᶜ V) : f.k * exc (f.put U) (f.put V) = exc U V := by
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← place_inf₂, mul_sub, f.rank_place u, f.rank_place (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))]

abbrev Dom : Class (Core.lin L) := c.C.sheavesOff c.A f.sites

def sec (F : L.Sheaf Unit) : L.Sub Unit := f.put (c.σ.Γ f.k F)

theorem dom (h : f.Dom F) : c.σ.Dom F := Constants.sheavesOff_anti Set.subset_union_left h
theorem off_Γ (h : f.Dom F) : On f.Sᶜ (c.σ.Γ f.k F) := On.mono (c.σ.on_Γ h.2) (Set.union_subset f.disjoint.subset_compl_left f.sub_S)
theorem sec_inf (h : f.Dom F) (h' : f.Dom G) : f.sec (F ⊓ G) = f.sec F ⊓ f.sec G := by rw [sec, c.σ.Γ_inf _ (f.dom h) (f.dom h'), place_inf₂]; rfl
theorem sec_mono (h : f.Dom F) (h' : f.Dom G) (l : F ≤ G) : f.sec F ≤ f.sec G := by rw [← inf_eq_left, ← f.sec_inf h h', inf_eq_left.2 l]
theorem rk_sec (h : f.Dom F) : f.k * rk (f.sec F) = H0 ⊥ F f.k := (f.rank_place (f.off_Γ h)).trans (c.σ.rk_Γ (f.dom h))
theorem sec_const (h : c.C X) (o : On f.sitesᶜ X) : f.sec (sheaf X) = X := by rw [sec, c.σ.Γ_const _ h (On.mono o f.sub_σ), f.place_right_eq_self o]

theorem perm_sec {g : Equiv.Perm Site} (h : ∀ s ∈ f.sites, g s = s) (F) : perm g (f.sec F) = f.sec (move g F) := by
  simp [sec, put, c.σ.Γ_move _ _ fun s m => h s (.inl m), On.fixed f.on fun s m => h s (.inr m)]

def Good : Class L := (c.Reg ⊓ On f.sitesᶜ) ⊓ Bdl

theorem dom_sheaf (h : f.Good B) : f.Dom (sheaf B) := Constants.sheavesOff_sheaf h.1.1 h.1.2

theorem sec_le (b : f.Good B) (x : f.Good X) (h : h0 ⊥ (B ⊔ X) f.k ≤ h0 ⊥ X f.k) : f.sec (sheaf B) ≤ f.sec (sheaf X) := by
  have s := f.Good.sup b x
  have m {X} (x : f.Good X) l := f.sec_mono (f.dom_sheaf x) (f.dom_sheaf s) (sheaf_mono s.2 l)
  refine (m b le_sup_left).trans (eq_of_le_of_rk_le (m x le_sup_right) (le_of_mul_le_mul_left ?_ f.pos)).ge
  rwa [f.rk_sec (f.dom_sheaf s), f.rk_sec (f.dom_sheaf x), H0_bot_sheaf s.2, H0_bot_sheaf x.2]

theorem exists_greatest (A : L.Sub Unit) : ∃ X, (f.Good X ∧ X ≤ A) ∧ ∀ B, f.Good B → B ≤ A → f.sec (sheaf B) ≤ f.sec (sheaf X) := by
  let P := c.Reg ⊓ On f.sitesᶜ
  let S : Super (L.Sub Unit) := {
    P X := P X ∧ (inside A).P X
    d := (inside A).d
    nonempty := ⟨⊥, by simp [inside]⟩
    sup h k := ⟨P.sup h.1 k.1, (inside A).sup h.2 k.2⟩
    inf h k := ⟨P.inf h.1 k.1, (inside A).inf h.2 k.2⟩
    super h k := (inside A).super h.2 k.2
    bounded := (inside A).bounded.imp fun _ h X k => h X k.2
    closed t := by
      simp only [and_assoc]; exact ((Constants.closed_regular Unit).inter (On.closed f.sitesᶜ Unit)).inter ((inside A).closed t) }
  obtain ⟨p, x, l⟩ := S.best_mem f.k
  refine ⟨_, ⟨⟨p, x⟩, l⟩, fun B b l' => f.sec_le b ⟨p, x⟩ ?_⟩
  have g := f.Good.sup b ⟨p, x⟩; have s := isSubbundlePair_bot g.2
  refine le_trans (le_of_eq ?_) (((S.le_H ⟨⟨Constants.regular_step s (by simp) g.1.1 (-f.k), on_step s (by simp) g.1.2 _⟩, bundle_step s _,
    (step_le s _).trans (sup_le l' l)⟩ f.k).trans_eq (S.H_eq _)).trans (le_h0_bot x le_rfl _))
  simpa [S, inside] using h0_step s (-f.k)

def Γ (A : L.Sub Unit) : L.Sub Unit := f.sec (sheaf (f.exists_greatest A).choose)

theorem le_Γ (b : f.Good B) (l : B ≤ A) : f.sec (sheaf B) ≤ f.Γ A := (f.exists_greatest A).choose_spec.2 B b l
theorem exists_Γ (A) : ∃ B, (f.Good B ∧ B ≤ A) ∧ f.Γ A = f.sec (sheaf B) := ⟨_, (f.exists_greatest A).choose_spec.1, rfl⟩

theorem Γ_eq (b : f.Good B) (l : B ≤ A) (h : h0 ⊥ B f.k = h0 ⊥ A f.k) : f.Γ A = f.sec (sheaf B) := by
  obtain ⟨X, x, e⟩ := f.exists_Γ A
  exact (e.trans_le (f.sec_le x.1 b (h ▸ h0_bot_mono (sup_le x.2 l) le_rfl))).antisymm (f.le_Γ b l)

theorem Γ_mono : Monotone f.Γ := fun A _ l => (f.exists_Γ A).elim fun _ h => h.2.trans_le (f.le_Γ h.1.1 (h.1.2.trans l))

theorem Γ_inf (A B) : f.Γ (A ⊓ B) = f.Γ A ⊓ f.Γ B := by
  obtain ⟨X, x, e⟩ := f.exists_Γ A; obtain ⟨Y, y, e'⟩ := f.exists_Γ B
  refine (f.Γ_mono.map_inf_le ..).antisymm ?_
  rw [e, e', ← f.sec_inf (f.dom_sheaf x.1) (f.dom_sheaf y.1), ← sheaf_inf x.1.2 y.1.2]; exact f.le_Γ (f.Good.inf x.1 y.1) (inf_le_inf x.2 y.2)

theorem perm_Γ {g : Equiv.Perm Site} (h : ∀ s ∈ f.sites, g s = s) (A) : perm g (f.Γ A) = f.Γ (perm g A) := by
  have k {g : Equiv.Perm Site} (h : ∀ s ∈ f.sites, g s = s) (A) : perm g (f.Γ A) ≤ f.Γ (perm g A) := by
    obtain ⟨X, ⟨x, l⟩, e⟩ := f.exists_Γ A
    rw [e, f.perm_sec h, move_sheaf]
    refine f.le_Γ ⟨⟨Constants.regular_perm g x.1.1, ?_⟩, (subbundle_perm_iff g).2 x.2⟩ (by simpa)
    simpa only [Set.image_compl_eq g.bijective, Site.image_of_fix h] using On.image x.1.2 g
  exact (k h A).antisymm (by simpa using (perm g).le_iff.2 (k (g := g⁻¹) (fun s m => Equiv.Perm.inv_eq_iff_eq.2 (h s m).symm) (perm g A)))

end Frame
end GaussianFoundations.Rules
end
end

-- CurveSquare/ThinBoxes/ConstantLetters.lean
section
noncomputable section
namespace GaussianFoundations.Rules.Thin
open Finset Lin.Sub Sheaf Places Graphs Heights
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι β : Type} [Finite ι] {U : ℕ → Set Site} {B Y : ℕ → L.Sub Unit} {N : L.Sub ι}
  {V : L.Sheaf ι} {v : L.Place} {θ r a : ℝ}

theorem rise_le_cork_mul (b : Bdl N) (l : sheaf N ≤ V) (p : 0 ≤ a) (F : L.Sheaf ι) : rise F V v a ≤ sheafCorank (sheaf N) * a :=
  (rise_mono le_top l).trans_eq (by rw [rise, top_sup_eq, lenTo_top v p, lenTo_sheaf b v p, sheafCorank_sheaf b]; ring)

theorem within_words (hU : Pairwise fun i j => Disjoint (U i) (U j)) (o : ∀ i, On (U i) (B i)) (o' : ∀ i, On (U i) (Y i)) (b : ∀ i, Bdl (B i))
    (b' : ∀ i, Bdl (Y i)) (oN : ∀ i, On (U i)ᶜ N) (bN : Bdl N) (hθ : 0 < θ) (r0 : 0 ≤ r) (hr : ∀ i, cost v θ (B i) (Y i) ≤ r)
    (s : Finset ℕ) (n : ℝ) (J : Finset β) (S : β → Finset ℕ) (G : β → L.Sheaf ι) (hG : ∀ j ∈ J, S j ⊆ s ∧ ∀ i ∈ S j, Lies (U i)ᶜ (G j))
    (lV : sheaf N ≤ V) (hV : ∀ j ∈ J, ∀ T ⊆ S j, #T ≤ n → letters ι Y (S j \ T) ⊓ G j ≤ V) :
    Within v θ (Real.exp (3 * r * #s - n) * sheafCorank (sheaf N)) (J.sup fun j => letters ι B (S j) ⊓ G j) V := by
  have z := sheafCorank_nonneg (sheaf N)
  induction s using Finset.induction generalizing n J S G V with
  | empty =>
    intro a p
    obtain c | c := le_total 0 n
    · rw [rise_of_le (Finset.sup_le fun j hj => by simpa [subset_empty.1 (hG j hj).1, letters, c] using hV j hj ∅)]; positivity
    · exact (rise_le_cork_mul bN lV p _).trans (mul_le_mul (le_mul_of_one_le_left z (by simpa))
        (le_mul_of_one_le_right p (Real.one_le_exp (by positivity))) p (by positivity))
  | insert i s hi ih =>
    let J₁ := {j ∈ J | i ∈ S j}
    let X₁ := J₁.sup fun j => letters ι B ((S j).erase i) ⊓ G j
    let V₁ := sheaf N ⊔ J₁.sup fun j => {T ∈ ((S j).erase i).powerset | #T ≤ n - 1}.sup fun T => letters ι Y ((S j).erase i \ T) ⊓ G j
    let G₂ j := letters ι Y (S j ∩ {i}) ⊓ G j
    let X₂ := J.sup fun j => letters ι B ((S j).erase i) ⊓ G₂ j
    have sub j (hj : j ∈ J) : (S j).erase i ⊆ s := subset_insert_iff.1 (hG j hj).1
    have m₁ {j} (hj : j ∈ J₁) : j ∈ J ∧ i ∈ S j := mem_filter.1 hj
    have a₁ : Within v θ _ X₁ V₁ := ih (n - 1) J₁ _ G
      (fun j hj => ⟨sub j (m₁ hj).1, fun a ha => (hG j (m₁ hj).1).2 a (mem_of_mem_erase ha)⟩) le_sup_left
      fun j hj T hT c => le_sup_of_le_right (le_sup_of_le hj (le_sup_of_le (b := T) (by simp [hT, c]) le_rfl))
    have a₂ : Within v θ _ X₂ V := ih n J _ G₂
      (fun j hj => ⟨sub j hj, fun a ha => (Lies _).inf (lies_letters hU o' (by simp [ne_of_mem_erase ha])) ((hG j hj).2 a (mem_of_mem_erase ha))⟩) lV
      fun j hj T hT c => (hV j hj T (hT.trans (erase_subset ..)) c).trans' (by
        simp only [G₂, letters, ← inf_assoc _ _ (G j), ← inf_union]
        exact inf_le_inf_right _ (inf_mono (by clear * -; grind)))
    have oG j (hj : j ∈ J₁) := (hG j (m₁ hj).1).2 i (m₁ hj).2
    have oX j (hj : j ∈ J₁) : Lies (U i)ᶜ (letters ι B ((S j).erase i) ⊓ G j) := (Lies _).inf (lies_letters hU o (by simp)) (oG j hj)
    have oX₁ : Lies (U i)ᶜ X₁ := (Lies _).finsetSup oX
    have oV₁ : Lies (U i)ᶜ V₁ := (Lies _).sup (lies_sheaf (oN i)) <| (Lies _).finsetSup fun j hj => (Lies _).finsetSup fun T _ =>
      (Lies _).inf (lies_letters hU o' (by simp)) (oG j hj)
    have A {B : L.Sub Unit} {F : L.Sheaf ι} (o : On (U i) B) (h : Lies (U i)ᶜ F) := Lies.apart_compl (lies_sheaf o) h
    have l₁ : (J.sup fun j => letters ι B (S j) ⊓ G j) ≤ sheaf (B i) • X₁ ⊔ X₂ := Finset.sup_le fun j hj => by
      have e : letters ι B (S j) ⊓ G j ≤ letters ι B ((S j).erase i) ⊓ G j := inf_le_inf_right _ (inf_mono (erase_subset ..))
      by_cases c : i ∈ S j
      · rw [sheaf_smul (A (o i) oX₁)]
        exact le_sup_of_le_left (le_inf (le_sup_of_le (mem_filter.2 ⟨hj, c⟩) e) (inf_le_of_left_le (inf_le c)))
      · exact le_sup_of_le_right (le_sup_of_le hj (e.trans_eq (by simp [G₂, letters, c])))
    have l₂ : sheaf (Y i) • X₁ ≤ X₂ := (smul_finsetSup fun j hj => A (o' i) (oX j hj)).trans_le <| Finset.sup_le fun j hj =>
      le_sup_of_le (m₁ hj).1 (by
        rw [sheaf_smul (A (o' i) (oX j hj)), inf_assoc, inf_comm (G j)]
        simp only [G₂, letters, inter_singleton_of_mem (m₁ hj).2, inf_singleton, le_rfl])
    have l₃ : V₁ ≤ V := sup_le lV <| Finset.sup_le fun j hj => Finset.sup_le fun T hT => by
      simp only [mem_filter, mem_powerset, subset_erase] at hT
      rw [erase_sdiff_comm, ← sdiff_insert]
      exact hV j (m₁ hj).1 _ (insert_subset (m₁ hj).2 hT.1.1) (by rw [card_insert_of_notMem hT.1.2]; push_cast; linarith [hT.2])
    intro a p
    have b₁ := rise_mono (v := v) (a := a) l₁ (le_refl V)
    have b₂ := (rise_mono le_rfl (sup_le_sup l₂ l₃)).trans (a₁.letter hθ (by positivity) (o i) (o' i) (b i) (b' i) oX₁ oV₁ a p)
    rw [rise_sup] at b₁
    rw [← sub_add, Real.exp_add] at b₂
    rw [card_insert_of_notMem hi, Nat.cast_succ, mul_add_one, add_sub_right_comm, Real.exp_add]
    grw [b₁, b₂, a₂ a p, hr i, Real.exp_one_lt_three.le, ← Real.add_one_le_exp (3 * r)]
    exact le_of_eq (by ring)

end GaussianFoundations.Rules.Thin
end
end

-- CurveSquare/ThinBoxes/BumpVanishing.lean
section
noncomputable section
namespace GaussianFoundations.Rules.Thin
open Finset Lin.Sub Sheaf Places Graphs Heights Boxes Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {U : ℕ → Set Site} {B Y : ℕ → L.Sub Unit} {m j d k : ℕ}
  {θ r a b t ρ ε C : ℝ}

variable (c) in
def terms (B : ℕ → L.Sub Unit) (m j k : ℕ) : L.Sheaf (Fin k) :=
  (pairs m j).sup fun p => letters _ B p.2 ⊓ sheaf (sec c.σ k k (sheaf (p.1.inf B)))

theorem alphabet_value (h : Alphabet c.σ U B) (y : c.Point) : Alphabet c.σ U fun i => y (B i) :=
  ⟨⟨h.disjoint, fun i => y.on (h.on i), fun _ => y.isBundle_point_apply _⟩, h.off, fun _ => c.C.regular_const (y.const _)⟩

theorem exists_square [RegularDivisors L] [MovingDivisors c] (h : Alphabet c.σ U B) (e : ∀ i, c.Expr (B i)) (m j) : ∃ P : Boxes.Square c, Bdl P.B ∧
    (∀ᶠ y : c.Point in c.generic, P.slice y = mixed B (fun i => y (B i)) m j) ∧ ∀ k, (sheaf (P.gens k)).map (out k P.f) ≤ terms c B m j k := by
  have l (S : Finset ℕ) : Letter c (S.inf B) := ⟨c.Expr.finsetInf fun i _ => e i, h.off_inf S⟩
  have s k F : (c.σ.Γ k F).map (out k 1) = sec c.σ k k F := by
    rw [sec, c.σ.Γw_self, reindex_eq_map]; congr 1; apply GaussianFoundations.Mat.ext; intro _ _; simp [out]
  have all (J : Finset (Finset ℕ × Finset ℕ)) : ∃ F', Presents (c := c) (fun y => J.sup fun p => sheaf (y (p.2.inf B)) ⊓ sheaf (p.1.inf B)) F'
      fun k => J.sup fun p => (sheaf (p.2.inf B)).pow _ ⊓ sheaf (sec c.σ k k (sheaf (p.1.inf B))) := by
    induction J using Finset.induction with
    | empty => exact ⟨_, by simpa using Presents.first (Letter c).bot⟩
    | insert p J _ ih =>
      obtain ⟨_, ih⟩ := ih
      simp only [sup_insert, ← s] at ih ⊢
      exact ⟨_, (((Presents.first (l p.2)).sup_inf (.second (l p.1))).2.sup_inf ih).1⟩
  obtain ⟨P, _, b, f, g⟩ := (all (pairs m j)).choose_spec.exists_square
  refine ⟨P, b, ?_, by simpa only [terms, letters_eq h.bdl, sheaf_pow (h.isBundle_finset_inf _)] using g⟩
  filter_upwards [f, eventually_countable_forall.2 fun i => c.eventually_dom (c.alg_of_expr (e i))] with y f d
  have h' := alphabet_value h y
  rw [← f.1, mixed, Heights.words_eq_sup h.disjoint h.on h'.on h.bdl h'.bdl]
  exact sup_congr rfl fun p _ => by rw [sheaf_inf (h.isBundle_finset_inf _) (h'.isBundle_finset_inf _), inf_comm, y.emb.map_finsetInf fun i _ => d i]

theorem lenTo_terms_le (h : Alphabet c.σ U B) (h' : Alphabet c.σ U Y) (cY : ∀ i, c.C (Y i)) {N : L.Sub (Fin k)} (cN : c.C N) (oN : On c.σ.sites N)
    {v : L.Place} (hθ : 0 < θ) (r0 : 0 ≤ r) (hr : ∀ i, cost v θ (B i) (Y i) ≤ r) (p : 0 ≤ a) :
    lenTo (terms c B m (j + d) k ⊔ sheaf N) v a ≤
      (rk (sec c.σ k k (mixed B Y m j) ⊔ N) + Real.exp (3 * r * m - d + θ * a) * sheafCorank (sheaf N)) * a := by
  set V := sec c.σ k k (mixed B Y m j) ⊔ N
  have bV : Bdl V := c.C.bundle_of_constant (c.C.sup (const_sec ..) cN)
  have lV : sheaf N ≤ sheaf V := sheaf_mono bV le_sup_right
  have : rise (terms c B m (j + d) k) (sheaf V) v a ≤ _ := within_words h.disjoint h.on h'.on h.bdl h'.bdl
    (fun i => On.mono oN (Set.subset_compl_comm.1 (h.off i))) (c.C.bundle_of_constant cN) hθ r0 hr (range m) d (pairs m (j + d)) (·.2) _
    (fun p hp => ⟨(mem_pairs.1 hp).2.1, fun i hi => lies_sheaf (On.mono (on_sec c.σ (lies_sheaf (h.on_inf
      (h.subset_compl (disjoint_right.1 (mem_pairs.1 hp).2.2.1 hi))))) (Set.union_subset (Set.subset_compl_comm.1 (h.off i)) le_rfl))⟩) lV
    (fun p hp T hT n => by
      have q : c.C ((p.2 \ T).inf Y) := c.C.finsetInf fun i _ => cY i
      have D := c.σ.dom_sheaf (h.regular_inf p.1) (h.off_inf _)
      rw [letters_eq h'.bdl, ← sheaf_inf (Bdl.pow (h'.isBundle_finset_inf _)) (c.C.bundle_of_constant (const_sec ..)), inf_comm, ← sec_inf_const D q (h'.off_inf _)]
      refine sheaf_mono bV (le_sup_of_le_left (sec_mono (Class.inf _ D (c.σ.dom_const q (h'.off_inf _))) (h.dom_mixed h') ?_))
      rw [mixed, Heights.words_eq_sup h.disjoint h.on h'.on h.bdl h'.bdl, ← sheaf_inf (h.isBundle_finset_inf _) (h'.isBundle_finset_inf _)]
      exact le_sup_of_le (swap_mem_pairs (subset_mem_pairs (S := p.2 \ T) (swap_mem_pairs hp) sdiff_subset
        (by simpa [Finset.inter_eq_right.2 hT] using n))) le_rfl) a p
  rw [rise, lenTo_sheaf bV v p, card_range] at this
  rw [Real.exp_add]; linarith [lenTo_mono (sup_le_sup_left lV (terms c B m (j + d) k)) v (le_refl a)]

variable [MovingDivisors c] [Graphs c]

theorem cost_letter_translate_bound {y : c.Point} (F : y.Fine) {v : L.Place} (u : 0 < y.unit v) (hθ : 0 < θ) (p : 0 < m) (g)
    (l : ∀ h ≥ 0, c.S.γ - c.S.s (y.offset v) h ≤ ε + C * h) :
    cost v (θ * m / y.unit v) (perm g (c.tr (low 1 m) c.B)) (y (perm g (c.tr (low 1 m) c.B))) ≤ ε + C / θ := by
  have b := Invariant.bdl_perm g (c.isBundle_of_expr (c.expr_tr (low 1 m) c.expr_B))
  refine (cost_weightedExcess_le (ε := ε) (C := C * m / y.unit v) b (y.isBundle_point_apply _) (by positivity) fun a ha => ?_).trans_eq (by field_simp)
  have e := F.tail_meet u (low 1 m) (low 1 m) (m / y.unit v * a)
  rw [exp_low 1 p, show y.unit v * (Z.exp 1 / m * (m / y.unit v * a)) = a by simp [field],
    show low 1 m * y.offset v * (low 1 m)⁻¹ = y.offset v by rw [low, one_mul, Z.real_comm]; group] at e
  rw [excAt_eq b (y.isBundle_point_apply _), y.map_perm, ← move_sheaf, ← move_sheaf, ← Hom.map_sup, tail_move, ← Curve.Point.meet, e, Emb.rk_eq,
    y.emb.rk_eq (y.dom_tr _ F.dom_B), (c.tr _).rk_eq (c.alg_of_expr c.expr_B), c.rk_B]
  convert l (m / y.unit v * a) (by positivity) using 1
  exacts [by simp, by ring]

variable [RegularDivisors L]

theorem Λ_eq_zero {φ : Z → ℝ} (p : IsProfile φ) (ht : c.S.t₁ < t) (h1 : t + ρ ≤ 1) (hθ : 0 < θ) (r0 : 0 ≤ ε + C / θ)
    (hρ : 3 * (ε + C / θ) + θ * b < ρ) (hb : ∀ σ, φ σ ≤ b) (l : ∀ σ, φ σ ≠ 0 → ∀ h ≥ 0, c.S.γ - c.S.s σ h ≤ ε + C * h) :
    ∀ᶠ y in c.generic, y.Λ (c.S.bump t) φ (c.S.bump (t + ρ)) = 0 := by
  have ρ0 : 0 ≤ ρ := by linarith [mul_nonneg hθ.le ((p.nonneg 1).trans (hb 1))]
  have ht' : c.S.t₁ < t + ρ := by linarith
  obtain ⟨S, cS, o⟩ := exists_on_family fun m => c.tr (low 1 m) c.B
  obtain ⟨g, cp, off⟩ := exists_copies ℕ Set.countable_empty cS c.σ.countable (by simp)
  let B m i := perm (g i) (c.tr (low 1 m) c.B)
  have e m i : c.Expr (B m i) := c.C.expr_perm _ (c.expr_tr _ c.expr_B)
  have h m : Alphabet c.σ (g · '' S) (B m) := ⟨⟨cp.pairwise, fun _ => On.image (o m) _, fun _ => c.isBundle_of_expr (e m _)⟩,
    fun i => (off i).subset_compl_left, fun _ => c.reg_of_alg (c.alg_of_expr (e m _))⟩
  have cut {y : c.Point} (F : y.Fine) {t} (ht : c.S.t₁ < t) {j : ℕ → ℕ} (hj : Tendsto (fun m => (j m : ℝ) / m) atTop (𝓝 (1 - t))) :
      TendsTo (fun m => mixed (B m) (fun i => y (B m i)) m (j m)) (y.graph (c.S.bump t)) := by
    have := F.cutsOut ht 1 1 id j (fun _ => g) tendsto_id hj
    simp only [Curve.Point.meet, Hom.map_sup, move_sheaf, ← y.map_perm, Z.exp_one, one_mul, inv_one, mul_one] at this
    exact this fun m => ⟨_, fun i _ => (Lies _).sup (lies_sheaf ((h m).on i)) (lies_sheaf (y.on ((h m).on i))), fun _ _ _ l => cp.pairwise l.ne⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ → ℕ, Tendsto (fun m => (j m : ℝ) / m) atTop (𝓝 (1 - (t + ρ))) := ⟨_, tendsto_level h1⟩
  have hk : Tendsto (fun m => ((j m + ⌈ρ * m⌉₊ : ℕ) : ℝ) / m) atTop (𝓝 (1 - t)) := by
    simpa [add_div, ← sub_sub] using hj.add (tendsto_level (t := 1 - ρ) (by linarith))
  choose P bP slice gens using fun m => exists_square (h m) (e m) m (j m + ⌈ρ * m⌉₊)
  have A : Approach P (c.graph (c.S.bump t)) := by
    filter_upwards [c.fine, eventually_countable_forall.2 slice, Curve.MovingDivIn.coe_of (c.movingDiv_graph (c.S.isProfile_bump ht))] with y F s q
    simp only [s]; exact (cut F ht hk).congr q.symm
  filter_upwards [c.fine, eventually_countable_forall.2 fun m => (P m).excessMod_sections_le (bP m)] with y F sat
  have r' := F.regular p
  have r := F.regular (c.S.isProfile_bump ht')
  have d' := deg_nonneg r'
  refine le_antisymm ?_ (Real.iSup_nonneg fun _ => excMod_nonneg ..)
  simp only [Curve.Point.Λ, F.apply_K (c.S.isProfile_bump ht')]
  have W := (cut F ht' hj).lenMod
  generalize y.graph (c.S.bump (t + ρ)) = J at r W ⊢
  have key {m} (m0 : 0 < m) k : excMod (y.graph φ) ((P m).secs k) (c.σ.van k J) ≤
      (lenMod J (mixed (B m) (fun i => y (B m i)) m (j m)) + Real.exp (m * (3 * (ε + C / θ) + θ * b - ρ)) * ∫ v, J v) * ∫ v, y.graph φ v := by
    have h' := alphabet_value (h m) y
    have bN := c.C.bundle_of_constant (c.σ.vanLaws.const k J)
    have μ : sheafCorank (sheaf (c.σ.van k J)) ≤ ∫ v, J v := by simpa [sheafCorank_sheaf bN, exc] using exc_van_le_integral r (k := k) ⊤
    have x := c.σ.vanLaws.excess_le_lenMod ((h m).dom_mixed (m := m) (j := j m) h') r k
    rw [show ∀ F, c.σ.Γ k F = (sec c.σ k k F).left Unit from fun F => by apply GaussianFoundations.Lin.Sub.ext; intro; simp [sec, Unique.forall_iff], excess_left₂, Nat.card_unique, Nat.cast_one, one_mul, exc] at x
    refine (sat m _ r' (.of_forall fun v n => ⟨_, Curve.Point.pure_of_unit ((y.unit_nonneg v).lt_of_ne' (left_ne_zero_of_mul n))⟩) k _ bN).trans ?_
    rw [sub_le_iff_le_add, ← add_mul, ← integral_const_mul]
    refine integral_mono (integrable_lenTo _ r'.integrable) (r'.integrable.const_mul _) fun v => ?_
    by_cases n : y.graph φ v = 0
    · simp [n]
    have u := (y.unit_nonneg v).lt_of_ne' (left_ne_zero_of_mul n)
    have a0 : 0 ≤ y.graph φ v := mul_nonneg u.le (p.nonneg _)
    refine (lenTo_mono (sup_le_sup_right (gens m k) _) v le_rfl).trans ((lenTo_terms_le (h m) h' (fun _ => y.const _) (c.σ.vanLaws.const k J)
      (c.σ.vanLaws.on k J) (by positivity) r0 (fun i => cost_letter_translate_bound F u hθ m0 (g i) (l _ (right_ne_zero_of_mul n))) a0).trans
      (mul_le_mul_of_nonneg_right ?_ a0))
    have : 3 * (ε + C / θ) * m - ⌈ρ * m⌉₊ + θ * m / y.unit v * y.graph φ v ≤ m * (3 * (ε + C / θ) + θ * b - ρ) := by
      grw [← Nat.le_ceil, Curve.Point.graph, hb]; apply le_of_eq; field_simp; ring
    grw [μ, this]; exacts [by linarith, deg_nonneg r]
  have lim := (W.add ((Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (sub_neg.2 hρ))).mul_const (∫ v, J v))).mul_const
    (∫ v, y.graph φ v)
  simp only [zero_mul, add_zero] at lim
  refine le_of_forall_pos_le_add fun η hη => ge_of_tendsto (lim.add_const η) ?_
  filter_upwards [A.lower r' hη J, eventually_gt_atTop 0] with m low m0
  obtain ⟨k, low⟩ := low.exists
  exact low.trans (add_le_add (key m0 k) le_rfl)

end GaussianFoundations.Rules.Thin
end
end

-- CurveSquare/ThinBoxes/Main.lean
section
noncomputable section
namespace GaussianFoundations.Rules
open Filter Topology MeasureTheory Set Boxes
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} (c : Curve L Z) [MovingDivisors c] [Graphs c] [G : GraphBoxes c]

namespace Thin
variable {θ b t ρ ε C H : ℝ}

theorem bump_le_add (S : Agreement Z) {σ : Z} (ht : S.t₁ < t) (hρ : 0 ≤ ρ) (hH : 0 ≤ H) (l : S.s σ H ≤ t) : S.bump t σ ≤ S.bump (t + ρ) σ + H * ρ := by
  have i {t} (h : S.t₁ < t) := (S.integrableOn_bump h σ).mono_set (s := Ioc 0 H) Ioc_subset_Ioi_self
  have ht' : S.t₁ < t + ρ := by linarith
  rw [← sub_le_iff_le_add', S.bump_eq_of_le l, S.bump_eq_of_le (H := H) (by linarith), ← integral_sub (i ht) (i ht')]
  exact (integral_mono ((i ht).sub (i ht')) (integrable_const ρ) fun h => by dsimp; grind).trans_eq (by simp [hH])

theorem box_bump (ht : c.S.t₁ < t) (h1 : t + ρ ≤ 1) (hθ : 0 < θ) (hb : 0 ≤ b) (r0 : 0 ≤ ε + C / θ) (hρ : 3 * (ε + C / θ) + θ * b < ρ)
    (l : ∀ h ≥ 0, c.S.γ - c.S.s 1 h ≤ ε + C * h) : G.ℓ (c.S.bump t 1) b (c.S.bump (t + ρ) 1) = 0 := by
  have ht' : c.S.t₁ < t + ρ := by linarith [mul_nonneg hθ.le hb]
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt (sub_pos.2 hρ) 3
  obtain ⟨δ, hδ, near⟩ := c.S.s_near η hη
  obtain ⟨f, one, zero, k, m⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := (1 : Z)))
    (Metric.isOpen_ball (x := 1) (ε := δ)).isClosed_compl (by simpa)
  have p : IsProfile (b • ⇑f) := (IsProfile.of_continuous f.continuous k fun σ => (m σ).1).smul hb
  have q := c.S.isProfile_bump ht'
  obtain ⟨y, z, e⟩ := ((Λ_eq_zero (ε := ε + η) (C := C) (b := b) p ht h1 hθ (by linarith) (by linarith) (fun σ => mul_le_of_le_one_right hb (m σ).2)
    fun σ n h h0 => by linarith [l h h0, near 1 σ (Metric.mem_ball'.1 (by_contra fun o => right_ne_zero_of_mul n (zero o))) h]).and
    (G.Λ_eq (c.S.isProfile_bump ht) p q)).exists
  have cont : Continuous (integrand G.ℓ (c.S.bump t) (b • ⇑f) (c.S.bump (t + ρ))) :=
    .mul (by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop)) (G.continuous.comp₃ (c.S.continuous_bump ht).fst'
      (by dsimp; have ce := Z.continuous_exp; fun_prop (disch := exact fun _ => (Z.exp_pos _).ne')) ((c.S.continuous_bump ht').comp continuous_mul))
  have pos x : 0 ≤ integrand G.ℓ (c.S.bump t) (b • ⇑f) (c.S.bump (t + ρ)) x := mul_nonneg (Z.exp_pos _).le (G.nonneg ..)
  by_contra n
  refine (integral_pos_of_integrable_nonneg_nonzero (x := (1, 1)) cont ((integrable_sides p.integrable q.integrable).mono' cont.aestronglyMeasurable
    (.of_forall fun x => ?_)) pos (by simpa [integrand, one rfl] using n)).ne (z.symm.trans e)
  have u := Z.exp_pos x.1
  rw [Real.norm_of_nonneg (pos x), integrand]
  grw [G.mono (c.S.bump_nonneg ..) le_rfl le_rfl]
  exact le_of_eq (by rw [G.zero (mul_nonneg (inv_nonneg.2 u.le) (p.nonneg _)) (q.nonneg _), mul_assoc, mul_inv_cancel_left₀ u.ne'])

theorem exists_boxes : ∃ κ > 0, ∃ m > 0, ∀ a b ε C θ : ℝ, 0 ≤ a → 0 ≤ b → 0 < θ → 0 ≤ ε + C / θ → 3 * (ε + C / θ) + θ * (m * b) < κ * (1 - a) →
    (∀ h ≥ 0, c.S.γ - c.S.s 1 h ≤ ε + C * h) → G.ℓ 1 a b = 0 := by
  obtain ⟨t, ht, lt⟩ := exists_between c.S.t₁_lt
  obtain ⟨H, hH, l⟩ := c.S.exists_bound ht
  have m := c.S.bump_one_pos ht lt
  obtain ⟨κ, hκ, s⟩ := exists_between (lt_min (sub_pos.2 lt) (div_pos m hH))
  rw [lt_min_iff, lt_div_iff₀ hH] at s
  refine ⟨κ, hκ, _, m, fun a b ε C θ ha hb hθ r0 hρ e => ?_⟩
  have ρ0 : 0 < κ * (1 - a) := hρ.trans_le' (by positivity)
  have z := box_bump c ht (by linarith [c.S.γ_le_one, mul_nonneg hκ.le ha, s.1]) hθ (by positivity) r0 hρ e
  refine (mul_eq_zero_iff_left (pow_pos m 2).ne').1 ?_
  rw [← G.smul 1 a b m, mul_one, G.symm]
  refine ((G.mono le_rfl le_rfl ?_).trans_eq z).antisymm (G.nonneg ..)
  linarith [bump_le_add c.S ht ρ0.le hH.le (l 1), mul_lt_mul_of_pos_right s.2 (pos_of_mul_pos_right ρ0 hκ.le)]

end Thin

theorem box_eq_zero : ∀ a < 1, ∃ b > 0, GraphBoxes.ℓ c 1 a b = 0 := by
  intro a ha
  obtain ⟨κ, hκ, m, hm, z⟩ := Thin.exists_boxes c
  obtain ⟨ε, hε, s⟩ := exists_pos_mul_lt (mul_pos hκ (sub_pos.2 (max_lt ha one_pos))) 7
  obtain ⟨δ, hδ, l⟩ := c.S.exists_lt_s ((sub_lt_self _ hε).trans_eq c.S.s_one.symm)
  refine ⟨ε ^ 2 * δ / m, by positivity, ((G.mono le_rfl (le_max_left a 0) le_rfl).trans_eq (z _ _ ε δ⁻¹ (ε * δ)⁻¹ (le_max_right ..) (by positivity)
    (by positivity) (by positivity) (s.trans_eq' (by field_simp; ring)) fun h p => ?_)).antisymm (G.nonneg ..)⟩
  obtain e | e := le_total h δ
  · linarith [c.S.antitone_s 1 e, mul_nonneg (inv_nonneg.2 hδ.le) p]
  · linarith [c.S.γ_le_one, c.S.s_nonneg 1 h, (one_le_inv_mul₀ hδ).2 e]

theorem box_eq_zero_lipschitz : c.Lipschitz → ∃ C > 0, ∀ a b : ℝ, 0 ≤ a → a < 1 → C * b ≤ (1 - a) ^ 2 → GraphBoxes.ℓ c 1 a b = 0 := by
  intro lip
  obtain ⟨κ, hκ, m, hm, z⟩ := Thin.exists_boxes c
  obtain ⟨D, l⟩ := c.drift_le_mul lip
  obtain ⟨C, hC⟩ := exists_gt (max D 0)
  obtain ⟨hD, hC⟩ := max_lt_iff.1 hC
  refine ⟨25 * C * m / κ ^ 2, by positivity, fun a b ha a1 hb => ?_⟩
  have p := sub_pos.2 a1
  refine ((G.mono le_rfl le_rfl ((le_div_iff₀' (by positivity)).2 hb)).trans_eq (z _ _ 0 C (5 * C / (κ * (1 - a))) ha (by positivity)
    (by positivity) (by positivity) (by rw [zero_add]; field_simp; norm_num) fun h p => ?_)).antisymm (G.nonneg ..)
  obtain rfl | p := p.eq_or_lt
  · simp
  · simpa [c.s_eq, c.alg_of_expr c.expr_B] using (l h p).trans (mul_le_mul_of_nonneg_right hD.le p.le)

end GaussianFoundations.Rules
end
end

-- Motives/Crossings/Excess.lean
section
noncomputable section
namespace GaussianFoundations.Crossings
open Lin.Sub Sheaf Places Graphs Filter Topology MeasureTheory Set
open scoped ENNReal
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ]

theorem isClosed_induction_of_bdl {p : L.Sub ι → Prop} (X) (closed : IsClosed {X | p X}) (bdl : ∀ X, Bdl X → p X) : p X :=
  by
    refine closure_minimal ?_ closed (Degrees.dense X)
    exact fun _ h => bdl _ h

variable [Sheaves L] [Places L] {X X' Y Y' : L.Sub ι} {v : L.Place} {a b r r' : ℝ} {J : L.Place → ℝ}

theorem excAt_eq_sub (x : Bdl X) (y : Bdl Y) (v a) :
    excessAtDepth X Y v a = exc X Y - (tail (sheaf X ⊔ sheaf Y) v a - sheafCorank (sheaf X ⊔ sheaf Y)) := by
  rw [excAt_eq x y, sheafCorank, Hom.map_sup, sat_sheaf x, sat_sheaf y, exc]; ring

theorem excAt_mono (l : X ≤ X') (l' : Y' ≤ Y) : excessAtDepth X Y v a ≤ excessAtDepth X' Y' v a := by
  simpa [excess_eq_zero₂.2 l, excess_eq_zero₂.2 l'] using excessAtDepth_le X Y X' Y' v a

theorem excTo_mono (l : X ≤ X') (l' : Y' ≤ Y) : excessUpToDepth X Y v a ≤ excessUpToDepth X' Y' v a :=
  setIntegral_mono (integrableOn_excessAtDepth ..) (integrableOn_excessAtDepth ..) fun _ => excAt_mono l l'

theorem excTo_of_const (p : 0 ≤ a) (h : ∀ b ∈ Ioo 0 a, excessAtDepth X Y v b = r) : excessUpToDepth X Y v a = a * r := by
  rw [excessUpToDepth, integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo h]; simp [p]

theorem excTo_sub (X Y : L.Sub ι) (v) (p : 0 ≤ b) (l : b ≤ a) : excessUpToDepth X Y v a - excessUpToDepth X Y v b = ∫ x in b..a, excessAtDepth X Y v x := by
  rw [excessUpToDepth, excessUpToDepth, ← intervalIntegral.integral_of_le p, ← intervalIntegral.integral_of_le (p.trans l),
    intervalIntegral.integral_interval_sub_left (monotone_excAt ..).intervalIntegrable (monotone_excAt ..).intervalIntegrable]

theorem excTo_eq_zero : excessUpToDepth X Y v a = 0 ↔ ∀ b ∈ Ico 0 a, excessAtDepth X Y v b = 0 := by
  refine ⟨fun h b m => le_antisymm ?_ (excAt_nonneg ..), fun h => ?_⟩
  · have := intervalIntegral.integral_mono_on (μ := volume) m.2.le intervalIntegrable_const (monotone_excAt X Y v).intervalIntegrable
      fun x k => monotone_excAt X Y v k.1
    rw [← excTo_sub X Y v m.1 m.2.le, h, intervalIntegral.integral_const, smul_eq_mul] at this
    exact nonpos_of_mul_nonpos_right (this.trans (by simp)) (sub_pos.2 m.2)
  · obtain l | l := le_total a 0
    exacts [excessUpToDepth_of_nonpos _ _ _ l, (excTo_of_const l fun b m => h b ⟨m.1.le, m.2⟩).trans (mul_zero _)]

theorem excTo_of_le (l : X ≤ Y) : excessUpToDepth X Y v a = 0 :=
  excTo_eq_zero.2 fun _ _ => ((excessAt_le_excess ..).trans (excess_eq_zero₂.2 l).le).antisymm (excAt_nonneg ..)

theorem excTo_triangle (X Y Y' : L.Sub ι) (v a) : excessUpToDepth X Y' v a ≤ excessUpToDepth X Y v a + excessUpToDepth Y Y' v a := by
  obtain l | p := le_total a 0; simp [excessUpToDepth_of_nonpos _ _ _ l]
  refine isClosed_induction_of_bdl (p := fun X => excessUpToDepth X Y' v a ≤ excessUpToDepth X Y v a + excessUpToDepth Y Y' v a) X (by apply isClosed_le <;> (have ce := @Graphs.continuous_excAt.{0}; have co := @Graphs.continuous_excessUpToDepth.{0}; have ex := @continuous_excess₃.{0,0}; have cp := @Emb.continuous; fun_prop)) fun X x => ?_
  refine isClosed_induction_of_bdl (p := fun Y => excessUpToDepth X Y' v a ≤ excessUpToDepth X Y v a + excessUpToDepth Y Y' v a) Y (by apply isClosed_le <;> (have ce := @Graphs.continuous_excAt.{0}; have co := @Graphs.continuous_excessUpToDepth.{0}; have ex := @continuous_excess₃.{0,0}; have cp := @Emb.continuous; fun_prop)) fun Y y => ?_
  refine isClosed_induction_of_bdl (p := fun Y' => excessUpToDepth X Y' v a ≤ excessUpToDepth X Y v a + excessUpToDepth Y Y' v a) Y' (by apply isClosed_le <;> (have ce := @Graphs.continuous_excAt.{0}; have co := @Graphs.continuous_excessUpToDepth.{0}; have ex := @continuous_excess₃.{0,0}; have cp := @Emb.continuous; fun_prop)) fun Y' y' => ?_
  rw [excTo_eq x y v p, excTo_eq x y' v p, excTo_eq y y' v p]
  linarith [lenTo_sup_sub_le (le_sup_right (a := sheaf X) (b := sheaf Y)) (sheaf Y') v a, lenTo_sheaf y v p,
    lenTo_mono (sup_le_sup_right (le_sup_left (a := sheaf X) (b := sheaf Y)) (sheaf Y')) v (le_refl a)]

def Clean (X Y : L.Sub ι) (v : L.Place) : Prop := exc X Y ≤ excessAtDepth X Y v 0

namespace Clean

theorem excessAtDepth_eq_of_clean (h : Clean X Y v) (a) : excessAtDepth X Y v a = exc X Y := (excessAt_le_excess ..).antisymm <| h.trans <|
  (le_total a 0).elim (fun l => (excessAtDepth_of_nonpos _ _ _ l).ge) (monotone_excAt _ _ _ ·)

theorem excessUpToDepth_eq_of_clean (h : Clean X Y v) (p : 0 ≤ a) : excessUpToDepth X Y v a = a * exc X Y := excTo_of_const p fun _ _ => h.excessAtDepth_eq_of_clean _

theorem symm (h : Clean X Y v) : Clean Y X v := by unfold Clean at *; rw [excessAtDepth_swap, excess_swap₂]; linarith

theorem of_le (l : X ≤ Y) : Clean X Y v := by simp [Clean, excess_eq_zero₂.2 l]

theorem excTo_inf (h : Clean Y Y' v) (X a) : Graphs.excessUpToDepth X (Y ⊓ Y') v a ≤ Graphs.excessUpToDepth X Y v a + Graphs.excessUpToDepth X Y' v a := by
  obtain l | p := le_total a 0; simp [excessUpToDepth_of_nonpos _ _ _ l]
  suffices Graphs.excessUpToDepth X (Y ⊓ Y') v a + Graphs.excessUpToDepth Y Y' v a ≤ Graphs.excessUpToDepth X Y v a + Graphs.excessUpToDepth X Y' v a + a * exc Y Y' by linarith [h.excessUpToDepth_eq_of_clean p]
  refine isClosed_induction_of_bdl (p := fun X => Graphs.excessUpToDepth X (Y ⊓ Y') v a + Graphs.excessUpToDepth Y Y' v a ≤ Graphs.excessUpToDepth X Y v a + Graphs.excessUpToDepth X Y' v a + a * exc Y Y') X (by apply isClosed_le <;> (have ce := @Graphs.continuous_excAt.{0}; have co := @Graphs.continuous_excessUpToDepth.{0}; have ex := @continuous_excess₃.{0,0}; have cp := @Emb.continuous; fun_prop)) fun X x => ?_
  refine isClosed_induction_of_bdl (p := fun Y => Graphs.excessUpToDepth X (Y ⊓ Y') v a + Graphs.excessUpToDepth Y Y' v a ≤ Graphs.excessUpToDepth X Y v a + Graphs.excessUpToDepth X Y' v a + a * exc Y Y') Y (by apply isClosed_le <;> (have ce := @Graphs.continuous_excAt.{0}; have co := @Graphs.continuous_excessUpToDepth.{0}; have ex := @continuous_excess₃.{0,0}; have cp := @Emb.continuous; fun_prop)) fun Y y => ?_
  refine isClosed_induction_of_bdl (p := fun Y' => Graphs.excessUpToDepth X (Y ⊓ Y') v a + Graphs.excessUpToDepth Y Y' v a ≤ Graphs.excessUpToDepth X Y v a + Graphs.excessUpToDepth X Y' v a + a * exc Y Y') Y' (by apply isClosed_le <;> (have ce := @Graphs.continuous_excAt.{0}; have co := @Graphs.continuous_excessUpToDepth.{0}; have ex := @continuous_excess₃.{0,0}; have cp := @Emb.continuous; fun_prop)) fun Y' y' => ?_
  rw [excTo_eq x y v p, excTo_eq x y' v p, excTo_eq y y' v p, excTo_eq x (Bdl.inf y y') v p, excess_eq_rank_sub_rank_inf₂, sheaf_inf y y']
  linarith [lenTo_sup_add_inf (sheaf X ⊔ sheaf Y) (sheaf X ⊔ sheaf Y') v a,
    lenTo_mono (sup_inf_le (a := sheaf X) (b := sheaf Y) (c := sheaf Y')) v (le_refl a),
    lenTo_mono (sup_le_sup (le_sup_right (a := sheaf X) (b := sheaf Y)) (le_sup_right (a := sheaf X) (b := sheaf Y'))) v (le_refl a)]

theorem excTo_sup (h : Clean X X' v) (Y a) : Graphs.excessUpToDepth (X ⊔ X') Y v a ≤ Graphs.excessUpToDepth X Y v a + Graphs.excessUpToDepth X' Y v a := by
  obtain l | p := le_total a 0; simp [excessUpToDepth_of_nonpos _ _ _ l]
  suffices Graphs.excessUpToDepth (X ⊔ X') Y v a + Graphs.excessUpToDepth X X' v a ≤ Graphs.excessUpToDepth X Y v a + Graphs.excessUpToDepth X' Y v a + a * exc X X' by linarith [h.excessUpToDepth_eq_of_clean p]
  refine isClosed_induction_of_bdl (p := fun X => Graphs.excessUpToDepth (X ⊔ X') Y v a + Graphs.excessUpToDepth X X' v a ≤ Graphs.excessUpToDepth X Y v a + Graphs.excessUpToDepth X' Y v a + a * exc X X') X (by apply isClosed_le <;> (have ce := @Graphs.continuous_excAt.{0}; have co := @Graphs.continuous_excessUpToDepth.{0}; have ex := @continuous_excess₃.{0,0}; have cp := @Emb.continuous; fun_prop)) fun X x => ?_
  refine isClosed_induction_of_bdl (p := fun Y => Graphs.excessUpToDepth (X ⊔ X') Y v a + Graphs.excessUpToDepth X X' v a ≤ Graphs.excessUpToDepth X Y v a + Graphs.excessUpToDepth X' Y v a + a * exc X X') Y (by apply isClosed_le <;> (have ce := @Graphs.continuous_excAt.{0}; have co := @Graphs.continuous_excessUpToDepth.{0}; have ex := @continuous_excess₃.{0,0}; have cp := @Emb.continuous; fun_prop)) fun Y y => ?_
  refine isClosed_induction_of_bdl (p := fun X' => Graphs.excessUpToDepth (X ⊔ X') Y v a + Graphs.excessUpToDepth X X' v a ≤ Graphs.excessUpToDepth X Y v a + Graphs.excessUpToDepth X' Y v a + a * exc X X') X' (by apply isClosed_le <;> (have ce := @Graphs.continuous_excAt.{0}; have co := @Graphs.continuous_excessUpToDepth.{0}; have ex := @continuous_excess₃.{0,0}; have cp := @Emb.continuous; fun_prop)) fun X' x' => ?_
  have b := Bdl.sup x x'
  have := lenTo_sup_sub_le (le_sup_right (a := sheaf X) (b := sheaf Y)) (sheaf X') v a
  rw [sup_right_comm, sup_comm (sheaf Y)] at this
  rw [excTo_eq x y v p, excTo_eq x x' v p, excTo_eq x' y v p, excTo_eq b y v p, exc]
  linarith [lenTo_sup_sub_le (sup_le (sheaf_mono b le_sup_left) (sheaf_mono b le_sup_right)) (sheaf Y) v a, lenTo_sheaf y v p, lenTo_sheaf b v p]

theorem excTo_cut {T} (h : Clean Y T v) (X a) : Graphs.excessUpToDepth (X ⊓ T) (Y ⊓ T) v a ≤ Graphs.excessUpToDepth X Y v a := by
  grw [h.excTo_inf, excTo_of_le (inf_le_right (b := T)), add_zero, excTo_mono inf_le_left le_rfl]

theorem excTo_cut_eq {T} (h : Clean (X ⊓ Y) T v) (e : X ⊓ Y ⊔ T = ⊤) (a) : Graphs.excessUpToDepth (X ⊓ T) (Y ⊓ T) v a = Graphs.excessUpToDepth X Y v a := by
  have h₁ : Clean Y T v := .trans (by rw [exc, exc, e]; gcongr; simp; exact rk_le_card _) (h.trans (excAt_mono inf_le_right le_rfl))
  have h₂ : Clean (X ⊓ Y) (X ⊓ T) v := .trans (by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; gcongr 2; apply rk_mono; order) (h.trans (excAt_mono le_rfl inf_le_right))
  have := h₂.excTo_sup Y a
  rw [excTo_of_le (inf_le_right (b := Y)), zero_add] at this
  refine (h₁.excTo_cut X a).antisymm (.trans (excTo_mono ?_ le_rfl) (this.trans (excTo_mono le_rfl inf_le_left)))
  rw [inf_comm X T, ← sup_inf_assoc_of_le _ inf_le_left, e, top_inf_eq]

end Clean

theorem excMod_of_clean (p : 0 ≤ᵐ[volume] J) (h : ∀ᵐ v, 0 < J v → Clean X Y v) : excMod J X Y = exc X Y * ∫ v, J v := by
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [p, h] with v (p : 0 ≤ J v) h
  obtain z | z := p.eq_or_lt
  · simp [← z]
  · rw [(h z).excessUpToDepth_eq_of_clean p, mul_comm]

theorem excAt_of_excTo {X' Y' : L.Sub κ} (h : ∀ a, r * excessUpToDepth X Y v a = r' * excessUpToDepth X' Y' v a) (a) : r * excessAtDepth X Y v a = r' * excessAtDepth X' Y' v a := by
  wlog p : 0 ≤ a
  · rw [excessAtDepth_of_nonpos X _ _ (le_of_not_ge p), excessAtDepth_of_nonpos X' _ _ (le_of_not_ge p)]; exact this h 0 le_rfl
  exact (uniqueDiffWithinAt_Ici a).eq_deriv _ ((hasDerivWithinAt_excessUpToDepth X Y v p).const_mul r)
    (by simpa only [h] using (hasDerivWithinAt_excessUpToDepth X' Y' v p).const_mul r')

theorem continuous_lenTo_left (F : L.Sheaf ι) (p : 0 ≤ a) : Continuous (lenTo F · a) := by
  have n (e : ℝ≥0∞) : min e (.ofReal a) < ∞ := (min_le_right ..).trans_lt ENNReal.ofReal_lt_top
  have c : Continuous fun e : ℝ≥0∞ => (min e (.ofReal a)).toReal := ENNReal.continuousOn_toReal.comp_continuous (by fun_prop) fun e => (n e).ne
  refine ((continuous_const (y := Nat.card ι * a)).sub (continuous_law F c)).congr fun v => ?_
  have := (lenTo_le_rk F v p).trans (mul_le_mul_of_nonneg_right (rk_le_card _) p)
  rw [Pi.sub_apply, integral_toReal (by fun_prop) (.of_forall n), lintegral_min_law F v p, ENNReal.toReal_ofReal (sub_nonneg.2 this), sub_sub_cancel]

theorem continuous_excTo_place (X Y : L.Sub ι) (a) : Continuous (excessUpToDepth X Y · a) := by
  obtain l | p := le_total a 0; simp [excessUpToDepth_of_nonpos _ _ _ l, continuous_const]
  refine continuous_of_uniform_approx_of_continuous fun u m => ?_
  obtain ⟨ε, hε, h⟩ := Metric.mem_uniformity_dist.1 m
  obtain ⟨δ, q, l⟩ := exists_pos_mul_lt hε (2 * a)
  obtain ⟨X', x, d⟩ := Degrees.dense.exists_dist_lt X q
  obtain ⟨Y', y, d'⟩ := Degrees.dense.exists_dist_lt Y q
  refine ⟨(excessUpToDepth X' Y' · a), ?_, fun v => h ?_⟩
  · simp only [excTo_eq x y _ p]; exact (continuous_lenTo_left _ p).sub continuous_const
  · have h₁ := excessUpToDepth_le X Y X' Y' v p; have h₂ := excessUpToDepth_le X' Y' X Y v p
    grw [excess_le_dist₂, excess_le_dist₂] at h₁ h₂
    grw [dist_comm Y', d.le, d'.le] at h₁; grw [dist_comm X', d.le, d'.le] at h₂
    exact abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩

theorem excAt_move (g) (X Y : L.Sub ι) (v a) : excessAtDepth (perm g X) (perm g Y) v a = excessAtDepth X Y v a := by
  refine isClosed_induction_of_bdl (p := fun X => excessAtDepth (perm g X) (perm g Y) v a = excessAtDepth X Y v a) X (by apply isClosed_eq <;> (have ce := @Graphs.continuous_excAt.{0}; have co := @Graphs.continuous_excessUpToDepth.{0}; have ex := @continuous_excess₃.{0,0}; have cp := @Emb.continuous; fun_prop)) fun X x => ?_
  refine isClosed_induction_of_bdl (p := fun Y => excessAtDepth (perm g X) (perm g Y) v a = excessAtDepth X Y v a) Y (by apply isClosed_eq <;> (have ce := @Graphs.continuous_excAt.{0}; have co := @Graphs.continuous_excessUpToDepth.{0}; have ex := @continuous_excess₃.{0,0}; have cp := @Emb.continuous; fun_prop)) fun Y y => ?_
  rw [excAt_eq x y, excAt_eq (by simpa) (by simpa), ← move_sheaf, ← move_sheaf, ← Hom.map_sup, tail_move, Emb.rk_eq]

theorem excAt_pack {Φ : L.Sub (ι ⊕ Unit)} (h : IsPacking Φ) (n : Neutral Φ) (x : Bdl X) (y : Bdl Y) (i : Indep X Φ) (j : Indep Y Φ) (v a) :
    excessAtDepth (pack Φ X) (pack Φ Y) v a = excessAtDepth X Y v a / Nat.card ι := by
  have b {X : L.Sub ι} (x : Bdl X) := Bdl.pack n.1 x
  have e {X : L.Sub ι} (x : Bdl X) (k : Indep X Φ) : sheaf (pack Φ X) = pack (sheaf Φ) (sheaf X) := by
    simpa [x, n.1] using (sheaf_sat_eq_iff (F := pack (sheaf Φ) (sheaf X))).2 (by simp [h.height_pack n (apart_sheaf k), x, n.1, h.ht_pack n x k])
  have ap := (apart_sheaf i).sup_left (apart_sheaf j)
  have : sheaf (pack Φ X) ⊔ sheaf (pack Φ Y) = pack (sheaf Φ) (sheaf X ⊔ sheaf Y) := Sheaf.eq_of_le
    (by rw [e x i, e y j]; exact sup_le (pack_mono le_sup_left) (pack_mono le_sup_right))
    (by simp [x, y, b, n.1, h.packs.pack_sup i.base j.base]) (by
      rw [h.height_pack n ap, height_sheaf_sup x y, height_sheaf_sup (b x) (b y), ← h.packs.pack_inf,
        h.ht_pack n x i, h.ht_pack n y j, h.ht_pack n (Bdl.inf x y) (i.inf_left j), sub_div, add_div])
  rw [excAt_eq x y, excAt_eq (b x) (b y), this, h.tail_pack n ap, h.rk_pack j, Nat.card_unique, Nat.cast_one]
  have : Nonempty ι := h.nonempty
  have : (0 : ℝ) < Nat.card ι := mod_cast Nat.card_pos
  field_simp

theorem excAt_of_excMod {Z : Flow} (c : Curve L Z) {X' Y' : L.Sub ι} (x : (c.Reg ⊓ Bdl) X) (y : (c.Reg ⊓ Bdl) Y) (x' : (c.Reg ⊓ Bdl) X')
    (y' : (c.Reg ⊓ Bdl) Y') (p : 0 < r) (p' : 0 < r') (e : r * exc X Y = r' * exc X' Y')
    (h : ∀ J, c.Regular J → r * excMod J X Y = r' * excMod J X' Y') (v a) : r * excessAtDepth X Y v a = r' * excessAtDepth X' Y' v a := by
  have quant {X Y : L.Sub ι} {r t : ℝ} (x : (c.Reg ⊓ Bdl) X) (y : (c.Reg ⊓ Bdl) Y) (p : 0 < r) (l : t < r * exc X Y) :
      ∃ J, c.Regular J ∧ ∀ᵐ v, ∀ a ≥ 0, a < J v ↔ r * excessAtDepth X Y v a < t := by
    have l := lt_add_of_pos_right (sheafCorank (sheaf X ⊔ sheaf Y)) (sub_pos.2 ((div_lt_iff₀' p).2 l))
    refine ⟨_, c.C.regularLaws.quantile (Class.sup _ (images_sheaf x.1) (images_sheaf y.1)) l, ?_⟩
    filter_upwards [ae_lt_quantile_iff (sheaf X ⊔ sheaf Y)] with v h a q
    rw [h _ l a q, ← lt_div_iff₀' p, excAt_eq_sub x.2 y.2]; constructor <;> intro <;> linarith
  have key {X Y X' Y' : L.Sub ι} {r r' : ℝ} (x : (c.Reg ⊓ Bdl) X) (y : (c.Reg ⊓ Bdl) Y) (x' : (c.Reg ⊓ Bdl) X') (y' : (c.Reg ⊓ Bdl) Y')
      (p : 0 < r) (p' : 0 < r') (e : r * exc X Y = r' * exc X' Y') (h : ∀ J, c.Regular J → r * excMod J X Y = r' * excMod J X' Y') :
      ∀ᵐ v, ∀ a ≥ 0, r' * excessAtDepth X' Y' v a ≤ r * excessAtDepth X Y v a := by
    suffices ∀ t : ℚ, ∀ᵐ v, t < r * exc X Y → ∀ a ≥ 0, r * excessAtDepth X Y v a < t → r' * excessAtDepth X' Y' v a < t by
      filter_upwards [ae_all_iff.2 this] with v h a q
      by_contra! l
      obtain ⟨t, l, l'⟩ := exists_rat_btwn l
      exact l'.not_gt (h t (l'.trans_le (by grw [e, excessAt_le_excess])) a q l)
    refine fun t => eventually_imp_distrib_left.2 fun l => ?_
    obtain ⟨J, j, k⟩ := quant x y p l; obtain ⟨J', j', k'⟩ := quant x' y' p' (l.trans_eq e)
    have m := c.C.regularLaws.inf j j'
    have i {J} (j : c.Regular J) := ((integrable_excessUpToDepth X' Y' j.integrable).const_mul r').sub ((integrable_excessUpToDepth X Y j.integrable).const_mul r)
    have z {J} (j : c.Regular J) : ∫ v, (r' * excessUpToDepth X' Y' v (J v) - r * excessUpToDepth X Y v (J v)) = 0 := by
      rw [integral_sub ((integrable_excessUpToDepth _ _ j.integrable).const_mul _) ((integrable_excessUpToDepth _ _ j.integrable).const_mul _),
        integral_const_mul, integral_const_mul]; exact sub_eq_zero.2 (h J j).symm
    have lt : ∀ᵐ v, J' v < J v → r' * excessUpToDepth X' Y' v (J' v) - r * excessUpToDepth X Y v (J' v) < r' * excessUpToDepth X' Y' v (J v) - r * excessUpToDepth X Y v (J v) := by
      filter_upwards [k, k', j'.nonneg] with v k k' (n : 0 ≤ J' v) l
      have i (X Y : L.Sub ι) r := ((monotone_excAt X Y v).intervalIntegrable (μ := volume) (a := J' v) (b := J v)).const_mul r
      have := intervalIntegral.intervalIntegral_pos_of_pos_on ((i X' Y' r').sub (i X Y r)) (fun a m => sub_pos.2 <|
        ((k a (n.trans m.1.le)).1 m.2).trans_le (not_lt.1 (mt (k' a (n.trans m.1.le)).2 m.1.not_gt))) l
      rw [intervalIntegral.integral_sub (i ..) (i ..), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        ← excTo_sub _ _ _ n l.le, ← excTo_sub _ _ _ n l.le] at this
      linarith
    have eq := (integral_eq_iff_of_ae_le (i m) (i j) (lt.mono fun v h => by
      obtain l | l := le_or_gt (J v) (J' v)
      · simp [l]
      · simpa only [Pi.sub_apply, Pi.inf_apply, min_eq_right l.le] using (h l).le)).1 ((z m).trans (z j).symm)
    filter_upwards [k, k', lt, eq] with v k k' lt eq a q l
    refine (k' a q).1 (((k a q).2 l).trans_le (not_lt.1 fun l => (lt l).ne ?_))
    simpa only [Pi.sub_apply, Pi.inf_apply, min_eq_right l.le] using eq
  refine excAt_of_excTo (fun a => congrFun ((((continuous_excTo_place X Y a).const_mul r).ae_eq_iff_eq volume
    ((continuous_excTo_place X' Y' a).const_mul r')).1 ?_) v) a
  filter_upwards [key x y x' y' p p' e h, key x' y' x y p' p e.symm fun J j => (h J j).symm] with v h h'
  simp only [excessUpToDepth, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioc fun a m => (h' a m.1.le).antisymm (h a m.1.le)

end GaussianFoundations.Crossings
end
end

-- CurveSquare/Curve/DistantTranslates.lean
section
noncomputable section
namespace GaussianFoundations.Rules
open Lin.Sub Sheaf Places Graphs Filter Topology MeasureTheory GaussianFoundations.Flow
variable {L : Lin} {Z : Flow} {ι : Type} [Finite ι] {A B X Y : L.Sub ι} {α : Z → ℝ} {δ ε : ℝ}

theorem Mixed.normal [Ranked L] {P : Class L} {Φ} (h : Mixed P Φ) : ∃ (κ : Type) (_ : Finite κ) (A B : L.Sub κ) (f : Mat κ Unit), P A ∧ P B ∧
    ∀ (Q : Class L) (e : PartialRankEmbedding Q L), Q B → Φ (e ·) = (A ⊓ e B).map f := by
  have split {Q : Class L} {ι κ : Type} [Finite ι] [Finite κ] {B : L.Sub ι} {B' : L.Sub κ} (h : Q (B.prod B')) : Q B ∧ Q B' :=
    ⟨by simpa using Q.map (f := .fst) h, by simpa using Q.map (f := .snd) h⟩
  induction h with
  | @fixed A a => exact ⟨Unit, inferInstance, A, ⊤, 1, a, by simp⟩
  | @moved B b => exact ⟨Unit, inferInstance, ⊤, B, 1, by simpa⟩
  | inf _ _ h h' =>
    obtain ⟨κ, _, A, B, f, a, b, h⟩ := h; obtain ⟨κ', _, A', B', f', a', b', h'⟩ := h'
    refine ⟨_, inferInstance, A.prod A' ⊓ Lin.Sub.ker (f.comp .fst - f'.comp .snd), B.prod B', f.comp .fst, by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), fun Q e m => ?_⟩
    dsimp only; rw [h Q e (split m).1, h' Q e (split m).2, e.map_prod (split m).1 (split m).2]
    apply GaussianFoundations.Lin.Sub.ext; intro z; constructor
    · rintro ⟨⟨x, hx, rfl⟩, x', hx', e⟩
      exact ⟨Sum.elim x x', ⟨⟨by simpa using ⟨hx.1, hx'.1⟩, by simp [e]⟩, by simpa using ⟨hx.2, hx'.2⟩⟩, by simp⟩
    · rintro ⟨x, ⟨⟨a, k⟩, b⟩, rfl⟩
      exact ⟨⟨_, ⟨a.1, b.1⟩, by simp⟩, _, ⟨a.2, b.2⟩, .symm (by simpa [sub_eq_zero] using k)⟩
  | sup _ _ h h' =>
    obtain ⟨κ, _, A, B, f, a, b, h⟩ := h; obtain ⟨κ', _, A', B', f', a', b', h'⟩ := h'
    refine ⟨_, inferInstance, A.prod A', B.prod B', f.comp .fst + f'.comp .snd, by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), fun Q e m => ?_⟩
    dsimp only; rw [h Q e (split m).1, h' Q e (split m).2, e.map_prod (split m).1 (split m).2]
    apply GaussianFoundations.Lin.Sub.ext; intro z; rw [Lin.Sub.mem_sup]; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨x', hx', rfl⟩, rfl⟩
      exact ⟨Sum.elim x x', ⟨by simpa using ⟨hx.1, hx'.1⟩, by simpa using ⟨hx.2, hx'.2⟩⟩, by simp⟩
    · rintro ⟨x, ⟨a, b⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨a.1, b.1⟩, rfl⟩, _, ⟨_, ⟨a.2, b.2⟩, rfl⟩, by simp⟩

theorem exists_spread {p : Z → Prop} (h : ∃ᶠ u in cocompact Z, p u) : ∃ u : ℕ → Z, (∀ n, p (u n)) ∧ Pairwise fun m n => 2 < dist (u m) (u n) := by
  obtain ⟨u, p, d⟩ := exists_seq_of_forall_finset_exists p (fun x y => 2 < dist x y) fun s _ =>
    (h.and_eventually (s.eventually_all.2 fun x _ => (tendsto_dist_left_cocompact_atTop x).eventually_gt_atTop 2)).exists
  exact ⟨u, p, fun m n h => h.lt_or_gt.elim (d m n) fun l => (d n m l).trans_eq (dist_comm ..)⟩

instance : NoncompactSpace Z := Z.isometry_real.isClosedEmbedding.noncompactSpace

variable [World L] [Sheaves L] [Places L] {J : L.Place → ℝ}

theorem lenOver_eq (i : Integrable J) (p : 0 ≤ᵐ[volume] J) (x : Bdl X) (y : Bdl Y) : lenOver J (sheaf X) Y = excMod J X Y := by
  rw [excMod_eq i p x y, lenOver, lenMod_sheaf p y]

theorem lenOver_comm (p : 0 ≤ᵐ[volume] J) (x : Bdl X) (y : Bdl Y) (r : rk X = rk Y) : lenOver J (sheaf X) Y = lenOver J (sheaf Y) X := by
  rw [lenOver, lenOver, lenMod_sheaf p x, lenMod_sheaf p y, r, sup_comm]

variable [RegularDivisors L] (c : Curve L Z) [MovingDivisors c] [Graphs c]

omit [RegularDivisors L] in
theorem exists_thin (p : 0 < δ) : ∃ α : Z → ℝ, Thin δ 1 α ∧ 0 < mass α := by
  refine ⟨(Metric.closedBall 1 δ).indicator fun _ => δ, ⟨.const measurableSet_closedBall Metric.isBounded_closedBall p.le,
    fun _ => Set.indicator_apply_le' (fun _ => le_rfl) fun _ => p.le, Set.mem_of_indicator_ne_zero⟩, ?_⟩
  rw [mass, integral_indicator_const _ measurableSet_closedBall]
  exact mul_pos (ENNReal.toReal_pos (Metric.measure_closedBall_pos _ _ p).ne' measure_closedBall_lt_top.ne) p

omit [RegularDivisors L] in
theorem scattered (y : c.Point) (h : ∀ {σ}, α σ ≠ 0 → dist σ 1 ≤ 1) {u : ℕ → Z} (d : Pairwise fun m n => 2 < dist (u m) (u n)) :
    Scattered fun n => y.graph (Z.shift (u n) α) := fun m n e => .of_forall fun v => by
  by_contra! z
  have k {n} (z : y.graph (Z.shift (u n) α) v ≠ 0) : dist (y.offset v) (u n) ≤ 1 := by
    rw [← dist_mul_right _ _ (u n)⁻¹, mul_inv_cancel]; exact h (right_ne_zero_of_mul z)
  linarith [d e, k z.1, k z.2, dist_triangle_left (u m) (u n) (y.offset v)]

omit [RegularDivisors L] in
theorem hasManyDisjointDivisors_sheaves : HasManyDisjointDivisors c.CurveSheaves := fun t p => by
  obtain ⟨y, f⟩ := (Curve.fine (c := c)).exists
  obtain ⟨α, thin, m⟩ := exists_thin (Z := Z) one_pos
  obtain ⟨u, -, d⟩ := exists_spread (Z := Z) (p := fun _ => True) (.of_forall fun _ => trivial)
  have q n := (thin.1.smul (div_pos p m).le).shift (u n)
  refine ⟨_, scattered c y (α := (t / mass α) • α) (fun z => thin.3 (right_ne_zero_of_mul z)) d, fun n => ⟨?_, f.regular (q n)⟩⟩
  rw [f.integral_graph (q n).2.1, ← mass, mass_shift, mass_smul]; field_simp

theorem still (a : c.Alg A) (hε : 0 < ε) : ∃ δ > 0, ∀ α, Thin δ 1 α → ∀ᶠ y : c.Point in c.generic, ∀ u,
    excMod (y.graph (Z.shift u α)) A (y (c.tr u A)) ≤ ε * mass α := by
  obtain ⟨δ, p, h⟩ := c.exists_drift_le a hε
  refine ⟨δ / 2, half_pos p, fun α thin => ?_⟩
  filter_upwards [Curve.fine, c.eventually_smul (c.excMod_graph_le a a thin.1 fun σ z =>
    h _ (by rw [← dist_inv_inv, inv_inv, inv_one]; linarith [thin.3 z.ne']) _ (by linarith [thin.2 σ]))] with y f k u
  rw [← excMod_congr (f.graph_shift u α)]; exact k u

theorem eventually_abs_exc_tr_sub_le (a : c.Alg A) (k : Bdl A) (b : c.Alg B) (hε : 0 < ε) :
    ∀ᶠ y : c.Point in c.generic, ∀ᶠ u in cocompact Z, |exc A (c.tr u B) - exc A (y B)| ≤ 2 * ε := by
  obtain ⟨δ, p, h⟩ := still c a hε
  obtain ⟨α, thin, m⟩ := exists_thin (Z := Z) (lt_min p one_pos)
  filter_upwards [Curve.fine, h α (thin.mono (min_le_left ..)), c.eventually_dom a, c.eventually_dom b] with y f h da db
  have q := thin.1.shift
  have i u := f.integrable_graph (q u).2; have pos u := y.ae_graph_nonneg (q u)
  have deg u : ∫ v, y.graph (Z.shift u α) v = mass α := (f.integral_graph (q u).2.1).trans (mass_shift u)
  replace h u := (lenOver_eq (i u) (pos u) k (y.isBundle_point_apply _)).trans_le (h u)
  have e u : lenOver (y.graph (Z.shift u⁻¹ α)) (sheaf (y (c.tr u⁻¹ A))) (y B) = mass α * exc A (c.tr u B) := by
    rw [← (c.tr u⁻¹).exc_apply_apply a (c.alg_tr u b), c.tr_tr, mul_inv_cancel, c.tr_one, ← y.emb.exc_apply_apply (y.dom_tr _ da) db, lenOver,
      ← sheaf_sup (y.neutral _) (y.neutral _), lenMod_sheaf (pos _) (y.isBundle_point_apply _), lenMod_sheaf (pos _) (Bdl.sup (y.isBundle_point_apply _) (y.isBundle_point_apply _)), deg, exc]; ring
  have up u : exc A (c.tr u B) - exc A (y B) ≤ ε := by
    have t := lenOver_triangle (i u⁻¹) (sheaf (y (c.tr u⁻¹ A))) A (y B)
    rw [e, lenOver_comm (pos _) (y.isBundle_point_apply _) k (by rw [y.emb.rk_eq (y.dom_tr _ da), c.rk_tr]), lenOver_eq (i _) (pos _) k (y.isBundle_point_apply B)] at t
    exact le_of_mul_le_mul_left (by linarith [h u⁻¹, deg _ ▸ excMod_le_exc_mul_integral (i u⁻¹) (pos _) A (y B)]) m
  suffices ∀ᶠ u in cocompact Z, -(2 * ε) ≤ exc A (c.tr u B) - exc A (y B) from this.mono fun u h => abs_le.2 ⟨h, by linarith [up u]⟩
  by_contra! bad
  obtain ⟨u, bad, d⟩ := exists_spread bad
  obtain ⟨n, big⟩ := exists_lt_nsmul (mul_pos m hε) (ht A + ht (y B))
  have := sum_integral_mul_excess_le_height (scattered c y (thin.mono (min_le_right ..)).3 (u := fun n => (u n)⁻¹) (by simpa using d)) (fun _ => i _) (fun _ => pos _)
    (.range n) (sheaf A) (y.isBundle_point_apply B)
  simp only [deg, sat_sheaf k, height_sheaf k] at this
  refine big.not_ge (le_trans ?_ this)
  nth_rw 1 [← Finset.card_range n]
  exact Finset.card_nsmul_le_sum _ _ _ fun j _ => by
    nlinarith [lenOver_triangle (i (u j)⁻¹) (sheaf A) (y (c.tr (u j)⁻¹ A)) (y B), e (u j), h (u j)⁻¹, bad j]

theorem distant_inf (a : c.Alg A) (b : c.Alg B) :
    ∀ᶠ y : c.Point in c.generic, Tendsto (fun u => rk (A ⊓ c.tr u B)) (cocompact Z) (𝓝 (rk (A ⊓ y B))) := by
  have p (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := by positivity
  choose X x near using fun n => Metric.mem_closure_iff.1 a _ (p n)
  filter_upwards [eventually_countable_forall.2 fun n => eventually_abs_exc_tr_sub_le c (c.alg_of_expr (x n)) (c.isBundle_of_expr (x n)) b (p n)] with y h
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨n, small⟩ := exists_nat_one_div_lt (div_pos hε three_pos)
  filter_upwards [h n] with u h
  have := near n
  rw [dist_eq_excess_add_excess] at this; rw [abs_le] at h; rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [excess_eq_rank_sub_rank_inf₂ A (y B), excess_eq_rank_sub_rank_inf₂ A (c.tr u B), excess_triangle₄ A (X n) (y B), excess_triangle₄ A (X n) (c.tr u B),
    excess_triangle₄ (X n) A (y B), excess_triangle₄ (X n) A (c.tr u B), h.1, h.2]

theorem distant {Φ} (h : Mixed c.Alg Φ) :
    ∀ᶠ y : c.Point in c.generic, Tendsto (fun u => rk (Φ fun X => c.tr u X)) (cocompact Z) (𝓝 (rk (Φ fun X => y X))) := by
  obtain ⟨κ, _, A, B, f, a, b, e⟩ := h.normal
  filter_upwards [distant_inf c a b, distant_inf c (A := A ⊓ Lin.Sub.ker f) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) b, c.eventually_dom b] with y t t' d
  have r X : rk ((A ⊓ X).map f) = rk (A ⊓ X) - rk (A ⊓ Lin.Sub.ker f ⊓ X) := by rw [inf_right_comm]; linarith [rk_exact f (A ⊓ X)]
  simpa only [e _ (c.tr _) b, e _ y.emb d, r] using t.sub t'

end GaussianFoundations.Rules
end
end

-- CurveSquare/Curve/Square.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf Places Graphs Filter Topology MeasureTheory Rules
variable {L : Lin} [World L] {Z : Flow}

theorem Class.Ample.hasSteps {P Q : Class L} (a : Q.Ample) (n : Q ≤ Neutral) (l : Q ≤ P) (c : P.IsCopyClosedClass)
    (h : ∀ Y' Y : L.Sub Unit, P Y' → P Y → IsSubbundlePair Y' Y → ∀ a, P (step Y' Y a)) : P.HasSteps := fun ι _ Y' Y s y' y t => by
  obtain _ | _ := isEmpty_or_nonempty ι
  · convert y; apply GaussianFoundations.Lin.Sub.ext; intro x; simp [Subsingleton.elim x 0]
  obtain ⟨S, cS, o', o⟩ := Site.exists_large ((eventually_on Y').and (eventually_on Y))
  obtain ⟨Φ, p, q, oΦ⟩ := a.exists_packing ι cS
  have := P.unpack (l q) (h _ _ (P.pack (l q) y') (P.pack (l q) y) ⟨Bdl.pack (n q).1 s.1, Bdl.pack (n q).1 s.2, pack_mono s.3⟩ t)
  rw [p.step_pack (n q) s t, p.packs.unpack_pack] at this
  exact c.of_inf_pow (On.indep_compl (on_step s o' o t) oΦ).base p.base_ne_bot this

variable [Sheaves L] [Places L] [RegularDivisors L] (c : Curve L Z) [MovingDivisors c] [Graphs c] [GraphBoxes c]

namespace Curve

def regulars : AddSubmonoid (L.Place → ℝ) :=
  { carrier := {J | c.Regular J}
    zero_mem' := c.C.regularLaws.zero, add_mem' := c.C.regularLaws.add }

open Classical in
def square : Square L Z where
  Const := c.C.toClass
  Alg := c.Alg
  Reg := c.Reg
  const_neutral _ _ _ := c.C.neutral
  const_alg _ _ _ := c.alg_of_const
  alg_reg _ _ _ := c.reg_of_alg
  ample := c.C.ample
  copious_alg := Constants.ample_algebraic.1
  copious_reg := Constants.ample_regular.1
  reg_step y' y s := Constants.regular_step s y' y
  reg_le h := Class.stepClosure_le le_rfl c.closed_alg
    (c.C.ample.hasSteps (fun _ _ _ => c.C.neutral) (fun _ _ _ => c.alg_of_const) Constants.ample_algebraic.1 h)
  prices := (hasManyDisjointDivisors_sheaves c).prices
  reg_smoothing r := HasManyDisjointDivisors.smoothing (hasManyDisjointDivisors_sheaves c) Constants.ample_regular.1 (Class.hasSteps_stepClosure _) fun _ => Constants.exists_regular_subbundle_near c.bdl r
  tr := c.tr
  alg_tr := c.alg_tr
  tr_one _ := c.tr_one _
  tr_tr _ _ _ := c.tr_tr ..
  tr_const _ := c.tr_const
  tr_perm _ _ _ := c.tr_perm ..
  continuous_tr _ := c.continuous_tr _
  Point := {y : c.Point // y.Fine}
  generic := Filter.comap Subtype.val c.generic
  neBot := NeBot.comap_of_range_mem inferInstance (fine.mono fun y f => ⟨⟨y, f⟩, rfl⟩)
  dom y := y.1.Dom
  val y := y.1.emb
  eventually_dom a := (c.eventually_dom a).comap _
  dom_tr {y} _ u := y.1.dom_tr u
  const_val {y} _ _ := y.1.const _
  val_const h := .of_forall fun y => y.1.map_const h
  on_val _ o := .of_forall fun y => y.1.on o
  distant h := (Rules.distant c h).comap _
  Div := c.regulars
  degree := ⟨⟨fun J => ∫ v, J.1 v, by simp⟩, fun J J' => integral_add (Constants.Regular.integrable J.2) (Constants.Regular.integrable J'.2)⟩
  degree_nonneg J := integral_nonneg_of_ae (Constants.Regular.nonneg J.2)
  len J := excMod J.1
  graph y φ := if h : IsProfile φ then ⟨_, y.2.regular h⟩ else 0
  degree_graph y φ p := by simpa [p, mass] using y.2.integral_graph p.2.1
  graph_add y φ ψ p q := by simp [p, q, p.add q, y.1.graph_add]; rfl
  Bump ψ := ∃ t, c.S.t₁ < t ∧ t < c.S.γ ∧ ψ = c.S.bump t
  genus := 450 * c.S.C₀ ^ 2
  exists_bump p := (c.S.exists_bump (Metric.closedBall_mem_nhds 1 p)).elim fun t ⟨l, l', s⟩ =>
    ⟨_, ⟨t, l, l', rfl⟩, c.S.isProfile_bump l, c.S.continuous_bump l, GraphBoxes.adj_bump l, c.S.bump_one_pos l l', fun _ z => s (subset_tsupport _ z)⟩
  box := GraphBoxes.ℓ c
  isEven := GraphBoxes.isEven
  box_eq_zero := Rules.box_eq_zero c _

theorem square_graph (y : c.square.Point) {φ : Z → ℝ} (p : IsProfile φ) : Subtype.val (c.square.graph y φ) = (Subtype.val y).graph φ := by
  classical exact congrArg Subtype.val (dite_eq_left p)

end Curve
end GaussianFoundations
end
end

-- CurveSquare/Curve/Values.lean
section
noncomputable section
namespace GaussianFoundations.Rules
open Lin.Sub Sheaf Places Graphs Filter Topology MeasureTheory GaussianFoundations.Flow
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} {c : Curve L Z} {A B N X : L.Sub Unit}
  {J J' : L.Place → ℝ} {φ : Z → ℝ} {ε : ℝ}

theorem excMod_le_exc_sections_add_h1 (σ : Sections c.C c.A) (d : σ.Dom (sheaf B)) (b : Bdl B) (x : c.C X) (o : On σ.sitesᶜ X) (r : c.Regular J) (k : ℕ) :
    excMod J B X ≤ exc (σ.Γ k (sheaf B)) ((σ.van k J).left Unit ⊔ X.right _) + h1 ⊥ B (k - ∫ v, J v) := by
  have t (F : L.Sheaf Unit) (a : ℝ) : Tendsto (fun n : ℕ => H1 ⊥ F (n - a)) atTop (𝓝 0) :=
    (tendsto_H1 bot_le).comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  rw [← sub_nonpos, excMod_eq r.integrable r.nonneg b (c.C.bundle_of_constant x)]
  refine ge_of_tendsto (by simpa using (t (sheaf B ⊔ sheaf X) (∫ v, J v)).add (t (sheaf B ⊓ sheaf X) 0)) ((eventually_ge_atTop k).mono fun n l => ?_)
  have d' := σ.dom_const x o
  have h₁ := σ.vanLaws.lenMod_le (Class.sup _ d d') r n
  have h₂ := σ.excess_sections_sup_le (k := n) d d'
  have h₃ := σ.vanLaws.excess_le_lenMod d' r n
  have h₄ := (σ.vanLaws.excess_le_lenMod d r n).trans (σ.vanLaws.lenMod_le_T d r k.cast_nonneg (Nat.cast_le.2 l))
  have h₅ : exc (σ.Γw n k (sheaf B)) ((σ.van n J).left Unit ⊔ σ.Γ n (sheaf X)) ≤ exc (σ.Γ k (sheaf B)) ((σ.van k J).left Unit ⊔ σ.Γ k (sheaf X)) := by
    refine (excess_mono₃ (σ.map_widen l).ge ?_).trans (excess_map_le₃ ..)
    rw [Lin.Sub.map_sup, σ.map_widen l, ← σ.vanLaws.comap_widen l]
    exact sup_le_sup (map_le_iff.2 fun x h => by simpa using h) σ.Γw_le
  simp only [σ.Γ_const _ x o, lenMod_sheaf r.nonneg (c.C.bundle_of_constant x), H1_bot_sheaf b, Sections.Γw] at h₂ h₃ h₄ h₅
  generalize σ.Γ n (sheaf B ⊔ sheaf X) = U, σ.Γ n (sheaf B) = G, (σ.van n J).left Unit = V, X.right (Fin n) = R, (σ.T n k).left Unit = T at *
  have h₆ := Super.excess_submodular₃ G (G ⊓ T ⊔ R) V
  have h₇ := excess_mono₃ (by order : G ⊓ T ≤ G ⊓ (G ⊓ T ⊔ R)) (le_refl V)
  have h₈ : exc (G ⊓ T ⊔ R) V = exc (G ⊓ T) (V ⊔ R) + exc R V := by simp [exc, sup_assoc, sup_comm R]
  rw [← sup_assoc, sup_inf_self] at h₆; linarith [excess_triangle₄ U (G ⊔ R) V]

namespace Frame
variable (f : Frame c)

def van (J : L.Place → ℝ) : L.Sub Unit := pack f.Φ (c.σ.van f.k J)

theorem off_van (J) : On f.Sᶜ (c.σ.van f.k J) := f.off (c.σ.vanLaws.on ..)

theorem mul_exc_sections_inf_pack (b : f.Good B) (o : On f.sitesᶜ X) {U V} (u : On f.Sᶜ U) (v : On f.Sᶜ V) :
    f.k * exc (f.Γ B ⊓ pack f.Φ U) (X ⊔ pack f.Φ V) = exc (c.σ.Γ f.k (sheaf B) ⊓ U.left Unit) (V.left Unit ⊔ X.right _) := by
  have := f.off_Γ (f.dom_sheaf b); have := On.mono o f.sub_S
  rw [← f.mul_exc_put_put (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), place_inf₂, f.place_sup (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), place_left_eq_pack, place_left_eq_pack, f.place_right_eq_self o, f.Γ_eq b le_rfl rfl,
    sup_comm, sec]

theorem mul_exc_le_excMod (b : f.Good B) (x : c.C X) (o : On f.sitesᶜ X) (r : c.Regular J) (r' : c.Regular J') :
    f.k * exc (f.Γ B ⊓ f.van J) (X ⊔ f.van (J + J')) ≤ excMod J' B X := by
  rw [van, van, f.mul_exc_sections_inf_pack b o (f.off_van _) (f.off_van _), excMod_eq r'.integrable r'.nonneg b.2 (c.C.bundle_of_constant x)]
  simpa using c.σ.vanLaws.layer (f.dom (f.dom_sheaf b)) x (On.mono o f.sub_σ) r (c.C.regularLaws.add r r') (r'.nonneg.mono fun _ => le_add_of_nonneg_right) f.k

variable [MovingDivisors c] [Graphs c]

def K (φ : Z → ℝ) : L.Sub Unit := pack f.Φ (c.K f.k φ)

omit [RegularDivisors L] in
theorem val_K : ∀ᶠ y : c.Point in c.generic, ∀ φ, IsProfile φ → y.Dom (f.K φ) ∧ y (f.K φ) = f.van (y.graph φ) := by
  filter_upwards [Curve.fine, c.eventually_dom (c.alg_of_const f.const)] with y h d φ p
  have := h.dom_K p f.k
  exact ⟨Class.pack _ d this, by simp (disch := (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) only [K, van, pack, PHom.map_map, PHom.map_inf, PHom.map_comap, h.apply_K p, y.map_const f.const]⟩

theorem alg_K (φ) : c.Alg (f.K φ) := Class.pack _ (c.alg_of_const f.const) (c.alg_K _ _)

theorem tr_K (p : IsProfile φ) (u) : c.tr u (f.K φ) = f.K (Z.shift u φ) := by
  have := c.alg_of_const f.const; have := c.alg_K f.k φ
  simp (disch := (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) only [K, pack, PHom.map_map, PHom.map_inf, PHom.map_comap, c.K_shift p, c.tr_const f.const]

omit [RegularDivisors L] in
theorem good_peak (r : c.Reg A) (o : On f.sitesᶜ A) (w : ℝ) : f.Good (peak A w) :=
  ⟨⟨(Constants.closed_regular _).mem_of_tendsto (tendsto_smoothing A w) (.of_forall fun _ => HasManyDisjointDivisors.smoothing (hasManyDisjointDivisors_sheaves c) Constants.ample_regular.1
    (Class.hasSteps_stepClosure _) (fun _ => Constants.exists_regular_subbundle_near c.bdl r) _ _), on_peak o w⟩, subbundle_peak ..⟩

theorem values (a : c.Alg A) (o : On f.sitesᶜ A) (hε : 0 < ε) : ∃ δ > 0, ∀ α, Thin δ 1 α → exc (f.Γ A) (f.K α ⊔ A) ≤ ε * mass α := by
  refine (still c a (mul_pos f.pos hε)).imp fun δ h => ⟨h.1, fun α thin => ?_⟩
  have n : c.C (f.Γ A) := Class.pack _ f.const (Class.reindex _ (c.σ.const_Γ ..))
  obtain ⟨y, h, k, fine, d, d'⟩ := ((h.2 α thin).and <| f.val_K.and <| Curve.fine.and <| (c.eventually_dom a).and (c.eventually_dom (c.alg_of_const n))).exists
  replace k := k α thin.1
  obtain ⟨B, ⟨b, l⟩, e⟩ := f.exists_Γ A
  have r := fine.regular thin.1
  have := (f.mul_exc_le_excMod b (y.const A) (y.on o) c.C.regularLaws.zero r).trans (excMod_mono r.integrable r.nonneg l le_rfl)
  rw [van, Sections.van_zero, f.packing.packs.pack_top, inf_top_eq, zero_add, f.Γ_eq b le_rfl rfl, ← e, sup_comm] at this
  rw [← y.emb.exc_apply_apply d' (Class.sup _ k.1 d), y.emb.map_sup k.1 d, k.2, y.map_const n]
  exact le_of_mul_le_mul_left (this.trans (by simpa [mul_assoc] using h 1)) f.pos

theorem rk_le_of_values (a : c.Alg A) (b : Bdl A) (o : On f.sitesᶜ A) (n : c.C N)
    (h : ∀ ε > 0, ∃ δ > 0, ∀ α, Thin δ 1 α → exc N (f.K α ⊔ A) ≤ ε * mass α) : f.k * rk N ≤ h0 ⊥ A f.k := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  have k := f.pos
  obtain ⟨p, price⟩ := exists_hp_le A f.k (half_pos hη)
  obtain ⟨θ, hθ, final⟩ := exists_pos_mul_lt (half_pos hη) (|p| + 2 * f.k)
  obtain ⟨D, hD, big⟩ : ∃ D > 0, f.k + ht A + 2 * θ ≤ D * θ := ⟨_, by have := ht_nonneg b; positivity, (div_mul_cancel₀ _ hθ.ne').ge⟩
  obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt hθ (D + 1)
  obtain ⟨δ₁, p₁, h₁⟩ := h ε hε
  obtain ⟨δ₂, p₂, h₂⟩ := still c a hε
  obtain ⟨δ₃, p₃, h₃⟩ := Thin.mass_le Z one_pos
  obtain ⟨α, thin, μ⟩ := exists_thin (Z := Z) (lt_min (lt_min p₁ p₂) (lt_min p₃ one_pos))
  replace h₁ := h₁ α (thin.mono (by simp)); replace h₃ := h₃ 1 α (thin.mono (by simp))
  obtain ⟨m, m₁, m₂⟩ : ∃ m : ℕ, D ≤ m * mass α ∧ m * (ε * mass α) ≤ θ := ⟨⌈D / mass α⌉₊, (div_le_iff₀ μ).1 (Nat.le_ceil _), by
    nlinarith [(lt_div_iff₀ μ).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (div_pos hD μ).le))]⟩
  obtain ⟨y, near, val, fine, da, dn⟩ := ((h₂ α (thin.mono (by simp))).and <| f.val_K.and <| Curve.fine.and <| (c.eventually_dom a).and
    (c.eventually_dom (c.alg_of_const n))).exists
  obtain ⟨u, -, far⟩ := exists_spread (Z := Z) (p := fun _ => True) (.of_forall fun _ => trivial)
  have r u := fine.regular (thin.1.shift u)
  have one u : ∃ F, f.Dom F ∧ exc N (f.sec F) ≤ 2 * (ε * mass α) ∧ lenOver (y.graph (Z.shift u α)) F A ≤ 2 * (ε * mass α) := by
    obtain ⟨I, dom, t, off⟩ := Vanishing.exists_dom c.σ (r u) (c.σ.countable.union f.countable)
    have lim : Tendsto (fun j => f.sec (I j)) atTop (𝓝 (f.put _)) :=
      ((continuous_pack.comp (continuous_comap _)).tendsto _).comp (c.σ.vanLaws.tendsto dom t f.k)
    obtain ⟨j, j₁, j₂⟩ := ((Metric.tendsto_nhds.1 lim _ (mul_pos hε μ)).and (t.lenMod.eventually_le_const (mul_pos hε μ))).exists
    have o' := y.on (c.on_tr u o)
    have d₁ : f.Dom (sheaf (y (c.tr u A))) := Constants.sheavesOff_sheaf (Constants.regular_const (y.const _)) o'
    have d₂ : f.Dom (I j) := ⟨(dom j).1, off j⟩
    have d := f.Dom.sup d₁ d₂
    refine ⟨_, d, ?_, ?_⟩
    · replace val := val _ (thin.1.shift u)
      rw [← (c.tr u).exc_apply_apply (c.alg_of_const n) (Class.sup _ (f.alg_K α) a), (c.tr u).map_sup (f.alg_K α) a, c.tr_const n, f.tr_K thin.1,
        ← y.emb.exc_apply_apply dn (Class.sup _ val.1 (y.dom_tr u da)), y.emb.map_sup val.1 (y.dom_tr u da), y.map_const n, val.2] at h₁
      rw [place_left_eq_pack, dist_comm] at j₁
      grw [excess_mono₃ le_rfl (sup_le (f.sec_mono d₂ d le_sup_right) (f.sec_mono d₁ d le_sup_left)), f.sec_const (y.const _) o', two_mul]
      exact (excess_triangle₄ ..).trans (add_le_add h₁ ((excess_sup_right_le ..).trans ((excess_le_dist₂ ..).trans j₁.le)))
    · grw [lenOver_sup_le (r u).integrable, lenOver_comm (r u).nonneg (y.isBundle_point_apply _) b (by rw [y.emb.rk_eq (y.dom_tr _ da), c.rk_tr]),
        lenOver_eq (r u).integrable (r u).nonneg b (y.isBundle_point_apply _), near, j₂, two_mul]
  choose F dom e₁ e₂ using one
  have all (m : ℕ) : ∃ G, f.Dom G ∧ exc N (f.sec G) ≤ 2 * (m * (ε * mass α)) ∧ ∀ j < m, G ≤ F (u j) := by
    induction m with
    | zero => exact ⟨sheaf ⊤, by simp, by rw [f.sec_const (by simp) (by simp)]; simp [excess_eq_zero₂.2 le_top], by simp⟩
    | succ m ih =>
      obtain ⟨G, d, e, l⟩ := ih
      refine ⟨_, f.Dom.inf d (dom (u m)), ?_, Nat.forall_lt_succ_right.2 ⟨fun j h => inf_le_of_left_le (l j h), inf_le_right⟩⟩
      grw [f.sec_inf d (dom _), excess_inf_le₂, e, e₁]; push_cast; linarith
  obtain ⟨G, d, e, l⟩ := all m
  suffices H0 ⊥ G f.k ≤ hp p A f.k + |p| * θ by nlinarith [f.rk_sec d, rk_le_rk_add_excess N (f.sec G)]
  refine H0_le bot_le fun H _ le => ?_
  rw [height_bot, Lax.map_bot, rk_bot]
  obtain low | low := le_total (f.k : ℝ) (height H)
  · nlinarith [rk_le_one (sat H), h0_le_hp p A f.k, h0_bot_nonneg A f.k, abs_nonneg p]
  have := le_trans (Finset.card_nsmul_le_sum _ _ (mass α * exc (sat H) A - 2 * (ε * mass α)) fun j h => by
      grw [fine.integral_graph (thin.1.shift _).2.1, integral_shift, lenOver_mono (r _).integrable (le.trans (l j (Finset.mem_range.1 h))), e₂]; rfl)
    (sum_integral_mul_excess_le_height (scattered c y (thin.mono (by simp)).3 far) (fun _ => (r _).integrable) (fun _ => (r _).nonneg) (.range m) H b)
  rw [Finset.card_range, nsmul_eq_mul] at this
  have : exc (sat H) A ≤ θ := le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_right m₁ (exc_nonneg (sat H) A)]) hD
  linarith [le_hp (isBundle_sat H) p A f.k, ht_sat_le H, mul_le_mul_of_nonneg_left this (abs_nonneg p)]

end Frame
end GaussianFoundations.Rules
end
end

-- CurveSquare/Curve/Factor.lean
section
noncomputable section
namespace GaussianFoundations.Rules
open Lin.Sub Sheaf Places Graphs Filter Topology MeasureTheory GaussianFoundations.Flow
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z}

omit [Sheaves L] [Places L] in
theorem Factor.isSeparable_K {C : Square L Z} (F : Factor C) : TopologicalSpace.IsSeparable (F.K '' {φ | IsProfile φ}) := by
  obtain ⟨T, f, e⟩ : ∃ (T : Type) (f : T → Z → ℝ), Set.range f = {φ | IsProfile φ} := ⟨_, _, Subtype.range_coe⟩
  have p t : IsProfile (f t) := e.le ⟨t, rfl⟩
  let _ : PseudoMetricSpace T := .induced (fun t => (p t).integrable.toL1 _) inferInstance
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have : SecondCountableTopology T := TopologicalSpace.secondCountableTopology_induced _ _ _
  rw [← e, ← Set.range_comp]
  refine TopologicalSpace.isSeparable_range (LipschitzWith.of_dist_le' (K := F.width⁻¹) fun t t' => ?_).continuous
  refine (le_inv_mul_iff₀ F.width_pos).2 ((F.dist_K_le (p t) (p t')).trans_eq ?_)
  change _ = dist (Integrable.toL1 _ _) (Integrable.toL1 _ _)
  rw [dist_eq_norm, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm]; rfl

variable [RegularDivisors L] [MovingDivisors c] [PurePlaces c] [Graphs c] [GraphHeights c] [GraphBoxes c]

def Frame.factor (f : Frame c) : Factor c.square :=
  have const A : c.C (f.Γ A) := Class.pack _ f.const (Class.reindex _ (c.σ.const_Γ ..))
  have oT w := f.off (c.σ.on_T f.k w)
  have p := f.packing.packs
  { width := f.k
    sites := f.sites
    T w := pack f.Φ (c.σ.T f.k w)
    Γ := f.Γ
    van J := f.van (Subtype.val J)
    K := f.K
    width_pos := f.pos
    countable := c.σ.countable.union f.countable
    const_T _ := Class.pack c.C.toClass f.const (c.σ.const_T ..)
    on_T _ := f.on_pack (c.σ.on_T ..)
    T_mono _ _ l := pack_mono (c.σ.T_mono _ l)
    T_width := by simp [p.pack_top]
    const_Γ := const
    Γ_inf := f.Γ_inf
    Γ_const x o := (f.Γ_eq ⟨⟨Constants.regular_const x, o⟩, c.C.bundle_of_constant x⟩ le_rfl rfl).trans (f.sec_const x o)
    perm_Γ := f.perm_Γ
    const_van _ := Class.pack c.C.toClass f.const (c.σ.vanLaws.const ..)
    on_van _ := f.on_pack (c.σ.vanLaws.on ..)
    rk_sections {A w} r o l J := by
      have b := f.good_peak r o f.k
      have := f.off_Γ (f.dom_sheaf b); have := f.off_van J.1
      rw [f.Γ_eq b (peak_le ..) (h0_peak _ le_rfl), Frame.van, ← f.place_left_eq_pack, ← f.place_left_eq_pack, Frame.sec, ← f.place_inf₂, ← f.place_inf₂, f.rank_place (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))),
        rk_Γ_van c.σ (f.dom (f.dom_sheaf b)) b.2 J.2 l]
      exact h0_peak _ ((sub_le_self _ (c.square.degree_nonneg J)).trans l)
    lead {B X w w'} r b o x oX h l l' := by
      have g : f.Good B := ⟨⟨r, o⟩, b⟩
      rw [f.mul_exc_sections_inf_pack g oX (oT _) (oT _)]
      have (U : L.Sub (Fin f.k × Unit)) : U.map (Mat.right _ 1) = U := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
      simpa [b, H1_bot_sheaf b, Sections.Γw, this] using c.σ.generation_mod 1 x (On.mono oX f.sub_σ) (f.dom (f.dom_sheaf g)) h l l'
    excess_le_length r b o x oX J J' := f.mul_exc_le_excMod ⟨⟨r, o⟩, b⟩ x oX J.2 J'.2
    length_le_excess {B X} r b o x oX J := by
      have g : f.Good B := ⟨⟨r, o⟩, b⟩
      refine (excMod_le_exc_sections_add_h1 c.σ (f.dom (f.dom_sheaf g)) b x (On.mono oX f.sub_σ) J.2 f.k).trans (add_le_add ?_ le_rfl)
      simpa [p.pack_top, Frame.van] using (f.mul_exc_sections_inf_pack g oX (Class.top _) (f.off_van J.1)).ge
    alg_K := f.alg_K
    on_K _ := f.on_pack (c.on_K ..)
    K_sup q q' := by simp only [Frame.K, c.K_sup q q', p.pack_inf]
    tr_K := f.tr_K
    val_K := (f.val_K.comap _).mono fun y h φ q => by rw [c.square_graph y q]; exact h φ q
    van_add_graph J := ((Curve.regular_near J.2).comap _).mono fun y h φ q => by
      change f.van (J.1 + Subtype.val (c.square.graph y φ)) = _
      rw [c.square_graph y q, Frame.van, Frame.van, Frame.van, ← p.pack_inf, ← c.σ.vanLaws.sup J.2 (y.2.regular q)]
      congr 1; apply c.σ.vanLaws.congr
      filter_upwards [h, Constants.Regular.nonneg J.2] with v h (l : 0 ≤ J.1 v)
      obtain z | z := (y.1.unit_nonneg v).eq_or_lt
      · simp [Curve.Point.graph, ← z, l]
      · simp [h (Curve.Point.pure_of_unit z).near, y.1.graph_nonneg q]
    ht_bump := by
      rintro _ h w ⟨t, l, l', rfl⟩ q q' k u
      obtain ⟨b, le⟩ := GraphHeights.out (c := c) u l l' q q' k
      have n := c.C.neutral f.const
      rw [Frame.K, ← p.pack_inf, f.packing.ht_pack n b (f.indep (Class.inf _ (f.off (c.on_K ..)) (oT w))), Nat.card_fin, mul_div_cancel₀ _ f.pos.ne', mul_comm w]
      exact ⟨Bdl.pack n.1 b, le⟩
    len_box {ψ α₁ α₂ B} q q₁ q₂ fits _ _ _ l := ((GraphBoxes.Λ_eq (c := c) q q₂ q₁).comap _).mono fun y e => by
      have r := y.2.regular q₂
      change excMod (Subtype.val (c.square.graph y α₂)) _ _ ≤ 0
      rw [c.square_graph y q₁, c.square_graph y q₂]
      refine (excMod_mono r.integrable r.nonneg l le_rfl).trans ((excMod_pack r.integrable r.nonneg f.packing (c.C.neutral f.const) f.countable f.on
        (f.off (c.on_K ..)) (f.off_van _) (c.C.bundle_of_constant (c.σ.vanLaws.const ..))).trans_le (div_nonpos_of_nonpos_of_nonneg ?_ (by simp)))
      rw [← y.2.apply_K q₁]
      refine (Boxes.le_Λ y.2 q₂ q₁ ψ f.k).trans ?_
      simp [e, boxIntegral, fun σ ϑ => (GraphBoxes.symm ..).trans (fits σ ϑ)]
    values a o _ := f.values a o
    of_values {A N} a b o n h := by
      have g : f.Good A := ⟨⟨c.reg_of_alg a, o⟩, b⟩
      refine sup_eq_right.1 (eq_of_le_of_rk_le le_sup_right (le_of_mul_le_mul_left ?_ f.pos)).symm
      refine (f.rk_le_of_values a b o (Class.sup _ n (const A)) fun ε hε => ?_).trans ?_
      · obtain ⟨δ, q, h⟩ := h _ (half_pos hε); obtain ⟨δ', q', h'⟩ := f.values a o (half_pos hε)
        exact ⟨_, lt_min q q', fun α t => (excess_sup_le₂ ..).trans (by linarith [h α (t.mono (by simp)), h' α (t.mono (by simp))])⟩
      · rw [f.Γ_eq g le_rfl rfl, f.rk_sec (f.dom_sheaf g), H0_bot_sheaf b] }

def Factor.copy (F : Factor c.square) (g : Equiv.Perm Site) : Factor c.square :=
  have all {p : L.Sub Unit → Prop} (h : ∀ X, p (perm g X)) X : p X := by simpa using h (perm g⁻¹ X)
  have off {X : L.Sub Unit} : On (g '' F.sites)ᶜ (perm g X) ↔ On F.sitesᶜ X := by rw [← Set.image_compl_eq g.bijective, on_image_perm]
  have mem {P : Class L} (h : P.IsCopyClosedClass) {X : L.Sub Unit} : P (perm g X) ↔ P X := ⟨fun m => by simpa using h.perm g⁻¹ m, h.perm g⟩
  have reg := @mem _ c.square.copious_reg
  have alg := @mem _ c.square.copious_alg
  have const := @mem _ c.square.ample.1
  have len J X Y : c.square.len J (perm g X) (perm g Y) = c.square.len J X Y :=
    excMod_perm (Constants.Regular.integrable J.2) (Constants.Regular.nonneg J.2) g X Y
  have one {B : L.Sub Unit} (w) (b : Bdl B) : h1 ⊥ (perm g B) w = h1 ⊥ B w := by simpa using h1_perm g (isSubbundlePair_bot b) w
  { width := F.width
    sites := g '' F.sites
    T w := perm g (F.T w)
    Γ A := perm g (F.Γ (perm g⁻¹ A))
    van J := perm g (F.van J)
    K φ := perm g (F.K φ)
    width_pos := F.width_pos
    countable := F.countable.image g
    const_T w := const.2 (F.const_T w)
    on_T w := On.image (F.on_T w) g
    T_mono _ _ l := by simpa using F.T_mono l
    T_width := by simp
    const_Γ _ := const.2 (F.const_Γ _)
    Γ_inf := by simp [F.Γ_inf]
    Γ_const := @all _ fun X x o => by simpa using F.Γ_const (const.1 x) (off.1 o)
    perm_Γ {h} e A := by
      simpa [perm_mul] using congrArg (perm g ·) (F.perm_Γ (g := g⁻¹ * h * g) (fun s m => by simp [e _ ⟨s, m, rfl⟩]) (perm g⁻¹ A))
    const_van J := const.2 (F.const_van J)
    on_van J := On.image (F.on_van J) g
    rk_sections := @all _ fun A w r o l J => by simpa only [perm_inv_perm, ← Hom.map_inf, Emb.rk_eq, h0_perm'] using F.rk_sections (reg.1 r) (off.1 o) l J
    lead := @all _ fun B => @all _ fun X w w' r b o x oX => by
      rw [subbundle_perm_iff] at b
      simpa only [perm_inv_perm, ← Hom.map_inf, ← Hom.map_sup, Emb.excess_hom_eq, one _ b] using F.lead (reg.1 r) b (off.1 o) (const.1 x) (off.1 oX)
    excess_le_length := @all _ fun B => @all _ fun X r b o x oX => by
      rw [subbundle_perm_iff] at b
      simpa only [perm_inv_perm, ← Hom.map_inf, ← Hom.map_sup, Emb.excess_hom_eq, len] using F.excess_le_length (reg.1 r) b (off.1 o) (const.1 x) (off.1 oX)
    length_le_excess := @all _ fun B => @all _ fun X r b o x oX => by
      rw [subbundle_perm_iff] at b
      simpa only [perm_inv_perm, ← Hom.map_sup, Emb.excess_hom_eq, len, one _ b] using F.length_le_excess (reg.1 r) b (off.1 o) (const.1 x) (off.1 oX)
    alg_K φ := alg.2 (F.alg_K φ)
    on_K φ := On.image (F.on_K φ) g
    K_sup p q := by simp [F.K_sup p q]
    tr_K p u := by rw [c.square.tr_perm u g (F.alg_K _), F.tr_K p]
    val_K := by
      have := c.eventually_dom_separable (F.isSeparable_K.image (perm g).continuous) (by rintro _ ⟨_, ⟨φ, -, rfl⟩, rfl⟩; exact alg.2 (F.alg_K φ))
      filter_upwards [F.val_K, this.comap Subtype.val] with y h d φ p
      exact ⟨d _ ⟨_, ⟨φ, p, rfl⟩, rfl⟩, (y.1.map_perm g _).trans (congrArg (perm g ·) (h φ p).2)⟩
    van_add_graph J := (F.van_add_graph J).mono fun y h φ p => by simp [h φ p]
    ht_bump b p q l u := by have h := F.ht_bump b p q l u; rwa [← Hom.map_inf, subbundle_perm_iff, ht_perm g h.1]
    len_box {ψ α₁ α₂} := @all _ fun B p p₁ p₂ fits r b o l => by
      simpa only [len] using F.len_box p p₁ p₂ fits (reg.1 r) (by simpa using b) (by simpa using o) (by simpa using l)
    values := @all _ fun A a o => by simpa only [perm_inv_perm, ← Hom.map_sup, Emb.excess_hom_eq] using F.values (alg.1 a) (off.1 o)
    of_values := @all _ fun A => @all _ fun N a b o n => by
      simpa only [perm_inv_perm, ← Hom.map_sup, Emb.excess_hom_eq, Emb.le_iff] using F.of_values (alg.1 a) (by simpa using b) (off.1 o) (const.1 n) }

omit [PurePlaces c] [GraphHeights c] in
theorem Factor.copy_spec (F : Factor c.square) (g) : F.Copy (F.copy g) g :=
  ⟨rfl, rfl, fun _ => rfl, fun A => congrArg (fun A => perm g (F.Γ A)) (perm_inv_perm g A), fun _ => rfl, fun _ => rfl⟩

instance : c.square.Wide :=
  ⟨fun p => (exists_frame c p Set.countable_empty).elim fun f h => ⟨f.factor, congrArg Nat.cast h.1, fun g => ⟨_, Factor.copy_spec _ g⟩⟩⟩

instance : c.square.Sharp := by
  refine ⟨fun {ψ α₁ α₂} fin co q₁ q₂ ε hε w => ?_⟩
  have q := fin.1.profile
  have e : (∫ σ, Z.exp σ * ∫ ϑ, c.square.box (ψ σ) (α₁ (σ * ϑ)) ((Z.exp σ)⁻¹ * α₂ ϑ)) = boxIntegral (GraphBoxes.ℓ c) ψ α₂ α₁ := by
    have mp := measurePreserving_mul_prod (volume : Measure Z) volume
    have m₁ : AEStronglyMeasurable fun p : Z × Z => α₁ (p.1 * p.2) := q₁.2.1.comp_fst.comp_measurePreserving mp
    have m₂ : AEStronglyMeasurable fun p : Z × Z => (Z.exp p.1)⁻¹ * α₂ p.2 := ((Z.continuous_exp.measurable.comp measurable_fst).inv.aestronglyMeasurable).mul q₂.2.1.comp_snd
    refine .trans ?_ (integral_prod _ ((mp.integrable_comp_of_integrable (q₁.2.mul_prod q₂.2)).mono' ?_ (.of_forall fun p => ?_))).symm
    · simp only [integral_const_mul, c.square.isEven.symm _ (α₁ _)]; rfl
    · exact (Continuous.aestronglyMeasurable (by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop))).mul
        ((GraphBoxes.continuous (c := c)).comp_aestronglyMeasurable (co.fst'.aestronglyMeasurable.prodMk (m₂.prodMk m₁)))
    · have e := Z.exp_pos p.1
      grw [Real.norm_of_nonneg (mul_nonneg e.le (GraphBoxes.nonneg ..)), GraphBoxes.mono (q.1 _) le_rfl le_rfl,
        GraphBoxes.zero (mul_nonneg (by positivity) (q₂.1 _)) (q₁.1 _)]
      apply le_of_eq; dsimp; field_simp
  have : ∃ᶠ y : c.Point in c.generic, ∃ k : ℕ, (0 < k ∧ w ≤ k) ∧ boxIntegral (GraphBoxes.ℓ c) ψ α₂ α₁ - ε ≤ excMod (y.graph α₂) (c.K k ψ) (y (c.K k α₁)) :=
    (Curve.fine.and (GraphBoxes.Λ_eq q q₂ q₁)).frequently.mono fun y h => (((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop w)).and
      ((h.2 ▸ Boxes.tendsto_Λ h.1 q₂ q₁ ψ).eventually_const_le (sub_lt_self _ hε))).exists
  obtain ⟨k, h⟩ : ∃ k : ℕ, ∃ᶠ y : c.Point in c.generic, (0 < k ∧ w ≤ k) ∧ boxIntegral (GraphBoxes.ℓ c) ψ α₂ α₁ - ε ≤ excMod (y.graph α₂) (c.K k ψ) (y (c.K k α₁)) := by
    contrapose! this; exact eventually_countable_forall.2 this
  rw [frequently_and_distrib_left] at h
  obtain ⟨f, rfl, -⟩ := exists_frame c h.1.1 Set.countable_empty
  refine ⟨f.factor, h.1.2, frequently_comap.2 ((h.2.and_eventually Curve.fine).mono fun y ⟨h, fine⟩ => ⟨⟨y, fine⟩, rfl, ?_⟩)⟩
  have r := fine.regular q₂
  change _ ≤ f.k * excMod (Subtype.val (c.square.graph ⟨y, fine⟩ α₂)) (pack _ _) (pack _ _)
  rwa [e, c.square_graph ⟨y, fine⟩ q₁, c.square_graph ⟨y, fine⟩ q₂,
    excMod_pack r.integrable r.nonneg f.packing (c.C.neutral f.const) f.countable f.on (f.off (c.on_K ..))
    (f.off_van _) (c.C.bundle_of_constant (c.σ.vanLaws.const ..)), Nat.card_fin, mul_div_cancel₀ _ f.pos.ne', ← fine.apply_K q₁]

end GaussianFoundations.Rules
end
end

