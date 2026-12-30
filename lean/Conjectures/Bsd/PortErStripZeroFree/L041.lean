import Conjectures.Bsd.PortErStripZeroFree.L015
import Conjectures.Bsd.PortErStripZeroFree.L016
import Conjectures.Bsd.PortErStripZeroFree.L033

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Limit/DirectLimitSites.lean
section
noncomputable section
namespace GaussianFoundations.Limit
open Filter Lin.Sub Equiv
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {X : L.Sub ι} {F G : Finset Site} {S A : Set Site}

def lift (g : Perm Site) : Site ↪ Site := (cell.permCongr (g.prodCongr (.refl _))).toEmbedding

@[simp] theorem lift_cell (g p) : lift g (cell p) = cell (g p.1, p.2) := by simp [lift, Prod.map]

@[simp] theorem plain_apply (s : Site) : plain s = cell (s, none) := rfl

theorem on_lift (g : Perm Site) (x : On (dom F) X) : On (dom (F.image g)) (along (lift g) X) := on_along x (cell.surjective.forall.2 (by simp))
theorem on_plain (F) (X : L.Sub ι) : On (dom F) (along plain X) := on_along (on_univ X) (by simp)

namespace Constant
variable (E : Constant L)

private theorem exists_move (g : Perm Site) : ∃ θ : Emb E.Direct E.Direct, ∀ {ι : Type} [Finite ι] {F} {X : L.Sub ι},
    On (dom F) X → θ (E.π X) = E.π (along (lift g) X) := E.exists_emb fun F => by
  refine .comp (along (lift g)) ?_ (E.induces F).bot (E.induces F).top (on_lift g)
  rw [E.along_lo (σ := g) (by simp), E.along_hi (σ := g) (by simp)]; exact E.induces _

instance : Sited E.Direct where
  perm g := (E.exists_move g).choose
  perm_one Y := by
    obtain ⟨F, X, x, rfl⟩ := E.exists_π Y
    rw [(E.exists_move _).choose_spec x, along_self x (cell.surjective.forall.2 (by simp))]
  perm_mul g h Y := by
    obtain ⟨F, X, x, rfl⟩ := E.exists_π Y
    rw [(E.exists_move _).choose_spec x, (E.exists_move _).choose_spec x, (E.exists_move _).choose_spec (on_lift h x),
      along_along (w := lift (g * h)) x (cell.surjective.forall.2 (by simp))]
  exists_fixed Y := by
    obtain ⟨F, X, x, rfl⟩ := E.exists_π Y
    obtain ⟨A, a, o⟩ := exists_on X
    refine ⟨_, a.image owner, fun g f => ?_⟩
    rw [(E.exists_move _).choose_spec x, along_self o (cell.surjective.forall.2 fun p m => by simp [f p.1 ⟨_, m, block_index_cell p⟩])]

theorem perm_π (g) (x : On (dom F) X) : perm g (E.π X) = E.π (along (lift g) X) := (E.exists_move g).choose_spec x

theorem on_π (x : On (dom F) X) (o : On (owner ⁻¹' S) X) : On S (E.π X) := by
  obtain ⟨A, l, a, o⟩ := On.exists_countable o
  refine ⟨_, Set.image_subset_iff.2 l, a.image owner, fun g f => ?_⟩
  rw [E.perm_π g x, along_self o (cell.surjective.forall.2 fun p m => by simp [f p.1 ⟨_, m, block_index_cell p⟩])]

variable {E} in
protected theorem At.perm {Y} (h : E.At F X Y) (g : Perm Site) : E.At (F.image g) (along (lift g) X) (perm g Y) :=
  ⟨on_lift g h.mem, by simpa [E.along_lo (σ := g)] using (along (lift g)).mono h.ge,
    by simpa [E.along_hi (σ := g)] using (along (lift g)).mono h.le, by rw [← E.perm_π g h.mem, h.eq]⟩

instance : Invariant E.Direct where
  bdl_perm g Y := by obtain ⟨F, X, h⟩ := E.exists_at Y; rw [(h.perm g).bundle_iff_bundle, h.bundle_iff_bundle]; exact bundle_along.2
  ht_perm g Y b := by
    obtain ⟨F, X, h⟩ := E.exists_at Y
    rw [h.bundle_iff_bundle] at b; rw [(h.perm g).ht_eq (bundle_along.2 b), h.ht_eq b, ht_along b, E.mass_image (u := lift g) (by simp)]
  vol_perm g D Y := by
    obtain ⟨F, X, h⟩ := E.exists_at Y
    refine ((h.perm g).volume_eq D).trans (.trans ?_ (h.volume_eq D).symm)
    rw [E.mass_image (u := lift g) (by simp), ← E.along_lo (u := lift g) (by simp), ← Lax.map_pow, vol_along, vol_along]

def ext : Ext L E.Direct where
  toHom := .mk' (fun X => E.π (along plain X)) (fun X Y => by simpa using (E.induces ∅).inf (on_plain _ X) (on_plain _ Y))
    (fun f X => by simpa using (E.induces ∅).map f (on_plain _ X)) fun f X => by simpa using (E.induces ∅).comap f (on_plain _ X)
  rk_eq X := by simpa [Hom.mk'] using (E.at_empty (on_plain _ X)).rk_eq
  bdl_iff := (E.at_empty (on_plain ..)).bundle_iff_bundle.trans bundle_along
  ht_eq b := ((E.at_empty (on_plain ..)).ht_eq (bundle_along.2 b)).trans (by simp [ht_along b])
  div := .id
  div_sup _ _ := rfl
  divisorDegree_div _ := rfl
  vol_eq D X := ((E.at_empty (on_plain _ X)).volume_eq D).trans (by simp [vol_bot])
  map_perm g X := .trans (congrArg E.π <| by
    rw [perm_eq_along, along_along (w := plain.trans (lift g)) (on_univ X) (by simp), along_along (w := plain.trans (lift g)) (on_univ X) (by simp)])
    (E.perm_π g (on_plain ∅ X)).symm

theorem keeps_ext : E.ext.Keeps := fun _ _ D _ _ _ R' R p h => (E.at_empty (on_plain _ R')).bound (D := D) (E.at_empty (on_plain _ R)) p fun X b => by
  obtain ⟨g, e⟩ := exists_perm_eq plain (R'.prod R)
  simp only [Lax.map_prod, Lin.Sub.prod_inj] at e
  obtain ⟨X, rfl⟩ : ∃ Y, perm g Y = X := ⟨_, perm_perm_inv g X⟩
  rw [subbundle_perm_iff] at b; simpa [e, deg_perm, b] using h X b

structure Over (A : Set Site) (F : Finset Site) (X : L.Sub ι) (Y : E.Direct.Sub ι) : Prop extends E.At F X Y where
  sites : On A X
  blocks : ∀ s ∈ F, ∀ t, cell (s, some t) ∈ A

variable {E} {Y Y' : E.Direct.Sub ι}

theorem exists_over (o : On S Y) (l : S ⊆ A) (i : (A \ S).Infinite) : ∃ F X, E.Over (owner ⁻¹' A) F X Y := by
  obtain ⟨F, X, h⟩ := E.exists_at Y
  obtain ⟨C, c, x⟩ := exists_on X
  obtain ⟨T, m, t, o⟩ := On.exists_countable o
  obtain ⟨g, f, r⟩ := exists_into t ((c.image owner).union F.countable_toSet) (i.mono (Set.sdiff_subset_sdiff_right m))
  replace r := Set.image_subset_iff.1 (r.trans (show _ ⊆ A by grind))
  exact ⟨_, _, On.fixed o f ▸ h.perm g, on_along x (cell.surjective.forall.2 fun p m => by simpa using r (.inl ⟨_, m, rfl⟩)),
    Finset.forall_mem_image.2 fun s m _ => by simpa using r (.inr m)⟩

theorem exists_over₂ (o' : On S Y') (o : On S Y) (l : S ⊆ A) (i : (A \ S).Infinite) :
    ∃ F X' X, E.Over (owner ⁻¹' A) F X' Y' ∧ E.Over (owner ⁻¹' A) F X Y := by
  obtain ⟨F, _, h', x', f⟩ := exists_over o' l i; obtain ⟨G, _, h, x, g⟩ := exists_over o l i
  have k := Finset.forall_mem_union.2 ⟨f, g⟩
  exact ⟨F ∪ G, _, _, ⟨h'.up (by simp), mem_ind (E.on_lo k) (E.on_hi k) x', k⟩, h.up (by simp), mem_ind (E.on_lo k) (E.on_hi k) x, k⟩

namespace Over
variable {U : L.Sub κ} {V : E.Direct.Sub κ} (h : E.Over A F X Y) (k : E.Over Aᶜ G U V)
include h k

theorem tens : E.At (F ∪ G) ((E.lo (F ∪ G)).pow _ ⊔ X.tens U) (Y.tens V) := by
  have t := E.times h.blocks k.blocks; have i := E.induces (F ∪ G); have := i.bot
  have f : F ⊆ F ∪ G := by simp
  have g : G ⊆ F ∪ G := by simp
  have := on_dom h.mem f; have := on_dom k.mem g; have := on_dom (E.induces F).top f; have := on_dom (E.induces G).top g
  have e : (E.hi (F ∪ G)).pow (ι × κ) = ((E.hi F).pow ι).tens ((E.hi G).pow κ) := by rw [Times.pow_tens, t.top]
  refine ⟨by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), le_sup_left, sup_le i.pow_le (e ▸ tens_mono h.le k.le), ?_⟩
  have key {ι α μ : Type} [Finite ι] [Finite α] [Finite μ] {F X} {Y : E.Direct.Sub ι} (h : E.At F X Y) (f : α → Mat μ ι) :
      (inter fun a => Y.comap (f a)) = E.π (inter fun a => X.comap (f a)) := by
    rw [(E.induces F).inter (fun _ => (On _).comap h.mem) fun _ => (pow_le_comap ..).trans (Lin.Sub.comap_mono _ h.ge)]
    simp only [(E.induces F).comap _ h.mem h.ge, h.eq]
  rw [t.bot_sup_tens h.ge h.le k.ge k.le, i.inf (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) le_sup_left, i.bot_sup (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), i.bot_sup (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))),
    show Y.tens V = E.π (X.left κ) ⊓ E.π (U.right ι) from congrArg₂ _ (key h.toAt _) (key k.toAt _),
    ← i.inf_top (X := X.left κ) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), ← i.inf_top (X := U.right ι) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), e, ← tens_top, ← top_tens, ← tens_inf, ← tens_inf]
  simp [h.le, k.le]

theorem rk_tens : rk (Y.tens V) = rk Y * rk V := by
  have t := E.times h.blocks k.blocks; have := t.b; have := t.b'; have := h.sites; have := k.sites
  have r := rk_sup_add_inf ((E.lo (F ∪ G)).pow _) (X.tens U)
  rw [t.bot_inf_tens h.ge h.le k.ge k.le, rk_tens_sup_tens (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) h.ge k.ge, GaussianFoundations.rk_tens (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))), ← h.rk_eq, ← k.rk_eq] at r
  have m : E.mass (F ∪ G) = E.mass F * E.mass G := t.size
  exact mul_left_cancel₀ (E.mass_pos (F ∪ G)).ne' (by linear_combination (h.tens k).rk_eq + r - rk Y * rk V * m)

theorem deg_tens (D : ι → L.Div) (D' : κ → L.Div) (a : Bdl X) (b : Bdl U) :
    deg (L := E.Direct) (fun p => (D p.1 + D' p.2 : L.Div)) (Y.tens V) = rk V * deg (L := E.Direct) D Y + rk Y * deg (L := E.Direct) D' V := by
  have t := E.times h.blocks k.blocks; have := t.b; have := t.b'; have := h.sites; have := k.sites
  have r := (twisted_slopes_add_of_indep D D' ⟨E.finiteHeight_lo_pow, a, h.ge⟩ ⟨E.finiteHeight_lo_pow, b, k.ge⟩).degree_eq
  rw [← t.bot_inf_tens h.ge h.le k.ge k.le, ← t.deg_bot_sup h.ge h.le k.ge k.le D D' h.sites k.sites a b (Bdl.tens a b) inf_le_right le_rfl,
    ← (h.tens k).deg_eq _ (Bdl.sup E.finiteHeight_lo_pow (Bdl.tens a b)), ← h.deg_eq D a, ← k.deg_eq D' b, ← h.rk_eq, ← k.rk_eq,
    show E.mass (F ∪ G) = E.mass F * E.mass G from t.size] at r
  exact mul_left_cancel₀ (mul_pos (E.mass_pos F) (E.mass_pos G)).ne' (r.trans (by ring))

variable {X' U' V'} (h' : E.Over A F X' Y') (k' : E.Over Aᶜ G U' V') (D : ι → L.Div) (D' : κ → L.Div) (p : IsSubbundlePair X' X) (q : IsSubbundlePair U' U)
include h' k' p q

private theorem span : E.At (F ∪ G) ((E.lo (F ∪ G)).pow _ ⊔ (X'.tens U ⊔ X.tens U')) (Y'.tens V ⊔ Y.tens V') ∧
    (E.lo (F ∪ G)).pow _ ⊓ X.tens U ≤ X'.tens U ⊔ X.tens U' ∧ letI d := deg fun p : ι × κ => D p.1 + D' p.2
    d ((E.lo (F ∪ G)).pow _ ⊔ X.tens U) - d ((E.lo (F ∪ G)).pow _ ⊔ (X'.tens U ⊔ X.tens U')) = d (X.tens U) - d (X'.tens U ⊔ X.tens U') := by
  have t := E.times h.blocks k.blocks
  have low := (t.bot_inf_tens h.ge h.le k.ge k.le).trans_le (sup_le_sup (tens_mono h'.ge le_rfl) (tens_mono le_rfl k'.ge))
  have d {Z} := t.deg_bot_sup (Z := Z) h.ge h.le k.ge k.le D D' h.sites k.sites p.2 q.2
  refine ⟨by rw [sup_sup_distrib_left]; exact (h'.tens k).sup (h.tens k'), low, ?_⟩
  linear_combination d (Bdl.tens p.2 q.2) inf_le_right le_rfl -
    d (Bdl.sup (Bdl.tens p.1 q.2) (Bdl.tens p.2 q.1)) low (sup_le (tens_mono p.3 le_rfl) (tens_mono le_rfl q.3))

theorem deg_span : letI d := deg (L := E.Direct) fun p : ι × κ => (D p.1 + D' p.2 : L.Div)
    d (Y'.tens V ⊔ Y.tens V') = d (Y'.tens V) + d (Y.tens V') - d (Y'.tens V') := by
  obtain ⟨s, -, d⟩ := span h k h' k' D D' p q
  have r := twisted_slopes_add_of_indep D D' p q (On.indep_compl ((On _).prod h'.sites h.sites) ((On _).prod k'.sites k.sites))
  have e := r.degree_eq
  have e₁ := (h.tens k).deg_eq (fun p => D p.1 + D' p.2) (Bdl.sup E.finiteHeight_lo_pow r.pair.2)
  rw [show rk X - rk X' = E.mass F * (rk Y - rk Y') by linear_combination h'.rk_eq - h.rk_eq,
    show rk U - rk U' = E.mass G * (rk V - rk V') by linear_combination k'.rk_eq - k.rk_eq] at e
  have m : E.mass (F ∪ G) = E.mass F * E.mass G := (E.times h.blocks k.blocks).size
  rw [h.deg_tens k D D' p.2 q.2, m] at e₁
  refine mul_left_cancel₀ (E.mass_pos (F ∪ G)).ne' ((s.deg_eq _ (Bdl.sup E.finiteHeight_lo_pow r.pair.1)).trans ?_)
  rw [m, h'.deg_tens k D D' p.1 q.2, h.deg_tens k' D D' p.2 q.1, h'.deg_tens k' D D' p.1 q.1]
  linear_combination -d - e - e₁ + E.mass G * (rk V - rk V') * (h.deg_eq D p.2 - h'.deg_eq D p.1) +
    E.mass F * (rk Y - rk Y') * (k.deg_eq D' q.2 - k'.deg_eq D' q.1)

theorem slopes {a b m m'} (e : SlopesNear (L := E.Direct) D Y' Y a m) (e' : SlopesNear (L := E.Direct) D' V' V b m') :
    SlopesNear (L := E.Direct) (fun p => (D p.1 + D' p.2 : L.Div)) (Y'.tens V ⊔ Y.tens V') (Y.tens V) (a + b)
      ((rk V - rk V') * m + (rk Y - rk Y') * m') := by
  obtain ⟨s, low, d⟩ := span h k h' k' D D' p q
  have r := (twisted_slopes_add_of_indep D D' p q (On.indep_compl ((On _).prod h'.sites h.sites) ((On _).prod k'.sites k.sites))).pair
  refine (s.slopesNear_iff (h.tens k) (HarderNarasimhanLattice.Pair.sup (.refl E.finiteHeight_lo_pow) r)).2 fun Z c l l' => ?_
  have key := (PreModel₂.slopes_tens D D' h'.sites h.sites k'.sites k.sites p.1 p.2 q.1 q.2 p.3 q.3).2 _ _ _ _ ((h'.slopesNear_iff h.toAt p).1 e)
    ((k'.slopesNear_iff k.toAt q).1 e') _ (Bdl.inf c r.2) (le_inf (le_sup_right.trans l) r.3) inf_le_right
  have e := deg_sup_add_inf (fun p => D p.1 + D' p.2) c r.2; have r₁ := rk_sup_add_inf Z (X.tens U)
  have r₂ := rk_sup_add_inf ((E.lo (F ∪ G)).pow _) (X.tens U); have r₃ := rk_sup_add_inf ((E.lo (F ∪ G)).pow _) (X'.tens U ⊔ X.tens U')
  rw [(sup_le l' le_sup_right).antisymm (sup_le_sup_right (le_sup_left.trans l) _)] at e r₁
  rw [(inf_le_inf_left _ r.3).antisymm (le_inf inf_le_left low)] at r₃
  rw [show E.mass (F ∪ G) = E.mass F * E.mass G from (E.times h.blocks k.blocks).size]
  linear_combination key + e + d + (a + b) * (r₁ - r₂ + r₃) + E.mass F * m * (k'.rk_eq - k.rk_eq) + E.mass G * m' * (h'.rk_eq - h.rk_eq)

end Over

instance : Tensor E.Direct where
  rk_tens x y := by
    obtain ⟨_, _, A, -, x, -, y, l, l', i, j⟩ := exists_room x x y y
    obtain ⟨_, _, h⟩ := exists_over x l i; obtain ⟨_, _, k⟩ := exists_over y l' j
    exact h.rk_tens k

instance : PreModel₂ E.Direct where
  exists_packing ι _ _ := let ⟨_, p, n⟩ := World.exists_packing (L := L) ι; ⟨_, p.hom E.ext.toHom, E.ext.neutral_iff.2 n⟩
  deg_tens D D' _ _ _ x y a b := by
    obtain ⟨_, _, A, -, x, -, y, l, l', i, j⟩ := exists_room x x y y
    obtain ⟨_, _, h⟩ := exists_over x l i; obtain ⟨_, _, k⟩ := exists_over y l' j
    exact h.deg_tens k D D' (h.bundle_iff_bundle.1 a) (k.bundle_iff_bundle.1 b)
  slopes_tens {ι κ _ _} D D' _ Y' Y V' V x' x y' y a' a b' b p q := by
    obtain ⟨_, _, A, x', x, y', y, l, l', i, j⟩ := exists_room x' x y' y
    obtain ⟨F, X', X, h', h⟩ := exists_over₂ x' x l i; obtain ⟨G, U', U, k', k⟩ := exists_over₂ y' y l' j
    replace p : IsSubbundlePair X' X := ⟨h'.bundle_iff_bundle.1 a', h.bundle_iff_bundle.1 a, (h'.le_iff h.toAt).2 p⟩
    replace q : IsSubbundlePair U' U := ⟨k'.bundle_iff_bundle.1 b', k.bundle_iff_bundle.1 b, (k'.le_iff k.toAt).2 q⟩
    exact ⟨h.deg_span k h' k' D D' p q, fun _ _ _ _ => h.slopes k h' k' D D' p q⟩

end Constant
end GaussianFoundations.Limit
end
end

-- Limit/TensorFactor.lean
section
noncomputable section
namespace GaussianFoundations.Limit
open Filter Lin.Sub Equiv

structure Factors {L : Lin} [Sited L] [Degrees L] (S : Set Site) (B T : L.Sub Unit) (d : ∀ {ι : Type} [Finite ι], L.Sub ι → L.Sub ι) : Prop where
  induces : Induces (On .univ) B T d
  ht_le {ι : Type} [Finite ι] {X : L.Sub ι} : Bdl X → Bdl (d X) ∧ ht (d X) ≤ ht X / (rk T - rk B)
  exists_near {ι : Type} [Finite ι] {X Z : L.Sub ι} : B.pow ι ≤ X → X ≤ T.pow ι → Bdl Z →
    ∃ Y, Bdl Y ∧ dist Y X ≤ (rk T - rk B) * dist Z (d X) ∧ ht Y ≤ (rk T - rk B) * ht Z
  off {ι : Type} [Finite ι] {X : L.Sub ι} : On Sᶜ X → d X = X
  map_perm {ι : Type} [Finite ι] {g : Perm Site} (X : L.Sub ι) : (∀ s ∈ S, g s = s) → d (perm g X) = perm g (d X)

structure CountableBlockShift (S : Set Site) where
  first : Site
  next : Site → Site
  move : Site ↪ Site
  first_mem : first ∈ S
  next_mem : ∀ s ∈ S, next s ∈ S
  range_next : Set.range next = {first}ᶜ
  move_some (s t) : move (cell (s, some t)) = cell (next s, some t)
  move_none : ∀ s ∈ S, move (cell (s, none)) = cell (first, some s)
  move_off : ∀ s ∉ S, ∀ o, move (cell (s, o)) = cell (s, o)

theorem nonempty_hotel {S : Set Site} (i : S.Infinite) : Nonempty (CountableBlockShift S) := by
  classical
  obtain ⟨e, i, m⟩ : ∃ u : ℕ → Site, u.Injective ∧ ∀ n, u n ∈ S :=
    ⟨fun n => i.natEmbedding _ n, Subtype.val_injective.comp (i.natEmbedding _).injective, fun n => (i.natEmbedding _ n).2⟩
  obtain ⟨σ, p, q⟩ : ∃ σ : Site → Site, (∀ n, σ (e n) = e (n + 1)) ∧ ∀ s, (¬∃ n, e n = s) → σ s = s :=
    ⟨e.extend (fun n => e (n + 1)) id, i.extend_apply _ _, fun _ => Function.extend_apply' _ _ _⟩
  have ne s : σ s ≠ e 0 := by by_cases h : ∃ n, e n = s <;> grind
  have inj : σ.Injective := fun s t _ => by by_cases h : ∃ n, e n = s <;> by_cases k : ∃ n, e n = t <;> grind
  let u : Site × Option Site → Site × Option Site := fun | (s, some t) => (σ s, some t) | (s, none) => if s ∈ S then (e 0, some s) else (s, none)
  have v : u.Injective := by rintro ⟨s, _ | _⟩ ⟨t, _ | _⟩ <;> dsimp only [u] <;> grind
  refine ⟨e 0, σ, ⟨cell ∘ u ∘ cell.symm, by simpa⟩, m 0, fun s _ => by by_cases h : ∃ n, e n = s <;> grind,
    (Set.range_subset_iff.2 ne).antisymm fun s n => ?_, by simp [u], by simp +contextual [u], fun s n o => ?_⟩
  · obtain ⟨_ | k, rfl⟩ | h := em (∃ n, e n = s)
    exacts [(n rfl).elim, ⟨_, p k⟩, ⟨_, q s h⟩]
  · cases o <;> simp [u, n, q s (by grind)]

variable {L : Lin} [World L] {ι : Type} [Finite ι] {X : L.Sub ι} {F G : Finset Site} {S A : Set Site}

theorem exists_along_eq {u : Site ↪ Site} (x : On (u '' A) X) : ∃ Y, On A Y ∧ along u Y = X := by
  obtain ⟨T, l, t, x⟩ := On.exists_countable x
  obtain ⟨T, m, rfl⟩ := Set.subset_image_iff.1 l
  obtain ⟨g, e⟩ := Site.exists_extend (Set.countable_of_injective_of_countable_image u.injective.injOn t) u.injective.injOn
  have y : On T (perm g⁻¹ X) := by rwa [← on_image_perm (g := g), perm_perm_inv, Set.image_congr e]
  exact ⟨_, On.mono y m, by simp [along_eq y e]⟩

theorem Constant.exists_factors (E : Constant L) (c : S.Countable) (H : CountableBlockShift S) (ob : On S E.bot) (ot : On S E.top) :
    ∃ d : ∀ {ι : Type} [Finite ι], E.Direct.Sub ι → E.Direct.Sub ι, Factors S (E.ext E.bot) (E.ext E.top) d := by
  let N (F : Finset Site) := F.image H.next ∪ {H.first}
  let B F := E.hi F ⊓ along plain E.bot ⊔ E.lo F ⊓ along plain E.top
  let T F := E.hi F ⊓ along plain E.top
  have ne (F : Finset Site) : H.first ∉ F.image H.next := by simpa using fun s _ => H.range_next.le ⟨s, rfl⟩
  have mN F : E.mass (N F) = E.mass F * E.size := by rw [← E.mass_image H.move_some F, ← E.mass_insert (ne F)]; simp [N]
  have mv {Q : L.Sub Unit} (o : On S Q) : along H.move (along plain Q) = along (block H.first) Q := along_along o H.move_none
  have t (F : Finset Site) := E.times (F := F.image H.next) (G := {H.first}) (A := dom (F.image H.next)) (fun _ m => by simp only [cell_mem_dom, m]; simp)
    (by simpa using ne F)
  have eB F : along H.move (B F) = E.lo (N F) := by rw [(t F).bot]; simp [B, mv, ob, ot, E.along_hi H.move_some, E.along_lo H.move_some]
  have eT F : along H.move (T F) = E.hi (N F) := by rw [(t F).top]; simp [T, mv, ot, E.along_hi H.move_some]
  have oN {ι : Type} [Finite ι] {F} {X : L.Sub ι} (x : On (dom F) X) : On (dom (N F)) (along H.move X) := on_along x <| cell.surjective.forall.2 <| by
    rintro ⟨s, _ | t⟩ m
    · by_cases s ∈ S <;> simp [H.move_none, H.move_off, N, *]
    · simpa [H.move_some, N] using .inr ⟨s, by simpa using m, rfl⟩
  have j F : Induces (On (dom F)) (B F) (T F) fun X => E.π (along H.move X) :=
    .comp _ (eB F ▸ eT F ▸ E.induces (N F)) ((On _).sup ((On _).inf (E.induces F).top (on_plain ..)) ((On _).inf (E.induces F).bot (on_plain ..)))
      ((On _).inf (E.induces F).top (on_plain ..)) oN
  have aQ (ι : Type) [Finite ι] F (Q : L.Sub Unit) : E.At F (ind (E.lo F) (E.hi F) ((along plain Q).pow ι)) ((E.ext Q).pow ι) := by
    rw [← Lax.map_pow, ← Lax.map_pow]; exact E.at_ind (on_plain ..)
  have cut {ι : Type} [Finite ι] {F} {X : L.Sub ι} {Y} (h : E.At F X Y) Z : X ⊓ ind (E.lo F) (E.hi F) Z = (E.lo F).pow ι ⊔ X ⊓ Z := by
    rw [ind, inf_comm, sup_inf_assoc_of_le _ h.ge, inf_assoc, inf_eq_right.2 h.le, inf_comm]
  have rank {ι : Type} [Finite ι] {F} {X : L.Sub ι} {Y} (h : E.At F X Y) :
      E.size * rk (E.π (along H.move X)) = rk (Y ⊓ (E.ext E.top).pow ι) - rk (Y ⊓ (E.ext E.bot).pow ι) := by
    have r := (j F).rk_eq h.mem; have p := (h.inf (aQ ι F E.top)).rk_eq; have q := (h.inf (aQ ι F E.bot)).rk_eq
    rw [← (along H.move).rk_eq (T F), ← (along H.move).rk_eq (B F), eT, eB, ← mass, mN] at r
    simp only [T, B, Lin.Sub.pow_inf, Lin.Sub.pow_sup, cut h] at r p q
    have l := pow_mono (κ := ι) ((along plain).mono E.lt.le); have := h.ge; have := h.le
    generalize (along plain E.bot).pow ι = b, (along plain E.top).pow ι = t at r p q l
    rw [show X ⊓ ((E.hi F).pow ι ⊓ t) = X ⊓ t by order, sup_comm, inf_comm X (_ ⊔ _), sup_inf_assoc_of_le _ (inf_le_left.trans h.ge),
      show (E.hi F).pow ι ⊓ b ⊓ X = X ⊓ b by order] at r
    have e := rk_sup_add_inf ((E.lo F).pow ι ⊓ t) (X ⊓ b); have e' := rk_sup_add_inf ((E.lo F).pow ι) (X ⊓ t)
    rw [show (E.lo F).pow ι ⊓ t ⊓ (X ⊓ b) = (E.lo F).pow ι ⊓ (X ⊓ b) by order] at e; rw [← inf_assoc, inf_eq_left.2 h.ge] at e'
    exact mul_left_cancel₀ (E.mass_pos F).ne' (by linarith [rk_sup_add_inf ((E.lo F).pow ι) (X ⊓ b)])
  have up {ι : Type} [Finite ι] {F G} {X X' : L.Sub ι} {Y} (h : E.At F X Y) (k : E.At G X' Y) (l : F ⊆ G) :
      E.π (along H.move X) = E.π (along H.move X') := by
    refine eq_of_le_of_rk_le ?_ (mul_left_cancel₀ E.size_pos.ne' ((rank k).trans (rank h).symm)).le
    refine ((j G).inf_top (on_dom h.mem l)).ge.trans ((j G).mono ((On _).inf (on_dom h.mem l) ((On _).pow (j G).top)) k.mem ?_)
    exact ((h.up l).eq_iff k).2 rfl ▸ le_sup_of_le_right (inf_le_inf_left _ (pow_mono inf_le_left))
  have ex (ι : Type) [Finite ι] (Y : E.Direct.Sub ι) : ∃ Z, ∀ {F X}, E.At F X Y → Z = E.π (along H.move X) := by
    obtain ⟨G, U, k⟩ := E.exists_at Y
    exact ⟨E.π (along H.move U), fun {F X} h => have u := h.up (G := F ∪ G) (by simp); (up k u (by simp)).trans (up h u (by simp)).symm⟩
  choose d ex using ex
  have e {ι : Type} [Finite ι] {F} {X : L.Sub ι} {Y} (h : E.At F X Y) := ex _ _ h
  have aD {ι : Type} [Finite ι] {F} {X : L.Sub ι} {Y} (h : E.At F X Y) : E.At (N F) (along H.move (ind (B F) (T F) X)) (d ι Y) := by
    simpa only [e h, ind, Hom.map_sup, Hom.map_inf, Lax.map_pow, eB, eT] using E.at_ind (oN h.mem)
  have split {ι : Type} [Finite ι] {F} {X : L.Sub ι} {Y} (h : E.At F X Y) (l : Y ≤ (E.ext E.top).pow ι) : X ⊓ (T F).pow ι ⊔ (E.lo F).pow ι = X := by
    rw [Lin.Sub.pow_inf, ← inf_assoc, inf_eq_left.2 h.le, sup_comm, ← cut h, inf_eq_left.2 ((h.le_iff (aQ ..)).2 l)]
  have size : rk (E.ext E.top) - rk (E.ext E.bot) = E.size := by simp [Subquot.size]
  refine ⟨d _, ⟨on_univ _, on_univ _, by simpa [lt_iff_le_not_ge] using E.lt, fun {_ _ _ _ f Y Y'} _ _ l => ?_, fun {_ _ Y} _ => ?_,
    fun {ι κ _ _} f Y _ l => ?_⟩, fun {_ _ Y} b => ?_, fun {ι _ Y Z} l l' z => ?_, fun {_ _ Y} o => ?_, fun {_ _ g} Y f => ?_⟩ <;> beta_reduce
  · obtain ⟨F, X, X', h, k⟩ := E.exists_at₂ Y Y'
    rw [e h, e k]; exact (j F).le_comap h.mem k.mem (inf_eq_left.1 (((h.fibre f k).eq_iff h).2 (inf_eq_left.2 l)))
  · obtain ⟨F, X, h⟩ := E.exists_at Y; rw [size, e h, rank h]
  · obtain ⟨F, X, h⟩ := E.exists_at Y
    have x := (On _).inf h.mem ((On _).pow (j F).top)
    have z : E.π (along H.move ((E.lo F).pow κ)) = ⊥ := by simpa [E.size_pos.ne'] using rank (E.at_bot (ι := κ) F)
    rw [e h, e (h.map f), ← (j F).inf_top h.mem, ← (j F).map f x inf_le_right]
    conv_lhs => rw [← split h l, Lin.Sub.map_sup, sup_assoc, sup_eq_right.2 (map_le_iff.2 (pow_le_comap _ f))]
    rw [(j F).sup ((On _).map x) (E.at_bot F).mem (map_le_iff.2 (inf_le_right.trans (pow_le_comap _ f))), z, sup_bot_eq]
  · obtain ⟨F, X, h⟩ := E.exists_at Y
    have k := E.at_ind (oN h.mem); have x := h.bundle_iff_bundle.1 b; have y := (bundle_along (u := H.move)).2 x
    rw [e h, k.bundle_iff_bundle, k.ht_eq (E.finiteHeight_ind y), h.ht_eq x, size, div_div, ← mN, ← ht_along (u := H.move) x]
    exact ⟨E.finiteHeight_ind y, div_le_div_of_nonneg_right (E.ht_ind_le y) (E.mass_pos _).le⟩
  · have tN : Tendsto N atTop atTop := tendsto_atTop_finset_of_monotone (fun _ _ _ => by dsimp [N]; gcongr) fun s => by
      obtain rfl | n := eq_or_ne s H.first
      · exact ⟨∅, by simp [N]⟩
      obtain ⟨s, rfl⟩ := H.range_next.ge n; exact ⟨{s}, by simp [N]⟩
    obtain ⟨F, ⟨X, h⟩, U, k⟩ := ((E.eventually_at Y).and (tN.eventually (E.eventually_at Z))).exists
    obtain ⟨g, f, o⟩ := exists_perm_on (A := H.move '' dom F) (fun c => uncountable_dom F (Set.countable_of_injective_of_countable_image H.move.injective.injOn c))
      (on_along ((j F).mem h.mem) fun _ => Set.mem_image_of_mem _) U
    obtain ⟨V, v, q⟩ := exists_along_eq o
    have b : Bdl V := by rwa [← bundle_along, q, subbundle_perm_iff, ← k.bundle_iff_bundle]
    have r : ind (E.lo F) (E.hi F) (ind (B F) (T F) X) = X := by
      have p := ((aQ ι F _).le_iff h).2 l; have s := split h l'; have := h.le
      simp only [ind, B, T, Lin.Sub.pow_inf, Lin.Sub.pow_sup] at p s ⊢; order
    refine ⟨_, (E.at_ind v).bundle_iff_bundle.2 (E.finiteHeight_ind b), le_of_mul_le_mul_left ?_ (E.mass_pos F), ?_⟩
    · rw [size, ← mul_assoc, ← mN, ← k.dist_eq (aD h), ← (E.at_ind v).dist_eq h, ← (perm g).dist_eq U, f, ← q, Emb.dist_eq]
      conv_lhs => rw [← r]
      exact dist_ind_le ..
    · rw [(E.at_ind v).ht_eq (E.finiteHeight_ind b), k.ht_eq (k.bundle_iff_bundle.1 z), size, mN, mul_comm, div_mul_eq_mul_div, mul_div_mul_right _ _ E.size_pos.ne',
        ← ht_perm g (k.bundle_iff_bundle.1 z), ← q, ht_along b]
      exact div_le_div_of_nonneg_right (E.ht_ind_le b) (E.mass_pos F).le
  · obtain ⟨A, l, a, o⟩ := On.exists_countable o
    obtain ⟨U, -, i, u⟩ := exists_infinite (c.union a)
    obtain ⟨F, X, h⟩ := exists_over o l (i.mono (by clear * - u; grind))
    rw [e h.toAt, along_self h.sites (cell.surjective.forall.2 fun p m => (H.move_off p.1 (by simpa using m) _).symm), h.eq]
  · obtain ⟨F, X, h⟩ := E.exists_at Y
    rw [e h, e (h.perm g), E.perm_π g (oN h.mem), along_along (w := (lift g).trans H.move) (on_univ X) fun _ _ => rfl,
      along_along (w := (lift g).trans H.move) (on_univ X) (cell.surjective.forall.2 fun ⟨s, o⟩ _ => ?_)]
    by_cases m : s ∈ S
    · cases o <;> simp [H.move_none s m, H.move_some, f s m, f _ H.first_mem, f _ (H.next_mem s m)]
    · simp [H.move_off s m, H.move_off (g s) fun n => m (g.injective (f _ n) ▸ n)]

end GaussianFoundations.Limit
end
end

-- Limit/DirectLimitSwaps.lean
section
noncomputable section
namespace GaussianFoundations.Limit
open Lin.Sub Equiv
variable {L K : Lin} {ι κ : Type} [Finite ι] [Finite κ] {G : L.Sub (Unit ⊕ Unit)} {X Y : L.Sub ι} {B T : L.Sub Unit}

theorem Carries.hom (h : Carries G X Y) (φ : Hom L K) : Carries (φ G) (φ X) (φ Y) :=
  ⟨by simpa using congrArg (φ ·) h.source, by simpa using congrArg (φ ·) h.target, by simpa using congrArg (φ ·) h.functional,
    by simpa using congrArg (φ ·) h.injective, by simpa [each] using congrArg (φ ·) h.takes⟩

theorem Induces.carries [Ranked L] [Ranked K] {P : Class L} {π : ∀ {ι : Type} [Finite ι], L.Sub ι → K.Sub ι} (h : Induces P B T π)
    (c : Carries G (X.prod (B.prod T)) (Y.prod (B.prod T))) (g : P G) (x : P X) (y : P Y) (l : B.pow ι ≤ X) (l' : B.pow ι ≤ Y) :
    Carries (π G) (π X) (π Y) := by
  obtain ⟨θ, m, e⟩ := carries_iff.1 c
  have eX a : a ∈ X ↔ (fun i => θ (a i)) ∈ Y := by simpa using e (Sum.elim a 0)
  have eB a : (fun _ => θ a) ∈ B ↔ (fun _ => a) ∈ B := by simpa using (e (Sum.elim 0 (Sum.elim (fun _ => a) 0))).symm
  have eT a : (fun _ => θ a) ∈ T ↔ (fun _ => a) ∈ T := by simpa using (e (Sum.elim 0 (Sum.elim 0 fun _ => a))).symm
  have b := h.bot; have t := h.top
  have onto (f : Mat _ Unit) (l : T ≤ (G ⊓ T.pow _).map f) : (π G).map f = ⊤ := by
    rw [← h.inf_top g, ← h.map f (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) inf_le_right, h.eq_top (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by simpa)]
  have inj (f : Mat _ Unit) (l : G ⊓ B.comap f ≤ B.pow _) : π G ⊓ ker f = ⊥ := by
    rw [ker, ← h.eq_bot b (by simp), ← h.fibre f g b (by simp), h.eq_bot (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) l]
  refine ⟨onto _ fun a k => ⟨Sum.elim a (θ ∘ a), ?_, by simp⟩, onto _ fun a k => ⟨Sum.elim (θ.symm ∘ a) a, ?_, by simp⟩, inj _ fun a => ?_, inj _ fun a => ?_, ?_⟩
  · simpa [m, eT, Unique.forall_iff] using k
  · simpa [m, ← eT (θ.symm _), Unique.forall_iff] using k
  · exact fun ⟨p, q⟩ => mem_pow.2 fun | .inl () => by simpa using q | .inr () => by simpa [(m _).1 p, eB] using q
  · exact fun ⟨p, q⟩ => mem_pow.2 fun | .inr () => by simpa using q | .inl () => by rw [← eB, ← (m _).1 p]; simpa using q
  have : each ι (π G) = π (each ι (B.pow _ ⊔ G)) := by
    rw [each, each, h.inter (fun _ => by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) fun _ => (pow_le_comap ..).trans (comap_mono _ le_sup_left)]
    simp only [h.comap _ (P.sup (P.pow b) g) le_sup_left, h.bot_sup g]
  have p : P (each ι (B.pow _ ⊔ G)) := by unfold each; (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))
  rw [this, ← h.fibre _ p x l, ← h.fibre _ p y l']
  refine congrArg π (Lin.Sub.ext fun a => and_congr_right fun (k : a ∈ each ..) => ?_)
  have : (fun i => a (.inr i)) - (fun i => θ (a (.inl i))) ∈ Y := l' <| mem_pow.2 fun i => by
    obtain ⟨u, p, q⟩ := mem_sup_iff_sub.1 (mem_comap.1 (mem_inter.1 k i))
    convert sub_mem (mem_pow.1 p (.inr ())) ((eB _).2 (mem_pow.1 p (.inl ()))) using 1
    ext; simpa [m, sub_eq_sub_iff_sub_eq_sub (b := u _)] using q
  change a ∈ X.comap _ ↔ a ∈ Y.comap _
  simp only [mem_comap, Mat.pull_app, eX]
  exact ⟨fun k => by simpa using add_mem this k, fun k => by simpa using sub_mem k this⟩

private theorem exists_finitary (g : Perm Site) (F : Finset Site) :
    ∃ (k : Perm Site) (G : Finset Site), F ⊆ G ∧ G.image k = G ∧ ∀ s, s ∈ F ∨ g s = s → k s = g s := by
  suffices ∃ (k : Perm Site) (G : Finset Site), F ⊆ G ∧ (∀ s ∉ G, k s = s) ∧ ∀ s, s ∈ F ∨ g s = s → k s = g s from
    this.imp fun k => .imp fun G h => ⟨h.1, by simpa [Finset.map_eq_image] using Finset.map_perm (σ := k) (s := G) fun s => not_imp_comm.1 (h.2.1 s), h.2.2⟩
  induction F using Finset.induction with
  | empty => exact ⟨1, ∅, by simp +contextual⟩
  | insert a F _ ih =>
    obtain ⟨k, G, l, p, q⟩ := ih
    have := k.injective; have := g.injective
    exact ⟨swap (k a) (g a) * k, {a, k a, g a} ∪ G, by grind, by simp only [Perm.mul_apply]; grind, by simp only [Perm.mul_apply]; grind⟩

theorem Constant.exactSwaps [World L] (E : Constant L) (sw : (Neutral : Class L).ExactSwaps) : (Neutral : Class E.Direct).ExactSwaps := by
  intro g R r f ι _ Y
  obtain ⟨F₀, X, h⟩ := E.exists_at Y
  obtain ⟨g', F, l, i, e⟩ := exists_finitary g F₀
  obtain ⟨k, q⟩ : ∃ k : Perm Site, ∀ s o, k (cell (s, o)) = cell (if o = none then g s else g' s, o) :=
    ⟨cell.permCongr (prodCongrLeft fun o => if o = none then g else g'), fun s o => by cases o <;> simp⟩
  have kB : perm k (E.lo F) = E.lo F := by rw [perm_eq_along, E.along_lo (σ := g') (by simp [q]), i]
  have kT : perm k (E.hi F) = E.hi F := by rw [perm_eq_along, E.along_hi (σ := g') (by simp [q]), i]
  have x := h.up l
  have y := (h.perm g).up (G := F) (Finset.image_subset_iff.2 fun s m => e s (.inl m) ▸ i ▸ Finset.mem_image_of_mem _ (l m))
  rw [along_eq (g := k) h.mem (cell.surjective.forall.2 fun ⟨s, o⟩ => by cases o <;> simp +contextual [q, e])] at y
  have w := (On _).prod (E.induces F).bot (E.induces F).top
  obtain ⟨A, m, a, o⟩ := On.exists_countable ((On _).prod ((On _).prod x.mem w) ((On _).prod y.mem w))
  obtain ⟨G, n, p, c⟩ := sw k (A ∩ owner ⁻¹' R) (a.mono (by simp))
    (cell.surjective.forall.2 fun ⟨s, o⟩ m => by have := f s (by simpa using m.2); simp [q, e s (.inr this), this])
    ((ind (E.lo F) (E.hi F) X).prod ((E.lo F).prod (E.hi F)))
  obtain ⟨C, u, v, p⟩ := On.exists_countable p
  obtain ⟨U, -, j, d⟩ := exists_infinite (r.union (a.preimage plain.injective))
  obtain ⟨t, s, z⟩ := exists_into (F := dom F ∩ owner ⁻¹' Rᶜ) a v ((j.image plain.injective.injOn).mono <| Set.image_subset_iff.2 fun s m => by
    simpa using Set.disjoint_left.1 d m)
  replace p := On.mono (T := dom F ∩ owner ⁻¹' Rᶜ) (On.image p t) (z.trans (Set.union_subset (fun s k => ⟨m k.2, fun n => u k.1 ⟨k.2, n⟩⟩) le_rfl))
  have p' := On.mono p Set.inter_subset_left
  replace s := On.fixed o s; rw [Lax.map_prod, Lin.Sub.prod_inj] at s
  rw [show perm k _ = (ind (E.lo F) (E.hi F) (perm k X)).prod ((E.lo F).prod (E.hi F)) from ?_] at c
  swap; simp [ind, kB, kT]
  replace c := c.hom (perm t).toHom; rw [s.1, s.2] at c
  replace c := (E.induces F).carries c p' x.mem y.mem le_ind le_ind; rw [x.eq, y.eq] at c
  exact ⟨_, (E.at_ind p').neutral (mem_ind (E.neutral_lo F) (E.neutral_hi F) (by simpa)), E.on_π p' (On.mono p Set.inter_subset_right), c⟩

end GaussianFoundations.Limit
end
end

-- Limit/Main.lean
section
noncomputable section
namespace GaussianFoundations
open Filter Topology Lin.Sub Limit

instance : HasLimits where
  out 𝒰 L _ _ l pos :=
    have := Unbounded.of_le_atTop l
    let ⟨K, w, ⟨Λ⟩⟩ := EquivariantLimit.exists_equivariantLimit 𝒰 L pos
    ⟨K, w, ⟨Λ, l⟩⟩

namespace Limit
variable {L K L' K' : Lin} [Tensor L] [Degrees L] [Tensor K] [Degrees K] [World L'] [World K'] {ι : Type} [Finite ι] {S : Set Site}

variable (L L') in
structure Power extends EquivariantLimit (hyperfilter ℕ) (fun _ => L) (fun _ => 1) L' where
  emb : Ext L L'
  keeps : emb.Keeps
  to_emb {ι : Type} [Finite ι] (X : L.Sub ι) : To (fun _ => X) (emb X)

instance {L : ℕ → Lin} {c L'} [∀ n, Ranked (L n)] [∀ n, Degrees (L n)] [Ranked L'] [Degrees L'] (Λ : Limit (hyperfilter ℕ) L c L') : Λ.Diagonal :=
  ⟨inferInstance⟩

variable (L) in
theorem exists_power [Invariant L] [PreModel₂ L] : ∃ (L' : Lin) (_ : World L'), Nonempty (Power L L') :=
  let ⟨K, w, ⟨Λ⟩⟩ := EquivariantLimit.exists_equivariantLimit (hyperfilter ℕ) (fun _ => L) fun _ => one_pos
  let ⟨φ, k, _, t⟩ := Λ.exists_ext
  ⟨K, w, ⟨Λ, φ, k, t⟩⟩

namespace Power
variable (Λ : Power L L')

theorem exists_termwise (Γ : Power K K') {f : L.Sub ι → K.Sub ι} {r : ℝ} (p : 0 < r) (d : ∀ X Y, dist (f X) (f Y) ≤ dist X Y / r)
    (b : ∀ X, Bdl X → Bdl (f X) ∧ ht (f X) ≤ ht X / r) (Y : L'.Sub ι) : ∃ Z, ∀ {X}, Λ.To X Y → Γ.To (fun n => f (X n)) Z := by
  obtain ⟨X, t⟩ := Λ.exists_to Y
  obtain ⟨S, s, o⟩ := exists_on_family fun n => f (X n)
  refine (Γ.exists_lim_of_on s o fun ε e => ?_).imp fun Z z _ h =>
    z.congr_dist (squeeze_zero (by simp) (fun _ => d ..) (by simpa using (h.dist_zero t).div_const r))
  obtain ⟨C, h⟩ := t.tame _ (mul_pos e p)
  exact ⟨C / r, h.mono fun n ⟨Z, z, l, h⟩ => ⟨_, (b Z z).1, (d ..).trans ((div_le_iff₀ p).2 l), by rw [div_one] at h ⊢; exact (b Z z).2.trans (by gcongr)⟩⟩

theorem natural : Λ.emb.Natural := fun K _ ψ c => by
  obtain ⟨K', w, ⟨Γ⟩⟩ := exists_power K
  choose θ t using fun ι [Finite ι] => Λ.exists_termwise (ι := ι) Γ (f := (ψ ·)) one_pos (by simp) fun X b => by simp [c.neutral, ht_nonneg b]
  choose R r using fun ι [Finite ι] => Λ.exists_to (ι := ι)
  have s {ι : Type} [Finite ι] (Y : L'.Sub ι) := t _ Y (r _ Y)
  exact ⟨K', w, Γ.emb, ⟨.mk' (θ _) (fun X Y => (t _ _ ((r _ X).inf (r _ Y))).unique (by simpa using (s X).inf (s Y)))
    (fun f X => (t _ _ ((r _ X).map f)).unique (by simpa using (s X).map f)) fun f X => (t _ _ ((r _ X).comap f)).unique (by simpa using (s X).comap f),
    fun X => tendsto_nhds_unique (s X).tendsto_rk (by simpa using (r _ X).tendsto_rk)⟩, Γ.keeps, fun h => Γ.hasSwaps_neutral fun _ => h,
    ⟨fun g X => (t _ _ (Λ.to_perm g (r _ X))).unique (by simp only [c.map_perm]; exact Γ.to_perm g (s X)), fun X => (s X).neutral fun _ => c.neutral _⟩,
    fun X => (t _ _ (Λ.to_emb X)).unique (Γ.to_emb _)⟩

theorem factors {B T : L.Sub Unit} {d : ∀ {ι : Type} [Finite ι], L.Sub ι → L.Sub ι} (c : S.Countable) (h : Factors S B T d) :
    ∃ d : ∀ {ι : Type} [Finite ι], L'.Sub ι → L'.Sub ι, Factors S (Λ.emb B) (Λ.emb T) d := by
  have i := h.induces
  choose θ t using fun ι [Finite ι] => Λ.exists_termwise (ι := ι) Λ i.pos (fun X Y => i.dist_le (on_univ X) (on_univ Y)) fun _ => h.ht_le
  choose R r using fun ι [Finite ι] => Λ.exists_to (ι := ι)
  have s {ι : Type} [Finite ι] (Y : L'.Sub ι) := t _ Y (r _ Y)
  have q (Q : L.Sub Unit) {ι : Type} [Finite ι] := (Λ.to_emb Q).pow ι
  refine ⟨θ _, ⟨on_univ _, on_univ _, by simpa [lt_iff_le_not_ge] using i.lt, fun {_ _ _ _ f X Y} _ _ l => ?_, fun {_ _ X} _ => ?_, fun f X _ l => ?_⟩,
    fun b => ?_, fun {ι _ X Z} l l' b => ?_, fun {_ _ X} o => ?_, fun {_ _ g} X f => ?_⟩
  · have x := (r _ X).inf ((r _ Y).comap f); rw [inf_eq_left.2 l] at x
    exact (t _ _ x).le ((s Y).comap f) fun n => i.le_comap (on_univ _) (on_univ _) inf_le_right
  · exact tendsto_nhds_unique ((s X).tendsto_rk.const_mul _) (by
      simpa only [Emb.rk_eq, i.rk_eq (on_univ _)] using ((r _ X).inf (q T)).tendsto_rk.sub ((r _ X).inf (q B)).tendsto_rk)
  · have x := (r _ X).inf (q T); rw [inf_eq_left.2 l] at x
    exact (t _ _ (x.map f)).unique (by simpa only [i.map f (on_univ _) inf_le_right] using (t _ _ x).map f)
  · obtain ⟨X, x⟩ := Λ.exists_best b
    exact (t _ _ x.lim).ht_le_of_tendsto (.of_forall fun n => by simpa using h.ht_le (x.bdl n)) (x.tendsto_ht.div_const _)
  · have x := (q B).sup ((r _ X).inf (q T)); rw [inf_eq_left.2 l', sup_eq_right.2 l] at x
    obtain ⟨U, u⟩ := Λ.exists_best b
    choose Y b p e using fun n => h.exists_near (le_ind (X := R _ X n)) (ind_le i.lt.le) (u.bdl n)
    have k := u.tendsto_ht.const_mul (rk T - rk B)
    obtain ⟨A, a, o⟩ := exists_on_family Y
    obtain ⟨V, v⟩ := Λ.exists_lim_of_on a o (.of_ht_le ((k.eventually_le_const (lt_add_one _)).mono fun n k => ⟨b n, le_trans (by simpa using e n) k⟩))
    have := v.ht_le_of_tendsto (.of_forall fun n => ⟨b n, by simpa using e n⟩) k
    simp only [Emb.rk_eq]
    exact ⟨V, this.1, le_of_tendsto_of_tendsto' (v.tendsto_dist x) ((u.lim.tendsto_dist (t _ _ x)).const_mul _) p, this.2⟩
  · obtain ⟨A, l, a, o⟩ := On.exists_countable o
    obtain ⟨U, -, i, u⟩ := exists_infinite (c.union a)
    obtain ⟨g, x, o⟩ := Λ.exists_move (r _ X) o l (i.mono (by clear * - u; grind))
    exact (t _ _ x).unique (by simpa only [h.off (o _)] using x)
  · exact (t _ _ (Λ.to_perm g (r _ X))).unique (by simpa only [h.map_perm _ f] using Λ.to_perm g (s X))

end Power

def Factors.factor {B T : L.Sub Unit} {d : ∀ {ι : Type} [Finite ι], L.Sub ι → L.Sub ι} (h : Factors S B T d) : Factor S B T where
  down := ⟨d, h.induces.eq_top (by simp) le_top, h.induces.eq_bot (by simp) bot_le, h.induces.le_comap (by simp) (by simp)⟩
  down_induced X := by rw [sup_comm]; exact h.induces.induced (on_univ X)
  down_inf _ := h.induces.inf (by simp) (by simp)
  down_sup _ := h.induces.sup (by simp) (by simp)
  down_map f _ := h.induces.map f (by simp)
  down_comap f _ := h.induces.comap f (by simp)
  rk_down {ι} _ X := by
    rw [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 (h.induces.pow_le (ι := ι)), ← h.induces.rk_eq (on_univ X), mul_div_cancel_left₀ _ h.induces.pos.ne']
  ht_down := h.ht_le
  le_ht_down l l' b := by
    obtain ⟨Y, y, e, k⟩ := h.exists_near l l' b
    rw [dist_self, mul_zero, dist_le_zero] at e
    subst e; exact ⟨y, (div_le_iff₀' h.induces.pos).2 k⟩
  down_off := h.off
  down_perm := h.map_perm

end Limit

variable {L : Lin} [World L]

theorem Limit.Constant.natural_ext (E : Constant L) : E.ext.Natural := fun K _ ψ c => by
  obtain ⟨K₁, _, ⟨Λ⟩⟩ := exists_power K
  obtain ⟨θ, e⟩ : ∃ θ : Emb L K₁, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), θ X = Λ.emb (ψ X) := ⟨Λ.emb.toEmb.comp ψ, fun _ => rfl⟩
  have n {ι : Type} [Finite ι] (X : L.Sub ι) : Neutral (θ X) := e X ▸ Λ.emb.neutral_iff.2 (c.neutral X)
  have p {ι : Type} [Finite ι] g (X : L.Sub ι) : perm g (θ X) = θ (perm g X) := by simp only [e, c.map_perm, Ext.map_perm]
  have o {ι : Type} [Finite ι] {S} {X : L.Sub ι} : On S X → On S (θ X) := by simp only [On, p, Emb.eq_iff]; exact id
  have a {ι : Type} [Finite ι] u (X : L.Sub ι) : θ (along u X) = along u (θ X) := by
    obtain ⟨S, s, x⟩ := exists_on X
    obtain ⟨g, f⟩ := Site.exists_extend s u.injective.injOn
    rw [along_eq x f, along_eq (o x) f, p]
  let C : Constant K₁ := ⟨⟨θ E.bot, θ E.top, by simpa [lt_iff_le_not_ge] using E.lt⟩, n _, n _⟩
  obtain ⟨ρ, r⟩ := E.exists_emb (ρ := fun X => C.π (θ X)) fun F =>
    .comp θ (by convert C.induces F <;> simp [Constant.lo, Constant.hi, a, C]) (E.induces F).bot (E.induces F).top o
  obtain ⟨K', w, ⟨Γ⟩⟩ := exists_power C.Direct
  refine ⟨K', w, Γ.emb.comp (C.ext.comp Λ.emb), Γ.emb.toEmb.comp ρ, Γ.keeps.comp (C.keeps_ext.comp Λ.keeps),
    fun h => Γ.hasSwaps_neutral fun _ => (C.exactSwaps ((Λ.exactSwaps fun _ => h).mono Λ.strict_le)).hasSwaps, ⟨fun g Y => ?_, fun Y => ?_⟩,
    fun X => congrArg (Γ.emb ·) ((r (on_plain ∅ X)).trans (by rw [a, e]; rfl))⟩
  all_goals obtain ⟨F, X, x, rfl⟩ := E.exists_π Y
  · simp only [Emb.comp_apply, ← Ext.map_perm, E.perm_π g x, r x, r (on_lift g x), C.perm_π g (o x), a]
  · exact Γ.emb.neutral_iff.2 (r x ▸ (C.at_ind (o x)).neutral (mem_ind (C.neutral_lo F) (C.neutral_hi F) (n X)))

theorem exists_factor_on {E' E : L.Sub Unit} {S : Set Site} (l : E' < E) (n' : Neutral E') (n : Neutral E) (s : S.Countable) (i : S.Infinite)
    (o' : On S E') (o : On S E) : ∃ (L' : Lin) (_ : World L') (φ : Ext L L'),
      ((Neutral : Class L).HasSwaps → (Neutral : Class L').HasSwaps) ∧ φ.Conservative ∧ Nonempty (Factor S (φ E') (φ E)) := by
  obtain ⟨K, _, ⟨Λ⟩⟩ := exists_power L
  let C : Constant K := ⟨⟨Λ.emb E', Λ.emb E, by simpa [lt_iff_le_not_ge] using l⟩, by simpa, by simpa⟩
  obtain ⟨_, h⟩ := C.exists_factors s (nonempty_hotel i).some (Λ.emb.on_iff.2 o') (Λ.emb.on_iff.2 o)
  obtain ⟨L', w, ⟨Γ⟩⟩ := exists_power C.Direct
  obtain ⟨_, h⟩ := Γ.factors s h
  exact ⟨L', w, Γ.emb.comp (C.ext.comp Λ.emb),
    fun h => Γ.hasSwaps_neutral fun _ => (C.exactSwaps ((Λ.exactSwaps fun _ => h).mono Λ.strict_le)).hasSwaps,
    (Γ.keeps.comp (C.keeps_ext.comp Λ.keeps)).conservative (Γ.natural.comp (C.natural_ext.comp Λ.natural)), ⟨h.factor⟩⟩

theorem exists_factor {E' E : L.Sub Unit} (l : E' < E) (n' : Neutral E') (n : Neutral E) :
    ∃ (L' : Lin) (_ : World L') (φ : Ext L L') (S : Set Site), ((Neutral : Class L).HasSwaps → (Neutral : Class L').HasSwaps) ∧
      φ.Conservative ∧ S.Countable ∧ On S (φ E') ∧ On S (φ E) ∧ Nonempty (Factor S (φ E') (φ E)) := by
  obtain ⟨A, a, i, -⟩ := exists_infinite Set.countable_empty
  obtain ⟨S, s, m, o', o⟩ := Site.exists_large ((Site.eventually_subset a).and ((eventually_on E').and (eventually_on E)))
  obtain ⟨K, w, φ, p, c, f⟩ := exists_factor_on l n' n s (i.mono m) o' o
  exact ⟨K, w, φ, S, p, c, s, by simpa, by simpa, f⟩

instance : HasFactors := ⟨fun l n' n => let ⟨K, w, φ, S, _, h⟩ := exists_factor l n' n; ⟨K, w, φ, S, h⟩⟩
instance : HasCompletions := ⟨fun L _ _ _ _ => let ⟨K, w, ⟨Λ⟩⟩ := exists_power L; ⟨K, w, ⟨Λ.emb⟩⟩⟩

end GaussianFoundations
end
end

-- MovingDivisors/RegularDivisors/Quantile.lean
section
noncomputable section
namespace GaussianFoundations.Vanishing
open Lin.Sub Sheaf Places Filter Topology MeasureTheory Set
variable {p q t : ℝ}

theorem binTail_sub_le (h0 : 0 ≤ p) (l : p ≤ q) (h1 : q ≤ 1) (m j : ℕ) :
    binTail q m j - binTail p m j ≤ m * binTail q (m - 1) (j - 1) * (q - p) := by
  have q0 := h0.trans l
  have d := sub_nonneg.2 l
  induction m generalizing j with
  | zero => cases j <;> simp
  | succ m ih =>
    obtain _ | j := j
    · simp; positivity
    have e : m * binTail q m j = m * ((1 - q) * binTail q (m - 1) j + q * binTail q (m - 1) (j - 1)) := by
      cases m <;> cases j <;> simp [binTail_succ]
    have a := mul_le_mul_of_nonneg_left (ih (j + 1)) (sub_nonneg.2 h1)
    simp only [binTail_succ, Nat.add_sub_cancel, Nat.cast_succ] at a ⊢
    linarith [mul_le_mul_of_nonneg_left (ih j) q0, mul_le_mul_of_nonneg_left (binTail_mono h0 l h1 m j) d,
      mul_nonneg d (binTail_nonneg h0 (l.trans h1) m (j + 1)), congrArg (· * (q - p)) e]

def margin (m : ℕ) : ℝ := (m : ℝ) ^ (-3⁻¹ : ℝ)

theorem margin_nonneg (m) : 0 ≤ margin m := by unfold margin; positivity
theorem tendsto_margin : Tendsto margin atTop (𝓝 0) := (tendsto_rpow_neg_atTop (by simp)).comp tendsto_natCast_atTop_atTop

theorem tendsto_mul_binTail (h0 : 0 ≤ t) (h1 : t ≤ 1) {u : ℕ → ℝ} (h : ∀ᶠ m in atTop, t + margin m ≤ u m) :
    Tendsto (fun m : ℕ => m * binTail t (m - 1) ⌊u m * m⌋₊) atTop (𝓝 0) := by
  have x := (tendsto_rpow_atTop (y := 3⁻¹) (by simp)).comp tendsto_natCast_atTop_atTop
  have e := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp (x.atTop_div_const four_pos)).const_mul 64
  rw [mul_zero] at e
  refine squeeze_zero' (.of_forall fun n => mul_nonneg (by simp) (binTail_nonneg h0 h1 ..)) ?_ e
  filter_upwards [h, x.eventually_ge_atTop 2, eventually_gt_atTop 0] with m h l p
  have c : ((m : ℝ) ^ (3⁻¹ : ℝ)) ^ 3 = m := by simpa using Real.rpow_inv_natCast_pow (x := m) (n := 3) (by simp)
  have f := (mul_le_mul_of_nonneg_right h m.cast_nonneg).trans (Nat.lt_floor_add_one _).le
  generalize ⌊u m * m⌋₊ = j at f
  simp only [Function.comp, margin, Real.rpow_neg m.cast_nonneg] at l f ⊢
  generalize (m : ℝ) ^ (3⁻¹ : ℝ) = x at c l f
  have i : 0 < x⁻¹ := by positivity
  have i' : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have a : x⁻¹ * x ^ 3 = x ^ 2 := by field_simp
  have b : x⁻¹ ^ 2 * x ^ 3 = x := by field_simp
  have := binTail_hoeffding h0 h1 (ε := x⁻¹ / 2) (m := m - 1) (k := j) (by positivity)
  simp only [Nat.cast_pred p, ← c] at this f ⊢
  grw [this (by nlinarith), show -2 * (x⁻¹ / 2) ^ 2 * (x ^ 3 - 1) ≤ -(x / 4) by nlinarith]; linarith

private theorem ceil_eq (h : 0 ≤ t) (m : ℕ) : ⌈(1 - t) * m⌉₊ = m - ⌊t * m⌋₊ := eq_of_forall_ge_iff fun k => by
  rw [Nat.ceil_le, tsub_le_iff_tsub_le, Nat.le_floor_iff (by positivity)]
  obtain l | l := le_total k m
  · rw [Nat.cast_sub l]; constructor <;> intro <;> linarith
  · have : 0 ≤ t * m := by positivity
    exact iff_of_true (by linarith [(Nat.cast_le (α := ℝ)).2 l]) (by simpa [l])

variable {L : Lin} [World L] [Sheaves L] {I : L.Sheaf Unit} {g : ℕ → Equiv.Perm Site}

theorem exists_separate_all (I : L.Sheaf Unit) : ∃ g : ℕ → Equiv.Perm Site, ∀ m, Separate (fun i => move (g i) I) m := by
  obtain ⟨S, c, l⟩ := exists_lies I
  obtain ⟨g, h, -⟩ := exists_copies ℕ countable_empty c countable_empty (empty_disjoint S)
  exact ⟨g, fun m => ⟨_, fun i _ => Lies.image l (g i), fun _ _ _ l => h.pairwise l.ne⟩⟩

private theorem flip_binTail (s : ℝ) (m j : ℕ) : 1 - binTail (1 - s) m (m + 1 - j) = binTail s m j := by
  obtain l | l := le_total j (m + 1)
  · rw [one_sub_binTail, sub_sub_cancel, Nat.sub_sub_self l]
  · simp [l, binTail_eq_zero s l]

abbrev level (I : L.Sheaf Unit) (g : ℕ → Equiv.Perm Site) (m j : ℕ) := sorted (fun i => move (g i) I) m (m - j)

section
variable (h : ∀ m, Separate (fun i => move (g i) I) m) (m j : ℕ)
include h

theorem cork_level_eq_binTail : sheafCorank (level I g m j) = binTail (sheafCorank I) m (j + 1) := by
  have i {a b} (l : a < b) := (separate_iff.1 (h (b + 1)) b b.lt_succ_self a l).indep
  rw [← flip_binTail, sheafCorank_unit, sat_sorted, rk_sorted (p := 1 - sheafCorank I) (fun a b n => n.lt_or_gt.elim i fun l => (i l).symm)] <;> simp [sheafCorank_unit]

variable [Places L]

theorem tail_level (v a) : tail (level I g m j) v a = binTail (tail I v a) m (j + 1) := by
  rw [← flip_binTail, tail_sorted (s := tail I v a) (h m)] <;> simp

theorem hid_level_le_mul_binTail : hid (level I g m j) ≤ m * binTail (sheafCorank I) (m - 1) j * hid I := by
  refine (hiddenLength_sorted_le (h m) (r := 1 - sheafCorank I) (d := hid I) (by simp [sheafCorank_unit]) (by simp) _).trans_eq ?_
  cases m <;> simp [flip_binTail]

theorem height_level_le (l : sheafCorank I < t) (h1 : t ≤ 1) :
    height (level I g m j) ≤ (∫ v, quantile I t v) + m * binTail t (m - 1) j * height I := by
  have h0 := (sheafCorank_nonneg I).trans l.le
  have a : hid (level I g m j) ≤ m * binTail t (m - 1) j * hid I := by
    grw [hid_level_le_mul_binTail h, binTail_mono (sheafCorank_nonneg I) l.le h1]; simp
  have b : ∀ᵐ v, locLen (level I g m j) v ≤ quantile I t v + m * binTail t (m - 1) j * locLen I v := by
    filter_upwards [ae_lt_quantile_iff I, ae_integrableOn_tail I, ae_integrableOn_tail (level I g m j)] with v q i i'
    have k : IntegrableOn ((Ioo 0 (quantile I t v)).indicator fun _ => (1 : ℝ)) (Ioi 0) :=
      ((integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const (by simp))).integrableOn
    refine (setIntegral_mono_on i' (k.add (i.const_mul (m * binTail t (m - 1) j))) measurableSet_Ioi fun a (p : 0 < a) => ?_).trans_eq ?_
    · have c := corank_le_tail I v a
      have d := sub_nonneg.2 c
      simp only [tail_level h, cork_level_eq_binTail h, Pi.add_apply, indicator_apply, mem_Ioo, p, true_and, q t l a p.le]
      split_ifs with x
      · have := binTail_nonneg h0 h1 (m - 1) j
        refine le_add_of_le_of_nonneg ?_ (by positivity)
        linarith [binTail_le_one (tail_nonneg I v a) (by simp) m (j + 1), binTail_nonneg (sheafCorank_nonneg I) (by linarith) m (j + 1)]
      · grw [binTail_sub_le (by simp) c (by simp), binTail_mono (by simp) (not_lt.1 x) h1]; simp
    · rw [integral_add' k (i.const_mul _), integral_const_mul, setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 Ioo_subset_Ioi_self]
      simp [locLen]
  have c := integral_mono_ae (integrable_locLen _) ((integrable_quantile l).add ((integrable_locLen I).const_mul _)) b
  rw [integral_add' (integrable_quantile l) ((integrable_locLen I).const_mul _), integral_const_mul, integral_locLen, integral_locLen] at c
  linarith

omit [Places L] in
theorem cork_level_le_mul_binTail (l : sheafCorank I < t) (h1 : t ≤ 1) : sheafCorank (level I g m j) ≤ m * binTail t (m - 1) j := by
  have h0 := (sheafCorank_nonneg I).trans l.le
  have e m k : binTail 0 m (k + 1) = 0 := by induction m <;> simp [binTail_succ, *]
  have a := binTail_sub_le le_rfl h0 h1 m (j + 1)
  simp only [e, sub_zero, Nat.add_sub_cancel] at a
  grw [cork_level_eq_binTail h, binTail_mono (sheafCorank_nonneg I) l.le h1, a]
  exact mul_le_of_le_one_right (mul_nonneg (by simp) (binTail_nonneg h0 h1 ..)) h1

theorem tendsto_lenMod_level (l : sheafCorank I < t) {u : ℕ → ℝ} (z : Tendsto u atTop (𝓝 t)) :
    Tendsto (fun m => lenMod (quantile I t) (level I g m ⌊u m * m⌋₊)) atTop (𝓝 0) := by
  rw [← integral_zero L.Place ℝ (μ := volume)]
  refine tendsto_integral_of_dominated_convergence _ (fun _ => (integrable_lenTo _ (integrable_quantile l)).1) (integrable_quantile l)
    (fun m => .of_forall fun v => ?_) (.of_forall fun v => ?_)
  · grw [Real.norm_of_nonneg (by simp), lenTo_le_rk _ _ (by simp), rk_le_one] <;> simp
  simp only [lenTo, integral_Ioc_eq_integral_Ioo, Nat.card_unique, Nat.cast_one]
  refine (tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ)) (fun _ => 1)
    (fun _ => Measurable.aestronglyMeasurable (by (have mathRule0 := @Measurable.tail; fun_prop))) (integrable_const 1) (fun m => .of_forall fun a => ?_)
    ((ae_restrict_mem measurableSet_Ioo).mono fun a m => ?_)).mono_right (by simp)
  · rw [Real.norm_of_nonneg] <;> simp
  obtain ⟨s, x, y⟩ := exists_between (lt_tail_of_lt_quantile m.1.le m.2)
  simpa [tail_level h] using Tendsto.const_sub 1 <| tendsto_binTail_one (by simp) (by simp) y (k := fun m => ⌊u m * m⌋₊ + 1) <| by
    filter_upwards [z.eventually (Icc_mem_nhds ((sheafCorank_nonneg I).trans_lt l) x)] with m ⟨p, q⟩
    grw [Nat.cast_succ, Nat.floor_le (by positivity), q]

end

variable [Places L]

theorem top_zero : TendsTo (fun _ => (⊤ : L.Sheaf Unit)) 0 := ⟨integrable_zero .., .rfl, by simp, by simp, by simp⟩

theorem tendsTo_sorted (h : ∀ m, Separate (fun i => move (g i) I) m) (l : sheafCorank I < t) :
    TendsTo (fun m => sorted (fun i => move (g i) I) m ⌈(1 - t - margin m) * m⌉₊) (quantile I t) := by
  obtain h1 | h1 := le_total 1 t
  · have e m : ⌈(1 - t - margin m) * m⌉₊ = 0 := Nat.ceil_eq_zero.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith [margin_nonneg m]) (by simp))
    rw [show quantile I t = 0 from funext fun v => (quantile_le le_rfl ((tail_le_one ..).trans h1)).antisymm (by simp)]
    simpa only [e, sorted_zero] using top_zero
  have h0 := (sheafCorank_nonneg I).trans l.le
  have z := tendsto_mul_binTail h0 h1 (.of_forall fun _ => le_rfl)
  simp only [sub_sub, ceil_eq (add_nonneg h0 (margin_nonneg _))]
  exact tendsTo_of_height_le (integrable_quantile l) (.of_forall (by simp)) (squeeze_zero (by simp) (fun m => cork_level_le_mul_binTail h m _ l h1) z)
    (tendsto_lenMod_level h l (by simpa using tendsto_margin.const_add t))
    (by simpa using (z.mul_const (height I)).const_add (∫ v, quantile I t v)) fun m => height_level_le h m _ l h1

theorem tendsTo_level (h : ∀ m, Separate (fun i => move (g i) I) m) (l : sheafCorank I < t) (h1 : t ≤ 1) {u : ℕ → ℝ} (e : Tendsto u atTop (𝓝 t))
    (c : ContinuousWithinAt (fun s => ∫ v, quantile I s v) (Iio t) t) : TendsTo (fun m => level I g m ⌊u m * m⌋₊) (quantile I t) := by
  have z {s} (a : sheafCorank I < s) (b : s < t) := tendsto_mul_binTail ((sheafCorank_nonneg I).trans a.le) (b.le.trans h1)
    (((tendsto_margin.const_add s).eventually_lt e (by simpa)).mono fun _ => le_of_lt)
  obtain ⟨s, a, b⟩ := exists_between l
  have x := squeeze_zero (by simp) (fun m => cork_level_le_mul_binTail h m _ a (b.le.trans h1)) (z a b)
  have y := tendsto_lenMod_level h l e
  refine ⟨integrable_quantile l, .of_forall (by simp), x, y, tendsto_order.2 ⟨fun r p => ?_, fun r p => ?_⟩⟩
  · filter_upwards [(((x.const_sub 1).mul_const (∫ v, quantile I t v)).sub y).eventually_const_lt (u := r) (by simpa)] with m q
    rw [sheafCorank_unit] at q; linarith [add_le_height (integrable_quantile l) (level I g m ⌊u m * m⌋₊), hiddenDegree_nonneg (level I g m ⌊u m * m⌋₊)]
  obtain ⟨s, p, a, b⟩ := ((c.eventually_lt_const p).and (Ioo_mem_nhdsLT l)).exists
  exact ((((z a b).mul_const (height I)).const_add (∫ v, quantile I s v)).eventually_lt_const (by simpa)).mono
    fun m => (height_level_le h m _ a (b.le.trans h1)).trans_lt

theorem countable_not_tendsTo (h : ∀ m, Separate (fun i => move (g i) I) m) :
    {t ∈ Ioo (sheafCorank I) 1 | ¬TendsTo (fun m => sorted (fun i => move (g i) I) m ⌈(1 - t) * m⌉₊) (quantile I t)}.Countable := by
  have a : AntitoneOn (fun s => ∫ v, quantile I s v) (Ioi (sheafCorank I)) := fun s a t b l =>
    integral_mono_ae (integrable_quantile b) (integrable_quantile a) ((ae_antitoneOn_quantile I).mono fun v h => h a b l)
  apply a.countable_not_continuousWithinAt.mono
  refine fun t ⟨m, n⟩ => ⟨m.1, fun c => n ?_⟩
  simp only [ceil_eq ((sheafCorank_nonneg I).trans m.1.le)]
  exact tendsTo_level h m.1 m.2.le tendsto_const_nhds (c.continuousAt (Ioi_mem_nhds m.1)).continuousWithinAt

theorem regularLaws {α : Type} (C : Constants L) (A : α → L.Sub Unit) : C.RegularLaws A where
  zero := ⟨_, by simp, top_zero⟩
  add := fun ⟨I, r, h⟩ ⟨I', r', h'⟩ => by
    choose g s using fun n => exists_apart (I n) (I' n)
    exact ⟨_, fun n => C.sheaves_mul (r n) (C.sheaves_move _ (r' n)), mul h (h'.move g) s⟩
  sup := fun ⟨I, r, h⟩ ⟨I', r', h'⟩ => ⟨_, fun n => Class.inf _ (r n) (r' n), (sup_inf h h').2⟩
  inf := fun ⟨I, r, h⟩ ⟨I', r', h'⟩ => ⟨_, fun n => Class.sup _ (r n) (r' n), (sup_inf h h').1⟩
  congr := fun ⟨I, r, h⟩ e => ⟨I, r, h.congr e⟩
  closed {J} i h := by
    have p : ∫ v, max (-J v) 0 ≤ 0 := le_of_forall_gt fun ε p => by
      obtain ⟨J', ⟨_, _, t⟩, l⟩ := h ε p
      exact (integral_mono_ae i.neg_part (i.sub t.1).abs (t.2.mono fun v (p : 0 ≤ J' v) => by simp only [Pi.sub_apply]; grind)).trans_lt l
    have (n : ℕ) : ∃ I, C.sheaves A I ∧ err J I ≤ 3 * (1 / (n + 1)) := by
      obtain ⟨J', ⟨I, r, t⟩, l⟩ := h (1 / (n + 1)) (by positivity)
      obtain ⟨m, e⟩ := (t.err.eventually_lt_const (show (0 : ℝ) < 1 / (n + 1) by positivity)).exists
      exact ⟨_, r m, by linarith [err_le i t.1 (I m)]⟩
    choose I r e using this
    refine ⟨I, r, tendsTo_iff_err.2 ⟨i, ?_, squeeze_zero (by simp) e (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (3 : ℝ))⟩⟩
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => le_max_right ..) i.neg_part).1 (p.antisymm (by positivity))] with v e
    simpa using e
  quantile {ι _ F t} r l := by
    obtain _ | _ := isEmpty_or_nonempty ι
    · rw [show quantile F t = 0 from funext fun v =>
        (quantile_le le_rfl ((tail_le_card ..).trans (by simpa using (sheafCorank_nonneg F).trans l.le))).antisymm (by simp)]
      exact ⟨_, by simp, top_zero⟩
    obtain ⟨S, c, o⟩ := exists_lies F
    obtain ⟨Φ, h, k, o'⟩ := C.ample.exists_packing ι c
    have s := Lies.apart_compl o (lies_sheaf o')
    obtain ⟨g, e⟩ := exists_separate_all (pack (sheaf Φ) F)
    rw [← h.quantile_pack (C.neutral k) s]
    refine ⟨_, fun m => Class.sorted _ fun i _ => C.sheaves_move _ (Class.pack _ (C.sheaves_const k) r), tendsTo_sorted e ?_⟩
    rw [h.corank_pack_sheaf (C.neutral k) s]; exact div_lt_div_of_pos_right l (mod_cast Nat.card_pos)

end GaussianFoundations.Vanishing
end
end

-- MovingDivisors/RegularDivisors/Length.lean
section
noncomputable section
namespace GaussianFoundations.Vanishing
open Lin.Sub Sheaf Places Filter Topology MeasureTheory Set
variable {L : Lin} [World L] {α ι : Type} [Finite ι]

theorem comap_left_sup_right {j k : ℕ} (l : j ≤ k) {Z : L.Sub (Fin k)} {X : L.Sub ι} (i : Indep Z X) :
    (Z.left ι ⊔ X.right (Fin k)).comap ((Mat.widen l).left ι) ≤ (Z.comap (.widen l)).left ι ⊔ X.right (Fin j) := by
  have e := layer_tens_inf (X := Lin.Sub.map (.widen l) ⊤) (X' := Z) (Y := ⊤) (by simp) (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) (by simp) i le_top
  simp only [tens_top, ← map_comap_eq, left_map] at e
  intro x m
  obtain ⟨a, ha, _, ⟨z, hz, rfl⟩, q⟩ := Lin.Sub.mem_sup.1 (e.ge ⟨SetLike.le_def.1 le_sup_right (mem_map_of_mem _ (by simp : x ∈ left ι ⊤)),
    SetLike.le_def.1 (sup_comm ..).le (Lin.Sub.mem_comap.1 m)⟩)
  rw [eq_sub_of_add_eq q, ← map_sub, mem_right] at ha
  exact Lin.Sub.mem_sup.2 ⟨z, hz, x - z, mem_right.2 fun b => by simpa using ha (b.castLE l), by simp⟩

variable [Sheaves L] [Places L] {F : L.Sheaf ι} {J J' : L.Place → ℝ}

theorem abs_height_inf_le {I : L.Sheaf Unit} (s : Sheaf.Apart I F) (i : Integrable J) (p : 0 ≤ᵐ[volume] J) :
    |height (F ⊓ I.pow ι) - rk (sat I) * (height F + lenMod J F)| ≤ rk (sat F) * (waste J I + lenMod J I) := by
  have b : ∀ᵐ v, ‖locLen (F ⊓ I.pow ι) v - rk (sat I) * (locLen F v + lenTo F v (J v))‖ ≤
      rk (sat F) * (locLen I v - rk (sat I) * J v + 2 * lenTo I v (J v)) := by
    filter_upwards [p, ae_integrableOn_tail I, ae_integrableOn_tail F, ae_integrableOn_tail (F ⊓ I.pow ι)] with v p x y z
    let χ {κ : Type} [Finite κ] (G : L.Sheaf κ) := (Ioc 0 (J v)).indicator fun a => Nat.card κ - tail G v a
    have j {κ : Type} [Finite κ] (G : L.Sheaf κ) : Integrable (χ G) (volume.restrict (Ioi 0)) :=
      ((integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_sub_tail ..)).integrableOn
    have e {κ : Type} [Finite κ] (G : L.Sheaf κ) : ∫ a in Ioi 0, χ G a = lenTo G v (J v) := by
      rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self, lenTo]
    have := norm_integral_le_of_norm_le (((Integrable.sub' x ((j (⊤ : L.Sheaf Unit)).const_mul (rk (sat I)))).fun_add ((j I).const_mul 2)).const_mul
      (rk (sat F))) (f := fun a => (tail (F ⊓ I.pow ι) v a - sheafCorank (F ⊓ I.pow ι)) - rk (sat I) * (tail F v a - sheafCorank F + χ F a)) <| .of_forall fun a => by
        have u := sub_nonneg.2 (tail_le_card F v a)
        have u' := sub_nonneg.2 (corank_le_tail F v a)
        have w := sub_nonneg.2 (tail_le_one I v a)
        have w' := sub_nonneg.2 (corank_le_tail I v a)
        simp only [tail_inf_pow s, sheafCorank, Hom.map_inf, Lax.map_pow, rk_inf_pow s.symm.indep, χ, indicator_apply, Real.norm_eq_abs, abs_le, tail_top,
          Nat.card_unique, Nat.cast_one] at u' w' ⊢
        split_ifs <;> constructor <;> linarith [mul_nonneg u w, mul_nonneg u w', mul_nonneg u' w, mul_nonneg u' w']
    rwa [integral_sub z ((Integrable.fun_add y (j F)).const_mul _), integral_const_mul, integral_const_mul, integral_add y (j F),
      integral_add (Integrable.sub' x ((j _).const_mul _)) ((j I).const_mul 2), integral_sub x ((j _).const_mul _), integral_const_mul,
      integral_const_mul, e, e, e, lenTo_top v p, Nat.card_unique, Nat.cast_one, one_mul] at this
  have x := (integrable_locLen I).sub' (i.const_mul (rk (sat I)))
  have y := (integrable_lenTo I i).const_mul 2
  have c := norm_integral_le_of_norm_le ((x.fun_add y).const_mul _) b
  rw [integral_sub (integrable_locLen _) (((integrable_locLen F).fun_add (integrable_lenTo F i)).const_mul _), integral_const_mul, integral_const_mul,
    integral_add x y, integral_add (integrable_locLen F) (integrable_lenTo F i), integral_sub (integrable_locLen I) (i.const_mul _)] at c
  simp only [integral_const_mul, integral_locLen, hiddenDegree_inf_pow s, Real.norm_eq_abs, abs_le, waste, lenMod] at c ⊢
  constructor <;> linarith [c.1, c.2, mul_nonneg (rk_nonneg (sat F)) (hiddenDegree_nonneg I)]

theorem tendsto_height_inf {I : ℕ → L.Sheaf Unit} (h : TendsTo I J) (s : ∀ n, Sheaf.Apart (I n) F) :
    Tendsto (fun n => height (F ⊓ (I n).pow ι)) atTop (𝓝 (height F + lenMod J F)) := by
  refine Tendsto.congr_dist (by simpa using h.rk.mul_const (height F + lenMod J F)) ?_
  exact squeeze_zero (by simp) (fun n => (dist_comm ..).trans_le (abs_height_inf_le (s n) h.1 h.2))
    (by simpa using (h.waste.add h.lenMod).const_mul (rk (sat F)))

variable {C : Constants L} {A : α → L.Sub Unit} (σ : Sections C A)

theorem exc_le_lenMod_and_lenMod_le (f : σ.Dom F) (r : C.Regular A J) {k : ℕ} {w : ℝ} (p : 0 ≤ w) (l : w ≤ k) :
    exc (σ.Γw k w F) ((σ.van k J).left ι) ≤ lenMod J F ∧ lenMod J F ≤ exc (σ.Γw k w F) ((σ.van k J).left ι) + H1 ⊥ F (w - ∫ v, J v) := by
  obtain ⟨S, c, o⟩ := exists_lies F
  obtain ⟨I, d, h, o'⟩ := exists_dom σ r c
  have s n := (Lies.apart_compl o (o' n)).symm
  have e n : exc (σ.Γw k w F) (σ.Γ k ((I n).pow ι)) = H0 ⊥ F w - H0 ⊥ (F ⊓ (I n).pow ι) w := by
    rw [excess_eq_rank_sub_rank_inf₂, σ.rk_Γw f p l, ← σ.rk_inf_T (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) p l (F := _ ⊓ _), σ.Γ_inf k f (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), inf_right_comm]; rfl
  have t := ((continuous_excess₃ (continuous_const (y := σ.Γw k w F)) continuous_id).tendsto _).comp (tendsto_pow d h k ι)
  simp only [Function.comp_def, id, e] at t
  have u x : Tendsto (fun n => H0 (F ⊓ (I n).pow ι) F x - H1 (F ⊓ (I n).pow ι) F x) atTop (𝓝 (lenMod J F)) := by
    simpa [H0_sub_H1, rk_inf_pow (s _).symm.indep] using
      ((tendsto_height_inf h s).sub_const (height F)).add (((h.rk.const_mul (rk (sat F))).const_sub (rk (sat F))).const_mul x)
  constructor
  · refine ge_of_tendsto (by simpa using (tendsto_H1 (bot_le (a := F))).const_add (lenMod J F)) ((eventually_ge_atTop w).mono fun x l => ?_)
    refine le_of_tendsto_of_tendsto' t ((u x).add_const _) fun n => ?_
    have i : F ⊓ (I n).pow ι ≤ F := inf_le_left
    linarith [H0_subadd bot_le i w, H0_mono i l, H1_quot_le bot_le i x]
  have t' := t.add ((h.H1.const_mul (rk (sat F))).add (h.rk.mul_const (H1 ⊥ F (w - ∫ v, J v))))
  rw [mul_zero, zero_add, one_mul] at t'
  refine le_of_tendsto_of_tendsto' (u w) t' fun n => ?_
  have a := H1_product_le (I n) F (∫ v, J v) (w - ∫ v, J v)
  rw [add_sub_cancel, ← H1_smul] at a
  rw [H0_sub_H1, H0_bot, H0_bot]
  linarith [H1_le_of_sat_le bot_le (le_inf (smul_le_self (I n) F) (smul_le_pow ..)) (by simp [sat_smul (s n)]) w, H1_nonneg (bot_le (a := F)) w]

theorem excess_le_lenMod (f : σ.Dom F) (r : C.Regular A J) (k) : exc (σ.Γ k F) ((σ.van k J).left ι) ≤ lenMod J F := by
  simpa using (exc_le_lenMod_and_lenMod_le σ f r k.cast_nonneg le_rfl).1

theorem lenMod_le (f : σ.Dom F) (r : C.Regular A J) (k : ℕ) : lenMod J F ≤ exc (σ.Γ k F) ((σ.van k J).left ι) + H1 ⊥ F (k - ∫ v, J v) := by
  simpa using (exc_le_lenMod_and_lenMod_le σ f r k.cast_nonneg le_rfl).2

theorem layer {B X : L.Sub ι} (f : σ.Dom (sheaf B)) (c : C X) (o : On σ.sitesᶜ X) (r' : C.Regular A J') (r : C.Regular A J) (l : J' ≤ᵐ[volume] J) (k) :
    exc (σ.Γ k (sheaf B) ⊓ (σ.van k J').left ι) ((σ.van k J).left ι ⊔ X.right (Fin k)) ≤
      lenMod (J - J') (sheaf B ⊔ sheaf X) - rk X * ∫ v, (J - J') v := by
  wlog big : ∫ v, J v ≤ k generalizing k
  · have l := le_max_left k ⌈∫ v, J v⌉₊
    refine le_trans ?_ ((excess_comap_le₄ ((Mat.widen l).left ι) _ _).trans (this _ (Nat.ceil_le.1 (le_max_right ..))))
    grw [← excess_mono₃ le_rfl (comap_left_sup_right l (On.indep_compl (on_van σ _ J) o)), Lin.Sub.comap_inf, σ.comap_widen, ← left_comap, comap_van, comap_van]
  obtain ⟨S, n, a, b⟩ := Site.exists_large ((eventually_lies (sheaf B)).and (eventually_lies (sheaf X)))
  obtain ⟨I, d, h, s⟩ := exists_dom σ r' n
  have sG n := (Lies.apart_compl ((Lies S).sup a b) (s n)).symm
  have sX n := (Lies.apart_compl b (s n)).symm
  have sF n := (Lies.apart_compl a (s n)).symm
  have i := r.choose_spec.2.integrable
  have x := σ.dom_const c o
  have e := lenMod_le σ x r k
  rw [(above_of_height (height_neutral (C.neutral c)) ⊥).H1_eq bot_le (by linarith)] at e
  have t := ((continuous_excess₃ (continuous_const (y := σ.Γ k (sheaf B)) |>.inf continuous_id)
    (continuous_const (y := (σ.van k J).left ι ⊔ X.right (Fin k)))).tendsto _).comp (tendsto_pow d h k ι)
  have u := ((h.lenMod.const_mul (Nat.card ι : ℝ)).add_const (lenMod (J - J') (sheaf B ⊔ sheaf X))).sub
    (((h.rk.mul_const (∫ v, J v)).sub h.height).const_mul (rk X))
  rw [mul_zero, zero_add, one_mul, ← integral_sub' i h.1] at u
  refine le_of_tendsto_of_tendsto' t u fun n => ?_
  have g : σ.Dom (I n • (sheaf B ⊔ sheaf X) ⊔ sheaf X) :=
    σ.Dom.sup ⟨C.sheaves_smul (d n).1 (σ.Dom.sup f x).1, Lies.smul (d n).2 (σ.Dom.sup f x).2⟩ x
  have m := lenMod_smul_le (sG n) h.1 (i.sub h.1) h.2 (l.mono fun _ => sub_nonneg.2)
  have q := lenMod_sup_sub_le i (smul_le_smul_right (sG n) le_sup_right) (sheaf X)
  rw [add_sub_cancel] at m
  rw [sup_eq_right.2 (smul_le_self (I n) (sheaf X)), smul_def _ (sheaf X), lenMod_reindex, lenMod_product_sheaf (C.bundle_of_constant c) (sX n)] at q
  have y := excess_le_lenMod σ g r k
  have z := mul_le_mul_of_nonneg_left (add_le_height i (I n)) (rk_nonneg X)
  simp only [Function.comp, id]
  rw [← σ.Γ_inf k f (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), ← σ.Γ_const k c o]
  refine (excess_mono₃ (σ.Γ_mono (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) g (le_sup_of_le_left ((smul_sheaf (sF n)).ge.trans (smul_le_smul_right (sG n) le_sup_left)))) le_rfl).trans ?_
  unfold exc at *
  rw [sup_comm ((σ.van k J).left ι), ← sup_assoc, sup_eq_left.2 (σ.Γ_mono x g le_sup_right)]
  linarith [mul_nonneg (rk_nonneg X) (hiddenDegree_nonneg (I n))]

end GaussianFoundations.Vanishing
end
end

-- MovingDivisors/RegularDivisors/Main.lean
section
namespace GaussianFoundations
open Vanishing

instance (L : Lin) [World L] [Sheaves L] [Places L] : RegularDivisors L where
  mul := Vanishing.mul
  sup h h' := (sup_inf h h').1
  inf h h' := (sup_inf h h').2
  sorted _ := ⟨_, fun _ _ l h => tendsTo_sorted h l⟩
  regularLaws C := regularLaws C _
  vanLaws σ := ⟨tendsto_Γ, const_van σ, on_van σ, van_congr σ, comap_van σ, rk_van σ, rk_van_inf_T σ, van_sup σ, excess_vanishing_le_integral σ, excess_le_lenMod σ,
    lenMod_le σ, fun f r p l => (exc_le_lenMod_and_lenMod_le σ f r p l).2, layer σ⟩

end GaussianFoundations
end

-- CodesAndCurves/Divisors/ApproximatingLattices.lean
section
noncomputable section
namespace GaussianFoundations.Parts
open Lin.Sub Sheaf Places Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {T T' ι : Type} [Finite ι] {l : Filter T} {I I' : T → L.Sheaf Unit}
  {K K' : T → L.Place → ℝ} {J J' : L.Place → ℝ} {V : L.Div}

structure Near (l : Filter T) (I : T → L.Sheaf Unit) (K : T → L.Place → ℝ) : Prop where
  integrable (n) : Integrable (K n)
  sat (n) : sat (I n) = ⊤
  lenMod : Tendsto (fun n => lenMod (K n) (I n)) l (𝓝 0)
  height : Tendsto (fun n => height (I n) - ∫ v, K n v) l (𝓝 0)

theorem liouville (i : Integrable J) {I : L.Sheaf Unit} (s : sat I = ⊤) : (∫ v, J v) - lenMod J I ≤ height I := by
  simpa [s] using ht_add_le_height i I

namespace Near

theorem of_le (i : ∀ n, Integrable (K n)) (s : ∀ n, Sheaf.Core.sat (I n) = ⊤) (a : Tendsto (fun n => Places.lenMod (K n) (I n)) l (𝓝 0)) {u : T → ℝ}
    (t : Tendsto u l (𝓝 0)) (h : ∀ n, Sheaf.Core.height (I n) - ∫ v, K n v ≤ u n) : Near l I K :=
  ⟨i, s, a, (neg_zero (G := ℝ) ▸ a.neg).squeeze t (fun n => by linarith [liouville (i n) (s n)]) h⟩

theorem top : Near l (fun _ => (⊤ : L.Sheaf Unit)) fun _ => 0 := ⟨by simp, by simp, by simp [tendsto_const_nhds], by simp [tendsto_const_nhds]⟩

protected theorem ideal (p : 0 ≤ V) : Near l (fun _ => ideal V) fun _ => order V :=
  ⟨fun _ => integrable_order V, by simp, by simp [lenMod_order p, show (ideal V).pow Unit = ideal V by apply GaussianFoundations.Lin.Sub.ext; intro; simp, tendsto_const_nhds],
    by simp [height_ideal p, integral_order p, tendsto_const_nhds]⟩

variable (h : Near l I K)
include h

theorem comp {l' : Filter T'} {f : T' → T} (t : Tendsto f l' l) : Near l' (fun n => I (f n)) fun n => K (f n) :=
  ⟨fun _ => h.1 _, fun _ => h.2 _, h.3.comp t, h.4.comp t⟩

protected theorem move (g : T → Equiv.Perm Site) : Near l (fun n => move (g n) (I n)) K :=
  ⟨h.1, by simp [h.2], by simpa using h.3, by simpa using h.4⟩

theorem perturb (i : ∀ n, Integrable (K' n)) (t : Tendsto (fun n => ∫ v, |K n v - K' n v|) l (𝓝 0)) : Near l I K' :=
  ⟨i, h.2, h.3.congr_dist (squeeze_zero (by simp) (fun n => by simpa [h.2, Real.dist_eq] using abs_lenMod_sub_le (h.1 n) (i n) (I n)) t),
    h.4.congr_dist (squeeze_zero (by simp) (fun n => by
      rw [dist_sub_left, Real.dist_eq, ← integral_sub (h.1 n) (i n)]; exact abs_integral_le_integral_abs) t)⟩

theorem congr (e : ∀ n, ∀ᵐ v, K n v = K' n v) : Near l I K' :=
  ⟨fun n => (h.1 n).congr (e n), h.2, h.3.congr fun n => lenMod_congr (e n) _, h.4.congr fun n => by rw [integral_congr_ae (e n)]⟩

theorem of_eq (e : ∀ n v, K n v = K' n v) : Near l I K' := h.congr fun n => .of_forall (e n)

variable (h' : Near l I' K')
include h'

theorem sup_inf : Near l (fun n => I n ⊔ I' n) (fun n => K n ⊓ K' n) ∧ Near l (fun n => I n ⊓ I' n) fun n => K n ⊔ K' n := by
  have i n := (h.1 n).inf (h'.1 n)
  have j n := (h.1 n).sup (h'.1 n)
  have s n : Sheaf.Core.sat (I n ⊔ I' n) = ⊤ := by simp [h.2]
  have s' n : Sheaf.Core.sat (I n ⊓ I' n) = ⊤ := by simp [h.2, h'.2]
  have t := h.3.add h'.3
  rw [add_zero] at t
  have a : Tendsto (fun n => Places.lenMod (K n ⊓ K' n) (I n ⊔ I' n)) l (𝓝 0) := squeeze_zero (by simp) (fun n => (lenMod_sup_le (i n) ..).trans <| add_le_add (lenMod_mono_left (h.1 n) (.of_forall fun _ => min_le_left ..) _) (lenMod_mono_left (h'.1 n) (.of_forall fun _ => min_le_right ..) _)) t
  have b := squeeze_zero (by simp) (fun n => Vanishing.lenMod_inf_le (h.1 n) (h'.1 n) (I n) (I' n)) t
  have e n : (∫ v, (K n ⊓ K' n) v) + ∫ v, (K n ⊔ K' n) v = (∫ v, K n v) + ∫ v, K' n v := by
    rw [← integral_add (i n) (j n), ← integral_add (h.1 n) (h'.1 n)]; simp
  have u := (h.4.add h'.4).add a
  have w := (h.4.add h'.4).add b
  simp only [add_zero] at u w
  exact ⟨of_le i s a w fun n => by linarith [e n, liouville (j n) (s' n), height_sup_add_inf (I n) (I' n)],
    of_le j s' b u fun n => by linarith [e n, liouville (i n) (s n), height_sup_add_inf (I n) (I' n)]⟩

end Near

theorem lenMod_smul_le {I : L.Sheaf Unit} {F : L.Sheaf ι} (s : Sheaf.Apart I F) (i : Integrable J) (i' : Integrable J') :
    lenMod (J + J') (I • F) ≤ Nat.card ι * lenMod J I + lenMod J' F :=
  (lenMod_mono_left (i.pos_part.add i'.pos_part) (.of_forall fun _ => add_le_add (le_max_left ..) (le_max_left ..)) _).trans <|
    (Vanishing.lenMod_smul_le s i.pos_part i'.pos_part (.of_forall (by simp)) (.of_forall (by simp))).trans_eq (by simp only [lenMod, lenTo_max_zero])

theorem Near.mul (h : Near l I K) (h' : Near l I' K') (s : ∀ n, Sheaf.Apart (I n) (I' n)) : Near l (fun n => I n * I' n) fun n => K n + K' n :=
  of_le (fun n => (h.1 n).add (h'.1 n)) (by simp [sat_mul (s _), h.2, h'.2])
    (squeeze_zero (by simp) (fun n => lenMod_smul_le (s n) (h.1 n) (h'.1 n)) (by simpa using h.3.add h'.3)) (add_zero (0 : ℝ) ▸ h.4.add h'.4)
    fun n => by simp [height_mul (s n), h.2, h'.2, integral_add (h.1 n) (h'.1 n)]; linarith

protected theorem Near.len (h : Near l I K) (h' : Near l I' K) : Tendsto (fun n => len (I n) (I' n)) l (𝓝 0) := by
  simpa [len] using h'.4.sub (h.sup_inf h').1.4

theorem Near.diagonal {I : ℕ → ℕ → L.Sheaf Unit} {K : ℕ → ℕ → L.Place → ℝ} (h : ∀ m, Near atTop (I m) (K m)) :
    ∃ N : ℕ → ℕ, ∀ f ≥ N, Near atTop (fun m => I m (f m)) fun m => K m (f m) := by
  choose N e using fun m : ℕ => eventually_atTop.1
    (((h m).3.eventually_le_const (Nat.one_div_pos_of_nat (n := m))).and ((h m).4.eventually_le_const (Nat.one_div_pos_of_nat (n := m))))
  exact ⟨N, fun f l => .of_le (fun m => (h m).1 _) (fun m => (h m).2 _)
    (squeeze_zero (by simp) (fun m => (e m _ (l m)).1) tendsto_one_div_add_atTop_nhds_zero_nat)
    tendsto_one_div_add_atTop_nhds_zero_nat fun m => (e m _ (l m)).2⟩

def Base (l : Filter T) (K : T → L.Place → ℝ) : Prop := ∃ I, Near l I K

theorem Base.add : Base l K → Base l K' → Base l fun n => K n + K' n
  | ⟨I, h⟩, ⟨I', h'⟩ => by choose g s using fun n => exists_apart (I n) (I' n); exact ⟨_, h.mul (h'.move g) s⟩

structure Good (J : L.Place → ℝ) : Prop where
  out : ∃ K : ℕ → L.Place → ℝ, Base atTop K ∧ Base atTop fun n => K n - J

theorem Base.good (h : Base (atTop : Filter ℕ) fun _ => J) : Good J := ⟨_, h, _, Near.top.of_eq (by simp)⟩

namespace Good

theorem integrable : Good J → Integrable J | ⟨_, ⟨_, h⟩, _, h'⟩ => by simpa using (h.1 0).sub (h'.1 0)

theorem zero : Good (0 : L.Place → ℝ) := Base.good ⟨_, .top⟩

protected theorem order (p : 0 ≤ V) : Good (order V) := Base.good ⟨_, .ideal p⟩

theorem congr : Good J → (∀ᵐ v, J v = J' v) → Good J' | ⟨K, b, I, h⟩, e => ⟨K, b, I, h.congr fun _ => e.mono (by simp)⟩

theorem neg : Good J → Good (-J) | ⟨_, ⟨I, h⟩, b⟩ => ⟨_, b, I, h.of_eq (by simp)⟩

theorem add : Good J → Good J' → Good (J + J') | ⟨_, a, b⟩, ⟨_, a', b'⟩ => ⟨_, a.add a', (b.add b').imp fun _ h => h.of_eq (by simp; grind)⟩

theorem sub (h : Good J) (h' : Good J') : Good (J - J') := h.add h'.neg

theorem sup : Good J → Good J' → Good (J ⊔ J')
  | ⟨_, a, b⟩, ⟨_, a', b'⟩ => have ⟨_, h⟩ := a.add b'; have ⟨_, h'⟩ := b.add a'; ⟨_, a.add a', _, (h.sup_inf h').1.of_eq (by simp; grind)⟩

theorem inf (h : Good J) (h' : Good J') : Good (J ⊓ J') := by simpa [neg_sup] using (h.neg.sup h'.neg).neg

theorem of_tendsto {U : ℕ → L.Place → ℝ} (h : ∀ m, Good (U m)) (i : Integrable J) (t : Tendsto (fun m => ∫ v, |J v - U m v|) atTop (𝓝 0)) :
    Good J := by
  choose K a b using fun m => (h m).out
  choose I a using a
  choose I' b using b
  obtain ⟨N, c⟩ := Near.diagonal a
  obtain ⟨N', c'⟩ := Near.diagonal b
  exact ⟨_, ⟨_, c (N ⊔ N') le_sup_left⟩, _, (c' (N ⊔ N') le_sup_right).perturb (fun m => ((a m).1 _).sub i) (by simpa using t)⟩

theorem of_dominated {U : ℕ → L.Place → ℝ} (h : ∀ m, Good (U m)) (i : Integrable J') (b : ∀ m v, |U m v| ≤ J' v)
    (t : ∀ v, Tendsto (U · v) atTop (𝓝 (J v))) : Good J := by
  have b' v := le_of_tendsto' (t v).abs (b · v)
  have j := i.mono' (aestronglyMeasurable_of_tendsto_ae _ (fun m => (h m).integrable.1) (.of_forall t)) (.of_forall b')
  refine of_tendsto h j ?_
  simpa using tendsto_integral_of_dominated_convergence _ (fun m => (j.sub (h m).integrable).abs.1) (i.add i)
    (fun m => .of_forall fun v => by simpa using (abs_sub ..).trans (add_le_add (b' v) (b m v))) (.of_forall fun v => ((t v).const_sub _).abs)

protected theorem quantile [Nonempty ι] {F : L.Sheaf ι} {t} (l : sheafCorank F < t) (p : 0 ≤ V) : Good (quantile F t ⊓ order V) := by
  obtain ⟨Φ, h, k, s⟩ : ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ Neutral Φ ∧ Sheaf.Apart F (sheaf Φ) := by
    obtain ⟨Φ, h, k⟩ := World.exists_packing (L := L) ι
    obtain ⟨g, s⟩ := exists_apart F (sheaf Φ)
    exact ⟨perm g Φ, h.perm g, (neutral_perm g).2 k, by simpa using s⟩
  obtain ⟨g, e⟩ := Vanishing.exists_separate_all (pack (sheaf Φ) F)
  obtain ⟨j, H⟩ := RegularDivisors.sorted (L := L) (t / Nat.card ι)
  have a := H _ g (by rw [h.corank_pack_sheaf k s]; exact div_lt_div_of_pos_right l (mod_cast Nat.card_pos)) e
  rw [h.quantile_pack k s] at a
  have b := a.sup (I' := fun _ => ideal V)
    ⟨integrable_order V, .of_forall (order_nonneg V), by simp [sheafCorank], (Near.ideal p).3, tendsto_sub_nhds_zero_iff.1 (Near.ideal p).4⟩
  exact Base.good ⟨_, fun _ => b.1, by simp, b.4, tendsto_sub_nhds_zero_iff.2 b.5⟩

end Good
end GaussianFoundations.Parts
end
end

-- CodesAndCurves/Divisors/TwistedDegree.lean
section
noncomputable section
namespace GaussianFoundations.Parts
open Lin.Sub Sheaf Places Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] {T T' ι κ : Type} [Finite ι] [Finite κ] {l : Filter T}

theorem exists_off {S : Set Site} (c : S.Countable) (F : L.Sheaf ι) : ∃ g, Lies Sᶜ (move g F) :=
  let ⟨_, c', h⟩ := exists_lies F; (Site.exists_disjoint c' c).imp fun g => Lies.compl (Lies.image h g)

theorem sat_box {I : ι → L.Sheaf Unit} (h : ∀ i, sat (I i) = ⊤) : sat (box I) = ⊤ := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [h]

theorem height_inf_sub_le {B B' : L.Sheaf ι} (s : sat B = sat B') (F : L.Sheaf ι) : height (F ⊓ B) - height (F ⊓ B') ≤ len B' B := by
  rw [inf_comm F, inf_comm F]
  linarith [len_inf_right s.ge F, len_swap (B ⊓ F) (B' ⊓ F), len_nonneg (F := B ⊓ F) (G := B' ⊓ F) (by simp [s])]

variable [Places L] {I I' : T → ι → L.Sheaf Unit} {K K' : T → L.Place → ℝ} {J J' : ι → L.Place → ℝ}

theorem tendsto_box {U : T → ι → L.Place → ℝ} (h : ∀ i, Near l (I · i) (U · i)) (h' : ∀ i, Near l (I' · i) (U · i)) (F : T → L.Sheaf ι) :
    Tendsto (fun n => height (F n ⊓ box (I n)) - height (F n ⊓ box (I' n))) l (𝓝 0) := by
  have := Fintype.ofFinite ι
  have s n : sat (box (I n)) = sat (box (I' n)) := (sat_box fun i => (h i).2 n).trans (sat_box fun i => (h' i).2 n).symm
  refine Tendsto.squeeze (g := fun n => -len (box (I n)) (box (I' n))) ?_ ?_ (fun n => ?_) fun n => height_inf_sub_le (s n) _
  · simpa [box_eq_pi] using (tendsto_finsetSum .univ fun i _ => (h i).len (h' i)).neg
  · simpa [box_eq_pi] using tendsto_finsetSum .univ fun i _ => (h' i).len (h i)
  · linarith [height_inf_sub_le (s n).symm (F n)]

theorem tendsto_shift {U : T → ι → L.Place → ℝ} (b : Base l K) (h : ∀ i, Near l (I · i) (U · i)) (h' : ∀ i, Near l (I' · i) fun n => K n + U n i)
    {X : T → L.Sub ι} (x : ∀ n, Bdl (X n)) :
    Tendsto (fun n => height (sheaf (X n) ⊓ box (I' n)) - height (sheaf (X n) ⊓ box (I n)) - rk (X n) * ∫ v, K n v) l (𝓝 0) := by
  obtain ⟨B, b⟩ := b
  have (n : T) : ∃ g, Sheaf.Apart (move g (B n)) (sheaf (X n)) ∧ ∀ i, Sheaf.Apart (move g (B n)) (I n i) := by
    obtain ⟨S, c, o, o'⟩ := Site.exists_large ((eventually_lies (sheaf (X n))).and (eventually_all.2 fun i => eventually_lies (I n i)))
    exact (exists_off c (B n)).imp fun g k => ⟨(Lies.apart_compl o k).symm, fun i => (Lies.apart_compl (o' i) k).symm⟩
  choose g s s' using this
  have a n : Sheaf.Apart (move (g n) (B n)) (box (I n)) := .symm ((ApartFrom _).inter fun i => (ApartFrom _).comap (s' n i).symm)
  have t := (tendsto_box h' (fun i => (b.move g).mul (h i) (s' · i)) fun n => sheaf (X n)).add
    (bdd_le_mul_tendsto_zero (.of_forall fun n => rk_nonneg (X n)) (.of_forall fun n => rk_le_card (X n)) b.4)
  rw [add_zero] at t
  refine t.congr fun n => ?_
  rw [← smul_box (s' n), inf_comm _ (_ • _), ← smul_inf_sheaf (a n) (s n), height_smul ((a n).inf_right (s n)), inf_comm (box _),
    Hom.map_inf, sat_box fun i => (h i).2 n]
  simp [x n, b.2]; ring

structure Frame (l : Filter T) (J : ι → L.Place → ℝ) (K : T → L.Place → ℝ) (I : T → ι → L.Sheaf Unit) : Prop where
  base : Base l K
  near (i) : Near l (I · i) fun n => K n - J i

def boxDeg (K : L.Place → ℝ) (I : ι → L.Sheaf Unit) (X : L.Sub ι) : ℝ := rk X * (∫ v, K v) - height (sheaf X ⊓ box I)

theorem exists_frame (h : ∀ i, Good (J i)) : ∃ (K : ℕ → _) (I : _), Frame atTop J K I ∧ ∀ n i k, J i ≤ᵐ[volume] J k → I n i ≤ I n k := by
  classical
  have := Fintype.ofFinite ι
  have (s : Finset ι) : ∃ K : ℕ → L.Place → ℝ, Base atTop K ∧ ∀ i ∈ s, Base atTop fun n => K n - J i := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨_, ⟨_, .top⟩, by simp⟩
    | cons i s _ ih =>
      obtain ⟨K, a, b⟩ := ih
      obtain ⟨K', a', b'⟩ := h i
      exact ⟨_, a.add a', (Finset.forall_mem_cons ..).2 ⟨by simpa only [add_sub] using a.add b',
        fun k m => by simpa only [sub_add_eq_add_sub] using (b k m).add a'⟩⟩
  obtain ⟨K, a, b⟩ := this .univ
  choose I b using fun i => b i (Finset.mem_univ i)
  refine ⟨K, fun n i => I i n ⊓ Finset.inf {k | J i ≤ᵐ[volume] J k} (I · n), ⟨a, fun i => ?_⟩, fun n i k l => inf_le_right.trans
    (le_inf (Finset.inf_le (by simpa)) (Finset.inf_mono fun j m => by simp at m ⊢; exact l.trans m))⟩
  simp only [← Finset.inf_apply]
  refine Finset.inf_induction (p := fun B : ℕ → L.Sheaf Unit => Near atTop (fun n => I i n ⊓ B n) fun n => K n - J i) (by simpa using b i)
    (fun B h B' h' => by simpa [← inf_inf_distrib_left] using (h.sup_inf h').2) fun k m => ?_
  exact ((b i).sup_inf (b k)).2.congr fun n => Eventually.mono (Finset.mem_filter.1 m).2 (by simp; grind)

open Classical in
def twistDeg (J : ι → L.Place → ℝ) (X : L.Sub ι) : ℝ :=
  if h : ∃ (K : ℕ → _) (I : _), Frame atTop J K I then limUnder atTop fun n => boxDeg (h.choose n) (h.choose_spec.choose n) X else 0

namespace Frame

omit [Finite ι] in
theorem comp (h : Frame l J K I) {l' : Filter T'} {f : T' → T} (t : Tendsto f l' l) : Frame l' J (fun n => K (f n)) fun n => I (f n) :=
  ⟨h.1.elim fun _ b => ⟨_, b.comp t⟩, fun i => (h.2 i).comp t⟩

omit [Finite ι] [Finite κ] in
theorem pull (h : Frame l J K I) (e : κ → ι) : Frame l (fun k => J (e k)) K fun n k => I n (e k) := ⟨h.1, fun _ => h.2 _⟩

theorem sat (h : Frame l J K I) (n) : sat (box (I n)) = ⊤ := sat_box fun i => (h.2 i).2 n

theorem sat_inf (h : Frame l J K I) {X : L.Sub ι} (x : Bdl X) (n) : Sheaf.Core.sat (sheaf X ⊓ box (I n)) = X := by
  rw [Hom.map_inf, h.sat]; simp [x]

theorem unique (h : Frame l J K I) (h' : Frame l J K' I') {X : T → L.Sub ι} (x : ∀ n, Bdl (X n)) :
    Tendsto (fun n => boxDeg (K n) (I n) (X n) - boxDeg (K' n) (I' n) (X n)) l (𝓝 0) := by
  choose B b using fun i => h.1.add ⟨_, h'.2 i⟩
  have t := (tendsto_shift h'.1 h.2 (I' := fun n i => B i n) (fun i => (b i).of_eq (by simp; grind)) x).sub
    (tendsto_shift h.1 h'.2 (I' := fun n i => B i n) b x)
  rw [sub_zero] at t
  exact t.congr fun n => by unfold boxDeg; ring

variable {K : ℕ → L.Place → ℝ} {I : ℕ → ι → L.Sheaf Unit} (h : Frame atTop J K I) {X : L.Sub ι}
include h

theorem cauchy : UniformCauchySeqOn (fun n => boxDeg (K n) (I n)) atTop {X | Bdl X} := fun u m => by
  obtain ⟨ε, p, k⟩ := Metric.mem_uniformity_dist.1 m
  have := (h.comp (l' := (atTop ×ˢ atTop) ×ˢ (⊤ : Filter {X : L.Sub ι // Bdl X})) tendsto_fst.fst).unique (h.comp tendsto_fst.snd) fun n => n.2.2
  exact (Metric.tendsto_nhds.1 this ε p).curry.mono fun n e X x => k (by simpa [Real.dist_eq] using e ⟨X, x⟩)

theorem tendsto (x : Bdl X) : Tendsto (fun n => boxDeg (K n) (I n) X) atTop (𝓝 (twistDeg J X)) := by
  have e : ∃ (K : ℕ → _) (I : _), Frame atTop J K I := ⟨K, I, h⟩
  have h' := e.choose_spec.choose_spec
  simpa [twistDeg, e] using (h.unique h' fun _ => x).add (h'.cauchy.cauchySeq x).tendsto_limUnder

theorem uniform {ε} (p : 0 < ε) : ∀ᶠ n in atTop, ∀ X, Bdl X → |twistDeg J X - boxDeg (K n) (I n) X| < ε :=
  Metric.tendstoUniformlyOn_iff.1 (h.cauchy.tendstoUniformlyOn_of_tendsto fun _ => h.tendsto) ε p

theorem eq (x : Bdl X) {u : ℕ → ℝ} {a} (t : Tendsto u atTop (𝓝 a)) (e : ∀ n, boxDeg (K n) (I n) X = u n) : twistDeg J X = a :=
  tendsto_nhds_unique ((h.tendsto x).congr e) t

omit [Finite ι] in
theorem off {S : Set Site} (c : S.Countable) : ∃ I, Frame atTop J K I ∧ ∀ n i, Lies Sᶜ (I n i) := by
  choose g o using fun n i => exists_off c (I n i)
  exact ⟨_, ⟨h.1, fun i => (h.2 i).move (g · i)⟩, o⟩

end Frame
end GaussianFoundations.Parts
end
end

-- CodesAndCurves/Divisors/DegreeAxioms.lean
section
noncomputable section
namespace GaussianFoundations.Parts
open Lin.Sub Sheaf Places Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {J J₁ : ι → L.Place → ℝ} {J' : κ → L.Place → ℝ}
  {U U' : L.Place → ℝ} {X X' : L.Sub ι} {Y : L.Sub κ}

theorem twistDeg_zero (x : Bdl X) : twistDeg (fun _ => 0) X = -ht X :=
  Frame.eq (I := fun _ _ => ⊤) ⟨⟨_, .top⟩, fun _ => Near.top.of_eq (by simp)⟩ x tendsto_const_nhds (by simp [boxDeg, x])

theorem twistDeg_order {V : ι → L.Div} (p : ∀ i, 0 ≤ V i) (x : Bdl X) : twistDeg (fun i => -order (V i)) X = deg (fun i => -V i) X :=
  Frame.eq (I := fun _ i => ideal (V i)) ⟨⟨_, .top⟩, fun i => (Near.ideal (p i)).of_eq (by simp)⟩ x tendsto_const_nhds
    (by simp [boxDeg, Core.height_sheaf_inf_box p x])

theorem twistDeg_diagonal (u : Good U) (u' : Good U') :
    twistDeg (Sum.elim (fun _ => U) fun _ => U') (ker (.fst - .snd) : L.Sub (Unit ⊕ Unit)) = ∫ v, (U ⊓ U') v := by
  obtain ⟨K, I, F, -⟩ := exists_frame (J := Sum.elim (fun _ : Unit => U) fun _ : Unit => U') (by simp [u, u'])
  have N := ((F.2 (.inl ())).sup_inf (F.2 (.inr ()))).2.of_eq (K' := fun n => K n - U ⊓ U') (by simp; grind)
  have e {L : Lin} (I : Unit ⊕ Unit → L.Sub Unit) : Lin.Sub.ker (.fst - .snd) ⊓ box I = (I (.inl ()) ⊓ I (.inr ())).map (.pair 1 1) := by
    refine le_antisymm (fun x h => ⟨fun _ => x (.inl ()), ?_⟩) (map_le_iff.2 fun x h => ?_) <;>
      simp_all [funext_iff, sub_eq_zero, Unique.forall_iff] <;> grind
  have r : rk (ker (.fst - .snd) : L.Sub (Unit ⊕ Unit)) = 1 := by
    simpa using (congrArg rk (e fun _ => (⊤ : L.Sub Unit))).trans (rk_map_eq fun x _ h => by simpa [funext_iff] using h)
  obtain ⟨_, b⟩ := F.1
  refine (F.eq (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (N.4.const_sub _) fun n => ?_).trans (sub_zero _)
  rw [boxDeg, sheaf_ker, e, r, height_map_eq fun x _ h => by simpa [funext_iff] using h, integral_sub' (b.1 n) (u.inf u').integrable]; ring

variable (h : ∀ i, Good (J i))
include h

theorem twistDeg_congr (e : ∀ i, ∀ᵐ v, J i v = J₁ i v) (x : Bdl X) : twistDeg J X = twistDeg J₁ X :=
  have ⟨_, _, F, _⟩ := exists_frame h
  F.eq x (Frame.tendsto ⟨F.1, fun i => (F.2 i).congr fun _ => (e i).mono (by simp)⟩ x) fun _ => rfl

theorem twistDeg_bot : twistDeg J ⊥ = 0 := have ⟨_, _, F, _⟩ := exists_frame h; F.eq Bdl.bot tendsto_const_nhds (by simp [boxDeg])

theorem twistDeg_perm (g) (x : Bdl X) : twistDeg J (perm g X) = twistDeg J X :=
  have ⟨_, I, F, _⟩ := exists_frame h
  Frame.eq (I := fun n i => move g (I n i)) ⟨F.1, fun i => (F.2 i).move _⟩ (Invariant.bdl_perm g x) (F.tendsto x) fun n => by
    rw [boxDeg, boxDeg, ← move_sheaf, ← Hom.map_box, ← Hom.map_inf, height_move, Emb.rk_eq]

theorem twistDeg_add (u : Good U) (x : Bdl X) : twistDeg (fun i => J i + U) X = twistDeg J X + rk X * ∫ v, U v := by
  obtain ⟨K, I, F, -⟩ := exists_frame (J := Sum.elim J fun _ : Unit => -U) (by simp [h, u.neg])
  obtain ⟨_, b⟩ := F.1
  refine Frame.eq (I := fun n i => I n (.inl i)) ⟨⟨_, F.2 (.inr ())⟩, fun i => (F.2 _).of_eq (by simp)⟩ x
    (((F.pull .inl).tendsto x).add_const _) fun n => ?_
  simp [boxDeg, integral_add (b.1 n) u.integrable]; ring

theorem twistDeg_prod (h' : ∀ k, Good (J' k)) (x : Bdl X) (y : Bdl Y) : twistDeg (Sum.elim J J') (X.prod Y) = twistDeg J X + twistDeg J' Y := by
  obtain ⟨K, I, F, -⟩ := exists_frame (J := Sum.elim J J') (by simp [h, h'])
  refine F.eq (Bdl.prod x y) (((F.pull .inl).tendsto x).add ((F.pull .inr).tendsto y)) fun n => ?_
  have : sheaf (X.prod Y) ⊓ box (I n) = (sheaf X ⊓ box fun i => I n (.inl i)).prod (sheaf Y ⊓ box fun k => I n (.inr k)) := by
    apply GaussianFoundations.Lin.Sub.ext; intro; simp [sheaf_prod x y]; tauto
  simp [boxDeg, this]; ring

theorem twistDeg_exact (h' : ∀ k, Good (J' k)) {f : Mat ι κ} (l : ∀ i k, f.row k i ≠ 0 → J i ≤ᵐ[volume] J' k) (x : Bdl X) :
    twistDeg J X ≤ twistDeg J (X ⊓ ker f) + twistDeg J' (X.map f) := by
  obtain ⟨K, I, F, o⟩ := exists_frame (J := Sum.elim J J') (by simp [h, h'])
  have A := F.pull .inl
  have B := F.pull .inr
  refine le_of_tendsto_of_tendsto' (A.tendsto x) ((A.tendsto (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))).add (B.tendsto (Bdl.map x))) fun n => ?_
  have m : (box fun i => I n (.inl i)) ≤ (box fun k => I n (.inr k)).comap f := fun x hx => by
    have := Fintype.ofFinite ι
    simp only [Lin.Sub.mem_comap, mem_box, Mat.app_eq_sum] at hx ⊢
    refine fun k => fun_sum_mem (x := fun i _ => f.row k i • x i) fun i _ => ?_
    by_cases z : f.row k i = 0
    · simp [z]
    · exact zsmul_mem (o n (.inl i) (.inr k) (l i k z) (hx i)) (f.row k i)
  have a := height_anti (F := (sheaf X ⊓ box fun i => I n (.inl i)).map f) (le_inf
    (le_sheaf (Bdl.map x) (by rw [Hom.map_map, A.sat_inf x])) (map_le_iff.2 (inf_le_right.trans m)))
    (by rw [Hom.map_map, A.sat_inf x, B.sat_inf (Bdl.map x)])
  simp only [boxDeg, ← rk_exact f X]
  rw [sheaf_inf x (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), sheaf_ker, inf_right_comm (sheaf X)]
  linarith [height_exact f (sheaf X ⊓ box fun i => I n (.inl i))]

theorem twistDeg_sub_mono (h' : ∀ i, Good (J₁ i)) (l : J ≤ J₁) (x' : Bdl X') (x : Bdl X) (k : X' ≤ X) :
    twistDeg J₁ X' - twistDeg J X' ≤ twistDeg J₁ X - twistDeg J X := by
  obtain ⟨K, I, F, o⟩ := exists_frame (J := Sum.elim J J₁) (by simp [h, h'])
  have A := F.pull .inl
  have B := F.pull .inr
  refine le_of_tendsto_of_tendsto' ((B.tendsto x').sub (A.tendsto x')) ((B.tendsto x).sub (A.tendsto x)) fun n => ?_
  have := len_mono_left (G := box fun i => I n (.inl i)) (inf_le_inf_right (box fun i => I n (.inr i)) (sheaf_mono x k)) (by rw [A.sat]; simp)
  simp only [len_eq, inf_assoc, inf_eq_right.2 (box_mono fun i => o n (.inl i) (.inr i) (.of_forall (l i)))] at this
  unfold boxDeg; linarith

theorem exists_continuous : ∃ f : L.Sub ι → ℝ, Continuous f ∧ ∀ X, Bdl X → f X = twistDeg J X + ht X := by
  have := Fintype.ofFinite ι
  obtain ⟨U, u, l⟩ : ∃ U, Good U ∧ ∀ i, |J i| ≤ U := ⟨∑ i, |J i|, Finset.sum_induction _ _ (fun _ _ => .add) .zero fun i _ => (h i).sup (h i).neg,
    fun i => Finset.single_le_sum (fun i _ => abs_nonneg (J i)) (Finset.mem_univ i)⟩
  have c {U} (u : Good U) {X : L.Sub ι} (x : Bdl X) : twistDeg (fun _ => U) X = -ht X + rk X * ∫ v, U v := by
    simpa [twistDeg_zero x] using twistDeg_add (fun _ => .zero) u x
  obtain ⟨f, k, e⟩ := LipschitzOnWith.extend_real (f := fun X => twistDeg J X + ht X) (s := {X | Bdl X}) <|
      .of_le_add_mul' (∫ v, U v) fun X (x : Bdl X) Y (y : Bdl Y) => by
    have a := twistDeg_sub_mono h (fun _ => u) (fun i => (le_abs_self _).trans (l i)) (Bdl.inf x y) x inf_le_left
    have b := twistDeg_sub_mono (fun _ => u.neg) h (fun i => neg_le.1 ((neg_le_abs _).trans (l i))) (Bdl.inf x y) y inf_le_right
    rw [c u x, c u (Bdl.inf x y)] at a
    rw [c u.neg y, c u.neg (Bdl.inf x y), integral_neg'] at b
    rw [dist_eq_excess_add_excess, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm Y]; linarith
  exact ⟨f, k.continuous, fun X x => (e x).symm⟩

end GaussianFoundations.Parts
end
end

-- CodesAndCurves/Divisors/Length.lean
section
noncomputable section
namespace GaussianFoundations.Parts
open Lin.Sub Sheaf Places Filter Topology MeasureTheory
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] {ι κ : Type} [Finite ι] [Finite κ] {X : L.Sub ι} {I : L.Sheaf Unit} {F : L.Sheaf ι} (f : Mat ι κ)

theorem sheaf_graph (x : Bdl X) : sheaf (X.map (.pair (1 : Mat ι ι) f)) = (sheaf X).map (.pair 1 f) := by
  have e {L : Lin} (X : L.Sub ι) : X.map (.pair (1 : Mat ι ι) f) = X.comap .fst ⊓ Lin.Sub.ker (f.comp .fst - .snd) :=
    le_antisymm (map_le_iff.2 fun x h => by simpa) fun x h => ⟨_, h.1, by simp_all [funext_iff, sub_eq_zero]⟩
  rw [e, e, sheaf_inf (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), sheaf_ker, sheaf_comap _ x]

theorem height_graph (F : L.Sheaf ι) : height (F.map (.pair (1 : Mat ι ι) f)) = height F := height_map_eq fun x _ h => by simp_all [funext_iff]

variable [Places L] {K U : L.Place → ℝ}

theorem le_lenTo_smul (s : Sheaf.Apart I F) (full : sat I = ⊤) : ∀ᵐ v : L.Place, ∀ a ≥ 0, ∀ b ≥ 0,
    lenTo F v b + Nat.card ι * a ≤ lenTo (I • F) v (a + b) + Nat.card ι * (locLen I v + lenTo I v a) := by
  filter_upwards [ae_law_finite I] with v ⟨h, k⟩ a p b q
  rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.2 (by simpa [full] using h))] at k
  have := lenTo_nonneg I v a
  have := lenTo_nonneg (I • F) v (a + b)
  have := locLen_nonneg I v
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_add (by simp) (by positivity), ENNReal.ofReal_add (by simp) (by positivity),
    ENNReal.ofReal_mul (by simp), ENNReal.ofReal_mul (by simp), ENNReal.ofReal_add this (by simp), ofReal_lenTo _ _ p, ofReal_lenTo _ _ q,
    ofReal_lenTo _ _ (add_nonneg p q), law_smul s, Measure.lintegral_conv (by fun_prop), ENNReal.ofReal_add p q, ← k]
  have l (x y : ℝ≥0∞) : .ofReal b - y + .ofReal a ≤ .ofReal a + .ofReal b - (x + y) + (x + (.ofReal a - x)) := by
    rw [add_tsub_eq_max, ← tsub_add_eq_max, ← add_assoc, ← ENNReal.add_sub_add_eq_sub_left (ENNReal.ofReal_ne_top (r := a))]
    exact add_le_add_left (tsub_le_tsub_add_tsub.trans (add_le_add_right add_tsub_add_le_tsub_right _)) _
  have m := lintegral_mono (μ := law I v) fun x => lintegral_mono (μ := law F v) (l x)
  simp only [lintegral_add_right _ measurable_const, lintegral_const, law_univ] at m
  rw [lintegral_add_right _ (by fun_prop), lintegral_add_left (by fun_prop), lintegral_mul_const _ measurable_id', lintegral_mul_const _ (by fun_prop)] at m
  simpa [mul_comm, mul_add] using m

theorem le_lenMod_smul (s : Sheaf.Apart I F) (full : sat I = ⊤) (i : Integrable K) (j : Integrable U) (p : 0 ≤ K) (q : 0 ≤ U) :
    lenMod U F - Nat.card ι * (height I - (∫ v, K v) + lenMod K I) ≤ lenMod (K + U) (I • F) := by
  have a := ((integrable_locLen I).add (integrable_lenTo I i)).const_mul (Nat.card ι)
  have b := i.const_mul (Nat.card ι)
  have := integral_mono_ae ((integrable_lenTo F j).add b) ((integrable_lenTo (I • F) (i.add j)).add a)
    ((le_lenTo_smul s full).mono fun v h => h _ (p v) _ (q v))
  rw [integral_add' (integrable_lenTo F j) b, integral_add' (integrable_lenTo _ (i.add j)) a, integral_const_mul, integral_const_mul,
    integral_add' (integrable_locLen I) (integrable_lenTo I i), integral_locLen] at this
  unfold lenMod; linarith [mul_nonneg (Nat.card ι).cast_nonneg (hiddenDegree_nonneg I)]

theorem twistDeg_graph (u : Good U) (p : 0 ≤ U) (x : Bdl X) :
    twistDeg (Sum.elim (fun _ => 0) fun _ => -U) (X.map (.pair (1 : Mat ι ι) f)) = -ht X - lenMod U ((sheaf X).map f) := by
  obtain ⟨K, I, I', q, a, b⟩ : ∃ (K : ℕ → L.Place → ℝ) (I I' : _), 0 ≤ K ∧ Near atTop I K ∧ Near atTop I' fun n => K n + U := by
    obtain ⟨K, ⟨I, a⟩, I', b⟩ := u.neg
    have c := (a.sup_inf .top).2
    refine ⟨_, _, _, fun _ => le_sup_right, c, b.perturb (fun n => (c.1 n).add u.integrable) (sub_zero (0 : ℝ) ▸ (a.4.sub c.4).congr fun n => ?_)⟩
    rw [inf_top_eq, sub_sub_sub_cancel_left, ← integral_sub (c.1 n) (a.1 n)]; congr; ext; simp; grind
  choose g s using fun n => exists_apart (sheaf X) (I n)
  replace s n := (s n).symm
  have s₁ n : Sheaf.Apart (move (g n) (I n)) ((sheaf X).map f) := .symm ((ApartFrom _).map (s n).symm)
  choose g' s' using fun n => exists_apart (move (g n) (I n) • (sheaf X).map f) (I' n)
  replace a := a.move g
  replace b := b.move g'
  let F n := move (g n) (I n) • (sheaf X).map f
  have t : Tendsto (fun n => lenMod (K n + U) (F n)) atTop (𝓝 (lenMod U ((sheaf X).map f))) := by
    refine Tendsto.squeeze ?_ ?_ (fun n => le_lenMod_smul (s₁ n) (a.2 n) (a.1 n) u.integrable (q n) p) fun n => lenMod_smul_le (s₁ n) (a.1 n) u.integrable
    · simpa using ((a.4.add a.3).const_mul (Nat.card κ : ℝ)).const_sub (lenMod U ((sheaf X).map f))
    · simpa using (a.3.const_mul (Nat.card κ : ℝ)).add_const (lenMod U ((sheaf X).map f))
  have t' := t.congr_dist (f₂ := fun n => len (F n) ((move (g' n) (I' n)).pow κ)) <| squeeze_zero (by simp) (fun n => by
    have := Vanishing.abs_height_inf_le (s' n).symm (b.1 n) (.of_forall (add_nonneg (q n) p))
    rw [waste, b.2] at this
    rw [dist_comm, Real.dist_eq, len_eq, sub_sub]; simpa only [rk_top, Nat.card_unique, Nat.cast_one, one_mul] using this)
    (bdd_le_mul_tendsto_zero (.of_forall fun n => rk_nonneg (sat (F n))) (.of_forall fun n => rk_le_card _)
      (((b.4.add b.3).add b.3).mono_right (by simp)))
  refine (Frame.eq (I := fun n => Sum.elim (fun _ => move (g n) (I n)) fun _ => move (g' n) (I' n))
    ⟨⟨_, a⟩, Sum.rec (fun _ => a.of_eq (by simp)) fun _ => b.of_eq (by simp)⟩ (Bdl.map x) ((t'.const_sub (-ht X)).sub
      (a.4.const_mul (rk X))) fun n => ?_).trans (by simp)
  have e (I I' : L.Sheaf Unit) : (sheaf X).map (.pair (1 : Mat ι ι) f) ⊓ box (Sum.elim (fun _ => I) fun _ => I') =
      (sheaf X ⊓ I.pow ι ⊓ (I'.pow κ).comap f).map (.pair 1 f) := by
    rw [← map_inf_comap]; congr 1; apply GaussianFoundations.Lin.Sub.ext; intro; simp [and_assoc]
  rw [boxDeg, sheaf_graph f x, e, height_graph, rk_map_eq fun x _ h => by simp [funext_iff] at h; exact funext h.1, ← smul_sheaf (s n)]
  simp only [F]
  rw [smul_map f (s n), len_map, len_eq, height_smul (s n), a.2]; simp [x]; ring

end GaussianFoundations.Parts
end
end

-- CodesAndCurves/Divisors/Tensor.lean
section
noncomputable section
namespace GaussianFoundations.Parts
open Lin.Sub Sheaf Places Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site} {X X' : L.Sub ι} {Y Y' : L.Sub κ}
  {B : L.Sheaf ι} {C : L.Sheaf κ}

theorem lies_box {I : ι → L.Sheaf Unit} (o : ∀ i, Lies S (I i)) : Lies S (box I) := (Lies S).inter fun i => (Lies S).comap (o i)

theorem box_product {I : ι → L.Sheaf Unit} {I' : κ → L.Sheaf Unit} (o : ∀ i, Lies S (I i)) (o' : ∀ k, Lies Sᶜ (I' k)) (s : ∀ i, sat (I i) = ⊤)
    (s' : ∀ k, sat (I' k) = ⊤) : Sheaves.product (box I) (box I') = box fun p => I p.1 * I' p.2 := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have a := Lies.apart_compl (lies_box o) (lies_box o')
  have b i k := Lies.apart_compl (o i) (o' k)
  refine eq_of_le (fun x h => mem_box.2 fun p => ?_) (by rw [sat_product a, sat_box s, sat_box s']; intro _; simp) ?_
  · have := product_mono (F := (box I).map (.pull fun _ : Unit => p.1)) (G := (box I').map (.pull fun _ : Unit => p.2))
      (Lies.apart_compl (o p.1) (Class.map _ (lies_box o'))) (b p.1 p.2) (map_le_iff.2 fun x h => by simp_all) (map_le_iff.2 fun x h => by simp_all)
    rw [map_product_map _ _ a] at this
    rw [mul_def, smul_def]; simpa using this ⟨x, h, rfl⟩
  · rw [height_product a, sat_box s, sat_box s']
    simp [height_mul (b _ _), s, s', Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.mul_sum]

structure Within (S : Set Site) (B : L.Sheaf ι) (X : L.Sub ι) : Prop where
  lies : Lies S B
  full : sat B = ⊤
  on : On S X
  bdl : Bdl X

namespace Within

theorem sat_eq (x : Within S B X) : sat (sheaf X ⊓ B) = X := by simp [x.full, x.bdl]

theorem inf (x : Within S B X) : Lies S (sheaf X ⊓ B) := Class.inf _ (lies_sheaf x.on) x.lies

theorem saturated (x' : Within S B X') (x : Within S B X) (l : X' ≤ X) : sheaf X ⊓ B ⊓ sheaf (sat (sheaf X' ⊓ B)) = sheaf X' ⊓ B := by
  rw [x'.sat_eq, inf_right_comm, inf_eq_right.2 (sheaf_mono x.bdl l)]

theorem H0_le (x' : Within S B X') (x : Within S B X) (l : X' ≤ X) {w m : ℝ}
    (h : ∀ Z, Bdl Z → X' ≤ Z → Z ≤ X → height (sheaf X' ⊓ B) - height (sheaf Z ⊓ B) + w * (rk Z - rk X') ≤ m) :
    H0 (sheaf X' ⊓ B) (sheaf X ⊓ B) w ≤ m := Sheaf.H0_le (inf_le_inf_right _ (sheaf_mono x.bdl l)) fun G a b => by
  rw [x'.sat_eq]
  linarith [h _ (isBundle_sat G) (x'.sat_eq ▸ sat.mono a) (x.sat_eq ▸ sat.mono b), height_anti (le_inf (le_sheaf_sat G) (b.trans inf_le_right)) (by simp)]

theorem tens (x : Within S B X) (y : Within Sᶜ C Y) : sheaf (X.tens Y) ⊓ Sheaves.product B C = Sheaves.product (sheaf X ⊓ B) (sheaf Y ⊓ C) := by
  rw [inf_comm _ B, inf_sheaf_product ⟨S, x.lies, y.inf⟩ ⟨S, lies_sheaf x.on, y.inf⟩, inf_comm _ C,
    product_inf_sheaf ⟨S, x.lies, y.lies⟩ ⟨S, x.lies, lies_sheaf y.on⟩, sheaf_tens x.bdl y.bdl, Lin.Sub.tens]
  order

theorem height_tens (x : Within S B X) (y : Within Sᶜ C Y) :
    height (sheaf (X.tens Y) ⊓ Sheaves.product B C) = rk Y * height (sheaf X ⊓ B) + rk X * height (sheaf Y ⊓ C) := by
  rw [x.tens y, height_product ⟨S, x.inf, y.inf⟩, x.sat_eq, y.sat_eq]

variable (x' : Within S B X') (x : Within S B X) (y' : Within Sᶜ C Y') (y : Within Sᶜ C Y) (l : X' ≤ X) (k : Y' ≤ Y)
include x' x y' y l k

theorem sup : sheaf (X'.tens Y ⊔ X.tens Y') ⊓ Sheaves.product B C = Sheaves.product (sheaf X' ⊓ B) (sheaf Y ⊓ C) ⊔ Sheaves.product (sheaf X ⊓ B) (sheaf Y' ⊓ C) := by
  rw [← saturated_quotProduct x'.inf x.inf y'.inf y.inf (x'.saturated x l) (y'.saturated y k), sat_quotProduct x'.inf x.inf y'.inf y.inf,
    x.sat_eq, y.sat_eq, x'.sat_eq, y'.sat_eq, ← x.tens y, inf_right_comm,
    inf_eq_right.2 (sheaf_mono (Bdl.tens x.bdl y.bdl) (sup_le (Lin.Sub.tens_mono l le_rfl) (Lin.Sub.tens_mono le_rfl k)))]

theorem height_sup : height (sheaf (X'.tens Y ⊔ X.tens Y') ⊓ Sheaves.product B C) =
    height (sheaf (X'.tens Y) ⊓ Sheaves.product B C) + height (sheaf (X.tens Y') ⊓ Sheaves.product B C) - height (sheaf (X'.tens Y') ⊓ Sheaves.product B C) := by
  have := height_quotProduct x'.inf x.inf y'.inf y.inf (x'.saturated x l) (y'.saturated y k)
  rw [← sup x' x y' y l k, ← x.tens y, x.sat_eq, y.sat_eq, x'.sat_eq, y'.sat_eq] at this
  linarith [x.height_tens y, x'.height_tens y, x.height_tens y', x'.height_tens y']

theorem slopes {Z} (z : Bdl Z) (a : X'.tens Y ⊔ X.tens Y' ≤ Z) (b : Z ≤ X.tens Y) (v w : ℝ) :
    height (sheaf (X'.tens Y ⊔ X.tens Y') ⊓ Sheaves.product B C) - height (sheaf Z ⊓ Sheaves.product B C) + (v + w) * (rk Z - rk (X'.tens Y ⊔ X.tens Y')) ≤
      (rk Y - rk Y') * H0 (sheaf X' ⊓ B) (sheaf X ⊓ B) v + (rk X - rk X') * H0 (sheaf Y' ⊓ C) (sheaf Y ⊓ C) w := by
  have := H0_quotProduct_le x'.inf x.inf y'.inf y.inf (x'.saturated x l) (y'.saturated y k) v w
  rw [← sup x' x y' y l k, ← x.tens y, x.sat_eq, y.sat_eq, x'.sat_eq, y'.sat_eq] at this
  have s : sat (Sheaves.product B C) = ⊤ := by rw [sat_product ⟨S, x.lies, y.lies⟩, x.full, y.full]; apply GaussianFoundations.Lin.Sub.ext; intro; simp
  simpa [s, z, Bdl.sup (Bdl.tens x'.bdl y.bdl) (Bdl.tens x.bdl y'.bdl)] using
    (le_H0 (inf_le_inf_right _ (sheaf_mono z a)) (inf_le_inf_right _ (sheaf_mono (Bdl.tens x.bdl y.bdl) b)) _).trans this

end Within

variable [Places L] {J : ι → L.Place → ℝ} {J' : κ → L.Place → ℝ}

def Uniform (J : ι → L.Place → ℝ) (c : ℕ → ℝ) (B : ℕ → L.Sheaf ι) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ X, Bdl X → |twistDeg J X - (rk X * c n - height (sheaf X ⊓ B n))| < ε

theorem Uniform.tendsto {c B} (h : Uniform J c B) (X) (x : Bdl X := by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) :
    Tendsto (fun n => rk X * c n - height (sheaf X ⊓ B n)) atTop (𝓝 (twistDeg J X)) :=
  Metric.tendsto_nhds.2 fun ε p => (h ε p).mono fun _ k => (dist_comm ..).trans_lt (k X x)

variable (h : ∀ i, Good (J i)) (h' : ∀ k, Good (J' k))
include h h'

theorem exists_uniform (o' : On S X') (o : On S X) (p' : On Sᶜ Y') (p : On Sᶜ Y) (x' : Bdl X') (x : Bdl X) (y' : Bdl Y') (y : Bdl Y) :
    ∃ R c d B C, Uniform J c B ∧ Uniform J' d C ∧ Uniform (fun p : ι × κ => J p.1 + J' p.2) (fun n => c n + d n) (fun n => Sheaves.product (B n) (C n)) ∧
      ∀ n, Within R (B n) X' ∧ Within R (B n) X ∧ Within Rᶜ (C n) Y' ∧ Within Rᶜ (C n) Y := by
  obtain ⟨T, l, c, q⟩ := On.exists_countable_family (X := fun b => cond b Y Y') (Bool.forall_bool.2 ⟨p', p⟩)
  obtain ⟨K, _, F, -⟩ := exists_frame h
  obtain ⟨K', _, G, -⟩ := exists_frame h'
  obtain ⟨I, F, a⟩ := F.off c
  obtain ⟨A, c', r', r, a'⟩ := Site.exists_large ((eventually_on X').and ((eventually_on X).and
    (eventually_countable_forall.2 fun n => eventually_all.2 fun i => eventually_lies (I n i))))
  obtain ⟨I', G, b⟩ := G.off c'
  replace a n i := Lies.inter (a' n i) (a n i)
  replace b n k : Lies (A ∩ Tᶜ)ᶜ (I' n k) := Lies.mono (b n k) (by grind)
  have u {X : L.Sub ι} (o : On S X) (r : On A X) (x) n : Within (A ∩ Tᶜ) (box (I n)) X := ⟨lies_box (a n), F.sat n, On.mono (On.inter r o) (by grind), x⟩
  have w {Y : L.Sub κ} (o : On T Y) (y) n : Within (A ∩ Tᶜ)ᶜ (box (I' n)) Y := ⟨lies_box (b n), G.sat n, On.mono o (by grind), y⟩
  refine ⟨_, _, _, _, _, fun _ => F.uniform, fun _ => G.uniform, fun ε e => ?_, fun n => ⟨u o' r' x' n, u o r x n, w (q false) y' n, w (q true) y n⟩⟩
  have H : Frame atTop (fun p : ι × κ => J p.1 + J' p.2) _ fun n p => I n p.1 * I' n p.2 :=
    ⟨F.1.add G.1, fun p => ((F.2 p.1).mul (G.2 p.2) fun n => ⟨_, a n _, b n _⟩).of_eq (by simp; grind)⟩
  obtain ⟨_, i⟩ := F.1
  obtain ⟨_, j⟩ := G.1
  refine (H.uniform e).mono fun n k => ?_
  beta_reduce
  rwa [box_product (a n) (b n) (fun i => (F.2 i).2 n) fun k => (G.2 k).2 n, ← integral_add (i.1 n) (j.1 n)]

theorem twistDeg_tens (o : On S X) (p : On Sᶜ Y) (x : Bdl X) (y : Bdl Y) :
    twistDeg (fun p : ι × κ => J p.1 + J' p.2) (X.tens Y) = rk Y * twistDeg J X + rk X * twistDeg J' Y := by
  obtain ⟨R, c, d, B, C, F, G, H, w⟩ := exists_uniform h h' o o p p x x y y
  refine tendsto_nhds_unique ((H.tendsto (X.tens Y)).congr fun n => ?_) (((F.tendsto X).const_mul _).add ((G.tendsto Y).const_mul _))
  rw [(w n).1.height_tens (w n).2.2.1, Tensor.rk_tens o p]; ring

variable (o' : On S X') (o : On S X) (p' : On Sᶜ Y') (p : On Sᶜ Y) (x' : Bdl X') (x : Bdl X) (y' : Bdl Y') (y : Bdl Y) (l : X' ≤ X) (k : Y' ≤ Y)
include o' o p' p x' x y' y l k

theorem twistDeg_sup : letI d := twistDeg fun p : ι × κ => J p.1 + J' p.2
    d (X'.tens Y ⊔ X.tens Y') = d (X'.tens Y) + d (X.tens Y') - d (X'.tens Y') := by
  obtain ⟨R, c, d, B, C, -, -, H, w⟩ := exists_uniform h h' o' o p' p x' x y' y
  refine tendsto_nhds_unique ((H.tendsto (X'.tens Y ⊔ X.tens Y')).congr fun n => ?_)
    (((H.tendsto (X'.tens Y)).add (H.tendsto (X.tens Y'))).sub (H.tendsto (X'.tens Y')))
  have r := rk_sup_add_inf (X'.tens Y) (X.tens Y')
  rw [show X'.tens Y ⊓ X.tens Y' = X'.tens Y' from le_antisymm (inf_le_inf inf_le_left inf_le_right) (le_inf (Lin.Sub.tens_mono le_rfl k) (Lin.Sub.tens_mono l le_rfl))] at r
  rw [(w n).1.height_sup (w n).2.1 (w n).2.2.1 (w n).2.2.2 l k, eq_sub_of_add_eq r]; ring

theorem twistDeg_slopes {a b : ℝ} (s : ∀ Z, Bdl Z → X' ≤ Z → Z ≤ X → twistDeg J Z - twistDeg J X' ≤ a * (rk Z - rk X'))
    (t : ∀ Z, Bdl Z → Y' ≤ Z → Z ≤ Y → twistDeg J' Z - twistDeg J' Y' ≤ b * (rk Z - rk Y')) {Z} (z : Bdl Z) (lo : X'.tens Y ⊔ X.tens Y' ≤ Z)
    (hi : Z ≤ X.tens Y) : letI d := twistDeg fun p : ι × κ => J p.1 + J' p.2
    d Z - d (X'.tens Y ⊔ X.tens Y') ≤ (a + b) * (rk Z - rk (X'.tens Y ⊔ X.tens Y')) := by
  obtain ⟨R, c, d, B, C, F, G, H, w⟩ := exists_uniform h h' o' o p' p x' x y' y
  refine le_of_forall_pos_le_add fun δ e => ?_
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt e (2 * (1 + (rk X - rk X') + (rk Y - rk Y')))
  obtain ⟨n, F, G, H⟩ := ((F ε e).and ((G ε e).and (H ε e))).exists
  obtain ⟨u', u, w', w⟩ := w n
  simp only [abs_lt] at F G H
  have i := u'.H0_le u l (w := c n - a) (m := 2 * ε) fun Z z lo hi => by linarith [s Z z lo hi, (F Z z).1, (F X' x').2]
  have j := w'.H0_le w k (w := d n - b) (m := 2 * ε) fun Z z lo hi => by linarith [t Z z lo hi, (G Z z).1, (G Y' y').2]
  linarith [u'.slopes u w' w l k z lo hi (c n - a) (d n - b), (H Z z).2, (H _ (Bdl.sup (Bdl.tens x' y) (Bdl.tens x y'))).1,
    mul_le_mul_of_nonneg_left i (sub_nonneg.2 (rk_mono k)), mul_le_mul_of_nonneg_left j (sub_nonneg.2 (rk_mono l))]

end GaussianFoundations.Parts
end
end

