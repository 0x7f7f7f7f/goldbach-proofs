import Conjectures.Bsd.PortErStripZeroFree.L004

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Sheaves/ExactTensor.lean
section
noncomputable section
namespace GaussianFoundations.Sheaf
open Lin.Sub
variable {L : Lin} [World L] [Sheaves L] {ι κ μ ν : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν] {β : Type*} {S : Set Site}
  {F F' H : L.Sheaf ι} {G G' K : L.Sheaf κ} {X : L.Sub ι} {Y : L.Sub κ}

theorem reindex_product (F : L.Sheaf ι) (G : L.Sheaf κ) : (Sheaves.product F G).reindex (.prodComm ι κ) = Sheaves.product G F := (product_comm G F).symm

protected theorem Lies.product : Lies S F → Lies S G → Lies S (Sheaves.product F G) := fun ⟨T, h, c, e⟩ ⟨T', h', c', e'⟩ =>
  ⟨T ∪ T', Set.union_subset h h', c.union c', fun g hg => by rw [move_product, e g fun s h => hg s (.inl h), e' g fun s h => hg s (.inr h)]⟩

theorem Apart.product_left {H : L.Sheaf μ} : Apart F H → Apart G H → Apart (Sheaves.product F G) H := fun ⟨S, h, k⟩ ⟨T, h', k'⟩ =>
  ⟨S ∪ T, Lies.product (Lies.inl h) (Lies.inr h'), Set.compl_union .. ▸ Lies.inter k k'⟩
theorem Apart.product_right {H : L.Sheaf μ} (h : Apart H F) (h' : Apart H G) : Apart H (Sheaves.product F G) := (h.symm.product_left h'.symm).symm

theorem rk_product (h : Apart F G) : rk (sat (Sheaves.product F G)) = rk (sat F) * rk (sat G) := by rw [sat_product h, rk_tens h.indep]

theorem product_eq_bot (h : Apart F G) : Sheaves.product F G = ⊥ ↔ F = ⊥ ∨ G = ⊥ := by
  rw [← sat_eq_bot, ← rk_eq_zero, rk_product h]; simp

theorem product_sheaf (h : Apart F (sheaf Y)) : Sheaves.product F (sheaf Y) = F.tens (sheaf Y) := by rw [product_comm, sheaf_product h.symm, tens_comm]

theorem sheaf_product_sheaf (h : Indep X Y) (hX : Bdl X) (hY : Bdl Y) : Sheaves.product (sheaf X) (sheaf Y) = sheaf (X.tens Y) := by
  rw [sheaf_product (apart_sheaf h), sheaf_tens hX hY]

@[simp] theorem top_product (G : L.Sheaf κ) : Sheaves.product (⊤ : L.Sheaf ι) G = G.right ι := by simpa using sheaf_product (X := (⊤ : L.Sub ι)) (G := G)
@[simp] theorem product_top (F : L.Sheaf ι) : Sheaves.product F (⊤ : L.Sheaf κ) = F.left κ := by simpa using product_sheaf (Y := (⊤ : L.Sub κ)) (F := F)
@[simp] theorem bot_product (G : L.Sheaf κ) : Sheaves.product (⊥ : L.Sheaf ι) G = ⊥ := by simp [product_eq_bot]
@[simp] theorem product_bot (F : L.Sheaf ι) : Sheaves.product F (⊥ : L.Sheaf κ) = ⊥ := by simp [product_eq_bot]

theorem product_mono_right (h : Apart F G') (l : G ≤ G') : Sheaves.product F G ≤ Sheaves.product F G' := by
  rw [product_comm, product_comm F]; exact reindex_mono (product_mono_left h.symm l)

theorem product_mono (h : Apart F' G) (h' : Apart F' G') (l : F ≤ F') (l' : G ≤ G') : Sheaves.product F G ≤ Sheaves.product F' G' :=
  (product_mono_left h l).trans (product_mono_right h' l')

theorem product_le_left (F : L.Sheaf ι) (G : L.Sheaf κ) : Sheaves.product F G ≤ F.left κ := (product_mono_right .top_right le_top).trans_eq (by simp)
theorem product_le_right (F : L.Sheaf ι) (G : L.Sheaf κ) : Sheaves.product F G ≤ G.right ι := (product_mono_left .top_left le_top).trans_eq (by simp)
theorem product_le_tens (F : L.Sheaf ι) (G : L.Sheaf κ) : Sheaves.product F G ≤ F.tens G := le_inf (product_le_left ..) (product_le_right ..)

theorem product_map (f : Mat κ μ) (h : Apart F G) : Sheaves.product F (G.map f) = (Sheaves.product F G).map (f.right ι) := by
  rw [product_comm, map_product f h.symm, product_comm F G, reindex_eq_map, reindex_eq_map, Lin.Sub.map_map, Lin.Sub.map_map]
  congr 1; apply GaussianFoundations.Mat.ext; intro _ _; simp

theorem map_product_map (f : Mat ι μ) (g : Mat κ ν) (h : Apart F G) : Sheaves.product (F.map f) (G.map g) = (Sheaves.product F G).map (f.tens g) := by
  rw [map_product f (by (first | (with_reducible assumption) | (apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_left]) | (apply Sheaf.Apart.symm <;> apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> apply Sheaf.Apart.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_right]) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [Sheaf.Lies.apart_compl, Sheaf.Lies.apart, Sheaf.lies_sheaf, disjoint_compl_left])))))))), product_map g h, Lin.Sub.map_map, Mat.tens]

private theorem exact (h : Apart F G) (h' : Apart F' G) : Sheaves.product (F ⊓ F') G = Sheaves.product F G ⊓ Sheaves.product F' G ∧ Sheaves.product (F ⊔ F') G = Sheaves.product F G ⊔ Sheaves.product F' G := by
  have s : Sheaves.product (F ⊔ F') G = Sheaves.product F G ⊔ Sheaves.product F' G := by
    refine le_antisymm ?_ (sup_le (product_mono_left (by (first | (with_reducible assumption) | (apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_left]) | (apply Sheaf.Apart.symm <;> apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> apply Sheaf.Apart.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_right]) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [Sheaf.Lies.apart_compl, Sheaf.Lies.apart, Sheaf.lies_sheaf, disjoint_compl_left])))))))) le_sup_left) (product_mono_left (by (first | (with_reducible assumption) | (apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_left]) | (apply Sheaf.Apart.symm <;> apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> apply Sheaf.Apart.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_right]) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [Sheaf.Lies.apart_compl, Sheaf.Lies.apart, Sheaf.lies_sheaf, disjoint_compl_left])))))))) le_sup_right))
    have a : Apart (F.prod F') G := by (first | (with_reducible assumption) | (apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_left]) | (apply Sheaf.Apart.symm <;> apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> apply Sheaf.Apart.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_right]) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [Sheaf.Lies.apart_compl, Sheaf.Lies.apart, Sheaf.lies_sheaf, disjoint_compl_left])))))))
    have e := map_product .fst a
    have e' := map_product .snd a
    rw [map_fst_prod] at e; rw [map_snd_prod] at e'
    rw [Lin.Sub.sup_eq_map F, map_product _ a, e, e']
    rintro _ ⟨x, m, rfl⟩
    exact mem_sup.2 ⟨_, ⟨x, m, rfl⟩, _, ⟨x, m, rfl⟩, by ext; simp⟩
  refine ⟨eq_of_le (le_inf (product_mono_left h inf_le_left) (product_mono_left h' inf_le_right)) ?_ ?_, s⟩
  · simp [sat_product, h, h', h.inf_left h', ← tens_inf]
  have := height_sup_add_inf (Sheaves.product F G) (Sheaves.product F' G)
  rw [← s, height_product h, height_product h', height_product (h.sup_left h'), Hom.map_sup] at this
  rw [height_product (h.inf_left h'), Hom.map_inf]
  linear_combination rk (sat G) * height_sup_add_inf F F' + height G * rk_sup_add_inf (sat F) (sat F') - this

theorem inf_product (h : Apart F G) (h' : Apart F' G) : Sheaves.product (F ⊓ F') G = Sheaves.product F G ⊓ Sheaves.product F' G := (exact h h').1
theorem sup_product (h : Apart F G) (h' : Apart F' G) : Sheaves.product (F ⊔ F') G = Sheaves.product F G ⊔ Sheaves.product F' G := (exact h h').2
theorem product_inf (h : Apart F G) (h' : Apart F G') : Sheaves.product F (G ⊓ G') = Sheaves.product F G ⊓ Sheaves.product F G' := by
  rw [product_comm, inf_product h.symm h'.symm, reindex_inf, reindex_product, reindex_product]
theorem product_sup (h : Apart F G) (h' : Apart F G') : Sheaves.product F (G ⊔ G') = Sheaves.product F G ⊔ Sheaves.product F G' := by
  rw [product_comm, sup_product h.symm h'.symm, reindex_sup, reindex_product, reindex_product]

theorem finsetSup_product {s : Finset β} {F : β → L.Sheaf ι} (h : ∀ a ∈ s, Apart (F a) G) : Sheaves.product (s.sup F) G = s.sup fun a => Sheaves.product (F a) G := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.forall_mem_cons] at h; rw [Finset.sup_cons, Finset.sup_cons, sup_product h.1 ((ApartFrom G).finsetSup h.2), ih h.2]

theorem product_finsetSup {s : Finset β} {G : β → L.Sheaf κ} (h : ∀ a ∈ s, Apart F (G a)) : Sheaves.product F (s.sup G) = s.sup fun a => Sheaves.product F (G a) := by
  rw [product_comm, finsetSup_product fun a m => (h a m).symm, reindex_eq_map, map_finsetSup]
  simp only [← reindex_eq_map, reindex_product]

theorem inf_sheaf_product (h : Apart F G) (h' : Apart (sheaf X) G) : Sheaves.product (F ⊓ sheaf X) G = Sheaves.product F G ⊓ (sheaf X).left κ := by
  have := product_le_right F G
  rw [inf_product h h', sheaf_product h', tens]; order

theorem product_inf_sheaf (h : Apart F G) (h' : Apart F (sheaf Y)) : Sheaves.product F (G ⊓ sheaf Y) = Sheaves.product F G ⊓ (sheaf Y).right ι := by
  have := product_le_left F G
  rw [product_inf h h', product_sheaf h', tens]; order

theorem comap_product (f : Mat μ ι) (h : Apart F G) : Sheaves.product (F.comap f) G = (Sheaves.product F G).comap (f.left κ) ⊓ G.right μ := by
  have k : Sheaves.product (ker f) G = G.right μ ⊓ ker (f.left κ) := by
    simpa [left_comap] using inf_sheaf_product (F := ⊤) (G := G) (X := ker f) .top_left (by rw [sheaf_ker]; (first | (with_reducible assumption) | (apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_left]) | (apply Sheaf.Apart.symm <;> apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> apply Sheaf.Apart.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_right]) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [Sheaf.Lies.apart_compl, Sheaf.Lies.apart, Sheaf.lies_sheaf, disjoint_compl_left]))))))))
  have m := map_product f (F := F.comap f) (G := G) (by (first | (with_reducible assumption) | (apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_left]) | (apply Sheaf.Apart.symm <;> apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> apply Sheaf.Apart.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_right]) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [Sheaf.Lies.apart_compl, Sheaf.Lies.apart, Sheaf.lies_sheaf, disjoint_compl_left]))))))))
  rw [map_comap_eq, inf_product (by (first | (with_reducible assumption) | (apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_left]) | (apply Sheaf.Apart.symm <;> apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> apply Sheaf.Apart.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_right]) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [Sheaf.Lies.apart_compl, Sheaf.Lies.apart, Sheaf.lies_sheaf, disjoint_compl_left])))))))) h, map_product f .top_left, top_product] at m
  refine le_antisymm (le_inf (map_le_iff.1 (m ▸ inf_le_right)) (product_le_right ..)) fun x hx => ?_
  obtain ⟨y, hy, e⟩ := m.le ⟨⟨x, hx.2, rfl⟩, hx.1⟩
  have : x - y ∈ Sheaves.product (ker f) G := k.ge (mem_inf.2 ⟨sub_mem hx.2 (product_le_right _ _ hy), by rw [mem_comap, map_sub, e, sub_self]; rfl⟩)
  simpa using add_mem (product_mono_left (F' := F.comap f) (by (first | (with_reducible assumption) | (apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_left]) | (apply Sheaf.Apart.symm <;> apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> apply Sheaf.Apart.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_right]) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [Sheaf.Lies.apart_compl, Sheaf.Lies.apart, Sheaf.lies_sheaf, disjoint_compl_left])))))))) (comap_mono f bot_le) this) hy

theorem product_comap (f : Mat μ κ) (h : Apart F G) : Sheaves.product F (G.comap f) = (Sheaves.product F G).comap (f.right ι) ⊓ F.left μ := by
  rw [product_comm, comap_product f h.symm, product_comm F G]; apply GaussianFoundations.Lin.Sub.ext; intro; simp

theorem len_product_left (h : Apart F G) (h' : Apart F' G) (s : sat F ≤ sat F') : len (Sheaves.product F G) (Sheaves.product F' G) = rk (sat G) * len F F' := by
  rw [len, len, ← sup_product h h', height_product h', height_product (h.sup_left h'), Hom.map_sup, sup_eq_right.2 s]; ring

theorem len_product_right (h : Apart F G) (h' : Apart F G') (s : sat G ≤ sat G') : len (Sheaves.product F G) (Sheaves.product F G') = rk (sat F) * len G G' := by
  rw [product_comm, product_comm F, len_reindex, len_product_left h.symm h'.symm s]

theorem product_le_iff_left (h : Apart F G) (h' : Apart F' G) (n : G ≠ ⊥) : Sheaves.product F G ≤ Sheaves.product F' G ↔ F ≤ F' := by
  rw [le_iff_len, le_iff_len (F := F), sat_product h, sat_product h', tens_le_iff_left h.indep h'.indep (by simpa)]
  exact and_congr_right fun s => by simp [len_product_left h h' s, n]

theorem product_le_iff_right (h : Apart F G) (h' : Apart F G') (n : F ≠ ⊥) : Sheaves.product F G ≤ Sheaves.product F G' ↔ G ≤ G' := by
  rw [product_comm, product_comm F, reindex_le_reindex, product_le_iff_left h.symm h'.symm n]

theorem product_inf_product (h : Apart F G) (h' : Apart F' G) (k : Apart F (sheaf Y)) (k' : Apart F' (sheaf Y)) (l : F' ≤ F) :
    Sheaves.product F' G ⊓ Sheaves.product F (G ⊓ sheaf Y) = Sheaves.product F' (G ⊓ sheaf Y) := by
  rw [product_inf_sheaf h k, product_inf_sheaf h' k', ← inf_assoc, inf_eq_left.2 (product_mono_left h l)]

theorem height_product_sup (h : Apart F G) (h' : Apart F' G) (k : Apart F (sheaf Y)) (k' : Apart F' (sheaf Y)) (l : F' ≤ F) :
    height (Sheaves.product F' G ⊔ Sheaves.product F (G ⊓ sheaf Y)) = height (Sheaves.product F' G) + height (Sheaves.product F (G ⊓ sheaf Y)) - height (Sheaves.product F' (G ⊓ sheaf Y)) := by
  rw [← height_sup_add_inf, product_inf_product h h' k k' l, add_sub_cancel_right]

theorem inf_product_sup (h : Apart F G) (h' : Apart F' G) (k : Apart F (sheaf Y)) (k' : Apart F' (sheaf Y)) :
    Sheaves.product (F ⊓ F') G ⊔ (G ⊓ sheaf Y).right ι = (Sheaves.product F G ⊔ (G ⊓ sheaf Y).right ι) ⊓ (Sheaves.product F' G ⊔ (G ⊓ sheaf Y).right ι) := by
  have e {F : L.Sheaf ι} (h : Apart F G) (k : Apart F (sheaf Y)) := by
    simpa only [top_product, height_product h, height_product (h.inf_right k)] using height_product_sup .top_left h .top_left k le_top
  refine eq_of_le (by rw [inf_product h h']; order) ?_ ?_
  · simpa [sat_product, h, h', h.inf_left h', sup_comm] using
      (layer_tens_inf h.indep (h.inf_right k).indep h'.indep (h'.inf_right k').indep (sat.mono inf_le_left)).ge
  have := height_sup_add_inf (Sheaves.product F G ⊔ (G ⊓ sheaf Y).right ι) (Sheaves.product F' G ⊔ (G ⊓ sheaf Y).right ι)
  rw [← sup_sup_distrib_right, ← sup_product h h', e h k, e h' k', e (h.sup_left h') (k.sup_left k'), Hom.map_sup] at this
  rw [e (h.inf_left h') (k.inf_left k'), Hom.map_inf sat F]
  linear_combination (rk (sat G) - rk (sat (G ⊓ sheaf Y))) * height_sup_add_inf F F' +
    (height G - height (G ⊓ sheaf Y)) * rk_sup_add_inf (sat F) (sat F') - this

theorem product_inf_sup (h : Apart F G) (h' : Apart F' G) (k : Apart F (sheaf Y)) (k' : Apart F' (sheaf Y)) :
    Sheaves.product F G ⊓ (Sheaves.product F' G ⊔ (G ⊓ sheaf Y).right ι) = Sheaves.product (F ⊓ F') G ⊔ Sheaves.product F (G ⊓ sheaf Y) := by
  rw [← product_inf_product .top_left h .top_left k le_top, top_product, inf_comm _ (right ..),
    ← sup_inf_assoc_of_le _ (product_mono_left h inf_le_left), inf_product_sup h h' k k']; order

theorem sheaf_left_sup_right (h : Indep X Y) (hX : Bdl X) (hY : Bdl Y) :
    sheaf (X.left κ ⊔ Y.right ι) = (sheaf X).left κ ⊔ (sheaf Y).right ι := by
  obtain ⟨S, oX, oY⟩ := h
  have := (World.slopes_tens (fun _ => 0) (fun _ => 0) oX (On S).top oY (On Sᶜ).top hX Bdl.top hY Bdl.top le_top le_top).1
  simp only [add_zero, deg, Degrees.vol_zero, tens_top, top_tens] at this
  have l := Bdl.left (κ := κ) hX
  have r := Bdl.right (κ := ι) hY
  rw [← sheaf_left hX, ← sheaf_right hY, ← (sheaf_sat_eq_iff (F := sheaf (X.left κ) ⊔ sheaf (Y.right ι))).2]
  · simp [l, r]
  · rw [height_sheaf_sup l r, Hom.map_sup, sat_sheaf l, sat_sheaf r, ← tens]; linarith

theorem product_inf_sheaf_sup (h : Apart F G) (hF : Apart F (sheaf Y)) (hG : Apart (sheaf X) G) (i : Indep X Y) (hX : Bdl X) (hY : Bdl Y) :
    Sheaves.product F G ⊓ sheaf (X.left κ ⊔ Y.right ι) = Sheaves.product (F ⊓ sheaf X) G ⊔ Sheaves.product F (G ⊓ sheaf Y) := by
  have := congrArg (reindex (.prodComm κ ι)) (product_inf_sup (F := G) (F' := sheaf Y) (G := ⊤) (Y := X) .top_right .top_right hG.symm
    (apart_sheaf i.symm))
  simp only [← top_product, reindex_inf, reindex_sup, reindex_product, top_inf_eq] at this
  simp only [top_product, product_top] at this
  rw [← product_inf_sup h hG hF (apart_sheaf i), sup_comm (Sheaves.product _ _), ← this, ← inf_assoc, inf_eq_left.2 (product_le_right F G),
    sheaf_left_sup_right i hX hY, sup_comm]

theorem images_product {P : Class L} (hP : ∀ {ι : Type} [Finite ι] g (X : L.Sub ι), P X → P (perm g X)) (hF : images P F) (hG : images P G) :
    images P (Sheaves.product F G) := by
  by_cases a : Apart F G
  swap; simp [product_of_not_apart a]
  obtain ⟨_, _, X, f, h, b, rfl⟩ := hF
  obtain ⟨_, _, Y, f', h', b', rfl⟩ := hG
  obtain ⟨g, g', e, e', i⟩ := a.exists_indep X Y
  rw [← e, ← e', Hom.map_map, Hom.map_map, move_sheaf, move_sheaf, map_product_map _ _ (apart_sheaf i), sheaf_product (apart_sheaf i)]
  exact (images P).map ((images P).tens (images_sheaf (hP g X h)) (images_sheaf (hP g' Y h')))

end GaussianFoundations.Sheaf
end
end

-- Sheaves/MonoidAction.lean
section
noncomputable section
namespace GaussianFoundations.Sheaf
open Lin.Sub
variable {L : Lin} [World L] [Sheaves L] {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {β : Type*} {S : Set Site} {s : Finset β}
  {I I' J J' : L.Sheaf Unit} {F F' : L.Sheaf ι} {G : L.Sheaf κ} {X : L.Sub ι} {Q : L.Sub Unit} {V V' : L.Div}

theorem smul_def (I : L.Sheaf Unit) (F : L.Sheaf ι) : I • F = (Sheaves.product I F).reindex (.punitProd ι) := rfl
theorem mul_def (I J : L.Sheaf Unit) : I * J = I • J := rfl
theorem one_def : (1 : L.Sheaf Unit) = ⊤ := rfl

theorem smul_eq_reindex (I : L.Sheaf Unit) (F : L.Sheaf ι) : I • F = (Sheaves.product F I).reindex (.prodPUnit ι) := by
  rw [smul_def, product_comm, reindex_reindex]; rfl

@[simp] theorem apart_reindex (e : ι ≃ α) : Apart (F.reindex e) G ↔ Apart F G :=
  ⟨fun h => by simpa using Apart.of_mem ((ApartFrom G).reindex (e := e.symm) h), (ApartFrom G).reindex⟩

theorem reindex_product_left (e : ι ≃ α) (F : L.Sheaf ι) (G : L.Sheaf κ) : Sheaves.product (F.reindex e) G = (Sheaves.product F G).reindex (e.prodCongr (.refl κ)) := by
  by_cases h : Apart F G
  · rw [reindex_eq_map, reindex_eq_map, map_product _ h]; congr 1; apply GaussianFoundations.Mat.ext; rintro _ ⟨_, _⟩; simp
  · simp [product_of_not_apart, h]

theorem reindex_product_right (e : κ ≃ α) (F : L.Sheaf ι) (G : L.Sheaf κ) : Sheaves.product F (G.reindex e) = (Sheaves.product F G).reindex ((Equiv.refl ι).prodCongr e) := by
  rw [product_comm, reindex_product_left, product_comm F G, reindex_reindex, reindex_reindex]; rfl

theorem smul_product (I : L.Sheaf Unit) (F : L.Sheaf ι) (G : L.Sheaf κ) : Sheaves.product (I • F) G = I • (Sheaves.product F G) := by
  rw [smul_def, smul_def, reindex_product_left, product_assoc, reindex_reindex]; rfl

theorem smul_reindex (I : L.Sheaf Unit) (F : L.Sheaf ι) (e : ι ≃ κ) : I • F.reindex e = (I • F).reindex e := by
  rw [smul_def, smul_def, reindex_product_right, reindex_reindex, reindex_reindex]; rfl

theorem product_smul (I : L.Sheaf Unit) (F : L.Sheaf ι) (G : L.Sheaf κ) : Sheaves.product F (I • G) = I • (Sheaves.product F G) := by
  rw [product_comm, smul_product, ← smul_reindex, reindex_product]

@[simp] theorem top_smul (F : L.Sheaf ι) : (⊤ : L.Sheaf Unit) • F = F := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [smul_def]
@[simp] theorem smul_top (I : L.Sheaf Unit) : I • (⊤ : L.Sheaf ι) = I.pow ι := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [smul_def]
@[simp] theorem bot_smul (F : L.Sheaf ι) : (⊥ : L.Sheaf Unit) • F = ⊥ := by simp [smul_def]
@[simp] theorem smul_bot (I : L.Sheaf Unit) : I • (⊥ : L.Sheaf ι) = ⊥ := by simp [smul_def]

private theorem assoc (I J : L.Sheaf Unit) (F : L.Sheaf ι) : (I * J) • F = I • J • F := by
  rw [smul_def, mul_def, smul_product, ← smul_reindex, ← smul_def]

instance : CommMonoid (L.Sheaf Unit) where
  mul_assoc := assoc
  one_mul := top_smul
  mul_one I := (smul_top I).trans (pow_unit I)
  mul_comm := smul_eq_reindex

instance : MulAction (L.Sheaf Unit) (L.Sheaf ι) where
  one_smul := top_smul
  mul_smul := assoc

@[simp] theorem move_smul (g) (I : L.Sheaf Unit) (F : L.Sheaf ι) : move g (I • F) = move g I • move g F := by simp [smul_def]
theorem Lies.smul (h : Lies S I) (h' : Lies S F) : Lies S (I • F) := (Lies S).reindex (Lies.product h h')
theorem Apart.smul_left (h : Apart I G) (h' : Apart F G) : Apart (I • F) G := (ApartFrom G).reindex (h.product_left h')
theorem Apart.smul_right (h : Apart G I) (h' : Apart G F) : Apart G (I • F) := (h.symm.smul_left h'.symm).symm

theorem images_smul {P : Class L} (hP : ∀ {ι : Type} [Finite ι] g (X : L.Sub ι), P X → P (perm g X)) (hI : images P I) (hF : images P F) :
    images P (I • F) := (images P).reindex (images_product hP hI hF)

theorem smul_of_not_apart (h : ¬Apart I F) : I • F = ⊥ := by simp [smul_def, product_of_not_apart h]
theorem sat_smul (h : Apart I F) : sat (I • F) = sat F ⊓ (sat I).pow ι := by simp [smul_eq_reindex, sat_product h.symm, tens_unit]
theorem rk_smul (h : Apart I F) : rk (sat (I • F)) = rk (sat I) * rk (sat F) := by simp [smul_def, rk_product h]
theorem height_smul (h : Apart I F) : height (I • F) = rk (sat F) * height I + rk (sat I) * height F := by simp [smul_def, height_product h]

theorem smul_le_smul_left (h : Apart I' F) (l : I ≤ I') : I • F ≤ I' • F := reindex_mono (product_mono_left h l)
theorem smul_le_smul_right (h : Apart I F') (l : F ≤ F') : I • F ≤ I • F' := reindex_mono (product_mono_right h l)
theorem smul_le_self (I : L.Sheaf Unit) (F : L.Sheaf ι) : I • F ≤ F := (smul_le_smul_left .top_left le_top).trans_eq (by simp)
theorem smul_le_pow (I : L.Sheaf Unit) (F : L.Sheaf ι) : I • F ≤ I.pow ι := (smul_le_smul_right .top_right le_top).trans_eq (by simp)

theorem sheaf_smul (h : Apart (sheaf Q) F) : sheaf Q • F = F ⊓ (sheaf Q).pow ι := by rw [smul_eq_reindex, product_sheaf h.symm, tens_unit]
theorem smul_sheaf (h : Apart I (sheaf X)) : I • sheaf X = sheaf X ⊓ I.pow ι := by rw [smul_eq_reindex, sheaf_product h.symm, tens_unit]

theorem Apart.inf_smul (h : Apart I F) (h' : Apart I' F) : (I ⊓ I') • F = I • F ⊓ I' • F := by simp only [smul_def, inf_product h h', reindex_inf]
theorem Apart.sup_smul (h : Apart I F) (h' : Apart I' F) : (I ⊔ I') • F = I • F ⊔ I' • F := by simp only [smul_def, sup_product h h', reindex_sup]
theorem Apart.smul_inf (h : Apart I F) (h' : Apart I F') : I • (F ⊓ F') = I • F ⊓ I • F' := by simp only [smul_def, product_inf h h', reindex_inf]
theorem Apart.smul_sup (h : Apart I F) (h' : Apart I F') : I • (F ⊔ F') = I • F ⊔ I • F' := by simp only [smul_def, product_sup h h', reindex_sup]

theorem finsetSup_smul {I : β → L.Sheaf Unit} (h : ∀ a ∈ s, Apart (I a) F) : s.sup I • F = s.sup fun a => I a • F := by
  simp only [smul_def, finsetSup_product h, reindex_eq_map, map_finsetSup]
theorem smul_finsetSup {F : β → L.Sheaf ι} (h : ∀ a ∈ s, Apart I (F a)) : I • s.sup F = s.sup fun a => I • F a := by
  simp only [smul_def, product_finsetSup h, reindex_eq_map, map_finsetSup]

theorem smul_map (f : Mat ι κ) (h : Apart I F) : I • F.map f = (I • F).map f := by
  simp only [smul_def, product_map f h, reindex_eq_map, Lin.Sub.map_map]; congr 1; apply GaussianFoundations.Mat.ext; intro _ _; simp

theorem smul_comap (f : Mat κ ι) (h : Apart I F) : I • F.comap f = (I • F).comap f ⊓ I.pow κ := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [smul_def, product_comap f h]

theorem smul_inf_sheaf (h : Apart I F) (h' : Apart I (sheaf X)) : I • (F ⊓ sheaf X) = I • F ⊓ sheaf X := by
  have := smul_le_pow I F
  rw [h.smul_inf h', smul_sheaf h']; order

theorem smul_prod (h : Apart I F) (h' : Apart I G) : I • F.prod G = (I • F).prod (I • G) := by
  rw [prod_eq_sup, Apart.smul_sup (by (first | (with_reducible assumption) | (apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_left]) | (apply Sheaf.Apart.symm <;> apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> apply Sheaf.Apart.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_right]) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [Sheaf.Lies.apart_compl, Sheaf.Lies.apart, Sheaf.lies_sheaf, disjoint_compl_left])))))))) (by (first | (with_reducible assumption) | (apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_left]) | (apply Sheaf.Apart.symm <;> apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> apply Sheaf.Apart.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_right]) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [Sheaf.Lies.apart_compl, Sheaf.Lies.apart, Sheaf.lies_sheaf, disjoint_compl_left])))))))), smul_map _ h, smul_map _ h', prod_eq_sup]

theorem smul_finsetInf {F : β → L.Sheaf ι} (h : ∀ a ∈ s, Apart I (F a)) : I • s.inf F = (s.inf fun a => I • F a) ⊓ I.pow ι := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.inf_cons, Finset.inf_cons, h.1.smul_inf (Apart.symm ((ApartFrom I).finsetInf fun a m => (h.2 a m).symm)), ih h.2, inf_assoc]

theorem smul_pi {F : α → L.Sheaf ι} (h : ∀ a, Apart I (F a)) : I • pi F = pi fun a => I • F a := by
  rw [pi, inter, smul_finsetInf fun a _ => by (first | (with_reducible assumption) | (apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_left]) | (apply Sheaf.Apart.symm <;> apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> apply Sheaf.Apart.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_right]) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [Sheaf.Lies.apart_compl, Sheaf.Lies.apart, Sheaf.lies_sheaf, disjoint_compl_left])))))))]
  apply GaussianFoundations.Lin.Sub.ext; intro x; simp only [smul_comap _ (h _), mem_inf, mem_finsetInf, Finset.mem_univ, true_implies, mem_comap, Mat.pull_app, mem_pow, mem_pi]
  exact ⟨fun m a => (m.1 a).1, fun m => ⟨fun a => ⟨m a, fun p => mem_pow.1 (smul_le_pow _ _ (m p.1)) p.2⟩, fun p => mem_pow.1 (smul_le_pow _ _ (m p.1)) p.2⟩⟩

theorem smul_box {J : ι → L.Sheaf Unit} (h : ∀ i, Apart I (J i)) : I • box J = box fun i => I * J i := by
  rw [box_eq_pi, box_eq_pi, smul_reindex, smul_pi h]; rfl

theorem smul_left (I : L.Sheaf Unit) (F : L.Sheaf ι) : I • F.left κ = (I • F).left κ := by rw [← product_top, ← smul_product, product_top]
theorem smul_right (I : L.Sheaf Unit) (F : L.Sheaf ι) : I • F.right κ = (I • F).right κ := by rw [← top_product, ← product_smul, top_product]
theorem smul_pow_eq (I J : L.Sheaf Unit) : I • J.pow ι = (I * J).pow ι := by rw [← smul_top, ← mul_smul, smul_top]

theorem len_smul_left (h : Apart I F) (h' : Apart I' F) (s : sat I ≤ sat I') : len (I • F) (I' • F) = rk (sat F) * len I I' :=
  (len_reindex ..).trans (len_product_left h h' s)
theorem len_smul_right (h : Apart I F) (h' : Apart I F') (s : sat F ≤ sat F') : len (I • F) (I • F') = rk (sat I) * len F F' :=
  (len_reindex ..).trans (len_product_right h h' s)
theorem smul_le_iff_left (h : Apart I F) (h' : Apart I' F) (n : F ≠ ⊥) : I • F ≤ I' • F ↔ I ≤ I' :=
  reindex_le_reindex.trans (product_le_iff_left h h' n)
theorem smul_le_iff_right (h : Apart I F) (h' : Apart I F') (n : I ≠ ⊥) : I • F ≤ I • F' ↔ F ≤ F' :=
  reindex_le_reindex.trans (product_le_iff_right h h' n)

@[simp] theorem top_mul (I : L.Sheaf Unit) : ⊤ * I = I := one_mul I
@[simp] theorem mul_top (I : L.Sheaf Unit) : I * ⊤ = I := mul_one I
@[simp] theorem bot_mul (I : L.Sheaf Unit) : ⊥ * I = ⊥ := bot_smul I
@[simp] theorem mul_bot (I : L.Sheaf Unit) : I * ⊥ = ⊥ := smul_bot I
@[simp] theorem move_mul_eq (g) (I J : L.Sheaf Unit) : move g (I * J) = move g I * move g J := move_smul ..
theorem Lies.mul (h : Lies S I) (h' : Lies S J) : Lies S (I * J) := Lies.smul h h'
theorem Apart.mul_left (h : Apart I G) (h' : Apart J G) : Apart (I * J) G := h.smul_left h'
theorem Apart.mul_right (h : Apart G I) (h' : Apart G J) : Apart G (I * J) := h.smul_right h'
theorem sat_mul (h : Apart I J) : sat (I * J) = sat I ⊓ sat J := by rw [mul_def, sat_smul h, pow_unit, inf_comm]
theorem rk_mul (h : Apart I J) : rk (sat (I * J)) = rk (sat I) * rk (sat J) := rk_smul h
theorem height_mul (h : Apart I J) : height (I * J) = rk (sat J) * height I + rk (sat I) * height J := height_smul h
theorem mul_le_inf (I J : L.Sheaf Unit) : I * J ≤ I ⊓ J := le_inf ((smul_le_pow I J).trans_eq (pow_unit I)) (smul_le_self I J)
theorem mul_sheaf (h : Apart I (sheaf Q)) : I * sheaf Q = I ⊓ sheaf Q := by rw [mul_def, smul_sheaf h, pow_unit, inf_comm]
theorem sheaf_mul (h : Apart (sheaf Q) I) : sheaf Q * I = sheaf Q ⊓ I := by rw [mul_comm, mul_sheaf h.symm, inf_comm]
theorem Apart.mul_le_mul_left (h : Apart I' J) (l : I ≤ I') : I * J ≤ I' * J := smul_le_smul_left h l
theorem Apart.mul_le_mul_right (h : Apart I J') (l : J ≤ J') : I * J ≤ I * J' := smul_le_smul_right h l
theorem Apart.inf_mul (h : Apart I J) (h' : Apart I' J) : (I ⊓ I') * J = I * J ⊓ I' * J := h.inf_smul h'
theorem Apart.sup_mul (h : Apart I J) (h' : Apart I' J) : (I ⊔ I') * J = I * J ⊔ I' * J := h.sup_smul h'
theorem Apart.mul_inf (h : Apart I J) (h' : Apart I J') : I * (J ⊓ J') = I * J ⊓ I * J' := h.smul_inf h'
theorem Apart.mul_sup (h : Apart I J) (h' : Apart I J') : I * (J ⊔ J') = I * J ⊔ I * J' := h.smul_sup h'
theorem len_mul_left (h : Apart I J) (h' : Apart I' J) (s : sat I ≤ sat I') : len (I * J) (I' * J) = rk (sat J) * len I I' := len_smul_left h h' s
theorem len_mul_right (h : Apart I J) (h' : Apart I J') (s : sat J ≤ sat J') : len (I * J) (I * J') = rk (sat I) * len J J' := len_smul_right h h' s

section
variable {I : β → L.Sheaf Unit}

@[simp] theorem move_prod (g) (s : Finset β) (I : β → L.Sheaf Unit) : move g (∏ a ∈ s, I a) = ∏ a ∈ s, move g (I a) := by
  induction s using Finset.cons_induction <;> simp [one_def, *]

theorem Lies.prod (h : ∀ a ∈ s, Lies S (I a)) : Lies S (∏ a ∈ s, I a) := Finset.prod_induction I (Lies S ·) (fun _ _ => Lies.mul) (Lies S).top h
theorem Apart.prod_left (h : ∀ a ∈ s, Apart (I a) G) : Apart (∏ a ∈ s, I a) G :=
  Finset.prod_induction I (Apart · G) (fun _ _ => .mul_left) .top_left h
theorem Apart.prod_right (h : ∀ a ∈ s, Apart G (I a)) : Apart G (∏ a ∈ s, I a) := (prod_left fun a m => (h a m).symm).symm

theorem prod_le_inf (s : Finset β) (I : β → L.Sheaf Unit) : ∏ a ∈ s, I a ≤ s.inf I := by
  classical
  exact Finset.le_inf fun a m => Finset.mul_prod_erase s I m ▸ (mul_le_inf ..).trans inf_le_left

theorem prod_anti {t : Finset β} (h : s ⊆ t) : ∏ a ∈ t, I a ≤ ∏ a ∈ s, I a := by
  classical
  exact Finset.prod_sdiff (f := I) h ▸ (mul_le_inf ..).trans inf_le_right

private theorem many [DecidableEq β] (h : (s : Set β).Pairwise fun a b => Apart (I a) (I b)) :
    sat (∏ a ∈ s, I a) = s.inf (fun a => sat (I a)) ∧ rk (sat (∏ a ∈ s, I a)) = ∏ a ∈ s, rk (sat (I a)) ∧
      height (∏ a ∈ s, I a) = ∑ a ∈ s, (∏ b ∈ s.erase a, rk (sat (I b))) * height (I a) := by
  induction s using Finset.induction with
  | empty => simp [one_def]
  | insert a s n ih =>
    obtain ⟨e, r, d⟩ := ih (h.mono (by simp))
    have k : Apart (I a) (∏ a ∈ s, I a) := .prod_right fun b m => h (by simp) (by simp [m]) (by grind)
    rw [Finset.prod_insert n, rk_mul k, sat_mul k, height_mul k, r, e, d, Finset.sum_insert n, Finset.erase_insert n, Finset.mul_sum]
    refine ⟨by simp, by simp [n], congrArg _ (Finset.sum_congr rfl fun b m => ?_)⟩
    rw [Finset.erase_insert_of_ne (by grind), Finset.prod_insert (by simp [n]), mul_assoc]

variable (h : (s : Set β).Pairwise fun a b => Apart (I a) (I b))
include h

theorem sat_finsetProd : sat (∏ a ∈ s, I a) = s.inf fun a => sat (I a) := by classical exact (many h).1
theorem rk_finsetProd : rk (sat (∏ a ∈ s, I a)) = ∏ a ∈ s, rk (sat (I a)) := by classical exact (many h).2.1
theorem height_finsetProd [DecidableEq β] : height (∏ a ∈ s, I a) = ∑ a ∈ s, (∏ b ∈ s.erase a, rk (sat (I b))) * height (I a) := (many h).2.2

end

theorem ideal_add (h : 0 ≤ V) (h' : 0 ≤ V') : ideal (V + V') = ideal V * ideal V' := by
  rw [mul_def, smul_def, ideal_product h h', pow_reindex, pow_unit]

theorem ideal_smul_ideals {U : ι → L.Div} (h : 0 ≤ V) (h' : ∀ i, 0 ≤ U i) : ideal V • ideals U = ideals fun i => V + U i := by
  simp [ideals, smul_box, ideal_add h (h' _)]

@[simp] theorem sat_ideal_smul (V : L.Div) (F : L.Sheaf ι) : sat (ideal V • F) = sat F := by simp [sat_smul]
theorem height_ideal_smul (h : 0 ≤ V) (F : L.Sheaf ι) : height (ideal V • F) = rk (sat F) * ddeg V + height F := by
  simp [height_smul, height_ideal h]

end GaussianFoundations.Sheaf
end
end

-- Sheaves/Reduction/Length.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub Filter Topology

theorem Reduction.le_chord {g : ℝ → ℝ} (m : Monotone g) (h : ∀ x y δ, x ≤ y → 0 ≤ δ → g (x + δ) - g x ≤ g (y + δ) - g y) {s : ℝ}
    (h0 : 0 ≤ s) (h1 : s ≤ 1) : g s - g 0 ≤ s * (g 1 - g 0) := by
  have step {δ : ℝ} (p : 0 ≤ δ) (n k : ℕ) (l : k ≤ n) : g (k * δ) - g 0 ≤ k * (g (n * δ + δ) - g (n * δ)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := h (k * δ) (n * δ) δ (by gcongr; omega) p
      push_cast; rw [add_one_mul _ δ]; linarith [ih (by omega)]
  have chord {δ : ℝ} (p : 0 ≤ δ) (n k : ℕ) (l : k ≤ n) : n * (g (k * δ) - g 0) ≤ k * (g (n * δ) - g 0) := by
    induction n, l using Nat.le_induction with
    | base => rfl
    | succ n l ih => push_cast; rw [add_one_mul _ δ]; linarith [step p n k l]
  refine ge_of_tendsto (((tendsto_nat_ceil_mul_div_atTop h0).comp tendsto_natCast_atTop_atTop).mul_const _) ?_
  filter_upwards [eventually_gt_atTop 0] with n p
  have p : (0 : ℝ) < n := mod_cast p
  have := chord (inv_nonneg.2 p.le) n ⌈s * n⌉₊ (Nat.ceil_le.2 (mul_le_of_le_one_left p.le h1))
  rw [mul_inv_cancel₀ p.ne'] at this
  rw [Function.comp_apply, div_mul_eq_mul_div, le_div_iff₀' p]
  refine le_trans ?_ this
  gcongr; exact m ((le_mul_inv_iff₀ p).2 (Nat.le_ceil _))

variable {L : Lin} [Ranked L] [Degrees L] {ι κ : Type} {β : Type*} [Finite ι] [Finite κ] {U V V' : L.Div}

theorem Reduction.inf_sum_eq_zero {s : Finset β} {V : β → L.Div} (p : 0 ≤ U) (h : ∀ a ∈ s, U ⊓ V a = 0) : U ⊓ ∑ a ∈ s, V a = 0 := by
  refine Finset.sum_induction V (U ⊓ · = 0) (fun A B a b => ?_) (inf_eq_right.2 p) h
  ext p
  have a := congrArg (·.1 p) a
  have b := congrArg (·.1 p) b
  simp at a b ⊢; grind

section
variable (f : Mat ι κ) (X : L.Sub ι)

theorem continuous_lenAt (V : L.Div) : Continuous (lenAt V f) := ((continuous_vol _).comp (continuous_map _)).neg

@[simp] theorem lenAt_zero : lenAt 0 f X = 0 := by simp [lenAt, Sum.elim_lam_const_lam_const]

theorem lenAt_mono (h : V ≤ V') : lenAt V f X ≤ lenAt V' f X := neg_le_neg (vol_mono (by simp [h]) _)
theorem lenAt_nonneg (h : 0 ≤ V) : 0 ≤ lenAt V f X := by simpa using lenAt_mono f X h

theorem lenAt_add_sub_mono (h : V ≤ V') (p : 0 ≤ U) : lenAt (V + U) f X - lenAt V f X ≤ lenAt (V' + U) f X - lenAt V' f X := by
  let D (V : L.Div) : ι ⊕ κ → L.Div := Sum.elim (fun _ => 0) fun _ => -V
  have := vol_sup_add_inf (fun i => D (V' + U) i + (V' - V)) (D V) (X.map (.pair (1 : Mat ι ι) f))
  have h' := sub_nonneg.2 h
  have e : -(V' + U) + (V' - V) = -(V + U) := by abel
  have e' : -V' + (V' - V) = -V := by abel
  have l : -(V + U) ≤ -V := neg_le_neg (le_add_of_nonneg_right p)
  rw [show (fun i => D (V' + U) i + (V' - V)) ⊔ D V = fun i => D V' i + (V' - V) by
      ext1 (_ | _) <;> simp only [D, Pi.sup_apply, Sum.elim_inl, Sum.elim_inr, zero_add, sup_eq_left, sup_eq_right, e, e', h', l],
    show (fun i => D (V' + U) i + (V' - V)) ⊓ D V = D (V + U) by
      ext1 (_ | _) <;> simp only [D, Pi.inf_apply, Sum.elim_inl, Sum.elim_inr, zero_add, inf_eq_left, inf_eq_right, e, h', l],
    vol_add, vol_add] at this
  unfold lenAt; linarith

theorem le_lenAt_add (h : 0 ≤ V) (h' : 0 ≤ V') : lenAt V f X + lenAt V' f X ≤ lenAt (V + V') f X := by
  simpa [le_sub_iff_add_le'] using lenAt_add_sub_mono f X h h'

theorem lenAt_sup_add_inf (V V' : L.Div) : lenAt (V ⊔ V') f X + lenAt (V ⊓ V') f X = lenAt V f X + lenAt V' f X := by
  let D (V : L.Div) : ι ⊕ κ → L.Div := Sum.elim (fun _ => 0) fun _ => -V
  have h := vol_sup_add_inf (D V) (D V') (X.map (.pair (1 : Mat ι ι) f))
  rw [show D V ⊔ D V' = D (V ⊓ V') by ext1 (_ | _) <;> simp [D, neg_inf],
    show D V ⊓ D V' = D (V ⊔ V') by ext1 (_ | _) <;> simp [D, neg_sup]] at h
  have := lenAt_add_sub_mono f X (inf_le_left (a := V) (b := V')) (sub_nonneg.2 (inf_le_right (a := V) (b := V')))
  rw [add_sub_cancel, ← add_sub_assoc, ← inf_add_sup V V', add_sub_cancel_left] at this
  unfold lenAt at *; linarith

theorem lenAt_add (h : V ⊓ V' = 0) : lenAt (V + V') f X = lenAt V f X + lenAt V' f X := by
  rw [← lenAt_sup_add_inf, ← inf_add_sup V V', h]; simp

theorem lenAt_sum {s : Finset β} {V : β → L.Div} (p : ∀ a ∈ s, 0 ≤ V a) (h : (s : Set β).Pairwise fun a b => V a ⊓ V b = 0) :
    lenAt (∑ a ∈ s, V a) f X = ∑ a ∈ s, lenAt (V a) f X := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s n ih =>
    rw [Finset.sum_cons, Finset.sum_cons, lenAt_add, ih (fun b m => p b (by simp [m])) (h.mono (by simp))]
    exact Reduction.inf_sum_eq_zero (p a (by simp)) fun b m => h (by simp) (by simp [m]) (by grind)

theorem lenAt_add_smul_le (U : L.Div) (h : 0 ≤ V) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    lenAt (U + s • V) f X - lenAt U f X ≤ s * (lenAt (U + V) f X - lenAt U f X) := by
  have m {x y : ℝ} (l : x ≤ y) : x • V ≤ y • V := fun p => mul_le_mul_of_nonneg_right l (h p)
  simpa using Reduction.le_chord (g := fun t => lenAt (U + t • V) f X) (fun x y l => lenAt_mono f X (add_le_add le_rfl (m l)))
    (fun x y δ l p => by
      simpa only [add_smul, add_assoc] using lenAt_add_sub_mono f X (add_le_add (le_refl U) (m l)) (zero_smul ℝ V ▸ m p)) h0 h1

theorem lenAt_smul_le (h : 0 ≤ V) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : lenAt (s • V) f X ≤ s * lenAt V f X := by
  simpa using lenAt_add_smul_le f X 0 h h0 h1

omit [Ranked L] [Degrees L] in
theorem Reduction.graph_inf_ker : X.map (.pair (1 : Mat ι ι) f) ⊓ ker .snd = (X ⊓ ker f).prod ⊥ := by
  rw [← map_inf_comap, ← map_inl]; apply GaussianFoundations.Lin.Sub.ext; intro; simp; grind

theorem lenAt_sub_le (p : 0 ≤ V) (h : V ≤ V') : lenAt V' f X - lenAt V f X ≤ (ddeg V' - ddeg V) * rk (X.map f) := by
  have := vol_sub_sub_le (D := Sum.elim (fun _ : ι => 0) fun _ : κ => -V') (D' := Sum.elim (fun _ => 0) fun _ => -V) (U := 0) (V := V' - V)
    (by simp [h]) (by simp [h, neg_add_eq_sub]) (X.map (.pair (1 : Mat ι ι) f)) (X.map (.pair (1 : Mat ι ι) f) ⊓ ker .snd)
  have r := rk_exact .snd (X.map (.pair (1 : Mat ι ι) f))
  rw [show (X.map (.pair (1 : Mat ι ι) f)).map .snd = X.map f by apply GaussianFoundations.Lin.Sub.ext; intro; simp] at r
  rw [excess_of_ge₂ inf_le_left, ← r, add_sub_cancel_left, Reduction.graph_inf_ker] at this
  simp only [vol_prod, vol_bot, map_sub, map_zero] at this
  unfold lenAt; linarith

theorem lenAt_le (h : 0 ≤ V) : lenAt V f X ≤ ddeg V * rk (X.map f) := by simpa using lenAt_sub_le f X le_rfl h

theorem lenAt_liouville (V : L.Div) {X : L.Sub ι} (h : Bdl X) :
    ddeg V * rk (X.map f) - lenAt V f X ≤ ht X - ht (X ⊓ ker f) - ht (X.map f) := by
  have := deg_exact (.snd (D := fun _ : ι => (0 : L.Div)) (E := fun _ : κ => -V)) (Bdl.map (f := .pair (1 : Mat ι ι) f) h)
  rw [show (X.map (.pair (1 : Mat ι ι) f)).map .snd = X.map f by apply GaussianFoundations.Lin.Sub.ext; intro; simp, Reduction.graph_inf_ker, deg_prod _ _ (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) Bdl.bot,
    deg_bot, deg_const, deg_const, deg, ht_map_eq .fst h (by simp), map_zero, map_neg] at this
  unfold lenAt; linarith

theorem lenAt_neutral (p : 0 ≤ V) {X : L.Sub ι} (h : Neutral X) : lenAt V f X = ddeg V * rk (X.map f) := by
  have := h.1
  linarith [lenAt_le f X p, lenAt_liouville f V h.1, h.2, ht_nonneg (X := X ⊓ ker f) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), ht_nonneg (X := X.map f) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))]

end

variable (X Y : L.Sub ι)

theorem mul_distAt (h : 0 ≤ V) : ddeg V * distAt V X Y = 2 * lenAt V (.fst + .snd) (X.prod Y) - ddeg V * (rk X + rk Y) := by
  by_cases e : ddeg V = 0
  · have := lenAt_le (.fst + .snd) (X.prod Y) h
    rw [e] at this ⊢; linarith [lenAt_nonneg (.fst + .snd) (X.prod Y) h]
  · rw [distAt]; field

theorem mul_dist_sub_distAt (h : 0 ≤ V) :
    ddeg V * (dist X Y - distAt V X Y) = 2 * (ddeg V * rk ((X.prod Y).map (.fst + .snd)) - lenAt V (.fst + .snd) (X.prod Y)) := by
  rw [mul_sub, mul_distAt X Y h, ← Lin.Sub.sup_eq_map, rk_sup_eq_dist]; ring

theorem continuous_distAt {T : Type*} [TopologicalSpace T] {X Y : T → L.Sub ι} (V : L.Div) (c : Continuous X)
    (c' : Continuous Y) : Continuous fun t => distAt V (X t) (Y t) := by
  have hprod : Continuous fun t => (X t).prod (Y t) :=
    ((Lin.Sub.continuous_comap .fst).comp c).inf ((Lin.Sub.continuous_comap .snd).comp c')
  exact (((continuous_const.mul ((continuous_lenAt _ V).comp hprod)).div_const (ddeg V)).sub
    (continuous_rk.comp c)).sub (continuous_rk.comp c')

theorem distAt_smul_mono (h : 0 ≤ V) {s t : ℝ} (p : 0 < s) (l : s ≤ t) : distAt (s • V) X Y ≤ distAt (t • V) X Y := by
  have q := p.trans_le l
  have := lenAt_smul_le (V := t • V) (.fst + .snd) (X.prod Y) (fun x => mul_nonneg q.le (h x)) (div_pos p q).le ((div_le_one q).2 l)
  rw [smul_smul, div_mul_cancel₀ _ q.ne'] at this
  have n := divisor_degree_nonneg h
  simp only [distAt, map_smul, smul_eq_mul, ← div_div]
  gcongr ?_ / _ - _ - _
  rw [div_le_iff₀ p]; linear_combination 2 * this

theorem le_mul_distAt_add (h : 0 ≤ V) (h' : 0 ≤ V') :
    ddeg V * distAt V X Y + ddeg V' * distAt V' X Y ≤ ddeg (V + V') * distAt (V + V') X Y := by
  rw [mul_distAt X Y h, mul_distAt X Y h', mul_distAt X Y (add_nonneg h h'), map_add]
  linarith [le_lenAt_add (.fst + .snd) (X.prod Y) h h']

theorem mul_distAt_add (h : V ⊓ V' = 0) : ddeg (V + V') * distAt (V + V') X Y = ddeg V * distAt V X Y + ddeg V' * distAt V' X Y := by
  obtain ⟨p, q⟩ := le_inf_iff.1 h.ge
  rw [mul_distAt X Y p, mul_distAt X Y q, mul_distAt X Y (add_nonneg p q), map_add, lenAt_add _ _ h]; ring

theorem mul_distAt_sum {s : Finset β} {V : β → L.Div} (p : ∀ a ∈ s, 0 ≤ V a) (h : (s : Set β).Pairwise fun a b => V a ⊓ V b = 0) :
    ddeg (∑ a ∈ s, V a) * distAt (∑ a ∈ s, V a) X Y = ∑ a ∈ s, ddeg (V a) * distAt (V a) X Y := by
  rw [mul_distAt X Y (Finset.sum_nonneg p), Finset.sum_congr rfl fun a m => mul_distAt X Y (p a m), lenAt_sum _ _ p h]
  simp [Finset.mul_sum, Finset.sum_mul]

theorem mul_dist_sub_distAt_mono (p : 0 ≤ V) (h : V ≤ V') :
    ddeg V * (dist X Y - distAt V X Y) ≤ ddeg V' * (dist X Y - distAt V' X Y) := by
  rw [mul_dist_sub_distAt X Y p, mul_dist_sub_distAt X Y (p.trans h)]; linarith [lenAt_sub_le (.fst + .snd) (X.prod Y) p h]

theorem mul_distAt_le (p : 0 ≤ V) : ddeg V * distAt V X Y ≤ ddeg V * dist X Y := by
  simpa [mul_sub] using mul_dist_sub_distAt_mono X Y le_rfl p

variable {X Y}

theorem distAt_liouville (p : 0 ≤ V) (h : Bdl X) (h' : Bdl Y) : ddeg V * (dist X Y - distAt V X Y) ≤ 2 * ht X + 2 * ht Y := by
  rw [mul_dist_sub_distAt X Y p]
  linarith [lenAt_liouville (.fst + .snd) V (Bdl.prod h h'), ht_prod h h', ht_nonneg (X := X.prod Y ⊓ ker (.fst + .snd)) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))),
    ht_nonneg (X := (X.prod Y).map (.fst + .snd)) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))]

theorem sum_distAt_liouville {s : Finset β} {V : β → L.Div} (p : ∀ a ∈ s, 0 ≤ V a) (d : (s : Set β).Pairwise fun a b => V a ⊓ V b = 0)
    (h : Bdl X) (h' : Bdl Y) : ∑ a ∈ s, ddeg (V a) * (dist X Y - distAt (V a) X Y) ≤ 2 * ht X + 2 * ht Y := by
  have := distAt_liouville (Finset.sum_nonneg p) h h'
  rw [mul_sub, mul_distAt_sum X Y p d] at this
  simpa [mul_sub, Finset.sum_mul] using this

section
variable {L : Lin} [Sited L] [Degrees L] [Invariant L] (g : Equiv.Perm Site) (V : L.Div) (X Y : L.Sub ι)

@[simp] theorem lenAt_perm (f : Mat ι κ) : lenAt V f (perm g X) = lenAt V f X := by rw [lenAt, ← Hom.map_map, vol_perm, lenAt]
@[simp] theorem distAt_perm : distAt V (perm g X) (perm g Y) = distAt V X Y := by
  rw [distAt, ← Lax.map_prod, lenAt_perm, distAt, Emb.rk_eq, Emb.rk_eq]

end
end GaussianFoundations
end
end

-- Sheaves/Reduction/TorsionSheaves.lean
section
noncomputable section
namespace GaussianFoundations.Sheaf
open Lin.Sub
variable {L : Lin} [World L] [Core L] {ι κ : Type} [Finite ι] [Finite κ] {V : L.Div} {X Y : L.Sub ι}

theorem len_reduction (p : 0 ≤ V) (h : Bdl X) : len (sheaf X) ((ideal V).pow ι) = ddeg V * rk X := by
  rw [len_eq, height_inf_ideal p h, height_sheaf h]; ring

theorem lenAt_eq_len (p : 0 ≤ V) (f : Mat ι κ) (h : Bdl X) : lenAt V f X = len ((sheaf X).map f) ((ideal V).pow κ) := by
  have e {L : Lin} (X : L.Sub ι) : X.map (.pair (1 : Mat ι ι) f) = X.comap .fst ⊓ ker (f.comp .fst - .snd) :=
    le_antisymm (map_le_iff.2 fun x m => by simpa using m) fun x m => ⟨_, m.1, by simpa [sub_eq_zero, funext_iff] using m.2⟩
  have := height_inf_ideals (V := Sum.elim (fun _ : ι => 0) fun _ : κ => V) (by simp [p]) (Bdl.map (f := .pair (1 : Mat ι ι) f) h)
  rw [deg, ht_map_eq .fst h (by simp)] at this
  conv_lhs at this => rw [e, sheaf_inf (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), sheaf_comap _ h, sheaf_ker, ← e, ← map_inf_comap,
    height_map_eq (fun x _ z => by simpa [funext_iff] using congrArg (Mat.app .fst) z), ideals_elim, comap_pair_prod]
  simp only [ideals_const, ideal_zero, pow_top, comap_top, top_inf_eq] at this
  rw [len_map, len_eq, this, height_sheaf h, lenAt, neg_sub, sub_sub_cancel_left]; congr 2; ext1 (_ | _) <;> simp

theorem mul_distAt_eq_len (p : 0 ≤ V) (h : Bdl X) (h' : Bdl Y) :
    ddeg V * distAt V X Y = len (sheaf X) (sheaf Y ⊔ (ideal V).pow ι) + len (sheaf Y) (sheaf X ⊔ (ideal V).pow ι) := by
  have a := len_sup_eq (sheaf X) (sheaf Y) ((ideal V).pow ι)
  have b := len_sup_eq (sheaf Y) (sheaf X) ((ideal V).pow ι)
  rw [sup_comm] at b
  rw [mul_distAt X Y p, lenAt_eq_len p _ (Bdl.prod h h'), sheaf_prod h h', ← Lin.Sub.sup_eq_map]
  linarith [len_reduction p h, len_reduction p h']

end GaussianFoundations.Sheaf
end
end

-- Sheaves/Slopes/Basic.lean
section
noncomputable section
namespace GaussianFoundations.Sheaf
open Lin.Sub
variable {L : Lin} [World L] [Core L] {ι κ : Type} {β : Type*} [Finite ι] [Finite κ]

def H0 (F' F : L.Sheaf ι) (w : ℝ) : ℝ := sSup ((fun G => height F' - height G + w * (rk (sat G) - rk (sat F'))) '' Set.Icc F' F)

def H1 (F' F : L.Sheaf ι) (w : ℝ) : ℝ := H0 F' F w - (height F' - height F + w * (rk (sat F) - rk (sat F')))

def Below (F' F : L.Sheaf ι) (a : ℝ) : Prop := ∀ G, F' ≤ G → G ≤ F → height F' - height G ≤ a * (rk (sat G) - rk (sat F'))

def Above (F' F : L.Sheaf ι) (a : ℝ) : Prop := ∀ G, F' ≤ G → G ≤ F → a * (rk (sat F) - rk (sat G)) ≤ height G - height F

open Classical in
def Step (F' F : L.Sheaf ι) (a : ℝ) : L.Sheaf ι := if h : ∃ G, IsGreatest {G | F' ≤ G ∧ G ≤ F ∧ Above F' G a} G then h.choose else F'

variable {F' F G' G : L.Sheaf ι} {K' K : L.Sheaf κ} {a b v w C : ℝ}

def lattice : HarderNarasimhanLattice (fun _ : L.Sheaf ι => True) (fun F => rk (sat F)) fun F => -height F where
  sup _ _ := trivial
  inf _ _ := trivial
  mono _ _ h := rk_mono (sat.mono h)
  modular _ _ := by simp only [Hom.map_sup, Hom.map_inf, rk_sup_add_inf]
  supermodular {F G} _ _ := by linarith [height_sup_add_inf F G]
  torsion _ _ h e := neg_lt_neg (height_lt h (sat_eq_of_rk_le h.le e.ge).ge)
  bounded _ := ⟨0, by simp⟩

theorem toPair (h : F' ≤ F) : HarderNarasimhanLattice.Pair (fun _ => True) F' F := ⟨trivial, trivial, h⟩

theorem H0_eq : H0 F' F = lattice.h0 F' F := by
  ext w; simp only [H0, HarderNarasimhanLattice.h0, neg_sub_neg, true_and]; rfl
theorem H1_eq : H1 F' F = lattice.h1 F' F := by ext w; simp only [H1, HarderNarasimhanLattice.h1, H0_eq, neg_sub_neg]
theorem below_eq : Below F' F a ↔ lattice.Le F' F a := by simp only [Below, HarderNarasimhanLattice.Le, neg_sub_neg, true_imp_iff]
theorem above_eq : Above F' F a ↔ lattice.QuotientSlopesGe F' F a := by simp only [Above, HarderNarasimhanLattice.QuotientSlopesGe, neg_sub_neg, true_imp_iff]

theorem rk_sat_fibre (f : Mat ι κ) (F : L.Sheaf ι) (K : L.Sheaf κ) :
    rk (sat (F ⊓ K.comap f)) + rk (sat (F.map f ⊔ K)) = rk (sat F) + rk (sat K) := by
  have h := rk_exact f (sat F ⊓ (sat K).comap f)
  rw [map_inf_comap, inf_assoc, inf_eq_right.2 (comap_mono f bot_le)] at h
  rw [Hom.map_inf, Hom.map_sup, Hom.map_map, Hom.map_comap]
  linarith [rk_exact f (sat F), rk_sup_add_inf ((sat F).map f) (sat K)]

theorem lattice_mor (f : Mat ι κ) : HarderNarasimhanLattice.Mor (lattice (L := L)) lattice (map f) (comap f) :=
  ⟨gc f, id, fun _ _ => trivial, fun _ _ => rk_sat_fibre .., fun {F K} _ _ => by linarith [height_fibre f F K]⟩

theorem le_H0 (h : F' ≤ G) (h' : G ≤ F) (w : ℝ) : height F' - height G + w * (rk (sat G) - rk (sat F')) ≤ H0 F' F w := by
  rw [H0_eq]; linarith [lattice.le_h0 (toPair (h.trans h')) trivial h h' w]

theorem H0_le (h : F' ≤ F) (H : ∀ G, F' ≤ G → G ≤ F → height F' - height G + w * (rk (sat G) - rk (sat F')) ≤ C) : H0 F' F w ≤ C := by
  rw [H0_eq]; exact lattice.h0_le (toPair h) fun G _ l l' => by linarith [H G l l']

theorem H0_sub_H1 (F' F : L.Sheaf ι) (w : ℝ) : H0 F' F w - H1 F' F w = height F' - height F + w * (rk (sat F) - rk (sat F')) :=
  sub_sub_cancel ..

theorem H0_bot (F : L.Sheaf ι) (w : ℝ) : H0 ⊥ F w = w * rk (sat F) - height F + H1 ⊥ F w := by
  simp only [H1, height_bot, Lax.map_bot, rk_bot]; ring

theorem le_H1 (h : F' ≤ G) (h' : G ≤ F) (w : ℝ) : height F - height G - w * (rk (sat F) - rk (sat G)) ≤ H1 F' F w := by
  rw [H1]; linarith [le_H0 h h' w]

theorem H1_le (h : F' ≤ F) (H : ∀ G, F' ≤ G → G ≤ F → height F - height G - w * (rk (sat F) - rk (sat G)) ≤ C) : H1 F' F w ≤ C := by
  rw [H1_eq]; exact lattice.h1_le (toPair h) fun G _ l l' => by linarith [H G l l']

theorem H0_nonneg (h : F' ≤ F) (w : ℝ) : 0 ≤ H0 F' F w := by simpa using le_H0 le_rfl h w
theorem H1_nonneg (h : F' ≤ F) (w : ℝ) : 0 ≤ H1 F' F w := by simpa using le_H1 h le_rfl w
@[simp] theorem H0_self (F : L.Sheaf ι) (w : ℝ) : H0 F F w = 0 := by rw [H0_eq]; exact lattice.h0_self trivial w
@[simp] theorem H1_self (F : L.Sheaf ι) (w : ℝ) : H1 F F w = 0 := by simp [H1]
theorem H0_mono (h : F' ≤ F) : Monotone (H0 F' F) := by rw [H0_eq]; exact lattice.h0_mono (toPair h)
theorem H1_anti (h : F' ≤ F) : Antitone (H1 F' F) := by rw [H1_eq]; exact lattice.h1_anti (toPair h)
theorem continuous_H0 (h : F' ≤ F) : Continuous (H0 F' F) := by rw [H0_eq]; exact lattice.continuous_h0 (toPair h)
theorem continuous_H1 (h : F' ≤ F) : Continuous (H1 F' F) := by rw [H1_eq]; exact lattice.continuous_h1 (toPair h)

theorem H0_le_add (h : F' ≤ F) (l : v ≤ w) : H0 F' F w ≤ H0 F' F v + (w - v) * (rk (sat F) - rk (sat F')) := by
  rw [H0_eq]; exact lattice.h0_le_add (toPair h) l

theorem H0_sub_le (h : F' ≤ G) (h' : G ≤ F) (w : ℝ) : H0 F' G w ≤ H0 F' F w := H0_le h fun _ l l' => le_H0 l (l'.trans h') w
theorem H1_quot_le (h : F' ≤ G) (h' : G ≤ F) (w : ℝ) : H1 G F w ≤ H1 F' F w := H1_le h' fun _ l l' => le_H1 (h.trans l) l' w

theorem H0_sub_le_add (h : F' ≤ G) (h' : G ≤ F) (l : -w ≤ a) : H0 F' G w ≤ (w + a) * (rk (sat G) - rk (sat F')) + H0 F' F (-a) := by
  simp only [H0_eq]; exact lattice.h0_sub_le_add (toPair h) (toPair h') l

theorem H0_subadd (h : F' ≤ G) (h' : G ≤ F) (w : ℝ) : H0 F' F w ≤ H0 F' G w + H0 G F w := by
  simp only [H0_eq]; exact lattice.h0_subadd (toPair h) (toPair h') w

theorem H1_subadd (h : F' ≤ G) (h' : G ≤ F) (w : ℝ) : H1 F' F w ≤ H1 F' G w + H1 G F w := by
  simp only [H1]; linarith [H0_subadd h h' w]

theorem H0_inf_inf (h : F' ≤ F) (h' : G' ≤ G) (w : ℝ) : H0 (F' ⊓ G') (F ⊓ G) w ≤ H0 F' F w + H0 G' G w := by
  simp only [H0_eq]; exact lattice.h0_inf_inf (toPair h) (toPair h') w

theorem H1_sup_sup (h : F' ≤ F) (h' : G' ≤ G) (w : ℝ) : H1 (F' ⊔ G') (F ⊔ G) w ≤ H1 F' F w + H1 G' G w := by
  simp only [H1_eq]; exact lattice.h1_sup_sup (toPair h) (toPair h') w

theorem H0_finsetInf_le {s : Finset β} {F' F : β → L.Sheaf ι} (h : ∀ k ∈ s, F' k ≤ F k) (w : ℝ) :
    H0 (s.inf F') (s.inf F) w ≤ ∑ k ∈ s, H0 (F' k) (F k) w := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons k s _ ih =>
    rw [Finset.forall_mem_cons] at h
    simp only [Finset.inf_cons, Finset.sum_cons]; linarith [ih h.2, H0_inf_inf h.1 (Finset.inf_mono_fun h.2) w]

theorem H1_finsetSup_le {s : Finset β} {F' F : β → L.Sheaf ι} (h : ∀ k ∈ s, F' k ≤ F k) (w : ℝ) :
    H1 (s.sup F') (s.sup F) w ≤ ∑ k ∈ s, H1 (F' k) (F k) w := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons k s _ ih =>
    rw [Finset.forall_mem_cons] at h
    simp only [Finset.sup_cons, Finset.sum_cons]; linarith [ih h.2, H1_sup_sup h.1 (Finset.sup_mono_fun h.2) w]

theorem H0_le_of_map (f : Mat ι κ) (h : K' ≤ K) (l : F.map f ≤ K) (e : F ⊓ K'.comap f = F') (w : ℝ) : H0 F' F w ≤ H0 K' K w := by
  simp only [H0_eq]; exact (lattice_mor f).h0_le (toPair (e ▸ inf_le_left)) (toPair h) l e w

theorem H0_comap_le (f : Mat ι κ) (h : K' ≤ K) (w : ℝ) : H0 (K'.comap f) (K.comap f) w ≤ H0 K' K w :=
  H0_le_of_map f h ((gc f).l_u_le K) (inf_eq_right.2 (comap_mono f h)) w

theorem H1_map_le (f : Mat ι κ) (h : F' ≤ F) (w : ℝ) : H1 (F'.map f) (F.map f) w ≤ H1 F' F w := by
  simp only [H1_eq]; exact (lattice_mor f).h1_le (toPair h) (toPair (map_mono f h)) le_rfl (sup_eq_left.2 (map_mono f h)) w

theorem H0_map_sup (f : Mat ι κ) (F : L.Sheaf ι) (G : L.Sheaf κ) (w : ℝ) : H0 G (F.map f ⊔ G) w = H0 (F ⊓ G.comap f) F w := by
  simp only [H0_eq]
  exact (lattice_mor f).h0_eq (toPair inf_le_left) (toPair le_sup_right) (map_le_iff.2 inf_le_right) rfl
    (by linarith [rk_sat_fibre f F G]) (by linarith [height_fibre f F G]) rfl w

theorem H1_map_sup (f : Mat ι κ) (F : L.Sheaf ι) (G : L.Sheaf κ) (w : ℝ) : H1 G (F.map f ⊔ G) w = H1 (F ⊓ G.comap f) F w := by
  rw [H1, H1, H0_map_sup]; linear_combination height_fibre f F G - w * rk_sat_fibre f F G

theorem H0_sup (F G : L.Sheaf ι) (w : ℝ) : H0 G (F ⊔ G) w = H0 (F ⊓ G) F w := by simpa using H0_map_sup 1 F G w
theorem H1_sup (F G : L.Sheaf ι) (w : ℝ) : H1 G (F ⊔ G) w = H1 (F ⊓ G) F w := by simpa using H1_map_sup 1 F G w
theorem H0_map (f : Mat ι κ) (F : L.Sheaf ι) (w : ℝ) : H0 ⊥ (F.map f) w = H0 (F ⊓ ker f) F w := by simpa using H0_map_sup f F ⊥ w
theorem H1_map (f : Mat ι κ) (F : L.Sheaf ι) (w : ℝ) : H1 ⊥ (F.map f) w = H1 (F ⊓ ker f) F w := by simpa using H1_map_sup f F ⊥ w

theorem inf_comap_map_eq {f : Mat ι κ} (h : F' ≤ F) (k : F ⊓ ker f ≤ F') : F ⊓ (F'.map f).comap f = F' := by
  rw [comap_map, inf_comm, sup_inf_assoc_of_le _ h, inf_comm, sup_eq_left.2 k]

theorem H0_map_eq {f : Mat ι κ} (h : F' ≤ F) (k : F ⊓ ker f ≤ F') (w : ℝ) : H0 (F'.map f) (F.map f) w = H0 F' F w := by
  simpa only [inf_comap_map_eq h k, sup_eq_left.2 (map_mono f h)] using H0_map_sup f F (F'.map f) w

theorem H1_map_eq {f : Mat ι κ} (h : F' ≤ F) (k : F ⊓ ker f ≤ F') (w : ℝ) : H1 (F'.map f) (F.map f) w = H1 F' F w := by
  simpa only [inf_comap_map_eq h k, sup_eq_left.2 (map_mono f h)] using H1_map_sup f F (F'.map f) w

theorem inf_ker_pull_le (e : κ ≃ ι) : F ⊓ ker (.pull e) ≤ F' := fun x h => by
  have : ∀ k, x (e k) = 0 := by simpa [funext_iff] using (mem_inf.1 h).2
  rw [show x = 0 from funext (e.surjective.forall.2 this)]; exact zero_mem _

theorem H0_reindex (e : ι ≃ κ) (h : F' ≤ F) (w : ℝ) : H0 (F'.reindex e) (F.reindex e) w = H0 F' F w := by
  simp only [reindex_eq_map, H0_map_eq h (inf_ker_pull_le _)]

theorem H1_reindex (e : ι ≃ κ) (h : F' ≤ F) (w : ℝ) : H1 (F'.reindex e) (F.reindex e) w = H1 F' F w := by
  simp only [reindex_eq_map, H1_map_eq h (inf_ker_pull_le _)]

theorem H1_torsion (h : F' ≤ F) (s : sat F ≤ sat F') (w : ℝ) : H1 F' F w = 0 := by
  refine (H1_le h fun G l l' => ?_).antisymm (H1_nonneg h w)
  have t := s.trans (sat.mono l)
  rw [t.antisymm (sat.mono l')]; linarith [height_anti l' t]

theorem H0_torsion (h : F' ≤ F) (s : sat F ≤ sat F') (w : ℝ) : H0 F' F w = height F' - height F := by
  simpa [H1_torsion h s, s.antisymm (sat.mono h)] using H0_sub_H1 F' F w

theorem H1_le_of_sat_le (h : F' ≤ G) (h' : G ≤ F) (s : sat F ≤ sat G) (w : ℝ) : H1 F' F w ≤ H1 F' G w := by
  simpa [H1_torsion h' s] using H1_subadd h h' w

theorem H1_quot_torsion (h : F' ≤ G) (h' : G ≤ F) (s : sat G ≤ sat F') (w : ℝ) : H1 G F w = H1 F' F w :=
  (H1_quot_le h h' w).antisymm (by simpa [H1_torsion h s] using H1_subadd h h' w)

theorem H0_quot_torsion (h : F' ≤ G) (h' : G ≤ F) (s : sat G ≤ sat F') (w : ℝ) : H0 F' F w = height F' - height G + H0 G F w := by
  have := H1_quot_torsion h h' s w
  rw [H1, H1, s.antisymm (sat.mono h)] at this; linarith

theorem H1_le_of_map {G' G : L.Sheaf κ} (f : Mat ι κ) (h : F' ≤ F) (h' : G' ≤ G) (l' : F'.map f ≤ G') (l : F.map f ≤ G)
    (s : sat G ≤ (sat F).map f ⊔ sat G') (w : ℝ) : H1 G' G w ≤ H1 F' F w := by
  refine (H1_le_of_sat_le le_sup_right (sup_le l h') (by rwa [Hom.map_sup, Hom.map_map]) w).trans ?_
  rw [H1_map_sup]; exact H1_quot_le (le_inf h (map_le_iff.1 l')) inf_le_left w

theorem below_iff (h : F' ≤ F) : Below F' F a ↔ H0 F' F (-a) ≤ 0 := by rw [below_eq, H0_eq]; exact lattice.le_iff (toPair h)
theorem above_iff (h : F' ≤ F) : Above F' F a ↔ H1 F' F (-a) ≤ 0 := by rw [above_eq, H1_eq]; exact lattice.ge_iff (toPair h)
@[simp] theorem below_self (F : L.Sheaf ι) (a : ℝ) : Below F F a := by simp [below_iff]
@[simp] theorem above_self (F : L.Sheaf ι) (a : ℝ) : Above F F a := by simp [above_iff]

theorem below_bot (F : L.Sheaf ι) : Below ⊥ F 0 := fun G _ _ => by simp

theorem above_of_height (h : height F = 0) (F' : L.Sheaf ι) : Above F' F 0 := fun G _ _ => by simp [h]

theorem above_top (F : L.Sheaf ι) : Above F ⊤ 0 := above_of_height height_top F

namespace Below
theorem mono (H : Below F' F a) (l : a ≤ b) : Below F' F b := below_eq.2 ((below_eq.1 H).mono trivial l)
theorem sub (H : Below F' F a) (l : G ≤ F) : Below F' G a := fun _ h h' => H _ h (h'.trans l)
theorem H0_eq (H : Below F' F a) (h : F' ≤ F) (l : a + w ≤ 0) : H0 F' F w = 0 := by rw [Sheaf.H0_eq]; exact (below_eq.1 H).h0_eq (toPair h) l

theorem H0_le (H : Below F' F a) (h : F' ≤ F) (w : ℝ) : H0 F' F w ≤ max (a + w) 0 * (rk (sat F) - rk (sat F')) := by
  rw [Sheaf.H0_eq]; exact (below_eq.1 H).h0_le (toPair h) w

theorem trans (H : Below F' G a) (H' : Below G F a) (h : F' ≤ G) (h' : G ≤ F) : Below F' F a :=
  below_eq.2 ((below_eq.1 H).trans (below_eq.1 H') (toPair h) (toPair h'))

theorem inf (H : Below F' F a) (H' : Below G' G a) (h : F' ≤ F) (h' : G' ≤ G) : Below (F' ⊓ G') (F ⊓ G) a :=
  below_eq.2 ((below_eq.1 H).inf (below_eq.1 H') (toPair h) (toPair h'))

theorem of_map (H : Below K' K a) (f : Mat ι κ) (h : K' ≤ K) (l : F.map f ≤ K) (e : F ⊓ K'.comap f = F') : Below F' F a :=
  (below_iff (e ▸ inf_le_left)).2 ((H0_le_of_map f h l e _).trans ((below_iff h).1 H))

theorem saturated (H : Below F' F a) (h : F' ≤ F) : F ⊓ sheaf (sat F') = F' := by
  have l := le_inf h (le_sheaf_sat F')
  have s : sat (F ⊓ sheaf (sat F')) = sat F' := by simpa using sat.mono h
  have := H _ l inf_le_left
  rw [s] at this; exact (eq_of_le l s.le (by linarith)).symm

end Below

namespace Above
theorem mono (H : Above F' F a) (l : b ≤ a) : Above F' F b := above_eq.2 ((above_eq.1 H).mono trivial l)
theorem quot (H : Above F' F a) (l : F' ≤ G) : Above G F a := fun _ h h' => H _ (l.trans h) h'
theorem H1_eq (H : Above F' F a) (h : F' ≤ F) (l : 0 ≤ a + w) : H1 F' F w = 0 := by rw [Sheaf.H1_eq]; exact (above_eq.1 H).h1_eq (toPair h) l

theorem H0_eq (H : Above F' F a) (h : F' ≤ F) (l : 0 ≤ a + w) : H0 F' F w = height F' - height F + w * (rk (sat F) - rk (sat F')) := by
  rw [← H0_sub_H1, H.H1_eq h l, sub_zero]

theorem trans (H : Above F' G a) (H' : Above G F a) (h : F' ≤ G) (h' : G ≤ F) : Above F' F a :=
  above_eq.2 ((above_eq.1 H).trans (above_eq.1 H') (toPair h) (toPair h'))

theorem sup (H : Above F' F a) (H' : Above G' G a) (h : F' ≤ F) (h' : G' ≤ G) : Above (F' ⊔ G') (F ⊔ G) a :=
  above_eq.2 ((above_eq.1 H).sup (above_eq.1 H') (toPair h) (toPair h'))

theorem finsetSup {s : Finset β} {F : β → L.Sheaf ι} (H : ∀ k ∈ s, Above ⊥ (F k) a) : Above ⊥ (s.sup F) a :=
  Finset.sup_induction (p := (Above ⊥ · a)) (by simp) (fun _ h _ h' => by simpa using Above.sup h h' bot_le bot_le) H

theorem of_map (H : Above F' F a) (f : Mat ι κ) (h : F' ≤ F) (h' : K' ≤ K) (l' : F'.map f ≤ K') (l : F.map f ≤ K)
    (s : sat K ≤ (sat F).map f ⊔ sat K') : Above K' K a := (above_iff h').2 ((H1_le_of_map f h h' l' l s _).trans ((above_iff h).1 H))

theorem map (H : Above ⊥ F a) (f : Mat ι κ) : Above ⊥ (F.map f) a := H.of_map f bot_le bot_le (by simp) le_rfl (by simp [Hom.map_map])

theorem of_sat_le (H : Above F' G a) (h : F' ≤ G) (h' : G ≤ F) (s : sat F ≤ sat G) : Above F' F a :=
  (above_iff (h.trans h')).2 ((H1_le_of_sat_le h h' s _).trans ((above_iff h).1 H))

theorem le_of_below (H : Above G' G b) (H' : Below F' F a) (l : a < b) (h : F' ≤ F) (h' : G' ≤ G) (m' : G' ≤ F') (m : G ≤ F) : G ≤ F' := by
  have p := H (G ⊓ F') (le_inf h' m') inf_le_left
  have q := H' (G ⊔ F') le_sup_right (sup_le m h)
  have r := lattice.modular (x := G) (y := F') trivial trivial
  have s := sat_eq_of_rk_le (le_sup_right : F' ≤ G ⊔ F') <| by
    rw [show rk (sat G) - rk (sat (G ⊓ F')) = rk (sat (G ⊔ F')) - rk (sat F') by linarith] at p
    nlinarith [height_sup_add_inf G F']
  rw [← H'.saturated h, s]; exact le_inf m (le_sup_left.trans (le_sheaf_sat _))

end Above

theorem H0_bot_le (F : L.Sheaf ι) (w : ℝ) : H0 ⊥ F w ≤ max w 0 * rk (sat F) := by simpa [rk_bot] using (below_bot F).H0_le bot_le w

theorem H0_top (F : L.Sheaf ι) (h : 0 ≤ w) : H0 F ⊤ w = height F + w * (Nat.card ι - rk (sat F)) := by
  simpa using (above_top F).H0_eq (w := w) le_top (by simpa)

end GaussianFoundations.Sheaf
end
end

-- Sheaves/Slopes/Steps.lean
section
noncomputable section
namespace GaussianFoundations.Sheaf
open Lin.Sub Topology MeasureTheory
open Filter (Tendsto atTop atBot)
variable {L : Lin} [World L] [Core L] {ι κ α : Type} [Finite ι] [Finite κ] {F' F G' G : L.Sheaf ι} {a b w : ℝ}

namespace Pres
variable (p : Pres L ι) {Y Y' : L.Sub p.κ}

def lift (G : L.Sheaf ι) : L.Sub p.κ := p.X ⊓ (sat G).comap p.f

def push (Y : L.Sub p.κ) : L.Sheaf ι := (sheaf Y ⊓ ideals p.V).map p.f

theorem bundle_lift (G : L.Sheaf ι) : Bdl (p.lift G) := Bdl.inf p.bdl (Bdl.comap (isBundle_sat G))
theorem K_le_lift (G : L.Sheaf ι) : p.K ≤ p.lift G := inf_le_inf_left _ (comap_mono _ bot_le)
theorem lift_le (G : L.Sheaf ι) : p.lift G ≤ p.X := inf_le_left
theorem lift_mono (h : F ≤ G) : p.lift F ≤ p.lift G := inf_le_inf_left _ (comap_mono _ (sat.mono h))
theorem push_mono (b : Bdl Y) (h : Y' ≤ Y) : p.push Y' ≤ p.push Y := map_mono _ (inf_le_inf_right _ (sheaf_mono b h))
theorem map_lift (h : G ≤ p.val) : (p.lift G).map p.f = sat G := by rw [lift, map_inf_comap, ← sat_val, inf_eq_right.2 (sat.mono h)]

theorem push_lift (G : L.Sheaf ι) : p.push (p.lift G) = p.val ⊓ sheaf (sat G) := by
  rw [push, lift, sheaf_inf p.bdl (Bdl.comap (isBundle_sat G)), sheaf_comap _ (isBundle_sat G), inf_right_comm, map_inf_comap, val]

omit [Core L] in
theorem inf_ker (l : p.K ≤ Y) (l' : Y ≤ p.X) : Y ⊓ ker p.f = p.K := le_antisymm (inf_le_inf_right _ l') (le_inf l inf_le_right)

theorem height_push (b : Bdl Y) (l : p.K ≤ Y) (l' : Y ≤ p.X) : height (p.push Y) = deg (fun k => -p.V k) p.K - deg (fun k => -p.V k) Y := by
  rw [← p.inf_ker l l']; exact height_val ⟨p.κ, p.V, Y, p.f, p.nonneg, b⟩

end Pres

instance : (lattice (L := L) (ι := ι)).IsComplete where
  out {F' F x c ρ δ} h hx hr hc hd := by
    obtain ⟨p, rfl⟩ := exists_pres F
    let D k := -p.V k
    let S : HarderNarasimhanLattice (fun X : L.Sub p.κ => Bdl X) rk (deg D) := .ofRank (fun h h' => ⟨Bdl.sup h h', Bdl.inf h h', deg_sup_add_inf D h h'⟩)
      ⟨0, fun X b => by linarith [height_inf_ideals p.nonneg b, height_nonneg (sheaf X ⊓ ideals p.V)]⟩
    have r {Y} (l : p.K ≤ Y) (l' : Y ≤ p.X) : rk p.K + rk (Y.map p.f) = rk Y := by rw [← p.inf_ker l l', rk_exact]
    obtain ⟨Y, b, l, l', e, d⟩ := (S.isComplete_of_closed (isClosed_le_deg D)).out (x := fun n => p.lift (x n))
      ⟨p.bundle_lift F', p.bdl, p.lift_le F'⟩ (fun n => ⟨p.bundle_lift _, p.lift_mono (hx n).2.1, p.lift_le _⟩)
      ((hr.const_add (rk p.K)).congr fun n => by
        rw [← r (Y := p.lift _ ⊔ p.lift _) ((p.K_le_lift _).trans le_sup_left) (sup_le (p.lift_le _) (p.lift_le _)), Lin.Sub.map_sup,
          p.map_lift (hx _).2.2, p.map_lift (hx _).2.2, Hom.map_sup])
      (hc.const_add (deg D p.K)) fun n => by
        have e := p.height_push (p.bundle_lift (x n)) (p.K_le_lift _) (p.lift_le _)
        rw [p.push_lift] at e; linarith [hd n, height_anti (le_inf (hx n).2.2 (le_sheaf_sat _)) (by simp)]
    have k := (p.K_le_lift _).trans l
    refine ⟨p.push Y, trivial, le_trans ?_ (p.push_mono b l), p.push_mono p.bdl l', ?_, by linarith [p.height_push b k l']⟩
    · rw [p.push_lift]; exact le_inf h.le (le_sheaf_sat _)
    · rw [show sat (p.push Y) = Y.map p.f from Pres.sat_val ⟨p.κ, p.V, Y, p.f, p.nonneg, b⟩]; linarith [r k l']

theorem le_of_saturated (h : F ⊓ sheaf (sat F') = F') : F' ≤ F := h.ge.trans inf_le_left

theorem toSaturated (h : F ⊓ sheaf (sat F') = F') : lattice.Saturated F' F := fun G _ l l' e =>
  le_antisymm (by rw [← h, sat_eq_of_rk_le l e.le]; exact le_inf l' (le_sheaf_sat G)) l

theorem tendsto_H1 (h : F' ≤ F) : Tendsto (H1 F' F) atTop (𝓝 0) := by rw [H1_eq]; exact lattice.tendsto_h1 (toPair h)

theorem tendsto_H0 (h : F ⊓ sheaf (sat F') = F') : Tendsto (H0 F' F) atBot (𝓝 0) := by
  rw [H0_eq]; exact lattice.tendsto_h0 (toPair (le_of_saturated h)) (toSaturated h)

theorem Step_eq (h : F' ≤ F) : Step F' F = lattice.step F' F := by
  funext a
  have p := toPair h
  have g : IsGreatest {G | F' ≤ G ∧ G ≤ F ∧ Above F' G a} (lattice.step F' F a) :=
    ⟨⟨lattice.le_step p a, lattice.step_le p a, above_eq.2 (lattice.ge_step p a)⟩,
      fun G H => (above_eq.1 H.2.2).le_step p (toPair H.1) (lattice.le_step p a) H.2.1⟩
  rw [Step, dite_eq_left ⟨_, g⟩]; exact (Exists.choose_spec ⟨_, g⟩).unique g

theorem le_Step (h : F' ≤ F) (a : ℝ) : F' ≤ Step F' F a := by rw [Step_eq h]; exact lattice.le_step (toPair h) a
theorem Step_le (h : F' ≤ F) (a : ℝ) : Step F' F a ≤ F := by rw [Step_eq h]; exact lattice.step_le (toPair h) a
theorem Step_anti (h : F' ≤ F) : Antitone (Step F' F) := by rw [Step_eq h]; exact lattice.step_anti (toPair h)
theorem above_Step (h : F' ≤ F) (a : ℝ) : Above F' (Step F' F a) a := by rw [Step_eq h, above_eq]; exact lattice.ge_step (toPair h) a
theorem below_Step (h : F' ≤ F) (a : ℝ) : Below (Step F' F a) F a := by rw [Step_eq h, below_eq]; exact lattice.le_quot_step (toPair h) a
theorem Step_saturated (h : F' ≤ F) (a : ℝ) : F ⊓ sheaf (sat (Step F' F a)) = Step F' F a := (below_Step h a).saturated (Step_le h a)
theorem Step_eq_right (h : F' ≤ F) : Step F' F a = F ↔ Above F' F a := by rw [Step_eq h, above_eq]; exact lattice.step_eq_right (toPair h)

theorem Step_eq_left (h : F' ≤ F) (H : Below F' F a) (l : a < b) : Step F' F b = F' := by
  rw [Step_eq h]; exact lattice.step_eq_left (toPair h) (below_eq.1 H) l

theorem Above.le_Step (H : Above G' G a) (h : F' ≤ F) (h' : G' ≤ G) (l' : G' ≤ Step F' F a) (l : G ≤ F) : G ≤ Step F' F a := by
  rw [Step_eq h] at l' ⊢; exact (above_eq.1 H).le_step (toPair h) (toPair h') l' l

theorem H0_Step (h : F' ≤ F) (a : ℝ) : H0 F' F (-a) = height F' - height (Step F' F a) - a * (rk (sat (Step F' F a)) - rk (sat F')) := by
  rw [Step_eq h, H0_eq, lattice.h0_step (toPair h), neg_sub_neg]

theorem H1_Step (h : F' ≤ F) (a : ℝ) : H1 F' F (-a) = height F - height (Step F' F a) + a * (rk (sat F) - rk (sat (Step F' F a))) := by
  rw [H1, H0_Step h]; ring

theorem H0_sub_H0 (h : F' ≤ F) (v w : ℝ) : H0 F' F w - H0 F' F v = ∫ u in v..w, rk (sat (Step F' F (-u))) - rk (sat F') := by
  rw [Step_eq h, H0_eq]; exact lattice.h0_sub_h0 (toPair h) v w

theorem mul_Step_le (h : F' ≤ F) (a w : ℝ) : (a + w) * (rk (sat (Step F' F a)) - rk (sat F')) ≤ H0 F' F w := by
  rw [Step_eq h, H0_eq]; exact lattice.mul_step_le (toPair h) a w

theorem mul_quot_Step_le (h : F' ≤ F) (a w : ℝ) : (-a - w) * (rk (sat F) - rk (sat (Step F' F a))) ≤ H1 F' F w := by
  rw [Step_eq h, H1_eq]; exact lattice.mul_quot_step_le (toPair h) a w

theorem tendsto_Step_atTop (h : F' ≤ F) : Tendsto (fun a => rk (sat (Step F' F a))) atTop (𝓝 (rk (sat F'))) := by
  rw [Step_eq h]; exact lattice.tendsto_step_atTop (toPair h)

theorem tendsto_Step_atBot (h : F' ≤ F) : Tendsto (fun a => rk (sat (Step F' F a))) atBot (𝓝 (rk (sat F))) := by
  rw [Step_eq h]; exact lattice.tendsto_step_atBot (toPair h)

theorem map_Step_le {G' G : L.Sheaf κ} (f : Mat ι κ) (h : F' ≤ F) (h' : G' ≤ G) (l' : F'.map f ≤ G') (l : F.map f ≤ G) (a : ℝ) :
    (Step F' F a).map f ≤ Step G' G a := by
  rw [Step_eq h, Step_eq h']; exact (lattice_mor f).step (toPair h) (toPair h') l' l a

theorem Step_mono (h : F' ≤ F) (h' : G' ≤ G) (l' : F' ≤ G') (l : F ≤ G) (a : ℝ) : Step F' F a ≤ Step G' G a := by
  simpa using map_Step_le 1 h h' (by simpa) (by simpa) a

theorem Step_map_sup (f : Mat ι κ) (F : L.Sheaf ι) (K : L.Sheaf κ) (a : ℝ) :
    Step K (F.map f ⊔ K) a = (Step (F ⊓ K.comap f) F a).map f ⊔ K := by
  have h : K ≤ F.map f ⊔ K := le_sup_right
  refine le_antisymm ?_ (sup_le (map_Step_le f inf_le_left h (map_le_iff.2 inf_le_right) le_sup_left a) (le_Step h a))
  have l := le_Step h a
  have e : (F ⊓ (Step K (F.map f ⊔ K) a).comap f).map f ⊔ K = Step K (F.map f ⊔ K) a := by
    rw [map_inf_comap, inf_comm, inf_sup_assoc_of_le _ l, inf_eq_left.2 (Step_le h a)]
  have m := inf_le_inf_left F (comap_mono f l)
  have H := (above_iff l).1 (above_Step h a)
  rw [← e, H1_map_sup, inf_assoc, inf_eq_right.2 (comap_mono f l), ← above_iff m] at H
  exact e.ge.trans (sup_le_sup_right (map_mono f (H.le_Step inf_le_left m (le_Step inf_le_left a) inf_le_left)) K)

theorem Step_map (f : Mat ι κ) (F : L.Sheaf ι) (a : ℝ) : Step ⊥ (F.map f) a = (Step (F ⊓ ker f) F a).map f := by
  simpa using Step_map_sup f F ⊥ a

theorem H0_prod {G' G : L.Sheaf κ} (h : F' ≤ F) (h' : G' ≤ G) (w : ℝ) : H0 (F'.prod G') (F.prod G) w = H0 F' F w + H0 G' G w := by
  refine ((H0_inf_inf (comap_mono _ h) (comap_mono _ h') w).trans (add_le_add (H0_comap_le _ h w) (H0_comap_le _ h' w))).antisymm ?_
  have m {A B : L.Sheaf ι} {C D : L.Sheaf κ} (h : A ≤ B) (h' : C ≤ D) : A.prod C ≤ B.prod D := inf_le_inf (comap_mono _ h) (comap_mono _ h')
  refine le_trans ?_ (le_H0 (m (le_Step h (-w)) (le_Step h' (-w))) (m (Step_le h _) (Step_le h' _)) w)
  have p := H0_Step h (-w); have q := H0_Step h' (-w)
  simp only [neg_neg, height_prod, Lax.map_prod, rk_prod] at p q ⊢; linarith

theorem H1_prod {G' G : L.Sheaf κ} (h : F' ≤ F) (h' : G' ≤ G) (w : ℝ) : H1 (F'.prod G') (F.prod G) w = H1 F' F w + H1 G' G w := by
  simp only [H1, H0_prod h h', height_prod, Lax.map_prod, rk_prod]; ring

section
variable [Fintype α] {μ : α → Type} [∀ k, Finite (μ k)]

theorem H0_sigma {F' F : ∀ k, L.Sheaf (μ k)} (h : ∀ k, F' k ≤ F k) (w : ℝ) : H0 (sigma F') (sigma F) w = ∑ k, H0 (F' k) (F k) w := by
  apply le_antisymm
  · refine (H0_finsetInf_le (fun k _ => comap_mono _ (h k)) w).trans ?_
    rw [Subsingleton.elim (Fintype.ofFinite α) ‹_›]; exact Finset.sum_le_sum fun k _ => H0_comap_le _ (h k) w
  have m {A B : ∀ k, L.Sheaf (μ k)} (h : ∀ k, A k ≤ B k) : sigma A ≤ sigma B := fun _ x => mem_sigma.2 fun k => h k (mem_sigma.1 x k)
  refine le_trans ?_ (le_H0 (m fun k => le_Step (h k) (-w)) (m fun k => Step_le (h k) _) w)
  simp only [height_sigma, Lax.map_sigma, rk_sigma, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => by simpa using (H0_Step (h k) (-w)).le

theorem H1_sigma {F' F : ∀ k, L.Sheaf (μ k)} (h : ∀ k, F' k ≤ F k) (w : ℝ) : H1 (sigma F') (sigma F) w = ∑ k, H1 (F' k) (F k) w := by
  simp only [H1, H0_sigma h, height_sigma, Lax.map_sigma, rk_sigma, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]

theorem H0_pi {F' F : α → L.Sheaf ι} (h : ∀ k, F' k ≤ F k) (w : ℝ) : H0 (pi F') (pi F) w = ∑ k, H0 (F' k) (F k) w := by
  rw [← H0_sigma h, ← H0_reindex (.sigmaEquivProd α ι) fun _ x => mem_sigma.2 fun k => h k (mem_sigma.1 x k)]
  congr 1 <;> (apply GaussianFoundations.Lin.Sub.ext; intro) <;> simp

theorem H1_pi {F' F : α → L.Sheaf ι} (h : ∀ k, F' k ≤ F k) (w : ℝ) : H1 (pi F') (pi F) w = ∑ k, H1 (F' k) (F k) w := by
  simp only [H1, H0_pi h, height_pi, Lax.map_pi, rk_pi, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]

theorem Above.sigma {F : ∀ k, L.Sheaf (μ k)} (H : ∀ k, Above ⊥ (F k) a) : Above ⊥ (sigma F) a := by
  rw [above_iff bot_le, show (⊥ : L.Sheaf (Σ k, μ k)) = Lin.Sub.sigma fun _ => ⊥ by apply GaussianFoundations.Lin.Sub.ext; intro; simp [funext_iff], H1_sigma fun _ => bot_le]
  exact Finset.sum_nonpos fun k _ => (above_iff bot_le).1 (H k)

theorem Above.pi {F : α → L.Sheaf ι} (H : ∀ k, Above ⊥ (F k) a) : Above ⊥ (pi F) a := by
  rw [above_iff bot_le, show (⊥ : L.Sheaf (α × ι)) = Lin.Sub.pi fun _ => ⊥ by apply GaussianFoundations.Lin.Sub.ext; intro; simp [funext_iff], H1_pi fun _ => bot_le]
  exact Finset.sum_nonpos fun k _ => (above_iff bot_le).1 (H k)

end

theorem Above.prod {G : L.Sheaf κ} (H : Above ⊥ F a) (H' : Above ⊥ G a) : Above ⊥ (F.prod G) a := by
  rw [above_iff bot_le] at *
  rw [show (⊥ : L.Sheaf (ι ⊕ κ)) = Lin.Sub.prod ⊥ ⊥ by apply GaussianFoundations.Lin.Sub.ext; intro; simp [funext_iff], H1_prod bot_le bot_le]; linarith

def Law (F' F : L.Sheaf ι) : Measure ℝ := lattice.law F' F

instance : IsFiniteMeasure (Law F' F) := inferInstanceAs (IsFiniteMeasure (lattice.law F' F))

theorem Law_univ (h : F' ≤ F) : (Law F' F).real .univ = rk (sat F) - rk (sat F') := lattice.law_univ (toPair h)

theorem Law_Ici (h : F' ≤ F) (a : ℝ) : (Law F' F).real (.Ici a) = rk (sat (Step F' F a)) - rk (sat F') := by
  rw [Step_eq h]; exact lattice.law_Ici (toPair h) a

variable (h : F ⊓ sheaf (sat F') = F')
include h

theorem integrable_Law : Integrable (fun x => x) (Law F' F) := lattice.integrable_law (toPair (le_of_saturated h)) (toSaturated h)

theorem integral_Law : ∫ x, x ∂Law F' F = height F' - height F :=
  (lattice.integral_law (toPair (le_of_saturated h)) (toSaturated h)).trans (neg_sub_neg ..)

theorem H0_eq_integral (w : ℝ) : H0 F' F w = ∫ x, max (x + w) 0 ∂Law F' F := by
  rw [H0_eq]; exact lattice.h0_eq_integral (toPair (le_of_saturated h)) (toSaturated h) w

theorem H1_eq_integral (w : ℝ) : H1 F' F w = ∫ x, max (-x - w) 0 ∂Law F' F := by
  rw [H1_eq]; exact lattice.h1_eq_integral (toPair (le_of_saturated h)) (toSaturated h) w

end GaussianFoundations.Sheaf
end
end

-- Sheaves/Slopes/Bundles.lean
section
noncomputable section
namespace GaussianFoundations.Sheaf
open Lin.Sub
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {a : ℝ}

section
variable [Core L] {X' X : L.Sub ι}

namespace Pres
variable (p : Pres L ι) {Y : L.Sub p.κ}

theorem sat_push (b : Bdl Y) : sat (p.push Y) = Y.map p.f := sat_val ⟨p.κ, p.V, Y, p.f, p.nonneg, b⟩

theorem rk_push (b : Bdl Y) (l : p.K ≤ Y) (l' : Y ≤ p.X) : rk (sat (p.push Y)) = rk Y - rk p.K := by
  rw [p.sat_push b, ← p.inf_ker l l']; linarith [rk_exact p.f Y]

theorem scales {D} (hD : D = fun k => -p.V k) (h : IsSubbundlePair Y p.X) (k : p.K ≤ Y) : HarderNarasimhanLattice.Scales (hn D) lattice Y p.X p.push 1 := by
  subst hD
  refine .of_h0 h zero_le_one (fun Z b l l' => ⟨trivial, p.push_mono b l, p.push_mono p.bdl l', ?_, ?_⟩) fun w => ?_
  · rw [p.rk_push b (k.trans l) l', p.rk_push h.left k h.le]; ring
  · rw [p.height_push b (k.trans l) l', p.height_push h.left k h.le]; ring
  rw [← H0_eq, one_mul]
  refine H0_le (p.push_mono p.bdl h.le) fun G l (l' : G ≤ p.val) => le_trans ?_ <|
    (hn _).le_h0 h (p.bundle_lift G) (le_inf h.le (map_le_iff.1 (p.sat_push h.left ▸ sat.mono l))) (p.lift_le G) w
  have d := p.height_push (p.bundle_lift G) (p.K_le_lift G) (p.lift_le G)
  have r := p.rk_push (p.bundle_lift G) (p.K_le_lift G) (p.lift_le G)
  rw [p.push_lift] at d; rw [p.sat_push (p.bundle_lift G), p.map_lift l'] at r
  rw [p.rk_push h.left k h.le, p.height_push h.left k h.le, r]
  linarith [height_anti (le_inf l' (le_sheaf_sat G)) (by simp)]

theorem alike {G : L.Sheaf ι} (h : p.val ⊓ sheaf (sat G) = G) : HarderNarasimhanLattice.Alike (hn fun k => -p.V k) lattice (p.lift G) p.X G p.val 1 := by
  have := (p.scales rfl ⟨p.bundle_lift G, p.bdl, p.lift_le G⟩ (p.K_le_lift G)).toAlike
  rwa [p.push_lift, h] at this

end Pres

theorem scales_map_sheaf (f : Mat ι κ) (h : IsSubbundlePair X' X) (k : X ⊓ ker f ≤ X') : HarderNarasimhanLattice.Scales (hn 0) lattice X' X (fun Y => (sheaf Y).map f) 1 := by
  let p : Pres L κ := ⟨ι, fun _ => 0, X, f, fun _ => le_rfl, h.right⟩
  have e : p.push = fun Y : L.Sub ι => (sheaf Y).map f := funext fun Y => congrArg (map f) (inf_eq_left.2 fun _ _ => by simp [p])
  exact e ▸ p.scales (funext fun _ => neg_zero.symm) h k

theorem scales_sheaf (h : IsSubbundlePair X' X) : HarderNarasimhanLattice.Scales (hn 0) lattice X' X sheaf 1 := by
  simpa only [Lin.Sub.map_one] using scales_map_sheaf (1 : Mat ι ι) h (by simp)

theorem H0_sheaf (h : IsSubbundlePair X' X) (w : ℝ) : H0 (sheaf X') (sheaf X) w = h0 X' X w := by rw [H0_eq, (scales_sheaf h).h0_eq, one_mul, h0]
theorem H1_sheaf (h : IsSubbundlePair X' X) (w : ℝ) : H1 (sheaf X') (sheaf X) w = h1 X' X w := by rw [H1_eq, (scales_sheaf h).toAlike.h1_eq, one_mul, h1]
theorem H0_bot_sheaf (h : Bdl X) (w : ℝ) : H0 ⊥ (sheaf X) w = h0 ⊥ X w := by simpa using H0_sheaf (isSubbundlePair_bot h) w
theorem H1_bot_sheaf (h : Bdl X) (w : ℝ) : H1 ⊥ (sheaf X) w = h1 ⊥ X w := by simpa using H1_sheaf (isSubbundlePair_bot h) w
theorem Law_sheaf (h : IsSubbundlePair X' X) : Law (sheaf X') (sheaf X) = slopes X' X := by simpa [Law] using (scales_sheaf h).toAlike.law_eq

theorem Step_sheaf (h : IsSubbundlePair X' X) (a : ℝ) : Step (sheaf X') (sheaf X) a = sheaf (step X' X a) := by
  rw [Step_eq (sheaf_mono h.right h.le)]; exact (scales_sheaf h).step_eq a

theorem below_sheaf (h : IsSubbundlePair X' X) : Below (sheaf X') (sheaf X) a ↔ SlopesLe 0 X' X a :=
  below_eq.trans ⟨((scales_sheaf h).toAlike.symm one_ne_zero).le, (scales_sheaf h).toAlike.le⟩

theorem above_sheaf (h : IsSubbundlePair X' X) : Above (sheaf X') (sheaf X) a ↔ SlopesGe 0 X' X a :=
  above_eq.trans ⟨((scales_sheaf h).toAlike.symm one_ne_zero).ge, (scales_sheaf h).toAlike.ge⟩

variable (f : Mat ι κ) (h : Bdl X)
include h

private theorem subq_inf_ker : IsSubbundlePair (X ⊓ ker f) X := ⟨by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), h, inf_le_left⟩
private theorem sheaf_inf_ker : sheaf X ⊓ ker f = sheaf (X ⊓ ker f) := by rw [sheaf_inf h (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), sheaf_ker]

theorem H0_map_sheaf (w : ℝ) : H0 ⊥ ((sheaf X).map f) w = h0 (X ⊓ ker f) X w := by rw [H0_map, sheaf_inf_ker f h, H0_sheaf (subq_inf_ker f h)]
theorem H1_map_sheaf (w : ℝ) : H1 ⊥ ((sheaf X).map f) w = h1 (X ⊓ ker f) X w := by rw [H1_map, sheaf_inf_ker f h, H1_sheaf (subq_inf_ker f h)]

theorem Step_map_sheaf (a : ℝ) : Step ⊥ ((sheaf X).map f) a = (sheaf (step (X ⊓ ker f) X a)).map f := by
  rw [Step_map, sheaf_inf_ker f h, Step_sheaf (subq_inf_ker f h)]

omit h in
theorem images_Step {P : Class L} (hP : ∀ {ι : Type} [Finite ι] {Y' Y : L.Sub ι}, IsSubbundlePair Y' Y → P Y' → P Y → P (step Y' Y a))
    {F' F : L.Sheaf ι} (l : F' ≤ F) (h' : P (sat F')) (h : images P F) : images P (Step F' F a) := by
  obtain ⟨κ, _, X, f, hX, b, rfl⟩ := h
  have s : IsSubbundlePair (X ⊓ (sat F').comap f) X := ⟨Bdl.inf b (Bdl.comap (isBundle_sat _)), b, inf_le_left⟩
  refine ⟨κ, ‹_›, _, f, hP s (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) hX, bundle_step s a, ?_⟩
  have e := (scales_map_sheaf f s (inf_le_inf_left _ (comap_mono f bot_le))).step_eq a
  rw [sheaf_inf b (Bdl.comap (isBundle_sat _)), sheaf_comap _ (isBundle_sat _), map_inf_comap, ← Step_eq inf_le_left] at e
  refine e.symm.trans (le_antisymm ?_ (Step_mono l inf_le_left (le_inf l (le_sheaf_sat _)) le_rfl a))
  refine (above_Step inf_le_left a).le_Step l (le_Step inf_le_left a) ?_ (Step_le inf_le_left a)
  rw [← Step_saturated l]; exact inf_le_inf_left _ (sheaf_mono (isBundle_sat _) (sat.mono (le_Step l a)))

end

variable [Moves L] {F' F : L.Sheaf ι} {S : Set Site}

@[simp] theorem H0_move (g) (F' F : L.Sheaf ι) (w : ℝ) : H0 (move g F') (move g F) w = H0 F' F w := by
  have s : Function.Surjective fun G : L.Sheaf ι => move g G := fun G => ⟨_, move_move_inv g G⟩
  unfold H0; congr 1; ext; rw [Set.mem_image, s.exists]; simp

@[simp] theorem H1_move (g) (F' F : L.Sheaf ι) (w : ℝ) : H1 (move g F') (move g F) w = H1 F' F w := by simp [H1]

@[simp] theorem above_move {g} : Above (move g F') (move g F) a ↔ Above F' F a := by
  have s : Function.Surjective fun G : L.Sheaf ι => move g G := fun G => ⟨_, move_move_inv g G⟩
  rw [Above, s.forall]; simp [Above]

@[simp] theorem below_move {g} : Below (move g F') (move g F) a ↔ Below F' F a := by
  have s : Function.Surjective fun G : L.Sheaf ι => move g G := fun G => ⟨_, move_move_inv g G⟩
  rw [Below, s.forall]; simp [Below]

theorem move_Step (g) (F' F : L.Sheaf ι) (a : ℝ) : move g (Step F' F a) = Step (move g F') (move g F) a := by
  have le g {F' F : L.Sheaf ι} (h : F' ≤ F) : move g (Step F' F a) ≤ Step (move g F') (move g F) a :=
    (above_move.2 (above_Step h a)).le_Step (move_le_move.2 h) (move_le_move.2 (le_Step h a)) (le_Step (move_le_move.2 h) a)
      (move_le_move.2 (Step_le h a))
  have junk {F' F : L.Sheaf ι} (h : ¬F' ≤ F) : Step F' F a = F' := dite_eq_right fun ⟨_, H⟩ => h (H.1.1.trans H.1.2.1)
  by_cases h : F' ≤ F
  · exact (le g h).antisymm ((move_le_move (g := g⁻¹)).1 (by simpa only [move_inv_move] using le g⁻¹ ((move_le_move (g := g)).2 h)))
  · rw [junk h, junk (by simpa using h)]

protected theorem Lies.Step (h' : Lies S F') (h : Lies S F) (a : ℝ) : Lies S (Step F' F a) := by
  obtain ⟨T, l, c, e⟩ := h; obtain ⟨T', l', c', e'⟩ := h'
  exact ⟨T ∪ T', Set.union_subset l l', c.union c', fun g hg => by
    rw [move_Step, e g fun s h => hg s (.inl h), e' g fun s h => hg s (.inr h)]⟩

end GaussianFoundations.Sheaf
end
end

-- Flag/Tails.lean
section
noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology
variable {Ω : Type*} [MeasurableSpace Ω]

theorem tendsto_real {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] (μ : Measure Ω) [IsFiniteMeasure μ]
    {S : ι → Set Ω} {T : Set Ω} (hS : ∀ i, MeasurableSet (S i)) (h : ∀ x, ∀ᶠ i in l, x ∈ S i ↔ x ∈ T) :
    Tendsto (fun i => μ.real (S i)) l (𝓝 (μ.real T)) :=
  (ENNReal.tendsto_toReal (by finiteness)).comp (tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure l μ hS h)

theorem eventually_le_iff (t x : ℝ) : ∀ᶠ s in 𝓝[≤] t, s ≤ x ↔ t ≤ x := by
  obtain h | h := le_or_gt t x
  · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≤ t) using iff_of_true (hs.trans h) h
  · filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds h)] with s (hs : x < s) using iff_of_false hs.not_ge h.not_ge

section
variable (μ : Measure ℝ) [IsFiniteMeasure μ]

theorem tail_atTop : Tendsto (fun t => μ.real (Ici t)) atTop (𝓝 0) := by
  simpa using tendsto_real (l := atTop) (T := ∅) μ (fun t : ℝ => measurableSet_Ici (a := t)) fun x =>
    (eventually_gt_atTop x).mono (by simp)

theorem tail_atBot : Tendsto (fun t => μ.real (Ici t)) atBot (𝓝 (μ.real univ)) :=
  tendsto_real μ (fun _ => measurableSet_Ici) fun x => (eventually_le_atBot x).mono (by simp)

theorem tail_left (t : ℝ) : Tendsto (fun t => μ.real (Ici t)) (𝓝[≤] t) (𝓝 (μ.real (Ici t))) :=
  tendsto_real μ (fun _ => measurableSet_Ici) (eventually_le_iff t)

theorem ext_tail (ν : Measure ℝ) [IsFiniteMeasure ν] (h : ∀ t, μ.real (Ici t) = ν.real (Ici t)) : μ = ν :=
  Measure.ext_of_Ici _ _ fun t => (measureReal_eq_measureReal_iff).1 (h t)

end

theorem exists_tail {F : ℝ → ℝ} {m : ℝ} (anti : Antitone F) (left : ∀ t, Tendsto F (𝓝[≤] t) (𝓝 (F t)))
    (top : Tendsto F atTop (𝓝 0)) (bot : Tendsto F atBot (𝓝 m)) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ∀ t, μ.real (Ici t) = F t := by
  let G : StieltjesFunction ℝ := ⟨fun t => F (-t), fun a b h => anti (neg_le_neg h), fun t =>
    ContinuousWithinAt.comp (t := Iic (-t)) (left (-t)) continuous_neg.continuousWithinAt fun s h => neg_le_neg (α := ℝ) h⟩
  have h0 : Tendsto G atBot (𝓝 0) := top.comp tendsto_neg_atBot_atTop
  have := G.isFiniteMeasure h0 (bot.comp tendsto_neg_atTop_atBot)
  refine ⟨G.measure.map fun t => -t, inferInstance, fun t => ?_⟩
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, neg_preimage, neg_Ici, Measure.real, G.measure_Iic h0]
  simpa [G] using anti.le_of_tendsto top t

theorem exists_tail_le (μ : Measure ℝ) [IsFiniteMeasure μ] {F : ℝ → ℝ} (anti : Antitone F)
    (h : ∀ s t, s ≤ t → F s - F t ≤ μ.real (Ici s) - μ.real (Ici t)) (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ μ.real (Ici t)) :
    ∃ ν ≤ μ, ∀ t, ν.real (Ici t) = F t := by
  have key {F : ℝ → ℝ} (anti : Antitone F) (h : ∀ s t, s ≤ t → F s - F t ≤ μ.real (Ici s) - μ.real (Ici t)) (h0 : ∀ t, 0 ≤ F t)
      (h1 : ∀ t, F t ≤ μ.real (Ici t)) : ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ∀ t, ν.real (Ici t) = F t := by
    refine exists_tail anti (fun t => ?_) (squeeze_zero h0 h1 (tail_atTop μ))
      (tendsto_atBot_ciSup anti ⟨μ.real univ, forall_mem_range.2 fun t => (h1 t).trans (measureReal_mono (subset_univ _))⟩)
    rw [← tendsto_sub_nhds_zero_iff]
    exact squeeze_zero' (eventually_nhdsWithin_of_forall fun s hs => sub_nonneg.2 (anti hs))
      (eventually_nhdsWithin_of_forall fun s hs => h s t hs) (tendsto_sub_nhds_zero_iff.2 (tail_left μ t))
  obtain ⟨ν, _, e⟩ := key anti h h0 h1
  obtain ⟨ρ, _, e'⟩ := key (F := fun t => μ.real (Ici t) - F t) (fun s t l => by linarith [h s t l])
    (fun s t l => by linarith [anti l]) (fun t => by linarith [h1 t]) (fun t => by linarith [h0 t])
  refine ⟨ν, ?_, e⟩
  rw [ext_tail μ (ν + ρ) fun t => by rw [measureReal_add_apply, e, e']; ring]
  exact Measure.le_add_right le_rfl

theorem le_of_tail (ν μ : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ s t, s ≤ t → ν.real (Ici s) - ν.real (Ici t) ≤ μ.real (Ici s) - μ.real (Ici t)) : ν ≤ μ := by
  obtain ⟨ρ, l, e⟩ := exists_tail_le μ (F := fun t => ν.real (Ici t)) (fun s t l => measureReal_mono (Ici_subset_Ici.2 l)) h
    (by simp) fun s => by
      simpa using le_of_tendsto_of_tendsto ((tail_atTop ν).const_sub _) ((tail_atTop μ).const_sub _) ((eventually_ge_atTop s).mono (h s))
  have := isFiniteMeasure_of_le μ l
  rwa [← ext_tail ρ ν e]

theorem exists_var (P : Measure Ω) [IsFiniteMeasure P] {S : ℚ → Set Ω} (hS : ∀ q, MeasurableSet (S q))
    (anti : ∀ q r, q ≤ r → ∀ᵐ ω ∂P, ω ∈ S r → ω ∈ S q) (top : Tendsto (fun q => P.real (S q)) atTop (𝓝 0))
    (bot : Tendsto (fun q => P.real (S q)) atBot (𝓝 (P.real univ))) :
    ∃ Z : Ω → ℝ, Measurable Z ∧ ∀ᵐ ω ∂P, ∀ q : ℚ, (ω ∈ S q → q ≤ Z ω) ∧ (q < Z ω → ω ∈ S q) := by
  classical
  let Z (ω) : EReal := ⨆ q, if ω ∈ S q then ((q : ℝ) : EReal) else ⊥
  refine ⟨fun ω => (Z ω).toReal, (Measurable.iSup fun q => Measurable.ite (hS q) measurable_const measurable_const).ereal_toReal, ?_⟩
  have h1 : ∀ᵐ ω ∂P, ∃ q, ω ∉ S q := (measureReal_eq_zero_iff).1 <|
    le_antisymm (ge_of_tendsto' top fun q => measureReal_mono fun ω h => by_contra fun n => h ⟨q, n⟩) (by simp)
  have h2 : ∀ᵐ ω ∂P, ∃ q, ω ∈ S q := (measureReal_eq_zero_iff).1 <| by
    refine le_antisymm ((ge_of_tendsto' (bot.const_sub (P.real univ)) fun q => ?_).trans (by simp)) (by simp)
    rw [← measureReal_compl (hS q)]; exact measureReal_mono fun ω h n => h ⟨q, n⟩
  have h3 : ∀ᵐ ω ∂P, ∀ q r, q ≤ r → ω ∈ S r → ω ∈ S q :=
    ae_all_iff.2 fun q => ae_all_iff.2 fun r => ae_all_iff.2 (anti q r)
  filter_upwards [h1, h2, h3] with ω ⟨a, ha⟩ ⟨b, hb⟩ h q
  have lo q (hq : ω ∈ S q) : ((q : ℝ) : EReal) ≤ Z ω := le_iSup_of_le q (by simp [hq])
  have hi q (hq : ω ∉ S q) : Z ω ≤ ((q : ℝ) : EReal) := iSup_le fun r => by
    split_ifs with hr
    · exact_mod_cast le_of_not_ge fun l => hq (h q r l hr)
    · simp
  have e := EReal.coe_toReal (ne_top_of_le_ne_top (by simp) (hi a ha)) (ne_bot_of_le_ne_bot (by simp) (lo b hb))
  rw [← e] at lo hi
  exact ⟨fun hq => EReal.coe_le_coe_iff.1 (lo q hq), fun l => by_contra fun hq => l.not_ge (EReal.coe_le_coe_iff.1 (hi q hq))⟩

theorem exists_plane (μ : Measure ℝ) [IsFiniteMeasure μ] {ν : ℝ → Measure ℝ} (le : ∀ t, ν t ≤ μ) (anti : Antitone ν)
    (top : Tendsto (fun t => (ν t).real univ) atTop (𝓝 0)) (bot : Tendsto (fun t => (ν t).real univ) atBot (𝓝 (μ.real univ)))
    (left : ∀ s t, Tendsto (fun t => (ν t).real (Ici s)) (𝓝[≤] t) (𝓝 ((ν t).real (Ici s)))) :
    ∃ J : Measure (ℝ × ℝ), J.map Prod.fst = μ ∧ ∀ s t, J.real (Ici s ×ˢ Ici t) = (ν t).real (Ici s) := by
  have fin t := isFiniteMeasure_of_le μ (le t)
  let U := volume.restrict (Ioc (0 : ℝ) 1)
  have : IsProbabilityMeasure U := ⟨by simp [U]⟩
  let P := μ.prod U
  let S (q : ℚ) : Set (ℝ × ℝ) := {p | ENNReal.ofReal p.2 ≤ (ν q).rnDeriv μ p.1}
  have hS q : MeasurableSet (S q) := measurableSet_le (by fun_prop) (by fun_prop)
  have key q {A} (hA : MeasurableSet A) : P.real (S q ∩ A ×ˢ univ) = (ν q).real A := by
    unfold Measure.real; congr 1
    rw [← Measure.restrict_apply (hS q), ← Measure.prod_restrict, Measure.prod_apply (hS q), Measure.restrict_univ,
      ← Measure.setLIntegral_rnDeriv' (le q).absolutelyContinuous hA]
    refine lintegral_congr_ae (ae_restrict_of_ae ((Measure.rnDeriv_le_one_of_le (le q)).mono fun x (h : _ ≤ (1 : ENNReal)) => ?_))
    have n := ne_top_of_le_ne_top ENNReal.one_ne_top h
    have e : Prod.mk x ⁻¹' S q = Iic ((ν q).rnDeriv μ x).toReal := by ext; exact ENNReal.ofReal_le_iff_le_toReal n
    dsimp only
    rw [e, Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioc_of_le (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top h)]
    simp [n]
  have tot q : P.real (S q) = (ν q).real univ := by simpa using key q .univ
  have hP : P.real univ = μ.real univ := by rw [← univ_prod_univ, measureReal_prod_prod]; simp
  obtain ⟨Z, mZ, hZ⟩ := exists_var P hS (fun q r l => by
      have : (ν r).rnDeriv μ ≤ᵐ[μ] (ν q).rnDeriv μ := ae_le_of_forall_setLIntegral_le_of_sigmaFinite (by fun_prop) fun A _ _ => by
        simp only [Measure.setLIntegral_rnDeriv (le _).absolutelyContinuous]; exact anti (by exact_mod_cast l) A
      exact (Measure.quasiMeasurePreserving_fst.ae this).mono fun p h h' => le_trans h' h)
    (by simp only [tot]; exact top.comp (tendsto_ratCast_atTop_iff.2 tendsto_id))
    (by simp only [tot, hP]; exact bot.comp (tendsto_ratCast_atBot_iff.2 tendsto_id))
  have m : Measurable fun p : ℝ × ℝ => (p.1, Z p) := by fun_prop
  refine ⟨P.map fun p => (p.1, Z p), ?_, fun s t => ?_⟩
  · rw [Measure.map_map measurable_fst m]; exact Measure.fst_prod
  rw [map_measureReal_apply m (by measurability)]
  have sub : 𝓝[<] t ≤ 𝓝[≤] t := nhdsWithin_mono _ Iio_subset_Iic_self
  apply le_antisymm
  · refine ge_of_tendsto ((left s t).mono_left sub) (eventually_nhdsWithin_of_forall fun u hu => ?_)
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (mem_Iio.1 hu)
    refine le_trans ?_ (ENNReal.toReal_mono (by finiteness) (anti h1.le (Ici s)))
    rw [← Measure.real, ← key q measurableSet_Ici]
    exact ENNReal.toReal_mono (by finiteness) (measure_mono_ae (hZ.mono fun p h hp => ⟨(h q).2 (h2.trans_le hp.2), hp.1, trivial⟩))
  · have := tendsto_real (l := 𝓝[≤] t) P (S := fun t => (fun p => (p.1, Z p)) ⁻¹' Ici s ×ˢ Ici t)
      (T := (fun p => (p.1, Z p)) ⁻¹' Ici s ×ˢ Ici t) (fun _ => m (by measurability))
      fun p => (eventually_le_iff t (Z p)).mono fun _ h => and_congr .rfl h
    refine ge_of_tendsto (this.mono_left sub) (eventually_nhdsWithin_of_forall fun u hu => ?_)
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (mem_Iio.1 hu)
    refine (ENNReal.toReal_mono (by finiteness) (anti h2.le (Ici s))).trans ?_
    rw [← Measure.real, ← key q measurableSet_Ici]
    exact ENNReal.toReal_mono (by finiteness) (measure_mono_ae (hZ.mono fun p h hp => ⟨hp.2.1, h1.le.trans ((h q).1 hp.1)⟩))

theorem quadrant_atBot (J : Measure (ℝ × ℝ)) [IsFiniteMeasure J] (t : ℝ) :
    Tendsto (fun s => J.real (Ici s ×ˢ Ici t)) atBot (𝓝 ((J.map Prod.snd).real (Ici t))) := by
  rw [map_measureReal_apply measurable_snd measurableSet_Ici]
  exact tendsto_real J (fun _ => by measurability) fun x => (eventually_le_atBot x.1).mono fun _ h => and_iff_right h

theorem ext_quadrant (J K : Measure (ℝ × ℝ)) [IsFiniteMeasure J] [IsFiniteMeasure K]
    (h : ∀ s t, J.real (Ici s ×ˢ Ici t) = K.real (Ici s ×ˢ Ici t)) : J = K := by
  have e := (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ici ℝ)).symm
  have c : IsCountablySpanning (range (Ici : ℝ → _)) :=
    ⟨fun n => Ici (-n), fun _ => mem_range_self _, iUnion_eq_univ_iff.2 fun x => (exists_nat_ge (-x)).imp fun _ => neg_le.1⟩
  refine ext_of_generate_finite _ (generateFrom_eq_prod e e c c).symm (isPiSystem_Ici.prod isPiSystem_Ici) ?_ ?_
  · rintro _ ⟨_, ⟨s, rfl⟩, _, ⟨t, rfl⟩, rfl⟩; exact (measureReal_eq_measureReal_iff).1 (h s t)
  · have := ext_tail (J.map Prod.snd) (K.map Prod.snd) fun t =>
      tendsto_nhds_unique (quadrant_atBot J t) (by simpa only [h] using quadrant_atBot K t)
    simpa [Measure.map_apply measurable_snd] using congrArg (· univ) this

end GaussianFoundations.Flag
end
end

-- Flag/JointLaw.lean
section
noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
variable (y z : Flag α)

theorem tendsto_atTop : Tendsto y atTop (𝓝 ⊥) :=
  tendsto_iff_dist_tendsto_zero.2 (by simpa [dist_eq_rk] using tail_atTop y.law)

theorem tendsto_atBot : Tendsto y atBot (𝓝 ⊤) :=
  tendsto_iff_dist_tendsto_zero.2 (by simpa [dist_eq_rk] using (tail_atBot y.law).const_sub (rk (⊤ : α)))

theorem tendsto_left (t : ℝ) : Tendsto y (𝓝[≤] t) (𝓝 (y t)) :=
  tendsto_iff_dist_tendsto_zero.2 <| (tendsto_sub_nhds_zero_iff.2 (tail_left y.law t)).congr' <|
    eventually_nhdsWithin_of_forall fun s h => by simp [dist_eq_rk, y.antitone h]

theorem tendsto_lt (t : ℝ) : Tendsto y (𝓝[<] t) (𝓝 (y t)) := (y.tendsto_left t).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)

theorem tendsto_rk {ι : Type*} {l : Filter ι} {f : ι → α} {a : α} (h : Tendsto f l (𝓝 a)) :
    Tendsto (fun i => rk (f i)) l (𝓝 (rk a)) := (continuous_rk.tendsto a).comp h

theorem rk_le_top (a : α) : rk a ≤ rk (⊤ : α) := rk_mono le_top

theorem in_of_dense {P : α → Prop} (hP : IsClosed {a | P a}) (h : Dense {t | P (y t)}) : y.In P := fun t =>
  hP.mem_of_frequently_of_tendsto ((nhdsLT_basis t).frequently_iff.2 fun _ l => (h.exists_between l).imp fun _ => And.symm) (y.tendsto_lt t)

theorem in_of_ae {P : α → Prop} (hP : IsClosed {a | P a}) (h : ∀ᵐ t, P (y t)) : y.In P := y.in_of_dense hP (Measure.dense_of_ae h)

variable {y z} in
theorem le_of_lt_steps (h : ∀ s t, s < t → y t ≤ z s) : y ≤ z := fun t =>
  ge_of_tendsto (z.tendsto_lt t) (eventually_nhdsWithin_of_forall fun s => h s t)

variable {y z} in
theorem le_of_dense (h : Dense {t | y t ≤ z t}) : y ≤ z := le_of_lt_steps fun _ _ l =>
  let ⟨_, e, a, b⟩ := h.exists_between l
  (y.antitone b.le).trans (le_trans e (z.antitone a.le))

variable {y z} in
theorem ext_ae (h : ∀ᵐ t, y t = z t) : y = z :=
  (le_of_dense (Measure.dense_of_ae (h.mono fun _ => Eq.le))).antisymm (le_of_dense (Measure.dense_of_ae (h.mono fun _ => Eq.ge)))

theorem law_eq {μ : Measure ℝ} [IsFiniteMeasure μ] (h : ∀ t, μ.real (Ici t) = rk (y t)) : y.law = μ := ext_tail _ _ (by simp [h])

@[simp] theorem law_Iio (t : ℝ) : y.law.real (Iio t) = rk (⊤ : α) - rk (y t) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici]; simp

theorem law_Ico {s t : ℝ} (h : s ≤ t) : y.law.real (Ico s t) = rk (y s) - rk (y t) := by
  rw [← Ici_sdiff_Ici, measureReal_sdiff (Ici_subset_Ici.2 h) measurableSet_Ici]; simp

theorem rectangle {a b c d : α} (h : a ≤ b) (h' : c ≤ d) : rk (b ⊓ c) - rk (a ⊓ c) ≤ rk (b ⊓ d) - rk (a ⊓ d) := by
  have := excess_mono₃ (inf_le_inf_left b h') (le_refl a)
  rwa [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, show b ⊓ c ⊓ a = a ⊓ c by order, show b ⊓ d ⊓ a = a ⊓ d by order] at this

theorem isJoint : IsJoint y z (joint y z) := Classical.epsilon_spec <| by
  choose ν le e using fun t => exists_tail_le y.law (F := fun s => rk (y s ⊓ z t)) (fun a b h => by dsimp only; apply rk_mono; gcongr; exact y.antitone h)
    (fun a b h => by simpa using rectangle (y.antitone h) (le_top (a := z t))) (by simp) (fun s => by simpa using rk_mono inf_le_left)
  have fin t := isFiniteMeasure_of_le _ (le t)
  have tot t : (ν t).real univ = rk (z t) := tendsto_nhds_unique (tail_atBot (ν t)) <| by
    simpa [e] using tendsto_rk (y.tendsto_atBot.inf_nhds (tendsto_const_nhds (x := z t)))
  obtain ⟨J, h1, h2⟩ := exists_plane y.law le
    (fun s t h => le_of_tail _ _ fun a b l => by simpa only [e] using rectangle (y.antitone l) (z.antitone h))
    (by simpa [tot] using tail_atTop z.law) (by simpa [tot] using tail_atBot z.law)
    (fun s t => by simpa only [e] using tendsto_rk (tendsto_const_nhds.inf_nhds (z.tendsto_left t)))
  exact ⟨J, h1, fun s t => by rw [h2, e]⟩

@[simp] theorem joint_fst : (joint y z).map Prod.fst = y.law := (isJoint y z).fst
theorem joint_quadrant (s t : ℝ) : (joint y z).real (Ici s ×ˢ Ici t) = rk (y s ⊓ z t) := (isJoint y z).quadrant s t

instance : IsFiniteMeasure (joint y z) := ⟨by
  rw [← preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst .univ, joint_fst]; finiteness⟩

@[simp] theorem joint_snd : (joint y z).map Prod.snd = z.law := .symm <| z.law_eq fun t => tendsto_nhds_unique (quadrant_atBot _ t) <| by
  simpa only [joint_quadrant, top_inf_eq] using tendsto_rk (y.tendsto_atBot.inf_nhds (tendsto_const_nhds (x := z t)))

theorem joint_eq {J : Measure (ℝ × ℝ)} [IsFiniteMeasure J] (h : ∀ s t, J.real (Ici s ×ˢ Ici t) = rk (y s ⊓ z t)) : joint y z = J :=
  ext_quadrant _ _ fun s t => by rw [h, joint_quadrant]

theorem joint_eq_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ × ℝ} (m : Measurable f)
    (h : ∀ s t, P.real {ω | s ≤ (f ω).1 ∧ t ≤ (f ω).2} = rk (y s ⊓ z t)) : joint y z = P.map f :=
  joint_eq y z fun s t => by rw [map_measureReal_apply m (by measurability)]; exact h s t

@[simp] theorem joint_univ : (joint y z).real univ = rk (⊤ : α) := by
  rw [← y.law_univ, ← joint_fst y z, map_measureReal_apply measurable_fst .univ]; rfl
@[simp] theorem joint_left (t : ℝ) : (joint y z).real {p | t ≤ p.1} = rk (y t) := by
  rw [← y.law_Ici, ← joint_fst y z, map_measureReal_apply measurable_fst measurableSet_Ici]; rfl
@[simp] theorem joint_right (t : ℝ) : (joint y z).real {p | t ≤ p.2} = rk (z t) := by
  rw [← z.law_Ici, ← joint_snd y z, map_measureReal_apply measurable_snd measurableSet_Ici]; rfl
@[simp] theorem joint_and (s t : ℝ) : (joint y z).real {p | s ≤ p.1 ∧ t ≤ p.2} = rk (y s ⊓ z t) := joint_quadrant y z s t

@[simp] theorem joint_or (s t : ℝ) : (joint y z).real {p | s ≤ p.1 ∨ t ≤ p.2} = rk (y s ⊔ z t) := by
  have := measureReal_union_add_inter (μ := joint y z) (s := {p | s ≤ p.1}) (t := {p | t ≤ p.2}) (by measurability)
  rw [← ofPred_or, ← ofPred_and, joint_and, joint_left, joint_right] at this
  linarith [rk_sup_add_inf (y s) (z t)]

@[simp] theorem joint_real_eq_excess (s t : ℝ) : (joint y z).real {p | s ≤ p.1 ∧ p.2 < t} = exc (y s) (z t) := by
  rw [exc, ← joint_or, ← joint_right y z, ← measureReal_sdiff (by exact fun _ => Or.inr) (by measurability)]; congr 1; ext; simp; grind

theorem joint_swap : joint z y = (joint y z).map Prod.swap :=
  joint_eq_map _ _ measurable_swap fun s t => by rw [inf_comm, ← joint_and]; simp only [and_comm, Prod.swap]

theorem joint_self : joint y y = y.law.map fun x => (x, x) :=
  joint_eq_map _ _ (by fun_prop) fun s t => by rw [← y.antitone.map_sup, ← law_Ici, ← Ici_inter_Ici]; rfl

theorem integral_fst (f : ℝ → ℝ) (hf : Measurable f := by fun_prop) : ∫ p, f p.1 ∂joint y z = ∫ x, f x ∂y.law := by
  rw [← joint_fst y z, integral_map (by fun_prop) hf.aestronglyMeasurable]
theorem integral_snd (f : ℝ → ℝ) (hf : Measurable f := by fun_prop) : ∫ p, f p.2 ∂joint y z = ∫ x, f x ∂z.law := by
  rw [← joint_snd y z, integral_map (by fun_prop) hf.aestronglyMeasurable]
theorem integral_swap (f : ℝ × ℝ → ℝ) : ∫ p, f p ∂joint z y = ∫ p, f (p.2, p.1) ∂joint y z := by
  rw [joint_swap y z]; exact integral_map_equiv MeasurableEquiv.prodComm f

theorem ae_fst {P : ℝ → Prop} (h : ∀ᵐ x ∂y.law, P x) : ∀ᵐ p ∂joint y z, P p.1 := ae_of_ae_map (by fun_prop) (by rwa [joint_fst])
theorem ae_snd {P : ℝ → Prop} (h : ∀ᵐ x ∂z.law, P x) : ∀ᵐ p ∂joint y z, P p.2 := ae_of_ae_map (by fun_prop) (by rwa [joint_snd])

theorem memLp_fst : MemLp (fun p => p.1) 2 (joint y z) := y.memLp.comp_measurePreserving ⟨measurable_fst, joint_fst y z⟩
theorem memLp_snd : MemLp (fun p => p.2) 2 (joint y z) := z.memLp.comp_measurePreserving ⟨measurable_snd, joint_snd y z⟩
theorem integrable_fst : Integrable (fun p => p.1) (joint y z) := (memLp_fst y z).integrable one_le_two
theorem integrable_snd : Integrable (fun p => p.2) (joint y z) := (memLp_snd y z).integrable one_le_two
theorem integrable_mul : Integrable (fun p => p.1 * p.2) (joint y z) := (memLp_fst y z).integrable_mul (memLp_snd y z)
theorem memLp_sub : MemLp (fun p => p.1 - p.2) 2 (joint y z) := (memLp_fst y z).sub (memLp_snd y z)
theorem memLp_add : MemLp (fun p => p.1 + p.2) 2 (joint y z) := (memLp_fst y z).add (memLp_snd y z)

@[simp] theorem mean_fst : ∫ p, p.1 ∂joint y z = y.mean := integral_fst y z fun x => x
@[simp] theorem mean_snd : ∫ p, p.2 ∂joint y z = z.mean := integral_snd y z fun x => x

@[simp] protected theorem norm_nonneg : 0 ≤ ‖y‖ := Real.sqrt_nonneg _
theorem norm_sq : ‖y‖ ^ 2 = ∫ x, x ^ 2 ∂y.law := Real.sq_sqrt (by positivity)

theorem integral_quad {F : ℝ × ℝ → ℝ} (a b c d e f : ℝ)
    (h : ∀ u v, F (u, v) = a * u ^ 2 + b * (u * v) + c * v ^ 2 + d * u + e * v + f := by intros; dsimp only; ring) :
    ∫ p, F p ∂joint y z = a * ‖y‖ ^ 2 + b * pair y z + c * ‖z‖ ^ 2 + d * y.mean + e * z.mean + rk (⊤ : α) * f := by
  have := (memLp_fst y z).integrable_sq; have := (memLp_snd y z).integrable_sq
  have := integrable_fst y z; have := integrable_snd y z; have := integrable_mul y z
  rw [show F = _ from funext fun p => h p.1 p.2]
  rw [integral_add, integral_add, integral_add, integral_add, integral_add]
  · simp [integral_const_mul, norm_sq, integral_fst y z (· ^ 2), integral_snd y z (· ^ 2), pair]
  all_goals repeat' first | exact integrable_const _ | exact Integrable.const_mul ‹_› _ | apply Integrable.add

theorem pair_comm : pair y z = pair z y := by simp only [pair, integral_swap y z, mul_comm]
@[simp] theorem pair_self : pair y y = ‖y‖ ^ 2 := by
  rw [pair, joint_self, integral_map (by fun_prop) (by fun_prop), norm_sq]; simp only [sq]

@[simp] theorem d2_nonneg : 0 ≤ d2 y z := Real.sqrt_nonneg _
theorem d2_sq_eq_integral : d2 y z ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂joint y z := Real.sq_sqrt (by positivity)
theorem d2_sq : d2 y z ^ 2 = ‖y‖ ^ 2 - 2 * pair y z + ‖z‖ ^ 2 := by rw [d2_sq_eq_integral, integral_quad y z 1 (-2) 1 0 0 0]; ring
theorem d2_eq : d2 y z = √(‖y‖ ^ 2 - 2 * pair y z + ‖z‖ ^ 2) := by simp [← d2_sq]
theorem d2_comm : d2 y z = d2 z y := by rw [d2_eq, d2_eq, pair_comm]; ring_nf
@[simp] theorem d2_self : d2 y y = 0 := by rw [d2_eq, pair_self]; ring_nf; simp

theorem sq_le_of_quad {a b c : ℝ} (h : ∀ t, 0 ≤ a * t ^ 2 - 2 * b * t + c) : b ^ 2 ≤ a * c := by
  have := discrim_le_zero (a := a) (b := -2 * b) (c := c) fun t => by linarith [h t]
  unfold discrim at this; linarith

theorem abs_pair_le : |pair y z| ≤ ‖y‖ * ‖z‖ := by
  refine abs_le_of_sq_le_sq (mul_pow ‖y‖ ‖z‖ 2 ▸ sq_le_of_quad fun t => ?_) (mul_nonneg y.norm_nonneg z.norm_nonneg)
  have : 0 ≤ ∫ p, (t * p.1 - p.2) ^ 2 ∂joint y z := by positivity
  rw [integral_quad y z (t ^ 2) (-2 * t) 1 0 0 0] at this; linarith

theorem pair_le : pair y z ≤ ‖y‖ * ‖z‖ := (le_abs_self _).trans (abs_pair_le y z)

theorem mean_sq_le : y.mean ^ 2 ≤ rk (⊤ : α) * ‖y‖ ^ 2 := sq_le_of_quad fun t => by
  have : 0 ≤ ∫ p, (p.1 - t) ^ 2 ∂joint y y := by positivity
  rw [integral_quad y y 1 0 0 (-2 * t) 0 (t ^ 2)] at this; linarith

theorem abs_norm_sub_le : |‖y‖ - ‖z‖| ≤ d2 y z := abs_le_of_sq_le_sq (by rw [d2_sq]; linarith [pair_le y z]) (by simp)

variable {y z}

theorem step_le_iff {s t : ℝ} : y s ≤ z t ↔ ∀ᵐ p ∂joint y z, s ≤ p.1 → t ≤ p.2 := by
  rw [← excess_eq_zero₂, ← joint_real_eq_excess, measureReal_eq_zero_iff, ae_iff]; simp

theorem le_iff_ae : y ≤ z ↔ ∀ᵐ p ∂joint y z, p.1 ≤ p.2 :=
  ⟨fun h => (ae_all_iff.2 fun q : ℚ => step_le_iff.1 (h q)).mono fun _ h => le_of_forall_rat_lt_imp_le fun q l => h q l.le,
    fun h _ => step_le_iff.2 (h.mono fun _ h l => l.trans h)⟩

theorem mean_mono (h : y ≤ z) : y.mean ≤ z.mean := by
  simpa using integral_mono_ae (integrable_fst y z) (integrable_snd y z) (le_iff_ae.1 h)

theorem eq_of_ae (h : ∀ᵐ p ∂joint y z, p.1 = p.2) : y = z := ext fun t =>
  eq_of_le_of_rk_le (le_iff_ae.2 (h.mono fun _ => Eq.le) t) <| by
    rw [← law_Ici, ← law_Ici, ← joint_fst y z, ← joint_snd y z, Measure.map_congr h]

theorem eq_of_le_of_mean_le (h : y ≤ z) (h' : z.mean ≤ y.mean) : y = z := eq_of_ae <|
  (integral_eq_iff_of_ae_le (integrable_fst y z) (integrable_snd y z) (le_iff_ae.1 h)).1 (by simpa using (mean_mono h).antisymm h')

@[simp] theorem d2_eq_zero : d2 y z = 0 ↔ y = z := by
  refine ⟨fun h => eq_of_ae ?_, fun h => by simp [h]⟩
  have := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (memLp_sub y z).integrable_sq).1 (by simp [← d2_sq_eq_integral, h])
  exact this.mono (by simp [sub_eq_zero])

theorem eq_of_le_pair (h : ‖y‖ ^ 2 + ‖z‖ ^ 2 ≤ 2 * pair y z) : y = z :=
  d2_eq_zero.1 (sq_nonpos_iff _ |>.1 (by rw [d2_sq]; linarith))

end GaussianFoundations.Flag
end
end

-- Statement/GaloisSystems.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open NumberField Polynomial Filter Asymptotics

abbrev Qbar := AlgebraicClosure ℚ

abbrev GalQ := Qbar ≃ₐ[ℚ] Qbar

def IsFrobenius (p : ℕ) (σ : GalQ) : Prop := ∃ 𝔭 : Ideal (𝓞 Qbar), 𝔭.IsPrime ∧ (p : 𝓞 Qbar) ∈ 𝔭 ∧ ∀ x, σ • x - x ^ p ∈ 𝔭

def InInertia (p : ℕ) (σ : GalQ) : Prop := ∃ 𝔭 : Ideal (𝓞 Qbar), 𝔭.IsPrime ∧ (p : 𝓞 Qbar) ∈ 𝔭 ∧ ∀ x, σ • x - x ∈ 𝔭

def inertia (p : ℕ) : Subgroup GalQ := (Subgroup.closure {σ | InInertia p σ}).topologicalClosure

variable {ℓ r : ℕ} [Fact ℓ.Prime]

structure IsPureAt (ρ : GalQ →ₜ* Matrix (Fin r) (Fin r) ℚ_[ℓ]) (β : ℝ) (p : ℕ) (χ : ℤ[X]) : Prop where
  prime : p.Prime
  unramified {σ} : InInertia p σ → ρ σ = 1
  charpoly {σ} : IsFrobenius p σ → (ρ σ).charpoly = χ.map (Int.castRingHom _)
  norm_root : ∀ z ∈ χ.aroots ℂ, ‖z‖ = (p : ℝ) ^ β

variable (ℓ r) in
structure GaloisData where
  ρ : GalQ →ₜ* Matrix (Fin r) (Fin r) ℚ_[ℓ]
  β : ℝ
  χ : ℕ → ℤ[X]
  pure : ∀ᶠ p in atTop, p.Prime → IsPureAt ρ β p (χ p)

def Sparse (s : Set ℕ) : Prop := ∀ ε > (0 : ℝ), (fun x : ℕ => ((s ∩ Set.Iic x).ncard : ℝ)) =O[atTop] fun x => (x : ℝ) ^ ε

def IsRationalCharacter {G : Type*} [Group G] [TopologicalSpace G] (φ : G → ℂ) : Prop :=
  φ ∈ Submodule.span ℚ {χ : G → ℂ | ∃ (n : ℕ) (π : G →ₜ* Matrix (Fin n) (Fin n) ℂ), χ = fun g => (π g).trace}

namespace GaloisData
variable (S : GaloisData ℓ r)

abbrev Good (p : ℕ) : Prop := IsPureAt S.ρ S.β p (S.χ p)

def angles (p : ℕ) : Multiset ℂ := ((S.χ p).aroots ℂ).map (· / (((p : ℝ) ^ S.β : ℝ) : ℂ))

def trace (p k : ℕ) : ℂ := ((S.angles p).map (· ^ k)).sum

def HasSplitPrimesWithAnglesNearOne : Prop := ∀ E : IntermediateField ℚ Qbar, FiniteDimensional ℚ E → ∀ ε > 0, ∀ ι > 0, ∃ c > 0, ∀ᶠ ξ in atTop,
  c ≤ ∑ᶠ p ∈ {p : ℕ | S.Good p ∧ Real.log p ∈ Set.Ioo ξ (ξ + ι) ∧ (∀ σ, IsFrobenius p σ → σ ∈ E.fixingSubgroup) ∧
    ∀ z ∈ S.angles p, dist z 1 < ε}, Real.log p / p

def ObeysRiemann : Prop := ∃ m > 0, ∃ f : ℂ → ℂ, MeromorphicOn f {s | 0 < s.re} ∧
  (∀ s : ℂ, 1 < s.re → HasProd (fun p : {p // S.Good p} => ((S.angles p).map fun z => 1 - z * (p.1 : ℂ) ^ (-s)).prod⁻¹ ^ (m : ℕ)) (f s)) ∧
  ∀ s : ℂ, 0 < s.re → s.re ≠ 1 / 2 → s ≠ 1 → AnalyticAt ℂ f s ∧ f s ≠ 0

end GaloisData
end GaussianFoundations.Motives
end
end

