import Conjectures.Bsd.PortErStripZeroFree.L013

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Fibres/Point.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub Filter Topology
variable {L L' F : Lin} [Sited L] [Sited L'] [Sited F] {ι κ α : Type} [Finite ι] [Finite κ] [Finite α]

structure PPoint (C P : Class L) (F : Lin) [Sited F] where
  toFun : ∀ {ι : Type} [Finite ι], L.Sub ι → F.Sub ι
  le : C ≤ P
  rk_eq {ι : Type} [Finite ι] {X : L.Sub ι} : P X → rk (toFun X) = rk X
  le_comap {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X : L.Sub ι} {Y : L.Sub κ} :
    P X → P Y → X ≤ Y.comap f → toFun X ≤ (toFun Y).comap f
  map_perm {ι : Type} [Finite ι] (g) {X : L.Sub ι} : P X → toFun (perm g X) = perm g (toFun X)
  map_map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : L.Sub ι} : C X → toFun (X.map f) = (toFun X).map f

variable {C P C' P' : Class L} {X Y : L.Sub ι} {S : Set Site}

instance : CoeFun (PPoint C P F) fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → F.Sub ι := ⟨fun x => @PPoint.toFun _ _ _ _ _ _ x⟩

namespace PPoint
variable (x : PPoint C P F)

@[simp] theorem map_top : x (⊤ : L.Sub ι) = ⊤ := eq_of_le_of_rk_le le_top (by simp [x.rk_eq])
@[simp] theorem map_bot : x (⊥ : L.Sub ι) = ⊥ := rk_eq_zero.1 (by rw [x.rk_eq P.bot, rk_bot])

theorem mono (h : P X) (h' : P Y) (l : X ≤ Y) : x X ≤ x Y := by simpa using x.le_comap (f := 1) h h' (by simpa using l)
theorem map_le (f : Mat ι κ) (h : P X) : (x X).map f ≤ x (X.map f) := map_le_iff.2 (x.le_comap h (P.map h) (map_le_iff.1 le_rfl))
theorem comap_le (f : Mat κ ι) (h : P X) : x (X.comap f) ≤ (x X).comap f := x.le_comap (P.comap h) h le_rfl
theorem inf_le (h : P X) (h' : P Y) : x (X ⊓ Y) ≤ x X ⊓ x Y :=
  le_inf (x.mono (P.inf h h') h inf_le_left) (x.mono (P.inf h h') h' inf_le_right)
theorem sup_le (h : P X) (h' : P Y) : x X ⊔ x Y ≤ x (X ⊔ Y) :=
  by rw [sup_le_iff]; exact ⟨x.mono h (P.sup h h') le_sup_left, x.mono h' (P.sup h h') le_sup_right⟩

theorem exc_point_le₂ (h : P X) (h' : P Y) : exc (x X) (x Y) ≤ exc X Y := by
  simpa [exc, x.rk_eq h', x.rk_eq (P.sup h h')] using rk_mono (x.sup_le h h')
theorem dist_le (h : P X) (h' : P Y) : dist (x X) (x Y) ≤ dist X Y := add_le_add (x.exc_point_le₂ h h') (x.exc_point_le₂ h' h)
theorem lipschitzOn : LipschitzOnWith 1 (fun X : L.Sub ι => x X) {X | P X} := .mk_one fun _ h _ => x.dist_le h

protected theorem continuous {T : Type*} [TopologicalSpace T] {X : T → L.Sub ι} (h : ∀ t, P (X t)) (c : Continuous X) :
    Continuous fun t => x (X t) := x.lipschitzOn.continuousOn.comp_continuous c h

protected theorem tendsto {T : Type*} {l : Filter T} {Y : T → L.Sub ι} (h : ∀ᶠ t in l, P (Y t)) (h' : P X) (c : Tendsto Y l (𝓝 X)) :
    Tendsto (fun t => x (Y t)) l (𝓝 (x X)) := (x.lipschitzOn.continuousOn X h').tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨c, h⟩)

theorem map_sum {κ : α → Type} [∀ a, Finite (κ a)] {p : ∀ a, Mat ι (κ a)} (hp : Mat.IsSum p) {X : ∀ a, L.Sub (κ a)} (m : ∀ a, P (X a)) :
    x (inter fun a => (X a).comap (p a)) = inter fun a => (x (X a)).comap (p a) := by
  obtain ⟨s, hs⟩ := hp
  have := Fintype.ofFinite α
  refine le_antisymm (le_inter_iff.2 fun a => x.le_comap (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (m a) (inter_le _ a)) fun y h => ?_
  rw [← (hs _).2.2 y, finsum_eq_sum_of_fintype]
  refine sum_mem fun a _ => x.le_comap (f := s a) (m a) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (fun y hy => mem_inter.2 fun b => ?_) (mem_inter.1 h a)
  obtain rfl | e := eq_or_ne b a
  · rwa [Lin.Sub.mem_comap, (hs _).1]
  · rw [Lin.Sub.mem_comap, (hs _).2.1 _ _ _ e]; exact zero_mem _

theorem map_sigma {ι : α → Type} [∀ a, Finite (ι a)] {X : ∀ a, L.Sub (ι a)} (h : ∀ a, P (X a)) : x (sigma X) = sigma fun a => x (X a) :=
  x.map_sum (Mat.isSum_pull _ Function.bijective_id) h
theorem map_pi {X : α → L.Sub ι} (h : ∀ a, P (X a)) : x (.pi X) = .pi fun a => x (X a) :=
  x.map_sum (Mat.isSum_pull _ (Equiv.sigmaEquivProd α ι).bijective) h
theorem map_right (h : P X) : x (X.right κ) = (x X).right κ := x.map_pi fun _ => h
theorem map_left (h : P X) : x (X.left κ) = (x X).left κ :=
  x.map_sum (Mat.isSum_pull _ ((Equiv.sigmaEquivProd κ ι).trans (.prodComm ..)).bijective) fun _ => h
theorem map_pow {Q : L.Sub Unit} (h : P Q) : x (Q.pow κ) = (x Q).pow κ :=
  x.map_sum (Mat.isSum_pull _ ((Equiv.sigmaEquivProd κ Unit).trans (.prodPUnit _)).bijective) fun _ => h

theorem map_reindex (e : ι ≃ κ) (h : P X) : x (X.reindex e) = (x X).reindex e :=
  le_antisymm (x.comap_le _ h) (by simp only [reindex_eq_map]; exact x.map_le _ h)

theorem map_prod {Y : L.Sub κ} (h : P X) (h' : P Y) : x (X.prod Y) = (x X).prod (x Y) :=
  eq_of_le_of_rk_le (le_inf (x.le_comap (P.prod h h') h inf_le_left) (x.le_comap (P.prod h h') h' inf_le_right))
    (by simp [x.rk_eq, h, h', P.prod h h'])

protected theorem on (h : P X) : On S X → On S (x X) := fun ⟨T, l, c, e⟩ => ⟨T, l, c, fun g hg => by rw [← x.map_perm g h, e g hg]⟩
protected theorem indep {Y : L.Sub κ} (h : P X) (h' : P Y) : Indep X Y → Indep (x X) (x Y) := fun ⟨S, o, o'⟩ => ⟨S, x.on h o, x.on h' o'⟩

theorem rk_const (h : C X) : rk (x X) = rk X := x.rk_eq (x.le h)

theorem map_sup (h : C X) (h' : C Y) : x (X ⊔ Y) = x X ⊔ x Y := by
  simp only [Lin.Sub.sup_eq_map, x.map_map _ (C.prod h h'), x.map_prod (x.le h) (x.le h')]

theorem map_inf (h : C X) (h' : C Y) : x (X ⊓ Y) = x X ⊓ x Y := eq_of_le_of_rk_le (x.inf_le (x.le h) (x.le h')) <| by
  have := rk_sup_add_inf (x X) (x Y)
  rw [← x.map_sup h h'] at this
  simp only [x.rk_const, h, h', C.sup, C.inf] at this ⊢
  linarith [rk_sup_add_inf X Y]

theorem map_comap (f : Mat κ ι) (h : C X) : x (X.comap f) = (x X).comap f := eq_of_le_of_rk_le (x.comap_le f (x.le h)) <| by
  rw [rk_comap, exc, ← x.map_top, ← x.map_map f C.top, ← x.map_sup (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) h]
  rw [x.rk_const h, x.rk_const (C.comap h), x.rk_const (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), rk_comap, exc]

def const : PartialRankEmbedding C F := ⟨⟨fun X => x X, x.map_inf, x.map_map, fun f _ => x.map_comap f⟩, fun h => x.rk_eq (x.le h)⟩

@[simp] theorem const_apply : x.const X = x X := rfl

def restrict (l : C' ≤ P') (hC : C' ≤ C) (hP : P' ≤ P) : PPoint C' P' F :=
  ⟨fun X => x X, l, fun h => x.rk_eq (hP h), fun h h' => x.le_comap (hP h) (hP h'), fun g _ h => x.map_perm g (hP h),
    fun f _ h => x.map_map f (hC h)⟩

@[simp] theorem restrict_apply (l : C' ≤ P') (hC hP) : x.restrict l hC hP X = x X := rfl

def ofPEmb (φ : PartialRankEmbedding P F) (l : C ≤ P) (h : ∀ {ι : Type} [Finite ι] (g) {X : L.Sub ι}, P X → φ (perm g X) = perm g (φ X)) : PPoint C P F :=
  ⟨fun X => φ X, l, φ.rk_eq, fun h h' l => (φ.mono h (P.comap h') l).trans (φ.map_comap _ h').le, h, fun f _ h => φ.map_map f (l h)⟩

@[simp] theorem ofPEmb_apply (φ : PartialRankEmbedding P F) (l : C ≤ P) (h) : ofPEmb φ l @h X = φ X := rfl

def comp {C' P' : Class L'} (x : PPoint C' P' F) (y : PPoint C P L') (hC : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, C X → C' (y X))
    (hP : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, P X → P' (y X)) : PPoint C P F where
  toFun X := x (y X)
  le := y.le
  rk_eq h := (x.rk_eq (hP h)).trans (y.rk_eq h)
  le_comap h h' l := x.le_comap (hP h) (hP h') (y.le_comap h h' l)
  map_perm g _ h := by rw [y.map_perm g h, x.map_perm g (hP h)]
  map_map f _ h := by rw [y.map_map f h, x.map_map f (hC h)]

@[simp] theorem comp_apply {C' P' : Class L'} (x : PPoint C' P' F) (y : PPoint C P L') (hC hP) : x.comp y hC hP X = x (y X) := rfl

end PPoint

namespace PPoint
variable {L F : Lin} [Tensor L] [Tensor F] {C P : Class L} (x : PPoint C P F) {X : L.Sub ι} {Y : L.Sub κ} {Q Q' : L.Sub Unit}

theorem map_tens (h : P X) (h' : P Y) (i : Indep X Y) : x (X.tens Y) = (x X).tens (x Y) := by
  refine eq_of_le_of_rk_le ((x.inf_le (P.left h) (P.right h')).trans (by rw [x.map_left h, x.map_right h', tens])) ?_
  rw [rk_tens (x.indep h h' i), x.rk_eq (P.tens h h'), rk_tens i, x.rk_eq h, x.rk_eq h']

theorem map_inf_pow (h : P X) (h' : P Q) (i : Indep X Q) : x (X ⊓ Q.pow ι) = x X ⊓ (x Q).pow ι := by
  refine eq_of_le_of_rk_le ((x.inf_le h (P.pow h')).trans (by rw [x.map_pow h'])) ?_
  rw [rk_inf_pow (x.indep h h' i), x.rk_eq (P.inf h (P.pow h')), rk_inf_pow i, x.rk_eq h, x.rk_eq h']

theorem map_inf_of_indep (h : P Q) (h' : P Q') (i : Indep Q Q') : x (Q ⊓ Q') = x Q ⊓ x Q' := by simpa using x.map_inf_pow h h' i

theorem map_left_sup_right (h : P X) (h' : P Y) (i : Indep X Y) : x (X.left κ ⊔ Y.right ι) = (x X).left κ ⊔ (x Y).right ι := by
  refine (eq_of_le_of_rk_le (le_trans (by rw [x.map_left h, x.map_right h']) (x.sup_le (P.left h) (P.right h'))) ?_).symm
  rw [rk_left_sup_right (x.indep h h' i), x.rk_eq (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), rk_left_sup_right i, x.rk_eq h, x.rk_eq h']

end PPoint
end GaussianFoundations
end
end

-- Fibres/Packings.lean
section
noncomputable section
namespace GaussianFoundations.PPoint
open Lin.Sub
variable {L F : Lin} [Tensor L] [Tensor F] {ι κ : Type} [Finite ι] [Finite κ] {C P : Class L} (x : PPoint C P F) {X : L.Sub ι}
  {Φ : L.Sub (ι ⊕ Unit)} {Ψ : L.Sub (ι ⊕ κ)}

theorem isPacking (m : C Φ) (h : IsPacking Φ) : IsPacking (x Φ) where
  source := ⟨x (packBase Φ), by rw [← x.map_map _ m, h.packs.map_fst, x.map_pow (x.le (C.packBase m))]⟩
  target := by rw [← x.map_map _ m, h.target, map_top]
  functional := by rw [ker, ← x.map_bot, ← x.map_comap _ C.bot, ← x.map_inf m (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), h.functional, map_bot]
  injective := by rw [ker, ← x.map_bot, ← x.map_comap _ C.bot, ← x.map_inf m (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), h.injective, map_bot]

theorem map_packAlong (m : C Φ) : x (packAlong κ Φ) = packAlong κ (x Φ) :=
  (x.const.map_inter fun _ => C.comap m).trans (by simp [packAlong, x.map_comap _ m])

theorem map_pack_const (m : C Ψ) (h : C X) : x (pack Ψ X) = pack (x Ψ) (x X) := by
  rw [pack, x.map_map _ (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), x.map_inf m (C.comap h), x.map_comap _ h, pack]

theorem map_pack (m : C Φ) (h : IsPacking Φ) (hX : P X) (i : Indep X Φ) : x (pack Φ X) = pack (x Φ) (x X) := by
  have m' := x.le m
  have p := P.pack m' hX
  have h' := x.isPacking m h
  have r {L : Lin} [Tensor L] {Φ : L.Sub (ι ⊕ Unit)} (h : IsPacking Φ) {G} (l : G ≤ Φ) : rk (G.map .snd) = rk G :=
    rk_map_eq fun y hy e => h.injective.le ⟨l hy, e⟩
  have l : x (Φ ⊓ X.comap .fst) ≤ x Φ ⊓ (x X).comap .fst := (x.inf_le m' (P.comap hX)).trans (inf_le_inf_left _ (x.comap_le _ hX))
  have e : (x (Φ ⊓ X.comap .fst)).map .snd = x (pack Φ X) := eq_of_le_of_rk_le (x.map_le _ (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))))
    (by rw [r h' (l.trans inf_le_left), x.rk_eq p, x.rk_eq (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), pack, r h inf_le_left])
  exact eq_of_le_of_rk_le (e ▸ map_mono _ l) (by rw [h'.rk_pack (x.indep hX m' i), x.rk_eq p, h.rk_pack i, x.rk_eq hX])

theorem map_sorted {X : ℕ → L.Sub ι} (h : ∀ i, C (X i)) (j r) : x (sorted X j r) = sorted (fun i => x (X i)) j r :=
  (sorted_rel (X := X) (fun a b => C a ∧ x a = b) (by simp) (by simp) (fun h h' => ⟨C.sup h.1 h'.1, by rw [x.map_sup h.1 h'.1, h.2, h'.2]⟩)
    (fun h h' => ⟨C.inf h.1 h'.1, by rw [x.map_inf h.1 h'.1, h.2, h'.2]⟩) (fun i _ => ⟨h i, rfl⟩) r).2

theorem map_finsetInf {β : Type} {B : β → L.Sub Unit} (h : ∀ i, P (B i)) (I : Pairwise fun i j => Indep (B i) (B j)) (s : Finset β) :
    x (s.inf B) = s.inf fun i => x (B i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s n ih =>
    rw [Finset.inf_cons, x.map_inf_of_indep (h i) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (Indep.finsetInf fun j m => I (ne_of_mem_of_not_mem m n)).symm, ih,
      Finset.inf_cons]

end GaussianFoundations.PPoint
end
end

-- Orbits/LinearAlgebra.lean
section
noncomputable section
namespace GaussianFoundations.Orbits
open Lin.Sub Finset

section
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α]

theorem excess_sup_self₄ (a b : α) : exc (a ⊔ b) b = exc a b := by simp [exc]

theorem excess_sup_le_add (s : Finset β) (x y : β → α) (k : α) : exc (s.sup x) k ≤ exc (s.sup y) k + ∑ b ∈ s, exc (x b) (y b ⊔ k) := by
  have := excess_mono₃ (le_refl (s.sup x)) (Finset.sup_le fun b m => sup_le_sup_right (le_sup m) k : s.sup (y · ⊔ k) ≤ s.sup y ⊔ k)
  linarith [excess_triangle₄ (s.sup x) (s.sup y ⊔ k) k, excess_sup_self₄ (s.sup y) k, exc_finsetSup_le_sum s x (y · ⊔ k)]

theorem exc_top_sup_le_chain_step (e n l l' : α) : exc ⊤ (e ⊔ n) ≤ exc ⊤ n - exc l n + exc l (e ⊔ l') + exc l' n := by
  have a : exc ⊤ (l ⊔ n) = exc ⊤ n - exc l n := by simp [exc]
  have b := excess_sup_sup e l' e n
  have c := excess_sup_le₂ l n (e ⊔ n)
  rw [excess_eq_zero₂.2 (le_sup_right : n ≤ e ⊔ n)] at c
  linarith [excess_triangle₄ ⊤ (l ⊔ n) (e ⊔ n), excess_triangle₄ l (e ⊔ l') (e ⊔ n), excess_self₃ e]

end

variable {L F : Lin} {ι κ α : Type} {β : Type*} [Finite ι] [Finite κ] [Fintype α] [Tensor L] [Tensor F] {S : Set Site}

theorem excess_top₂ (X : L.Sub ι) : exc ⊤ X = Nat.card ι - rk X := by simp [exc]

theorem excess_comap₂ (f : Mat ι κ) (X : L.Sub ι) (Y : L.Sub κ) : exc X (Y.comap f) = exc (X.map f) Y := by
  have := rk_exact f (X ⊓ Y.comap f)
  rw [map_inf_comap, inf_assoc, inf_eq_right.2 (comap_mono f bot_le)] at this
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [rk_exact f X]

theorem abs_excess_sub_sum_le (s : Finset β) {K : α → F.Sub ι} {G : β → F.Sub ι} {Q : β → α → F.Sub Unit} {e d : ℝ} (d₀ : 0 ≤ d)
    (hK : ∀ a, On S (K a)) (hQ : ∀ b ∈ s, ∀ a, On Sᶜ (Q b a)) (land : ∀ b ∈ s, ∑ a, exc (G b) (K a ⊔ (Q b a).pow ι) ≤ e)
    (fill : ∀ b ∈ s, ∑ a, exc ⊤ (K a) * rk (Q b a) - d ≤ exc (G b) (inter K)) :
    |exc (s.sup G) (inter K) - ∑ a, exc ⊤ (K a) * rk (s.sup (Q · a))| ≤ #s * (e + d) := by
  let I b : F.Sub (α × ι) := (G b).map (.pull Prod.snd)
  let P (Q : α → F.Sub Unit) := Lin.Sub.pi fun a => (Q a).pow ι
  have rank Q (h : ∀ a, On Sᶜ (Q a)) : ∑ a, exc ⊤ (K a) * rk (Q a) = exc (P Q) (.pi K) := by
    rw [excess_pi₂]; refine sum_congr rfl fun a _ => ?_
    rw [excess_top₂, exc, sup_comm, rk_sup_pow (On.indep_compl (hK a) (h a))]; ring
  have sup : P (fun a => s.sup (Q · a)) = s.sup fun b => P (Q b) := by
    clear hQ land fill
    induction s using cons_induction with
    | empty => simp [P]
    | cons b s _ ih => simp only [sup_cons, ← ih, P, Lin.Sub.pow_sup, pi_sup]
  have one b (m : b ∈ s) : exc (I b) (P (Q b) ⊔ .pi K) ≤ e := by
    refine le_trans ?_ (land b m)
    rw [← excess_pi₂, pi_sup, sup_comm]
    exact excess_mono₃ (map_le_iff.2 fun x h => by simp [h]) le_rfl
  have two b (m : b ∈ s) : exc (P (Q b)) (I b ⊔ .pi K) ≤ e + d := by
    have a := fill b m
    have c := one b m
    rw [rank _ (hQ b m), inter_eq_comap, excess_comap₂] at a
    unfold exc at *
    rw [sup_left_comm]; linarith
  rw [rank _ fun a => (On _).finsetSup fun b m => hQ b m a, inter_eq_comap, excess_comap₂, Lin.Sub.map_finsetSup, sup, abs_le]
  have a := sum_le_card_nsmul _ _ _ one
  have b := sum_le_card_nsmul _ _ _ two
  rw [nsmul_eq_mul] at a b
  constructor
  · linarith [excess_sup_le_add s (fun b => P (Q b)) I (.pi K)]
  · linarith [excess_sup_le_add s I (fun b => P (Q b)) (.pi K), mul_nonneg (#s).cast_nonneg d₀]

theorem sum_jetCorank_le (E : F.Sub (ι × κ)) {N : F.Sub ι} {K : α → F.Sub ι} (le : ∀ a, N ≤ K a) :
    ∑ a, exc ⊤ (E ⊔ (K a).left κ) ≤ exc ⊤ (E ⊔ N.left κ) + Nat.card κ * (∑ a, exc ⊤ (K a) - exc ⊤ (inter K)) := by
  have coker (X : α → F.Sub (ι × κ)) : exc ⊤ (Lin.Sub.map (.pull Prod.snd) ⊤ ⊔ .pi X) = ∑ a, exc ⊤ (X a) - exc ⊤ (inter X) := by
    rw [← excess_pi₂, pi_top, inter_eq_comap, excess_comap₂]; simp only [exc, top_sup_eq]; ring
  have top (X : F.Sub ι) : exc ⊤ (X.left κ) = Nat.card κ * exc ⊤ X := by rw [← excess_left₂, left_top]
  have a := excess_mono₃ (le_refl ⊤) (sup_le_sup_left (pi_mono fun a => (le_sup_right : _ ≤ E ⊔ (K a).left κ)) (Lin.Sub.map (.pull Prod.snd) ⊤))
  rw [coker, coker, show (inter fun a => (K a).left κ) = (inter K).left κ from (left_finsetInf ..).symm] at a
  simp only [top, ← mul_sum] at a
  linarith [excess_mono₃ (le_refl ⊤) (le_inter_iff.2 fun a => sup_le_sup_left (left_mono (le a)) E)]

theorem left_sup_inf {X : L.Sub ι} {Y : β → L.Sub κ} (hX : On S X) (hY : ∀ b, On Sᶜ (Y b)) (s : Finset β) :
    s.inf (fun b => X.left κ ⊔ (Y b).right ι) = X.left κ ⊔ (s.inf Y).right ι := by
  induction s using cons_induction with
  | empty => simp
  | cons b s _ ih =>
    simpa [ih] using (isProduct_tens.flip.layer_inf (b := ⊤) Indep.top_left (On.indep_compl hX (hY b)) Indep.top_left
      (On.indep_compl hX ((On _).finsetInf (s := s) fun b _ => hY b)) le_top).symm

theorem staircase {C P : Class L} (φ : PPoint C P F) {N : L.Sub ι} {A : α → L.Sub ι} {K K' : α → L.Sub κ} {b : α → ℝ} {D D' : L.Sub (ι × κ)}
    (pN : P N) (pA : ∀ j, P (A j)) (pK : ∀ j, P (K j)) (pK' : ∀ j, P (K' j)) (pD : P D) (pD' : P D')
    (hA : ∀ j, On S (A j)) (hK : ∀ j, On Sᶜ (K j)) (hK' : ∀ j, On Sᶜ (K' j)) (chain : ∀ i j, A i ≤ A j ∨ A j ≤ A i) (le : ∀ j, N ≤ A j)
    (cork : ∀ s : Finset α, exc ⊤ (s.inf K) = ∑ j ∈ s, b j) (same : ∀ s : Finset α, φ (s.inf K') = φ (s.inf K)) :
    ∑ j, (exc ⊤ (A j) * b j - exc D ((A j).left κ ⊔ (K j).right ι) - exc D' ((A j).left κ ⊔ (K' j).right ι)) ≤
      exc ⊤ (φ D ⊔ φ D' ⊔ (φ N).left κ) := by
  classical
  let B (K : α → L.Sub κ) (s : Finset α) := φ (s.inf fun j => (A j).left κ ⊔ (K j).right ι)
  let M s := B K s ⊔ B K' s ⊔ (φ N).left κ
  have key (s : Finset α) : ∀ X, P X → On S X → (∀ j ∈ s, A j ≤ X) → ∑ j ∈ s, (rk X - rk (A j)) * b j ≤ exc ((φ X).left κ) (M s) := by
    induction s using induction_on_max_value (fun j => rk (A j)) with
    | empty => simp
    | insert j s n max ih =>
    intro X pX hX l
    replace max i (m : i ∈ s) : A i ≤ A j := (chain i j).elim id fun l => (eq_of_le_of_rk_le l (max i m)).ge
    have on {K : α → L.Sub κ} (hK : ∀ j, On Sᶜ (K j)) : On Sᶜ ((insert j s).inf K) := (On _).finsetInf fun j _ => hK j
    have mem {K : α → L.Sub κ} (pK : ∀ j, P (K j)) : P ((insert j s).inf K) := P.finsetInf fun j _ => pK j
    have box {K : α → L.Sub κ} (pK : ∀ j, P (K j)) (hK : ∀ j, On Sᶜ (K j)) :
        B K (insert j s) ≤ (φ (A j)).left κ ⊔ (φ ((insert j s).inf K)).right ι := by
      rw [← φ.map_left_sup_right (pA j) (mem pK) (On.indep_compl (hA j) (on hK)), ← left_sup_inf (hA j) hK]
      exact φ.mono (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (inf_mono_fun (forall_mem_insert .. |>.2 ⟨le_rfl, fun i m => sup_le_sup_right (left_mono (max i m)) _⟩))
    let Q := (φ (A j)).left κ ⊔ (φ ((insert j s).inf K)).right ι
    have MQ : M (insert j s) ≤ Q :=
      sup_le (sup_le (box pK hK) (by simpa only [same] using box pK' hK')) (le_sup_of_le_left (left_mono (φ.mono pN (pA j) (le j))))
    have MM : M (insert j s) ≤ M s := by
      refine sup_le_sup_right (sup_le_sup ?_ ?_) _ <;> exact φ.mono (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (inf_mono (subset_insert ..))
    have AX : (φ (A j)).left κ ≤ (φ X).left κ := left_mono (φ.mono (pA j) pX (l j (by simp)))
    have step : exc ((φ X).left κ) Q = (rk X - rk (A j)) * ∑ i ∈ insert j s, b i := by
      rw [exc, ← sup_assoc, sup_eq_left.2 AX, rk_left_sup_right (φ.indep pX (mem pK) (On.indep_compl hX (on hK))),
        rk_left_sup_right (φ.indep (pA j) (mem pK) (On.indep_compl (hA j) (on hK))), ← cork, excess_top₂, φ.rk_eq pX, φ.rk_eq (pA j), φ.rk_eq (mem pK)]
      ring
    have rest := (ih _ (pA j) (hA j) max).trans (excess_mono₃ (le_inf AX (le_sup_left : _ ≤ Q)) MM)
    rw [excess_eq_rank_sub_rank_inf₂] at step rest ⊢
    rw [inf_assoc, inf_eq_right.2 MQ] at rest
    simp only [sum_insert n, sub_mul, sum_sub_distrib, ← mul_sum] at step rest ⊢
    linarith
  have near {D : L.Sub (ι × κ)} {K : α → L.Sub κ} (pD : P D) (pK : ∀ j, P (K j)) : exc (φ D) (B K univ) ≤ ∑ j, exc D ((A j).left κ ⊔ (K j).right ι) :=
    (φ.exc_point_le₂ pD (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))).trans ((excess_mono₃ le_inf_const le_rfl).trans (exc_finsetInf_le_sum₂ univ (fun _ => D) _))
  have a := key univ ⊤ (by simp) (by simp) (by simp)
  simp only [φ.map_top, left_top, ← excess_of_ge₂ le_top] at a
  simp only [sum_sub_distrib]
  linarith [excess_triangle₄ ⊤ (φ D ⊔ φ D' ⊔ (φ N).left κ) (M univ), near pD pK, near pD' pK',
    (excess_sup_right_le _ _ ((φ N).left κ)).trans (excess_sup_sup (φ D) (φ D') (B K univ) (B K' univ))]

end GaussianFoundations.Orbits
end
end

-- Fibres/FlatFamilies.lean
section
noncomputable section
namespace GaussianFoundations.Fibres
open Lin.Sub Filter Topology Finset

section Lattice
variable {α : Type*} [Lattice α] [OrderBot α] [RankLattice α] {K N K' N' : α}

def overlap (K N K' N' : α) : ℝ := rk (K ⊓ K') - rk (N ⊓ K' ⊔ K ⊓ N')

theorem overlap_comm : overlap K N K' N' = overlap K' N' K N := by
  rw [overlap, overlap, inf_comm K, sup_comm, inf_comm K, inf_comm N]

theorem overlap_eq (h : N ≤ K) (h' : N' ≤ K') :
    overlap K N K' N' = rk (K ⊓ K') - rk (K ⊓ N') - (rk (N ⊓ K') - rk (N ⊓ N')) := by
  have := rk_sup_add_inf (N ⊓ K') (K ⊓ N')
  rw [show N ⊓ K' ⊓ (K ⊓ N') = N ⊓ N' by order] at this
  rw [overlap]; linarith

theorem overlap_nonneg (h : N ≤ K) (h' : N' ≤ K') : 0 ≤ overlap K N K' N' := sub_nonneg.2 (rk_mono (by order))

@[simp] theorem overlap_top [OrderTop α] : overlap ⊤ N ⊤ N' = rk (⊤ : α) - rk (N ⊔ N') := by simp [overlap]

theorem excess_add_excess_le (h : N ≤ K) (h' : N' ≤ K') (l : N ≤ K') : exc K K' + exc N N' ≤ exc K N' := by
  have := excess_mono₃ (le_refl K) (sup_le l h')
  rw [exc, exc, ← sup_assoc, sup_eq_left.2 h] at this
  unfold exc; linarith

end Lattice

variable {F : Lin} {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site} {b : ℝ}

section Ranked
variable [Ranked F] {Γ : F.Sub (κ × ι)} {N N' : F.Sub κ}

def corank (N : F.Sub κ) : ℝ := Nat.card κ - rk N

theorem corank_eq_excess_top (N : F.Sub κ) : corank N = exc ⊤ N := by simp [corank, exc]
@[simp] theorem corank_nonneg (N : F.Sub κ) : 0 ≤ corank N := sub_nonneg.2 (rk_le_card N)
@[simp] theorem corank_top : corank (⊤ : F.Sub κ) = 0 := by simp [corank]
theorem corank_anti (h : N' ≤ N) : corank N ≤ corank N' := sub_le_sub_left (rk_mono h) _
theorem corank_sup_add_inf (N N' : F.Sub κ) : corank (N ⊔ N') + corank (N ⊓ N') = corank N + corank N' := by
  unfold corank; linarith [rk_sup_add_inf N N']
theorem corank_inf_le (N N' : F.Sub κ) : corank (N ⊓ N') ≤ corank N + corank N' := by
  linarith [corank_sup_add_inf N N', corank_nonneg (N ⊔ N')]
theorem corank_le_corank_add_excess₂ (N N' : F.Sub κ) : corank N' ≤ corank N + exc N N' := by simpa only [corank_eq_excess_top] using excess_triangle₄ ⊤ N N'
theorem corank_finsetInf_le {β : Type*} (s : Finset β) (N : β → F.Sub κ) : corank (s.inf N) ≤ ∑ i ∈ s, corank (N i) := by
  simpa [corank_eq_excess_top] using exc_finsetInf_le_sum₂ s (fun _ => ⊤) N

def defect (Γ : F.Sub (κ × ι)) (b : ℝ) (N : F.Sub κ) : ℝ := exc Γ (N.left ι) - b * corank N

theorem defect_eq (Γ : F.Sub (κ × ι)) (b N) : defect Γ b N = rk Γ - rk (Γ ⊓ N.left ι) - b * corank N := by rw [defect, excess_eq_rank_sub_rank_inf₂]

theorem defect_sup_add_inf (Γ : F.Sub (κ × ι)) (b N N') :
    defect Γ b (N ⊔ N') + defect Γ b (N ⊓ N') ≤ defect Γ b N + defect Γ b N' := by
  have h := rk_sup_add_inf (Γ ⊓ N.left ι) (Γ ⊓ N'.left ι)
  rw [← inf_inf_distrib_left] at h
  have := rk_mono (le_inf_sup (a := Γ) (b := N.left ι) (c := N'.left ι))
  simp only [defect_eq, left_sup, left_inf]
  linarith [congrArg (b * ·) (corank_sup_add_inf N N')]

end Ranked

variable [Tensor F]

section Cell
variable {Γ : F.Sub (κ × ι)} {K N K' N' : F.Sub κ} {X X' : F.Sub ι}

theorem left_inf_sup_right (hN : On S N) (hK : On S K) (hX : On Sᶜ X) :
    (N ⊓ K).left ι ⊔ X.right κ = (N.left ι ⊔ X.right κ) ⊓ (K.left ι ⊔ X.right κ) := by
  simpa [sup_comm] using layer_tens_inf (Y := ⊤) .top_right (On.indep_compl hN hX) .top_right (On.indep_compl hK hX) le_top

theorem excess_cell_le (hK : On S K) (hN : On S N) (hK' : On S K') (hN' : On S N') (hX : On Sᶜ X) (l : N ≤ K) (l' : N' ≤ K') :
    exc (Γ ⊓ (K ⊓ K').left ι) ((N ⊓ K' ⊔ K ⊓ N').left ι ⊔ X.right κ) ≤
      exc (Γ ⊓ (K ⊓ K').left ι) (N.left ι ⊔ X.right κ) - exc (Γ ⊓ (K ⊓ N').left ι) (N.left ι ⊔ X.right κ) := by
  have e : N ⊓ K' ⊔ K ⊓ N' = (K ⊓ N' ⊔ N) ⊓ K' := by rw [sup_inf_assoc_of_le _ (by order), sup_comm]
  have h := excess_add_excess_le (K := Γ ⊓ (K ⊓ K').left ι) (N := Γ ⊓ (K ⊓ N').left ι) (K' := (K ⊓ N' ⊔ N).left ι ⊔ X.right κ)
    (N' := N.left ι ⊔ X.right κ) (by gcongr; apply left_mono; order) (by gcongr; apply left_mono; order) (by rw [left_sup]; order)
  rw [e, left_inf_sup_right (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) hK' hX]
  refine (excess_inf_le₂ ..).trans ?_
  rw [excess_eq_zero₂ (b := K'.left ι ⊔ _) |>.2 (by rw [left_inf]; order)]
  linarith

theorem mul_excess_le₃ (hK : On S K) (hN : On S N) (hX : On Sᶜ X) (hX' : On Sᶜ X') (l : N ≤ K) (r : rk X = b) :
    (rk K - rk N) * exc X X' ≤ exc (Γ ⊓ K.left ι) (N.left ι ⊔ X.right κ) + exc (Γ ⊓ K.left ι) (N.left ι ⊔ X'.right κ) +
      (defect Γ b K - defect Γ b N) := by
  have p := (isProduct_tens (L := F) (ι := κ) (κ := ι)).flip
  have e := p.layer_inf (a := X) (a' := X') (b := ⊤) (b' := N) .top_left (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) .top_left (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) le_top
  have r' := p.rk_layer (a := X ⊓ X') (b := K) (b' := N) (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) l
  simp only [tens_top, top_tens, rk_top] at e r'
  have h := excess_inf_le₂ (Γ ⊓ K.left ι) (N.left ι ⊔ X.right κ) (N.left ι ⊔ X'.right κ)
  rw [← e, excess_eq_rank_sub_rank_inf₂] at h
  have k : exc (Γ ⊓ K.left ι ⊓ (N.left ι ⊔ (X ⊓ X').right κ)) (N.left ι) ≤ exc (N.left ι ⊔ K.tens (X ⊓ X')) (N.left ι) := by
    refine excess_mono₃ ?_ le_rfl
    rw [tens, inf_comm (K.left ι), ← sup_inf_assoc_of_le _ (left_mono l)]; order
  have l' := left_mono (κ := ι) l
  rw [excess_eq_rank_sub_rank_inf₂, excess_of_ge₂ le_sup_left, r', rk_left, show _ ⊓ N.left ι = Γ ⊓ N.left ι by order] at k
  rw [defect_eq, defect_eq, excess_eq_rank_sub_rank_inf₂ X, r, corank, corank]
  linarith

theorem overlap_mul_le {K K' : ℕ → F.Sub κ} {X X' : ℕ → F.Sub ι} {n n' : ℕ} {d : ℝ} (hK : ∀ a, On S (K a)) (hK' : ∀ a, On S (K' a))
    (l : Antitone K) (l' : Antitone K') (hX : ∀ a < n, On Sᶜ (X a) ∧ rk (X a) = b) (hX' : ∀ c < n', On Sᶜ (X' c))
    (hd : ∀ a < n, ∀ c < n', d ≤ exc (X a) (X' c)) :
    overlap (K 0) (K n) (K' 0) (K' n') * d ≤ ∑ a ∈ range n, exc (Γ ⊓ (K a).left ι) ((K (a + 1)).left ι ⊔ (X a).right κ) +
      ∑ c ∈ range n', exc (Γ ⊓ (K' c).left ι) ((K' (c + 1)).left ι ⊔ (X' c).right κ) +
      ∑ a ∈ range n, ∑ c ∈ range n', (defect Γ b (K a ⊓ K' c) - defect Γ b (K (a + 1) ⊓ K' c ⊔ K a ⊓ K' (c + 1))) := by
  let f (K K' : ℕ → F.Sub κ) (X : ℕ → F.Sub ι) a c := exc (Γ ⊓ (K a ⊓ K' c).left ι) ((K (a + 1)).left ι ⊔ (X a).right κ)
  have row K K' X a m : ∑ c ∈ range m, (f K K' X a c - f K K' X a (c + 1)) ≤
      exc (Γ ⊓ (K a).left ι) ((K (a + 1)).left ι ⊔ (X a).right κ) := by
    rw [sum_range_sub']; exact (sub_le_self _ (exc_nonneg ..)).trans (excess_mono₃ (by gcongr; apply left_mono; order) le_rfl)
  have e : overlap (K 0) (K n) (K' 0) (K' n') = ∑ a ∈ range n, ∑ c ∈ range n', overlap (K a) (K (a + 1)) (K' c) (K' (c + 1)) := by
    simp only [fun a c : ℕ => overlap_eq (l a.le_succ) (l' c.le_succ), sum_sub_distrib (f := fun _ => _ - _)]
    simp only [sum_range_sub' fun c => rk (K _ ⊓ K' c), ← sum_sub_distrib]
    rw [sum_range_sub' fun a => rk (K a ⊓ K' 0) - rk (K a ⊓ K' n'), overlap_eq (l n.zero_le) (l' n'.zero_le)]
  grw [← sum_le_sum fun a _ => row K K' X a n', ← sum_le_sum fun c _ => row K' K X' c n]
  rw [e, sum_comm (s := range n')]
  simp only [sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun a ha => sum_le_sum fun c hc => ?_
  rw [mem_range] at ha hc
  have la : K (a + 1) ≤ K a := l a.le_succ
  have lc : K' (c + 1) ≤ K' c := l' c.le_succ
  have h := mul_excess_le₃ (Γ := Γ) (S := S) (K := K a ⊓ K' c) (N := K (a + 1) ⊓ K' c ⊔ K a ⊓ K' (c + 1)) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))
    (hX a ha).1 (hX' c hc) (by order) (hX a ha).2
  have h1 := excess_cell_le (Γ := Γ) (hK _) (hK _) (hK' _) (hK' _) (hX a ha).1 la lc
  have h2 := excess_cell_le (Γ := Γ) (hK' _) (hK' _) (hK _) (hK _) (hX' c hc) lc la
  conv_lhs at h2 => rw [inf_comm (K' c), inf_comm (K' c), inf_comm (K' _), sup_comm (K a ⊓ _)]
  have := mul_le_mul_of_nonneg_left (hd a ha c hc) (overlap_nonneg la lc)
  simp only [f, overlap] at this ⊢
  linarith

end Cell

variable {Γ : ∀ w : ℕ, F.Sub (Fin w × ι)} {K N K' N' : ∀ w : ℕ, F.Sub (Fin w)}

def Enough (Γ : ∀ w : ℕ, F.Sub (Fin w × ι)) (b : ℝ) (S : Set Site) : Prop :=
  ∀ ε > 0, ∀ᶠ w in atTop, ∀ N, On S N → -(ε * (1 + corank N)) ≤ defect (Γ w) b N

structure Flat (Γ : ∀ w : ℕ, F.Sub (Fin w × ι)) (b : ℝ) (S : Set Site) (N : ∀ w : ℕ, F.Sub (Fin w)) : Prop where
  on (w) : On S (N w)
  bounded : ∃ C, ∀ w, corank (N w) ≤ C
  small : ∀ ε > 0, ∀ᶠ w in atTop, defect (Γ w) b (N w) ≤ ε

theorem Enough.le_defect (E : Enough Γ b S) (on : ∀ w, On S (N w)) (h : ∃ C, ∀ w, corank (N w) ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in atTop, -ε ≤ defect (Γ w) b (N w) := by
  obtain ⟨C, h⟩ := h
  have := (corank_nonneg _).trans (h 0)
  filter_upwards [E (ε / (1 + C)) (by positivity)] with w hw
  grw [← hw _ (on w), h w, div_mul_cancel₀ _ (by positivity)]

theorem Flat.tendsto (h : Flat Γ b S N) (E : Enough Γ b S) : Tendsto (fun w => defect (Γ w) b (N w)) atTop (𝓝 0) :=
  (Metric.nhds_basis_closedBall.tendsto_right_iff).2 fun ε hε => by
    simpa [abs_le] using (E.le_defect h.on h.bounded hε).and (h.small ε hε)

theorem Flat.sup_inf (h : Flat Γ b S N) (h' : Flat Γ b S N') (E : Enough Γ b S) : Flat Γ b S (N ⊔ N') ∧ Flat Γ b S (N ⊓ N') := by
  obtain ⟨C, c⟩ := h.bounded
  obtain ⟨C', c'⟩ := h'.bounded
  have os w := (On S).sup (h.on w) (h'.on w)
  have oi w := (On S).inf (h.on w) (h'.on w)
  have bs : ∃ C, ∀ w, corank (N w ⊔ N' w) ≤ C := ⟨C, fun w => (corank_anti le_sup_left).trans (c w)⟩
  have bi : ∃ C, ∀ w, corank (N w ⊓ N' w) ≤ C := ⟨_, fun w => (corank_inf_le ..).trans (add_le_add (c w) (c' w))⟩
  refine ⟨⟨os, bs, ?_⟩, oi, bi, ?_⟩ <;> intro ε hε <;> have p : 0 < ε / 3 := by positivity
  all_goals
    filter_upwards [h.small _ p, h'.small _ p, E.le_defect os bs p, E.le_defect oi bi p] with w _ _ _ _
    simp only [Pi.sup_apply, Pi.inf_apply]
    linarith [defect_sup_add_inf (Γ w) b (N w) (N' w)]

theorem Flat.sup (h : Flat Γ b S N) (h' : Flat Γ b S N') (E : Enough Γ b S) : Flat Γ b S (N ⊔ N') := (h.sup_inf h' E).1
theorem Flat.inf (h : Flat Γ b S N) (h' : Flat Γ b S N') (E : Enough Γ b S) : Flat Γ b S (N ⊓ N') := (h.sup_inf h' E).2

def Layered (Γ : ∀ w : ℕ, F.Sub (Fin w × ι)) (b : ℝ) (S : Set Site) (K N : ∀ w : ℕ, F.Sub (Fin w)) (𝒳 : Set (F.Sub ι)) : Prop :=
  ∀ ε > 0, ∃ (n : ℕ) (C : ℕ → ∀ w : ℕ, F.Sub (Fin w)) (X : ℕ → F.Sub ι), C 0 = K ∧ C n = N ∧ Antitone C ∧ (∀ a, Flat Γ b S (C a)) ∧
    (∀ a < n, X a ∈ 𝒳) ∧ ∀ᶠ w in atTop, ∑ a ∈ range n, exc (Γ w ⊓ (C a w).left ι) ((C (a + 1) w).left ι ⊔ (X a).right (Fin w)) ≤ ε

theorem Layered.inf {𝒳 : Set (F.Sub ι)} (h : Layered Γ b S K N 𝒳) (f' : Flat Γ b S N') (E : Enough Γ b S) (hX : ∀ X ∈ 𝒳, On Sᶜ X) :
    Layered Γ b S (K ⊓ N') (N ⊓ N') 𝒳 := fun ε hε => by
  obtain ⟨n, C, X, rfl, rfl, l, f, m, s⟩ := h ε hε
  refine ⟨n, (C · ⊓ N'), X, rfl, rfl, l.inf antitone_const, fun a => (f a).inf f' E, m, s.mono fun w => le_trans (sum_le_sum fun a h => ?_)⟩
  simp only [Pi.inf_apply]
  rw [left_inf_sup_right ((f _).on w) (f'.on w) (hX _ (m a (mem_range.1 h))), left_inf, ← inf_assoc]
  exact (excess_inf_inf ..).trans (by rw [excess_eq_zero₂.2 le_sup_left, add_zero])

theorem Layered.tendsto_overlap {𝒳 𝒳' : Set (F.Sub ι)} (h : Layered Γ b S K N 𝒳) (h' : Layered Γ b S K' N' 𝒳') (E : Enough Γ b S)
    (hX : ∀ X ∈ 𝒳, On Sᶜ X ∧ rk X = b) (hX' : ∀ X ∈ 𝒳', On Sᶜ X) {d : ℝ} (d0 : 0 < d) (hd : ∀ X ∈ 𝒳, ∀ X' ∈ 𝒳', d ≤ exc X X') :
    Tendsto (fun w => overlap (K w) (N w) (K' w) (N' w)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have p : 0 < ε * d / 3 := by positivity
  obtain ⟨n, C, X, rfl, rfl, l, f, m, s⟩ := h _ p
  obtain ⟨n', C', X', rfl, rfl, l', f', m', s'⟩ := h' _ p
  have i a c := (f a).inf (f' c) E
  have t := tendsto_finsetSum (range n) fun a _ => tendsto_finsetSum (range n') fun c _ =>
    ((i a c).tendsto E).sub (((i (a + 1) c).sup (i a (c + 1)) E).tendsto E)
  simp only [sub_self, sum_const_zero, Pi.sup_apply, Pi.inf_apply] at t
  filter_upwards [s, s', t.eventually_lt_const p] with w s s' t
  have := overlap_mul_le (Γ := Γ w) (K := (C · w)) (K' := (C' · w)) (fun a => (f a).on w) (fun a => (f' a).on w) (fun _ _ h => l h w)
    (fun _ _ h => l' h w) (fun a h => hX _ (m a h)) (fun a h => hX' _ (m' a h)) fun a h c h' => hd _ (m a h) _ (m' c h')
  rw [Real.dist_0_eq_abs, abs_of_nonneg (overlap_nonneg (l n.zero_le w) (l' n'.zero_le w))]
  exact lt_of_mul_lt_mul_right (by linarith) d0.le

end GaussianFoundations.Fibres
end
end

-- Fibres/Words.lean
section
noncomputable section
namespace GaussianFoundations.Fibres
open Lin.Sub Finset
variable {P β : Type} [Fintype P] [DecidableEq P] {α : Type*} [Lattice α] [BoundedOrder α] {B : β → Finset P} {k j : ℕ}

def level (B : β → Finset P) (k : ℕ) : Finset (Finset P × Finset P) :=
  open Classical in {a | Disjoint a.1 a.2 ∧ ∀ i, k ≤ #((a.1 ∪ a.2) ∩ B i)}

theorem mem_level {a} : a ∈ level B k ↔ Disjoint a.1 a.2 ∧ ∀ i, k ≤ #((a.1 ∪ a.2) ∩ B i) := by simp [level]

def wordSpan (B : β → Finset P) (k : ℕ) (Y X : Finset P → α) : α := (level B k).sup fun a => Y a.1 ⊓ X a.2

variable {L : Lin} [Tensor L] {κ : Type} [Finite κ]

theorem inf_sup_le_of_indep {σ τ : Type} [Nonempty τ] {E : σ → τ → L.Sub Unit} {t : σ → Finset τ} {V : L.Sub Unit} (s : Finset σ)
    (h : Pairwise fun i i' => ∀ a ∈ t i, ∀ a' ∈ t i', Indep (E i a) (E i' a'))
    (H : ∀ f : σ → τ, (∀ i ∈ s, f i ∈ t i) → s.inf (fun i => E i (f i)) ≤ V) : s.inf (fun i => (t i).sup (E i)) ≤ V := by
  classical
  suffices ∀ R : L.Sub Unit, (∀ i ∈ s, ∀ a ∈ t i, Indep (E i a) R) →
      (∀ f : σ → τ, (∀ i ∈ s, f i ∈ t i) → s.inf (fun i => E i (f i)) ⊓ R ≤ V) → s.inf (fun i => (t i).sup (E i)) ⊓ R ≤ V by
    simpa using this ⊤ (by simp) (by simpa using H)
  clear H
  induction s using Finset.induction with
  | empty => exact fun R _ H => H (fun _ => Classical.arbitrary τ) (by simp)
  | insert i s n ih =>
    intro R hR H
    have ne {i'} (m : i' ∈ s) : i' ≠ i := ne_of_mem_of_not_mem m n
    rw [inf_insert, inf_assoc, isProduct_inf.finsetSup fun a ha => Indep.inf_right
      (Indep.finsetInf fun i' m => Indep.finsetSup fun a' ha' => h (ne m) a' ha' a ha).symm (hR i (by simp) a ha)]
    refine Finset.sup_le fun a ha => ?_
    rw [inf_left_comm]
    refine ih _ (fun i' m a' ha' => (h (ne m) a' ha' a ha).inf_right (hR i' (by simp [m]) a' ha')) fun f hf => ?_
    have := H (Function.update f i a) (by simp +contextual [ha, ne, hf])
    rwa [inf_insert, Function.update_self, inf_assoc, inf_left_comm,
      inf_congr rfl fun i' m => by rw [Function.update_of_ne (ne m)]] at this

theorem corank_wordSpan_le [Fintype β] {A X : P → L.Sub Unit} {S : P → Set Site} (hS : Pairwise fun p q => Disjoint (S p) (S q))
    (hA : ∀ p, On (S p) (A p)) (hX : ∀ p, On (S p) (X p)) (hB : Pairwise fun i i' => Disjoint (B i) (B i')) (hj : ∀ i, #(B i) = j)
    {r : ℝ} (r0 : 0 ≤ r) (hr : ∀ p, r ≤ rk (A p ⊔ X p)) :
    corank (wordSpan B k (·.inf A) (·.inf X)) ≤ Fintype.card β * (1 - binTail r j k) := by
  have I : Pairwise fun p q => Indep (A p ⊔ X p) (A q ⊔ X q) := fun p q n => On.indep (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (hS n)
  have l : univ.inf (fun i => atLeast (B i) (fun p => A p ⊔ X p) k) ≤ wordSpan B k (·.inf A) (·.inf X) := by
    refine inf_sup_le_of_indep _ (fun i i' n s hs t ht => ?_) fun f hf => ?_
    · exact .finsetInf fun p hp => .symm <| .finsetInf fun q hq => I
        ((hB n).symm.forall_ne_finset ((mem_powersetCard.1 ht).1 hq) ((mem_powersetCard.1 hs).1 hp))
    have e p : A p ⊔ X p = univ.sup fun b : Bool => if b then A p else X p := by simp
    have o p (b : Bool) : On (S p) (if b then A p else X p) := by split <;> (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))
    simp only [← inf_biUnion, e]
    refine inf_sup_le_of_indep _ (fun p q n _ _ _ _ => On.indep (o ..) (o ..) (hS n)) fun b _ => ?_
    rw [inf_ite]
    refine le_sup (f := fun a : Finset P × Finset P => a.1.inf A ⊓ a.2.inf X) (b := (filter _ _, filter _ _))
      (mem_level.2 ⟨disjoint_filter_filter_not .., fun i => ?_⟩)
    obtain ⟨h, rfl⟩ := mem_powersetCard.1 (hf i (mem_univ i))
    rw [filter_union_filter_not_eq]
    exact card_le_card (subset_inter (subset_biUnion_of_mem f (mem_univ i)) h)
  grw [corank_anti l, corank_finsetInf_le, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun i _ => ?_
  grw [corank, ← le_rk_atLeast (I.set_pairwise _) r0 fun p _ => hr p]
  simp [hj]

theorem exc_inf_sup_eq_prod₂ {σ : Type} {A A' : σ → L.Sub Unit} {S : σ → Set Site} (hS : Pairwise fun p q => Disjoint (S p) (S q))
    (hA : ∀ p, On (S p) (A p)) (hA' : ∀ p, On (S p) (A' p)) (l : ∀ p, A' p ≤ A p) (s : Finset σ) :
    exc (s.inf A) (s.sup fun p => A' p ⊓ s.inf A) = ∏ p ∈ s, (rk (A p) - rk (A' p)) := by
  have le (s : Finset σ) : (s.sup fun p => A' p ⊓ s.inf A) ≤ s.inf A := Finset.sup_le fun _ _ => inf_le_right
  rw [excess_of_ge₂ (le s)]
  induction s using Finset.cons_induction with
  | empty => simp
  | cons q s n ih =>
    have d {p} (m : p ∈ s) := (hS (ne_of_mem_of_not_mem m n)).symm
    have o : On (S q)ᶜ (s.inf A) := Class.finsetInf _ fun p m => On.compl (hA p) (d m)
    have o' p (m : p ∈ s) : On (S q)ᶜ (A' p ⊓ s.inf A) := Class.inf _ (On.compl (hA' p) (d m)) o
    have o'' := Class.finsetSup _ o'
    simp only [inf_cons, sup_cons, prod_cons, inf_left_comm _ (A q)]
    rw [← isProduct_inf.flip.finsetSup fun p m => On.indep_compl (hA q) (o' p m), ← inf_assoc, inf_eq_right.2 (l q), sup_comm,
      isProduct_inf.rk_sup (On.indep_compl (hA' q) o) (On.indep_compl (hA' q) o'') (On.indep_compl (hA q) o'') (l q) (le s),
      (On.indep_compl (hA q) o).rk_inf, ← ih]
    ring

theorem excess_wordSpan_le {A A' : P → L.Sub Unit} {X : Finset P → L.Sub κ} {S : P → Set Site}
    (hS : Pairwise fun p q => Disjoint (S p) (S q)) (hA : ∀ p, On (S p) (A p)) (hA' : ∀ p, On (S p) (A' p)) (l : ∀ p, A' p ≤ A p)
    (hX : ∀ t, ∀ p ∉ t, On (S p)ᶜ (X t)) {r : ℝ} (r0 : 0 ≤ r) (hr : ∀ p, rk (A p) - rk (A' p) ≤ r) (n : ℕ)
    {N : L.Sub κ} (hN : ∀ p, On (S p)ᶜ N) :
    exc (wordSpan B (k + n) (fun s => (s.inf A).pow κ) X) (wordSpan B k (fun s => (s.inf A').pow κ) X ⊔ N) ≤
      corank N * ((1 + 2 * r) ^ Fintype.card P / 2 ^ n) := by
  set V := wordSpan B k (fun s => (s.inf A').pow κ) X ⊔ N
  have := corank_nonneg N
  let R (s : Finset P) := {a ∈ level B (k + n) | s ⊆ a.1}.sup fun a => ((a.1 \ s).inf A').pow κ ⊓ X a.2
  let U (s : Finset P) := R s ⊓ (s.inf A).pow κ
  have term {s p} (m : p ∈ s) {Q : L.Sub Unit} (o : On (S p) Q) :
      ∀ a ∈ {a ∈ level B (k + n) | s ⊆ a.1}, Indep (((a.1 \ s).inf A').pow κ ⊓ X a.2) Q := fun a ha => by
    rw [mem_filter, mem_level] at ha
    refine (On.indep_compl o (Class.inf _ (Class.pow _ (Class.finsetInf _ fun q h => ?_)) ?_)).symm
    exacts [On.compl (hA' q) (hS (by grind)), hX _ _ (disjoint_left.1 ha.1.1 (ha.2 m))]
  have I {s p} (m : p ∈ s) {Q : L.Sub Unit} (o : On (S p) Q) : Indep Q (R s) := (Indep.finsetSup (term m o)).symm
  have IA s : Indep (s.inf A) (R s) := .finsetInf fun p m => I m (hA p)
  have small s (h : #s ≤ n) : U s ≤ V := inf_le_left.trans <| Finset.sup_le fun a ha => by
    rw [mem_filter, mem_level] at ha
    refine le_sup_of_le_left <| le_sup (f := fun a : Finset P × Finset P => (a.1.inf A').pow κ ⊓ X a.2) (b := (a.1 \ s, a.2))
      (mem_level.2 ⟨ha.1.1.mono_left sdiff_subset, fun i => ?_⟩)
    have := ((ha.1.2 i).trans (card_le_card (t := (a.1 \ s ∪ a.2) ∩ B i ∪ s) (by grind))).trans (card_union_le ..)
    dsimp only; omega
  have step s (V : L.Sub κ) (lN : N ≤ V) (h : ∀ p ∈ s, U (s.erase p) ≤ V) : exc (U s) V ≤ corank N * r ^ #s := by
    have I' p (m : p ∈ s) := (I m (hA' p)).inf_left (IA s)
    have : R s ⊓ (s.sup fun p => A' p ⊓ s.inf A).pow κ ≤ V := by
      rw [inf_pow_finsetSup fun p m => (I' p m).symm]
      refine Finset.sup_le fun p m => le_trans ?_ (h p m)
      rw [pow_inf, ← inf_assoc, finsetSup_inf_pow (term m (hA' p))]
      refine inf_le_inf (Finset.sup_le fun a ha => le_sup_of_le (b := a) (by grind) ?_) (pow_mono (inf_mono (erase_subset ..)))
      rw [sdiff_erase ((mem_filter.1 ha).2 m), inf_insert, pow_inf]; order
    have i : Indep (s.inf A) N := .finsetInf fun p _ => On.indep_compl (hA p) (hN p)
    have i' := Indep.finsetSup (s := s) fun p _ => (On.indep_compl (hA' p) (hN p)).inf_left i
    have e := isProduct_inf_pow.flip.excess_layer₂ ((IA s).sup_right i).symm i.symm ((Indep.finsetSup I').sup_right i').symm i'.symm le_sup_right
    rw [sup_inf_pow (Indep.finsetSup I').symm i'.symm, exc_inf_sup_eq_prod₂ hS hA hA' l, mul_comm] at e
    refine ((excess_mono₃ (by simp only [U]; order) (by order)).trans e.le).trans ?_
    have pos p (_ : p ∈ s) := sub_nonneg.2 (rk_mono (l p))
    rw [← prod_const]
    exact mul_le_mul (sub_le_sub_right (rk_le_card _) _) (by gcongr; exacts [pos, hr _]) (prod_nonneg pos) (corank_nonneg N)
  have main (F : Finset (Finset P)) (h : ∀ s ∈ F, ∀ p ∈ s, s.erase p ∈ F) :
      exc (F.sup U) V ≤ ∑ s ∈ F, corank N * ((2 * r) ^ #s / 2 ^ n) := by
    induction F using Finset.induction_on_max_value (card (α := P)) with
    | empty => simp [exc]
    | insert s F nm max ih =>
      have h' t (ht : t ∈ insert s F) p (m : p ∈ t) : t.erase p ∈ F :=
        mem_of_mem_insert_of_ne (h t ht p m) fun e => by have := card_erase_lt_of_mem m; grind
      have e : exc (U s ⊔ F.sup U) V = exc (U s) (F.sup U ⊔ V) + exc (F.sup U) V := by simp [exc, sup_assoc]
      rw [sup_insert, sum_insert nm, e]
      refine add_le_add ?_ (ih fun t ht => h' t (mem_insert_of_mem ht))
      obtain c | c := le_total #s n
      · rw [excess_eq_zero₂.2 (le_sup_of_le_right (small s c))]; positivity
      grw [step s _ (le_sup_of_le_right le_sup_right) fun p m => le_sup_of_le_left (le_sup (h' s (by simp) p m))]
      gcongr
      rw [le_div_iff₀' (by positivity), mul_pow]; gcongr; norm_num
  have : wordSpan B (k + n) (fun s => (s.inf A).pow κ) X ≤ univ.sup U := Finset.sup_le fun a ha =>
    le_sup_of_le (mem_univ a.1) (le_inf (le_sup_of_le (b := a) (by simpa) (by simp)) inf_le_left)
  grw [excess_mono₃ this le_rfl, main univ (by simp), ← mul_sum, ← sum_div, add_comm, ← Fintype.sum_pow_mul_eq_add_pow]
  simp

end GaussianFoundations.Fibres
end
end

-- Orbits/Separation.lean
section
noncomputable section
namespace GaussianFoundations.Orbits
open Filter Topology Set

theorem exists_sharp {a b ε : ℝ} (a₀ : 0 ≤ a) (ab : a < b) (b₁ : b ≤ 1) (pos : 0 < ε) : ∃ m n : ℕ, ∀ s ∈ Icc (0 : ℝ) 1,
    (s ≤ a → 1 - (1 - s ^ m) ^ n < ε) ∧ (b ≤ s → (1 - s ^ m) ^ n < ε) := by
  obtain ⟨t, p, q⟩ := exists_between ab
  have t₀ : 0 < t := by linarith
  have low := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg a₀ t₀.le) ((div_lt_one t₀).2 p)).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one a₀ (by linarith))
  have high := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div t₀).2 q))
  obtain ⟨m, low, high⟩ := ((low.eventually_lt_const (u := ε) (by simpa)).and (high.eventually_lt_const pos)).exists
  refine ⟨m, ⌈(t ^ m)⁻¹⌉₊, fun s ⟨s₀, s₁⟩ => ?_⟩
  have one : s ^ m ≤ 1 := pow_le_one₀ s₀ s₁
  refine ⟨fun l => lt_of_le_of_lt ?_ low, fun l => lt_of_le_of_lt ?_ high⟩
  · calc _ ≤ ⌈(t ^ m)⁻¹⌉₊ * s ^ m := by
          have := one_add_mul_le_pow (a := -s ^ m) (by linarith) ⌈(t ^ m)⁻¹⌉₊
          rw [← sub_eq_add_neg] at this; linarith
      _ ≤ ((t ^ m)⁻¹ + 1) * a ^ m := by gcongr; exact (Nat.ceil_lt_add_one (by positivity)).le
      _ = _ := by ring
  · calc _ ≤ Real.exp (-s ^ m) ^ ⌈(t ^ m)⁻¹⌉₊ := pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) _
      _ ≤ _ := by
          rw [← Real.exp_nat_mul, mul_neg, Function.comp, div_pow, div_eq_inv_mul]
          have : 0 ≤ b := by linarith
          gcongr; exact Nat.le_ceil _

section
variable {X Φ : Type*} {s : Φ → X → ℝ} {A A' B B' : Set X}

structure Boolean (s : Φ → X → ℝ) : Prop where
  mem (Y x) : s Y x ∈ Icc 0 1
  zero : ∃ Y, ∀ x, s Y x = 0
  one : ∃ Y, ∀ x, s Y x = 1
  mul (Y Y') : ∃ W, ∀ x, s W x = s Y x * s Y' x
  union (Y Y') : ∃ W, ∀ x, s W x = 1 - (1 - s Y x) * (1 - s Y' x)

def Separated (s : Φ → X → ℝ) (A B : Set X) : Prop := ∀ ε > 0, ∃ Y, (∀ x ∈ A, s Y x < ε) ∧ ∀ x ∈ B, 1 - s Y x < ε

theorem Separated.mono (h : Separated s A B) (a : A' ⊆ A) (b : B' ⊆ B) : Separated s A' B' := fun ε pos =>
  (h ε pos).imp fun _ h => ⟨fun x m => h.1 x (a m), fun x m => h.2 x (b m)⟩

theorem separated_dual : Separated (1 - s · ·) B A ↔ Separated s A B := by simp only [Separated, sub_sub_cancel, and_comm]

namespace Boolean
variable (h : Boolean s)
include h

theorem dual : Boolean (1 - s · ·) :=
  ⟨fun Y x => Icc.one_sub_mem (h.mem Y x), h.one.imp fun _ e => by simp [e], h.zero.imp fun _ e => by simp [e],
    fun Y Y' => (h.union Y Y').imp fun _ e => by simp [e], fun Y Y' => (h.mul Y Y').imp fun _ e => by simp [e]⟩

theorem pow (Y) : ∀ n : ℕ, ∃ W, ∀ x, s W x = s Y x ^ n
  | 0 => by simpa using h.one
  | n + 1 => let ⟨W, e⟩ := pow Y n; by simpa [e, pow_succ] using h.mul W Y

theorem empty : Separated s A ∅ := fun _ pos => h.zero.imp fun _ e => by simp [e, pos]

theorem union_left (a : Separated s A B) (b : Separated s A' B) : Separated s (A ∪ A') B := fun ε pos => by
  obtain ⟨Y, a, a'⟩ := a _ (half_pos pos)
  obtain ⟨Y', b, b'⟩ := b _ (half_pos pos)
  refine (h.mul Y Y').imp fun W e => ⟨fun x m => ?_, fun x m => ?_⟩ <;> rw [e] <;> obtain ⟨_, _⟩ := h.mem Y x <;> obtain ⟨_, _⟩ := h.mem Y' x
  · obtain m | m := m
    exacts [by nlinarith [a x m], by nlinarith [b x m]]
  · nlinarith [a' x m, b' x m]

theorem union_right (a : Separated s A B) (b : Separated s A B') : Separated s A (B ∪ B') :=
  separated_dual.1 (h.dual.union_left (separated_dual.2 a) (separated_dual.2 b))

theorem separated [TopologicalSpace X] (c : ∀ Y, Continuous (s Y)) (cA : IsCompact A) (cB : IsCompact B)
    (lt : ∀ x ∈ A, ∀ y ∈ B, ∃ Y, s Y x < s Y y) : Separated s A B := by
  refine cA.induction_on (p := (Separated s · B)) (separated_dual.1 h.dual.empty) (fun _ _ l k => k.mono l le_rfl) (fun _ _ => h.union_left) fun x m => ?_
  refine cB.induction_on (p := fun B => ∃ U ∈ 𝓝[A] x, Separated s U B) ⟨_, univ_mem, h.empty⟩ (fun _ _ l ⟨U, u, k⟩ => ⟨U, u, k.mono le_rfl l⟩)
    (fun _ _ ⟨U, u, a⟩ ⟨V, v, b⟩ => ⟨_, inter_mem u v, h.union_right (a.mono inter_subset_left le_rfl) (b.mono inter_subset_right le_rfl)⟩) fun y n => ?_
  obtain ⟨Y, lt⟩ := lt x m y n
  obtain ⟨a, xa, lt⟩ := exists_between lt
  obtain ⟨b, ab, lt⟩ := exists_between lt
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (((c Y).tendsto y).eventually_const_le lt), _,
    mem_nhdsWithin_of_mem_nhds (((c Y).tendsto x).eventually_le_const xa), fun ε pos => ?_⟩
  obtain ⟨m, n, k⟩ := exists_sharp ((h.mem Y x).1.trans xa.le) ab (lt.le.trans (h.mem Y y).2) pos
  obtain ⟨Y', e⟩ := h.pow Y m
  obtain ⟨W, e'⟩ := h.dual.pow Y' n
  simp only [e] at e'
  exact ⟨W, fun x l => by linarith [e' x, (k _ (h.mem Y x)).1 l], fun x l => by linarith [e' x, (k _ (h.mem Y x)).2 l]⟩

end Boolean
end

variable {Z : Flow} {V Φ : Type*} {s : Φ → V → Z → ℝ} {τ : Z}

def domain (τ : Z) : Set Z := Z.pos ⁻¹' Ico 0 (Z.pos τ)

theorem measurableSet_domain : MeasurableSet (domain τ) := Z.measurable_pos measurableSet_Ico
theorem isBounded_domain : Bornology.IsBounded (domain τ) := (Z.isCompact_preimage_pos isCompact_Icc).isBounded.subset (preimage_mono Ico_subset_Icc_self)

theorem volume_domain (p : 0 < Z.pos τ) : MeasureTheory.volume.real (domain τ) = Z.pos τ := by
  simp [MeasureTheory.Measure.real, domain, Z.volume_preimage_pos, p.le]

theorem existsUnique_domain (p : 0 < Z.pos τ) (z : Z) : ∃! n : ℤ, z * τ ^ n ∈ domain τ := by
  simpa [domain] using existsUnique_add_zsmul_mem_Ico p (Z.pos z) 0

theorem recurrent (p : 0 < Z.pos τ) (θ : Z) {U : Set Z} (u : U ∈ 𝓝 1) : ∃ (n : ℕ) (k : ℤ), θ ^ (n + 1) * τ ^ k ∈ U := by
  choose k m _ using fun n : ℕ => existsUnique_domain p (θ ^ n)
  obtain ⟨a, _, φ, mono, t⟩ := tendsto_subseq_of_bounded isBounded_domain m
  obtain ⟨δ, pos, sub⟩ := Metric.mem_nhds_iff.1 u
  obtain ⟨N, t⟩ := Metric.cauchySeq_iff'.1 t.cauchySeq δ pos
  obtain ⟨n, e⟩ := Nat.exists_eq_add_of_lt (mono N.lt_add_one)
  refine ⟨n, k (φ (N + 1)) - k (φ N), sub ?_⟩
  rw [Metric.mem_ball, ← dist_mul_left (θ ^ φ N), ← dist_mul_right _ _ (τ ^ k (φ N))]
  convert t (N + 1) (by simp) using 2 <;> simp only [Function.comp, e] <;> group

structure Shares (s : Φ → V → Z → ℝ) : Prop where
  boolean : Boolean fun Y (x : Σ _ : V, Z) => s Y x.1 x.2
  continuous (Y v) : Continuous (s Y v)
  translate (Y u) : ∃ W, ∀ v z, s W v z = s Y v (u * z)
  periodic (v) : ∃ τ, 0 < Z.pos τ ∧ ∀ Y z (n : ℤ), s Y v (z * τ ^ n) = s Y v z

theorem Shares.le_of_le (h : Shares s) {v θ Y} (l : ∀ z, s Y v z ≤ s Y v (z * θ)) (z) : s Y v (z * θ) ≤ s Y v z := le_of_not_gt fun lt => by
  obtain ⟨τ, p, e⟩ := h.periodic v
  obtain ⟨n, k, m⟩ := recurrent p θ ((((h.continuous Y v).comp (continuous_const_mul z)).tendsto' 1 _ (by simp)).eventually_lt_const lt)
  have : Monotone fun n : ℕ => s Y v (z * θ ^ n) := monotone_nat_of_le_succ fun n => by simpa [pow_succ, mul_assoc] using l (z * θ ^ n)
  exact (this (Nat.le_add_left 1 n)).not_gt (by simpa [← mul_assoc, e] using m)

theorem Shares.exists_first (h : Shares s) {I : Finset V} (ne : I.Nonempty)
    (diff : ∀ v ∈ I, ∀ v' ∈ I, ∀ θ, (∀ Y z, s Y v z = s Y v' (z * θ)) → v = v') :
    ∃ v ∈ I, ∀ ε > 0, ∃ Y, (∀ z, s Y v z < ε) ∧ ∀ v' ∈ I, v' ≠ v → ∀ z, 1 - s Y v' z < ε := by
  classical
  let _ : Preorder V := {
    le v v' := ∃ θ, ∀ Y z, s Y v z ≤ s Y v' (z * θ)
    le_refl v := ⟨1, by simp⟩
    le_trans := fun _ _ _ ⟨θ, a⟩ ⟨θ', b⟩ => ⟨θ * θ', fun Y z => mul_assoc z θ θ' ▸ (a Y z).trans (b ..)⟩ }
  obtain ⟨v, m, min⟩ := I.exists_minimal ne
  choose τ p e using h.periodic
  let O v : Set (Σ _ : V, Z) := Sigma.mk v '' closure (domain (τ v))
  have c v : IsCompact (O v) := isBounded_domain.isCompact_closure.image continuous_sigmaMk
  have sep := h.boolean.separated (fun Y => continuous_sigma (h.continuous Y)) (c v) ((I.erase v).isCompact_biUnion fun v _ => c v) <| by
    rintro _ ⟨z, _, rfl⟩ y hy
    obtain ⟨v', n, z', _, rfl⟩ := mem_iUnion₂.1 hy
    obtain ⟨ne, n⟩ := Finset.mem_erase.1 n
    by_contra! l
    have a Y u : s Y v' u ≤ s Y v (u * (z'⁻¹ * z)) := let ⟨W, e⟩ := h.translate Y (u * z'⁻¹); by simpa [e, mul_assoc] using l W
    obtain ⟨θ, b⟩ := min n ⟨_, a⟩
    have b Y u := mul_assoc u _ θ ▸ b Y (u * (z'⁻¹ * z))
    exact ne (diff v' n v m _ fun Y u => (a Y u).antisymm ((b Y u).trans (h.le_of_le (fun u => (a Y u).trans (b Y u)) u)))
  refine ⟨v, m, fun ε pos => (sep ε pos).imp fun Y ⟨a, b⟩ => ⟨fun z => ?_, fun v' n ne z => ?_⟩⟩
  · obtain ⟨k, d, _⟩ := existsUnique_domain (p v) z
    simpa [e] using a _ ⟨_, subset_closure d, rfl⟩
  · obtain ⟨k, d, _⟩ := existsUnique_domain (p v') z
    simpa [e] using b _ (mem_iUnion₂.2 ⟨v', Finset.mem_erase.2 ⟨ne, n⟩, _, subset_closure d, rfl⟩)

end GaussianFoundations.Orbits
end
end

-- Orbits/Packing.lean
section
noncomputable section
namespace GaussianFoundations.Orbits
open Filter Topology MeasureTheory Set Metric Function Bornology
variable {Z : Flow} {Ω : Set Z} {δ : ℝ}

structure Packing (Ω : Set Z) where
  ι : Type
  [fintype : Fintype ι]
  set : ι → Set Z
  pt : ι → Z
  compact (i) : IsCompact (set i)
  pt_mem (i) : pt i ∈ set i
  subset (i) : set i ⊆ Ω
  disjoint : Pairwise (Disjoint on set)

namespace Packing
instance fgx266_1 : FoundationFieldType (@fintype) := @fintype
variable (P : Packing Ω)

abbrev vol (i : P.ι) : ℝ := volume.real (P.set i)

def sum (f : Z → ℝ) : ℝ := ∑ i, P.vol i * f (P.pt i)

def Fine (δ : ℝ) : Prop := volume.real Ω - δ < ∑ i, P.vol i ∧ ∀ i, P.set i ⊆ ball (P.pt i) δ

theorem vol_nonneg (i) : 0 ≤ P.vol i := measureReal_nonneg

theorem sum_vol : ∑ i, P.vol i = volume.real (⋃ i, P.set i) :=
  (measureReal_iUnion_fintype P.disjoint (fun i => (P.compact i).measurableSet) fun i => (P.compact i).measure_ne_top).symm

theorem sum_vol_le (b : IsBounded Ω) : ∑ i, P.vol i ≤ volume.real Ω :=
  P.sum_vol.trans_le (measureReal_mono (iUnion_subset P.subset) b.measure_lt_top.ne)

theorem exists_fine (m : MeasurableSet Ω) (b : IsBounded Ω) (pos : 0 < δ) : ∃ P : Packing Ω, P.Fine δ := by
  classical
  obtain ⟨A, mA, bA, dA, all, dis⟩ := SeparableSpace.exists_measurable_partition_diam_le Z (half_pos pos)
  have fin n : volume (A n ∩ Ω) ≠ ⊤ := (b.subset inter_subset_right).measure_lt_top.ne
  have sum : ∑' n, volume (A n ∩ Ω) = volume Ω := by
    rw [← measure_iUnion (dis.mono fun _ _ h => h.mono inter_subset_left inter_subset_left) fun n => (mA n).inter m,
      ← iUnion_inter, all, univ_inter]
  have := ENNReal.hasSum_toReal (sum.trans_ne b.measure_lt_top.ne)
  rw [← ENNReal.tsum_toReal_eq fin, sum] at this
  obtain ⟨s, hs⟩ := (this.eventually_const_lt (sub_lt_self _ pos)).exists
  obtain ⟨η, η₀, hη⟩ := exists_pos_mul_lt (sub_pos.2 hs) (s.card : ℝ)
  choose K sub c lt using fun n => ((mA n).inter m).exists_isCompact_lt_add (fin n) (ENNReal.ofReal_pos.2 η₀).ne'
  let t := s.filter fun n => (K n).Nonempty
  choose pt mem using fun n : t => (Finset.mem_filter.1 n.2).2
  have sub' n := (sub n).trans inter_subset_left
  refine ⟨⟨t, (K ·), pt, (c ·), mem, fun n => (sub n).trans inter_subset_right,
    fun i j h => (dis (Subtype.coe_ne_coe.2 h)).mono (sub' i) (sub' j)⟩, ?_, fun (n : t) x h =>
    ((dist_le_diam_of_mem (bA n) (sub' n h) (sub' n (mem n))).trans (dA n)).trans_lt (half_lt_self pos)⟩
  change (volume Ω).toReal - δ < ∑ n : t, volume.real (K n)
  rw [Finset.sum_coe_sort t fun n => volume.real (K n), Finset.sum_filter_of_ne fun n _ => nonempty_of_measureReal_ne_zero]
  have := Finset.sum_le_sum (s := s) fun n _ => ENNReal.toReal_le_add (lt n).le (c n).measure_ne_top ENNReal.ofReal_ne_top
  simp only [ENNReal.toReal_ofReal η₀.le, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at this
  unfold Measure.real; linarith

end Packing

def fine (Ω : Set Z) : Filter (Packing Ω) := ⨅ δ > 0, 𝓟 {P | P.Fine δ}

theorem eventually_fine (pos : 0 < δ) : ∀ᶠ P in fine Ω, P.Fine δ := mem_iInf_of_mem δ (mem_iInf_of_mem pos (mem_principal_self _))

theorem fine_neBot (m : MeasurableSet Ω) (b : IsBounded Ω) : (fine Ω).NeBot := by
  have mono {a b : ℝ} (l : a ≤ b) (P : Packing Ω) (h : P.Fine a) : P.Fine b := ⟨by linarith [h.1], fun i => (h.2 i).trans (ball_subset_ball l)⟩
  exact (hasBasis_biInf_principal' (p := fun δ : ℝ => δ > 0) (s := fun δ => {P : Packing Ω | P.Fine δ})
    (fun a p b q => ⟨min a b, lt_min p q, mono (min_le_left ..), mono (min_le_right ..)⟩) ⟨1, one_pos⟩).neBot_iff.2 (Packing.exists_fine m b)

theorem tendsto_sum (b : IsBounded Ω) {f : Z → ℝ} (c : Continuous f) : Tendsto (·.sum f) (fine Ω) (𝓝 (∫ z in Ω, f z)) := by
  refine Metric.tendsto_nhds.2 fun ε pos => ?_
  have k := b.isCompact_closure
  obtain ⟨C, C₀, bound⟩ := (k.image c).isBounded.exists_pos_norm_le
  obtain ⟨η, η₀, hη⟩ := exists_pos_mul_lt pos (volume.real Ω + C)
  obtain ⟨δ, δ₀, near⟩ := Metric.uniformContinuousOn_iff.1 (k.uniformContinuousOn_of_continuous c.continuousOn) η η₀
  filter_upwards [eventually_fine η₀, eventually_fine δ₀] with P ⟨gap, _⟩ ⟨_, mesh⟩
  have int : IntegrableOn f Ω := (c.continuousOn.integrableOn_compact k).mono_set subset_closure
  have m i := (P.compact i).measurableSet
  have rest := norm_setIntegral_le_of_norm_le_const (μ := volume) (b.subset (sdiff_subset (t := ⋃ i, P.set i))).measure_lt_top
    fun x h => bound _ ⟨x, subset_closure h.1, rfl⟩
  rw [setIntegral_sdiff (.iUnion m) int (iUnion_subset P.subset), integral_iUnion_fintype m P.disjoint fun i => int.mono_set (P.subset i),
    measureReal_sdiff (iUnion_subset P.subset) (.iUnion m) b.measure_lt_top.ne, ← P.sum_vol, ← dist_eq_norm'] at rest
  have each i : dist (P.vol i * f (P.pt i)) (∫ z in P.set i, f z) ≤ η * P.vol i := by
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun z => f z - f (P.pt i)) (P.compact i).measure_lt_top
      fun x h => (near _ (subset_closure (P.subset i h)) _ (subset_closure (P.subset i (P.pt_mem i))) (mesh i h)).le
    rwa [integral_sub (int.mono_set (P.subset i)) (integrableOn_const (P.compact i).measure_ne_top), setIntegral_const, ← dist_eq_norm'] at this
  have := dist_sum_sum_le_of_le Finset.univ fun i _ => each i
  rw [← Finset.mul_sum] at this
  refine ((dist_triangle ..).trans (add_le_add this rest)).trans_lt ?_
  nlinarith [P.sum_vol_le b]

theorem tendsto_sum_vol (b : IsBounded Ω) : Tendsto (fun P => ∑ i, P.vol i) (fine Ω) (𝓝 (volume.real Ω)) := by
  simpa [Packing.sum] using tendsto_sum b (continuous_const (y := 1))

end GaussianFoundations.Orbits
end
end

-- Orbits/ExactReturn.lean
section
noncomputable section
namespace GaussianFoundations.Orbits
open Filter Topology Set MeasureTheory Metric Subgroup
open scoped ENNReal
variable {Z : Flow} {H : Subgroup Z} {r L : ℝ} {π : Z}

variable (Z) in
def Small (r : ℝ) : Prop := ∀ u : Z, (∀ n : ℕ, dist (u ^ n) 1 < r) → u = 1

theorem exists_small (lie : Z.Lie) : ∃ r > 0, Small Z r := by
  obtain ⟨V, v, h⟩ := lie
  obtain ⟨r, p, sub⟩ := Metric.mem_nhds_iff.1 v
  refine ⟨r, p, fun u k => zpowers_eq_bot.1 (h _ ?_)⟩
  rintro _ ⟨n | n, rfl⟩ <;> apply sub
  · simpa using k n
  · rw [mem_ball, ← dist_inv_inv]; simpa using k _

theorem no_short (small : Small Z r) (le : 2 * r ≤ L) (h : ∀ u ∈ H, |Z.pos u| ≤ L → dist u 1 < r) (u) (m : u ∈ H) (l : |Z.pos u| ≤ L) : u = 1 :=
  small u fun n => by
    induction n with
    | zero => simpa using dist_nonneg.trans_lt (h u m l)
    | succ n ih =>
      refine h _ (pow_mem m _) ?_
      have := (Z.abs_pos_sub_le _ _).trans (Z.dist_mul_mul_le (u ^ n) u 1 1)
      rw [mul_one, Z.pos_one, sub_zero, ← pow_succ] at this
      linarith [h u m l]

theorem exists_period (L₀ : 0 < L) (h : ∀ u ∈ H, |Z.pos u| ≤ L → u = 1) (ne : H ≠ ⊥) : ∃ τ, L < Z.pos τ ∧ H = zpowers τ := by
  let A : AddSubgroup ℝ := (H.map Z.posHom).toAddSubgroup'
  have mem t : t ∈ A ↔ ∃ u ∈ H, Z.pos u = t := .rfl
  have cyc := AddSubgroup.cyclic_of_isolated_zero (H := A) L₀ <| Set.disjoint_left.2 fun t m ⟨p, q⟩ => by
    obtain ⟨u, n, rfl⟩ := (mem t).1 m
    simp [h u n (by rw [abs_of_pos p]; exact q.le)] at p
  obtain ⟨a, ha⟩ := A.isAddCyclic_iff_exists_zmultiples_eq.mp cyc
  have e := ha.symm
  rw [← zmultiples_abs] at e
  obtain ⟨τ, m, p⟩ := (mem |a|).1 (by simp [e])
  have : H = zpowers τ := le_antisymm (fun u n => by
    obtain ⟨k, q⟩ := AddSubgroup.mem_zmultiples_iff.1 (e ▸ (mem _).2 ⟨u, n, rfl⟩)
    exact ⟨k, div_eq_one.1 (h _ (div_mem (zpow_mem m _) n) (by simp [← q, p, L₀.le]))⟩) (zpowers_le.2 m)
  exact ⟨τ, lt_of_not_ge fun l => ne (by rw [this, zpowers_eq_bot]; exact h τ m (by simpa [p] using l)), this⟩

theorem mem_of_near [IsMulCommutative Z] (small : Small Z r) (le : 3 * r ≤ L) (h : ∀ u ∈ H, |Z.pos u| ≤ L → u = 1)
    (near : ∀ k : ℕ, ∃ u ∈ H, dist (π ^ k) u < r) : π ∈ H := by
  choose u m d using near
  have p k := abs_le.1 ((Z.abs_pos_sub_le _ _).trans (d k).le)
  have e k : u k = u 1 ^ k := by
    induction k with
    | zero => rw [pow_zero]; exact h _ (m 0) (by have := p 0; simp only [pow_zero, Z.pos_one] at this; grind)
    | succ k ih =>
      rw [pow_succ, ← ih, ← div_eq_one]
      refine h _ (div_mem (m _) (mul_mem (m _) (m _))) ?_
      have a := p (k + 1); have b := p k; have c := p 1
      rw [pow_add, Z.pos_mul] at a
      rw [Z.pos_div, Z.pos_mul, abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
  convert m 1
  refine mul_inv_eq_one.1 (small _ fun n => ?_)
  rw [Commute.mul_pow (mul_comm' _ _), inv_pow, ← e, ← dist_mul_right _ _ (u n)]
  simpa using d n

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measure_no_difference (μ : Measure Ω) {B : ℕ → Set Ω} {ε} (h : ∀ j, μ (B j) ≤ ε) : μ {v | ∃ k, ∀ j, v ∈ B j ∨ v ∈ B (k + j)} ≤ 4 * ε := by
  let S (K : ℕ) := {v | ∃ k ≤ K, ∀ j, v ∈ B j ∨ v ∈ B (k + j)}
  refine le_trans (measure_mono (t := ⋃ K, S K) fun v ⟨k, e⟩ => mem_iUnion.2 ⟨k, k, le_rfl, e⟩) ?_
  rw [Monotone.measure_iUnion (s := S) fun _ _ l v ⟨k, m, e⟩ => ⟨k, m.trans l, e⟩]
  refine iSup_le fun K => (ENNReal.mul_le_mul_iff_right (a := (K + 1 : ℕ)) (by simp) (by simp)).1 ?_
  let f j : Ω → ℝ≥0∞ := (toMeasurable μ (B j)).indicator 1
  have m j : Measurable (f j) := measurable_one.indicator (measurableSet_toMeasurable ..)
  refine le_trans ?_ ((mul_meas_ge_le_lintegral (μ := μ) (f := fun v => 2 * ∑ j ∈ .range (2 * (K + 1)), f j v) (by fun_prop) (K + 1 : ℕ)).trans ?_)
  · refine mul_le_mul_right (measure_mono (s := S K) fun v ⟨k, l, e⟩ => ?_) _
    calc _ = ∑ _ ∈ Finset.range (K + 1), (1 : ℝ≥0∞) := by simp
      _ ≤ ∑ j ∈ Finset.range (K + 1), (f j v + f (k + j) v) := Finset.sum_le_sum fun j _ => by
          obtain e | e := e j <;> simp [f, subset_toMeasurable μ _ e]
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, two_mul]
          refine add_le_add (Finset.sum_le_sum_of_subset (by simp)) (le_trans ?_ (Finset.sum_le_sum_of_subset (s := .range (k + (K + 1))) (by simp; omega)))
          rw [Finset.sum_range_add _ k]; exact le_add_self
  · rw [lintegral_const_mul _ (by fun_prop), lintegral_finsetSum _ fun j _ => m j]
    calc _ ≤ 2 * ∑ _ ∈ Finset.range (2 * (K + 1)), ε := by gcongr with j; simpa [f] using h j
      _ = _ := by simp; ring

theorem tendsto_union {P : Type*} {l : Filter P} {μ : P → Measure Ω} {A B C : P → Set Ω} (a : Tendsto (fun p => μ p (A p)) l (𝓝 0))
    (b : Tendsto (fun p => μ p (B p)) l (𝓝 0)) (sub : ∀ p, C p ⊆ A p ∪ B p) : Tendsto (fun p => μ p (C p)) l (𝓝 0) :=
  tendsto_nhds_bot_mono' (by simpa using a.add b) fun p => (measure_mono (sub p)).trans (measure_union_le ..)

theorem tendsto_periodic [IsMulCommutative Z] (lie : Z.Lie) {P : Type*} {l : Filter P} {μ : P → Measure Ω} {H : Ω → Subgroup Z} {π : P → Z}
    (ne : ∀ p, π p ≠ 1) (free : ∀ u ≠ 1, ∃ V ∈ 𝓝 u, Tendsto (μ · {v | ∃ z ∈ V, z ∈ H v}) l (𝓝 0))
    (near : ∀ r > 0, ∀ ε > 0, ∀ᶠ p in l, ∀ j : ℕ, μ p {v | ¬∃ u ∈ H v, dist (π p ^ (j + 1)) u < r} ≤ ε) (L : ℝ) :
    Tendsto (fun p => μ p {v | ¬∃ τ, L < Z.pos τ ∧ H v = zpowers τ ∧ π p ∈ H v}) l (𝓝 0) := by
  obtain ⟨r, r₀, small⟩ := exists_small lie
  obtain ⟨M, LM, rM⟩ := exists_ge_ge L (3 * r)
  have one {K : Set Z} (c : IsCompact K) (n : 1 ∉ K) : Tendsto (μ · {v | ∃ z ∈ K, z ∈ H v}) l (𝓝 0) :=
    c.induction_on (p := fun K => Tendsto (μ · {v | ∃ z ∈ K, z ∈ H v}) l (𝓝 0)) (by simpa using tendsto_const_nhds)
      (fun _ _ s t => tendsto_union t t fun _ _ ⟨z, m, e⟩ => .inl ⟨z, s m, e⟩)
      (fun _ _ a b => tendsto_union a b fun _ _ ⟨z, m, e⟩ => m.imp (⟨z, ·, e⟩) (⟨z, ·, e⟩))
      fun u m => (free u (ne_of_mem_of_not_mem m n)).imp fun _ h => ⟨mem_nhdsWithin_of_mem_nhds h.1, h.2⟩
  have two : Tendsto (fun p => μ p {v | ¬∀ k : ℕ, ∃ u ∈ H v, dist (π p ^ k) u < r}) l (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.2 fun ε pos => (near _ (half_pos r₀) (ε / 4) (by simpa using pos.ne')).mono fun p h => ?_
    refine (measure_mono fun v n => ?_).trans ((measure_no_difference _ h).trans ENNReal.mul_div_le)
    refine (not_forall.1 n).imp fun k n j => not_and_or.1 fun ⟨⟨u, m, a⟩, u', m', b⟩ => n ⟨_, mul_mem m' (inv_mem m), ?_⟩
    have := Z.dist_mul_mul_le (π p ^ (k + j + 1)) (π p ^ (j + 1))⁻¹ u' u⁻¹
    rw [dist_inv_inv, show π p ^ (k + j + 1) * (π p ^ (j + 1))⁻¹ = π p ^ k by group] at this
    linarith
  refine tendsto_union (one ((Z.isCompact_setOf_pos_mem_Icc (-M) M).diff (isOpen_ball (x := 1) (ε := r))) (by simp [r₀])) two fun p v n => ?_
  refine or_iff_not_imp_left.2 fun a b => n ?_
  have h := no_short (H := H v) (L := M) small (by linarith) fun u m l => not_not.1 fun n => a ⟨u, ⟨abs_le.1 l, n⟩, m⟩
  have m := mem_of_near small rM h b
  exact (exists_period (by linarith) h fun e => ne p (by simpa [e] using m)).imp fun τ e => ⟨by linarith [e.1], e.2, m⟩

end GaussianFoundations.Orbits
end
end

-- Zeros/Energy.lean
section
noncomputable section
namespace GaussianFoundations.Zeros
open MeasureTheory Filter Topology
variable {Z : Flow}

def mass (A : Z → ℝ) : ℝ := ∫ σ, A σ

def comass (A : Z → ℝ) : ℝ := ∫ σ, Z.exp σ * A σ

def transpose (A : Z → ℝ) (σ : Z) : ℝ := (Z.exp σ)⁻¹ * A σ⁻¹

def shift (z : Z) (A : Z → ℝ) (σ : Z) : ℝ := A (σ * z⁻¹)

def conv (A B : Z → ℝ) (z : Z) : ℝ := ∫ y, A (z * y⁻¹) * B y

structure IsOpenProfile (A : Z → ℝ) : Prop where
  nonneg : 0 ≤ A
  lsc : LowerSemicontinuous A
  bdd : BddAbove (Set.range A)
  compact : HasCompactSupport A

structure Energy (Z : Flow) where
  Fin : (Z → ℝ) → Prop
  E : (Z → ℝ) → ℝ
  profile {A} : Fin A → IsOpenProfile A
  nonneg {A} : Fin A → 0 ≤ E A
  smul {A} {t : ℝ} : Fin A → 0 ≤ t → Fin (t • A) ∧ E (t • A) = t ^ 2 * E A
  add {A B} : Fin A → Fin B → Fin (A + B) ∧ √(E (A + B)) ≤ √(E A) + √(E B)
  transpose {A} : Fin A → Fin (Zeros.transpose A) ∧ E (Zeros.transpose A) = E A
  shift {A} (z) : Fin A → Fin (Zeros.shift z A) ∧ E (Zeros.shift z A) = Z.exp z * E A
  lattice {A B} : Fin A → Fin B → Fin (A ⊔ B) ∧ Fin (A ⊓ B) ∧
    (E (A ⊔ B) - mass (A ⊔ B) * comass (A ⊔ B)) + (E (A ⊓ B) - mass (A ⊓ B) * comass (A ⊓ B)) ≤
      (E A - mass A * comass A) + (E B - mass B * comass B)
  lsc {A : ℕ → Z → ℝ} {B M : Z → ℝ} {c : ℝ} : IsOpenProfile B → IsOpenProfile M → (∀ n, Fin (A n) ∧ E (A n) ≤ c ∧ A n ≤ M) →
    Tendsto (fun n => ∫ σ, |A n σ - B σ|) atTop (𝓝 0) → Fin B ∧ E B ≤ c
  bump {U} : U ∈ 𝓝 (1 : Z) → ∃ A, Fin A ∧ Continuous A ∧ 0 < A 1 ∧ tsupport A ⊆ U
  cancel {A} : Fin A → Continuous A → ∀ ε > 0, ∃ δ > 0, ∀ R, Fin R → Continuous R → E R ≤ δ → E A ≤ E (A + R) + ε
  conv {A B} : Fin A → Continuous A → Fin B → Continuous B → Fin (Zeros.conv A B) ∧ E (Zeros.conv A B) ≤ E A * E B

structure Energy.Tame (𝓔 : Energy Z) (A : Z → ℝ) : Prop where
  fin : 𝓔.Fin A
  continuous : Continuous A

def Energy.len (𝓔 : Energy Z) (A B C : Z → ℝ) : ℝ :=
  mass B * comass C + comass B * mass C - (𝓔.E (A + B + C) - 𝓔.E (A + B) - 𝓔.E (A + C) + 𝓔.E A)

structure Energy.Crosses (𝓔 : Energy Z) (κ : Measure Z) : Prop where
  one : κ {1} = 0
  finite {K} : IsCompact K → 1 ∉ K → κ K < ⊤
  conj (g : Z) : κ.map (fun z => g * z * g⁻¹) = κ
  inv : κ.map (·⁻¹) = κ.withDensity fun z => .ofReal (Z.exp z)⁻¹
  len {A B C} : 𝓔.Tame A → 𝓔.Tame B → 𝓔.Tame C → Disjoint (tsupport B) (tsupport C) →
    𝓔.len A B C = ∫ z, (∫ σ, Z.exp σ * B σ * C (σ * z)) ∂κ

end GaussianFoundations.Zeros
end
end

-- Zeros/AnalyticHypotheses.lean
section
noncomputable section
namespace GaussianFoundations.Zeros
open MeasureTheory Filter Topology Set ArithmeticFunction
open Complex (I)
open scoped ContDiff
variable {Z : Flow}

def zetaOrder (t : ℝ) : ℕ := analyticOrderNatAt riemannZeta (1 / 2 + t * I)

def tilde (A : ℝ → ℝ) (t : ℝ) : ℂ := ∫ ξ : ℝ, A ξ * Complex.exp ((1 / 2 + t * I) * ξ)

def primeMeasure : Measure ℝ := (volume.restrict (Ioi 0)).withDensity (fun ξ => .ofReal (1 - Real.exp (-2 * ξ))⁻¹) +
  .sum fun n : ℕ => ENNReal.ofReal (vonMangoldt n) • .dirac (Real.log n)

class Riemann : Prop where
  summable : Summable fun t : ℝ => zetaOrder t / (1 + t ^ 2)
  centre : zetaOrder 0 = 0
  explicit {A : ℝ → ℝ} : ContDiff ℝ ∞ A → HasCompactSupport A → tsupport A ⊆ Ioi 0 →
    HasSum (fun t => zetaOrder t * tilde A t) ((∫ ξ, A ξ) + (∫ ξ, Real.exp ξ * A ξ) - ∫ ξ, A ξ ∂primeMeasure : ℝ)
  narrow {χ : ℝ → ℝ} : ContDiff ℝ ∞ χ → HasCompactSupport χ → ∀ ε > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
    ∑' t, zetaOrder t * ‖tilde (fun ξ => χ (ξ / r)) t‖ ^ 2 ≤ Real.log r⁻¹ * r * ((∫ ξ, χ ξ ^ 2) + ε)

def Periodic (κ : Measure Z) : Prop := ∃ C : ℝ, ∀ᶠ p : ℕ in atTop, p.Prime → ∃ (ℓ : ℝ) (k : ℕ), Real.log p = k * ℓ ∧
  ∀ j : ℕ, 0 < j → .ofReal (ℓ * (1 - C * Real.exp (-(j * ℓ)))) ≤ κ {z | Z.pos z = j * ℓ}

def FiniteLoss (κ : Measure Z) : Prop :=
  Summable fun n : ℕ => max (vonMangoldt n - κ.real {z | Z.pos z = Real.log n}) 0 / √n

class LossIsFinite : Prop where
  out {Z : Flow} {𝓔 : Energy Z} {κ} : 𝓔.Crosses κ → Periodic κ → FiniteLoss κ

structure URep (Z : Flow) where
  ι : Type
  [fintype : Fintype ι]
  [dec : DecidableEq ι]
  hom : Z →* Matrix ι ι ℂ
  continuous : Continuous hom
  unitary (z) : hom z⁻¹ = star (hom z)
  real (t) : hom (Z.real t) = 1

instance fgx766_1 : FoundationFieldType (@URep.fintype) := @URep.fintype
instance fgx766_2 : FoundationFieldType (@URep.dec) := @URep.dec

def URep.char (σ : URep Z) (z : Z) : ℂ := (σ.hom z).trace

def URep.Irreducible (σ : URep Z) : Prop := Nonempty σ.ι ∧ ∀ M, (∀ z, Commute M (σ.hom z)) → ∃ c : ℂ, M = c • 1

def Irr (Z : Flow) : Set (Z → ℂ) := URep.char '' {σ | σ.Irreducible}

def trace (χ : Z → ℂ) (t : ℝ) (A : Z → ℝ) : ℂ := ∫ z, A z * Complex.exp ((1 / 2 + t * I) * Z.pos z) * χ z

def normSq (χ : Z → ℂ) (t : ℝ) (A : Z → ℝ) : ℝ := (trace χ t (conv (transpose A) A)).re

structure Spectrum (Z : Flow) where
  m : (Z → ℂ) → ℝ → ℝ
  irr {χ t} : m χ t ≠ 0 → χ ∈ Irr Z
  one_le {χ t} : m χ t ≠ 0 → 1 ≤ m χ t
  conj (χ t) : m (star χ) (-t) = m χ t
  summable (χ) : Summable fun t => m χ t / (1 + t ^ 2)
  zeta (t) : m 1 t = zetaOrder t

def Spectrum.τ (S : Spectrum Z) (A : Z → ℝ) : ℝ := (∑' π : (Z → ℂ) × ℝ, S.m π.1 π.2 * (trace π.1 π.2 A).re) / 2

structure Spectrum.Gives (S : Spectrum Z) (𝓔 : Energy Z) : Prop where
  hasSum {A} : 𝓔.Fin A → HasSum (fun π : (Z → ℂ) × ℝ => S.m π.1 π.2 * normSq π.1 π.2 A) (2 * 𝓔.E A)
  fin {A} : IsOpenProfile A → Summable (fun π : (Z → ℂ) × ℝ => S.m π.1 π.2 * normSq π.1 π.2 A) → 𝓔.Fin A

class EnergyFormula : Prop where
  out {Z : Flow} {𝓔 : Energy Z} {κ} : 𝓔.Crosses κ → FiniteLoss κ → ∃ S : Spectrum Z, S.Gives 𝓔

def flowTestFunctions (Z : Flow) : Submodule ℝ (Z → ℝ) := .span ℝ {f | ∃ (φ : ℝ → ℝ) (σ : URep Z) (M : Matrix σ.ι σ.ι ℂ),
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ f = fun z => φ (Z.pos z) * (M * σ.hom z).trace.re}

def Spectrum.Integral (S : Spectrum Z) : Prop := ∀ χ t, ∃ n : ℕ, S.m χ t = n

def Full (κ : Measure Z) : Prop := (κ.map Z.pos).restrict (Ioi 0) = primeMeasure

class IsFull : Prop where
  out {Z : Flow} {𝓔 : Energy Z} {κ} {S : Spectrum Z} : 𝓔.Crosses κ → S.Gives 𝓔 → Full κ

def Frobenius (κ : Measure Z) (N : ℕ) (θ : ℕ → Z) : Prop := ∀ p : ℕ, p.Prime → N ≤ p →
  Z.pos (θ p) = Real.log p ∧ ∀ j : ℕ, 0 < j → .ofReal (Real.log p) ≤ κ (conjugatesOf (θ p ^ j))

structure EulerProducts (N : ℕ) (θ : ℕ → Z) : Prop where
  hasLFunctions₂ : Statement.HasLFunctions N fun p => (⟨Z.phase (θ p), Z.pos_phase _⟩ : Z.ker)
  chebotarev (f : Z → ℝ) : Continuous f → HasCompactSupport f → (∀ x y, f (x * y) = f (y * x)) →
    Tendsto (fun x => ∑' p : Nat.Primes, Real.log p.1 / p.1 * f (θ p.1 * Z.real (-x))) atTop (𝓝 (∫ z, f z))

class GivesEulerProducts : Prop where
  out {Z : Flow} {𝓔 : Energy Z} {κ} {S : Spectrum Z} {N} {θ : ℕ → Z} :
    𝓔.Crosses κ → S.Gives 𝓔 → S.Integral → Frobenius κ N θ → EulerProducts N θ

end GaussianFoundations.Zeros
end
end

-- Zeros/HarmonicAnalysis/Convolution.lean
section
noncomputable section
namespace GaussianFoundations.Zeros
open MeasureTheory Filter Topology Set Function
open scoped Pointwise
variable {Z : Flow} {A B C : Z → ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def leftShift₂ (z : Z) (A : Z → ℝ) (σ : Z) : ℝ := A (z⁻¹ * σ)

structure IsBdd (A : Z → ℝ) : Prop where
  measurable : Measurable A
  bdd : ∃ c, ∀ z, |A z| ≤ c
  compact : HasCompactSupport A

section
variable (A B) (z w : Z) (t : ℝ)

theorem conv_apply' : conv A B z = ∫ y, A y * B (y⁻¹ * z) := by
  rw [conv, ← integral_mul_right_eq_self _ z, ← integral_inv_eq_self]; simp

@[simp] theorem zero_conv : conv 0 A = 0 := by ext; simp [conv]
@[simp] theorem conv_zero : conv A 0 = 0 := by ext; simp [conv]
@[simp] theorem smul_conv : conv (t • A) B = t • conv A B := by ext; simp [conv, mul_assoc, integral_const_mul]
@[simp] theorem conv_smul : conv A (t • B) = t • conv A B := by ext; simp [conv, mul_left_comm _ t, integral_const_mul]
@[simp] theorem neg_conv : conv (-A) B = -conv A B := by ext; simp [conv, integral_neg]
@[simp] theorem conv_neg : conv A (-B) = -conv A B := by ext; simp [conv, integral_neg]

@[simp] theorem transpose_transpose : transpose (transpose A) = A := by ext z; simp [transpose, (Z.exp_pos z).ne']
@[simp] theorem transpose_zero : transpose (0 : Z → ℝ) = 0 := by ext; simp [transpose]
@[simp] theorem transpose_add : transpose (A + B) = transpose A + transpose B := by ext; simp [transpose, mul_add]
@[simp] theorem transpose_sub : transpose (A - B) = transpose A - transpose B := by ext; simp [transpose, mul_sub]
@[simp] theorem transpose_neg : transpose (-A) = -transpose A := by ext; simp [transpose]
@[simp] theorem transpose_smul : transpose (t • A) = t • transpose A := by ext; simp [transpose, mul_left_comm]

theorem transpose_conv : transpose (conv A B) = conv (transpose B) (transpose A) := by
  ext z
  rw [conv_apply', transpose, conv, ← integral_const_mul, ← integral_inv_eq_self]
  congr with y
  have := Z.exp_pos y
  simp [transpose]; field_simp

@[simp] theorem shift_one : shift 1 A = A := by ext; simp [shift]
@[simp] theorem leftShift₂_one : leftShift₂ 1 A = A := by ext; simp [leftShift₂]
theorem shift_shift : shift w (shift z A) = shift (z * w) A := by ext; simp [shift, mul_assoc]
theorem leftShift₂_leftShift₂ : leftShift₂ z (leftShift₂ w A) = leftShift₂ (z * w) A := by ext; simp [leftShift₂, mul_assoc]
theorem leftShift₂_real : leftShift₂ (Z.real t) A = shift (Z.real t) A := by ext; simp [leftShift₂, shift, ← Z.real_neg, Z.real_comm]
@[simp] theorem shift_zero : shift z 0 = 0 := rfl
@[simp] theorem shift_add : shift z (A + B) = shift z A + shift z B := rfl
@[simp] theorem shift_sub : shift z (A - B) = shift z A - shift z B := rfl
@[simp] theorem shift_smul : shift z (t • A) = t • shift z A := rfl
theorem conv_shift : conv A (shift z B) = shift z (conv A B) := by ext; simp [conv_apply', shift, mul_assoc]
theorem leftShift₂_conv : conv (leftShift₂ z A) B = leftShift₂ z (conv A B) := by ext; simp [conv, leftShift₂, mul_assoc]

theorem shift_conv : conv (shift z A) B = conv A (leftShift₂ z B) := by
  ext x; rw [eq_comm, conv, ← integral_mul_left_eq_self _ z]; simp [conv, shift, leftShift₂, mul_assoc]

theorem transpose_shift : transpose (shift z A) = Z.exp z • leftShift₂ z⁻¹ (transpose A) := by
  have := Z.exp_pos z
  ext; simp [transpose, shift, leftShift₂]; field_simp

theorem transpose_leftShift₂ : transpose (leftShift₂ z A) = Z.exp z • shift z⁻¹ (transpose A) := by
  have := Z.exp_pos z
  ext; simp [transpose, shift, leftShift₂]; field_simp

@[simp] theorem mass_zero : mass (0 : Z → ℝ) = 0 := by simp [mass]
@[simp] theorem comass_zero : comass (0 : Z → ℝ) = 0 := by simp [comass]
@[simp] theorem mass_smul : mass (t • A) = t * mass A := integral_const_mul ..
@[simp] theorem comass_smul : comass (t • A) = t * comass A := by simp [comass, mul_left_comm _ t, integral_const_mul]
@[simp] theorem mass_shift : mass (shift z A) = mass A := integral_mul_right_eq_self ..
@[simp] theorem mass_leftShift₂ : mass (leftShift₂ z A) = mass A := integral_mul_left_eq_self ..
@[simp] theorem mass_transpose : mass (transpose A) = comass A := by rw [mass, ← integral_inv_eq_self]; simp [transpose, comass]
@[simp] theorem comass_transpose : comass (transpose A) = mass A := by rw [← mass_transpose, transpose_transpose]

@[simp] theorem comass_shift : comass (shift z A) = Z.exp z * comass A := by rw [← mass_transpose, transpose_shift]; simp
@[simp] theorem comass_leftShift₂ : comass (leftShift₂ z A) = Z.exp z * comass A := by rw [← mass_transpose, transpose_leftShift₂]; simp

theorem support_conv : support (conv A B) ⊆ support A * support B := fun z h => by
  obtain ⟨y, h⟩ := exists_ne_zero_of_integral_ne_zero h
  exact ⟨_, left_ne_zero_of_mul h, _, right_ne_zero_of_mul h, by simp⟩

theorem tsupport_transpose : tsupport (transpose A) = (tsupport A)⁻¹ := by
  rw [tsupport, tsupport, inv_closure]; congr 1; ext z; simp [transpose, (Z.exp_pos z).ne']

theorem tsupport_shift : tsupport (shift z A) = (· * z⁻¹) ⁻¹' tsupport A := tsupport_comp_eq_preimage A (.mulRight z⁻¹)
theorem tsupport_leftShift₂ : tsupport (leftShift₂ z A) = (z⁻¹ * ·) ⁻¹' tsupport A := tsupport_comp_eq_preimage A (.mulLeft z⁻¹)

end

theorem conv_comm (h : ∀ x y, A (x * y) = A (y * x)) (B : Z → ℝ) : conv A B = conv B A := by
  ext z; rw [conv, conv_apply']; simp only [h z, mul_comm]

theorem conv_nonneg (a : 0 ≤ A) (b : 0 ≤ B) : 0 ≤ conv A B := fun _ => integral_nonneg fun _ => mul_nonneg (a _) (b _)
theorem transpose_nonneg (a : 0 ≤ A) : 0 ≤ transpose A := fun z => mul_nonneg (inv_pos.2 (Z.exp_pos z)).le (a _)
theorem shift_nonneg (a : 0 ≤ A) (z : Z) : 0 ≤ shift z A := fun σ => a (σ * z⁻¹)
theorem mass_nonneg (a : 0 ≤ A) : 0 ≤ mass A := integral_nonneg a
theorem comass_nonneg (a : 0 ≤ A) : 0 ≤ comass A := mass_transpose A ▸ mass_nonneg (transpose_nonneg a)

theorem continuous_transpose (a : Continuous A) : Continuous (transpose A) :=
  (Z.continuous_exp.inv₀ fun z => (Z.exp_pos z).ne').mul (a.comp continuous_inv)

theorem continuous_shift (a : Continuous A) (z : Z) : Continuous (shift z A) := a.comp (by fun_prop)
theorem continuous_leftShift₂ (a : Continuous A) (z : Z) : Continuous (leftShift₂ z A) := a.comp (by fun_prop)

theorem IsOpenProfile.isBdd (a : IsOpenProfile A) : IsBdd A :=
  ⟨a.lsc.measurable, a.bdd.imp fun _ h z => (abs_of_nonneg (a.nonneg z)).trans_le (h ⟨z, rfl⟩), a.compact⟩

theorem IsOpenProfile.of_continuous (c : Continuous A) (k : HasCompactSupport A) (p : 0 ≤ A) : IsOpenProfile A :=
  ⟨p, c.lowerSemicontinuous, c.bddAbove_range_of_hasCompactSupport k, k⟩

namespace IsBdd

theorem of_continuous (c : Continuous A) (k : HasCompactSupport A) : IsBdd A := ⟨c.measurable, c.bounded_above_of_compact_support k, k⟩
protected theorem zero : IsBdd (0 : Z → ℝ) := of_continuous continuous_const .zero

variable (a : IsBdd A) (b : IsBdd B)
include a

theorem integrable {μ : Measure Z} [IsFiniteMeasureOnCompacts μ] : Integrable A μ :=
  have ⟨_, h⟩ := a.bdd
  (integrableOn_iff_integrable_of_support_subset (subset_tsupport A)).1 <|
    Measure.integrableOn_of_bounded a.compact.measure_lt_top.ne a.measurable.aestronglyMeasurable (.of_forall h)

theorem integrable_smul {μ : Measure Z} [IsFiniteMeasureOnCompacts μ] {f : Z → E} (c : Continuous f) : Integrable (fun z => A z • f z) μ :=
  (integrableOn_iff_integrable_of_support_subset ((support_smul_subset_left A f).trans (subset_tsupport A))).1 <|
    a.integrable.integrableOn.smul_continuousOn c.continuousOn a.compact

theorem continuous_mul {f : Z → ℝ} (c : Continuous f) : IsBdd fun z => f z * A z := by
  obtain ⟨r, h⟩ := a.bdd
  obtain ⟨s, k⟩ := IsCompact.exists_bound_of_continuousOn a.compact c.continuousOn
  refine ⟨c.measurable.mul a.measurable, ⟨|s| * r, fun z => le_trans ?_ (mul_le_mul_of_nonneg_left (h z) (abs_nonneg s))⟩, a.compact.mul_left⟩
  by_cases e : A z = 0
  · simp [e]
  rw [abs_mul]; exact mul_le_mul_of_nonneg_right ((k z (subset_tsupport _ e)).trans (le_abs_self s)) (abs_nonneg _)

theorem comp_homeomorph (e : Z ≃ₜ Z) : IsBdd (A ∘ e) :=
  ⟨a.measurable.comp e.measurable, a.bdd.imp fun _ h _ => h _, a.compact.comp_homeomorph e⟩

theorem integrable_exp : Integrable fun z => Z.exp z * A z := (a.continuous_mul Z.continuous_exp).integrable
protected theorem smul (t : ℝ) : IsBdd (t • A) := a.continuous_mul continuous_const
protected theorem neg : IsBdd (-A) := by simpa using a.smul (-1)
protected theorem abs : IsBdd |A| := ⟨a.measurable.abs, by simpa using a.bdd, a.compact.abs⟩
protected theorem shift (z : Z) : IsBdd (shift z A) := a.comp_homeomorph (.mulRight _)
protected theorem isBdd_leftShift (z : Z) : IsBdd (leftShift₂ z A) := a.comp_homeomorph (.mulLeft _)

protected theorem transpose : IsBdd (transpose A) :=
  (a.comp_homeomorph (.inv Z)).continuous_mul (Z.continuous_exp.inv₀ fun z => (Z.exp_pos z).ne')

theorem mono (m : Measurable B) (h : ∀ z, |B z| ≤ A z) : IsBdd B :=
  ⟨m, a.bdd.imp fun _ k z => (h z).trans ((le_abs_self _).trans (k z)), a.compact.mono fun z n => ((abs_pos.2 n).trans_le (h z)).ne'⟩

protected theorem indicator {s : Set Z} (m : MeasurableSet s) : IsBdd (s.indicator A) :=
  a.abs.mono (a.measurable.indicator m) (norm_indicator_le_norm_self A)

include b

protected theorem add : IsBdd (A + B) :=
  have ⟨_, h⟩ := a.bdd
  have ⟨_, k⟩ := b.bdd
  ⟨a.measurable.add b.measurable, ⟨_, fun z => (abs_add_le _ _).trans (add_le_add (h z) (k z))⟩, a.compact.add b.compact⟩

protected theorem sub : IsBdd (A - B) := a.add b.neg

protected theorem mul : IsBdd (A * B) :=
  have ⟨c, h⟩ := a.bdd
  (b.abs.smul c).mono (a.measurable.mul b.measurable) fun z => (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right (h z) (abs_nonneg _))

protected theorem sup : IsBdd (A ⊔ B) := (a.abs.add b.abs).mono (a.measurable.sup b.measurable) fun z => by simp; grind
protected theorem inf : IsBdd (A ⊓ B) := (a.abs.add b.abs).mono (a.measurable.inf b.measurable) fun z => by simp; grind

theorem integrable_conv (z : Z) : Integrable fun y => A (z * y⁻¹) * B y :=
  ((a.comp_homeomorph ((Homeomorph.inv Z).trans (.mulLeft z))).mul b).integrable

omit a b in
protected theorem sum {ι : Type*} {s : Finset ι} {A : ι → Z → ℝ} (h : ∀ i ∈ s, IsBdd (A i)) : IsBdd (∑ i ∈ s, A i) :=
  Finset.sum_induction _ _ (fun _ _ => .add) .zero h

end IsBdd

theorem abs_conv_le {c : ℝ} (a : Integrable A) (b : ∀ z, |B z| ≤ c) (z : Z) : |conv A B z| ≤ (∫ y, |A y|) * c := by
  rw [conv_apply', ← integral_mul_const, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (a.abs.mul_const c) (.of_forall fun y => norm_mul_le_of_le le_rfl (b _))

theorem abs_conv_le' {c : ℝ} (a : ∀ z, |A z| ≤ c) (b : Integrable B) (z : Z) : |conv A B z| ≤ c * ∫ y, |B y| := by
  rw [conv, ← integral_const_mul, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (b.abs.const_mul c) (.of_forall fun y => norm_mul_le_of_le (a _) le_rfl)

section
variable (a : IsBdd A) (b : IsBdd B) (c : IsBdd C)
include a b

theorem mass_add : mass (A + B) = mass A + mass B := integral_add a.integrable b.integrable
theorem mass_sub : mass (A - B) = mass A - mass B := integral_sub a.integrable b.integrable
theorem comass_add : comass (A + B) = comass A + comass B := by simp only [← mass_transpose, transpose_add, mass_add a.transpose b.transpose]
theorem comass_sub : comass (A - B) = comass A - comass B := by simp only [← mass_transpose, transpose_sub, mass_sub a.transpose b.transpose]
theorem mass_mono (h : A ≤ B) : mass A ≤ mass B := integral_mono a.integrable b.integrable h
theorem comass_mono (h : A ≤ B) : comass A ≤ comass B := by simpa [comass_sub b a] using comass_nonneg (sub_nonneg.2 h)

section
include c

theorem add_conv : conv (A + B) C = conv A C + conv B C := by
  ext z; simp [conv, add_mul, integral_add (a.integrable_conv c z) (b.integrable_conv c z)]

theorem conv_add : conv A (B + C) = conv A B + conv A C := by
  ext z; simp [conv, mul_add, integral_add (a.integrable_conv b z) (a.integrable_conv c z)]

theorem sub_conv : conv (A - B) C = conv A C - conv B C := by simp [sub_eq_add_neg, add_conv a b.neg c]
theorem conv_sub : conv A (B - C) = conv A B - conv A C := by simp [sub_eq_add_neg, conv_add a b c.neg]

theorem conv_mono_left (h : A ≤ B) (p : 0 ≤ C) : conv A C ≤ conv B C := by simpa [sub_conv b a c] using conv_nonneg (sub_nonneg.2 h) p
theorem conv_mono_right (p : 0 ≤ A) (h : B ≤ C) : conv A B ≤ conv A C := by simpa [conv_sub a c b] using conv_nonneg p (sub_nonneg.2 h)

end

theorem continuous_conv : Continuous (conv A B) := by
  obtain ⟨c, h⟩ := b.bdd
  refine continuous_of_uniform_approx_of_continuous fun u m => ?_
  obtain ⟨ε, p, m⟩ := Metric.mem_uniformity_dist.1 m
  obtain ⟨δ, q, l⟩ := exists_pos_mul_lt p c
  obtain ⟨A', k, near, d, -⟩ := (a.integrable (μ := volume)).exists_hasCompactSupport_integral_sub_le q
  have a' := IsBdd.of_continuous d k
  refine ⟨conv A' B, ?_, fun z => m ?_⟩
  · obtain ⟨r, e⟩ := a'.bdd
    have := b.measurable
    exact continuous_of_dominated (bound := fun y => r * ‖B y‖) (fun _ => by fun_prop) (fun _ => .of_forall fun _ => norm_mul_le_of_le (e _) le_rfl)
      (b.integrable.norm.const_mul r) (.of_forall fun _ => by fun_prop)
  have := abs_conv_le (a.sub a').integrable h z
  rw [sub_conv a a' b] at this
  exact (this.trans (mul_le_mul_of_nonneg_right near ((abs_nonneg _).trans (h 1)))).trans_lt (by linarith)

theorem tsupport_conv : tsupport (conv A B) ⊆ tsupport A * tsupport B :=
  closure_minimal ((support_conv A B).trans (mul_subset_mul subset_closure subset_closure)) (IsCompact.mul a.compact b.compact).isClosed

protected theorem IsBdd.conv : IsBdd (conv A B) :=
  .of_continuous (continuous_conv a b) ((IsCompact.mul a.compact b.compact).of_isClosed_subset isClosed_closure (tsupport_conv a b))

theorem IsBdd.integrable_pair {f : Z × Z → E} (c : Continuous f) : Integrable (fun p : Z × Z => (A p.1 * B p.2) • f p) (volume.prod volume) :=
  ((a.integrable.mul_prod b.integrable).integrableOn.smul_continuousOn c.continuousOn
    (IsCompact.prod a.compact b.compact)).integrable_of_forall_notMem_eq_zero fun p n => by
      rcases not_and_or.1 n with n | n <;> simp [image_eq_zero_of_notMem_tsupport n]

theorem integral_conv_smul [CompleteSpace E] {f : Z → E} (c : Continuous f) : ∫ z, conv A B z • f z = ∫ x, A x • ∫ y, B y • f (x * y) := by
  simp only [conv_apply', ← integral_smul_const]
  rw [← integral_integral_swap]
  · congr with x
    rw [← integral_mul_left_eq_self _ x]; simp [mul_smul, integral_smul]
  simpa [comp_def, uncurry_def] using (measurePreserving_prod_inv_mul volume volume).integrable_comp_of_integrable
    (a.integrable_pair b (c.comp continuous_mul))

theorem mass_conv : mass (conv A B) = mass A * mass B := by
  simpa [mass, integral_mul_const] using integral_conv_smul a b (continuous_const (y := (1 : ℝ)))

theorem comass_conv : comass (conv A B) = comass A * comass B := by
  simp only [← mass_transpose, transpose_conv, mass_conv b.transpose a.transpose, mul_comm]

theorem integral_abs_conv_le : ∫ z, |conv A B z| ≤ (∫ z, |A z|) * ∫ z, |B z| :=
  (mass_mono (a.conv b).abs (a.abs.conv b.abs) fun _ => abs_integral_le_integral_abs.trans (by simp [conv])).trans (mass_conv a.abs b.abs).le

include c in
theorem conv_assoc : conv (conv A B) C = conv A (conv B C) := by
  ext z
  simp only [conv_apply', ← integral_mul_const]
  rw [← integral_integral_swap]
  · congr with x
    rw [← integral_mul_left_eq_self _ x]; simp [mul_assoc, integral_const_mul]
  obtain ⟨r, h⟩ := c.bdd
  exact ((measurePreserving_prod_inv_mul volume volume).integrable_comp_of_integrable (a.integrable.mul_prod b.integrable)).mul_bdd
    (c.measurable.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun _ => h _)

end

section
variable {ι : Type*} {s : Finset ι} {F : ι → Z → ℝ} (h : ∀ i ∈ s, IsBdd (F i))
include h

theorem sum_conv (b : IsBdd B) : conv (∑ i ∈ s, F i) B = ∑ i ∈ s, conv (F i) B := by
  ext z; simp [conv, Finset.sum_mul, integral_finsetSum s fun i m => (h i m).integrable_conv b z]

theorem conv_sum (a : IsBdd A) : conv A (∑ i ∈ s, F i) = ∑ i ∈ s, conv A (F i) := by
  ext z; simp [conv, Finset.mul_sum, integral_finsetSum s fun i m => a.integrable_conv (h i m) z]

theorem mass_sum : mass (∑ i ∈ s, F i) = ∑ i ∈ s, mass (F i) := by simp [mass, integral_finsetSum s fun i m => (h i m).integrable (μ := volume)]

theorem comass_sum : comass (∑ i ∈ s, F i) = ∑ i ∈ s, comass (F i) := by
  simp [comass, Finset.mul_sum, integral_finsetSum s fun i m => (h i m).integrable_exp]

end
end GaussianFoundations.Zeros
end
end

-- Zeros/TameProfiles.lean
section
noncomputable section
namespace GaussianFoundations.Zeros
open MeasureTheory Filter Topology Set Metric Function
variable {Z : Flow} {𝓔 : Energy Z} {A B C F : Z → ℝ}

theorem tsupport_subset_of_le (h : 0 ≤ A) (l : A ≤ B) : tsupport A ⊆ tsupport B :=
  closure_mono fun z hz e => hz (le_antisymm (e ▸ l z) (h z))

namespace Energy.Tame

theorem nonneg (h : 𝓔.Tame A) : 0 ≤ A := (𝓔.profile h.fin).nonneg
theorem compact (h : 𝓔.Tame A) : HasCompactSupport A := (𝓔.profile h.fin).compact
theorem integrable (h : 𝓔.Tame A) : Integrable A := h.continuous.integrable_of_hasCompactSupport h.compact
theorem integrable_exp (h : 𝓔.Tame A) : Integrable fun σ => Z.exp σ * A σ :=
  (Z.continuous_exp.mul h.continuous).integrable_of_hasCompactSupport h.compact.mul_left
theorem add (h : 𝓔.Tame A) (h' : 𝓔.Tame B) : 𝓔.Tame (A + B) := ⟨(𝓔.add h.1 h'.1).1, h.2.add h'.2⟩
theorem smul (h : 𝓔.Tame A) {t : ℝ} (p : 0 ≤ t) : 𝓔.Tame (t • A) := ⟨(𝓔.smul h.1 p).1, h.2.const_smul t⟩
theorem sup (h : 𝓔.Tame A) (h' : 𝓔.Tame B) : 𝓔.Tame (A ⊔ B) := ⟨(𝓔.lattice h.1 h'.1).1, h.2.sup h'.2⟩
theorem inf (h : 𝓔.Tame A) (h' : 𝓔.Tame B) : 𝓔.Tame (A ⊓ B) := ⟨(𝓔.lattice h.1 h'.1).2.1, h.2.inf h'.2⟩
theorem shift (h : 𝓔.Tame A) (z) : 𝓔.Tame (Zeros.shift z A) := ⟨(𝓔.shift z h.1).1, h.2.comp (continuous_mul_const _)⟩
theorem transpose (h : 𝓔.Tame A) : 𝓔.Tame (Zeros.transpose A) :=
  ⟨(𝓔.transpose h.1).1, (Z.continuous_exp.inv₀ fun z => (Z.exp_pos z).ne').mul (h.2.comp continuous_inv)⟩

theorem zero : 𝓔.Tame 0 := by
  obtain ⟨A, h, c, -⟩ := 𝓔.bump univ_mem
  simpa using Tame.smul ⟨h, c⟩ le_rfl

theorem leftShift₂_energy (h : 𝓔.Tame A) (z) : 𝓔.Tame (leftShift₂ z A) ∧ 𝓔.E (leftShift₂ z A) = Z.exp z * 𝓔.E A := by
  have e : leftShift₂ z A = Z.exp z • Zeros.transpose (Zeros.shift z⁻¹ (Zeros.transpose A)) := by
    ext σ; have := Z.exp_pos z; have := Z.exp_pos σ
    simp [leftShift₂, Zeros.transpose, Zeros.shift]; field_simp
  have t := h.transpose.shift z⁻¹
  rw [e, (𝓔.smul t.transpose.1 (Z.exp_pos z).le).2, (𝓔.transpose t.1).2, (𝓔.shift _ h.transpose.1).2, (𝓔.transpose h.1).2]
  exact ⟨t.transpose.smul (Z.exp_pos z).le, by have := Z.exp_pos z; rw [Z.exp_inv]; field_simp⟩

theorem tame_leftShift (h : 𝓔.Tame A) (z) : 𝓔.Tame (leftShift₂ z A) := (h.leftShift₂_energy z).1

end Energy.Tame

namespace Energy
variable (𝓔)

@[simp] theorem energy_zero : 𝓔.E 0 = 0 := by simpa using (𝓔.smul (Tame.zero (𝓔 := 𝓔)).1 le_rfl).2

theorem exists_peak (x : Z) {δ : ℝ} (p : 0 < δ) : ∃ A, 𝓔.Tame A ∧ A x = 1 ∧ A ≤ 1 ∧ ∀ z, A z ≠ 0 → dist z x < δ := by
  obtain ⟨A, f, c, pos, s⟩ := 𝓔.bump (ball_mem_nhds 1 (half_pos p))
  have t : 𝓔.Tame A := ⟨f, c⟩
  obtain ⟨y, hy⟩ := c.exists_forall_ge_of_hasCompactSupport t.compact
  have py := pos.trans_le (hy 1)
  refine ⟨_, (t.shift (y⁻¹ * x)).smul (inv_pos.2 py).le, by simp [Zeros.shift, py.ne'],
    fun z => inv_mul_le_one_of_le₀ (hy _) py.le, fun z h => ?_⟩
  have h1 := mem_ball.1 (s (subset_tsupport A (right_ne_zero_of_mul h)))
  have h2 := mem_ball.1 (s (subset_tsupport A py.ne'))
  rw [← dist_mul_right z x (y⁻¹ * x)⁻¹, show x * (y⁻¹ * x)⁻¹ = y by group]
  linarith [dist_triangle_right (z * (y⁻¹ * x)⁻¹) y 1]

theorem exists_tame_le (c : Continuous F) (k : HasCompactSupport F) (n : 0 ≤ F) {η : ℝ} (p : 0 < η) :
    ∃ A, 𝓔.Tame A ∧ A ≤ F ∧ ∀ z, F z ≤ A z + η := by
  suffices ∃ A, 𝓔.Tame A ∧ A ≤ F ∧ ∀ z ∈ tsupport F, F z ≤ A z + η by
    obtain ⟨A, t, l, h⟩ := this
    refine ⟨A, t, l, fun z => by_cases (h z) fun m => ?_⟩
    rw [image_eq_zero_of_notMem_tsupport m]; exact add_nonneg (t.nonneg z) p.le
  refine IsCompact.induction_on (p := fun s => ∃ A, 𝓔.Tame A ∧ A ≤ F ∧ ∀ z ∈ s, F z ≤ A z + η) k ⟨0, .zero, n, by simp⟩
    (fun s t st ⟨A, a, l, h⟩ => ⟨A, a, l, fun z m => h z (st m)⟩) ?_ fun x _ => ?_
  · rintro s t ⟨A, a, l, h⟩ ⟨B, b, l', h'⟩
    exact ⟨_, a.sup b, sup_le l l', fun z m => m.elim (fun m => (h z m).trans (by simp)) fun m => (h' z m).trans (by simp)⟩
  suffices ∃ A, 𝓔.Tame A ∧ A ≤ F ∧ F x < A x + η by
    obtain ⟨A, t, l, h⟩ := this
    exact ⟨_, mem_nhdsWithin_of_mem_nhds ((isOpen_lt c (t.2.add continuous_const)).mem_nhds h), A, t, l, fun z m => le_of_lt m⟩
  rcases lt_or_ge (F x) η with h | h
  · exact ⟨0, .zero, n, by simpa⟩
  obtain ⟨δ, pδ, hδ⟩ := Metric.eventually_nhds_iff.1 ((c.tendsto x).eventually (lt_mem_nhds (show F x - η / 2 < F x by linarith)))
  obtain ⟨A, t, one, le, s⟩ := 𝓔.exists_peak x pδ
  have q : 0 ≤ F x - η / 2 := by linarith
  refine ⟨_, t.smul q, fun z => ?_, by simp [one]; linarith⟩
  by_cases e : A z = 0
  · simpa [e] using n z
  · exact (mul_le_of_le_one_right q (le z)).trans (hδ (s z e)).le

theorem exists_one_le {K U : Set Z} (k : IsCompact K) (o : IsOpen U) (s : K ⊆ U) :
    ∃ A, 𝓔.Tame A ∧ tsupport A ⊆ U ∧ ∀ z ∈ K, 1 ≤ A z := by
  obtain ⟨F, one, c, s, r⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen k o s
  obtain ⟨A, t, l, h⟩ := 𝓔.exists_tame_le F.continuous c (fun z => (r z).1) one_half_pos
  refine ⟨_, t.smul zero_le_two, (tsupport_smul_subset_right (fun _ => (2 : ℝ)) A).trans ((tsupport_subset_of_le t.nonneg l).trans s), fun z m => ?_⟩
  have := h z; rw [one m] at this; simp at this ⊢; linarith

theorem exists_mass_one {U} (h : U ∈ 𝓝 (1 : Z)) : ∃ A, 𝓔.Tame A ∧ tsupport A ⊆ U ∧ mass A = 1 := by
  obtain ⟨A, f, c, pos, s⟩ := 𝓔.bump h
  have t : 𝓔.Tame A := ⟨f, c⟩
  have p := c.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) t.compact t.nonneg pos.ne'
  exact ⟨_, t.smul (inv_pos.2 p).le, (tsupport_smul_subset_right (fun _ => (_ : ℝ)) A).trans s, by simp [mass, integral_const_mul, p.ne']⟩

end GaussianFoundations.Zeros.Energy
end
end

-- Zeros/ThetaDivisor/Defs.lean
section
noncomputable section
namespace GaussianFoundations.Zeros
open MeasureTheory Filter Topology
variable {Z : Flow} (τ : (Z → ℝ) → ℝ)

def traceSq (A : Z → ℝ) : ℝ := τ (conv (transpose A) A)

structure IsTrace : Prop where
  add {A B} : A ∈ flowTestFunctions Z → B ∈ flowTestFunctions Z → τ (A + B) = τ A + τ B
  smul {A} (t : ℝ) : A ∈ flowTestFunctions Z → τ (t • A) = t * τ A
  comm {A B} : A ∈ flowTestFunctions Z → B ∈ flowTestFunctions Z → τ (conv A B) = τ (conv B A)
  transpose {A} : A ∈ flowTestFunctions Z → τ (Zeros.transpose A) = τ A
  nonneg {A} : A ∈ flowTestFunctions Z → 0 ≤ traceSq τ A
  bounded {B} : B ∈ flowTestFunctions Z → ∃ C, ∀ A ∈ flowTestFunctions Z, traceSq τ (conv B A) ≤ C * traceSq τ A
  continuous {A} : A ∈ flowTestFunctions Z → Continuous fun z => τ (shift z A)
  integral {A B} : A ∈ flowTestFunctions Z → B ∈ flowTestFunctions Z → ∫ z, τ (shift z A) * B z = τ (conv A B)

structure DegreesLe (M : Z → ℝ) (α α' : ℝ) : Prop where
  integrable : Integrable M
  integrable' : Integrable fun z => Z.exp z * M z
  mass : mass M ≤ α
  comass : comass M ≤ α'

def Margin (f : Z → ℝ) (α α' : ℝ) : Prop :=
  ∀ η > 0, ∃ (ι : Type) (_ : Finite ι), ∀ ε > 0, ∃ (u : ι → Z → ℝ) (M m : Z → ℝ), DegreesLe M α α' ∧ DegreesLe m η η ∧
    (∀ j, u j ∈ flowTestFunctions Z ∧ 0 ≤ u j ∧ u j ≤ M ∧ traceSq τ (f + u j) ≤ ε) ∧ ∀ z, ∃ j, u j z ≤ m z

def HasMargins : Prop := ∀ f ∈ flowTestFunctions Z, ∀ α > 0, ∃ α', Margin τ f α α'

def theta (t : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, l => t l
  | k + 1, l => t l * theta t k 0 - (k + 1) * theta t k (l + 1)

def moment (f : Z → ℝ) (l : ℕ) : ℝ := τ ((conv (conv (transpose f) f))^[l] (conv (transpose f) f))

def ThetaNonneg : Prop := ∀ f ∈ flowTestFunctions Z, 0 ≤ f → ∀ k, 0 ≤ theta (moment τ f) k 0

theorem tendsto_theta {α : Type*} {F : Filter α} {t : α → ℕ → ℝ} {g : ℝ} (h : ∀ l, Tendsto (t · l) F (𝓝 g)) (k l : ℕ) :
    Tendsto (fun n => theta (t n) k l) F (𝓝 (∏ m ∈ Finset.range (k + 1), (g - m))) := by
  induction k generalizing l with
  | zero => simpa [theta] using h l
  | succ k ih =>
    convert ((h l).mul (ih 0)).sub ((ih (l + 1)).const_mul (k + 1 : ℝ)) using 2
    · rfl
    · rw [Finset.prod_range_succ]; push_cast; ring

theorem ThetaNonneg.exists_nat {τ : (Z → ℝ) → ℝ} (H : ThetaNonneg τ) {α : Type*} {F : Filter α} [F.NeBot] {f : α → Z → ℝ}
    {g : ℝ} (hf : ∀ᶠ n in F, f n ∈ flowTestFunctions Z ∧ 0 ≤ f n) (h : ∀ l, Tendsto (fun n => moment τ (f n) l) F (𝓝 g)) :
    ∃ n : ℕ, g = n := by
  have H (k) : 0 ≤ ∏ m ∈ Finset.range (k + 1), (g - m) :=
    ge_of_tendsto (tendsto_theta h k 0) (hf.mono fun n h => H _ h.1 h.2 k)
  by_contra! h
  obtain ⟨k, hk⟩ := exists_nat_gt g
  have pos := (H k).lt_of_ne' (Finset.prod_ne_zero_iff.2 fun m _ => sub_ne_zero.2 (h m))
  have := H (k + 1)
  rw [Finset.prod_range_succ] at this
  push_cast at this
  nlinarith

end GaussianFoundations.Zeros
end
end

-- Zeros/RiemannZeta/Mertens.lean
section
noncomputable section
namespace GaussianFoundations.Zeros
open MeasureTheory Filter Topology Set Real
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {ξ : ℝ}

theorem primeDensity_pos (h : 0 < ξ) : 0 < 1 - exp (-2 * ξ) := sub_pos.2 (exp_lt_one_iff.2 (by linarith))

private theorem density : EqOn (fun ξ => (ENNReal.ofReal (1 - exp (-2 * ξ))⁻¹).toReal • f ξ)
    (fun ξ => (1 - exp (-2 * ξ))⁻¹ • f ξ) (Ioi 0) := fun _ h =>
  congrArg (· • _) (ENNReal.toReal_ofReal (inv_pos.2 (primeDensity_pos h)).le)

theorem integrable_primeMeasure : Integrable f primeMeasure ↔ IntegrableOn (fun ξ => (1 - exp (-2 * ξ))⁻¹ • f ξ) (Ioi 0) ∧
    Summable fun n : ℕ => vonMangoldt n * ‖f (log n)‖ := by
  rw [primeMeasure, integrable_add_measure, integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp),
    integrable_sum_dirac_iff (by simp)]
  exact and_congr (integrableOn_congr_fun density measurableSet_Ioi) (by simp [vonMangoldt_nonneg])

theorem integral_primeMeasure [CompleteSpace E] (h : Integrable f primeMeasure) :
    ∫ ξ, f ξ ∂primeMeasure = (∫ ξ in Ioi 0, (1 - exp (-2 * ξ))⁻¹ • f ξ) + ∑' n : ℕ, vonMangoldt n • f (log n) := by
  obtain ⟨a, b⟩ := integrable_add_measure.1 h
  rw [primeMeasure, integral_add_measure a b, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp),
    integral_sum_measure b, setIntegral_congr_fun measurableSet_Ioi density]
  simp [vonMangoldt_nonneg]

end

instance : SFinite primeMeasure := by unfold primeMeasure; infer_instance

theorem log_two_le_of_vonMangoldt {n : ℕ} (h : vonMangoldt n ≠ 0) : log 2 ≤ log n :=
  log_le_log two_pos (mod_cast (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 h).two_le)

theorem primeMeasure_ae_pos : ∀ᵐ ξ ∂primeMeasure, 0 < ξ := by
  refine ae_add_measure_iff.2 ⟨withDensity_absolutelyContinuous _ _ (ae_restrict_mem measurableSet_Ioi), Measure.ae_sum_iff.2 fun n => ?_⟩
  by_cases h : vonMangoldt n = 0
  · simp [h]
  · exact Measure.ae_smul_measure (by simpa using (log_pos one_lt_two).trans_le (log_two_le_of_vonMangoldt h)) _

theorem primeMeasure_singleton (ξ : ℝ) : primeMeasure {ξ} = ∑' n : ℕ, if log n = ξ then ENNReal.ofReal (vonMangoldt n) else 0 := by
  simp [primeMeasure, Pi.single_apply]

theorem primeMeasure_log {n : ℕ} (h : n ≠ 0) : primeMeasure {log n} = .ofReal (vonMangoldt n) := by
  rw [primeMeasure_singleton, tsum_eq_single n fun k ne => ?_]
  · simp
  obtain rfl | p := k.eq_zero_or_pos
  · simp
  exact ite_eq_right_iff.2 fun e => (ne (mod_cast log_injOn_pos (by simpa) (by simp; omega) e)).elim

theorem mem_Ioc_floor_exp {n : ℕ} {L : ℝ} (h : vonMangoldt n ≠ 0) : n ∈ Finset.Ioc 0 ⌊exp L⌋₊ ↔ log n ≤ L := by
  have := (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 h).pos
  rw [Finset.mem_Ioc, Nat.le_floor_iff (exp_nonneg _), log_le_iff_le_exp (by positivity), and_iff_right this]

theorem primeMeasure_lt_top {K : Set ℝ} (c : IsCompact K) (s : K ⊆ Ioi 0) : primeMeasure K < ⊤ := by
  suffices Integrable (K.indicator fun _ => (1 : ℝ)) primeMeasure by simpa [integrable_indicator_iff c.measurableSet] using this
  obtain ⟨L, l⟩ := c.bddAbove
  refine integrable_primeMeasure.2 ⟨?_, summable_of_ne_finset_zero (s := .Ioc 0 ⌊exp L⌋₊) fun n h => ?_⟩
  · simp only [← indicator_smul_apply K fun ξ => (1 - exp (-2 * ξ))⁻¹]
    exact ((((ContinuousOn.inv₀ (by fun_prop) fun _ h => (primeDensity_pos (s h)).ne').smul continuousOn_const).integrableOn_compact
      c).integrable_indicator c.measurableSet).integrableOn
  · contrapose! h
    exact (mem_Ioc_floor_exp (left_ne_zero_of_mul h)).2 (l (by simpa using right_ne_zero_of_mul h))

theorem mertens_nat {N : ℕ} (h : N ≠ 0) : |∑ n ∈ .Ioc 0 N, vonMangoldt n / n - log N| ≤ log 4 + 4 := by
  have p : (0 : ℝ) < N := by positivity
  have e : log N.factorial = ∑ n ∈ .Ioc 0 N, vonMangoldt n * (N / n : ℕ) := by
    rw [← ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum, ArithmeticFunction.vonMangoldt_mul_zeta]
    clear h p
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_Ioc_succ_top N.zero_le, ← ih, Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity), add_comm]; rfl
  have a : log N.factorial ≤ N * ∑ n ∈ .Ioc 0 N, vonMangoldt n / n := by
    rw [e, Finset.mul_sum]
    exact Finset.sum_le_sum fun n _ => (mul_le_mul_of_nonneg_left Nat.cast_div_le vonMangoldt_nonneg).trans_eq (by ring)
  have b : N * ∑ n ∈ .Ioc 0 N, vonMangoldt n / n ≤ log N.factorial + Chebyshev.psi N := by
    rw [e, Finset.mul_sum, Chebyshev.psi, Nat.floor_natCast, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ => ?_
    have := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (N / n : ℝ)).le (vonMangoldt_nonneg (n := n))
    rw [Nat.floor_div_eq_div] at this
    linear_combination this
  have c : log N.factorial ≤ N * log N := log_pow N N ▸ log_le_log (by positivity) (mod_cast N.factorial_le_pow)
  have := Stirling.le_log_factorial_stirling h
  have := Chebyshev.psi_le_const_mul_self p.le
  have : 0 ≤ log (2 * π) := log_nonneg (by linarith [two_le_pi])
  have : 0 ≤ N * log 4 := by positivity
  have := log_natCast_nonneg N
  exact abs_le.2 ⟨le_of_mul_le_mul_left (by linarith) p, le_of_mul_le_mul_left (by linarith) p⟩

theorem mertens : ∃ C, ∀ x ≥ (1 : ℝ), |∑ n ∈ .Ioc 0 ⌊x⌋₊, vonMangoldt n / n - log x| ≤ C := by
  refine ⟨log 4 + 4 + log 2, fun x h => ?_⟩
  have p := Nat.floor_pos.2 h
  refine (abs_sub_le _ _ _).trans (add_le_add (mertens_nat p.ne') ?_)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (log_le_log (by positivity) (Nat.floor_le (by linarith)))), sub_le_iff_le_add,
    ← log_mul two_ne_zero (by positivity)]
  exact log_le_log (by linarith) (by linarith [Nat.lt_floor_add_one x, Nat.one_le_cast (α := ℝ).2 p])

theorem summable_vonMangoldt_not_prime : Summable fun n : ℕ => if n.Prime then 0 else vonMangoldt n / n :=
  (ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)).congr fun n => by
    simp [ArithmeticFunction.vonMangoldt.residueClass, Subsingleton.elim _ (0 : ZMod 1), ite_div]

theorem mertens_primes : ∃ C, ∀ x ≥ (1 : ℝ), |∑ p ∈ .Ioc 0 ⌊x⌋₊ with p.Prime, log p / p - log x| ≤ C := by
  obtain ⟨C, h⟩ := mertens
  have p (n : ℕ) : 0 ≤ if n.Prime then 0 else vonMangoldt n / n := ite_nonneg le_rfl (div_nonneg vonMangoldt_nonneg n.cast_nonneg)
  refine ⟨C + ∑' n : ℕ, if n.Prime then 0 else vonMangoldt n / n, fun x l => le_trans (le_of_eq ?_) ((abs_sub _ _).trans (add_le_add (h x l)
    ((Finset.abs_sum_of_nonneg fun n _ => p n).trans_le (summable_vonMangoldt_not_prime.sum_le_tsum (.Ioc 0 ⌊x⌋₊) fun n _ => p n))))⟩
  rw [sub_right_comm, ← Finset.sum_sub_distrib, Finset.sum_filter]
  congr 3; ext n
  split_ifs with h <;> simp [ArithmeticFunction.vonMangoldt_apply_prime, h]

theorem integrableOn_primeMeasure {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {a b : ℝ} (p : 0 < a) (c : ContinuousOn f (Icc a b)) :
    IntegrableOn f (Icc a b) primeMeasure :=
  c.integrableOn_of_subset_isCompact isCompact_Icc measurableSet_Icc le_rfl (primeMeasure_lt_top isCompact_Icc fun _ h => p.trans_le h.1).ne

theorem mertens_measure : ∃ C, ∀ L ≥ (0 : ℝ), |(∫ ξ in Icc (1 / 4) L, exp (-ξ) ∂primeMeasure) - L| ≤ C := by
  obtain ⟨C, h⟩ := mertens
  have p := primeDensity_pos (ξ := 1 / 4) (by norm_num)
  refine ⟨(∫ ξ in Ioi 0, (1 - exp (-2 * (1 / 4)))⁻¹ * exp (-ξ)) + C, fun L l => ?_⟩
  rw [← integral_indicator measurableSet_Icc, integral_primeMeasure
    ((integrableOn_primeMeasure (by norm_num) (by fun_prop)).integrable_indicator measurableSet_Icc), add_sub_assoc]
  refine norm_add_le_of_le (E := ℝ) (norm_integral_le_of_norm_le ((integrableOn_exp_neg_Ioi 0).const_mul _) (.of_forall fun ξ => ?_))
    (le_trans (le_of_eq (congrArg abs ?_)) (h _ (one_le_exp l)))
  · by_cases m : ξ ∈ Icc (1 / 4) L
    · have := primeDensity_pos (ξ := ξ) (by linarith [m.1])
      rw [indicator_of_mem m, smul_eq_mul, norm_of_nonneg (by positivity)]
      gcongr (1 - exp ?_)⁻¹ * _; linarith [m.1]
    · rw [indicator_of_notMem m, smul_zero, norm_zero]; positivity
  · rw [log_exp, sum_eq_tsum_indicator (L := .unconditional ℕ)]
    congr 2; ext n
    by_cases z : vonMangoldt n = 0
    · simp [indicator_apply, z]
    have := (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 z).pos
    have : 1 / 4 ≤ log n := by linarith [log_two_le_of_vonMangoldt z, log_two_gt_d9]
    simp only [indicator_apply, Finset.mem_coe, mem_Ioc_floor_exp z, mem_Icc, this, true_and]
    rw [exp_neg, exp_log (by positivity)]; simp [div_eq_mul_inv]

end GaussianFoundations.Zeros
end
end

-- Zeros/RiemannZeta/Polarization.lean
section
namespace GaussianFoundations.Zeros.Zeta
open MeasureTheory Set
variable {Z : Flow} {𝓔 : Energy Z} {κ : Measure Z} {B C : Z → ℝ} {E : Type*} [NormedAddCommGroup E] (h : 𝓔.Crosses κ)
include h

theorem map_lt_top {K : Set ℝ} (c : IsCompact K) (p : K ⊆ Ioi 0) : κ.map Z.pos K < ⊤ := by
  rw [Measure.map_apply Z.measurable_pos c.measurableSet]
  exact h.finite (Z.isCompact_preimage_pos c) fun m => by simpa using p m

omit h in
theorem integrable_right {μ : Measure ℝ} (fin : ∀ {K}, IsCompact K → K ⊆ Ioi 0 → μ K < ⊤) {f : ℝ → E} (k : Continuous f) (c : HasCompactSupport f)
    (p : tsupport f ⊆ Ioi 0) : Integrable f μ := (integrableOn_iff_integrable_of_support_subset (subset_tsupport f)).1 <|
  k.continuousOn.integrableOn_of_subset_isCompact c (isClosed_tsupport f).measurableSet le_rfl (fin c p).ne

theorem polar (b : 𝓔.Tame B) (c : 𝓔.Tame C) (d : Disjoint (tsupport B) (tsupport C)) :
    𝓔.E (B + C) - 𝓔.E B - 𝓔.E C = comass B * mass C + mass B * comass C - ∫ z, conv (transpose B) C z ∂κ := by
  obtain ⟨f, e⟩ : 𝓔.Fin 0 ∧ 𝓔.E 0 = 0 := by simpa using 𝓔.smul b.fin le_rfl
  have k (z) : conv (transpose B) C z = ∫ σ, Z.exp σ * B σ * C (σ * z) := by rw [conv_apply', ← integral_inv_eq_self]; simp [transpose]
  simp only [k, ← h.len ⟨f, continuous_const⟩ b c d, Energy.len, zero_add, e]; ring

end GaussianFoundations.Zeros.Zeta
end

-- Motives/FlagGeometry/StackDefs.lean
section
noncomputable section
namespace GaussianFoundations.Flag
variable {α I : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [CompleteSpace α]

def stack (z y : Flag α) : α := (y + z) 0

def directSum (Q X : I → α) : α := lub fun i => X i ⊓ Q i

structure IndependentSpectators (L : Lin) [World L] (S : Set Site) (I : Type*) where
  gauss : L.SubspaceFlag
  part : I → L.Sub Unit
  sites : Set Site
  law_gauss : gauss.law = ProbabilityTheory.gaussianReal 0 1
  neutral_gauss (t) : Neutral (gauss t)
  neutral_part (i) : Neutral (part i)
  part_ne_bot (i) : part i ≠ ⊥
  supIndep (s : Finset I) : s.SupIndep part
  countable : (S ∪ sites).Countable
  disjoint : Disjoint S sites
  on_gauss (t) : On sites (gauss t)
  on_part (i) : On (S ∪ sites)ᶜ (part i)

def IndependentSpectators.sum {L : Lin} [World L] {S : Set Site} (K : IndependentSpectators L S I) (y : I → L.SubspaceFlag) : L.Sub Unit := directSum K.part fun i => stack K.gauss (y i)

end GaussianFoundations.Flag
end
end

