import Conjectures.Bsd.PortErStripZeroFree.L041
import Conjectures.Bsd.PortErStripZeroFree.L044
import Conjectures.Bsd.PortErStripZeroFree.L051
import Conjectures.Bsd.PortErStripZeroFree.L062
import Conjectures.Bsd.PortErStripZeroFree.L064
import Conjectures.Bsd.PortErStripZeroFree.L069

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Motives/Recurrence/Frames.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Recurrence
open Galois Lin.Sub Filter Topology Finset
variable {L : Lin} [Tensor L] (K : SubField L) {W : Set Site} {A G B U U' V : L.Sub Unit} {t τ m δ v : ℝ}

def Bound (G : L.Sub Unit) (τ m : ℝ) : Prop := ∀ U, K U → rk (U ⊓ G) ≤ τ * rk U + m

structure Frame (W : Set Site) (A : L.Sub Unit) (δ : ℝ) (G B : L.Sub Unit) : Prop where
  pos : 0 < rk G
  on : On Wᶜ G
  mem : K B
  bound : Bound K G (rk G) (δ * rk G)
  rk_le : rk B ≤ rk A + δ
  exc_le : exc (G ⊓ A) B ≤ δ * rk G

def Attains (W : Set Site) (A : L.Sub Unit) (t v : ℝ) : Prop :=
  ∀ ε > 0, ∃ G B, On Wᶜ G ∧ K B ∧ Bound K G t ε ∧ v - ε ≤ 2 * rk (B ⊓ G ⊓ A) - t * rk B

def part (U U' X : L.Sub Unit) : ℝ := exc (X ⊓ U) U'

variable {K}

theorem part_eq (l : U' ≤ U) (X) : part U U' X = rk (X ⊓ U) - rk (X ⊓ U') := by rw [part, excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 l]

theorem part_mono {X Y} (l : X ≤ Y) : part U U' X ≤ part U U' Y := excess_mono₃ (inf_le_inf_right _ l) le_rfl

theorem Bound.copy (h : Bound K G τ m) (g) : Bound K (perm g G) τ m := fun U k => by
  simpa [← (perm g).rk_eq (_ ⊓ G)] using h _ (K.perm_mem g⁻¹ k)

theorem on_compl_of_fix {ι : Type} [Finite ι] {X : L.Sub ι} {g : Equiv.Perm Site} (o : On Wᶜ X) (f : ∀ s ∈ W, g s = s) : On Wᶜ (perm g X) := by
  simpa only [g.image_compl, Site.image_of_fix f] using On.image o g

theorem exists_move {ι : Type} [Finite ι] {S : Set Site} (cS : S.Countable) (cW : W.Countable) (d : Disjoint S W) (X : L.Sub ι) :
    ∃ g : Equiv.Perm Site, (∀ s ∈ S, g s = s) ∧ On Wᶜ (perm g X) := by
  obtain ⟨T, cT, e, o⟩ := exists_on_union S X
  obtain ⟨g, f, k⟩ := exists_copy cS cT cW e
  exact ⟨g, f, On.compl (On.copy o f) (Set.disjoint_union_right.2 ⟨d.symm, k⟩)⟩

variable [Complete L] (rich : K.Rich) (cW : W.Countable) (a : On W A)
include rich cW

theorem exists_complement (k : K U) (o : On Wᶜ U) {ε : ℝ} (e : 0 < ε) : ∃ C, K C ∧ On Wᶜ C ∧ rk (U ⊓ C) ≤ ε ∧ 1 - ε ≤ rk (U ⊔ C) := by
  obtain ⟨C, c, l, l'⟩ := SubField.complement le_rfl rich.1 rich.2 k e
  obtain ⟨S, sub, cS, o⟩ := On.exists_countable o
  obtain ⟨g, f, off⟩ := exists_move cS cW (Set.subset_compl_iff_disjoint_right.1 sub) C
  refine ⟨_, K.perm_mem g c, off, ?_⟩
  rw [← On.fixed o f, ← Hom.map_inf, ← Hom.map_sup, Emb.rk_eq, Emb.rk_eq]
  exact ⟨l, by simpa [exc, add_comm] using l'⟩

include a

theorem Attains.step (h : Attains K W A t v) (v0 : 0 ≤ v) (t0 : 0 ≤ t) (l : U' ≤ U) (k : K U) (k' : K U') (o : On Wᶜ U) (o' : On Wᶜ U')
    (og : On Wᶜ G) (thin : ∀ V, K V → part U U' (V ⊓ G) ≤ t * part U U' V) (kv : K V) :
    Attains K W A t (2 * part U U' (V ⊓ G ⊓ A) - t * part U U' V + (1 - (rk U - rk U')) * v) := fun η p => by
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt p (5 + t + 2 * v)
  obtain ⟨D, kd, od, d, d'⟩ := exists_complement rich cW k' o' e
  obtain ⟨C, kc, oc, c, c'⟩ := exists_complement rich cW (K.inf k kd) ((On _).inf o od) e
  obtain ⟨G₁, B₁, o₁, k₁, b₁, v₁, i, i'⟩ : ∃ G B, On Wᶜ G ∧ K B ∧ Bound K G t ε ∧ v - ε ≤ 2 * rk (B ⊓ G ⊓ A) - t * rk B ∧
      Indep C B ∧ Indep C (B ⊓ G ⊓ A) := by
    obtain ⟨G, B, o, k, b, v⟩ := h ε e
    obtain ⟨S, sub, cS, oc⟩ := On.exists_countable oc
    obtain ⟨g, f, off⟩ := exists_move cW cS (Set.subset_compl_iff_disjoint_left.1 sub) (B.prod (B ⊓ G ⊓ A))
    refine ⟨_, _, on_compl_of_fix o f, K.perm_mem g k, b.copy g, ?_⟩
    rw [← On.fixed a f, ← Hom.map_inf, ← Hom.map_inf, Emb.rk_eq, Emb.rk_eq]
    rw [Lax.map_prod] at off
    exact ⟨v, On.indep_compl oc (by simpa only [Lin.Sub.map_fst_prod] using (On _).map (f := .fst) off),
      On.indep_compl oc (by simpa only [Lin.Sub.map_snd_prod] using (On _).map (f := .snd) off)⟩
  have lift {X} (l : U' ≤ X) : rk (X ⊓ D) ≤ rk X - rk U' + ε := by
    linarith [rk_sup_add_inf X D, rk_sup_add_inf U' D, rk_mono (sup_le_sup_right l D)]
  refine ⟨(G ⊓ U ⊔ U') ⊓ D ⊔ C ⊓ G₁, (V ⊓ U ⊔ U') ⊓ D ⊔ C ⊓ B₁, by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), fun X kx => ?_, ?_⟩
  · have b₀ : Bound K ((G ⊓ U ⊔ U') ⊓ D) t ε := fun Y ky => by
      have := thin (Y ⊓ D ⊔ U') (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))
      have h₁ : exc (Y ⊓ ((G ⊓ U ⊔ U') ⊓ D)) U' ≤ part U U' ((Y ⊓ D ⊔ U') ⊓ G) := by
        unfold part exc; rw [inf_assoc, inf_sup_assoc_of_le (G ⊓ U) le_sup_right]; gcongr ?_ - _; exact rk_mono (by order)
      have h₂ : part U U' (Y ⊓ D ⊔ U') ≤ rk Y := (excess_mono₃ (show _ ≤ Y ⊔ U' by order) le_rfl).trans (by simpa [exc] using excess_le_rk₂ Y U')
      rw [excess_eq_rank_sub_rank_inf₂] at h₁
      nlinarith [rk_mono (show Y ⊓ ((G ⊓ U ⊔ U') ⊓ D) ⊓ U' ≤ U' ⊓ D by order)]
    have le : (G ⊓ U ⊔ U') ⊓ D ≤ U ⊓ D := by order
    generalize (G ⊓ U ⊔ U') ⊓ D = G₀ at *
    have h₁ := b₀ ((X ⊔ C) ⊓ (U ⊓ D)) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))
    have h₂ := b₁ (X ⊓ C) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))
    have h₃ : rk ((X ⊔ C) ⊓ (U ⊓ D)) + rk (X ⊓ C) ≤ rk X + ε := by
      linarith [rk_sup_add_inf (X ⊔ C) (U ⊓ D), rk_sup_add_inf X C, rk_sup_add_inf (U ⊓ D) C, rk_mono (show U ⊓ D ⊔ C ≤ X ⊔ C ⊔ U ⊓ D by order)]
    have h₄ : rk (X ⊓ (G₀ ⊔ C ⊓ G₁)) ≤ rk ((X ⊔ C) ⊓ (U ⊓ D) ⊓ G₀) + rk (X ⊓ (C ⊓ G₁)) := by
      linarith [rk_sup_add_inf X (G₀ ⊔ C ⊓ G₁), rk_sup_le G₀ (C ⊓ G₁), rk_sup_add_inf X (C ⊓ G₁), rk_sup_add_inf (X ⊔ C ⊓ G₁) G₀,
        rk_mono (show X ⊔ C ⊓ G₁ ⊔ G₀ ≤ X ⊔ (G₀ ⊔ C ⊓ G₁) by order), rk_mono (show (X ⊔ C ⊓ G₁) ⊓ G₀ ≤ (X ⊔ C) ⊓ (U ⊓ D) ⊓ G₀ by order)]
    rw [inf_assoc] at h₂
    linarith [mul_le_mul_of_nonneg_left h₃ t0, mul_nonneg v0 e.le]
  · have r {X} (o : On Wᶜ X) : rk (A ⊓ X) = rk A * rk X := (On.indep_compl a o).rk_inf
    have h₀ := lift (le_sup_right : U' ≤ V ⊓ U ⊔ U')
    obtain ⟨Y, y, h₁⟩ : ∃ Y ≤ (V ⊓ U ⊔ U') ⊓ (G ⊓ U ⊔ U') ⊓ A ⊓ D, part U U' (V ⊓ G ⊓ A) - ε ≤ rk Y := by
      refine ⟨(V ⊓ G ⊓ A ⊓ U ⊔ A ⊓ U') ⊓ (A ⊓ D), by order, ?_⟩
      rw [part_eq l]
      nlinarith [r o', r od, rk_sup_add_inf (V ⊓ G ⊓ A ⊓ U) (A ⊓ U'), rk_sup_add_inf (V ⊓ G ⊓ A ⊓ U ⊔ A ⊓ U') (A ⊓ D), rk_le_one A,
        rk_mono (show V ⊓ G ⊓ A ⊓ U ⊔ A ⊓ U' ⊔ A ⊓ D ≤ A by order), rk_mono (show V ⊓ G ⊓ A ⊓ U ⊓ (A ⊓ U') ≤ V ⊓ G ⊓ A ⊓ U' by order),
        mul_le_mul_of_nonneg_left (d'.trans (rk_sup_le U' D)) (rk_nonneg A)]
    have h₂ := rk_sup_add_inf Y (C ⊓ (B₁ ⊓ G₁ ⊓ A))
    have h₃ := rk_mono (show Y ⊔ C ⊓ (B₁ ⊓ G₁ ⊓ A) ≤ ((V ⊓ U ⊔ U') ⊓ D ⊔ C ⊓ B₁) ⊓ ((G ⊓ U ⊔ U') ⊓ D ⊔ C ⊓ G₁) ⊓ A by clear * - y; order)
    have h₄ := rk_mono (show Y ⊓ (C ⊓ (B₁ ⊓ G₁ ⊓ A)) ≤ U ⊓ D ⊓ C by clear * - y l; order)
    have h₅ := mul_le_mul_of_nonneg_left ((rk_sup_le _ _).trans (add_le_add h₀ i.rk_inf.le)) t0
    have h₆ : 1 - (rk U - rk U') - 2 * ε ≤ rk C := by linarith [lift l, rk_sup_le (U ⊓ D) C]
    rw [i'.rk_inf] at h₂; rw [part.eq_1 U U' V, exc]
    linarith [mul_le_mul_of_nonneg_left v₁ (rk_nonneg C), mul_le_mul_of_nonneg_left h₆ v0, mul_le_mul_of_nonneg_left (rk_le_one C) e.le]

omit [Complete L] rich cW in
theorem Attains.exists_frame (h : Attains K W A t ((1 - δ) * rk A * t)) (t0 : 0 < t) (pos : 0 < rk A) (d : 0 < δ) (d' : δ ≤ 1 / 4) :
    ∃ G B, Frame K W A (10 * δ) G B := by
  obtain ⟨G, B, o, k, b, v⟩ := h (δ * rk A * t / 2) (by positivity)
  have r : rk (G ⊓ A) = rk G * rk A := (On.indep_compl a o).symm.rk_inf
  have w : rk (B ⊓ G ⊓ A) ≤ rk G * rk A := r ▸ rk_mono (by order)
  have w' := (rk_mono (inf_le_left (b := A))).trans (b B k)
  have one := mul_le_mul_of_nonneg_left (rk_le_one A) (mul_pos d t0).le
  have up : rk G ≤ (1 + δ) * t := by have := b ⊤ K.top; simp at this; nlinarith
  have low : (1 - 2 * δ) * t ≤ rk G := le_of_mul_le_mul_right (by linarith) pos
  have half : t / 2 ≤ rk G := by nlinarith
  have m := mul_le_mul_of_nonneg_left half d.le
  have m' := mul_le_mul_of_nonneg_left up pos.le
  have := mul_pos d t0
  refine ⟨G, B, by linarith, o, k, fun U u => ?_, le_of_mul_le_mul_left (by linarith) t0, ?_⟩
  · linarith [b U u, mul_le_mul_of_nonneg_left low (rk_nonneg U), mul_le_mul_of_nonneg_left (rk_le_one U) this.le]
  · rw [excess_eq_rank_sub_rank_inf₂, inf_comm _ B, ← inf_assoc]; linarith

variable (no : ∀ t > 0, ¬Attains K W A t ((1 - δ) * rk A * t)) (d : 0 ≤ δ) (d' : δ ≤ 1)
include no d'

theorem part_le (t0 : 0 < t) (l : U' ≤ U) (k : K U) (k' : K U') (o : On Wᶜ U) (o' : On Wᶜ U') (og : On Wᶜ G)
    (thin : ∀ V, K V → part U U' (V ⊓ G) ≤ t * part U U' V) (kv : K V) :
    2 * part U U' (V ⊓ G ⊓ A) - t * part U U' V ≤ (1 - δ) * rk A * t * (rk U - rk U') := by
  have down {v w} (h : Attains K W A t v) (l : w ≤ v) : Attains K W A t w := fun ε e =>
    have ⟨G, B, o, k, b, h⟩ := h ε e; ⟨G, B, o, k, b, by linarith⟩
  by_contra! big
  obtain ⟨c, p, e⟩ := exists_pos_add_of_lt' big
  have all (n : ℕ) : Attains K W A t (n * c) := by
    induction n with
    | zero => exact fun ε e => ⟨⊥, ⊥, by simp, K.bot, fun U _ => by simpa using add_nonneg (mul_nonneg t0.le (rk_nonneg U)) e.le, by simpa using e.le⟩
    | succ n h =>
      refine down (h.step rich cW a (by positivity) t0.le l k k' o o' og thin kv) ?_
      push_cast; nlinarith [not_le.1 (mt (down h) (no t t0)), rk_mono l]
  obtain ⟨n, h⟩ := exists_lt_nsmul p ((1 - δ) * rk A * t)
  exact no t t0 (down (all n) (by simpa using h.le))

include d

theorem Bound.inf {θ m' : ℝ} (p : 0 < θ) (p' : θ < 1) (pos : 0 < τ) (og : On Wᶜ G) (b : Bound K G (θ * τ) m) (b' : Bound K G (θ * (2 * τ)) m') :
    Bound K (G ⊓ A) τ (rk A * ((1 - δ) * m + δ * m') / θ) := fun V kv => by
  obtain ⟨t, t0, first, next, lim⟩ : ∃ t : ℕ → ℝ, (∀ j, 0 < t j) ∧ t 0 = 2 ∧ (∀ j, t (j + 1) = θ * t j) ∧ ∃ n, t n ≤ τ :=
    ⟨fun j => θ ^ j * 2, fun _ => by positivity, by simp, fun _ => by ring, (exists_pow_lt_of_lt_one (half_pos pos) p').imp fun _ _ => by linarith⟩
  have super (X Y : L.Sub Unit) : rk (X ⊓ G) + rk (Y ⊓ G) ≤ rk ((X ⊔ Y) ⊓ G) + rk (X ⊓ Y ⊓ G) :=
    (rk_sup_add_inf ..).ge.trans (add_le_add (rk_mono (by order)) (rk_mono (by order)))
  choose U k best large using fun j => Integers.Criterion.exists_best (fun U : L.Sub Unit => K U) (fun U => rk (U ⊓ G) - t j * rk U) 1 K.top
    (K.closed _) (fun h k => ⟨K.sup h k, K.inf h k⟩) (by (have mathRule0 := @GaussianFoundations.continuous_rk.{0}; fun_prop)) (fun X => by nlinarith [rk_le_one (X ⊓ G), t0 j, rk_nonneg X])
    fun X Y => by linear_combination super X Y + t j * rk_sup_add_inf X Y
  have o j : On Wᶜ (U j) := by
    obtain ⟨S, sub, c, og⟩ := On.exists_countable og
    refine On.mono ((on_iff c).2 fun g f => eq_of_le_of_rk_le (large j _ (K.perm_mem g (k j)) ?_) (by simp)) sub
    rw [← (perm g).rk_eq (U j ⊓ G), Hom.map_inf, On.fixed og f, Emb.rk_eq]
  have l j : U j ≤ U (j + 1) := le_sup_left.trans <| large (j + 1) (U j ⊔ U (j + 1)) (K.sup (k _) (k _)) <| by
    have : t (j + 1) ≤ t j := by nlinarith [next j, t0 j]
    linear_combination super (U j) (U (j + 1)) + best j _ (K.inf (k j) (k (j + 1))) + t (j + 1) * rk_sup_add_inf (U j) (U (j + 1)) +
      mul_le_mul_of_nonneg_left (rk_mono (inf_le_left : U j ⊓ U (j + 1) ≤ _)) (sub_nonneg.2 this)
  have zero : U 0 = ⊥ := rk_eq_zero.1 <| by
    have := best 0 ⊥ K.bot; simp [first] at this; linarith [rk_nonneg (U 0), rk_mono (inf_le_left : U 0 ⊓ G ≤ _)]
  have thin j {Y} (y : K Y) X (x : K X) : part Y (U j) (X ⊓ G) ≤ t j * part Y (U j) X := by
    rw [part, part, excess_eq_rank_sub_rank_inf₂, exc]
    linarith [best j _ (K.sup (K.inf x y) (k j)), super (X ⊓ Y) (U j), rk_mono (show X ⊓ G ⊓ Y ≤ X ⊓ Y ⊓ G by order),
      rk_mono (show X ⊓ Y ⊓ U j ⊓ G ≤ X ⊓ G ⊓ Y ⊓ U j by order)]
  let s (τ : ℝ) n := ∑ j ∈ range n, (rk (U (j + 1)) - rk (U j)) * max (t j - τ) 0
  have sum {τ m} (b : Bound K G (θ * τ) m) n : θ * s τ n ≤ m ∧ (τ ≤ t n → θ * s τ n ≤ rk (U n ⊓ G) - θ * τ * rk (U n)) := by
    induction n with
    | zero => simpa [s, zero] using b ⊥ K.bot
    | succ n ih =>
      simp only [s, sum_range_succ] at ih ⊢
      obtain h | h := le_or_gt τ (t n)
      · have := best (n + 1) _ (k n)
        rw [next] at this; rw [max_eq_left (sub_nonneg.2 h)]
        exact ⟨by linarith [ih.2 h, b _ (k (n + 1))], fun _ => by linarith [ih.2 h]⟩
      · rw [max_eq_right (sub_nonpos.2 h.le)]; exact ⟨by simpa using ih.1, fun _ => by nlinarith [next n, t0 n]⟩
  have main n : rk (V ⊓ G ⊓ A ⊓ U n) - τ * rk (V ⊓ U n) ≤ rk A * ((1 - δ) * s τ n + δ * s (2 * τ) n) := by
    induction n with
    | zero => simp [s, zero]
    | succ n ih =>
      have h₁ := part_le rich cW a no d' (t0 n) (l n) (k _) (k _) (o _) (o _) og (thin n (k _)) kv
      have h₂ := (part_mono (inf_le_left (b := A))).trans (thin n (k (n + 1)) V kv)
      have h₃ : part (U (n + 1)) (U n) (V ⊓ G ⊓ A) ≤ rk A * (t n * (rk (U (n + 1)) - rk (U n))) := by
        refine (part_mono (show _ ≤ A ⊓ G by order)).trans ?_
        have r j := (On.indep_compl a ((On _).inf og (o j))).rk_inf
        simpa [part_eq (l n), inf_assoc, r, ← mul_sub] using mul_le_mul_of_nonneg_left (thin n (k (n + 1)) ⊤ K.top) (rk_nonneg A)
      suffices part (U (n + 1)) (U n) (V ⊓ G ⊓ A) - τ * part (U (n + 1)) (U n) V ≤
          rk A * (rk (U (n + 1)) - rk (U n)) * ((1 - δ) * max (t n - τ) 0 + δ * max (t n - 2 * τ) 0) by
        simp only [s, sum_range_succ, part_eq (l n)] at ih this ⊢; linarith
      refine le_of_mul_le_mul_left ?_ (t0 n)
      obtain x | x := le_total 0 (t n - 2 * τ)
      · rw [max_eq_left x, max_eq_left (by linarith)]; linear_combination τ * h₁ + mul_le_mul_of_nonneg_left h₃ x
      obtain y | y := le_total 0 (t n - τ)
      · rw [max_eq_right x, max_eq_left y]; linear_combination mul_le_mul_of_nonneg_left h₁ y + mul_le_mul_of_nonneg_left h₂ (neg_nonneg.2 x)
      · rw [max_eq_right x, max_eq_right y]
        exact mul_le_mul_of_nonneg_left (by nlinarith [show 0 ≤ part (U (n + 1)) (U n) V from exc_nonneg ..]) (t0 n).le
  obtain ⟨n, last⟩ := lim
  have := ((part_mono (inf_le_left (b := A))).trans (thin n K.top V kv)).trans (mul_le_mul_of_nonneg_right last (exc_nonneg ..))
  simp only [part_eq le_top, inf_top_eq] at this
  have fin : rk A * ((1 - δ) * s τ n + δ * s (2 * τ) n) ≤ rk A * ((1 - δ) * m + δ * m') / θ := by
    rw [le_div_iff₀ p, mul_assoc]; exact mul_le_mul_of_nonneg_left (by nlinarith [(sum b n).1, (sum b' n).1]) (rk_nonneg A)
  rw [← inf_assoc]; linarith [main n]

end GaussianFoundations.Motives.Recurrence
end
end

-- Motives/Recurrence/Growth.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Recurrence
open Galois Lin.Sub Filter Topology
variable {L Ω : Lin} [Tensor L] [Tensor Ω] {K : SubField L} {S W : Set Site} {A G B X Y : L.Sub Unit} {τ m δ η π c : ℝ}

variable (K) in
def Interpolates (A : L.Sub Unit) (η π : ℝ) : Prop := ∀ ⦃X E : L.Sub Unit⦄ ⦃c τ m : ℝ⦄, 0 ≤ τ → Bound K X τ m →
  (∀ (Ω : Lin) [Tensor Ω] (x : Point L Ω) (y : SitedFieldEmbedding L Ω), (∀ D : L.Sub Unit, K D → x D = y D) → dist (x A) (y A) ≤ η → c ≤ rk (x X ⊓ y E)) →
    π * c ≤ τ * rk E + m

theorem exists_frame [Complete L] (rich : K.Rich) (cW : W.Countable) (a : On W A) (pos : 0 < rk A)
    (h : ∀ η > 0, ∃ π > 0, Interpolates K A η π) (d : 0 < δ) (d' : δ ≤ 1 / 4) : ∃ G B, Frame K W A (10 * δ) G B := by
  by_contra no
  obtain ⟨θ, p, p', slow⟩ : ∃ θ > 0, θ < 1 ∧ 1 - δ / 2 ≤ θ ^ 4 :=
    ⟨1 + -δ / 8, by linarith, by linarith, (one_add_mul_le_pow (by linarith) 4).trans' (by push_cast; linarith)⟩
  obtain ⟨ρ, l, l'⟩ := exists_between p'
  have := p.trans l
  obtain ⟨π, p0, h⟩ := h (2 * (1 - ρ) * rk A) (by nlinarith)
  have all (r : ℕ) : ∃ G : L.Sub Unit, rk G = rk A ^ r ∧ (∀ τ > 0, Bound K G τ ((rk A * θ ^ 2) ^ r / τ)) ∧
      ∀ (Ω : Lin) [Tensor Ω] (x : Point L Ω) (y : SitedFieldEmbedding L Ω), dist (x A) (y A) ≤ 2 * (1 - ρ) * rk A → (ρ * rk A) ^ r ≤ rk (x G ⊓ y G) := by
    induction r with
    | zero =>
      refine ⟨⊤, by simp, fun τ t U _ => ?_, by simp⟩
      rw [inf_top_eq, pow_zero, ← sub_le_iff_le_add', le_div_iff₀ t]
      nlinarith [mul_nonneg (rk_nonneg U) (sq_nonneg (τ - 1 / 2)), rk_le_one U]
    | succ r ih =>
      obtain ⟨G, e, b, near⟩ := ih
      obtain ⟨g, o⟩ := exists_on_compl cW G
      have i := (On.indep_compl a o).symm
      refine ⟨perm g G ⊓ A, by simp [i.rk_inf, e, pow_succ], fun τ t U u => ?_, fun Ω _ x y k => ?_⟩
      · refine (Bound.inf rich cW a (fun t t0 h => no (h.exists_frame a t0 pos d d')) d.le (by linarith) p p' t o
          ((b _ (by positivity)).copy g) ((b _ (by positivity)).copy g) U u).trans (add_le_add_right ?_ _)
        convert mul_le_mul_of_nonneg_left slow (show 0 ≤ rk A * (rk A * θ ^ 2) ^ r / θ ^ 2 / τ by positivity) using 1 <;> field_simp <;> ring
      · rw [eq_of_le_of_rk_le (x.inf_le (perm g G) A) (by simp only [(On.indep_compl (x.on a) (x.on o)).symm.rk_inf, x.rk_eq, i.rk_inf, le_rfl]), y.map_inf,
          inf_inf_inf_comm, (On.indep_compl ((On _).inf (x.on a) (y.on a)) ((On _).inf (x.on o) (y.on o))).symm.rk_inf, pow_succ]
        refine mul_le_mul (by simpa only [x.map_perm, y.map_perm, ← Hom.map_inf, Emb.rk_eq] using near Ω x y k) ?_ (by positivity) (rk_nonneg _)
        rw [rk_inf_eq_dist, x.rk_eq, y.rk_eq]; linarith
  obtain ⟨r, small⟩ := exists_pow_lt_of_lt_one (half_pos p0) ((div_lt_one this).2 l)
  obtain ⟨G, e, b, near⟩ := all r
  have k := h (pow_pos p r).le (b _ (pow_pos p r)) fun Ω _ x y _ => near Ω x y
  rw [div_pow, div_lt_iff₀ (pow_pos this r)] at small
  rw [e, show (rk A * θ ^ 2) ^ r / θ ^ r = θ ^ r * rk A ^ r by field_simp; ring, mul_pow] at k
  nlinarith [pow_pos pos r]

theorem exists_packed (p : K.HasPackings) {ι : Type} [Finite ι] [Nonempty ι] (X : L.Sub ι) (cS : S.Countable) : ∃ Y : L.Sub Unit, (K X → K Y) ∧
    ∀ {Ω : Lin} [Tensor Ω] (y : SitedFieldEmbedding L Ω) {G : Ω.Sub Unit}, On S G → rk (y X ⊓ G.pow ι) = Nat.card ι * rk (y Y ⊓ G) := by
  obtain ⟨T, cT, x⟩ := exists_on X
  obtain ⟨Φ, p, k, o⟩ := Class.Ample.exists_packing ⟨⟨K.closed, K.perm_mem⟩, p⟩ ι (cS.union cT)
  refine ⟨pack Φ X, K.pack k, fun y G g => ?_⟩
  have i := On.indep_compl (On.inl g) (y.on o)
  have := (p.hom y.toHom).rk_pack (X := y X ⊓ G.pow ι) (.inf_left (On.indep_compl (On.inr (y.on x)) (y.on o)) (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))))
  rw [(p.hom y.toHom).packs.pack_inf_pow i.symm, pow_unit] at this
  rw [Hom.map_pack, this, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Nat.card_pos.ne')]

theorem Bound.pow (b : Bound K G τ m) (p : K.HasPackings) {ι : Type} [Finite ι] {U : L.Sub ι} (k : K U) :
    rk (U ⊓ G.pow ι) ≤ τ * rk U + Nat.card ι * m := by
  obtain _ | _ := isEmpty_or_nonempty ι
  · simp [rk_eq_zero.1 ((rk_nonneg U).antisymm' (by simpa using rk_le_card U))]
  obtain ⟨S, cS, o⟩ := exists_on G
  obtain ⟨Y, y, e⟩ := exists_packed p U cS
  rw [show rk (U ⊓ G.pow ι) = Nat.card ι * rk (Y ⊓ G) from e (.id L) o, show rk U = Nat.card ι * rk Y by simpa using e (.id L) (On S).top]
  linarith [mul_le_mul_of_nonneg_left (b Y (y k)) (Nat.card ι).cast_nonneg]

inductive Term (S : Set Site)
  | leaf (first : Bool) (g : Equiv.Perm Site) (fix : ∀ s ∈ S, g s = s)
  | top | bot
  | inf (a b : Term S)
  | sup (a b : Term S)

namespace Term

@[simp] def eval (X Y : L.Sub Unit) : Term S → L.Sub Unit
  | leaf b g _ => perm g (bif b then X else Y)
  | top => ⊤
  | bot => ⊥
  | inf a b => a.eval X Y ⊓ b.eval X Y
  | sup a b => a.eval X Y ⊔ b.eval X Y

@[simp] def size : Term S → ℕ
  | inf a b | sup a b => a.size + b.size
  | _ => 1

def total (X Y : L.Sub Unit) (l : List (Term S)) : ℝ := (l.map fun t => rk (t.eval X Y)).sum

theorem eval_map (σ : SitedFieldEmbedding L Ω) (t : Term S) : t.eval (σ X) (σ Y) = σ (t.eval X Y) := by
  induction t with
  | leaf b => cases b <;> simp
  | _ => simp [*]

theorem on_eval (x : On Sᶜ X) (y : On Sᶜ Y) (t : Term S) : On Sᶜ (t.eval X Y) := by
  induction t with
  | leaf b g f => cases b <;> exact on_compl_of_fix ‹_› f
  | _ => rw [eval]; (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))

theorem exc_inf_eval_le_size_mul (o : On S G) (x : On Sᶜ X) (y : On Sᶜ Y) (h : exc (G ⊓ X) B ≤ c) (t : Term S) : exc (G ⊓ t.eval X Y) (t.eval B Y) ≤ t.size * c := by
  have := (exc_nonneg ..).trans h
  induction t with
  | leaf b g f =>
    cases b
    · simpa [excess_eq_zero₂.2 inf_le_right]
    · simpa [← (perm g).excess_hom_eq _ B, On.fixed o f] using h
  | inf a b i j => rw [eval, inf_inf_distrib_left]; exact (excess_inf_inf ..).trans (by simp; linarith)
  | sup a b i j =>
    rw [eval, (On.indep_compl o (on_eval x y a)).inf_sup (On.indep_compl o (on_eval x y b))]; exact (excess_sup_sup ..).trans (by simp; linarith)
  | _ => simpa [excess_eq_zero₂.2 le_top]

theorem exists_rest (α : ℝ) (t : Term S) : ∃ (l : List (Term S)) (c : ℝ),
    ∀ {L : Lin} [Tensor L] {X Y : L.Sub Unit}, rk X = α → rk Y = α → total X Y l = c - rk (t.eval X Y) := by
  induction t with
  | leaf b => exact ⟨[], α, by cases b <;> simp +contextual [total]⟩
  | top => exact ⟨[], 1, by simp [total]⟩
  | bot => exact ⟨[], 0, by simp [total]⟩
  | inf a b i j =>
    obtain ⟨l, c, i⟩ := i; obtain ⟨l', c', j⟩ := j
    refine ⟨sup a b :: (l ++ l'), c + c', fun {L _ X Y} x y => ?_⟩
    simp only [total] at i j; simp [total, i x y, j x y]; linarith [rk_sup_add_inf (a.eval X Y) (b.eval X Y)]
  | sup a b i j =>
    obtain ⟨l, c, i⟩ := i; obtain ⟨l', c', j⟩ := j
    refine ⟨inf a b :: (l ++ l'), c + c', fun {L _ X Y} x y => ?_⟩
    simp only [total] at i j; simp [total, i x y, j x y]; linarith [rk_sup_add_inf (a.eval X Y) (b.eval X Y)]

end Term

def ForPairs (W : Set Site) (α η : ℝ) (p : ∀ {Ω : Lin} [Tensor Ω], Ω.Sub Unit → Ω.Sub Unit → Prop) : Prop :=
  ∀ ⦃Ω : Lin⦄ [Tensor Ω] ⦃X Y : Ω.Sub Unit⦄, On W X → On W Y → rk X = α → rk Y = α → dist X Y ≤ η → p X Y

theorem Frame.le_total (f : Frame K W A δ G B) (p : K.HasPackings) (h : Interpolates K A η π) (cS : S.Countable) (d : Disjoint S W) (o : On S G)
    (a : On W A) {l : List (Term S)} (n : l ≠ []) (k : ForPairs W (rk A) η fun X Y => c ≤ Term.total X Y l) :
    π * c ≤ Term.total B A l + (l.length + π * (l.map fun t => (t.size : ℝ)).sum) * δ := by
  have : NeZero l.length := ⟨by simpa⟩
  have pos : (0 : ℝ) < l.length := Nat.cast_pos.2 (NeZero.pos _)
  obtain ⟨E, -, e⟩ := exists_packed p (.pi fun i : Fin l.length => l[i.1].eval B A) cS
  have r : Term.total B A l = l.length * rk E := by simpa [Term.total, ← Fin.sum_univ_fun_getElem] using e (.id L) (On S).top
  have := h (E := E) (c := rk G * (c - (l.map fun t => (t.size : ℝ)).sum * δ) / l.length) f.pos.le f.bound fun Ω _ x y same near => by
    have u := On.compl (x.on a) d; have v := On.compl (y.on a) d
    have each (t : Term S) : rk G * (rk (t.eval (x A) (y A)) - t.size * δ) ≤ rk (y (t.eval B A) ⊓ x G) := by
      have := t.exc_inf_eval_le_size_mul (x.on o) u v (B := y B) (c := δ * rk G) <| by
        rw [← same B f.mem, ← eq_of_le_of_rk_le (x.inf_le G A) (by simp [(On.indep o a d).rk_inf, (On.indep_compl (x.on o) u).rk_inf])]
        exact (x.excess_spec_le ..).trans f.exc_le
      rw [excess_eq_rank_sub_rank_inf₂, (On.indep_compl (x.on o) (t.on_eval u v)).rk_inf, t.eval_map, x.rk_eq] at this
      linarith [rk_mono (show x G ⊓ t.eval (x A) (y A) ⊓ y (t.eval B A) ≤ y (t.eval B A) ⊓ x G by order)]
    have sum : ∑ i : Fin l.length, rk (y (l[i.1].eval B A) ⊓ x G) = l.length * rk (y E ⊓ x G) := by
      refine ((rk_pi _).symm.trans (congrArg rk ?_)).trans ((e y (x.on o)).trans (by simp))
      apply GaussianFoundations.Lin.Sub.ext; intro; simp [forall_and, Unique.forall_iff]
    rw [div_le_iff₀' pos, inf_comm, ← sum]
    refine le_trans ?_ (Finset.sum_le_sum fun i _ => each _)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Fin.sum_univ_fun_getElem]
    gcongr; exacts [rk_nonneg G, (k (x.on a) (y.on a) (x.rk_eq A) (y.rk_eq A) near).trans (Fin.sum_univ_fun_getElem ..).ge]
  rw [← mul_div_assoc, div_le_iff₀ pos] at this
  exact le_of_mul_le_mul_left (by rw [r]; linarith) f.pos

end GaussianFoundations.Motives.Recurrence
end
end

-- Motives/Recurrence/Imitations.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Recurrence
open Galois Lin.Sub Filter Topology Integers.Criterion
variable {L L' M : Lin} [Tensor L] [Tensor L'] [Tensor M] {ι κ : Type} [Finite ι] [Finite κ] {K : SubField L} {S T W : Set Site}
  {A : L.Sub Unit} {η π : ℝ}

structure Imitation (K : SubField L) (S : Set Site) extends PartialRankEmbedding (On Sᶜ : Class L) L where
  countable : S.Countable
  mem {ι : Type} [Finite ι] {X : L.Sub ι} : On Sᶜ X → K (toFun X)
  fix {ι : Type} [Finite ι] {X : L.Sub ι} : On Sᶜ X → K X → toFun X = X
  map_perm {ι : Type} [Finite ι] {X : L.Sub ι} {g : Equiv.Perm Site} : On Sᶜ X → (∀ s ∈ S, g s = s) → toFun (perm g X) = perm g (toFun X)

instance : CoeFun (Imitation K S) fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → L.Sub ι := ⟨fun φ => @PHom.toFun _ _ _ φ.toPHom⟩

def Mixes (S W : Set Site) (B A : L.Sub Unit) (η π : ℝ) : Prop :=
  ∀ ⦃l : List (Term S)⦄ ⦃c : ℝ⦄, l ≠ [] → ForPairs W (rk A) η (fun X Y => c ≤ Term.total X Y l) → π * c ≤ Term.total B A l

theorem exists_avoid {X : L.Sub ι} (o : On Sᶜ X) (cS : S.Countable) (cT : T.Countable) :
    ∃ g : Equiv.Perm Site, perm g X = X ∧ Disjoint S (g '' T) := by
  obtain ⟨R, sub, cR, o⟩ := On.exists_countable o
  obtain ⟨g, f, d⟩ := exists_copy cR (cT.mono Set.sdiff_subset) cS (Set.disjoint_sdiff_right (t := T))
  refine ⟨g, On.fixed o f, Set.disjoint_right.2 (Set.forall_mem_image.2 fun s m => ?_)⟩
  by_cases r : s ∈ R
  exacts [(f s r).symm ▸ sub r, Set.disjoint_right.1 d ⟨s, ⟨m, r⟩, rfl⟩]

def moved (P : Class L) (c : P.Closed) (S : Set Site) : SubField L where
  Mem X := ∀ᶠ T in Site.large, ∀ g : Equiv.Perm Site, Disjoint S (g '' T) → P (perm g X)
  top := by simp
  inf h k := by filter_upwards [h, k] with T h k g d using by simpa using P.inf (h g d) (k g d)
  map h := h.mono fun T h g d => by simpa using P.map (h g d)
  comap h := h.mono fun T h g d => by simpa using P.comap (h g d)
  closed ι _ := IsSeqClosed.isClosed fun _ X h t => by
    simp only [Set.mem_ofPred_eq] at h ⊢
    exact (eventually_countable_forall.2 h).mono fun _ h g d => (c ι).mem_of_tendsto (((perm g).continuous.tendsto X).comp t) (.of_forall fun n => h n g d)
  perm_mem k _ h := by
    obtain ⟨T, cT, h⟩ := Site.exists_large h
    filter_upwards [Site.eventually_subset (cT.image k)] with R l g d
    rw [← perm_mul]; exact h (g * k) (d.mono_right ((Set.image_comp g k T).trans_le (Set.image_mono l)))

variable (Λ : Power L L') [Λ.Termwise] {G B : ℕ → L.Sub Unit} {δ : ℕ → ℝ}

theorem Term.eval_lim (t : Term S) : t.eval (Λ.lim B) (diag Λ A) = Λ.lim fun n => t.eval (B n) A := by
  induction t with
  | leaf b => cases b <;> simp [diag_apply]
  | _ => simp [*]

variable (f : ∀ n, Frame K W A (δ n) (G n) (B n)) (lim : Tendsto δ (hyperfilter ℕ) (𝓝 0)) (p : K.HasPackings) (cS : S.Countable)
  (d : Disjoint S W) (o : ∀ n, On S (G n)) (a : On W A)
include f lim p cS d o a

theorem Interpolates.mixes (h : Interpolates K A η π) : Mixes S W (Λ.lim B) (diag Λ A) η π := fun l c n k => by
  have t : Tendsto (fun n => Term.total (B n) A l) (hyperfilter ℕ) (𝓝 (Term.total (Λ.lim B) (diag Λ A) l)) :=
    tendsto_list_sum l fun t _ => t.eval_lim Λ ▸ Λ.tendsto_rk _
  simpa using ge_of_tendsto' (t.add (lim.const_mul _)) fun i => (f i).le_total p h cS d (o i) a n (by simpa using k)

theorem exists_imitation [Complete M] (cW : W.Countable) (i : SitedFieldEmbedding M L') {A' : M.Sub Unit} (e : i A' = diag Λ A) (le : star Λ K ≤ i.range)
    (gen : (star Λ K).preimage i ⊔ .single A' = ⊤) : ∃ e : Imitation ((star Λ K).preimage i) S, i (e A') = Λ.lim B := by
  let R {ι : Type} [Finite ι] (X Y : M.Sub ι) := ∃ x y : ℕ → L.Sub ι, i X = Λ.lim x ∧ i Y = Λ.lim y ∧ (∀ n, On Sᶜ (x n)) ∧ (∀ n, K (y n)) ∧
    ∃ C, ∀ n, exc (x n ⊓ (G n).pow ι) (y n) ≤ C * (δ n * rk (G n))
  have same {ι : Type} [Finite ι] {X : M.Sub ι} (x) (e : i X = Λ.lim x) (o : ∀ n, On Sᶜ (x n)) (k : ∀ n, K (x n)) : R X X :=
    ⟨x, x, e, e, o, k, 0, by simp [excess_eq_zero₂.2 inf_le_left]⟩
  have top {ι : Type} [Finite ι] : R (⊤ : M.Sub ι) ⊤ := same (fun _ => ⊤) (by simp) (by simp) (by simp)
  have inf {ι : Type} [Finite ι] {X Y X' Y' : M.Sub ι} : R X X' → R Y Y' → R (X ⊓ Y) (X' ⊓ Y') :=
    fun ⟨x, x', e, e', u, k, C, h⟩ ⟨y, y', q, q', v, k', C', h'⟩ => ⟨fun n => x n ⊓ y n, fun n => x' n ⊓ y' n, by simp [e, q], by simp [e', q'],
      fun n => (On _).inf (u n) (v n), fun n => K.inf (k n) (k' n), C + C', fun n => by
        rw [inf_inf_distrib_right, add_mul]; exact (excess_inf_inf ..).trans (add_le_add (h n) (h' n))⟩
  have map {ι κ : Type} [Finite ι] [Finite κ] (m : Mat ι κ) {X X'} : R X X' → R (X.map m) (X'.map m) :=
    fun ⟨x, x', e, e', u, k, C, h⟩ => ⟨fun n => (x n).map m, fun n => (x' n).map m, by simp [e], by simp [e'], fun n => (On _).map (u n),
      fun n => K.map (k n), C, fun n => by rw [← map_inf_pow (On.indep_compl (o n) (u n)).symm]; exact (excess_map_le₃ ..).trans (h n)⟩
  have comap {ι κ : Type} [Finite ι] [Finite κ] (m : Mat ι κ) {X X'} : R X X' → R (X.comap m) (X'.comap m) :=
    fun ⟨x, x', e, e', u, k, C, h⟩ => ⟨fun n => (x n).comap m, fun n => (x' n).comap m, by simp [e], by simp [e'], fun n => (On _).comap (u n),
      fun n => K.comap (k n), C, fun n => by rw [comap_inf_pow]; exact (excess_mono₃ inf_le_left le_rfl).trans ((excess_comap_le₄ ..).trans (h n))⟩
  have sup {ι : Type} [Finite ι] {X Y X' Y' : M.Sub ι} (h : R X X') (k : R Y Y') : R (X ⊔ Y) (X' ⊔ Y') := by
    simp only [Lin.Sub.sup_eq_map]; exact map _ (inf (comap _ h) (comap _ k))
  have copy {ι : Type} [Finite ι] {X X' : M.Sub ι} {g : Equiv.Perm Site} (fix : ∀ s ∈ S, g s = s) : R X X' → R (perm g X) (perm g X') :=
    fun ⟨x, x', e, e', u, k, C, h⟩ => ⟨fun n => perm g (x n), fun n => perm g (x' n), by simp [e], by simp [e'], fun n => on_compl_of_fix (u n) fix,
      fun n => K.perm_mem g (k n), C, fun n => by simpa [← (perm g).excess_hom_eq _ (x' n), On.fixed (o n) fix] using h n⟩
  have rank {ι : Type} [Finite ι] {X Y : M.Sub ι} : R X Y → rk X ≤ rk Y := fun ⟨x, y, e, e', u, k, C, h⟩ => by
    have := le_of_tendsto_of_tendsto' (Λ.tendsto_rk x) ((Λ.tendsto_rk y).add (lim.const_mul (C + Nat.card ι))) fun n => by
      have := h n; rw [excess_eq_rank_sub_rank_inf₂, rk_inf_pow (On.indep_compl (o n) (u n)).symm] at this
      exact le_of_mul_le_mul_left (by linarith [(f n).bound.pow p (k n), rk_mono (show x n ⊓ (G n).pow ι ⊓ y n ≤ y n ⊓ (G n).pow ι by order)]) (f n).pos
    simpa [← e, ← e'] using this
  obtain ⟨B', b⟩ := i.range_apply.1 (le (star_lim Λ fun n => (f n).mem))
  have base : R A' B' := ⟨fun _ => A, B, e, b, fun _ => On.compl a d, fun n => (f n).mem, 1, fun n => by simpa [inf_comm] using (f n).exc_le⟩
  have const {ι : Type} [Finite ι] {X : M.Sub ι} (k : star Λ K (i X)) :
      ∀ᶠ T in Site.large, ∀ g : Equiv.Perm Site, Disjoint S (g '' T) → R (perm g X) (perm g X) := by
    obtain ⟨x, k, e⟩ := (star_apply Λ).1 k
    filter_upwards [eventually_countable_forall.2 fun n => eventually_on (x n)] with T o g d
    exact same _ (by simp [e]) (fun n => On.compl (On.image (o n) g) d) fun n => K.perm_mem g (k n)
  have mem {ι : Type} [Finite ι] {X Y : M.Sub ι} : R X Y → star Λ K (i Y) := fun ⟨_, _, _, e, _, k, _⟩ => e ▸ star_lim Λ k
  have r : rk B' ≤ rk A' := by
    simpa [← b, ← i.rk_eq A', e] using le_of_tendsto_of_tendsto' (Λ.tendsto_rk B) (lim.const_add _) fun n => (f n).rk_le
  clear_value R
  let m : Matching M M := ⟨fun X Y => R X Y ∧ rk Y ≤ rk X, ⟨top, le_rfl⟩,
    fun {_ _ X Y X' Y'} h k => ⟨inf h.1 k.1, by linarith [h.2, k.2, rank (sup h.1 k.1), rk_sup_add_inf X Y, rk_sup_add_inf X' Y']⟩,
    fun m X X' h => ⟨map m h.1, by
      linarith [h.2, rank (inf h.1 (comap m (same (X := ⊥) (fun _ => ⊥) (by simp) (by simp) (by simp)))), rk_exact m X, rk_exact m X']⟩,
    fun m X X' h => ⟨comap m h.1, by simp only [rk_comap, exc]; linarith [h.2, rank (sup (map m top) h.1)]⟩, fun h => h.2.antisymm (rank h.1)⟩
  obtain ⟨φ, val⟩ : ∃ φ : PartialRankEmbedding m.dom.closure M, ∀ {ι : Type} [Finite ι] {X : M.Sub ι} {Y}, m.Rel X Y → φ X = Y :=
    have ⟨φ, e⟩ := m.exists_pEmb le_rfl; ⟨φ.closure, fun r => (φ.closure_apply ⟨_, r⟩).trans (e r)⟩
  have all : ⊤ ≤ moved _ m.dom.closed_closure S := gen ▸ sup_le (fun _ _ _ k => (const k).mono fun _ h g d => m.dom.le_closure ⟨_, h g d, le_rfl⟩)
    (SubField.single_le.2 ((Site.eventually_subset cW).mono fun T l g d' => by
      obtain ⟨k, fix, eq⟩ := Site.exists_glue₂ cS cW 1 g d (by simpa using d'.mono_right (Set.image_mono l))
      exact On.congr (i.on_iff.1 (e ▸ (diag Λ).on a)) eq ▸ m.dom.le_closure ⟨_, copy fix base, by simpa⟩))
  have off : On Sᶜ ≤ m.dom.closure := fun ι _ X o => by
    obtain ⟨T, cT, h⟩ := Site.exists_large (all (X := X) trivial)
    obtain ⟨g, e, d⟩ := exists_avoid o cS cT
    exact e ▸ h g d
  have ind {ι : Type} [Finite ι] {X : M.Sub ι} (o : On Sᶜ X) :
      ∃ x y : ℕ → M.Sub ι, (∀ n, m.Rel (x n) (y n)) ∧ Tendsto x atTop (𝓝 X) ∧ Tendsto y atTop (𝓝 (φ X)) := by
    obtain ⟨x, h, t⟩ := Class.closure_iff_seq.1 (off o)
    exact ⟨x, _, fun n => (h n).elim fun _ r => (val r).symm ▸ r, t, (φ.tendsto_iff (.of_forall fun n => m.dom.le_closure (h n)) (off o)).2 t⟩
  refine ⟨⟨φ.restrict off, cS, fun {ι _ X} o => ?_, fun o k => ?_, fun {ι _ X g} o fix => ?_⟩, (congrArg _ (val ⟨base, r⟩)).trans b⟩
  · obtain ⟨x, y, h, -, t⟩ := ind o
    exact (((star Λ K).preimage i).closed ι).mem_of_tendsto t (.of_forall fun n => mem (h n).1)
  · obtain ⟨T, cT, h⟩ := Site.exists_large (const k)
    obtain ⟨g, e, d⟩ := exists_avoid o cS cT
    exact val ⟨e ▸ h g d, le_rfl⟩
  · obtain ⟨x, y, h, s, t⟩ := ind o
    have k n : m.Rel (perm g (x n)) (perm g (y n)) := ⟨copy fix (h n).1, by simpa using (h n).2⟩
    exact tendsto_nhds_unique (((φ.tendsto_iff (.of_forall fun n => m.dom.le_closure ⟨_, k n⟩) (off (on_compl_of_fix o fix))).2
      (((perm g).continuous.tendsto _).comp s)).congr fun n => val (k n)) (((perm g).continuous.tendsto _).comp t)

end GaussianFoundations.Motives.Recurrence
end
end

-- Motives/Recurrence/Balls.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Recurrence
open Galois Lin.Sub Filter Topology Finset Equiv
variable {L Ω : Lin} [Tensor L] [Tensor Ω] {ι : Type} [Finite ι] {K : SubField L} {R S T W : Set Site} {A B D I O I' O' U V X Y : L.Sub Unit}
  {E : L.Sub ι} {r s t η π : ℝ}

def Thin (R : Set Site) (E : L.Sub ι) : Prop := ∀ ⦃V : L.Sub Unit⦄, On R V → rk (E ⊓ V.pow ι) ≤ rk E * rk V

def Even (R : Set Site) (E : L.Sub ι) (V : L.Sub Unit) : Prop := On R V ∧ rk (E ⊓ V.pow ι) = rk E * rk V

@[simp] theorem even_top : Even R E ⊤ := by simp [Even]
@[simp] theorem even_bot : Even R E ⊥ := by simp [Even]
theorem Even.rk_inf (h : Even R X V) : rk (X ⊓ V) = rk X * rk V := by simpa using h.2

theorem Thin.of_on (o : On Rᶜ E) : Thin R E := fun _ v => (rk_inf_pow (On.indep_compl v o).symm).le

theorem Thin.even (h : Thin R E) (u : Even R E U) (v : Even R E V) : Even R E (U ⊔ V) ∧ Even R E (U ⊓ V) := by
  have a := (On R).sup u.1 v.1; have b := (On R).inf u.1 v.1
  have k : rk E * rk U + rk E * rk V ≤ rk (E ⊓ (U ⊔ V).pow ι) + rk (E ⊓ (U ⊓ V).pow ι) := by
    rw [← u.2, ← v.2, ← rk_sup_add_inf, pow_sup, pow_inf]; exact add_le_add (rk_mono (by order)) (rk_mono (by order))
  exact ⟨⟨a, (h a).antisymm (by linear_combination k + h b + rk E * rk_sup_add_inf U V)⟩, b,
    (h b).antisymm (by linear_combination k + h a + rk E * rk_sup_add_inf U V)⟩

def IsStep (R : Set Site) (D : L.Sub Unit) (t : ℝ) (I : L.Sub Unit) : Prop := ∀ ε > 0, ∃ (g : ℕ → Perm Site) (J k : ℕ),
  (∀ i, ∀ s ∈ R, g i s = s) ∧ 0 < J ∧ k ≤ (t + ε) * J ∧ dist I (sorted (fun i => perm (g i) D) J k) < ε

namespace IsStep
variable (h : IsStep R D t I)
include h

theorem induction (p : L.Sub Unit → Prop) (closed : IsClosed {V | p V}) (top : p ⊤) (bot : p ⊥) (lat : ∀ {U V}, p U → p V → p (U ⊔ V) ∧ p (U ⊓ V))
    (gen : ∀ g : Perm Site, (∀ s ∈ R, g s = s) → p (perm g D)) : p I := (Metric.mem_of_closed' closed).2 fun ε e =>
  have ⟨_, _, _, f, _, _, d⟩ := h ε e
  ⟨_, sorted_induction p top bot (fun a b => (lat a b).1) (fun a b => (lat a b).2) (fun i _ => gen _ (f i)) _, d⟩

theorem rk_le (o : On R V) (d : Disjoint V I) : rk (D ⊓ V) ≤ t * rk V := le_of_forall_pos_le_add fun ε e => by
  obtain ⟨g, J, k, f, pos, l, near⟩ := h _ (half_pos e)
  have each j (m : j ∈ range J) : rk (sorted (fun i => perm (g i) (D ⊓ V)) J (j + 1)) ≤ (if j ∈ range k then rk V else 0) + ε / 2 := by
    have v : sorted (fun i => perm (g i) (D ⊓ V)) J (j + 1) ≤ V := sorted_le (fun i _ => by simp [On.fixed o (f i)]) j.succ_pos
    split
    · linarith [rk_mono v]
    have := excess_inf_right_le (sorted (fun i => perm (g i) D) J k) I V
    rw [d.symm.eq_bot, excess_bot₂] at this; rw [dist_comm] at near
    linarith [rk_mono (le_inf ((sorted_mono (fun i _ => (perm (g i)).mono inf_le_left) _).trans (sorted_antitone _ J (show k ≤ j + 1 by grind))) v),
      excess_le_dist₂ (sorted (fun i => perm (g i) D) J k) I]
  have := sum_le_sum each
  simp only [sum_rk_sorted, Emb.rk_eq, sum_add_distrib, sum_ite_mem, sum_const, card_range, nsmul_eq_mul] at this
  have c : (#(range J ∩ range k) : ℝ) ≤ k := mod_cast (card_le_card inter_subset_right).trans (card_range k).le
  have p : (0 : ℝ) < J := mod_cast pos
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_right (c.trans l) (rk_nonneg V), mul_le_mul_of_nonneg_left (rk_le_one V) (mul_pos e p).le]) p

theorem map {P : Class L} (φ : PartialRankEmbedding P Ω) (d : P D) (i : P I) (c : ∀ g : Perm Site, (∀ s ∈ R, g s = s) → P (perm g D) ∧ φ (perm g D) = perm g (φ D)) :
    IsStep R (φ D) t (φ I) := fun ε e => by
  obtain ⟨g, J, k, f, pos, l, near⟩ := h ε e
  have := sorted_rel (j := J) (fun (X : L.Sub Unit) Y => P X ∧ φ X = Y) (by simp) (by simp) (by simp +contextual [P.sup]) (by simp +contextual [P.inf])
    (fun i _ => c (g i) (f i)) k
  exact ⟨g, J, k, f, pos, l, by rwa [← this.2, φ.dist_eq i this.1]⟩

theorem copy (k : Perm Site) : IsStep (k '' R) (perm k D) t (perm k I) := fun ε e =>
  have ⟨g, J, j, f, pos, l, near⟩ := h ε e
  ⟨fun i => k * g i * k⁻¹, J, j, fun i => Set.forall_mem_image.2 fun s m => by simp [f i s m], pos, l, by simpa [← (perm k).dist_eq I, perm_mul] using near⟩

end IsStep

structure Ball (R : Set Site) (X Y : L.Sub Unit) (r : ℝ) (I O : L.Sub Unit) : Prop where
  rk_eq : rk X = rk Y
  isCompl : IsCompl I O
  inner : IsStep R (X ⊓ Y) (rk Y - r) I
  outer : IsStep R (X ⊔ Y) (rk Y + r) O
  left : Even R X I ∧ Even R X O
  right : Even R Y I ∧ Even R Y O

theorem rk_parts (d : Disjoint I O) (V : L.Sub Unit) : rk (V ⊓ I ⊔ V ⊓ O) = rk (V ⊓ I) + rk (V ⊓ O) := by
  simp [← rk_sup_add_inf, (d.mono (inf_le_right (a := V)) (inf_le_right (a := V))).eq_bot]

theorem le_parts (d : Disjoint I O) (h : rk V ≤ rk (V ⊓ I) + rk (V ⊓ O)) : V ≤ V ⊓ I ⊔ V ⊓ O :=
  (eq_of_le_of_rk_le (by order) (h.trans (rk_parts d V).ge)).ge

namespace Ball
variable (h : Ball R X Y r I O)
include h

theorem near (x : Even R X V) (y : Even R Y V) (l : V ≤ I) : dist (X ⊓ V) (Y ⊓ V) ≤ 2 * r * rk V := by
  have := (rk_mono (show X ⊓ V ⊔ Y ⊓ V ≤ _ by order)).trans (h.outer.rk_le x.1 (h.isCompl.1.mono_left l))
  rw [rk_sup_eq_dist, x.rk_inf, y.rk_inf, h.rk_eq] at this; linarith

theorem far (x : Even R X V) (y : Even R Y V) (l : V ≤ O) : 2 * r * rk V ≤ dist (X ⊓ V) (Y ⊓ V) := by
  have := h.inner.rk_le x.1 (h.isCompl.1.symm.mono_left l)
  rw [inf_inf_distrib_right, rk_inf_eq_dist, x.rk_inf, y.rk_inf, h.rk_eq] at this; linarith

theorem commute (c : IsCompl I' O') (x : Even R X I' ∧ Even R X O') (y : Even R Y I' ∧ Even R Y O') :
    rk I ≤ rk (I ⊓ I') + rk (I ⊓ O') ∧ rk O ≤ rk (O ⊓ I') + rk (O ⊓ O') := by
  let p (V : L.Sub Unit) := rk V ≤ rk (V ⊓ I') + rk (V ⊓ O')
  have one : rk I' + rk O' = 1 := by simp [← rk_sup_add_inf, c.sup_eq_top, c.inf_eq_bot]
  have lat {U V} (u : p U) (v : p V) : p (U ⊔ V) ∧ p (U ⊓ V) := by
    have le V := (rk_parts c.1 V).ge.trans (rk_mono (show _ ≤ V by order))
    have super G : rk (U ⊓ G) + rk (V ⊓ G) ≤ rk ((U ⊔ V) ⊓ G) + rk (U ⊓ V ⊓ G) :=
      (rk_sup_add_inf ..).ge.trans (add_le_add (rk_mono (by order)) (rk_mono (by order)))
    simp only [p] at u v ⊢
    constructor <;> linarith [le (U ⊔ V), le (U ⊓ V), super I', super O', rk_sup_add_inf U V]
  have gen {X} (x : Even R X I' ∧ Even R X O') {g : Perm Site} (f : ∀ s ∈ R, g s = s) : p (perm g X) := by
    have e {V} (v : Even R X V) : rk (perm g X ⊓ V) = rk X * rk V := by rw [← v.rk_inf, ← (perm g).rk_eq (X ⊓ V), Hom.map_inf, On.fixed v.1 f]
    simp [p, e x.1, e x.2, ← mul_add, one]
  have ind {D t I} (h : IsStep R D t I) := h.induction p (isClosed_le (by (have rc := @continuous_rk.{0}; fun_prop)) (by (have rc := @continuous_rk.{0}; fun_prop))) (by simp [p, one]) (by simp [p]) lat
  exact ⟨ind h.inner fun g f => by simpa using (lat (gen x f) (gen y f)).2, ind h.outer fun g f => by simpa using (lat (gen x f) (gen y f)).1⟩

theorem map {P : Class L} (φ : PartialRankEmbedding P Ω) (x : P X) (y : P Y) (i : P I) (o : P O) (on : ∀ {V : L.Sub Unit}, P V → On R V → On R (φ V))
    (c : ∀ {D : L.Sub Unit}, P D → ∀ g : Perm Site, (∀ s ∈ R, g s = s) → P (perm g D) ∧ φ (perm g D) = perm g (φ D)) : Ball R (φ X) (φ Y) r (φ I) (φ O) := by
  have e {X V : L.Sub Unit} (x : P X) (v : P V) (h : Even R X V) : Even R (φ X) (φ V) :=
    ⟨on v h.1, by rw [pow_unit, ← φ.map_inf x v, φ.rk_eq (P.inf x v), φ.rk_eq x, φ.rk_eq v, h.rk_inf]⟩
  exact ⟨by simp [x, y, h.rk_eq], .of_eq (by simp [← φ.map_inf i o, h.isCompl.inf_eq_bot]) (by simp [← φ.map_sup i o, h.isCompl.sup_eq_top]),
    by simpa [x, y] using h.inner.map φ (P.inf x y) i (c (P.inf x y)), by simpa [x, y] using h.outer.map φ (P.sup x y) o (c (P.sup x y)),
    h.left.imp (e x i) (e x o), h.right.imp (e y i) (e y o)⟩

theorem emb (σ : SitedFieldEmbedding L Ω) : Ball R (σ X) (σ Y) r (σ I) (σ O) := h.map (σ.toPartialRankEmbedding ⊤) trivial trivial trivial trivial (fun _ => σ.on) (by simp)

theorem copy (k : Perm Site) : Ball (k '' R) (perm k X) (perm k Y) r (perm k I) (perm k O) := by
  have e {X V : L.Sub Unit} (h : Even R X V) : Even (k '' R) (perm k X) (perm k V) :=
    ⟨On.image h.1 k, by simp only [pow_unit, ← Hom.map_inf, Emb.rk_eq, h.rk_inf]⟩
  exact ⟨by simp [h.rk_eq], .of_eq (by rw [← Hom.map_inf, h.isCompl.inf_eq_bot, Lax.map_bot]) (by rw [← Hom.map_sup, h.isCompl.sup_eq_top, Lax.map_top]),
    by simpa using h.inner.copy k, by simpa using h.outer.copy k, h.left.imp e e, h.right.imp e e⟩

end Ball

namespace Imitation
variable (e : Imitation K S)

theorem on (o : On Sᶜ E) : On T E → On (S ∪ T) (e E) := fun ⟨T, l, c, h⟩ => ⟨S ∪ T, Set.union_subset_union_right _ l, e.countable.union c,
  fun g f => by rw [← e.map_perm o fun s m => f s (.inl m), h g fun s m => f s (.inr m)]⟩

theorem thin (σ : SitedFieldEmbedding L Ω) (o : On Sᶜ E) (o' : On Tᶜ E) : Thin T (σ (e E)) := fun V v =>
  ((rk_reindex (.prodPUnit ι) _).trans_le (Sparse.of_field e.countable (σ.compPEmb e.toPartialRankEmbedding) o (fun g f => by simp [e.map_perm o f])
    (σ.on (e.on o o')) (X := V) (On.inr (by simpa)))).trans_eq' (by congr 1; apply Lin.Sub.ext; intro; simp)

theorem even (a : On Sᶜ A) (h : IsStep R D t I) (l : S ⊆ R) (d : D = e A ⊔ A ∨ D = e A ⊓ A) (i : On S I) (o : On Sᶜ E) : Even S (e E) I := by
  let p (V : L.Sub Unit) := ∀ᶠ T in Site.large, ∀ E : L.Sub ι, On Sᶜ E → On Tᶜ E → Even T (e E) V
  have lat {U V} (u : p U) (v : p V) : p (U ⊔ V) ∧ p (U ⊓ V) := by
    constructor <;> filter_upwards [u, v] with T u v E o o'
    exacts [((e.thin (.id L) o o').even (u E o o') (v E o o')).1, ((e.thin (.id L) o o').even (u E o o') (v E o o')).2]
  have gen {V : L.Sub Unit} (v : On Sᶜ V) : p (e V) ∧ p V := by
    constructor <;> filter_upwards [eventually_on V, eventually_on (e V)] with T t t' E o o'
    · exact ⟨t', by rw [← e.map_pow v, ← e.map_inf o ((On _).pow v), e.rk_eq (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), rk_inf_pow (On.indep_compl t o').symm, e.rk_eq o, e.rk_eq v]⟩
    · exact ⟨t, rk_inf_pow (On.indep (e.on o o') (On.inter v t) (by grind))⟩
  have closed : IsClosed {V | p V} := IsSeqClosed.isClosed fun V U k t => by
    simp only [Set.mem_ofPred_eq, p] at k ⊢
    filter_upwards [eventually_countable_forall.2 k] with T k E o o'
    exact IsClosed.mem_of_tendsto (s := {V | Even T (e E) V}) ((On.closed T Unit).and (isClosed_eq (by (have rc := @continuous_rk.{0}; (have cp := @Lin.Sub.continuous_powSub; fun_prop))) (by (have rc := @continuous_rk.{0}; (have cp := @Lin.Sub.continuous_powSub; fun_prop))))) t (.of_forall fun n => k n E o o')
  obtain ⟨T, cT, k⟩ := Site.exists_large <| h.induction p closed (by simp [p]) (by simp [p]) lat fun g f => by
    replace f s m := f s (l m)
    obtain rfl | rfl := d <;> simp [← e.map_perm a f, (gen (on_compl_of_fix a f)).elim lat]
  obtain ⟨g, f, off⟩ := exists_move e.countable (cT.mono Set.sdiff_subset) (Set.disjoint_sdiff_right (t := T)) E
  have := (k _ (on_compl_of_fix o f) (On.mono (On.inter (on_compl_of_fix o f) off) (by grind))).2
  exact ⟨i, by simpa [← (perm g).rk_eq (e E ⊓ _), e.map_perm o f, On.fixed i f] using this⟩

end Imitation

theorem Mixes.exc_eval_le_of_forPairs (h : Mixes S W B A 1 1) (r : rk B = rk A) {a b : Term S}
    (k : ForPairs W (rk A) 1 fun X Y => exc (a.eval X Y) (b.eval X Y) ≤ η) : exc (a.eval B A) (b.eval B A) ≤ η := by
  obtain ⟨l, c, e⟩ := (a.sup b).exists_rest (rk A)
  have e' {L : Lin} [Tensor L] {X Y : L.Sub Unit} (x y) : Term.total X Y (b :: l) = c - exc (a.eval X Y) (b.eval X Y) :=
    (congrArg (rk (b.eval X Y) + ·) (e x y)).trans (by simp [exc]; ring)
  linarith [e' r rfl, @h (b :: l) (c - η) (by simp) fun _ _ _ _ o o' x y d => by linarith [e' x y, k o o' x y d]]

theorem exists_threshold (p : 0 ≤ s) (l : s < t) (e : 0 < η) : ∃ J k : ℕ, 0 < J ∧ k ≤ t * J ∧ ∀ x, 0 ≤ x → x ≤ 1 →
    (x ≤ s → binTail x J k ≤ η) ∧ (t ≤ x → 1 - binTail x J k ≤ η) := by
  have d : 0 < (t - s) / 2 := by linarith
  obtain ⟨J, small, large⟩ := (((tendsto_hoeffding d).eventually_le_const e).and ((tendsto_natCast_atTop_atTop.const_mul_atTop d).eventually_ge_atTop 1)).exists
  have := J.cast_nonneg (α := ℝ)
  have up := Nat.ceil_lt_add_one (show 0 ≤ (s + t) / 2 * J by nlinarith)
  refine ⟨J, ⌈(s + t) / 2 * J⌉₊, Nat.cast_pos (α := ℝ) |>.1 (by nlinarith), by linarith, fun x h h' => ⟨fun k => ?_, fun k => ?_⟩⟩
  · exact (binTail_hoeffding h h' d.le ((Nat.le_ceil _).trans' (by nlinarith))).trans small
  · exact (one_sub_binTail_hoeffding h h' d.le (by nlinarith)).trans small

theorem Term.exists_sorted (a : ℕ → Term S) : ∀ J k, ∃ b : Term S, ∀ {L : Lin} [Tensor L] (X Y : L.Sub Unit), b.eval X Y = sorted (fun i => (a i).eval X Y) J k
  | _, 0 => ⟨top, by simp⟩
  | 0, _ + 1 => ⟨bot, by simp⟩
  | J + 1, k + 1 => have ⟨b, e⟩ := exists_sorted a J (k + 1); have ⟨c, f⟩ := exists_sorted a J k; ⟨b.sup (c.inf (a J)), by simp [e, f, sorted_succ]⟩

variable [Complete L]

theorem exists_tendsto {X : ℕ → L.Sub Unit} {c : ℝ} (h : ∀ n, dist (X n) (X (n + 1)) ≤ c * (rk (X (n + 1)) - rk (X n)) + 2 * 2⁻¹ ^ n) :
    ∃ I, Tendsto X atTop (𝓝 I) := by
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist (summable_of_sum_range_le (c := |c| + 4) (fun _ => dist_nonneg) fun n => ?_))
  refine (sum_le_sum fun n _ => h n).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_range_sub fun n => rk (X n), ← one_div]
  have : |rk (X n) - rk (X 0)| ≤ 1 := abs_sub_le_of_nonneg_of_le (rk_nonneg _) (rk_le_one _) (rk_nonneg _) (rk_le_one _)
  linarith [sum_geometric_two_le n, (le_abs_self _).trans ((abs_mul c _).trans_le (mul_le_of_le_one_right (abs_nonneg c) this))]

theorem exists_steps (mix : Mixes S W B A 1 1) (near : Mixes S W B A r π) (e : rk B = rk A) (b : On (S ∪ W) B) (a : On W A) (l : S ⊆ R)
    (cR : R.Countable) (cW : W.Countable) (d : Disjoint R W) (pos : 0 < r) (small : r ≤ rk A) :
    ∃ I O, IsCompl I O ∧ IsStep R (B ⊓ A) (rk A - r) I ∧ IsStep R (B ⊔ A) (rk A + r) O ∧ On S I ∧ On S O ∧ π ≤ rk I := by
  obtain ⟨g, c, -⟩ := exists_copies (ℕ × ℕ) cR cW cR d
  obtain ⟨u, mono, mem, lim⟩ := exists_seq_strictMono_tendsto' (half_lt_self pos)
  have zero : Tendsto (fun n : ℕ => (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have fix p s (m : s ∈ S) := c.fix p s (l m)
  choose J k p le law using fun n => exists_threshold (s := rk A - u (n + 1)) (t := rk A - u n) (η := 2⁻¹ ^ n) (by linarith [(mem (n + 1)).2])
    (by linarith [mono n.lt_succ_self]) (by positivity)
  choose J' k' p' le' law' using fun n => exists_threshold (s := rk A + u n) (t := rk A + u (n + 1)) (η := 2⁻¹ ^ n) (by linarith [(mem n).1])
    (by linarith [mono n.lt_succ_self]) (by positivity)
  choose i hi using fun n => Term.exists_sorted (fun i => .inf (.leaf true _ (fix (n, i))) (.leaf false _ (fix (n, i)))) (J n) (k n)
  choose o ho using fun n => Term.exists_sorted (fun i => .sup (.leaf true _ (fix (n, i))) (.leaf false _ (fix (n, i)))) (J' n) (k' n)
  simp only [Term.eval, Bool.cond_true, Bool.cond_false, ← Hom.map_inf, ← Hom.map_sup] at hi ho
  have test n η : ForPairs W (rk A) η fun X Y => (dist X Y ≤ 2 * u n → 1 - rk ((i n).eval X Y) ≤ 2⁻¹ ^ n ∧ rk ((o n).eval X Y) ≤ 2⁻¹ ^ n) ∧
      (2 * u (n + 1) ≤ dist X Y → rk ((i n).eval X Y) ≤ 2⁻¹ ^ n ∧ 1 - rk ((o n).eval X Y) ≤ 2⁻¹ ^ n) := fun Ω _ X Y x y ex ey _ => by
    replace c := c.comp (Prod.mk_right_injective n)
    replace law := law n _ (rk_nonneg (X ⊓ Y)) (rk_le_one _); replace law' := law' n _ (rk_nonneg (X ⊔ Y)) (rk_le_one _)
    simp only [hi, ho, c.rk_sorted ((On _).inf x y), c.rk_sorted ((On _).sup x y)]
    have := rk_inf_eq_dist X Y; have := rk_sup_eq_dist X Y
    exact ⟨fun _ => ⟨law.2 (by linarith), law'.1 (by linarith)⟩, fun _ => ⟨law.1 (by linarith), law'.2 (by linarith)⟩⟩
  have key {m n} (lt : m < n) {s t : Term S} (h : ∀ {Ω : Lin} [Tensor Ω] (X Y : Ω.Sub Unit),
      (s.eval X Y ≤ (o n).eval X Y ∨ (i n).eval X Y ≤ t.eval X Y) ∧ (s.eval X Y ≤ (i m).eval X Y ∨ (o m).eval X Y ≤ t.eval X Y)) :
      exc (s.eval B A) (t.eval B A) ≤ 2⁻¹ ^ m := mix.exc_eval_le_of_forPairs e fun Ω _ X Y x y ex ey d => by
    have : (2⁻¹ : ℝ) ^ n ≤ 2⁻¹ ^ m := pow_le_pow_of_le_one (by norm_num) (by norm_num) lt.le
    have := excess_le_rk₂ (s.eval X Y) (t.eval X Y)
    have : exc (s.eval X Y) (t.eval X Y) ≤ 1 - rk (t.eval X Y) := sub_le_sub_right (rk_le_one _) _
    obtain z | z := le_total (dist X Y) (2 * u n)
    · have := (test n 1 x y ex ey d).1 z
      obtain h | h := (h X Y).1 <;> linarith [rk_mono h]
    · have := (test m 1 x y ex ey d).2 (by linarith [mono.monotone (show m + 1 ≤ n from lt)])
      obtain h | h := (h X Y).2 <;> linarith [rk_mono h]
  obtain ⟨I, tI⟩ := exists_tendsto (X := fun n => (i n).eval B A) (c := 1) fun n => by
    rw [dist_eq_two_mul_excess]; linarith [key n.lt_succ_self (s := i n) (t := i (n + 1)) (by simp)]
  obtain ⟨O, tO⟩ := exists_tendsto (X := fun n => (o n).eval B A) (c := -1) fun n => by
    rw [dist_comm, dist_eq_two_mul_excess]; linarith [key n.lt_succ_self (s := o (n + 1)) (t := o n) (by simp)]
  have on {D I : L.Sub Unit} {J k : ℕ → ℕ} (o : On (S ∪ W) D) (t : Tendsto (fun n => sorted (fun i => perm (g (n, i)) D) (J n) (k n)) atTop (𝓝 I)) : On S I :=
    On.of_tendsto_disjoint (T := fun n => ⋃ i, g (n, i) '' W) t
      (fun n => (On _).sorted fun i _ => On.mono (On.copy o (fix _)) (Set.union_subset_union_right _ (Set.subset_iUnion (fun i => g (n, i) '' W) i)))
      fun m n ne => Set.disjoint_iUnion_left.2 fun _ => Set.disjoint_iUnion_right.2 fun _ => c.pairwise (by simp [ne])
  have succ := tendsto_add_atTop_nat 1
  have sub {X Y : ℕ → L.Sub Unit} {U V : L.Sub Unit} (x : Tendsto X atTop (𝓝 U)) (y : Tendsto Y atTop (𝓝 V)) (h : ∀ n, exc (X n) (Y n) ≤ 2⁻¹ ^ n) : U ≤ V :=
    have t := ((continuous_rk.tendsto _).comp (x.sup_nhds y)).sub ((continuous_rk.tendsto _).comp y)
    excess_eq_zero₂.1 ((exc_nonneg U V).antisymm' (le_of_tendsto_of_tendsto' t zero h))
  refine ⟨I, O, .of_le (sub (tI.inf_nhds (tO.comp succ)) tendsto_const_nhds fun n => key n.lt_succ_self (s := (i n).inf (o (n + 1))) (t := .bot) (by simp))
    (sub tendsto_const_nhds ((tI.comp succ).sup_nhds tO) fun n => key n.lt_succ_self (s := .top) (t := (i (n + 1)).sup (o n)) (by simp)),
    fun ε z => ?_, fun ε z => ?_, on ((On _).inf b (On.inr a)) (by simpa only [hi] using tI), on ((On _).sup b (On.inr a)) (by simpa only [ho] using tO), ?_⟩
  · obtain ⟨n, d, h⟩ := ((Metric.tendsto_nhds.1 tI ε z).and (lim.eventually_const_le (sub_lt_self r z))).exists
    exact ⟨_, J n, k n, fun i => c.fix (n, i), p n, (le n).trans (by gcongr ?_ * _; linarith), by rwa [dist_comm, ← hi]⟩
  · obtain ⟨n, d⟩ := (Metric.tendsto_nhds.1 tO ε z).exists
    exact ⟨_, J' n, k' n, fun i => c.fix (n, i), p' n, (le' n).trans (by gcongr ?_ * _; linarith [(mem (n + 1)).2]), by rwa [dist_comm, ← ho]⟩
  · simpa using le_of_tendsto_of_tendsto' ((zero.const_sub 1).const_mul π) ((continuous_rk.tendsto I).comp tI) fun n =>
      (@near [i n] (1 - 2⁻¹ ^ n) (by simp) fun _ _ X Y x y ex ey d => by
        simpa [Term.total, add_comm] using ((test n r x y ex ey d).1 (by linarith [(mem n).1])).1).trans (by simp [Term.total])

end GaussianFoundations.Motives.Recurrence
end
end

-- Motives/Limits/Existence.lean
section
noncomputable section
namespace GaussianFoundations.Motives
end GaussianFoundations.Motives
section
open GaussianFoundations GaussianFoundations.Motives
open Filter Topology Lin.Sub
variable {𝒰 : Ultrafilter ℕ} {L L' L'' : Lin} [World L] [World L'] [World L''] {ι : Type} [Finite ι]

namespace GaussianFoundations.Motives.SubspaceLimitRule
end GaussianFoundations.Motives.SubspaceLimitRule
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.SubspaceLimitRule

def GaussianFoundations.Motives.SubspaceLimitRule.ofLimit (Λ : ModelUltralimit 𝒰 (fun _ => L) (fun _ => 1) L') (φ : Ext L L') (e : ∀ n V, Λ.term n (φ.div V) = V) : SubspaceLimitRule 𝒰 L L' where
  le_atTop := Λ.le_atTop
  To := Λ.To
  to_top := Λ.to_top
  to_inf := Λ.to_inf
  to_map := Λ.to_map
  to_comap := Λ.to_comap
  to_perm := Λ.to_perm
  tendsto_rk := Λ.tendsto_rk
  complete h := Λ.exists_lim (.of_near fun ε p => let ⟨X, _, t, d⟩ := h ε p; ⟨X, Limit.To.tame t, d⟩)
  ht_le t h := (Λ.ht_le_iff t).2 (by simpa using h)
  divs := φ.div.graph
  tendsto_vol {_ _ D D' X Y} t d := by
    obtain rfl : D' = fun i => φ.div (D i) := funext d
    simpa [e] using Λ.tendsto_vol (fun i => φ.div (D i)) t

theorem GaussianFoundations.Motives.SubspaceLimitRule.continuous_vol_sum {J : Type} [Fintype J] (V : ι → J → L.Div) (X : L.Sub ι) :
    Continuous fun c : ι × J → ℝ => vol (fun i => ∑ j, c (i, j) • V i j) X := by
  have := Fintype.ofFinite ι
  refine (LipschitzWith.of_dist_le' (K := ∑ i, ∑ j, ddeg |V i j|) fun a b => (abs_vol_sub_vol_le_sum ..).trans ?_).continuous
  rw [Finset.sum_mul]; gcongr with i
  rw [mul_comm, ← map_sum, ← smul_eq_mul, ← map_smul]
  refine divisor_degree_mono fun p => ?_
  have e (U : L.Div) : (|U| : L.Div).1 p = |U.1 p| := rfl
  simp only [e, Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    ← Finset.sum_sub_distrib, ← sub_mul, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => by rw [abs_mul]; gcongr; exact dist_le_pi_dist a b _)

theorem GaussianFoundations.Motives.SubspaceLimitRule.eventually_vol_span (φ : Ext L L') {S : Set L.Div} (s : S.Countable) : ∀ᶠ c : Copy L' L in φ.copies, ∀ (ι : Type) [Finite ι]
    (D : ι → L.Div), (∀ i, D i ∈ Submodule.span ℝ S) → ∀ Z, c.dom Z → vol D (c Z) = vol (fun i => φ.div (D i)) Z := by
  have := s.to_subtype
  filter_upwards [eventually_countable_forall.2 fun x : Σ (m : ℕ) (t : Finset S), Fin m × t → ℚ =>
    φ.eventually_vol fun i => ∑ j : x.2.1, (x.2.2 (i, j) : ℝ) • j.1.1] with c h ι _ D d Z z
  wlog fin : ∃ m, ι = Fin m generalizing ι
  · obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
    simpa [c.emb.map_reindex e z, vol_reindex] using this (Fin m) (fun i => D (e.symm i)) (fun _ => d _) (Z.reindex e) (c.dom.reindex z) ⟨m, rfl⟩
  obtain ⟨m, rfl⟩ := fin
  classical
  choose a ha using fun i => (Finsupp.mem_span_iff_linearCombination ..).1 (d i)
  obtain ⟨t, ht⟩ := Finite.exists_le fun i => (a i).support
  have e i : D i = ∑ j : t, a i j • j.1.1 := by
    rw [← ha, Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (ht i) _ (by simp), ← Finset.sum_coe_sort]
  have k := (DenseRange.piMap fun _ : Fin m × t => Rat.denseRange_cast (𝕜 := ℝ)).equalizer (continuous_vol_sum (fun _ (j : t) => j.1.1) (c Z))
    (continuous_vol_sum (fun _ (j : t) => φ.div j.1.1) Z) (funext fun q => by simpa only [map_sum, map_smul] using! h ⟨m, t, q⟩ Z z)
  rw [funext e]; simpa only [map_sum, map_smul] using congrFun k fun x => a x.1 x.2

def GaussianFoundations.Motives.SubspaceLimitRule.copy (Λ : SubspaceLimitRule 𝒰 L L') (c : Copy L' L'') (R : Submodule ℝ (L.Div × L''.Div))
    (h : ∀ {ι : Type} [Finite ι] {D : ι → L.Div} {D'' : ι → L''.Div}, (∀ i, (D i, D'' i) ∈ R) →
      ∃ D' : ι → L'.Div, (∀ i, (D i, D' i) ∈ Λ.divs) ∧ ∀ Z, c.dom Z → vol D'' (c Z) = vol D' Z) : SubspaceLimitRule 𝒰 L L'' where
  le_atTop := Λ.le_atTop
  To X Y := ∃ Z, Λ.To X Z ∧ c.dom Z ∧ c Z = Y
  to_top := ⟨_, Λ.to_top, by simp⟩
  to_inf := fun ⟨_, t, d, e⟩ ⟨_, t', d', e'⟩ => ⟨_, t.inf t', c.dom.inf d d', e ▸ e' ▸ c.emb.map_inf d d'⟩
  to_map := fun f _ _ ⟨_, t, d, e⟩ => ⟨_, t.map f, c.dom.map d, e ▸ c.emb.map_map f d⟩
  to_comap := fun f _ _ ⟨_, t, d, e⟩ => ⟨_, t.comap f, c.dom.comap d, e ▸ c.emb.map_comap f d⟩
  to_perm := fun g _ _ ⟨_, t, d, e⟩ => ⟨_, t.perm g, c.dom_perm g d, e ▸ c.map_perm g d⟩
  tendsto_rk := fun ⟨_, t, d, e⟩ => e ▸ c.emb.rk_eq d ▸ t.tendsto_rk
  complete k := by
    obtain ⟨Z, z⟩ := Λ.complete fun ε e => let ⟨_, _, ⟨_, t, _⟩, a⟩ := k ε e; ⟨_, _, t, a⟩
    refine ⟨_, Z, z, c.closed.of_dist fun ε e => ?_, rfl⟩
    obtain ⟨_, _, ⟨_, t, d, _⟩, a⟩ := k _ (half_pos e)
    exact ⟨_, d, by rw [dist_comm]; linarith [t.dist_le z a]⟩
  ht_le := fun ⟨_, t, d, e⟩ k => let ⟨b, l⟩ := Λ.ht_le t k; e ▸ ⟨(c.ht_le d b).1, (c.ht_le d b).2.trans l⟩
  divs := R
  tendsto_vol := fun ⟨Z, t, d, e⟩ k => let ⟨_, m, v⟩ := h k; e ▸ v Z d ▸ t.tendsto_vol m

private structure GaussianFoundations.Motives.SubspaceLimitRule.LimitCondition (L : Lin) [World L] where
  ι : Type
  [finite : Finite ι]
  X : ℕ → L.Sub ι
  Y : L.Sub ι
  V : L.Div

local instance fgx1524_1 : FoundationFieldType (@LimitCondition.finite) := @LimitCondition.finite

variable (𝒰) in
private def GaussianFoundations.Motives.SubspaceLimitRule.meets (r : LimitCondition L) : Set (SubspaceLimitRule 𝒰 L L) := {Λ | (IsTame 𝒰 r.X → ∃ Y, Λ.To r.X Y) ∧ Λ.To (fun _ => r.Y) r.Y ∧ (r.V, r.V) ∈ Λ.divs}

variable (𝒰 L) in
def GaussianFoundations.Motives.limiterFilter : Filter (SubspaceLimitRule 𝒰 L L) := countableGenerate (Set.range (meets 𝒰))

instance : CountableInterFilter (limiterFilter 𝒰 L) := inferInstanceAs (CountableInterFilter (countableGenerate _))

private theorem GaussianFoundations.Motives.SubspaceLimitRule.meets_mem (r : LimitCondition L) : ∀ᶠ Λ in limiterFilter 𝒰 L, Λ ∈ meets 𝒰 r := CountableGenerateSets.basic ⟨r, rfl⟩

theorem GaussianFoundations.Motives.neBot_limiterFilter [HasCopies L] (l : (𝒰 : Filter ℕ) ≤ atTop) : (limiterFilter 𝒰 L).NeBot := by
  refine forall_mem_nonempty_iff_neBot.1 fun t ht => ?_
  obtain ⟨S, sub, s, le⟩ := mem_countableGenerate_iff.1 ht
  have := s.to_subtype
  choose r hr using fun u : S => sub u.2
  obtain ⟨K, _, ⟨Λ⟩⟩ := HasLimits.out 𝒰 (fun _ => L) (fun _ => 1) l fun _ => one_pos
  obtain ⟨φ, k, e, const⟩ := Λ.toEquivariantLimit.exists_ext
  have := φ.neBot_copies k (Λ.toEquivariantLimit.hasSwaps_neutral fun _ => HasCopies.swaps)
  obtain ⟨c, v, h⟩ := ((eventually_vol_span φ (Set.countable_range fun u => (r u).V)).and (eventually_countable_forall.2 fun u =>
    (φ.eventually_dom (Λ.lim (r u).X)).and ((φ.eventually_dom (φ (r u).Y)).and (φ.eventually_fix (r u).Y)))).exists
  refine ⟨(ofLimit Λ φ e).copy c ((Submodule.span ℝ (Set.range fun u => (r u).V)).map (LinearMap.id.prod .id)) fun {ι _ D D'} m => ?_,
    le fun u hu => ?_⟩
  · choose U a b using m
    obtain rfl : U = D := funext fun i => (let hCongr1 := b i; congr(($hCongr1).1))
    obtain rfl : U = D' := funext fun i => (let hCongr1 := b i; congr(($hCongr1).2))
    exact ⟨fun i => φ.div (U i), fun _ => rfl, v ι U a⟩
  · exact (hr ⟨u, hu⟩).le ⟨fun t => ⟨_, _, Λ.to_lim (by simpa [Tame, IsTame] using t), (h _).1, rfl⟩, ⟨_, const _, (h _).2⟩,
      _, Submodule.subset_span ⟨_, rfl⟩, rfl⟩

instance [HasCopies L] : (limiterFilter (hyperfilter ℕ) L).NeBot := neBot_limiterFilter Nat.hyperfilter_le_atTop

theorem GaussianFoundations.Motives.SubspaceLimitRule.eventually_to {X : ℕ → L.Sub ι} (h : IsTame 𝒰 X) : ∀ᶠ Λ in limiterFilter 𝒰 L, Λ.To X (Λ.lim X) :=
  (meets_mem ⟨ι, X, ⊥, 0⟩).mono fun _ k => to_lim (k.1 h)

variable (𝒰) in
theorem GaussianFoundations.Motives.SubspaceLimitRule.eventually_const (X : L.Sub ι) : ∀ᶠ Λ in limiterFilter 𝒰 L, Λ.To (fun _ => X) X := (meets_mem ⟨ι, ⊥, X, 0⟩).mono fun _ k => k.2.1

variable (𝒰) in
theorem GaussianFoundations.Motives.SubspaceLimitRule.eventually_div (V : L.Div) : ∀ᶠ Λ in limiterFilter 𝒰 L, (V, V) ∈ Λ.divs := (meets_mem ⟨Unit, ⊥, ⊥, V⟩).mono fun _ k => k.2.2

variable {T : Type*} [TopologicalSpace T] [TopologicalSpace.SeparableSpace T]

theorem GaussianFoundations.Motives.SubspaceLimitRule.eventually_forall_to {X : T → ℕ → L.Sub ι} (h : ∀ t, IsTame 𝒰 (X t))
    (c : ∀ t, ∀ ε > 0, ∀ᶠ s in 𝓝 t, ∀ᶠ n in 𝒰, dist (X s n) (X t n) ≤ ε) : ∀ᶠ Λ in limiterFilter 𝒰 L, ∀ t, Λ.To (X t) (Λ.lim (X t)) := by
  obtain ⟨S, s, d⟩ := TopologicalSpace.exists_countable_dense T
  filter_upwards [(eventually_countable_ball s).2 fun t _ => eventually_to (h t)] with Λ k t
  exact to_lim (Λ.complete fun ε e => let ⟨u, m, a⟩ := d.inter_nhds_nonempty (c t ε e); ⟨_, _, k u m, a⟩)

variable (𝒰) in
theorem GaussianFoundations.Motives.SubspaceLimitRule.eventually_forall_const {X : T → L.Sub ι} (c : Continuous X) : ∀ᶠ Λ in limiterFilter 𝒰 L, ∀ t, Λ.To (fun _ => X t) (X t) := by
  obtain ⟨S, s, d⟩ := TopologicalSpace.exists_countable_dense T
  filter_upwards [(eventually_countable_ball s).2 fun t _ => eventually_const 𝒰 (X t)] with Λ k
  exact d.induction k ((Λ.closed_fixed ι).preimage c)

end
end
end
end

-- Motives/Limits/TameSequences.lean
section
noncomputable section
namespace GaussianFoundations.Motives.SubspaceLimitRule
open Filter Topology MeasureTheory Set GaussianFoundations.Flag
open scoped ENNReal
variable {𝒰 : Ultrafilter ℕ} {L L' : Lin} [World L] [World L'] {Λ : SubspaceLimitRule 𝒰 L L'} {ι : Type} [Finite ι]
  {y z : ℕ → Flag (L.Sub ι)} {v w : Flag (L'.Sub ι)}

theorem exists_step_near {y z : Flag (L.Sub ι)} {δ ε : ℝ} (p : 0 < δ) (h : dist y z < δ * ε) (a : ℝ) :
    ∃ u ∈ Icc a (a + δ), dist (y u) (z u) < ε := by
  by_contra! k
  have i := integrates_dist y z
  have l := (setIntegral_ge_of_const_le_real measurableSet_Icc (by simp) k i.1.integrableOn).trans
    (setIntegral_le_integral i.1 (.of_forall fun _ => dist_nonneg))
  simp [i.2, p.le] at l; linarith

variable (𝒰 y) in
theorem ae_near_step : ∀ᵐ t, ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in 𝒰, ∀ z s, dist z (y n) ≤ δ → |s - t| ≤ δ → dist (z s) (y n t) ≤ ε := by
  have ex t : ∃ r, Tendsto (fun n => rk (y n t)) 𝒰 (𝓝 r) := ((isCompact_Icc (a := 0) (b := (Nat.card ι : ℝ))).ultrafilter_le_nhds'
    (𝒰.map fun n => rk (y n t)) (Eventually.of_forall (f := 𝒰.1) fun _ => ⟨rk_nonneg _, rk_le_card _⟩)).imp fun _ h => h.2
  choose r h using ex
  have anti : Antitone r := fun s t l => le_of_tendsto_of_tendsto' (h t) (h s) fun n => rk_mono ((y n).antitone l)
  filter_upwards [anti.countable_not_continuousAt.ae_notMem volume] with t c ε e
  obtain ⟨δ, p, l⟩ := exists_sub_lt (not_not.1 c) (half_pos e)
  refine ⟨min (δ / 2) (δ * ε / 9), by positivity, (((h _).sub (h _)).eventually_le_const l).mono fun n l z s d a => ?_⟩
  have d : dist z (y n) < δ / 2 * (ε / 4) := (le_min_iff.1 d).2.trans_lt (by nlinarith)
  obtain ⟨a₁, a₂⟩ := abs_le.1 (le_min_iff.1 a).1
  obtain ⟨u, ⟨_, _⟩, du⟩ := exists_step_near (half_pos p) d (t - δ)
  obtain ⟨u', ⟨_, _⟩, du'⟩ := exists_step_near (half_pos p) d (t + δ / 2)
  have : exc (z s) (y n t) ≤ exc (z u) (y n t) := excess_mono₃ (z.antitone (by linarith)) le_rfl
  have : exc (y n t) (z s) ≤ exc (y n t) (z u') := excess_mono₃ le_rfl (z.antitone (by linarith))
  have : rk (y n u) ≤ rk (y n (t - δ)) := rk_mono ((y n).antitone (by linarith))
  have : rk (y n (t + δ)) ≤ rk (y n u') := rk_mono ((y n).antitone (by linarith))
  linarith [dist_eq_excess_add_excess (z s) (y n t), excess_triangle₄ (z u) (y n u) (y n t), excess_triangle₄ (y n t) (y n u') (z u'), excess_le_dist₂ (z u) (y n u),
    excess_le_dist₂ (y n u') (z u'), dist_comm (y n u') (z u'), excess_of_ge₂ ((y n).antitone (show u ≤ t by linarith)),
    excess_of_ge₂ ((y n).antitone (show t ≤ u' by linarith))]

theorem exists_tends_of_rat (U : UnifSq 𝒰 y) {θ : ℝ} (h : ∀ q : ℚ, ∃ Y, Λ.To (y · (q - θ)) Y) : ∃ w, Λ.Tends y w := by
  wlog e : θ = 0 generalizing y θ
  · obtain ⟨w, t⟩ := this (y := fun n => (y n).shift θ) (θ := 0) (unifSq_comp U _) (by simpa using h) rfl
    exact ⟨_, by simpa using t.shift (-θ)⟩
  simp only [e, sub_zero] at h
  choose Q h using h
  let Y (t : ℝ) := glb fun q : {q : ℚ // q ≤ t} => Q q
  have lim (q : ℚ) : Λ.To (y · q) (Y q) := by
    convert h q
    exact (glb_le (fun p : {p : ℚ // (p : ℝ) ≤ q} => Q p) ⟨q, le_rfl⟩).antisymm (le_glb fun p => (h q).le (h p) fun n => (y n).antitone p.2)
  obtain ⟨R, b⟩ := U 1 one_pos
  have pos (k : ℕ) : 0 ≤ k * tails Y k := mul_nonneg (by simp) (tails_nonneg ..)
  have tame : Flag.Tame Y := by
    refine ⟨fun s t l => le_glb fun q => glb_le (fun p : {p : ℚ // p ≤ t} => Q p) ⟨q, q.2.trans l⟩,
      summable_of_sum_range_le (c := 1 + rk (⊤ : L.Sub ι) * R) pos fun n => ?_⟩
    refine (le_add_of_nonneg_right (pos n)).trans ((Finset.sum_range_succ _ n).ge.trans ?_)
    refine le_of_tendsto (tendsto_finsetSum _ fun (k : ℕ) _ => ?_)
      (b.mono fun i b => (sum_tails_le (y i) n).trans (by linarith [norm_sq_le_sqTail (y i) R]))
    simpa [tails] using ((lim k).tendsto_rk.add ((lim (-k)).tendsto_rk.const_sub (Nat.card ι : ℝ))).const_mul (k : ℝ)
  exact ⟨_, .of_dense U (near_reg tame) (Rat.denseRange_cast.mono (range_subset_iff.2 lim))⟩

theorem exists_tends_of_near (U : UnifSq 𝒰 y) (h : ∀ ε > 0, ∃ z v, Λ.Tends z v ∧ ∀ᶠ n in 𝒰, dist (z n) (y n) ≤ ε) : ∃ w, Λ.Tends y w := by
  suffices ∀ᵐ t, ∃ Y, Λ.To (y · t) Y from let ⟨_, k⟩ := exists_shift this; exists_tends_of_rat U k
  refine (ae_near_step 𝒰 y).mono fun t k => Λ.complete fun ε e => ?_
  obtain ⟨δ, p, k⟩ := k ε e
  obtain ⟨z, v, l, d⟩ := h δ p
  obtain ⟨s, m, a⟩ := (Measure.dense_of_ae l.step).inter_nhds_nonempty (Metric.closedBall_mem_nhds t p)
  exact ⟨_, _, m, (k.and d).mono fun n h => h.1 _ s h.2 a⟩

def flag (Λ : SubspaceLimitRule 𝒰 L L') (y : ℕ → Flag (L.Sub ι)) : Flag (L'.Sub ι) := Classical.epsilon (Λ.Tends y)

theorem tends_flag (h : ∃ w, Λ.Tends y w) : Λ.Tends y (Λ.flag y) := Classical.epsilon_spec h
theorem Tends.flag_eq (h : Λ.Tends y w) : Λ.flag y = w := (tends_flag ⟨_, h⟩).unique h

theorem dist_le_d2 (y z : L.SubspaceFlag) : dist y z ≤ d2 y z := le_of_sq_le_sq (by simpa using dist_sq_le y z) (d2_nonneg ..)

theorem unifSq_of_near (h : ∀ ε > 0, ∃ z, UnifSq 𝒰 z ∧ ∀ᶠ n in 𝒰, d2 (z n) (y n) ≤ ε) : UnifSq 𝒰 y := fun ε e => by
  obtain ⟨z, U, d⟩ := h √(ε / 4) (by positivity)
  obtain ⟨R, r⟩ := U (ε / 4) (by positivity)
  refine ⟨2 * R, (d.and r).mono fun n ⟨d, r⟩ => ?_⟩
  rw [Real.le_sqrt (by simp) (by positivity)] at d
  suffices (y n).sqTail (2 * R) ≤ 2 * ((z n).sqTail R + d2 (z n) (y n) ^ 2) by linarith
  have i := ((memLp_fst (z n) (y n)).integrable_sq.sub' (integrable_const R)).pos_part
  have j := (memLp_sub (z n) (y n)).integrable_sq
  rw [sqTail, sqTail, ← integral_snd (z n) (y n) _, ← integral_fst (z n) (y n) _, d2_sq_eq_integral, ← integral_add i j, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => le_max_right ..) ((i.add j).const_mul _) (.of_forall fun p => max_le ?_ (by positivity))
  nlinarith [le_max_left (p.1 ^ 2 - R) 0, sq_nonneg (2 * p.1 - p.2)]

theorem Tends.of_near {y : ℕ → L.SubspaceFlag} {w} (h : ∀ ε > 0, ∃ z v, Λ.Tends z v ∧ (∀ᶠ n in 𝒰, d2 (z n) (y n) ≤ ε) ∧ d2 v w ≤ ε) : Λ.Tends y w := by
  obtain ⟨u, l⟩ := exists_tends_of_near (Λ := Λ) (unifSq_of_near fun ε e => let ⟨z, _, t, d, _⟩ := h ε e; ⟨z, t.unifSq, d⟩)
    fun ε e => let ⟨z, _, t, d, _⟩ := h ε e; ⟨z, _, t, d.mono fun _ => (dist_le_d2 ..).trans⟩
  convert l
  refine d2_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε e => ?_) (by simp))
  obtain ⟨z, v, t, a, b⟩ := h _ (half_pos e)
  linarith [le_of_tendsto (t.d2 l) a, d2_triangle w v u, d2_comm v w]

theorem Tends.congr_d2 {y z : ℕ → L.SubspaceFlag} {w} (h : Λ.Tends y w) (e : Tendsto (fun n => d2 (y n) (z n)) 𝒰 (𝓝 0)) : Λ.Tends z w :=
  of_near fun _ p => ⟨_, _, h, e.eventually_le_const p, by simpa using p.le⟩

variable (𝒰) in
structure IsTameFlag (y : ℕ → Flag (L.Sub ι)) : Prop where
  unifSq : UnifSq 𝒰 y
  near : ∀ ε > 0, ∃ C : ℝ, ∀ᶠ n in 𝒰, ∃ z, dist z (y n) ≤ ε ∧ z.height ≤ .ofReal C

theorem IsTameFlag.of_height_le (U : UnifSq 𝒰 y) {C : ℝ} (h : ∀ᶠ n in 𝒰, (y n).height ≤ .ofReal C) : IsTameFlag 𝒰 y :=
  ⟨U, fun _ e => ⟨C, h.mono fun n h => ⟨y n, by simpa using e.le, h⟩⟩⟩

theorem finiteHeight_of_eht_le {X : L.Sub ι} {C : ℝ} (p : 0 ≤ C) (h : extendedHeight X ≤ .ofReal C) : Bdl X ∧ ht X ≤ C := by
  unfold extendedHeight at h; split at h <;> simp_all

theorem IsTameFlag.step (h : IsTameFlag 𝒰 y) : ∀ᵐ t, IsTame 𝒰 (y · t) := (ae_near_step 𝒰 y).mono fun t k ε e => by
  obtain ⟨δ, p, k⟩ := k ε e
  obtain ⟨C, c⟩ := h.near δ p
  refine ⟨(|C| + 1) / δ, (k.and c).mono fun n ⟨k, z, d, c⟩ => ?_⟩
  obtain ⟨s, m, l⟩ : ∃ s ∈ Icc t (t + δ), extendedHeight (z s) ≤ .ofReal ((|C| + 1) / δ) := by
    by_contra! l
    have := ((setLIntegral_mono' measurableSet_Icc fun s m => (l s m).le).trans (setLIntegral_le_lintegral ..)).trans c
    rw [setLIntegral_const, Real.volume_Icc, add_sub_cancel_left, ← ENNReal.ofReal_mul' p.le, div_mul_cancel₀ _ p.ne', ENNReal.ofReal_le_ofReal_iff'] at this
    grind
  obtain ⟨b, l⟩ := finiteHeight_of_eht_le (by positivity) l
  exact ⟨_, b, k z s d (by grind), l⟩

theorem eventually_tends (h : IsTameFlag 𝒰 y) : ∀ᶠ Λ in limiterFilter 𝒰 L, Λ.Tends y (Λ.flag y) :=
  let ⟨_, k⟩ := exists_shift h.step
  (eventually_countable_forall.2 fun q => eventually_to (k q)).mono fun _ l => tends_flag (exists_tends_of_rat h.unifSq fun q => ⟨_, l q⟩)

theorem unifSq_const (y : Flag (L.Sub ι)) : UnifSq 𝒰 fun _ : ℕ => y := fun _ e =>
  (y.tendsto_sqTail.eventually_le_const e).exists.imp fun _ h => .of_forall fun _ => h

theorem tends_const {y : Flag (L.Sub ι)} (h : Dense {t | Λ.To (fun _ => y t) (w t)}) : Λ.Tends (fun _ => y) w :=
  .of_dense (unifSq_const y) (near_self w) h

variable (𝒰) in
theorem eventually_tends_const (y : Flag (L.Sub ι)) : ∀ᶠ Λ in limiterFilter 𝒰 L, Λ.Tends (fun _ => y) y :=
  (eventually_countable_forall.2 fun q : ℚ => eventually_const 𝒰 (y q)).mono fun _ h => tends_const (Rat.denseRange_cast.mono (range_subset_iff.2 h))

theorem eventually_forall_tends {T : Type*} [TopologicalSpace T] [TopologicalSpace.SeparableSpace T] {y : T → ℕ → Flag (L.Sub ι)}
    (h : ∀ t, IsTameFlag 𝒰 (y t)) (c : ∀ t, ∀ ε > 0, ∀ᶠ s in 𝓝 t, ∀ᶠ n in 𝒰, dist (y s n) (y t n) ≤ ε) :
    ∀ᶠ Λ in limiterFilter 𝒰 L, ∀ t, Λ.Tends (y t) (Λ.flag (y t)) := by
  obtain ⟨S, s, d⟩ := TopologicalSpace.exists_countable_dense T
  filter_upwards [(eventually_countable_ball s).2 fun t _ => eventually_tends (h t)] with Λ k t
  exact tends_flag (exists_tends_of_near (h t).unifSq fun ε e => let ⟨u, m, a⟩ := d.inter_nhds_nonempty (c t ε e); ⟨_, _, k u m, a⟩)

theorem Tends.height_le_of_tendsto (h : Λ.Tends y w) {a : ℕ → ℝ≥0∞} {C} (e : ∀ᶠ n in 𝒰, (y n).height ≤ a n) (l : Tendsto a 𝒰 (𝓝 C)) :
    w.height ≤ C := by
  let cell (k : ℕ) (t : ℝ) : ℤ := ⌊t * (k + 1)⌋
  have mc k : Measurable (cell k) := by fun_prop
  let f k j n := ⨅ s ∈ cell k ⁻¹' {j}, extendedHeight (y n s)
  have ex k j : ∃ g, Tendsto (f k j) 𝒰 (𝓝 g) := ⟨_, (𝒰.map (f k j)).le_nhds_lim⟩
  choose g hg using ex
  have int k : ∫⁻ t, g k (cell k t) ≤ C := by
    have sum (u : ℤ → ℝ≥0∞) : ∫⁻ t, u (cell k t) = ∑' j, u j * volume (cell k ⁻¹' {j}) := by
      rw [← lintegral_map .of_discrete (mc k), lintegral_countable']; simp [Measure.map_apply (mc k)]
    have fin j : volume (cell k ⁻¹' {j}) ≠ ∞ := by
      change volume ((· * (k + 1 : ℝ)) ⁻¹' (Int.floor ⁻¹' {j})) ≠ ∞
      rw [Real.volume_preimage_mul_right (by positivity)]; simp [Int.preimage_floor_singleton]
    rw [sum, ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => le_of_tendsto_of_tendsto (tendsto_finsetSum s fun j _ => ENNReal.Tendsto.mul_const (hg k j) (.inr (fin j))) l ?_
    refine e.mono fun n e => (ENNReal.sum_le_tsum s).trans ((sum (f k · n)).ge.trans (le_trans ?_ e))
    exact lintegral_mono fun t => iInf₂_le t (show t ∈ cell k ⁻¹' {cell k t} from rfl)
  refine (lintegral_mono_ae ?_).trans ((lintegral_liminf_le (u := atTop) fun k => (Measurable.of_discrete (f := g k)).comp (mc k)).trans
    (liminf_le_of_frequently_le' (.of_forall int)))
  filter_upwards [h.step, ae_near_step 𝒰 y] with t lim near
  refine le_of_forall_gt_imp_ge_of_dense fun B lt => ?_
  induction B with
  | top => exact le_top
  | coe B =>
  suffices Bdl (w t) ∧ ht (w t) ≤ B by simp [extendedHeight, this]
  refine Λ.ht_le lim fun ε p => ?_
  obtain ⟨δ, d, near⟩ := near ε p
  obtain ⟨k, lt, small⟩ := ((frequently_lt_of_liminf_lt (h := lt)).and_eventually (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const d)).exists
  filter_upwards [near, (hg _ _).eventually_lt_const lt] with n near lt
  simp only [f, iInf_lt_iff] at lt
  obtain ⟨s, m, lt⟩ := lt
  obtain ⟨b, le⟩ := finiteHeight_of_eht_le (X := y n s) B.coe_nonneg (by simpa using lt.le)
  refine ⟨_, b, near _ s (by simpa using d.le) (le_trans ?_ small), by linarith⟩
  have := (Int.abs_sub_lt_one_of_floor_eq_floor m).le
  rwa [← sub_mul, abs_mul, abs_of_pos (a := (k + 1 : ℝ)) (by positivity), ← le_div_iff₀ (by positivity)] at this

theorem Tends.height_le (h : Λ.Tends y w) {C} (e : ∀ᶠ n in 𝒰, (y n).height ≤ C) : w.height ≤ C := h.height_le_of_tendsto e tendsto_const_nhds

theorem Tends.lintegral_joint_le (h : Λ.Tends y v) (h' : Λ.Tends z w) {f : ℝ × ℝ → ℝ} (c : Continuous f) {C}
    (e : ∀ᶠ n in 𝒰, ∫⁻ p, .ofReal (f p) ∂joint (y n) (z n) ≤ C) : ∫⁻ p, .ofReal (f p) ∂joint v w ≤ C := by
  let g (k : ℕ) p := max (min (f p) k) 0
  have bd k p : |g k p| ≤ k := by have : (0 : ℝ) ≤ k := k.cast_nonneg; grind
  have eq (k : ℕ) (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] : .ofReal (∫ p, g k p ∂μ) = ∫⁻ p, min (.ofReal (f p)) k ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal (.of_bound (by fun_prop) _ (.of_forall (bd k))) (.of_forall fun _ => le_max_right ..)]; simp [g]
  have le (k : ℕ) : ∫⁻ p, min (.ofReal (f p)) k ∂joint v w ≤ C := by
    rw [← eq]
    refine le_of_tendsto (ENNReal.tendsto_ofReal (h.integral_joint h' (f := g k) (by fun_prop) k fun p => ?_)) (e.mono fun n e => ?_)
    · exact (bd k p).trans (le_mul_of_one_le_right (by simp) (by nlinarith [sq_nonneg p.1, sq_nonneg p.2]))
    · exact (eq ..).trans_le ((lintegral_mono fun _ => min_le_left ..).trans e)
  refine le_of_eq_of_le ?_ (iSup_le le)
  rw [← lintegral_iSup (fun _ => by fun_prop) fun _ _ l _ => by dsimp only; gcongr]
  simp [← inf_iSup_eq, ENNReal.iSup_natCast]

theorem Tends.cost_meanDeviation_le_of_tends (h : Λ.Tends y v) (h' : Λ.Tends z w) {φ : ℝ → ℝ} (c : Continuous φ) {C} (e : ∀ᶠ n in 𝒰, cost φ (y n) (z n) ≤ C) :
    cost φ v w ≤ C := h.lintegral_joint_le h' (by fun_prop) e

theorem Tends.lintegral_le (h : Λ.Tends y v) {φ : ℝ → ℝ} (c : Continuous φ) {C} (e : ∀ᶠ n in 𝒰, ∫⁻ x, .ofReal (φ x) ∂(y n).law ≤ C) :
    ∫⁻ x, .ofReal (φ x) ∂v.law ≤ C := by
  have k {L : Lin} [World L] (y : Flag (L.Sub ι)) : ∫⁻ x, .ofReal (φ x) ∂y.law = ∫⁻ p, .ofReal (φ p.1) ∂joint y y := by
    rw [← joint_fst y y, lintegral_map (by fun_prop) measurable_fst]
  simp only [k] at e ⊢; exact h.lintegral_joint_le h (by fun_prop) e

end GaussianFoundations.Motives.SubspaceLimitRule
end
end

-- SlidingFunctions/EllipticCurves/GoodReduction.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open NumberField IsDedekindDomain HeightOneSpectrum WeierstrassCurve Polynomial IsLocalRing Filter EllipticCurves
open Motives.Series (count card_point count_map count_smul)

theorem local_model {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {E : WeierstrassCurve K} {V : WeierstrassCurve R} {c : VariableChange K} (v : V.map (algebraMap R K) = c • E) (unit : IsUnit V.Δ) :
    (E.minimal R).HasGoodReduction R ∧ count ((E.minimal R).reduction R) = count (V.map (residue R)) := by
  have i : WeierstrassCurve.IsIntegral R (c • E) := ⟨V, v.symm⟩
  obtain ⟨k, hk⟩ : ∃ k : VariableChange K, k • c • E = E.minimal R := ⟨(E.exists_isMinimal R).choose * c⁻¹, by rw [mul_smul, inv_smul_smul]; rfl⟩
  have ker := IsDiscreteValuationRing.mker_valuation_eq_isUnitSubmonoid (A := R) (K := K)
  have one : valuation K (IsDiscreteValuationRing.maximalIdeal R) (c • E).Δ = 1 := ker.ge ⟨V.Δ, unit, by rw [← v, map_Δ V]⟩
  have one' : valuation K (IsDiscreteValuationRing.maximalIdeal R) (E.minimal R).Δ = 1 := by
    have b : k⁻¹ • E.minimal R = c • E := by rw [← hk, inv_smul_smul]
    have mx := (IsMinimal.val_Δ_maximal (R := R) (W := E.minimal R)).2 (j := k⁻¹) (by simpa only [b] using i)
    have l := (valuation_Δ_aux R (E.minimal R)).2
    simp only [b, one_smul, ← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral, one] at mx l
    exact l.antisymm (mx l)
  have vu : valuation K (IsDiscreteValuationRing.maximalIdeal R) (k.u : K) = 1 := by
    rw [← hk, variableChange_Δ, map_mul, one, mul_one, map_pow, Units.val_inv_eq_inv_val, map_inv₀] at one'
    simpa using (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).1 one'
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := ker.le vu
  obtain ⟨r, hr⟩ := variableChange_integral_of_u_integral (R := R) hk (u := u) hu
  have model : integralModel R (E.minimal R) = r • V := map_injective (IsFractionRing.injective R K) <| by
    dsimp only
    rw [← map_variableChange, v]
    exact (baseChange_integralModel_eq R _).trans (hk.symm.trans (by rw [← hr]; rfl))
  exact ⟨⟨one'⟩, by rw [reduction, model, ← map_variableChange, count_smul]⟩

theorem count_equiv {A B : Type*} [CommRing A] [CommRing B] (W : WeierstrassCurve A) (e : A ≃+* B) : count (W.map e.toRingHom) = count W :=
  (Nat.card_congr <| (e.toEquiv.prodCongr e.toEquiv).subtypeEquiv fun q => (W.toAffine.map_equation (f := e.toRingHom) e.injective q.1 q.2).symm).symm

variable {K : Type*} [Field K] [NumberField K] {E : WeierstrassCurve K} {𝔭 : HeightOneSpectrum (𝓞 K)} {W : WeierstrassCurve (𝓞 K)}

theorem isUnit_iff {x : 𝓞 K} : IsUnit (algebraMap _ (𝔭.adicCompletionIntegers K) x) ↔ x ∉ 𝔭.asIdeal := by
  rw [adicCompletionIntegers.isUnit_iff_valued_eq_one, algebraMap_adicCompletionIntegers_apply, valuedAdicCompletion_eq_valuation',
    valuation_eq_one_iff_notMem]

theorem isOpen_units : IsOpen {x : 𝔭.adicCompletion K | Valued.v x = 1} :=
  isOpen_iff_mem_nhds.2 fun x (h : _ = _) => by simpa only [h] using Valued.locally_const (x := x) (by simp [h])

variable (𝔭) in
theorem exists_residue : ∃ e : 𝓞 K ⧸ 𝔭.asIdeal ≃+* ResidueField (𝔭.adicCompletionIntegers K),
    e.toRingHom.comp (Ideal.Quotient.mk _) = (residue _).comp (algebraMap _ _) := by
  let f := (residue (𝔭.adicCompletionIntegers K)).comp (algebraMap (𝓞 K) _)
  have ker (x) : f x = 0 ↔ x ∈ 𝔭.asIdeal := not_iff_not.1 ((residue_ne_zero_iff_isUnit _).trans isUnit_iff)
  refine ⟨.ofBijective (Ideal.Quotient.lift _ f fun x => (ker x).2) ⟨RingHom.lift_injective_of_ker_le_ideal _ _ fun x => (ker x).1, fun y => ?_⟩, rfl⟩
  obtain ⟨y, rfl⟩ := residue_surjective y
  have o : IsOpen {x : 𝔭.adicCompletion K | Valued.v x < 1} := by simpa using Valued.isOpen_ball (𝔭.adicCompletion K) 1
  obtain ⟨x, hx : Valued.v ((x : 𝔭.adicCompletion K) - y) < 1⟩ := (𝔭.denseRange_algebraMap K).exists_mem_open
    (o.preimage (continuous_sub_right y.1)) ⟨y, by simp⟩
  obtain ⟨a, ha⟩ := 𝔭.exists_valuation_sub_lt_of_integer (x := x) (by simpa using Valued.v.map_add_le hx.le y.2) 1
  refine ⟨Ideal.Quotient.mk _ a, Ideal.Quotient.eq.2 fun u => (adicCompletionIntegers.isUnit_iff_valued_eq_one.1 u).not_lt ?_⟩
  rw [← valuedAdicCompletion_eq_valuation'] at ha
  refine lt_of_eq_of_lt (congrArg _ ?_) (Valued.v.map_add_lt ha hx)
  change algebraMap K (𝔭.adicCompletion K) a - y = algebraMap K _ (a - x) + (algebraMap K _ x - y)
  rw [map_sub, sub_add_sub_cancel]

variable (𝔭) in
theorem card_residue : Nat.card (ResidueField (𝔭.adicCompletionIntegers K)) = 𝔭.asIdeal.absNorm :=
  (Nat.card_congr (exists_residue 𝔭).choose.toEquiv).symm.trans (Ideal.absNorm_eq_natCard _).symm

variable (𝔭) in
theorem one_lt_norm : 1 < 𝔭.asIdeal.absNorm := NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭

theorem finite_norm_le (x : ℕ) : {𝔭 : HeightOneSpectrum (𝓞 K) | 𝔭.asIdeal.absNorm ≤ x}.Finite :=
  (Ideal.finite_setOfPred_absNorm_le x).preimage (f := asIdeal) fun _ _ _ _ => HeightOneSpectrum.ext

local instance instFiniteResidueFieldSubtypeAdicCompletionRingOfIntegersMemValuationSubringAdicCompletionIntegers : Finite (ResidueField (𝔭.adicCompletionIntegers K)) := Nat.finite_of_card_ne_zero (card_residue 𝔭 ▸ (one_lt_norm 𝔭).ne_bot)

theorem of_model (h : IsModel E 𝔭 W) : IsGood E 𝔭 ∧ trace E 𝔭 = 𝔭.asIdeal.absNorm - count (W.map (Ideal.Quotient.mk 𝔭.asIdeal)) := by
  obtain ⟨d, c, h⟩ := h
  obtain ⟨g, n⟩ := local_model (V := W.map (algebraMap _ (𝔭.adicCompletionIntegers K))) (E := E⁄(𝔭.adicCompletion K)) (c := c.map (algebraMap _ _))
    (by rw [WeierstrassCurve.baseChange, map_variableChange, ← h]; rfl) (by rwa [map_Δ, isUnit_iff])
  obtain ⟨e, he⟩ := exists_residue 𝔭
  refine ⟨g, ?_⟩
  rw [trace, card_point _ ((hasGoodReduction_iff_isElliptic_reduction _).1 g).isUnit.ne_zero, n, ← count_equiv _ e, WeierstrassCurve.map_map,
    WeierstrassCurve.map_map, he]
  simp

theorem exists_scale (d : 𝓞 K) (d0 : d ≠ 0) (h : ∀ i, ∃ n : 𝓞 K, ![E.a₁, E.a₂, E.a₃, E.a₄, E.a₆] i * d = n) :
    ∃ W : WeierstrassCurve (𝓞 K), (W.Δ : K) = d ^ 12 * E.Δ ∧ ∃ c : VariableChange K, W⁄K = c • E := by
  choose a ha using h
  let W : WeierstrassCurve (𝓞 K) := ⟨a 0, d * a 1, d ^ 2 * a 2, d ^ 3 * a 3, d ^ 5 * a 4⟩
  let c : VariableChange K := ⟨(Units.mk0 (d : K) (by simpa))⁻¹, 0, 0, 0⟩
  have e : W⁄K = c • E := by ext <;> simp [W, c, WeierstrassCurve.baseChange, variableChange_def, ← ha] <;> ring
  exact ⟨W, by simpa [WeierstrassCurve.baseChange, c, variableChange_Δ] using congrArg Δ e, c, e⟩

theorem exists_near {K L : Type*} [Field K] [Field L] [TopologicalSpace L] [IsTopologicalRing L] {j : K →+* L} (dense : DenseRange j) {O U : Set L}
    (o : IsOpen O) (u : IsOpen U) (u0 : 0 ∉ U) {E : WeierstrassCurve K} {V} {c : VariableChange L} (e : c • E.map j = V)
    (hO : ∀ i, ![V.a₁, V.a₂, V.a₃, V.a₄, V.a₆] i ∈ O) (hU : V.Δ ∈ U) :
    ∃ c : VariableChange K, (∀ i, j (![(c • E).a₁, (c • E).a₂, (c • E).a₃, (c • E).a₄, (c • E).a₆] i) ∈ O) ∧ j (c • E).Δ ∈ U := by
  let F (p : Fin 4 → L) := let V := VariableChange.mk 1 (p 1) (p 2) (p 3) • E.map j
    ![p 0 * V.a₁, p 0 ^ 2 * V.a₂, p 0 ^ 3 * V.a₃, p 0 ^ 4 * V.a₄, p 0 ^ 6 * V.a₆]
  have hF (c : VariableChange L) {V} (e : c • E.map j = V) : F ![c.u⁻¹, c.r, c.s, c.t] = ![V.a₁, V.a₂, V.a₃, V.a₄, V.a₆] := by
    simp [F, ← e, variableChange_def]
  have cF : Continuous F := by simp only [F, variableChange_def]; fun_prop
  obtain ⟨p, hi, hd : j (p 0) ^ 12 * j E.Δ ∈ U⟩ := (DenseRange.piMap fun _ : Fin 4 => dense).exists_mem_open
    (((isOpen_set_pi Set.finite_univ fun _ _ => o).preimage cF).inter (u.preimage (f := fun p => p 0 ^ 12 * j E.Δ) (by fun_prop)))
    ⟨![c.u⁻¹, c.r, c.s, c.t], fun i _ => hF c e ▸ hO i, by simpa [← e, variableChange_Δ] using hU⟩
  let c : VariableChange K := ⟨(Units.mk0 (p 0) fun e => by simp [e, u0] at hd)⁻¹, p 1, p 2, p 3⟩
  refine ⟨c, fun i => ?_, by simpa [c, variableChange_Δ] using hd⟩
  have e := hF (c.map j) (map_variableChange ..)
  rw [show ![_, _, _, _] = Pi.map (fun _ => j) p by ext1 i; fin_cases i <;> simp [c]] at e
  have := hi i trivial
  rw [e] at this
  fin_cases i <;> exact this

theorem exists_model (g : IsGood E 𝔭) : ∃ W, IsModel E 𝔭 W := by
  have u := ((hasGoodReduction_iff_isElliptic_reduction _).1 g).isUnit.ne_zero
  rw [reduction, map_Δ, residue_ne_zero_iff_isUnit, adicCompletionIntegers.isUnit_iff_valued_eq_one] at u
  obtain ⟨c, hi, hd⟩ := exists_near (𝔭.denseRange_algebraMap K) (Valued.isOpen_valuationSubring _) isOpen_units (by simp) (E := E)
    (baseChange_integralModel_eq (𝔭.adicCompletionIntegers K) (minimalAt E 𝔭)).symm (fun i => by fin_cases i <;> exact Subtype.prop _)
    (by rw [WeierstrassCurve.baseChange, map_Δ]; exact u)
  have val (x : K) : Valued.v (algebraMap K (𝔭.adicCompletion K) x) = 𝔭.valuation K x := valuedAdicCompletion_eq_valuation' ..
  have int (i) := (val _).ge.trans (hi i)
  replace hd := (val _).symm.trans hd
  choose n d h using fun i => 𝔭.exists_primeCompl_mul_eq_of_integer _ (int i)
  obtain ⟨W, Δ, c', e⟩ := exists_scale (E := c • E) (∏ i, d i).1 (fun e => (∏ i, d i).2 (e ▸ zero_mem _)) fun i => by
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    exact ⟨n i * m, by rw [hm]; push_cast; rw [← mul_assoc, h]⟩
  refine ⟨W, (𝔭.valuation_eq_one_iff_notMem (K := K)).1 ?_, c' * c, by rw [e, mul_smul]⟩
  rw [show algebraMap _ K W.Δ = _ from Δ, map_mul, map_pow, 𝔭.valuation_eq_one_iff_notMem.2 (∏ i, d i).2, hd]
  simp

variable (E) in
theorem eventually_good [E.IsElliptic] : ∀ᶠ 𝔭 in cofinite, IsGood E 𝔭 := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) ![E.a₁, E.a₂, E.a₃, E.a₄, E.a₆]
  obtain ⟨W, Δ, h⟩ := exists_scale (E := E) d (by simp) fun i => (hd i).imp fun n e => by rw [mul_comm]; exact e.symm
  have : W.Δ ≠ 0 := fun e => by simp [e, E.isUnit_Δ.ne_zero] at Δ
  filter_upwards [(Ideal.finite_factors (I := .span {W.Δ}) (by simpa)).eventually_cofinite_notMem] with 𝔭 n
  exact (of_model ⟨fun m => n (Ideal.dvd_span_singleton.2 m), h⟩).1

theorem trace_sq_le (g : IsGood E 𝔭) : trace E 𝔭 ^ 2 ≤ 4 * 𝔭.asIdeal.absNorm := by
  have := (hasGoodReduction_iff_isElliptic_reduction _).1 g
  rw [trace, ← card_residue]
  exact hasse _

theorem factor_good (g : IsGood E 𝔭) : factor E 𝔭 = 1 - C (trace E 𝔭) * X + C (𝔭.asIdeal.absNorm : ℤ) * X ^ 2 := by
  rw [trace, ← card_residue]
  exact ite_eq_left g

theorem factor_bad (g : ¬IsGood E 𝔭) : ∃ a : ℤ, |a| ≤ 1 ∧ factor E 𝔭 = 1 - C a * X := by
  rw [show factor E 𝔭 = _ from ite_eq_right g]
  split_ifs
  exacts [⟨1, by simp⟩, ⟨-1, by simp⟩, ⟨0, by simp⟩]

variable {L : Type*} [Field L] [NumberField L] (e : K ≃+* L)

theorem model_map (h : IsModel E 𝔭 W) {𝔮 : HeightOneSpectrum (𝓞 L)} (m : ∀ x, RingOfIntegers.mapRingEquiv e x ∈ 𝔮.asIdeal ↔ x ∈ 𝔭.asIdeal) :
    IsModel (E.map e.toRingHom) 𝔮 (W.map (RingOfIntegers.mapRingEquiv e).toRingHom) :=
  let ⟨d, c, h⟩ := h
  ⟨by simpa [m] using d, c.map e.toRingHom, by rw [map_variableChange, ← h]; rfl⟩

variable (E) in
theorem exists_transport : ∃ t : HeightOneSpectrum (𝓞 K) ≃ HeightOneSpectrum (𝓞 L), ∀ 𝔭, (t 𝔭).asIdeal.absNorm = 𝔭.asIdeal.absNorm ∧
    (∀ p : ℕ, (p : 𝓞 L) ∈ (t 𝔭).asIdeal ↔ (p : 𝓞 K) ∈ 𝔭.asIdeal) ∧
    (IsGood (E.map e.toRingHom) (t 𝔭) ↔ IsGood E 𝔭) ∧ (IsGood E 𝔭 → trace (E.map e.toRingHom) (t 𝔭) = trace E 𝔭) := by
  let o := RingOfIntegers.mapRingEquiv e
  refine ⟨equivOfRingEquiv o, fun 𝔭 => ?_⟩
  have m (x) : o x ∈ (equivOfRingEquiv o 𝔭).asIdeal ↔ x ∈ 𝔭.asIdeal := iff_of_eq (congrArg (· ∈ 𝔭.asIdeal) (o.symm_apply_apply x))
  let q := Ideal.quotientEquiv 𝔭.asIdeal (equivOfRingEquiv o 𝔭).asIdeal o (Ideal.map_comap_of_equiv _).symm
  have n : (equivOfRingEquiv o 𝔭).asIdeal.absNorm = 𝔭.asIdeal.absNorm := by
    rw [Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard]
    exact (Nat.card_congr q.toEquiv).symm
  refine ⟨n, fun p => by rw [← m, map_natCast], ⟨fun g => ?_, fun g => ?_⟩, fun g => ?_⟩ <;> obtain ⟨W, h⟩ := exists_model g
  · simpa [WeierstrassCurve.map_map] using (of_model (model_map e.symm h (𝔮 := 𝔭) fun _ => .rfl)).1
  · exact (of_model (model_map e h m)).1
  · rw [(of_model (model_map e h m)).2, (of_model h).2, n, ← count_equiv _ q]; rfl

end GaussianFoundations.SlidingFunctions.Elliptic
end
end

-- SlidingFunctions/EllipticCurves/TateModule.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open NumberField IsDedekindDomain WeierstrassCurve Affine Polynomial Filter Matrix EllipticCurves Motives.Example
open Motives.Series (count card_point)

theorem exists_frob {F κ : Type} [Field F] [Finite F] [Field κ] [DecidableEq κ] [IsAlgClosed κ] (g : F →+* κ) (V : WeierstrassCurve F) [V.IsElliptic]
    {W : Affine κ} (e : V.map g = W) : ∃ π : Module.End ℤ W.Point, HasDeg π (Nat.card F) ∧ HasDeg (π - 1) (count V + 1) ∧
    ∀ x y h, ∃ h', π (.some x y h) = .some (x ^ Nat.card F) (y ^ Nat.card F) h' := by
  let _ := g.toAlgebra
  have := Fintype.ofFinite F
  obtain rfl : V.toAffine⁄κ = W := e
  have : (V.toAffine⁄κ).IsElliptic := inferInstanceAs (V.map _).IsElliptic
  rw [Nat.card_eq_fintype_card]
  exact ⟨frob κ V.toAffine F, hasDeg_frob _ F, (degree_frob_sub _ F).congr rfl (congrArg Nat.cast (card_point V V.isUnit_Δ.ne_zero)),
    fun _ _ => frob_some _ F⟩

theorem exists_prime_mem {K : Type*} [Field K] [NumberField K] (𝔭 : HeightOneSpectrum (𝓞 K)) : ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ 𝔭.asIdeal :=
  have : Finite (𝓞 K ⧸ 𝔭.asIdeal) := Nat.finite_of_card_ne_zero (by rw [← Ideal.absNorm_eq_natCard]; exact (one_lt_norm 𝔭).ne_bot)
  ⟨ringChar (𝓞 K ⧸ 𝔭.asIdeal), CharP.prime_ringChar _, Ideal.Quotient.eq_zero_iff_mem.1 (by simp)⟩

variable {k : IntermediateField ℚ Qbar} [NumberField k] (E : WeierstrassCurve k) {𝔭 : HeightOneSpectrum (𝓞 k)} {ℓ : ℕ}

section
variable [DecidableEq Qbar]

def act (σ : k.fixingSubgroup) : (E.toAffine⁄Qbar).Point →+ (E.toAffine⁄Qbar).Point := Point.map (k.fixingSubgroupEquiv σ).toAlgHom

theorem exists_reduction (g : IsGood E 𝔭) (hℓ : (ℓ : 𝓞 k) ∉ 𝔭.asIdeal) (𝔓 : Ideal (𝓞 Qbar)) [𝔓.IsPrime] [𝔓.LiesOver 𝔭.asIdeal] :
    ∃ (κ : Type) (_ : Field κ) (_ : DecidableEq κ) (_ : IsAlgClosed κ) (V : Affine κ) (_ : V.IsElliptic) (π : Module.End ℤ V.Point)
    (r : (E.toAffine⁄Qbar).Point →+ V.Point), HasDeg π (normOf 𝔭) ∧ HasDeg (π - 1) (normOf 𝔭 - trace E 𝔭 + 1) ∧
    (∀ P, ℓ • P = 0 → r P = 0 → P = 0) ∧ ∀ σ P, (r P = 0 → P = 0) →
      ((∀ x, σ.1 • x - x ∈ 𝔓) → r (act E σ P) = r P) ∧ ((∀ x, σ.1 • x - x ^ normOf 𝔭 ∈ 𝔓) → r (act E σ P) = π (r P)) := by
  obtain ⟨W, m⟩ := exists_model g
  have tr := (of_model m).2
  obtain ⟨d, c, hc⟩ := m
  obtain ⟨p, hp, mp⟩ := exists_prime_mem 𝔭
  have lies := 𝔓.mem_of_liesOver 𝔭.asIdeal
  obtain ⟨R, κ, _, _, _, i, f, j, H, hi, hf, equi⟩ := exists_place 𝔓 hp (by simpa using (lies _).1 mp)
  let _ := Classical.decEq κ
  let J := j.comp (algebraMap (𝓞 k) _)
  have ker (x) : f (J x) = 0 ↔ x ∈ 𝔭.asIdeal := (hf _).trans (lies x).symm
  let V : Affine κ := (W.map J).map f
  let W' : Affine Qbar := (W.map J).map i
  have : V.IsElliptic := ⟨by simpa [V, ker] using d⟩
  have : W'.IsElliptic := ⟨Ne.isUnit fun e => d ((ker _).1 (by
    rw [map_Δ, map_Δ, map_eq_zero_iff i H.injective] at e; rw [e, map_zero]))⟩
  obtain ⟨π, d₁, d₂, hπ⟩ := by
    let _ := Ideal.Quotient.field 𝔭.asIdeal
    have : Finite (𝓞 k ⧸ 𝔭.asIdeal) := Nat.finite_of_card_ne_zero (by rw [← Ideal.absNorm_eq_natCard]; exact (one_lt_norm 𝔭).ne_bot)
    have : (W.map (Ideal.Quotient.mk 𝔭.asIdeal)).IsElliptic := ⟨Ne.isUnit (by rwa [map_Δ, Ne, Ideal.Quotient.eq_zero_iff_mem])⟩
    exact exists_frob (Ideal.Quotient.lift 𝔭.asIdeal (f.comp J) fun x => (ker x).2) (W.map (Ideal.Quotient.mk _)) (W := V) rfl
  rw [← Ideal.absNorm_eq_natCard] at d₁ hπ
  obtain ⟨r, hr⟩ := H.exists_hom (W.map J) (E := W') (E' := V) rfl rfl
  obtain ⟨φ, hφ⟩ := exists_change (W := W') (W' := E.toAffine⁄Qbar) (c⁻¹.map (algebraMap k _)) <| by
    rw [show W' = (c • E).map (algebraMap k _) by rw [← hc]; ext <;> exact hi _, map_variableChange, inv_smul_smul]; rfl
  generalize c⁻¹ = c at hφ
  refine ⟨κ, _, _, ‹_›, V, ‹_›, π, r.comp φ, d₁, d₂.congr rfl (by rw [tr, normOf]; ring), ?_, ?_⟩
  · rintro (_ | ⟨x, y, h⟩) t (e : r _ = 0)
    · rfl
    obtain ⟨x', y', h', e'⟩ : ∃ x' y' h', φ (.some x y h) = .some x' y' h' := ⟨_, _, hφ x y h⟩
    have int := torsion_integral H (W.map J) (E := W') rfl (h := h') (n := ℓ) (by simpa using (ker ℓ).not.2 hℓ) (by rw [← e', ← map_nsmul, t, map_zero])
    have := hr (φ (.some x y h))
    rw [e, e'] at this
    cases this
    contradiction
  rintro σ (_ | ⟨x, y, h⟩) e
  · simp [← Point.zero_def]
  suffices ∀ (n : ℕ) (τ : Module.End ℤ V.Point), (∀ x y h, ∃ h', τ (.some x y h) = .some (x ^ n) (y ^ n) h') → (∀ x, σ.1 • x - x ^ n ∈ 𝔓) →
      r (φ (act E σ (.some x y h))) = τ (r (φ (.some x y h))) from ⟨fun h => this 1 1 (fun x y h => by simpa) (by simpa), this _ π hπ⟩
  intro n τ hτ hσ
  obtain ⟨x', y', h₁, h₂, e₁, e₂⟩ : ∃ x' y' h₁ h₂, φ (.some x y h) = .some x' y' h₁ ∧ φ (act E σ (.some x y h)) = .some (σ.1 x') (σ.1 y') h₂ := by
    obtain ⟨h', e⟩ : ∃ h', act E σ (.some x y h) = .some (σ.1 x) (σ.1 y) h' := ⟨_, rfl⟩
    obtain ⟨h₁, e₁⟩ := hφ _ _ h
    have fix (a : k) : σ.1 a = a := σ.2 a
    refine ⟨_, _, h₁, ?_⟩
    simpa [e, e₁, fix] using hφ _ _ h'
  have red := hr (.some x' y' h₁)
  rw [AddMonoidHom.comp_apply, e₁] at e
  rw [e₁, e₂]
  generalize r (.some x' y' h₁) = A at red e
  rcases red with _ | _ | ⟨x, y, h, h'⟩
  · cases e rfl
  obtain ⟨a, ia, fa⟩ := equi σ n hσ x
  obtain ⟨b, ib, fb⟩ := equi σ n hσ y
  obtain ⟨_, e⟩ := hτ _ _ h'
  rw [e]
  exact H.unique (hr _) (.of_eq a b ia ib fa fb) rfl

variable [E.IsElliptic] (ℓ) [hℓ : Fact ℓ.Prime]

theorem exists_tate : ∃ (e : (Fin 2 → ℤ_[ℓ]) ≃+ Motives.tateModule ℓ (E.toAffine⁄Qbar).Point)
    (ρ : k.fixingSubgroup →ₜ* Matrix (Fin 2) (Fin 2) ℤ_[ℓ]), (∀ σ v n, act E σ ((e v).1 n) = (e (ρ σ *ᵥ v)).1 n) ∧
    ∀ 𝔭 σ, IsGood E 𝔭 → (ℓ : 𝓞 k) ∉ 𝔭.asIdeal →
      (InInertiaAt 𝔭 σ → ρ σ = 1) ∧ (IsFrobAt 𝔭 σ → (ρ σ).trace = trace E 𝔭 ∧ (ρ σ).det = (normOf 𝔭 : ℤ)) := by
  have : (E.toAffine⁄Qbar).IsElliptic := inferInstanceAs (E.map _).IsElliptic
  obtain ⟨div, card⟩ := torsion (E.toAffine⁄Qbar) hℓ.out.pos
  obtain ⟨F⟩ := exists_frame div card
  obtain ⟨ρ, hρ⟩ := F.exists_rep (act E) (by rintro (_ | _) <;> rfl) (by rintro _ _ (_ | _) <;> rfl) <| by
    rintro (_ | ⟨x, y, h⟩) σ
    · exact .of_forall fun _ => rfl
    have o (x) := ((Motives.GalQ.isOpen_apply x (σ.1 x)).preimage continuous_subtype_val).mem_nhds (x := σ) rfl
    filter_upwards [o x, o y] with τ hx hy
    exact (Point.some.injEq ..).mpr ⟨hx, hy⟩
  refine ⟨F.equiv, ρ, fun σ v n => hρ σ n v, fun 𝔭 σ g m => ?_⟩
  suffices ∀ 𝔓 : Ideal (𝓞 Qbar), 𝔓.IsPrime → 𝔓.LiesOver 𝔭.asIdeal → ((∀ x, σ.1 • x - x ∈ 𝔓) → ρ σ = 1) ∧
      ((∀ x, σ.1 • x - x ^ normOf 𝔭 ∈ 𝔓) → (ρ σ).trace = trace E 𝔭 ∧ (ρ σ).det = (normOf 𝔭 : ℤ)) from
    ⟨fun ⟨𝔓, a, b, c⟩ => (this 𝔓 a b).1 c, fun ⟨𝔓, a, b, c⟩ => (this 𝔓 a b).2 c⟩
  intro 𝔓 _ _
  obtain ⟨κ, _, _, _, V, _, π, r, d₁, d₂, inj, equi⟩ := exists_reduction E g m 𝔓
  let q (n : ℕ) := r.comp (F.pt n)
  have hq : Embeds q := .of_one (by simp [q, F.zero]) (fun n v => (map_nsmul r ..).symm.trans (congrArg r (F.succ n v))) fun v e => by
    simpa only [pow_one] using (F.embeds 1 v).1 (inj _ ((F.succ 0 v).trans (F.zero v)) e)
  replace equi (n v) := equi σ (F.pt n v) fun e => (F.embeds n v).2 ((hq n v).1 e)
  simp only [hρ] at equi
  exact ⟨fun h => mulVec_injective (funext fun v => hq.ext fun n => by rw [one_mulVec]; exact (equi n v).1 h),
    fun h => trace_det d₁ d₂ hq fun n v => ((equi n v).2 h).symm⟩

end
end GaussianFoundations.SlidingFunctions.Elliptic
end
end

-- SlidingFunctions/SatoTate/ChevalleyReplicas.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.SatoTate
open Set Module Matrix
variable {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] {g h x : A} {a b : ℂ} {φ : ℂ → ℂ}

theorem exists_linear {V : Type*} [AddCommGroup V] [Module ℂ V] (T : End ℂ V) (φ : ℂ → ℂ) :
    ∃ Φ : End ℂ V, ∀ (a : ℂ) (x) (m : ℕ), ((T - a • 1) ^ m) x = 0 → Φ x = φ a • x := by
  classical
  obtain ⟨r, e⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 T.independent_maxGenEigenspace.dfinsupp_lsum_injective)
  refine ⟨DFinsupp.lsum ℕ (fun a => φ a • (T.maxGenEigenspace a).subtype) ∘ₗ r, fun a x m h => ?_⟩
  have := congr($e (.single a ⟨x, (T.mem_maxGenEigenspace ..).2 ⟨m, h⟩⟩))
  simp at this
  simp [this]

def shift : End ℂ (ℕ → ℂ) := LinearMap.funLeft ℂ ℂ .succ

theorem shift_mul {m n : ℕ} {u v : ℕ → ℂ} (p : ((shift - a • 1) ^ m) u = 0) (q : ((shift - b • 1) ^ n) v = 0) :
    ((shift - (a * b) • 1) ^ (m + n)) (u * v) = 0 := by
  induction m generalizing n u v with
  | zero => simp_all
  | succ m i =>
  induction n generalizing v with
  | zero => simp_all
  | succ n j =>
  have : (shift - (a * b) • 1) (u * v) = (shift - a • 1) u * shift v + a • (u * (shift - b • 1) v) := by
    ext; simp [shift]; ring
  have c : Commute ((shift - b • 1) ^ (n + 1)) shift := .pow_left (.sub_left rfl (by simp [commute_iff_eq])) _
  rw [← add_assoc, pow_succ, End.mul_apply, this, map_add, map_smul, j q, show m + 1 + n = m + (n + 1) by omega, i p, smul_zero, add_zero]
  rw [← End.mul_apply, c, End.mul_apply, q, map_zero]

def Eigen (g : A) (a : ℂ) (x : A) : Prop := ∃ m : ℕ, (g - a • 1) ^ m * x = 0

def IsChevalleyReplica (φ : ℂ → ℂ) (g h : A) : Prop := ∀ ⦃a x⦄, Eigen g a x → h * x = φ a • x

theorem mulLeft_pow (m : ℕ) : ((Algebra.lmul ℂ A g - a • 1) ^ m) x = (g - a • 1) ^ m * x := by
  rw [← map_one (Algebra.lmul ℂ A), ← map_smul, ← map_sub, ← map_pow]; rfl

theorem Eigen.mul (e : Eigen g a x) (y) : Eigen g a (x * y) := e.imp fun m e => by rw [← mul_assoc, e, zero_mul]

theorem Eigen.commute (e : Eigen g a x) (c : Commute g h) : Eigen g a (h * x) := e.imp fun m e => by
  rw [((c.sub_left ((Commute.one_left h).smul_left a)).pow_left m).left_comm, e, mul_zero]

theorem Eigen.mem_spectrum (e : Eigen g a x) (n : x ≠ 0) : a ∈ spectrum ℂ g := fun u => by
  obtain ⟨m, e⟩ := e
  have : IsUnit (g - a • 1) := by simpa [Algebra.algebraMap_eq_smul_one] using IsUnit.neg u
  exact n ((this.pow m).mul_right_eq_zero.1 e)

theorem IsChevalleyReplica.scalar (e : ∀ a ∈ spectrum ℂ g, φ a = b) : IsChevalleyReplica φ g (b • 1) := fun a x m => by
  by_cases n : x = 0
  · simp [n]
  · simp [e a (m.mem_spectrum n)]

theorem IsChevalleyReplica.prod {g' h' : B} (r : IsChevalleyReplica φ g h) (s : IsChevalleyReplica φ g' h') : IsChevalleyReplica φ (g, g') (h, h') := fun _ _ ⟨m, e⟩ =>
  Prod.ext (r ⟨m, congr($e.1)⟩) (s ⟨m, congr($e.2)⟩)

theorem IsChevalleyReplica.pi {ι : Type*} (φ) (g : ι → ℂ) : IsChevalleyReplica φ g (φ ∘ g) := fun a x ⟨m, e⟩ => funext fun i => by
  obtain ⟨e, -⟩ | e : g i = a ∧ m ≠ 0 ∨ x i = 0 := by simpa [sub_eq_zero] using congr($e i)
  all_goals simp [e]

variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]

theorem Eigen.induction (g : A) {P : A → Prop} (x) (eigen : ∀ a x, Eigen g a x → P x) (add : ∀ x y, P x → P y → P (x + y)) : P x :=
  Submodule.iSup_induction (motive := P) _ ((End.iSup_maxGenEigenspace_eq_top (Algebra.lmul ℂ A g)).ge trivial)
    (fun a x m => eigen a x (by simpa only [End.mem_maxGenEigenspace, mulLeft_pow, Eigen] using m)) (eigen 0 0 ⟨0, mul_zero _⟩) add

theorem exists_replica (φ) (g : A) : ∃ h, IsChevalleyReplica φ g h := by
  obtain ⟨Φ, e⟩ := exists_linear (Algebra.lmul ℂ A g) φ
  replace e {a x} : Eigen g a x → Φ x = φ a • x := fun ⟨m, z⟩ => e a x m ((mulLeft_pow m).trans z)
  refine ⟨Φ 1, fun a x m => ?_⟩
  suffices ∀ y, Φ y * x = Φ (y * x) by rw [this, one_mul, e m]
  intro y
  induction y using Eigen.induction g with
  | eigen b y n => rw [e n, e (n.mul x), smul_mul_assoc]
  | add y z p q => simp only [map_add, add_mul, p, q]

namespace IsChevalleyReplica

theorem mem_zariski (r : IsChevalleyReplica φ g h) (one : φ 1 = 1) (mul : ∀ a b, φ (a * b) = φ a * φ b) : h ∈ zariski (range (g ^ · : ℕ → A)) := by
  let M : Submonoid ((ℕ → ℂ) × ℂ) :=
    { carrier := {u | ∃ (a : ℂ) (m : ℕ), ((shift - a • 1) ^ m) u.1 = 0 ∧ u.2 = φ a * u.1 0}
      one_mem' := ⟨1, 1, by ext; simp [shift], by simp [one]⟩
      mul_mem' := fun ⟨a, m, p, e⟩ ⟨b, n, q, f⟩ => ⟨_, _, shift_mul p q, by simp [e, f, mul]; ring⟩ }
  intro f p z
  suffices ((fun n => f (g ^ n)), f h) ∈ Algebra.adjoin ℂ (M : Set ((ℕ → ℂ) × ℂ)) by
    obtain ⟨Φ, e⟩ := exists_linear shift φ
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, M.closure_eq, show (fun n : ℕ => f (g ^ n)) = 0 from funext fun n => z _ ⟨n, rfl⟩] at this
    simpa using LinearMap.eqOn_span (s := (M : Set ((ℕ → ℂ) × ℂ))) (f := .snd ..) (g := .proj 0 ∘ₗ Φ ∘ₗ .fst ..) (fun u ⟨a, m, p, q⟩ => by simp [e a _ m p, q]) this
  clear z
  induction p using polynomials.induction with
  | const c => exact Subalgebra.algebraMap_mem _ c
  | add _ _ _ _ a b => exact add_mem a b
  | mul _ _ _ _ a b => exact mul_mem a b
  | dual L =>
  suffices ∀ x, ((fun n => L (g ^ n * x)), L (h * x)) ∈ Algebra.adjoin ℂ (M : Set ((ℕ → ℂ) × ℂ)) by simpa using this 1
  intro x
  induction x using Eigen.induction g with
  | add x y a b => simp only [mul_add, map_add]; exact add_mem a b
  | eigen a x e =>
  have (m : ℕ) (x) : ((shift - a • 1) ^ m) (fun n => L (g ^ n * x)) = fun n => L (g ^ n * ((g - a • 1) ^ m * x)) := by
    induction m generalizing x with
    | zero => simp
    | succ m i =>
      simp only [pow_succ, End.mul_apply, mul_assoc, ← i]
      congr 1; ext; simp [shift, pow_succ, sub_mul, mul_sub, mul_assoc]
  exact Algebra.subset_adjoin ⟨a, e.choose, by ext; simp only [this, e.choose_spec]; simp, by simp [r e]⟩

theorem map (r : IsChevalleyReplica φ g h) (one : φ 1 = 1) (mul : ∀ a b, φ (a * b) = φ a * φ b) {R : A → B} (p : IsPoly R)
    (e : ∀ n : ℕ, R (g ^ n) = R g ^ n) : IsChevalleyReplica φ (R g) (R h) := by
  obtain ⟨y, s⟩ := exists_replica φ (R g)
  rwa [zariski.eq ((r.prod s).mem_zariski one mul) (fun x => R x.1) (·.2) (forall_mem_range.2 e) (p.comp IsPoly.id.fst) IsPoly.id.snd]

theorem commute (r : IsChevalleyReplica φ g h) : Commute h g := by
  suffices ∀ x, h * (g * x) = g * (h * x) by simpa [commute_iff_eq] using this 1
  intro x
  induction x using Eigen.induction g with
  | eigen a x e => rw [r e, r (e.commute rfl), mul_smul_comm]
  | add x y a b => simp only [mul_add, a, b]

theorem isNilpotent (r : IsChevalleyReplica id g h) : IsNilpotent (g - h) := by
  suffices ∀ x, ∀ᶠ m : ℕ in .atTop, (g - h) ^ m * x = 0 by simpa [IsNilpotent] using (this 1).exists
  intro x
  induction x using Eigen.induction g with
  | add x y a b => filter_upwards [a, b] with m a b; rw [mul_add, a, b, add_zero]
  | eigen a x e =>
  have (m : ℕ) : (g - h) ^ m * x = (g - a • 1) ^ m * x := by
    induction m with
    | zero => simp
    | succ m i => simp [pow_succ', mul_assoc, ← i, sub_mul, r (e.commute ((Commute.sub_right rfl r.commute.symm).pow_right m))]
  obtain ⟨m, e⟩ := e
  filter_upwards [Filter.eventually_ge_atTop m] with n l
  rw [this, ← pow_sub_mul_pow _ l, mul_assoc, e, mul_zero]

theorem bounded [TopologicalSpace A] [ContinuousAdd A] [ContinuousSMul ℂ A] (r : IsChevalleyReplica id g h) (u : ∀ a ∈ spectrum ℂ g, ‖a‖ = 1) :
    ∃ K : Set A, IsCompact K ∧ ∀ n : ℕ, h ^ n ∈ K := by
  suffices ∀ x, ∃ K : Set A, IsCompact K ∧ ∀ n : ℕ, h ^ n * x ∈ K by simpa using this 1
  intro x
  induction x using Eigen.induction g with
  | add x y a b =>
    obtain ⟨⟨K, c, a⟩, L, d, b⟩ := And.intro a b
    exact ⟨_, c.add d, fun n => mul_add _ x y ▸ add_mem_add (a n) (b n)⟩
  | eigen a x e =>
  by_cases z : x = 0
  · exact ⟨{0}, by simp [z]⟩
  refine ⟨(· • x) '' Metric.sphere (0 : ℂ) 1, (isCompact_sphere ..).image (by fun_prop), fun n => ⟨a ^ n, by simp [u a (e.mem_spectrum z)], ?_⟩⟩
  induction n with
  | zero => simp
  | succ n i => simp [pow_succ', mul_assoc, ← i, r e, smul_smul, mul_comm]

end IsChevalleyReplica

variable {n : ℕ} {s g : Mat n}

theorem charpoly_eq_of_nilpotent (c : Commute s g) (z : IsNilpotent (g - s)) : g.charpoly = s.charpoly := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ ((Matrix.finite_spectrum s).infinite_compl.mono fun a u => ?_)
  obtain ⟨u, e⟩ := spectrum.notMem_iff.1 u
  have c : Commute u.1 (g - s) := e ▸ .sub_left (Algebra.commute_algebraMap_left ..) (c.sub_right rfl)
  have := sub_eq_zero.1 (isNilpotent_charpoly_sub_pow_of_isNilpotent (c.units_inv_left.isNilpotent_mul_left z)).eq_zero
  replace := congr(u.1.det * Polynomial.eval 1 $this)
  rw [eval_charpoly, ← det_mul, map_one, mul_one_sub, u.mul_inv_cancel_left, e] at this
  simp only [mem_ofPred_eq, eval_charpoly]
  simpa [algebraMap_eq_diagonal, Pi.algebraMap_def] using this

theorem IsChevalleyReplica.charpoly (r : IsChevalleyReplica id g s) : g.charpoly = s.charpoly := charpoly_eq_of_nilpotent r.commute r.isNilpotent

theorem exists_semisimplePart (g : Mat n) : ∃ s, IsSemisimplePart s g := by
  obtain ⟨x, -, s, m, z, t, e⟩ := End.exists_isNilpotent_isSemisimple (f := toLinAlgEquiv' g)
  obtain ⟨s, rfl⟩ := toLinAlgEquiv'.surjective s
  refine ⟨s, t, .of_map toLinAlgEquiv'.injective (Algebra.commute_of_mem_adjoin_self m).symm, ?_⟩
  rwa [← IsNilpotent.map_iff toLinAlgEquiv'.injective, map_sub, e, add_sub_cancel_right]

theorem IsSemisimplePart.replica (h : IsSemisimplePart s g) : IsChevalleyReplica id g s := fun a x ⟨m, e⟩ => by
  refine toLinAlgEquiv'.injective (LinearMap.ext fun v => ?_)
  rw [map_mul, map_smul]
  refine End.apply_eq_of_mem_of_comm_of_isFinitelySemisimple_of_isNil (k := m) (End.mem_genEigenspace_nat.2 ?_) (h.2.1.symm.map toLinAlgEquiv')
    h.1.isFinitelySemisimple (by simpa only [map_sub] using h.2.2.map toLinAlgEquiv')
  simpa using congr(toLinAlgEquiv' $e v)

end GaussianFoundations.SlidingFunctions.SatoTate
end
end

-- SlidingFunctions/SatoTate/MaximalCompact.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.SatoTate
open Set Module Matrix ComplexConjugate Filter Topology
open scoped ComplexOrder
variable {n : ℕ} {G H K : Submonoid (Mat n)} {g : Mat n} {E : ℂ → Mat n}

structure Polar (g : Mat n) (E : ℂ → Mat n) : Prop where
  zero : E 0 = 1
  one : E 1 = star g * g
  mul (z z') : E z * E z' = E (z + z')
  adjoint (z) : star (E z) = E (conj z)
  continuous : Continuous E
  entire (L : Dual ℂ (Mat n)) : Differentiable ℂ fun z => L (E z)
  mem (z) : E z ∈ zariski (range fun j : ℕ => (star g * g) ^ j)

theorem exists_polar (u : IsUnit g) : ∃ E, Polar g E := by
  have p : (star g * g).PosDef := .conjTranspose_mul_self g (mulVec_injective_of_isUnit u)
  have z (i) : (p.1.eigenvalues i : ℂ) ≠ 0 := mod_cast (p.eigenvalues_pos i).ne'
  obtain ⟨Φ, e, s⟩ : ∃ Φ : (Fin n → ℂ) →ₐ[ℂ] Mat n, star g * g = Φ (p.1.eigenvalues ·) ∧ ∀ x, star (Φ x) = Φ (star x) :=
    let c := Unitary.conjStarAlgAut ℂ _ p.1.eigenvectorUnitary
    ⟨c.toAlgEquiv.toAlgHom.comp (diagonalAlgHom ℂ), p.1.spectral_theorem, fun x => (map_star c _).symm.trans (let hCongr1 := diagonal_conjTranspose x; congr(c ($hCongr1)))⟩
  have d : Differentiable ℂ fun (z : ℂ) i => (p.1.eigenvalues i : ℂ) ^ z := differentiable_pi.2 fun i => differentiable_id.const_cpow (.inl (z i))
  refine ⟨fun z => Φ fun i => p.1.eigenvalues i ^ z, by simp [← Pi.one_def], by simpa using e.symm, fun _ _ => ?_, fun _ => ?_,
    Φ.toLinearMap.continuous_of_finiteDimensional.comp d.continuous, fun L => (L ∘ₗ Φ.toLinearMap).toContinuousLinearMap.differentiable.comp d, fun t => ?_⟩
  · simp [← map_mul, Complex.cpow_add, z, Pi.mul_def]
  · rw [s]; congr 1; ext i
    simp [Complex.cpow_def_of_ne_zero (z i), ← Complex.ofReal_log (p.eigenvalues_pos i).le, ← Complex.exp_conj]
  have := (IsChevalleyReplica.pi (fun a => (‖a‖ : ℂ) ^ t) (p.1.eigenvalues ·)).mem_zariski (by simp) (by simp [Complex.mul_cpow_ofReal_nonneg])
  simp only [Function.comp_def, Complex.norm_of_nonneg (p.eigenvalues_pos _).le] at this
  exact zariski.map this Φ (forall_mem_range.2 fun j => subset_zariski ⟨j, by rw [map_pow, ← e]⟩) (.linear Φ.toLinearMap)

theorem Polar.unitary (p : Polar g E) {z : ℂ} (r : z.re = -1 / 2) : g * E z ∈ unitary (Mat n) := mem_unitaryGroup_iff'.2 <| by
  rw [star_mul, mul_assoc, ← mul_assoc _ g, ← p.one, p.adjoint, p.mul, p.mul, ← p.zero]
  congr 1; norm_num [Complex.ext_iff, r]

structure Algebraic (G : Submonoid (Mat n)) : Prop where
  closed : envelope G ≤ G
  det {g : Mat n} : g ∈ G → g.det ^ 2 = 1

structure IsForm (G H : Submonoid (Mat n)) : Prop where
  le : H ≤ G
  inv {h} : h ∈ H → ∃ h' ∈ H, h' * h = 1
  compact : IsCompact (H : Set (Mat n))
  dense : G ≤ envelope H
  absorbs {K : Submonoid (Mat n)} : K ≤ G → IsCompact (K : Set (Mat n)) → ∃ g ∈ G, ∀ k ∈ K, ∃ h ∈ H, g * k = h * g
  conjugate {g h h' : Mat n} : g ∈ G → h ∈ H → h' ∈ H → g * h = h' * g → ∃ u ∈ H, u * h = h' * u
  joined {g : Mat n} : g ∈ G → ∃ h ∈ H, JoinedIn G g h
  real (L : Dual ℂ (Mat n)) : ∃ f, IsPoly f ∧ ∀ h ∈ H, conj (L h) = f h

namespace Algebraic
variable (a : Algebraic G)
include a

theorem isUnit (m : g ∈ G) : IsUnit g := (isUnit_iff_isUnit_det g).2 (.of_pow_eq_one (a.det m) two_ne_zero)

theorem inv_mem {g : GL (Fin n) ℂ} (m : g.1 ∈ G) : g⁻¹.1 ∈ G := a.closed (envelope.inv_mem (subset_zariski m))

theorem isClosed : IsClosed (G : Set (Mat n)) := by
  rw [← le_antisymm a.closed fun _ => subset_zariski]; exact isClosed_zariski

variable (s : ∀ g ∈ G, star g ∈ G)
include s

theorem polar (m : g ∈ G) : ∃ E, Polar g E ∧ ∀ z, E z ∈ G :=
  (exists_polar (a.isUnit m)).imp fun _ p => ⟨p, fun z => a.closed (envelope.of_powers (subset_zariski (mul_mem (s g m) m)) (p.mem z))⟩

set_option maxHeartbeats 2400000 in
theorem absorbs (l : K ≤ G) (c : IsCompact (K : Set (Mat n))) : ∃ g ∈ G, ∀ k ∈ K, ∃ h ∈ G ⊓ unitary _, g * k = h * g := by
  let N (x : Mat n) := (star x * x).trace.re
  have le (x : Mat n) (i j) : ‖x i j‖ ^ 2 ≤ N x := by
    have : N x = ∑ p : Fin n × Fin n, ‖x p.2 p.1‖ ^ 2 := by simp [N, trace, Matrix.mul_apply, Fintype.sum_prod_type, Complex.sq_norm, Complex.normSq_apply]
    exact this ▸ Finset.single_le_sum (f := fun p : Fin n × Fin n => ‖x p.2 p.1‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ (j, i))
  obtain ⟨F, f, top⟩ : ∃ F : Mat n → ℝ, Continuous F ∧ ∀ g, ∃ k ∈ K, F g = N (g * k) ∧ ∀ k' ∈ K, N (g * k') ≤ N (g * k) :=
    ⟨_, c.continuous_sSup (f := fun g k => N (g * k)) (by fun_prop), fun g => c.exists_sSup_image_eq_and_ge ⟨1, K.one_mem⟩ (by fun_prop)⟩
  have ge (g) {k} (m : k ∈ K) : N (g * k) ≤ F g := have ⟨_, _, e, h⟩ := top g; e ▸ h k m
  obtain ⟨g, m, min⟩ := f.continuousOn.exists_isMinOn' a.isClosed G.one_mem <| mem_inf_of_left <| mem_cocompact'.2
    ⟨_, (isCompact_closedBall (0 : ℂ) √(F 1)).matrix, fun x (h : ¬F 1 ≤ F x) i j =>
      mem_closedBall_zero_iff.2 (Real.le_sqrt_of_sq_le (by linarith [le x i j, mul_one x ▸ ge x K.one_mem]))⟩
  refine ⟨g, m, fun k i => ?_⟩
  obtain ⟨h, j, e⟩ : ∃ h ∈ G, g * k = h * g := by
    obtain ⟨g, rfl⟩ := a.isUnit m
    exact ⟨_, mul_mem (mul_mem m (l i)) (a.inv_mem m), (Units.inv_mul_cancel_right ..).symm⟩
  obtain ⟨E, p, mem⟩ := a.polar s j
  obtain ⟨k', i', t, -⟩ := top (E (1 / 4) * g)
  have sq : E (1 / 2) * E (1 / 2) = star h * h := by norm_num [p.mul, p.one]
  have mid (x) : N (E (1 / 2) * x - x) + N (E (1 / 4) * x) + N (E (1 / 4) * x) = N x + N (h * x) := by
    simp only [N, ← Complex.add_re, ← trace_add, star_sub, star_mul, p.adjoint, map_div₀, map_one, map_ofNat]
    have : E (1 / 4) * E (1 / 4) = E (1 / 2) := by norm_num [p.mul]
    rw [mul_assoc _ (star h), ← mul_assoc _ h, ← sq, ← this]
    congr 2; noncomm_ring
  have : E (1 / 2) * (g * k') = g * k' := by
    ext u v
    have := ge g (mul_mem i i')
    rw [← mul_assoc, e, mul_assoc] at this
    rw [mul_assoc] at t
    simpa [sub_eq_zero] using (le (E (1 / 2) * (g * k') - g * k') u v).trans (c := 0)
      (by linarith [mid (g * k'), ge g i', isMinOn_iff.1 min _ (mul_mem (mem (1 / 4)) m)])
  exact ⟨h, ⟨j, mem_unitaryGroup_iff'.2 (by rw [← sq, (a.isUnit (mul_mem m (l i'))).mul_eq_right.1 this, mul_one])⟩, e⟩

theorem isForm : IsForm G (G ⊓ unitary _) where
  le := inf_le_left
  inv m := ⟨_, ⟨s _ m.1, Unitary.star_mem m.2⟩, m.2.1⟩
  compact := (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset (a.isClosed.inter isClosed_unitary)
    fun _ m i j => mem_closedBall_zero_iff.2 (entry_norm_bound_of_unitary m.2 i j)
  dense g m f q z := by
    obtain ⟨E, p, mem⟩ := a.polar s m
    have d : Differentiable ℂ fun z => f (g * E z) := polynomials.induction (motive := fun f _ => Differentiable ℂ fun z => f (g * E z))
      (fun L => p.entire (L ∘ₗ .mulLeft ℂ g)) differentiable_const (fun _ _ _ _ => .add) (fun _ _ _ _ => .mul) q
    have t : Tendsto (fun t : ℝ => -1 / 2 + t * Complex.I) (𝓝[≠] 0) (𝓝[≠] (-1 / 2)) :=
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)).inf (by simp)
    simpa [p.zero] using (d.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ trivial
      (t.frequently (.of_forall fun t => z _ ⟨mul_mem m (mem _), p.unitary (by simp)⟩)) (mem_univ 0)
  absorbs := a.absorbs s
  conjugate {g h h'} m i i' e := by
    obtain ⟨E, p, mem⟩ := a.polar s m
    have : star g * g * h = h * (star g * g) := calc
      _ = h * (star (g * h) * (g * h)) := by simp only [star_mul, ← mul_assoc, i.2.2, one_mul]
      _ = _ := by rw [e, star_mul, mul_assoc, ← mul_assoc _ h', i'.2.1, one_mul]
    refine ⟨g * E (-1 / 2), ⟨mul_mem m (mem _), p.unitary (by simp)⟩, ?_⟩
    rw [mul_assoc, zariski.eq (p.mem _) (· * h) (h * ·) (forall_mem_range.2 (Commute.pow_left this)) (IsPoly.id.mul (.const h)) ((IsPoly.const h).mul IsPoly.id), ← mul_assoc, e, mul_assoc]
  joined {g} m := by
    obtain ⟨E, p, mem⟩ := a.polar s m
    have := p.continuous
    exact ⟨g * E (-1 / 2), ⟨mul_mem m (mem _), p.unitary (by simp)⟩, .ofLine (f := fun t => g * E (-t / 2)) (by fun_prop) (by simp [p.zero]) rfl
      (image_subset_iff.2 fun _ _ => mul_mem m (mem _))⟩
  real L := by
    let M : Dual ℂ (Mat n) := ⟨⟨fun x => conj (L (star x)), by simp⟩, by simp⟩
    refine ⟨fun h => M (h.det • h.adjugate), (IsPoly.linear M).comp (IsPoly.id.det.smul IsPoly.id.adjugate), fun h m => ?_⟩
    have : star h = h.det • h.adjugate := left_inv_eq_right_inv m.2.1 (by simp [mul_adjugate, smul_smul, ← sq, a.det m.1])
    simp [← this, M]

end Algebraic

theorem IsForm.map (f : IsForm G H) (e : Mat n ≃ₐ[ℂ] Mat n) : IsForm (G.map e) (H.map e) where
  le := Submonoid.monotone_map f.le
  inv := by rintro _ ⟨h, m, rfl⟩; simpa [← map_mul] using f.inv m
  compact := f.compact.image e.toLinearMap.continuous_of_finiteDimensional
  dense := Submonoid.map_le_iff_le_comap.2 fun g m =>
    zariski.map (f.dense m) e (fun _ m => subset_zariski (mem_image_of_mem e m)) (.linear e.toLinearMap)
  absorbs {K} l c := by
    obtain ⟨g, m, h⟩ := f.absorbs (K := K.map e.symm) (by rintro _ ⟨k, m, rfl⟩; obtain ⟨g, m, rfl⟩ := l m; simpa)
      (c.image e.symm.toLinearMap.continuous_of_finiteDimensional)
    refine ⟨e g, mem_image_of_mem e m, fun k m => ?_⟩
    obtain ⟨h, m, q⟩ := h _ (mem_image_of_mem e.symm m)
    exact ⟨e h, mem_image_of_mem e m, by simpa using congr(e $q)⟩
  conjugate := by
    rintro _ _ _ ⟨g, m, rfl⟩ ⟨h, i, rfl⟩ ⟨h', j, rfl⟩
    simpa [← map_mul] using f.conjugate m i j
  joined := by
    rintro _ ⟨g, m, rfl⟩
    obtain ⟨h, m, j⟩ := f.joined m
    exact ⟨e h, mem_image_of_mem e m, j.map e.toLinearMap.continuous_of_finiteDimensional.continuousOn⟩
  real L := have ⟨p, q, h⟩ := f.real (L ∘ₗ e.toLinearMap); ⟨_, q.comp (.linear e.symm.toLinearMap), by simpa⟩

end GaussianFoundations.SlidingFunctions.SatoTate
end
end

