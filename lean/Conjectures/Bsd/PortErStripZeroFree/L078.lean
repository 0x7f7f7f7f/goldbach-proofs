import Conjectures.Bsd.PortErStripZeroFree.L015
import Conjectures.Bsd.PortErStripZeroFree.L063

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Galois/Roots/MostDegenerateFamily.lean
section
noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology Set

theorem exists_last {J : Type*} {K : Set (J → ℝ)} (c : IsCompact K) (n : K.Nonempty) :
    ∃ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, ∀ s > 0, ∀ t > 0, (∀ j, (s + t) * x j ≤ s * y j + t * z j) → y = x := by
  let 𝓕 := {F : Set (J → ℝ) | F ⊆ K ∧ F.Nonempty ∧ IsClosed F ∧
    ∀ x ∈ F, ∀ y ∈ K, ∀ z ∈ K, ∀ s > 0, ∀ t > 0, (∀ j, (s + t) * x j ≤ s * y j + t * z j) → y ∈ F}
  obtain ⟨F, -, ⟨l, ⟨x, m⟩, cl, face⟩, min⟩ := zorn_superset_nonempty 𝓕 (fun C h ch ⟨F, m⟩ =>
    have : Nonempty C := ⟨F, m⟩
    ⟨⋂₀ C, ⟨(sInter_subset_of_mem m).trans (h m).1, IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
      (IsChain.directedOn (r := fun a b : Set (J → ℝ) => b ≤ a) ch.symm)
      (fun _ m => (h m).2.1) (fun _ m => c.of_isClosed_subset (h m).2.2.1 (h m).1) fun _ m => (h m).2.2.1, isClosed_sInter fun _ m => (h m).2.2.1,
      fun x a y b z c s d t e f F m => (h m).2.2.2 x (a F m) y b z c s d t e f⟩, fun _ => sInter_subset_of_mem⟩)
    K ⟨le_rfl, n, c.isClosed, by tauto⟩
  have const j : ∃ r, ∀ y ∈ F, y j = r := by
    obtain ⟨w, k, max⟩ := (c.of_isClosed_subset cl l).exists_isMaxOn ⟨x, m⟩ (continuous_apply j).continuousOn
    refine ⟨w j, fun y m => (min (y := F ∩ {y | y j = w j}) ⟨inter_subset_left.trans l, ⟨w, k, rfl⟩,
      cl.inter (isClosed_eq (continuous_apply j) continuous_const), fun x a y b z c s d t e f => ?_⟩ inter_subset_left m).2⟩
    have hy := face x a.1 y b z c s d t e f
    have hz : z j ≤ w j := max (face x a.1 z c y b t e s d fun j => by linarith [f j])
    exact ⟨hy, le_antisymm (max hy) (le_of_mul_le_mul_left (by nlinarith [(show x j = w j from a.2) ▸ f j]) d)⟩
  exact ⟨x, l m, fun y b z c s d t e f => funext fun j => let ⟨_, h⟩ := const j; (h y (face x m y b z c s d t e f)).trans (h x m).symm⟩

variable {L N : Lin} {ι κ : Type} [Finite ι] [Finite κ]

def expressions (φ : Lax L N) : Class N :=
  let p {ι : Type} [Finite ι] (C : N.Sub ι) := ∃ (α β : Type) (_ : Finite α) (_ : Finite β) (A : L.Sub α) (g : Mat β α) (f : Mat β ι),
    ((φ A).comap g).map f = C
  have key {ι κ : Type} [Finite ι] [Finite κ] (m : Mat ι κ) {C D} : p C → p D → p (C ⊓ comap m D) := by
    rintro ⟨α, β, _, _, A, g, f, rfl⟩ ⟨α', β', _, _, A', g', f', rfl⟩
    refine ⟨_, _, inferInstance, inferInstance, (A.prod A').prod ⊥, (g.prod g').pair (f'.comp .snd - m.comp (f.comp .fst)), f.comp .fst, ?_⟩
    apply GaussianFoundations.Lin.Sub.ext; intro x
    simp only [Lin.Sub.mem_map, Lin.Sub.mem_inf, Lin.Sub.mem_comap, (Equiv.sumArrowEquivProdArrow β β' N.M).symm.surjective.exists]
    simp [Equiv.sumArrowEquivProdArrow, ← Pi.sub_def, sub_eq_zero]; grind
  have top {ι : Type} [Finite ι] : p (⊤ : N.Sub ι) := ⟨ι, ι, ‹_›, ‹_›, ⊤, 1, 1, by simp⟩
  ⟨p, top, fun h k => by simpa using key 1 h k,
    fun {_ _ _ _ m _} ⟨α, β, _, _, A, g, f, e⟩ => ⟨α, β, ‹_›, ‹_›, A, g, m.comp f, by rw [← e, Lin.Sub.map_map]⟩, fun h => by simpa using key _ top h⟩

variable [Sited L] [Sited N]

def ranks (φ : Lax L N) (p : Σ m n, L.Sub (Fin n) × Mat (Fin m) (Fin n)) : ℝ := rk ((φ p.2.2.1).comap p.2.2.2)

theorem rk_eq_of_ranks {N' : Lin} [Sited N'] {φ : Lax L N} {ψ : Lax L N'} (h : ranks ψ = ranks φ) (A : L.Sub ι) (g : Mat κ ι) :
    rk ((ψ A).comap g) = rk ((φ A).comap g) := by
  let e := Finite.equivFin ι; let e' := Finite.equivFin κ
  have key {N : Lin} [Sited N] (φ : Lax L N) : ranks φ ⟨_, _, A.reindex e, (Mat.pull e.symm).comp (g.comp (.pull e'))⟩ = rk ((φ A).comap g) := by
    rw [← rk_reindex e', ranks]; congr 1; apply GaussianFoundations.Lin.Sub.ext; intro; simp
  rw [← key, h, key]

variable (L) in
theorem isCompact_ranks : IsCompact {x | ∃ (N : Lin) (_ : Sited N) (φ : Lax L N), Good φ ∧ ranks φ = x} := by
  refine isCompact_iff_ultrafilter_le_nhds'.2 fun 𝒰 m => ?_
  choose N _ φ h e using fun x => show ∃ (N : Lin) (_ : Sited N) (φ : Lax L N), Good φ ∧
      ((∃ (N : Lin) (_ : Sited N) (φ : Lax L N), Good φ ∧ ranks φ = x) → ranks φ = x) from
    (em _).elim (fun ⟨N, _, φ, h, e⟩ => ⟨N, _, φ, h, fun _ => e⟩) fun n : ¬∃ (N : Lin) (_ : Sited N) (φ : Lax L N), Good φ ∧ ranks φ = x =>
      ⟨L, _, _, .id, n.elim⟩
  let P := Families.supported N
  obtain ⟨K, _, Λ, _⟩ := UltraOn.exists_sited 𝒰 P
  have p {ι : Type} [Finite ι] (X : L.Sub ι) : P fun i => φ i X := (exists_on X).imp fun _ o => ⟨o.1, fun i => (h i).on o.2⟩
  refine ⟨_, ⟨K, ‹_›, ⟨fun X => Λ.lim fun i => φ i X, by simp, by simp,
    fun {_ _ _ _ f X Y} l => (Λ.lim_mono (p X) (P.comap (p Y)) (.of_forall fun i => (φ i).le_comap l)).trans (Λ.lim_comap f (p Y)).le⟩,
    ⟨by simp [(h _).map_perm, p], ?_, fun a => tendsto_nhds_unique (Λ.tendsto_rk (p _)) (by simp [(h _).rk_eq a]),
      fun a b s i => by simp [(h _).map_sup a b s i, p]⟩, rfl⟩, tendsto_id'.1 (tendsto_pi_nhds.2 fun j => ?_)⟩
  · rintro ι _ A a κ _ Y ⟨S, x, y⟩
    obtain ⟨Y, q, rfl⟩ := Λ.surjective Y
    obtain ⟨g, k, T, e, e', o⟩ := Λ.exists_apart (p A) q x y
    replace p := P.perm_mem g (p A); replace q := P.perm_mem k q
    dsimp only; rw [← e, ← e', ← Λ.lim_tens p q]
    exact tendsto_nhds_unique ((Λ.tendsto_rk (P.tens p q)).congr fun i => ((h i).free a).perm g ⟨T, o i⟩) ((Λ.tendsto_rk p).mul (Λ.tendsto_rk q))
  · rw [ranks, ← Λ.lim_comap _ (p _)]
    exact (Λ.tendsto_rk (P.comap (p _))).congr' (mem_of_superset m fun x k => congrFun (e x k) j)

variable (L) in
theorem exists_degenerate : ∃ (N : Lin) (_ : Sited N) (φ : Lax L N), Good φ ∧ ∀ {ι : Type} [Finite ι] {C : N.Sub ι}, expressions φ C → Free C := by
  obtain ⟨_, ⟨N, _, φ, h, rfl⟩, last⟩ := exists_last (isCompact_ranks L) ⟨_, L, _, _, .id, rfl⟩
  refine ⟨N, _, φ, h, ?_⟩
  rintro ι _ _ ⟨α, β, _, _, A, g, f, rfl⟩ κ _ X d
  obtain rfl | hb := eq_or_ne X ⊥; · simp
  obtain rfl | ht := eq_or_ne X ⊤; · simp [mul_comm]
  obtain ⟨S, R, -, c, d, o, x⟩ := d.exists_countable
  obtain ⟨N₁, N₂, _, _, ψ₁, ψ₂, s, t, h₁, h₂, s0, t0, mean⟩ := exists_two_spaces c x hb ht
  have le j : (s + t) * ranks φ j ≤ s * ranks (ψ₁.comp φ) j + t * ranks (ψ₂.comp φ) j := by
    simp only [ranks, ← (mean _).1]; gcongr <;> exact rk_mono (Lax.comap_le ..)
  have m₁ := h₁.comp h; have m₂ := h₂.comp h
  have e₁ := last _ ⟨_, _, _, m₁, rfl⟩ _ ⟨_, _, _, m₂, rfl⟩ s s0 t t0 le
  have e₂ := last _ ⟨_, _, _, m₂, rfl⟩ _ ⟨_, _, _, m₁, rfl⟩ t t0 s s0 fun j => by linarith [le j]
  have up {K : Lin} [Sited K] {ψ : Lax N K} (e : ranks (ψ.comp φ) = ranks φ) : rk (ψ ((φ A).comap g)) ≤ rk ((φ A).comap g) :=
    (rk_mono (ψ.comap_le ..)).trans (rk_eq_of_ranks e A g).le
  have down {K : Lin} [Sited K] {ψ : Lax N K} (e : ranks (ψ.comp φ) = ranks φ) (l : rk ((φ A).comap g) ≤ rk (ψ ((φ A).comap g))) :
      rk (((φ A).comap g).map f) ≤ rk (ψ (((φ A).comap g).map f)) := by
    have a := rk_eq_of_ranks e A g
    have b := rk_eq_of_ranks e (A.prod ⊥) (g.pair f)
    simp only [Lax.comp_apply, Lax.map_prod, Lax.map_bot, comap_pair_prod] at a b
    refine le_trans ?_ (rk_mono (ψ.map_le ..))
    rw [eq_of_le_of_rk_le (ψ.comap_le (φ A) g) (a.trans_le l)]
    linarith [rk_exact f ((φ A).comap g), rk_exact f ((ψ (φ A)).comap g)]
  have u₁ := up e₁; have u₂ := up e₂; have m := (mean ((φ A).comap g)).1
  have d₁ := down e₁ (le_of_mul_le_mul_left (by linear_combination t * u₂ - m) s0)
  have d₂ := down e₂ (le_of_mul_le_mul_left (by linear_combination s * u₁ - m) t0)
  rw [(mean _).2 (On.compl o d.symm)]; congr 1
  exact d₁.antisymm' (le_of_mul_le_mul_left (by linear_combination t * d₂ + (mean (((φ A).comap g).map f)).1) s0)

variable (L) in
theorem exists_good_field : ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (φ : Lax L Ω), Good φ := by
  obtain ⟨N, _, φ, h, free⟩ := exists_degenerate L
  let P := expressions φ
  have m {ι : Type} [Finite ι] (A : L.Sub ι) : P (φ A) := ⟨ι, ι, ‹_›, ‹_›, A, 1, 1, by simp⟩
  have st {ι : Type} [Finite ι] (k) {C : N.Sub ι} : P C → P (perm k C) :=
    fun ⟨α, β, _, _, A, g, f, e⟩ => ⟨α, β, ‹_›, ‹_›, perm k A, g, f, by simp [← e, h.map_perm]⟩
  let _ : Tensor P.lin := { toSited := P.stableClassSited st, rk_tens := fun {_ _ _ _ S X Y} x y => by
                              rw [← P.rk_incl]; simpa [tens] using free (P.incl_mem X) ⟨S, (P.on_incl @st).2 x, (P.on_incl @st).2 y⟩ }
  obtain ⟨Ω, _, _, ⟨j⟩⟩ := exists_complete P.lin
  let ψ : Lax L P.lin := ⟨fun A => P.toLin _ (m A), P.incl_eq_iff.1 (by simp), P.incl_eq_iff.1 (by simp), φ.le_comap⟩
  exact ⟨Ω, _, ‹_›, j.toLax.comp ψ, .comp ⟨j.map_perm, fun _ _ _ _ => rk_tens, by simp, by simp⟩
    ⟨fun g X => P.incl_eq_iff.1 (h.map_perm g X), fun _ _ _ _ => rk_tens, h.rk_eq, fun a b s i => P.incl_eq_iff.1 (h.map_sup a b s i)⟩⟩

end GaussianFoundations.Galois
end
end

-- Galois/Roots/Specialisation.lean
section
noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Equiv
variable {L N Ω : Lin} {ι κ : Type} [Finite ι] [Finite κ] {R : Set Site} {𝒜 : ∀ {ι : Type} [Finite ι], N.Sub ι → Prop}

section
variable [Sited L] [Sited N] [Sited Ω]

structure IsCommutative (R : Set Site) (𝒜 : ∀ {ι : Type} [Finite ι], N.Sub ι → Prop) : Prop where
  perm_mem {ι : Type} [Finite ι] {A : N.Sub ι} {g : Perm Site} : 𝒜 A → (∀ s ∈ R, g s = s) → 𝒜 (perm g A)
  sparse {ι : Type} [Finite ι] {A : N.Sub ι} : 𝒜 A → Sparse R A
  rk_tens {ι κ : Type} [Finite ι] [Finite κ] {A : N.Sub ι} {B : N.Sub κ} {S} : 𝒜 A → 𝒜 B → On (R ∪ S) A → On (R ∪ Sᶜ) B →
    rk (A.tens B) = rk A * rk B

structure Realises (R : Set Site) (𝒜 : ∀ {ι : Type} [Finite ι], N.Sub ι → Prop) (φ : ∀ {ι : Type} [Finite ι], N.Sub ι → Ω.Sub ι) : Prop where
  map_perm {ι : Type} [Finite ι] {A : N.Sub ι} {g : Perm Site} : 𝒜 A → (∀ s ∈ R, g s = s) → φ (perm g A) = perm g (φ A)
  on {ι : Type} [Finite ι] {A : N.Sub ι} {S} : 𝒜 A → On (R ∪ S) A → On S (φ A)
  rk_eq {ι : Type} [Finite ι] {A : N.Sub ι} : 𝒜 A → rk (φ A) = rk A
  map_sup {ι : Type} [Finite ι] {A B : N.Sub ι} : 𝒜 A → 𝒜 B → 𝒜 (A ⊔ B) → 𝒜 (A ⊓ B) → φ (A ⊔ B) = φ A ⊔ φ B
  le_comap {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {A : N.Sub ι} {B} : 𝒜 A → 𝒜 B → A ≤ comap f B → φ A ≤ (φ B).comap f

theorem Realises.exists_fEmb {φ : ∀ {ι : Type} [Finite ι], N.Sub ι → Ω.Sub ι} (h : Realises R @𝒜 @φ) (c : R.Countable) (e : PartialRankEmbedding (On Rᶜ : Class L) N)
    (m : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, On Rᶜ X → 𝒜 (e X))
    (hp : ∀ {ι : Type} [Finite ι] {X : L.Sub ι} {g : Perm Site}, On Rᶜ X → (∀ s ∈ R, g s = s) → e (perm g X) = perm g (e X)) :
    ∃ τ : SitedFieldEmbedding L Ω, ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, On Rᶜ X → τ X = φ (e X) := by
  obtain ⟨ψ, q⟩ := exists_pEmb_of_sup (P := On Rᶜ) (fun X => φ (e X)) (fun x => (h.rk_eq (m x)).trans (e.rk_eq x))
    (fun x y l => h.le_comap (m x) (m y) ((e.mono x ((On _).comap y) l).trans (e.map_comap _ y).le)) fun x y => (congrArg _ (e.map_sup x y)).trans
      (h.map_sup (m x) (m y) (e.map_sup x y ▸ m ((On _).sup x y)) (e.map_inf x y ▸ m ((On _).inf x y)))
  obtain ⟨τ, r⟩ := exists_fEmb_of_off c ψ (fun x => q x ▸ h.on (m x) (by simp)) fun {ι _ X g} x f => by
    rw [q x, q (by simpa only [g.image_compl, Site.image_of_fix f] using On.image x g), hp x f, h.map_perm (m x) f]
  exact ⟨τ, fun x => (r x).trans (q x)⟩

def Tight (𝒜 : ∀ {ι : Type} [Finite ι], N.Sub ι → Prop) (X : N.Sub κ) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃A : N.Sub ι⦄, 𝒜 A → Indep A X → rk (A.tens X) = rk A * rk X

namespace IsCommutative
variable (h : IsCommutative ∅ @𝒜) {A : N.Sub ι} {X : N.Sub κ}
include h

theorem le (a : 𝒜 A) : Indep A X → rk (A.tens X) ≤ rk A * rk X := fun ⟨_, x, y⟩ => h.sparse a (On.inr x) (On.inr y)

theorem tight_of (Y : N.Sub ι) (k : ∀ {ι : Type} [Finite ι] {A : N.Sub ι}, 𝒜 A → Indep A Y → rk A * rk X ≤ rk (A.tens X)) : Tight @𝒜 X := by
  refine fun _ _ A a i => (h.le a i).antisymm ?_
  obtain ⟨S, T, s, t, d, o, x⟩ := i.exists_countable
  obtain ⟨U, u, y⟩ := exists_on Y
  obtain ⟨g, f, off⟩ := exists_copy t s u d.symm
  rw [← (perm g).rk_eq (A.tens X), perm_tens, On.fixed x f]
  simpa using k (h.perm_mem a (by simp)) (On.indep (On.image o g) y off.symm)

def tight : Class N where
  Mem := Tight @𝒜
  top := by simp [Tight, mul_comm]
  inf {κ _ X Y} x y := h.tight_of (X.prod Y) fun {ι _ A} a i => by
    have i₁ : Indep A X := by rw [← map_fst_prod X Y]; exact ((Apart A).map i.symm).symm
    have i₂ : Indep A Y := by rw [← map_snd_prod X Y]; exact ((Apart A).map i.symm).symm
    have m := rk_sup_add_inf (A.tens X) (A.tens Y)
    rw [← tens_inf, inf_idem, x a i₁, y a i₂] at m
    have := (rk_mono (sup_le (tens_mono le_rfl le_sup_left) (tens_mono le_rfl le_sup_right))).trans (h.le a (i₁.sup_right i₂))
    linear_combination this - m + rk A * rk_sup_add_inf X Y
  map {κ μ _ _ f X} x := h.tight_of X fun {ι _ A} a i => by
    have k : rk (A.tens X ⊓ ker (f.right ι)) ≤ rk (A.tens (X ⊓ ker f)) := by simp [tens, right_inf, right_comap, inf_assoc]
    have m : rk ((A.tens X).map (f.right ι)) ≤ rk (A.tens (X.map f)) :=
      rk_mono (le_inf (map_le_iff.2 (inf_le_left.trans (left_le_comap A f))) (by rw [right_map]; exact map_mono _ inf_le_right))
    linear_combination k + m + h.le a (X := X ⊓ ker f) (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) - rk_exact (f.right ι) (A.tens X) - x a i + rk A * rk_exact f X
  comap {κ μ _ _ f X} x := h.tight_of X fun {ι _ A} a i => by
    have k := excess_comap_le₄ (f.right ι) (A.tens (map f ⊤ ⊔ X)) (A.tens X)
    have e (Y : N.Sub μ) : A.left κ ⊓ (A.tens Y).comap (f.right ι) = A.tens (Y.comap f) := by
      rw [tens, comap_inf, ← inf_assoc, inf_eq_left.2 (left_le_comap A f), ← right_comap, tens]
    have l : A.left κ ≤ (A.tens (map f ⊤ ⊔ X)).comap (f.right ι) := by
      rw [← inf_eq_left, e, top_unique (map_le_iff.1 (le_sup_left (a := map f ⊤) (b := X))), tens_top]
    replace k := (excess_mono₃ l le_rfl).trans k
    rw [excess_eq_rank_sub_rank_inf₂, e, excess_of_ge₂ (tens_mono le_rfl le_sup_right), rk_left, x a i] at k
    rw [rk_comap, exc]
    linear_combination k + h.le a (X := map f ⊤ ⊔ X) (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left]))))))))

theorem specialise {Z : N.Sub Unit} (o : On ∅ Z) (n : Z ≠ ⊤) (z : Tight @𝒜 Z) :
    ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (φ : ∀ {ι : Type} [Finite ι], N.Sub ι → Ω.Sub ι), Realises ∅ @𝒜 @φ ∧
      ∀ {ι : Type} [Finite ι] {A B : N.Sub ι}, 𝒜 A → 𝒜 B → A ≤ B ⊔ Z.pow ι → φ A ≤ φ B := by
  let T : Class N := tight h
  have st {ι : Type} [Finite ι] (g) {X : N.Sub ι} (x : T X) : T (perm g X) := fun _ _ A a i => by
    rw [← (perm g⁻¹).rk_eq, perm_tens]; simpa using x (h.perm_mem (g := g⁻¹) a (by simp)) (by simpa using i.perm g⁻¹)
  let _ := T.stableClassSited st
  have m {ι : Type} [Finite ι] {A : N.Sub ι} (a : 𝒜 A) : T A := fun _ _ _ b ⟨_, x, y⟩ => h.rk_tens b a (On.inr x) (On.inr y)
  have free {ι : Type} [Finite ι] {A : N.Sub ι} (a : 𝒜 A) : Free (T.toLin A (m a)) := fun _ _ X ⟨S, x, y⟩ => by
    rw [← T.rk_incl]; simpa [tens] using T.incl_mem X a ⟨S, (T.on_incl @st).2 x, (T.on_incl @st).2 y⟩
  let S : Subquot T.lin Unit := ⟨T.toLin Z z, ⊤, lt_top_iff_ne_top.2 fun e => n (congrArg (T.incl ·) e)⟩
  have hb : On ∅ S.bot := (T.on_incl @st).1 o
  let _ := subquotSited S hb (Class.top _)
  obtain ⟨Ω, _, _, ψ, good⟩ := exists_good_field S.lin
  replace good := good.comp (good_subquot S hb (Class.top _) (.inr rfl))
  refine ⟨Ω, ‹_›, ‹_›, fun A => ψ.comp S.lax (T.retract A), ⟨fun a _ => ?_, fun a o => ?_, fun a => ?_, fun a b s i => ?_, fun a b l => ?_⟩,
    fun {ι _ A B} a b l => ?_⟩ <;> beta_reduce <;> rw [T.retract_apply (m a)]
  · rw [T.retract_apply (st _ (m a))]; exact good.map_perm _ (T.toLin _ (m a))
  · exact good.on ((T.on_incl @st).1 (by simpa using o))
  · exact good.rk_eq (free a)
  · rw [T.retract_apply (m b), T.retract_apply (m s)]
    have := good.map_sup (free a) (free b) (by exact free s) (by exact free i)
    exact this
  · rw [T.retract_apply (m b)]; exact Lax.le_comap _ l
  · rw [T.retract_apply (m b)]; exact ψ.mono (S.raise_le_iff.1 (T.incl_le_iff.1 (by simpa [S.raise_lax, show S.top = ⊤ from rfl] using! l)))

end IsCommutative

theorem IsCommutative.exists_realises (h : IsCommutative R @𝒜) (c : R.Countable) :
    ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (φ : ∀ {ι : Type} [Finite ι], N.Sub ι → Ω.Sub ι), Realises R @𝒜 @φ := by
  obtain ⟨M, _, i, b, hide⟩ := exists_hides N c
  let ℬ {ι : Type} [Finite ι] (Y : M.Sub ι) := ∃ U : Set Site, U.Countable ∧ ∀ g : Perm Site, Disjoint R (g '' U) → ∃ A, 𝒜 A ∧ b A = perm g Y
  have m {ι : Type} [Finite ι] {A : N.Sub ι} (a : 𝒜 A) : ℬ (b A) := by
    obtain ⟨T, t, d, o⟩ := exists_on_union R A
    refine ⟨T, t, fun g off => ?_⟩
    obtain ⟨k, f, e⟩ := Site.exists_glue₂ c t 1 g d (by simpa using off)
    exact ⟨_, h.perm_mem a f, (hide.map_perm A f).trans (On.congr (hide.onSub o) e)⟩
  have move {ι κ : Type} [Finite ι] [Finite κ] {A : N.Sub ι} {B : N.Sub κ} {X Y g S} (e : b A = perm g X) (e' : b B = perm g Y)
      (x : On (∅ ∪ S) X) (y : On (∅ ∪ Sᶜ) Y) :
      On (R ∪ g '' S) A ∧ On (R ∪ (g '' S)ᶜ) B ∧ rk (X.tens Y) = rk (A.tens B) ∧ rk X = rk A ∧ rk Y = rk B := by
    rw [← hide.on_iff c, ← hide.on_iff c, ← g.image_compl, ← b.rk_eq, ← b.rk_eq, ← b.rk_eq, ← (perm g).rk_eq (X.tens Y)]
    simpa [tens, e, e'] using And.intro x y
  have k : IsCommutative ∅ @ℬ := by
    refine ⟨fun {_ _ _ g} ⟨U, u, p⟩ _ => ⟨_, u.image g, fun k d => by simpa [perm_mul] using p (k * g) (by rwa [Perm.coe_mul, Set.image_comp])⟩, ?_, ?_⟩
    · rintro ι _ X ⟨U, u, p⟩ κ _ Y S x y
      obtain ⟨V, v, o⟩ := exists_on Y
      obtain ⟨g, d⟩ := Site.exists_disjoint (u.union v) c
      rw [Set.image_union, Set.disjoint_union_right] at d
      obtain ⟨A, a, e⟩ := p g d.1; obtain ⟨B, e'⟩ := hide.onto (On.compl (On.image o g) d.2)
      obtain ⟨x, y, q⟩ := move e e' x y
      simpa only [q] using h.sparse a x y
    · rintro ι κ _ _ X Y S ⟨U, u, p⟩ ⟨V, v, p'⟩ x y
      obtain ⟨g, d⟩ := Site.exists_disjoint (u.union v) c
      rw [Set.image_union, Set.disjoint_union_right] at d
      obtain ⟨A, a, e⟩ := p g d.1; obtain ⟨B, a', e'⟩ := p' g d.2
      obtain ⟨x, y, q⟩ := move e e' x y
      simpa only [q] using h.rk_tens a a' x y
  obtain ⟨Ω, _, _, φ, r, -⟩ := k.specialise (Z := ⊥) (by simp) (ne_of_apply_ne rk (by simp)) (by simp [Tight])
  exact ⟨Ω, _, ‹_›, fun A => φ (b A), fun a f => by rw [hide.map_perm _ f, r.map_perm (m a) (by simp)], fun a o => r.on (m a) (On.inr (hide.onSub o)),
    fun a => (r.rk_eq (m a)).trans (b.rk_eq _), fun a a' s i => by
      simpa using r.map_sup (m a) (m a') (by simpa using m s) (by simpa using m i),
    fun a a' l => r.le_comap (m a) (m a') (b.le_comap l)⟩

end

theorem IsCommutative.evaluate [Tensor N] (h : IsCommutative R @𝒜) (c : R.Countable) :
    ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (j : SitedFieldEmbedding N Ω) (φ : ∀ {ι : Type} [Finite ι], N.Sub ι → Ω.Sub ι),
      Realises R (fun A => 𝒜 A ∨ On Rᶜ A) @φ ∧ ∀ {ι : Type} [Finite ι] {X : N.Sub ι}, On Rᶜ X → j X = φ X := by
  have ind {ι κ : Type} [Finite ι] [Finite κ] {A : N.Sub ι} {B : N.Sub κ} {S} (a : On Rᶜ A) (x : On (R ∪ S) A) (y : On (R ∪ Sᶜ) B) : Indep A B :=
    On.indep (On.inter a x) y (by grind)
  have k : IsCommutative R fun {ι} _ (A : N.Sub ι) => 𝒜 A ∨ On Rᶜ A :=
    ⟨fun {_ _ _ g} a f => a.imp (h.perm_mem · f) fun x => by simpa only [g.image_compl, Site.image_of_fix f] using On.image x g,
      fun a => a.elim h.sparse fun a _ _ _ _ x y => (GaussianFoundations.rk_tens (ind a x y)).le, fun a b x y => a.elim
        (fun a => b.elim (h.rk_tens a · x y) fun b => GaussianFoundations.rk_tens (ind b y (by simpa)).symm) fun a => GaussianFoundations.rk_tens (ind a x y)⟩
  obtain ⟨Ω, _, _, φ, r⟩ := k.exists_realises c
  obtain ⟨j, e⟩ := r.exists_fEmb c (.id _) .inr fun _ _ => rfl
  exact ⟨Ω, _, ‹_›, j, φ, r, e⟩

theorem specialise {A B : Lin} [Tensor A] [Tensor B] [Sited N] (α : SitedFieldEmbedding A N) (β : SitedFieldEmbedding B N) {Z : N.Sub Unit} (o : On ∅ Z) (n : Z ≠ ⊤)
    (h : ∀ (ι κ : Type) [Finite ι] [Finite κ] (S) (X : A.Sub ι) (Y : B.Sub κ), On S X → On Sᶜ Y → rk ((α X).tens (β Y)) = rk X * rk Y)
    (a : ∀ (ι : Type) [Finite ι] (X : A.Sub ι), rk (α X ⊓ Z.pow ι) = rk X * rk Z)
    (b : ∀ (ι : Type) [Finite ι] (Y : B.Sub ι), rk (β Y ⊓ Z.pow ι) = rk Y * rk Z) :
    ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (α' : SitedFieldEmbedding A Ω) (β' : SitedFieldEmbedding B Ω), ∀ {ι : Type} [Finite ι] (X : A.Sub ι) (Y : B.Sub ι),
      (α X ≤ β Y ⊔ Z.pow ι → α' X ≤ β' Y) ∧ (β Y ≤ α X ⊔ Z.pow ι → β' Y ≤ α' X) := by
  have sp {A : Lin} [Tensor A] (α : SitedFieldEmbedding A N) {ι : Type} [Finite ι] (X : A.Sub ι) : Sparse ∅ (α X) :=
    .of_field (by simp) (α.toPartialRankEmbedding _) (A := X) (by simp) (by simp)
  have self {A : Lin} [Tensor A] (α : SitedFieldEmbedding A N) {ι κ : Type} [Finite ι] [Finite κ] {S} {X : A.Sub ι} {Y : A.Sub κ} (x : On S X) (y : On Sᶜ Y) :
      rk ((α X).tens (α Y)) = rk X * rk Y := by rw [← Tensor.rk_tens x y, ← α.rk_eq]; simp [tens]
  have k : IsCommutative ∅ fun {ι} _ (C : N.Sub ι) => (∃ X, α X = C) ∨ ∃ Y, β Y = C := by
    refine ⟨?_, by rintro ι _ _ (⟨X, rfl⟩ | ⟨X, rfl⟩) <;> apply sp, ?_⟩
    · rintro ι _ _ g (⟨X, rfl⟩ | ⟨X, rfl⟩) -; exacts [.inl ⟨_, α.map_perm ..⟩, .inr ⟨_, β.map_perm ..⟩]
    rintro ι κ _ _ _ _ S (⟨X, rfl⟩ | ⟨X, rfl⟩) (⟨Y, rfl⟩ | ⟨Y, rfl⟩) <;> simp only [Set.empty_union, SitedFieldEmbedding.on_iff, Emb.rk_eq] <;> intro x y
    exacts [self α x y, h _ _ S _ _ x y, by rw [← tens_comm, rk_reindex, h _ _ _ _ _ y (by simpa), mul_comm], self β x y]
  obtain ⟨Ω, _, _, φ, r, le⟩ := k.specialise o n (by
    rintro ι _ _ (⟨X, rfl⟩ | ⟨X, rfl⟩) - <;> rw [← rk_reindex (.prodPUnit ι), tens_unit] <;> simp [a, b])
  obtain ⟨α', e⟩ := r.exists_fEmb (by simp) (α.toPartialRankEmbedding _) (by simp) (by simp)
  obtain ⟨β', e'⟩ := r.exists_fEmb (by simp) (β.toPartialRankEmbedding _) (by simp) (by simp)
  refine ⟨Ω, _, ‹_›, α', β', fun X Y => ?_⟩
  rw [e (by simp), e' (by simp)]; exact ⟨le (by simp) (by simp), le (by simp) (by simp)⟩

end GaussianFoundations.Galois
end
end

-- Galois/Cocycle/Specialisation.lean
section
noncomputable section
namespace GaussianFoundations.Galois.Label
open Lin.Sub MeasureTheory Filter Topology Set
variable {L : Lin} [Tensor L] {T U G : Type} [MeasurableSpace T] [MeasurableSpace U] [MeasurableSpace G] {u : Label L T} {Y : L.Sub Unit}
  {R S : Set Site} {π : Equiv.Perm Site}

theorem exists_measure (h : u.Inv Y) : ∃ ν : Measure T, IsFiniteMeasure ν ∧ ∀ V, MeasurableSet V → ν.real V = rk (u V ⊓ Y) := by
  have a : IsSetRing {V : Set T | MeasurableSet V} := ⟨.empty, fun _ _ => .union, fun _ _ => .diff⟩
  let c := a.addContent_of_union (fun V => ENNReal.ofReal (rk (u V ⊓ Y))) (by simp) fun {V W} v w d => by
    have := (h V v).inf_union v w d
    simp only [pow_unit, inf_comm Y] at this
    rw [← ENNReal.ofReal_add (by simp) (by simp), ← rk_sup_add_inf, ← inf_inf_distrib_right, ← u.inter v w]; simp [d.inter_eq, this]
  have z ⦃V : ℕ → Set T⦄ (v : ∀ n, MeasurableSet (V n)) (anti : Antitone V) (em : ⋂ n, V n = ∅) : Tendsto (fun n => c (V n)) atTop (𝓝 0) := by
    have := u.tendsto v .empty fun t => let ⟨n, h⟩ := iInter_eq_empty_iff.1 em t; (eventually_ge_atTop n).mono fun m l => iff_false_intro (h ∘ (anti l ·))
    simpa using! ENNReal.tendsto_ofReal ((continuous_rk.tendsto _).comp (this.inf_nhds (tendsto_const_nhds (x := Y))))
  let ν := Measure.ofMeasurable (fun V _ => c V) addContent_empty fun V v =>
    addContent_iUnion_eq_sum_of_tendsto_zero a c (fun _ _ => ENNReal.ofReal_ne_top) z v (.iUnion v)
  have e {V} (v : MeasurableSet V) : ν V = .ofReal (rk (u V ⊓ Y)) := Measure.ofMeasurable_apply V v
  exact ⟨ν, ⟨by simp [e]⟩, fun V v => by simp [Measure.real, e v]⟩

def IsIndependentOfLabel (u : Label L T) (Y : L.Sub Unit) : Prop := ∀ V, rk (u V ⊓ Y) = rk (u V) * rk Y

theorem fair_of_rk_inf_eq_mul (h : ∀ V, MeasurableSet V → rk (u V ⊓ Y) = rk (u V) * rk Y) : u.IsIndependentOfLabel Y := fun V => by
  by_cases m : MeasurableSet V <;> simp [h, m, junk]

theorem fair_of_fair_fst_snd {w : Label L (T × U)} (i : w.Inv Y) (h : ∀ V, (w.map Prod.fst).IsIndependentOfLabel (w.map Prod.snd measurable_snd V ⊓ Y))
    (h' : ∀ V, (w.map Prod.fst).IsIndependentOfLabel (w.map Prod.snd measurable_snd V)) (k : (w.map Prod.snd).IsIndependentOfLabel Y) : w.IsIndependentOfLabel Y := by
  obtain ⟨ν, _, e⟩ := exists_measure i
  have : ν = (rk Y).toNNReal • w.law := Measure.ext_prod fun {V W} v m => by
    rw [← measureReal_eq_measureReal_iff, e _ (v.prod m), measureReal_nnreal_smul_apply, ← w.rk_eq (v.prod m), Set.prod_eq,
      w.inter (measurable_fst v) (measurable_snd m), ← w.map_apply (m := measurable_fst) v, ← w.map_apply (m := measurable_snd) m, inf_assoc, h, h', k]
    simp; ring
  exact fair_of_rk_inf_eq_mul fun V v => by simp [← e V v, this, w.rk_eq v, mul_comm]

structure Generic (u : Label L T) (R S : Set Site) : Prop where
  shared : R.Countable
  countable : S.Countable
  disjoint : Disjoint R S
  on : u.In (On (R ∪ S))
  exists_class : ∃ P : Class L, (∀ k : Equiv.Perm Site, (∀ s ∈ R, k s = s) → Disjoint S (k '' S) → (u.image (perm k)).In P) ∧
    ∀ Y, P Y → u.Inv Y ∧ u.IsIndependentOfLabel Y

theorem Generic.exists_classes (h : u.Generic R S) : ∃ P : Equiv.Perm Site → Class L, (∀ k k' : Equiv.Perm Site, (∀ s ∈ R, k s = s) →
    (∀ s ∈ R, k' s = s) → Disjoint (k '' S) (k' '' S) → (u.image (perm k')).In (P k)) ∧
      ∀ k, (P k).Closed ∧ ∀ Y, P k Y → (u.image (perm k)).Inv Y ∧ (u.image (perm k)).IsIndependentOfLabel Y := by
  obtain ⟨P, m, f⟩ := h.exists_class
  refine ⟨fun k => (P.image (perm k).toHom).closure, fun k k' a b d V => Class.le_closure _ ⟨_, m (k⁻¹ * k') ?_ ?_ V, by simp [perm_mul]⟩,
    fun k => ⟨Class.closed_closure _, fun Y y => Class.closure_induction (p := fun Y => _ ∧ IsIndependentOfLabel _ Y) y ((closed_inv _ _).and ?_) ?_⟩⟩
  · simp +contextual [Equiv.symm_apply_eq, a, b]
  · rwa [← disjoint_image_iff k.injective, image_image, show (fun s => k ((k⁻¹ * k') s)) = k' by simp]
  · simp only [IsIndependentOfLabel, ofPred_forall]; exact isClosed_iInter fun _ => isClosed_eq (by (have mathRule0 := @GaussianFoundations.continuous_rk.{0}; fun_prop)) (by (have mathRule0 := @GaussianFoundations.continuous_rk.{0}; fun_prop))
  · rintro _ ⟨Y, y, rfl⟩
    exact ⟨(inv_image _).2 (f Y y).1, fun V => by simpa only [image_apply, ← Hom.map_inf, Emb.rk_eq] using (f Y y).2 V⟩

inductive Events (u : Label L T) (R : Set Site) : ∀ {ι : Type}, L.Sub ι → Prop
  | mk (k : Equiv.Perm Site) (V) : (∀ s ∈ R, k s = s) → Events u R (perm k (u V))

theorem Generic.isCommutative (h : u.Generic R S) : IsCommutative R fun A => u.Events R A := by
  obtain ⟨P, m, f⟩ := h.exists_classes
  have fix {g k : Equiv.Perm Site} (a : ∀ s ∈ R, g s = s) (b : ∀ s ∈ R, k s = s) : ∀ s ∈ R, (g * k) s = s := by simp +contextual [a, b]
  have off {k : Equiv.Perm Site} (a : ∀ s ∈ R, k s = s) : Disjoint R (k '' S) := by
    simpa only [Site.image_of_fix a] using (disjoint_image_iff k.injective).2 h.disjoint
  have im (g k : Equiv.Perm Site) : (g * k) '' S = g '' (k '' S) := image_comp g k S
  constructor
  · rintro _ _ _ g ⟨k, V, a⟩ b; rw [← perm_mul]; exact ⟨_, V, fix b a⟩
  · rintro _ _ _ ⟨k, V, a⟩
    refine .of_copies h.shared (h.countable.image k) (off a) fun g c n j => ?_
    simpa [perm_mul, inf_comm, mul_comm] using ((f (g n * k)).2 _ (Class.sorted (j := n) (k := j) _ fun i l =>
      m _ (g i * k) (fix (c.fix n) a) (fix (c.fix i) a) (by rw [im, im]; exact c.pairwise l.ne') V)).2 V
  · rintro _ _ _ _ _ _ A ⟨k, V, a⟩ ⟨k', V', b⟩ x y
    replace x : On (R ∪ k '' S ∩ A) (perm k (u V)) := On.mono (On.inter x (On.copy (h.on V) a)) (by grind)
    replace y : On (R ∪ k' '' S \ A) (perm k' (u V')) := On.mono (On.inter y (On.copy (h.on V') b)) (by grind)
    have c (k : Equiv.Perm Site) := h.countable.image k
    obtain ⟨g, p, d⟩ := Site.exists_move_off (h.shared.union ((c k).mono (inter_subset_left (t := A)))) (c k) ((c k').mono (sdiff_subset (t := A)))
      (((off b).mono_right sdiff_subset).union_left (disjoint_sdiff_right.mono_left inter_subset_right))
    have a' := fix (fun s h => p s (.inl h)) a
    obtain ⟨g', p', d'⟩ := Site.exists_move_off (h.shared.union ((c k').mono (sdiff_subset (t := A)))) (c k') (c (g * k))
      ((off a').union_left (im .. ▸ d))
    rw [← rk_reindex (.prodPUnit _), tens_unit, pow_unit]
    simpa only [image_apply, perm_mul, On.fixed x p, On.fixed y p'] using
      ((f _).2 _ (m _ _ a' (fix (fun s h => p' s (.inl h)) b) (im g' k' ▸ d') V')).2 V

theorem Generic.exists_value (h : u.Generic R S) : ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (j : SitedFieldEmbedding L Ω) (v : Label Ω T), ∀ V,
    (On Rᶜ (u V) → j (u V) = v V) ∧ (∀ A, On (R ∪ A) (u V) → On A (v V)) ∧
      ∀ (k : Equiv.Perm Site) V', (∀ s ∈ R, k s = s) → u V' = perm k (u V) → v V' = perm k (v V) := by
  obtain ⟨Ω, _, c, j, φ, r, e⟩ := h.isCommutative.evaluate h.shared
  have m V : u.Events R (u V) ∨ On Rᶜ (u V) := .inl (by simpa using Events.mk (u := u) (R := R) 1 V (by simp))
  refine ⟨Ω, _, c, j, ⟨fun V => φ (u V), u.law, u.prob, fun a b => ?_, fun a => (r.rk_eq (m _)).trans (u.rk_eq a), fun a => ?_⟩,
    fun V => ⟨e, fun _ => r.on (m V), fun k V' f e => (congrArg φ e).trans (r.map_perm (m V) f)⟩⟩
  · rw [u.union a b]; exact r.map_sup (m _) (m _) (u.union a b ▸ m _) (u.inter a b ▸ m _)
  · rw [← rk_eq_zero, r.rk_eq (m _), u.junk a, rk_bot]

variable [Complete L] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] [SecondCountableTopology G] {a c x : Label L G}

theorem rk_mul_inf [a.law.IsMulRightInvariant] (o : a.In (On S)) (o' : c.In (On Sᶜ)) (y : On Sᶜ Y) (i : c.Inv Y) {V} (v : MeasurableSet V) :
    rk ((a * c) V ⊓ Y) = a.law.real V * rk Y := by
  have j V V' : Indep (a V) (c V') := On.indep_compl (o V) (o' V')
  have e := map_mul_map (u := a.prod c j) (m := measurable_fst) (k := measurable_snd)
  rw [prod_fst, prod_snd] at e
  obtain ⟨ν, _, n⟩ := exists_measure i
  have m := measurable_mul v
  rw [e, map_apply _ v, ((a.hasIntegral_prod c j m).inf (hasIntegral_on o y)).rk_eq]
  simp only [← n _ (measurable_prodMk_left m), Measure.real]
  rw [integral_toReal (measurable_measure_prodMk_left m).aemeasurable (by simp), ← Measure.prod_apply m, Measure.prod_apply_symm m]
  simp [preimage_preimage, ← measureReal_def, n]

theorem law_mul [a.law.IsMulRightInvariant] (o : a.In (On S)) (o' : c.In (On Sᶜ)) : (a * c).law = a.law := Measure.ext fun V v => by
  rw [← measureReal_eq_measureReal_iff, ← rk_eq _ v]; simpa using rk_mul_inf o o' (On _).top c.Inv.top v

theorem fair_mul_of_isMulRightInvariant [a.law.IsMulRightInvariant] (o : a.In (On S)) (o' : c.In (On Sᶜ)) (y : On Sᶜ Y) (i : c.Inv Y) : (a * c).IsIndependentOfLabel Y :=
  fair_of_rk_inf_eq_mul fun V v => by rw [rk_mul_inf o o' y i v, rk_eq _ v, law_mul o o']

variable [CompactSpace G]

theorem Generic.exists_pair (h : x.Generic R S) (f : ∀ s ∈ R, π s = s) (d : Disjoint S (π '' S)) :
    ∃ w : Label L (G × G), w.map Prod.fst = x ∧ w.map Prod.snd = x.image (perm π) ∧ w.Generic R (S ∪ π '' S) := by
  obtain ⟨P, m, p⟩ := h.exists_classes
  have p₁ := (p 1).2; rw [image_one] at p₁
  have m₁ := m 1 π (by simp) f (by simpa using d)
  obtain ⟨w, e, e'⟩ := Commute.exists_joint (u := x) (v := x.image (perm π)) fun V => (p₁ _ (m₁ V)).1
  refine ⟨w, e, e', h.shared, h.countable.union (h.countable.image π), h.disjoint.union_right ?_,
    in_of_coordinates (On.closed _) (e ▸ h.on.subset (by grind)) (e' ▸ fun V => On.mono (On.copy (h.on V) f) (by grind)),
    P 1 ⊓ P π, fun k a d => ?_, fun Y y => ?_⟩
  · simpa only [Site.image_of_fix f] using (disjoint_image_iff π.injective).2 h.disjoint
  · have b : ∀ s ∈ R, (k * π) s = s := by simp +contextual [a, f]
    simp only [image_union, disjoint_union_left, disjoint_union_right, ← image_comp] at d
    refine in_of_coordinates ((p 1).1.inf (p π).1) ?_ ?_
    · rw [← image_map, e]; exact fun V => ⟨m 1 k (by simp) a (by simpa using d.1.1) V, m π k f a d.1.2 V⟩
    · rw [← image_map, e', perm_perm]; exact fun V => ⟨m 1 _ (by simp) b (by simpa using d.2.1) V, m π _ f b d.2.2 V⟩
  · have k := (p π).2 Y y.2
    rw [← e'] at k m₁; subst e
    have i := inv_of_coordinates (p₁ Y y.1).1 k.1
    exact ⟨i, fair_of_fair_fst_snd i (fun V => (p₁ _ ((P 1).inf (m₁ V) y.1)).2) (fun V => (p₁ _ (m₁ V)).2) k.2⟩

theorem Generic.exists_solution (h : x.Generic R S) (f : ∀ s ∈ R, π s = s) (d : Disjoint S (π '' S)) (o : (x * (x.image (perm π))⁻¹).In (On Rᶜ)) :
    ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (j : SitedFieldEmbedding L Ω) (u : Label Ω G),
      u.In (On S) ∧ u * (u.image (perm π))⁻¹ = (x * (x.image (perm π))⁻¹).image j.toEmb := by
  obtain ⟨w, rfl, e, g⟩ := h.exists_pair f d
  obtain ⟨Ω, _, c, j, v, k⟩ := g.exists_value
  have e' : v.map Prod.snd = (v.map Prod.fst).image (perm π) := ext fun V m => by
    simpa [m] using (k _).2.2 π (Prod.snd ⁻¹' V) f (by simpa [m] using Label.ext_iff.1 e V m)
  refine ⟨Ω, _, c, j, v.map Prod.fst, in_of_measurable _ fun V m => by simpa [m] using (k _).2.1 S (by simpa [m] using h.on V), ?_⟩
  simp only [← e, ← e', inv_map, map_mul_map] at o ⊢
  exact ext fun V m => by simpa [m] using ((k _).1 (by simpa [m] using o V)).symm

end GaussianFoundations.Galois.Label
end
end

-- Galois/Cocycle/Solution.lean
section
noncomputable section
namespace GaussianFoundations.Galois.Label
open Lin.Sub MeasureTheory Filter Topology Set
variable {L Ω : Lin} [Tensor L] [Tensor Ω] {T G : Type} [MeasurableSpace T] [MeasurableSpace G] {S : Set Site} {g π : Equiv.Perm Site}

theorem map_congr_ae {w : Label L T} {f f' : T → G} {m m'} (e : f =ᵐ[w.law] f') : w.map f m = w.map f' m' := ext fun V v => by
  rw [map_apply _ v, map_apply _ v, ← dist_eq_zero, w.dist_eq (m v) (m' v), measureReal_eq_zero_iff, measure_symmDiff_eq_zero_iff]
  exact e.preimage V

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] [SecondCountableTopology G] {a b c u u' : Label L G}

theorem IsMul.image (φ : Emb L Ω) : IsMul a b c → IsMul (a.image φ) (b.image φ) (c.image φ) := by
  rintro ⟨w, rfl, rfl, rfl⟩; exact ⟨w.image φ, by simp [image_map]⟩

theorem Solves.image (h : u.Solves c S g) (σ : SitedFieldEmbedding L Ω) : (u.image σ.toEmb).Solves (c.image σ.toEmb) S g :=
  ⟨h.1.emb σ, image_perm (u := u) σ ▸ h.2.image σ.toEmb⟩

theorem IsCocycle.image (h : c.IsCocycle S g) (σ : SitedFieldEmbedding L Ω) : (c.image σ.toEmb).IsCocycle S g :=
  ⟨h.1, h.2, h.on.emb σ, fun k l e => by simpa only [image_perm] using (h.mul k l e).image σ.toEmb⟩

theorem IsCocycle.exists_factor (h : c.IsCocycle S g) (f : ∀ s ∈ g '' S, π s = s) (d : Disjoint S (π '' S)) :
    ∃ k : Equiv.Perm Site, (∀ s ∈ S, k s = s) ∧ (∀ s ∈ S, k (g s) = π s) ∧ IsMul (c.image (perm k)) (c.image (perm π)) c := by
  obtain ⟨k, p, q⟩ := Site.exists_glue₂ h.1 (h.1.image g) 1 (π * g⁻¹) h.2 (by simpa [image_image] using d)
  replace q s (m : s ∈ S) : k (g s) = π s := by simpa using q _ ⟨s, m, rfl⟩
  exact ⟨k, p, q, by simpa using (h.mul (k⁻¹ * π) k⁻¹ fun s m => by simp [Equiv.symm_apply_eq, p s m, q s m, f _ ⟨s, m, rfl⟩]).image (perm k)⟩

variable [Complete L] [CompactSpace G]

theorem solves_iff (d : Disjoint S (g '' S)) : u.Solves c S g ↔ u.In (On S) ∧ u * (u.image (perm g))⁻¹ = c := by
  refine and_congr_right fun o => isMul_iff.trans ⟨fun h => by simpa only [h.2] using h.1.mul_inv_cancel_right, ?_⟩
  rintro rfl
  have k := o.commute (o.copy g) d
  exact ⟨k.mul_left (Commute.refl _).inv_left, k.inv_mul_cancel_right⟩

theorem Solves.isCocycle (h : u.Solves c S g) (n : S.Countable) (d : Disjoint S (g '' S)) : c.IsCocycle S g := by
  obtain ⟨o, rfl⟩ := (solves_iff d).1 h
  refine ⟨n, d, (o.subset subset_union_left).mul ((o.copy g).subset subset_union_right).inv (On.closed _), fun h k e => ?_⟩
  have e₁ := o.congr fun s m => (e s m).1
  have e₂ := o.fixed fun s m => (e s m).2.1
  have e₃ := o.congr (g := h * g) (h := k * g) fun s m => (e s m).2.2
  have c₁ := o.commute (o.copy g) d
  have c₂ := (commute_image (perm h)).2 c₁
  have c₃ := (commute_image (perm k)).2 c₁
  simp only [image_mul, image_inv, perm_perm, e₁, e₂, e₃] at c₂ c₃ ⊢
  obtain ⟨w, -, p, q, r⟩ := exists_joint₄ (.refl u) c₁ c₃ c₁ c₃ c₂
  rw [← q, ← r, ← p]; simp [isMul_iff]

variable [T2Space G]

theorem Solves.exists_eq_map (h : u.Solves c S g) (h' : u'.Solves c S g) (d : Disjoint S (g '' S)) : ∃ x : G, u' = u.map (· * x) := by
  obtain ⟨o, rfl⟩ := (solves_iff d).1 h
  have k {a b : Label L G} (x : a.In (On S)) (y : b.In (On S)) := x.commute (y.copy g) d
  have e := (isMul_iff.1 h'.2).2
  have c : u.Commute u' := e ▸ ((Commute.refl u).mul_right (k o o).inv_right).mul_right (k o h'.1)
  have fix : (u⁻¹ * u').image (perm g) = u⁻¹ * u' := by
    obtain ⟨w, -, p, q, r⟩ := exists_joint₄ (.refl u) (k o o) (k o h'.1) (k o o) (k o h'.1) ((commute_image _).2 c)
    conv_rhs => rw [← e]
    rw [image_mul, image_inv, ← q, ← r, ← p]; simp [mul_assoc]
  have s := o.inv.mul h'.1 (On.closed _)
  have : IsZeroOneMeasure (u⁻¹ * u').law := ⟨fun V v => by
    have := (On.indep (s V) (s.copy g V) d).rk_inf
    rw [fix, inf_idem, Label.rk_eq _ v] at this
    exact (IsIdempotentElem.iff_eq_zero_or_one.1 this.symm).imp (measureReal_eq_zero_iff (by simp)).1 (ENNReal.toReal_eq_one_iff _).1⟩
  let _ := TopologicalSpace.metrizableSpaceMetric G
  obtain ⟨x, l⟩ := IsZeroOneMeasure.exists_eq_dirac (μ := (u⁻¹ * u').law)
  obtain ⟨w, rfl, rfl⟩ := c.exists_joint
  rw [inv_map, map_mul_map, law_map] at l
  have : ∀ᵐ p ∂w.law, p.1⁻¹ * p.2 = x := ae_of_ae_map (f := fun p : G × G => p.1⁻¹ * p.2) (p := (· = x)) (by fun_prop) (by simp [l])
  exact ⟨x, by rw [map_map]; exact map_congr_ae (this.mono fun _ => eq_mul_of_inv_mul_eq)⟩

omit [T2Space G] in
theorem isMul_of_twist (o : u.In (On S)) (oa : a.In (On S)) (d : Disjoint S (π '' S)) (k : a.Commute c)
    (k' : c.Commute (a.image (perm π))) (e : u * (u.image (perm π))⁻¹ = a * c * (a.image (perm π))⁻¹) :
    IsMul c ((a⁻¹ * u).image (perm π)) (a⁻¹ * u) := by
  obtain ⟨c₁, e⟩ := isMul_iff.1 ((solves_iff d).2 ⟨o, e⟩).2
  have c₂ := oa.commute (oa.copy π) d
  have c₃ := oa.commute (o.copy π) d
  have c₄ : (a.image (perm π)).Commute (u.image (perm π)) :=
    (commute_image _).2 (e ▸ (((Commute.refl a).mul_right k).mul_right c₂.inv_right).mul_right c₃)
  have c₅ := c₃.inv_left.mul_left (c₁.mul_left c₄)
  rw [(c₂.mul_left k').inv_mul_cancel_right, k.inv_mul_cancel_left] at c₅
  rw [image_mul, image_inv]
  generalize u.image (perm π) = v at *; generalize a.image (perm π) = b at *
  obtain ⟨w, rfl, rfl, rfl, rfl⟩ := exists_joint₄ k c₂ c₃ k' c₅ c₄
  simp [← e, isMul_iff, mul_assoc]

theorem exists_haar {K : SubField L} (p : K.HasPackings) (n : S.Countable) : ∃ (a : Label L G) (A : Set Site),
    a.law.IsMulRightInvariant ∧ a.law.IsOpenPosMeasure ∧ a.In K.toClass ∧ A.Countable ∧ Disjoint S A ∧ a.In (On A) := by
  let _ := TopologicalSpace.metrizableSpaceMetric G
  have : IsProbabilityMeasure (Measure.haarMeasure (G := G) ⊤).inv := ⟨by simpa using Measure.haarMeasure_self (G := G) (K₀ := ⊤)⟩
  obtain ⟨a, A, l, h⟩ := p.exists_label (Measure.haarMeasure (G := G) ⊤).inv n
  exact ⟨a, A, l ▸ inferInstance, l ▸ inferInstance, h⟩

theorem IsCocycle.exists_solution (h : c.IsCocycle S g) (p : (⊤ : SubField L).HasPackings) :
    ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (j : SitedFieldEmbedding L Ω) (u : Label Ω G), u.Solves (c.image j.toEmb) S g := by
  have cR := h.1.image g
  obtain ⟨a, A, _, -, -, cA, dA, o⟩ := exists_haar (G := G) p (h.1.union cR)
  have cT := h.1.union cA
  have dS := h.2
  have dR : Disjoint (g '' S) (S ∪ A) := dS.symm.union_right (dA.mono_left subset_union_right)
  have off {k : Equiv.Perm Site} (f : ∀ s ∈ g '' S, k s = s) : Disjoint (g '' S) (k '' (S ∪ A)) := by
    simpa only [Site.image_of_fix f] using (disjoint_image_iff k.injective).2 dR
  have ox : (a * c).In (On (g '' S ∪ (S ∪ A))) := (o.subset (by grind)).mul (h.on.subset (by grind)) (On.closed _)
  have gen : (a * c).Generic (g '' S) (S ∪ A) := by
    refine ⟨cR, cT, dR, ox, c.Inv ⊓ On Aᶜ, fun k f d V => ⟨?_, ?_⟩, fun Y y =>
      ⟨inv_mul (inv_of_indep fun V => (On.indep_compl (o V) y.2).symm) y.1, fair_mul_of_isMulRightInvariant o (h.on.subset dA.subset_compl_right) y.2 y.1⟩⟩
    · obtain ⟨_, -, -, w, -, q, r⟩ := h.exists_factor f (d.mono subset_union_left (image_mono subset_union_left))
      rw [image_mul]
      refine Commute.mul_right (h.on.commute (o.copy k) ?_) (by rw [← q, ← r]; exact commute_map) V
      exact ((d.mono_left subset_union_left).union_left (off f)).mono_right (image_mono subset_union_right)
    · exact On.compl (On.copy (ox V) f) ((dA.mono_left subset_union_right).symm.union_right (d.mono_left subset_union_right))
  obtain ⟨π, f, d⟩ := exists_copy cR cT cT dR
  obtain ⟨k, k₁, k₂, m⟩ := h.exists_factor f (d.mono subset_union_left (image_mono subset_union_left))
  have oc : (c.image (perm k)).In (On (S ∪ π '' S)) := by
    simpa only [image_union, Site.image_of_fix k₁, image_image, image_congr k₂] using h.on.copy k
  have d₁ := d; have d₂ := off f; have d₃ := (disjoint_image_iff π.injective).2 (dA.mono_left subset_union_left)
  have oc' : (c.image (perm π)).In (On (π '' S ∪ g '' S)) := by simpa only [image_union, Site.image_of_fix f] using h.on.copy π
  simp only [image_union, disjoint_union_left, disjoint_union_right] at d₁ d₂ dA
  have c₁ := o.commute oc (dA.1.symm.union_right d₁.1.2)
  have c₂ := oc.commute (o.copy π) (d₁.2.1.union_left d₃)
  have e : a * c * ((a * c).image (perm π))⁻¹ = a * c.image (perm k) * (a.image (perm π))⁻¹ := by
    obtain ⟨c₃, e⟩ := isMul_iff.1 m
    obtain ⟨w, p, q, r, s⟩ := exists_joint₄ c₁ (o.commute (o.copy π) d₁.2.2) (o.commute oc' (d₁.1.2.union_right dA.2.symm)) c₂ c₃
      ((o.copy π).commute oc' (d₃.union_left d₂.2).symm)
    rw [image_mul]; nth_rw 1 [← e]; rw [← q, ← r, ← s, ← p]; simp [mul_assoc]
  obtain ⟨Ω, _, _, j, u, ou, q⟩ := gen.exists_solution f d <| e ▸ ((o.subset dA.2.subset_compl_left).mul
    (oc.subset (dS.symm.union_right d₂.1).subset_compl_left) (On.closed _)).mul ((o.copy π).subset d₂.2.subset_compl_left).inv (On.closed _)
  have oa := (o.emb j).subset (subset_union_right (s := S))
  have r := isMul_of_twist ou oa d ((commute_image _).2 c₁) (image_perm (u := a) j ▸ (commute_image _).2 c₂)
    (by rw [q, e, image_mul, image_mul, image_inv, image_perm (u := a)])
  have ov := oa.inv.mul ou (On.closed _)
  generalize (a.image j.toEmb)⁻¹ * u = v at r ov
  have ov' : v.In (On (S ∪ π '' (S ∪ A))) :=
    (isMul_iff.1 r).2 ▸ ((oc.emb j).subset (by gcongr; simp)).mul ((ov.copy π).subset subset_union_right) (On.closed _)
  replace ov : v.In (On S) := fun V => On.mono (On.inter (ov V) (ov' V)) fun s m => m.2.resolve_right (d.notMem_of_mem_left m.1)
  refine ⟨Ω, _, ‹_›, j, v, ov, ?_⟩
  simpa [image_perm, ov.fixed (g := k⁻¹) fun s m => k.symm_apply_eq.2 (k₁ s m).symm,
    ov.congr (g := k⁻¹ * π) (h := g) fun s m => k.symm_apply_eq.2 (k₂ s m).symm] using r.image (perm k⁻¹)

end GaussianFoundations.Galois.Label
end
end

-- Galois/NormalBasis/Refinement.lean
section
noncomputable section
namespace GaussianFoundations.Galois.Action
open Lin.Sub Filter Topology Set Metric MeasureTheory Galois.Normal
variable {L : Lin} [Tensor L] [Complete L] {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] {ρ : Action G L}
  {ε ε' η : ℝ} {O : Set G} {B P : L.Sub Unit}

theorem exists_piece (r : ρ.fixed.Rich) (m : O ∈ 𝓝 1) (X Y : L.Sub Unit) (p : 0 < η) :
    ∃ B, (ρ.Tame B ∧ B ≤ ρ.span O Y) ∧ rk B ≤ exc Y X + η ∧ exc (Y ⊔ X) (B ⊔ X) ≤ η := by
  obtain ⟨C, -, a, b⟩ := SubField.complement (X := X ⊓ Y) le_top r.1 (ρ.swaps le_rfl r.2) SubField.top_apply (half_pos p)
  obtain ⟨B, t, -, d, l⟩ := ρ.exists_tame_le (on_univ (C ⊓ Y)) (half_pos p) m
  refine ⟨B, ⟨t, l.trans (ρ.span_mono le_rfl inf_le_right)⟩, ?_, ?_⟩
  · rw [show X ⊓ Y ⊓ C = C ⊓ Y ⊓ X by order] at a
    linarith [excess_eq_rank_sub_rank_inf₂ (C ⊓ Y) X, excess_mono₃ (inf_le_right : C ⊓ Y ≤ Y) (le_refl X), (abs_le.1 (abs_rk_sub_le (C ⊓ Y) B)).1]
  · have h := (excess_sup_right_le _ _ X).trans ((excess_inf_right_le _ _ Y).trans b)
    rw [top_inf_eq, sup_inf_assoc_of_le _ inf_le_right, show X ⊓ Y ⊔ C ⊓ Y ⊔ X = C ⊓ Y ⊔ X by order] at h
    linarith [excess_triangle₄ (Y ⊔ X) (C ⊓ Y ⊔ X) (B ⊔ X), excess_sup_right_le (C ⊓ Y) B X, excess_le_dist₂ (C ⊓ Y) B]

theorem exists_pieces {I : Type*} (r : ρ.fixed.Rich) (m : O ∈ 𝓝 1) (Y : I → L.Sub Unit) (s : Finset I) (p : 0 < η) :
    ∃ B : I → L.Sub Unit, (∀ i, ρ.Tame (B i) ∧ B i ≤ ρ.span O (Y i)) ∧ ∑ i ∈ s, rk (B i) ≤ rk (s.sup Y) + η ∧ exc (s.sup Y) (s.sup B) ≤ η := by
  classical
  induction s using Finset.cons_induction generalizing η with
  | empty => exact ⟨fun _ => ⊥, fun _ => ⟨ρ.tame_of_fixed (by simp), bot_le⟩, by simp [p.le]⟩
  | cons i s n ih =>
    obtain ⟨B, t, a, b⟩ := ih (half_pos p)
    obtain ⟨C, u, c, d⟩ := exists_piece r m (s.sup Y) (Y i) (half_pos p)
    have e j (h : j ∈ s) : Function.update B i C j = B j := Function.update_of_ne (ne_of_mem_of_not_mem h n) ..
    refine ⟨Function.update B i C, fun j => by obtain rfl | h := eq_or_ne j i <;> simp [*], ?_, ?_⟩
    · rw [Finset.sum_cons, Finset.sum_congr rfl fun j h => congrArg rk (e j h), Function.update_self, Finset.sup_cons]
      rw [exc] at c; linarith
    · rw [Finset.sup_cons, Finset.sup_cons, Finset.sup_congr rfl e, Function.update_self]
      linarith [excess_triangle₄ (Y i ⊔ s.sup Y) (C ⊔ s.sup Y) (C ⊔ s.sup B), excess_sup_sup C (s.sup Y) C (s.sup B), excess_self₃ C]

variable [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsProbabilityMeasure μ]

variable (μ) in
theorem Tame.spread (t : ρ.Tame B) (p : 0 < η) :
    ∀ᶠ δ in 𝓝 0, ∀ P, ρ.IsFrame μ δ P → Indep P B → ∀ V, rk (ρ.span V (P ⊓ B)) ≤ rk B * μ.real (cthickening δ V) + η := by
  obtain ⟨O, m, r⟩ := t.exists_nhds (half_pos p)
  set b := rk B + η / 2 with hb
  have b0 : 0 ≤ b := (rk_nonneg _).trans r
  let good U := ∃ e : ℝ → ℝ, Tendsto e (𝓝 0) (𝓝 0) ∧
    ∀ δ P, ρ.IsFrame μ δ P → Indep P B → ∀ V, rk (ρ.span (V ∩ U) (P ⊓ B)) ≤ b * μ.real (cthickening δ V ∩ U) + e δ
  obtain ⟨U, c, l, h⟩ : ∃ U, Cell μ U ∧ univ ⊆ U ∧ ∀ U' ⊆ U, Cell μ U' → good U' := by
    refine isCompact_univ.induction_on ?_ (fun _ _ l h => h.imp fun _ h => ⟨h.1, l.trans h.2.1, h.2.2⟩) ?_ fun g _ => ?_
    · exact ⟨∅, .empty, le_rfl, fun U l _ => ⟨fun _ => 0, tendsto_const_nhds, by simp [subset_empty_iff.1 l]⟩⟩
    · refine fun _ _ ⟨U₁, c₁, l₁, h₁⟩ ⟨U₂, c₂, l₂, h₂⟩ => ⟨_, c₁.union c₂, union_subset_union l₁ l₂, fun U l c => ?_⟩
      obtain ⟨e₁, t₁, h₁⟩ := h₁ _ inter_subset_right (c.inter c₁)
      obtain ⟨e₂, t₂, h₂⟩ := h₂ (U \ U₁) (sdiff_le_iff.2 l) (c.inter c₁.compl)
      refine ⟨fun δ => e₁ δ + e₂ δ, by simpa using t₁.add t₂, fun δ P f i V => ?_⟩
      grw [show V ∩ U = V ∩ (U ∩ U₁) ∪ V ∩ (U \ U₁) by grind, span_union, rk_sup_le, h₁ δ P f i, h₂ δ P f i,
        ← measureReal_inter_add_sdiff (s := cthickening δ V ∩ U) c₁.1, inter_assoc, inter_sdiff_assoc]
      linarith
    obtain ⟨U₁, l₁, mem, o, c₁⟩ := exists_cell μ ((continuous_mul_const g⁻¹).tendsto' _ _ (mul_inv_cancel g) m)
    refine ⟨U₁, mem_nhdsWithin_of_mem_nhds (o.mem_nhds mem), U₁, c₁, le_rfl, fun U l c =>
      ⟨fun δ => b * (μ.real (cthickening δ U) - μ.real U + δ), by simpa using ((c.tendsto.sub_const (μ.real U)).add tendsto_id).const_mul b,
        fun δ P f i V => ?_⟩⟩
    have : μ.real (cthickening δ (V ∩ U)) ≤ μ.real (cthickening δ V ∩ U) + (μ.real (cthickening δ U) - μ.real U) := by
      rw [← measureReal_sdiff (self_subset_cthickening U) c.1]
      have := cthickening_subset_of_subset δ (inter_subset_left : V ∩ U ⊆ V)
      have := cthickening_subset_of_subset δ (inter_subset_right : V ∩ U ⊆ U)
      exact (measureReal_mono (by grind)).trans (measureReal_union_le ..)
    have k : rk (ρ.span (V ∩ U) B) ≤ rk (ρ.span ((· * g⁻¹) ⁻¹' O) B) := rk_mono (ρ.span_mono (fun _ h => l₁ (l h.2)) le_rfl)
    rw [rk_span_mul] at k
    refine (ρ.rk_span_product_le isProduct_inf (by simp) i).trans ((mul_le_mul_of_nonneg_left (k.trans r) (rk_nonneg _)).trans ?_)
    grw [f.small, this]; linarith
  obtain ⟨e, lim, h⟩ := h univ l (by simpa using Cell.empty.compl)
  refine (lim.eventually_le_const (half_pos p)).mono fun δ l P f i V => ?_
  have := h δ P f i V
  rw [inter_univ, inter_univ, hb] at this
  linarith [mul_le_of_le_one_right (half_pos p).le (measureReal_le_one (μ := μ) (s := cthickening δ V))]

variable [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G] [μ.IsMulLeftInvariant]

open Pointwise in
theorem IsFrame.refine (h : ρ.IsFrame μ ε P) (f : ρ.Faithful) (r : ρ.fixed.Rich) (p : 0 < ε') (le : ε' ≤ ε) :
    ∃ P', ρ.IsFrame μ ε' P' ∧ ∀ V, exc (ρ.span V P') (ρ.span (cthickening ε V) P) ≤ 3 * ε := by
  have q : 0 < ε' / 4 := by positivity
  obtain ⟨s, -, big⟩ := ρ.exists_finset_span univ P (p.trans_le le)
  obtain ⟨B, t, sum, ex⟩ := exists_pieces r (closedBall_mem_nhds 1 (p.trans_le le)) (ρ · P) s q
  obtain ⟨C, ⟨u, -⟩, rC, eC⟩ := exists_piece r univ_mem (s.sup (ρ · P)) ⊤ q
  replace rC : rk C ≤ 1 - rk (s.sup (ρ · P)) + ε' / 4 := by simpa [exc] using rC
  have all : exc ⊤ (C ⊔ s.sup B) ≤ ε' / 2 := by
    rw [top_sup_eq] at eC
    linarith [excess_triangle₄ ⊤ (C ⊔ s.sup (ρ · P)) (C ⊔ s.sup B), excess_sup_sup C (s.sup (ρ · P)) C (s.sup B), excess_self₃ C]
  obtain ⟨θ, θ0, small⟩ := exists_pos_mul_lt q s.card
  obtain ⟨δ, δ0, ⟨hB, hC⟩, δ1⟩ := (((s.eventually_all.2 fun g _ => (t g).1.spread μ θ0).and (u.spread μ q)).and (eventually_le_nhds q)).exists_gt
  obtain ⟨S, cS, oB, oC⟩ := Site.exists_large ((s.eventually_all.2 fun g _ => eventually_on (B g)).and (eventually_on C))
  obtain ⟨Q, fr, oQ⟩ : ∃ Q, ρ.IsFrame μ δ Q ∧ On Sᶜ Q :=
    let ⟨Q, h⟩ := f.exists_frame μ r δ0; let ⟨π, o⟩ := exists_on_compl cS Q
    ⟨perm π Q, ⟨by simpa [span_perm] using h.1, by simpa [span_perm] using h.2⟩, o⟩
  have i {X : L.Sub Unit} (o : On S X) : Indep Q X := (On.indep_compl o oQ).symm
  replace hC := hC Q fr (i oC)
  refine ⟨Q ⊓ C ⊔ s.sup fun g => ρ g⁻¹ (Q ⊓ B g), ⟨?_, fun V => ?_⟩, fun V => ?_⟩ <;> simp only [span_sup, span_finsetSup, span_apply, inv_inv]
  · have := ρ.le_rk_span_product (V := univ) isProduct_inf (by simp) (i ((On S).sup oC ((On S).finsetSup oB)))
    rw [(i oC).inf_sup (i ((On S).finsetSup oB)), isProduct_inf.flip.finsetSup fun g m => i (oB g m), span_sup, span_finsetSup] at this
    refine le_trans ?_ this
    replace all : 1 - rk (C ⊔ s.sup B) ≤ ε' / 2 := by simpa [exc] using all
    linarith [fr.large, mul_nonneg (sub_nonneg.2 (rk_le_one (ρ.span univ Q))) (sub_nonneg.2 (rk_le_one (C ⊔ s.sup B)))]
  · have e (g : G) : μ.real (cthickening δ ((g * ·) ⁻¹' V)) = μ.real (cthickening δ V) := by
      rw [Measure.real, Measure.real, ← measure_preimage_mul μ g (cthickening δ V)]; congr 2; ext x
      rw [Set.mem_preimage, mem_cthickening_iff, mem_cthickening_iff, ← infEDist_image (isometry_mul_left g),
        image_preimage_eq _ (mul_left_surjective g)]
    have a := exc_finsetSup_le_sum s (fun g => ρ.span ((g * ·) ⁻¹' V) (Q ⊓ B g)) fun _ => ⊥
    simp only [Finset.sup_bot, excess_bot₂] at a
    grw [rk_sup_le, hC, a, Finset.sum_le_sum fun g m => hB g m Q fr (i (oB g m)) _]
    simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    grw [sum, rC]
    linarith [mul_le_of_le_one_right q.le (measureReal_le_one (μ := μ) (s := cthickening δ V)),
      measureReal_mono (μ := μ) (cthickening_mono (by linarith : δ ≤ ε') V)]
  · have : s.sup (fun g => ρ.span ((g * ·) ⁻¹' V) (Q ⊓ B g)) ≤ ρ.span (cthickening ε V) P := Finset.sup_le fun g _ => ρ.span_le_iff.2 fun v m => by
      refine ((ρ v).mono (inf_le_right.trans (t g).2)).trans ?_
      rw [span_apply, apply_span]
      refine ρ.span_mono (fun x (d : dist (g⁻¹ * (x * v⁻¹)) 1 ≤ ε) => mem_cthickening_of_dist_le _ _ _ _ m ?_) le_rfl
      rw [← dist_mul_left g, ← dist_mul_right _ _ v] at d
      simpa only [mul_inv_cancel_left, inv_mul_cancel_right, mul_one] using d
    grw [excess_sup_le₂, excess_eq_zero₂.2 this, excess_le_rk₂, hC, mul_le_of_le_one_right (rk_nonneg C) measureReal_le_one]
    linarith [h.large]

end GaussianFoundations.Galois.Action
end
end

-- Galois/NormalBasis/CauchyFrames.lean
section
noncomputable section
namespace GaussianFoundations.Galois.Action
open Lin.Sub Filter Topology Set Metric MeasureTheory Galois.Normal
variable {L : Lin} [Tensor L] [Complete L] {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G] [MeasurableSpace G] [BorelSpace G] {ρ : Action G L}

theorem exists_events (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (f : ρ.Faithful) (r : ρ.fixed.Rich) :
    ∃ E : Set G → L.Sub Unit, ∀ V, Cell μ V →
      rk (E V) = μ.real V ∧ (∀ V', Cell μ V' → E (V ∪ V') = E V ⊔ E V') ∧ ∀ g, ρ g (E V) = E ((· * g⁻¹) ⁻¹' V) := by
  obtain ⟨ε, p, half, lim⟩ : ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ (∀ n, ε n = 2 * ε (n + 1)) ∧ Tendsto ε atTop (𝓝 0) :=
    ⟨(2⁻¹ ^ ·), fun _ => by positivity, fun _ => by ring, tendsto_pow_atTop_nhds_zero_of_lt_one (by simp) (by norm_num)⟩
  obtain ⟨P, fr, step⟩ : ∃ P : ℕ → L.Sub Unit, (∀ n, ρ.IsFrame μ (ε n) (P n)) ∧
      ∀ n V, exc (ρ.span V (P (n + 1))) (ρ.span (cthickening (ε n) V) (P n)) ≤ 3 * ε n := by
    choose! next fr e using fun n P (h : ρ.IsFrame μ (ε n) P) => h.refine f r (p (n + 1)) (by linarith [p n, half n])
    obtain ⟨P₀, h⟩ := f.exists_frame μ r (p 0)
    have k n : ρ.IsFrame μ (ε n) (Nat.rec P₀ next n) := by induction n; exacts [h, fr _ _ ‹_›]
    exact ⟨_, k, fun n => e n _ (k n)⟩
  have far k : ∀ n V, exc (ρ.span V (P (n + k))) (ρ.span (cthickening (2 * ε n) V) (P n)) ≤ 6 * ε n := by
    induction k with intro n V
    | zero => exact (excess_eq_zero₂.2 (ρ.span_mono (self_subset_cthickening V) le_rfl)).trans_le (by linarith [p n])
    | succ k ih =>
      have a := ih (n + 1) V
      have b := (excess_mono₃ le_rfl (ρ.span_mono (cthickening_cthickening_subset (p n).le (p n).le V) le_rfl)).trans (step n _)
      rw [← half, add_right_comm] at a; rw [← two_mul] at b
      exact ((excess_triangle₄ ..).trans (add_le_add a b)).trans (by linarith [half n])
  have up {V} (c : Cell μ V) (a : ℝ) : Tendsto (fun n => μ.real (cthickening (a * ε n) V) + ε n) atTop (𝓝 (μ.real V)) := by
    simpa using (c.tendsto.comp (by simpa using lim.const_mul a)).add lim
  have rank {V} (c : Cell μ V) : Tendsto (fun n => rk (ρ.span V (P n))) atTop (𝓝 (μ.real V)) := by
    have lo := (lim.const_sub 1).sub (up c.compl 1)
    rw [probReal_compl_eq_one_sub c.1, sub_zero, sub_sub_cancel] at lo
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo (up c 1) (fun n => ?_) fun n => by simpa using (fr n).small V
    have := rk_sup_le (ρ.span V (P n)) (ρ.span Vᶜ (P n))
    rw [← span_union, union_compl_self] at this
    simp only [one_mul]; linarith [(fr n).large, (fr n).small Vᶜ]
  have cauchy V (c : Cell μ V) : CauchySeq fun n => ρ.span V (P n) := Metric.cauchySeq_iff.2 fun η q => by
    obtain ⟨n, l⟩ := (((up c 3).add (lim.const_mul 12)).eventually_lt_const (u := μ.real V + η / 2) (by simpa)).exists
    obtain ⟨N, h⟩ := eventually_atTop.1 ((((rank c).add_const _).eventually_const_lt l).and (eventually_ge_atTop n))
    have near m (le : N ≤ m) : dist (ρ.span V (P m)) (ρ.span (cthickening (2 * ε n) V) (P n)) < η / 2 := by
      obtain ⟨k, rfl⟩ := exists_add_of_le (h m le).2
      have := measureReal_mono (μ := μ) (cthickening_cthickening_subset (p n).le (mul_pos two_pos (p n)).le V)
      rw [show ε n + 2 * ε n = 3 * ε n by ring] at this
      rw [dist_eq_two_mul_excess]; linarith [far k n V, (h _ le).1, (fr n).small (cthickening (2 * ε n) V)]
    exact ⟨N, fun a ha b hb => (dist_triangle_right ..).trans_lt ((add_lt_add (near a ha) (near b hb)).trans_eq (add_halves η))⟩
  choose! E t using fun V c => cauchySeq_tendsto_of_complete (cauchy V c)
  exact ⟨E, fun V c => ⟨tendsto_nhds_unique ((continuous_rk.tendsto _).comp (t V c)) (rank c),
    fun V' c' => tendsto_nhds_unique ((t _ (c.union c')).congr fun _ => ρ.span_union) ((t V c).sup_nhds (t V' c')),
    fun g => tendsto_nhds_unique ((((ρ g).continuous.tendsto _).comp (t V c)).congr fun _ => ρ.apply_span) (t _ (c.mul g⁻¹))⟩⟩

end GaussianFoundations.Galois.Action
end
end

-- Galois/NormalBasis/Main.lean
section
namespace GaussianFoundations.Galois.Action
open Galois.Normal
variable {L : Lin} [Tensor L] [Complete L] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (ρ : Action G L)

theorem exists_normal (f : ρ.Faithful) (r : ρ.fixed.Rich) : ∃ u, ρ.Normal u := by
  obtain ⟨μ, _, _, _⟩ := Galois.Normal.exists_haar G
  obtain ⟨_, rfl, _, _⟩ := exists_metric G
  obtain ⟨E, h⟩ := exists_events μ f r
  obtain ⟨u, -, e⟩ := Label.exists_of_algebra (𝒜 := {V | Cell μ V}) μ ⟨Cell.empty, fun _ => Cell.compl, fun _ _ => Cell.union⟩
    (generateFrom_cell μ) E (fun V c => (h V c).2.1) fun V c => (h V c).1
  refine ⟨u, fun g V m => ?_⟩
  have k V (c : Cell μ V) : u.image (ρ g).toEmb V = u.map (· * g⁻¹) (by fun_prop) V := by
    rw [Label.image_apply, Label.map_apply _ c.1, e V c, e _ (c.mul _), (h V c).2.2]
  exact (let hCongr1 := Label.ext_of_generators (generateFrom_cell μ) fun V c => ⟨k V c, k _ (Cell.compl c)⟩; congr(($hCongr1) V)).trans (u.map_apply m)

theorem exists_normal_on (f : ρ.Faithful) (r : ρ.fixed.Rich) {R : Set Site} (c : R.Countable) :
    ∃ u S, ρ.Normal u ∧ S.Countable ∧ Disjoint R S ∧ u.In (On S) := by
  obtain ⟨u, n⟩ := ρ.exists_normal f r
  obtain ⟨S, k, o⟩ := u.exists_on
  obtain ⟨π, d⟩ := Site.exists_disjoint k c
  exact ⟨u.image (perm π), _, fun g V m => by simp [n g V m], k.image π, d, o.copy π⟩

end GaussianFoundations.Galois.Action
end

-- Galois/EmbeddingExtension.lean
section
noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Set
variable {L Ω : Lin} [Tensor L] [Complete L] [Tensor Ω] {K N : SubField L} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

theorem SitedFieldEmbedding.exists_inverse (i : SitedFieldEmbedding L Ω) : ∃ r : PartialFieldEmb i.range L, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), r (i X) = X :=
  let r : PartialRankEmbedding i.range.toClass L := (i.toPartialRankEmbedding ⊤).symm
  have e {ι : Type} [Finite ι] (X : L.Sub ι) : r (i X) = X := (i.toPartialRankEmbedding ⊤).symm_apply_apply trivial
  ⟨⟨r, by rintro ι _ g _ ⟨X, -, rfl⟩; rw [← i.map_perm, e, e]⟩, e⟩

def PartialFieldEmb.total (σ : PartialFieldEmb (⊤ : SubField L) Ω) : SitedFieldEmbedding L Ω := ⟨σ.compEmb (.id L) fun _ _ _ => trivial, fun g _ => σ.map_perm g trivial⟩

omit [Complete L] in
@[simp] theorem PartialFieldEmb.total_apply (σ : PartialFieldEmb (⊤ : SubField L) Ω) {ι : Type} [Finite ι] (X : L.Sub ι) : σ.total X = σ X := rfl

theorem Action.Normal.extend [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {ρ : Action G L} {u} (n : ρ.Normal u) (σ : PartialFieldEmb ρ.fixed Ω) :
    ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (j : SitedFieldEmbedding Ω Ω') (τ : SitedFieldEmbedding L Ω'), ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, ρ.fixed X → τ X = j (σ X) := by
  obtain ⟨R, c, o⟩ := u.exists_on
  have int {ι : Type} [Finite ι] {X : L.Sub ι} (x : On Rᶜ X) := Label.hasIntegral_of_continuous (ρ.continuous X) o fun g => (ρ g).on x
  have off {ι : Type} [Finite ι] {X : L.Sub ι} {g : Equiv.Perm Site} (x : On Rᶜ X) (f : ∀ s ∈ R, g s = s) : On Rᶜ (perm g X) := by
    simpa only [g.image_compl, Site.image_of_fix f] using On.image x g
  let d : PartialRankEmbedding (On Rᶜ : Class L) L := ⟨⟨fun X => u.integral (ρ · X), fun x y => (int ((On _).inf x y)).unique ((int x).inf (int y)) (by simp),
    fun f _ x => (int ((On _).map x)).unique ((int x).map f) (by simp), fun f _ x => (int ((On _).comap x)).unique ((int x).comap f) (by simp)⟩,
    fun x => (int x).rk_eq.trans (by simp)⟩
  let e := σ.toPartialRankEmbedding.comp d fun _ _ _ => n.fixed_integral o
  have hp {ι : Type} [Finite ι] {X : L.Sub ι} {g : Equiv.Perm Site} (x : On Rᶜ X) (f : ∀ s ∈ R, g s = s) : e (perm g X) = perm g (e X) := by
    have := (int x).copy g; rw [o.fixed f] at this
    exact (congrArg (σ ·) ((int (off x f)).unique this (by simp))).trans (σ.map_perm g (n.fixed_integral o x))
  have fix {ι : Type} [Finite ι] {X : L.Sub ι} (x : On Rᶜ X) (f : ρ.fixed X) : e X = σ X :=
    congrArg (σ ·) ((int x).unique (Label.hasIntegral_on o x) (ρ.fixed_apply.1 f))
  clear_value e
  have back {ι : Type} [Finite ι] {X : L.Sub ι} {S} (x : On Rᶜ X) : On (R ∪ S) (e X) → On S X := fun ⟨T, l, t, h⟩ =>
    On.mono (On.inter x ((on_iff (c.union t)).2 fun g f => (e.eq_iff (off x fun s m => f s (.inl m)) x).1
      ((hp x fun s m => f s (.inl m)).trans (h g fun s m => f s (.inr m))))) fun s m => (l (m.2.resolve_left m.1)).resolve_left m.1
  have k : IsCommutative R fun {ι} _ (A : Ω.Sub ι) => e.range A := by
    refine ⟨fun ⟨_, x, q⟩ f => ⟨_, off x f, q ▸ hp x f⟩, fun ⟨_, x, q⟩ => q ▸ .of_field c e x fun _ => hp x, ?_⟩
    rintro ι κ _ _ _ _ S ⟨X, x, rfl⟩ ⟨Y, y, rfl⟩ a b
    rw [← e.map_tens x y, e.rk_eq x, e.rk_eq y, e.rk_eq ((On _).tens x y), Tensor.rk_tens (back x a) (back y b)]
  obtain ⟨Ω', _, _, j, φ, r, q⟩ := k.evaluate c
  obtain ⟨τ, q'⟩ := r.exists_fEmb c e (fun x => .inl ⟨_, x, rfl⟩) hp
  refine ⟨Ω', _, ‹_›, j, τ, fun {ι _ X} f => ?_⟩
  obtain ⟨g, x⟩ := exists_on_compl c X
  have f' := ρ.fixed.perm_mem g f
  rw [← (perm g).eq_iff, ← τ.map_perm, ← j.map_perm, ← σ.map_perm g f, q' x, q (σ.on f' x), fix x f']

theorem IsGaloisExt.extend (h : IsGaloisExt K N) (rich : K.Rich) (σ : PartialFieldEmb K Ω) :
    ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (j : SitedFieldEmbedding Ω Ω') (τ : PartialFieldEmb N Ω'), ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, K X → τ X = j (σ X) := by
  obtain ⟨G, _, _, _, _, _, ⟨E⟩⟩ := h
  have (s : Finset (Σ n, N.lin.Sub (Fin n))) : ∃ (Ω' : Lin) (_ : Tensor Ω') (j : SitedFieldEmbedding Ω Ω') (F : SubField N.lin) (τ : PartialFieldEmb F Ω'), (∀ p ∈ s, F p.2) ∧
      ∀ {ι : Type} [Finite ι] {X : N.lin.Sub ι}, E.action.fixed X → τ X = j (σ (N.incl X)) := by
    obtain ⟨F, H, _, _, _, _, _, _, π, ρ, x, l, -, -, f, fix, -⟩ := E.action.exists_small (.sigma fun p : s => p.1.2)
    borelize H
    obtain ⟨u, n⟩ := ρ.exists_normal f (fix ▸ (E.rich_action_fixed rich).preimage (l.trans F.range_incl.ge))
    obtain ⟨Ω', _, _, j, τ, e⟩ := n.extend (σ.comp ((N.incl.comp F.incl).toPartialFieldEmb _) fun _ _ _ x => E.fixed_action.le (fix.le x))
    exact ⟨Ω', _, j, F, τ.compPartialFieldEmb F.toLin, fun p m => (congrArg (F ·) (map_pull_sigma (fun p : s => p.1.2) ⟨p, m⟩)).mp (F.map x),
      fun {_ _ X} x => (e (X := F.toLin X) (by simpa [fix, l x] using x)).trans (congrArg (fun Y => j (σ (N.incl Y))) (F.incl_toLin (l x)))⟩
  choose W _ j F τ m e using this
  obtain ⟨Ω', _, _, lim, congr, emb⟩ := exists_limit atTop W
  obtain ⟨j', a⟩ := emb (fun s => (j s).toPartialFieldEmb ⊤) ⊤ (by simp)
  obtain ⟨τ', b⟩ := emb τ ⊤ fun {ι _ X} _ => (eventually_ge_atTop {⟨_, X.reindex (Finite.equivFin ι)⟩}).mono fun s l => by
    simpa using (F s).reindex (e := (Finite.equivFin ι).symm) (m s _ (Finset.singleton_subset_iff.1 l))
  exact ⟨Ω', _, ‹_›, j'.total, τ'.total.compPartialFieldEmb N.toLin, fun x => (b trivial).trans (.trans (congr (.of_forall fun s =>
    (e s (by simpa [E.fixed_action, E.le x])).trans (by simp [E.le x]))) (a trivial).symm)⟩

theorem SubField.IsGalois.top (h : K.IsGalois) : IsGaloisExt K ⊤ := by convert h.ext (.id L) <;> (apply SubField.ext; intro _ _ _) <;> simp

theorem amalgamate {I : Type} {K L : I → Lin} [∀ a, Tensor (K a)] [∀ a, Complete (K a)] [∀ a, Tensor (L a)] [∀ a, Complete (L a)]
    (i : ∀ a, SitedFieldEmbedding (K a) (L a)) (h : ∀ a, (i a).range.IsGalois) (rich : ∀ a, (⊤ : SubField (K a)).Rich) (σ : ∀ a, SitedFieldEmbedding (K a) Ω) :
    ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (j : SitedFieldEmbedding Ω Ω'), ∀ a, ∃ τ : SitedFieldEmbedding (L a) Ω',
      ∀ {ι : Type} [Finite ι] (X : (K a).Sub ι), τ (i a X) = j (σ a X) := by
  choose r inv using fun a => (i a).exists_inverse
  have (s : Finset I) : ∃ (Ω' : Lin) (_ : Tensor Ω') (j : SitedFieldEmbedding Ω Ω'), ∀ a, ∃ (F : SubField (L a)) (τ : PartialFieldEmb F Ω'), (a ∈ s → F = ⊤) ∧
      ∀ {ι : Type} [Finite ι] (X : (K a).Sub ι), τ (i a X) = j (σ a X) := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨Ω, _, .id Ω, fun a => ⟨_, (σ a).compPartialFieldEmb (r a), by simp, by simp [inv]⟩⟩
    | cons b s _ ih =>
      obtain ⟨W, _, j, old⟩ := ih
      obtain ⟨Ω', _, _, j', τ, e⟩ := (h b).top.extend ((rich b).image _) ((j.comp (σ b)).compPartialFieldEmb (r b))
      refine ⟨Ω', _, j'.comp j, fun a => ?_⟩
      obtain rfl | ne := eq_or_ne a b
      · exact ⟨_, τ, by simp, by simp [e, inv]⟩
      · obtain ⟨F, τ, m, e⟩ := old a; exact ⟨F, j'.compPartialFieldEmb τ, by simpa [ne], by simp [e]⟩
  choose W _ j F τ m e using this
  obtain ⟨Ω', _, _, lim, congr, emb⟩ := exists_limit atTop W
  obtain ⟨j', p⟩ := emb (fun s => (j s).toPartialFieldEmb ⊤) ⊤ (by simp)
  refine ⟨Ω', _, ‹_›, j'.total, fun a => ?_⟩
  obtain ⟨τ', q⟩ := emb (τ · a) ⊤ fun _ => (eventually_ge_atTop {a}).mono fun s l => by simp [m s a (by simpa using l)]
  exact ⟨τ'.total, fun X => (q trivial).trans (.trans (congr (.of_forall fun s => e s a X)) (p trivial).symm)⟩

end GaussianFoundations.Galois
end
end

-- Galois/Polynomials.lean
section
noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology Set MeasureTheory
variable {L Ω Ω' : Lin} [Tensor L] [Complete L] [Tensor Ω] [Tensor Ω'] [Complete Ω'] {ι κ : Type} [Finite ι] [Finite κ] {K N : SubField Ω}
  {S U : Set Site}

structure FullSupportLabelSampler (Ω : Lin) [Tensor Ω] where
  {T : Type}
  [topology : TopologicalSpace T]
  [compact : CompactSpace T]
  [countable : SecondCountableTopology T]
  [measurable : MeasurableSpace T]
  [borel : BorelSpace T]
  label : Label Ω T
  full : label.law.IsOpenPosMeasure

instance fgx886_1 : FoundationFieldType (@FullSupportLabelSampler.topology) := @FullSupportLabelSampler.topology
instance fgx886_2 : FoundationFieldType (@FullSupportLabelSampler.compact) := @FullSupportLabelSampler.compact
instance fgx886_3 : FoundationFieldType (@FullSupportLabelSampler.countable) := @FullSupportLabelSampler.countable
instance fgx886_4 : FoundationFieldType (@FullSupportLabelSampler.measurable) := @FullSupportLabelSampler.measurable
instance fgx886_5 : FoundationFieldType (@FullSupportLabelSampler.borel) := @FullSupportLabelSampler.borel
instance fgx886_6 : FoundationFieldType (@FullSupportLabelSampler.full) := @FullSupportLabelSampler.full

section
variable {T T' : Type*} [MeasurableSpace T] [MeasurableSpace T'] {v : Label Ω T} {A B : T → Ω.Sub ι} {X : Ω.Sub ι}

def Rational (K : SubField Ω) (v : Label Ω T) (A : T → Ω.Sub ι) : Prop :=
  ∃ S : Set Site, S.Countable ∧ (∀ t, On S (A t)) ∧ ∀ g, (v.image (perm g)).In (On Sᶜ) → ∃ X, K X ∧ (v.image (perm g)).HasIntegral A X

namespace Rational

theorem mono (l : K ≤ N) : Rational K v A → Rational N v A := fun ⟨S, c, a, h⟩ => ⟨S, c, a, fun g o => (h g o).imp fun _ m => ⟨l m.1, m.2⟩⟩

theorem copy (k) : Rational K v A → Rational K (v.image (perm k)) A := fun ⟨S, c, a, h⟩ => ⟨S, c, a, fun g => by simpa using h (g * k)⟩

theorem exists_copy [MeasurableSpace.CountablyGenerated T] (h : Rational K v A) (Y : Ω.Sub κ) : ∃ (g : _) (U : Set Site) (X : _),
    U.Countable ∧ (v.image (perm g)).In (On U) ∧ (∀ t, On Uᶜ (A t)) ∧ On Uᶜ Y ∧ K X ∧ (v.image (perm g)).HasIntegral A X := by
  obtain ⟨S, c, a, h⟩ := h; obtain ⟨U, u, o⟩ := v.exists_on; obtain ⟨V, n, y⟩ := exists_on Y
  obtain ⟨g, d⟩ := Site.exists_disjoint u (c.union n)
  rw [disjoint_union_left] at d
  obtain ⟨X, x⟩ := h g ((o.copy g).subset d.1.subset_compl_left)
  exact ⟨g, _, X, u.image g, o.copy g, fun t => On.compl (a t) d.1.symm, On.compl y d.2.symm, x⟩

variable [Complete Ω]

theorem of_hasIntegral [MeasurableSpace.CountablyGenerated T] (o : v.In (On U)) (a : ∀ t, On Uᶜ (A t)) (h : v.HasIntegral A X) (x : K X) :
    Rational K v A := by
  obtain ⟨S, c, s⟩ := exists_on_of_separable h.1.1.isSeparable_range
  rw [forall_mem_range] at s
  refine ⟨S, c, s, fun g o' => ?_⟩
  obtain ⟨V, l, n, o⟩ := Label.In.exists_countable (u := v) fun W => On.inter (o W) (on_perm.1 (o' W))
  obtain ⟨k, f, e⟩ := Site.exists_glue₂ (S := S ∩ Uᶜ) (c.mono inter_subset_left) n 1 g (disjoint_right.2 fun _ m k => k.2 (l m).1)
    (disjoint_right.2 (forall_mem_image.2 fun _ m => by simp [show g _ ∉ S from (l m).2]))
  exact ⟨_, K.perm_mem k x, o.congr e ▸ (h.copy k).congr fun t => On.fixed (On.inter (s t) (a t)) f⟩

theorem const (x : K X) : Rational K v fun _ => X :=
  let ⟨S, c, o⟩ := exists_on X; ⟨S, c, fun _ => o, fun _ h => ⟨X, x, Label.hasIntegral_on h (by simpa)⟩⟩

protected theorem map (f : Mat ι κ) : Rational K v A → Rational K v fun t => (A t).map f :=
  fun ⟨S, c, a, h⟩ => ⟨S, c, fun t => (On S).map (a t), fun g o => let ⟨_, x, i⟩ := h g o; ⟨_, K.map x, i.map f⟩⟩

protected theorem comap (f : Mat κ ι) : Rational K v A → Rational K v fun t => (A t).comap f :=
  fun ⟨S, c, a, h⟩ => ⟨S, c, fun t => (On S).comap (a t), fun g o => let ⟨_, x, i⟩ := h g o; ⟨_, K.comap x, i.comap f⟩⟩

protected theorem inf : Rational K v A → Rational K v B → Rational K v fun t => A t ⊓ B t :=
  fun ⟨_, c, a, h⟩ ⟨_, c', b, k⟩ => ⟨_, c.union c', fun t => (On _).inf (On.inl (a t)) (On.inr (b t)), fun g o =>
    let ⟨_, x, i⟩ := h g (o.subset (by simp)); let ⟨_, y, j⟩ := k g (o.subset (by simp)); ⟨_, K.inf x y, i.inf j⟩⟩

protected theorem prod {B : T → Ω.Sub κ} (h : Rational K v A) (k : Rational K v B) : Rational K v fun t => (A t).prod (B t) :=
  (h.comap _).inf (k.comap _)

protected theorem perm (k) : Rational K v A → Rational K v fun t => perm k (A t) :=
  fun ⟨S, c, a, h⟩ => ⟨_, c.image k, fun t => On.image (a t) k, fun g o =>
    let ⟨_, x, i⟩ := h (k⁻¹ * g) fun V => (on_image_perm (g := k)).1 (by simpa [perm_mul, k.image_compl] using o V)
    ⟨_, K.perm_mem k x, by simpa using i.copy k⟩⟩

theorem of_map {w : Label Ω T'} {f : T' → T} {m} : Rational K (w.map f m) A → Rational K w fun t => A (f t) :=
  fun ⟨S, c, a, h⟩ => ⟨S, c, fun _ => a _, fun g o => by
    specialize h g; rw [Label.image_map] at h
    exact (h o.map).imp fun X k => ⟨k.1, k.2.of_map fun t V => ⟨S, a t, o V⟩⟩⟩

variable [MeasurableSpace.CountablyGenerated T] (h : Rational K v A)
include h

protected theorem image (σ : SitedFieldEmbedding Ω Ω') : Rational (K.image σ) (v.image σ.toEmb) fun t => σ (A t) := by
  obtain ⟨g, U, X, -, o, a, -, x, i⟩ := h.exists_copy (⊥ : Ω.Sub Unit)
  simpa [Label.image_perm] using (of_hasIntegral (K := K.image σ) (o.emb σ) (fun t => σ.on (a t)) (i.image σ) ⟨X, x, rfl⟩).copy g⁻¹

theorem event (p : K.HasPackings) (s : ℝ) : K (v {t | s < rk (A t)}) :=
  let ⟨g, _, _, c, o, a, _, x, i⟩ := h.exists_copy (⊥ : Ω.Sub Unit); (K.perm_iff g).1 (i.event_mem p x c o a s)

theorem condition {O : Set T} {δ ε : ℝ} (m : MeasurableSet O) (k : K (v O)) (n : v.law O ≠ 0) (near : ∀ t ∈ O, dist (A t) X ≤ δ) (l : δ < ε) :
    ∃ D, K D ∧ dist X D < ε := by
  obtain ⟨g, U, Y, -, o, -, x, y, i⟩ := h.exists_copy X
  refine K.cancel (E := v.image (perm g) O) (.symm ⟨U, o O, x⟩) (K.inf y (K.pow (K.perm_mem g k)))
    ((i.dist_inf_event (Label.hasIntegral_on o x) m).trans_lt ((Real.le_norm_self _).trans_lt
      ((norm_setIntegral_le_of_norm_le_const (C := δ) (by simp) (by simpa using near)).trans_lt ?_)))
  rw [Label.rk_eq _ m]; exact mul_lt_mul_of_pos_right l (ENNReal.toReal_pos n (by simp))

end Rational
end

def SubField.IsRoots (K : SubField Ω) (R : Set (Ω.Sub ι)) : Prop :=
  ∃ (p : FullSupportLabelSampler Ω) (A : p.T → Ω.Sub ι), Continuous A ∧ (∀ t t', rk (A t) = rk (A t')) ∧ Rational K p.label A ∧ range A = R

theorem SubField.IsRoots.mono {R : Set (Ω.Sub ι)} (l : K ≤ N) : K.IsRoots R → N.IsRoots R := fun ⟨p, A, c, r, h, e⟩ => ⟨p, A, c, r, h.mono l, e⟩
theorem SubField.IsRoots.isCompact {R : Set (Ω.Sub ι)} : K.IsRoots R → IsCompact R := fun ⟨_, _, c, _, _, e⟩ => e ▸ isCompact_range c

variable [Complete Ω]

theorem SubField.IsRoots.image {R : Set (Ω.Sub ι)} (σ : SitedFieldEmbedding Ω Ω') : K.IsRoots R → (K.image σ).IsRoots ((σ ·) '' R) :=
  fun ⟨p, A, c, r, h, e⟩ => ⟨⟨p.label.image σ.toEmb, p.full⟩, fun t => σ (A t), σ.continuous.comp c, by simpa, h.image σ, e ▸ range_comp _ A⟩

theorem root_of_root (pack : (⊤ : SubField L).HasPackings) (σ : SitedFieldEmbedding L Ω) (τ : SitedFieldEmbedding L Ω') {P B : L.Sub ι} {p : FullSupportLabelSampler Ω} {q : FullSupportLabelSampler Ω'} {A A'}
    (h : p.label.HasIntegral A (σ P)) (h' : q.label.HasIntegral A' (τ P)) (n : S.Countable) (o : p.label.In (On S)) (o' : q.label.In (On S))
    (a : ∀ t, On Sᶜ (A t)) (a' : ∀ t, On Sᶜ (A' t)) (c : Continuous A) (c' : Continuous A') (r : ∀ t, rk (A' t) = rk B) :
    σ B ∈ range A → τ B ∈ range A' := by
  rintro ⟨t, e⟩
  have b := σ.on_iff.1 (e ▸ a t); have := q.label.nonempty
  obtain ⟨t', -, max⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (f := fun t => rk (τ B ⊓ A' t)) (continuous_rk.comp ((continuous_const (y := τ B)).inf c')).continuousOn
  obtain ⟨E, u, u'⟩ := Label.exists_event pack σ τ (σ.map_inf B P ▸ (Label.hasIntegral_on o (σ.on b)).inf h)
    (τ.map_inf B P ▸ (Label.hasIntegral_on o' (τ.on b)).inf h') n o o' (fun t => (On _).inf (σ.on b) (a t)) (fun t => (On _).inf (τ.on b) (a' t))
    (rk (τ B ⊓ A' t'))
  rw [eq_empty_of_forall_notMem (s := {t | rk (τ B ⊓ A' t') < rk (τ B ⊓ A' t)}) fun t => (isMaxOn_univ_iff.1 max t).not_gt] at u'
  obtain rfl : E = ⊥ := τ.eq_iff.1 (by simpa using u')
  have op : IsOpen {t | rk (τ B ⊓ A' t') < rk (σ B ⊓ A t)} := isOpen_lt continuous_const (continuous_rk.comp ((continuous_const (y := σ B)).inf c))
  rw [σ.map_bot, eq_comm, Label.eq_bot_iff _ op.measurableSet, op.measure_eq_zero_iff p.label.law] at u
  have l : rk B ≤ rk (τ B ⊓ A' t') := by simpa [e] using eq_empty_iff_forall_notMem.1 u t
  exact ⟨t', (eq_of_le_of_rk_le inf_le_right ((r t').trans_le l)).symm.trans (eq_of_le_of_rk_le inf_le_left (by simpa))⟩

theorem SubField.IsRoots.apply_mem {R : Set (Ω.Sub ι)} {B} (h : K.IsRoots R) (pack : K.HasPackings) (l : K ≤ N) (σ : PartialFieldEmb N Ω)
    (f : ∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), K X → σ X = X) (m : B ∈ R) (b : N B) : σ B ∈ R := by
  obtain ⟨p, A, c, r, h, rfl⟩ := h
  obtain ⟨g, U, P, n, o, a, -, x, i⟩ := h.exists_copy B
  let q : FullSupportLabelSampler Ω := ⟨p.label.image (perm g), p.full⟩
  simpa [b] using root_of_root (.of_image N.incl (pack.mono (l.trans N.range_incl.ge))) N.incl σ.toSitedFieldEmbedding (P := N.toLin P) (B := N.toLin B) (p := q) (q := q)
    (by simpa [l x]) (by simpa [l x, f _ _ x]) n o o a a c c (let ⟨t, e⟩ := m; fun _ => by rw [N.toLin.rk_eq b, ← e, r]) (by simpa [b] using m)

theorem FullSupportLabelSampler.exists_point (p : FullSupportLabelSampler Ω) (pack : K.HasPackings) (l : K ≤ N) (σ : PartialFieldEmb N Ω)
    (f : ∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), K X → σ X = X) (t₀ : p.T) : ∃ t, ∀ {ι : Type} [Finite ι] {A : p.T → Ω.Sub ι},
      Continuous A → (∀ t t', rk (A t) = rk (A t')) → Rational K p.label A → N (A t₀) → σ (A t₀) = A t := by
  have := p.label.nonempty
  refine (exists_common (fun A B => Continuous A ∧ (∀ t t', rk (A t) = rk (A t')) ∧ Rational K p.label A ∧ N (A t₀) ∧ σ (A t₀) = B) ?_ ?_).imp
    fun t e _ _ _ c r h n => (e ⟨c, r, h, n, rfl⟩).symm
  · rintro _ _ _ _ _ _ _ _ ⟨c, r, h, n, rfl⟩ ⟨c', r', h', n', rfl⟩
    exact ⟨by (have mathRule0 := @GaussianFoundations.Lin.Sub.continuous_prod.{0}; fun_prop), fun t t' => by simp [r t t', r' t t'], h.prod h', N.prod n n', σ.map_prod n n'⟩
  · rintro _ _ A _ ⟨c, r, h, n, rfl⟩
    exact ⟨c, SubField.IsRoots.apply_mem ⟨p, A, c, r, h, rfl⟩ pack l σ f ⟨t₀, rfl⟩ n⟩

end GaussianFoundations.Galois
end
end

-- Galois/SplittingField.lean
section
noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology Set MeasureTheory
variable {L Ω : Lin} [Tensor L] [Tensor Ω] {ι κ : Type} [Finite ι] [Finite κ] {K N : SubField Ω}

def SubField.ofClass (P : Class L) (h : ∀ {ι : Type} [Finite ι] (g) {X : L.Sub ι}, P X → P (perm g X)) : SubField L :=
  ⟨P.closure, P.closed_closure, fun g _ x => map_mem_closure (perm g).continuous x fun _ => h g⟩

theorem exists_finite_label {T : Type} [Fintype T] [TopologicalSpace T] [MeasurableSpace T] [DiscreteMeasurableSpace T] (Q : T → Ω.Sub Unit)
    (top : Finset.univ.sup Q = ⊤) (sum : ∑ t, rk (Q t) = 1) (n : ∀ t, Q t ≠ ⊥) : ∃ u : Label Ω T, u.law.IsOpenPosMeasure ∧ ∀ t, u {t} = Q t :=
  (Label.exists_of_finite Q top sum).imp fun u e => ⟨⟨fun _ _ ⟨t, m⟩ z =>
    n t ((e t).symm.trans ((u.eq_bot_iff .of_discrete).2 (measure_mono_null (singleton_subset_iff.2 m) z)))⟩, e⟩

variable [Complete Ω]

theorem exists_partialFieldEmbedding (m : Matching L Ω) (h : ∀ {ι : Type} [Finite ι] (g) {X : L.Sub ι} {Y}, m.Rel X Y → m.Rel (perm g X) (perm g Y)) :
    ∃ (F : SubField L) (σ : PartialFieldEmb F Ω), ∀ {ι : Type} [Finite ι] {X : L.Sub ι} {Y}, m.Rel X Y → F X ∧ σ X = Y := by
  obtain ⟨φ, e⟩ := m.exists_pEmb le_rfl
  have e' {ι : Type} [Finite ι] {X : L.Sub ι} {Y} (r : m.Rel X Y) := (φ.closure_apply ⟨Y, r⟩).trans (e r)
  let F := SubField.ofClass m.dom fun g _ ⟨_, r⟩ => ⟨_, h g r⟩
  refine ⟨F, ⟨φ.closure, fun {ι} _ g X x => ?_⟩, fun r => ⟨m.dom.le_closure ⟨_, r⟩, e' r⟩⟩
  exact EqOn.of_subset_closure (s := {X : L.Sub ι | m.dom X}) (f := fun X => φ.closure (perm g X)) (g := fun X => perm g (φ.closure X))
    (fun X ⟨Y, r⟩ => by simp only [e' r, e' (h g r)]) (φ.closure.continuousOn.comp (perm g).continuous.continuousOn fun _ => F.perm_mem g)
    ((perm g).continuous.comp_continuousOn φ.closure.continuousOn) subset_closure (fun _ => id) x

section
variable {J : Type*} {α : J → Type} [∀ j, Finite (α j)] (R : ∀ j, Set (Ω.Sub (α j))) (a : ∀ j, Ω.Sub (α j))

structure Substitution extends FullSupportLabelSampler Ω where
  x : T → ∀ j, Ω.Sub (α j)
  continuous : Continuous x
  self : a ∈ range x
  mem (t j) : x t j ∈ R j

variable (K) in
def substitutions : Filter (Substitution R a) := ⨅ j, 𝓟 {q | Rational K q.label (q.x · j)}

variable {R a}

theorem substitutions_neBot (h : ∀ j, K.IsRoots (R j)) (m : ∀ j, a j ∈ R j) : (substitutions K R a).NeBot := by
  classical
  refine (hasBasis_iInf_principal_finite _).neBot_iff.2 fun {s} f => ?_
  induction s, f using Set.Finite.induction_on with
  | empty =>
    obtain ⟨u, full, -⟩ := exists_finite_label (fun _ : Unit => (⊤ : Ω.Sub Unit)) (by simp) (by simp) fun _ => ne_of_apply_ne rk (by simp)
    exact ⟨⟨⟨u, full⟩, fun _ => a, continuous_const, ⟨(), rfl⟩, fun _ => m⟩, by simp⟩
  | @insert j s n _ ih =>
    obtain ⟨q, old⟩ := ih; obtain ⟨p, A, c, -, r, e⟩ := h j
    obtain ⟨S, cS, o⟩ := q.label.exists_on; obtain ⟨U, cU, o'⟩ := p.label.exists_on
    obtain ⟨g, d⟩ := Site.exists_disjoint cU cS
    obtain ⟨t, ht⟩ := q.self; obtain ⟨t', ht'⟩ := e ▸ m j
    let w := q.label.prod (p.label.image (perm g)) fun V V' => On.indep (o V) (o'.copy g V') d
    refine ⟨⟨⟨w, by rw [Label.law_prod, Label.law_image]; infer_instance⟩, fun t => Function.update (q.x t.1) j (A t.2),
      q.continuous.fst'.update j c.snd', ⟨(t, t'), by simp [ht, ht']⟩, fun t i => ?_⟩, mem_iInter₂.2 fun i k => ?_⟩ <;> obtain rfl | ne := eq_or_ne i j
    · simp [← e]
    · simp [ne, q.mem]
    · simpa using Rational.of_map (w := w) (m := measurable_snd) (by rw [Label.prod_snd]; exact r.copy g)
    · simpa [ne] using Rational.of_map (w := w) (m := measurable_fst) (by rw [Label.prod_fst]; exact mem_iInter₂.1 old i (k.resolve_left ne))

variable (K R a) in
structure IsExpression (E : (∀ j, Ω.Sub (α j)) → Ω.Sub ι) : Prop where
  continuous : Continuous E
  rational : ∀ᶠ q in substitutions K R a, Rational K q.label fun t => E (q.x t)

namespace IsExpression
variable {E E' : (∀ j, Ω.Sub (α j)) → Ω.Sub ι}

omit [Complete Ω] in
theorem coord (j) : IsExpression K R a (· j) := ⟨continuous_apply j, mem_iInf_of_mem j (mem_principal_self _)⟩
theorem const {X : Ω.Sub ι} (x : K X) : IsExpression K R a fun _ => X := ⟨continuous_const, .of_forall fun _ => .const x⟩

variable (h : IsExpression K R a E)
include h

theorem inf (k : IsExpression K R a E') : IsExpression K R a fun x => E x ⊓ E' x := ⟨h.1.inf k.1, (h.2.and k.2).mono fun _ r => r.1.inf r.2⟩
theorem map (f : Mat ι κ) : IsExpression K R a fun x => (E x).map f := ⟨(continuous_map f).comp h.1, h.2.mono fun _ => .map f⟩
theorem comap (f : Mat κ ι) : IsExpression K R a fun x => (E x).comap f := ⟨(continuous_comap f).comp h.1, h.2.mono fun _ => .comap f⟩
theorem copy (g) : IsExpression K R a fun x => perm g (E x) := ⟨(perm g).continuous.comp h.1, h.2.mono fun _ => .perm g⟩

theorem sup (k : IsExpression K R a E') : IsExpression K R a fun x => E x ⊔ E' x := by
  simp only [Lin.Sub.sup_eq_map]; exact ((h.comap _).inf (k.comap _)).map _

end IsExpression

theorem exists_partialFieldEmbedding_of_le {x : ∀ j, Ω.Sub (α j)} (r : ∀ j, rk (x j) = rk (a j))
    (le : ∀ {ι : Type} [Finite ι] {E : _ → Ω.Sub ι}, IsExpression K R a E → rk (E a) ≤ rk (E x)) :
    ∃ (F : SubField Ω) (σ : PartialFieldEmb F Ω), K ⊔ ⨆ j, .single (a j) ≤ F ∧ (∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), K X → σ X = X) ∧
      ∀ j, σ (a j) = x j := by
  let m : Matching Ω Ω := by
    refine ⟨fun X Y => ∃ E, IsExpression K R a E ∧ E a = X ∧ E x = Y ∧ rk Y ≤ rk X, ⟨_, .const K.top, rfl, rfl, le_rfl⟩, ?_, ?_, ?_, ?_⟩
    · rintro _ _ _ _ _ _ ⟨E, h, rfl, rfl, l⟩ ⟨E', k, rfl, rfl, l'⟩
      exact ⟨_, h.inf k, rfl, rfl, by linarith [le (h.sup k), rk_sup_add_inf (E a) (E' a), rk_sup_add_inf (E x) (E' x)]⟩
    · rintro _ _ _ _ f _ _ ⟨E, h, rfl, rfl, l⟩
      exact ⟨_, h.map f, rfl, rfl, by linarith [le (h.inf (.const (K.comap (f := f) K.bot))), rk_exact f (E a), rk_exact f (E x)]⟩
    · rintro _ _ _ _ f _ _ ⟨E, h, rfl, rfl, l⟩
      exact ⟨_, h.comap f, rfl, rfl, by simp only [rk_comap, exc]; linarith [le (.sup (.const (K.map (f := f) K.top)) h)]⟩
    · rintro _ _ _ _ ⟨E, h, rfl, rfl, l⟩; exact l.antisymm (le h)
  obtain ⟨F, σ, e⟩ := exists_partialFieldEmbedding m (by rintro _ _ g _ _ ⟨E, h, rfl, rfl, l⟩; exact ⟨_, h.copy g, by simpa⟩)
  have k (ι : Type) [Finite ι] (X : Ω.Sub ι) (x : K X) := e ⟨_, .const x, rfl, rfl, le_rfl⟩
  have g j := e ⟨_, .coord j, rfl, rfl, (r j).le⟩
  exact ⟨F, σ, sup_le (fun ι _ X x => (k ι X x).1) (iSup_le fun j => SubField.single_le.2 (g j).1), fun ι _ X x => (k ι X x).2, fun j => (g j).2⟩

variable (R) in
theorem exists_expression {B : Ω.Sub ι} (b : (K ⊔ ⨆ j, .single (a j) : SubField Ω) B) {ε : ℝ} (e0 : 0 < ε) :
    ∃ E, IsExpression K R a E ∧ dist (E a) B < ε ∧ ∀ (F : SubField Ω) (σ : PartialFieldEmb F Ω), K ⊔ ⨆ j, .single (a j) ≤ F →
      (∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), K X → σ X = X) → F (E a) ∧ σ (E a) = E fun j => σ (a j) := by
  let p {ι : Type} [Finite ι] (X : Ω.Sub ι) := ∃ E, IsExpression K R a E ∧ E a = X ∧ ∀ (F : SubField Ω) (σ : PartialFieldEmb F Ω), K ⊔ ⨆ j, .single (a j) ≤ F →
    (∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), K X → σ X = X) → F X ∧ σ X = E fun j => σ (a j)
  have const ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄ (x : K X) : p X := ⟨_, .const x, rfl, fun _ _ l f => ⟨l (SubField.sup_left x), f ι X x⟩⟩
  let P : Class Ω := ⟨p, const K.top,
    fun ⟨_, h, e, q⟩ ⟨_, h', e', q'⟩ => ⟨_, h.inf h', by rw [e, e'], fun F σ l f => by simp [q F σ l f, q' F σ l f, F.inf]⟩,
    fun {_ _ _ _ m _} ⟨_, h, e, q⟩ => ⟨_, h.map m, by rw [e], fun F σ l f => by simp [q F σ l f, F.map]⟩,
    fun {_ _ _ _ m _} ⟨_, h, e, q⟩ => ⟨_, h.comap m, by rw [e], fun F σ l f => by simp [q F σ l f, F.comap]⟩⟩
  have : K ⊔ ⨆ j, .single (a j) ≤ .ofClass P fun g _ ⟨_, h, e, q⟩ => ⟨_, h.copy g, by rw [e], fun F σ l f => by simp [q F σ l f, σ.map_perm]⟩ :=
    sup_le (fun _ _ _ x => P.le_closure (const x)) (iSup_le fun j => SubField.single_le.2 (P.le_closure
      ⟨_, .coord j, rfl, fun _ _ l _ => ⟨l (SubField.sup_right (SubField.mem_iSup j (by simp))), rfl⟩⟩))
  obtain ⟨_, ⟨E, h, rfl, q⟩, d⟩ := Class.closure_iff.1 (this b) ε e0
  exact ⟨E, h, by rwa [dist_comm], q⟩

theorem mem_of_invariant (pack : K.HasPackings) (h : ∀ j, K.IsRoots (R j)) (m : ∀ j, a j ∈ R j) {B : Ω.Sub ι}
    (b : (K ⊔ ⨆ j, .single (a j) : SubField Ω) B) (inv : ∀ (F : SubField Ω) (σ : PartialFieldEmb F Ω), K ⊔ ⨆ j, .single (a j) ≤ F →
      (∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), K X → σ X = X) → σ B = B) : K B := by
  refine K.closed.of_dist fun ε e0 => ?_
  obtain ⟨E, ex, near, subst⟩ := exists_expression R b (half_pos e0)
  let 𝒪 := {O // IsOpen O ∧ a ∈ O ∧ ∀ᶠ q in substitutions K R a, K (q.label (q.x ⁻¹' O))}
  have : Nonempty 𝒪 := ⟨univ, by simp⟩
  obtain ⟨⟨O, op, self, ev⟩, miss⟩ := ((isCompact_univ_pi fun j => (h j).isCompact).inter_right
    (isClosed_le (continuous_const (y := ε / 2)) (ex.1.dist (continuous_const (y := B))))).elim_directed_family_closed (fun O : 𝒪 => closure O.1)
    (fun _ => isClosed_closure) (by
      refine disjoint_left.2 fun x ⟨r, far⟩ cl => ?_
      obtain ⟨F, σ, l, f, e⟩ := exists_partialFieldEmbedding_of_le (K := K) (R := R) (a := a) (x := x)
        (fun j => let ⟨_, _, _, c, _, e⟩ := h j; let ⟨t, p⟩ := e.ge (r j trivial); let ⟨t', q⟩ := e.ge (m j); p ▸ q ▸ c t t')
        fun k => le_of_forall_lt_imp_le_of_dense fun s l => closure_lt_subset_le continuous_const (continuous_rk.comp k.1)
          (mem_iInter.1 cl ⟨_, isOpen_lt continuous_const (continuous_rk.comp k.1), l, k.2.mono fun _ r => r.event pack s⟩)
      obtain ⟨y, q⟩ := subst F σ l f
      rw [← σ.dist_eq y (l b), q, inv F σ l f, funext e] at near
      exact near.not_ge far)
    fun ⟨O, o, s, e⟩ ⟨O', o', s', e'⟩ => ⟨⟨O ∩ O', o.inter o', ⟨s, s'⟩, (e.and e').mono fun q k => by
      rw [preimage_inter, q.label.inter (o.preimage q.continuous).measurableSet (o'.preimage q.continuous).measurableSet]; exact K.inf k.1 k.2⟩,
      closure_mono inter_subset_left, closure_mono inter_subset_right⟩
  have := substitutions_neBot h m
  obtain ⟨q, r, k⟩ := (ex.2.and ev).exists
  replace op := op.preimage q.continuous
  exact r.condition op.measurableSet k (op.measure_ne_zero _ (q.self.imp fun _ e => by rwa [mem_preimage, e]))
    (fun t o => le_of_not_ge fun far => disjoint_left.1 miss ⟨fun j _ => q.mem t j, far⟩ (subset_closure o)) (half_lt_self e0)

end

def SubField.Splits (K N : SubField Ω) : Prop :=
  K ≤ N ∧ ∀ F, K ≤ F → (∀ ⦃ι : Type⦄ [Finite ι] ⦃R : Set (Ω.Sub ι)⦄, K.IsRoots R → (∀ X ∈ R, N X) → ∀ X ∈ R, F X) → N ≤ F

theorem SubField.Splits.isGaloisExt (h : K.Splits N) (pack : K.HasPackings) : IsGaloisExt K N := by
  obtain ⟨l, gen⟩ := h
  obtain ⟨G, _, _, _, _, ρ, le, all⟩ := exists_compact_action (K.preimage N.incl) fun F k c ι _ X _ => by
    refine (preimage_image (F := F) N.incl).le (gen (F.image N.incl) (fun _ _ X x => ⟨N.toLin X, k (by simpa [l x]), by simp [l x]⟩)
      (fun ι _ R r n X x => ?_) (N.incl_mem X))
    obtain ⟨X, rfl⟩ := N.exists_incl (n X x)
    refine ⟨X, c ι X _ (N.incl.isometry.isClosedEmbedding.isCompact_preimage r.isCompact) fun σ f => ?_, rfl⟩
    simpa using r.apply_mem pack l ((N.incl.comp σ).compPartialFieldEmb N.toLin)
      (fun _ _ Y y => (congrArg (N.incl ·) (f (X := N.toLin Y) (by simpa [l y]))).trans (N.incl_toLin (l y))) x (N.incl_mem X)
  refine isGaloisExt_iff.2 ⟨l, (le.antisymm fun ι _ B b => ?_) ▸ ρ.isGalois⟩
  let J := {p : Σ e : BundledSubspace Ω, Set (Ω.Sub e.ι) // K.IsRoots p.2 ∧ p.1.val ∈ p.2}
  have big : N ≤ K ⊔ ⨆ j : J, .single j.1.1.val :=
    gen _ le_sup_left fun _ _ R r _ X x => sup_right (mem_iSup (⟨⟨⟨X⟩, R⟩, r, x⟩ : J) (single_self X))
  refine mem_of_invariant (R := fun j : J => j.1.2) pack (·.2.1) (·.2.2) (big (N.incl_mem B)) fun F σ k f => ?_
  replace k := big.trans k
  have into : N ≤ σ.preimage N := gen _ (fun ι _ X x => ⟨k (l x), show N (σ X) from (f ι X x).symm ▸ l x⟩)
    fun _ _ _ r n X x => ⟨k (n X x), n _ (r.apply_mem pack (l.trans k) σ f x (k (n X x)))⟩
  obtain ⟨τ, e⟩ := N.incl.exists_lift (σ.restrict k).toSitedFieldEmbedding fun _ _ X => N.range_incl.ge (into (N.incl_mem X)).2
  obtain ⟨g, rfl⟩ := all τ fun ι _ X x => N.incl.eq_iff.1 ((e X).trans (f ι _ x))
  exact (e B).symm.trans (congrArg _ (ρ.fixed_apply.1 b g))

variable [Complete L]

omit [Complete Ω] in
theorem GalExt.of_stable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (E : GalExt K N G) (j : SitedFieldEmbedding L Ω)
    {F : SubField L} (h : ∀ g, F ≤ ((E g).preimage (F.image j)).preimage j) : IsGaloisExt (K.preimage j ⊓ F) F := by
  have n {ι : Type} [Finite ι] (X : F.lin.Sub ι) : N (j (F.incl X)) := (h 1 (F.incl_mem X)).1
  let i := (N.toLin.comp (j.toPartialFieldEmb F) fun _ _ _ x => (h 1 x).1).toSitedFieldEmbedding
  have q {ι : Type} [Finite ι] (X : F.lin.Sub ι) : N.incl (i X) = j (F.incl X) := N.incl_toLin (n X)
  obtain ⟨ρ, e⟩ := E.action.exists_induced i fun g _ _ X =>
    let ⟨Y, y, e⟩ := (h g (F.incl_mem X)).2; ⟨F.toLin Y, trivial, N.incl.eq_iff.1 (by rw [incl_action, q, q, F.incl_toLin y, e])⟩
  refine isGaloisExt_iff.2 ⟨inf_le_right, ?_⟩
  convert ρ.isGalois; apply SubField.ext; intro ι _ X
  simp only [SubField.preimage_apply, SubField.inf_apply, F.incl_mem, and_true, E.fixed_iff, n, true_and, ρ.fixed_apply]
  simp [← q, ← incl_action, ← e]

theorem isGaloisExt_of_roots (j : SitedFieldEmbedding L Ω) (pack : K.HasPackings) {I : Type*} {T : I → Type*} {α : I → Type} [∀ i, Finite (α i)]
    (A : ∀ i, T i → L.Sub (α i)) (h : ∀ i, K.IsRoots (range fun t => j (A i t))) :
    IsGaloisExt (K.preimage j) (K.preimage j ⊔ ⨆ i, ⨆ t, .single (A i t)) := by
  set F := K.preimage j ⊔ ⨆ i, ⨆ t, .single (A i t)
  have m i t : F (A i t) := SubField.sup_right (SubField.mem_iSup i (SubField.mem_iSup t (by simp)))
  have n i t : (K ⊔ F.image j) (j (A i t)) := SubField.sup_right ⟨_, m i t, rfl⟩
  obtain ⟨G, _, _, _, _, _, ⟨E⟩⟩ := SubField.Splits.isGaloisExt (N := K ⊔ F.image j) ⟨le_sup_left, fun _ l k => sup_le l ((SubField.gc j _ _).2
    (sup_le (fun _ _ _ x => l x) (iSup₂_le fun i t => SubField.single_le.2 (k (h i) (forall_mem_range.2 (n i)) _ ⟨t, rfl⟩))))⟩ pack
  rw [← inf_eq_left.2 (le_sup_left : K.preimage j ≤ F)]
  refine E.of_stable j fun g => sup_le (fun _ _ X x => ⟨E.le x, X, SubField.sup_left x, ((E.fixed_iff.1 x).2 g).symm⟩)
    (iSup₂_le fun i t => SubField.single_le.2 ⟨n i t, ?_⟩)
  obtain ⟨t', e⟩ := (h i).apply_mem pack E.le (E g) (fun _ _ _ x => (E.fixed_iff.1 x).2 g) ⟨t, rfl⟩ (n i t)
  exact ⟨_, m i t', e⟩

end GaussianFoundations.Galois
end
end

-- Galois/Compositum.lean
section
noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology Set MeasureTheory
variable {L Ω : Lin} [Tensor L] [Tensor Ω] {ι : Type} [Finite ι] {K N : SubField L} {F M : SubField Ω} {X : L.Sub ι}
  {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

def SubField.HasRoots (F M : SubField Ω) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄, M X → ∃ R, F.IsRoots R ∧ X ∈ R ∧ ∀ Y ∈ R, M Y

theorem GalExt.eq (E : GalExt K N G) {g h} (e : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), N X → E g X = E h X) : g = h :=
  E.faithful_action.eq fun ι _ X => N.incl.eq_iff.1 (by simp [e])

theorem GalExt.fixes (E : GalExt K N G) (g) (x : K X) : E g X = X := (E.fixed_iff.1 x).2 g

theorem GalExt.continuous_of [CompactSpace G] (E : GalExt K N G) {T : Type*} [TopologicalSpace T] {f : T → G}
    (h : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), N X → Continuous fun t => E (f t) X) : Continuous f :=
  ((continuous_pi fun p : {p : BundledSubspace L // N p.val} => E.continuous p.2).isClosedEmbedding fun _ _ e =>
    E.eq fun _ _ X x => congrFun e ⟨⟨X⟩, x⟩).continuous_iff.2 (continuous_pi fun p => h _ _ p.2)

variable [Complete Ω]

theorem isGaloisExt_iSup (pack : F.HasPackings) {I : Sort*} {M : I → SubField Ω} (h : ∀ i, F.HasRoots (M i)) : IsGaloisExt F (F ⊔ ⨆ i, M i) :=
  SubField.Splits.isGaloisExt ⟨le_sup_left, fun _ l k => sup_le l (iSup_le fun i _ _ _ x =>
    let ⟨_, r, m, all⟩ := h i x; k r (fun Y y => SubField.sup_right (SubField.mem_iSup i (all Y y))) _ m)⟩ pack

theorem SubField.HasRoots.isGaloisExt (h : F.HasRoots M) (pack : F.HasPackings) : IsGaloisExt F (F ⊔ M) := by
  simpa using isGaloisExt_iSup pack fun _ : Unit => h

variable [Complete L] [IsTopologicalGroup G] [CompactSpace G]

theorem Action.isRoots (ρ : Action G L) (rich : ρ.fixed.Rich) (X : L.Sub ι) : ρ.fixed.IsRoots (range (ρ · X)) := by
  obtain ⟨F, H, _, _, _, _, _, _, π, ρ', x, l, -, s, f, fix, e⟩ := ρ.exists_small X
  obtain ⟨X, rfl⟩ := F.exists_incl x
  obtain ⟨R, c, o⟩ := exists_on X
  borelize H
  replace l := l.trans F.range_incl.ge
  obtain ⟨u, n⟩ := ρ'.exists_normal f (fix ▸ rich.preimage l)
  obtain ⟨S, cS, o'⟩ := u.exists_on
  obtain ⟨g, d⟩ := Site.exists_disjoint cS c
  replace o := On.compl o d.symm
  have : u.law.IsMulRightInvariant := ⟨fun h => by simpa using congrArg Label.law (n.image_eq h⁻¹).symm⟩
  have : u.law.inv.IsOpenPosMeasure := isOpenPosMeasure_of_mulLeftInvariant_of_compact univ isCompact_univ (by simp)
  have full : u.law.IsOpenPosMeasure := u.law.inv_inv ▸ inferInstance
  have r : ρ'.fixed.IsRoots (range (ρ' · X)) := ⟨⟨u.image (perm g), full⟩, _, ρ'.continuous X, by simp,
    .of_hasIntegral (o'.copy g) (fun h => (ρ' h).on o) (Label.hasIntegral_of_continuous (ρ'.continuous X) (o'.copy g) fun h => (ρ' h).on o)
      ((n.copy g).fixed_integral (o'.copy g) o), rfl⟩
  have := r.image F.incl
  rw [fix, SubField.image_preimage l, ← range_comp, ← s.range_comp] at this
  simpa only [Function.comp_def, e] using this

theorem SubField.IsGalois.hasRoots (h : K.IsGalois) (rich : K.Rich) (σ : SitedFieldEmbedding L Ω) (l : K ≤ F.preimage σ) : F.HasRoots σ.range := by
  obtain ⟨G, _, _, _, _, _, ρ, -, rfl⟩ := h
  rintro ι _ _ ⟨X, -, rfl⟩
  exact ⟨_, ((ρ.isRoots rich X).image σ).mono ((gc σ _ _).2 l), ⟨X, ⟨1, by simp⟩, rfl⟩, by simp⟩

namespace IsGaloisExt
variable (h : IsGaloisExt K N) (rich : K.Rich)
include h rich

theorem hasRoots (σ : PartialFieldEmb N Ω) (l : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), K X → F (σ X)) : F.HasRoots σ.range := by
  convert (isGaloisExt_iff.1 h).2.hasRoots (F := F) (rich.preimage (h.le.trans N.range_incl.ge)) σ.toSitedFieldEmbedding fun ι _ X => l ι _
  apply SubField.ext; intro _ _ _; exact ⟨fun ⟨X, x, e⟩ => ⟨N.toLin X, by simpa [x] using e⟩, fun ⟨X, _, e⟩ => ⟨_, N.incl_mem X, e⟩⟩

theorem hasRoots_self {F : SubField L} (l : K ≤ F) : F.HasRoots N := by
  convert h.hasRoots rich ((SitedFieldEmbedding.id L).toPartialFieldEmb N) fun _ _ _ x => l x
  apply SubField.ext; intro _ _ _; simp [PartialFieldEmb.range_apply]

theorem enlarge {F : SubField L} (l : K ≤ F) : IsGaloisExt F (F ⊔ N) := (h.hasRoots_self rich l).isGaloisExt (rich.1.mono l)

theorem of_le {F : SubField L} (l : K ≤ F) (k : F ≤ N) : IsGaloisExt F N := sup_eq_right.2 k ▸ h.enlarge rich l

theorem sup {N' : SubField L} (k : IsGaloisExt K N') : IsGaloisExt K (N ⊔ N') := by
  simpa [iSup_bool_eq, ← sup_assoc, h.le] using isGaloisExt_iSup (M := fun b => cond b N N') rich.1
    (Bool.forall_bool.2 ⟨k.hasRoots_self rich le_rfl, h.hasRoots_self rich le_rfl⟩)

omit rich in
theorem swaps {k : SubField L} (l : k ≤ K) (s : k.Swaps K) : k.Swaps N := by
  obtain ⟨le, G, _, _, _, _, _, ρ, -, e⟩ := isGaloisExt_iff.1 h
  replace le := le.trans N.range_incl.ge
  have := (ρ.swaps (k := k.preimage N.incl) (e ▸ (SubField.gc _).monotone_u l)
    (.of_image N.incl (by rwa [e, SubField.image_preimage le, SubField.image_preimage (l.trans le)]))).image N.incl
  rwa [SubField.image_preimage (l.trans le), ← SitedFieldEmbedding.range, N.range_incl] at this

theorem rich_of_intermediate {F : SubField L} (l : K ≤ F) (k : F ≤ N) : F.Rich := ⟨rich.1.mono l, (h.swaps le_rfl rich.2).mono l k⟩

end IsGaloisExt

theorem isGaloisExt_iff_splits (rich : K.Rich) : IsGaloisExt K N ↔ K.Splits N :=
  ⟨fun h => ⟨h.le, fun _ _ k _ _ _ x => let ⟨_, r, m, all⟩ := h.hasRoots_self rich le_rfl x; k r all _ m⟩, (·.isGaloisExt rich.1)⟩

theorem Action.fixing_fixedBy (ρ : Action G L) (f : ρ.Faithful) {H : Subgroup G} (c : IsClosed (H : Set G)) : ρ.fixing (ρ.fixedBy H) = H := by
  refine le_antisymm (fun g m => ?_) fun g m _ _ _ x => ρ.fixedBy_apply.1 x g m
  have : CompactSpace H := isCompact_iff_compactSpace.1 c.isCompact
  obtain ⟨h, e⟩ := (ρ.restrict H).conjugate (SitedFieldEmbedding.id L).toPoint (ρ g).toPoint fun _ _ _ x => m ((ρ.fixed_restrict H).le x)
  exact f.eq (g := g) (k := h) (fun _ _ X => e X) ▸ h.2

namespace GalExt
variable (E : GalExt K N G)

theorem subgroup {H : Subgroup G} {g : G} (c : IsClosed (H : Set G))
    (h : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), N X → (∀ h ∈ H, E h X = X) → E g X = X) : g ∈ H :=
  (E.action.fixing_fixedBy E.faithful_action c).le fun ι _ X x => by
    simpa [← incl_action] using h ι _ (N.incl_mem X) (by simpa [← incl_action] using x)

theorem exists_restriction (E' : GalExt F M H) (σ : PartialFieldEmb N Ω) (l : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), K X → F (σ X)) (k : σ.range ≤ M) :
    ∃ f : H →* G, Continuous f ∧ ∀ {ι : Type} [Finite ι] (h) {X : L.Sub ι}, N X → E' h (σ X) = σ (E (f h) X) := by
  have m ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄ (x : N X) : M (σ X) := k ⟨X, x, rfl⟩
  choose f e using fun h => E.conjugate σ ((E' h).comp σ m) fun ι _ X x => E'.fixes h (l ι X x)
  simp only [PartialFieldEmb.comp_apply] at e
  refine ⟨.mk' f fun g h => E.eq fun ι _ X x => (σ.eq_iff (E.mem _ x) (E.mem _ x)).1 ?_, E.continuous_of fun ι _ X x => ?_, fun h _ x => e h x⟩
  · rw [← e _ x, E'.mul_apply _ _ (m x), e _ x, e _ (E.mem _ x), E.mul_apply _ _ x]
  · exact continuous_iff_continuousAt.2 fun h => (σ.tendsto_iff (.of_forall fun _ => E.mem _ x) (E.mem _ x)).1
      (((E'.continuous (m x)).congr fun h => e h x).tendsto h)

theorem exists_onto [CompactSpace H] [T2Space G] (E' : GalExt F M H) (σ : PartialFieldEmb N Ω)
    (l : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), N X → (K X ↔ F (σ X))) (k : σ.range ≤ M) :
    ∃ f : H →* G, Continuous f ∧ Function.Surjective f ∧ ∀ {ι : Type} [Finite ι] (h) {X : L.Sub ι}, N X → E' h (σ X) = σ (E (f h) X) :=
  (E.exists_restriction E' σ (fun ι _ X x => (l ι X (E.le x)).1 x) k).imp fun f ⟨c, e⟩ => ⟨c, fun g =>
    E.subgroup (H := f.range) (isCompact_range c).isClosed fun ι _ X x i =>
      E.fixes g ((l ι X x).2 (E'.fixed_iff.2 ⟨k ⟨X, x, rfl⟩, fun h => by rw [e h x, i _ ⟨h, rfl⟩]⟩)), e⟩

theorem quotient [T2Space H] (π : G →* H) (c : Continuous π) (s : Function.Surjective π) :
    ∃ (F : SubField L) (E' : GalExt K F H), (∀ {ι : Type} [Finite ι] {X : L.Sub ι}, F X ↔ N X ∧ ∀ g, π g = 1 → E g X = X) ∧
      ∀ {ι : Type} [Finite ι] (g) {X : L.Sub ι}, F X → E' (π g) X = E g X := by
  let F := E.action.fixedBy π.ker
  obtain ⟨ρ₁, e₁⟩ := E.action.exists_induced F.incl fun g _ _ X => F.range_incl.ge <| E.action.fixedBy_apply.2 fun n (h : π n = 1) => by
    simpa [Action.mul_apply] using congrArg (E.action g ·) (E.action.fixedBy_apply.1 (F.incl_mem X) (g * n * g⁻¹) (by simp [h]))
  obtain ⟨ρ, e⟩ := ρ₁.exists_descend π c s fun g m _ _ X _ => F.incl.eq_iff.1 ((e₁ g X).trans (E.action.fixedBy_apply.1 (F.incl_mem X) g m))
  have mem {ι : Type} [Finite ι] {X : L.Sub ι} : (N.incl.comp F.incl).range X ↔ N X ∧ ∀ g, π g = 1 → E g X = X := by
    refine ⟨fun ⟨Y, _, q⟩ => q ▸ by simpa [← incl_action, F] using F.incl_mem Y, fun ⟨x, h⟩ => ?_⟩
    obtain ⟨X, rfl⟩ := N.exists_incl x
    simpa using F.exists_incl (X := X) (by simpa [← incl_action, F] using h)
  obtain ⟨E', q⟩ := ρ.exists_galExt (F := K) (s.forall.2 fun g h =>
    (E.action.fixing_fixedBy E.faithful_action (H := π.ker) (isClosed_singleton.preimage c)).le fun ι _ X x => by
      obtain ⟨X, rfl⟩ := F.exists_incl x; rw [← e₁, ← e, h]) (N.incl.comp F.incl) (by
    have key {ι : Type} [Finite ι] (X : F.lin.Sub ι) : K (N.incl (F.incl X)) ↔ ρ.fixed X := by simp [E.fixed_iff, ← incl_action, ← e₁, s.forall, e]
    apply SubField.ext; intro _ _ _; exact ⟨fun ⟨X, x, q⟩ => q ▸ (key X).2 x, fun x => by
      obtain ⟨X, -, rfl⟩ := mem.2 ⟨E.le x, fun g _ => E.fixes g x⟩; exact ⟨X, (key X).1 x, rfl⟩⟩) rfl
  exact ⟨_, E', mem, by rintro ι _ g _ ⟨X, -, rfl⟩; rw [q]; simp [e, e₁]⟩

variable [T2Space G]

omit [Complete L] in
theorem isGaloisExt (E : GalExt K N G) : IsGaloisExt K N := ⟨G, _, _, ‹_›, ‹_›, ‹_›, ⟨E⟩⟩

theorem intermediate (rich : K.Rich) {F : SubField L} (l : K ≤ F) (k : F ≤ N) (x : N X)
    (h : ∀ g, (∀ (κ : Type) [Finite κ] (Y : L.Sub κ), F Y → E g Y = Y) → E g X = X) : F X := by
  obtain ⟨H, _, _, _, _, _, ⟨E'⟩⟩ := E.isGaloisExt.of_le rich l k
  refine E'.fixed_iff.2 ⟨x, fun a => ?_⟩
  obtain ⟨g, e⟩ := E.conjugate ((SitedFieldEmbedding.id L).toPartialFieldEmb N) (E' a) fun _ _ _ y => E'.fixes a (l y)
  exact (e x).trans (h g fun _ _ _ y => (e (k y)).symm.trans (E'.fixes a y))

end GalExt

theorem compositum {I : Type} {L : I → Lin} [∀ i, Tensor (L i)] [∀ i, Complete (L i)] {K N : ∀ i, SubField (L i)} {G : I → Type} [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] [∀ i, CompactSpace (G i)] [∀ i, T2Space (G i)] (E : ∀ i, GalExt (K i) (N i) (G i))
    (σ : ∀ i, PartialFieldEmb (N i) Ω) (F : SubField Ω) (rich : ∀ i, (K i).Rich) (l : ∀ i (ι : Type) [Finite ι] (X : (L i).Sub ι), K i X → F (σ i X)) :
    ∃ (H : Subgroup (∀ i, G i)) (E' : GalExt F (F ⊔ ⨆ i, (σ i).range) H), IsClosed (H : Set (∀ i, G i)) ∧
      ∀ {ι : Type} [Finite ι] (h : H) (i) {X : (L i).Sub ι}, N i X → E' h (σ i X) = σ i (E i (h.1 i) X) := by
  obtain ⟨A, _, _, _, _, _, ⟨E'⟩⟩ : IsGaloisExt F (F ⊔ ⨆ i, (σ i).range) := by
    obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty I
    · rw [iSup_of_empty, sup_bot_eq]
      exact GalExt.isGaloisExt (G := Unit) ⟨fun _ => (SitedFieldEmbedding.id Ω).toPartialFieldEmb F, by simp, by simp, by simp, fun _ => continuous_const, by simp, by simp⟩
    exact isGaloisExt_iSup ((((rich i).preimage ((E i).le.trans (N i).range_incl.ge)).1.image (σ i).toSitedFieldEmbedding).mono
      ((SubField.gc _ _ _).2 fun ι _ _ => l i ι _)) fun i => (E i).isGaloisExt.hasRoots (rich i) _ (l i)
  choose f c e using fun i => (E i).exists_restriction E' (σ i) (l i) (le_sup_of_le_right (le_iSup (fun i => (σ i).range) i))
  let φ : A →* ∀ i, G i := .mk' (fun a i => f i a) (by simp [Pi.mul_def])
  have inj : Function.Injective φ := (injective_iff_map_eq_one φ).2 fun a h => E'.faithful_action a fun ι _ X => by
    let M := F ⊔ ⨆ i, (σ i).range
    have key {ι : Type} [Finite ι] {Y : Ω.Sub ι} (m : M Y) (q : E' a Y = Y) : ((SubField.equalizer (E'.action a) (.id _)).image M.incl) Y :=
      ⟨M.toLin Y, M.incl.eq_iff.1 ((E'.incl_action ..).trans ((congrArg (E' a ·) (M.incl_toLin m)).trans (q.trans (M.incl_toLin m).symm))), M.incl_toLin m⟩
    exact (SubField.preimage_image M.incl).le (SubField.mono (F := M) (sup_le (fun _ _ _ y => key (E'.le y) (E'.fixes a y))
      (iSup_le fun i _ _ _ y => key (SubField.sup_right (SubField.mem_iSup i y)) (by
        obtain ⟨Y, y, rfl⟩ := y; rw [e i a y, show f i a = 1 from congrFun h i, (E i).one_apply y]))) (M.incl_mem X))
  let q := MonoidHom.ofInjective inj
  have cφ : Continuous φ := continuous_pi c
  refine ⟨φ.range, ⟨fun h => E' (q.symm h), fun _ => E'.mem _, by simpa using @E'.one_apply, fun _ _ _ x => by simp [E'.mul_apply _ _ x],
    fun x => (E'.continuous x).comp (Continuous.continuous_symm_of_equiv_compact_to_t2 (f := q.toEquiv) (cφ.subtype_mk _)),
    fun g h => by simpa using E'.faithful _ h, E'.fixed_iff.trans (and_congr .rfl q.symm.surjective.forall)⟩, (isCompact_range cφ).isClosed,
    fun h i X x => ?_⟩
  obtain ⟨a, rfl⟩ := q.surjective h
  dsimp only; rw [q.symm_apply_apply]; exact e i a x

end GaussianFoundations.Galois
end
end

-- Galois/Closure.lean
section
noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Set
variable {L Ω Ω' : Lin} [Tensor L] [Tensor Ω] [Tensor Ω'] {ι : Type} [Finite ι] {K N N' : SubField Ω} {F M : SubField L}

def Presents (P : L.Sub ι) (S : Set Site) (R : Set (L.Sub ι)) : Prop :=
  ∃ (p : FullSupportLabelSampler L) (A : p.T → L.Sub ι), Continuous A ∧ (∀ t, rk (A t) = rk P) ∧ p.label.In (On S) ∧ (∀ t, On Sᶜ (A t)) ∧
    p.label.HasIntegral A P ∧ range A = R

variable [Complete L]

theorem SubField.IsRoots.presents {R : Set (L.Sub ι)} (h : F.IsRoots R) : ∃ P S, F P ∧ S.Countable ∧ Presents P S R :=
  let ⟨p, A, c, r, h, e⟩ := h; let ⟨g, S, P, n, o, a, _, x, i⟩ := h.exists_copy (⊥ : L.Sub Unit)
  ⟨P, S, x, n, ⟨p.label.image (perm g), p.full⟩, A, c, fun t => by simp [i.rk_eq, r _ t], o, a, i, e⟩

@[simp] theorem SubField.image_le_image (j : SitedFieldEmbedding L Ω) : F.image j ≤ M.image j ↔ F ≤ M := by rw [gc, preimage_image]

theorem SitedFieldEmbedding.image_le_range (j : SitedFieldEmbedding L Ω) (F : SubField L) : F.image j ≤ j.range := (SubField.image_le_image j).2 le_top

variable [Complete Ω]

theorem SubField.image_image (i : SitedFieldEmbedding L Ω) (j : SitedFieldEmbedding Ω Ω') : (F.image i).image j = F.image (j.comp i) := by apply SubField.ext; intro _ _ _; simp

theorem exists_closure (rich : K.Rich) :
    ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (j : SitedFieldEmbedding Ω Ω') (N : SubField Ω'), IsClosure (K.image j) N := by
  let I := {a : (Σ n, K.lin.Sub (Fin n)) × Set Site //
    ∃ (L : Lin) (_ : Tensor L) (_ : Complete L) (i : SitedFieldEmbedding K.lin L) (R : _), i.range.IsGalois ∧ Presents (i a.1.2) a.2 R}
  choose L _ _ i R gal pres using fun a : I => a.2
  have top : (⊤ : SubField K.lin).Rich := .of_image K.incl (by rwa [← SitedFieldEmbedding.range, K.range_incl])
  obtain ⟨Ω', _, _, j, h⟩ := amalgamate i gal (fun _ => top) fun _ => K.incl
  choose τ e using h
  refine ⟨Ω', _, ‹_›, j, _, isGaloisExt_iSup (rich.1.image j) fun a => (gal a).hasRoots (top.image _) (τ a) (by
    rintro _ _ _ ⟨X, -, rfl⟩; exact ⟨_, K.incl_mem X, (e a X).symm⟩), fun W _ _ j' M h ι _ X x => ?_⟩
  rw [SubField.image_image, isGaloisExt_iff] at h
  obtain ⟨k, q⟩ := M.incl.exists_lift ((j'.comp j).comp K.incl) fun _ _ X => M.range_incl.ge (h.1 ⟨_, K.incl_mem X, rfl⟩)
  have g : k.range.IsGalois := by
    convert h.2; apply SubField.ext; intro _ _ _
    exact ⟨fun ⟨X, _, e⟩ => ⟨_, K.incl_mem X, e ▸ (q X).symm⟩, fun ⟨X, x, e⟩ => ⟨K.toLin X, trivial, M.incl.eq_iff.1 (by simpa [q, x] using e)⟩⟩
  obtain ⟨B, b⟩ := M.exists_incl (M.reindex (e := Finite.equivFin ι) x)
  obtain ⟨T, roots, m, -⟩ := g.top.hasRoots_self (top.image k) le_rfl (X := B) trivial
  obtain ⟨_, S, ⟨P, -, rfl⟩, n, t⟩ := roots.presents
  let a : I := ⟨(⟨_, P⟩, S), _, _, inferInstance, k, T, g, t⟩
  obtain ⟨p, A, c, r, o, off, int, rfl⟩ := t
  obtain ⟨p', A', c', r', o', off', int', -⟩ := pres a
  let σ := j'.comp (τ a)
  obtain ⟨t, root⟩ := root_of_root ((top.1.image k).mono le_top) (.id _) M.incl (P := k P) (B := B) (q := ⟨p'.label.image σ.toEmb, p'.full⟩) int
    (((congrArg (j' ·) (e a P)).trans (q P).symm : σ (i a P) = _) ▸ int'.image σ) n o (o'.emb σ) off (fun t => σ.on (off' t)) c (σ.continuous.comp c')
    (fun t => let ⟨s, e⟩ := m; by rw [σ.rk_eq, r', ← e, r, Emb.rk_eq, Emb.rk_eq]) m
  refine ⟨_, SubField.sup_right (SubField.mem_iSup a ((τ a).range_self ((A' t).reindex (Finite.equivFin ι).symm))), ?_⟩
  simpa [σ] using congrArg (reindex (Finite.equivFin ι).symm) (root.trans b)

theorem IsGaloisExt.le_range (h : IsGaloisExt K N) (j : PartialFieldEmb N Ω') {M : SubField Ω'} (τ : PartialFieldEmb M Ω) (l : j.range ≤ M) (into : M ≤ τ.preimage N)
    (f : ∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), K X → τ (j X) = X) : M ≤ j.range := fun ι _ Y y => by
  obtain ⟨G, _, _, _, _, _, ⟨E⟩⟩ := h
  obtain ⟨g, e⟩ := E.conjugate (τ.comp j fun _ _ X x => l ⟨X, x, rfl⟩) ((SitedFieldEmbedding.id Ω).toPartialFieldEmb N) fun ι _ X x => (f ι X x).symm
  have x := E.mem g (into y).2
  exact ⟨_, x, (τ.eq_iff (l ⟨_, x, rfl⟩) y).1 (e (into y).2).symm⟩

namespace IsClosure

theorem le (h : IsClosure K N) (k : IsGaloisExt K N') : N' ≤ N := (SubField.image_le_image _).1 (h.2 _ (.id Ω) _ (k.image _))

theorem embeds (h : IsClosure K N) (g : IsGaloisExt F M) (rich : F.Rich) (σ : PartialFieldEmb F Ω) (l : σ.range ≤ K) :
    ∃ τ : PartialFieldEmb M Ω, M ≤ τ.preimage N ∧ ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, F X → τ X = σ X := by
  obtain ⟨W, _, _, j, τ, e⟩ := g.extend rich σ
  have pack : K.HasPackings := ((rich.preimage F.range_incl.ge).1.image σ.toSitedFieldEmbedding).mono fun _ _ _ ⟨X, x, e⟩ => l ⟨_, x, e⟩
  have le := le_sup_right.trans (h.2 W j _ ((g.hasRoots (F := K.image j) rich τ fun _ _ X x => ⟨_, l ⟨X, x, rfl⟩, (e x).symm⟩).isGaloisExt (pack.image j)))
  obtain ⟨r, inv⟩ := j.exists_inverse
  exact ⟨r.comp τ fun _ _ X x => let ⟨Y, _, e⟩ := le ⟨X, x, rfl⟩; ⟨Y, trivial, e⟩,
    fun _ _ X x => let ⟨Y, y, e⟩ := le ⟨X, x, rfl⟩; ⟨x, show N (r (τ X)) by rwa [← e, inv]⟩, fun x => by simp [e x, inv]⟩

variable [Complete Ω'] (j : SitedFieldEmbedding Ω Ω')

theorem image (h : IsClosure K N) : IsClosure (K.image j) (N.image j) :=
  ⟨h.1.image j, fun W _ _ k => by simpa only [SubField.image_image] using h.2 W (k.comp j)⟩

theorem of_image (h : IsClosure (K.image j) (N.image j)) (rich : K.Rich) : IsClosure K N := by
  have l := (SubField.image_le_image j).1 h.1.le
  have g : IsGaloisExt K N := by
    obtain ⟨G, _, _, _, _, _, ⟨E⟩⟩ := h.1
    simpa [l] using E.of_stable j (F := N) fun g _ _ X x => ⟨⟨X, x, rfl⟩, E.mem g ⟨X, x, rfl⟩⟩
  refine ⟨g, fun W _ _ k M m => ?_⟩
  obtain ⟨r, inv⟩ := k.exists_inverse; obtain ⟨r', inv'⟩ := j.exists_inverse
  obtain ⟨τ, into, e⟩ := h.embeds (m.sup (rich.image k) (g.image k)) (rich.image k) (j.compPartialFieldEmb (r.restrict (k.image_le_range _)))
    (by rintro _ _ _ ⟨_, ⟨X, x, rfl⟩, rfl⟩; simpa [inv] using x)
  exact le_sup_left.trans (g.le_range (k.toPartialFieldEmb N) (r'.comp τ fun _ _ _ x => let ⟨Y, _, e⟩ := (into x).2; ⟨Y, trivial, e⟩) le_sup_right
    (fun _ _ X x => let ⟨Y, y, e⟩ := (into x).2; ⟨x, show N (r' (τ X)) by rwa [← e, inv']⟩) fun _ _ X x => by simp [e ⟨X, x, rfl⟩, inv, inv'])

end IsClosure

theorem SubField.IsGalois.exists_closure (g : K.IsGalois) (rich : K.Rich) :
    ∃ (L : Lin) (_ : Tensor L) (_ : Complete L) (k : SitedFieldEmbedding Ω L), IsClosure (K.image k) ⊤ := by
  obtain ⟨W, _, _, j, N, h⟩ := Galois.exists_closure rich
  obtain ⟨k, e⟩ := N.incl.exists_lift j fun _ _ X => N.range_incl.ge (h.le (g.ext j) (j.range_self X))
  exact ⟨_, _, inferInstance, k, .of_image N.incl (by
    rwa [image_image, SitedFieldEmbedding.ext (σ := N.incl.comp k) (τ := j) fun _ _ => e, ← SitedFieldEmbedding.range, N.range_incl]) (rich.image k)⟩

omit [Complete Ω] in
theorem isGalois_top : (⊤ : SubField Ω).IsGalois :=
  ⟨Unit, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ⟨fun _ => .id Ω, by simp, by simp, fun _ => continuous_const⟩,
    fun _ _ => rfl, by apply SubField.ext; intro _ _ _; simp⟩

end GaussianFoundations.Galois
end
end

-- Integers/Minimality/DivisorDifference.lean
section
namespace GaussianFoundations.Integers.Minimal
open Lin.Sub Sheaf Places Filter Topology MeasureTheory Set
open scoped ENNReal

theorem exists_subseq {α : Type*} [MeasurableSpace α] {μ : Measure α} {u : ℕ → α → ℝ} (i : ∀ n, Integrable (u n) μ) (p : ∀ n, 0 ≤ᵐ[μ] u n)
    (t : Tendsto (fun n => ∫ v, u n v ∂μ) atTop (𝓝 0)) : ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ᵐ v ∂μ, Tendsto (fun n => u (f n) v) atTop (𝓝 0) := by
  refine (tendstoInMeasure_of_tendsto_eLpNorm (g := 0) one_ne_zero ?_).exists_seq_tendsto_ae
  refine (ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal t).congr fun n => ?_
  rw [sub_zero, eLpNorm_one_eq_lintegral_enorm (i n).1, ofReal_integral_eq_lintegral_ofReal (i n) (p n), lintegral_enorm_of_ae_nonneg (p n)]

variable {L : Lin} [World L] [Sheaves L] [Places L] {α : Type} {C : Constants L} {A : α → L.Sub Unit} {J J' : L.Place → ℝ}

theorem exists_tails (h : C.Regular A J) : ∃ I : ℕ → L.Sheaf Unit, (∀ n, C.sheaves A (I n)) ∧ Tendsto (fun n => sheafCorank (I n)) atTop (𝓝 0) ∧
    ∀ᵐ v, ∀ a ≥ 0, (a < J v → Tendsto (fun n => tail (I n) v a) atTop (𝓝 1)) ∧ (J v < a → Tendsto (fun n => tail (I n) v a) atTop (𝓝 0)) := by
  obtain ⟨I, s, t⟩ := h
  have i n := integrable_lenTo (I n) t.integrable
  have i' n := (integrable_locLen (I n)).sub (t.integrable.const_mul (rk (sat (I n))))
  have ae := ae_all_iff.2 fun n => ae_rk_mul_le (I n)
  obtain ⟨f, m, l⟩ := exists_subseq (u := fun n v => 2 * lenTo (I n) v (J v) + (locLen (I n) v - rk (sat (I n)) * J v))
    (fun n => ((i n).const_mul 2).add (i' n))
    (fun n => ae.mono fun v h => by dsimp; linarith [h n (J v), lenTo_nonneg (I n) v (J v)]) (by
      convert (t.waste.sub t.hid).add t.lenMod using 2 with n
      · rw [integral_add ((i n).const_mul 2) (by exact i' n), integral_sub (integrable_locLen _) (t.integrable.const_mul _), integral_locLen,
          integral_const_mul, integral_const_mul, waste, lenMod]; ring
      · simp)
  have c := t.cork.comp m.tendsto_atTop
  refine ⟨fun n => I (f n), fun _ => s _, c, ?_⟩
  filter_upwards [l, ae, t.nonneg] with v l ae (p : 0 ≤ J v) a a0
  constructor <;> intro lt
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using (l.div_const (J v - a)).const_sub 1) tendsto_const_nhds (fun n => ?_) fun _ => by simp
    dsimp; rw [sub_le_comm, le_div_iff₀ (sub_pos.2 lt)]
    have := le_lenTo_sub (I (f n)) v a0 lt.le
    simp only [Nat.card_unique, Nat.cast_one] at this
    linarith [ae (f n) (J v), lenTo_nonneg (I (f n)) v a]
  · refine squeeze_zero (by simp) (fun n => ?_) (by simpa using (l.div_const (a - J v)).add c)
    rw [← sub_le_iff_le_add, le_div_iff₀ (sub_pos.2 lt), sheafCorank_unit]
    have := lenTo_sub_le (I (f n)) v p lt.le
    simp only [Nat.card_unique, Nat.cast_one] at this
    linarith [ae (f n) a, lenTo_nonneg (I (f n)) v (J v)]

theorem prod_lt (μ ν : Measure ℝ≥0∞) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (a) :
    (μ.prod ν).real {e | e.1 < e.2} - (ν.real (Ioi a) - μ.real (Ioi a)) ∈ Icc (0 : ℝ) 1 := by
  have key {s t u : Set (ℝ≥0∞ × ℝ≥0∞)} (h : s ⊆ t ∪ u) := (measureReal_mono (μ := μ.prod ν) h).trans (measureReal_union_le t u)
  have h := key (s := univ ×ˢ Ioi a) (t := Ioi a ×ˢ univ) (u := {e | e.1 < e.2}) fun e => by simp; grind
  have h' := key (s := Ioi a ×ˢ univ) (t := univ ×ˢ Ioi a) (u := {e | e.1 < e.2}ᶜ) fun e => by simp; grind
  rw [probReal_compl_eq_one_sub (measurableSet_lt measurable_fst measurable_snd)] at h'
  simp only [measureReal_prod_prod, probReal_univ] at h h'
  constructor <;> linarith

variable [RegularDivisors L]

theorem exists_compare {I I' : L.Sheaf Unit} (h : C.sheaves A I) (h' : C.sheaves A I') (c : sheafCorank I' < 1 / 2) : ∃ J, C.Regular A J ∧
    ∀ᵐ v, ∀ a, (1 / 2 < tail I' v a - tail I v a → 0 < J v) ∧ (1 / 2 < tail I v a - tail I' v a → ¬0 < J v) := by
  obtain ⟨κ, _, Y, f, r, b, rfl⟩ := h
  obtain ⟨g, ap⟩ := exists_apart (sheaf Y) I'
  have lt : sheafCorank (sheaf Y ⊓ (move g I').comap f) < Nat.card κ - rk Y + 1 / 2 := by
    have : sheafCorank ((move g I').comap f) ≤ sheafCorank I' := by
      rw [← sheafCorank_move g I', sheafCorank_unit, sheafCorank, Hom.map_comap, rk_comap, exc]; linarith [rk_le_one (Lin.Sub.map f ⊤ ⊔ sat (move g I'))]
    linarith [cork_sup_add_cork_inf (sheaf Y) ((move g I').comap f), sheafCorank_nonneg (sheaf Y ⊔ (move g I').comap f), sheafCorank_sheaf b]
  refine ⟨_, C.regularLaws.quantile (Class.inf _ (C.sheaves_sheaf r) (Class.comap _ (C.sheaves_move g h'))) lt, ?_⟩
  filter_upwards [ae_lt_quantile_iff (sheaf Y ⊓ (move g I').comap f), tail_inf_comap f b ap.symm] with v q e a
  rw [q _ lt 0 le_rfl, e, law_move]
  obtain ⟨x, y⟩ := prod_lt (law ((sheaf Y).map f) v) (law I' v) (.ofReal a)
  unfold tail; constructor <;> intro <;> linarith

theorem regular_of_tendsto {u : ℕ → L.Place → ℝ} (i : Integrable J) (i' : Integrable J') (r : ∀ n, C.Regular A (u n)) (b : ∀ n, u n ≤ᵐ[volume] J)
    (t : ∀ᵐ v, ∀ᶠ n in atTop, u n v = J' v) : C.Regular A J' := by
  have := tendsto_integral_of_dominated_convergence (F := fun n v => |J' v - u n v|) (f := 0) (fun v => |J' v| + J v)
    (fun n => (i'.sub (r n).integrable).abs.1) (i'.abs.add i) (fun n => by
      filter_upwards [b n, (r n).nonneg] with v a (p : 0 ≤ u n v)
      rw [Real.norm_eq_abs, abs_abs]; linarith [abs_sub (J' v) (u n v), abs_of_nonneg p])
    (t.mono fun v h => tendsto_nhds_of_eventually_eq (h.mono (by simp +contextual)))
  refine C.regularLaws.closed i' fun ε e => ?_
  obtain ⟨n, h⟩ := (this.eventually_lt_const (u := ε) (by simpa)).exists
  exact ⟨_, r n, h⟩

theorem regular_support (h : C.Regular A J) (h' : C.Regular A J') : C.Regular A ({v | 0 < J' v}.indicator J) := by
  have r (n : ℕ) : C.Regular A (n • J') := by
    induction n with
    | zero => simpa using C.regularLaws.zero
    | succ n ih => rw [succ_nsmul]; exact C.regularLaws.add ih h'
  refine regular_of_tendsto h.integrable (h.integrable.indicator₀ (nullMeasurableSet_lt aemeasurable_const h'.integrable.aemeasurable))
    (fun n => C.regularLaws.inf h (r n)) (fun _ => .of_forall fun _ => inf_le_left) ?_
  filter_upwards [h.nonneg, h'.nonneg] with v (a : 0 ≤ J v) (b : 0 ≤ J' v)
  obtain e | p := b.eq_or_lt
  · simp [← e, a]
  · filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const p).eventually_ge_atTop (J v)] with n l using by simpa [p]

theorem regular_compl {s : Set L.Place} (h : C.Regular A J) (h' : C.Regular A (s.indicator J)) : C.Regular A (sᶜ.indicator J) := by
  obtain ⟨I, m, -, t⟩ := exists_tails (C.regularLaws.add h' h')
  obtain ⟨I', m', c, t'⟩ := exists_tails h
  obtain ⟨k, c⟩ := eventually_atTop.1 (c.eventually_lt_const one_half_pos)
  choose q r e using fun n => exists_compare (m (n + k)) (m' (n + k)) (c _ le_add_self)
  refine regular_of_tendsto h.integrable (indicator_compl s J ▸ h.integrable.sub h'.integrable) (fun n => regular_support h (r n))
    (fun _ => h.nonneg.mono fun v p => indicator_apply_le' (fun _ => le_rfl) fun _ => p) ?_
  have half {a b : ℕ → ℝ} (x : Tendsto a atTop (𝓝 1)) (y : Tendsto b atTop (𝓝 0)) : ∀ᶠ n in atTop, 1 / 2 < a (n + k) - b (n + k) :=
    (tendsto_add_atTop_nat k).eventually ((x.sub y).eventually_const_lt (by norm_num))
  filter_upwards [t, t', ae_all_iff.2 e, h.nonneg] with v t t' e (p : 0 ≤ J v)
  obtain z | p := p.eq_or_lt
  · simp [indicator, ← z]
  by_cases i : v ∈ s
  · filter_upwards [half ((t (3 / 2 * J v) (by positivity)).1 (by simp [i]; linarith)) ((t' (3 / 2 * J v) (by positivity)).2 (by linarith))] with n l
    simp [i, (e n _).2 l]
  · filter_upwards [half ((t' (J v / 2) (by positivity)).1 (by linarith)) ((t (J v / 2) (by positivity)).2 (by simp [i, p]))] with n l
    simp [i, (e n _).1 l]

end GaussianFoundations.Integers.Minimal
end

