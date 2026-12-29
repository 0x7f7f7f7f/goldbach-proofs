import Mathlib
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Common
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Counts
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Coords
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.DefMembership
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.FilteredRank
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Leading
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.LinearRank
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Projectors
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.RowDiamond

noncomputable section
open scoped Classical
open Finset.HasAntidiagonal

namespace Conjectures.LanglandsBridges.AdjointCollisionHilbertProducts

section DefFnsRank

private theorem lowerRank_wf' {A : Type} (b rank : List A → ℕ) :
    WellFounded (fun v w => b v < b w ∨ (b v = b w ∧ rank v < rank w)) := by
  have hw := InvImage.wf (fun w => (b w, rank w))
    (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)
  apply hw.mono
  intro v w h
  change Prod.Lex (· < ·) (· < ·) (b v, rank v) (b w, rank w)
  rcases h with h | ⟨he, h⟩
  · exact Prod.Lex.left _ _ h
  · rw [he]
    exact Prod.Lex.right _ h

private abbrev BadWord' {A : Type} (N : A → A → Prop) (n : ℕ) :=
  {w : List.Vector A n // ¬ ACG.normal N w.val}

private structure Cut' {A : Type} (N : A → A → Prop) (w : List A) where
  l : List A
  i : A
  j : A
  t : List A
  rel : N i j
  eq : w = l ++ i :: j :: t

private def pickCut' {A : Type} {N : A → A → Prop} {n : ℕ}
    (w : BadWord' N n) : Cut' N w.val.val := by
  apply Classical.choice
  have hw := w.property
  rw [ACG.normal, List.isChain_iff_forall_rel_of_append_cons_cons] at hw
  push Not at hw
  obtain ⟨i, j, l, t, he, h⟩ := hw
  exact ⟨⟨l, i, j, t, h, he⟩⟩

private def extendWord' {A K : Type} [Field K] (n : ℕ) :
    (List.Vector A n → K) →ₗ[K] (List A → K) where
  toFun f w := if hw : w.length = n then f ⟨w, hw⟩ else 0
  map_add' f g := by
    funext w
    by_cases h : w.length = n <;> simp [h]
    rfl
  map_smul' c f := by
    funext w
    by_cases h : w.length = n <;> simp [h]
    rfl

private theorem extendWord'_deg {A K : Type} [Field K] {n : ℕ}
    (f : List.Vector A n → K) : ACG.deg n (extendWord' n f) := by
  intro w hw
  by_contra hn
  exact hw (by simp [extendWord', hn])

private theorem extendWord'_at {A K : Type} [Field K] {n : ℕ}
    (f : List.Vector A n → K) (w : List.Vector A n) :
    extendWord' n f w.val = f w := by
  simp [extendWord', w.property]
  rfl

private def selectedRows' {A X K : Type} [Fintype A] [Field K]
    (N : A → A → Prop) (q : A → X → K)
    (d : List A → Module.Dual K (X → K)) (n : ℕ) :
    (List.Vector A n → K) →ₗ[K] (BadWord' N n → K) where
  toFun f w := ACG.row q d (extendWord' n f)
    (pickCut' w).l (pickCut' w).i (pickCut' w).j (pickCut' w).t
  map_add' f g := by
    funext w
    simp only [ACG.row, ACG.formAt, map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by
    funext w
    simp only [ACG.row, ACG.formAt, map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
      mul_smul, ← Finset.smul_sum]

private theorem off_degree_row' {A X K : Type} [Fintype A] [Field K]
    {q : A → X → K} {d : List A → Module.Dual K (X → K)}
    {n : ℕ} {f : List A → K} (hf : ACG.deg n f)
    (l : List A) (i j : A) (t : List A) (hw : (l ++ i :: j :: t).length ≠ n) :
    ACG.row q d f l i j t = 0 := by
  have hz (a b : A) : f (l ++ a :: b :: t) = 0 := by
    by_contra h
    exact hw (by simpa using hf _ h)
  simp [ACG.row, ACG.formAt, hz]

variable {A X K : Type} [Fintype A] [DecidableEq A] [Field K]

private theorem kernel_good' {N : A → A → Prop} {b : A → ℕ} {q : A → X → K}
    {d : List A → Module.Dual K (X → K)} {rank : List A → ℕ} {n : ℕ}
    (hp : ACG.Poset N) (hb : ACG.BasisOK N b q)
    (hd : ACG.Projections N b q d) (hr : ACG.Ranking N rank) {f : List.Vector A n → K}
    (hf : selectedRows' N q d n f = 0) : ACG.good q (extendWord' n f) := by
  apply ACG.rows_good hb hd
  suffices hall : ∀ w : List A, ∀ l i j t, w = l ++ i :: j :: t → N i j →
      ACG.row q d (extendWord' n f) l i j t = 0 from fun l i j t => hall _ l i j t rfl
  intro w
  induction w using (lowerRank_wf' (ACG.costW b) rank).induction with
  | h w ih =>
    rintro l i j t rfl hij
    by_cases hw : (l ++ i :: j :: t).length = n
    · have hdone : ACG.Done N b q d rank (extendWord' n f) (l ++ i :: j :: t) :=
        fun m a c u hac hl => ih _ hl m a c u rfl hac
      have hn : ¬ ACG.normal N (l ++ i :: j :: t) := by
        intro h
        exact (List.isChain_iff_forall_rel_of_append_cons_cons.mp h rfl) hij
      let v : BadWord' N n := ⟨⟨_, hw⟩, hn⟩
      exact (ACG.row_unique hp hb hd hr hij (pickCut' v).rel (pickCut' v).eq hdone).trans
        (congrFun hf v)
    · exact off_degree_row' (extendWord'_deg f) l i j t hw

private theorem card_normal_le_defFns {N : A → A → Prop} {b : A → ℕ} {q : A → X → K}
    (hp : ACG.Poset N) (hb : ACG.BasisOK N b q) (n : ℕ) :
    Fintype.card {w : List.Vector A n // ACG.normal N w.val} ≤
      Module.finrank K (ACG.DefFns q n) := by
  obtain ⟨d, hd⟩ := ACG.get_projections hb
  obtain ⟨r, hr⟩ := ACG.linear_rank hp
  let T := selectedRows' N q d n
  let e : T.ker →ₗ[K] ACG.DefFns q n := LinearMap.codRestrict (ACG.DefFns q n)
    ((extendWord' n).comp T.ker.subtype)
    (fun u => ACG.mem_defFns.mpr ⟨extendWord'_deg u.val, kernel_good' hp hb hd hr u.property⟩)
  have he : Function.Injective e := by
    intro u v h
    apply Subtype.ext
    funext w
    have hw : extendWord' n u.val w.val = extendWord' n v.val w.val :=
      congrArg (fun g : ACG.DefFns q n => g.val w.val) h
    rwa [extendWord'_at, extendWord'_at] at hw
  have hker_le := LinearMap.finrank_le_finrank_of_injective he
  have hsum := T.finrank_range_add_finrank_ker
  have hrange := T.range.finrank_le
  rw [Module.finrank_pi] at hsum hrange
  rw [Fintype.card_subtype_compl (fun w : List.Vector A n => ACG.normal N w.val)] at hrange
  have hcard := Fintype.card_subtype_le (fun w : List.Vector A n => ACG.normal N w.val)
  omega

private theorem defFns_le_graphFns {N : A → A → Prop} {b : A → ℕ} {q : A → X → K}
    (hb : ACG.BasisOK N b q) (n : ℕ) :
    Module.finrank K (ACG.DefFns q n) ≤ Module.finrank K (ACG.GraphFns K N n) := by
  apply ACG.filtered_le (ACG.costW b)
  intro f hf d hz
  obtain ⟨hdeg, hg⟩ := ACG.mem_defFns.mp hf
  refine ACG.mem_graphFns.mpr ⟨?_, ACG.leading_graph hb hg d hz⟩
  intro w hw
  exact hdeg w (fun h => hw (by simp [h]))

private theorem graphFns_le_card_normal [CharZero K] {N : A → A → Prop}
    (hp : ACG.Poset N) (n : ℕ) :
    Module.finrank K (ACG.GraphFns K N n) ≤
      Fintype.card {w : List.Vector A n // ACG.normal N w.val} := by
  let e : ACG.GraphFns K N n →ₗ[K] ({w : List.Vector A n // ACG.normal N w.val} → K) :=
    { toFun := fun f w => f.val w.val.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : Function.Injective e := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    obtain ⟨hd, hg⟩ := ACG.mem_graphFns.mp f.property
    apply Subtype.ext
    funext w
    by_cases hw : w.length = n
    · exact ACG.graph_zero hp hg (fun u hu hn => congrFun hf ⟨⟨u, hu⟩, hn⟩) w hw
    · by_contra h
      exact hw (hd w h)
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective he

theorem finrank_defFns_eq_numN [CharZero K] {N : A → A → Prop} {b : A → ℕ} {q : A → X → K}
    (hp : ACG.Poset N) (hb : ACG.BasisOK N b q) (n : ℕ) :
    Module.finrank K (ACG.DefFns q n) = ACG.numN N Finset.univ n := by
  have h1 := card_normal_le_defFns (K := K) hp hb n
  have h2 := defFns_le_graphFns (K := K) hb n
  have h3 := graphFns_le_card_normal (K := K) hp n
  have heq : Module.finrank K (ACG.DefFns q n) =
      Fintype.card {w : List.Vector A n // ACG.normal N w.val} := by omega
  rw [heq]
  let eqv : {w : List.Vector A n // ACG.normal N w.val} ≃
      {w : List A // w.length = n ∧ ACG.only Finset.univ w ∧ ACG.normal N w} :=
    { toFun := fun w => ⟨w.val.val, w.val.property, Finset.subset_univ _, w.property⟩
      invFun := fun w => ⟨⟨w.val, w.property.1⟩, w.property.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [ACG.numN, ← Nat.card_congr eqv, Nat.card_eq_fintype_card]

end DefFnsRank

section QuotientGrading

def quadRel (K : Type) [Field K] {V : Type} [AddCommGroup V] [Module K V]
    (X : Set V) : RingCon (TensorAlgebra K V) :=
  ringConGen (fun x y : TensorAlgebra K V =>
    ∃ v ∈ X, x = TensorAlgebra.ι K v * TensorAlgebra.ι K v ∧ y = 0)

def qMap {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (X : Set V) : TensorAlgebra K V →ₐ[K] (quadRel K X).Quotient :=
  RingCon.mkₐ K (quadRel K X)

def eMap {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (X : Set V) : V →ₗ[K] (quadRel K X).Quotient :=
  (qMap (K := K) X).toLinearMap.comp (TensorAlgebra.ι K)

def wordsSub {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (X : Set V) (m : ℕ) : Submodule K (quadRel K X).Quotient :=
  Submodule.span K (Set.range fun v : Fin m → V =>
    (List.ofFn fun j => eMap (K := K) X (v j)).prod)

theorem eMap_sq_zero {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {X : Set V} {v : V} (hv : v ∈ X) :
    eMap (K := K) X v * eMap (K := K) X v = 0 := by
  change ((TensorAlgebra.ι K v * TensorAlgebra.ι K v : TensorAlgebra K V) :
      (quadRel K X).Quotient) = ((0 : TensorAlgebra K V) : (quadRel K X).Quotient)
  exact (RingCon.eq (c := quadRel K X)).mpr (RingConGen.Rel.of _ _ ⟨v, hv, rfl, rfl⟩)

def liftQuadAlgHom {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {B : Type*} [Semiring B] [Algebra K B] (X : Set V)
    (φ : V →ₗ[K] B) (hφ : ∀ v ∈ X, φ v * φ v = 0) :
    (quadRel K X).Quotient →ₐ[K] B :=
  let F : TensorAlgebra K V →ₐ[K] B := TensorAlgebra.lift K φ
  have hcompat : ∀ x y : TensorAlgebra K V, quadRel K X x y → F x = F y := by
    intro x y hxy
    induction hxy with
    | of x y h =>
      rcases h with ⟨v, hv, rfl, rfl⟩
      simp [F, hφ v hv]
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
    | mul _ _ ih₁ ih₂ => rw [map_mul, map_mul, ih₁, ih₂]
  { toFun := fun z => Quotient.liftOn' z F hcompat
    map_one' := F.map_one
    map_mul' := fun x y => Quotient.inductionOn₂' x y F.map_mul
    map_zero' := F.map_zero
    map_add' := fun x y => Quotient.inductionOn₂' x y F.map_add
    commutes' := fun c => F.commutes c }

@[simp]
theorem liftQuadAlgHom_qMap {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {B : Type*} [Semiring B] [Algebra K B] (X : Set V)
    (φ : V →ₗ[K] B) (hφ : ∀ v ∈ X, φ v * φ v = 0) (u : TensorAlgebra K V) :
    liftQuadAlgHom X φ hφ (qMap X u) = TensorAlgebra.lift K φ u := rfl

@[simp]
theorem liftQuadAlgHom_eMap {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {B : Type*} [Semiring B] [Algebra K B] (X : Set V)
    (φ : V →ₗ[K] B) (hφ : ∀ v ∈ X, φ v * φ v = 0) (v : V) :
    liftQuadAlgHom X φ hφ (eMap X v) = φ v := by
  change liftQuadAlgHom X φ hφ (qMap X (TensorAlgebra.ι K v)) = φ v
  simp

theorem q_neg_mul {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {X : Set V} (a b : (quadRel K X).Quotient) : (-a) * b = -(a * b) :=
  eq_neg_of_add_eq_zero_left (by rw [← add_mul, neg_add_cancel, zero_mul])

theorem q_mul_neg {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {X : Set V} (a b : (quadRel K X).Quotient) : a * (-b) = -(a * b) :=
  eq_neg_of_add_eq_zero_left (by rw [← mul_add, neg_add_cancel, mul_zero])

theorem q_neg_mul_neg {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {X : Set V} (a b : (quadRel K X).Quotient) : (-a) * (-b) = a * b := by
  rw [q_neg_mul, q_mul_neg, neg_neg]

def parityQ {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (X : Set V) : (quadRel K X).Quotient →ₐ[K] (quadRel K X).Quotient :=
  liftQuadAlgHom X (- eMap (K := K) X) (fun v hv => by
    rw [LinearMap.neg_apply, q_neg_mul_neg]
    exact eMap_sq_zero (K := K) hv)

@[simp]
theorem parityQ_eMap {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (X : Set V) (v : V) :
    parityQ (K := K) X (eMap X v) = - eMap X v :=
  liftQuadAlgHom_eMap X (- eMap X) _ v

theorem parityQ_involutive {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (X : Set V) (z : (quadRel K X).Quotient) :
    parityQ (K := K) X (parityQ (K := K) X z) = z := by
  obtain ⟨u, rfl⟩ := RingCon.mkₐ_surjective (α := K) (quadRel K X) z
  have hhom : ((parityQ (K := K) X).comp (parityQ (K := K) X)).comp (qMap (K := K) X) =
      qMap (K := K) X := by
    apply TensorAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    change parityQ (K := K) X (parityQ (K := K) X (eMap (K := K) X v)) = eMap (K := K) X v
    rw [parityQ_eMap, map_neg, parityQ_eMap, neg_neg]
  exact AlgHom.congr_fun hhom u

theorem one_mem_wordsSub_zero {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (X : Set V) : (1 : (quadRel K X).Quotient) ∈ wordsSub (K := K) X 0 := by
  apply Submodule.subset_span
  exact ⟨Fin.elim0, by simp⟩

theorem eMap_mem_wordsSub_one {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (X : Set V) (v : V) : eMap (K := K) X v ∈ wordsSub (K := K) X 1 := by
  apply Submodule.subset_span
  exact ⟨fun _ => v, by simp⟩

theorem mul_mem_wordsSub {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (X : Set V) {m₁ m₂ : ℕ} {z₁ z₂ : (quadRel K X).Quotient}
    (h₁ : z₁ ∈ wordsSub (K := K) X m₁) (h₂ : z₂ ∈ wordsSub (K := K) X m₂) :
    z₁ * z₂ ∈ wordsSub (K := K) X (m₁ + m₂) := by
  revert z₂
  refine Submodule.span_induction (p := fun z₁ _ => ∀ {z₂},
      z₂ ∈ wordsSub X m₂ → z₁ * z₂ ∈ wordsSub X (m₁ + m₂)) ?_ ?_ ?_ ?_ h₁
  · rintro _ ⟨v₁, rfl⟩ z₂ hz₂
    refine Submodule.span_induction (p := fun z₂ _ =>
        (List.ofFn fun j => eMap X (v₁ j)).prod * z₂ ∈ wordsSub X (m₁ + m₂)) ?_ ?_ ?_ ?_ hz₂
    · rintro _ ⟨v₂, rfl⟩
      apply Submodule.subset_span
      refine ⟨Fin.append v₁ v₂, ?_⟩
      dsimp only
      rw [← List.prod_append]
      congr 1
      refine List.ext_getElem? fun k => ?_
      simp only [List.getElem?_append, List.getElem?_ofFn]
      by_cases hk : k < m₁
      · have hk' : k < m₁ + m₂ := by omega
        simp [hk, hk', Fin.append, Fin.addCases]
      · by_cases hk' : k < m₁ + m₂
        · have hk2 : k - m₁ < m₂ := by omega
          simp [hk, hk', hk2, Fin.append, Fin.addCases]
        · have hk2 : ¬ k - m₁ < m₂ := by omega
          simp [hk, hk', hk2]
    · simp
    · intro x y _ _ ihx ihy
      rw [mul_add]
      exact Submodule.add_mem _ ihx ihy
    · intro c x _ ihx
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c ihx
  · intro _ _
    simp
  · intro x y _ _ ihx ihy z₂ hz₂
    rw [add_mul]
    exact Submodule.add_mem _ (ihx hz₂) (ihy hz₂)
  · intro c x _ ihx z₂ hz₂
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c (ihx hz₂)

theorem parityQ_of_mem_wordsSub {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (X : Set V) {m : ℕ} {z : (quadRel K X).Quotient}
    (hz : z ∈ wordsSub (K := K) X m) :
    parityQ (K := K) X z = ((-1 : K) ^ m) • z := by
  refine Submodule.span_induction
    (p := fun z _ => parityQ (K := K) X z = ((-1 : K) ^ m) • z) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨v, rfl⟩
    have h1 : ∀ l : List V,
        parityQ (K := K) X ((l.map (eMap (K := K) X)).prod) =
        ((-1 : K) ^ l.length) • (l.map (eMap (K := K) X)).prod := by
      intro l
      induction l with
      | nil => simp
      | cons w tl ih =>
        have hns : ∀ (c : K) (y : (quadRel K X).Quotient), -(c • y) = (-c) • y :=
          fun c y => (eq_neg_of_add_eq_zero_left
            (by rw [← add_smul, neg_add_cancel, zero_smul])).symm
        rw [List.map_cons, List.prod_cons, map_mul, parityQ_eMap, ih,
          List.length_cons, pow_succ', neg_one_mul, q_neg_mul, mul_smul_comm, hns]
    have hofFn : (List.ofFn fun j => eMap (K := K) X (v j)) =
        (List.ofFn v).map (eMap (K := K) X) := by
      rw [List.map_ofFn]
      rfl
    dsimp only
    rw [hofFn, h1 (List.ofFn v), List.length_ofFn]
  · simp
  · intro x y _ _ ihx ihy
    rw [map_add, ihx, ihy, smul_add]
  · intro c x _ ihx
    rw [map_smul, ihx, smul_comm]

theorem wordsSub_zero_eq_bot_or_one {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (X : Set V) {z : (quadRel K X).Quotient} (hz : z ∈ wordsSub (K := K) X 0) :
    ∃ c : K, z = algebraMap K _ c := by
  refine Submodule.span_induction
    (p := fun z _ => ∃ c : K, z = algebraMap K _ c) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨v, rfl⟩
    exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩
  · rintro x y _ _ ⟨cx, rfl⟩ ⟨cy, rfl⟩
    exact ⟨cx + cy, (map_add _ cx cy).symm⟩
  · rintro c x _ ⟨cx, rfl⟩
    refine ⟨c * cx, ?_⟩
    rw [map_mul, ← Algebra.smul_def]

private abbrev FA (K A : Type) [Field K] := MonoidAlgebra K (FreeMonoid A)

private def toCoeffFA {K A : Type} [Field K] :
    FA K A ≃ₗ[K] (FreeMonoid A →₀ K) where
  toFun := MonoidAlgebra.coeff
  invFun := MonoidAlgebra.ofCoeff
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

private def ofCoeffFA {K A : Type} [Field K] :
    (FreeMonoid A →₀ K) ≃ₗ[K] FA K A :=
  toCoeffFA.symm

@[simp]
private theorem toCoeffFA_single {K A : Type} [Field K] (w : FreeMonoid A) (c : K) :
    toCoeffFA (MonoidAlgebra.single w c) = Finsupp.single w c := rfl

@[simp]
private theorem ofCoeffFA_single {K A : Type} [Field K] (w : FreeMonoid A) (c : K) :
    ofCoeffFA (Finsupp.single w c) = MonoidAlgebra.single w c := rfl

private def toFA {K V A : Type} [Field K] [AddCommGroup V] [Module K V]
    (B : Module.Basis A K V) : TensorAlgebra K V →ₐ[K] FA K A :=
  TensorAlgebra.lift K
    ((Finsupp.lsum K fun a : A =>
      LinearMap.toSpanSingleton K (FA K A)
        (MonoidAlgebra.of K (FreeMonoid A) (FreeMonoid.of a))).comp B.repr.toLinearMap)

private def fromFA {K V A : Type} [Field K] [AddCommGroup V] [Module K V]
    (B : Module.Basis A K V) : FA K A →ₐ[K] TensorAlgebra K V :=
  MonoidAlgebra.lift K (TensorAlgebra K V) (FreeMonoid A)
    (FreeMonoid.lift fun a : A => TensorAlgebra.ι K (B a))

private theorem toFA_ι_basis {K V A : Type} [Field K] [AddCommGroup V] [Module K V]
    (B : Module.Basis A K V) (a : A) :
    toFA B (TensorAlgebra.ι K (B a)) =
      MonoidAlgebra.single (FreeMonoid.of a) (1 : K) := by
  simp [toFA]

private theorem fromFA_single {K V A : Type} [Field K] [AddCommGroup V] [Module K V]
    (B : Module.Basis A K V) (w : FreeMonoid A) (c : K) :
    fromFA B (MonoidAlgebra.single w c) =
      c • (w.toList.map fun a => TensorAlgebra.ι K (B a)).prod := by
  dsimp [fromFA]
  rw [MonoidAlgebra.lift_single]
  congr 1
  rcases w with ⟨l⟩
  induction l with
  | nil => rfl
  | cons a tl ih =>
    have hcons : FreeMonoid.ofList (a :: tl) = FreeMonoid.of a * FreeMonoid.ofList tl := rfl
    rw [hcons, map_mul, FreeMonoid.lift_eval_of, ih]
    rfl

private theorem fromFA_comp_toFA {K V A : Type} [Field K] [AddCommGroup V] [Module K V]
    (B : Module.Basis A K V) :
    (fromFA B).comp (toFA B) = AlgHom.id K (TensorAlgebra K V) := by
  apply TensorAlgebra.hom_ext
  apply B.ext
  intro a
  change fromFA B (toFA B (TensorAlgebra.ι K (B a))) = TensorAlgebra.ι K (B a)
  rw [toFA_ι_basis, fromFA_single]
  simp

private theorem toFA_comp_fromFA {K V A : Type} [Field K] [AddCommGroup V] [Module K V]
    (B : Module.Basis A K V) :
    (toFA B).comp (fromFA B) = AlgHom.id K (FA K A) := by
  apply (MonoidAlgebra.lift K (FA K A) (FreeMonoid A)).symm.injective
  apply FreeMonoid.lift.symm.injective
  funext a
  change toFA B (fromFA B (MonoidAlgebra.single (FreeMonoid.of a) 1)) =
    MonoidAlgebra.single (FreeMonoid.of a) 1
  rw [fromFA_single]
  simp [toFA_ι_basis]

private def projFA {K A : Type} [Field K] (n : ℕ) : FA K A →ₗ[K] FA K A :=
  ofCoeffFA.toLinearMap.comp
    ((Finsupp.lsum K (M := K) fun w : FreeMonoid A =>
      if w.toList.length = n then Finsupp.lsingle w else 0).comp toCoeffFA.toLinearMap)

private theorem projFA_single {K A : Type} [Field K] (n : ℕ) (w : FreeMonoid A) (c : K) :
    projFA (K := K) (A := A) n (MonoidAlgebra.single w c) =
      if w.toList.length = n then MonoidAlgebra.single w c else 0 := by
  change ofCoeffFA ((Finsupp.lsum K (M := K) fun u : FreeMonoid A =>
    if u.toList.length = n then Finsupp.lsingle u else 0) (Finsupp.single w c)) = _
  rw [Finsupp.lsum_single]
  split_ifs
  · simp
  · simp

private theorem projFA_mul {K A : Type} [Field K] (n : ℕ) (x y : FA K A) :
    projFA n (x * y) =
      ∑ p ∈ antidiagonal n, projFA p.1 x * projFA p.2 y := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ =>
    simp only [add_mul, map_add, ih₁, ih₂, ← Finset.sum_add_distrib]
  | single w₁ c₁ =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ ih₁ ih₂ =>
      simp only [mul_add, map_add, ih₁, ih₂, ← Finset.sum_add_distrib]
    | single w₂ c₂ =>
      rw [MonoidAlgebra.single_mul_single, projFA_single, FreeMonoid.toList_mul,
        List.length_append]
      by_cases hlen : w₁.toList.length + w₂.toList.length = n
      · rw [ite_eq_left hlen, Finset.sum_eq_single (w₁.toList.length, w₂.toList.length)]
        · rw [projFA_single, ite_eq_left rfl, projFA_single, ite_eq_left rfl,
            MonoidAlgebra.single_mul_single]
        · intro p hp hne
          rw [projFA_single, projFA_single]
          by_cases hp1 : w₁.toList.length = p.1
          · have hp2 : w₂.toList.length ≠ p.2 := by
              intro hp2; apply hne; ext <;> omega
            rw [ite_eq_right hp2, mul_zero]
          · rw [ite_eq_right hp1, zero_mul]
        · intro hmem
          exact absurd (mem_antidiagonal.mpr hlen) hmem
      · rw [ite_eq_right hlen]
        symm
        refine Finset.sum_eq_zero fun p hp => ?_
        have hp_eq : p.1 + p.2 = n := mem_antidiagonal.mp hp
        rw [projFA_single, projFA_single]
        by_cases hp1 : w₁.toList.length = p.1
        · have hp2 : w₂.toList.length ≠ p.2 := by omega
          rw [ite_eq_right hp2, mul_zero]
        · rw [ite_eq_right hp1, zero_mul]

private theorem projFA_coeff_apply {K A : Type} [Field K] (n : ℕ)
    (y : FA K A) (w : FreeMonoid A) :
    (projFA n y).coeff w = if w.toList.length = n then y.coeff w else 0 := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b iha ihb =>
    have hadd : ∀ u v : FA K A, (u + v).coeff w = u.coeff w + v.coeff w := fun _ _ => rfl
    rw [map_add, hadd, hadd, iha, ihb]
    split_ifs <;> ring
  | single u c =>
    rw [projFA_single]
    by_cases hlen : u.toList.length = n
    · rw [ite_eq_left hlen]
      by_cases hwu : w = u
      · subst hwu; rw [ite_eq_left hlen]
      · have hzero : (MonoidAlgebra.single u c).coeff w = 0 :=
          Finsupp.single_eq_of_ne' (Ne.symm hwu)
        rw [hzero]
        split_ifs <;> rfl
    · rw [ite_eq_right hlen]
      have hz0 : (0 : FA K A).coeff w = 0 := rfl
      rw [hz0]
      by_cases hwn : w.toList.length = n
      · rw [ite_eq_left hwn]
        have hwu : u ≠ w := fun h => hlen (h ▸ hwn)
        exact (Finsupp.single_eq_of_ne' hwu).symm
      · rw [ite_eq_right hwn]

private theorem finsupp_sum_apply' {α M ι : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih =>
    rw [Finset.sum_cons, Finsupp.add_apply, ih, Finset.sum_cons]

private theorem exists_sum_projFA {K A : Type} [Field K] (x : FA K A) :
    ∃ M : ℕ, x = ∑ n ∈ Finset.range M, projFA n x := by
  let M := (x.coeff.support.sup fun w : FreeMonoid A => w.toList.length) + 1
  refine ⟨M, ?_⟩
  apply toCoeffFA.injective
  ext w
  rw [map_sum, finsupp_sum_apply']
  change x.coeff w = ∑ n ∈ Finset.range M, (projFA n x).coeff w
  simp_rw [projFA_coeff_apply]
  rw [Finset.sum_ite_eq]
  by_cases hw : x.coeff w = 0
  · split_ifs
    · rfl
    · exact hw
  · have hmem : w ∈ x.coeff.support := Finsupp.mem_support_iff.mpr hw
    have hlt : w.toList.length < M :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun u : FreeMonoid A => u.toList.length) hmem)
    rw [ite_eq_left (Finset.mem_range.mpr hlt)]

private def projU {K V A : Type} [Field K] [AddCommGroup V] [Module K V]
    (B : Module.Basis A K V) (n : ℕ) :
    TensorAlgebra K V →ₗ[K] TensorAlgebra K V :=
  (fromFA B).toLinearMap.comp ((projFA n).comp (toFA B).toLinearMap)

private theorem projU_mul {K V A : Type} [Field K] [AddCommGroup V] [Module K V]
    (B : Module.Basis A K V) (n : ℕ) (x y : TensorAlgebra K V) :
    projU B n (x * y) =
      ∑ p ∈ antidiagonal n, projU B p.1 x * projU B p.2 y := by
  dsimp [projU]
  rw [map_mul, projFA_mul, map_sum]
  refine Finset.sum_congr rfl fun p _ => map_mul (fromFA B) _ _

variable {K V A : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype A] [DecidableEq A]

omit [DecidableEq A] in
private theorem toFA_ι_projFA (B : Module.Basis A K V) (v : V) (n : ℕ) :
    projFA n (toFA B (TensorAlgebra.ι K v)) =
      if n = 1 then toFA B (TensorAlgebra.ι K v) else 0 := by
  have hv : v = ∑ a : A, B.repr v a • B a := (B.sum_repr v).symm
  conv_lhs => rw [hv]
  rw [map_sum, map_sum, map_sum]
  split_ifs with hn
  · subst hn
    conv_rhs => rw [hv, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul (TensorAlgebra.ι K), map_smul (toFA B), map_smul (projFA 1),
      toFA_ι_basis, projFA_single]
    rfl
  · refine Finset.sum_eq_zero fun a _ => ?_
    rw [map_smul (TensorAlgebra.ι K), map_smul (toFA B), map_smul (projFA n),
      toFA_ι_basis, projFA_single,
      ite_eq_right (show (FreeMonoid.of a).toList.length ≠ n from fun h => hn h.symm),
      smul_zero]

private theorem ringCon_finset_sum {R ι : Type*} [Semiring R] (c : RingCon R)
    (s : Finset ι) (f g : ι → R) (h : ∀ i ∈ s, c (f i) (g i)) :
    c (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.cons_induction with
  | empty => exact c.refl 0
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact RingCon.add c (h a (Finset.mem_cons_self a s))
      (ih fun i hi => h i (Finset.mem_cons.mpr (Or.inr hi)))

omit [DecidableEq A] in
private theorem quadRel_projU (B : Module.Basis A K V) (X : Set V)
    {x y : TensorAlgebra K V} (h : quadRel K X x y) (n : ℕ) :
    quadRel K X (projU B n x) (projU B n y) := by
  induction h generalizing n with
  | of x y hgen =>
    rcases hgen with ⟨v, hv, rfl, rfl⟩
    rw [map_zero (projU B n), projU_mul]
    by_cases hn2 : n = 2
    · subst hn2
      have hsingle : (∑ p ∈ antidiagonal 2,
          projU B p.1 (TensorAlgebra.ι K v) * projU B p.2 (TensorAlgebra.ι K v)) =
          TensorAlgebra.ι K v * TensorAlgebra.ι K v := by
        rw [Finset.sum_eq_single (1, 1)]
        · have h1 : projU B 1 (TensorAlgebra.ι K v) = TensorAlgebra.ι K v := by
            dsimp [projU]
            rw [toFA_ι_projFA, ite_eq_left rfl]
            exact AlgHom.congr_fun (fromFA_comp_toFA B) (TensorAlgebra.ι K v)
          rw [h1]
        · intro p hp hne
          have hp_eq : p.1 + p.2 = 2 := mem_antidiagonal.mp hp
          dsimp [projU]
          rw [toFA_ι_projFA, toFA_ι_projFA]
          by_cases hp1 : p.1 = 1
          · have hp2 : p.2 ≠ 1 := by
              intro hp2; apply hne; ext <;> omega
            rw [ite_eq_right hp2, map_zero, mul_zero]
          · rw [ite_eq_right hp1, map_zero, zero_mul]
        · intro hmem
          have h11 : ((1, 1) : ℕ × ℕ) ∈ antidiagonal 2 := mem_antidiagonal.mpr rfl
          exact absurd h11 hmem
      rw [hsingle]
      exact RingConGen.Rel.of _ _ ⟨v, hv, rfl, rfl⟩
    · have hzero : (∑ p ∈ antidiagonal n,
          projU B p.1 (TensorAlgebra.ι K v) * projU B p.2 (TensorAlgebra.ι K v)) = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        have hp_eq : p.1 + p.2 = n := mem_antidiagonal.mp hp
        dsimp [projU]
        rw [toFA_ι_projFA, toFA_ι_projFA]
        by_cases hp1 : p.1 = 1
        · have hp2 : p.2 ≠ 1 := by omega
          rw [ite_eq_right hp2, map_zero, mul_zero]
        · rw [ite_eq_right hp1, map_zero, zero_mul]
      rw [hzero]
      exact RingCon.refl (quadRel K X) 0
  | refl x => exact RingCon.refl (quadRel K X) _
  | symm _ ih => exact RingCon.symm (quadRel K X) (ih n)
  | trans _ _ ih₁ ih₂ => exact RingCon.trans (quadRel K X) (ih₁ n) (ih₂ n)
  | add _ _ ih₁ ih₂ =>
    rw [map_add (projU B n), map_add (projU B n)]
    exact RingCon.add (quadRel K X) (ih₁ n) (ih₂ n)
  | mul _ _ ih₁ ih₂ =>
    rw [projU_mul, projU_mul]
    exact ringCon_finset_sum (quadRel K X) (antidiagonal n) _ _
      (fun p _ => RingCon.mul (quadRel K X) (ih₁ p.1) (ih₂ p.2))

def projQ (B : Module.Basis A K V) (X : Set V) (n : ℕ) :
    (quadRel K X).Quotient →ₗ[K] (quadRel K X).Quotient where
  toFun z := Quotient.liftOn' z (fun u => qMap X (projU B n u))
    (fun _ _ h => (RingCon.eq (c := quadRel K X)).mpr (quadRel_projU B X h n))
  map_add' x y := Quotient.inductionOn₂' x y fun u v => by
    change qMap X (projU B n (u + v)) = qMap X (projU B n u) + qMap X (projU B n v)
    rw [map_add, map_add]
  map_smul' c x := Quotient.inductionOn' x fun u => by
    change qMap X (projU B n (c • u)) = c • qMap X (projU B n u)
    rw [map_smul, map_smul]

@[simp]
theorem projQ_qMap (B : Module.Basis A K V) (X : Set V) (n : ℕ)
    (u : TensorAlgebra K V) :
    projQ B X n (qMap X u) = qMap X (projU B n u) := rfl

theorem projQ_mem_wordsSub (B : Module.Basis A K V) (X : Set V) (n : ℕ)
    (z : (quadRel K X).Quotient) :
    projQ B X n z ∈ wordsSub (K := K) X n := by
  obtain ⟨u, rfl⟩ := RingCon.mkₐ_surjective (α := K) (quadRel K X) z
  change qMap X (projU B n u) ∈ wordsSub X n
  dsimp [projU]
  generalize toFA B u = y
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y₁ y₂ ih₁ ih₂ =>
    rw [map_add, map_add, map_add]
    exact Submodule.add_mem _ ih₁ ih₂
  | single w c =>
    rw [projFA_single]
    split_ifs with hlen
    · rw [fromFA_single, map_smul]
      apply Submodule.smul_mem
      rw [map_list_prod]
      apply Submodule.subset_span
      refine ⟨fun j : Fin n => B (w.toList.get (Fin.cast hlen.symm j)), ?_⟩
      dsimp only
      congr 1
      refine List.ext_getElem? fun k => ?_
      simp only [List.getElem?_ofFn, List.getElem?_map]
      by_cases hk : k < n
      · have hk' : k < w.toList.length := by omega
        simp [hk, hk', eMap]
      · have hk' : ¬ k < w.toList.length := by omega
        simp [hk, hk']
    · simp

theorem projQ_of_mem_wordsSub (B : Module.Basis A K V) (X : Set V)
    {m n : ℕ} {z : (quadRel K X).Quotient} (hz : z ∈ wordsSub (K := K) X m) :
    projQ B X n z = if m = n then z else 0 := by
  refine Submodule.span_induction
    (p := fun z _ => projQ B X n z = if m = n then z else 0) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨v, rfl⟩
    dsimp only
    have hprod_eq : (List.ofFn fun j => eMap X (v j)).prod =
        qMap X ((List.ofFn fun j => TensorAlgebra.ι K (v j)).prod) := by
      rw [map_list_prod]
      congr 1
      refine List.ext_getElem? fun k => ?_
      simp [eMap]
    rw [hprod_eq, projQ_qMap]
    have hlist : ∀ (l : List V) (k : ℕ),
        projU B k ((l.map (TensorAlgebra.ι K)).prod) =
          if l.length = k then (l.map (TensorAlgebra.ι K)).prod else 0 := by
      intro l
      induction l with
      | nil =>
        intro k
        simp only [List.map_nil, List.prod_nil, List.length_nil]
        dsimp [projU]
        have h1 : toFA B 1 = MonoidAlgebra.single (1 : FreeMonoid A) (1 : K) := rfl
        rw [h1, projFA_single]
        by_cases hn0 : 0 = k
        · subst hn0
          have hlen1 : (1 : FreeMonoid A).toList.length = 0 := rfl
          rw [ite_eq_left hlen1, ite_eq_left rfl]
          exact AlgHom.congr_fun (fromFA_comp_toFA B) 1
        · have hne : (1 : FreeMonoid A).toList.length ≠ k := by
            change 0 ≠ k; exact hn0
          rw [ite_eq_right hne, ite_eq_right hn0, map_zero]
      | cons w tl ih =>
        intro k
        simp only [List.map_cons, List.prod_cons, List.length_cons]
        rw [projU_mul]
        rcases k with _ | n'
        · rw [ite_eq_right (Nat.succ_ne_zero _)]
          have hant0 : antidiagonal (0 : ℕ) = {(0, 0)} := rfl
          rw [hant0, Finset.sum_singleton]
          have h0 : projU B 0 (TensorAlgebra.ι K w) = 0 := by
            dsimp [projU]
            rw [toFA_ι_projFA, ite_eq_right (by omega), map_zero]
          rw [h0, zero_mul]
        · rw [Finset.sum_eq_single (1, n')]
          · have h1 : projU B 1 (TensorAlgebra.ι K w) = TensorAlgebra.ι K w := by
              dsimp [projU]
              rw [toFA_ι_projFA, ite_eq_left rfl]
              exact AlgHom.congr_fun (fromFA_comp_toFA B) (TensorAlgebra.ι K w)
            rw [h1, ih n']
            by_cases htl : tl.length = n'
            · subst htl; rw [ite_eq_left rfl, ite_eq_left rfl]
            · have htl1 : tl.length + 1 ≠ n' + 1 := by omega
              rw [ite_eq_right htl, ite_eq_right htl1, mul_zero]
          · intro p hp hne
            have hp_eq : p.1 + p.2 = n' + 1 := mem_antidiagonal.mp hp
            have hp1_ne : p.1 ≠ 1 := by
              intro hp1; apply hne; ext <;> omega
            have h0 : projU B p.1 (TensorAlgebra.ι K w) = 0 := by
              dsimp [projU]
              rw [toFA_ι_projFA, ite_eq_right hp1_ne, map_zero]
            rw [h0, zero_mul]
          · intro hmem
            have h1n : ((1, n') : ℕ × ℕ) ∈ antidiagonal (n' + 1) :=
              mem_antidiagonal.mpr (Nat.one_add n')
            exact absurd h1n hmem
    have hofFn : (List.ofFn fun j => TensorAlgebra.ι K (v j)) =
        (List.ofFn v).map (TensorAlgebra.ι K) := by
      rw [List.map_ofFn]
      rfl
    rw [hofFn, hlist (List.ofFn v) n, List.length_ofFn]
    split_ifs <;> simp
  · simp
  · intro x y _ _ ihx ihy
    rw [map_add, ihx, ihy]
    split_ifs <;> simp
  · intro c x _ ihx
    rw [map_smul, ihx]
    split_ifs <;> simp

theorem exists_sum_projQ (B : Module.Basis A K V) (X : Set V)
    (z : (quadRel K X).Quotient) :
    ∃ M : ℕ, z = ∑ n ∈ Finset.range M, projQ B X n z := by
  obtain ⟨u, rfl⟩ := RingCon.mkₐ_surjective (α := K) (quadRel K X) z
  obtain ⟨M, hM⟩ := exists_sum_projFA (toFA B u)
  refine ⟨M, ?_⟩
  have hu : u = fromFA B (toFA B u) :=
    (AlgHom.congr_fun (fromFA_comp_toFA B) u).symm
  conv_lhs => rw [hu, hM]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ => rfl

theorem finiteDimensional_wordsSub (B : Module.Basis A K V) (X : Set V) (n : ℕ) :
    FiniteDimensional K ↥(wordsSub (K := K) X n) := by
  let S : Set (quadRel K X).Quotient :=
    Set.range fun u : Fin n → A => (List.ofFn fun j => eMap X (B (u j))).prod
  have hfg : (Submodule.span K S).FG := Submodule.fg_span (Set.finite_range _)
  have hle : wordsSub X n ≤ Submodule.span K S := by
    intro z hz
    have heq : z = projQ B X n z := by
      rw [projQ_of_mem_wordsSub B X hz, ite_eq_left rfl]
    rw [heq]
    obtain ⟨u, rfl⟩ := RingCon.mkₐ_surjective (α := K) (quadRel K X) z
    change qMap X (projU B n u) ∈ Submodule.span K S
    dsimp [projU]
    generalize toFA B u = y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ ih₁ ih₂ =>
      rw [map_add, map_add, map_add]
      exact Submodule.add_mem _ ih₁ ih₂
    | single w c =>
      rw [projFA_single]
      split_ifs with hlen
      · rw [fromFA_single, map_smul]
        apply Submodule.smul_mem
        rw [map_list_prod]
        apply Submodule.subset_span
        refine ⟨fun j : Fin n => w.toList.get (Fin.cast hlen.symm j), ?_⟩
        dsimp only
        congr 1
        refine List.ext_getElem? fun k => ?_
        simp only [List.getElem?_ofFn, List.getElem?_map]
        by_cases hk : k < n
        · have hk' : k < w.toList.length := by omega
          simp [hk, hk', eMap]
        · have hk' : ¬ k < w.toList.length := by omega
          simp [hk, hk']
      · simp
  have : FiniteDimensional K ↥(Submodule.span K S) := Module.Finite.iff_fg.mpr hfg
  exact FiniteDimensional.of_injective (V₂ := ↥(Submodule.span K S))
    (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private def evalFA {K A : Type} [Field K] (f : List A → K) : FA K A →ₗ[K] K :=
  (Finsupp.lsum K (M := K) fun w : FreeMonoid A =>
    LinearMap.toSpanSingleton K K (f w.toList)).comp toCoeffFA.toLinearMap

private theorem evalFA_single {K A : Type} [Field K] (f : List A → K)
    (w : FreeMonoid A) (c : K) :
    evalFA f (MonoidAlgebra.single w c) = c * f w.toList := by
  simp [evalFA]

omit [DecidableEq A] in
private theorem evalFA_quad_vanish (B : Module.Basis A K V) (X : Set V)
    {f : List A → K} (hg : ACG.good (ACG.ax B X) f)
    (a b : TensorAlgebra K V) (v : V) (hv : v ∈ X) :
    evalFA f (toFA B (a * (TensorAlgebra.ι K v * TensorAlgebra.ι K v) * b)) = 0 := by
  rw [map_mul (toFA B), map_mul (toFA B), map_mul (toFA B)]
  generalize toFA B a = ya
  generalize toFA B b = yb
  induction ya using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a₁ a₂ ih₁ ih₂ =>
    rw [add_mul, add_mul, map_add, ih₁, ih₂, add_zero]
  | single wa ca =>
    induction yb using MonoidAlgebra.induction_linear with
    | zero => simp
    | add b₁ b₂ ih₁ ih₂ =>
      rw [mul_add, map_add, ih₁, ih₂, add_zero]
    | single wb cb =>
      have hv_sum : toFA B (TensorAlgebra.ι K v) =
          ∑ i : A, (ACG.ax B X i ⟨v, hv⟩) •
            (MonoidAlgebra.single (FreeMonoid.of i) (1 : K) : FA K A) := by
        have hrepr : v = ∑ i : A, B.repr v i • B i := (B.sum_repr v).symm
        conv_lhs => rw [hrepr]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, map_smul, toFA_ι_basis]
        rfl
      rw [hv_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, map_sum]
      simp_rw [Finset.mul_sum, Finset.sum_mul, map_sum]
      have hterm : ∀ i j : A,
          evalFA f (MonoidAlgebra.single wa ca *
            ((ACG.ax B X i ⟨v, hv⟩ • MonoidAlgebra.single (FreeMonoid.of i) 1) *
             (ACG.ax B X j ⟨v, hv⟩ • MonoidAlgebra.single (FreeMonoid.of j) 1)) *
            MonoidAlgebra.single wb cb) =
          (ca * cb) * (f (wa.toList ++ i :: j :: wb.toList) *
            ACG.mon (ACG.ax B X) [i, j] ⟨v, hv⟩) := by
        intro i j
        rw [smul_mul_smul_comm, MonoidAlgebra.single_mul_single, one_mul,
          mul_smul_comm, smul_mul_assoc, map_smul,
          MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
          evalFA_single]
        have hlist : (wa * (FreeMonoid.of i * FreeMonoid.of j) * wb).toList =
            wa.toList ++ i :: j :: wb.toList := by
          change (wa.toList ++ [i, j]) ++ wb.toList = wa.toList ++ i :: j :: wb.toList
          simp
        rw [hlist]
        simp [ACG.mon, smul_eq_mul]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hform := congrFun (hg wa.toList wb.toList) ⟨v, hv⟩
      simp only [ACG.formAt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hform
      rw [hform, mul_zero]

private theorem evalFA_compat_quadRel (B : Module.Basis A K V) (X : Set V)
    {f : List A → K} (hg : ACG.good (ACG.ax B X) f)
    {x y : TensorAlgebra K V} (h : quadRel K X x y) :
    ∀ a b : TensorAlgebra K V,
      evalFA f (toFA B (a * x * b)) = evalFA f (toFA B (a * y * b)) := by
  induction h with
  | of x y hgen =>
    rcases hgen with ⟨v, hv, rfl, rfl⟩
    intro a b
    rw [evalFA_quad_vanish B X hg a b v hv, mul_zero, zero_mul, map_zero, map_zero]
  | refl _ => intro _ _; rfl
  | symm _ ih => intro a b; exact (ih a b).symm
  | trans _ _ ih₁ ih₂ => intro a b; exact (ih₁ a b).trans (ih₂ a b)
  | add _ _ ih₁ ih₂ =>
    intro a b
    rw [mul_add, add_mul, map_add, map_add, ih₁ a b, ih₂ a b, ← map_add, ← map_add,
      ← add_mul, ← mul_add]
  | mul h₁ h₂ ih₁ ih₂ =>
    rename_i w1 x1 y1 z1
    intro a b
    calc
      evalFA f (toFA B (a * (w1 * y1) * b))
        = evalFA f (toFA B (a * w1 * (y1 * b))) := by simp only [mul_assoc]
      _ = evalFA f (toFA B (a * x1 * (y1 * b))) := ih₁ a (y1 * b)
      _ = evalFA f (toFA B ((a * x1) * y1 * b)) := by simp only [mul_assoc]
      _ = evalFA f (toFA B ((a * x1) * z1 * b)) := ih₂ (a * x1) b
      _ = evalFA f (toFA B (a * (x1 * z1) * b)) := by simp only [mul_assoc]

private def defFnToDualQ (B : Module.Basis A K V) (X : Set V)
    {n : ℕ} (f : ACG.DefFns (ACG.ax B X) n) :
    Module.Dual K (quadRel K X).Quotient where
  toFun z := Quotient.liftOn' z (fun u => evalFA f.val (toFA B u))
    (fun x y h => by
      have h1 := evalFA_compat_quadRel B X (ACG.mem_defFns.mp f.property).2 h 1 1
      simpa using h1)
  map_add' z₁ z₂ := Quotient.inductionOn₂' z₁ z₂ fun u₁ u₂ => by
    change evalFA f.val (toFA B (u₁ + u₂)) =
      evalFA f.val (toFA B u₁) + evalFA f.val (toFA B u₂)
    rw [map_add, map_add]
  map_smul' c z := Quotient.inductionOn' z fun u => by
    change evalFA f.val (toFA B (c • u)) = c • evalFA f.val (toFA B u)
    rw [map_smul, map_smul]

theorem one_ne_zero_quadQuot (B : Module.Basis A K V) (X : Set V) :
    (1 : (quadRel K X).Quotient) ≠ 0 := by
  let f0 : ACG.DefFns (ACG.ax B X) 0 :=
    ⟨fun w => if w = [] then 1 else 0, by
      rw [ACG.mem_defFns]
      refine ⟨?_, ?_⟩
      · intro w hw
        by_cases hnil : w = []
        · subst hnil; rfl
        · exact absurd (ite_eq_right hnil) hw
      · intro l r
        funext xv
        simp only [ACG.formAt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        have hne : l ++ i :: j :: r ≠ [] := by simp
        rw [ite_eq_right hne, zero_mul]⟩
  intro h10
  have hval : defFnToDualQ B X f0 1 = defFnToDualQ B X f0 0 := congrArg _ h10
  have h1 : defFnToDualQ B X f0 1 = 1 := by
    change evalFA f0.val (toFA B 1) = 1
    have ht1 : toFA B 1 = MonoidAlgebra.single (1 : FreeMonoid A) (1 : K) := rfl
    rw [ht1, evalFA_single]
    simp [f0]
  rw [h1, map_zero] at hval
  exact one_ne_zero hval

private def dualWordsEquivDefFns (B : Module.Basis A K V) (X : Set V) (n : ℕ) :
    Module.Dual K ↥(wordsSub (K := K) X n) ≃ₗ[K] ACG.DefFns (ACG.ax B X) n := by
  let projSub : (quadRel K X).Quotient →ₗ[K] ↥(wordsSub X n) :=
    LinearMap.codRestrict (wordsSub X n) (projQ B X n) (projQ_mem_wordsSub B X n)
  let toDef : Module.Dual K ↥(wordsSub X n) →ₗ[K] ACG.DefFns (ACG.ax B X) n :=
    { toFun := fun φ => ⟨fun w => φ (projSub (qMap X (fromFA B
          (MonoidAlgebra.single (FreeMonoid.ofList w) 1)))), by
        rw [ACG.mem_defFns]
        refine ⟨?_, ?_⟩
        · intro w hw
          by_contra hlen
          apply hw
          dsimp only
          have h0 : projQ B X n (qMap X (fromFA B
              (MonoidAlgebra.single (FreeMonoid.ofList w) 1))) = 0 := by
            rw [projQ_qMap]
            dsimp [projU]
            have hid : toFA B (fromFA B (MonoidAlgebra.single (FreeMonoid.ofList w) 1)) =
                MonoidAlgebra.single (FreeMonoid.ofList w) 1 :=
              AlgHom.congr_fun (toFA_comp_fromFA B)
                (MonoidAlgebra.single (FreeMonoid.ofList w) 1)
            rw [hid, projFA_single, ite_eq_right hlen, map_zero, map_zero]
          have hsub0 : projSub (qMap X (fromFA B
              (MonoidAlgebra.single (FreeMonoid.ofList w) 1))) = 0 :=
            Subtype.ext h0
          rw [hsub0, map_zero]
        · intro l r
          funext xv
          simp only [ACG.formAt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Pi.zero_apply]
          have hxv : qMap X (fromFA B (MonoidAlgebra.single (FreeMonoid.ofList l) 1) *
              (TensorAlgebra.ι K xv.val * TensorAlgebra.ι K xv.val) *
              fromFA B (MonoidAlgebra.single (FreeMonoid.ofList r) 1)) = 0 := by
            rw [map_mul, map_mul, map_mul]
            change _ * (eMap X xv.val * eMap X xv.val) * _ = 0
            rw [eMap_sq_zero xv.property, mul_zero, zero_mul]
          have hexpand : fromFA B (MonoidAlgebra.single (FreeMonoid.ofList l) 1) *
              (TensorAlgebra.ι K xv.val * TensorAlgebra.ι K xv.val) *
              fromFA B (MonoidAlgebra.single (FreeMonoid.ofList r) 1) =
              ∑ i : A, ∑ j : A, (ACG.mon (ACG.ax B X) [i, j] xv) •
                fromFA B (MonoidAlgebra.single
                  (FreeMonoid.ofList (l ++ i :: j :: r)) 1) := by
            have hrepr : TensorAlgebra.ι K xv.val =
                ∑ i : A, (ACG.ax B X i xv) •
                  fromFA B (MonoidAlgebra.single (FreeMonoid.of i) 1) := by
              have hv : xv.val = ∑ i : A, B.repr xv.val i • B i :=
                (B.sum_repr xv.val).symm
              conv_lhs => rw [hv]
              rw [map_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_smul, fromFA_single]
              simp [ACG.ax]
            rw [hrepr, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [smul_mul_smul_comm, mul_smul_comm, smul_mul_assoc,
              ← map_mul, ← map_mul, ← map_mul,
              MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
              MonoidAlgebra.single_mul_single]
            simp only [ACG.mon, List.map_cons, List.map_nil, List.prod_cons,
              List.prod_nil, mul_one]
            have hfm : FreeMonoid.ofList l *
                (FreeMonoid.of i * FreeMonoid.of j) * FreeMonoid.ofList r =
                FreeMonoid.ofList (l ++ i :: j :: r) :=
              congrArg FreeMonoid.ofList (by simp)
            rw [hfm]
          rw [hexpand] at hxv
          have h0 : φ (projSub 0) = 0 := by simp
          rw [← hxv] at h0
          simp only [map_sum, map_smul, smul_eq_mul] at h0
          rw [← h0]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring⟩
      map_add' := fun φ₁ φ₂ => Subtype.ext (funext fun _ => rfl)
      map_smul' := fun c φ => Subtype.ext (funext fun _ => rfl) }
  let fromDef : ACG.DefFns (ACG.ax B X) n →ₗ[K] Module.Dual K ↥(wordsSub X n) :=
    { toFun := fun f => (defFnToDualQ B X f).comp (wordsSub X n).subtype
      map_add' := fun f₁ f₂ => by
        ext ⟨z, hz⟩
        obtain ⟨u, rfl⟩ := RingCon.mkₐ_surjective (α := K) (quadRel K X) z
        change evalFA (f₁.val + f₂.val) (toFA B u) =
          evalFA f₁.val (toFA B u) + evalFA f₂.val (toFA B u)
        generalize toFA B u = y
        induction y using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b iha ihb =>
          rw [map_add, map_add, map_add, iha, ihb]
          ring
        | single w c =>
          simp only [evalFA_single, Pi.add_apply]
          ring
      map_smul' := fun c f => by
        ext ⟨z, hz⟩
        obtain ⟨u, rfl⟩ := RingCon.mkₐ_surjective (α := K) (quadRel K X) z
        change evalFA (c • f.val) (toFA B u) = c * evalFA f.val (toFA B u)
        generalize toFA B u = y
        induction y using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b iha ihb =>
          rw [map_add, map_add, iha, ihb]
          ring
        | single w d =>
          simp only [evalFA_single, Pi.smul_apply, smul_eq_mul]
          ring }
  refine LinearEquiv.ofLinearMap toDef fromDef ?_ ?_
  · ext f w
    change (defFnToDualQ B X f) (projQ B X n
      (qMap X (fromFA B (MonoidAlgebra.single (FreeMonoid.ofList w) 1)))) = f.val w
    rw [projQ_qMap]
    dsimp [projU]
    have hid : toFA B (fromFA B (MonoidAlgebra.single (FreeMonoid.ofList w) 1)) =
        MonoidAlgebra.single (FreeMonoid.ofList w) 1 :=
      AlgHom.congr_fun (toFA_comp_fromFA B)
        (MonoidAlgebra.single (FreeMonoid.ofList w) 1)
    rw [hid, projFA_single]
    by_cases hlen : w.length = n
    · rw [ite_eq_left hlen]
      change evalFA f.val (toFA B (fromFA B
        (MonoidAlgebra.single (FreeMonoid.ofList w) 1))) = f.val w
      rw [hid, evalFA_single, one_mul, FreeMonoid.toList_ofList]
    · rw [ite_eq_right hlen, map_zero, map_zero, map_zero]
      symm
      by_contra hne
      exact hlen ((ACG.mem_defFns.mp f.property).1 w hne)
  · ext φ ⟨z, hz⟩
    have hz_proj : z = projQ B X n z := by
      rw [projQ_of_mem_wordsSub B X hz, ite_eq_left rfl]
    have hsub_eq : (⟨z, hz⟩ : ↥(wordsSub X n)) = projSub z := Subtype.ext hz_proj
    obtain ⟨u, rfl⟩ := RingCon.mkₐ_surjective (α := K) (quadRel K X) z
    conv_rhs => rw [hsub_eq]
    dsimp [fromDef, toDef, defFnToDualQ]
    change evalFA (fun w => φ (projSub (qMap X (fromFA B
      (MonoidAlgebra.single (FreeMonoid.ofList w) 1))))) (toFA B u) =
      φ (projSub (qMap X u))
    have hu : qMap X u = qMap X (fromFA B (toFA B u)) := by
      congr 1
      exact (AlgHom.congr_fun (fromFA_comp_toFA B) u).symm
    conv_rhs => rw [hu]
    generalize toFA B u = y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b iha ihb =>
      rw [map_add, iha, ihb, map_add, map_add, map_add, map_add]
    | single w c =>
      rw [evalFA_single]
      have hw : MonoidAlgebra.single w c =
          c • (MonoidAlgebra.single (FreeMonoid.ofList w.toList) 1 : FA K A) := by
        rw [FreeMonoid.ofList_toList]
        apply toCoeffFA.injective
        change Finsupp.single w c = c • Finsupp.single w 1
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      conv_rhs => rw [hw, map_smul, map_smul, map_smul, map_smul, smul_eq_mul]

theorem finrank_wordsSub_eq_numN [CharZero K] (B : Module.Basis A K V) (X : Set V)
    {N : A → A → Prop} {b : A → ℕ}
    (hp : ACG.Poset N) (hb : ACG.BasisOK N b (ACG.ax B X)) (n : ℕ) :
    Module.finrank K ↥(wordsSub (K := K) X n) = ACG.numN N Finset.univ n := by
  have : FiniteDimensional K ↥(wordsSub X n) := finiteDimensional_wordsSub B X n
  rw [← Subspace.dual_finrank_eq (K := K) (V := ↥(wordsSub X n)),
    (dualWordsEquivDefFns B X n).finrank_eq,
    finrank_defFns_eq_numN hp hb n]

end QuotientGrading

end Conjectures.LanglandsBridges.AdjointCollisionHilbertProducts
