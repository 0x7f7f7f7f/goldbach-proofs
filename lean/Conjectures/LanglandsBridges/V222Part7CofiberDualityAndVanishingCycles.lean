import Mathlib

namespace CoDual

open Finset

variable {n : ℕ}

private def vertex (E : Type) [Field E] (s : Finset (Fin n)) : E :=
  (-1 : E) ^ (n - s.card)

private def edge (E : Type) [Field E] (s : Finset (Fin n)) (i : Fin n) : E :=
  (-1 : E) ^ (s.filter fun j => j < i).card

private theorem mixed_sign (E : Type) [Field E] (s : Finset (Fin n)) (i : Fin n)
    (hi : i ∈ s) :
    vertex E s * edge E s i + edge E s i * vertex E (s.erase i) = 0 := by
  have bound : s.card ≤ n := by simpa using card_le_univ s
  have shift : n - (s.erase i).card = n - s.card + 1 := by
    have := card_erase_add_one hi
    omega
  unfold vertex
  rw [shift, pow_succ]
  ring

/-- Removing the earlier edge deletes one predecessor of the later edge. -/
private theorem face_sign (E : Type) [Field E] (s : Finset (Fin n)) (i j : Fin n)
    (hi : i ∈ s) (lt : i < j) :
    edge E s i * edge E (s.erase i) j + edge E s j * edge E (s.erase j) i = 0 := by
  have left : edge E (s.erase j) i = edge E s i := by
    have out : j ∉ s.filter (fun k => k < i) := fun h => lt.asymm (mem_filter.mp h).2
    unfold edge
    rw [filter_erase, erase_eq_of_notMem out]
  have right : edge E s j = edge E (s.erase i) j * (-1 : E) := by
    have inside : i ∈ s.filter (fun k => k < j) := mem_filter.mpr ⟨hi,lt⟩
    unfold edge
    rw [filter_erase, ← pow_succ, card_erase_add_one inside]
  rw [left, right]
  ring

private theorem pair_cancel {A : Type} [AddCommGroup A]
    (s : Finset (Fin n)) (term : Fin n → Fin n → A)
    (h : ∀ i ∈ s, ∀ j ∈ s, i < j → term i j + term j i = 0) :
    (∑ i ∈ s, ∑ j ∈ s.erase i, term i j) = 0 := by
  rw [sum_sigma' (σ := fun _ : Fin n => Fin n) s (fun i => s.erase i) term]
  refine sum_involution (fun p _ => ⟨p.2,p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ hp
    obtain ⟨hi,hj⟩ := mem_sigma.mp hp
    obtain ⟨ne,hj⟩ := mem_erase.mp hj
    change term i j + term j i = 0
    rcases lt_or_gt_of_ne ne with lt | gt
    · rw [add_comm]
      exact h j hj i hi lt
    · exact h i hi j hj gt
  · rintro ⟨i,j⟩ hp _ eq
    exact (mem_erase.mp (mem_sigma.mp hp).2).1 (congrArg Sigma.fst eq)
  · rintro ⟨i,j⟩ hp
    obtain ⟨hi,hj⟩ := mem_sigma.mp hp
    obtain ⟨ne,hj⟩ := mem_erase.mp hj
    exact mem_sigma.mpr ⟨hj,mem_erase.mpr ⟨ne.symm,hi⟩⟩
  · exact fun _ _ => rfl

variable {E A : Type} [Field E] [AddCommGroup A] [Module E A]

private theorem two_edges (u : Finset (Fin n) → Fin n → A →ₗ[E] A)
    (hu : ∀ s, ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      (u s i).comp (u (s.erase i) j) = (u s j).comp (u (s.erase j) i))
    (x : Finset (Fin n) → A) (s : Finset (Fin n)) :
    (∑ i ∈ s, ∑ j ∈ s.erase i, edge E s i • edge E (s.erase i) j •
      u s i (u (s.erase i) j (x ((s.erase i).erase j)))) = 0 := by
  apply pair_cancel
  intro i hi j hj lt
  have comm := DFunLike.congr_fun (hu s i hi j hj lt.ne) (x ((s.erase i).erase j))
  simp only [LinearMap.comp_apply] at comm
  rw [comm, erase_right_comm (a := i) (b := j), smul_smul, smul_smul, ← add_smul,
    face_sign E s i j hi lt, zero_smul]

private theorem square (D : Finset (Fin n) → A →ₗ[E] A)
    (u : Finset (Fin n) → Fin n → A →ₗ[E] A)
    (hd : ∀ s, (D s).comp (D s) = 0)
    (hm : ∀ s, ∀ i ∈ s, (D s).comp (u s i) = (u s i).comp (D (s.erase i)))
    (hu : ∀ s, ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      (u s i).comp (u (s.erase i) j) = (u s j).comp (u (s.erase j) i))
    (x : Finset (Fin n) → A) (s : Finset (Fin n)) :
    let d := fun (y : Finset (Fin n) → A) t =>
      vertex E t • D t (y t) + ∑ i ∈ t, edge E t i • u t i (y (t.erase i))
    d (d x) s = 0 := by
  intro d
  have van : D s (D s (x s)) = 0 := DFunLike.congr_fun (hd s) (x s)
  dsimp only [d]
  simp only [map_add, map_smul, map_sum, smul_add, smul_sum, van, smul_zero, zero_add,
    sum_add_distrib, two_edges u hu x s, add_zero]
  rw [← sum_add_distrib]
  apply sum_eq_zero
  intro i hi
  have eq := DFunLike.congr_fun (hm s i hi) (x (s.erase i))
  simp only [LinearMap.comp_apply] at eq
  rw [eq, smul_smul, smul_smul, ← add_smul, mixed_sign E s i hi, zero_smul]

private theorem exact_iso {B T : Type} [AddCommGroup B] [Module E B]
    [AddCommGroup T] [Module E T] (f : A →ₗ[E] B) (ht : Subsingleton T)
    (h : ∃ (p : T →ₗ[E] A) (q : B →ₗ[E] T),
      LinearMap.range p = LinearMap.ker f ∧ LinearMap.range f = LinearMap.ker q) :
    Function.Bijective f := by
  obtain ⟨p,q,left,right⟩ := h
  constructor
  · intro v w eq
    have hk : v-w ∈ LinearMap.ker f := by rw [LinearMap.mem_ker, map_sub, eq, sub_self]
    rw [← left, LinearMap.mem_range] at hk
    obtain ⟨z,hz⟩ := hk
    rw [ht.elim z 0, map_zero] at hz
    exact sub_eq_zero.mp hz.symm
  · intro y
    apply LinearMap.mem_range.mp
    rw [right, LinearMap.mem_ker]
    exact ht.elim _ _

/-- Biduality is needed only for the source. The specified evaluations
separate points of the target, without a dimension assumption on it. -/
private theorem insertion {V : Type} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (ins : V →ₗ[E] A) (ev : Module.Dual E V →ₗ[E] Module.Dual E A)
    (pair : ∀ v ℓ, ev ℓ (ins v) = ℓ v)
    (sep : ∀ z, (∀ ℓ, ev ℓ z = 0) → z = 0) : Function.Bijective ins := by
  constructor
  · intro v w eq
    apply (Module.evalEquiv E V).injective
    apply LinearMap.ext
    intro ℓ
    change ℓ v = ℓ w
    rw [← pair v ℓ, ← pair w ℓ, eq]
  · intro z
    let L := (Module.Dual.eval E A z).comp ev
    obtain ⟨v,hv⟩ := (Module.evalEquiv E V).surjective L
    refine ⟨v, sub_eq_zero.mp (sep _ ?_)⟩
    intro ℓ
    rw [map_sub, pair, sub_eq_zero]
    exact DFunLike.congr_fun hv ℓ

private theorem descend {K J : ℕ → Type} [∀ i, AddCommGroup (K i)] [∀ i, Module E (K i)]
    [∀ i, AddCommGroup (J i)] [∀ i, Module E (J i)]
    (a : ∀ i, K i →ₗ[E] J i) (b : ∀ i, K (i+1) →ₗ[E] J i)
    (ha : ∀ i < n, Function.Bijective (a i)) (hb : ∀ i < n, Function.Bijective (b i))
    (ins : A →ₗ[E] K n) (hi : Function.Bijective ins) :
    ∃ e : ∀ i, A →ₗ[E] K i,
      (∀ i ≤ n, Function.Bijective (e i)) ∧ (∀ v, e n v = ins v) ∧
        ∀ i < n, ∀ v, a i (e i v) = b i (e (i+1) v) := by
  let step (i : ℕ) (h : i < n) : K (i+1) ≃ₗ[E] K i :=
    (LinearEquiv.ofBijective (b i) (hb i h)).trans
      (LinearEquiv.ofBijective (a i) (ha i h)).symm
  let iso (i : ℕ) (h : i ≤ n) : A ≃ₗ[E] K i :=
    Nat.decreasingInduction (motive := fun i _ => A ≃ₗ[E] K i)
      (fun j hj next => next.trans (step j hj)) (LinearEquiv.ofBijective ins hi) h
  let e (i : ℕ) : A →ₗ[E] K i := if h : i ≤ n then (iso i h).toLinearMap else 0
  have on (i : ℕ) (h : i ≤ n) (v : A) : e i v = iso i h v := by
    simp only [e, dite_eq_left h, LinearEquiv.coe_coe]
  refine ⟨e, ?_, ?_, ?_⟩
  · intro i h
    exact (funext (on i h)).symm ▸ (iso i h).bijective
  · intro v
    rw [on n le_rfl]
    dsimp only [iso]
    rw [Nat.decreasingInduction_self]
    rfl
  · intro i h v
    rw [on i h.le, on (i+1) h]
    dsimp only [iso]
    rw [Nat.decreasingInduction_succ_left _ _ h h.le]
    exact (LinearEquiv.ofBijective (a i) (ha i h)).apply_symm_apply _

end CoDual

open CoDual

theorem Conjectures.LanglandsBridges.V222Part7CofiberDualityAndVanishingCycles : (by
  classical
  exact
    ∀ (E X : Type) [Field E] (Hom : X → X → Type) (n : ℕ), 0 < n →
      (∀ (A : Type) [AddCommGroup A] [Module E A]
        (D : Finset (Fin n) → A →ₗ[E] A)
        (u : Finset (Fin n) → Fin n → A →ₗ[E] A),
        let d := fun (x : Finset (Fin n) → A) (s : Finset (Fin n)) =>
          (-1 : E)^(n - s.card) • D s (x s) +
          ∑ i ∈ s, (-1 : E)^((s.filter fun j => j < i).card) • u s i (x (s.erase i))
        (∀ s, (D s).comp (D s) = 0) →
        (∀ s, ∀ i ∈ s, (D s).comp (u s i) = (u s i).comp (D (s.erase i))) →
        (∀ s, ∀ i ∈ s, ∀ j ∈ s, (i ≠ j →
          (u s i).comp (u (s.erase i) j) = (u s j).comp (u (s.erase j) i))) →
        (∀ x, d (d x) = 0) ∧
        (∀ (f : Finset (Fin n) → A →ₗ[E] A),
          ((∀ s, (f s).comp (D s) = (D s).comp (f s)) →
           (∀ s, ∀ i ∈ s, (f s).comp (u s i) = (u s i).comp (f (s.erase i))) →
           ∀ x, d (fun s => f s (x s)) = fun s => f s (d x s)))) ∧
      ∀ (K J T : ℕ → X → Type) (W : X → Type)
        [∀ i x, AddCommGroup (K i x)] [∀ i x, Module E (K i x)]
        [∀ i x, AddCommGroup (J i x)] [∀ i x, Module E (J i x)]
        [∀ i x, AddCommGroup (T i x)] [∀ i x, Module E (T i x)]
        [∀ x, AddCommGroup (W x)] [∀ x, Module E (W x)]
        [∀ x, FiniteDimensional E (W x)]
        (k : ∀ i x y, Hom x y → K i x →ₗ[E] K i y)
        (j : ∀ i x y, Hom x y → J i x →ₗ[E] J i y)
        (w : ∀ x y, Hom x y → W x →ₗ[E] W y)
        (a : ∀ i x, K i x →ₗ[E] J i x)
        (b : ∀ i x, K (i+1) x →ₗ[E] J i x)
        (ins : ∀ x, W x →ₗ[E] K n x)
        (ev : ∀ x, Module.Dual E (W x) →ₗ[E] Module.Dual E (K n x)),
        let triangle := fun (i : ℕ) (x : X) {A B : Type} [AddCommGroup A] [Module E A]
          [AddCommGroup B] [Module E B] (f : A →ₗ[E] B) =>
          ∃ (p : T i x →ₗ[E] A) (q : B →ₗ[E] T i x),
            LinearMap.range p = LinearMap.ker f ∧
            LinearMap.range f = LinearMap.ker q
        (∀ i < n, ∀ x, Subsingleton (T i x) ∧ triangle i x (a i x) ∧ triangle i x (b i x)) →
        (∀ i < n, ∀ x y (f : Hom x y),
          (a i y).comp (k i x y f) = (j i x y f).comp (a i x) ∧
          (b i y).comp (k (i+1) x y f) = (j i x y f).comp (b i x)) →
        (∀ x v ℓ, ev x ℓ (ins x v) = ℓ v) →
        (∀ x (z : K n x), ((∀ ℓ, ev x ℓ z = 0) → z = 0)) →
        (∀ x y (f : Hom x y),
          (ins y).comp (w x y f) = (k n x y f).comp (ins x)) →
        ∃ (e : ∀ i x, W x →ₗ[E] K i x),
          (∀ i ≤ n, ∀ x, Function.Bijective (e i x)) ∧
          (∀ x v, e n x v = ins x v) ∧
          (∀ i < n, ∀ x v, a i x (e i x v) = b i x (e (i+1) x v)) ∧
          (∀ i ≤ n, ∀ x y (f : Hom x y) v, e i y (w x y f v) = k i x y f (e i x v)) ∧
          (∀ x, ∃! h : W x ≃ₗ[E] K 0 x,
            ∀ v, ∃ z : ∀ i, K i x,
              z n = ins x v ∧ z 0 = h v ∧
              ∀ i < n, a i x (z i) = b i x (z (i+1)))) := by
  classical
  intro E X _ Hom n _
  constructor
  · intro A _ _ D u d hd hm hu
    constructor
    · intro x
      funext s
      exact square D u hd hm hu x s
    · intro f hD hU x
      funext s
      dsimp only [d]
      have eq := DFunLike.congr_fun (hD s) (x s)
      simp only [LinearMap.comp_apply] at eq
      rw [map_add, map_smul, map_sum, eq]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      have sq := DFunLike.congr_fun (hU s i hi) (x (s.erase i))
      simp only [LinearMap.comp_apply] at sq
      rw [map_smul, sq]
  intro K J T W _ _ _ _ _ _ _ _ _ k j w a b ins ev triangle ht hn pair sep hw
  have ha (i : ℕ) (h : i < n) (x : X) : Function.Bijective (a i x) :=
    exact_iso (a i x) (ht i h x).1 (ht i h x).2.1
  have hb (i : ℕ) (h : i < n) (x : X) : Function.Bijective (b i x) :=
    exact_iso (b i x) (ht i h x).1 (ht i h x).2.2
  have chains (x : X) := descend (K := fun i => K i x) (J := fun i => J i x)
    (n := n) (fun i => a i x) (fun i => b i x)
    (fun i h => ha i h x) (fun i h => hb i h x)
    (ins x) (insertion (ins x) (ev x) (pair x) (sep x))
  choose c hc using chains
  let e (i : ℕ) (x : X) := c x i
  have bij (i : ℕ) (h : i ≤ n) (x : X) : Function.Bijective (e i x) := (hc x).1 i h
  have top (x : X) (v : W x) : e n x v = ins x v := (hc x).2.1 v
  have step (i : ℕ) (h : i < n) (x : X) (v : W x) :
      a i x (e i x v) = b i x (e (i+1) x v) := (hc x).2.2 i h v
  refine ⟨e, bij, top, step, ?_, ?_⟩
  · intro i hi x y f v
    induction hi using Nat.decreasingInduction with
    | self =>
      rw [top, top]
      exact DFunLike.congr_fun (hw x y f) v
    | of_succ i h ih =>
      apply (ha i h y).1
      have ac := DFunLike.congr_fun (hn i h x y f).1 (e i x v)
      have bc := DFunLike.congr_fun (hn i h x y f).2 (e (i+1) x v)
      simp only [LinearMap.comp_apply] at ac bc
      rw [step i h y, ih, bc, ac, step i h x]
  · intro x
    refine ⟨LinearEquiv.ofBijective (e 0 x) (bij 0 (Nat.zero_le n) x), ?_, ?_⟩
    · intro v
      exact ⟨fun i => e i x v, top x v, rfl, fun i hi => step i hi x v⟩
    · intro h path
      apply LinearEquiv.ext
      intro v
      obtain ⟨z,last,first,link⟩ := path v
      have forced (i : ℕ) (hi : i ≤ n) : z i = e i x v := by
        induction hi using Nat.decreasingInduction with
        | self => exact last.trans (top x v).symm
        | of_succ i hi ih =>
          apply (ha i hi x).1
          rw [link i hi, step i hi, ih]
      exact first.symm.trans (forced 0 (Nat.zero_le n))
