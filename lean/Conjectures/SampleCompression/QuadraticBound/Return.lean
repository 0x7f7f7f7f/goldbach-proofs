import Conjectures.SampleCompression.QuadraticBound.ConditionalTarget
import Conjectures.SampleCompression.QuadraticBound.TeachingBridge

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Return

open Finset SampleCompression.MenuSeed SampleCompression.Compactness
open SampleCompression.Reduction SampleCompression.Potential
open SampleCompression.Prefix SampleCompression.RootEdges
open SampleCompression.Teaching SampleCompression.Teaching.Encoding
open SampleCompression.Teaching.TraceEntropy
open SampleCompression.Teaching.Prediction
open scoped Classical

variable {X : Type} {H : Set (X → Bool)} [Fintype ↥H] {S : Sample X}
    {q : Law ↥H} {d n m M k : ℕ}

abbrev Rows (q : Law ↥H) := {h : ↥H // 0 < q.prob h}

theorem source_sum (q : Law ↥H) (f : ↥H → ℝ) :
    (∑ h : Rows q, q.prob h.val * f h.val) = ∑ h, q.prob h * f h := by
  have e := Fintype.sum_subtype_add_sum_subtype (fun h => 0 < q.prob h)
    (fun h => q.prob h * f h)
  have hz : (∑ h : {h : ↥H // ¬ 0 < q.prob h}, q.prob h.val * f h.val) = 0 := by
    apply sum_eq_zero
    intro h _
    rw [le_antisymm (le_of_not_gt h.property) (q.nonneg _), zero_mul]
  rwa [hz, add_zero] at e

def source (q : Law ↥H) : Law (Rows q) where
  prob h := q.prob h.val
  nonneg h := h.property.le
  total := by simpa [q.total] using source_sum q (fun _ => 1)

theorem source_pos (h : Rows q) : 0 < (source q).prob h := h.property

def extendLaw (p : Law (Rows q)) : Law ↥H where
  prob := push p.prob Subtype.val
  nonneg := Prices.push_nonneg p.nonneg _
  total := (mass_push _ _).trans p.total

theorem extend_support (p : Law (Rows q)) (h : ↥H)
    (hp : 0 < (extendLaw p).prob h) : 0 < q.prob h := by
  by_contra bad
  have he : ∀ i : Rows q, i.val ≠ h := fun i eq => bad (eq ▸ i.property)
  simp [extendLaw, push, mass, cut, he] at hp

theorem extend_source (q : Law ↥H) : extendLaw (source q) = q := by
  have he : (extendLaw (source q)).prob = q.prob := by
    funext i
    simpa [extendLaw, source, push, mass, cut, mul_ite] using
      source_sum q (fun h => if h = i then 1 else 0)
  have ext : ∀ a b : Law ↥H, a.prob = b.prob → a = b := by
    rintro ⟨a, _, _⟩ ⟨b, _, _⟩ e
    change a = b at e
    subst b
    rfl
  exact ext _ _ he

def old (q : Law ↥H) (P : Finset ↥S) (h : Rows q) := trace P h.val

def column (q : Law ↥H) (x : ↥S) (h : Rows q) := h.val.val x.val.1

def expectation (p : Law (Rows q)) (x : ↥S) :=
  ∑ h, if column q x h then p.prob h else 0

theorem extend_mean (p : Law (Rows q)) (x : ↥S) :
    Conditional.mean (extendLaw p) x.val.1 = expectation p x := by
  simpa [Conditional.mean, extendLaw, expectation, column, mul_ite] using!
    push_sum p.prob Subtype.val (fun h : ↥H => if h.val x.val.1 then 1 else 0)

theorem extend_marginal (p : Law (Rows q)) (P : Finset ↥S) :
    marginal P (extendLaw p) = push p.prob (old q P) :=
  push_comp _ _ _

theorem old_iff (P : Finset ↥S) (h g : Rows q) :
    old q P h = old q P g ↔ ∀ x ∈ P, column q x h = column q x g := by
  constructor
  · intro eq x hx
    simpa [old, trace, truncate, column, hx] using congrFun eq x
  · intro eq
    funext x
    by_cases hx : x ∈ P
    · simpa [old, trace, truncate, column, hx] using eq x hx
    · simp [old, trace, truncate, hx]

theorem old_entropy (p : Law (Rows q)) (P U : Finset ↥S) :
    (model H S).condH (extendLaw p) P U =
      TraceEntropy.cond p (old q P) (old q U) := by
  change entropy (marginal (P ∪ U) (extendLaw p)) - entropy (marginal P (extendLaw p)) = _
  rw [extend_marginal, extend_marginal, ← obs_entropy, ← obs_entropy]
  congr 1
  apply obs_eq
  · intro i j eq
    exact Prod.ext ((old_iff _ _ _).mpr (fun x hx =>
      (old_iff _ _ _).mp eq x (mem_union_left _ hx)))
      ((old_iff _ _ _).mpr (fun x hx => (old_iff _ _ _).mp eq x (mem_union_right _ hx)))
  · intro i j eq
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj eq
    exact (old_iff _ _ _).mpr fun x hx => (mem_union.mp hx).elim
      ((old_iff _ _ _).mp e₁ x) ((old_iff _ _ _).mp e₂ x)

def entry (U : Finset ↥S) (i : Fin U.card) : ↥S := (U.equivFin.symm i).val

def table (q : Law ↥H) (U : Finset ↥S) (h : Rows q) (i : Fin U.card) :=
  column q (entry U i) h

theorem table_iff (U : Finset ↥S) (h g : Rows q) :
    table q U h = table q U g ↔ old q U h = old q U g := by
  rw [old_iff]
  constructor
  · intro he x hx
    simpa [table, entry] using congrFun he (U.equivFin ⟨x,hx⟩)
  · intro he
    exact funext fun i => he _ (U.equivFin.symm i).property

theorem table_entropy (q : Law ↥H) (P U : Finset ↥S) :
    TraceEntropy.cond (source q) (old q P) (table q U) =
      (model H S).condH q P U := by
  have ho := old_entropy (source q) P U
  rw [extend_source] at ho
  rw [ho]
  unfold TraceEntropy.cond
  congr 1
  apply obs_eq
  · intro h g e
    exact Prod.ext (Prod.mk.inj e).1 ((table_iff _ _ _).mp (Prod.mk.inj e).2)
  · intro h g e
    exact Prod.ext (Prod.mk.inj e).1 ((table_iff _ _ _).mpr (Prod.mk.inj e).2)

theorem table_vc (q : Law ↥H) (U : Finset ↥S) (hv : Menu.VCAtMost H d) :
    VC (table q U) d := by
  intro s hs
  let I := Prediction.positions (unpack s)
  let f : Fin U.card → X := fun i => (entry U i).val.1
  have realize (b : Mask U.card) : ∃ h : Rows q, ∀ i ∈ I, h.val.val (f i) = b i := by
    obtain ⟨y, he⟩ := unpack_surjective b
    obtain ⟨x, ⟨h, hi⟩, agree⟩ := hs y
    rw [unpack_agree, hi, he] at agree
    exact ⟨h, fun i hx => agree i (mem_filter.mp hx).2⟩
  have inj : Set.InjOn f (↑I : Set (Fin U.card)) := by
    intro i hi j hj eq
    by_contra ne
    obtain ⟨h, ok⟩ := realize (fun a => decide (a = i))
    have e := (ok i hi).symm.trans ((congrArg h.val.val eq).trans (ok j hj))
    simp [Ne.symm ne] at e
  have shattered : Shattered H (I.image f) := by
    intro b
    obtain ⟨h, he⟩ := realize (b ∘ f)
    refine ⟨h.val.val, h.val.property, ?_⟩
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact he i hi
  have bound := hv _ shattered
  rw [card_image_iff.mpr inj] at bound
  rw [← Sparse.width_unpack]
  exact bound

def records (U : Finset ↥S) (I : Finset (Fin U.card)) (E : Finset ↥S) :=
  I.image (entry U) ∪ E

theorem records_card (U : Finset ↥S) (I : Finset (Fin U.card)) (E : Finset ↥S) :
    (records U I E).card ≤ I.card + E.card :=
  (card_union_le _ _).trans (Nat.add_le_add card_image_le le_rfl)

theorem records_entropy (p : Law (Rows q)) (P U : Finset ↥S)
    (I : Finset (Fin U.card)) (E : Finset ↥S) :
    TraceEntropy.cond p (old q P)
      (fun h => (observe (table q U) I h, old q E h)) ≤
      (model H S).condH (extendLaw p) P (records U I E) := by
  rw [old_entropy]
  unfold TraceEntropy.cond
  refine sub_le_sub ?_ le_rfl
  apply obs_mono
  intro h g e
  obtain ⟨he, ho⟩ := Prod.mk.inj e
  have agree := (old_iff _ _ _).mp ho
  refine Prod.ext he (Prod.ext ((observe_iff _ _ _ _).mpr ?_) ((old_iff _ _ _).mpr ?_))
  · intro i hi
    exact agree (entry U i) (mem_union_left _ (mem_image_of_mem _ hi))
  · intro x hx
    exact agree x (mem_union_right _ hx)

def binary (T : TestSet k M) : Mask (k*M) := fun i => decide (finProdFinEquiv.symm i ∈ T)

def selected (U : Mask (k*M)) : TestSet k M :=
  (Prediction.positions U).image finProdFinEquiv.symm

theorem selected_card (U : Mask (k*M)) : (selected U).card = width U :=
  card_image_iff.mpr finProdFinEquiv.symm.injective.injOn

theorem selected_mem (U : Mask (k*M)) (i : Fin (k*M)) :
    finProdFinEquiv.symm i ∈ selected U ↔ U i = true := by
  rw [selected, mem_image]
  constructor
  · rintro ⟨j, hj, he⟩
    have eq := finProdFinEquiv.symm.injective he
    subst j
    exact (mem_filter.mp hj).2
  · intro hi
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩

theorem selected_binary (T : TestSet k M) : selected (binary T) = T := by
  ext i
  obtain ⟨j, rfl⟩ := finProdFinEquiv.symm.surjective i
  rw [selected_mem, binary, decide_eq_true_eq]

theorem binary_injective : Function.Injective (binary (k := k) (M := M)) := by
  intro S T he
  rw [← selected_binary S, ← selected_binary T, he]

theorem binary_width (T : TestSet k M) : width (binary T) = T.card := by
  rw [← selected_card, selected_binary]

variable {B : Type} {C : Type} {Z : Type}

theorem binary_read (Y : B → TestSet k M) (U : Mask (k*M)) (h : B) :
    read (binary ∘ Y) U h = binary (Y h ∩ selected U) := by
  funext i
  simp only [RootEdges.read, Function.comp_apply, binary, mem_inter, selected_mem]
  cases hi : U i <;> simp

theorem vc_sparse (Y : B → Mask n) (sparse : ∀ i, width (Y i) ≤ d) : VC Y d := by
  intro s hs
  obtain ⟨x, ⟨h, hx⟩, agree⟩ := hs s
  rw [unpack_agree, hx] at agree
  rw [← Sparse.width_unpack]
  apply le_trans _ (sparse h)
  apply card_le_card
  intro i hi
  have yes := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _, (agree _ yes).trans yes⟩

variable [Fintype B] [DecidableEq Z] [DecidableEq C]

omit [DecidableEq C] in
theorem binary_info (p : Law B) (z : B → Z) (Y : B → TestSet k M) :
    TraceEntropy.cond p z (binary ∘ Y) = TraceEntropy.cond p z Y := by
  unfold TraceEntropy.cond
  congr 1
  apply obs_eq
  · intro i j h
    exact Prod.ext (Prod.mk.inj h).1 (binary_injective (Prod.mk.inj h).2)
  · intro i j h
    exact Prod.ext (Prod.mk.inj h).1 (congrArg binary (Prod.mk.inj h).2)

theorem binary_info_read (p : Law B) (z : B → Z) (Y : B → TestSet k M)
    (U : Mask (k*M)) (extra : B → C) :
    TraceEntropy.cond p z (fun h => (extra h, read (binary ∘ Y) U h)) =
      TraceEntropy.cond p z (fun h => (Y h ∩ selected U, extra h)) := by
  simp only [binary_read]
  unfold TraceEntropy.cond
  congr 1
  apply obs_eq
  · intro i j h
    obtain ⟨hz, he⟩ := Prod.mk.inj h
    exact Prod.ext hz (Prod.ext (binary_injective (Prod.mk.inj he).2) (Prod.mk.inj he).1)
  · intro i j h
    obtain ⟨hz, he⟩ := Prod.mk.inj h
    exact Prod.ext hz (Prod.ext (Prod.mk.inj he).2 (congrArg binary (Prod.mk.inj he).1))

def survivors (N m n : ℕ) : ℕ := ⌈(N : ℝ) * m / n⌉₊

theorem survivors_bound {N : ℕ} (hn : 0 < n) :
    survivors N m n * n ≤ N * m + n := by
  have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ (N : ℝ) * m / n)
  have p : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have he := mul_le_mul_of_nonneg_right h.le p.le
  rw [add_mul, div_mul_cancel₀ _ p.ne', one_mul] at he
  unfold survivors
  exact_mod_cast he

theorem bucket_size (hm : 0 < M) (hn : 0 < n) (near : n ≤ M * m)
    {U : Mask (k*M)} (hu : width U ≤ survivors (k*M) m n)
    {l : ℕ} (bound : M * l ≤ M * (2*m) + (selected U).card * (2*n)) :
    l ≤ (2*k + 4) * m := by
  rw [selected_card] at bound
  have he := (Nat.mul_le_mul_right n hu).trans (survivors_bound hn)
  apply Nat.le_of_mul_le_mul_left _ hm
  calc
    _ ≤ _ := bound
    _ = M * (2*m) + 2 * (width U * n) := by ring
    _ ≤ M * (2*m) + 2 * (k*M*m + M*m) :=
      Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (he.trans (Nat.add_le_add le_rfl near)))
    _ = M * ((2*k + 4) * m) := by ring

def Short (P U : Finset ↥S) (q : Law ↥H) (size : ℕ) (cost drift : ℝ) : Prop :=
  ∃ (V : Finset ↥S) (p : Law ↥H), V.card ≤ size ∧
    (∀ h, 0 < p.prob h → 0 < q.prob h) ∧
    marginal P p = marginal P q ∧
    (∀ x : ↥S, |Conditional.mean p x.val.1 - Conditional.mean q x.val.1| ≤ drift) ∧
    (model H S).condH q P U - cost ≤ (model H S).condH p P V

theorem Short.mono {P U : Finset ↥S} {a b : ℕ} {c e δ : ℝ}
    (h : Short P U q a c δ) (size : a ≤ b) (loss : c ≤ e) : Short P U q b e δ := by
  obtain ⟨V,p,hv,supp,eq,drift,ent⟩ := h
  exact ⟨V,p,hv.trans size,supp,eq,drift,(sub_le_sub le_rfl loss).trans ent⟩

theorem short_self {P U : Finset ↥S} {a : ℕ} {c δ : ℝ}
    (size : U.card ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ δ) : Short P U q a c δ := by
  exact ⟨U,q,size,fun _ h => h,rfl,fun _ => by simpa using hd,sub_le_self _ hc⟩

theorem from_scheme {P U : Finset ↥S} {A : Positive.Design}
    (s : Scheme A (table q U) (old q P) m M k)
    (hm : 0 < M) (hn : 0 < U.card) (near : U.card ≤ M * m)
    {p : Law (Rows q)} {E : Finset ↥S} {L : Mask (k*M)}
    {loss work δ : ℝ} {cost : ℕ}
    (code : TraceEntropy.cond (source q) s.common s.metadata ≤ loss)
    (ret : push p.prob s.augmented = push (source q).prob s.augmented)
    (drift : ∀ x : ↥S, |expectation p x - expectation (source q) x| ≤ δ)
    (perm : E.card ≤ cost)
    (alive : width L ≤ survivors (k*M) m U.card)
    (entropy : TraceEntropy.cond (source q) s.augmented (binary ∘ s.virtual) - work ≤
      TraceEntropy.cond p s.augmented
        (fun h => (old q E h, RootEdges.read (binary ∘ s.virtual) L h))) :
    Short P U q ((2*k + 4)*m + cost) (loss + work) δ := by
  let I := s.G ∪ s.V (selected L)
  have size : I.card ≤ (2*k + 4)*m := bucket_size hm hn near alive (s.width_bound _)
  refine ⟨records U I E, extendLaw p, (records_card _ _ _).trans (Nat.add_le_add size perm),
    extend_support p, ?_, ?_, ?_⟩
  · rw [extend_marginal, s.old_preserved ret, ← extend_marginal, extend_source]
  · intro x
    have e := drift x
    rw [← extend_mean, ← extend_mean, extend_source] at e
    exact e
  · rw [binary_info, binary_info_read] at entropy
    have start := s.initial_recovery (source q)
    rw [table_entropy] at start
    have finish := (s.return_inequality ret (selected L) (old q E)).trans
      (records_entropy p P U I E)
    linarith only [code, entropy, start, finish]

end SampleCompression.Return
end
