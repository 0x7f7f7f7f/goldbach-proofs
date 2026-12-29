import Mathlib

namespace MixedColourProof

section
open scoped Classical
open Finset
namespace Chrom

abbrev Edge (n : ℕ) := Fin n ×ₗ Fin n
def joins {n : ℕ} (s : Finset (Edge n)) (e : Edge n) :=
  Relation.EqvGen (fun u v : Fin n => toLex (u,v) ∈ s) (ofLex e).1 (ofLex e).2
def NBC {n : ℕ} (A s : Finset (Edge n)) :=
  s ⊆ A ∧ ∀ e ∈ A, ¬ joins (s.filter (e < ·)) e


variable {n : ℕ} {A s t : Finset (Edge n)}

def MonoC {α : Type} (f : Fin n → α) (s : Finset (Edge n)) :=
  ∀ e ∈ s, f (ofLex e).1 = f (ofLex e).2

abbrev Link (s : Finset (Edge n)) :=
  Relation.EqvGen (fun u v : Fin n => toLex (u,v) ∈ s)

theorem MonoC.link {α : Type} {f : Fin n → α} (hf : MonoC f s) {x y : Fin n}
    (h : Link s x y) : f x = f y := by
  induction h with
  | rel a b h => exact hf (toLex (a,b)) h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij

theorem MonoC.sub {α : Type} {f : Fin n → α} (hf : MonoC f s) (h : t ⊆ s) :
    MonoC f t := fun e he => hf e (h he)

theorem Link.sub {x y : Fin n} (h : Link t x y) (hs : t ⊆ s) :
    Link s x y := Relation.EqvGen.mono (r := fun a b => toLex (a,b) ∈ t)
      (p := fun a b => toLex (a,b) ∈ s) (fun _ _ he => hs he) _ _ h

theorem NBC.sub (h : NBC A s) (ht : t ⊆ s) : NBC A t := by
  refine ⟨ht.trans h.1, fun e he hj => h.2 e he ?_⟩
  exact Link.sub hj (filter_subset_filter _ ht)

theorem NBC.rep (h : NBC A s) :
    ∃ f : Fin n → Fin n, MonoC f s ∧ (∀ x, Link s x (f x)) ∧
      (univ.image f).card + s.card = n := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · let e := s.min' hs
      have he : e ∈ s := min'_mem _ _
      let t := s.erase e
      have ht : t ⊆ s := erase_subset _ _
      obtain ⟨f, hf, hl, hc⟩ := ih t (erase_ssubset he) (h.sub ht)
      let u := (ofLex e).1
      let v := (ofLex e).2
      have hne : f u ≠ f v := by
        intro heq
        have hle : t ⊆ s.filter (e < ·) := by
          intro a ha
          obtain ⟨hae,has⟩ := mem_erase.mp ha
          exact mem_filter.mpr ⟨has, (s.min'_le a has).lt_of_ne hae.symm⟩
        apply h.2 e (h.1 he)
        have huv : Link t u (f v) := heq ▸ hl u
        exact Link.sub (.trans _ _ _ huv (.symm _ _ (hl v))) hle
      let g := fun a => if a = f u then f v else a
      refine ⟨fun x => g (f x), ?_, ?_, ?_⟩
      · intro a ha
        by_cases hae : a = e
        · subst a
          change g (f u) = g (f v)
          simp [g]
        · exact congrArg g (hf a (mem_erase.mpr ⟨hae, ha⟩))
      · intro x
        have hxs := Link.sub (hl x) ht
        change Link s x (if f x = f u then f v else f x)
        split
        · rename_i hx
          have hxu : Link s x (f u) := hx ▸ hxs
          have huv : Link s u v := .rel _ _ he
          exact .trans _ _ _ (.trans _ _ _ hxu (.symm _ _ (Link.sub (hl u) ht)))
            (.trans _ _ _ huv (Link.sub (hl v) ht))
        · exact hxs
      · have hr : univ.image (fun x => g (f x)) = (univ.image f).erase (f u) := by
          ext y
          constructor
          · intro hy
            obtain ⟨x,_,rfl⟩ := mem_image.mp hy

            unfold g
            split
            · exact mem_erase.mpr ⟨hne.symm, mem_image_of_mem _ (mem_univ _)⟩
            · rename_i hx
              exact mem_erase.mpr ⟨hx, mem_image_of_mem _ (mem_univ _)⟩
          · intro hy
            obtain ⟨hne',hy'⟩ := mem_erase.mp hy
            obtain ⟨x,hx,rfl⟩ := mem_image.mp hy'
            exact mem_image.mpr ⟨x,hx,ite_eq_right hne'⟩
        have hu : f u ∈ univ.image f := mem_image_of_mem _ (mem_univ _)
        rw [hr, card_erase_of_mem hu]
        have hc' : t.card = s.card - 1 := card_erase_of_mem he
        have := card_pos.mpr (show (univ.image f).Nonempty from ⟨_,hu⟩)
        have := card_pos.mpr hs
        omega
    · rw [not_nonempty_iff_eq_empty.mp hs]
      refine ⟨id, ?_, fun x => .refl _, ?_⟩
      · simp [MonoC]
      · simp

theorem NBC.lt (h : NBC A s) (hn : 0 < n) : s.card < n := by
  obtain ⟨f,_,_,hc⟩ := h.rep
  have : 0 < (univ.image f).card := card_pos.mpr
    ⟨f ⟨0,hn⟩, mem_image_of_mem _ (mem_univ _)⟩
  omega

theorem NBC.card_monoC (h : NBC A s) (q : ℕ) :
    (univ.filter (fun f : Fin n → Fin q => MonoC f s)).card = q ^ (n - s.card) := by
  obtain ⟨g,hg,hl,hc⟩ := h.rep
  let R := univ.image g
  let r : Fin n → ↥R := fun x => ⟨g x, mem_image_of_mem _ (mem_univ _)⟩
  let φ : (↥R → Fin q) → {f : Fin n → Fin q // MonoC f s} :=
    fun c => ⟨fun x => c (r x), fun e he => congrArg c (Subtype.ext (hg e he))⟩
  have hb : Function.Bijective φ := by
    constructor
    · intro a b hab
      funext y
      obtain ⟨x,_,hx⟩ := mem_image.mp y.2
      have hy : r x = y := Subtype.ext hx
      rw [← hy]
      exact congrFun (congrArg Subtype.val hab) x
    · intro f
      refine ⟨fun y => f.1 y.1, Subtype.ext ?_⟩
      funext x
      exact (f.2.link (hl x)).symm
  have he := Fintype.card_congr (Equiv.ofBijective φ hb)
  rw [Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at he
  rw [← he, show R.card = n - s.card by unfold R; omega]

theorem sum_monoC (A : Finset (Edge n)) {q : ℕ} (f : Fin n → Fin q) :
    (∑ s ∈ (univ.filter (NBC A)).filter (MonoC f), (-1 : ℚ) ^ s.card) =
      if ∀ e ∈ A, f (ofLex e).1 ≠ f (ofLex e).2 then 1 else 0 := by
  by_cases h : ∀ e ∈ A, f (ofLex e).1 ≠ f (ofLex e).2
  · rw [ite_eq_left h]
    have he : (univ.filter (NBC A)).filter (MonoC f) = {∅} := by
      ext t
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨ht,hf⟩
        exact eq_empty_of_forall_notMem fun e he => h e (ht.1 he) (hf e he)
      · rintro rfl
        have hf : MonoC f ∅ := by simp [MonoC]
        exact ⟨⟨empty_subset _,fun e he hj =>
          h e he ((hf.sub (filter_subset _ _)).link hj)⟩,hf⟩
    simp [he]
  · rw [ite_eq_right h]
    let B := A.filter (fun e => f (ofLex e).1 = f (ofLex e).2)
    have hB : B.Nonempty := by
      by_contra! he
      exact h fun e he' hef => (show B.Nonempty from ⟨e,mem_filter.mpr ⟨he',hef⟩⟩).ne_empty he
    let b := B.min' hB
    obtain ⟨hbA,hbf⟩ := mem_filter.mp (show b ∈ B from min'_mem _ _)
    let S := (univ.filter (NBC A)).filter (MonoC f)
    have htoggle : ∀ s ∈ S, insert b s ∈ S := by
      intro s hs
      obtain ⟨hs',hf⟩ := mem_filter.mp hs
      have hn := (mem_filter.mp hs').2
      have hfi : MonoC f (insert b s) := by
        intro e he
        rcases mem_insert.mp he with rfl | he
        · exact hbf
        · exact hf e he
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ⟨insert_subset hbA hn.1, ?_⟩⟩,hfi⟩
      intro e he hj
      have hf' := (hfi.sub (filter_subset _ _)).link hj
      have hbe : b ≤ e := B.min'_le e (mem_filter.mpr ⟨he,hf'⟩)
      apply hn.2 e he
      refine Link.sub hj ?_
      intro d hd
      obtain ⟨hd',hed⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨(mem_insert.mp hd').resolve_left (hbe.trans_lt hed).ne',hed⟩
    let τ := fun s : Finset (Edge n) => if b ∈ s then s.erase b else insert b s
    apply sum_involution (fun s _ => τ s)
    · intro s _
      unfold τ
      split
      · rename_i hs
        conv_lhs => lhs; rw [← card_erase_add_one hs, pow_succ]
        simp
      · rename_i hs
        rw [card_insert_of_notMem hs, pow_succ]
        simp
    · intro s _ _ he
      have : b ∈ τ s ↔ b ∈ s := by rw [he]
      unfold τ at this
      split at this <;> simp_all only [notMem_erase, mem_insert, true_or, iff_true, true_iff]
    · intro s hs
      unfold τ
      split
      · obtain ⟨hs',hf⟩ := mem_filter.mp hs
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs').2.sub
          (erase_subset _ _)⟩,hf.sub (erase_subset _ _)⟩
      · exact htoggle s hs
    · intro s _
      by_cases hb : b ∈ s
      · simp [τ,hb,insert_erase hb]
      · simp [τ,hb,erase_insert hb]

theorem chromatic (A : Finset (Edge n)) (q : ℕ) :
    (∑ s ∈ univ.filter (NBC A), (-1 : ℚ) ^ s.card * (q : ℚ) ^ (n - s.card)) =
      ((univ.filter (fun f : Fin n → Fin q => ∀ e ∈ A,
        f (ofLex e).1 ≠ f (ofLex e).2)).card : ℚ) := by
  calc
    _ = ∑ s ∈ univ.filter (NBC A), ∑ f : Fin n → Fin q,
          if MonoC f s then (-1 : ℚ) ^ s.card else 0 := by
      refine sum_congr rfl fun s hs => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, (mem_filter.mp hs).2.card_monoC, Nat.cast_pow,
        mul_comm]
    _ = _ := by
      rw [sum_comm, ← sum_boole]
      refine sum_congr rfl fun f _ => ?_
      rw [← sum_filter]
      exact sum_monoC A f

theorem chromByRank (A : Finset (Edge n)) (q : ℕ) (hn : 0 < n) :
    (∑ r : Fin n, (-1 : ℚ) ^ r.val *
      (Fintype.card {s : Finset (Edge n) // s.card = r.val ∧ NBC A s} : ℚ) *
      (q : ℚ) ^ (n - r.val)) =
      (Fintype.card {f : Fin n → Fin q // ∀ e ∈ A, f (ofLex e).1 ≠ f (ofLex e).2} : ℚ) := by
  rw [Fintype.card_subtype, ← chromatic]
  let rank := fun s : Finset (Edge n) => if hs : NBC A s then
    (⟨s.card,hs.lt hn⟩ : Fin n) else ⟨0,hn⟩
  rw [← sum_fiberwise _ rank]
  refine sum_congr rfl fun r _ => ?_
  have he : (univ.filter (NBC A)).filter (fun s => rank s = r) =
      univ.filter (fun s : Finset (Edge n) => s.card = r.val ∧ NBC A s) := by
    ext s
    by_cases hs : NBC A s <;> simp [hs,rank,Fin.ext_iff]
  rw [Fintype.card_subtype, he]
  calc
    _ = ∑ _s ∈ univ.filter (fun s : Finset (Edge n) => s.card = r.val ∧ NBC A s),
        (-1 : ℚ) ^ r.val * (q : ℚ) ^ (n - r.val) := by
      rw [sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm _ ((-1 : ℚ) ^ r.val)]
    _ = _ := by
      refine sum_congr rfl fun s hs => ?_
      rw [(mem_filter.mp hs).2.1]

end Chrom
end

section
open scoped Classical
open Finset
namespace Forest
open Chrom
variable {n : ℕ} {A : Finset (Edge n)} {r : Fin n}

abbrev Family (A : Finset (Edge n)) (r : Fin n) :=
  {s : Finset (Edge n) // s.card = r.val ∧ NBC A s}

def edge (s : Family A r) (i : Fin r.val) : Edge n :=
  s.val.orderEmbOfFin s.property.1 i.rev

theorem edge_mem (s : Family A r) (i : Fin r.val) : edge s i ∈ s.val :=
  s.val.orderEmbOfFin_mem s.property.1 i.rev

theorem edge_anti (s : Family A r) : StrictAnti (edge s) :=
  fun _ _ h => (s.val.orderEmbOfFin s.property.1).strictMono (Fin.rev_lt_rev.mpr h)

def word (s : Family A r) (i : Fin n) : Fin n × Fin n :=
  if hi : i < r then ofLex (edge s ⟨i.val, hi⟩) else (i, i)

theorem word_mem (s : Family A r) (j : Fin n) (hj : j < r) : toLex (word s j) ∈ A := by
  rw [word, dite_eq_left hj]
  exact s.property.2.1 (edge_mem s ⟨j.val, hj⟩)

theorem word_cast (s : Family A r) (j : Fin r.val) :
    word s (Fin.castLE r.isLt.le j) = ofLex (edge s j) := by
  rw [word, dite_eq_left (show Fin.castLE r.isLt.le j < r from j.isLt)]
  rfl

def joined (P : Fin n → Fin n × Fin n) (k : Fin n) :=
  Relation.EqvGen (fun u v : Fin n => ∃ t : Fin n, t ≤ k ∧ P t = (u,v))

noncomputable def mat (K : Type) [Field K] (r : Fin n) (w P : Fin n → Fin n × Fin n) :
    Matrix (Fin r.val) (Fin r.val) K :=
  Matrix.of (fun i j : Fin r.val =>
    let e := w (Fin.castLE r.isLt.le j)
    if joined P (Fin.castLE r.isLt.le i) e.1 e.2 then (1 : K) else 0)

noncomputable def res (K : Type) [Field K] (r : Fin n) (w P : Fin n → Fin n × Fin n) : K :=
  (mat K r w P).det

theorem joined_le (s : Family A r) (i : Fin r.val) (e : Edge n) (he : e ∈ A)
    (h : joined (word s) (Fin.castLE r.isLt.le i) (ofLex e).1 (ofLex e).2) :
    edge s i ≤ e := by
  by_contra! hlt
  apply s.property.2.2 e he
  refine Relation.EqvGen.mono (r := fun u v : Fin n =>
    ∃ t : Fin n, t ≤ Fin.castLE r.isLt.le i ∧ word s t = (u,v)) ?_ _ _ h
  rintro u v ⟨t, hti, ht⟩
  have htr : t < r := lt_of_le_of_lt hti i.isLt
  rw [← ht, word, dite_eq_left htr]
  exact mem_filter.mpr ⟨edge_mem s ⟨t.val, htr⟩, hlt.trans_le ((edge_anti s).antitone
    (show (⟨t.val, htr⟩ : Fin r.val) ≤ i from hti))⟩

theorem mat_le (K : Type) [Field K] (s t : Family A r) (i j : Fin r.val)
    (h : mat K r (word t) (word s) i j ≠ 0) : edge s i ≤ edge t j := by
  simp only [mat, Matrix.of_apply, word_cast] at h
  exact joined_le s i (edge t j) (t.property.2.1 (edge_mem t j)) (of_not_not fun hn =>
    h (ite_eq_right hn))

theorem res_diag (K : Type) [Field K] (s : Family A r) : res K r (word s) (word s) = 1 := by
  have hl : (mat K r (word s) (word s)).IsLowerTriangular := by
    intro i j hij
    by_contra h
    exact ((edge_anti s (show i < j from hij)).not_ge (mat_le K s s i j h))
  rw [res, Matrix.det_of_isLowerTriangular _ hl]
  apply prod_eq_one
  intro i _
  simp only [mat, Matrix.of_apply]
  exact ite_eq_left (.rel _ _ ⟨_, le_rfl, rfl⟩)

def rank (e : Edge n) : ℕ := ((Fintype.orderIsoFinOfCardEq (Edge n) rfl).symm e).val

theorem rank_mono : StrictMono (rank (n := n)) :=
  fun _ _ h => (Fintype.orderIsoFinOfCardEq (Edge n) rfl).symm.strictMono h

def weight (s : Family A r) : ℕ := ∑ i, rank (edge s i)


theorem mem_edge (s : Family A r) {e : Edge n} (he : e ∈ s.val) :
    ∃ i, edge s i = e := by
  have hx : e ∈ (univ.image (s.val.orderEmbOfFin s.property.1)) := by
    rw [image_orderEmbOfFin_univ]
    exact he
  obtain ⟨i, _, hi⟩ := mem_image.mp hx
  exact ⟨i.rev, by rw [edge, Fin.rev_rev, hi]⟩

/-- A nonzero term in the determinant matches every row to a weakly larger edge.
In case of equal total rank the two sets therefore coincide. -/
theorem eq_of_nonzero (K : Type) [Field K] (s t : Family A r)
    (h : res K r (word t) (word s) ≠ 0) (hle : weight t ≤ weight s) : t = s := by
  rw [res, Matrix.det_apply'] at h
  obtain ⟨σ, _, hσ⟩ := exists_ne_zero_of_sum_ne_zero h
  have hpt (j : Fin r.val) : rank (edge s (σ j)) ≤ rank (edge t j) := by
    apply rank_mono.monotone
    apply mat_le K s t (σ j) j
    intro hj
    exact hσ (mul_eq_zero_of_right _ (prod_eq_zero (mem_univ j) hj))
  have hs : (∑ j, rank (edge s (σ j))) = weight s :=
    Equiv.sum_comp σ (fun i => rank (edge s i))
  have hsum : ∑ j, rank (edge s (σ j)) = ∑ j, rank (edge t j) :=
    le_antisymm (sum_le_sum fun j _ => hpt j) (hs.symm ▸ hle)
  have heq (j : Fin r.val) : edge s (σ j) = edge t j :=
    rank_mono.injective ((sum_eq_sum_iff_of_le (fun j _ => hpt j)).mp hsum j (mem_univ _))
  apply Subtype.ext
  refine eq_of_subset_of_card_le ?_ (le_of_eq (s.property.1.trans t.property.1.symm))
  intro e he
  obtain ⟨j, rfl⟩ := mem_edge t he
  rw [← heq j]
  exact edge_mem s _

theorem independent (K : Type) [Field K] (A : Finset (Edge n)) (r : Fin n) :
    LinearIndependent K (fun s : Family A r => res K r (word s)) := by
  rw [linearIndependent_iff']
  intro S c hc t ht
  by_contra hne
  obtain ⟨s, hs, hmax⟩ := exists_max_image (S.filter (fun x => c x ≠ 0)) weight
    ⟨t, mem_filter.mpr ⟨ht, hne⟩⟩
  obtain ⟨hsS, hsne⟩ := mem_filter.mp hs
  have hz := congrFun hc (word s)
  rw [Finset.sum_apply, Pi.zero_apply, sum_eq_single_of_mem s hsS] at hz
  · rw [Pi.smul_apply, res_diag, smul_eq_mul, mul_one] at hz
    exact hsne hz
  · intro u hu hus
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hcu : c u = 0
    · exact mul_eq_zero_of_left hcu _
    apply mul_eq_zero_of_right
    by_contra hval
    exact hus (eq_of_nonzero K s u hval (hmax u (mem_filter.mpr ⟨hu, hcu⟩)))

end Forest
end

section
namespace CompleteRank

variable {n : ℕ}

abbrev Word (n : ℕ) := Fin n → Fin n × Fin n

def joined (P : Word n) (k : Fin n) :=
  Relation.EqvGen (fun u v : Fin n => ∃ t : Fin n, t ≤ k ∧ P t = (u,v))

open scoped Classical in
noncomputable def res (E : Type) [Field E] (r : Fin n) (w P : Word n) :=
  (Matrix.of (fun i j : Fin r.val =>
    let e := w (Fin.castLE r.isLt.le j)
    if joined P (Fin.castLE r.isLt.le i) e.1 e.2 then (1 : E) else 0)).det

abbrev Ordering (n : ℕ) := Equiv.Perm (Fin n)

/-- Adjoin a distinguished root at 0. -/
def order (σ : Ordering n) : Ordering (n+1) where
  toFun := Fin.cases 0 (fun j => (σ j).succ)
  invFun := Fin.cases 0 (fun j => (σ.symm j).succ)
  left_inv := by intro i; cases i using Fin.cases <;> simp
  right_inv := by intro i; cases i using Fin.cases <;> simp

@[simp] theorem order_zero (σ : Ordering n) : order σ 0 = 0 := by simp [order]
@[simp] theorem order_succ (σ : Ordering n) (j : Fin n) :
    order σ j.succ = (σ j).succ := by simp [order]

theorem order_inj : Function.Injective (@order n) := by
  intro σ τ h
  apply Equiv.Perm.ext
  intro j
  apply Fin.succ_injective
  rw [← order_succ, ← order_succ, h]

def path (σ : Ordering n) : Word (n+1) :=
  fun k => if h : k.val < n then
    (order σ k, order σ (Fin.succ (⟨k.val,h⟩ : Fin n))) else (0,0)

def star (τ : Ordering n) : Word (n+1) :=
  fun k => if h : k.val < n then
    (0, order τ (Fin.succ (⟨k.val,h⟩ : Fin n))) else (0,0)

theorem path_cast (σ : Ordering n) (j : Fin n) :
    path σ j.castSucc = (order σ j.castSucc, order σ j.succ) := by
  unfold path
  rw [Fin.val_castSucc, dite_eq_left j.isLt]

theorem star_cast (τ : Ordering n) (j : Fin n) :
    star τ j.castSucc = (0, order τ j.succ) := by
  unfold star
  rw [Fin.val_castSucc, dite_eq_left j.isLt]

theorem path_adm (σ : Ordering n) (j : Fin (n+1)) (h : j < Fin.last n) :
    (path σ j).1 ≠ (path σ j).2 := by
  let k : Fin n := ⟨j.val,h⟩
  change (path σ k.castSucc).1 ≠ (path σ k.castSucc).2
  rw [path_cast]
  exact (order σ).injective.ne Fin.castSucc_lt_succ.ne

theorem star_iff (τ : Ordering n) (i : Fin n) {x y : Fin (n+1)} (hne : x ≠ y) :
    joined (star τ) i.castSucc x y ↔
      (order τ).symm x ≤ i.succ ∧ (order τ).symm y ≤ i.succ := by
  have hz : (order τ).symm 0 = 0 := (order τ).symm_apply_eq.mpr (order_zero τ).symm
  constructor
  · intro h
    have aux : ∀ a b, joined (star τ) i.castSucc a b →
        a = b ∨ ((order τ).symm a ≤ i.succ ∧ (order τ).symm b ≤ i.succ) := by
      intro a b hab
      induction hab with
      | rel a b hr =>
        obtain ⟨t, ht, he⟩ := hr
        let j : Fin n := ⟨t.val, lt_of_le_of_lt ht i.isLt⟩
        change star τ j.castSucc = (a,b) at he
        rw [star_cast, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        right
        rw [hz, Equiv.symm_apply_apply]
        exact ⟨Fin.zero_le _, Fin.succ_le_succ_iff.mpr ht⟩
      | refl a => exact .inl rfl
      | symm a b _ ih =>
        exact ih.imp Eq.symm And.symm
      | trans a b c _ _ h₁ h₂ =>
        rcases h₁ with rfl | h₁
        · exact h₂
        rcases h₂ with rfl | h₂
        · exact .inr h₁
        exact .inr ⟨h₁.1,h₂.2⟩
    exact (aux x y h).resolve_left hne
  · rintro ⟨hx,hy⟩
    have to_root : ∀ z, (order τ).symm z ≤ i.succ → joined (star τ) i.castSucc 0 z := by
      intro z hz'
      obtain ⟨j,rfl⟩ := (order τ).surjective z
      rw [Equiv.symm_apply_apply] at hz'
      cases j using Fin.cases with
      | zero => rw [order_zero]; exact .refl _
      | succ j =>
        exact .rel _ _ ⟨j.castSucc, Fin.succ_le_succ_iff.mp hz', star_cast τ j⟩
    exact .trans _ _ _ (.symm _ _ (to_root x hx)) (to_root y hy)


/-- Each path edge contributes a step function starting when its later
endpoint enters the root component. -/
def arrival (π : Ordering (n+1)) (j : Fin n) :=
  max (π j.castSucc) (π j.succ)

def steps (E : Type) [Field E] (π : Ordering (n+1)) : Matrix (Fin n) (Fin n) E :=
  Matrix.of fun i j => if arrival π j ≤ i.succ then 1 else 0

theorem res_eq (E : Type) [Field E] (σ τ : Ordering n) :
    res E (Fin.last n) (path σ) (star τ) =
      (steps E ((order σ).trans (order τ).symm)).det := by
  classical
  unfold res
  congr 1
  ext i j
  change (if joined (star τ) i.castSucc (path σ j.castSucc).1
    (path σ j.castSucc).2 then (1 : E) else 0) =
    (if arrival _ j ≤ i.succ then 1 else 0)
  rw [star_iff τ i (path_adm σ _ (Fin.castSucc_lt_last j)), path_cast, arrival]
  simp only [max_le_iff, Equiv.trans_apply]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

theorem steps_self (E : Type) [Field E] :
    (steps E (Equiv.refl (Fin (n+1)))).det = 1 := by
  have h : (steps E (Equiv.refl (Fin (n+1)))).IsLowerTriangular := by
    intro i j h
    change i < j at h
    simp [steps, arrival, max_eq_right Fin.castSucc_lt_succ.le, h.not_ge]
  rw [Matrix.det_of_isLowerTriangular _ h]
  simp [steps, arrival, max_eq_right Fin.castSucc_lt_succ.le]

theorem rise_of_arrival_inj (π : Ordering (n+1)) (hz : π 0 = 0)
    (hinj : Function.Injective (arrival π)) : StrictMono π := by
  rw [Fin.strictMono_iff_lt_succ]
  cases n with
  | zero => intro i; exact i.elim0
  | succ n =>
    intro j
    induction j using Fin.induction with
    | zero =>
      rw [Fin.castSucc_zero, hz]
      exact lt_of_le_of_ne (Fin.zero_le _) (by
        rw [← hz]
        exact π.injective.ne (Fin.succ_ne_zero _).symm)
    | succ j ih =>
      rw [Fin.castSucc_succ]
      by_contra! h
      apply Fin.castSucc_lt_succ.ne (hinj (show arrival π j.castSucc = arrival π j.succ from ?_))
      unfold arrival
      rw [max_eq_right ih.le, Fin.castSucc_succ, max_eq_left h]

theorem steps_ne (E : Type) [Field E] (π : Ordering (n+1)) (hz : π 0 = 0)
    (hne : π ≠ Equiv.refl _) : (steps E π).det = 0 := by
  by_contra hn
  have hi : Function.Injective (arrival π) := by
    intro j k hjk
    by_contra hne'
    apply hn
    apply Matrix.det_zero_of_column_eq hne'
    intro i
    simp [steps, hjk]
  have hm := rise_of_arrival_inj π hz hi
  have hm' : StrictMono π.symm := by
    intro a b h
    simpa using (hm.lt_iff_lt (a := π.symm a) (b := π.symm b)).mp
      (by simpa using h)
  apply hne
  apply Equiv.Perm.ext
  intro i
  exact le_antisymm (by simpa using hm'.id_le (π i)) (hm.id_le i)

theorem path_star (E : Type) [Field E] (σ τ : Ordering n) :
    res E (Fin.last n) (path σ) (star τ) = if σ = τ then 1 else 0 := by
  rw [res_eq]
  split
  · subst τ
    rw [Equiv.self_trans_symm]
    exact steps_self E
  · rename_i h
    apply steps_ne
    · simp only [Equiv.trans_apply, order_zero]
      exact (order τ).symm_apply_eq.mpr (order_zero τ).symm
    · intro he
      apply h
      apply order_inj
      apply Equiv.Perm.ext
      intro j
      exact (order τ).symm_apply_eq.mp (DFunLike.congr_fun he j)


/-- Choose lifts of all rooted paths separately in each multiplicity slot.
Testing the lifts on stars picks out their coefficients. -/
theorem bound (E : Type) [Field E] {n : ℕ} (hn : 0 < n) (F : ℤ → Type)
    [∀ h, AddCommGroup (F h)] [∀ h, Module E (F h)] [∀ h, Module.Finite E (F h)]
    (t : ℤ → ℕ)
    (hf : ∀ h : ℤ, ∃ f : F h →ₗ[E] (Fin n → ℕ → Word n → E),
      ∀ (r : Fin n) (i : ℕ), i < t (h - (r.val : ℤ)) →
        ∀ w : Word n, (∀ j : Fin n, j < r → (w j).1 ≠ (w j).2) →
          (fun s j => if s = r ∧ j = i then res E r w else 0) ∈ LinearMap.range f) :
    ∀ i : ℤ, Nat.factorial (n-1) * t i ≤ Module.finrank E (F (i + ((n-1 : ℕ) : ℤ))) := by
  classical
  cases n with
  | zero => exact False.elim ((lt_irrefl _) hn)
  | succ n =>
    intro i
    obtain ⟨f,hf⟩ := hf (i + (n : ℤ))
    have lifts : ∀ a : Ordering n × Fin (t i), ∃ v, f v =
        (fun s j => if s = Fin.last n ∧ j = a.2.val then res E (Fin.last n) (path a.1)
                    else 0) := by
      intro a
      exact hf (Fin.last n) a.2.val (by simp) _ (path_adm a.1)
    choose v hv using lifts
    have lin : LinearIndependent E v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg a
      have h := congrArg f hg
      rw [map_sum, map_zero] at h
      have ha := congrArg (fun y : Fin (n+1) → ℕ → Word (n+1) → E =>
        y (Fin.last n) a.2.val (star a.1)) h
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        hv, ite_apply, path_star] at ha
      rw [Finset.sum_eq_single a] at ha
      · simpa using ha
      · intro b _ hb
        by_cases hm : a.2.val = b.2.val
        · have hp : b.1 ≠ a.1 := fun hp => hb (Prod.ext hp (Fin.ext hm.symm))
          simp [hm,hp]
        · simp [hm]
      · simp
    simpa [Ordering, Fintype.card_perm] using lin.fintype_card_le_finrank

end CompleteRank
end

section
section
open Finset



theorem projection_rank_bound {n : ℕ} {E : Type*} [Field E] {C : Type} [Fintype C] [DecidableEq C]
    {F : ℤ → Type} [∀ h, AddCommGroup (F h)] [∀ h, Module E (F h)]
    [∀ h, FiniteDimensional E (F h)]
    (res : Fin n → ((Fin n → Fin n × Fin n)) → ((Fin n → Fin n × Fin n)) → E)
    (allowed : C → Fin n × Fin n → Prop) (t : ℤ → ℕ)
    (hg : ∀ h : ℤ, ∃ g : F h →ₗ[E] (C → Fin n → ℕ → ((Fin n → Fin n × Fin n)) → E),
      ∀ (γ : C) (r : Fin n) (i : ℕ), i < t (h - (r.val : ℤ)) →
        ∀ w : (Fin n → Fin n × Fin n), (∀ j : Fin n, j < r → allowed γ (w j)) →
          (fun α s j => if α = γ ∧ s = r ∧ j = i then res r w else 0) ∈ LinearMap.range g)
    (I : C → Fin n → Type) [∀ γ r, Fintype (I γ r)]
    (word : ∀ γ r, I γ r → ((Fin n → Fin n × Fin n)))
    (hw : ∀ γ r a j, j < r → allowed γ (word γ r a j))
    (hli : ∀ γ r, LinearIndependent E (fun a => res r (word γ r a))) (h : ℤ) :
    (∑ r : Fin n, (∑ γ : C, Fintype.card (I γ r)) * t (h - (r.val : ℤ))) ≤
      Module.finrank E (F h) := by
  classical
  obtain ⟨g, hg⟩ := hg h
  let T (r : Fin n) := Fin (t (h - (r.val : ℤ)))
  let J := Σ r : Fin n, Σ γ : C, T r × I γ r
  have hex (x : J) : ∃ v : F h, g v = fun α s j =>
      if α = x.2.1 ∧ s = x.1 ∧ j = x.2.2.1.val then
        res x.1 (word x.2.1 x.1 x.2.2.2) else 0 :=
    hg x.2.1 x.1 _ x.2.2.1.isLt _ (hw _ _ _)
  choose v hv using hex
  have hvli : LinearIndependent E v := by
    rw [Fintype.linearIndependent_iff]
    rintro c hc ⟨r, γ, i, a⟩
    apply Fintype.linearIndependent_iff.mp (hli γ r) (fun b => c ⟨r, γ, i, b⟩) _ a
    have he := congrArg (fun u => g u γ r i.val) hc
    simp only [map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
      hv, J, Fintype.sum_sigma, Fintype.sum_prod_type] at he
    rw [sum_eq_single r] at he
    · rw [sum_eq_single γ] at he
      · rw [sum_eq_single i] at he
        · simpa using he
        · intro i' _ hi
          have hne : i.val ≠ i'.val := fun h => hi (Fin.ext h.symm)
          simp [hne]
        · simp
      · intro γ' _ hγ
        simp [Ne.symm hγ]
      · simp
    · intro r' _ hr
      simp [Ne.symm hr]
    · simp
  have hvcard := hvli.fintype_card_le_finrank
  simpa [J, T, Fintype.card_sigma, Fintype.card_prod, Finset.sum_mul, Nat.mul_comm] using hvcard

end
end

section
open Finset

private theorem mono_shift_pow (j d : ℕ) :
    ∑ k ∈ range (d+1), (Nat.stirlingSecond (d+1) (k+1) : ℝ) *
      ((-1 : ℝ)^k * ((j+1).ascFactorial k : ℝ)) = (-(j : ℝ))^d := by
  induction d with
  | zero => simp [Nat.stirlingSecond_self]
  | succ d ih =>
    simp only [Nat.stirlingSecond_succ_succ (d+1), Nat.cast_add, add_mul (_ : ℝ), sum_add_distrib]
    rw [sum_range_succ, sum_range_succ' (fun k => (Nat.stirlingSecond (d+1) k : ℝ) *
      ((-1 : ℝ)^k * ((j+1).ascFactorial k : ℝ)))]
    simp only [Nat.stirlingSecond_succ_zero, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self (d+1)),
      Nat.cast_mul, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    rw [← sum_add_distrib, pow_succ (-(j : ℝ)), ← ih, sum_mul]
    apply sum_congr rfl
    intro k _
    rw [Nat.ascFactorial_succ, pow_succ]
    push_cast
    ring

theorem mono_hasSum (d : ℕ) :
    HasSum (fun j : ℕ => (2 / 3 : ℝ)^j * (j : ℝ)^d)
      (((-1 : ℚ)^d * ∑ k ∈ Finset.range (d+1),
        (-1 : ℚ)^k * (Nat.factorial k : ℚ) * 3^(k+1) *
          (Nat.stirlingSecond (d+1) (k+1) : ℚ) : ℚ) : ℝ) := by
  have hz : ‖(2 / 3 : ℝ)‖ < 1 := by norm_num
  have H (k : ℕ) : HasSum (fun j : ℕ =>
      (Nat.stirlingSecond (d+1) (k+1) : ℝ) *
      ((-1 : ℝ)^k * ((j+1).ascFactorial k : ℝ)) * (2 / 3 : ℝ)^j)
      ((-1 : ℝ)^k * (Nat.factorial k : ℝ) * 3^(k+1) *
        (Nat.stirlingSecond (d+1) (k+1) : ℝ)) := by
    have h := (hasSum_choose_mul_geometric_of_norm_lt_one k hz).mul_left
      ((-1 : ℝ)^k * (Nat.factorial k : ℝ) * (Nat.stirlingSecond (d+1) (k+1) : ℝ))
    rw [one_div, ← inv_pow, show (1 - 2/3 : ℝ)⁻¹ = 3 by norm_num] at h
    convert h using 1
    · funext j
      rw [Nat.ascFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      ring
    · ring
  push_cast
  refine ((hasSum_sum (s := range (d+1)) (fun k _ => H k)).mul_left ((-1 : ℝ)^d)).congr_fun ?_
  intro j
  rw [← sum_mul, mono_shift_pow, ← mul_assoc, ← mul_pow]
  ring
end

section
namespace EvalPoly
noncomputable section
open Finset MvPolynomial
abbrev Poly := MvPolynomial (Fin 3) ℚ
def block (i j : ℕ) : ℚ := if i = 0 then (if j = 0 then 1 else 3) else if j = 0 then 3 else 6
def A : ℕ → ℕ → ℕ → ℚ
  | m,l,0 => if m + l = 0 then 1 else 0
  | m,l,q+1 => ∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (l+1),
      (m.choose i : ℚ) * (l.choose j : ℚ) * block i j * A (m-i) (l-j) q
def expTr (n : ℕ) (P : Poly) : Poly :=
  ∑ j ∈ Finset.range (n+1), C (1 / (Nat.factorial j : ℚ)) * P ^ j
def W (n : ℕ) : Poly := 6 * expTr n (X 0+X 1) - 3 * expTr n (X 0) - 3 * expTr n (X 1)
def series (n : ℕ) : Poly :=
  ∑ k ∈ Finset.range (n+1), C (1 / (Nat.factorial k : ℚ)) *
    (∏ j ∈ Finset.range k, (X 2 - C (j : ℚ))) * W n ^ k
def ix (m l d : ℕ) : Fin 3 →₀ ℕ := Finsupp.single 0 m + Finsupp.single 1 l + Finsupp.single 2 d

@[simp] theorem ix0 (m l d : ℕ) : ix m l d 0 = m := by simp [ix]
@[simp] theorem ix1 (m l d : ℕ) : ix m l d 1 = l := by simp [ix]
@[simp] theorem ix2 (m l d : ℕ) : ix m l d 2 = d := by simp [ix]
theorem ix_ext {u v : Fin 3 →₀ ℕ} : u = v ↔ u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0,h1,h2⟩
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

theorem conv (P Q : Poly) (m l d : ℕ) :
    (P * Q).coeff (ix m l d) = ∑ i ∈ range (m+1), ∑ j ∈ range (l+1), ∑ e ∈ range (d+1),
      P.coeff (ix i j e) * Q.coeff (ix (m-i) (l-j) (d-e)) := by
  rw [coeff_mul]
  symm
  let f : (ℕ × ℕ × ℕ) → (Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ) := fun ⟨i,j,e⟩ =>
    (ix i j e, ix (m-i) (l-j) (d-e))
  have aux : (∑ a ∈ range (m+1) ×ˢ (range (l+1) ×ˢ range (d+1)),
      P.coeff (f a).1 * Q.coeff (f a).2) =
      ∑ x ∈ antidiagonal (ix m l d), P.coeff x.1 * Q.coeff x.2 := by
    apply sum_bij (fun a _ => f a)
    · rintro ⟨i,j,e⟩ h
      simp only [mem_product,mem_range] at h
      simp only [f, Finset.HasAntidiagonal.mem_antidiagonal, ix_ext, Finsupp.add_apply, ix0, ix1, ix2]
      omega
    · rintro ⟨i,j,e⟩ _ ⟨i',j',e'⟩ _ h
      simpa [f, ix_ext] using (congrArg Prod.fst h)
    · rintro ⟨u,v⟩ h
      simp only [Finset.HasAntidiagonal.mem_antidiagonal, ix_ext, Finsupp.add_apply, ix0, ix1, ix2] at h
      refine ⟨(u 0,u 1,u 2), ?_, ?_⟩
      · simp only [mem_product,mem_range]; omega
      · simp only [f, Prod.mk.injEq, ix_ext, ix0, ix1, ix2, true_and]; omega
    · intros; rfl
  simpa only [sum_product, f] using aux

theorem cmul (P : Poly) (a : ℕ) (s : Fin 3 →₀ ℕ) :
    (a * P).coeff s = a * P.coeff s := by
  simpa using (coeff_C_mul s (a:ℚ) P)

theorem cXY (m l d k : ℕ) :
    (((X 0 + X 1 : Poly)^k).coeff (ix m l d)) =
      if m+l = k ∧ d=0 then (k.choose m : ℚ) else 0 := by
  rw [add_pow, coeff_sum]
  simp_rw [mul_comm _ (↑(k.choose _) : Poly), cmul, X_pow_eq_monomial, monomial_mul_monomial,
    coeff_monomial, ix_ext, Finsupp.add_apply, ix0, ix1, ix2, Finsupp.single_apply]
  by_cases h : m+l = k ∧ d = 0
  · obtain ⟨rfl,rfl⟩ := h
    rw [sum_eq_single m]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro i hi
    simp only [mem_range] at hi
    simp
    omega
theorem cex (m l d n : ℕ) (hm : m+l ≤ n) :
    (expTr n (X 0+X 1)).coeff (ix m l d) =
      if d=0 then 1 / ((m.factorial:ℚ) * l.factorial) else 0 := by
  rw [expTr, coeff_sum, sum_eq_single (m+l)]
  · rw [coeff_C_mul, cXY, Nat.cast_add_choose]
    by_cases hd : d = 0
    · simp [hd]
      have h0 : ((m+l).factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      field_simp
    · simp [hd]
  · intro i _ hi; simp [coeff_C_mul, cXY, Ne.symm hi]
  · simp [hm]

theorem cx (m l d n : ℕ) (hm : m+l ≤ n) :
    (expTr n (X 0)).coeff (ix m l d) =
      if l=0 ∧ d=0 then 1 / (m.factorial:ℚ) else 0 := by
  rw [expTr, coeff_sum, sum_eq_single m]
  · simp [coeff_C_mul,coeff_X_pow,ix_ext,eq_comm]
  · intro i _ hi; simp [coeff_C_mul,coeff_X_pow,ix_ext,hi]
  · simp; omega

theorem cy (m l d n : ℕ) (hm : m+l ≤ n) :
    (expTr n (X 1)).coeff (ix m l d) =
      if m=0 ∧ d=0 then 1 / (l.factorial:ℚ) else 0 := by
  rw [expTr, coeff_sum, sum_eq_single l]
  · simp [coeff_C_mul,coeff_X_pow,ix_ext,eq_comm]
  · intro i _ hi; simp [coeff_C_mul,coeff_X_pow,ix_ext,hi]
  · simp; omega

theorem cw (m l d n : ℕ) (hm : m+l ≤ n) :
    (W n).coeff (ix m l d) =
      if d=0 then block m l / ((m.factorial:ℚ) * l.factorial) -
        (if m+l=0 then 1 else 0) else 0 := by
  rw [W, coeff_sub, coeff_sub, show (6:Poly) = ↑(6:ℕ) by norm_num,
    show (3:Poly) = ↑(3:ℕ) by norm_num, cmul, cmul, cmul, cex m l d n hm, cx m l d n hm, cy m l d n hm]
  by_cases hd : d = 0
  · by_cases h1 : m = 0 <;> by_cases h2 : l = 0 <;>
      simp [block,hd,h1,h2] <;> ring
  · simp [hd]
theorem cw_pow (n k m l d : ℕ) (hm : m+l ≤ n) (h : d ≠ 0 ∨ m+l < k) :
    ((W n)^k).coeff (ix m l d) = 0 := by
  induction k generalizing m l d with
  | zero =>
    have hd : d ≠ 0 := by omega
    simp [coeff_one, ix_ext, Ne.symm hd]
  | succ k ih =>
    rw [pow_succ', conv]
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro j hj
    apply sum_eq_zero
    intro e he
    simp only [mem_range] at hi hj he
    rw [cw i j e n (by omega)]
    by_cases he0 : e = 0
    · by_cases h0 : i+j=0
      · have hi0 : i = 0 := by omega
        have hj0 : j = 0 := by omega
        simp [hi0,hj0,block]
      · rw [ih _ _ _ (by omega) (by omega), mul_zero]
    · simp [he0]

theorem cplus (n m l : ℕ) (hm : m+l ≤ n) :
    ((W n + 1):Poly).coeff (ix m l 0) =
      block m l / ((m.factorial:ℚ) * l.factorial) := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, cw m l 0 n hm]
  simp [coeff_one, ix_ext, eq_comm]

theorem fact_ne (k : ℕ) : (k.factorial:ℚ) ≠ 0 := by
  exact_mod_cast Nat.factorial_ne_zero k

theorem A_pow (n q m l : ℕ) (hm : m+l ≤ n) :
    (m.factorial:ℚ) * l.factorial * ((W n + 1)^q).coeff (ix m l 0) = A m l q := by
  induction q generalizing m l with
  | zero =>
    by_cases h : m + l = 0
    · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h
      simp [A,ix]
    · rw [pow_zero,coeff_one,A,ite_eq_right h]
      have hz : (0:Fin 3 →₀ ℕ) ≠ ix m l 0 := by
        simp [ix_ext]; omega
      simp [hz]
  | succ q ih =>
    rw [pow_succ', conv, A, mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    simp only [mem_range] at hi hj
    simp only [zero_add, sum_range_one, Nat.sub_zero, cplus n i j (by omega)]
    rw [← ih (m-i) (l-j) (by omega), Nat.cast_choose ℚ (show i ≤ m by omega),
      Nat.cast_choose ℚ (show j ≤ l by omega)]
    field_simp [fact_ne]

def fall (k : ℕ) (P : Poly) : Poly :=
  (∏ j ∈ range k, (X 2 - C (j : ℚ))) * P

theorem fall_succ (k : ℕ) (P : Poly) :
    fall (k+1) P = fall k P * X 2 - C (k:ℚ) * fall k P := by
  rw [fall,prod_range_succ,fall]; ring

theorem shift (m l d : ℕ) (P : Poly) :
    (P * X 2).coeff (ix m l (d+1)) = P.coeff (ix m l d) := by
  rw [show ix m l (d+1) = ix m l d + Finsupp.single 2 1 by
    simp [ix, Finsupp.single_add, add_assoc], coeff_mul_X]

theorem fall_bound (k m l d : ℕ) (P : Poly)
    (hp : ∀ i : ℕ, i ≠ 0 → P.coeff (ix m l i) = 0) (hd : k < d) :
    (fall k P).coeff (ix m l d) = 0 := by
  induction k generalizing d with
  | zero => simpa [fall] using hp d (by omega)
  | succ k ih =>
    obtain _|d := d
    · omega
    rw [fall_succ,coeff_sub,coeff_C_mul,shift,ih d (by omega),ih (d+1) (by omega)]
    ring

def atZ (n m l q : ℕ) (P : Poly) : ℚ :=
  ∑ d ∈ range (n+1), P.coeff (ix m l d) * (q:ℚ)^d

theorem atZ_X (n m l q : ℕ) (P : Poly) (h : P.coeff (ix m l n) = 0) :
    atZ n m l q (P * X 2) = atZ n m l q P * q := by
  unfold atZ
  rw [sum_range_succ', sum_range_succ, h, zero_mul,add_zero,sum_mul]
  have hz : (P * X 2).coeff (ix m l 0) = 0 := by
    rw [coeff_mul_X']
    simp
  simp_rw [hz,zero_mul,add_zero,shift,pow_succ,mul_assoc]

theorem eval_fall (n k m l q : ℕ) (P : Poly)
    (hp : ∀ i : ℕ, i ≠ 0 → P.coeff (ix m l i) = 0) (hk : k ≤ n) :
    atZ n m l q (fall k P) = P.coeff (ix m l 0) * (q.descFactorial k:ℚ) := by
  induction k with
  | zero =>
    simp only [fall,range_zero,prod_empty,one_mul,atZ]
    rw [sum_eq_single 0]
    · simp
    · intro i _ hi; simp [hp i hi]
    · simp
  | succ k ih =>
    rw [fall_succ,show atZ n m l q (fall k P * X 2 - C (k : ℚ) * fall k P) =
      atZ n m l q (fall k P * X 2) - (k:ℚ) * atZ n m l q (fall k P) by
      simp only [atZ,coeff_sub,coeff_C_mul,sub_mul,sum_sub_distrib,mul_sum,mul_assoc]]
    rw [atZ_X n m l q _ (fall_bound k m l n P hp hk), ih (by omega), Nat.descFactorial_succ]
    by_cases h : k ≤ q
    · rw [Nat.cast_mul,Nat.cast_sub h]; ring
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (show q < k by omega)]

theorem ev_series (n m l q : ℕ) (hm : m+l ≤ n) :
    atZ n m l q (series n) = ((W n + 1)^q).coeff (ix m l 0) := by
  let f : ℕ → ℚ := fun k => (q.choose k : ℚ) * ((W n)^k).coeff (ix m l 0)
  have he : atZ n m l q (series n) = ∑ k ∈ range (n+1), f k := by
    unfold atZ series
    simp only [mul_assoc, coeff_sum, coeff_C_mul, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro k hk
    have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
    simp only [← mul_sum]
    change (1 / (k.factorial:ℚ)) * atZ n m l q (fall k ((W n)^k)) = _
    rw [eval_fall _ _ _ _ _ _ (fun i hi => cw_pow n k m l i hm (Or.inl hi)) hk',
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    unfold f
    field_simp [fact_ne]
  rw [he, add_pow,coeff_sum]
  simp_rw [one_pow,mul_one,mul_comm _ (↑(q.choose _) : Poly),cmul]
  change (∑ k ∈ range (n+1), f k) = ∑ k ∈ range (q+1), f k
  rcases le_total n q with h|h
  · apply sum_subset (range_mono (by omega))
    intro k _ hk
    simp only [mem_range] at hk
    simp [f,cw_pow n k m l 0 hm (Or.inr (by omega))]
  · symm
    apply sum_subset (range_mono (by omega))
    intro k _ hk
    simp only [mem_range] at hk
    simp [f,Nat.choose_eq_zero_of_lt (show q<k by omega)]

theorem main (m l q : ℕ) :
    (∑ d ∈ range (m+l+1), (m.factorial:ℚ) * l.factorial *
      MvPolynomial.lcoeff ℚ (ix m l d) (series (m+l)) * (q:ℚ)^d) = A m l q := by
  simp only [lcoeff_apply, mul_assoc, ← mul_sum]
  rw [← A_pow (m+l) q m l (le_refl _), ← ev_series _ _ _ _ (le_refl _)]
  exact (mul_assoc _ _ _).symm
end
end EvalPoly
end

section
namespace Mono
open Polynomial Finset

def B (n : ℕ) (f : ℕ → ℚ) : ℚ := ∑ i ∈ range (n+1), (n.choose i : ℚ) * f i

theorem B_succ (n : ℕ) (f : ℕ → ℚ) : B (n+1) f = B n f + B n (fun i => f (i+1)) := by
  unfold B
  rw [sum_range_succ', sum_range_succ' (fun i => (n.choose i : ℚ) * f i)]
  simp only [Nat.choose_zero_right, Nat.choose_succ_succ', Nat.cast_add, add_mul,
    sum_add_distrib]
  rw [sum_range_succ (fun i => (n.choose (i+1) : ℚ) * f (i+1))]
  simp only [Nat.choose_eq_zero_of_lt n.lt_succ_self, Nat.cast_zero, zero_mul]
  ring

theorem B_stir (n k : ℕ) :
    B n (fun i => Nat.stirlingSecond i k) = (Nat.stirlingSecond (n+1) (k+1) : ℚ) := by
  induction n generalizing k with
  | zero =>
    simp [B, Nat.stirlingSecond_succ_succ]
  | succ n ih =>
    rw [B_succ, ih]
    cases k with
    | zero => simp [B, Nat.stirlingSecond_succ_zero, Nat.stirlingSecond_one_right]
    | succ k =>
      have h : B n (fun i => (Nat.stirlingSecond (i+1) (k+1) : ℚ)) =
          (k+1 : ℚ) * B n (fun i => Nat.stirlingSecond i (k+1)) +
            B n (fun i => Nat.stirlingSecond i k) := by
        unfold B
        rw [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro i hi
        simp only [Nat.stirlingSecond_succ_succ]
        push_cast
        ring
      rw [h, ih, ih, Nat.stirlingSecond_succ_succ (n+1) (k+1)]
      push_cast
      ring

def P (n q : ℕ) : ℚ :=
  B q (fun k => (Nat.stirlingSecond n k : ℚ) * k.factorial * 3^k)

theorem P_succ (n q : ℕ) :
    P n (q+1) = 3 * B n (fun i => P i q) - 2 * P n q := by
  have h : B n (fun i => P i q) =
      B q (fun k => (Nat.stirlingSecond (n+1) (k+1) : ℚ) * k.factorial * 3^k) := by
    unfold P B
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro k hk
    rw [← B_stir]
    unfold B
    rw [sum_mul, sum_mul, mul_sum]
    apply sum_congr rfl
    intro i hi
    ring
  rw [h]
  unfold P
  rw [B_succ]
  unfold B
  rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k hk
  simp only [Nat.stirlingSecond_succ_succ, Nat.factorial_succ, pow_succ]
  push_cast
  ring

open EvalPoly (A block)

theorem A_symm (n q : ℕ) : A 0 n q = A n 0 q := by
  induction q generalizing n with
  | zero => simp [A]
  | succ q ih =>
    rw [A, A]
    simp [ih, block]

theorem A_eq_P (n q : ℕ) : A n 0 q = P n q := by
  induction q generalizing n with
  | zero =>
    cases n <;> simp [P, B, A, Nat.stirlingSecond_zero, Nat.stirlingSecond_succ_zero]
  | succ q ih =>
    rw [A, P_succ]
    simp only [Nat.zero_add, range_one, sum_singleton, Nat.choose_zero_right, Nat.cast_one, mul_one,
      Nat.sub_zero, ih]
    unfold B
    rw [← sum_range_reflect (fun i => (n.choose i : ℚ) * P i q)]
    simp only [Nat.add_sub_cancel]
    rw [mul_sum, sum_range_succ', sum_range_succ']
    have H : (∑ i ∈ range n, (n.choose (i+1) : ℚ) * block (i+1) 0 * P (n-(i+1)) q) =
        ∑ i ∈ range n, 3 * ((n.choose (n-(i+1)) : ℚ) * P (n-(i+1)) q) := by
      apply sum_congr rfl
      intro i hi
      rw [Nat.choose_symm (show i+1 ≤ n from mem_range.mp hi)]
      simp [block]
      ring
    rw [H]
    simp [block]
    ring

noncomputable def pol (n : ℕ) : ℚ[X] :=
    ∑ k ∈ range (n+1), C ((Nat.stirlingSecond n k : ℚ) * 3^k) * descPochhammer ℚ k

theorem pol_eval (n q : ℕ) : (pol n).eval (q:ℚ) = A n 0 q := by
  rw [A_eq_P]
  unfold pol P B
  simp only [eval_finsetSum, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  let f (k : ℕ) := (q.choose k : ℚ) * ((Nat.stirlingSecond n k : ℚ) * k.factorial * 3^k)
  trans ∑ k ∈ range (n+1), f k
  · apply sum_congr rfl
    intro k hk
    unfold f
    ring
  change _ = ∑ k ∈ range (q+1), f k
  rcases le_total n q with h | h
  · apply sum_subset (range_mono (Nat.succ_le_succ h))
    intro i _ hi
    simp only [mem_range, not_lt] at hi
    simp [f, Nat.stirlingSecond_eq_zero_of_lt (show n < i from hi)]
  · symm
    apply sum_subset (range_mono (Nat.succ_le_succ h))
    intro i _ hi
    simp only [mem_range, not_lt] at hi
    simp [f, Nat.choose_eq_zero_of_lt (show q < i from hi)]

theorem desc_coeff (k : ℕ) : (descPochhammer ℚ (k+1)).coeff 1 = (-1:ℚ)^k * k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h0 : (descPochhammer ℚ (k+1)).coeff 0 = 0 := by
      rw [descPochhammer_succ_left]
      simp
    rw [descPochhammer_succ_right ℚ (k+1), ← C_eq_natCast, mul_sub, coeff_sub,
      coeff_mul_X, coeff_mul_C, h0, ih, Nat.factorial_succ, pow_succ]
    push_cast
    ring

theorem bound (d : ℕ) (a : ℕ → ℚ)
    (ha : ∀ q : ℕ, ∑ i ∈ range (d+1+1), a i * (q:ℚ)^i = A (d+1) 0 q) :
    a 1 = ∑ k ∈ range (d+1), (-1 : ℚ)^k * (Nat.factorial k : ℚ) * 3^(k+1) *
      (Nat.stirlingSecond (d+1) (k+1) : ℚ) := by
  have hp : (∑ i ∈ range (d+1+1), C (a i) * X^i) = pol (d+1) := by
    apply eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono ?_
    rintro _ ⟨q, rfl⟩
    change _ = eval (q:ℚ) (pol (d+1))
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, pol_eval, ha]
  have hc := congrArg (fun p : ℚ[X] => p.coeff 1) hp
  simp only [finsetSum_coeff, coeff_C_mul_X_pow] at hc
  simp at hc
  rw [hc, pol, finsetSum_coeff, sum_range_succ']
  simp only [coeff_C_mul, desc_coeff, Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, add_zero]
  apply sum_congr rfl
  intro k hk
  ring

theorem hasSum (m l : ℕ) (a : ℕ → ℚ)
    (ha : ∀ q : ℕ, ∑ i ∈ range (m+l+1), a i * (q:ℚ)^i = A m l q)
    (hempty : m = 0 ∨ l = 0) (hpos : 0 < m+l) :
    HasSum (fun j : ℕ => (2 / 3 : ℝ)^j * (j : ℝ)^(m+l-1))
      (((-1:ℚ)^(m+l-1) * a 1 : ℚ) : ℝ) := by
  have hq (q : ℕ) : ∑ i ∈ range (m+l-1+1+1), a i * (q:ℚ)^i = A (m+l-1+1) 0 q := by
    rw [Nat.sub_add_cancel hpos, ha]
    rcases hempty with h | h
    · rw [h, zero_add, A_symm]
    · rw [h, add_zero]
  rw [bound (m+l-1) a hq]
  exact mono_hasSum _

end Mono
end

section
namespace Mono

theorem series_hasSum (m l : ℕ) (hempty : m = 0 ∨ l = 0) (hpos : 0 < m+l) :
    HasSum (fun j : ℕ => (2 / 3 : ℝ)^j * (j : ℝ)^(m+l-1))
      (((-1:ℚ)^(m+l-1) * (m.factorial:ℚ) * (l.factorial:ℚ) *
        MvPolynomial.lcoeff ℚ (EvalPoly.ix m l (m+l-(m+l-1)))
          (EvalPoly.series (m+l)) : ℚ) : ℝ) := by
  rw [show m+l-(m+l-1) = 1 by omega]
  simp only [mul_assoc]
  simpa only [mul_assoc] using hasSum m l (fun d => (m.factorial:ℚ) * l.factorial *
    MvPolynomial.lcoeff ℚ (EvalPoly.ix m l d) (EvalPoly.series (m+l)))
      (EvalPoly.main m l) hempty hpos

end Mono
end

section
open Polynomial Finset in
theorem interp {n : ℕ} (a : ℕ → ℚ) (c : Fin n → ℕ)
    (he : ∀ q : ℕ, (∑ i ∈ Finset.range (n+1), a i * (q:ℚ)^i) =
      ∑ r : Fin n, (-1:ℚ)^r.val * (c r : ℚ) * (q:ℚ)^(n-r.val)) (r : Fin n) :
    (-1 : ℚ)^r.val * a (n-r.val) = (c r : ℚ) := by
  have hp : (∑ i ∈ Finset.range (n+1), C (a i) * X^i) =
      ∑ s : Fin n, C ((-1:ℚ)^s.val * (c s : ℚ)) * X^(n-s.val) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
    rintro _ ⟨q, rfl⟩
    simp only [Set.mem_ofPred_eq, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    exact he q
  have ht := congrArg (fun P : ℚ[X] => P.coeff (n-r.val)) hp
  have hi : n-r.val ∈ Finset.range (n+1) := mem_range.mpr (by omega)
  have heq (s : Fin n) : n-r.val = n-s.val ↔ r = s := by omega
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, heq, sum_ite_eq, hi, mem_univ,
    ite_true] at ht
  rw [ht, ← mul_assoc, ← mul_pow]
  simp
end

section
namespace ColourCount
open Finset EvalPoly
open scoped Classical
noncomputable section
abbrev Y (q : ℕ) := Fin q × Fin 3
variable {α β : Type} {q : ℕ}
def good (f : α → Y q) (g : β → Y q) : Prop :=
  (∀ i j, (f i).1 = (f j).1 → (f i).2 = (f j).2) ∧
  (∀ i j, (g i).1 = (g j).1 → (g i).2 = (g j).2) ∧
  (∀ i j, (f i).1 = (g j).1 → (f i).2 ≠ (g j).2)
def one (f : α → Fin 3) (g : β → Fin 3) : Prop :=
  (∀ i j, f i = f j) ∧ (∀ i j, g i = g j) ∧ (∀ i j, f i ≠ g j)
abbrev Sol (α β : Type) (q : ℕ) := {p : (α → Y q) × (β → Y q) // good p.1 p.2}
abbrev Single (α β : Type) := {p : (α → Fin 3) × (β → Fin 3) // one p.1 p.2}

lemma cardOne [Fintype α] [Fintype β] :
    (Fintype.card (Single α β) : ℚ) = block (Fintype.card α) (Fintype.card β) := by
  cases isEmpty_or_nonempty α with
  | inl ha =>
    cases isEmpty_or_nonempty β with
    | inl hb =>
      have e : Single α β ≃ Unit :=
        { toFun := fun _ => ()
          invFun := fun _ => ⟨(fun _ => 0,fun _ => 0), by simp [one]⟩
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => rfl }
      simp [Fintype.card_congr e,block]
    | inr hb =>
      let b := hb.some
      have e : Single α β ≃ Fin 3 :=
        { toFun := fun x => x.val.2 b
          invFun := fun c => ⟨(fun _ => 0,fun _ => c), by simp [one]⟩
          left_inv := fun x => Subtype.ext (Prod.ext (Subsingleton.elim _ _) (funext (x.property.2.1 b)))
          right_inv := fun _ => rfl }
      simp [Fintype.card_congr e,block,Fintype.card_ne_zero]
  | inr ha =>
    let a := ha.some
    cases isEmpty_or_nonempty β with
    | inl hb =>
      have e : Single α β ≃ Fin 3 :=
        { toFun := fun x => x.val.1 a
          invFun := fun c => ⟨(fun _ => c,fun _ => 0), by simp [one]⟩
          left_inv := fun x => Subtype.ext (Prod.ext (funext (x.property.1 a)) (Subsingleton.elim _ _))
          right_inv := fun _ => rfl }
      simp [Fintype.card_congr e,block,Fintype.card_ne_zero]
    | inr hb =>
      let b := hb.some
      have e : Single α β ≃ {p : Fin 3 × Fin 3 // p.1 ≠ p.2} :=
        { toFun := fun x => ⟨(x.val.1 a,x.val.2 b),x.property.2.2 a b⟩
          invFun := fun c => ⟨(fun _ => c.val.1,fun _ => c.val.2), by simp [one,c.property]⟩
          left_inv := fun x => Subtype.ext (Prod.ext (funext (x.property.1 a)) (funext (x.property.2.1 b)))
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e, show Fintype.card {p : Fin 3 × Fin 3 // p.1 ≠ p.2} = 6 by decide]
      simp [block,Fintype.card_ne_zero]

def glue (s : Finset α) (x : ↥s → Fin 3) (f : {i // i ∉ s} → Y q) (i : α) : Y (q+1) :=
  if h : i ∈ s then (0,x ⟨i,h⟩) else ((f ⟨i,h⟩).1.succ,(f ⟨i,h⟩).2)

lemma splitGood (s : Finset α) (t : Finset β) (x : ↥s → Fin 3) (y : ↥t → Fin 3)
    (f : {i // i ∉ s} → Y q) (g : {i // i ∉ t} → Y q) :
    good (glue s x f) (glue t y g) ↔ one x y ∧ good f g := by
  constructor
  · rintro ⟨u,v,w⟩
    exact ⟨⟨fun i j => by simpa [glue] using u i j, fun i j => by simpa [glue] using v i j,
      fun i j => by simpa [glue] using w i j⟩,
      fun i j => by simpa [glue,i.property,j.property] using u i j,
      fun i j => by simpa [glue,i.property,j.property] using v i j,
      fun i j => by simpa [glue,i.property,j.property] using w i j⟩
  · rintro ⟨⟨a,b,c⟩,u,v,w⟩
    refine ⟨?_,?_,?_⟩
    · intro i j
      by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [glue,hi,hj,Ne.symm (Fin.succ_ne_zero _)]
      · exact a _ _
      · exact u _ _
    · intro i j
      by_cases hi : i ∈ t <;> by_cases hj : j ∈ t <;> simp [glue,hi,hj,Ne.symm (Fin.succ_ne_zero _)]
      · exact b _ _
      · exact v _ _
    · intro i j
      by_cases hi : i ∈ s <;> by_cases hj : j ∈ t <;> simp [glue,hi,hj,Ne.symm (Fin.succ_ne_zero _)]
      · exact c _ _
      · exact w _ _



def zeros [Fintype α] (f : α → Y (q+1)) := univ.filter fun i => (f i).1 = 0

lemma zero_glue [Fintype α] (s : Finset α) (x : ↥s → Fin 3) (f : {i // i ∉ s} → Y q) :
    zeros (glue s x f) = s := by
  ext i
  unfold zeros
  rw [mem_filter]
  by_cases h : i ∈ s <;> simp [glue,h]

lemma glue_inj {s : Finset α} {x y : ↥s → Fin 3} {f g : {i // i ∉ s} → Y q}
    (h : glue s x f = glue s y g) : x = y ∧ f = g := by
  constructor
  · funext i
    simpa [glue] using congrFun h i
  · funext i
    apply Prod.ext
    · simpa [glue,i.property] using congrArg Prod.fst (congrFun h i)
    · simpa [glue,i.property] using congrArg Prod.snd (congrFun h i)

lemma unglue [Fintype α] (f : α → Y (q+1)) (s : Finset α) (h : zeros f = s) :
    ∃ (x : ↥s → Fin 3) (u : {i // i ∉ s} → Y q), glue s x u = f := by
  have hz : ∀ i, i ∈ s ↔ (f i).1 = 0 := by subst s; simp [zeros]
  refine ⟨fun i => (f i).2, fun i => ((f i).1.pred (mt (hz i).mpr i.property), (f i).2), ?_⟩
  funext i
  by_cases hi : i ∈ s
  · simp [glue,hi,← (hz i).mp hi]
  · simp [glue,hi]

variable [Fintype α] [Fintype β]
def split (s : Finset α) (t : Finset β) :
    Single ↥s ↥t × Sol {i // i ∉ s} {i // i ∉ t} q ≃
    {p : Sol α β (q+1) // (zeros p.val.1, zeros p.val.2) = (s,t)} := by
  let φ : Single ↥s ↥t × Sol {i // i ∉ s} {i // i ∉ t} q →
      {p : Sol α β (q+1) // (zeros p.val.1, zeros p.val.2) = (s,t)} :=
    fun p => ⟨⟨(glue s p.1.val.1 p.2.val.1,glue t p.1.val.2 p.2.val.2),
      (splitGood ..).mpr ⟨p.1.property,p.2.property⟩⟩, Prod.ext (zero_glue ..) (zero_glue ..)⟩
  apply Equiv.ofBijective φ
  constructor
  · intro p p' h
    have e := congrArg (fun z => z.val.val) h
    obtain ⟨a,b⟩ := glue_inj (congrArg Prod.fst e)
    obtain ⟨c,d⟩ := glue_inj (congrArg Prod.snd e)
    exact Prod.ext (Subtype.ext (Prod.ext a c)) (Subtype.ext (Prod.ext b d))
  · rintro ⟨⟨⟨f,g⟩,h⟩,e⟩
    obtain ⟨x,u,rfl⟩ := unglue f s (congrArg Prod.fst e)
    obtain ⟨y,v,rfl⟩ := unglue g t (congrArg Prod.snd e)
    obtain ⟨hx,hu⟩ := (splitGood ..).mp h
    exact ⟨(⟨(x,y),hx⟩,⟨(u,v),hu⟩),rfl⟩



lemma sum_sizes (f : ℕ → ℚ) :
    (∑ s : Finset α, f s.card) =
    ∑ i ∈ range (Fintype.card α + 1), (Nat.choose (Fintype.card α) i : ℚ) * f i := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun s : Finset α => s.card)
    (t := range (Fintype.card α+1)) (s := univ)
    (fun s _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_univ s))) (fun s => f s.card)]
  refine sum_congr rfl fun i hi => ?_
  have hh : (univ.filter fun s : Finset α => s.card = i).card = (Fintype.card α).choose i := by
    rw [← Fintype.card_subtype, Fintype.card_finset_len]
  calc
    _ = ∑ _s ∈ univ.filter (fun s : Finset α => s.card = i), f i :=
      sum_congr rfl fun s hs => congrArg f (mem_filter.mp hs).2
    _ = _ := by rw [sum_const,hh,nsmul_eq_mul]

lemma anyCard {X : Type} {a b : Fintype X} {z : ℚ} (h : (@Fintype.card X a : ℚ) = z) :
    (@Fintype.card X b : ℚ) = z := by
  rw [Subsingleton.elim b a]; exact h

lemma count (q : ℕ) : (Fintype.card (Sol α β q) : ℚ) =
    A (Fintype.card α) (Fintype.card β) q := by
  induction q generalizing α β with
  | zero =>
    rw [A]
    split
    next h =>
      obtain ⟨ha,hb⟩ := Nat.add_eq_zero_iff.mp h
      let _ := Fintype.card_eq_zero_iff.mp ha
      let _ := Fintype.card_eq_zero_iff.mp hb
      let _ : Unique (Sol α β 0) :=
        ⟨⟨⟨(isEmptyElim,isEmptyElim),by simp [good]⟩⟩,fun _ => Subsingleton.elim _ _⟩
      simp
    next h =>
      have : IsEmpty (Sol α β 0) := ⟨fun p => h (by
        have : IsEmpty α := ⟨fun i => Fin.elim0 (p.val.1 i).1⟩
        have : IsEmpty β := ⟨fun i => Fin.elim0 (p.val.2 i).1⟩
        simp)⟩
      simp
  | succ q ih =>
    let L := Fintype.card α
    let R := Fintype.card β
    let B := fun i j => block i j * A (L-i) (R-j) q
    have hg : (Fintype.card (Sol α β (q+1)) : ℚ) =
        ∑ s : Finset α, ∑ t : Finset β, B s.card t.card := by
      let z := fun p : Sol α β (q+1) => (zeros p.val.1, zeros p.val.2)
      rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv z), Fintype.card_sigma, Fintype.sum_prod_type,
        Nat.cast_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [Nat.cast_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [← Fintype.card_congr (split (q:=q) s t), Fintype.card_prod, Nat.cast_mul]
      have ho := cardOne (α:=↥s) (β:=↥t)
      have hi := ih (α:={i // i ∉ s}) (β:={i // i ∉ t})
      refine Eq.trans (b := block (Fintype.card ↥s) (Fintype.card ↥t) *
        A (Fintype.card {i // i ∉ s}) (Fintype.card {i // i ∉ t}) q) ?_ ?_
      · exact congrArg₂ (· * ·) (anyCard ho) (anyCard hi)
      simp [B,L,R,Fintype.card_subtype_compl]
    rw [hg,A,sum_sizes (α:=α) (fun i => ∑ t : Finset β, B i t.card)]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_sizes (α:=β) (B i), Finset.mul_sum]
    exact sum_congr rfl fun j _ => by dsimp [B,L,R]; ring
end
end ColourCount
end

section
namespace Bridge
open ColourCount Finset
open scoped Classical
noncomputable section

def allowed {n : ℕ} (m : ℕ) (γ : Fin n → Fin 3) (e : Fin n × Fin n) : Prop :=
  e.1 ≠ e.2 ∧ ((e.1.val < m ↔ e.2.val < m) ↔ γ e.1 ≠ γ e.2)

variable {n m q : ℕ}
abbrev Left (m n : ℕ) := {i : Fin n // i.val < m}
abbrev Right (m n : ℕ) := {i : Fin n // ¬ i.val < m}

def proper (m : ℕ) (γ : Fin n → Fin 3) (f : Fin n → Fin q) :=
  ∀ e ∈ (univ.filter fun e : Chrom.Edge n => allowed m γ (ofLex e)),
    f (ofLex e).1 ≠ f (ofLex e).2

def restrictPair (m : ℕ) (γ : Fin n → Fin 3) (f : Fin n → Fin q) :
    (Left m n → Y q) × (Right m n → Y q) :=
  (fun i => (f i.1, γ i.1), fun i => (f i.1, γ i.1))

theorem proper_iff (γ : Fin n → Fin 3) (f : Fin n → Fin q) :
    proper m γ f ↔ good (restrictPair m γ f).1 (restrictPair m γ f).2 := by
  constructor
  · intro hp
    have h : ∀ i j, allowed m γ (i,j) → f i ≠ f j :=
      fun i j ha => hp (toLex (i,j)) (mem_filter.mpr ⟨mem_univ _,ha⟩)
    refine ⟨?_,?_,?_⟩
    · intro i j he
      change γ i.1 = γ j.1
      by_contra hne
      exact h i.1 j.1 ⟨fun hij => hne (congrArg γ hij), by simp [i.2,j.2,hne]⟩ he
    · intro i j he
      change γ i.1 = γ j.1
      by_contra hne
      exact h i.1 j.1 ⟨fun hij => hne (congrArg γ hij), by simp [i.2,j.2,hne]⟩ he
    · intro i j he hγ
      have hij : i.1 ≠ j.1 := fun h => j.2 (h ▸ i.2)
      change γ i.1 = γ j.1 at hγ
      exact h i.1 j.1 ⟨hij, by simp [i.2,j.2,hγ]⟩ he
  · rintro ⟨hl,hr,hc⟩ e he hf
    obtain ⟨_,h⟩ := (mem_filter.mp he).2
    let i := (ofLex e).1
    let j := (ofLex e).2
    change (i.val < m ↔ j.val < m) ↔ γ i ≠ γ j at h
    by_cases hi : i.val < m <;> by_cases hj : j.val < m
    · exact h.mp (iff_of_true hi hj) (hl ⟨i,hi⟩ ⟨j,hj⟩ hf)
    · exact hj ((h.mpr (hc ⟨i,hi⟩ ⟨j,hj⟩ hf)).mp hi)
    · exact hi ((h.mpr (Ne.symm (hc ⟨j,hj⟩ ⟨i,hi⟩ hf.symm))).mpr hj)
    · exact h.mp (iff_of_false hi hj) (hr ⟨i,hi⟩ ⟨j,hj⟩ hf)

abbrev Both (m n q : ℕ) :=
  Σ γ : Fin n → Fin 3, {f : Fin n → Fin q // proper m γ f}
def toSol (p : Both m n q) : Sol (Left m n) (Right m n) q :=
  ⟨restrictPair m p.1 p.2.1, (proper_iff _ _).mp p.2.2⟩

theorem bijective : Function.Bijective (@toSol n m q) := by
  constructor
  · rintro ⟨γ,f,hf⟩ ⟨δ,g,hg⟩ he
    have h : restrictPair m γ f = restrictPair m δ g := congrArg Subtype.val he
    have h' : ∀ i, (f i,γ i) = (g i,δ i) := by
      intro i
      by_cases hi : i.val < m
      · exact congrFun (congrArg Prod.fst h) ⟨i,hi⟩
      · exact congrFun (congrArg Prod.snd h) ⟨i,hi⟩
    have ef : f = g := funext fun i => congrArg Prod.fst (h' i)
    have ec : γ = δ := funext fun i => congrArg Prod.snd (h' i)
    subst g δ
    rfl
  · intro p
    let w := fun i : Fin n => if h : i.val < m then p.1.1 ⟨i,h⟩ else p.1.2 ⟨i,h⟩
    let f := fun i => (w i).1
    let γ := fun i => (w i).2
    have hw : restrictPair m γ f = p.1 := by
      apply Prod.ext
      · funext i
        change w i.1 = p.1.1 i
        simp [w,i.2]
      · funext i
        change w i.1 = p.1.2 i
        simp [w,i.2]
    have h : proper m γ f := by
      rw [proper_iff,hw]
      exact p.2
    exact ⟨⟨γ,f,h⟩,Subtype.ext hw⟩

theorem bridge (m l q : ℕ) :
    (Fintype.card (ColourCount.Sol {i : Fin (m+l) // i.val < m}
      {i : Fin (m+l) // ¬ i.val < m} q) : ℚ) =
    ∑ γ : Fin (m+l) → Fin 3, (Fintype.card {f : Fin (m+l) → Fin q //
      ∀ e ∈ (Finset.univ.filter fun e : Chrom.Edge (m+l) => allowed m γ (ofLex e)),
      f (ofLex e).1 ≠ f (ofLex e).2} : ℚ) := by
  have he := Fintype.card_congr (Equiv.ofBijective (@toSol (m+l) m q) bijective)
  rw [← he, Fintype.card_sigma, Nat.cast_sum]
  apply sum_congr rfl
  intro γ _
  rw [Fintype.card_subtype, Fintype.card_subtype]
  congr 2
  ext f
  simp [proper]

end
end Bridge
end

section
theorem finalBounds (E : Type) [Field E] {n : ℕ} (hn : 0 < n) (F : ℤ → Type)
    [∀ h, AddCommGroup (F h)] [∀ h, Module E (F h)]
    (t : ℤ → ℕ) (b : ℕ → ℚ) (C : Fin n → ℕ)
    (hb : ∀ r : Fin n, b r.val = (C r : ℚ))
    (hC : ∀ h : ℤ, (∑ r : Fin n, C r * t (h - (r.val : ℤ))) ≤ Module.finrank E (F h)) :
    (∀ h : ℤ, (∑ r ∈ Finset.range n, b r * (t (h - (r : ℤ)) : ℚ)) ≤
      (Module.finrank E (F h) : ℚ)) ∧
    (∀ i : ℤ, (b (n-1) : ℝ) * (t i : ℝ) ≤
      (Module.finrank E (F (i + ((n-1 : ℕ) : ℤ))) : ℝ)) := by
  constructor
  · intro h
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [hb]
    exact_mod_cast hC h
  · intro i
    let r : Fin n := ⟨n-1, Nat.sub_lt hn Nat.one_pos⟩
    have hs : C r * t (i + (r.val : ℤ) - (r.val : ℤ)) ≤
        Module.finrank E (F (i + (r.val : ℤ))) :=
      (Finset.single_le_sum (f := fun j : Fin n => C j * t (i + (r.val : ℤ) - (j.val : ℤ)))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)).trans (hC _)
    rw [add_sub_cancel_right] at hs
    change (b r.val : ℝ) * (t i : ℝ) ≤ _
    rw [hb r, Rat.cast_natCast]
    exact_mod_cast hs
end

namespace Bridge
open ColourCount Finset
open scoped Classical
theorem eqCastCard {α : Type} {a b : Fintype α} :
    (@Fintype.card α a : ℚ) = (@Fintype.card α b : ℚ) := by
  rw [Subsingleton.elim a b]
theorem bridge_rank (m l q : ℕ) (hn : 0 < m+l) :
    EvalPoly.A m l q =
      ∑ r : Fin (m+l), (-1:ℚ)^r.val *
        ((∑ γ : Fin (m+l) → Fin 3, Fintype.card
          {s : Finset (Chrom.Edge (m+l)) // s.card = r.val ∧
            Chrom.NBC (univ.filter (fun e => allowed m γ (ofLex e))) s}) : ℕ) *
        (q:ℚ)^(m+l-r.val) := by
  have hm : Fintype.card (Left m (m+l)) = m := by
    let e : Left m (m+l) ≃ Fin m :=
      { toFun := fun i => ⟨i.1.val, i.2⟩
        invFun := fun j => ⟨⟨j.val, by omega⟩,j.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e,Fintype.card_fin]
  have hl : Fintype.card (Right m (m+l)) = l := by
    unfold Left at hm
    unfold Right
    rw [Fintype.card_subtype_compl, hm, Fintype.card_fin]
    omega
  unfold Left at hm
  unfold Right at hl
  have ha := ColourCount.count (α := {i : Fin (m+l) // i.val < m})
    (β := {i : Fin (m+l) // ¬ i.val < m}) q
  rw [hm,hl] at ha
  rw [← ha]
  have step := bridge m l q
  refine Eq.trans ?_ (Eq.trans step ?_)
  · exact eqCastCard
  simp only [Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun γ _ => ?_
  have h := Chrom.chromByRank (univ.filter (fun e => allowed m γ (ofLex e))) q hn
  refine Eq.trans ?_ (Eq.trans h.symm ?_)
  · exact eqCastCard
  refine sum_congr rfl fun r _ => ?_
  exact congrArg (fun x : ℚ => (-1:ℚ)^r.val * x * (q:ℚ)^(m+l-r.val)) eqCastCard
end Bridge

end MixedColourProof

open MixedColourProof
theorem Conjectures.LanglandsBridges.MixedColourConfigurationRanks : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime] (m l : ℕ),
      let E := AlgebraicClosure (Padic p)
      let n := m + l
      let Word := Fin n → Fin n × Fin n
      let Colour := Fin n → Fin 3
      let joined := fun (P : Word) (k : Fin n) =>
        Relation.EqvGen (fun u v : Fin n =>
          ∃ t : Fin n, t ≤ k ∧ P t = (u,v))
      let res := fun (r : Fin n) (w P : Word) =>
        (Matrix.of (fun i j : Fin r.val =>
          let e := w (Fin.castLE r.isLt.le j)
          if joined P (Fin.castLE r.isLt.le i) e.1 e.2 then (1 : E) else 0)).det
      let allowed := fun (γ : Colour) (e : Fin n × Fin n) =>
        e.1 ≠ e.2 ∧ ((e.1.val < m ↔ e.2.val < m) ↔ γ e.1 ≠ γ e.2)
      let X : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0
      let Y : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 1
      let Z : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 2
      let expTr := fun P : MvPolynomial (Fin 3) ℚ =>
        ∑ j ∈ Finset.range (n+1),
          MvPolynomial.C (1 / (Nat.factorial j : ℚ)) * P ^ j
      let W := 6 * expTr (X+Y) - 3 * expTr X - 3 * expTr Y
      let series := ∑ k ∈ Finset.range (n+1),
        MvPolynomial.C (1 / (Nat.factorial k : ℚ)) *
          (∏ j ∈ Finset.range k, (Z - MvPolynomial.C (j : ℚ))) * W ^ k
      let b := fun r : ℕ =>
        (-1 : ℚ) ^ r * (Nat.factorial m : ℚ) * (Nat.factorial l : ℚ) *
          MvPolynomial.lcoeff ℚ (Finsupp.single (0 : Fin 3) m +
            Finsupp.single (1 : Fin 3) l + Finsupp.single (2 : Fin 3) (n-r)) series
      p ≠ 2 → 0 < n →
      ∀ (F : ℤ → Type) [∀ h, AddCommGroup (F h)] [∀ h, Module E (F h)]
        [∀ h, FiniteDimensional E (F h)] (t : ℤ → ℕ),
        (∀ h : ℤ, ∃ f : F h →ₗ[E] (Fin n → ℕ → Word → E),
          ∀ (r : Fin n) (i : ℕ), i < t (h - (r.val : ℤ)) →
            ∀ w : Word, (∀ j : Fin n, j < r → (w j).1 ≠ (w j).2) →
              (fun s j => if s = r ∧ j = i then res r w else 0) ∈ LinearMap.range f) →
        (∀ h : ℤ, ∃ g : F h →ₗ[E] (Colour → Fin n → ℕ → Word → E),
          ∀ (γ : Colour) (r : Fin n) (i : ℕ), i < t (h - (r.val : ℤ)) →
            ∀ w : Word, (∀ j : Fin n, j < r → allowed γ (w j)) →
              (fun α s j => if α = γ ∧ s = r ∧ j = i then res r w else 0) ∈ LinearMap.range g) →
        (∀ h : ℤ, (∑ r ∈ Finset.range n, b r * (t (h - (r : ℤ)) : ℚ)) ≤
          (Module.finrank E (F h) : ℚ)) ∧
        (∀ i : ℤ, Nat.factorial (n-1) * t i ≤ Module.finrank E (F (i + ((n-1 : ℕ) : ℤ)))) ∧
        ((m = 0 ∨ l = 0) → 2 ≤ n →
          HasSum (fun j : ℕ => (2 / 3 : ℝ)^j * (j : ℝ)^(n-1)) (b (n-1) : ℝ) ∧
          ∀ i : ℤ, (b (n-1) : ℝ) * (t i : ℝ) ≤
            (Module.finrank E (F (i + ((n-1 : ℕ) : ℤ))) : ℝ))) := by
  classical
  intro p _ m l E n Word Colour joined res allowed X Y Z expTr W series b _ hn F _ _ _ t hf hg
  let G := fun γ : Colour => Finset.univ.filter fun e : Chrom.Edge n => Bridge.allowed m γ (ofLex e)
  let I := fun γ : Colour => Forest.Family (G γ)
  let c := fun r : Fin n => ∑ γ : Colour, Fintype.card (I γ r)
  let a := fun d => (m.factorial : ℚ) * l.factorial *
    MvPolynomial.lcoeff ℚ (EvalPoly.ix m l d) (EvalPoly.series (m+l))
  have hb : ∀ r : Fin n, b r.val = (c r : ℚ) := by
    intro r
    have ht := interp a c (fun q => (EvalPoly.main m l q).trans (Bridge.bridge_rank m l q hn)) r
    refine Eq.trans ?_ ht
    change (-1 : ℚ)^r.val * m.factorial * l.factorial *
      MvPolynomial.lcoeff ℚ (EvalPoly.ix m l (m+l-r.val)) (EvalPoly.series (m+l)) = _
    simp only [a, n, mul_assoc]
  have hC : ∀ h : ℤ, (∑ r : Fin n, c r * t (h - (r.val : ℤ))) ≤ Module.finrank E (F h) :=
    projection_rank_bound (F:=F) res allowed t hg I
      (fun _ _ s => Forest.word s)
      (fun _ _ s j hj => (Finset.mem_filter.mp (Forest.word_mem s j hj)).2)
      (fun γ r => Forest.independent E (G γ) r)
  obtain ⟨hfirst,hlast⟩ := finalBounds E hn F t b c hb hC
  exact ⟨hfirst, CompleteRank.bound E hn F t hf,
    fun hempty _ => ⟨Mono.series_hasSum m l hempty hn, hlast⟩⟩
