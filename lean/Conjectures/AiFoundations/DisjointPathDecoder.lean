import Mathlib.Tactic

noncomputable section
namespace ContrastShortPaths

open Finset
open scoped Classical

variable {I E V : Type}

theorem untouched (P : I → Finset E) (D : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (bad : Finset E) (s : Finset I) (h : bad.card < s.card) :
    ∃ i ∈ s, Disjoint (P i) bad := by
  by_contra! hc
  have h' : ∀ i ∈ s, ∃ e ∈ P i, e ∈ bad := by
    intro i hi
    have e := hc i hi
    rw [disjoint_left] at e
    push Not at e
    exact e
  have map : ∀ i : ↥s, ∃ e : ↥bad, e.val ∈ P i := by
    intro i
    obtain ⟨e,he,hb⟩ := h' i i.property
    exact ⟨⟨e,hb⟩,he⟩
  choose f hf using map
  have inj : Function.Injective f := by
    intro i j he
    by_contra hn
    have ne : i.val ≠ j.val := fun e => hn (Subtype.ext e)
    exact disjoint_left.mp (D i j ne) (hf i) (he.symm ▸ hf j)
  have size := Fintype.card_le_of_injective f inj
  exact h.not_ge (by simpa using size)

variable [Fintype I]

def central (r : ℕ) (v : I → ℝ) (x : ℝ) :=
  r < (univ.filter fun i => v i ≤ x).card ∧ r < (univ.filter fun i => x ≤ v i).card

theorem median (P : I → Finset E) (D : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (bad : Finset E) (r : ℕ) (hb : bad.card ≤ r)
    (v : I → ℝ) (x : ℝ) (hx : central r v x) (t : ℝ) :
    ((∀ i, Disjoint (P i) bad → t ≤ v i) → t ≤ x) ∧
    ((∀ i, Disjoint (P i) bad → v i ≤ t) → x ≤ t) := by
  obtain ⟨i,hi,di⟩ := untouched P D bad _ (hb.trans_lt hx.1)
  obtain ⟨j,hj,dj⟩ := untouched P D bad _ (hb.trans_lt hx.2)
  exact ⟨fun h => (h i di).trans (mem_filter.mp hi).2,
    fun h => (mem_filter.mp hj).2.trans (h j dj)⟩

theorem bypass (blocked : V → V → Prop)
    (outgoing : ∀ s x y, blocked s x → blocked s y → x = y)
    (incoming : ∀ t x y, blocked x t → blocked y t → x = y)
    (s t u v : V) (h1 : blocked s u) (h2 : blocked v t)
    (hu : u ≠ t) (hne : u ≠ v) :
    ¬blocked s v ∧ ¬blocked v u ∧ ¬blocked u t := by
  exact ⟨fun h => hne (outgoing _ _ _ h1 h),
    fun h => hu (outgoing _ _ _ h h2), fun h => hne (incoming _ _ _ h h2)⟩

variable {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

def lower (M : A → B → ℝ) :=
  univ.sup' univ_nonempty (fun i => univ.inf' univ_nonempty (M i))

def upper (M : A → B → ℝ) :=
  univ.inf' univ_nonempty (fun j => univ.sup' univ_nonempty (fun i => M i j))

theorem sandwich (M : A → B → ℝ) (i : A) (j : B) (x δ : ℝ)
    (hl : ∀ b, x-δ ≤ M i b) (hu : ∀ a, M a j ≤ x+δ) :
    lower M ≤ upper M ∧ |(lower M+upper M)/2 - x| ≤ δ - (upper M-lower M)/2 := by
  have left : x-δ ≤ lower M := (le_inf' _ _ (fun b _ => hl b)).trans
    (le_sup' (fun a => univ.inf' univ_nonempty (M a)) (mem_univ i))
  have right : upper M ≤ x+δ :=
    (inf'_le (fun b => univ.sup' univ_nonempty (fun a => M a b)) (mem_univ j)).trans
      (sup'_le _ _ (fun a _ => hu a))
  have ord : lower M ≤ upper M := by
    refine sup'_le _ _ fun a _ => le_inf' _ _ fun b _ => ?_
    exact (inf'_le (M a) (mem_univ b)).trans (le_sup' (fun c => M c b) (mem_univ a))
  exact ⟨ord,abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem robust (P : A → B → I → Finset E)
    (hd : ∀ a b i j, i ≠ j → Disjoint (P a b i) (P a b j))
    (bad : Finset E) (r : ℕ) (hb : bad.card ≤ r)
    (v : A → B → I → ℝ) (M : A → B → ℝ) (hm : ∀ a b, central r (v a b) (M a b))
    (s : A) (t : B) (x δ : ℝ)
    (hl : ∀ b i, Disjoint (P s b i) bad → x-δ ≤ v s b i)
    (hu : ∀ a i, Disjoint (P a t i) bad → v a t i ≤ x+δ) :
    lower M ≤ upper M ∧ |(lower M+upper M)/2 - x| ≤ δ - (upper M-lower M)/2 := by
  refine sandwich M s t x δ ?_ ?_
  · intro b
    exact (median _ (hd s b) bad r hb _ _ (hm s b) _).1 (hl b)
  intro a
  exact (median _ (hd a t) bad r hb _ _ (hm a t) _).2 (hu a)

end ContrastShortPaths
end

theorem Conjectures.AiFoundations.DisjointPathDecoder :
  (by
  classical
  exact ∀ (A B I E : Type) [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Fintype I]
    (P : A → B → I → Finset E) (D : Finset E) (r : ℕ) (v : A → B → I → ℝ)
    (M : A → B → ℝ) (s : A) (t : B) (x δ : ℝ),
    (∀ a b i j, i ≠ j → Disjoint (P a b i) (P a b j)) → D.card ≤ r →
    (∀ a b, r < (Finset.univ.filter fun i => v a b i ≤ M a b).card ∧
      r < (Finset.univ.filter fun i => M a b ≤ v a b i).card) →
    (∀ b i, Disjoint (P s b i) D → x-δ ≤ v s b i) →
    (∀ a i, Disjoint (P a t i) D → v a t i ≤ x+δ) →
    let l := Finset.univ.sup' Finset.univ_nonempty fun a => Finset.univ.inf' Finset.univ_nonempty (M a)
    let h := Finset.univ.inf' Finset.univ_nonempty fun b =>
      Finset.univ.sup' Finset.univ_nonempty fun a => M a b
    l ≤ h ∧ |(l+h)/2-x| ≤ δ - (h-l)/2) := by
  intro A B I E _ _ _ _ _ P D r v M s t x δ hd hb hm hl hu
  exact ContrastShortPaths.robust P hd D r hb v M hm s t x δ hl hu
