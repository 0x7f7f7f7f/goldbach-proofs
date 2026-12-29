import Conjectures.TriangleLogSaving.Eu06.Common
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

open Finset
open scoped Classical
noncomputable section

namespace EU6.DFlow

variable {α : Type} {d : ℕ}

def K (d : ℕ) : ℝ := (Fintype.card (Color d) : ℝ)

lemma Kpos (d : ℕ) : 0 < K d := by
  unfold K
  exact_mod_cast Fintype.card_pos

def bits (x y : Color d) : Color d := fun j => decide (x j = y j)

def opposite (v : Color d) : Color d := fun j => !(v j)

def part (E : Finset α) (l r : α → ℕ) (L R : ℕ → Color d) (v : Color d) :=
  E.filter fun e => bits (L (l e)) (R (r e)) = v

lemma bigPart (E : Finset α) (l r : α → ℕ) (L R : ℕ → Color d) :
    ∃ u, (E.card : ℝ) ≤ K d * (part E l r L R u).card := by
  obtain ⟨u,_,h⟩ := exists_max_image univ (fun v => (part E l r L R v).card) univ_nonempty
  have eq : E.card = ∑ v : Color d, (part E l r L R v).card :=
    card_eq_sum_card_fiberwise
      (f := fun x => bits (L (l x)) (R (r x))) (fun _ _ => mem_univ _)
  have hnat : E.card ≤ Fintype.card (Color d) * (part E l r L R u).card := by
    rw [eq]
    exact (sum_le_sum h).trans_eq (by rw [sum_const,card_univ,smul_eq_mul])
  refine ⟨u,?_⟩
  unfold K
  exact_mod_cast hnat

private lemma swapPart (E : Finset α) (l r : α → ℕ) (L R : ℕ → Color d) (v : Color d) :
    part E l r L R v = part E r l R L v := by
  have swap (a b : Color d) : bits a b = bits b a := by
    funext j
    simp only [bits,eq_comm]
  unfold part
  exact filter_congr fun x _ => by rw [swap]

private def partner (a w : Color d) : Color d :=
  fun j => if w j then a j else !(a j)

private lemma bits_eq (a b w : Color d) : bits a b = w ↔ b = partner a w := by
  constructor
  · intro h
    funext j
    have e := congrFun h j
    cases ha : a j <;> cases hb : b j <;> cases hw : w j <;>
      simp [bits,partner,ha,hb,hw] at e ⊢
  · rintro rfl
    funext j
    cases ha : a j <;> cases hw : w j <;> simp [bits,partner,ha,hw]

private def fiber (X : Finset α) (l : α → ℕ) (z : ℕ) := X.filter fun x => l x = z

private lemma fiberCard (A : Finset α) (l : α → ℕ) (I : Finset ℕ)
    (h : ∀ x ∈ A, l x ∈ I) : (A.card : ℝ) = ∑ z ∈ I, ((fiber A l z).card : ℝ) := by
  rw [←Nat.cast_sum]
  exact congrArg Nat.cast (card_eq_sum_card_fiberwise (f := l) (t := I) (s := A) (fun _ hx => h _ hx))

private lemma fiberPart (E : Finset α) (l r : α → ℕ) (L R : ℕ → Color d)
    (u : Color d) (z : ℕ) :
    fiber (part E l r L R u) l z =
    E.filter fun x => l x = z ∧ R (r x) = partner (L z) u := by
  ext x
  simp only [fiber,part,mem_filter,bits_eq]
  by_cases h : l x = z <;> simp [h]

private lemma partDiff (E : Finset α) (l r : α → ℕ) (L R : ℕ → Color d)
    (b : ℝ) (h : ∀ i j, dev E l r R i j ≤ b) (u v : Color d) :
    (∑ z ∈ E.image l, |((fiber (part E l r L R u) l z).card : ℝ) -
      (fiber (part E l r L R v) l z).card|) ≤ K d * (K d * b) := by
  let n (z : ℕ) (i : Color d) := ((E.filter fun x => l x = z ∧ R (r x) = i).card : ℝ)
  let g (z : ℕ) (i j : Color d) := |n z i - n z j|
  calc
    _ ≤ ∑ z ∈ E.image l, ∑ i, ∑ j, g z i j := by
      refine sum_le_sum fun z _ => ?_
      rw [fiberPart,fiberPart]
      exact (single_le_sum (f := g z (partner (L z) u)) (fun _ _ => abs_nonneg _)
        (mem_univ (partner (L z) v))).trans
          (single_le_sum (f := fun i => ∑ j, g z i j)
            (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ _))
    _ ≤ ∑ _i : Color d, ∑ _j : Color d, b := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun j _ => h i j
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul,K]

private lemma partialInj (A B : Finset α) :
    ∃ T ⊆ A, ∃ g : α → α, (∀ x ∈ T, g x ∈ B) ∧ Set.InjOn g ↑T ∧
      T.card = min A.card B.card := by
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq (s := A) (min_le_left A.card B.card)
  obtain ⟨U,hU,hu⟩ := exists_subset_card_eq (s := B) (min_le_right A.card B.card)
  let e := Finset.equivOfCardEq (ht.trans hu.symm)
  let g (x : α) := if hx : x ∈ T then (e ⟨x,hx⟩).val else x
  have eg : ∀ x, ∀ hx : x ∈ T, g x = (e ⟨x,hx⟩).val := fun x hx => dite_eq_left hx
  refine ⟨T,hT,g,fun x hx => ?_,?_,ht⟩
  · rw [eg x hx]
    exact hU (e ⟨x,hx⟩).property
  · intro x hx y hy hxy
    rw [eg x hx,eg y hy] at hxy
    exact congrArg Subtype.val (e.injective (Subtype.ext hxy))

/-- Match incidences at the same vertex without reusing an edge. -/
private lemma grouped (A B : Finset α) (l : α → ℕ) (I : Finset ℕ)
    (hA : ∀ x ∈ A, l x ∈ I) :
    ∃ D ⊆ A, ∃ g : α → α, Set.InjOn g ↑D ∧
      (∀ x ∈ D, g x ∈ B ∧ l (g x) = l x) ∧
      (A.card : ℝ) - D.card ≤
        ∑ z ∈ I, |((fiber A l z).card : ℝ) - (fiber B l z).card| := by
  choose T ht g hg hi hc using fun z => partialInj (fiber A l z) (fiber B l z)
  let D := A.filter fun x => x ∈ T (l x)
  let p (x : α) := g (l x) x
  have hp : ∀ x ∈ D, p x ∈ B ∧ l (p x) = l x :=
    fun x hx => mem_filter.mp (hg (l x) x (mem_filter.mp hx).2)
  have hsub : D ⊆ A := filter_subset _ _
  have eq (z) : fiber D l z = T z := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx',e⟩ := mem_filter.mp hx
      exact e ▸ (mem_filter.mp hx').2
    · intro hxt
      obtain ⟨hxa,e⟩ := mem_filter.mp (ht z hxt)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hxa,by rw [e]; exact hxt⟩,e⟩
  refine ⟨D,hsub,p,?_,hp,?_⟩
  · intro x hx y hy hxy
    have e : l x = l y := (hp x hx).2.symm.trans ((congrArg l hxy).trans (hp y hy).2)
    unfold p at hxy
    rw [e] at hxy
    have hxt := (mem_filter.mp hx).2
    rw [e] at hxt
    exact hi _ hxt (mem_filter.mp hy).2 hxy
  · rw [fiberCard A l I hA,fiberCard D l I (fun x hx => hA x (hsub hx)),←sum_sub_distrib]
    refine sum_le_sum fun z _ => ?_
    rw [eq,hc,Nat.cast_min]
    rcases le_total ((fiber A l z).card : ℝ) ((fiber B l z).card : ℝ) with h | h
    · rw [min_eq_left h,sub_self]
      exact abs_nonneg _
    · rw [min_eq_right h]
      exact le_abs_self _

private lemma link (E : Finset α) (l r : α → ℕ) (L R : ℕ → Color d)
    (b : ℝ) (h : ∀ i j, dev E l r R i j ≤ b) (u v : Color d)
    (B : Finset α) (hB : B ⊆ part E l r L R v) :
    ∃ D ⊆ part E l r L R u, ∃ g : α → α, Set.InjOn g ↑D ∧
      (∀ x ∈ D, g x ∈ B ∧ l (g x) = l x) ∧
      ((part E l r L R u).card : ℝ) - D.card ≤ K d * (K d * b) +
        (((part E l r L R v).card : ℝ) - B.card) := by
  obtain ⟨T,hT,g,hi,hg,hc⟩ := grouped (part E l r L R u) (part E l r L R v) l
    (E.image l) (fun _ hx => mem_image_of_mem l (mem_filter.mp hx).1)
  let D := T.filter fun x => g x ∈ B
  have hD : D ⊆ T := filter_subset _ _
  have hcount : (T \ D).card ≤ (part E l r L R v \ B).card := by
    refine card_le_card_of_injOn g ?_ (hi.mono (show ↑(T \ D) ⊆ (T : Set α) from
      fun _ hx => (mem_sdiff.mp hx).1))
    intro x hx
    obtain ⟨hxt,hxd⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(hg x hxt).1,fun he => hxd (mem_filter.mpr ⟨hxt,he⟩)⟩
  refine ⟨D,Subset.trans hD hT,g,hi.mono (fun _ hx => hD hx),?_,?_⟩
  · intro x hx
    exact ⟨(mem_filter.mp hx).2,(hg x (hD hx)).2⟩
  · have hn : ((T \ D).card : ℝ) ≤ (part E l r L R v \ B).card := by exact_mod_cast hcount
    rw [card_sdiff_of_subset hD,card_sdiff_of_subset hB,
      Nat.cast_sub (card_le_card hD),Nat.cast_sub (card_le_card hB)] at hn
    linarith only [hn,hc.trans (partDiff E l r L R b h u v)]

/-- Three incidence matchings send a subset of one fixed colour class into that class.
The middle two edges have opposite patterns on every coordinate. -/
lemma connect (E : Finset α) (l r : α → ℕ) (L R : ℕ → Color d)
    (b : ℝ) (h : Reg E l r L R b) (u v : Color d) :
    ∃ D ⊆ part E l r L R u, ∃ a c p : α → α,
      Set.InjOn a ↑D ∧ Set.InjOn c ↑D ∧ Set.InjOn p ↑D ∧
      (∀ x ∈ D, a x ∈ part E l r L R v ∧ c x ∈ part E l r L R (opposite v) ∧
        p x ∈ part E l r L R u ∧ l (a x) = l x ∧ r (c x) = r (a x) ∧ l (p x) = l (c x)) ∧
      ((part E l r L R u).card : ℝ) - D.card ≤ 3 * (K d * (K d * b)) := by
  have hl : ∀ i j, dev E l r R i j ≤ b := fun i j => (h i j).1
  have hr : ∀ i j, dev E r l L i j ≤ b := fun i j => (h i j).2
  obtain ⟨Z,hZ,k,hki,hk,hkz⟩ := link E l r L R b hl (opposite v) u _ (Subset.refl _)
  obtain ⟨Y,hY,g,hgi,hg,hgy⟩ := link E r l R L b hr v (opposite v) Z
    (by rw [swapPart]; exact hZ)
  rw [swapPart] at hY
  rw [swapPart E r l R L v,swapPart E r l R L (opposite v)] at hgy
  obtain ⟨D,hD,a,hai,ha,had⟩ := link E l r L R b hl u v Y hY
  have hi : Set.InjOn (g ∘ a) ↑D := hgi.comp hai (fun x hx => (ha x hx).1)
  refine ⟨D,hD,a,g ∘ a,k ∘ g ∘ a,hai,hi,
    hki.comp hi (fun x hx => (hg _ (ha x hx).1).1),?_,?_⟩
  · intro x hx
    obtain ⟨hy,ey⟩ := ha x hx
    obtain ⟨hz,ez⟩ := hg _ hy
    obtain ⟨hu,eu⟩ := hk _ hz
    exact ⟨hY hy,hZ hz,hu,ey,ez,eu⟩
  · linarith only [hkz,hgy,had]

end EU6.DFlow
