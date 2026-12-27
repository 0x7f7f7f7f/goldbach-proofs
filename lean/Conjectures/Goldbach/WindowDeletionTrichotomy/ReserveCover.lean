import Conjectures.Goldbach.WindowDeletionTrichotomy.ReserveChain

/-!
逐行对抗删除。若使用一组位置后，余下的每个位置都可一一替换成用途更广的位置，
则未来仍能抵抗原有的删项。在单步的三个区段之间比较用途，无需区段内部有序。
-/

open Finset
noncomputable section
namespace WindowDeletionTrichotomyReserveCover

variable {V : Type} [DecidableEq V]

structure Row (V : Type) where
  menu : Finset V
  take : ℕ
  loss : ℕ

def win : List (Row V) → Finset V → Prop
  | [], _ => True
  | r :: rs, S => ∀ D : Finset V, D.card ≤ r.loss →
    ∃ X ∈ ((S ∩ r.menu) \ D).powersetCard r.take, win rs (S \ X)

def covers (rs : List (Row V)) (x y : V) :=
  ∀ r ∈ rs, x ∈ r.menu → y ∈ r.menu

variable {S T X Y : Finset V} {rs : List (Row V)} {r : Row V}

/-- 删除者看到实际历史再出手。将删除集拉回时，其大小只会减小。 -/
theorem move (f : V → V) (hin : Set.InjOn f ↑S) (ht : ∀ x ∈ S, f x ∈ T)
    (hs : ∀ x ∈ S, covers rs x (f x)) (h : win rs S) : win rs T := by
  induction rs generalizing S T with
  | nil => trivial
  | cons r rs ih =>
    intro D hd
    let B := S.filter fun x => f x ∈ D
    have hb : B.card ≤ D.card := by
      exact card_le_card_of_injOn f (fun _ hx => (mem_filter.mp hx).2)
        (hin.mono (show (B : Set V) ⊆ S from fun _ hx => (mem_filter.mp hx).1))
    obtain ⟨X,hx,hw⟩ := h B (hb.trans hd)
    obtain ⟨hx,hk⟩ := mem_powersetCard.mp hx
    have hx' : X ⊆ S := hx.trans (sdiff_subset.trans inter_subset_left)
    refine ⟨X.image f,mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
    · intro y hy
      obtain ⟨x,hx1,rfl⟩ := mem_image.mp hy
      obtain ⟨hx2,hx3⟩ := mem_sdiff.mp (hx hx1)
      obtain ⟨ha,hb'⟩ := mem_inter.mp hx2
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨ht x ha,hs x ha r (by simp) hb'⟩,
        fun hh => hx3 (mem_filter.mpr ⟨ha,hh⟩)⟩
    · rw [card_image_iff.mpr (hin.mono (show (X : Set V) ⊆ S from fun _ ha => hx' ha)),hk]
    · apply ih (hin.mono (show ((S \ X : Finset V) : Set V) ⊆ S from
        fun _ ha => (mem_sdiff.mp ha).1)) _ _ hw
      · intro x hxx
        obtain ⟨hx1,hx2⟩ := mem_sdiff.mp hxx
        refine mem_sdiff.mpr ⟨ht x hx1,?_⟩
        intro he
        obtain ⟨z,hz,he⟩ := mem_image.mp he
        exact hx2 (hin (hx' hz) hx1 he ▸ hz)
      · intro x hx1 u hu
        exact hs x (mem_sdiff.mp hx1).1 u (List.mem_cons_of_mem _ hu)

/-- 替换当前取走的一整组。新取走的位置在后续行中的用途更少。 -/
theorem exchange (hx : X ⊆ S) (hc : Y.card = X.card)
    (hs : ∀ y ∈ Y \ X, ∀ x ∈ X \ Y, covers rs y x)
    (h : win rs (S \ X)) : win rs (S \ Y) := by
  let e := equivOfCardEq (card_sdiff_comm hc)
  let f (v : V) : V := if hv : v ∈ Y \ X then e ⟨v,hv⟩ else v
  have he (v) (hv : v ∈ Y \ X) : f v = (e ⟨v,hv⟩).val := dite_eq_left hv
  have hn (v) (hv : v ∉ Y \ X) : f v = v := dite_eq_right hv
  apply move f _ _ _ h
  · intro x h1 y h2 hxy
    by_cases ha : x ∈ Y \ X <;> by_cases hb : y ∈ Y \ X
    · rw [he x ha,he y hb] at hxy
      exact congrArg Subtype.val (e.injective (Subtype.ext hxy))
    · rw [he x ha,hn y hb] at hxy
      exact ((mem_sdiff.mp h2).2 (hxy ▸ (mem_sdiff.mp (e ⟨x,ha⟩).property).1)).elim
    · rw [hn x ha,he y hb] at hxy
      exact ((mem_sdiff.mp h1).2 (hxy.symm ▸ (mem_sdiff.mp (e ⟨y,hb⟩).property).1)).elim
    · rwa [hn x ha,hn y hb] at hxy
  · intro x h1
    by_cases ha : x ∈ Y \ X
    · rw [he x ha]
      exact sdiff_subset_sdiff hx (Subset.refl Y) (e ⟨x,ha⟩).property
    · rw [hn x ha]
      obtain ⟨h1,h2⟩ := mem_sdiff.mp h1
      exact mem_sdiff.mpr ⟨h1,fun hy => ha (mem_sdiff.mpr ⟨hy,h2⟩)⟩
  · intro x _
    by_cases ha : x ∈ Y \ X
    · rw [he x ha]
      exact hs x ha _ (e ⟨x,ha⟩).property
    · rw [hn x ha]
      exact fun _ _ h' => h'

structure Split (r : Row V) (S L W : Finset V) : Prop where
  sub : L ∪ W ⊆ S ∩ r.menu
  separate : Disjoint L W
  low : L.card = r.loss
  middle : W.card = r.take

variable {L W : Finset V}

theorem branch (h : Split r S L W) (hl : ∀ x ∈ L, ∀ y ∈ W, covers rs x y)
    (hw : win rs (S \ W)) {D : Finset V}
    (hx : X ∈ ((L ∪ W) \ D).powersetCard r.take) : win rs (S \ X) := by
  apply exchange ((subset_union_right.trans h.sub).trans inter_subset_left)
    ((mem_powersetCard.mp hx).2.trans h.middle.symm) _ hw
  intro x h1 y h2
  obtain ⟨ha,hb⟩ := mem_sdiff.mp h1
  have hc := (mem_sdiff.mp ((mem_powersetCard.mp hx).1 ha)).1
  exact hl x ((mem_union.mp hc).resolve_right hb) y (mem_sdiff.mp h2).1

theorem protect (h : Split r S L W) (hl : ∀ x ∈ L, ∀ y ∈ W, covers rs x y)
    (hw : win rs (S \ W)) : win (r :: rs) S := by
  intro D hd
  have hc := le_card_sdiff D (L ∪ W)
  rw [card_union_of_disjoint h.separate,h.low,h.middle] at hc
  obtain ⟨X,hx,hk⟩ := WindowDeletionTrichotomyReserveCut.small (show r.take ≤ ((L ∪ W) \ D).card by omega)
  exact ⟨X,mem_powersetCard.mpr ⟨hx.trans (sdiff_subset_sdiff h.sub (Subset.refl D)),hk⟩,
    branch h hl hw (mem_powersetCard.mpr ⟨hx,hk⟩)⟩

theorem force (h : Split r S L W)
    (hr : ∀ y ∈ W, ∀ z ∈ (S ∩ r.menu) \ (L ∪ W), covers rs y z)
    (hw : win (r :: rs) S) : win rs (S \ W) := by
  obtain ⟨X,hx,h'⟩ := hw L h.low.le
  obtain ⟨hx,hk⟩ := mem_powersetCard.mp hx
  apply exchange (hx.trans (sdiff_subset.trans inter_subset_left)) (h.middle.trans hk.symm) _ h'
  intro y hy z hz
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hz
  obtain ⟨hc,hd⟩ := mem_sdiff.mp (hx ha)
  exact hr y (mem_sdiff.mp hy).1 z (mem_sdiff.mpr
    ⟨hc,fun hh => (mem_union.mp hh).elim hd hb⟩)

theorem test (h : Split r S L W) (hl : ∀ x ∈ L, ∀ y ∈ W, covers rs x y)
    (hr : ∀ y ∈ W, ∀ z ∈ (S ∩ r.menu) \ (L ∪ W), covers rs y z) :
    win (r :: rs) S ↔ win rs (S \ W) := ⟨force h hr,protect h hl⟩

theorem shortage (hk : 0 < r.take) (hw : win (r :: rs) S) :
    r.take + r.loss ≤ (S ∩ r.menu).card := by
  apply (WindowDeletionTrichotomyReserveChain.erase _ _ _ hk).mpr
  intro E he
  obtain ⟨X,hx,_⟩ := hw E he
  obtain ⟨hx,hk'⟩ := mem_powersetCard.mp hx
  exact hk' ▸ card_le_card hx

end WindowDeletionTrichotomyReserveCover
