import Conjectures.Goldbach.WindowDeletionTrichotomy.IntervalReserve

/-!
给每个区间多份请求，并允许各行同时删项。把检验全部删法改成检验原始区间子族。
-/

open Finset WindowDeletionTrichotomyIntervalReserve
noncomputable section
namespace WindowDeletionTrichotomyIntervalHall

variable {I : Type} [Fintype I] [DecidableEq I]
variable (W : I → Finset ℕ) (k loss : I → ℕ)

def serves (A : I → Finset ℕ) :=
  ∃ f : (Σ i, Fin (k i)) → ℕ, Function.Injective f ∧ ∀ p, f p ∈ A p.1

def robust := ∀ A, legal W loss univ A → serves k A

def cut (J : Finset I) :=
  ∃ T ⊆ J, (∑ i ∈ J, k i) + ∑ i ∈ T, loss i ≤ (T.biUnion W).card

omit [Fintype I] [DecidableEq I] in
theorem count (J : Finset I) :
    (J.sigma fun i => (univ : Finset (Fin (k i)))).card = ∑ i ∈ J, k i := by
  simp [card_sigma]

omit [DecidableEq I] in
theorem hall (A : I → Finset ℕ) :
    serves k A ↔ ∀ J : Finset I, (∑ i ∈ J, k i) ≤ (J.biUnion A).card := by
  classical
  constructor
  · rintro ⟨f,hf,ha⟩ J
    rw [← count,← card_image_of_injective _ hf]
    apply card_le_card
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨p.1,(mem_sigma.mp hp).1,ha _⟩
  · intro h
    apply (all_card_le_biUnion_card_iff_existsInjective'
      (fun p : Σ i, Fin (k i) => A p.1)).mp
    intro P
    let J := P.image Sigma.fst
    have hs : P ⊆ J.sigma fun i => (univ : Finset (Fin (k i))) :=
      fun p hp => mem_sigma.mpr ⟨mem_image_of_mem _ hp,mem_univ _⟩
    have ht := card_le_card hs
    rw [count] at ht
    refine (ht.trans (h J)).trans (card_le_card ?_)
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact mem_biUnion.mpr ⟨p,hp,hx⟩

variable {W k loss} {n : ℕ}

omit [DecidableEq I] in
theorem contained (hw : windows W univ n) {J : Finset I} :
    J.biUnion W ⊆ range n := by
  intro x hx
  obtain ⟨i,_,hx⟩ := mem_biUnion.mp hx
  obtain ⟨a,b,_,hb,he⟩ := hw i (mem_univ _)
  rw [he] at hx
  exact mem_range.mpr ((mem_Ico.mp hx).2.trans_le hb)

omit [DecidableEq I] in
theorem enough (hw : windows W univ n) (hc : ∀ J, cut W k loss J) :
    robust W k loss := by
  intro A ha
  apply (hall k A).mpr
  intro J
  obtain ⟨T,ht,hg⟩ := hc J
  have hu := pay (W := W) (loss := loss) ht n
  rw [inter_eq_left.mpr (contained hw)] at hu
  have hr : legal W loss J A := fun i _ => ha i (mem_univ _)
  have hl := (lower hr n).trans (card_le_card inter_subset_left)
  omega

theorem required (hw : windows W univ n) (hr : robust W k loss) (J : Finset I) :
    cut W k loss J := by
  have hw' : windows W J n := fun i _ => hw i (mem_univ _)
  obtain ⟨A,ha,he⟩ := attain hw' loss
  let B (i : I) := if i ∈ J then A i else W i
  have hb : legal W loss univ B := by
    intro i _
    by_cases hi : i ∈ J
    · simpa [B,hi] using ha i hi
    · simp [B,hi]
  have hh := (hall k B).mp (hr B hb) J
  have hs : J.biUnion B ⊆ J.biUnion A ∩ range n := by
    intro x hx
    have hn := contained (J := J) hw (biUnion_mono (fun i _ => (hb i (mem_univ _)).1) hx)
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,hi,by simpa [B,hi] using hx⟩,hn⟩
  have hg := (hh.trans (card_le_card hs)).trans_eq (he n le_rfl)
  obtain ⟨T,ht,hT⟩ := witness W loss J n
  rw [inter_eq_left.mpr (contained hw)] at hT
  exact ⟨T,ht,by omega⟩

theorem criterion (hw : windows W univ n) :
    robust W k loss ↔ ∀ J, cut W k loss J :=
  ⟨required hw,enough hw⟩

end WindowDeletionTrichotomyIntervalHall
