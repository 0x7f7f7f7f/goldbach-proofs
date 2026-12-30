import Mathlib
import Conjectures.SampleCompression.UnprotectedProbeVotes.GemProbeGFEncode

namespace GemProbe

open Finset

variable {X I : Type}

def hit (L : Finset (X × Bool) → X → Bool) (D : I → Finset (X × Bool) → X → Bool)
    (A : Finset (X × Bool)) (x : I × Finset (X × Bool)) : Prop :=
  ∃ V ⊆ A, L V = D x.1 x.2

def correct (f : X → Bool) (p : X × Bool) : Bool := decide (f p.1 = p.2)

/-- Re-encode already reachable voters. Otherwise train on every point
of the current region that the old voter gets right. -/
theorem train [Fintype I] [Nonempty I] [LinearOrder (X × Bool)] [DecidableEq (X × Bool)]
    {k : ℕ} (hk : 1 ≤ k) (hI : Fintype.card I ≤ 2^(2*k))
    (H : Set (X → Bool)) (D : I → Finset (X × Bool) → X → Bool) :
    ∃ L : Finset (X × Bool) → X → Bool,
      (∀ U, (∃ f ∈ H, ∀ p ∈ U, f p.1 = p.2) → L U ∈ H ∧ ∀ p ∈ U, L U p.1 = p.2) ∧
      ∀ A, ∃ M : Finset (X × Bool) → I × Finset (X × Bool) → Finset (X × Bool),
        ∀ Y (x : I × Finset (X × Bool)), x.2 ⊆ Y → x.2.card ≤ k → D x.1 x.2 ∈ H →
          (∀ p ∈ x.2, D x.1 x.2 p.1 = p.2) →
          M Y x ⊆ A ∪ Y ∧
          (hit L D A x → L (M Y x) = D x.1 x.2) ∧
          (∀ p ∈ Y, correct (D x.1 x.2) p = true → correct (L (M Y x)) p = true) ∧
          ∀ Z, ¬hit L D A x →
            GV.Pairs.Many ((Y ∪ Z).filter (fun p => correct (D x.1 x.2) p = true))
              (correct (L (M Y x))) (High.big k) → hit L D (Y ∪ Z) x := by
  classical
  obtain ⟨L,hL,legal,read⟩ := encode hk hI H D
  refine ⟨L,hL,?_⟩
  intro A
  let V (Y : Finset (X × Bool)) (x : I × Finset (X × Bool)) :=
    Y.filter fun p => correct (D x.1 x.2) p = true
  let M (Y : Finset (X × Bool)) (x : I × Finset (X × Bool)) :=
    if h : hit L D A x then h.choose else V Y x
  refine ⟨M,?_⟩
  intro Y x hxy hkx hdx hx
  by_cases ha : hit L D A x
  · have hv : M Y x = ha.choose := dite_eq_left ha
    have hl : L (M Y x) = D x.1 x.2 := by rw [hv]; exact ha.choose_spec.2
    exact ⟨by rw [hv]; exact ha.choose_spec.1.trans subset_union_left, fun _ => hl,
      fun p _ => by rw [hl]; exact id, fun _ hn => (hn ha).elim⟩
  have hv : M Y x = V Y x := dite_eq_right ha
  have elt (B : Finset (X × Bool)) (hb : Y ⊆ B) : eligible H D k (V B x) x := by
    refine ⟨?_,hkx,hdx,?_⟩
    · exact fun p hp => mem_filter.mpr ⟨hb (hxy hp),decide_eq_true (hx p hp)⟩
    · exact fun p hp => of_decide_eq_true (mem_filter.mp hp).2
  obtain ⟨y,hy,he⟩ := legal _ ⟨x,elt Y (Subset.refl _)⟩
  rw [hv]
  refine ⟨(filter_subset _ _).trans subset_union_right,fun h => (ha h).elim,?_,?_⟩
  · intro p hp h
    rw [he]
    exact decide_eq_true (hy.2.2.2 p (mem_filter.mpr ⟨hp,h⟩))
  · intro Z _ h
    have hyz : V Y x ⊆ V (Y ∪ Z) x := filter_subset_filter _ subset_union_left
    rw [he] at h
    obtain ⟨U,hu,hU⟩ := read _ x y (elt _ subset_union_left) (hy.1.trans hyz) hy.2.1 h
    exact ⟨U,hu.trans (filter_subset _ _),hU⟩

end GemProbe
