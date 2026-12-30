import Mathlib
import Conjectures.SampleCompression.GeneralWeakVoteMerging.GemWeakGFTrain
import Conjectures.SampleCompression.GeneralWeakVoteMerging.GemWeakGFMix
import Conjectures.SampleCompression.GeneralWeakVoteMerging.GemWeakGFGMCoarse
import Conjectures.SampleCompression.GeneralWeakVoteMerging.GemWeakGFCalm
import Conjectures.SampleCompression.GeneralWeakVoteMerging.GemWeakGFGMCoverSaturate

open Finset

set_option maxHeartbeats 1600000 in
theorem Conjectures.SampleCompression.GeneralWeakVoteMerging : (by
  classical
  let fits {X : Type} (f : X → Bool) (S : Finset (X × Bool)) : Prop :=
    ∀ p ∈ S, f p.1 = p.2
  let real {X : Type} (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ f ∈ H, fits f S
  let proper {X : Type} (H : Set (X → Bool)) (D : Finset (X × Bool) → X → Bool) : Prop :=
    ∀ S, real H S → D S ∈ H ∧ fits (D S) S
  let votes {X : Type} (L : Finset (X × Bool) → X → Bool)
      (S : Finset (X × Bool)) (m : ℕ) : Prop :=
    ∃ K ⊆ S, K.card ≤ m ∧ ∃ v : Finset (X × Bool) → ℝ,
      (∀ U ∈ K.powerset, 0 ≤ v U) ∧ (∑ U ∈ K.powerset, v U) = 1 ∧
      ∀ p ∈ S, (3:ℝ)/4 ≤ ∑ U ∈ K.powerset,
        if decide (L U p.1 = p.2) = true then v U else 0
  exact ∃ B : ℕ, 1 ≤ B ∧ ∀ (X : Type) [Finite X] (I : Type) [Fintype I] [Nonempty I] (k : ℕ),
    1 ≤ k → Fintype.card I ≤ 2^(2*k) →
    ∀ (H : Set (X → Bool)) (D : I → Finset (X × Bool) → X → Bool),
      ∃ L : Finset (X × Bool) → X → Bool, proper H L ∧
        ∀ S C : Finset (X × Bool), real H S → C ⊆ S → C.card ≤ k →
          ∀ (F : Finset (I × Finset (X × Bool))) (w : I × Finset (X × Bool) → ℝ),
            (∀ x ∈ F, x.2 ⊆ C ∧ D x.1 x.2 ∈ H ∧ fits (D x.1 x.2) x.2) →
            (∀ x ∈ F, 0 ≤ w x) → (∑ x ∈ F, w x) = 1 →
            (∀ p ∈ S, (∑ x ∈ F, if D x.1 x.2 p.1 = p.2 then 0 else w x) ≤ 1/8) →
            votes L S (B*k)) := by
  classical
  refine ⟨18139496769, by decide, ?_⟩
  intro X _ I _ _ k hk hI H D
  let : Fintype (X × Bool) := Fintype.ofFinite _
  let e := Fintype.equivFin (X × Bool)
  let : LinearOrder (X × Bool) := LinearOrder.lift' e e.injective
  let : DecidableEq (X × Bool) := LinearOrder.toDecidableEq
  obtain ⟨L,hL,learn⟩ := GemWeak.train hk hI H D
  refine ⟨L,hL,?_⟩
  intro S C _ hC hc F w hf hw ht herr
  let m := GemWeak.High.big k
  let n := 64*m
  let cap := 256*(n+1)
  let b := k + 65*cap + 2*n
  have hm : 0 < m := by unfold m GemWeak.High.big GemWeak.High.len; omega
  let g (x : I × Finset (X × Bool)) := GemWeak.correct (D x.1 x.2)
  have he (p) (hp : p ∈ S) : (∑ x ∈ F, if g x p = true then 0 else w x) ≤ 1/8 := by
    simpa only [g, GemWeak.correct, decide_eq_true_eq] using herr p hp
  have hmono : ∀ V V' : Finset (X × Bool), V ⊆ V' → ∀ x, GemWeak.hit L D V x → GemWeak.hit L D V' x := by
    rintro V V' h x ⟨T,hT,ht'⟩
    exact ⟨T,hT.trans h,ht'⟩
  obtain ⟨A,hA,ha,hs⟩ := GemWeak.saturate S F w hw ht b (GemWeak.hit L D) hmono
  obtain ⟨W,hW⟩ := GemWeak.cover S F w g hw ht
  obtain ⟨M,hM⟩ := learn A
  let Y (U : Finset (X × Bool)) := C ∪ U ∪ U.biUnion W
  have ysub (U) (hu : U ⊆ S) : Y U ⊆ S :=
    union_subset (union_subset hC hu) (biUnion_subset.mpr fun q hq => (hW q (hu hq)).1)
  have ysize (U) (hu : U ⊆ S) (hcap : U.card ≤ cap) : (Y U).card ≤ k + 65*cap := by
    have h1 := card_union_le C U
    have h2 : (U.biUnion W).card ≤ U.card * 64 :=
      card_biUnion_le.trans ((sum_le_sum (g := fun _ => 64) fun q hq =>
        (hW q (hu hq)).2.1).trans (by simp))
    apply le_trans (card_union_le _ _)
    omega
  have incl (U) : U ⊆ Y U := subset_union_right.trans subset_union_left
  have inclW (U) (q) (hq : q ∈ U) : W q ⊆ Y U :=
    (show W q ⊆ U.biUnion W from fun _ hr => mem_biUnion.mpr ⟨q,hq,hr⟩).trans subset_union_right
  let d (U) (x) := GemWeak.correct (L (M (Y U) x))
  let E (U) (p) := ∑ x ∈ F, if d U x p = true then 0 else w x
  have hm' (U) (x) (hx : x ∈ F) :=
    hM (Y U) x ((hf x hx).1.trans (subset_union_left.trans subset_union_left))
      ((card_le_card (hf x hx).1).trans hc) (hf x hx).2.1 (hf x hx).2.2
  have hagree (U) (x) (hx : x ∈ F) (p) (hp : p ∈ U) : g x p = true → d U x p = true :=
    (hm' U x hx).2.2.1 p (incl U hp)
  have hl (U) (hu : U ⊆ S) (_ : U.card ≤ cap) : ∀ p ∈ U, E U p ≤ 1/8 :=
    GemWeak.agree S U F w g (d U) hw he hu (hagree U)
  have hle (U) (_ : U ⊆ S) (_ : U.card ≤ cap) (p) (_ : p ∈ S) : E U p ≤ 1 := by
    refine le_trans (sum_le_sum ?_) ht.le
    intro x hx
    split
    · exact hw x hx
    · exact le_rfl
  have hb (U) (hu : U ⊆ S) (hu' : U.card ≤ cap) :
      ¬ GV.Pairs.Many (U ∪ S.filter (fun p => 3/16 < E U p)) (fun p => decide (p ∈ U)) n := by
    refine GemWeak.calm S U (Y U) F w g (d U) W m hm A (GemWeak.hit L D) hw ht he hu
      (inclW U) (fun q hq => (hW q (hu hq)).2.2) ?_ ?_ (hagree U) ?_ ?_
    · intro x hx h
      exact congrArg GemWeak.correct ((hm' U x hx).2.1 h)
    · exact fun x hx q hq r hr => (hm' U x hx).2.2.1 r (inclW U q hq hr)
    · intro Z hz hcZ
      apply hs _ (union_subset (ysub U hu) hz)
      have hy := ysize U hu hu'
      exact (card_union_le _ _).trans (Nat.add_le_add hy hcZ)
    · exact fun Z _ x hx => (hm' U x hx).2.2.2 Z
  obtain ⟨K,hK,hkc,a,ha',hat,h⟩ := GV.Grid.coarse S E n hl hle hb
  let J := A ∪ Y K
  have hsub (U) (hu : U ∈ K.powerset) (x) (hx : x ∈ F) : M (Y U) x ⊆ K ∪ J := by
    have hs' : U ⊆ K := mem_powerset.mp hu
    have hsY : Y U ⊆ Y K :=
      union_subset_union (union_subset_union (Subset.refl _) hs')
        (biUnion_subset.mpr fun q hq _ hr => mem_biUnion.mpr ⟨q,hs' hq,hr⟩)
    exact (hm' U x hx).1.trans ((union_subset_union (Subset.refl A) hsY).trans subset_union_right)
  refine ⟨K ∪ J,union_subset hK (union_subset hA (ysub K hK)),?_,
    GemWeakVotes.liftMix L S K J F w a (fun U => M (Y U)) hw ht ha' hat hsub ?_⟩
  · rw [union_eq_right.mpr ((incl K).trans subset_union_right)]
    have hsize := ysize K hK hkc
    apply le_trans (card_union_le A (Y K))
    unfold b cap n m GemWeak.High.big GemWeak.High.len at ha
    unfold cap n m GemWeak.High.big GemWeak.High.len at hsize
    clear * - hk ha hsize
    omega
  · intro p hp
    simpa only [E, d, GemWeak.correct, decide_eq_true_eq] using h p hp
