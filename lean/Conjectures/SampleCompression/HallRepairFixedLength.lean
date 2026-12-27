import Mathlib

/- L3b. Extend residual r-keys to size 2r+1 and use Hall to keep the old hits.
   Adapted from the local L3 split. Counting helpers are credited to zsyty,
   Goldbach sub_679f34c86488510e59fa83547b3fc229, LinearWeightedUpgrade. -/
private abbrev SCHallRepairFixedLength.Sm (X : Type) := Finset (X × Bool)
namespace SCHallRepairFixedLength
open Finset
open scoped Classical
noncomputable section
private abbrev Cl (X : Type) := Set (X → Bool)
private def works {X : Type} (f : X → Bool) (S : Sm X) :=
    ∀ x y, (x,y) ∈ S → f x = y
private def real {X : Type} (H : Cl X) (S : Sm X) := ∃ h ∈ H, works h S
end
end SCHallRepairFixedLength
namespace SCHallRepairFixedLength.Num
open Finset
open scoped Classical
noncomputable section
private lemma choose_lower {n k c : ℕ} (h : c*k ≤ n-k) :
    c^k ≤ n.choose k := by
  induction k with
  | zero => simp
  | succ i ih =>
    have h' : c*i ≤ n-i := by rw [Nat.mul_succ] at h; omega
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos i)
    rw [Nat.choose_succ_right_eq, pow_succ, mul_assoc]
    exact Nat.mul_le_mul (ih h') (h.trans (by omega))

end
end SCHallRepairFixedLength.Num
namespace SCHallRepairFixedLength
open Finset
open scoped Classical
noncomputable section
private lemma cap_count {Y : Type} [DecidableEq Y] (S T : Finset Y) (k l : ℕ)
    (ht : T ⊆ S) (htk : T.card ≤ k) (hkl : k ≤ l) (hls : l ≤ S.card) :
    (S.card - k).choose (l - k) ≤ ((S.powersetCard l).filter (T ⊆ ·)).card := by
  rw [card_filter_powersetCard_subset T S l ht (by omega)]
  calc
    _ = (S.card-k).choose (S.card-l) :=
      Nat.choose_symm_of_eq_add (by omega)
    _ ≤ (S.card-T.card).choose (S.card-l) := Nat.choose_le_choose _ (by omega)
    _ = _ := Nat.choose_symm_of_eq_add (by omega)

private lemma cap_overlap {Y : Type} [DecidableEq Y] (T0 V0 : Finset (Finset Y)) (l : ℕ)
    (hV : ∀ V ∈ V0, V.card = l) (W : Finset Y → ℕ) :
    (∑ T ∈ T0, ∑ V ∈ V0.filter (T ⊆ ·), W V) ≤ 2^l * ∑ V ∈ V0, W V := by
  simp_rw [sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun V hv => ?_
  rw [← sum_filter, sum_const, smul_eq_mul]
  apply Nat.mul_le_mul_right
  have hh : T0.filter (· ⊆ V) ⊆ V.powerset :=
    fun T ht => mem_powerset.mpr (mem_filter.mp ht).2
  exact (card_le_card hh).trans (by rw [card_powerset, hV V hv])

end
end SCHallRepairFixedLength
namespace SCHallRepairFixedLength
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {H : Cl X} {k r m : ℕ}
private def Hit (g : Sm X → X → Bool) (k : ℕ) (S : Sm X) :=
  ∃ T ⊆ S, T.card ≤ k ∧ works (g T) S

-- Decoders here know the length. A genuine compressor does not.
private def Fixed (H : Cl X) (k : ℕ) :=
  ∀ m : ℕ, ∃ g : Sm X → X → Bool, ∀ S, real H S → S.card = m → Hit g k S

private def shadow (F : Finset (Sm X)) (r : ℕ) := F.biUnion (fun S => S.powersetCard r)

-- The short-key table may miss samples. Only the size of each residual
-- subfamily relative to its r-shadow is constrained.
private def Sparse (H : Cl X) (r : ℕ) :=
  ∀ m : ℕ, 10*(r+1) ≤ m →
    ∃ g : Sm X → X → Bool, ∀ A : Finset (Sm X),
      (∀ S ∈ A, real H S ∧ S.card = m ∧ ¬ Hit g r S) →
      A.card ≤ 2^r * (shadow A r).card

-- Exponentially many misses per r-key are affordable after expanding to 2r+1.
omit [Fintype X] in
private theorem grow_shadow (A : Finset (Sm X)) (hm : 10*(r+1) ≤ m)
    (he : ∀ S ∈ A, S.card = m) :
    2^r * (shadow A r).card ≤ (shadow A (2*r+1)).card := by
  let t := 2*r+1
  have bound : 2^t * 2^r ≤ (m-r).choose (t-r) := by
    have hv : 8^(t-r) ≤ (m-r).choose (t-r) :=
      Num.choose_lower (by unfold t; omega)
    rw [← pow_add]
    rw [show (8:ℕ)=2^3 by decide, ← pow_mul] at hv
    exact le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by unfold t; omega)) hv
  have hv (V) (h : V ∈ shadow A t) : V.card = t := by
    obtain ⟨S,_,hs⟩ := mem_biUnion.mp h
    exact (mem_powersetCard.mp hs).2
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^t by positivity)
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_right _ bound).trans ?_
  have up := cap_overlap (shadow A r) (shadow A t) t hv (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at up
  refine le_trans ?_ up
  rw [show (m-r).choose (t-r) * (shadow A r).card =
      ∑ _ ∈ shadow A r, (m-r).choose (t-r) by simp [Nat.mul_comm]]
  refine sum_le_sum fun T ht => ?_
  obtain ⟨S,hs,hT⟩ := mem_biUnion.mp ht
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hT
  have low := cap_count S T r t sub sz.le (by unfold t; omega) (by rw [he S hs]; unfold t; omega)
  rw [he S hs] at low
  refine low.trans (card_le_card ?_)
  intro V hV
  obtain ⟨inS,tv⟩ := mem_filter.mp hV
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨S,hs,inS⟩,tv⟩

private theorem repair (h : Sparse H r) : Fixed H (10*(r+1)) := by
  intro m
  by_cases hm : 10*(r+1) ≤ m
  · obtain ⟨g,hg⟩ := h m hm
    let Miss := {S : Sm X // real H S ∧ S.card = m ∧ ¬ Hit g r S}
    let t := 2*r+1
    let lists := fun S : Miss => S.val.powersetCard t
    have hall : ∀ I : Finset Miss, I.card ≤ (I.biUnion lists).card := by
      intro I
      let A := I.image (fun z : Miss => z.val)
      have hA : ∀ S ∈ A, real H S ∧ S.card = m ∧ ¬ Hit g r S := by
        intro S hs
        obtain ⟨z,_,rfl⟩ := mem_image.mp hs
        exact z.property
      have eq : A.card = I.card := card_image_of_injective I Subtype.val_injective
      have hsh : shadow A t = I.biUnion lists := by
        ext T
        simp [shadow,A,lists]
      rw [← eq,← hsh]
      exact (hg A hA).trans (grow_shadow A hm (fun S hs => (hA S hs).2.1))
    obtain ⟨f,inj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' lists).mp hall
    have can : ∀ z : Miss, ∃ p : X → Bool, works p z.val := by
      intro z
      obtain ⟨p,_,w⟩ := z.property.1
      exact ⟨p,w⟩
    choose pred hp using can
    let j := Function.extend f pred g
    have use (z : Miss) : j (f z) = pred z := inj.extend_apply _ _ _
    have keep (T : Sm X) (ht : T.card ≤ r) : j T = g T := by
      have ne : ¬ ∃ z : Miss, f z = T := by
        rintro ⟨z,rfl⟩
        have len : (f z).card = t := (mem_powersetCard.mp (ok z)).2
        unfold t at len
        omega
      simp [j,ne]
    refine ⟨j,fun S hs he => ?_⟩
    by_cases good : Hit g r S
    · obtain ⟨T,sub,len,fit⟩ := good
      refine ⟨T,sub,by omega,?_⟩
      rwa [keep T len]
    · let z : Miss := ⟨S,hs,he,good⟩
      obtain ⟨sub,len⟩ := mem_powersetCard.mp (ok z)
      refine ⟨f z,sub,len.le.trans (by unfold t; omega),?_⟩
      rw [use z]
      exact hp z
  · have chooseP (S : Sm X) : ∃ p : X → Bool, real H S → works p S := by
      by_cases b : real H S
      · obtain ⟨p,_,w⟩ := b
        exact ⟨p,fun _ => w⟩
      · exact ⟨fun _ => false,fun y => (b y).elim⟩
    choose g hg using chooseP
    exact ⟨g,fun S hs he => ⟨S,Subset.refl _,by omega,hg S hs⟩⟩

end
end SCHallRepairFixedLength

theorem Conjectures.SampleCompression.HallRepairFixedLength : (by
  classical
  let Sm (X : Type) := Finset (X × Bool)
  let Cl (X : Type) := Set (X → Bool)
  let works {X : Type} (f : X → Bool) (S : Sm X) :=
      ∀ x y, (x,y) ∈ S → f x = y
  let real {X : Type} (H : Cl X) (S : Sm X) := ∃ h ∈ H, works h S
  let Hit {X : Type} (g : Sm X → X → Bool) (k : ℕ) (S : Sm X) :=
    ∃ T ⊆ S, T.card ≤ k ∧ works (g T) S
  let Fixed {X : Type} (H : Cl X) (k : ℕ) :=
    ∀ m : ℕ, ∃ g : Sm X → X → Bool, ∀ S, real H S → S.card = m → Hit g k S
  let shadow {X : Type} (F : Finset (Sm X)) (r : ℕ) := F.biUnion (fun S => S.powersetCard r)
  let Sparse {X : Type} (H : Cl X) (r : ℕ) :=
    ∀ m : ℕ, 10*(r+1) ≤ m →
      ∃ g : Sm X → X → Bool, ∀ A : Finset (Sm X),
        (∀ S ∈ A, real H S ∧ S.card = m ∧ ¬ Hit g r S) →
        A.card ≤ 2^r * (shadow A r).card
  exact ∀ (X : Type) [Fintype X] (H : Cl X) (r : ℕ), Sparse H r → Fixed H (10*(r+1))) := by
  dsimp only
  intro Y inst G budget h
  exact SCHallRepairFixedLength.repair (H := G) h
