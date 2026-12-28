import Mathlib

namespace SCWitnessLaw

open Finset
open scoped Classical
abbrev Sample (X : Type) := Finset (X × Bool)
abbrev Row (X : Type) := X → Bool
abbrev Learner (X : Type) := Sample X → Row X

def VC (X : Type) (H : Set (Row X)) (d : ℕ) : Prop :=
  ∀ D : Finset X, (∀ f : Row X, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d

variable {X : Type} {H : Set (Row X)} {S K B : Sample X}

def Hits (h : Row X) (p : X × Bool) : Prop := h p.1 = p.2

def Fits (h : Row X) (D : Sample X) : Prop :=
  ∀ x b, (x,b) ∈ D → h x = b

def Realized (G : Set (Row X)) (D : Sample X) : Prop :=
  ∃ h ∈ G, Fits h D

def Consistent (G : Set (Row X)) (L : Learner X) : Prop :=
  ∀ U, Realized G U → L U ∈ G ∧ Fits (L U) U

def Private (G : Set (Row X)) (A D : Sample X) : Prop :=
  ∀ p ∈ D, ∃ h ∈ G, Fits h A ∧ (∀ q ∈ D, q ≠ p → Hits h q) ∧ ¬ Hits h p

def Forces (G : Set (Row X)) (A D : Sample X) : Prop :=
  ∀ h ∈ G, Fits h A → Fits h D

lemma restrict {h : Row X} (hs : Fits h S) (hu : K ⊆ S) : Fits h K :=
  fun x b hx => hs x b (hu hx)

lemma hit {h : Row X} {p : X × Bool} (hs : Fits h S) (hp : p ∈ S) : Hits h p :=
  hs _ _ hp

lemma join {h : Row X} (hs : Fits h S) (hk : Fits h K) : Fits h (S ∪ K) := by
  intro x b hb
  rcases mem_union.mp hb with h1 | h2
  · exact hs _ _ h1
  · exact hk _ _ h2

theorem extract (G : Set (Row X)) (A D : Sample X) :
    ∃ W ⊆ D, Private G A W ∧ Forces G (A ∪ W) D := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases ok : Private G A D
    · exact ⟨D, Subset.rfl, ok, fun _ _ h => restrict h subset_union_right⟩
    unfold Private at ok
    push Not at ok
    obtain ⟨p,hp,forced⟩ := ok
    obtain ⟨W,hw,pr,sub⟩ := ih (D.erase p) (erase_ssubset hp)
    refine ⟨W, hw.trans (erase_subset _ _), pr, ?_⟩
    intro h hg hfit x b hx
    have he := sub h hg hfit
    by_cases e : (x,b) = p
    · subst p
      exact forced h hg (restrict hfit subset_union_left)
        (fun q hq ne => hit he (mem_erase.mpr ⟨ne,hq⟩))
    · exact he x b (mem_erase.mpr ⟨e,hx⟩)

noncomputable def patch (G : Set (Row X)) (A : Sample X) (f : Row X) : Row X :=
  fun x => if hc : ∃ b : Bool, ∀ h ∈ G, Fits h A → h x = b then
    Classical.choose hc else f x

lemma patch_safe (hS : Realized H S) (hK : K ⊆ S) {p : X × Bool}
    (hp : p ∈ S) (g : Row X)
    (ok : Hits g p ∨ ∀ h ∈ H, Fits h K → Hits h p) :
    Hits (patch H K g) p := by
  obtain ⟨h,hh,fit⟩ := hS
  unfold Hits patch
  split
  · rename_i hc
    exact ((Classical.choose_spec hc) h hh (restrict fit hK)).symm.trans (hit fit hp)
  · rename_i hc
    exact ok.resolve_right (fun hf => hc ⟨p.2,hf⟩)

def score (L : Learner X) (A : Sample X) (w : Sample X → ℝ) (p : X × Bool) :=
  ∑ U ∈ A.powerset, if L U p.1 = p.2 then w U else 0

def Law (A : Sample X) (w : Sample X → ℝ) : Prop :=
  (∀ U ∈ A.powerset, 0 ≤ w U) ∧ (∑ U ∈ A.powerset, w U) = 1

def StarTest (G : Set (Row X)) (L : Learner X) (A D : Sample X)
    (w : Sample X → ℝ) (r : ℕ) : Prop :=
  ∀ W ⊆ D, Private G A W → r < W.card →
    ∃ p ∈ W, (3:ℝ)/4 ≤ score L A w p

def StarAverage (G : Set (Row X)) (L : Learner X) (A D : Sample X)
    (w : Sample X → ℝ) (r : ℕ) : Prop :=
  ∀ W ⊆ D, Private G A W → r < W.card →
    (W.card:ℝ)*(3/4) ≤ ∑ p ∈ W, score L A w p

theorem test_of_average {L : Learner X} {w : Sample X → ℝ} {r : ℕ}
    (avg : StarAverage H L K S w r) : StarTest H L K S w r := by
  intro W sub pr size
  by_contra! bad
  have h := Finset.sum_lt_sum_of_nonempty
    (show W.Nonempty from card_pos.mp (by omega)) bad
  simp only [sum_const, nsmul_eq_mul] at h
  exact (avg W sub pr size).not_gt h

theorem repair {L : Learner X} {w : Sample X → ℝ} {r : ℕ}
    (hS : Realized H S) (sub : K ⊆ S) (law : Law K w)
    (test : StarTest H L K S w r) :
    ∃ F ⊆ S, K ⊆ F ∧ F.card ≤ K.card + r ∧
      ∀ p ∈ S, (3:ℝ)/4 ≤ score (fun U => patch H F (L U)) K w p := by
  let bad := S.filter fun p => score L K w p < (3:ℝ)/4
  obtain ⟨W,hw,pr,force⟩ := extract H K bad
  have sw := hw.trans (filter_subset _ _)
  have small : W.card ≤ r := by
    by_contra! hr
    obtain ⟨p,hp,good⟩ := test W sw pr hr
    exact good.not_gt (mem_filter.mp (hw hp)).2
  have fs : K ∪ W ⊆ S := union_subset sub sw
  refine ⟨K ∪ W,fs,subset_union_left,
    (card_union_le _ _).trans (Nat.add_le_add_left small _),?_⟩
  intro p hp
  by_cases hb : p ∈ bad
  · have all (U : Sample X) : patch H (K ∪ W) (L U) p.1 = p.2 :=
      patch_safe hS fs hp (L U) (.inr (fun h hh fit => hit (force h hh fit) hb))
    simp only [score,all,ite_true,law.2]
    norm_num
  · have low : (3:ℝ)/4 ≤ score L K w p :=
      le_of_not_gt (fun ht => hb (mem_filter.mpr ⟨hp,ht⟩))
    apply low.trans
    apply Finset.sum_le_sum
    intro U hu
    by_cases eq : L U p.1 = p.2
    · have h : patch H (K ∪ W) (L U) p.1 = p.2 :=
        patch_safe hS fs hp (L U) (.inl eq)
      simp [eq,h]
    · rw [ite_eq_right eq]
      exact ite_nonneg (law.1 U hu) le_rfl

noncomputable def candidates (G : Set (Row X)) (L : Learner X) (F : Sample X) :=
  F.powerset.image (fun U => patch G F (L U))

theorem small_pool (G : Set (Row X)) (L : Learner X) (F : Sample X) :
    (candidates G L F).card ≤ 2^F.card := by
  unfold candidates
  exact card_image_le.trans (by rw [card_powerset])

theorem pool_from_law {L : Learner X} {F : Sample X} {w : Sample X → ℝ}
    (sub : K ⊆ F) (law : Law K w)
    (pointwise : ∀ p ∈ S, (3:ℝ)/4 ≤ score (fun U => patch H F (L U)) K w p)
    (T : Sample X) (hT : T ⊆ S) :
    ∃ g ∈ candidates H L F, 3*T.card ≤ 4*(T.filter (fun p => g p.1 = p.2)).card := by
  by_contra bad
  let g := fun U => patch H F (L U)
  let c := fun U => (T.filter (fun p => g U p.1 = p.2)).card
  have bound (U) (hU : U ∈ K.powerset) : 4*(c U:ℝ)+1 ≤ 3*T.card := by
    have hu : U ∈ F.powerset := mem_powerset.mpr ((mem_powerset.mp hU).trans sub)
    have hn : ¬ 3*T.card ≤ 4*c U :=
      fun h => bad ⟨g U, mem_image_of_mem g hu, h⟩
    have hnat : 4*c U+1 ≤ 3*T.card := by omega
    exact_mod_cast hnat
  have low : (T.card:ℝ)*(3/4) ≤ ∑ U ∈ K.powerset, (c U:ℝ)*w U := by
    calc
      _ = ∑ _p ∈ T, (3:ℝ)/4 := by simp
      _ ≤ ∑ p ∈ T, ∑ U ∈ K.powerset, if g U p.1 = p.2 then w U else 0 :=
        sum_le_sum (fun p hp => pointwise p (hT hp))
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro U _
        rw [← sum_filter, sum_const, nsmul_eq_mul]
  have up := sum_le_sum (s := K.powerset)
    (fun U hU => mul_le_mul_of_nonneg_right (bound U hU) (law.1 U hU))
  simp only [add_mul, one_mul, mul_assoc, sum_add_distrib, ← mul_sum, law.2, mul_one] at up
  linarith

def PrivateStarGoal : Prop :=
  ∃ a b : ℕ, ∀ (Y : Type), Finite Y → ∀ (G : Set (Row Y)) (d : ℕ),
    0 < d → VC Y G d →
    ∃ L : Learner Y, Consistent G L ∧
      ∀ D, Realized G D → ∃ A ⊆ D, A.card ≤ a*d ∧
        ∃ w, Law A w ∧ StarTest G L A D w (b*d)

def WeakPoolGoal : Prop := by
  classical
  let vc (X : Type) (H : Set (X → Bool)) (d : ℕ) : Prop :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  exact (∃ A : ℕ, ∀ (X : Type), Finite X → ∀ (H : Set (X → Bool)) (d : ℕ),
    0 < d → vc X H d →
    ∃ pool : Finset (X × Bool) → Finset (X → Bool),
      ∀ S, real X H S → ∃ K : Finset (X × Bool), K ⊆ S ∧ K.card ≤ A*d ∧
        (pool K).card ≤ 2^(A*d) ∧
        ∀ T : Finset (X × Bool), T ⊆ S → ∃ g ∈ pool K,
          3*T.card ≤ 4*(T.filter (fun p => g p.1 = p.2)).card)

theorem weak_pool_of_private_stars (goal : PrivateStarGoal) : WeakPoolGoal := by
  classical
  obtain ⟨a,b,assumeStar⟩ := goal
  unfold WeakPoolGoal
  dsimp only
  refine ⟨a+b,?_⟩
  intro Y fy G d hd hvc
  obtain ⟨L,_,localLaw⟩ := assumeStar Y fy G d hd hvc
  refine ⟨candidates G L,?_⟩
  intro D hD
  obtain ⟨A,sub,size,w,law,test⟩ := localLaw D hD
  obtain ⟨F,fs,af,small,pw⟩ := repair hD sub law test
  have bound : F.card ≤ (a+b)*d := by rw [Nat.add_mul]; omega
  exact ⟨F,fs,bound,(small_pool G L F).trans (Nat.pow_le_pow_right (by decide) bound),
    fun T hT => pool_from_law (L := L) af law pw T hT⟩

end SCWitnessLaw

theorem Conjectures.SampleCompression.PrivateStarsToWeakPool : (by
  classical
  let vc (X : Type) (H : Set (X → Bool)) (d : ℕ) : Prop :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  let fits {X : Type} (h : X → Bool) (S : Finset (X × Bool)) : Prop :=
    ∀ x b, (x,b) ∈ S → h x = b
  let star {X : Type} (G : Set (X → Bool)) (K W : Finset (X × Bool)) : Prop :=
    ∀ p ∈ W, ∃ h ∈ G, fits h K ∧ (∀ q ∈ W, q ≠ p → h q.1 = q.2) ∧ h p.1 ≠ p.2
  let consistent {X : Type} (G : Set (X → Bool)) (L : Finset (X × Bool) → X → Bool) : Prop :=
    ∀ U, real X G U → L U ∈ G ∧ fits (L U) U
  exact (∃ a b : ℕ, ∀ (X : Type), Finite X → ∀ (G : Set (X → Bool)) (d : ℕ),
    0 < d → vc X G d →
    ∃ L : Finset (X × Bool) → X → Bool, consistent G L ∧
      ∀ S, real X G S → ∃ K ⊆ S, K.card ≤ a*d ∧
        ∃ w : Finset (X × Bool) → ℝ,
          ((∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1) ∧
          ∀ W ⊆ S, star G K W → b*d < W.card →
            ∃ p ∈ W, (3:ℝ)/4 ≤ ∑ U ∈ K.powerset, if L U p.1 = p.2 then w U else 0) →
    (∃ A : ℕ, ∀ (X : Type), Finite X → ∀ (H : Set (X → Bool)) (d : ℕ),
    0 < d → vc X H d →
    ∃ pool : Finset (X × Bool) → Finset (X → Bool),
      ∀ S, real X H S → ∃ K : Finset (X × Bool), K ⊆ S ∧ K.card ≤ A*d ∧
        (pool K).card ≤ 2^(A*d) ∧
        ∀ T : Finset (X × Bool), T ⊆ S → ∃ g ∈ pool K,
          3*T.card ≤ 4*(T.filter (fun p => g p.1 = p.2)).card)) := by
  exact SCWitnessLaw.weak_pool_of_private_stars
