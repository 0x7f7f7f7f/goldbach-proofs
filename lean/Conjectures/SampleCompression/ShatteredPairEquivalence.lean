import Mathlib

namespace SCShatteredPair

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

def score (L : Learner X) (A : Sample X) (w : Sample X → ℝ) (p : X × Bool) :=
  ∑ U ∈ A.powerset, if L U p.1 = p.2 then w U else 0

def Law (A : Sample X) (w : Sample X → ℝ) : Prop :=
  (∀ U ∈ A.powerset, 0 ≤ w U) ∧ (∑ U ∈ A.powerset, w U) = 1

def StarTest (G : Set (Row X)) (L : Learner X) (A D : Sample X)
    (w : Sample X → ℝ) (r : ℕ) : Prop :=
  ∀ W ⊆ D, Private G A W → r < W.card →
    ∃ p ∈ W, (3:ℝ)/4 ≤ score L A w p

def PrivateStarGoal : Prop :=
  ∃ a b : ℕ, ∀ (Y : Type), Finite Y → ∀ (G : Set (Row Y)) (d : ℕ),
    0 < d → VC Y G d →
    ∃ L : Learner Y, Consistent G L ∧
      ∀ D, Realized G D → ∃ A ⊆ D, A.card ≤ a*d ∧
        ∃ w, Law A w ∧ StarTest G L A D w (b*d)

end SCShatteredPair

namespace SCShatteredPair

open Finset
open scoped Classical

variable {X : Type} {H : Set (Row X)} {K F S : Sample X}
  {L : Learner X} {w : Sample X → ℝ} {r : ℕ}

def Unforced (G : Set (Row X)) (A : Sample X) (p : X × Bool) : Prop :=
  ∃ h ∈ G, Fits h A ∧ ¬ Hits h p

def ResidualTest (G : Set (Row X)) (M : Learner X) (A D : Sample X)
    (v : Sample X → ℝ) : Prop :=
  ∀ p ∈ D, Unforced G A p → (3:ℝ)/4 ≤ score M A v p

theorem zero_iff_residual :
    StarTest H L F S w 0 ↔ ResidualTest H L F S w := by
  constructor
  · rintro test p hp ⟨h,hh,fit,miss⟩
    have pr : Private H F {p} := by
      intro q hq
      obtain rfl := mem_singleton.mp hq
      exact ⟨h,hh,fit, fun z hz ne => (ne (mem_singleton.mp hz)).elim,miss⟩
    obtain ⟨q,hq,ok⟩ := test {p} (singleton_subset_iff.mpr hp) pr (by simp)
    rwa [mem_singleton.mp hq] at ok
  · intro ok W sub pr size
    obtain ⟨p,mem⟩ := card_pos.mp size
    obtain ⟨h,hh,fit,_,bad⟩ := pr p mem
    exact ⟨p,mem,ok p (sub mem) ⟨h,hh,fit,bad⟩⟩

noncomputable def padded (A : Sample X) (v : Sample X → ℝ) (U : Sample X) : ℝ :=
  if U ∈ A.powerset then v U else 0

theorem pad_law (sub : K ⊆ F) (law : Law K w) : Law F (padded K w) := by
  have ps : K.powerset ⊆ F.powerset := fun _ h =>
    mem_powerset.mpr ((mem_powerset.mp h).trans sub)
  constructor
  · intro U _
    unfold padded
    split
    · exact law.1 U (by assumption)
    · exact le_rfl
  · rw [← sum_subset ps (fun i _ hn => show padded K w i = 0 by simp [padded,hn])]
    exact (sum_congr rfl (fun i hi => ite_eq_left hi : ∀ i ∈ K.powerset, padded K w i = w i)).trans law.2

theorem pad_score (sub : K ⊆ F) (p : X × Bool) :
    score L F (padded K w) p = score L K w p := by
  have ps : K.powerset ⊆ F.powerset := fun _ h =>
    mem_powerset.mpr ((mem_powerset.mp h).trans sub)
  unfold score
  rw [← sum_subset ps (fun i _ hn => show (if L i p.1 = p.2 then padded K w i else 0) = 0 by
    simp [padded,hn])]
  exact sum_congr rfl (fun i hi => by simp [padded,hi])

theorem absorb (sub : K ⊆ S) (law : Law K w) (test : StarTest H L K S w r) :
    ∃ F ⊆ S, K ⊆ F ∧ F.card ≤ K.card + r ∧
      Law F (padded K w) ∧ ResidualTest H L F S (padded K w) := by
  let bad := S.filter fun p => score L K w p < (3:ℝ)/4
  obtain ⟨W,sw,pr,forces⟩ := extract H K bad
  have subW := sw.trans (filter_subset _ _)
  have small : W.card ≤ r := by
    by_contra! hr
    obtain ⟨p,hp,ok⟩ := test W subW pr hr
    exact ok.not_gt (mem_filter.mp (sw hp)).2
  refine ⟨K ∪ W,union_subset sub subW,subset_union_left,
    (card_union_le _ _).trans (Nat.add_le_add_left small _),pad_law subset_union_left law,?_⟩
  rintro p hp ⟨h,hh,fit,miss⟩
  rw [pad_score subset_union_left]
  exact le_of_not_gt fun low => miss (hit (forces h hh fit) (mem_filter.mpr ⟨hp,low⟩))

def ResidualGoal : Prop :=
  ∃ c : ℕ, ∀ (Y : Type), Finite Y → ∀ (G : Set (Row Y)) (d : ℕ),
    0 < d → VC Y G d → ∃ M : Learner Y, Consistent G M ∧
      ∀ D, Realized G D → ∃ F ⊆ D, F.card ≤ c*d ∧
        ∃ v, Law F v ∧ ResidualTest G M F D v

theorem w6_iff_residual : PrivateStarGoal ↔ ResidualGoal := by
  constructor
  · rintro ⟨a,b,main⟩
    refine ⟨a+b,?_⟩
    intro Y finite G d hd hvc
    obtain ⟨M,hm,all⟩ := main Y finite G d hd hvc
    refine ⟨M,hm,?_⟩
    intro D realD
    obtain ⟨A,sub,size,v,law,test⟩ := all D realD
    obtain ⟨F,sf,_,sz,pad,ok⟩ := absorb sub law test
    refine ⟨F,sf,?_,_,pad,ok⟩
    rw [add_mul]
    exact sz.trans (Nat.add_le_add_right size _)
  · rintro ⟨c,main⟩
    refine ⟨c,0,?_⟩
    intro Y finite G d hd hvc
    obtain ⟨M,hm,all⟩ := main Y finite G d hd hvc
    refine ⟨M,hm,?_⟩
    intro D realD
    obtain ⟨A,sub,size,v,law,test⟩ := all D realD
    exact ⟨A,sub,size,v,law,by rw [zero_mul]; exact zero_iff_residual.mpr test⟩

end SCShatteredPair

namespace SCShatteredPair

open Finset
open scoped Classical

variable {X : Type} {H : Set (Row X)} {K S : Sample X}
  {L : Learner X} {w : Sample X → ℝ}

def ShattersPair (G : Set (Row X)) (p q : X × Bool) : Prop :=
  (∃ h ∈ G, Hits h p ∧ Hits h q) ∧
  (∃ h ∈ G, ¬ Hits h p ∧ Hits h q) ∧
  (∃ h ∈ G, Hits h p ∧ ¬ Hits h q) ∧
  (∃ h ∈ G, ¬ Hits h p ∧ ¬ Hits h q)

def Edge (G : Set (Row X)) (A : Sample X) (p q : X × Bool) : Prop :=
  Unforced G A p ∧ Unforced G A q ∧ ShattersPair G p q

def PairBound (G : Set (Row X)) (M : Learner X) (A D : Sample X)
    (v : Sample X → ℝ) : Prop :=
  ∀ p ∈ D, ∀ q ∈ D, Edge G A p q → (3:ℝ)/2 ≤ score M A v p + score M A v q

def PairHit (G : Set (Row X)) (M : Learner X) (A D : Sample X)
    (v : Sample X → ℝ) : Prop :=
  ∀ p ∈ D, ∀ q ∈ D, Edge G A p q → (3:ℝ)/4 ≤ score M A v p ∨ (3:ℝ)/4 ≤ score M A v q

theorem bound_of_residual (h : ResidualTest H L K S w) : PairBound H L K S w := by
  rintro p hp q hq ⟨up,uq,_⟩
  linarith [h p hp up,h q hq uq]

theorem hit_of_bound (h : PairBound H L K S w) : PairHit H L K S w := by
  intro p hp q hq edge
  by_contra! bad
  linarith [h p hp q hq edge]

lemma at_most_one {W : Sample X} (hs : Realized H S) (sw : W ⊆ S)
    (pr : Private H K W) (test : PairHit H L K S w)
    (bad : ∀ p ∈ W, score L K w p < (3:ℝ)/4)
    {g : Row X} (hg : g ∈ H) :
    (W.filter fun p => ¬ Hits g p).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨mp,xp⟩ := mem_filter.mp hp
  obtain ⟨mq,xq⟩ := mem_filter.mp hq
  by_contra diff
  obtain ⟨f,hf,fit⟩ := hs
  obtain ⟨a,ha,ka,oa,fa⟩ := pr p mp
  obtain ⟨b,hb,kb,ob,fb⟩ := pr q mq
  have edge : Edge H K p q :=
    ⟨⟨a,ha,ka,fa⟩, ⟨b,hb,kb,fb⟩,
      ⟨f,hf,hit fit (sw mp),hit fit (sw mq)⟩,
      ⟨a,ha,fa,oa q mq (Ne.symm diff)⟩, ⟨b,hb,ob p mp diff,fb⟩, ⟨g,hg,xp,xq⟩⟩
  exact (test p (sw mp) q (sw mq) edge).elim
    (not_le_of_gt (bad p mp)) (not_le_of_gt (bad q mq))

lemma miss_mass (law : Law K w) (p : X × Bool) :
    (∑ U ∈ K.powerset, if ¬ Hits (L U) p then w U else 0) = 1 - score L K w p := by
  apply eq_sub_of_add_eq
  unfold score
  rw [← sum_add_distrib,← law.2]
  apply sum_congr rfl
  intro U _
  by_cases h : L U p.1 = p.2 <;> simp [Hits,h]

theorem pair_hit_to_three (hs : Realized H S) (sub : K ⊆ S)
    (cons : Consistent H L) (law : Law K w) (test : PairHit H L K S w) :
    StarTest H L K S w 3 := by
  intro W sw pr big
  by_contra! bad
  have low : (W.card : ℝ) * (1/4) < ∑ p ∈ W, (1 - score L K w p) := by
    have h := sum_lt_sum_of_nonempty (show W.Nonempty from card_pos.mp (by omega))
      (f := fun _ => (1:ℝ)/4) (g := fun p => 1 - score L K w p)
      (fun p hp => by linarith [bad p hp])
    simpa only [sum_const,nsmul_eq_mul] using h
  have high : (∑ p ∈ W, (1 - score L K w p)) ≤ 1 := by
    simp_rw [← miss_mass law]
    rw [sum_comm,← law.2]
    apply sum_le_sum
    intro U hu
    have hU : U ⊆ S := (mem_powerset.mp hu).trans sub
    have proper : L U ∈ H := by
      obtain ⟨f,hf,fit⟩ := hs
      exact (cons U ⟨f,hf,restrict fit hU⟩).1
    have h := at_most_one hs sw pr test bad proper
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_of_le_one_left (law.1 U hu) (by exact_mod_cast h)
  have four : (4:ℝ) ≤ W.card := by exact_mod_cast (show 4 ≤ W.card by omega)
  linarith

def PairGoal (test : {Y : Type} → Set (Row Y) → Learner Y → Sample Y → Sample Y →
    (Sample Y → ℝ) → Prop) : Prop :=
  ∃ c : ℕ, ∀ (Y : Type), Finite Y → ∀ (G : Set (Row Y)) (d : ℕ),
    0 < d → VC Y G d → ∃ M : Learner Y, Consistent G M ∧
      ∀ D, Realized G D → ∃ F ⊆ D, F.card ≤ c*d ∧
        ∃ v, Law F v ∧ test G M F D v

theorem w6_to_pairs (h : PrivateStarGoal) : PairGoal (@PairBound) := by
  obtain ⟨c,main⟩ := w6_iff_residual.mp h
  refine ⟨c,?_⟩
  intro Y finite G d hd hvc
  obtain ⟨M,hm,all⟩ := main Y finite G d hd hvc
  refine ⟨M,hm,?_⟩
  intro D realD
  obtain ⟨A,sub,size,v,law,test⟩ := all D realD
  exact ⟨A,sub,size,v,law,bound_of_residual test⟩

theorem pairs_to_hits (h : PairGoal (@PairBound)) : PairGoal (@PairHit) := by
  obtain ⟨c,main⟩ := h
  refine ⟨c,?_⟩
  intro Y finite G d hd hvc
  obtain ⟨M,hm,all⟩ := main Y finite G d hd hvc
  refine ⟨M,hm,?_⟩
  intro D realD
  obtain ⟨A,sub,size,v,law,test⟩ := all D realD
  exact ⟨A,sub,size,v,law,hit_of_bound test⟩

theorem hits_to_w6 (h : PairGoal (@PairHit)) : PrivateStarGoal := by
  obtain ⟨c,main⟩ := h
  refine ⟨c,3,?_⟩
  intro Y finite G d hd hvc
  obtain ⟨M,hm,all⟩ := main Y finite G d hd hvc
  refine ⟨M,hm,?_⟩
  intro D realD
  obtain ⟨A,sub,size,v,law,test⟩ := all D realD
  exact ⟨A,sub,size,v,law,fun W sw pr big =>
    pair_hit_to_three realD sub hm law test W sw pr (by omega)⟩

theorem w6_iff_pair_bound : PrivateStarGoal ↔ PairGoal (@PairBound) :=
  ⟨w6_to_pairs,fun h => hits_to_w6 (pairs_to_hits h)⟩

theorem w6_iff_pair_hit : PrivateStarGoal ↔ PairGoal (@PairHit) :=
  ⟨fun h => pairs_to_hits (w6_to_pairs h),hits_to_w6⟩

end SCShatteredPair

theorem Conjectures.SampleCompression.ShatteredPairEquivalence : (by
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
  let score {X : Type} (L : Finset (X × Bool) → X → Bool) (K : Finset (X × Bool))
      (w : Finset (X × Bool) → ℝ) (p : X × Bool) : ℝ :=
    ∑ U ∈ K.powerset, if L U p.1 = p.2 then w U else 0
  let unforced {X : Type} (G : Set (X → Bool)) (K : Finset (X × Bool)) (p : X × Bool) : Prop :=
    ∃ h ∈ G, fits h K ∧ h p.1 ≠ p.2
  let edge {X : Type} (G : Set (X → Bool)) (K : Finset (X × Bool)) (p q : X × Bool) : Prop :=
    unforced G K p ∧ unforced G K q ∧
    (∃ h ∈ G, h p.1 = p.2 ∧ h q.1 = q.2) ∧
    (∃ h ∈ G, h p.1 ≠ p.2 ∧ h q.1 = q.2) ∧
    (∃ h ∈ G, h p.1 = p.2 ∧ h q.1 ≠ q.2) ∧
    (∃ h ∈ G, h p.1 ≠ p.2 ∧ h q.1 ≠ q.2)
  let main : Prop := ∃ a b : ℕ, ∀ (X : Type), Finite X → ∀ (G : Set (X → Bool)) (d : ℕ),
    0 < d → vc X G d →
    ∃ L : Finset (X × Bool) → X → Bool, consistent G L ∧
      ∀ S, real X G S → ∃ K ⊆ S, K.card ≤ a*d ∧
        ∃ w : Finset (X × Bool) → ℝ,
          ((∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1) ∧
          ∀ W ⊆ S, star G K W → b*d < W.card →
            ∃ p ∈ W, (3:ℝ)/4 ≤ ∑ U ∈ K.powerset, if L U p.1 = p.2 then w U else 0
  let hitGoal : Prop := ∃ a : ℕ, ∀ (X : Type), Finite X → ∀ (G : Set (X → Bool)) (d : ℕ),
    0 < d → vc X G d →
    ∃ L : Finset (X × Bool) → X → Bool, consistent G L ∧
      ∀ S, real X G S → ∃ K ⊆ S, K.card ≤ a*d ∧
        ∃ w : Finset (X × Bool) → ℝ,
          ((∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1) ∧
          ∀ p ∈ S, ∀ q ∈ S, edge G K p q →
            (3:ℝ)/4 ≤ score L K w p ∨ (3:ℝ)/4 ≤ score L K w q
  let boundGoal : Prop := ∃ a : ℕ, ∀ (X : Type), Finite X → ∀ (G : Set (X → Bool)) (d : ℕ),
    0 < d → vc X G d →
    ∃ L : Finset (X × Bool) → X → Bool, consistent G L ∧
      ∀ S, real X G S → ∃ K ⊆ S, K.card ≤ a*d ∧
        ∃ w : Finset (X × Bool) → ℝ,
          ((∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1) ∧
          ∀ p ∈ S, ∀ q ∈ S, edge G K p q →
            (3:ℝ)/2 ≤ score L K w p + score L K w q
  exact (main ↔ hitGoal) ∧ (main ↔ boundGoal)) := by
  exact ⟨SCShatteredPair.w6_iff_pair_hit, SCShatteredPair.w6_iff_pair_bound⟩
