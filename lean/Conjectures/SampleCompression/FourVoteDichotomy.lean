import Mathlib

namespace SCFourVoteChoice
open Finset
open scoped Classical
abbrev Sample (X : Type) := Finset (X × Bool)
abbrev Row (X : Type) := X → Bool
abbrev Learner (X : Type) := Sample X → Row X

variable {X : Type} {H : Set (Row X)} {S K B : Sample X}

def Hits (h : Row X) (p : X × Bool) : Prop := h p.1 = p.2

def Fits (h : Row X) (D : Sample X) : Prop :=
  ∀ x b, (x,b) ∈ D → h x = b

def Private (G : Set (Row X)) (A D : Sample X) : Prop :=
  ∀ p ∈ D, ∃ h ∈ G, Fits h A ∧ (∀ q ∈ D, q ≠ p → Hits h q) ∧ ¬ Hits h p

def score (L : Learner X) (A : Sample X) (w : Sample X → ℝ) (p : X × Bool) :=
  ∑ U ∈ A.powerset, if L U p.1 = p.2 then w U else 0

def Law (A : Sample X) (w : Sample X → ℝ) : Prop :=
  (∀ U ∈ A.powerset, 0 ≤ w U) ∧ (∑ U ∈ A.powerset, w U) = 1

def StarTest (G : Set (Row X)) (L : Learner X) (A D : Sample X)
    (w : Sample X → ℝ) (r : ℕ) : Prop :=
  ∀ W ⊆ D, Private G A W → r < W.card →
    ∃ p ∈ W, (3:ℝ)/4 ≤ score L A w p

variable {X : Type} {H : Set (Row X)} {K S : Sample X}
  {L : Learner X} {w : Sample X → ℝ} {r : ℕ}

/-- One prediction can be trained on a proper subset of the protected key. -/
def SingleVote (G : Set (Row X)) (M : Learner X) (A D : Sample X) (k : ℕ) : Prop :=
  ∃ U ⊆ A, ∀ W ⊆ D, Private G A W → k < W.card → ∃ p ∈ W, Hits (M U) p

theorem single_vote_suffices (one : SingleVote H L K S r) :
    ∃ v, Law K v ∧ StarTest H L K S v r := by
  obtain ⟨U,sub,ok⟩ := one
  have mem := mem_powerset.mpr sub
  let v : Sample X → ℝ := fun V => if U = V then 1 else 0
  refine ⟨v,⟨?_,?_⟩,?_⟩
  · intro V _
    unfold v
    split <;> norm_num
  · simp [v,mem]
  · intro W sw pr hw
    obtain ⟨p,hp,good⟩ := ok W sw pr hw
    refine ⟨p,hp,?_⟩
    unfold score
    rw [sum_eq_single_of_mem U mem]
    · unfold Hits at good
      norm_num [v,good]
    · intro V _ ne
      simp [v,Ne.symm ne]

theorem heavy_hits {U : Sample X} {p : X × Bool}
    (law : Law K w) (hu : U ∈ K.powerset) (heavy : (1:ℝ)/4 < w U)
    (good : (3:ℝ)/4 ≤ score L K w p) : Hits (L U) p := by
  by_contra miss
  unfold Hits at miss
  have le : (∑ V ∈ K.powerset, if V = U then w U else 0) + score L K w p ≤
      ∑ V ∈ K.powerset, w V := by
    unfold score
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro V hV
    by_cases e : V = U
    · subst V
      simp [miss]
    · simp only [ite_eq_right e,zero_add]
      split
      · exact le_rfl
      · exact law.1 V hV
  simp only [sum_ite_eq',hu,ite_true,law.2] at le
  linarith

theorem heavy_collapse (law : Law K w) (test : StarTest H L K S w r)
    (heavy : ∃ U ∈ K.powerset, (1:ℝ)/4 < w U) : SingleVote H L K S r := by
  obtain ⟨U,hu,big⟩ := heavy
  refine ⟨U,mem_powerset.mp hu,?_⟩
  intro W sw pr hw
  obtain ⟨p,hp,good⟩ := test W sw pr hw
  exact ⟨p,hp,heavy_hits law hu big good⟩

theorem small_key_iff (size : K.card ≤ 2) :
    (∃ v, Law K v ∧ StarTest H L K S v r) ↔
    SingleVote H L K S r ∨
      (K.card = 2 ∧ StarTest H L K S (fun _ => (1:ℝ)/4) r) := by
  constructor
  · rintro ⟨v,law,test⟩
    by_cases big : ∃ U ∈ K.powerset, (1:ℝ)/4 < v U
    · exact .inl (heavy_collapse law test big)
    push Not at big
    have total : (∑ _U ∈ K.powerset, (1:ℝ)/4) ≤ 1 := by
      rw [sum_const,nsmul_eq_mul,card_powerset]
      interval_cases K.card <;> norm_num
    have same : ∀ U ∈ K.powerset, v U = (1:ℝ)/4 := by
      intro U hu
      by_contra ne
      have lt := Finset.sum_lt_sum big ⟨U,hu,lt_of_le_of_ne (big U hu) ne⟩
      exact (not_lt_of_ge total) (law.2 ▸ lt)
    right
    constructor
    · have eq : (∑ _U ∈ K.powerset, (1:ℝ)/4) = 1 := (sum_congr rfl same).symm.trans law.2
      rw [sum_const,nsmul_eq_mul,card_powerset] at eq
      interval_cases K.card <;> norm_num at *
    · intro W sw pr hw
      obtain ⟨p,hp,good⟩ := test W sw pr hw
      refine ⟨p,hp,good.trans (le_of_eq ?_)⟩
      unfold score
      exact sum_congr rfl (fun U hu => by rw [same U hu])
  · rintro (one|⟨two,v⟩)
    · exact single_vote_suffices one
    · exact ⟨_,⟨fun _ _ => by norm_num,by rw [sum_const,nsmul_eq_mul,card_powerset,two]; norm_num⟩,v⟩

end SCFourVoteChoice

theorem Conjectures.SampleCompression.FourVoteDichotomy : (by
  classical
  let fits {X : Type} (h : X → Bool) (S : Finset (X × Bool)) : Prop :=
    ∀ x b, (x,b) ∈ S → h x = b
  let star {X : Type} (H : Set (X → Bool)) (K W : Finset (X × Bool)) : Prop :=
    ∀ p ∈ W, ∃ h ∈ H, fits h K ∧ (∀ q ∈ W, q ≠ p → h q.1 = q.2) ∧ h p.1 ≠ p.2
  let law {X : Type} (K : Finset (X × Bool)) (w : Finset (X × Bool) → ℝ) : Prop :=
    (∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1
  let score {X : Type} (L : Finset (X × Bool) → X → Bool) (K : Finset (X × Bool))
      (w : Finset (X × Bool) → ℝ) (p : X × Bool) :=
    ∑ U ∈ K.powerset, if L U p.1 = p.2 then w U else 0
  let test {X : Type} (H : Set (X → Bool)) (L : Finset (X × Bool) → X → Bool)
      (K S : Finset (X × Bool)) (w : Finset (X × Bool) → ℝ) (r : ℕ) : Prop :=
    ∀ W ⊆ S, star H K W → r < W.card → ∃ p ∈ W, (3:ℝ)/4 ≤ score L K w p
  exact ∀ (X : Type) (H : Set (X → Bool)) (L : Finset (X × Bool) → X → Bool)
      (K S : Finset (X × Bool)) (r : ℕ), K.card ≤ 2 →
    ((∃ w, law K w ∧ test H L K S w r) ↔
      (∃ U ⊆ K, ∀ W ⊆ S, star H K W → r < W.card → ∃ p ∈ W, L U p.1 = p.2) ∨
        (K.card = 2 ∧ test H L K S (fun _ => (1:ℝ)/4) r))) := by
  exact fun _ _ _ _ _ _ h => SCFourVoteChoice.small_key_iff h
