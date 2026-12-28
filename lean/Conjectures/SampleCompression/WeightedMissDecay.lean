import Mathlib
import Conjectures.SampleCompression.BoundedSizeRounding

/- L3a-2. Work on the entire layer, keeping the cost of every miss.
   The mixed_credit, cut_cost and length_ineq estimates are from
   fchvvjchvccj-cmyk's proof of 松间照's bounded-size rounding task,
   sub_59f24a2388a626615fd84ba69a03f1ce. -/
namespace SC21Decay
open Finset SCBounded
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {H : Set (X → Bool)} {k r m L : ℕ}

def level (H : Set (X → Bool)) (g : Table X) (r m : ℕ) : Finset (Sample X) :=
  (univ.filter fun T : Sample X => Realizes H T ∧ ¬ Hit g r T).filter fun T => T.card = m

def layer (H : Set (X → Bool)) (m : ℕ) : Finset (Sample X) :=
  univ.filter fun S => Realizes H S ∧ S.card = m

/-- For this m there exists one actual table. The integer U counting all
unhit realizable m-point samples satisfies U * 2^L ≤ the layer size. -/
theorem rate (hw : Weighted H k) (hkr : k ≤ r) (hrm : r ≤ m)
    (amp : 2^(r+1)*(L+1) ≤ (m-k).choose (r-k)) :
    ∃ g : Table X, (level H g r m).card * 2^L ≤ (layer H m).card := by
  let F := layer H m
  let N := m.choose r
  have ok (S : Sample X) (hs : S ∈ F) : Realizes H S ∧ S.card = m :=
    (mem_filter.mp hs).2
  obtain ⟨g,hg⟩ := mixed_credit F (fun _ => 1) hkr
    (fun S hs => hrm.trans_eq (ok S hs).2.symm) (hw F (fun S hs => (ok S hs).1))
  refine ⟨g,?_⟩
  let w := fun S => 1 * charge g r S
  have main : (∑ S ∈ F, (L+1)*w S) ≤ ∑ S ∈ F, countHits g r S * w S := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(r+1))
    refine le_trans ?_ hg
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro S hs
    rw [(ok S hs).2, ← mul_assoc]
    exact Nat.mul_le_mul_right _ amp
  have cost :
      (∑ S ∈ F, (L * (2^L * w S) + 2^L * w S)) ≤
      ∑ S ∈ F, (L * (2^L * w S) + 2^N) := by
    calc
      _ = 2^L * ∑ S ∈ F, (L+1)*w S := by
          rw [Finset.mul_sum]
          exact sum_congr rfl fun S _ => by ring
      _ ≤ 2^L * ∑ S ∈ F, countHits g r S * w S := Nat.mul_le_mul_left _ main
      _ ≤ _ := by
          rw [Finset.mul_sum]
          apply sum_le_sum
          intro S hs
          have hc : (S.powersetCard r).card = N := by
            rw [card_powersetCard,(ok S hs).2]
          rw [← hc]
          simpa only [w,one_mul,charge] using cut_cost (hits_le g r S) L
  rw [sum_add_distrib,sum_add_distrib] at cost
  have budget : (∑ S ∈ F, 2^L * w S) ≤ F.card * 2^N := by
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using Nat.le_of_add_le_add_left cost
  have subset : level H g r m ⊆ F := by
    intro S hs
    obtain ⟨hx,he⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.1,he⟩
  have missedCost (S : Sample X) (hs : S ∈ level H g r m) : 2^L * w S = 2^L * 2^N := by
    obtain ⟨hx,he⟩ := mem_filter.mp hs
    have miss := (mem_filter.mp hx).2.2
    have zero : countHits g r S = 0 := by
      apply sum_eq_zero
      intro T ht
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp ht
      exact ite_eq_right (fun hf => miss ⟨T,sub,sz.le,hf⟩)
    simp only [w,one_mul,charge,zero,N,Nat.sub_zero,card_powersetCard,he]
  have loss := (sum_le_sum_of_subset subset (f := fun S => 2^L * w S)).trans budget
  rw [sum_const_nat missedCost,← Nat.mul_assoc] at loss
  exact Nat.le_of_mul_le_mul_right loss (by positivity)

def exponent (k r m : ℕ) : ℕ :=
  (m-k).choose (r-k) / 2^(r+1) - 1

theorem admissible (budget : 3*k+7 ≤ 2*r) (hm : 10*(r+1) ≤ m) :
    3*m+1 ≤ exponent k r m ∧
    2^(r+1)*(exponent k r m+1) ≤ (m-k).choose (r-k) := by
  have low : 2^(r+1) * (3*m+1+1) ≤ (m-k).choose (r-k) := by
    simpa only [pow_zero,show (1:ℕ)+2=3 by decide] using
      length_ineq (k := k) (b := 0) (r := r) (by omega) hm
  have lo : 3*m+1+1 ≤ (m-k).choose (r-k) / 2^(r+1) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm]; exact low)
  unfold exponent
  constructor
  · omega
  · rw [Nat.sub_add_cancel (by omega),mul_comm]
    exact Nat.div_mul_le_self _ _

end
end SC21Decay

theorem Conjectures.SampleCompression.WeightedMissDecay : (by
  classical
  let Sm (X : Type) := Finset (X × Bool)
  let Cl (X : Type) := Set (X → Bool)
  let works {X : Type} (f : X → Bool) (S : Sm X) :=
      ∀ x y, (x,y) ∈ S → f x = y
  let real {X : Type} (H : Cl X) (S : Sm X) := ∃ h ∈ H, works h S
  let Test {X : Type} (F : Finset (Sm X)) (k : ℕ) (w : Sm X → ℕ) : Prop :=
      ∃ g : Sm X → X → Bool,
        (∑ S ∈ F, w S) ≤ ∑ S ∈ F, ∑ T ∈ S.powerset,
          if T.card ≤ k ∧ works (g T) S then w S else 0
  let Weighted {X : Type} (H : Cl X) (k : ℕ) :=
      ∀ F : Finset (Sm X), (∀ S ∈ F, real H S) → ∀ w : Sm X → ℕ, Test F k w
  let Hit {X : Type} (g : Sm X → X → Bool) (k : ℕ) (S : Sm X) :=
    ∃ T ⊆ S, T.card ≤ k ∧ works (g T) S
  let Miss {X : Type} [Fintype X] (H : Cl X) (g : Sm X → X → Bool) (r m : ℕ) :=
    ((Finset.univ.filter fun T : Sm X => real H T ∧ ¬ Hit g r T).filter fun T => T.card = m).card
  let N {X : Type} [Fintype X] (H : Cl X) (m : ℕ) :=
    (Finset.univ.filter fun T : Sm X => real H T ∧ T.card = m).card
  let E (k r m : ℕ) := (m-k).choose (r-k) / 2^(r+1) - 1
  exact ∀ (X : Type) [Fintype X] (H : Cl X) (k r m : ℕ), Weighted H k →
    (∀ L : ℕ, k ≤ r → r ≤ m → 2^(r+1)*(L+1) ≤ (m-k).choose (r-k) →
      ∃ g : Sm X → X → Bool, Miss H g r m * 2^L ≤ N H m) ∧
    (3*k+7 ≤ 2*r → 10*(r+1) ≤ m →
      3*m+1 ≤ E k r m ∧ ∃ g : Sm X → X → Bool, Miss H g r m * 2^(E k r m) ≤ N H m)) := by
  classical
  dsimp only
  intro X inst H k r m hw
  constructor
  · intro L hkr hrm amp
    obtain ⟨g,hg⟩ := SC21Decay.rate (H := H) (k := k) (r := r) (m := m) (L := L) hw hkr hrm amp
    refine ⟨g,?_⟩
    unfold SC21Decay.level SC21Decay.layer SCBounded.Hit SCBounded.Realizes SCBounded.Fits at hg
    convert hg using 1 <;> congr! 6
  · intro budget hm
    obtain ⟨lo,amp⟩ := SC21Decay.admissible (k := k) (r := r) (m := m) budget hm
    obtain ⟨g,hg⟩ := SC21Decay.rate (H := H) hw (by omega : k ≤ r) (by omega : r ≤ m) amp
    refine ⟨lo,g,?_⟩
    unfold SC21Decay.level SC21Decay.layer SC21Decay.exponent SCBounded.Hit SCBounded.Realizes SCBounded.Fits at hg
    convert hg using 1 <;> congr! 6
