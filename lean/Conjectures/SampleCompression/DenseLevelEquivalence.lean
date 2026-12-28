import Mathlib
import Conjectures.SampleCompression.HallRepairFixedLength
import Conjectures.SampleCompression.BoundedSizeRounding

/- The estimates on sparse levels below use the accepted L3a-2 proof,
   Goldbach sub_b94ba74ba9ed282aba7fdecb5b63d2c8, adapted to a private helper.
   https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/SampleCompression/WeightedMissDecay.lean
   Hall repair uses Conjectures.SampleCompression.HallRepairFixedLength. -/
/- L3a-2. Work on the entire layer, keeping the cost of every miss.
   The mixed_credit, cut_cost and length_ineq estimates are from
   fchvvjchvccj-cmyk's proof of 松间照's bounded-size rounding task,
   sub_59f24a2388a626615fd84ba69a03f1ce. -/
namespace SparseLevelEstimate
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
end SparseLevelEstimate

private theorem sparseLevelDecay : (by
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
    obtain ⟨g,hg⟩ := SparseLevelEstimate.rate (H := H) (k := k) (r := r) (m := m) (L := L) hw hkr hrm amp
    refine ⟨g,?_⟩
    unfold SparseLevelEstimate.level SparseLevelEstimate.layer SCBounded.Hit SCBounded.Realizes SCBounded.Fits at hg
    convert hg using 1 <;> congr! 6
  · intro budget hm
    obtain ⟨lo,amp⟩ := SparseLevelEstimate.admissible (k := k) (r := r) (m := m) budget hm
    obtain ⟨g,hg⟩ := SparseLevelEstimate.rate (H := H) hw (by omega : k ≤ r) (by omega : r ≤ m) amp
    refine ⟨lo,g,?_⟩
    unfold SparseLevelEstimate.level SparseLevelEstimate.layer SparseLevelEstimate.exponent SCBounded.Hit SCBounded.Realizes SCBounded.Fits at hg
    convert hg using 1 <;> congr! 6


private theorem sparseLevelShadow : (by
  classical
  let Sm (X : Type) := Finset (X × Bool)
  let Cl (X : Type) := Set (X → Bool)
  let works {X : Type} (f : X → Bool) (S : Sm X) :=
      ∀ x y, (x,y) ∈ S → f x = y
  let real {X : Type} (H : Cl X) (S : Sm X) := ∃ h ∈ H, works h S
  let Hit {X : Type} (g : Sm X → X → Bool) (k : ℕ) (S : Sm X) :=
    ∃ T ⊆ S, T.card ≤ k ∧ works (g T) S
  let Miss {X : Type} [Fintype X] (H : Cl X) (g : Sm X → X → Bool) (r m : ℕ) :=
    ((Finset.univ.filter fun T : Sm X => real H T ∧ ¬ Hit g r T).filter fun T => T.card = m).card
  let Local {X : Type} (H : Cl X) (g : Sm X → X → Bool) (r m : ℕ) :=
    ∀ A : Finset (Sm X),
      (∀ T ∈ A, real H T ∧ T.card = m ∧ ¬ Hit g r T) →
      A.card ≤ 2^r * (A.biUnion fun T => T.powersetCard r).card
  exact ∀ (X : Type) [Fintype X] (H : Cl X) (g : Sm X → X → Bool) (r m : ℕ),
    (Miss H g r m ≤ 2^r * m.choose r → Local H g r m) ∧
    (∀ b n M S U C : ℕ, Miss H g r m = U → b ≤ 2^r * m.choose r + 1 →
      0 < r → r < m → n = 2*m+1 → U < b → U < M → M ≤ S →
      C + U = S → 1000*U < S → Local H g r m ∧ C = S-U ∧ S < C+b)) := by
  classical
  intro Sm Cl works real Hit Miss Local X inst H g r m
  apply And.intro
  · intro hm A ha
    rcases A.eq_empty_or_nonempty with e | ⟨T,hT⟩
    · simp [e]
    refine le_trans ?_ (hm.trans (Nat.mul_le_mul_left _ ?_))
    · apply Finset.card_le_card
      intro Q hQ
      obtain ⟨hr,he,hn⟩ := ha Q hQ
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr,hn⟩,he⟩
    · rw [← (ha T hT).2.1, ← Finset.card_powersetCard]
      exact Finset.card_le_card (fun u hu => Finset.mem_biUnion.mpr ⟨T,hT,hu⟩)
  · intro b n M S U C he hb _ _ _ hu _ _ hc _
    refine ⟨?_, by omega, by omega⟩
    intro A ha
    rcases A.eq_empty_or_nonempty with e | ⟨T,hT⟩
    · simp [e]
    have haU : A.card ≤ U := by
      rw [← he]
      apply Finset.card_le_card
      intro Q hQ
      obtain ⟨hr,hq,hn⟩ := ha Q hQ
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr,hn⟩,hq⟩
    apply le_trans (show A.card ≤ 2^r * m.choose r by omega)
    apply Nat.mul_le_mul_left
    rw [← (ha T hT).2.1, ← Finset.card_powersetCard]
    exact Finset.card_le_card (fun u h => Finset.mem_biUnion.mpr ⟨T,hT,h⟩)

theorem Conjectures.SampleCompression.DenseLevelEquivalence : ((by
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
  let shadow {X : Type} (F : Finset (Sm X)) (r : ℕ) := F.biUnion (fun S => S.powersetCard r)
  let Sparse {X : Type} (H : Cl X) (r : ℕ) :=
    ∀ m : ℕ, 10*(r+1) ≤ m →
      ∃ g : Sm X → X → Bool, ∀ A : Finset (Sm X),
        (∀ S ∈ A, real H S ∧ S.card = m ∧ ¬ Hit g r S) →
        A.card ≤ 2^r * (shadow A r).card
  let VC {X : Type} (H : Cl X) (d : ℕ) :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let Rule := ∀ {X : Type}, Cl X → ℕ → Prop
  let Transfer (P Q : Rule) :=
    ∀ A : ℕ, ∃ B : ℕ, ∀ (X : Type) [Fintype X] (H : Cl X) (d : ℕ),
      0 < d → VC H d → (∃ k, k ≤ A*d ∧ P H k) → ∃ k, k ≤ B*d ∧ Q H k
  exact Transfer (@Weighted) (@Sparse)) ↔ (by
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
  let VC {X : Type} (H : Cl X) (d : ℕ) :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let b (m r : ℕ) := 2^r * m.choose r + 1
  exact ∀ A : ℕ, ∃ B : ℕ, ∀ (X : Type) [Fintype X] (H : Cl X) (d : ℕ),
    0 < d → VC H d → ∀ k : ℕ, k ≤ A*d → Weighted H k →
      ∃ r : ℕ, r ≤ B*d ∧ 3*k+7 ≤ 2*r ∧
        ∀ m : ℕ, 10*(r+1) ≤ m → b m r * 2^(E k r m) ≤ N H m →
          ∃ g : Sm X → X → Bool, Miss H g r m < b m r)) := by
  classical
  have hall := Conjectures.SampleCompression.HallRepairFixedLength
  have decay := sparseLevelDecay
  have shadow := sparseLevelShadow
  constructor
  · intro h
    dsimp only at h ⊢
    intro A
    obtain ⟨B,hB⟩ := h A
    refine ⟨10*(B+1)+3*A+7, ?_⟩
    intro X inst H d hd hv k hk hw
    obtain ⟨s,hs,ht⟩ := hB X H d hd hv ⟨k,hk,hw⟩
    let r := 10*(s+1)+3*k+7
    refine ⟨r, ?_, by unfold r; omega, ?_⟩
    · unfold r
      simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
      omega
    intro m hm _
    obtain ⟨g,hg⟩ := hall X H s ht m
    refine ⟨g, ?_⟩
    apply Nat.lt_succ_of_le
    apply le_trans (b := 0) _ (Nat.zero_le _)
    apply Nat.le_zero.mpr
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro T hT
    obtain ⟨hmem,htm⟩ := Finset.mem_filter.mp hT
    obtain ⟨_,hr,hn⟩ := Finset.mem_filter.mp hmem
    obtain ⟨U,hu,hsu,hfit⟩ := hg T hr htm
    exact hn ⟨U,hu,by unfold r; omega,hfit⟩
  · intro h
    dsimp only at h ⊢
    intro A
    obtain ⟨B,hB⟩ := h A
    refine ⟨B, ?_⟩
    rintro X inst H d hd hv ⟨k,hk,hw⟩
    obtain ⟨r,hr,hrk,hg⟩ := hB X H d hd hv k hk hw
    refine ⟨r,hr,?_⟩
    intro m hm
    specialize hg m hm
    by_cases ht : (2^r * m.choose r + 1) * 2^((m-k).choose (r-k) / 2^(r+1) - 1) ≤ (Finset.univ.filter fun T : Finset (X × Bool) => (∃ h ∈ H, ∀ x y, (x,y) ∈ T → h x = y) ∧ T.card = m).card
    · obtain ⟨g,he⟩ := hg ht
      exact ⟨g,(shadow X H g r m).1 (Nat.le_of_lt_succ he)⟩
    · obtain ⟨g,he⟩ := ((decay X H k r m hw).2 hrk hm).2
      refine ⟨g,(shadow X H g r m).1 ?_⟩
      exact Nat.le_of_lt_succ (lt_of_mul_lt_mul_right (he.trans_lt (lt_of_not_ge ht)) (Nat.zero_le _))
