import Conjectures.Goldbach.TwoListRestrictedSums.OddTotal

/-!
把范德蒙德幂的单个系数转为受限总和的基数下界。
总和上的附加约束可含任意低次项。
-/

open Finset MvPolynomial TwoListRestrictedSumsWeightedSelection TwoListRestrictedSumsSeparatedRanks TwoListRestrictedSumsVandermondeStaircase TwoListRestrictedSumsGridPowers
noncomputable section
namespace TwoListRestrictedSumsPackingTotals

variable {n d t m r q : ℕ} {F : Type} [Field F]

/-- 取满足约束的所有选择，按总和去重。 -/
def sums (S : Fin n → Finset F) (A : (Fin n → F) → Prop) : Finset F := by
  classical
  exact (univ.filter fun x : ∀ i, S i => A (fun i => (x i:F))).image fun x => ∑ i, (x i:F)

theorem mem_sums (S : Fin n → Finset F) (A : (Fin n → F) → Prop) (s : F) :
    s ∈ sums S A ↔ ∃ x : Fin n → F, (∀ i, x i ∈ S i) ∧ A x ∧ ∑ i, x i = s := by
  classical
  simp only [sums,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨x,hx,hs⟩
    exact ⟨fun i => (x i:F),fun i => (x i).property,hx,hs⟩
  · rintro ⟨x,hx,h,hs⟩
    exact ⟨fun i => ⟨x i,hx i⟩,h,hs⟩

theorem many {S : Fin n → Finset F} {A : (Fin n → F) → Prop}
    (h : ∀ B : Finset F, B.card ≤ t →
      ∃ x : Fin n → F, (∀ i, x i ∈ S i) ∧ A x ∧ ∑ i, x i ∉ B) :
    t < (sums S A).card := by
  by_contra! hn
  obtain ⟨x,hx,ha,hs⟩ := h _ hn
  exact hs ((mem_sums _ _ _).mpr ⟨x,hx,ha,rfl⟩)

def block (f : MvPolynomial (Fin n) F) (B : Finset F) (t : ℕ) :=
  (∏ b ∈ B, (f-C b)) * f^(t-B.card)

theorem block_top {f : MvPolynomial (Fin n) F} (h : Principal (ones n) 1 f f)
    {B : Finset F} (hb : B.card ≤ t) : Principal (ones n) t (block f B t) (f^t) := by
  have g := factors (range (t-B.card)) (fun _ => f) (fun _ => f) 1 (fun _ _ => h)
  rw [prod_const,card_range,mul_one] at g
  have a := (linear B f h id).mul g
  rw [← pow_add,← Nat.cast_add,Nat.add_sub_of_le hb] at a
  exact a

theorem outside {f : MvPolynomial (Fin n) F} {B : Finset F} {x : Fin n → F}
    (h : eval x (block f B t) ≠ 0) : eval x f ∉ B := by
  rw [block,map_mul,map_prod] at h
  intro hb
  have hn := prod_ne_zero_iff.mp (left_ne_zero_of_mul h) (eval x f) hb
  rw [map_sub,eval_C,sub_self] at hn
  contradiction

/-- 获得表长、总次数与最高层系数的完整证书。 -/
structure Fits (S : Fin n → Finset F) (d t : ℕ) (D : Fin n →₀ ℕ) : Prop where
  width : ∀ i, D i < (S i).card
  degree : mass D = (↑(pairs n*d:ℕ) : ℤ) + ↑t
  coeff : (delta F n ^ d * total F n ^ t).coeff D ≠ 0

theorem even {S : Fin n → Finset F} (hf : TwoListRestrictedSumsEvenTotal.Good F n m r q) (hq : q ≤ n)
    (hs : ∀ i, TwoListRestrictedSumsSeparatedRanks.width m r q i < (S i).card) :
    Fits S (2*m) (n*r+q) (TwoListRestrictedSumsEvenTotal.target n m r q) :=
  ⟨fun i => by rw [TwoListRestrictedSumsEvenTotal.at_row]; exact hs i,
    TwoListRestrictedSumsEvenTotal.weight hq,TwoListRestrictedSumsEvenTotal.coefficient hf hq⟩

theorem odd {S : Fin n → Finset F} (hf : TwoListRestrictedSumsEvenTotal.Good F n (m+1) r q) (hq : q ≤ n)
    (hs : ∀ i, TwoListRestrictedSumsOddTotal.width m r q i < (S i).card) :
    Fits S (2*m+1) (n*r+q) (TwoListRestrictedSumsOddTotal.target n m r q) :=
  ⟨fun i => by rw [TwoListRestrictedSumsOddTotal.at_row]; exact hs i,
    TwoListRestrictedSumsOddTotal.weight hq,TwoListRestrictedSumsOddTotal.coefficient hf hq⟩

variable {D : Fin n →₀ ℕ} {S : Fin n → Finset F} {P R : MvPolynomial (Fin n) F}

theorem Fits.select (h : Fits S d t D)
    (hp : Principal (ones n) (↑(pairs n*d:ℕ)) P (delta F n ^ d))
    (hr : Principal (ones n) t R (total F n ^ t)) :
    ∃ x : Fin n → F, (∀ i, x i ∈ S i) ∧ eval x P ≠ 0 ∧ eval x R ≠ 0 := by
  have hg := hp.mul hr
  rw [← h.degree] at hg
  have hc := (hg.same D rfl).symm ▸ h.coeff
  obtain ⟨x,hx,he⟩ := weighted (ones n) (fun _ => one_pos) _ D hc hg.left S h.width
  rw [map_mul,mul_ne_zero_iff] at he
  exact ⟨x,hx,he⟩

theorem Fits.card (h : Fits S d t D)
    (hp : Principal (ones n) (↑(pairs n*d:ℕ)) P (delta F n ^ d))
    {A : (Fin n → F) → Prop} (ha : ∀ x, eval x P ≠ 0 → A x) :
    t < (sums S A).card := by
  apply many
  intro B hb
  obtain ⟨x,hx,he,hr⟩ := h.select hp (block_top (total_top F n) hb)
  exact ⟨x,hx,ha x he,by simpa only [total,map_sum,eval_X] using outside hr⟩

end TwoListRestrictedSumsPackingTotals
