import Conjectures.GaussianBeal.CubesFive.Sum
import Conjectures.GaussianBeal.CubesFive.Two
import Conjectures.GaussianBeal.CubesFive.Four

noncomputable section
namespace CubesFive
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Real SeventeenThreeHighMaster

abbrev J := Ix × Bool

def mark4 {K : Type*} [Field K] (i : K) (x : Ix → K) (j : J) :=
  let z := turn i j.1.1
  z * mark (if j.2 then x j.1 else z*x j.1)

lemma marks_map {K L : Type*} [Field K] [Field L] (σ : K →+* L)
    (i : K) (x : Ix → K) (j : J) :
    σ (mark4 i x j) = mark4 (σ i) (fun m => σ (x m)) j := by
  rcases j with ⟨⟨b,c⟩,e⟩
  cases b <;> cases e <;> simp [mark4,mark,turn]

namespace Data
variable (s : Data)
variable {p : Nat.Primes} {i w : PadicAlgCl p.val}

lemma finite2 (hr : s.r=5) (hi : i^2 = -1) (hw : Shape.hex.Root w) (b : Bool)
    (x : Ix → PadicAlgCl p.val)
    (hx : ∀ j, (x j)^2=s.A b hi w j / s.B b hi w j) :
    Q2.Earnings p (fun j => mark (x j)) (4*s.price2 b p) := by
  let F (j : Ix) := embG _ (turn_sq hi j.1)
  refine ⟨fun j => 0.08335*(s.whole (F j) - s.earn b hi w j) -
      0.13752*s.earn b hi w j - s.duty 0.241 0.1963 0.105 p,?_,?_⟩
  · intro j
    obtain ⟨h₁,h₂,h₃,h₄,hu,hv,ht,tot,pt⟩ :=
      s.places hr (turn_sq hi j.1) (spin_root hw j.2) b
    have hl := at_two h₁ h₂ h₃ h₄ (hx j) hu hv ht
    refine hl.mono ?_
    have he := s.duty_le 0.241 0.1963 0.105 _ (by norm_num) pt
    unfold F earn
    linarith only [he,tot]
  simp only [F,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,s.total hi hw,s.total_whole hi]
  rw [show (Fintype.card Ix : ℝ)=4 by norm_num [Ix]]
  unfold price2
  exact le_of_eq (by ring)

lemma finite4 (hr : s.r=5) (hi : i^2 = -1) (hw : Shape.hex.Root w) (b : Bool)
    (x : Ix → PadicAlgCl p.val)
    (hx : ∀ j, (x j)^4=s.A b hi w j / s.B b hi w j) :
    Q4.Earnings p (mark4 i x) (8*s.price4 b p) := by
  have pair (j : Ix) : ∃ f g, Q4.Net p (mark4 i x (j,true)) f ∧
      Q4.Net p (mark4 i x (j,false)) g ∧
      2*(0.02866*s.earn b hi w j - s.duty 0.579 0.1843 0.110 p) ≤ f+g := by
    obtain ⟨h₁,h₂,h₃,h₄,hu,hv,ht,_,pt⟩ :=
      s.places hr (turn_sq hi j.1) (spin_root hw j.2) b
    obtain ⟨f,g,hf,hg,le⟩ := at_four (turn_sq hi j.1) h₁ h₂ h₃ h₄ (hx j) hu hv ht
    refine ⟨f,g,hf,hg,?_⟩
    have he := s.duty_le 0.579 0.1843 0.110 _ (by norm_num) pt
    unfold earn
    linarith only [he,le]
  choose f g hf hg le using pair
  refine ⟨fun j => if j.2 then f j.1 else g j.1,?_,?_⟩
  · rintro ⟨j,t⟩
    cases t
    · exact hg j
    · exact hf j
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,↓reduceIte,Bool.false_eq_true]
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => le j)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,s.total hi hw] at hs
  rw [show (Fintype.card Ix : ℝ)=4 by norm_num [Ix]] at hs
  unfold price4
  rw [Finset.sum_add_distrib]
  linarith only [hs]

end Data
end CubesFive
