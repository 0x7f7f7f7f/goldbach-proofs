import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.PairSpread
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.TriCost

/- Finite disjunction of directional tests, preserving the support lower bound. -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace NineCM.Beam
open Edge Fejer
variable {N M : ℕ} [NeZero N] {R A B D : ℝ}

structure Screen (M : ℕ) (R A B : ℝ) (f : Freq N → ℝ) : Prop where
  range : ∀ ξ, f ξ ∈ Set.Icc (0:ℝ) 1
  spread : Spread M R A B (fun ξ => (f ξ:ℂ))

lemma Screen.mono {f : Freq N → ℝ} (hf : Screen M R A B f)
    {X Y : ℝ} (hx : R ≤ X) (hy : B ≤ Y) : Screen M X A Y f :=
  ⟨hf.range,(hf.spread.enlarge hx le_rfl).mono hy⟩

lemma Screen.join {f g : Freq N → ℝ} {S : ℝ}
    (hf : Screen M R A B f) (hg : Screen M S A D g)
    (ha : 0 < A) (hR : 0 ≤ R) (hS : 0 ≤ S) (hB : 1 ≤ B) (hD : 1 ≤ D) :
    ∃ h, Screen M (R+2*S) A (B*(3*D)) h ∧ f ≤ h ∧ g ≤ h := by
  let h := fun ξ => f ξ + g ξ - f ξ * g ξ
  have hu (ξ) : f ξ ≤ h ξ ∧ g ξ ≤ h ξ ∧ h ξ ≤ 1 := by
    obtain ⟨a,b⟩ := hf.range ξ
    obtain ⟨c,d⟩ := hg.range ξ
    unfold h
    exact ⟨by nlinarith,by nlinarith,by nlinarith⟩
  refine ⟨h,⟨fun ξ => ⟨(hf.range ξ).1.trans (hu ξ).1,(hu ξ).2.2⟩,?_⟩,
    fun ξ => (hu ξ).1,fun ξ => (hu ξ).2.1⟩
  have hm := hf.spread.mul (hg.spread.tame ha) (by positivity)
  have h1 := hf.spread.enlarge (show R ≤ R+2*S by linarith) le_rfl
  have h2 := hg.spread.enlarge (show S ≤ R+2*S by linarith) le_rfl
  have hn := (h1.add h2).add (Cubic81.Fejer.Envelope.scale (-1) hm)
  have he : (fun ξ => (h ξ:ℂ)) = (fun ξ => (f ξ:ℂ))+(fun ξ => (g ξ:ℂ)) +
      (-1:ℂ) • ((fun ξ => (f ξ:ℂ)) * (fun ξ => (g ξ:ℂ))) := by
    funext ξ
    simp [h,sub_eq_add_neg]
  rw [he]
  exact hn.mono (by rw [metric_neg, show ‖(1:ℂ)‖ = 1 by simp]; nlinarith)

theorem screen_union {ι : Type} (s : Finset ι) {f : ι → Freq N → ℝ}
    (ha : 0 < A) (hR : 0 ≤ R) (hB : 1 ≤ B) (hf : ∀ i ∈ s, Screen M R A B (f i)) :
    ∃ h, Screen M (s.card*(2*R)) A ((3*B)^s.card) h ∧ ∀ i ∈ s, f i ≤ h := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0,⟨fun _ => ⟨le_rfl,zero_le_one⟩,?_⟩,by simp⟩
    simp only [Pi.zero_apply,Complex.ofReal_zero,card_empty,pow_zero]
    exact Cubic81.Fejer.Envelope.mono .zero zero_le_one
  | insert i s hi ih =>
    obtain ⟨g,hg,hh⟩ := ih (fun j hj => hf j (mem_insert_of_mem hj))
    obtain ⟨h,hk,h1,h2⟩ := hg.join (hf i (mem_insert_self ..)) ha (by positivity) hR
      (one_le_pow₀ (by linarith)) hB
    refine ⟨h,?_,?_⟩
    · rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,pow_succ]
      exact hk
    · intro j hj
      rcases mem_insert.mp hj with rfl|hm
      · exact h2
      exact (hh j hm).trans h1

def thresholds (d : ℝ) : Finset ℤ := Icc (-4) (⌈1/d⌉+1)

lemma threshold_pair {d a x y : ℝ} (hd : 0 < d) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (ha : 2*(a+3*d) ≤ x+y) :
    ∃ p ∈ thresholds d, (p:ℝ)*d+3*(d/2) ≤ x ∧ (2*a-(p:ℝ)*d)+3*(d/2) ≤ y := by
  let p := ⌊x/d⌋ - 2
  have hx' := (div_le_div_of_nonneg_right hx.2 hd.le)
  have hp : (p:ℝ) = (⌊x/d⌋:ℝ) - 2 := by simp [p]
  have hu := (le_div_iff₀ hd).mp (Int.floor_le (x/d))
  have hl := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (x/d))
  refine ⟨p,mem_Icc.mpr ⟨?_,?_⟩,by rw [hp];linarith,by rw [hp];linarith⟩
  · have hv := Int.floor_nonneg.mpr (div_nonneg hx.1 hd.le)
    omega
  have hv : ⌊x/d⌋ ≤ ⌈1/d⌉ := by
    exact_mod_cast (Int.floor_le (x/d)).trans (hx'.trans (Int.le_ceil (1/d)))
  omega

end NineCM.Beam
end
