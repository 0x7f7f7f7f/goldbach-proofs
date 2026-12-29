import Conjectures.LanglandsBridges.TenParameterContactChart.CritDiff

noncomputable section
open scoped Classical
open MvPolynomial
namespace TC.Crit

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

theorem slope_iff (M : Mat S) (V : N → S) (dx dy z : S) (h2 : IsUnit (2 : S))
    (hM : IsUnit M.det) :
    (∀ W cx cy, z * slope M V dx dy W cx cy = 0) ↔
      (∀ j, z * V j = 0) ∧ z * dx = 0 ∧ z * dy = 0 := by
  constructor
  · intro hz
    have hmv : M.mulVec (z • V) = 0 := by
      rw [Matrix.mulVec_smul]
      funext i
      change z * M.mulVec V i = 0
      have hi : z * (2 * M.mulVec V i) = 0 := by
        simpa [slope,Pi.single_apply,ite_mul] using hz (Pi.single i 1) 0 0
      apply h2.mul_left_cancel
      rw [mul_zero,mul_left_comm,hi]
    have he : z • V = 0 := by
      rw [← Matrix.one_mulVec (z • V),← M.nonsing_inv_mul hM,← Matrix.mulVec_mulVec,
        hmv,Matrix.mulVec_zero]
    exact ⟨fun j => congrFun he j,by simpa [slope] using hz 0 1 0,
      by simpa [slope] using hz 0 0 1⟩
  rintro ⟨hu,hx,hy⟩ W cx cy
  have hmv : z • M.mulVec V = 0 := by
    rw [← Matrix.mulVec_smul,show z • V = 0 from funext hu,Matrix.mulVec_zero]
  have hz (i : N) : z * (W i * M.mulVec V i) = 0 := by
    rw [mul_left_comm,show z * M.mulVec V i = 0 from congrFun hmv i,mul_zero]
  rw [slope,mul_add,mul_left_comm z 2,Finset.mul_sum,mul_add z,mul_left_comm z cx,
    mul_left_comm z cy,hx,hy]
  simp only [hz,Finset.sum_const_zero,mul_zero,zero_add]

abbrev Perm := (Fin 2 ⊕ Fin 55) ≃ Fin 57

def first (f : I → A R) (σ : Perm) := f (Sum.inr (σ (Sum.inl 0)))
def second (f : I → A R) (σ : Perm) := f (Sum.inr (σ (Sum.inl 1)))
def tail (f : I → A R) (σ : Perm) (j : N) := f (Sum.inr (σ (Sum.inr j)))
def pars (f : I → A R) (c : Fin 10 → Fin 128) (j : Fin 10) := f (Sum.inl (c j))

theorem lift_coords (h : I → S) {wt : I → ℕ} {f g : I → A R} (hg : weight wt g)
    (hfg : ∀ i, bind₁ f (g i) = X i ∧ bind₁ g (f i) = X i) (σ : Perm)
    (W : N → S) (cx cy : S) :
    ∃ w : I → S, Vertical w ∧ (∀ j, dt h w (tail f σ j) = W j) ∧
      dt h w (first f σ) = cx ∧ dt h w (second f σ) = cy := by
  let t : I → S := Sum.elim (fun _ => 0) (fun j => Sum.elim ![cx,cy] W (σ.symm j))
  obtain ⟨w,hw,he⟩ := lift_vertical h hg hfg t (fun _ => rfl)
  refine ⟨w,hw,?_⟩
  simp [tail,first,second,he,t]

end TC.Crit
