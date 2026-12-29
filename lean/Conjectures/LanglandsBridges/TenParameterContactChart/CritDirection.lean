import Conjectures.LanglandsBridges.TenParameterContactChart.CritPoly

noncomputable section
open scoped Classical
open MvPolynomial
namespace TC.Crit

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

def dt (h w : I → S) (p : A R) : S :=
  ∑ j, w j * aeval h (pderiv j p)

def Vertical (w : I → S) := ∀ i : Fin 128, w (Sum.inl i) = 0

def Stationary (h : I → S) (H : A R) (z : S) :=
  ∀ j : Fin 57, z * aeval h (pderiv (Sum.inr j) H) = 0

variable (h w : I → S) (p q : A R)

theorem dt_C (c : R) : dt h w (C c) = 0 := by
  simp [dt]

theorem dt_X (i : I) : dt h w (X i : A R) = w i := by
  unfold dt
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  intro j _ hj
  rw [pderiv_X_of_ne (Ne.symm hj),map_zero,mul_zero]

theorem dt_add : dt h w (p + q) = dt h w p + dt h w q := by
  simp only [dt,map_add,mul_add,Finset.sum_add_distrib]

theorem dt_mul : dt h w (p*q) = dt h w p * aeval h q + aeval h p * dt h w q := by
  simp only [dt,pderiv_mul,map_add,map_mul,mul_add,Finset.sum_add_distrib,
    Finset.sum_mul,Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  · exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem dt_pow (n : ℕ) : dt h w (p^n) = n * aeval h p ^ (n-1) * dt h w p := by
  simp only [dt,pderiv_pow,map_mul,map_pow,map_natCast,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem dt_sum {J : Type} (s : Finset J) (f : J → A R) :
    dt h w (∑ j ∈ s, f j) = ∑ j ∈ s, dt h w (f j) := by
  simp only [dt,map_sum,Finset.mul_sum]
  exact Finset.sum_comm

theorem dt_bind (f : I → A R) :
    dt h w (bind₁ f p) = dt (fun i => aeval h (f i)) (fun i => dt h w (f i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [bind₁_C_right,dt_C,dt_C]
  | add p q hp hq => rw [map_add,dt_add,hp,hq,dt_add]
  | mul_X p i hp => rw [map_mul,bind₁_X_right,dt_mul,hp,aeval_bind₁,dt_mul,dt_X,aeval_X]

theorem stationary_iff (H : A R) (z : S) :
    Stationary h H z ↔ ∀ w : I → S, Vertical w → z * dt h w H = 0 := by
  constructor
  · intro he w hw
    rw [dt,Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro j _
    cases j with
    | inl i => rw [hw i,zero_mul,mul_zero]
    | inr j => rw [mul_left_comm,he j,mul_zero]
  intro he j
  have hx : Vertical (Pi.single (Sum.inr j) (1 : S)) := by
    intro i
    simp
  simpa [dt,Pi.single_apply,ite_mul] using he _ hx

theorem fixed_dt {wt : I → ℕ} {f : I → A R} (hf : weight wt f)
    (hw : Vertical w) (i : Fin 128) : dt h w (f (Sum.inl i)) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  cases j with
  | inl j => rw [hw j,zero_mul]
  | inr j =>
    have he : Sum.inr j ∉ (f (Sum.inl i)).vars := by
      intro hj
      obtain ⟨m,hm,hj⟩ := (mem_vars_iff_mem_support _).mp hj
      exact Finsupp.mem_support_iff.mp hj (hf.2 i m hm j)
    rw [pderiv_eq_zero_of_notMem_vars he,map_zero,mul_zero]

-- Pulling a direction back along the inverse change preserves the fixed
-- parameter subspace and realizes arbitrary velocities on the moving block.
theorem lift_vertical {wt : I → ℕ} {f g : I → A R} (hg : weight wt g)
    (hfg : ∀ i, bind₁ f (g i) = X i ∧ bind₁ g (f i) = X i) (t : I → S) (ht : Vertical t) :
    ∃ w : I → S, Vertical w ∧ ∀ i, dt h w (f i) = t i := by
  let k := fun i => aeval h (f i)
  let w := fun i => dt k t (g i)
  have he : (fun i => aeval k (g i)) = h := by
    funext i
    change aeval (fun j => aeval h (f j)) (g i) = h i
    rw [← aeval_bind₁,(hfg i).1,aeval_X]
  refine ⟨w,fixed_dt k t hg ht,fun i => ?_⟩
  have hv := dt_bind k t (f i) g
  rw [(hfg i).2,dt_X,he] at hv
  exact hv.symm

end TC.Crit
