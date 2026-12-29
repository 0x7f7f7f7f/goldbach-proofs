import Conjectures.TriangleLogSaving.Zn01.Binom

/- The cosine transform and moment conventions are from ZK03 by allezgavin. -/
noncomputable section
open MeasureTheory Filter ZE QuartZ Finset
open scoped Real Topology
namespace LogGrid

def Priced (g : ℝ → ℝ) (d : ℝ) := Integrable g ∧ |∫ x, g x| ≤ d

lemma Priced.add {f g : ℝ → ℝ} {c d : ℝ} (hf : Priced f c) (hg : Priced g d) :
    Priced (fun x => f x + g x) (c+d) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  rw [integral_add hf.1 hg.1]
  exact (abs_add_le _ _).trans (add_le_add hf.2 hg.2)

lemma Priced.sub {f g : ℝ → ℝ} {c d : ℝ} (hf : Priced f c) (hg : Priced g d) :
    Priced (fun x => f x - g x) (c+d) := by
  refine ⟨hf.1.sub hg.1, ?_⟩
  rw [integral_sub hf.1 hg.1]
  exact (abs_sub _ _).trans (add_le_add hf.2 hg.2)

lemma Priced.mul {f : ℝ → ℝ} {c : ℝ} (hf : Priced f c) (a : ℝ) :
    Priced (fun x => a * f x) (|a| * c) := by
  refine ⟨hf.1.const_mul a, ?_⟩
  rw [integral_const_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left hf.2 (abs_nonneg _)

def atom (f : ℝ → ℝ) (t : ℝ) (k n : ℕ) (x : ℝ) :=
  (A (t*x))^n * Real.cos ((k:ℝ)*(t*x)) * f x

private lemma atom_int {f : ℝ → ℝ} (hp : prob f) (t : ℝ) (k n : ℕ) :
    Integrable (atom f t k n) := by
  refine hp.2.1.bdd_mul (c:=1) (f:=fun x => (A (t*x))^n * Real.cos ((k:ℝ)*(t*x)))
    (by unfold A; fun_prop) (ae_of_all _ fun x => ?_)
  simp only [Real.norm_eq_abs,abs_mul,abs_pow]
  exact (mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) n) (Real.abs_cos_le_one _)).trans
    (pow_le_one₀ (abs_nonneg _) (by
    rw [abs_le]; unfold A; constructor <;> linarith [Real.neg_one_le_cos (t*x),Real.cos_le_one (t*x)]))

private lemma prices {L : ℕ} (hL : 100 ≤ L) :
    |Real.cos (angle L)-1| ≤ 8/(L:ℝ)^2 ∧ |gain L| ≤ 8/(L:ℝ)^2 := by
  have hl : (100:ℝ) ≤ L := by exact_mod_cast hL
  have hp : 0 < (L:ℝ) := by linarith
  have hc := Real.cos_le_one (angle L)
  have ha : 1-Real.cos (angle L) ≤ 8/(L:ℝ)^2 := by
    have hπ : π^2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
    have h := Real.one_sub_sq_div_two_le_cos (x:=angle L)
    unfold angle at *
    rw [div_pow] at h
    field_simp at h ⊢
    linarith
  have hl2 : 8/(L:ℝ)^2 ≤ 1 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have hA : 1/2 ≤ A (angle L) := by unfold A; linarith
  have hA' : 0 ≤ 1 - A (angle L) := by unfold A; linarith
  refine ⟨?_,?_⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr hc)]; linarith
  · have ht : 1 ≤ 2*A (angle L)*L := by nlinarith
    unfold gain
    rw [abs_of_nonneg (div_nonneg hA' (by linarith))]
    exact (div_le_self hA' ht).trans (by unfold A; linarith)

theorem charge {L n : ℕ} (hL : 100 ≤ L) (hn : 1 ≤ n)
    {f : ℝ → ℝ} (hf : prob f) (t D : ℝ) (hD : 0 ≤ D)
    (hh : ∀ i : ℕ, L-4 ≤ i → |cf f (i*t)| ≤ D)
    :
    Priced (fun x => term L n (t*x)*f x) ((64/(L:ℝ)^2 + 8/((n:ℝ)+1))*D) := by
  let k := n*L
  have hnk : n+L-1 ≤ k := by
    unfold k
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    apply Nat.sub_le_iff_le_add.mpr
    nlinarith
  have aux (j m : ℕ) (hj : k ≤ j+1) (hm : m ≤ n+1) : Priced (atom f t j m) D :=
    ⟨atom_int hf t j m,(binom f hf t j m (by omega) D hD (fun i hi => hh i (by omega))).1⟩
  have ht : Priced (fun x => (1-Real.cos (t*x)) * A (t*x)^n * Real.cos ((k:ℝ)*(t*x))*f x)
      (4/((n:ℝ)+1)*D) := by
    refine ⟨?_,(binom f hf t k n (by omega) D hD (fun i hi => hh i (by omega))).2⟩
    simp only [mul_assoc]
    refine (show Integrable (fun x => A (t*x)^n * (Real.cos ((k:ℝ)*(t*x))*f x)) by
      simpa only [atom,mul_assoc] using (show Integrable (fun x => atom f t k n x) from
        atom_int hf t k n)).bdd_mul (c:=2) (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [Real.neg_one_le_cos (t*x),Real.cos_le_one (t*x)]
  have hlin := ht.add ((aux k n (by omega) (by omega)).mul (Real.cos (angle L)-1))
  have hb (j : ℕ) (hj : k ≤ j+1) := (aux j n hj (by omega)).add (aux j (n+1) hj le_rfl)
  have hc := ((hb (k-1) (by omega)).sub (hb (k+1) (by omega))).mul (gain L/2)
  have h := (hlin.sub hc).mul (2*(-1)^n)
  have he : (fun x => term L n (t*x)*f x) =
      (fun x => 2*(-1:ℝ)^n * (((1-Real.cos (t*x)) * A (t*x)^n * Real.cos ((k:ℝ)*(t*x))*f x +
        (Real.cos (angle L)-1) * atom f t k n x) -
          gain L/2 * ((atom f t (k-1) n x + atom f t (k-1) (n+1) x) -
                       (atom f t (k+1) n x + atom f t (k+1) (n+1) x)))) := by
    funext x
    unfold term U V atom
    rw [neg_eq_neg_one_mul (A _), mul_pow, Nat.cast_sub (show 1 ≤ k by omega),
      Nat.cast_one,Nat.cast_add,Nat.cast_one, sub_mul (k:ℝ) 1, add_mul (k:ℝ) 1,one_mul, Real.cos_sub,Real.cos_add]
    simp only [pow_succ (A _) n]
    rw [show (n:ℝ)*(L*(t*x)) = (k:ℝ)*(t*x) by unfold k;push_cast; ring]
    ring
  rw [he]
  refine ⟨h.1,h.2.trans ?_⟩
  obtain ⟨ha,hb'⟩ := prices hL
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h1 := mul_le_mul_of_nonneg_right ha hD
  have h2 := mul_le_mul_of_nonneg_right hb' hD
  have h3 := div_nonneg hD (sq_nonneg (L:ℝ))
  simp only [div_eq_mul_inv] at h1 h2 h3 ⊢
  linarith only [h1,h2,h3]

end LogGrid
