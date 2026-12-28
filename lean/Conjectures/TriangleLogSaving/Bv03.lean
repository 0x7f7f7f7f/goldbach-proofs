import Conjectures.TriangleLogSaving.Bv03.Centered
import Conjectures.TriangleLogSaving.Bv03.Raw
import Conjectures.TriangleLogSaving.Bv03.Finishing

theorem Conjectures.TriangleLogSaving.Bv03 : (open scoped Classical in
open MeasureTheory in
let a := fun n : ℕ => 2*Real.pi*((n:ℝ)+Real.sqrt 2 * (n:ℝ)^2)
∀ d : ℕ, ∀ hd : 0 < d, ∀ _G : Group (Fin d),
∀ k : ℝ → ℝ, (∀ j : ℕ, ContDiff ℝ j k) → HasCompactSupport k →
 (∀ t, 0 ≤ k t ∧ k (-t) = k t) →
 let θ := fun w : ℝ => ∫ t : ℝ, k t * Real.cos (w*t)
 (∀ w : ℝ, 0 < θ w) →
 ∃ C : ℝ, 0 < C ∧
 ∀ r : ℕ, ∀ l : Fin r → ℕ, ∀ χ : Fin r → Fin d → ℂ,
 Function.Injective χ →
 (∀ i, 0 < l i ∧
   (∃ ρ : Fin d →* Matrix (Fin (l i)) (Fin (l i)) ℂ, ∀ h, χ i h = (ρ h).trace) ∧
   (∑ h, ‖χ i h‖^2) = (d:ℝ)) →
 ∀ m : Fin r → ℝ → ℕ, (∀ i, (Function.support (m i)).Countable) →
 (∀ i, ∃ j, (∀ h, χ j h = star (χ i h)) ∧ ∀ u, m j (-u) = m i u) →
 (∀ i, (∀ h, χ i h = 1) → m i 0 = 0) →
 ∀ A : ℝ, 1 ≤ A →
 (∀ x : ℝ, ∀ U : Finset ℝ, (∀ u ∈ U, |u-x| ≤ 1) →
   (∑ i, ∑ u ∈ U, (l i:ℝ)*m i u) ≤ A*Real.log (2+|x|)) →
 ∀ v δ : ℝ, 0 < δ → δ ≤ 1 → (v ≠ 0 → δ ≤ |v|) →
 (∀ i u, 0 < m i u → u ≠ v → δ ≤ |u-v|) →
 ∀ B η : ℝ, 0 ≤ η → ∀ e : ℕ → ℂ, (∀ n, ‖e n‖ ≤ η) →
 ∀ M : ℕ, 1 ≤ M → ∀ π : Fin r,
 let T := 2 + |v|
 let h := fun n : ℕ => (⟨(n-1) % d, Nat.mod_lt _ hd⟩ : Fin d)
 let w := fun u : ℝ => θ u + (θ (u-v) + θ (u+v))/2
 let avg := fun f : ℕ → ℂ => (∑ n ∈ Finset.Icc 1 (d*M), f n)/((d:ℂ)*M)
 let term := fun (n : ℕ) (i : Fin r) (u : ℝ) =>
   (m i u:ℂ) * (w u:ℂ)^2 * Complex.exp (Complex.I * (u*a n:ℝ)) * star (χ i (h n))
 let Y := fun n => (B:ℂ) + (∑ i, ∑' u : ℝ, term n i u) + e n
 (∀ i n, Summable (term n i)) ∧
 ‖avg (fun n => (Y n - avg Y) * Complex.exp (-Complex.I * (v*a n:ℝ)) * χ π (h n)) /
    (w v : ℂ)^2 - (m π v : ℂ)‖ ≤
   C * (η + A*Real.log T*((T/M)^((1:ℝ)/4) + 1/((M:ℝ)*Real.sqrt δ)))) := by
  intro a d hd G k hk hs _ θ hθ
  obtain ⟨K,hK,hKern⟩ := BG3.raw hd
  obtain ⟨L,hL,hweight⟩ := BG3.weight_sum k hk hs
  obtain ⟨C,hC,hend⟩ := BG3.resolve_bound k hθ d hd (((1 + d:ℝ)*K)*L) (by positivity)
  refine ⟨C,hC,?_⟩
  intro r l χ hi hc m _ _ hm A hA hmass v δ hδ _ hv hsep B η hη e he M hM π T h w avg term Y
  have hR := BG3.rate_pos hM v hδ
  have hKR := mul_pos hK hR
  obtain ⟨hp,ha⟩ := hKern l χ hi hc hM π v δ hδ hv
  let g := BG3.probe hd χ π v
  let F := fun i u n => (BG3.coeff m k v i u : ℂ) * BG3.atom hd χ i u n
  let Z := fun n => ∑ i, ∑' u, F i u n
  have hpoint := BG3.centered hd l χ hc hM π k m hm v δ _ hKR.le hsep hp ha
  obtain ⟨hsum,herr⟩ := BG3.synthesis (M := M) (d := d) π v
    (BG3.coeff m k v π v : ℂ) F g (BG3.weight m k v) (BG3.weight_nn m k v)
    (L * (A * Real.log (BG3.T v))) ((1 + d:ℝ)*(K*BG3.rate M v δ))
    (by positivity) (hweight l m A (fun i => (hc i).1) hA hmass v)
    (BG3.atom_weight hd l χ hc m k v) hpoint
  have ht (n i) : term n i = fun u => F i u n := by
    funext u
    dsimp only [term,F,BG3.atom,BG3.coeff,BG3.osc,BG3.cls,BG3.win,a,h,w,θ,BG3.a,BG3.theta]
    push_cast
    ring
  refine ⟨fun i n => by rw [ht]; exact hsum i n, ?_⟩
  have hY : Y = fun n => (B:ℂ) + Z n + e n := by
    funext n
    dsimp only [Y,Z]
    simp only [ht]
  have heq : avg (fun n => (Y n - avg Y) * Complex.exp (-Complex.I * (v*a n:ℝ)) *
      χ π (h n)) = BG3.corr d M Y g := by
    rw [← BG3.corr_form]
    change BG3.avg d M _ = _
    congr 1
    funext n
    dsimp only [g, BG3.probe, BG3.osc, BG3.cls, BG3.a, a, h, avg, BG3.avg]
    rw [neg_mul v, Complex.ofReal_neg, mul_neg, neg_mul Complex.I, mul_assoc]
  rw [heq, hY, BG3.corr_add, BG3.corr_add, BG3.corr_const hd hM, zero_add]
  apply hend η A v _ hη hA hR (m π v)
  have he' := BG3.corr_le hd hM e g hη he (BG3.probe_le hd hc π v)
  have hec : (BG3.coeff m k v π v : ℂ) = (m π v : ℂ) * (BG3.win k v v : ℂ)^2 := by
    simp [BG3.coeff]
  rw [← hec, add_sub_right_comm]
  refine (norm_add_le _ _).trans (add_le_add (herr.trans ?_) he')
  exact le_of_eq (by ring)
