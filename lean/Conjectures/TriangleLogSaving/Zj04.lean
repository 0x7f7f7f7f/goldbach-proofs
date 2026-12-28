import Conjectures.TriangleLogSaving.Zj04.Pick
import Conjectures.TriangleLogSaving.Zj04.Prime
import Conjectures.TriangleLogSaving.Zj04.Propagate
import Conjectures.TriangleLogSaving.Zj04.Trim
import Conjectures.TriangleLogSaving.Zj04.Rolle

theorem Conjectures.TriangleLogSaving.Zj04 : (∃ C : ℝ, 0 < C ∧ ∃ K₀ : ℕ, 100 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
let top := Finset.univ.filter (fun p : Fin (K+1) => p.val.Prime ∧ K < 2*p.val)
∀ P : Finset (Fin (K+1)), P ⊆ top → top.card ≤ 2*P.card →
  ∀ a b : Fin 4 → ℂ, (∀ i, ‖b i‖ ≤ 16) →
    let f := fun p : Fin (K+1) =>
      ∑ i : Fin 4, a i * Complex.exp (b i * (Real.log ((p.val:ℝ)/K) : ℂ))
    ∀ q ∈ top, (K:ℝ)*‖f q‖^2 ≤ C*Real.log K*(∑ p ∈ P, ‖f p‖^2)) := by
  obtain ⟨A,ha,hA⟩ := ZReg.propagate
  have hap : 0 < A := by linarith
  let r := 1/(4*A)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨η,hη,ηpick⟩ := ZReg.pick r hr
  obtain ⟨d,hd,hd',hu⟩ := ZReg.abundance η hη
  obtain ⟨k,hk⟩ := Filter.eventually_atTop.1 hu
  refine ⟨(4*A*(2/d)^3)^2*16,by positivity,max 100 k,le_max_left _ _,?_⟩
  intro K hK t P hP hsize a b hb f q hq
  have hk2 : 2 ≤ K := le_trans (by decide : 2 ≤ 100) ((le_max_left _ _).trans hK)
  have hl := Real.log_pos (show 1 < (K:ℝ) by exact_mod_cast hk2)
  obtain ⟨hlow,hcount⟩ := hk K ((le_max_right _ _).trans hK)
  have ht : 0 < ZReg.size K := div_pos (by positivity) hl
  have he : ZReg.size K/8 ≤ P.card := by
    have hcard : ((ZReg.top K).card:ℝ) ≤ 2*P.card := by exact_mod_cast hsize
    linarith
  obtain ⟨B,hB,hsq,S,hSP,hS,hsmall⟩ := ZReg.trim P _ ht he f
  have hs : S ⊆ ZReg.top K := hSP.trans hP
  obtain ⟨w,hw,hsep,hspan⟩ := ηpick K S _ d ht hd hS
    (fun p hp => ZReg.loc hk2 p (hs hp)) (hcount S hs)
  obtain ⟨M,hM,hmax,hctrl⟩ := hA a b hb
  have hf (p : Fin (K+1)) : ZReg.J a b 0 (ZReg.x p) = f p := by
    simp [ZReg.J, ZReg.x, f]
  have hbox (i) := ZReg.loc hk2 _ (hs (hw i))
  have hx := ZReg.sample d r hd hd' hr a b M B hM hB hmax (fun i => ZReg.x (w i))
    hbox hsep hspan (fun i => by rw [hf]; exact hsmall _ (hw i))
  have hc := hctrl _ (hbox 0) _ (by positivity) hx
  have hy := ZReg.compress A M r d B _ ha ht rfl hM hc
  have hv := hmax _ (ZReg.loc hk2 q hq) 0 (by decide)
  rw [hf] at hv
  have hm := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hv 2) ht.le).trans hy
  rw [hsq,ZReg.size,mul_div_assoc'] at hm
  linarith only [(div_le_iff₀ hl).mp hm]
