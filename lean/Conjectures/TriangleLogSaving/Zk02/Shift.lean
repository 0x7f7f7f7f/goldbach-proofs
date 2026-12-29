import Conjectures.TriangleLogSaving.Zk02.Defect
import Conjectures.TriangleLogSaving.Zk02.Angular
import Conjectures.TriangleLogSaving.Zk02.Fold
import Conjectures.TriangleLogSaving.Zk02.Solve

noncomputable section
open MeasureTheory Filter ZE
open scoped Real Topology
namespace StableZ

private lemma point (n w v f g c q : ℝ) (hn : 0 < n)
    (hw : -(1/n^4) ≤ w) (hz : 0 ≤ c-v ∧ c-v ≤ 2 ∧ |f-q*g| ≤ 4*n^2*(c-v)) :
    |w*f - q*(w*g)| ≤ 4*n^2*(c*w-w*v+4/n^4) := by
  have he : |w| ≤ w + 2*(1/n^4) := abs_le.mpr ⟨by linarith, by
    have : 0 ≤ 1/n^4 := by positivity
    linarith⟩
  rw [show w*f-q*(w*g)=w*(f-q*g) by ring, abs_mul]
  refine (mul_le_mul he hz.2.2 (abs_nonneg _) ((abs_nonneg _).trans he)).trans ?_
  have hm := mul_le_mul_of_nonneg_left hz.2.1 (show 0 ≤ 2*(1/n^4) by positivity)
  rw [show (w+2*(1/n^4))*(4*n^2*(c-v)) = 4*n^2*(c*w-w*v+2*(1/n^4)*(c-v)) by ring]
  rw [show 4/n^4 = 2*(1/n^4)*2 by ring]
  exact mul_le_mul_of_nonneg_left (by gcongr) (by positivity)

private lemma estimate {L : ℕ} {w v f g : ℕ → ℝ} {c q B : ℝ}
    (hn : 6 ≤ (L:ℝ)) (hB : 1 ≤ B)
    (hw : ∀ j ∈ Finset.range L, -(1/(L:ℝ)^4) ≤ w j) (hm : avg L w = 1)
    (hd : c - avg L (fun j => w j * v j) ≤ 100*B/(L:ℝ)^3)
    (hz : ∀ j ∈ Finset.range L, 0 ≤ c-v j ∧ c-v j ≤ 2 ∧
            |f j-q*g j| ≤ 4*(L:ℝ)^2*(c-v j)) :
    |avg L (fun j => w j * f j) - q * avg L (fun j => w j * g j)| ≤ 500*B/(L:ℝ) := by
  have hn0 : 0 < (L:ℝ) := by linarith
  have hh := Finset.sum_le_sum (s := Finset.range L)
    (fun j hj => point _ _ _ _ _ _ _ hn0 (hw j hj) (hz j hj))
  have hw' : (∑ j ∈ Finset.range L, w j) = (L:ℝ) := by
    simpa using (div_eq_iff hn0.ne').mp hm
  unfold avg at hd ⊢
  rw [← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hn0, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans hh) hn0.le).trans
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hw', Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  generalize (∑ j ∈ Finset.range L, w j * v j) = y at *
  generalize (L:ℝ) = n at *
  field_simp at hd ⊢
  nlinarith [mul_le_mul_of_nonneg_right hd hn0.le,
    show 6 ≤ B*n by nlinarith]

theorem shift (L : ℕ) (hL : 6 ≤ L) (B : ℝ) (hB : 1 ≤ B) (u : ℕ → ℝ)
    (hu : ∀ k, |u k| ≤ 1) (hz : u (L-1) = 0)
    (hlo : 1 - 4*(π^2/8+B/(L:ℝ))/((L:ℝ)-1)^2 ≤ u 1)
    (hpoly : ∀ x, -(1/(L:ℝ)^4) ≤ poly L u x)
    (k : ℕ) (hk : 1 ≤ k) (hkl : k ≤ L-2) :
    |u k - G ((k:ℝ)/L)| ≤ 5000*B/Real.sqrt (L:ℝ) := by
  have hn : 6 ≤ (L:ℝ) := by exact_mod_cast hL
  have hn0 : 0 < (L:ℝ) := by linarith
  obtain ⟨ha,hd⟩ := defect L B (u 1) hn hB (hu 1) hlo
  have hk' : k < L := by omega
  have h1 : 1 < L := by omega
  have hkL : (k:ℝ) ≤ L := by exact_mod_cast hk'.le
  have kπ : (k:ℝ)*(π/L) = π*((k:ℝ)/L) := by ring
  refine solve L B ((k:ℝ)/L) (u k) (u (L-k)) (u 1) hn hB (by positivity)
    ((div_le_one hn0).mpr hkL) (hu k) (hu _) (hu 1) ha ?_ ?_
  · let w := fun j => poly L u (node L j + 0)
    obtain ⟨hm,hf⟩ := fold L hL u hz 0
    have hc : avg L (fun j => w j * Real.cos (node L j)) = u 1*Real.cos 0 := by
      simpa [w,hz] using (hf 1 le_rfl h1).1
    have hv := hd 0 (by simp)
    rw [← hc] at hv
    have hb := estimate (f := fun j => Real.cos (k*node L j)) (g := fun _ => 1)
      (q := Real.cos (k*(π/L))) hn hB (fun j _ => hpoly _) hm hv
      (fun j hj => ⟨(angular L hL j hj k).1.1, (angular L hL j hj k).1.2,
        by simpa using (angular L hL j hj k).2.1⟩)
    rw [(hf k hk hk').1] at hb
    simpa only [mul_one, hm, mul_zero, Real.cos_zero, kπ] using hb
  · let h := 1/((L:ℝ)*Real.sqrt L)
    have hh : h^2 ≤ 1/(L:ℝ)^3 := by
      unfold h
      rw [div_pow, mul_pow, Real.sq_sqrt hn0.le, one_pow, ← pow_succ]
    let w := fun j => poly L u (node L j + h)
    obtain ⟨hm,hf⟩ := fold L hL u hz h
    have hc : avg L (fun j => w j * Real.cos (node L j)) = u 1*Real.cos h := by
      simpa [w,hz] using (hf 1 le_rfl h1).1
    have hs : avg L (fun j => w j * Real.sin (node L j)) = -(u 1*Real.sin h) := by
      simpa [w,hz] using (hf 1 le_rfl h1).2
    have hv := hd h hh
    rw [← hc] at hv
    have hb := estimate (f := fun j => Real.sin (k*node L j)) (g := fun j => Real.sin (node L j))
      (q := Real.sin (k*(π/L)) / Real.sin (π/L)) hn hB (fun j _ => hpoly _) hm hv
      (fun j hj => ⟨(angular L hL j hj k).1.1, (angular L hL j hj k).1.2,
        (angular L hL j hj k).2.2⟩)
    have hs' := (hf k hk hk').2
    have e1 : (k:ℝ)*h = ((k:ℝ)/L)/Real.sqrt L := by unfold h; ring
    have e2 : ((L-k:ℕ):ℝ)*h = (1-(k:ℝ)/L)/Real.sqrt L := by
      rw [Nat.cast_sub hk'.le]
      unfold h
      field_simp
    rw [hs', hs, kπ, e1, e2, mul_neg, neg_sub_neg, abs_sub_comm] at hb
    exact hb

end StableZ
