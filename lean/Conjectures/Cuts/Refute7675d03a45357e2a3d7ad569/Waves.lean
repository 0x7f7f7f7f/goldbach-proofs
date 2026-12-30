import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Stage

/-!
Use the separated tents from H1 with the interaction bounds from Gs02.
Their periods form a divisibility chain ending at W.
-/

namespace GS03
noncomputable section
open Finset TH TH.SeedAux GS03Support GS03Support.PacketAux
open scoped Classical

theorem rail_exists {m N q W p t : ℕ} {Z cap : ℝ} (hm : 1000000000 ≤ m)
    (hp : 256*q+10 ≤ p) (hp' : 4 ∣ p) (hw : W = p * spread m)
    (ht : 0 < t) (hz : 0 < Z) (hl : (q:ℝ)*t ≤ Z) (hu : Z ≤ (q:ℝ)*(t+1))
    (hroom : 64*(m+1)*(W*t) ≤ N) (hcap : ((W*t:ℕ):ℝ) ≤ cap) :
    ∃ R : Rail m N q W Z, Slow m N Z cap R.G := by
  let r (i : ℕ) := p * 2^(24*i)
  let w (i : ℕ) := r i*t
  let a (i : ℕ) := Z / (w i : ℝ)
  have hm' : r m = W := hw.symm
  have hw' : w m = W*t := by unfold w; rw [hm']
  have hp₀ : 0 < p := by omega
  have hr (i : ℕ) : 0 < r i := by unfold r;positivity
  have hw₀ (i : ℕ) : 0 < w i := Nat.mul_pos (hr _) ht
  have hwr (i : ℕ) : 0 < (w i:ℝ) := by exact_mod_cast hw₀ i
  have h₁ (i : ℕ) : p ∣ r i := dvd_mul_right _ _
  have h₂ (i : ℕ) (hi : i < m) : r i ∣ W := by
    rw [← hm']
    exact mul_dvd_mul_left _ (Nat.pow_dvd_pow 2 (by omega))
  have hp₁ (i : ℕ) : p ≤ r i := Nat.le_of_dvd (hr _) (h₁ _)
  have hwd (i : ℕ) (hi : i < m) : 2 ≤ w i ∧ w i ≤ W*t := by
    have hW : 0 < W := hm' ▸ hr _
    exact ⟨le_trans (by have := hp₁ i;omega : 2 ≤ r i) (Nat.le_mul_of_pos_right _ ht),
      Nat.mul_le_mul_right _ (Nat.le_of_dvd hW (h₂ _ hi))⟩
  have hs (i : ℕ) : a i ≤ 1/4 := by
    apply (div_le_iff₀ (hwr i)).mpr
    refine hu.trans ?_
    have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
    have hri : 8*(q:ℝ) ≤ r i := by
      exact_mod_cast (show 8*q ≤ r i by have := hp₁ i; omega)
    unfold w
    rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right hri (Nat.cast_nonneg (α := ℝ) t),
      mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (α := ℝ) q)]
  have ha (i : ℕ) (_hi : i < m) : 0 ≤ a i ∧ a i ≤ 1 :=
    ⟨div_nonneg hz.le (hwr i).le,(hs i).trans (by norm_num)⟩
  have harea (i : ℕ) : a i * (w i:ℝ) = Z := div_mul_cancel₀ _ (hwr i).ne'
  have hgap (i j : ℕ) (hij : i < j) : 10000000*w i ≤ w j := by
    refine (Nat.mul_le_mul_right _ (by norm_num : 10000000 ≤ (2:ℕ)^24)).trans ?_
    unfold w r
    rw [← Nat.mul_assoc,Nat.mul_left_comm,← pow_add]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  have hpos : 0 < W*t := hw' ▸ hw₀ m
  let V : Wave m N Z := ⟨W*t,w,a,hpos,hroom,hwd,ha,harea,hgap⟩
  let R : Rail m N q W Z := ⟨V,r,p,t,ht,hl,hu,hw,hp,hp',fun i hi => ⟨h₁ i,h₂ i hi,hr i⟩,
    fun _ _ => rfl⟩
  refine ⟨R,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · intro i hi
    exact bounded_sheet V.layout (mem_Icc.mp hi).1 (by norm_num : (0:ℝ) ≤ 1/4)
      (fun b _ => hs b.1)
  · exact keys_abs V.layout harea
  · exact peak_lower hpos hroom hwd ha (fun i _ => harea i)
  · exact fun u => (V.controls hm u).1
  · exact fun u => (V.controls hm u).2.1
  · intro h hh X
    have hle : (V.w m:ℝ) ≤ cap := by change (w m:ℝ) ≤ cap;rw [hw']; exact hcap
    exact (V.energy hw₀ hh X).trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg Z)) (min_le_min le_rfl hle)
      (le_min (by positivity) (by positivity)) (by positivity))

end
end GS03
