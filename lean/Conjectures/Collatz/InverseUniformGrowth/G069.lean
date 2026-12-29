import Conjectures.Collatz.InverseUniformGrowth.G064
import Conjectures.Collatz.InverseUniformGrowth.G068
import Conjectures.Collatz.InverseUniformGrowth.G085
section
 



noncomputable section

namespace Ternary.Critical.Observation

open Ternary.IntegerTree Ternary.Sync Filter Finset

variable {ι : Type*} {c : ι → ℤ} {h : ℕ} {u : ℤ}

theorem undouble (e : ℕ) (t : Target) :
    T^[e] (double^[e] t).val = t.val ∧ odds e (double^[e] t).val = 0 := by
  rw [double_iterate]
  induction e with
  | zero => simp [odds]
  | succ e ih =>
    rw [pow_succ',mul_assoc,Function.iterate_succ_apply,odds]
    simpa [T] using ih


 
theorem route (hh : 1 ≤ h) (hc : ∀ i, ¬3 ∣ u+c i) (S : Finset ι) (hS : S.Nonempty) :
    ∃ (d R : ℕ), ∀ t : Target, ∃ (x : ℤ) (k : ℕ), k ≤ R ∧ x ≡ u [ZMOD (3:ℤ)^h] ∧
      ∀ i ∈ S, T^[k] (x+c i) = t.val ∧ odds k (x+c i) = d := by
  classical
  obtain ⟨a,ha⟩ := hS
  let _ : Nonempty S := ⟨⟨a,ha⟩⟩
  have he (i : S) : ¬3 ∣ L 0 0 (c i.val) u := by simpa [L] using hc i.val
  obtain ⟨s,d,A,t₀,z₀,_,_,hr,_,_,hv,ht⟩ :=
    synchronize_class (fun _ : S => 0) (fun _ => 0) (fun i => c i.val) h hh u he
  refine ⟨d,4*3^(d+h)+s,?_⟩
  intro t
  obtain ⟨e,hle,he'⟩ := bounded_doubling (d+h) t ⟨t₀+3^d*z₀,hv⟩
  obtain ⟨z,⟨hx,hz⟩,_⟩ := (ht _).mp he'
  refine ⟨A+2^s*z,e+s,Nat.add_le_add_right hle _,hx,?_⟩
  intro i hi
  have hrow := hr ⟨i,hi⟩ z
  simp only [L,pow_zero,Nat.add_zero,one_mul,Nat.zero_add] at hrow
  rw [Function.iterate_add_apply,odds_add,hrow.1,hrow.2.1,hz,
    (undouble e t).1,(undouble e t).2,Nat.add_zero]
  exact ⟨rfl,rfl⟩

theorem large_shift_of_average {w : ι → ℝ} (hw : Probability w)
    {a H : ℝ} (ha : 0 < a) (hH : 0 < H) (hu : ∀ n t, W n t ≤ H) :
    ∃ S : Finset ι, S.Nonempty ∧ ∀ (n : ℕ) (x : ℤ),
      a ≤ average w c n x → ∃ i ∈ S, a/2 ≤ readW n (x+c i) := by
  obtain ⟨S,hs,hsel⟩ := finite_selection hw ha hH
  refine ⟨S,hs,?_⟩
  intro n x hx
  apply hsel _ _ (average_sum hw c n x) _ hx
  intro i
  unfold readW
  split
  · exact hu _ _
  · exact hH.le

theorem eventual_lower {w : ι → ℝ} (hw : Probability w) (hh : 1 ≤ h)
    (hc : ∀ i, ¬3 ∣ u+c i) {a H : ℝ} (ha : 0 < a) (hH : 0 < H)
    (hu : ∀ n t, W n t ≤ H)
    (hl : ∀ᶠ n : ℕ in atTop, ∀ x : ℤ, x ≡ u [ZMOD (3:ℤ)^h] → a ≤ average w c n x) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ j : ℕ in atTop, ∀ t, A ≤ W j t := by
  obtain ⟨S,hs,hsel⟩ := large_shift_of_average (c := c) hw ha hH hu
  obtain ⟨d,R,hr⟩ := route hh hc S hs
  obtain ⟨n₀,hn⟩ := eventually_atTop.mp hl
  have hq := q_pos
  refine ⟨q^R*(a/2),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (n₀+d+1)] with j hj
  intro t
  obtain ⟨x,k,hk,hx,hpaths⟩ := hr t
  obtain ⟨i,hi,hv⟩ := hsel (j-d) x (hn _ (by omega) x hx)
  rw [readW_eq _ (unit_add hh (hc i) hx)] at hv
  have hle := W_path (x := ⟨x+c i,unit_add hh (hc i) hx⟩) (t := t)
    (m := j-d) (by omega) (hpaths i hi).1 (hpaths i hi).2
  rw [Nat.sub_add_cancel (by omega : d ≤ j)] at hle
  exact (mul_le_mul (pow_le_pow_of_le_one hq.le q_lt.le hk) hv
    (by positivity) (pow_nonneg hq.le _)).trans hle

end Ternary.Critical.Observation
end
end

section
 



noncomputable section

namespace Ternary.Critical.Observation

open Filter Finset

variable {ι : Type*} {w : ι → ℝ} {c : ι → ℤ} {h : ℕ} {u : ℤ}

theorem global_upper (hw : Probability w) (hc : ∀ i, ¬3 ∣ u+c i)
    {b : ℝ} (hu : ∀ᶠ n : ℕ in atTop, ∀ x : ℤ, x ≡ u [ZMOD (3:ℤ)^h] →
      average w c n x ≤ b) : ∃ H : ℝ, 0 < H ∧ ∀ n t, W n t ≤ H := by
  obtain ⟨i,hi⟩ := some_atom hw
  apply W_upper_of_cylinder (p := h) (u := ⟨u+c i,hc i⟩) (b := b/w i)
  filter_upwards [hu] with n hn
  intro t ht
  change t.val ≡ u+c i [ZMOD (3:ℤ)^h] at ht
  have hx : t.val-c i ≡ u [ZMOD (3:ℤ)^h] := by simpa using ht.sub_right (c i)
  have hb := (average_atom hw c n (t.val-c i) i).trans (hn _ hx)
  rw [sub_add_cancel,readW_target] at hb
  rwa [le_div_iff₀ hi,mul_comm]

 
theorem global_lower (hw : Probability w) (hh : 1 ≤ h)
    (hc : ∀ i, ¬3 ∣ u+c i) {a H : ℝ} (ha : 0 < a) (hH : 0 < H)
    (hu : ∀ n t, W n t ≤ H)
    (hl : ∀ᶠ n : ℕ in atTop, ∀ x : ℤ, x ≡ u [ZMOD (3:ℤ)^h] → a ≤ average w c n x) :
    ∃ A : ℝ, 0 < A ∧ ∀ n t, A ≤ W n t := by
  obtain ⟨A,hA,hL⟩ := eventual_lower hw hh hc ha hH hu hl
  apply W_lower_of_cylinder (p := 1) (u := ⟨1,by decide⟩) hA
  filter_upwards [hL] with n hn
  exact fun t _ => hn t

theorem meanBounds_of_observed (hw : Probability w) (hh : 1 ≤ h)
    (hc : ∀ i, ¬3 ∣ u+c i) (ho : Observed w c h u) : MeanBounds := by
  obtain ⟨a,b,ha,hb⟩ := ho
  obtain ⟨H,hH,hu⟩ := global_upper (h := h) hw hc (b := b)
    (hb.mono fun _ hn x hx => (hn x hx).2)
  obtain ⟨A,hA,hl⟩ := global_lower hw hh hc ha hH hu
    (hb.mono fun _ hn x hx => (hn x hx).1)
  exact ⟨A,H,hA,fun n t => ⟨hl n t,hu n t⟩⟩


 
theorem observed_iff_countBounds (hw : Probability w) (hh : 1 ≤ h)
    (hc : ∀ i, ¬3 ∣ u+c i) : Observed w c h u ↔ CountBounds :=
  Iff.intro (fun ho => mean_iff_countBounds.mp (meanBounds_of_observed hw hh hc ho))
    (fun hC => of_meanBounds hw hh hc (mean_iff_countBounds.mpr hC))

theorem observed_iff_countStar (hw : Probability w) (hh : 1 ≤ h)
    (hc : ∀ i, ¬3 ∣ u+c i) :
    Observed w c h u ↔
    ∃ a b : ℝ, 0 < a ∧ ∀ k : ℕ, ∀ t : ℤ, ¬3 ∣ t →
      a*(4/3:ℝ)^k ≤ (ApplegateLagarias.countStar k t : ℝ) ∧
      (ApplegateLagarias.countStar k t : ℝ) ≤ b*(4/3:ℝ)^k :=
  (observed_iff_countBounds hw hh hc).trans
    (mean_iff_countBounds.symm.trans mean_iff_countStar)

end Ternary.Critical.Observation
end
end
