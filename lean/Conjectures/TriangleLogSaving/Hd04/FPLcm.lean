import Conjectures.TriangleLogSaving.Hd04.FourSieve

/-!
Each pair of supporting divisors shares only a factor of the determinant
times the gcd of the coordinates. Combining the six bounds gives the
required lower estimate for the modulus of the progression.
-/

namespace HD04.FP

def step (a b c e : ℕ) : ℕ := Nat.lcm (Nat.lcm (Nat.lcm a b) c) e

lemma step_dvd (a b c e : ℕ) : step a b c e ∣ a*b*c*e :=
  (Nat.lcm_dvd_mul _ _).trans (Nat.mul_dvd_mul_right
    ((Nat.lcm_dvd_mul _ _).trans (Nat.mul_dvd_mul_right (Nat.lcm_dvd_mul _ _) c)) e)

lemma det_bound {u v a b d H K : ℕ} (hg : 0 < Nat.gcd u v) (hg' : Nat.gcd u v ≤ H)
    (A B C E : ℕ) (ha : a ∣ A*u + B*v) (hb : b ∣ C*u + E*v)
    (hd : A*E = C*B + d) (hd₀ : 0 < d) (hd' : d ≤ K) :
    Nat.gcd a b ≤ K * H := by
  let g := Nat.gcd a b
  have h₁ : g ∣ A*u + B*v := (Nat.gcd_dvd_left _ _).trans ha
  have h₂ : g ∣ C*u + E*v := (Nat.gcd_dvd_right _ _).trans hb
  have h₃ : g ∣ d*u := by
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right h₂ B)).mpr
    rw [show d*u + B*(C*u+E*v) = E*(A*u+B*v) by
      nlinarith only [congrArg (fun n => n*u) hd]]
    exact dvd_mul_of_dvd_right h₁ _
  have h₄ : g ∣ d*v := by
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right h₁ C)).mpr
    rw [show d*v + C*(A*u+B*v) = A*(C*u+E*v) by
      nlinarith only [congrArg (fun n => n*v) hd]]
    exact dvd_mul_of_dvd_right h₂ _
  have h : g ∣ d * Nat.gcd u v := by
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd h₃ h₄
  exact (Nat.le_of_dvd (Nat.mul_pos hd₀ hg) h).trans (Nat.mul_le_mul hd' hg')

lemma gcd_lcm_bound (a b c : ℕ) (hc : 0 < c) :
    Nat.gcd (Nat.lcm a b) c ≤ Nat.gcd a c * Nat.gcd b c := by
  apply Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right a hc)
    (Nat.gcd_pos_of_pos_right b hc))
  exact (Nat.gcd_dvd_gcd_of_dvd_left c (Nat.lcm_dvd_mul a b)).trans
    (Nat.gcd_mul_left_dvd_mul_gcd c a b)

lemma lcm_bound {a b c e B : ℕ} (hc : 0 < c) (he : 0 < e)
    (hab : Nat.gcd a b ≤ B) (hac : Nat.gcd a c ≤ B) (hae : Nat.gcd a e ≤ B)
    (hbc : Nat.gcd b c ≤ B) (hbe : Nat.gcd b e ≤ B) (hce : Nat.gcd c e ≤ B) :
    a*b*c*e ≤ step a b c e * B^6 := by
  have h₂ := (gcd_lcm_bound a b c hc).trans (Nat.mul_le_mul hac hbc)
  have h₃ := (gcd_lcm_bound (Nat.lcm a b) c e he).trans
    (Nat.mul_le_mul ((gcd_lcm_bound a b e he).trans (Nat.mul_le_mul hae hbe)) hce)
  calc
    _ = step a b c e * (Nat.gcd a b * Nat.gcd (Nat.lcm a b) c *
          Nat.gcd (Nat.lcm (Nat.lcm a b) c) e) := by
      unfold step
      let t := Nat.lcm a b
      let s := Nat.lcm t c
      calc
        _ = Nat.gcd a b * ((t*c)*e) := by
          dsimp [t]
          rw [← Nat.gcd_mul_lcm a b]
          ring
        _ = Nat.gcd a b * (Nat.gcd t c * (s*e)) := by
          dsimp [s]
          rw [← Nat.gcd_mul_lcm t c]
          ring
        _ = _ := by
          rw [← Nat.gcd_mul_lcm s e]
          dsimp [s,t]
          ring
    _ ≤ step a b c e * (B * (B*B) * (B*B*B)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hab h₂) h₃)
    _ = _ := by ring

lemma step_lower {a b c e u v z Z H : ℕ}
    (hz : 4 ≤ z) (hz' : z ≤ 2*Z) (hD : 0 < a*b*c*e)
    (hg : 0 < Nat.gcd u v) (hg' : Nat.gcd u v ≤ H)
    (ha : a ∣ u) (hb : b ∣ v) (hc : c ∣ 3*u+(z-1)*v) (he : e ∣ 2*u+z*v) :
    a*b*c*e ≤ step a b c e * ((2*Z+2)*H)^6 := by
  have hc₀ := Nat.pos_of_mul_pos_right hD
  have h₃ : a ∣ 1*u + 0*v := by simpa using ha
  have h₄ : b ∣ 0*u + 1*v := by simpa using hb
  apply lcm_bound (Nat.pos_of_mul_pos_left hc₀) (Nat.pos_of_mul_pos_left hD)
  · exact det_bound (d := 1) hg hg' 1 0 0 1 h₃ h₄ (by omega) (by omega) (by omega)
  · exact det_bound (d := z-1) hg hg' 1 0 3 (z-1) h₃ hc (by omega) (by omega) (by omega)
  · exact det_bound (d := z) hg hg' 1 0 2 z h₃ he (by omega) (by omega) (by omega)
  · rw [Nat.gcd_comm]
    exact det_bound (d := 3) hg hg' 3 (z-1) 0 1 hc h₄ (by omega) (by omega) (by omega)
  · rw [Nat.gcd_comm]
    exact det_bound (d := 2) hg hg' 2 z 0 1 he h₄ (by omega) (by omega) (by omega)
  · exact det_bound (d := z+2) hg hg' 3 (z-1) 2 z hc he (by omega) (by omega) (by omega)

end HD04.FP
