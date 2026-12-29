import Conjectures.TriangleLogSaving.Hd01.Selberg

-- FPAffine
section
/-! Pull back four forbidden residues along an invertible affine map. -/

open Finset

namespace HD01.FP

lemma pullback {p a r : ℕ} {F : ℕ → Finset ℕ} (hp : p.Prime)
    (hr : ¬ p ∣ r) (hf : FourSieve.Sieve.Valid F p) :
    ((range p).filter (fun j => (a+r*j) % p ∈ F p)).card = 4 := by
  have h := FourSieve.Sieve.sum_affine p a r hp.pos (hp.coprime_iff_not_dvd.mpr hr)
    (fun j => if j ∈ F p then (1 : ℝ) else 0)
  have he : ((range p).filter (fun j => j ∈ F p)) = F p := by
    ext j
    rw [mem_filter]
    exact ⟨And.right,fun h => ⟨hf.1 h,h⟩⟩
  rw [← sum_filter, ← sum_filter, he, sum_const, sum_const, hf.2,
    nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at h
  exact_mod_cast h

theorem affine_sieve (Y N M a r : ℕ) (hY : 2 ≤ Y) (hN : 0 < N)
    (S : Finset ℕ) (hS : S ⊆ range M) (F : ℕ → Finset ℕ)
    (hs : ∀ p : ℕ, 9 ≤ p → p ≤ Y → p.Prime → ¬ p ∣ N →
      ¬ p ∣ r ∧ FourSieve.Sieve.Valid F p ∧ ∀ x ∈ S, (a+r*x) % p ∉ F p) :
    (S.card : ℝ) ≤ FourSieve.C * FourSieve.W N * M / (Real.log Y)^4 + FourSieve.C * (Y : ℝ)^16 := by
  apply FourSieve.sieve_card Y N M hY hN S hS
  intro p hp hy hpr hn
  obtain ⟨hr,hf,hx⟩ := hs p hp hy hpr hn
  refine ⟨_, filter_subset _ _, pullback (a := a) hpr hr hf, ?_⟩
  intro i hi hm
  apply hx i hi
  have he : (a + r*(i % p)) % p = (a+r*i) % p := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  exact he ▸ (mem_filter.mp hm).2

end HD01.FP
end

-- FPLcm
section
/-!
Each pair of supporting divisors shares only a factor of the determinant
times the gcd of the coordinates. Combining the six bounds gives the
required lower estimate for the modulus of the progression.
-/

namespace HD01.FP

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

end HD01.FP
end

-- FPRoots
section
/-!
After translating the coordinate 3u by R=(z−1)m, the four forbidden
residues have nonnegative representatives 0, R, R+m, R+3m.
-/

open Finset

namespace HD01.FP

def exceptional (z m D : ℕ) : ℕ := m * D * (z * (z-1) * (z+2))

def shift (z m : ℕ) : ℕ := (z-1)*m

def roots (z m p : ℕ) : Finset ℕ :=
  {0, shift z m % p, (shift z m + m) % p, (shift z m + 3*m) % p}

lemma shift_eq {z m : ℕ} (hz : 4 ≤ z) :
    shift z m + m = z*m := by
  rw [shift, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ z)]

lemma point_eq {u v z m : ℕ} (hz : 4 ≤ z) (hm : m = 3*u+z*v) :
    shift z m + 3*u = z*(3*u+(z-1)*v) := by
  have h : z-1+1 = z := Nat.sub_add_cancel (by omega : 1 ≤ z)
  rw [shift, hm]
  calc
    _ = (z-1+1)*(3*u) + z*((z-1)*v) := by ring
    _ = _ := by rw [h, Nat.mul_add z]

lemma tri_eq {u v z m : ℕ} (hm : m = 3*u+z*v) :
    3*u + 3*(2*u+z*v) = 3*m := by rw [hm]; ring

lemma jump {x y d p : ℕ} (h : x+d=y) (hd : ¬ p ∣ d) : x % p ≠ y % p := by
  intro he
  subst y
  have h' := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq he.symm)
  exact hd (by simpa using h')

structure Good (z m D p : ℕ) : Prop where
  pr : p.Prime
  large : 9 ≤ p
  nd : ¬ p ∣ D
  nm : ¬ p ∣ m
  nz : ¬ p ∣ z
  nz₁ : ¬ p ∣ z-1
  nz₂ : ¬ p ∣ z+2

lemma good_of_prime {z m D p : ℕ} (hp : p.Prime) (h : 9 ≤ p)
    (hn : ¬ p ∣ exceptional z m D) : Good z m D p := by
  simp only [exceptional, hp.dvd_mul, not_or] at hn
  exact ⟨hp,h,hn.1.2,hn.1.1,hn.2.1.1,hn.2.1.2,hn.2.2⟩

lemma not_mul {p a b : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) :
    ¬ p ∣ a*b := fun hd => (hp.dvd_mul.mp hd).elim ha hb

lemma roots_valid {z m D p : ℕ} (hz : 4 ≤ z) (h : Good z m D p) :
    FourSieve.Sieve.Valid (roots z m) p := by
  have h₂ : ¬ p ∣ 2 := fun hd => (show 2 < p by have := h.large; omega).not_ge
    (Nat.le_of_dvd (by decide) hd)
  have h₃ : ¬ p ∣ 3 := fun hd => (show 3 < p by have := h.large; omega).not_ge
    (Nat.le_of_dvd (by decide) hd)
  have h₀₁ : 0 ≠ shift z m % p :=
    fun he => not_mul h.pr h.nz₁ h.nm (Nat.dvd_of_mod_eq_zero he.symm)
  have h₀₂ : 0 ≠ (shift z m + m) % p := by
    rw [shift_eq hz]
    exact fun he => not_mul h.pr h.nz h.nm (Nat.dvd_of_mod_eq_zero he.symm)
  have h₀₃ : 0 ≠ (shift z m + 3*m) % p := by
    rw [show shift z m + 3*m = (z+2)*m by
      rw [show shift z m + 3*m = (shift z m + m) + 2*m by ring, shift_eq hz, Nat.add_mul]]
    exact fun he => not_mul h.pr h.nz₂ h.nm (Nat.dvd_of_mod_eq_zero he.symm)
  have h₁₂ : shift z m % p ≠ (shift z m + m) % p := jump rfl h.nm
  have h₁₃ : shift z m % p ≠ (shift z m + 3*m) % p := jump rfl (not_mul h.pr h₃ h.nm)
  have h₂₃ : (shift z m + m) % p ≠ (shift z m + 3*m) % p :=
    jump (by ring) (not_mul h.pr h₂ h.nm)
  constructor
  · intro i hi
    simp only [roots, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact mem_range.mpr h.pr.pos
    all_goals exact mem_range.mpr (Nat.mod_lt _ h.pr.pos)
  · simp [roots, h₀₁, h₀₂, h₀₃, h₁₂, h₁₃, h₂₃]

lemma roots_avoid {u v z m D p : ℕ} (hz : 4 ≤ z) (h : Good z m D p)
    (hm : m = 3*u+z*v)
    (hs : ¬ p ∣ u ∧ ¬ p ∣ v ∧ ¬ p ∣ 3*u+(z-1)*v ∧ ¬ p ∣ 2*u+z*v) :
    (shift z m + 3*u) % p ∉ roots z m p := by
  have h₃ : ¬ p ∣ 3 := fun hd => (show 3 < p by have := h.large; omega).not_ge
    (Nat.le_of_dvd (by decide) hd)
  simp only [roots, mem_insert, mem_singleton, not_or]
  refine ⟨?_, (jump rfl (not_mul h.pr h₃ hs.1)).symm, ?_, ?_⟩
  · rw [point_eq hz hm]
    exact fun he => not_mul h.pr h.nz hs.2.2.1 (Nat.dvd_of_mod_eq_zero he)
  · exact jump (by rw [Nat.add_assoc, ← hm]) (not_mul h.pr h.nz hs.2.1)
  · exact jump (by rw [Nat.add_assoc, tri_eq hm]) (not_mul h.pr h₃ hs.2.2.2)

end HD01.FP
end

-- FPProgression
section
/-! Distinct points with fixed linear form lie on one sieved progression. -/

open Finset

namespace HD01.FP

def Fits (H X Y z m a b c e : ℕ) (x : ℕ × ℕ) : Prop :=
  x.1 ≤ 10*X ∧ m = 3*x.1+z*x.2 ∧ Nat.gcd x.1 x.2 ≤ H ∧
  a ∣ x.1 ∧ b ∣ x.2 ∧ c ∣ 3*x.1+(z-1)*x.2 ∧ e ∣ 2*x.1+z*x.2 ∧
  ∀ p : ℕ, p.Prime → p ≤ Y → ¬ p ∣ a*b*c*e →
    ¬ p ∣ x.1 ∧ ¬ p ∣ x.2 ∧ ¬ p ∣ 3*x.1+(z-1)*x.2 ∧ ¬ p ∣ 2*x.1+z*x.2

lemma difference {H X Y z m a b c e : ℕ} {x y : ℕ × ℕ} (hz : 4 ≤ z)
    (hx : Fits H X Y z m a b c e x) (hy : Fits H X Y z m a b c e y) :
    step a b c e ∣ 3*x.1 - 3*y.1 := by
  obtain ⟨_,hmx,_,hax,hbx,hcx,hex,_⟩ := hx
  obtain ⟨_,hmy,_,hay,hby,hcy,hey,_⟩ := hy
  refine Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd ?_ ?_) ?_) ?_
  · exact Nat.dvd_sub (dvd_mul_of_dvd_right hax 3) (dvd_mul_of_dvd_right hay 3)
  · rw [show 3*x.1 - 3*y.1 = z*y.2 - z*x.2 by omega]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right hby z) (dvd_mul_of_dvd_right hbx z)
  · rw [show 3*x.1 - 3*y.1 = (shift z m + 3*x.1) - (shift z m + 3*y.1) by omega,
      point_eq hz hmx, point_eq hz hmy]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right hcx z) (dvd_mul_of_dvd_right hcy z)
  · have h₁ := tri_eq hmx
    have h₂ := tri_eq hmy
    rw [show 3*x.1 - 3*y.1 = 3*(2*y.1+z*y.2) - 3*(2*x.1+z*x.2) by omega]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right hey 3) (dvd_mul_of_dvd_right hex 3)

lemma modulus_bound {H X Y z Z m a b c e : ℕ} {x : ℕ × ℕ} (hz : 4 ≤ z)
    (hz' : z ≤ 2*Z) (hm : 0 < m) (hD : 0 < a*b*c*e) (hx : Fits H X Y z m a b c e x) :
    a*b*c*e ≤ step a b c e * ((2*Z+2)*H)^6 := by
  obtain ⟨_,hmx,hg,hax,hbx,hcx,hex,_⟩ := hx
  refine step_lower hz hz' hD ?_ hg hax hbx hcx hex
  by_cases hu : 0 < x.1
  · exact Nat.gcd_pos_of_pos_left _ hu
  apply Nat.gcd_pos_of_pos_right
  by_contra! hv
  simp only [Nat.eq_zero_of_le_zero hv, mul_zero, add_zero] at hmx
  omega

lemma progression {H X Y z m a b c e : ℕ} {S : Finset (ℕ × ℕ)} (hz : 4 ≤ z)
    (hne : S.Nonempty) (hS : ∀ x ∈ S, Fits H X Y z m a b c e x) :
    ∃ (d : ℕ) (I : Finset ℕ), I ⊆ range (30*X / step a b c e + 1) ∧ S.card = I.card ∧
      ∀ i ∈ I, ∃ x ∈ S, d + step a b c e * i = 3*x.1 := by
  obtain ⟨y,hy,hmin⟩ := S.exists_min_image (fun x => 3*x.1) hne
  let L := step a b c e
  let d := 3*y.1
  let f := fun x : ℕ × ℕ => (3*x.1-d)/L
  have hf (x) (hx : x ∈ S) : d + L * f x = 3*x.1 := by
    have hd : L ∣ 3*x.1 - d := difference hz (hS _ hx) (hS _ hy)
    rw [show f x = (3*x.1-d)/L from rfl, Nat.mul_div_cancel' hd]
    exact Nat.add_sub_of_le (hmin x hx)
  refine ⟨d,S.image f,?_,?_,?_⟩
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    have h := (hS _ hx).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (show 3*x.1-d ≤ 30*X by omega)))
  · symm
    apply card_image_of_injOn
    intro x hx w hw he
    have ht : 3*x.1 = 3*w.1 :=
      (hf x hx).symm.trans ((congrArg (fun j => d + L*j) he).trans (hf w hw))
    have hx' := (hS _ hx).2.1
    have hw' := (hS _ hw).2.1
    exact Prod.ext (by omega) (Nat.eq_of_mul_eq_mul_left (by omega : 0 < z) (by omega))
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact ⟨x,hx,hf x hx⟩

lemma exceptional_pos {z m D : ℕ} (hz : 4 ≤ z) (hm : 0 < m) (hd : 0 < D) :
    0 < exceptional z m D := by
  have hz' : 0 < z-1 := by omega
  have hz₀ : 0 < z := by omega
  unfold exceptional
  positivity

theorem point_sieve {H X Y z m a b c e : ℕ} {S : Finset (ℕ × ℕ)}
    (hY : 2 ≤ Y) (hz : 4 ≤ z) (hm : 0 < m) (hD : 0 < a*b*c*e)
    (hne : S.Nonempty) (hS : ∀ x ∈ S, Fits H X Y z m a b c e x) :
    (S.card : ℝ) ≤ FourSieve.C * FourSieve.W (exceptional z m (a*b*c*e)) * ↑(30*X / step a b c e + 1) /
        (Real.log Y)^4 + FourSieve.C * (Y : ℝ)^16 := by
  obtain ⟨d,I,hI,hcard,hi⟩ := progression hz hne hS
  rw [hcard]
  apply affine_sieve Y _ _ (shift z m + d) (step a b c e) hY (exceptional_pos hz hm hD)
    I hI (roots z m)
  intro p hp hpy hpr hn
  have h := good_of_prime hpr hp hn
  refine ⟨fun hd => h.nd (hd.trans (step_dvd _ _ _ _)), roots_valid hz h, ?_⟩
  intro i hmem
  obtain ⟨x,hx,heq⟩ := hi i hmem
  obtain ⟨_,hmx,_,_,_,_,_,hx'⟩ := hS _ hx
  rw [Nat.add_assoc, heq]
  exact roots_avoid hz h hmx (hx' p hpr hpy h.nd)

end HD01.FP
end

-- FP
section
/-! Counting points of one fibre with four prescribed divisors. -/

open Finset

namespace HD01.FP

def cap (Z : ℕ) : ℕ := (2*Z+2)^3
def volume (Z H : ℕ) : ℕ := 30 * ((2*Z+2)*H)^6 + 1

noncomputable def mainConstant (Z H : ℕ) : ℝ :=
  FourSieve.C * (FourSieve.C * (cap Z : ℝ)) * (volume Z H : ℝ)

lemma mainConstant_ge (Z H : ℕ) (hZ : 4 ≤ Z) (hH : 1 ≤ H) : FourSieve.C ≤ mainConstant Z H := by
  have h₁ : 1 ≤ cap Z := Nat.one_le_pow _ _ (by omega)
  have h₂ : 1 ≤ ((2*Z+2)*H)^6 :=
    Nat.one_le_pow _ _ (Nat.mul_pos (by omega) hH)
  have h₃ : 1 ≤ volume Z H := by unfold volume; omega
  unfold mainConstant
  rw [mul_assoc]
  exact le_mul_of_one_le_right (zero_le_one.trans FourSieve.one_le_C)
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le FourSieve.one_le_C (by exact_mod_cast h₁))
      (by exact_mod_cast h₃))

lemma single_weight {n : ℕ} (hn : 0 < n) : FourSieve.W n ≤ FourSieve.C * n := by
  have h : n ∈ Icc 1 n := mem_Icc.mpr ⟨hn, le_rfl⟩
  exact (single_le_sum (f := FourSieve.W) (fun i _ => zero_le_one.trans (FourSieve.one_le_W i)) h).trans
    (FourSieve.sum_W n)

lemma exceptional_weight {z Z m D : ℕ} (hz : 4 ≤ z) (hz' : z ≤ 2*Z)
    (hm : 0 < m) (hd : 0 < D) :
    FourSieve.W (exceptional z m D) ≤ FourSieve.W m * FourSieve.W D * (FourSieve.C * cap Z) := by
  have h₁ : 0 < z*(z-1)*(z+2) := Nat.mul_pos
    (Nat.mul_pos (by omega) (by omega)) (by omega)
  have h₂ : z*(z-1)*(z+2) ≤ cap Z := by
    unfold cap
    rw [pow_succ, sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  refine (FourSieve.W_mul (Nat.mul_pos hm hd) h₁).trans ?_
  exact mul_le_mul (FourSieve.W_mul hm hd)
    ((single_weight h₁).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h₂)
      (zero_le_one.trans FourSieve.one_le_C))) (zero_le_one.trans (FourSieve.one_le_W _))
    (mul_nonneg (zero_le_one.trans (FourSieve.one_le_W _)) (zero_le_one.trans (FourSieve.one_le_W _)))

lemma length_bound {X D L Z H : ℕ} (hD : D ≤ X) (hl : D ≤ L * ((2*Z+2)*H)^6) :
    (30*X/L + 1)*D ≤ volume Z H * X := by
  calc
    _ = 30*X/L * D + D := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ 30*X/L * (L * ((2*Z+2)*H)^6) + X :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hl) hD
    _ ≤ 30*X * ((2*Z+2)*H)^6 + X := by
      rw [← Nat.mul_assoc (30*X/L)]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)) _
    _ = _ := by unfold volume; ring

lemma main_bound {M X D Z H Y z m : ℕ} (hz : 4 ≤ z) (hz' : z ≤ 2*Z)
    (hm : 0 < m) (hd : 0 < D) (hlen : M*D ≤ volume Z H * X) :
    FourSieve.C * FourSieve.W (exceptional z m D) * M / (Real.log Y)^4 ≤
      mainConstant Z H * FourSieve.W m * FourSieve.W D * X / ((D : ℝ) * (Real.log Y)^4) := by
  have hc := zero_le_one.trans FourSieve.one_le_C
  have hw := zero_le_one.trans (FourSieve.one_le_W m)
  have hdw := zero_le_one.trans (FourSieve.one_le_W D)
  have hl : (M : ℝ) * D ≤ (volume Z H : ℝ) * X := by exact_mod_cast hlen
  rw [div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < D)).mpr
  rw [mul_assoc (FourSieve.C * _)]
  calc
    _ ≤ FourSieve.C * (FourSieve.W m * FourSieve.W D * (FourSieve.C * cap Z)) * (↑(volume Z H) * X) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (exceptional_weight hz hz' hm hd) hc)
        hl (by positivity) (by positivity)
    _ = _ := by unfold mainConstant; ring

lemma points_X {Z H X Y z m a b c e : ℕ} {S : Finset (ℕ × ℕ)}
    (hZ : 4 ≤ Z) (hH : 1 ≤ H) (hY : 2 ≤ Y) (hz : 4 ≤ z) (hz' : z ≤ 2*Z)
    (hm : 0 < m) (hD : 0 < a*b*c*e) (hX : a*b*c*e ≤ X)
    (hS : ∀ x ∈ S, Fits H X Y z m a b c e x) :
    (S.card : ℝ) ≤ mainConstant Z H * FourSieve.W m * FourSieve.W (a*b*c*e) * X /
      (((a*b*c*e : ℕ) : ℝ) * (Real.log Y)^4) + mainConstant Z H * (Y : ℝ)^16 := by
  have hk := mainConstant_ge Z H hZ hH
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [card_empty, Nat.cast_zero]
    have h₁ := zero_le_one.trans (FourSieve.one_le_C.trans hk)
    have h₂ := zero_le_one.trans (FourSieve.one_le_W m)
    have h₃ := zero_le_one.trans (FourSieve.one_le_W (a*b*c*e))
    positivity
  obtain ⟨x,hx⟩ := hne
  have hl := length_bound hX (modulus_bound hz hz' hm hD (hS x hx))
  exact (point_sieve hY hz hm hD ⟨x,hx⟩ hS).trans (add_le_add
    (main_bound hz hz' hm hD hl) (mul_le_mul_of_nonneg_right hk (by positivity)))

theorem points (Z H : ℕ) (hZ : 4 ≤ Z) (hH : 1 ≤ H) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (Y z m a b c e : ℕ) (S : Finset (ℕ × ℕ)),
      2 ≤ Y → 4 ≤ z → z ≤ 2*Z → 0 < m → 0 < a*b*c*e → a*b*c*e ≤ Y^2000 →
      (∀ x ∈ S, x.1 ≤ 10*Y^2000 ∧ m = 3*x.1+z*x.2 ∧ Nat.gcd x.1 x.2 ≤ H ∧
        a ∣ x.1 ∧ b ∣ x.2 ∧ c ∣ 3*x.1+(z-1)*x.2 ∧ e ∣ 2*x.1+z*x.2 ∧
        ∀ p : ℕ, p.Prime → p ≤ Y → ¬ p ∣ a*b*c*e →
          ¬ p ∣ x.1 ∧ ¬ p ∣ x.2 ∧ ¬ p ∣ 3*x.1+(z-1)*x.2 ∧ ¬ p ∣ 2*x.1+z*x.2) →
      (S.card : ℝ) ≤ K * FourSieve.W m * FourSieve.W (a*b*c*e) * (Y : ℝ)^2000 /
        (((a*b*c*e : ℕ) : ℝ) * (Real.log Y)^4) + K * (Y : ℝ)^16 := by
  refine ⟨mainConstant Z H, FourSieve.one_le_C.trans (mainConstant_ge Z H hZ hH), ?_⟩
  intro Y z m a b c e S hY hz hz' hm hD hX hS
  simpa only [Nat.cast_pow] using
    points_X (S := S) (a := a) (b := b) (c := c) (e := e) hZ hH hY hz hz' hm hD hX hS

end HD01.FP
end
