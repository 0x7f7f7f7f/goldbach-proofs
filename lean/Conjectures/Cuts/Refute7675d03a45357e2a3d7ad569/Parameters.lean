import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Geometry

namespace GS03
noncomputable section
open GS03Support.Parameters
open scoped Classical

set_option maxHeartbeats 800000 in
private lemma build {m t k q N : ℕ} (hm : 1000000000 ≤ m)
    (ht : 100 ≤ t) (hk : t = 2^k) (hkm : 24*m ≤ k)
    (htw : windowFactor (budget m) ≤ t) (hq : q = 6000*t)
    (hN : N = q*⌈Real.exp q/q⌉₊) :
    ∃ s : Scene N q, s.m = m := by
  let r := 1000*t
  let M := 3*2^(160*t)+2
  let d := M*(2*r)
  let L := 3*d+3*r
  have hpt : k ≤ t := by rw [hk]; exact k.lt_two_pow_self.le
  have hr : 1 ≤ r := by unfold r;omega
  have hqr : q = 6*r := by unfold r;omega
  have hpq : 0 < q := by omega
  have hdiv : q ∣ N := by rw [hN]; exact dvd_mul_right _ _
  obtain ⟨hn,hlog,hlog'⟩ := n_bounds hpq hN
  rw [hq] at hn
  obtain ⟨hM,hb,hd,hdu,hdr,hqL,hL⟩ :=
    length_bounds (M := M) (d := d) (L := L) ht hq hqr rfl rfl rfl
  obtain ⟨A,hA,hlo,hgap,hroom⟩ := layout ht hn (by omega : 0<L) hL hdr
  obtain ⟨hz,hT,hc,hcut⟩ := sqrt_bounds ht hq hd hdu hL hn
  obtain ⟨_,_,hZd,hTN,_,_,hmix⟩ := scales hpq hqL hz hT hc
  obtain ⟨hw,hw',p,hp,hp',hwp⟩ :=
    spacing ht hq hk hkm (M := M) (r := r) rfl rfl rfl hd
  obtain ⟨hroom',hcap⟩ := room ht (by omega : m ≤ t) hn hdu
  have hwf : 1 ≤ windowFactor (budget m) := by unfold windowFactor;omega
  obtain ⟨c,hpc,huc,hg,hthin⟩ := fine_height hwf htw (by omega : 24*m ≤ t) hz
  have hn' : 1 ≤ N := le_trans Nat.one_le_two_pow hn
  have hd' : 1 ≤ d := le_trans Nat.one_le_two_pow hd
  let u := ⌊Real.sqrt N⌋₊
  have hu : 1 ≤ u := Nat.le_floor (by
    rw [Nat.cast_one,Real.one_le_sqrt];exact_mod_cast hn')
  let T := (q:ℝ)*Real.sqrt N
  have ht₁ : (q:ℝ)*u ≤ T := mul_le_mul_of_nonneg_left
    (Nat.floor_le (Real.sqrt_nonneg _)) (by positivity)
  have ht₂ : T ≤ (q:ℝ)*(u+1) := mul_le_mul_of_nonneg_left
    (Nat.lt_floor_add_one _).le (by positivity)
  have hpT : 0 < T := by unfold T; positivity
  obtain ⟨R,hR⟩ := rail_exists hm hp hp' hwp hu hpT ht₁ ht₂ hroom' hcap
  have hne : N % 2 = 0 := by
    obtain ⟨y,hy⟩ := hdiv
    rw [hy,hqr,show 6*r*y = 2*(3*r*y) by ring]
    omega
  refine ⟨{
    m := m
    H := A
    L := L
    d := d
    r := r
    Z := (q:ℝ)*Real.sqrt d
    T := T
    cap := (N:ℝ)/2^(10*t)
    hm := hm
    hr := hr
    hq := hqr
    hL := rfl
    hbig := hb
    hH := hA
    hN := hlo
    hgap := hgap
    hroom := hroom
    hZ := by positivity
    hT := hpT
    hZd := hZd
    hTN := hTN
    hmix := hmix
    hcut := hcut
    absorb := GS03Support.Parameters.absorb ht hq
    parity := hne
    count := counts ht hq hn hdiv
    hlog := ⟨hlog,hlog'⟩
    hpd := le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hd
    ht := hw
    ht' := hw'
    c := c
    hc := hpc
    hc' := huc
    hg := hg
    thin := hthin
    R := R
    slow := hR
  },rfl⟩

theorem arbitrarily_large {m : ℕ} (hm : 1000000000 ≤ m) (q₀ : ℕ) :
    ∃ q : ℕ, q₀ ≤ q ∧ ∃ s : Scene (q*⌈Real.exp q/q⌉₊) q, s.m = m := by
  let k := 24*m + windowFactor (budget m) + q₀
  let t := 2^k
  have hk : k < t := k.lt_two_pow_self
  have hkm : 24*m ≤ k := by unfold k; omega
  have htw : windowFactor (budget m) ≤ t := by unfold k at hk;omega
  have hq₀ : q₀ ≤ 6000*t := by unfold k at hk;omega
  exact ⟨6000*t,hq₀,build hm (by omega : 100 ≤ t) rfl hkm htw rfl rfl⟩

end
end GS03
