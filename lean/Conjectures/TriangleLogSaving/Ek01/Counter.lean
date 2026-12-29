import Conjectures.TriangleLogSaving.Ek01.Cycle
import Conjectures.TriangleLogSaving.Ek01.TransferPigeon
import Conjectures.TriangleLogSaving.Ek01.Fiber
import Conjectures.TriangleLogSaving.Ek01.Absorb
import Conjectures.TriangleLogSaving.Ek01.Dyadic

open Finset Filter Real
noncomputable section
namespace EK01

def good (δ : ℝ) (n : ℕ) : Prop :=
  ∃ R : Finset Ring4, δ*n/(1 + log n)^2 ≤ (R.card:ℝ) ∧
    (∀ r ∈ R, ∀ t ∈ R, r ≠ t → ∀ i j, r i ≠ t j) ∧ ∀ r ∈ R, ok n r

variable {Y Z d P z T : ℕ} [Fact P.Prime] {D : Finset ℕ}

private theorem Sample.coordinates (h : Sample Y Z d P z D)
    (x : ZMod P × ZMod P) (hx : x ∈ pool Y Z z D) :
    (0 < x.1.val ∧ x.1.val ≤ 2*Y^2000 ∧ ∃ t ∈ D, t ∣ x.1.val) ∧
    (0 < x.2.val ∧ x.2.val ≤ 2*Y^2000 ∧ ∃ t ∈ D, t ∣ x.2.val) := by
  obtain ⟨f,⟨a⟩,⟨b⟩,_⟩ := h.extract x hx
  have hp : 0 < x.2.val := Nat.pos_of_ne_zero (by
    intro he
    have ha := f.xpos.trans_le f.vrange.1
    rw [he,mul_zero] at ha
    exact (lt_irrefl _ ha))
  have hv := (Nat.le_mul_of_pos_left _ h.scale.zpos).trans f.vrange.2.1
  refine ⟨⟨f.xpos.trans_le f.ub.1,f.ub.2,a.t,a.ht,?_⟩,⟨hp,hv,b.t,b.ht,?_⟩⟩
  · conv => rhs; rw [← a.value]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  · conv => rhs; rw [← b.value]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _

private theorem Sample.packing (h : Sample Y Z d P z D)
    (G : Finset (ZMod P × ZMod P)) (hg : G ⊆ pool Y Z z D) (n : ℕ)
    (hne : (G.filter fun x => center z x.1.val x.2.val = n).Nonempty)
    (hc : cutoff threshold Z (Y^2000:ℕ) (mass D) ≤
      ((G.filter fun x => center z x.1.val x.2.val = n).card : ℝ)) :
    Even n ∧ good (rate threshold Z) n := by
  let S := G.filter fun x => center z x.1.val x.2.val = n
  obtain ⟨x,hx⟩ := hne
  obtain ⟨hxG,he⟩ := mem_filter.mp hx
  have f := (h.extract x (hg hxG)).1
  have s := h.scale
  have hv : ∀ y ∈ S, ∃ r, valid n z y.1.val y.2.val r := by
    intro y hy
    obtain ⟨hyG,hyc⟩ := mem_filter.mp hy
    obtain ⟨g,p⟩ := h.extract y (hg hyG)
    rw [← hyc]
    exact valid_at s h.divs g p
  obtain ⟨R,hd,hr,hcard⟩ := pack S n z f.zone (fun _ ht => (mem_filter.mp ht).2) hv
  refine ⟨he ▸ f.parity, R, ?_, hd, hr⟩
  rw [hcard]
  have hl : log Y ≤ 1 + log n := by
    rw [← he]
    exact (log_bounds s _ f.lower f.normal.2).1
  have hn : (n:ℝ) ≤ 250 * (Z:ℝ) * ((Y^2000:ℕ):ℝ) := by
    have hu := (Nat.cast_le (α := ℝ)).mpr (he.symm.le.trans f.normal.2)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at hu
    exact hu
  exact (rate_bound threshold_pos (Nat.cast_pos.mpr s.zpos)
    (Nat.cast_pos.mpr (s.ypow _)) (zero_lt_one.trans_le s.hlog) hl h.divs.lower hn).trans hc

theorem Sample.centres (h : Sample Y Z d P z D)
    (ht : 125*Z*Y^2000 < T) (ht' : T ≤ 140*Z*Y^2000) :
    ∃ H : Finset ℕ, H ⊆ Ico T (2*T) ∧ (∀ n ∈ H, Even n ∧ good (rate threshold Z) n) ∧
      proportion threshold Z * T ≤ (H.card:ℝ) := by
  let S := pool (P := P) Y Z z D
  let f : ZMod P × ZMod P → ℕ := fun x => center z x.1.val x.2.val
  let X : ℝ := ((Y^2000:ℕ):ℝ)
  have s := h.scale
  have hz := s.zpos.trans_le h.low
  obtain ⟨G,hg,hcost,hcap⟩ := fiber_control S s h.divs hz h.coordinates
  have hx : 0 < X := Nat.cast_pos.mpr (s.ypow _)
  have hw := h.divs.pos s.hy
  have hZ : 0 < (Z:ℝ) := Nat.cast_pos.mpr s.zpos
  have hlow : threshold / 2 * X^2 * (mass D)^2 ≤ (Z:ℝ)*G.card := by
    have hc := mul_le_mul_of_nonneg_left hcost hZ.le
    rw [mul_add] at hc
    have ha := absorb s threshold_pos h.divs.lower h.negligible
    unfold X
    linarith only [h.size, hc, ha]
  have hf (x : ZMod P × ZMod P) (hx : x ∈ G) : f x ∈ Ico T (2*T) := by
    have v := (h.extract x (hg hx)).1
    refine mem_Ico.mpr ⟨ht'.trans v.normal.1,v.normal.2.trans_lt ?_⟩
    exact (show 250*Z*Y^2000 = 2*(125*Z*Y^2000) by
      rw [← mul_assoc 2,← mul_assoc 2,show (2:ℕ)*125 = 250 by decide]).trans_lt (Nat.mul_lt_mul_of_pos_left ht Nat.zero_lt_two)
  have htR : (T:ℝ) ≤ 140 * (Z:ℝ) * X := by
    have k := (Nat.cast_le (α := ℝ)).mpr ht'
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at k
    exact k
  have hu : ∀ n, ((G.filter fun x => f x = n).card:ℝ) ≤ 7*X*(mass D)^2 := by
    intro n
    unfold X
    rw [Nat.cast_pow]
    exact hcap n
  obtain ⟨H,hH,hd,hm⟩ := spread G f T threshold_pos hZ hx hw htR hf hlow hu
  exact ⟨H,hH,fun n hn => h.packing G hg n (hm n hn).1 (hm n hn).2,hd⟩

theorem positive_density :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ ∃ T₀ : ℕ, 4 ≤ T₀ ∧ ∀ T ≥ T₀,
      ∃ H : Finset ℕ, H ⊆ Ico T (2*T) ∧ (∀ n ∈ H, Even n ∧ good δ n) ∧ η*T ≤ (H.card:ℝ) := by
  obtain ⟨Z,hZ,h⟩ := enough
  have hz : 0 < Z := by omega
  have := threshold_pos
  refine ⟨rate threshold Z,proportion threshold Z,by unfold rate; positivity,
    by unfold proportion; positivity,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  obtain ⟨T₀,ht,hs⟩ := dyadic_scales Z hz N
  refine ⟨T₀,ht,?_⟩
  intro T hT
  obtain ⟨Y,hy,hl,hu⟩ := hs T hT
  obtain ⟨P,hp,d,z,D,a⟩ := hN Y hy
  have : Fact P.Prime := ⟨hp⟩
  exact a.centres hl hu

end EK01
