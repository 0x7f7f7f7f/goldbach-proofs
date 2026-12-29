import Conjectures.TriangleLogSaving.Ek04.FactorMass

open Finset Real EK04
open scoped Classical
noncomputable section
namespace EU6.SupplyAux

/-- Prime exponents on one of the two sides. -/
structure Levels (j k : ℕ) : Prop where
  jlo : 400 ≤ j
  jhi : j+1 ≤ 496
  klo : 1376 ≤ k
  khi : k ≤ 1456
  total : j+k = 1867

variable {Y C j k m t r p u : ℕ}

/- The geometric subdivision argument follows PrimeSupply.band_lower from
   Conjectures.TriangleLogSaving.Ek04.PrimeWindow, allowing a moving endpoint. -/
private theorem natlog_bound (Y : ℕ) (hy : 2 ≤ Y) :
    log Y ≤ 2 * (Nat.log 2 Y : ℝ) := by
  have h : (Y:ℝ) < 2 ^ (Nat.log 2 Y + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (show 1 < 2 by decide) Y
  have h1 : 1 ≤ (Nat.log 2 Y : ℝ) :=
    Nat.one_le_cast.mpr (Nat.log_pos (by decide) hy)
  have h2 := Real.log_le_log (by exact_mod_cast (show 0 < Y by omega)) h.le
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at h2
  have : log 2 ≤ (1:ℝ) := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith

def moving (Y : ℕ) (x : ℝ) : Finset ℕ :=
  (Ioc ⌊x⌋₊ ⌊x*Y⌋₊).filter Nat.Prime

theorem mem_moving {x : ℝ} (hx : 0 ≤ x) :
    p ∈ moving Y x ↔ p.Prime ∧ x < p ∧ (p:ℝ) ≤ x*Y := by
  rw [moving, mem_filter, mem_Ioc, Nat.floor_lt hx, Nat.le_floor_iff (by positivity)]
  tauto

private theorem moving_lower (h : PrimeSupply Y) (hy : 2 ≤ Y) {x : ℝ}
    (hx : Y ≤ x) (ht : x*Y ≤ (Y:ℝ)^2000) : smallC ≤ mass (moving Y x) := by
  let b := Nat.log 2 Y
  let f (i : ℕ) := x * 2^i
  have h1 : (1:ℝ) < Y := by exact_mod_cast hy
  have hx' : 0 < x := by linarith
  have hlog : 0 < log Y := Real.log_pos h1
  have hor (i j : ℕ) (hij : i < j) : 2*f i ≤ f j := by
    calc
      2*f i = x * 2^(i+1) := by simp only [f, pow_succ]; ring
      _ ≤ f j := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hij) hx'.le
  have hlo (i : ℕ) : x ≤ f i := le_mul_of_one_le_right hx'.le (one_le_pow₀ (by norm_num))
  have hhi (i : ℕ) (hi : i ∈ range b) : 2*f i ≤ x*Y :=
    (hor _ _ (mem_range.mp hi)).trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (Nat.pow_log_le_self 2 (by omega : Y ≠ 0))) hx'.le)
  have hup (i : ℕ) : 0 ≤ f i := hx'.le.trans (hlo i)
  have dis : (↑(range b) : Set ℕ).PairwiseDisjoint (fun i => win (f i)) := by
    intro i _ j _ hij
    refine disjoint_left.mpr ?_
    intro p hi hj
    have hpi := (mem_win (hup i) p).mp hi
    have hpj := (mem_win (hup j) p).mp hj
    rcases lt_or_gt_of_ne hij with lt|lt
    · exact hpj.2.1.not_ge (hpi.2.2.trans (hor _ _ lt))
    · exact hpi.2.1.not_ge (hpj.2.2.trans (hor _ _ lt))
  have sub : (range b).biUnion (fun i => win (f i)) ⊆ moving Y x := by
    intro p hp
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
    obtain ⟨hp,hl,hu⟩ := (mem_win (hup i) p).mp hp
    exact (mem_moving hx'.le).mpr ⟨hp,(hlo i).trans_lt hl,hu.trans (hhi i hi)⟩
  calc
    smallC ≤ (b:ℝ) * (1 / (10000 * log Y)) := by
      rw [smallC, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      unfold b
      linarith [natlog_bound Y hy]
    _ = ∑ _i ∈ range b, (1 / (10000 * log Y)) := by simp
    _ ≤ ∑ i ∈ range b, mass (win (f i)) :=
      sum_le_sum fun i hi => h _ (hx.trans (hlo i)) ((hhi i hi).trans ht)
    _ = mass ((range b).biUnion (fun i => win (f i))) := by
      unfold mass
      rw [sum_biUnion dis]
    _ ≤ mass (moving Y x) := sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)

def tips (Y C : ℕ) := win ((C:ℝ)*Y^125)
def starts (Y C j : ℕ) := addBand (tips Y C) Y j (j+1)
def ends (Y u : ℕ) := moving Y ((Y:ℝ)^1994/u)
def allDivs (Y C j : ℕ) := appendPrimes (starts Y C j) (ends Y)

theorem tip_mem : t ∈ tips Y C ↔ t.Prime ∧ C*Y^125 < t ∧ t ≤ 2*C*Y^125 := by
  rw [tips, mem_win (by positivity), ← mul_assoc]
  norm_cast

theorem tip_bounds (hy : 2 ≤ Y) (hc : 0 < C) (hs : 2*C ≤ Y) (ht : t ∈ tips Y C) :
    Y^125 < t ∧ t ≤ Y^126 := by
  obtain ⟨_,hl,hu⟩ := tip_mem.mp ht
  refine ⟨(Nat.le_mul_of_pos_left _ hc).trans_lt hl,
    hu.trans ((Nat.mul_le_mul_right _ hs).trans_eq ?_)⟩
  exact (pow_succ' Y 125).symm

theorem start_bounds (hy : 2 ≤ Y) (hc : 0 < C) (hs : 2*C ≤ Y) (l : Levels j k)
    (hm : u ∈ starts Y C j) :
    Y^(125+j) ≤ u ∧ u ≤ Y^(127+j) ∧ 0 < u ∧ u ≤ Y^623 := by
  obtain ⟨t,ht,r,hr,rfl⟩ := mem_addBand.mp hm
  obtain ⟨htl,htu⟩ := tip_bounds hy hc hs ht
  obtain ⟨hrp,hrl,hru⟩ := mem_band.mp hr
  have hu : t*r ≤ Y^(127+j) :=
    (Nat.mul_le_mul htu hru).trans_eq (by rw [← pow_add, show 126+(j+1) = 127+j by omega])
  exact ⟨by rw [pow_add]; exact Nat.mul_le_mul htl.le hrl.le, hu,
    Nat.mul_pos (tip_mem.mp ht).1.pos hrp.pos,
    hu.trans (Nat.pow_le_pow_right (by omega) (by have := l.jhi; omega))⟩

theorem end_mem (hu : 0 < u) :
    p ∈ ends Y u ↔ p.Prime ∧ Y^1994 < u*p ∧ u*p ≤ Y^1995 := by
  rw [ends, mem_moving (by positivity), div_lt_iff₀ (by positivity),
    div_mul_eq_mul_div, le_div_iff₀ (by positivity), ← pow_succ, mul_comm (p:ℝ)]
  norm_cast

theorem end_bounds (hy : 2 ≤ Y) (hc : 0 < C) (hs : 2*C ≤ Y) (l : Levels j k)
    (hu : u ∈ starts Y C j) (hp : p ∈ ends Y u) :
    p.Prime ∧ Y^k < p ∧ p ≤ Y^(k+4) ∧ u < p := by
  obtain ⟨hlo,hhi,hu0,huc⟩ := start_bounds hy hc hs l hu
  obtain ⟨hp,hp₁,hp₂⟩ := (end_mem hu0).mp hp
  have ht := l.total
  have hy0 : 0 < Y := by omega
  have hpl : Y^k < p := by
    by_contra! hx
    have hh := Nat.mul_le_mul hhi hx
    rw [← pow_add, show 127+j+k = 1994 by omega] at hh
    exact hp₁.not_ge hh
  have hpu : p ≤ Y^(k+4) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hy0 (n := 125+j))
    rw [← pow_add, show 125+j+(k+4) = 1996 by omega]
    exact (Nat.mul_le_mul_right _ hlo).trans (hp₂.trans (Nat.pow_le_pow_right hy0 (by decide)))
  have hk := l.klo
  exact ⟨hp, hpl, hpu, (huc.trans (Nat.pow_le_pow_right hy0 (by omega))).trans_lt hpl⟩

theorem all_mass (h : PrimeSupply Y) (hy : 2 ≤ Y) (hc : 0 < C) (hs : 2*C ≤ Y)
    (l : Levels j k) :
    (1/(10000*log Y)) * smallC * smallC ≤ mass (allDivs Y C j) := by
  have hy0 : 0 < Y := by omega
  have hy' : (1:ℝ) < Y := by exact_mod_cast hy
  have hlog := log_pos hy'
  have htip : 1/(10000 * log Y) ≤ mass (tips Y C) := by
    apply h
    · exact_mod_cast (Nat.le_self_pow (by decide : 125 ≠ 0) Y).trans
        (Nat.le_mul_of_pos_left _ hc)
    · rw [← mul_assoc]
      have hnat : 2*C*Y^125 ≤ Y^2000 :=
        (Nat.mul_le_mul_right _ hs).trans
          ((pow_succ' Y 125).symm.le.trans (Nat.pow_le_pow_right hy0 (by decide)))
      exact_mod_cast hnat
  have hstart : 1/(10000 * log Y) * smallC ≤ mass (starts Y C j) := by
    rw [starts, mass_addBand (by
      intro t ht
      have := l.jlo
      exact ⟨(tip_mem.mp ht).1.pos, (tip_bounds hy hc hs ht).2.trans
        (Nat.pow_le_pow_right hy0 (by omega))⟩)]
    have := l.jlo
    have := l.jhi
    exact mul_le_mul htip (h.band_lower hy (by omega) (Nat.lt_succ_self j) (by omega))
      smallC_pos.le ((by positivity : 0 ≤ 1/(10000*log Y)).trans htip)
  have hends (u : ℕ) (hu : u ∈ starts Y C j) : smallC ≤ mass (ends Y u) := by
    obtain ⟨_,_,hu0,huu⟩ := start_bounds hy hc hs l hu
    apply moving_lower h hy
    · rw [le_div_iff₀ (by positivity)]
      have hnat : Y*u ≤ Y^1994 := (Nat.mul_le_mul_left Y huu).trans
        ((pow_succ' Y 623).symm.le.trans (Nat.pow_le_pow_right hy0 (by decide)))
      exact_mod_cast hnat
    · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have hnat : Y^1994*Y ≤ Y^2000*u := (pow_succ Y 1994).symm.le.trans
        ((Nat.pow_le_pow_right hy0 (by decide : 1995 ≤ 2000)).trans (Nat.le_mul_of_pos_right _ hu0))
      exact_mod_cast hnat
  unfold allDivs
  rw [mass_appendPrimes _ _ (fun u hu => (start_bounds hy hc hs l hu).2.2.1)
    (fun u hu p hp => ⟨(end_bounds hy hc hs l hu hp).1, (end_bounds hy hc hs l hu hp).2.2.2⟩)]
  refine (mul_le_mul_of_nonneg_right hstart smallC_pos.le).trans ?_
  rw [mass, sum_mul]
  exact sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hends u hu) (by positivity)

end EU6.SupplyAux
