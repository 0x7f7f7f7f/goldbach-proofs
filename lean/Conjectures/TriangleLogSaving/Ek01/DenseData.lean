import Mathlib.Data.Nat.Prime.Factorial
import Conjectures.TriangleLogSaving.Ek01.Products
import Conjectures.TriangleLogSaving.Ek01.Scale

open Finset Filter Real
noncomputable section
namespace EK01


variable {Y Z d P a b : ℕ} {S : Finset ℕ}

theorem dense_info (hy : 2 ≤ Y) (ha : 520 ≤ a) (ha' : a ≤ 600)
    (hb : 1376 ≤ b) (hb' : b ≤ 1456) (he : a+b = 1976)
    (m : ℕ) (hm : m ∈ products Y {1} a b) :
    Y^1976 < m ∧ m ≤ Y^1984 ∧ ∀ p : ℕ, p.Prime → p ∣ m → Y^500 < p := by
  have h := RangeData.dense hy ha ha' hb hb' he
  refine ⟨(h.odd_size hm).2.1,?_⟩
  obtain ⟨t,ht,r,hr,q,hq,rfl⟩ := mem_products.mp hm
  rw [mem_singleton.mp ht,one_mul]
  obtain ⟨pr,lr,ur⟩ := mem_band.mp hr
  obtain ⟨pq,lq,uq⟩ := mem_band.mp hq
  constructor
  · have hh := Nat.mul_le_mul ur uq
    rw [← pow_add,show a+4+(b+4) = 1984 by omega] at hh
    exact hh
  intro p pp hp
  rcases pp.dvd_mul.mp hp with hp|hp
  · rw [(Nat.prime_dvd_prime_iff_eq pp pr).mp hp]
    exact powBelow lr hy (by omega)
  · rw [(Nat.prime_dvd_prime_iff_eq pp pq).mp hp]
    exact powBelow lq hy (by omega)

theorem mults_unit {P : ℕ} [Fact P.Prime] {S : Finset ℕ} {x : ZMod P}
    (h : 0 < mults S x) : 1 ≤ mults S x := by
  obtain ⟨b,hb,h1,h2⟩ := mults_mem_iff.mp h
  rw [mults, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact Nat.one_le_cast.mpr (card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,h1,h2⟩⟩)

theorem RangeData.major [Fact P.Prime] (h : RangeData Y S a b)
    (hp : P ≤ Y^2001) (x : ZMod P) :
    mults (products Y S a b) x ≤ mults S x := by
  by_cases hv : 0 < mults (products Y S a b) x
  · obtain ⟨m,hm,hz,hdiv⟩ := mults_mem_iff.mp hv
    obtain ⟨t,ht,r,_,p,_,rfl⟩ := mem_products.mp hm
    exact (h.le_one hp x).trans (mults_unit (mults_mem_iff.mpr
      ⟨t,ht,hz,dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right t r) p) hdiv⟩))
  · exact (le_of_not_gt hv).trans (mults_nonneg _ _)

theorem mass_single : mass {1} = 1 := by simp [mass]

theorem AuxDiv.coprimeQ {t : ℕ} (h : AuxDiv Y t) (s : Scale Y Z d P) :
    t.Coprime Q := by
  by_contra hne
  obtain ⟨p,hp,ht,hq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hne
  have hl : 105 ≤ Y^52 := ((by decide : 105 ≤ 200).trans s.ybig).trans
    (Nat.le_self_pow (by decide) _)
  exact (h.large p hp ht).not_ge (((hp.dvd_factorial).mp hq).trans hl)

theorem RangeData.prime_size (h : RangeData Y S a b) (s : Scale Y Z d P)
    {A : ℕ} (ha : A ≤ Z) :
    ∀ m ∈ products Y S a b, m.Coprime Q ∧ 16*Q*A*m ≤ Y^2000 := by
  intro m hm
  refine ⟨?_, s.rangeSize ha (h.odd_size hm).2.2⟩
  obtain ⟨t,ht,r,hr,p,hp,rfl⟩ := mem_products.mp hm
  have hc {j q : ℕ} (hj : 0 < j) (hq : q ∈ band Y j (j+4)) : q.Coprime Q := by
    obtain ⟨pr,low,_⟩ := mem_band.mp hq
    apply pr.coprime_iff_not_dvd.mpr
    rw [Q,pr.dvd_factorial]
    exact not_le.mpr (lt_trans (lt_of_le_of_lt (by decide : 105 ≤ 199)
      (show 199 < Y by have := s.ybig; omega)) ((Nat.le_self_pow hj.ne' Y).trans_lt low))
  exact (((h.aux _ ht).coprimeQ s).mul_left (hc (by have := h.rmin; omega) hr)).mul_left
    (hc (by have := h.pmin; omega) hp)

end EK01
