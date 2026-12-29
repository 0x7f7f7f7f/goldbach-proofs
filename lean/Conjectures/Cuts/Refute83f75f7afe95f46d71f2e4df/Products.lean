import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.Packets

open Finset Filter Real
noncomputable section
namespace EG02


def products (Y : ℕ) (S : Finset ℕ) (a b : ℕ) : Finset ℕ :=
  addBand (addBand S Y a (a+4)) Y b (b+4)

theorem mem_products {Y a b m : ℕ} {S : Finset ℕ} :
    m ∈ products Y S a b ↔ ∃ t ∈ S, ∃ r ∈ band Y a (a+4),
      ∃ p ∈ band Y b (b+4), t*r*p = m := by
  rw [products, mem_addBand]
  constructor
  · rintro ⟨x,hx,p,hp,rfl⟩
    obtain ⟨t,ht,r,hr,rfl⟩ := mem_addBand.mp hx
    exact ⟨t,ht,r,hr,p,hp,rfl⟩
  · rintro ⟨t,ht,r,hr,p,hp,rfl⟩
    exact ⟨t*r,mem_addBand.mpr ⟨t,ht,r,hr,rfl⟩,p,hp,rfl⟩

structure RangeData (Y : ℕ) (S : Finset ℕ) (a b : ℕ) : Prop where
  hy : 2 ≤ Y
  rmin : 400 ≤ a
  rmax : a+4 ≤ 604
  pmin : 1376 ≤ b
  pmax : b+4 ≤ 1460
  aux : ∀ t ∈ S, AuxDiv Y t
  lo : ∀ t ∈ S, Y^1976 ≤ t * Y^a * Y^b
  hi : ∀ t ∈ S, t * Y^(a+4) * Y^(b+4) ≤ Y^1990

namespace RangeData
variable {Y a b d : ℕ} {S : Finset ℕ}

theorem dense (hy : 2 ≤ Y) (_ha : 520 ≤ a) (_ha' : a ≤ 600)
    (hb : 1376 ≤ b) (hb' : b ≤ 1456) (he : a+b = 1976) :
    RangeData Y {1} a b := by
  refine ⟨hy,by omega,by omega,hb,by omega,?_,?_,?_⟩
  · intro t ht
    rw [mem_singleton.mp ht]
    exact AuxDiv.one hy
  · intro t ht
    rw [mem_singleton.mp ht,one_mul,← pow_add,he]
  · intro t ht
    rw [mem_singleton.mp ht,one_mul,← pow_add]
    gcongr
    omega

theorem sparse (hy : 2 ≤ Y) (hl : 2*Y^125 ≤ d) (hu : d ≤ Y^126)
    (ht : Thin Y d S) (ha : 400 ≤ a) (ha' : a ≤ 480)
    (hb : 1376 ≤ b) (_hb' : b ≤ 1456) (he : a+b = 1856) :
    RangeData Y S a b := by
  refine ⟨hy,ha,by omega,hb,by omega,fun _ h => ht.aux hu h,?_,?_⟩
  · intro t h
    have hp : Y^125 ≤ t := (Nat.le_of_mul_le_mul_left (hl.trans (ht.shape t h).1.le) (by decide))
    calc
      Y^1976 ≤ Y^(125+a+b) := by gcongr; omega
      _ = Y^125 * Y^a * Y^b := by rw [pow_add, pow_add]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp)
  · intro t h
    have hp := (ht.shape t h).2.1.trans hu
    calc
      _ ≤ Y^126 * Y^(a+4) * Y^(b+4) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp)
      _ = Y^1990 := by rw [← pow_add, ← pow_add, show 126+(a+4)+(b+4) = 1990 by omega]

variable (u : RangeData Y S a b)
include u

theorem bounds {t r p : ℕ} (ht : t ∈ S)
    (hr : r ∈ band Y a (a+4)) (hp : p ∈ band Y b (b+4)) :
    Y^1976 < t*r*p ∧ t*r*p ≤ Y^1990 := by
  obtain ⟨pr,lr,ur⟩ := mem_band.mp hr
  obtain ⟨pp,lp,up⟩ := mem_band.mp hp
  have ht' := (u.aux t ht).pos
  constructor
  · refine (u.lo t ht).trans_lt ?_
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left t lr.le))
      ((Nat.mul_lt_mul_left (Nat.mul_pos ht' pr.pos)).mpr lp)
  · exact (Nat.mul_le_mul (Nat.mul_le_mul_left t ur) up).trans (u.hi t ht)

theorem packet {t r p h : ℕ} (ht : t ∈ S)
    (hr : r ∈ band Y a (a+4)) (hp : p ∈ band Y b (b+4))
    (hh : 0 < h) (hu : t*r*p*h ≤ Y^2001) :
    Packet Y t r p h := by
  obtain ⟨pr,lr,ur⟩ := mem_band.mp hr
  obtain ⟨pp,lp,up⟩ := mem_band.mp hp
  have hy := Nat.zero_lt_two.trans_le u.hy
  have hl := (u.bounds ht hr hp).1
  refine ⟨u.aux t ht,pr,powBelow lr u.hy u.rmin,
    powUp ur u.hy u.rmax,pp,
    powBelow lp u.hy u.pmin,hh,?_⟩
  have hpow (m : ℕ) : 0 < Y^m := Nat.pow_pos hy
  apply Nat.le_of_mul_le_mul_left _ (hpow 1976)
  rw [← pow_add, show 1976+25 = 2001 by rfl]
  exact (Nat.mul_le_mul_right h hl.le).trans hu

theorem odd_size {m : ℕ} (hm : m ∈ products Y S a b) :
    Odd m ∧ Y^1976 < m ∧ m ≤ Y^1990 := by
  obtain ⟨t,ht,r,hr,p,hp,rfl⟩ := mem_products.mp hm
  have hr2 : 2 < r := (u.hy.trans (Nat.le_self_pow (by have := u.rmin;omega) _)).trans_lt
    (mem_band.mp hr).2.1
  have hp2 : 2 < p := (u.hy.trans (Nat.le_self_pow (by have := u.pmin;omega) _)).trans_lt
    (mem_band.mp hp).2.1
  exact ⟨(((u.aux t ht).odd u.hy).mul ((mem_band.mp hr).1.odd_of_ne_two hr2.ne')).mul
    ((mem_band.mp hp).1.odd_of_ne_two hp2.ne'),u.bounds ht hr hp⟩

theorem mass_lower (hs : PrimeSupply Y) :
    mass S * smallC * smallC ≤ mass (products Y S a b) := by
  have hy := Nat.zero_lt_two.trans_le u.hy
  have h1 : ∀ i ∈ S, 0 < i ∧ i ≤ Y^a := by
    intro i hi
    exact ⟨(u.aux i hi).pos,(u.aux i hi).hi.trans
      (Nat.pow_le_pow_right hy ((by decide : 126 ≤ 400).trans u.rmin))⟩
  have h2 : ∀ i ∈ addBand S Y a (a+4), 0 < i ∧ i ≤ Y^b := by
    intro i hi
    obtain ⟨t,ht,r,hr,rfl⟩ := mem_addBand.mp hi
    refine ⟨Nat.mul_pos (u.aux t ht).pos (mem_band.mp hr).1.pos,?_⟩
    have hb := Nat.mul_le_mul (u.aux t ht).hi (mem_band.mp hr).2.2
    rw [← pow_add] at hb
    exact hb.trans (Nat.pow_le_pow_right hy (by have := u.rmax; have := u.pmin;omega))
  rw [products, mass_addBand h2, mass_addBand h1]
  have h3 : 0 ≤ mass S := sum_nonneg (by intros;positivity)
  have h4 := smallC_pos
  have ha := u.rmin
  have hb := u.pmin
  have ha' := u.rmax
  have hb' := u.pmax
  have h5 := hs.band_lower u.hy (by omega : 1 ≤ a) (by omega : a < a+4) (by omega)
  have h6 := hs.band_lower u.hy (by omega : 1 ≤ b) (by omega : b < b+4) (by omega)
  exact mul_le_mul (mul_le_mul_of_nonneg_left h5 h3) h6 h4.le
    (mul_nonneg h3 (h4.le.trans h5))

theorem le_one {P : ℕ} [Fact P.Prime] (hp : P ≤ Y^2001) (x : ZMod P) :
    mults (products Y S a b) x ≤ 1 := by
  apply mults_le_one u.hy
  intro m hm hz hdiv
  obtain ⟨t,ht,r,hr,p,hpr,rfl⟩ := mem_products.mp hm
  obtain ⟨h,he⟩ := hdiv
  have hh : 0 < h := Nat.pos_of_ne_zero (by
    rintro rfl
    rw [mul_zero] at he
    exact hz he)
  exact ⟨t,r,p,h,u.packet ht hr hpr hh (he.symm ▸ (x.val_lt.le.trans hp)),rfl,he.symm⟩

end RangeData

end EG02
