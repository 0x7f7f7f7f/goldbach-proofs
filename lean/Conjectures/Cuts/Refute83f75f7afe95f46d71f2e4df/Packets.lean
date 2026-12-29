import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.ThinBand

open Finset Filter Real
noncomputable section
namespace EG02


/-- The auxiliary divisor is either 1 or the thin product. -/
structure AuxDiv (Y t : ℕ) : Prop where
  pos : 0 < t
  hi : t ≤ Y^126
  large : ∀ r : ℕ, r.Prime → r ∣ t → Y^52 < r

theorem AuxDiv.one {Y : ℕ} (hy : 2 ≤ Y) : AuxDiv Y 1 := by
  refine ⟨Nat.zero_lt_one, Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
  intro r pr hr
  exact (pr.ne_one (Nat.eq_one_of_dvd_one hr)).elim

theorem Thin.aux {Y d : ℕ} {D : Finset ℕ} (ht : Thin Y d D) (hd : d ≤ Y^126)
    {t : ℕ} (h : t ∈ D) : AuxDiv Y t := by
  obtain ⟨_,hu,i,j,hi,hj,h1,h2,rfl⟩ := ht.shape t h
  refine ⟨Nat.mul_pos hi.pos hj.pos,hu.trans hd,?_⟩
  intro r hr h
  rcases hr.dvd_mul.mp h with h|h
  · exact ((Nat.prime_dvd_prime_iff_eq hr hi).mp h).symm ▸ h1
  · exact ((Nat.prime_dvd_prime_iff_eq hr hj).mp h).symm ▸ (h1.trans h2)

theorem AuxDiv.odd {Y t : ℕ} (h : AuxDiv Y t) (hy : 2 ≤ Y) : Odd t := by
  apply Nat.not_even_iff_odd.mp
  intro hev
  have := h.large 2 Nat.prime_two (even_iff_two_dvd.mp hev)
  exact this.not_ge (hy.trans (Nat.le_self_pow (by decide : 52 ≠ 0) _))

theorem AuxDiv.cop {Y t h : ℕ} (ht : AuxDiv Y t) (hy : 2 ≤ Y)
    (hh : 0 < h) (hs : h ≤ Y^25) : t.Coprime h := by
  by_contra hc
  obtain ⟨p,hp,h1,h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  exact (ht.large p hp h1).not_ge
    ((Nat.le_of_dvd hh h2).trans (hs.trans (Nat.pow_le_pow_right (Nat.zero_lt_two.trans_le hy) (by decide))))

/-- Separation of the large prime, the medium prime, and the residual multiplier. -/
structure Packet (Y t r p h : ℕ) : Prop where
  base : AuxDiv Y t
  rp : r.Prime
  rlo : Y^400 < r
  rhi : r ≤ Y^604
  pp : p.Prime
  plo : Y^1376 < p
  hpos : 0 < h
  hhi : h ≤ Y^25

theorem powUp {x y n m : ℕ} (h : x ≤ y^n) (hy : 2 ≤ y) (hle : n ≤ m) :
    x ≤ y^m := h.trans (Nat.pow_le_pow_right (Nat.zero_lt_two.trans_le hy) hle)

theorem powBelow {x y n m : ℕ} (h : y^n < x) (hy : 2 ≤ y) (hle : m ≤ n) :
    y^m < x := (Nat.pow_le_pow_right (Nat.zero_lt_two.trans_le hy) hle).trans_lt h

namespace Packet
variable {Y t r p h t' r' p' h' : ℕ}

theorem small (u : Packet Y t r p h) (hy : 2 ≤ Y) : t * h ≤ Y^400 := by
  have hu := Nat.mul_le_mul u.base.hi u.hhi
  rw [← pow_add] at hu
  exact powUp hu hy (by decide)

theorem smaller (u : Packet Y t r p h) (hy : 2 ≤ Y) : t * r * h ≤ Y^1376 := by
  have hu := Nat.mul_le_mul (Nat.mul_le_mul u.base.hi u.rhi) u.hhi
  rw [← pow_add, ← pow_add] at hu
  exact powUp hu hy (by decide)

theorem unique (hy : 2 ≤ Y) (u : Packet Y t r p h) (v : Packet Y t' r' p' h')
    (he : (t*r*p)*h = (t'*r'*p')*h') : t*r*p = t'*r'*p' := by
  have hp : p = p' := by
    have hd : p ∣ t'*r'*h'*p' := by
      rw [mul_right_comm _ h' p', ← he]
      exact dvd_mul_of_dvd_left (dvd_mul_left p _) _
    rcases u.pp.dvd_mul.mp hd with hd|hd
    · exact ((u.plo.trans_le (Nat.le_of_dvd
        (Nat.mul_pos (Nat.mul_pos v.base.pos v.rp.pos) v.hpos) hd)).not_ge (v.smaller hy)).elim
    · exact (Nat.prime_dvd_prime_iff_eq u.pp v.pp).mp hd
  subst p'
  rw [mul_right_comm _ p h, mul_right_comm _ p h'] at he
  have he1 := Nat.eq_of_mul_eq_mul_right u.pp.pos he
  rw [mul_right_comm _ r h, mul_right_comm _ r' h'] at he1
  have hr : r = r' := by
    have hd : r ∣ t'*h'*r' := he1 ▸ dvd_mul_left r _
    rcases u.rp.dvd_mul.mp hd with hd|hd
    · exact ((u.rlo.trans_le (Nat.le_of_dvd (Nat.mul_pos v.base.pos v.hpos) hd)).not_ge
        (v.small hy)).elim
    · exact (Nat.prime_dvd_prime_iff_eq u.rp v.rp).mp hd
  subst r'
  have he2 := Nat.eq_of_mul_eq_mul_right u.rp.pos he1
  have hd1 := (u.base.cop hy v.hpos v.hhi).dvd_of_dvd_mul_right (show t ∣ t'*h' by
    rw [← he2];exact dvd_mul_right _ _)
  have hd2 := (v.base.cop hy u.hpos u.hhi).dvd_of_dvd_mul_right (show t' ∣ t*h by
    rw [he2];exact dvd_mul_right _ _)
  rw [Nat.dvd_antisymm hd1 hd2]

end Packet

theorem mults_nonneg {P : ℕ} [Fact P.Prime] (S : Finset ℕ) (x : ZMod P) :
    0 ≤ mults S x := by
  unfold mults
  exact sum_nonneg fun _ _ => by split <;> norm_num

theorem mults_mem_iff {P : ℕ} [Fact P.Prime] {S : Finset ℕ} {x : ZMod P} :
    0 < mults S x ↔ ∃ b ∈ S, x.val ≠ 0 ∧ b ∣ x.val := by
  rw [mults, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.cast_pos, card_pos]
  exact ⟨fun ⟨a,ha⟩ => ⟨a,(mem_filter.mp ha).1,(mem_filter.mp ha).2⟩,
    fun ⟨a,h1,h2⟩ => ⟨a,mem_filter.mpr ⟨h1,h2⟩⟩⟩

theorem mults_le_one {Y P : ℕ} [Fact P.Prime] (hy : 2 ≤ Y) (S : Finset ℕ)
    (x : ZMod P) (hs : ∀ b ∈ S, x.val ≠ 0 → b ∣ x.val →
      ∃ t r p h, Packet Y t r p h ∧ t*r*p = b ∧ b*h = x.val) :
    mults S x ≤ 1 := by
  rw [mults, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.cast_le_one]
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha,h1,h2⟩ := mem_filter.mp ha
  obtain ⟨hb,h3,h4⟩ := mem_filter.mp hb
  obtain ⟨t,r,p,h,u,rfl,he⟩ := hs a ha h1 h2
  obtain ⟨t',r',p',h',v,rfl,he'⟩ := hs b hb h3 h4
  exact Packet.unique hy u v (he.trans he'.symm)

end EG02
