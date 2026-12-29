import Conjectures.TriangleLogSaving.Hd04.Cells
import Conjectures.TriangleLogSaving.Hd04.HBDef

open Finset
noncomputable section
namespace HD04
variable {Y Z z d i j a b c e m H R : ℕ} {D : Finset ℕ}

namespace Part
variable {S : Finset ℕ}

theorem small_part (x : Part Y S a b m) : x.t*x.h ∣ m :=
  ⟨x.r*x.p, x.value.symm.trans (by ring)⟩

theorem rough (x : Part Y S a b m) (hy : 2 ≤ Y)
    {p : ℕ} (hp : p.Prime) (hpy : p ≤ Y) (hn : ¬p ∣ x.t*x.h) : ¬p ∣ m := by
  have he : m = x.t*x.h*(x.r*x.p) := x.value.symm.trans (by ring)
  rw [he]
  intro hd
  rcases hp.dvd_mul.mp ((hp.dvd_mul.mp hd).resolve_left hn) with h|h
  · have he := (Nat.prime_dvd_prime_iff_eq hp x.pkt.rp).mp h
    exact (powBelow x.pkt.rlo hy (by decide : 1 ≤ 400)).not_ge
      (he ▸ (by simpa using hpy : p ≤ Y^1))
  · have he := (Nat.prime_dvd_prime_iff_eq hp x.pkt.pp).mp h
    exact (powBelow x.pkt.plo hy (by decide : 1 ≤ 1376)).not_ge
      (he ▸ (by simpa using hpy : p ≤ Y^1))
end Part

namespace Cell

def profile (x : Cell Y Z z D) : HB.Profile :=
  (x.mid, x.A.h, x.B.h, x.C.h, x.E.h)

theorem profile_mem (x : Cell Y Z z D) : x.profile ∈ HB.box Y := by
  simp only [profile, HB.box, mem_product, mem_Icc]
  exact ⟨x.mid_bounds, ⟨x.A.pkt.hpos,x.A.pkt.hhi⟩, ⟨x.B.pkt.hpos,x.B.pkt.hhi⟩,
    ⟨x.C.pkt.hpos,x.C.pkt.hhi⟩,x.E.pkt.hpos,x.E.pkt.hhi⟩

theorem small_factors (x : Cell Y Z z D) :
    x.row*x.A.h ∣ x.u ∧ x.col*x.B.h ∣ x.v ∧
      x.C.h ∣ third z x.u x.v ∧ x.E.h ∣ fourth z x.u x.v := by
  refine ⟨x.A.small_part, x.B.small_part, ?_, ?_⟩
  · simpa only [mem_singleton.mp x.C.ht,one_mul] using x.C.small_part
  · simpa only [mem_singleton.mp x.E.ht,one_mul] using x.E.small_part

theorem no_small (x : Cell Y Z z D) (hy : 2 ≤ Y)
    {p : ℕ} (hp : p.Prime) (hpy : p ≤ Y)
    (hn : ¬ p ∣ x.row*x.A.h*(x.col*x.B.h)*x.C.h*x.E.h) :
    ¬ p ∣ x.u ∧ ¬ p ∣ x.v ∧ ¬ p ∣ third z x.u x.v ∧ ¬ p ∣ fourth z x.u x.v := by
  have h : ¬p ∣ x.row*x.A.h ∧ ¬p ∣ x.col*x.B.h ∧ ¬p ∣ x.C.h ∧ ¬p ∣ x.E.h := by
    rw [hp.dvd_mul,hp.dvd_mul,hp.dvd_mul] at hn
    tauto
  refine ⟨x.A.rough hy hp hpy h.1,x.B.rough hy hp hpy h.2.1,
    x.C.rough hy hp hpy ?_, x.E.rough hy hp hpy ?_⟩
  · rw [mem_singleton.mp x.C.ht, one_mul]; exact h.2.2.1
  · rw [mem_singleton.mp x.E.ht, one_mul]; exact h.2.2.2

theorem inside (x : Cell Y Z z D) (hy : 2 ≤ Y) (hcl : x.Clean H R)
    (hf : x.profile = (m,a,b,c,e)) (hi : x.row = i) (hj : x.col = j) :
    x.pt.1 ≤ 10*Y^2000 ∧ m = 3*x.pt.1 + z*x.pt.2 ∧ Nat.gcd x.pt.1 x.pt.2 ≤ H ∧
    i*a ∣ x.pt.1 ∧ j*b ∣ x.pt.2 ∧ c ∣ 3*x.pt.1+(z-1)*x.pt.2 ∧ e ∣ 2*x.pt.1+z*x.pt.2 ∧
    ∀ p : ℕ, p.Prime → p ≤ Y → ¬ p ∣ i*a*(j*b)*c*e →
      ¬ p ∣ x.pt.1 ∧ ¬ p ∣ x.pt.2 ∧ ¬ p ∣ 3*x.pt.1+(z-1)*x.pt.2 ∧ ¬ p ∣ 2*x.pt.1+z*x.pt.2 := by
  simp only [profile,Prod.mk.injEq] at hf
  rcases hf with ⟨rfl,rfl,rfl,rfl,rfl⟩
  subst i j
  obtain ⟨h₁,h₂,h₃,h₄⟩ := x.small_factors
  exact ⟨x.fr.ub.2.trans (Nat.mul_le_mul_right _ (by decide)),rfl,hcl.1,h₁,h₂,h₃,h₄,
    fun _ hp hp' => x.no_small hy hp hp'⟩

theorem divisor_size (hy : 2 ≤ Y) (hd : d ≤ Y^126) (h : Thin Y d D)
    (hi : i ∈ D) (hj : j ∈ D) (hf : (m,a,b,c,e) ∈ HB.box Y) :
    0 < i*a*(j*b)*c*e ∧ i*a*(j*b)*c*e ≤ Y^2000 := by
  simp only [HB.box, mem_product, mem_Icc] at hf
  obtain ⟨_,⟨ha,ha'⟩,⟨hb,hb'⟩,⟨hc,hc'⟩,he,he'⟩ := hf
  obtain ⟨_,hi',pi⟩ := h.shape i hi
  obtain ⟨_,hj',pj⟩ := h.shape j hj
  have hs := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (hi'.trans hd) ha') (Nat.mul_le_mul (hj'.trans hd) hb')) hc') he'
  simp only [← pow_add] at hs
  exact ⟨Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos pi.pos ha)
    (Nat.mul_pos pj.pos hb)) hc) he, powUp hs hy (by decide)⟩

end Cell
end HD04
