import Conjectures.TriangleLogSaving.Hd01.Realization
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

-- Cells
section
open Finset Filter Real
noncomputable section
namespace HD01

/-- A single choice of factorization for each surviving pair. -/
structure Cell (Y Z z : ℕ) (D : Finset ℕ) where
  u : ℕ
  v : ℕ
  fr : Frame (Y^2000) Z z u v
  A : Part Y D 400 1456 u
  B : Part Y D 480 1376 v
  C : Part Y {1} 520 1456 (third z u v)
  E : Part Y {1} 600 1376 (fourth z u v)

namespace Cell
variable {Y Z z P d : ℕ} {D : Finset ℕ}

def pt (x : Cell Y Z z D) := (x.u,x.v)
def row (x : Cell Y Z z D) := x.A.t
def col (x : Cell Y Z z D) := x.B.t
def mid (x : Cell Y Z z D) := 3*x.u + z*x.v
def n (x : Cell Y Z z D) := center z x.u x.v
def topL (x : Cell Y Z z D) := 9*(z+2)*x.A.h
def topR (x : Cell Y Z z D) := 3*z*(z+2)*x.B.h

theorem n_eq (x : Cell Y Z z D) : x.n = 3*(z+2)*x.mid := rfl

theorem rowcol (x : Cell Y Z z D) : x.row ∈ D ∧ x.col ∈ D :=
  ⟨x.A.ht,x.B.ht⟩

theorem mid_bounds (x : Cell Y Z z D) :
    1 ≤ x.mid ∧ x.mid ≤ 10*Y^2000 := by
  have := x.fr.vb
  have := x.fr.ub
  have := x.fr.xpos
  unfold mid
  omega

theorem raw (x : Cell Y Z z D) :
    0 < x.pt.1 ∧ x.pt.1 ≤ 2*Y^2000 ∧ 0 < x.pt.2 ∧ x.pt.2 ≤ 2*Y^2000 ∧
    (∃ t ∈ D, t ∣ x.pt.1) ∧ (∃ s ∈ D, s ∣ x.pt.2) := by
  have u := x.fr.ub
  have v := x.fr.vrange
  have hp := x.fr.xpos
  have hz := x.fr.zmin
  have hv : 0 < x.v := Nat.pos_of_ne_zero fun h => by
    have := v.1
    rw [h,mul_zero] at this
    exact hp.not_ge this
  have hv' := (Nat.le_mul_of_pos_left x.v (by omega : 0 < Z)).trans v.2.1
  refine ⟨hp.trans_le u.1, u.2,hv,hv',⟨x.row,x.A.ht,?_⟩,⟨x.col,x.B.ht,?_⟩⟩
  · exact ⟨x.A.r*x.A.p*x.A.h, x.A.value.symm.trans (by unfold row; ring)⟩
  · exact ⟨x.B.r*x.B.p*x.B.h, x.B.value.symm.trans (by unfold col; ring)⟩

def Clean (H R : ℕ) (x : Cell Y Z z D) : Prop :=
  Nat.gcd x.u x.v ≤ H ∧
  ∀ p : ℕ, p.Prime → R ≤ p → p ≤ 4*R → ¬ p ∣ x.u ∧ ¬ p ∣ x.v

theorem cells [Fact P.Prime] (s : Sample Y Z d P z D) :
    ∃ S : Finset (Cell Y Z z D), Set.InjOn pt (↑S : Set (Cell Y Z z D)) ∧
      (threshold / Z) * (Y:ℝ)^4000 ≤ (S.card:ℝ) * (log Y)^2 := by
  classical
  let I := pool (P := P) Y Z z D
  have h (x : ↥I) : ∃ y : Cell Y Z z D, pt y = (x.val.1.val,x.val.2.val) := by
    obtain ⟨fr,⟨A⟩,⟨B⟩,⟨C⟩,⟨E⟩⟩ := s.extract x.val x.property
    exact ⟨⟨_,_,fr,A,B,C,E⟩,rfl⟩
  choose w hw using h
  have inj {i j : ↥I} (e : pt (w i) = pt (w j)) : i = j := by
    rw [hw, hw] at e
    exact Subtype.ext (Prod.ext (ZMod.val_injective P (Prod.mk.inj e).1)
      (ZMod.val_injective P (Prod.mk.inj e).2))
  let S := I.attach.image w
  have he : S.card = I.card := by
    unfold S
    rw [card_image_of_injective _ (show Function.Injective w from
      fun _ _ e => inj (congrArg pt e)),card_attach]
  refine ⟨S,?_,?_⟩
  · intro a ha b hb heq
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    exact congrArg w (inj heq)
  · rw [he,div_mul_eq_mul_div,div_le_iff₀ (by exact_mod_cast s.scale.zpos)]
    have hsize := s.size
    rw [Nat.cast_pow, ← pow_mul,show 2000*2 = 4000 by decide] at hsize
    exact hsize.trans_eq (by unfold I; ring)

end Cell
end HD01
end
end

-- HBDef
section
open Finset
namespace HD01.HB

abbrev Profile := ℕ × ℕ × ℕ × ℕ × ℕ

def box (Y : ℕ) : Finset Profile :=
  Icc 1 (10*Y^2000) ×ˢ Icc 1 (Y^25) ×ˢ Icc 1 (Y^25) ×ˢ Icc 1 (Y^25) ×ˢ Icc 1 (Y^25)

end HD01.HB
end

-- Profiles
section
open Finset
noncomputable section
namespace HD01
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
end HD01
end
end
