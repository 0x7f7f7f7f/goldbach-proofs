import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace GaussianBealOdd
open Zsqrtd

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
abbrev G := GaussianInt
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def N (z : G) : ℕ := z.norm.natAbs

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem N_cast (z : G) : (N z : ℤ) = z.re ^ 2 + z.im ^ 2 := by
  unfold N
  rw [Int.natCast_natAbs, abs_of_nonneg (GaussianInt.norm_nonneg z), norm_def]
  ring

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
@[simp] theorem N_neg (a : G) : N (-a) = N a := by simp [N]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
@[simp] theorem N_mul (a b : G) : N (a*b) = N a * N b := by
  simp [N, Int.natAbs_mul]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
@[simp] theorem N_pow (a : G) (k : ℕ) : N (a^k) = N a ^ k := by
  have h : (a^k).norm = a.norm^k := map_pow (normMonoidHom (d := -1)) a k
  simp only [N, h, Int.natAbs_pow]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem nontrivial_iff (z : G) : 2 ≤ N z ↔ z ≠ 0 ∧ ¬IsUnit z := by
  have hz : N z = 0 ↔ z = 0 := by simp [N, GaussianInt.norm_eq_zero]
  have hu : N z = 1 ↔ IsUnit z := norm_eq_one_iff
  rw [Ne, ← hz, ← hu]
  omega

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def ram : G := ⟨1,1⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
structure Solution (a b c : G) (x y z : ℕ) : Prop where
  ha : 2 ≤ N a
  hb : 2 ≤ N b
  hc : 2 ≤ N c
  hx : 3 ≤ x
  hy : 3 ≤ y
  hz : 3 ≤ z
  ab : IsCoprime a b
  ac : IsCoprime a c
  bc : IsCoprime b c
  eqn : a^x + b^y = c^z

variable {a b c w X Y Z : G} {x y z : ℕ} {d e : ℤ}

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def Parallel (X Y : G) : Prop := X.re*Y.im=X.im*Y.re

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem int_norm (d : ℤ) : N (d:G)=d.natAbs^2 := by
  apply Int.ofNat_inj.mp
  rw [N_cast]
  simp [sq_abs]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem common (cop : IsCoprime X Y) (nz : X≠0) (h : Parallel X Y) :
    ∃ (w : G) (d e : ℤ), N w=1 ∧ X=(d:G)*w ∧ Y=(e:G)*w := by
  let d : ℤ := Int.gcd X.re X.im
  let r := Int.gcdA X.re X.im
  let s := Int.gcdB X.re X.im
  have bez : d=X.re*r+X.im*s := Int.gcd_eq_gcd_ab _ _
  let e := Y.re*r+Y.im*s
  obtain ⟨w,f⟩ := (Zsqrtd.intCast_dvd d X).mpr ⟨Int.gcd_dvd_left ..,Int.gcd_dvd_right ..⟩
  have t : (d:G)*Y=(e:G)*X := by
    unfold Parallel at h
    ext <;> simp [bez,e]
    · linear_combination -s*h
    · linear_combination r*h
  have m : (d:G)≠0 := left_ne_zero_of_mul (by rwa [←f])
  have g : Y=(e:G)*w := by
    apply mul_left_cancel₀ m
    rw [t,f];ring
  exact ⟨w,d,e,Zsqrtd.norm_eq_one_iff.mpr (cop.isUnit_of_dvd' ⟨d,by rw [f,mul_comm]⟩
    ⟨e,by rw [g,mul_comm]⟩),f,g⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem line (h : Solution a b c x y z) (v : Parallel (a^x) (b^y)) :
    ∃ (w : G) (d e : ℤ), N w=1 ∧ a^x=(d:G)*w ∧ b^y=(e:G)*w ∧ c^z=((d+e:ℤ):G)*w := by
  obtain ⟨w,d,e,u,r,s⟩ := common (h.ab.pow_left.pow_right)
    (pow_ne_zero x ((nontrivial_iff _).mp h.ha).1) v
  exact ⟨w,d,e,u,r,s,by rw [←h.eqn,r,s,Int.cast_add,add_mul]⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem length_eq (e : a^x=(d:G)*w) (u : N w=1) : N a^x=d.natAbs^2 := by
  rw [←N_pow,e,N_mul,u,mul_one,int_norm]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem odd_length (n : 2≤N a) (k : Odd x) (eq : N a^x=d.natAbs^2) :
    ∃ r : ℕ, 0<r ∧ d.natAbs=r^x := by
  obtain ⟨m,rfl⟩ := k
  have dvd : (N a^m)^2 ∣ d.natAbs^2 := by
    rw [←eq,pow_succ (N a) (2*m),←pow_mul,Nat.mul_comm m 2];exact dvd_mul_right _ _
  obtain ⟨r,u⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp dvd
  rw [u,mul_pow,pow_succ (N a) (2*m),←pow_mul,Nat.mul_comm m 2] at eq
  have p : 0<N a := by omega
  have g := Nat.eq_of_mul_eq_mul_left (show 0<N a^(2*m) by positivity) eq
  refine ⟨r,?_,?_⟩
  · by_contra! z
    rw [show r=0 by omega] at g
    norm_num at g;omega
  rw [u,g,pow_succ r (2*m),pow_mul]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem div_cast {p : ℕ} (h : p∣d.natAbs) : (p:G)∣(d:G)*w := by
  have v : (p:ℤ)∣d := by
    have t : (p:ℤ)∣(d.natAbs:ℤ) := by exact_mod_cast h
    simpa only [Int.natCast_natAbs,dvd_abs] using t
  apply dvd_mul_of_dvd_left
  exact_mod_cast ((Zsqrtd.intCast_dvd_intCast (d:=-1) (p:ℤ) d).mpr v)

end GaussianBealOdd
