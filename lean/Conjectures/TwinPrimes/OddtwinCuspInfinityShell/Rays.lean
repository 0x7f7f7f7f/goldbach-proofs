import Conjectures.TwinPrimes.OddtwinCuspInfinityShell.AtInfinity

-- SPDX-License-Identifier: Apache-2.0

open Polynomial Finset CuspWindow DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
noncomputable section

namespace Shell

variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R)

open DSWBlock.Arr hiding map_mul map_one

def onRay (A : Arr R) (z : R × R) : Prop := IsCoprime z.1 z.2 ∧ z.1*A.c = z.2*A.d

def ray (A : Arr R) : Vec R :=
  WithLp.toLp 2 fun z => if onRay A z then 1 else 0

lemma ray_apply (A : Arr R) (z : R × R) : ray A z = if onRay A z then 1 else 0 := rfl

lemma ray_good (A : Arr R) : Regular (ray A) := by
  constructor
  · intro u x y
    rw [ray_apply, ray_apply]
    refine if_congr ?_ rfl rfl
    simp only [onRay, prim_scale u.isUnit, mul_assoc, u.isUnit.mul_right_inj]
  · intro x y h
    exact ite_eq_right (fun h' : onRay A (x,y) => h h'.1)

lemma coprime_row {A : Arr R} (ha : A.det = 1) : IsCoprime A.d A.c :=
  ⟨A.a, -A.b,by simpa only [Arr.det, neg_mul, sub_eq_add_neg] using ha⟩

lemma ray_sum {A : Arr R} (ha : A.det = 1) (f : R × R → ℂ)
    (hf : ∀ r : R, IsUnit r → f (r*A.d, r*A.c) = f (A.d,A.c)) :
    (∑ z ∈ univ.filter (onRay A), f z) = (copies R : ℂ) * f (A.d,A.c) := by
  rw [copies, Complex.ofReal_natCast, ← nsmul_eq_mul, ← sum_const]
  symm
  refine sum_bij (fun r _ => (r*A.d,r*A.c)) ?_ ?_ ?_ ?_
  · intro r hr
    have hu := (mem_filter.mp hr).2
    exact mem_filter.mpr ⟨mem_univ _,(prim_scale hu).mpr (coprime_row ha),by ring⟩
  · intro r _ t _ he
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    dsimp at hx hy
    unfold Arr.det at ha
    linear_combination A.a*hx - A.b*hy + (t-r)*ha
  · rintro ⟨x,y⟩ hz
    obtain ⟨hc,he⟩ := (mem_filter.mp hz).2
    change x * A.c = y * A.d at he
    let r := x*A.a - y*A.b
    unfold Arr.det at ha
    have h1 : r * A.d = x := by
      dsimp [r]
      linear_combination x*ha + A.b*he
    have h2 : r * A.c = y := by
      dsimp [r]
      linear_combination y*ha + A.a*he
    have hu : IsUnit r := by
      obtain ⟨a,b,h⟩ := hc
      change a*x+b*y=1 at h
      apply IsUnit.of_mul_eq_one (b := a*A.d+b*A.c)
      rw [mul_add, mul_left_comm r a, mul_left_comm r b, h1, h2, h]
    exact ⟨r,mem_filter.mpr ⟨mem_univ _,hu⟩,Prod.ext h1 h2⟩
  · intro r hr
    exact (hf r (mem_filter.mp hr).2).symm

lemma ray_total {A : Arr R} (ha : A.det = 1) : total (ray A) = (copies R : ℂ) := by
  have h := ray_sum ha (fun _ => 1) (by intros; rfl)
  simpa only [Plane.total_def, ray_apply, sum_filter, mul_one] using h

lemma ray_inner {A : Arr R} (ha : A.det = 1) {F : Vec R} (hf : hom F) :
    ⟪ray A, F⟫_ℂ = (copies R:ℂ) * F (A.d,A.c) := by
  rw [PiLp.inner_apply, ← ray_sum ha (fun z => F z) (fun _ h => hf.scaled h _ _), sum_filter]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : onRay A z <;> simp [ray_apply,h]

lemma ray_pair {A : Arr R} (ha : A.det = 1) (B : Arr R) :
    ⟪ray A,ray B⟫_ℂ = (copies R:ℂ) * if (A*B.adj).c = 0 then 1 else 0 := by
  have hh : onRay B (A.d,A.c) ↔ (A*B.adj).c = 0 := by
    simp only [onRay, coprime_row ha, true_and, mul_c, adj, mul_neg, ← sub_eq_add_neg,
      sub_eq_zero, eq_comm]
  rw [ray_inner ha (ray_good B).scale, ray_apply]
  simp only [hh]

lemma ray_upper (A : Arr R) (t : R) : ray (A*upper t) = T (-t) (ray A) := by
  refine PiLp.ext fun ⟨x,y⟩ => ?_
  rw [T_eval, ray_apply, ray_apply]
  have he : onRay (A*upper t) (x,y) ↔ onRay A (x+(-t)*y,y) := by
    simp only [onRay, prim_T, mul_c,mul_d,upper,mul_zero,mul_one,add_zero]
    constructor
    · rintro ⟨h,e⟩
      exact ⟨h,by linear_combination e⟩
    · rintro ⟨h,e⟩
      exact ⟨h,by linear_combination e⟩
  exact if_congr he rfl rfl

lemma ray_turn (A : Arr R) : ray (A*turn.adj) = W (ray A) := by
  refine PiLp.ext fun ⟨x,y⟩ => ?_
  rw [W_eval, ray_apply, ray_apply]
  have he : onRay (A*turn.adj) (x,y) ↔ onRay A (-y,x) := by
    simp [onRay,adj,turn,prim_W,eq_comm]
    intro _
    constructor <;> intro e <;> linear_combination e
  exact if_congr he rfl rfl

def diagNeg (u : Kˣ) : Arr K := ⟨-(u:K),0,0,-(↑u⁻¹:K)⟩

lemma ray_diag (A : Arr R) (u : Kˣ) :
    ray (A * ((diagNeg u).map C).map π) = D π (u*u) (ray A) := by
  refine PiLp.ext fun ⟨x,y⟩ => ?_
  rw [D_eval,ray_apply,ray_apply]
  let t := π (kc u)
  let l := π (kc u⁻¹)
  have ht : IsUnit t := unit_kc π _
  have hl : t*l = 1 := by simpa only [mul_one] using kc_cancel π u 1
  have he : onRay (A*((diagNeg u).map C).map π) (x,y) ↔
      onRay A (π (kc (u*u))*x,y) := by
    rw [kc_prod, map_mul]
    simp only [onRay,mul_c,mul_d,diagNeg,Arr.map,map_neg,map_zero,mul_zero,zero_add,add_zero,
      mul_neg, neg_inj]
    change (IsCoprime x y ∧ x*(A.c*t) = y*(A.d*l)) ↔
           (IsCoprime (t*t*x) y ∧ t*t*x*A.c = y*A.d)
    rw [IsCoprime.mul_left_iff, and_iff_right (regular_unit (ht.mul ht)).symm]
    refine and_congr_right' ?_
    rw [← ht.mul_right_inj]
    have hh : t*(y*(A.d*l))=y*A.d := by
      calc
        _ = y*A.d*(t*l) := by ring
        _ = _ := by rw [hl,mul_one]
    rw [hh, show t*(x*(A.c*t))=t*t*x*A.c by ring]
  exact if_congr he rfl rfl

end Shell
