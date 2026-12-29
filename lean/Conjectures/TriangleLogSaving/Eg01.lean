import Mathlib

set_option maxHeartbeats 1200000 in
theorem Conjectures.TriangleLogSaving.Eg01 : (open scoped Classical in
∀ a b c d e f g h p q r s n : ℕ,
 Odd a → Odd b → Odd c → Odd d → Odd e → Odd f → Odd g → Odd h →
 p.Prime → q.Prime → r.Prime → s.Prime → p ≠ q → b < p →
 a*p+b*q=n → c*p+d*s=n → e*r+f*q=n → g*r+h*s=n →
let D : ℤ := (a:ℤ)*g*d*f - (b:ℤ)*c*e*h
(2*(n:ℤ) ∣ D) ∧ ∀ P : ℤ,
 (∃ Q R S : ℤ, (a:ℤ)*P+b*Q=n ∧ (c:ℤ)*P+d*S=n ∧
   (e:ℤ)*R+f*Q=n ∧ (g:ℤ)*R+h*S=n) ↔
 (P=p ∨ (D=0 ∧ ((b:ℤ) ∣ (a:ℤ)*(P-p)) ∧ ((d:ℤ) ∣ (c:ℤ)*(P-p)) ∧
   ((e:ℤ)*b ∣ (a:ℤ)*f*(P-p))))) := by
  classical
  intro a b c d e f g h p q r s n oa ob oc od oe of' og oh pp pq _ _ ne lt h1 h2 h3 h4 D
  have cp : Nat.Coprime n p := by
    rw [← h1,add_comm,Nat.coprime_add_mul_right_left]
    exact ((pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ob.pos lt)).mul_right
      ((Nat.coprime_primes pp pq).mpr ne)).symm
  have nb : (b:ℤ) ≠ 0 := by exact_mod_cast ob.pos.ne'
  have nd : (d:ℤ) ≠ 0 := by exact_mod_cast od.pos.ne'
  have nz : (e:ℤ) ≠ 0 := by exact_mod_cast oe.pos.ne'
  have A : (a:ℤ)*p+b*q=n := by exact_mod_cast h1
  have B : (c:ℤ)*p+d*s=n := by exact_mod_cast h2
  have C : (e:ℤ)*r+f*q=n := by exact_mod_cast h3
  have H : (g:ℤ)*r+h*s=n := by exact_mod_cast h4
  constructor
  · rw [← Int.odd_natCast] at oa ob oc od oe of' og oh
    have ev : Even D := (((oa.mul og).mul od).mul of').sub_odd (((ob.mul oc).mul oe).mul oh)
    let t : ℤ := (g:ℤ)*d*f - b*(e:ℤ)*h + (b:ℤ)*d*(e-g:ℤ)
    have te : Even t :=
      (((og.mul od).mul of').sub_odd ((ob.mul oe).mul oh)).add ((oe.sub_odd og).mul_left _)
    have dp : (p:ℤ) * D = (n:ℤ)*t := by
      dsimp only [D,t]
      linear_combination (g:ℤ)*d*f*A - (b:ℤ)*e*h*B - (b:ℤ)*d*g*C + (b:ℤ)*d*e*H
    obtain ⟨u,v,eq⟩ := cp.isCoprime
    obtain ⟨m,em⟩ := ev.two_dvd
    obtain ⟨l,el⟩ := te.two_dvd
    refine ⟨u*m+v*l,?_⟩
    calc
      D = (u*n+v*p)*D := by rw [eq,one_mul]
      _ = _ := by linear_combination u*(n:ℤ)*em + v*dp + v*(n:ℤ)*el
  intro P
  constructor
  · rintro ⟨Q,R,S,hA,hB,hC,hH⟩
    by_cases ep : P = (p:ℤ)
    · exact Or.inl ep
    have z : D*(P-p) = 0 := by
      dsimp only [D]
      linear_combination (g:ℤ)*d*f*(hA-A) - (b:ℤ)*e*h*(hB-B) -
        (b:ℤ)*d*g*(hC-C) + (b:ℤ)*d*e*(hH-H)
    refine Or.inr ⟨(mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr ep),
      ⟨q-Q,?_⟩,⟨s-S,?_⟩,⟨R-r,?_⟩⟩
    · linear_combination hA-A
    · linear_combination hB-B
    · linear_combination (f:ℤ)*(hA-A) - (b:ℤ)*(hC-C)
  · rintro (rfl|⟨ez,⟨u,hu⟩,⟨v,hv⟩,⟨t,ht⟩⟩)
    · exact ⟨q,r,s,A,B,C,H⟩
    refine ⟨q-u,r+t,s-v,?_,?_,?_,?_⟩
    · linear_combination A+hu
    · linear_combination B+hv
    · apply mul_left_cancel₀ nb
      linear_combination (b:ℤ)*C + (f:ℤ)*hu - ht
    · apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero nz nb) nd)
      dsimp only [D] at ez
      linear_combination (e:ℤ)*b*d*H - (g:ℤ)*d*ht + (b:ℤ)*e*h*hv + (P-p)*ez
