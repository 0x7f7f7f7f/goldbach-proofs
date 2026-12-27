import Conjectures.TwinPrimes.OddtwinCuspInfinityShell.Children

-- SPDX-License-Identifier: Apache-2.0

open Polynomial Finset CuspWindow DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
noncomputable section

namespace Shell

variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R)

def pin (i : Address K) : Vec R →ₗ[ℂ] Profile K R where
  toFun F j := if j = i then F else 0
  map_add' F G := by
    funext j
    by_cases h : j=i <;> simp [h]
  map_smul' c F := by
    funext j
    by_cases h : j=i <;> simp [h]

lemma pin_eval (i j : Address K) (F : Vec R) : pin i F j = if j = i then F else 0 := rfl

lemma atom_pin (f : Frame K) :
    atom π f = pin f.pos (block π (depth f.pos) f.gamma) := rfl

lemma incoming_out (s n : ℕ) (F : Vec R) :
    incoming (K:=K) (pin (s,none) F) n = 0 := by simp [incoming,pin_eval]

lemma incoming_in (s n : ℕ) (u : K) (F : Vec R) :
    incoming (pin (s,some u) F) n = if n=s then F else 0 := by
  by_cases h : n=s <;> simp [incoming,pin_eval,h]

def arrive : ℕ → Op R
  | 0 => W
  | _+1 => LinearMap.id

lemma advance_in_pin (s : ℕ) (u : K) (F : Vec R) :
    advance π (pin (s,some u) F) = pin (nextIn K s) (arrive s F) := by
  funext ⟨n,c⟩
  rcases c with _|x
  · cases n with
    | zero => cases s <;> simp [incoming_in,nextIn,arrive,pin_eval]
    | succ n => cases s <;> simp [pin_eval,nextIn]
  · by_cases hx : x = 0
    · subst x
      cases s <;> simp [incoming_in,nextIn,arrive,pin_eval]
    · let b := Units.mk0 x hx
      change advance π (pin (s,some u) F) (n,some (b:K)) = _
      rw [advance_turn]
      cases s <;> simp [pin_eval,nextIn,hx]

lemma advance_out_pin (s : ℕ) (F : Vec R) :
    advance π (pin (s,none) F) = pin (s+1,none) (P π (s+1) F) +
      ∑ u : Kˣ, pin (s,some (u:K)) (branch π (s+1) u F) := by
  funext ⟨n,c⟩
  rcases c with _|x
  · cases n with
    | zero => simp [incoming_out,Finset.sum_apply,pin_eval]
    | succ n =>
      by_cases hn : n=s <;> simp [hn,pin_eval,Finset.sum_apply]
  · by_cases hx : x=0
    · subst x
      simp [incoming_out,Finset.sum_apply,pin_eval,zero_ne_one,Ne.symm (Units.ne_zero _)]
    · let b := Units.mk0 x hx
      change advance π (pin (s,none) F) (n,some (b:K)) = _
      rw [advance_turn]
      by_cases hn : n=s
      · subst n
        simp only [Pi.add_apply,Finset.sum_apply]
        rw [sum_eq_single_of_mem b (mem_univ _)]
        · simp [pin_eval,b]
        · intro a _ ha
          have hne : (x:K) ≠ (a:K) := fun he => ha (Units.ext he.symm)
          simp [pin_eval,hne]
      · simp [pin_eval,Finset.sum_apply,hn]

lemma out_block (s : ℕ) (G : Arr K[X]) :
    block π (s+1) G = (rootQ K:ℂ) • P π (s+1) (block π s G) := by
  rw [block,block,map_smul,PP_ge π (Nat.le_succ s),pow_succ',smul_smul]

lemma flag_diag (G : Arr K[X]) (u : Kˣ) :
    flag π (G*(diagNeg u).map C) = D π (u*u) (flag π G) := by
  rw [flag,flag,Arr.map_mul,ray_diag]

lemma turn_block (s : ℕ) (G : Arr K[X]) (u : Kˣ) :
    block π (s+1) (G * Arr.upper (kc u * X^(s+1)) * (diagNeg u).map C) =
      (rootQ K:ℂ) • branch π (s+1) u (block π s G) := by
  rw [block,flag_diag,flag_upper,PD,← TP,block,map_smul,smul_smul,← pow_succ']
  simp only [branch,LinearMap.comp_apply,PP_ge π (Nat.le_succ s)]

end Shell
