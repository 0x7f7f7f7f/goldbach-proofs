import Mathlib

namespace ECT
noncomputable section

abbrev Λ := Fin 8 → ℤ
def D (a b : Λ) : ℤ :=
  (∑ i : Fin 8, a i * b i) - a 0 * b 1 - a 0 * b 2 - a 2 * b 3 -
    a 0 * b 4 - a 4 * b 5 - a 5 * b 6 - a 6 * b 7
def e (i j : Fin 8) := if i = j then (1 : ℤ) else 0
def pair (a b : Λ) := D a b + D b a
def θ : Λ := ![6,3,4,2,5,4,3,2]
def β := θ - e 7

abbrev I := Unit ⊕ (Fin 27 ⊕ (Fin 27 ⊕ Unit))
def τ : I := Sum.inl ()
def P (i : Fin 27) : I := Sum.inr (Sum.inl i)
def X (i : Fin 27) : I := Sum.inr (Sum.inr (Sum.inl i))
def T : I := Sum.inr (Sum.inr (Sum.inr ()))

structure Frame (a : I → Λ) (z : Fin 126 → Λ) : Prop where
  ai : Function.Injective a
  ar : Set.range a = {u | D u u = 1 ∧ pair u β = 1}
  zi : Function.Injective z
  zr : Set.range z = {u | D u u = 1 ∧ pair u β = 0}
  low : a τ = -(e 7)
  high : a T = θ
  mid : ∀ i, a (P i) 6 = 1 ∧ a (P i) 7 = 0 ∧ a (X i) = β - a (P i)

abbrev V (k : Type) := I → k
variable {k : Type} [Field k]

def ray (k : Type) [Field k] (b : Bool) (i : I) :=
  if i = (if b then T else τ) then (1 : k) else 0
def plane (k : Type) [Field k] (b : Bool) :=
  {v : V k | v (if b then τ else T) = 0 ∧ ∀ i, v (if b then P i else X i) = 0}

def s (u v : Λ) := if D u v % 2 = 0 then (1 : ℤ) else -1
def root (a : I → Λ) (z : Fin 126 → Λ) (r : Fin 126) (v : V k) (j : I) :=
  ∑ i, if z r + a i = a j then (s (z r) (a i) : k) * v i else 0
def tor (a : I → Λ) (z : Fin 126 → Λ) (r : Fin 126) (v : V k) (j : I) :=
  (pair (z r) (a j) : k) * v j
def br (a : I → Λ) (v w : V k) :=
  ∑ i, ∑ j, if a i + a j = β then (s (a i) (a j) : k) * v i * w j else 0

def U (a : I → Λ) (z : Fin 126 → Λ) (r : Fin 126) (c : k) (v : V k) :=
  v + c • root a z r v
abbrev W (k : Type) := Fin 126 × Fin 126 × k
end
end ECT

namespace ECT
noncomputable section

lemma D_add_left (u v w : Λ) : D (u+v) w = D u w + D v w := by
  simp only [D,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  ring
lemma D_add_right (u v w : Λ) : D u (v+w) = D u v + D u w := by
  simp only [D,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  ring
lemma D_neg_left (u v : Λ) : D (-u) v = -D u v := by
  simp only [D,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]
  ring
lemma D_neg_right (u v : Λ) : D u (-v) = -D u v := by
  simp only [D,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
  ring
lemma D_sub_left (u v w : Λ) : D (u-v) w = D u w - D v w := by
  rw [sub_eq_add_neg,D_add_left,D_neg_left,sub_eq_add_neg]
lemma D_sub_right (u v w : Λ) : D u (v-w) = D u v - D u w := by
  rw [sub_eq_add_neg,D_add_right,D_neg_right,sub_eq_add_neg]

lemma pair_comm (u v : Λ) : pair u v = pair v u := add_comm _ _
lemma pair_add_left (u v w : Λ) : pair (u+v) w = pair u w + pair v w := by
  simp only [pair,D_add_left,D_add_right]
  ring
lemma pair_sub_left (u v w : Λ) : pair (u-v) w = pair u w - pair v w := by
  simp only [pair,D_sub_left,D_sub_right]
  ring
lemma pair_neg_left (u v : Λ) : pair (-u) v = -pair u v := by
  simp only [pair,D_neg_left,D_neg_right]
  ring
lemma pair_add_right (u v w : Λ) : pair u (v+w) = pair u v + pair u w := by
  rw [pair_comm,pair_add_left,pair_comm v,pair_comm w]
lemma pair_sub_right (u v w : Λ) : pair u (v-w) = pair u v - pair u w := by
  rw [pair_comm,pair_sub_left,pair_comm v,pair_comm w]
lemma pair_neg_right (u v : Λ) : pair u (-v) = -pair u v := by
  rw [pair_comm,pair_neg_left,pair_comm]
lemma D_self_add (u v : Λ) : D (u+v) (u+v) = D u u + D v v + pair u v := by
  rw [D_add_left,D_add_right,D_add_right,pair]
  ring
lemma D_self_sub (u v : Λ) : D (u-v) (u-v) = D u u + D v v - pair u v := by
  rw [D_sub_left,D_sub_right,D_sub_right,pair]
  ring

lemma pair_high (v : Λ) : pair v θ = v 7 := by
  simp [pair,D,θ,Fin.sum_univ_succ]
  ring
lemma pair_low (v : Λ) : pair v (-(e 7)) = v 6 - 2*v 7 := by
  norm_num [pair,D,e,Fin.sum_univ_succ]
  ring
lemma pair_beta (v : Λ) : pair v β = v 6 - v 7 := by
  rw [β, sub_eq_add_neg,pair_add_right,pair_high,pair_low]
  ring

/-- A diagonalization with integral coefficients for the root norm. -/
lemma D_diag (v : Λ) :
    120*D v v =
      30*(2*v 3-v 2)^2 + 10*(3*v 2-2*v 0)^2 + 30*(2*v 1-v 0)^2 +
      30*(2*v 7-v 6)^2 + 10*(3*v 6-2*v 5)^2 + 5*(4*v 5-3*v 4)^2 +
      3*(5*v 4-4*v 0)^2 + 2*(v 0)^2 := by
  norm_num [D,Fin.sum_univ_succ]
  ring

lemma D_pos (v : Λ) (hv : pair v β ≠ 0) : 0 < D v v := by
  by_contra! h
  have e := D_diag v
  have h1 := sq_nonneg (2*v 3-v 2)
  have h2 := sq_nonneg (3*v 2-2*v 0)
  have h3 := sq_nonneg (2*v 1-v 0)
  have h4 := sq_nonneg (2*v 7-v 6)
  have h5 := sq_nonneg (3*v 6-2*v 5)
  have h6 := sq_nonneg (4*v 5-3*v 4)
  have h7 := sq_nonneg (5*v 4-4*v 0)
  have h8 := sq_nonneg (v 0)
  have e0 : v 0 = 0 := sq_eq_zero_iff.mp (by omega)
  have e4 : 5*v 4-4*v 0 = 0 := sq_eq_zero_iff.mp (by omega)
  have e5 : 4*v 5-3*v 4 = 0 := sq_eq_zero_iff.mp (by omega)
  have e6 : 3*v 6-2*v 5 = 0 := sq_eq_zero_iff.mp (by omega)
  have e7 : 2*v 7-v 6 = 0 := sq_eq_zero_iff.mp (by omega)
  rw [pair_beta] at hv
  omega

variable {a : I → Λ} {z : Fin 126 → Λ}

lemma Frame.weight (h : Frame a z) (i : I) : D (a i) (a i) = 1 ∧ pair (a i) β = 1 :=
  show a i ∈ {u | D u u = 1 ∧ pair u β = 1} by rw [← h.ar]; exact ⟨i,rfl⟩
lemma Frame.alpha (h : Frame a z) (r : Fin 126) : D (z r) (z r) = 1 ∧ pair (z r) β = 0 :=
  show z r ∈ {u | D u u = 1 ∧ pair u β = 0} by rw [← h.zr]; exact ⟨r,rfl⟩

lemma Frame.bound (h : Frame a z) (r : Fin 126) (i : I) :
    pair (z r) (a i) = -1 ∨ pair (z r) (a i) = 0 ∨ pair (z r) (a i) = 1 := by
  obtain ⟨hr,hr'⟩ := h.alpha r
  obtain ⟨hi,hi'⟩ := h.weight i
  have h1 := D_pos (z r + a i) (by rw [pair_add_left,hr',hi']; decide)
  have h2 := D_pos (z r - a i) (by rw [pair_sub_left,hr',hi']; decide)
  rw [D_self_add,hr,hi] at h1
  rw [D_self_sub,hr,hi] at h2
  omega

lemma Frame.shift (h : Frame a z) {r : Fin 126} {i j : I} (e : z r + a i = a j) :
    pair (z r) (a i) = -1 ∧ pair (z r) (a j) = 1 := by
  have h1 := (h.weight j).1
  rw [← e, D_self_add, (h.alpha r).1,(h.weight i).1] at h1
  rw [← e,pair_add_right,show pair (z r) (z r) = 2 from by rw [pair,(h.alpha r).1]; decide]
  omega

lemma Frame.forward (h : Frame a z) {r : Fin 126} {i : I} (he : pair (z r) (a i) = -1) :
    ∃ j, z r + a i = a j := by
  have hm : z r + a i ∈ Set.range a := by
    rw [h.ar]
    exact ⟨by rw [D_self_add,(h.alpha r).1,(h.weight i).1,he]; decide,
      by rw [pair_add_left,(h.alpha r).2,(h.weight i).2]; decide⟩
  obtain ⟨j,ej⟩ := hm
  exact ⟨j,ej.symm⟩
end
end ECT

namespace ECT
noncomputable section

variable {k : Type} [Field k] {a : I → Λ} {z : Fin 126 → Λ}

def δ (k : Type) [Field k] (i j : I) : k := if j = i then 1 else 0

lemma s_square (u v : Λ) : s u v * s u v = 1 := by unfold s; split <;> decide
lemma s_value (k : Type) [Field k] (u v : Λ) : (s u v : k) ≠ 0 := by
  have h : (s u v : k) * s u v = 1 := by rw [← Int.cast_mul,s_square,Int.cast_one]
  intro e
  rw [e,zero_mul] at h
  exact zero_ne_one h
variable {r t : Fin 126} {i j : I}

lemma Frame.root_hit (h : Frame a z) (he : z r + a i = a j) (v : V k) :
    root a z r v j = (s (z r) (a i) : k) * v i := by
  rw [root, Finset.sum_eq_single i]
  · rw [ite_eq_left he]
  · intro l _ hl
    exact ite_eq_right (fun e => hl (h.ai (add_left_cancel (e.trans he.symm))))
  · simp

lemma Frame.root_miss (h : Frame a z) (he : pair (z r) (a j) ≠ 1) (v : V k) :
    root a z r v j = 0 := by
  apply Finset.sum_eq_zero
  exact fun i _ => ite_eq_right (fun e => he (h.shift e).2)

end
end ECT

namespace ECT
noncomputable section

variable {k : Type} [Field k] {a : I → Λ} {z : Fin 126 → Λ}

lemma index_cases (i : I) : i = τ ∨ (∃ l, i = P l) ∨ (∃ l, i = X l) ∨ i = T := by
  rcases i with u | (l | (l|u))
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨l,rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨l,rfl⟩))
  · exact Or.inr (Or.inr (Or.inr rfl))

lemma Frame.grade (h : Frame a z) :
    a τ 7 = -1 ∧ a T 7 = 2 ∧ ∀ i, a (P i) 7 = 0 ∧ a (X i) 7 = 1 := by
  refine ⟨by rw [h.low]; rfl, by rw [h.high]; rfl, ?_⟩
  intro i
  refine ⟨(h.mid i).2.1,?_⟩
  rw [(h.mid i).2.2,Pi.sub_apply,(h.mid i).2.1,sub_zero]
  rfl

lemma Frame.plane_true (h : Frame a z) (v : V k) :
    v ∈ plane k true ↔ ∀ i, a i 7 ≤ 0 → v i = 0 := by
  change v τ = 0 ∧ (∀ i, v (P i) = 0) ↔ _
  constructor
  · rintro ⟨hτ,hP⟩ i hi
    rcases index_cases i with rfl | ⟨l,rfl⟩ | ⟨l,rfl⟩ | rfl
    · exact hτ
    · exact hP l
    · rw [(h.grade.2.2 l).2] at hi; omega
    · rw [h.grade.2.1] at hi; omega
  · exact fun hv => ⟨hv _ (by rw [h.grade.1]; decide),fun l => hv _ (by rw [(h.grade.2.2 l).1])⟩

end
end ECT

namespace ECT
noncomputable section
open Finset

variable {k : Type} [Field k] {a : I → Λ} {z : Fin 126 → Λ}

def opp : I → I
  | .inl _ => T
  | .inr (.inl i) => X i
  | .inr (.inr (.inl i)) => P i
  | .inr (.inr (.inr _)) => τ

lemma opp_opp (i : I) : opp (opp i) = i := by
  rcases index_cases i with rfl|⟨j,rfl⟩|⟨j,rfl⟩|rfl <;> rfl

lemma Frame.compl (h : Frame a z) (i : I) : a i + a (opp i) = β := by
  rcases index_cases i with rfl|⟨j,rfl⟩|⟨j,rfl⟩|rfl
  · change a τ + a T = _
    rw [h.low,h.high,β]; abel
  · change a (P j) + a (X j) = _
    rw [(h.mid j).2.2]; abel
  · change a (X j) + a (P j) = _
    rw [(h.mid j).2.2]; abel
  · change a T + a τ = _
    rw [h.low,h.high,β]; abel

lemma Frame.pair_opp (h : Frame a z) (r : Fin 126) (i : I) :
    pair (z r) (a (opp i)) = -pair (z r) (a i) := by
  have hp := (h.alpha r).2
  rw [← h.compl i,pair_add_right] at hp
  omega

lemma Frame.br_left (h : Frame a z) (i : I) (v : V k) :
    br a (δ k i) v = (s (a i) (a (opp i)) : k) * v (opp i) := by
  rw [br, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single (opp i)]
    · simp [h.compl,δ]
    · intro j _ hj
      rw [ite_eq_right (fun e => hj (h.ai (add_left_cancel (e.trans (h.compl i).symm))))]
    · simp
  · intro j _ hj
    simp [δ,hj]
  · simp

lemma Frame.br_right (h : Frame a z) (v : V k) (i : I) (c : k) :
    br a v (c • δ k i) = (s (a (opp i)) (a i) : k) * v (opp i) * c := by
  rw [br, Finset.sum_comm, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single (opp i)]
    · simp [show a (opp i) + a i = β by rw [add_comm,h.compl],δ]
    · intro j _ hj
      split
      · rename_i e
        exact False.elim (hj (h.ai (add_right_cancel
          (e.trans (by rw [add_comm,h.compl])))))
      · rfl
    · simp
  · intro j _ hj
    simp [δ,hj]
  · simp

lemma Frame.root_delta (h : Frame a z) (r : Fin 126) (i j : I)
    (he : z r + a i = a j) :
    root a z r (δ k i) = (s (z r) (a i) : k) • δ k j := by
  funext l
  rw [root, Finset.sum_eq_single i]
  · by_cases hl : l = j
    · subst l; simp [he,δ]
    · have hn : z r + a i ≠ a l := fun e => hl (h.ai (e.symm.trans he))
      simp [δ,hl,hn]
  · intro b _ hb
    simp [δ,hb]
  · simp

lemma Frame.root_zero (h : Frame a z) (r : Fin 126) (i : I)
    (he : pair (z r) (a i) ≠ -1) :
    root a z r (δ k i) = 0 := by
  funext l
  rw [root, Finset.sum_eq_single i]
  · exact ite_eq_right (fun e => he (h.shift e).1)
  · intro b _ hb
    simp [δ,hb]
  · simp

lemma Frame.tor_delta (a : I → Λ) (z : Fin 126 → Λ) (r : Fin 126) (i : I) :
    tor a z r (δ k i) = (pair (z r) (a i) : k) • δ k i := by
  funext l
  by_cases hl : l = i <;> simp [tor,δ,hl]

lemma Frame.s_opp (h : Frame a z) (i : I) :
    s (a (opp i)) (a i) = -s (a i) (a (opp i)) := by
  have e := (h.weight i).2
  rw [← h.compl i,pair_add_right,pair,(h.weight i).1,pair] at e
  unfold s
  split <;> split <;> omega

lemma Frame.shift_opp (h : Frame a z) (r : Fin 126) (i j : I)
    (he : z r + a i = a j) : z r + a (opp j) = a (opp i) := by
  rw [eq_sub_of_add_eq' (h.compl i), eq_sub_of_add_eq' (h.compl j), ← he]
  abel

lemma Frame.s_shift (h : Frame a z) (r : Fin 126) (i j : I) (he : z r + a i = a j) :
    s (a (opp j)) (a j) * s (z r) (a i) = s (a i) (a (opp i)) * s (z r) (a (opp j)) := by
  have he' := h.shift_opp r i j he
  have h1 := (h.shift he).1
  have h2 := (h.shift he').1
  have h3 := (h.weight i).2
  rw [← h.compl i,pair_add_right,pair,(h.weight i).1,
    ← he',pair_add_right,pair_comm (a i) (z r),h1,pair] at h3
  rw [pair] at h1 h2
  unfold s
  rw [← he,← he',D_add_right,D_add_right]
  split <;> split <;> split <;> split <;> omega

end
end ECT

namespace ECT
noncomputable section

variable {k : Type} [Field k] {a : I → Λ} {z : Fin 126 → Λ}

def tangent (a : I → Λ) (z : Fin 126 → Λ) (v w : V k) := ∀ r,
  br a w (root a z r v) + br a v (root a z r w) = 0 ∧
  br a w (tor a z r v) + br a v (tor a z r w) = 0

lemma Frame.root_equation (h : Frame a z) {r : Fin 126} {i j : I}
    (he : z r + a i = a j) (v : V k) :
    br a v (root a z r (δ k i)) + br a (δ k i) (root a z r v) =
      2 * s (a i) (a (opp i)) * s (z r) (a (opp j)) * v (opp j) := by
  rw [h.root_delta r i j he, h.br_right,h.br_left,h.root_hit (h.shift_opp r i j he)]
  have hs := congrArg (fun x : ℤ => (x : k)) (h.s_shift r i j he)
  simp only [Int.cast_mul] at hs
  linear_combination v (opp j) * hs

lemma Frame.tor_equation (h : Frame a z) (r : Fin 126) (i : I) (v : V k) :
    br a v (tor a z r (δ k i)) + br a (δ k i) (tor a z r v) =
      -2 * s (a i) (a (opp i)) * pair (z r) (a i) * v (opp i) := by
  rw [Frame.tor_delta a z r i, h.br_right, h.br_left, tor, h.s_opp, h.pair_opp]
  push_cast
  ring

lemma Frame.neighbor (h : Frame a z) {i j : I} :
    (∃ r, z r + a i = a j) ↔ pair (a i) (a j) = 1 := by
  constructor
  · rintro ⟨r,hr⟩
    have e := (h.shift hr).1
    rw [← hr,pair_add_right,pair_comm (a i) (z r),e,pair,(h.weight i).1]
    decide
  intro e
  have hm : a j - a i ∈ Set.range z := by
    rw [h.zr]
    exact ⟨by rw [D_self_sub,(h.weight j).1,(h.weight i).1,pair_comm,e]; decide,
      by rw [pair_sub_left,(h.weight j).2,(h.weight i).2,sub_self]⟩
  obtain ⟨r,hr⟩ := hm
  exact ⟨r,by rw [hr,sub_add_cancel]⟩

lemma two_ne [CharZero k] : (2 : k) ≠ 0 := by norm_num

end
end ECT

namespace ECT
noncomputable section

variable {k : Type} [Field k] {a : I → Λ} {z : Fin 126 → Λ}

lemma Frame.low_neighbor (h : Frame a z) (j : I) :
    pair (a τ) (a j) = 1 ↔ ∃ l, j = P l := by
  have e := (h.weight j).2
  rw [pair_beta] at e
  rw [h.low,pair_comm,pair_low]
  constructor
  · intro hj
    have ej : a j 7 = 0 := by omega
    rcases index_cases j with rfl|⟨l,rfl⟩|⟨l,rfl⟩|rfl
    · rw [h.grade.1] at ej; contradiction
    · exact ⟨l,rfl⟩
    · rw [(h.grade.2.2 l).2] at ej; contradiction
    · rw [h.grade.2.1] at ej; contradiction
  · rintro ⟨l,rfl⟩
    rw [(h.mid l).1,(h.mid l).2.1]
    decide

lemma Frame.ray_zero (h : Frame a z) (k : Type) [Field k] (b : Bool) :
    ∀ r, br a (ray k b) (root a z r (ray k b)) = 0 ∧
      br a (ray k b) (tor a z r (ray k b)) = 0 := by
  intro r
  let i := if b then T else τ
  change br a (δ k i) (root a z r (δ k i)) = 0 ∧ br a (δ k i) (tor a z r (δ k i)) = 0
  have hi : opp i ≠ i := by cases b <;> simp [i,T,τ,opp]
  rw [h.br_left,h.br_left,tor,δ,ite_eq_right hi,mul_zero,mul_zero,eq_self,and_true]
  have hm : pair (a i) (a (opp i)) ≠ 1 := by
    have e := (h.weight i).2
    rw [← h.compl i,pair_add_right,show pair (a i) (a i) = 2 by rw [pair,(h.weight i).1];decide] at e
    omega
  have he : z r + a i ≠ a (opp i) := fun e => hm (h.neighbor.mp ⟨r,e⟩)
  rw [root,Finset.sum_eq_single i]
  · rw [ite_eq_right he,mul_zero]
  · intro j _ hj
    simp [δ,hj]
  · simp

end
end ECT

namespace ECT
noncomputable section
open Finset

variable {k : Type} [Field k] {a : I → Λ} {z : Fin 126 → Λ}


def N (a : I → Λ) (z : Fin 126 → Λ) (r : Fin 126) : Module.End k (V k) where
  toFun v := root a z r v
  map_add' v w := by
    funext i
    simp only [root,Pi.add_apply,mul_add,← Finset.sum_add_distrib]
    exact sum_congr rfl fun j _ => by split <;> simp
  map_smul' c v := by
    funext i
    simp only [root,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact sum_congr rfl fun j _ => by split <;> ring

def Ht (a : I → Λ) (z : Fin 126 → Λ) (r : Fin 126) : Module.End k (V k) where
  toFun v := tor a z r v
  map_add' v w := by funext i; exact mul_add _ _ _
  map_smul' c v := by funext i; exact mul_left_comm _ _ _

def B (a : I → Λ) : V k →ₗ[k] V k →ₗ[k] k where
  toFun v :=
   { toFun := br a v
     map_add' x y := by
       simp only [br,Pi.add_apply,mul_add,← Finset.sum_add_distrib]
       exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split <;> simp
     map_smul' c x := by
       simp only [br,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
       exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split <;> ring }
  map_add' v w := by
    apply LinearMap.ext
    intro x
    change br a (v+w) x = br a v x + br a w x
    simp only [br,Pi.add_apply,mul_add,add_mul,← Finset.sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split <;> simp
  map_smul' c v := by
    apply LinearMap.ext
    intro x
    change br a (c • v) x = c * br a v x
    simp only [br,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split <;> ring

lemma N_apply (r : Fin 126) (v : V k) : N a z r v = root a z r v := rfl
lemma Ht_apply (r : Fin 126) (v : V k) : Ht a z r v = tor a z r v := rfl
lemma B_apply (v w : V k) : B a v w = br a v w := rfl

lemma delta_exp (v : V k) : v = ∑ i : I, v i • δ k i := by
  funext j
  simp [Finset.sum_apply,δ]

lemma delta_ext {F G : Module.End k (V k)} (he : ∀ i, F (δ k i) = G (δ k i)) : F = G := by
  apply LinearMap.ext
  intro v
  rw [delta_exp v]
  simp only [map_sum,map_smul,he]

lemma Frame.N2 (h : Frame a z) (r : Fin 126) :
    N (k := k) a z r * N a z r = 0 := by
  apply delta_ext
  intro i
  change N a z r (root a z r (δ k i)) = 0
  by_cases hp : pair (z r) (a i) = -1
  · obtain ⟨j,he⟩ := h.forward hp
    rw [h.root_delta r i j he,map_smul,N_apply,h.root_zero r j (by rw [(h.shift he).2];decide),smul_zero]
  · rw [h.root_zero _ _ hp,map_zero]

lemma Frame.N_skew (h : Frame a z) (r : Fin 126) (v w : V k) :
    B a (N a z r v) w = -B a v (N a z r w) := by
  suffices hh : ∀ i, B a (N a z r (δ k i)) w = -B a (δ k i) (N a z r w) by
    rw [delta_exp v]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,hh,smul_neg,
      Finset.sum_neg_distrib]
  intro i
  by_cases hp : pair (z r) (a i) = -1
  · obtain ⟨j,he⟩ := h.forward hp
    rw [N_apply,h.root_delta r i j he,map_smul,LinearMap.smul_apply,smul_eq_mul,
      B_apply,B_apply,h.br_left,h.br_left,N_apply,h.root_hit (h.shift_opp _ _ _ he)]
    have hs := congrArg (fun x : ℤ => (x : k)) (h.s_shift r i j he)
    rw [h.s_opp] at hs
    simp only [Int.cast_neg,Int.cast_mul] at hs
    linear_combination -w (opp j) * hs
  · have hn : pair (z r) (a (opp i)) ≠ 1 := by rw [h.pair_opp]; omega
    rw [N_apply,h.root_zero _ _ hp,map_zero,LinearMap.zero_apply,
      B_apply,h.br_left,N_apply,h.root_miss hn,mul_zero,neg_zero]

end
end ECT

namespace ECT
noncomputable section
open Finset

variable {k : Type} [Field k] {a : I → Λ} {z : Fin 126 → Λ}


lemma D_pos_all (v : Λ) (hv : v ≠ 0) : 0 < D v v := by
  by_contra! h
  have e := D_diag v
  have h1 := sq_nonneg (2*v 3-v 2)
  have h2 := sq_nonneg (3*v 2-2*v 0)
  have h3 := sq_nonneg (2*v 1-v 0)
  have h4 := sq_nonneg (2*v 7-v 6)
  have h5 := sq_nonneg (3*v 6-2*v 5)
  have h6 := sq_nonneg (4*v 5-3*v 4)
  have h7 := sq_nonneg (5*v 4-4*v 0)
  have h8 := sq_nonneg (v 0)
  have e0 : v 0 = 0 := sq_eq_zero_iff.mp (by omega)
  have e1 : 2*v 1-v 0 = 0 := sq_eq_zero_iff.mp (by omega)
  have e2 : 3*v 2-2*v 0 = 0 := sq_eq_zero_iff.mp (by omega)
  have e3 : 2*v 3-v 2 = 0 := sq_eq_zero_iff.mp (by omega)
  have e4 : 5*v 4-4*v 0 = 0 := sq_eq_zero_iff.mp (by omega)
  have e5 : 4*v 5-3*v 4 = 0 := sq_eq_zero_iff.mp (by omega)
  have e6 : 3*v 6-2*v 5 = 0 := sq_eq_zero_iff.mp (by omega)
  have e7 : 2*v 7-v 6 = 0 := sq_eq_zero_iff.mp (by omega)
  apply hv
  funext i
  change v i = 0
  fin_cases i <;> norm_num <;> omega

lemma s_chain (u v w : Λ) : s u (v+w) * s v w = s u v * s (u+v) w := by
  unfold s
  rw [D_add_right,D_add_left]
  split <;> split <;> split <;> split <;> omega
lemma s_comm0 (u v : Λ) (h : pair u v = 0) : s v u = s u v := by
  rw [pair] at h
  unfold s
  split <;> split <;> omega
lemma s_comm1 (u v : Λ) (h : pair u v = -1) : s v u = -s u v := by
  rw [pair] at h
  unfold s
  split <;> split <;> omega

def coeffVec (k : Type) [Field k] (a : I → Λ) (x : Λ) (i : I) : k :=
  if a i = x then 1 else 0

lemma Frame.coeff_eq (h : Frame a z) (i : I) : coeffVec k a (a i) = δ k i := by
  funext j
  simp only [coeffVec,δ,h.ai.eq_iff]

lemma Frame.root_form (h : Frame a z) (r : Fin 126) (i : I) :
    N a z r (δ k i) =
      if pair (z r) (a i) = -1 then (s (z r) (a i) : k) • coeffVec k a (z r + a i)
      else 0 := by
  split
  · rename_i hp
    obtain ⟨j,he⟩ := h.forward hp
    rw [N_apply,h.root_delta _ _ _ he,he,h.coeff_eq]
  · rename_i hp
    exact h.root_zero _ _ hp

lemma Frame.root_chain (h : Frame a z) (r t : Fin 126) (i : I) :
    N a z r (N a z t (δ k i)) =
      if pair (z t) (a i) = -1 ∧ pair (z r) (z t) + pair (z r) (a i) = -1 then
        ((s (z r) (z t) : k) * s (z r + z t) (a i)) • coeffVec k a (z r + z t + a i)
      else 0 := by
  by_cases hp : pair (z t) (a i) = -1
  · obtain ⟨j,he⟩ := h.forward hp
    rw [N_apply (a := a) (z := z) t,h.root_delta _ _ _ he,map_smul,h.root_form,
      ← he,pair_add_right,← add_assoc,hp]
    by_cases hq : pair (z r) (z t) + pair (z r) (a i) = -1
    · rw [ite_eq_left hq,ite_eq_left ⟨rfl,hq⟩,smul_smul,mul_comm,← Int.cast_mul,s_chain,Int.cast_mul]
    · rw [ite_eq_right hq,ite_eq_right (fun e => hq e.2),smul_zero]
  · rw [N_apply (a := a) (z := z) t,h.root_zero _ _ hp,map_zero,ite_eq_right (fun e => hp e.1)]

lemma Frame.tor_comm (h : Frame a z) (r t : Fin 126) :
    Ht (k := k) a z r * N a z t - N a z t * Ht a z r =
      (pair (z r) (z t) : k) • N a z t := by
  apply delta_ext
  intro i
  change Ht a z r (root a z t (δ k i)) - N a z t (tor a z r (δ k i)) =
    (pair (z r) (z t) : k) • root a z t (δ k i)
  rw [Frame.tor_delta,map_smul,N_apply]
  by_cases hp : pair (z t) (a i) = -1
  · obtain ⟨j,he⟩ := h.forward hp
    rw [h.root_delta _ _ _ he,map_smul,Ht_apply,Frame.tor_delta,← he,pair_add_right,Int.cast_add]
    module
  · rw [h.root_zero _ _ hp,map_zero,smul_zero,smul_zero,sub_zero]


end
end ECT

namespace ECT
noncomputable section
open Finset

variable {k : Type} [Field k] {a : I → Λ} {z : Fin 126 → Λ}


lemma Frame.root_opposed (h : Frame a z) (r t : Fin 126) (ht : z t = -z r) :
    N (k := k) a z r * N a z t - N a z t * N a z r = (-1 : k) • Ht a z r := by
  apply delta_ext
  intro i
  have hp : pair (z r) (z r) = 2 := by rw [pair,(h.alpha r).1]; decide
  have hs : s (z r) (-z r) = -1 := by rw [s,D_neg_right,(h.alpha r).1];decide
  have hs' : s (-z r) (z r) = -1 := by rw [s,D_neg_left,(h.alpha r).1];decide
  have h0 : s 0 (a i) = 1 := by simp [s,D]
  change N a z r (N a z t (δ k i)) - N a z t (N a z r (δ k i)) = (-1 : k) • tor a z r (δ k i)
  rw [h.root_chain,h.root_chain,Frame.tor_delta,ht,pair_neg_left,pair_neg_left,pair_neg_right,
    hp,hs,hs',add_neg_cancel,neg_add_cancel,h0,zero_add,h.coeff_eq]
  rcases h.bound r i with hi|hi|hi <;> norm_num [hi]

lemma Frame.root_sum (h : Frame a z) (r t q : Fin 126) (hp : pair (z r) (z t) = -1)
    (hq : z q = z r + z t) :
    N (k := k) a z r * N a z t - N a z t * N a z r = (s (z r) (z t) : k) • N a z q := by
  apply delta_ext
  intro i
  change N a z r (N a z t (δ k i)) - N a z t (N a z r (δ k i)) =
    (s (z r) (z t) : k) • N a z q (δ k i)
  rw [h.root_chain,h.root_chain,h.root_form,hq,pair_add_left,add_comm (z t) (z r),
    pair_comm (z t) (z r),hp,s_comm1 _ _ hp,Int.cast_neg]
  have hr := h.bound r i
  have ht := h.bound t i
  split_ifs <;> first | omega | module

lemma Frame.root_commute (h : Frame a z) (r t : Fin 126) (hp : 0 ≤ pair (z r) (z t)) :
    N (k := k) a z r * N a z t = N a z t * N a z r := by
  apply delta_ext
  intro i
  change N a z r (N a z t (δ k i)) = N a z t (N a z r (δ k i))
  rw [h.root_chain,h.root_chain,add_comm (z t) (z r),pair_comm (z t) (z r)]
  have hr := h.bound r i
  have ht := h.bound t i
  split_ifs
  · rw [s_comm0 (z r) (z t) (by omega)]
  · omega
  · omega
  · rfl

def Gen (a : I → Λ) (z : Fin 126 → Λ) (A : Module.End k (V k)) : Prop :=
  ∃ (r : Fin 126) (c : k), A = c • N a z r ∨ A = c • Ht a z r

lemma Gen.smul {A : Module.End k (V k)} (hA : Gen a z A) (d : k) : Gen a z (d • A) := by
  obtain ⟨r,c,rfl|rfl⟩ := hA
  · exact ⟨r,d*c,Or.inl (smul_smul _ _ _)⟩
  · exact ⟨r,d*c,Or.inr (smul_smul _ _ _)⟩

lemma Frame.root_comm (h : Frame a z) (r t : Fin 126) :
    Gen a z (N (k := k) a z r * N a z t - N a z t * N a z r) := by
  by_cases he : z r + z t = 0
  · exact ⟨r,-1,Or.inr (h.root_opposed r t (eq_neg_of_add_eq_zero_right he))⟩
  have hv := D_pos_all _ he
  rw [D_self_add,(h.alpha r).1,(h.alpha t).1] at hv
  by_cases hp : pair (z r) (z t) = -1
  · have hz : z r + z t ∈ Set.range z := by
      rw [h.zr]
      exact ⟨by rw [D_self_add,(h.alpha r).1,(h.alpha t).1,hp]; decide,
        by rw [pair_add_left,(h.alpha r).2,(h.alpha t).2,add_zero]⟩
    obtain ⟨q,hq⟩ := hz
    exact ⟨q,s (z r) (z t),Or.inl (h.root_sum _ _ _ hp hq)⟩
  · refine ⟨r,0,Or.inl ?_⟩
    rw [h.root_commute r t (by omega),sub_self,zero_smul]

lemma Frame.comm (h : Frame a z) (t : Fin 126) {A : Module.End k (V k)} (hA : Gen a z A) :
    Gen a z (A * N a z t - N a z t * A) := by
  obtain ⟨r,c,rfl|rfl⟩ := hA
  · erw [smul_mul_assoc,mul_smul_comm,← smul_sub]
    exact (h.root_comm r t).smul _
  · erw [smul_mul_assoc,mul_smul_comm,← smul_sub,h.tor_comm,smul_smul]
    exact ⟨t,c * pair (z r) (z t),Or.inl rfl⟩

end
end ECT

namespace ECT
noncomputable section
open Finset

variable {k : Type} [Field k] {a : I → Λ} {z : Fin 126 → Λ}


def L (a : I → Λ) (v w : V k) (A : Module.End k (V k)) := B a w (A v) + B a v (A w)

lemma tangent_gen (v w : V k) :
    tangent a z v w ↔ ∀ A : Module.End k (V k), Gen a z A → L a v w A = 0 := by
  constructor
  · rintro ht A ⟨r,c,rfl|rfl⟩
    · simp only [L,LinearMap.smul_apply,map_smul,smul_eq_mul,N_apply,B_apply,
        ← mul_add,(ht r).1,mul_zero]
    · simp only [L,LinearMap.smul_apply,map_smul,smul_eq_mul,Ht_apply,B_apply,
        ← mul_add,(ht r).2,mul_zero]
  · intro h r
    exact ⟨h (N a z r) ⟨r,1,Or.inl (one_smul _ _).symm⟩,
      h (Ht a z r) ⟨r,1,Or.inr (one_smul _ _).symm⟩⟩

lemma Frame.NAN [CharZero k] (h : Frame a z) {v w : V k} (hh : tangent a z v w)
    (r : Fin 126) {A : Module.End k (V k)} (hA : Gen a z A) :
    L a v w (N a z r * A * N a z r) = 0 := by
  have hd := (tangent_gen _ _).mp hh _ (h.comm r (h.comm r hA))
  have he : (A * N a z r - N a z r * A) * N a z r -
      N a z r * (A * N a z r - N a z r * A) =
      -(N a z r * A * N a z r) - (N a z r * A * N a z r) := by
    rw [sub_mul,mul_sub,mul_assoc A,h.N2,mul_zero,zero_sub,
      ← mul_assoc (N a z r) (N a z r),h.N2,zero_mul,sub_zero,
      ← mul_assoc (N a z r) A]
  rw [he] at hd
  simp only [L, LinearMap.sub_apply,LinearMap.neg_apply,map_sub,map_neg] at hd
  apply (mul_eq_zero.mp (show (2 : k) * L a v w (N a z r * A * N a z r) = 0 from ?_)).resolve_left two_ne
  unfold L
  linear_combination -hd

lemma Frame.L_act (h : Frame a z) (v w : V k) (r : Fin 126) (c : k) (A : Module.End k (V k)) :
    L a (U a z r c v) (U a z r c w) A =
      L a v w A + c * L a v w (A * N a z r - N a z r * A)
      - c^2 * L a v w (N a z r * A * N a z r) := by
  change L a (v + c • N a z r v) (w + c • N a z r w) A = _
  simp only [L,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,
    mul_apply_eq_comp,map_sub,smul_eq_mul,h.N_skew]
  ring

lemma Frame.tangent_act [CharZero k] (h : Frame a z) {v w : V k} (hh : tangent a z v w)
    (r : Fin 126) (c : k) : tangent a z (U a z r c v) (U a z r c w) := by
  rw [tangent_gen]
  intro A hA
  rw [h.L_act,(tangent_gen _ _).mp hh _ hA,(tangent_gen _ _).mp hh _ (h.comm r hA),
    h.NAN hh r hA,mul_zero,mul_zero,sub_zero,add_zero]

lemma Frame.inverse (h : Frame a z) (v : V k) (r : Fin 126) (c : k) :
    U a z r (-c) (U a z r c v) = v := by
  have h2 : N a z r (N a z r v) = 0 :=
    congrArg (fun x : Module.End k (V k) => x v) (h.N2 r)
  change (v + c • N a z r v) + (-c) • N a z r (v + c • N a z r v) = v
  rw [map_add,map_smul,h2,smul_zero,add_zero,neg_smul,add_neg_cancel_right]

def Frame.action (h : Frame a z) (r : Fin 126) (c : k) : V k ≃ₗ[k] V k where
  toFun := U a z r c
  invFun := U a z r (-c)
  left_inv v := h.inverse v r c
  right_inv v := by simpa only [neg_neg] using h.inverse v r (-c)
  map_add' v w := by
    change v+w+c • N a z r (v+w) = (v+c • N a z r v) + (w+c • N a z r w)
    rw [map_add,smul_add,add_add_add_comm]
  map_smul' d v := by
    change d • v + c • N a z r (d • v) = d • (v + c • N a z r v)
    rw [map_smul,smul_add,smul_comm]

lemma Frame.tangent_action [CharZero k] (h : Frame a z) (v w : V k) (r : Fin 126) (c : k) :
    tangent a z ((h.action r c) v) ((h.action r c) w) ↔ tangent a z v w := by
  refine ⟨fun ht => ?_,fun ht => h.tangent_act ht r c⟩
  have hu : tangent a z (U a z r c v) (U a z r c w) := ht
  simpa only [h.inverse] using h.tangent_act hu r (-c)

def zeroSet (a : I → Λ) (z : Fin 126 → Λ) (v : V k) := ∀ r,
  br a v (root a z r v) = 0 ∧ br a v (tor a z r v) = 0

lemma zero_iff [CharZero k] (v : V k) : zeroSet a z v ↔ tangent a z v v := by
  simp only [tangent,zeroSet,← two_mul,mul_eq_zero,show (2 : k) ≠ 0 from two_ne,
    false_or]

lemma Frame.zero_act [CharZero k] (h : Frame a z) (v : V k) (r : Fin 126) (c : k) :
    zeroSet a z (U a z r c v) ↔ zeroSet a z v := by
  rw [zero_iff,zero_iff]
  exact h.tangent_action _ _ _ _

end
end ECT

namespace ECT
noncomputable section
open Finset

variable {k : Type} [Field k] {a : I → Λ} {z : Fin 126 → Λ}


def act (a : I → Λ) (z : Fin 126 → Λ) (v : V k) (p : Fin 126 × k) := U a z p.1 p.2 v

def Frame.word (h : Frame a z) (l : List (Fin 126 × k)) : V k ≃ₗ[k] V k :=
  l.foldr (fun p E => (h.action p.1 p.2).trans E) (LinearEquiv.refl k (V k))

lemma Frame.word_apply (h : Frame a z) (l : List (Fin 126 × k)) (v : V k) :
    h.word l v = l.foldl (act a z) v := by
  induction l generalizing v with
  | nil => rfl
  | cons p l ih => exact ih (act a z v p)

lemma Frame.word_tangent [CharZero k] (h : Frame a z) (l : List (Fin 126 × k)) (v w : V k) :
    tangent a z (h.word l v) (h.word l w) ↔ tangent a z v w := by
  induction l generalizing v w with
  | nil => rfl
  | cons p l ih =>
    exact (ih (h.action p.1 p.2 v) (h.action p.1 p.2 w)).trans
      (h.tangent_action v w _ _)

lemma Frame.word_zero [CharZero k] (h : Frame a z) (l : List (Fin 126 × k)) (v : V k) :
    zeroSet a z (h.word l v) ↔ zeroSet a z v := by
  rw [zero_iff,zero_iff,h.word_tangent]

end
end ECT

namespace ECT
noncomputable section
open Finset

variable {k : Type} [Field k] {a : I → Λ} {z : Fin 126 → Λ}


lemma Frame.low_unique (h : Frame a z) (i : I) (hi : a i 7 < 0) : i = τ := by
  rcases index_cases i with rfl|⟨j,rfl⟩|⟨j,rfl⟩|rfl
  · rfl
  · rw [(h.grade.2.2 j).1] at hi; omega
  · rw [(h.grade.2.2 j).2] at hi; omega
  · rw [h.grade.2.1] at hi; omega

lemma Frame.raise_root (h : Frame a z) (i : Fin 27) :
    ∃ r, z r + a τ = a (P i) ∧ z r 7 = 1 := by
  obtain ⟨r,hr⟩ := h.neighbor.mpr ((h.low_neighbor (P i)).mpr ⟨i,rfl⟩)
  refine ⟨r,hr,?_⟩
  have hh := congrFun hr 7
  rw [Pi.add_apply,h.grade.1,(h.grade.2.2 i).1] at hh
  omega

lemma Frame.raise_miss (h : Frame a z) (v : V k) {r : Fin 126} (hr : z r 7 = 1)
    (j : I) (hj : a j 7 ≤ 0) (he : z r + a τ ≠ a j) :
    root a z r v j = 0 := by
  apply Finset.sum_eq_zero
  intro b _
  apply ite_eq_right
  intro hb
  have hh := congrFun hb 7
  rw [Pi.add_apply,hr] at hh
  rw [h.low_unique b (by omega)] at hb
  exact he hb

lemma Frame.upper_br (h : Frame a z) (v w : V k) (hv : v ∈ plane k true)
    (hw : w ∈ plane k true) : B a v w = 0 := by
  rw [B_apply,br]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  split
  · rename_i he
    have hh := congrFun he 7
    rw [Pi.add_apply,show β 7 = 1 from rfl] at hh
    by_cases hi : a i 7 ≤ 0
    · rw [(h.plane_true _).mp hv _ hi,mul_zero,zero_mul]
    · rw [(h.plane_true _).mp hw _ (by omega),mul_zero]
  · rfl

lemma Frame.upper_N (h : Frame a z) (v : V k) (hv : v ∈ plane k true)
    {r : Fin 126} (hr : z r 7 = 1) : N a z r v ∈ plane k true := by
  rw [h.plane_true] at hv ⊢
  intro j hj
  rw [N_apply,root]
  apply Finset.sum_eq_zero
  intro i _
  split
  · rename_i he
    have hh := congrFun he 7
    rw [Pi.add_apply,hr] at hh
    rw [hv i (by omega),mul_zero]
  · rfl

lemma Frame.upper_Ht (h : Frame a z) (v : V k) (hv : v ∈ plane k true)
    (r : Fin 126) : Ht a z r v ∈ plane k true := by
  rw [h.plane_true] at hv ⊢
  intro j hj
  rw [Ht_apply,tor,hv j hj,mul_zero]

end
end ECT

namespace ECT
noncomputable section
open Finset

variable {k : Type} [Field k] {a : I → Λ} {z : Fin 126 → Λ}


lemma polar_eq (A : Module.End k (V k)) (v w : V k) (t : k)
    (hz : B a (t • v+w) (A (t • v+w)) = 0) (hv : B a v (A v) = 0)
    (hw : B a w (A w) = 0) (ht : t ≠ 0) : L a v w A = 0 := by
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hv,hw] at hz
  apply (mul_eq_zero.mp (show t * L a v w A = 0 from ?_)).resolve_left ht
  unfold L
  linear_combination hz

lemma Frame.upper_rem [CharZero k] (h : Frame a z) (v : V k) (hv : v ∈ plane k true)
    (t : k) (ht : t ≠ 0) (hz : zeroSet a z (t • δ k τ + v)) : v = 0 := by
  have hd : zeroSet a z (δ k τ) := h.ray_zero k false
  have hx (i : Fin 27) : v (X i) = 0 := by
    obtain ⟨r,hr,hr'⟩ := h.raise_root i
    have e := polar_eq (N a z r) (δ k τ) v t (hz r).1 (hd r).1
      (h.upper_br v _ hv (h.upper_N _ hv hr')) ht
    rw [L,N_apply,N_apply,B_apply,B_apply,h.root_equation hr] at e
    exact (mul_eq_zero.mp e).resolve_left
      (mul_ne_zero (mul_ne_zero two_ne (s_value _ _ _)) (s_value _ _ _))
  obtain ⟨r,hr,_⟩ := h.raise_root 0
  have e := polar_eq (Ht a z r) (δ k τ) v t (hz r).2 (hd r).2
    (h.upper_br v _ hv (h.upper_Ht _ hv r)) ht
  rw [L,Ht_apply,Ht_apply,B_apply,B_apply,h.tor_equation,(h.shift hr).1,Int.cast_neg,Int.cast_one] at e
  have hT : v T = 0 := (mul_eq_zero.mp e).resolve_left
    (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne) (s_value _ _ _)) (neg_ne_zero.mpr one_ne_zero))
  funext i
  rcases index_cases i with rfl|⟨j,rfl⟩|⟨j,rfl⟩|rfl
  · exact hv.1
  · exact hv.2 j
  · exact hx j
  · exact hT

lemma Frame.reduced [CharZero k] (h : Frame a z) (v : V k) (ht : v τ ≠ 0)
    (hp : ∀ i, v (P i) = 0) (hz : zeroSet a z v) : v = v τ • δ k τ := by
  let w := v - v τ • δ k τ
  have hw : w ∈ plane k true := by
    change w τ = 0 ∧ ∀ i, w (P i) = 0
    simp [w,δ,τ,P] at hp ⊢
    exact hp
  have he : v τ • δ k τ + w = v := add_sub_cancel _ _
  have ez := h.upper_rem w hw (v τ) ht (he.symm ▸ hz)
  exact sub_eq_zero.mp ez

lemma tangent_smul (v w : V k) (t : k) (ht : t ≠ 0) :
    tangent a z (t • v) w ↔ tangent a z v w := by
  rw [tangent_gen,tangent_gen]
  refine forall_congr' fun A => forall_congr' fun _ => ?_
  simp only [L,map_smul,LinearMap.smul_apply,smul_eq_mul,← mul_add,mul_eq_zero,ht,false_or]

lemma zero_smul_iff [CharZero k] (v : V k) (t : k) (ht : t ≠ 0) :
    zeroSet a z (t • v) ↔ zeroSet a z v := by
  rw [zero_iff,zero_iff,tangent_smul _ _ _ ht,tangent_gen,tangent_gen]
  refine forall_congr' fun A => forall_congr' fun _ => ?_
  simp only [L,map_smul,LinearMap.smul_apply,smul_eq_mul,← mul_add,mul_eq_zero,ht,false_or]

end
end ECT

namespace ECT
noncomputable section
open Finset

variable {R : Type} [CommRing R] {a : I → Λ} {z : Fin 126 → Λ}


def actR (a : I → Λ) (v : I → R) (p : Λ × R) (j : I) :=
  v j + p.2 * ∑ i, if p.1 + a i = a j then (s p.1 (a i) : R) * v i else 0
def actZ (a : I → Λ) (z : Fin 126 → Λ) (v : I → R) (p : Fin 126 × R) := actR a v (z p.1,p.2)
def star (R : Type) [CommRing R] (i : I) : R := if i = τ then 1 else 0
def uP (a : I → Λ) (i : Fin 27) := a (P i) + e 7
def stepR (a : I → Λ) (w : Fin 27 → R) (v : I → R) (i : Fin 27) :=
  actR a v (uP a i, -(s (a τ) (uP a i) : R) * w i)
def chart (a : I → Λ) (w : Fin 27 → R) :=
  (List.finRange 27).foldl (stepR a w) (star R)

def Frame.indexP (h : Frame a z) (i : Fin 27) := Classical.choose (h.raise_root i)
lemma Frame.indexP_eq (h : Frame a z) (i : Fin 27) :
    z (h.indexP i) + a τ = a (P i) ∧ z (h.indexP i) 7 = 1 :=
  Classical.choose_spec (h.raise_root i)
lemma Frame.indexP_z (h : Frame a z) (i : Fin 27) : z (h.indexP i) = uP a i := by
  rw [eq_sub_of_add_eq (h.indexP_eq i).1,h.low,sub_neg_eq_add,uP]
lemma Frame.up_hit (h : Frame a z) (i : Fin 27) : uP a i + a τ = a (P i) := by
  rw [← h.indexP_z]
  exact (h.indexP_eq i).1
lemma Frame.up_one (h : Frame a z) (i : Fin 27) : uP a i 7 = 1 := by
  rw [← h.indexP_z]
  exact (h.indexP_eq i).2

lemma Frame.stepR_low (h : Frame a z) (w : Fin 27 → R) (v : I → R) (i : Fin 27)
    (j : I) (hj : a j 7 ≤ 0) :
    stepR a w v i j = v j + (if P i = j then w i * v τ else 0) := by
  dsimp only [stepR,actR]
  rw [Finset.sum_eq_single τ]
  · have hp : pair (uP a i) (a τ) = -1 := by
      rw [← h.indexP_z]
      exact (h.shift (h.indexP_eq i).1).1
    simp only [h.up_hit,h.ai.eq_iff]
    split
    · have hs : -(s (a τ) (uP a i) : R) * s (uP a i) (a τ) = 1 := by
        rw [s_comm1 _ _ hp,Int.cast_neg,neg_neg,← Int.cast_mul,s_square,Int.cast_one]
      linear_combination w i * v τ * hs
    · rw [mul_zero]
  · intro b _ hb
    apply ite_eq_right
    intro he
    have e := congrFun he 7
    rw [Pi.add_apply,h.up_one] at e
    exact hb (h.low_unique b (by omega))
  · simp

lemma Frame.fold_low (h : Frame a z) (w : Fin 27 → R) (v : I → R)
    (l : List (Fin 27)) (hl : l.Nodup) :
    l.foldl (stepR a w) v τ = v τ ∧
    ∀ j, l.foldl (stepR a w) v (P j) = v (P j) + if j ∈ l then w j * v τ else 0 := by
  induction l generalizing v with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    obtain ⟨eτ,ep⟩ := ih (stepR a w v i) hl
    have he : stepR a w v i τ = v τ := by
      rw [h.stepR_low w v i τ (by rw [h.grade.1];decide),ite_eq_right (by simp [P,τ]),add_zero]
    refine ⟨eτ.trans he,?_⟩
    intro j
    rw [List.foldl_cons,ep,he,h.stepR_low _ _ _ _ (le_of_eq (h.grade.2.2 j).1)]
    by_cases e : i = j
    · subst j; simp [hi]
    · simp [P,e,Ne.symm e]

lemma Frame.chart_low (h : Frame a z) (w : Fin 27 → R) :
    chart a w τ = 1 ∧ ∀ i, chart a w (P i) = w i := by
  obtain ⟨eτ,ep⟩ := h.fold_low w (star R) (List.finRange 27) (List.nodup_finRange _)
  exact ⟨eτ.trans (by simp [star]), fun i => by simpa [chart,star,τ,P] using ep i⟩

def Frame.path (h : Frame a z) (w : Fin 27 → R) : List (Fin 126 × R) :=
  (List.finRange 27).map fun i => (h.indexP i, -(s (a τ) (uP a i) : R) * w i)
lemma Frame.path_fold (h : Frame a z) (w : Fin 27 → R) (v : I → R) :
    (h.path w).foldl (actZ a z) v = (List.finRange 27).foldl (stepR a w) v := by
  simp only [path,List.foldl_map,actZ,h.indexP_z]
  rfl

end
end ECT

namespace ECT
noncomputable section
open Finset

variable {R : Type} [CommRing R] {a : I → Λ} {z : Fin 126 → Λ}


def degree (a : I → Λ) (i : I) : ℕ := (a i 7 + 1).toNat

lemma Frame.degree_low (h : Frame a z) : degree a τ = 0 := by
  rw [degree,h.grade.1]; rfl

lemma Frame.degree_zero (h : Frame a z) (i : I) (hd : degree a i = 0) : i = τ := by
  unfold degree at hd
  exact h.low_unique i (by omega)

lemma Frame.degree_step (h : Frame a z) (i : Fin 27) (j b : I)
    (he : uP a i + a b = a j) : degree a j = 1 + degree a b := by
  have e := congrFun he 7
  rw [Pi.add_apply,h.up_one] at e
  have hb : -1 ≤ a b 7 := by
    by_contra! hn
    have hh := h.low_unique b (by omega)
    rw [hh,h.grade.1] at hn
    omega
  unfold degree
  omega

lemma Frame.scale_step (h : Frame a z) (w : Fin 27 → R) (t : R) (v y : I → R)
    (hy : ∀ j, y j = t ^ degree a j * v j) (i : Fin 27) (j : I) :
    stepR a (t • w) y i j = t ^ degree a j * stepR a w v i j := by
  dsimp only [stepR,actR,Pi.smul_apply,smul_eq_mul]
  rw [hy,mul_add]
  congr 1
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  split
  · rename_i he
    rw [hy,h.degree_step i j b he,pow_add,pow_one]
    ring
  · simp

lemma Frame.scale_chart (h : Frame a z) (w : Fin 27 → R) (t : R) (j : I) :
    chart a (t • w) j = t ^ degree a j * chart a w j := by
  have hh (l : List (Fin 27)) (v y : I → R) (hy : ∀ b, y b = t ^ degree a b * v b) :
      l.foldl (stepR a (t • w)) y j = t ^ degree a j * l.foldl (stepR a w) v j := by
    induction l generalizing v y with
    | nil => exact hy _
    | cons i l ih => exact ih _ _ (h.scale_step w t v y hy i)
  apply hh
  intro b
  by_cases hb : b = τ
  · subst b; rw [h.degree_low,pow_zero,one_mul]
  · simp [star,hb]

lemma Frame.chart_values (h : Frame a z) (w : Fin 27 → R) :
    chart a w τ = 1 ∧ (∀ i, chart a w (P i) = w i) ∧
      ∀ t : R, (∀ i, chart a (t • w) (X i) = t ^ 2 * chart a w (X i)) ∧
        chart a (t • w) T = t ^ 3 * chart a w T := by
  refine ⟨(h.chart_low w).1,(h.chart_low w).2,fun t => ⟨fun i => ?_,?_⟩⟩
  · rw [h.scale_chart,degree,(h.grade.2.2 i).2]; rfl
  · rw [h.scale_chart,degree,h.grade.2.1]; rfl

end
end ECT

namespace ECT
noncomputable section
open Finset

variable {R : Type} [CommRing R] {a : I → Λ} {z : Fin 126 → Λ}


def orbit (a : I → Λ) (z : Fin 126 → Λ) (c : R) (l : List (Fin 126 × R)) :=
  c • l.foldl (actZ a z) (star R)
def moments (a : I → Λ) (v : I → R) (i : I) :=
  v τ ^ degree a i * v i = v τ * chart a (fun j => v (P j)) i

variable {k : Type} [Field k]

lemma Frame.actZ_word (h : Frame a z) (l : List (Fin 126 × k)) (v : I → k) :
    l.foldl (actZ a z) v = h.word l v := by
  rw [h.word_apply]; rfl

lemma Frame.chart_word (h : Frame a z) (w : Fin 27 → k) :
    h.word (h.path w) (star k) = chart a w := by
  rw [← h.actZ_word,h.path_fold,chart]

variable [CharZero k]

lemma Frame.zero_chart (h : Frame a z) (v : I → k) (hv : v τ ≠ 0) (hz : zeroSet a z v) :
    v = v τ • chart a ((v τ)⁻¹ • fun j => v (P j)) := by
  let w := (v τ)⁻¹ • fun j => v (P j)
  let x := (h.word (h.path w)).symm v
  have he : h.word (h.path w) x = v := LinearEquiv.apply_symm_apply _ _
  have hx : zeroSet a z x := (h.word_zero _ _).mp (he.symm ▸ hz)
  have hf := he
  rw [← h.actZ_word,h.path_fold] at hf
  obtain ⟨ht,hp⟩ := h.fold_low w x (List.finRange 27) (List.nodup_finRange _)
  rw [hf] at ht hp
  have hu : ∀ j, x (P j) = 0 := by
    intro j
    have e := hp j
    rw [ite_eq_left (List.mem_finRange j),← ht] at e
    change v (P j) = x (P j) + (v τ)⁻¹ * v (P j) * v τ at e
    rw [mul_right_comm,inv_mul_cancel₀ hv,one_mul] at e
    exact (add_right_cancel (show x (P j) + v (P j) = 0 + v (P j) by rw [zero_add]; exact e.symm))
  have er : x = v τ • star k := by
    rw [h.reduced x (ht ▸ hv) hu hx,← ht]
    rfl
  rw [er,map_smul,h.chart_word] at he
  exact he.symm

lemma Frame.moments_zero (h : Frame a z) (v : I → k) (hv : v τ ≠ 0) (hz : zeroSet a z v)
    (i : I) : moments a v i := by
  have ee := congrFun (h.zero_chart v hv hz) i
  rw [Pi.smul_apply,smul_eq_mul,h.scale_chart] at ee
  unfold moments
  calc
    _ = v τ ^ degree a i *
        (v τ * ((v τ)⁻¹ ^ degree a i * chart a (fun j => v (P j)) i)) :=
      congrArg (fun x => v τ ^ degree a i * x) ee
    _ = _ := by
      rw [mul_left_comm,← mul_assoc (v τ ^ degree a i),← mul_pow,mul_inv_cancel₀ hv,one_pow,one_mul]

lemma Frame.moments_char (h : Frame a z) (c : k) (l : List (Fin 126 × k)) (i : I) :
    moments a (orbit a z c l) i := by
  by_cases hv : orbit a z c l τ = 0
  · unfold moments
    rw [hv,zero_mul]
    by_cases hd : degree a i = 0
    · rw [h.degree_zero i hd,hv,mul_zero]
    · rw [zero_pow hd,zero_mul]
  have hc : c ≠ 0 := by intro e; apply hv; rw [orbit,e,zero_smul]; rfl
  apply h.moments_zero _ hv
  rw [orbit,zero_smul_iff _ _ hc,h.actZ_word,h.word_zero]
  exact h.ray_zero k false

end
end ECT

namespace ECT
noncomputable section
open Finset

variable {R : Type} [CommRing R] {a : I → Λ} {z : Fin 126 → Λ}


variable {S : Type} [CommRing S]

lemma map_actR (f : R →+* S) (v : I → R) (u : Λ) (c : R) :
    f ∘ actR a v (u,c) = actR a (f ∘ v) (u,f c) := by
  funext j
  simp only [actR,Function.comp_apply,map_add,map_mul,map_sum,apply_ite f,map_intCast,map_zero]

lemma map_foldR (f : R →+* S) (w : Fin 27 → R) (l : List (Fin 27)) (v : I → R) :
    f ∘ l.foldl (stepR a w) v = l.foldl (stepR a (f ∘ w)) (f ∘ v) := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons,List.foldl_cons,ih,stepR,map_actR,map_mul,map_neg,map_intCast]
    rfl

lemma map_star (f : R →+* S) : f ∘ star R = star S := by
  funext i
  simp only [Function.comp_apply,star,apply_ite f,map_one,map_zero]

lemma map_chart (f : R →+* S) (w : Fin 27 → R) :
    f ∘ chart a w = chart a (f ∘ w) := by
  rw [chart,map_foldR,map_star,chart]

def map_path (f : R →+* S) (l : List (Fin 126 × R)) :=
  l.map fun p => (p.1,f p.2)

lemma map_foldZ (f : R →+* S) (l : List (Fin 126 × R)) (v : I → R) :
    f ∘ l.foldl (actZ a z) v = (map_path f l).foldl (actZ a z) (f ∘ v) := by
  induction l generalizing v with
  | nil => rfl
  | cons p l ih =>
    rw [List.foldl_cons,ih,actZ,map_actR]
    rfl

lemma map_orbit (f : R →+* S) (c : R) (l : List (Fin 126 × R)) :
    f ∘ orbit a z c l = orbit a z (f c) (map_path f l) := by
  have he : f ∘ (c • l.foldl (actZ a z) (star R)) =
      f c • (f ∘ l.foldl (actZ a z) (star R)) := by
    funext i
    simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,map_mul]
  rw [orbit,he,map_foldZ,map_star,orbit]

lemma map_moments (f : R →+* S) (v : I → R) (i : I) :
    moments a (f ∘ v) i ↔ f (v τ ^ degree a i * v i) =
      f (v τ * chart a (fun j => v (P j)) i) := by
  have he := congrFun (map_chart (a := a) f (fun j => v (P j))) i
  rw [Function.comp_apply] at he
  rw [moments,map_mul,map_pow,map_mul,he]
  rfl

lemma Frame.moments_dom [IsDomain R] [CharZero R] (h : Frame a z) (c : R)
    (l : List (Fin 126 × R)) (i : I) : moments a (orbit a z c l) i := by
  let f := algebraMap R (FractionRing R)
  have hh := h.moments_char (f c) (map_path f l) i
  rw [← map_orbit,map_moments] at hh
  exact IsFractionRing.injective R (FractionRing R) hh

lemma Frame.moments_all (h : Frame a z) (c : R) (l : List (Fin 126 × R)) (i : I) :
    moments a (orbit a z c l) i := by
  let x : R → MvPolynomial R ℤ := MvPolynomial.X
  let f : MvPolynomial R ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) id
  have fx (b : R) : f (x b) = b := by simp [f,x]
  let l' := l.map fun p => (p.1,x p.2)
  have he : map_path f l' = l := by simp [map_path,l',List.map_map,Function.comp_def,fx]
  have hh := h.moments_dom (x c) l' i
  have hu := (map_moments (a := a) f (orbit a z (x c) l') i).mpr (congrArg f hh)
  rw [map_orbit,fx,he] at hu
  exact hu

end
end ECT

namespace ECT
noncomputable section
open Finset

variable {R : Type} [CommRing R] {a : I → Λ} {z : Fin 126 → Λ}


lemma Frame.chart_equiv (h : Frame a z) (hf : IsField R) (v : I → R) (hv : v τ ≠ 0) :
    (∃ (c : R) (l : List (Fin 126 × R)), c ≠ 0 ∧ v = orbit a z c l) ↔
      ∃! w : Fin 27 → R, v = v τ • chart a w := by
  constructor
  · intro hc
    have hh (i : I) : moments a v i := by
      obtain ⟨c,l,_,rfl⟩ := hc
      exact h.moments_all c l i
    obtain ⟨u,hu⟩ := hf.mul_inv_cancel hv
    refine ⟨u • (fun j => v (P j)),?_,?_⟩
    · funext i
      rw [Pi.smul_apply,smul_eq_mul,h.scale_chart]
      have em := hh i
      unfold moments at em
      calc
        _ = (v τ * u) ^ degree a i * v i := by rw [hu,one_pow,one_mul]
        _ = u ^ degree a i * (v τ ^ degree a i * v i) := by rw [mul_pow,mul_comm _ (u ^ _),mul_assoc]
        _ = _ := by rw [em,mul_left_comm]
    · intro w hw
      funext i
      have he := congrFun hw (P i)
      rw [Pi.smul_apply,smul_eq_mul,(h.chart_low w).2] at he
      rw [Pi.smul_apply,smul_eq_mul,he,← mul_assoc,mul_comm u,hu,one_mul]
  · rintro ⟨w,hw,_⟩
    refine ⟨v τ,h.path w,hv,?_⟩
    rw [orbit,h.path_fold]
    exact hw

end
end ECT

namespace OCIdeal
noncomputable section
open MvPolynomial
variable {R J : Type} [CommRing R]

abbrev A (R J : Type) [CommRing R] := MvPolynomial (Option J) R
abbrev E (J : Type) := Option J →₀ ℕ

def bump (a : E J) : E J := Finsupp.single none a.degree + a.erase none

lemma bump_none (a : E J) : bump a none = a.degree := by simp [bump]

lemma bump_some (a : E J) (j : J) : bump a (some j) = a (some j) := by simp [bump]

lemma deg_none (a : E J) : a none + (a.erase none).degree = a.degree := by
  simpa only [map_add,Finsupp.degree_single] using
    congrArg Finsupp.degree (Finsupp.single_add_erase none a)

lemma bump_inj : Function.Injective (bump (J:=J)) := by
  intro a b h
  have hs (j : J) : a (some j) = b (some j) := by rw [← bump_some,h,bump_some]
  have hd : a.degree = b.degree := by rw [← bump_none,h,bump_none]
  have he : a.erase none = b.erase none := by
    ext i
    cases i <;> simp [hs]
  ext i
  cases i with
  | none =>
    have ha := deg_none a
    rw [hd,he] at ha
    exact Nat.add_right_cancel (ha.trans (deg_none b).symm)
  | some j => exact hs j

lemma bump_add_none (a : E J) (n : ℕ) :
    bump (a + Finsupp.single none n) = bump a + Finsupp.single none n := by
  ext i
  cases i <;> simp [bump_none,bump_some]

lemma bump_add_some (a : E J) (j : J) (n : ℕ) :
    bump (a + Finsupp.single (some j) n) =
      bump a + Finsupp.single none n + Finsupp.single (some j) n := by
  ext i
  cases i <;> simp [bump_none,bump_some]

def scale : A R J →ₐ[R] A R J := aeval (fun o =>
  Option.elim o (X none : A R J) (fun i => X none * X (some i)))

lemma scale_monomial (a : E J) (r : R) :
    scale (monomial a r) = monomial (bump a) r := by
  induction a using Finsupp.induction₂ with
  | zero =>
    have hb : bump (0 : E J) = 0 := by simp [bump]
    rw [hb]
    change scale (C r) = C r
    exact aeval_C _ _
  | add_single i n a _ _ ih =>
    rw [monomial_add_single,map_mul,map_pow,ih]
    cases i with
    | none =>
      rw [bump_add_none,monomial_add_single]
      simp [scale]
    | some j =>
      rw [bump_add_some,monomial_add_single,monomial_add_single,mul_assoc]
      simp [scale,mul_pow]

lemma coeff_bump (a : E J) (f : A R J) :
    (scale f).coeff (bump a) = f.coeff a := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial b r => simp only [scale_monomial,coeff_monomial,bump_inj.eq_iff]
  | add f g hf hg => rw [map_add]; exact congrArg₂ (· + ·) hf hg

lemma scale_inj : Function.Injective (scale (R:=R) (J:=J)) := by
  intro f g h
  ext a
  rw [← coeff_bump,h,coeff_bump]

lemma scale_reverse (n : ℕ) (f : A R J) (h : (X none)^n ∣ scale f) :
    f ∈ idealOfVars (Option J) R ^ n := by
  classical
  obtain ⟨g,hg⟩ := h
  rw [mem_pow_idealOfVars_iff']
  intro a ha
  have hn : ¬ Finsupp.single none n ≤ bump a := by
    intro hle
    exact ha.not_ge (by simpa [bump_none] using hle none)
  rw [← coeff_bump,hg,mul_comm,X_pow_eq_monomial,coeff_mul_monomial',ite_eq_right hn]

end
end OCIdeal

namespace OCIdeal
noncomputable section
open MvPolynomial
variable {R J : Type} [CommRing R] (c : J → R)

def shift : A R J →ₐ[R] A R J := aeval (fun o =>
  Option.elim o (X none : A R J) (fun i => C (c i) + X (some i)))

def unshift : A R J →ₐ[R] A R J := aeval (fun o =>
  Option.elim o (X none : A R J) (fun i => X (some i) - C (c i)))

def phi : A R J →ₐ[R] A R J := aeval (fun o =>
  Option.elim o (X none : A R J) (fun i => C (c i) + X none * X (some i)))

def K : Ideal (A R J) :=
  Ideal.span (insert (X none) (Set.range (fun j => X (some j) - C (c j))))

lemma shift_cancel (f : A R J) : unshift c (shift c f) = f := by
  have he : (unshift c).comp (shift c) = AlgHom.id R (A R J) := by
    ext i
    cases i <;> simp [shift,unshift,algebraMap_eq]
  exact DFunLike.congr_fun he f

lemma phi_shift (f : A R J) : phi c f = scale (shift c f) := by
  have he : phi c = scale.comp (shift c) := by
    ext i
    cases i <;> simp [shift,scale,phi,algebraMap_eq]
  exact DFunLike.congr_fun he f

lemma phi_inj : Function.Injective (phi c) := by
  intro f g h
  rw [phi_shift,phi_shift] at h
  exact (shift_cancel c f).symm.trans
    ((congrArg (unshift c) (scale_inj h)).trans (shift_cancel c g))

lemma map_powers (φ : A R J →ₐ[R] A R J) (S : Set (A R J)) (I : Ideal (A R J))
    (hm : ∀ x ∈ S, φ x ∈ I) {n : ℕ} {f : A R J} (hf : f ∈ Ideal.span S ^ n) :
    φ f ∈ I^n := by
  have hsub : Ideal.map φ (Ideal.span S) ≤ I := by
    rw [Ideal.map_span,Ideal.span_le]
    rintro _ ⟨x,hx,rfl⟩
    exact hm x hx
  have hmap := Ideal.mem_map_of_mem φ hf
  rw [Ideal.map_pow] at hmap
  exact (pow_le_pow_left' hsub n) hmap

lemma criterion (n : ℕ) (f : A R J) : f ∈ K c ^ n ↔ (X none)^n ∣ phi c f := by
  constructor
  · intro hf
    rw [← Ideal.mem_span_singleton,← Ideal.span_singleton_pow]
    refine map_powers (phi c) _ _ ?_ hf
    intro x hx
    rw [Ideal.mem_span_singleton]
    rcases hx with rfl|⟨j,rfl⟩
    · simp [phi]
    · simp [phi,algebraMap_eq]
  · intro h
    rw [phi_shift] at h
    have hs := scale_reverse n (shift c f) h
    rw [← shift_cancel c f]
    refine map_powers (unshift c) _ _ ?_ hs
    rintro _ ⟨i,rfl⟩
    apply Ideal.subset_span
    cases i with
    | none => simp [unshift]
    | some j => exact Set.mem_insert_of_mem _ ⟨j,by simp [unshift]⟩

lemma clear_den (f : A R J) : ∃ (n : ℕ) (g : A R J), phi c g = (X none)^n * f := by
  have hu : phi c (X none) = X none := by simp [phi]
  induction f using MvPolynomial.induction_on with
  | C r => exact ⟨0,C r,by simp [phi,algebraMap_eq]⟩
  | add f g hf hg =>
    obtain ⟨n,a,ha⟩ := hf
    obtain ⟨m,b,hb⟩ := hg
    refine ⟨n+m,X none^m*a + X none^n*b,?_⟩
    rw [map_add,map_mul,map_mul,map_pow,map_pow,hu,ha,hb,pow_add]
    ring
  | mul_X f i hf =>
    obtain ⟨n,a,ha⟩ := hf
    cases i with
    | none => exact ⟨n,a*X none,by rw [map_mul,hu,ha,mul_assoc]⟩
    | some j =>
      have he : phi c (X (some j) - C (c j)) = X none * X (some j) := by
        simp [phi,algebraMap_eq]
      refine ⟨n+1,a*(X (some j) - C (c j)),?_⟩
      rw [map_mul,ha,he,pow_succ]
      ring

end
end OCIdeal

namespace OCIdeal

lemma run {R J : Type} [CommRing R] (c : J → R) :
    let A := MvPolynomial (Option J) R
    let x : J → A := fun j => MvPolynomial.X (some j)
    let u : A := MvPolynomial.X none
    let y := fun j : J => (MvPolynomial.C (c j) : A)
    let φ : A →ₐ[R] A := MvPolynomial.aeval
      (fun o => Option.elim o u (fun i => y i + u * x i))
    let K := Ideal.span (insert u (Set.range (fun j => x j - y j)))
    Function.Injective φ ∧
    (∀ (n : ℕ) (f : A), (f ∈ K ^ n ↔ u ^ n ∣ φ f)) ∧
    ∀ f : A, ∃ (n : ℕ) (g : A), φ g = u ^ n * f :=
  ⟨phi_inj c,criterion c,clear_den c⟩

end OCIdeal


theorem Conjectures.LanglandsBridges.OppositeCellNormalDeformation : (by
  classical
  exact
    ∀ (R : Type) [CommRing R],
      let Λ := Fin 8 → ℤ
      let D := fun a b : Fin 8 → ℤ =>
        (∑ i : Fin 8, a i * b i) - a 0 * b 1 - a 0 * b 2 - a 2 * b 3 -
          a 0 * b 4 - a 4 * b 5 - a 5 * b 6 - a 6 * b 7
      let e := fun (i j : Fin 8) => if i = j then (1 : ℤ) else 0
      let pair := fun a b : Λ => D a b + D b a
      let θ : Λ := ![6,3,4,2,5,4,3,2]
      let β := θ - e 7
      let I := Unit ⊕ (Fin 27 ⊕ (Fin 27 ⊕ Unit))
      let τ : I := Sum.inl ()
      let P : Fin 27 → I := fun i => Sum.inr (Sum.inl i)
      let X : Fin 27 → I := fun i => Sum.inr (Sum.inr (Sum.inl i))
      let T : I := Sum.inr (Sum.inr (Sum.inr ()))
      ∀ (a : I → Λ) (z : Fin 126 → Λ),
        Function.Injective a → Set.range a = {u | D u u = 1 ∧ pair u β = 1} →
        Function.Injective z → Set.range z = {u | D u u = 1 ∧ pair u β = 0} →
        a τ = -(e 7) → a T = θ →
        (∀ i, a (P i) 6 = 1 ∧ a (P i) 7 = 0 ∧ a (X i) = β - a (P i)) →
        let s := fun u v : Λ => if D u v % 2 = 0 then (1 : ℤ) else -1
        let V := I → R
        let act := fun (v : V) (p : Λ × R) (j : I) =>
          v j + p.2 * ∑ i, if p.1 + a i = a j then (s p.1 (a i) : R) * v i else 0
        let star : V := fun i => if i = τ then 1 else 0
        let W := Fin 27 → R
        let step := fun (w : W) (v : V) (i : Fin 27) =>
          let u := a (P i) + e 7
          act v (u, -(s (a τ) u : R) * w i)
        ∀ F : W → V, F = (fun w => (List.finRange 27).foldl (step w) star) →
          (∀ w : W, F w τ = 1 ∧ (∀ i, F w (P i) = w i) ∧
            ∀ t : R, (∀ i, F (t • w) (X i) = t ^ 2 * F w (X i)) ∧
              F (t • w) T = t ^ 3 * F w T) ∧
          (IsField R → ∀ v : V, v τ ≠ 0 →
            ((∃ (c : R) (l : List (Fin 126 × R)), c ≠ 0 ∧
              v = c • l.foldl (fun y p => act y (z p.1, p.2)) star) ↔
              ∃! w : W, v = v τ • F w)) ∧
          (∀ (r : ℕ) (t : Fin r → R) (w : Fin r → W), 0 < r → (∀ i, IsUnit (t i)) →
            let J := Fin r × (Fin 27 ⊕ Bool)
            let A := MvPolynomial (Option J) R
            let x : J → A := fun j => MvPolynomial.X (some j)
            let u : A := MvPolynomial.X none
            let y := fun j : J => (MvPolynomial.C (t j.1 *
              Sum.elim (fun i => F (w j.1) (X i))
                (fun b => if b then F (w j.1) T else 0) j.2) : A)
            let φ : A →ₐ[R] A := MvPolynomial.aeval
              (fun o => Option.elim o u (fun i => y i + u * x i))
            let K := Ideal.span (insert u (Set.range (fun j => x j - y j)))
            Fintype.card J = 29 * r ∧ Function.Injective φ ∧
            (∀ (n : ℕ) (f : A), (f ∈ K ^ n ↔ u ^ n ∣ φ f)) ∧
            ∀ f : A, ∃ (n : ℕ) (g : A), φ g = u ^ n * f)) := by
  classical
  intro R _ Λ D e pair θ β I τ P X T a z hai har hzi hzr hl ht hm s V act star W step F hF
  have hf : ECT.Frame a z := ⟨hai,har,hzi,hzr,hl,ht,hm⟩
  subst F
  refine ⟨hf.chart_values,hf.chart_equiv,?_⟩
  intro r t w _ _ J A x u y φ K
  refine ⟨by simp [J,Nat.mul_comm],?_⟩
  exact OCIdeal.run (R := R) (J := J) (fun j => t j.1 *
    Sum.elim (fun i => ECT.chart a (w j.1) (X i))
      (fun b => if b then ECT.chart a (w j.1) T else 0) j.2)
