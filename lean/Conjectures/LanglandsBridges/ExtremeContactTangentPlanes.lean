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
def step (a : I → Λ) (z : Fin 126 → Λ) (v : V k) (p : W k) :=
  U a z p.1 p.2.2 (U a z p.2.1 p.2.2⁻¹ (U a z p.1 p.2.2 v))
def rep (a : I → Λ) (z : Fin 126 → Λ) (l : List (W k)) (v : V k) :=
  l.foldl (step a z) v
end
end ECT

namespace ECT
noncomputable section
variable {k : Type} [Field k]

def restrictPlane (k : Type) [Field k] (b : Bool) :
    V k →ₗ[k] k × (Fin 27 → k) where
  toFun v := (v (if b then τ else T), fun i => v (if b then P i else X i))
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

lemma plane_ker (k : Type) [Field k] (b : Bool) :
    Submodule.span k (plane k b) = (restrictPlane k b).ker := by
  have e : plane k b = ((restrictPlane k b).ker : Set (V k)) := by
    ext v
    change (_ ∧ _) ↔ (_, _) = (0 : k × (Fin 27 → k))
    rw [Prod.mk.injEq]
    exact and_congr_right' (funext_iff.symm)
  rw [e, Submodule.span_eq]

lemma plane_rank (k : Type) [Field k] (b : Bool) :
    Module.finrank k ↥(Submodule.span k (plane k b)) = 28 := by
  have hf : Function.Surjective (restrictPlane k b) := by
    rintro ⟨c,u⟩
    refine ⟨Sum.elim (fun _ => c) (Sum.elim u (Sum.elim u (fun _ => c))), ?_⟩
    cases b <;> rfl
  rw [plane_ker]
  have eq := (restrictPlane k b).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf, finrank_top, Module.finrank_prod] at eq
  have dv : Module.finrank k (V k) = 56 := by simp [V,I]
  have dc : Module.finrank k (Fin 27 → k) = 27 := by simp
  rw [Module.finrank_self, dc, dv] at eq
  exact Nat.add_left_cancel (show 28 + Module.finrank k ↥(restrictPlane k b).ker = 28 + 28 from eq)

lemma plane_compl (k : Type) [Field k] :
    IsCompl (Submodule.span k (plane k false)) (Submodule.span k (plane k true)) := by
  have hd : Disjoint (Submodule.span k (plane k false)) (Submodule.span k (plane k true)) := by
    rw [plane_ker, plane_ker, Submodule.disjoint_def]
    intro v h₁ h₂
    change (v T, fun i => v (X i)) = ((0 : k), (0 : Fin 27 → k)) at h₁
    change (v τ, fun i => v (P i)) = ((0 : k), (0 : Fin 27 → k)) at h₂
    funext j
    rcases j with _ | (i | (i | _))
    · exact congrArg Prod.fst h₂
    · exact congrFun (congrArg Prod.snd h₂) i
    · exact congrFun (congrArg Prod.snd h₁) i
    · exact congrArg Prod.fst h₁
  refine IsCompl.of_eq hd.eq_bot ?_
  apply Submodule.eq_top_of_finrank_eq
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span k (plane k false)) (Submodule.span k (plane k true))
  rw [hd.eq_bot, plane_rank, plane_rank] at h
  simpa [V,I] using h

lemma plane_endpoints (f : I → k) (hl : f τ = 0) (ht : f T = 0)
    (h : ∀ i, f (P i) ≠ 0 ∧ f (X i) ≠ 0) (v : V k) :
    (∀ i, f i * v i = 0) ↔ ∃ c d : k, v = c • ray k false + d • ray k true := by
  constructor
  · intro hz
    refine ⟨v τ, v T, ?_⟩
    funext j
    rcases j with _ | (i | (i | _))
    · simp [ray, τ, T]
    · have e := (mul_eq_zero.mp (hz (P i))).resolve_left (h i).1
      simpa [ray, τ, T, P] using e
    · have e := (mul_eq_zero.mp (hz (X i))).resolve_left (h i).2
      simpa [ray, τ, T, X] using e
    · simp [ray, τ, T]
  · rintro ⟨c,d,rfl⟩ j
    rcases j with _ | (i | (i | _)) <;> simp [ray, τ, T] at hl ht ⊢ <;> simp [hl,ht]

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
lemma s_flip (u v : Λ) (h : D u u = 1) :
    s u v * s (-u) (u + v) = -1 := by
  unfold s
  rw [D_neg_left,D_add_right,h]
  split <;> split <;> omega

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

lemma Frame.step_pair (h : Frame a z) (ht : z t = -z r)
    (he : z r + a i = a j) (c : k) (hc : c ≠ 0) (v : V k) :
    step a z v (r,t,c) j = c * s (z r) (a i) * v i ∧
    step a z v (r,t,c) i = c⁻¹ * s (z t) (a j) * v j := by
  obtain ⟨hi,hj⟩ := h.shift he
  have he' : z t + a j = a i := by rw [ht,← he,neg_add_cancel_left]
  have hi' : pair (z r) (a i) ≠ 1 := by omega
  have hj' : pair (z t) (a j) ≠ 1 := by rw [ht,pair_neg_left,hj]; decide
  have hs : (s (z r) (a i) : k) * s (z t) (a j) = -1 := by
    rw [← Int.cast_mul,ht,← he,s_flip _ _ (h.alpha r).1,Int.cast_neg,Int.cast_one]
  have hid : U a z t c⁻¹ (U a z r c v) i = c⁻¹ * s (z t) (a j) * v j := by
    dsimp only [U,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [h.root_miss hi',h.root_hit he',Pi.add_apply,Pi.smul_apply,smul_eq_mul,h.root_hit he]
    field_simp
    linear_combination c * v i * hs
  change U a z r c (U a z t c⁻¹ (U a z r c v)) j = _ ∧
      U a z r c (U a z t c⁻¹ (U a z r c v)) i = _
  constructor
  · change U a z t c⁻¹ (U a z r c v) j + c * root a z r _ j = _
    rw [h.root_hit he,hid]
    dsimp only [U,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [h.root_miss hj',h.root_hit he]
    field_simp
    linear_combination c * v j * hs
  · change U a z t c⁻¹ (U a z r c v) i + c * root a z r _ i = _
    rw [h.root_miss hi',mul_zero,add_zero,hid]

lemma Frame.step_fixed (h : Frame a z) (ht : z t = -z r)
    (hi : pair (z r) (a i) = 0) (c : k) (v : V k) :
    step a z v (r,t,c) i = v i := by
  have h1 : pair (z r) (a i) ≠ 1 := by omega
  have h2 : pair (z t) (a i) ≠ 1 := by rw [ht,pair_neg_left,hi]; decide
  simp only [step,U,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    h.root_miss h1,h.root_miss h2,mul_zero,add_zero]

def reflect (u v : Λ) := v - pair u v • u

lemma Frame.transport (h : Frame a z) (ht : z t = -z r) (c : k) (hc : c ≠ 0) (i : I) :
    ∃ j d, a j = reflect (z r) (a i) ∧ d ≠ 0 ∧
      ∀ v : V k, step a z v (r,t,c) j = d * v i := by
  rcases h.bound r i with he | he | he
  · obtain ⟨j,hj⟩ := h.forward he
    refine ⟨j,c * s (z r) (a i), ?_,mul_ne_zero hc (s_value _ _ _),
      fun v => (h.step_pair ht hj c hc v).1⟩
    rw [reflect,he,neg_one_smul,sub_neg_eq_add,add_comm,hj]
  · exact ⟨i,1,by simp [reflect,he],one_ne_zero,
      fun v => by rw [one_mul]; exact h.step_fixed ht he c v⟩
  · obtain ⟨j,hj⟩ := h.forward (r := t) (i := i) (by rw [ht,pair_neg_left,he])
    have e : z r + a j = a i := by rw [← hj,ht,add_neg_cancel_left]
    refine ⟨j,c⁻¹ * s (z t) (a i), ?_,mul_ne_zero (inv_ne_zero hc) (s_value _ _ _),
      fun v => (h.step_pair ht e c hc v).2⟩
    rw [reflect,he,one_smul,← e,add_comm,add_sub_cancel_right]

end
end ECT

namespace ECT
noncomputable section

lemma pair_smul_right (x y : Λ) (n : ℤ) : pair x (n • y) = n * pair x y := by
  simp only [pair,D,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_succ]
  ring

def b₁ : Λ := ![0,0,0,0,0,0,1,1]
def b₂ : Λ := ![2,1,1,0,2,2,1,1]
def b₃ : Λ := ![4,2,3,2,3,2,1,1]

lemma ortho_three : pair b₂ b₁ = 0 ∧ pair b₃ b₁ = 0 ∧ pair b₃ b₂ = 0 := by
  norm_num [pair,D,b₁,b₂,b₃,Fin.sum_univ_succ]

lemma sum_three : b₃ + (b₂ + (b₁ + -(e 7))) = θ := by
  funext i
  fin_cases i <;> rfl

lemma cross_grade {v : Λ} (hv : pair v β = 1) :
    (reflect b₃ (reflect b₂ (reflect b₁ v))) 7 = 1 - v 7 := by
  obtain ⟨h21,h31,h32⟩ := ortho_three
  have ht := congrArg (pair v) sum_three
  simp only [pair_add_right, pair_high, pair_low,pair_comm v b₁,pair_comm v b₂,pair_comm v b₃] at ht
  rw [pair_beta] at hv
  simp only [reflect,pair_sub_right,pair_smul_right,h21,h31,h32,mul_zero,sub_zero,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul,show b₁ 7 = 1 from rfl,
    show b₂ 7 = 1 from rfl,show b₃ 7 = 1 from rfl,mul_one]
  omega

variable {k : Type} [Field k] {a : I → Λ} {z : Fin 126 → Λ}

def valid (z : Fin 126 → Λ) (p : W k) := z p.2.1 = -z p.1 ∧ p.2.2 ≠ 0

lemma Frame.advance (h : Frame a z) (i : I)
    (u : Λ) (hu : D u u = 1) (hu' : pair u β = 0) (hi : pair u (a i) = -1) :
    ∃ (p : W k) (j : I), valid z p ∧ z p.1 = u ∧ a j = u + a i ∧
      ∀ v : V k, step a z v p j = v i := by
  obtain ⟨r,hr⟩ : u ∈ Set.range z := by rw [h.zr]; exact ⟨hu,hu'⟩
  obtain ⟨t,ht⟩ : -u ∈ Set.range z := by
    rw [h.zr]
    exact ⟨by rw [D_neg_left,D_neg_right,neg_neg,hu], by rw [pair_neg_left,hu',neg_zero]⟩
  have he : z t = -z r := by rw [ht,hr]
  obtain ⟨j,hj⟩ := h.forward (r := r) (i := i) (by rw [hr,hi])
  let c := (s (z r) (a i) : k)
  have hc : c ≠ 0 := s_value _ _ _
  refine ⟨(r,t,c),j,⟨he,hc⟩,hr,by rw [← hr,hj],?_⟩
  intro v
  rw [(h.step_pair he hj c hc v).1]
  change (s (z r) (a i) : k) * s (z r) (a i) * v i = _
  rw [← Int.cast_mul,s_square,Int.cast_one,one_mul]

lemma Frame.triple (h : Frame a z) (k : Type) [Field k] :
    ∃ p q r : W k, valid z p ∧ valid z q ∧ valid z r ∧ z p.1 = b₁ ∧ z q.1 = b₂ ∧
      z r.1 = b₃ ∧ ∀ v : V k, rep a z [p,q,r] v T = v τ := by
  obtain ⟨h21,h31,h32⟩ := ortho_three
  obtain ⟨p,i,hp,ep,ei,fp⟩ := h.advance (k := k) τ b₁
    (by norm_num [b₁,D,Fin.sum_univ_succ]) (by rw [pair_beta]; rfl)
    (by rw [h.low,pair_low]; rfl)
  obtain ⟨q,j,hq,eq,ej,fq⟩ := h.advance (k := k) i b₂
    (by norm_num [b₂,D,Fin.sum_univ_succ]) (by rw [pair_beta]; rfl)
    (by rw [ei,h.low,pair_add_right,h21,pair_low]; rfl)
  obtain ⟨r,l,hr,er,el,fr⟩ := h.advance (k := k) j b₃
    (by norm_num [b₃,D,Fin.sum_univ_succ]) (by rw [pair_beta]; rfl)
    (by rw [ej,ei,h.low,pair_add_right,pair_add_right,h32,h31,pair_low]; rfl)
  have e : l = T := h.ai (by rw [el,ej,ei,h.low,h.high,sum_three])
  subst l
  refine ⟨p,q,r,hp,hq,hr,ep,eq,er,?_⟩
  intro v
  change step a z (step a z (step a z v p) q) r T = _
  rw [fr,fq,fp]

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

lemma Frame.plane_false (h : Frame a z) (v : V k) :
    v ∈ plane k false ↔ ∀ i, 1 ≤ a i 7 → v i = 0 := by
  change v T = 0 ∧ (∀ i, v (X i) = 0) ↔ _
  constructor
  · rintro ⟨hT,hX⟩ i hi
    rcases index_cases i with rfl | ⟨l,rfl⟩ | ⟨l,rfl⟩ | rfl
    · rw [h.grade.1] at hi; omega
    · rw [(h.grade.2.2 l).1] at hi; omega
    · exact hX l
    · exact hT
  · exact fun hv => ⟨hv _ (by rw [h.grade.2.1]; decide),fun l => hv _ (by rw [(h.grade.2.2 l).2])⟩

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

lemma Frame.cross (h : Frame a z) (F : V k → V k)
    (hend : ∀ v, F v T = v τ)
    (move : ∀ i, ∃ j d, a j 7 = 1 - a i 7 ∧ d ≠ 0 ∧ ∀ v, F v j = d * v i) :
    F (ray k false) = ray k true ∧ F '' plane k false = plane k true := by
  choose σ d he hd hm using move
  have inj : Function.Injective σ := by
    intro i j e
    by_contra hne
    have hh := hm i (δ k i)
    rw [e,hm j] at hh
    simp [δ,Ne.symm hne] at hh
    exact hd i hh.symm
  have sur := Finite.surjective_of_injective inj
  have e : σ τ = T := by
    obtain ⟨i,hi⟩ := sur T
    have h' := hm i (δ k τ)
    rw [hi,hend] at h'
    have ei : i = τ := by
      by_contra hn
      simp [δ,hn] at h'
    exact ei ▸ hi
  constructor
  · funext j
    by_cases hj : j = T
    · subst j
      rw [hend]
      simp [ray]
    obtain ⟨i,rfl⟩ := sur j
    have hi : i ≠ τ := fun hh => hj (by rw [hh,e])
    rw [hm]
    simp [ray,hi,hj]
  · ext v
    rw [Set.mem_image,h.plane_true]
    constructor
    · rintro ⟨u,hu,rfl⟩ j hj
      obtain ⟨i,rfl⟩ := sur j
      rw [he] at hj
      rw [hm, (h.plane_false u).mp hu i (by omega),mul_zero]
    · intro hv
      refine ⟨fun i => (d i)⁻¹ * v (σ i), (h.plane_false _).mpr ?_, ?_⟩
      · intro i hi
        rw [hv _ (by rw [he]; omega),mul_zero]
      · funext j
        obtain ⟨i,rfl⟩ := sur j
        rw [hm,mul_inv_cancel_left₀ (hd i)]

lemma Frame.move (h : Frame a z) (k : Type) [Field k] (b : Bool) :
    ∃ l : List (W k), (∀ p ∈ l, valid z p) ∧
      rep a z l (ray k false) = ray k b ∧ rep a z l '' plane k false = plane k b := by
  cases b with
  | false => exact ⟨[], by simp, rfl, Set.image_id _⟩
  | true =>
    obtain ⟨p,q,r,hp,hq,hr,ep,eq,er,he⟩ := h.triple k
    refine ⟨[p,q,r], ?_, h.cross _ he ?_⟩
    · simpa using And.intro hp (And.intro hq hr)
    · intro i
      obtain ⟨j,x,hj,hx,mx⟩ := h.transport hp.1 _ hp.2 i
      obtain ⟨l,y,hl,hy,my⟩ := h.transport hq.1 _ hq.2 j
      obtain ⟨u,t,hu,ht,mt⟩ := h.transport hr.1 _ hr.2 l
      refine ⟨u,t * (y*x),?_,mul_ne_zero ht (mul_ne_zero hy hx),?_⟩
      · rw [hu,hl,hj,ep,eq,er,cross_grade (h.weight i).2]
      · intro v
        change step a z (step a z (step a z v p) q) r u = _
        rw [mt,my,mx,mul_assoc,mul_assoc]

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

lemma two_ne [CharP k 3] : (2 : k) ≠ 0 := by
  have e := CharP.cast_eq_zero k 3
  norm_num at e
  intro h
  apply one_ne_zero (α := k)
  linear_combination e - h

lemma Frame.tangent_delta [CharP k 3] (h : Frame a z) (i : I)
    (hi : ∃ j, pair (a i) (a j) = 1) (v : V k) :
    tangent a z (δ k i) v ↔ v (opp i) = 0 ∧ ∀ j, pair (a i) (a j) = 1 → v (opp j) = 0 := by
  constructor
  · intro ht
    constructor
    · obtain ⟨j,hj⟩ := hi
      obtain ⟨r,he⟩ := h.neighbor.mpr hj
      have e := (ht r).2
      rw [h.tor_equation,(h.shift he).1,Int.cast_neg,Int.cast_one] at e
      exact (mul_eq_zero.mp e).resolve_left
        (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne) (s_value _ _ _))
          (neg_ne_zero.mpr one_ne_zero))
    · intro j hj
      obtain ⟨r,he⟩ := h.neighbor.mpr hj
      have e := (ht r).1
      rw [h.root_equation he] at e
      exact (mul_eq_zero.mp e).resolve_left
        (mul_ne_zero (mul_ne_zero two_ne (s_value _ _ _)) (s_value _ _ _))
  · rintro ⟨h0,hj⟩ r
    constructor
    · by_cases he : pair (z r) (a i) = -1
      · obtain ⟨j,e⟩ := h.forward he
        rw [h.root_equation e,hj j (h.neighbor.mp ⟨r,e⟩),mul_zero]
      · have hn : pair (z r) (a (opp i)) ≠ 1 := by rw [h.pair_opp]; omega
        rw [h.root_zero r i he,h.br_left,h.root_miss hn]
        simp [br]
    · rw [h.tor_equation,h0,mul_zero]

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

lemma Frame.high_neighbor (h : Frame a z) (j : I) :
    pair (a T) (a j) = 1 ↔ ∃ l, j = X l := by
  rw [h.high,pair_comm,pair_high]
  constructor
  · intro ej
    rcases index_cases j with rfl|⟨l,rfl⟩|⟨l,rfl⟩|rfl
    · rw [h.grade.1] at ej; contradiction
    · rw [(h.grade.2.2 l).1] at ej; contradiction
    · exact ⟨l,rfl⟩
    · rw [h.grade.2.1] at ej; contradiction
  · rintro ⟨l,rfl⟩
    exact (h.grade.2.2 l).2

lemma Frame.ray_tangent [CharP k 3] (h : Frame a z) (b : Bool) (v : V k) :
    tangent a z (ray k b) v ↔ v ∈ plane k b := by
  cases b
  · have ex : ∃ j, pair (a τ) (a j) = 1 := ⟨P 0,(h.low_neighbor _).mpr ⟨0,rfl⟩⟩
    change tangent a z (δ k τ) v ↔ v T = 0 ∧ ∀ i, v (X i) = 0
    rw [h.tangent_delta τ ex]
    exact ⟨fun ⟨ht,hx⟩ => ⟨ht,fun i => hx (P i) ((h.low_neighbor _).mpr ⟨i,rfl⟩)⟩,
      fun ⟨ht,hx⟩ => ⟨ht,by
        intro j hj
        obtain ⟨i,rfl⟩ := (h.low_neighbor _).mp hj
        exact hx i⟩⟩
  · have ex : ∃ j, pair (a T) (a j) = 1 := ⟨X 0,(h.high_neighbor _).mpr ⟨0,rfl⟩⟩
    change tangent a z (δ k T) v ↔ v τ = 0 ∧ ∀ i, v (P i) = 0
    rw [h.tangent_delta T ex]
    exact ⟨fun ⟨ht,hx⟩ => ⟨ht,fun i => hx (X i) ((h.high_neighbor _).mpr ⟨i,rfl⟩)⟩,
      fun ⟨ht,hx⟩ => ⟨ht,by
        intro j hj
        obtain ⟨i,rfl⟩ := (h.high_neighbor _).mp hj
        exact hx i⟩⟩

lemma Frame.ray_zero (h : Frame a z) (k : Type) [Field k] [CharP k 3] (b : Bool) :
    ∀ r, br a (ray k b) (root a z r (ray k b)) = 0 ∧
      br a (ray k b) (tor a z r (ray k b)) = 0 := by
  have hm : ray k b ∈ plane k b := by
    cases b <;> simp [plane,ray,τ,T,P,X]
  intro r
  obtain ⟨h1,h2⟩ := ((h.ray_tangent b _).mpr hm) r
  rw [← two_mul] at h1 h2
  exact ⟨(mul_eq_zero.mp h1).resolve_left two_ne,(mul_eq_zero.mp h2).resolve_left two_ne⟩

lemma Frame.endpoint_pairing (h : Frame a z) (j : Fin 6) :
    pair (e (Fin.castAdd 2 j)) (a τ) = 0 ∧ pair (e (Fin.castAdd 2 j)) (a T) = 0 := by
  rw [h.low,h.high,pair_low,pair_high]
  have e6 : e (Fin.castAdd 2 j) 6 = 0 := by fin_cases j <;> rfl
  have e7 : e (Fin.castAdd 2 j) 7 = 0 := by fin_cases j <;> rfl
  rw [e6,e7]
  decide

end
end ECT



theorem Conjectures.LanglandsBridges.ExtremeContactTangentPlanes : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 3],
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
        let V := I → k
        let root := fun (r : Fin 126) (v : V) (j : I) =>
          ∑ i, if z r + a i = a j then (s (z r) (a i) : k) * v i else 0
        let tor := fun (r : Fin 126) (v : V) (j : I) => (pair (z r) (a j) : k) * v j
        let br := fun v w : V => ∑ i, ∑ j,
          if a i + a j = β then (s (a i) (a j) : k) * v i * w j else 0
        let zero := fun v : V => ∀ r, br v (root r v) = 0 ∧ br v (tor r v) = 0
        let tangent := fun v w : V => ∀ r,
          br w (root r v) + br v (root r w) = 0 ∧
          br w (tor r v) + br v (tor r w) = 0
        let ray := fun (b : Bool) (i : I) => if i = (if b then T else τ) then (1 : k) else 0
        let plane := fun (b : Bool) =>
          {v : V | v (if b then τ else T) = 0 ∧ ∀ i, v (if b then P i else X i) = 0}
        let H := fun (h : Fin 6 → k) (i : I) =>
          ∑ j, h j * (pair (e (Fin.castAdd 2 j)) (a i) : k)
        let U := fun (r : Fin 126) (c : k) (v : V) => v + c • root r v
        let W := Fin 126 × Fin 126 × k
        let step := fun (v : V) (p : W) =>
          U p.1 p.2.2 (U p.2.1 p.2.2⁻¹ (U p.1 p.2.2 v))
        let rep := fun (l : List W) (v : V) => l.foldl step v
        (∀ h : Fin 6 → k, (∀ i, H h (P i) ≠ 0 ∧ H h (X i) ≠ 0) →
          ∀ v : V, ((∀ i, H h i * v i = 0) ↔
            ∃ c d : k, v = c • ray false + d • ray true)) ∧
        (∀ b : Bool, zero (ray b) ∧
          (∀ v : V, (tangent (ray b) v ↔ v ∈ plane b)) ∧
          Module.finrank k ↥(Submodule.span k (plane b)) = 28 ∧
          ∃ l : List W, (∀ p ∈ l, z p.2.1 = -z p.1 ∧ p.2.2 ≠ 0) ∧
            rep l (ray false) = ray b ∧ (rep l '' plane false) = plane b) ∧
        IsCompl (Submodule.span k (plane false)) (Submodule.span k (plane true))) := by
  classical
  intro k _ _ _ Λ D e pair θ β I τ P X T a z hai har hzi hzr hl ht hm
    s V root tor br zero tangent ray plane H U W step rep
  have hf : ECT.Frame a z := ⟨hai,har,hzi,hzr,hl,ht,hm⟩
  refine ⟨?_,fun b => ⟨hf.ray_zero k b,hf.ray_tangent b,ECT.plane_rank k b,
    hf.move k b⟩,ECT.plane_compl k⟩
  intro h hH
  apply ECT.plane_endpoints (H h) _ _ hH
  · apply Finset.sum_eq_zero
    intro j _
    change h j * (ECT.pair (ECT.e (Fin.castAdd 2 j)) (a ECT.τ) : k) = 0
    rw [(hf.endpoint_pairing j).1,Int.cast_zero,mul_zero]
  · apply Finset.sum_eq_zero
    intro j _
    change h j * (ECT.pair (ECT.e (Fin.castAdd 2 j)) (a ECT.T) : k) = 0
    rw [(hf.endpoint_pairing j).2,Int.cast_zero,mul_zero]
