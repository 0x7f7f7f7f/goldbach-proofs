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

lemma Frame.NAN [CharP k 3] (h : Frame a z) {v w : V k} (hh : tangent a z v w)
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

lemma Frame.tangent_act [CharP k 3] (h : Frame a z) {v w : V k} (hh : tangent a z v w)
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

lemma Frame.tangent_action [CharP k 3] (h : Frame a z) (v w : V k) (r : Fin 126) (c : k) :
    tangent a z ((h.action r c) v) ((h.action r c) w) ↔ tangent a z v w := by
  refine ⟨fun ht => ?_,fun ht => h.tangent_act ht r c⟩
  have hu : tangent a z (U a z r c v) (U a z r c w) := ht
  simpa only [h.inverse] using h.tangent_act hu r (-c)

def zeroSet (a : I → Λ) (z : Fin 126 → Λ) (v : V k) := ∀ r,
  br a v (root a z r v) = 0 ∧ br a v (tor a z r v) = 0

lemma zero_iff [CharP k 3] (v : V k) : zeroSet a z v ↔ tangent a z v v := by
  simp only [tangent,zeroSet,← two_mul,mul_eq_zero,show (2 : k) ≠ 0 from two_ne,
    false_or]

lemma Frame.zero_act [CharP k 3] (h : Frame a z) (v : V k) (r : Fin 126) (c : k) :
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

lemma Frame.word_tangent [CharP k 3] (h : Frame a z) (l : List (Fin 126 × k)) (v w : V k) :
    tangent a z (h.word l v) (h.word l w) ↔ tangent a z v w := by
  induction l generalizing v w with
  | nil => rfl
  | cons p l ih =>
    exact (ih (h.action p.1 p.2 v) (h.action p.1 p.2 w)).trans
      (h.tangent_action v w _ _)

lemma Frame.word_zero [CharP k 3] (h : Frame a z) (l : List (Fin 126 × k)) (v : V k) :
    zeroSet a z (h.word l v) ↔ zeroSet a z v := by
  rw [zero_iff,zero_iff,h.word_tangent]

def Reach (a : I → Λ) (z : Fin 126 → Λ) (v w : V k) := ∃ l, List.foldl (act a z) v l = w

lemma Reach.self (v : V k) : Reach a z v v := ⟨[],rfl⟩
lemma Reach.single (v : V k) (r : Fin 126) (c : k) : Reach a z v (U a z r c v) := ⟨[(r,c)],rfl⟩

lemma Reach.chain {u v w : V k} (e₁ : Reach a z u v) (e₂ : Reach a z v w) : Reach a z u w := by
  obtain ⟨l,rfl⟩ := e₁
  obtain ⟨m,rfl⟩ := e₂
  exact ⟨l++m, List.foldl_append⟩

lemma Reach.symm {v w : V k} (he : Reach a z v w) (h : Frame a z) : Reach a z w v := by
  obtain ⟨l,rfl⟩ := he
  induction l generalizing v with
  | nil => exact Reach.self v
  | cons p l ih =>
    refine (ih (v := act a z v p)).chain ?_
    exact ⟨[(p.1,-p.2)],h.inverse v p.1 p.2⟩

lemma Reach.reps (l : List (W k)) (v : V k) : Reach a z v (rep a z l v) := by
  induction l generalizing v with
  | nil => exact Reach.self v
  | cons p l ih =>
    refine Reach.chain ?_ (ih (step a z v p))
    exact ⟨[(p.1,p.2.2),(p.2.1,p.2.2⁻¹),(p.1,p.2.2)],rfl⟩

lemma Reach.zero [CharP k 3] {v w : V k} (he : Reach a z v w) (h : Frame a z)
    (hv : zeroSet a z v) : zeroSet a z w := by
  obtain ⟨l,rfl⟩ := he
  rw [← h.word_apply,h.word_zero]
  exact hv

lemma Frame.pivot (h : Frame a z) (v : V k) (hv : v ≠ 0) :
    ∃ w, Reach a z v w ∧ w τ ≠ 0 := by
  by_contra! hn
  have hu (w : V k) (he : Reach a z v w) : w ∈ plane k true := by
    change w τ = 0 ∧ ∀ i, w (P i) = 0
    refine ⟨hn _ he,?_⟩
    intro i
    have hp : pair (a (P i)) (a τ) = 1 := by
      rw [pair_comm]
      exact (h.low_neighbor _).mpr ⟨_,rfl⟩
    obtain ⟨r,hr⟩ := h.neighbor.mpr hp
    have e := hn _ (he.chain (Reach.single w r 1))
    change w τ + 1 * root a z r w τ = 0 at e
    rw [hn _ he,zero_add,one_mul,h.root_hit hr] at e
    exact (mul_eq_zero.mp e).resolve_left (s_value _ _ _)
  obtain ⟨l,_,_,hl⟩ := h.move k true
  obtain ⟨w,hw,hw'⟩ := hl.symm ▸ hu v (Reach.self v)
  have hr : Reach a z w v  := by rw [← hw']; exact Reach.reps l w
  have hx := hu _ (hr.symm h)
  have ez : w = 0 := by
    funext i
    rcases index_cases i with rfl|⟨j,rfl⟩|⟨j,rfl⟩|rfl
    · exact hx.1
    · exact hx.2 j
    · exact hw.2 j
    · exact hw.1
  obtain ⟨m,em⟩ := hr
  rw [← h.word_apply,ez,map_zero] at em
  exact hv em.symm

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

lemma Frame.clear_set (h : Frame a z) (v : V k) (hv : v τ ≠ 0) (S : Finset (Fin 27)) :
    ∃ w, Reach a z v w ∧ w τ ≠ 0 ∧ ∀ i ∈ S, w (P i) = 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨v,Reach.self v,hv,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨w,he,hw,hz⟩ := ih
    obtain ⟨r,hr,hr'⟩ := h.raise_root i
    let x := (s (z r) (a τ) : k) * w τ
    have hx : x ≠ 0 := mul_ne_zero (s_value _ _ _) hw
    let c := -w (P i) / x
    refine ⟨U a z r c w,he.chain (Reach.single _ _ _),?_,?_⟩
    · have hn : z r + a τ ≠ a τ := by rw [hr]; exact (h.ai.ne (by simp [P,τ]))
      change w τ + c * root a z r w τ ≠ 0
      rw [h.raise_miss w hr' τ (by rw [h.grade.1]; decide) hn,mul_zero,add_zero]
      exact hw
    · intro j hj
      change w (P j) + c * root a z r w (P j) = 0
      rcases mem_insert.mp hj with rfl|hj
      · rw [h.root_hit hr]
        exact (show w (P _) + -w (P _) / x * x = 0 by rw [div_mul_cancel₀ _ hx,add_neg_cancel])
      · have hn : z r + a τ ≠ a (P j) := by
          rw [hr]
          intro ee
          have hij := h.ai ee
          simp only [P,Sum.inr.injEq,Sum.inl.injEq] at hij
          exact hi (hij.symm ▸ hj)
        rw [h.raise_miss w hr' _ (le_of_eq (h.grade.2.2 j).1) hn,hz _ hj,mul_zero,zero_add]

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

lemma Frame.upper_rem [CharP k 3] (h : Frame a z) (v : V k) (hv : v ∈ plane k true)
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

lemma Frame.reduced [CharP k 3] (h : Frame a z) (v : V k) (ht : v τ ≠ 0)
    (hp : ∀ i, v (P i) = 0) (hz : zeroSet a z v) : v = v τ • δ k τ := by
  let w := v - v τ • δ k τ
  have hw : w ∈ plane k true := by
    change w τ = 0 ∧ ∀ i, w (P i) = 0
    simp [w,δ,τ,P] at hp ⊢
    exact hp
  have he : v τ • δ k τ + w = v := add_sub_cancel _ _
  have ez := h.upper_rem w hw (v τ) ht (he.symm ▸ hz)
  exact sub_eq_zero.mp ez

lemma Frame.normal_form [CharP k 3] (h : Frame a z) (v : V k) (hv : v ≠ 0)
    (hz : zeroSet a z v) : ∃ t : k, t ≠ 0 ∧ Reach a z (t • δ k τ) v := by
  obtain ⟨w,he,hw⟩ := h.pivot v hv
  obtain ⟨u,hu,ht,hp⟩ := h.clear_set w hw univ
  have hr := he.chain hu
  have er := h.reduced u ht (fun i => hp i (mem_univ _)) (hr.zero h hz)
  refine ⟨u τ,ht,?_⟩
  rw [← er]
  exact hr.symm h

lemma tangent_smul (v w : V k) (t : k) (ht : t ≠ 0) :
    tangent a z (t • v) w ↔ tangent a z v w := by
  rw [tangent_gen,tangent_gen]
  refine forall_congr' fun A => forall_congr' fun _ => ?_
  simp only [L,map_smul,LinearMap.smul_apply,smul_eq_mul,← mul_add,mul_eq_zero,ht,false_or]

lemma zero_smul_iff [CharP k 3] (v : V k) (t : k) (ht : t ≠ 0) :
    zeroSet a z (t • v) ↔ zeroSet a z v := by
  rw [zero_iff,zero_iff,tangent_smul _ _ _ ht,tangent_gen,tangent_gen]
  refine forall_congr' fun A => forall_congr' fun _ => ?_
  simp only [L,map_smul,LinearMap.smul_apply,smul_eq_mul,← mul_add,mul_eq_zero,ht,false_or]

lemma Frame.cone [CharP k 3] (h : Frame a z) (v : V k) (hv : v ≠ 0) :
    zeroSet a z v ↔ ∃ (t : k) (l : List (Fin 126 × k)), t ≠ 0 ∧
      v = t • l.foldl (act a z) (δ k τ) := by
  constructor
  · intro hz
    obtain ⟨t,ht,l,he⟩ := h.normal_form v hv hz
    rw [← h.word_apply,map_smul,h.word_apply] at he
    exact ⟨t,l,ht,he.symm⟩
  · rintro ⟨t,l,ht,rfl⟩
    rw [zero_smul_iff _ _ ht,← h.word_apply,h.word_zero]
    exact h.ray_zero k false

end
end ECT

namespace ECT
noncomputable section
open Finset

variable {k : Type} [Field k] {a : I → Λ} {z : Fin 126 → Λ}


lemma Frame.cone_basis [CharP k 3] (h : Frame a z) (v : V k) (hv : v ≠ 0)
    (hz : zeroSet a z v) :
    ∃ b : Fin 28 → V k, LinearIndependent k b ∧
      ∀ w : V k, (tangent a z v w ↔ w ∈ Submodule.span k (Set.range b)) := by
  obtain ⟨t,l,ht,rfl⟩ := (h.cone v hv).mp hz
  let F := h.word l
  let S := Submodule.span k (plane k false)
  let b := Module.finBasisOfFinrankEq k S (plane_rank k false)
  let f := F.toLinearMap.comp S.subtype
  have hi : Function.Injective f := F.injective.comp S.subtype_injective
  refine ⟨f ∘ b,b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hi),?_⟩
  intro w
  rw [Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top,← h.word_apply,
    tangent_smul _ _ _ ht,LinearMap.mem_range]
  obtain ⟨x,rfl⟩ := F.surjective w
  have he : x ∈ S ↔ x ∈ plane k false := by
    rw [show S = (restrictPlane k false).ker from plane_ker _ _,LinearMap.mem_ker]
    change (x T, fun i => x (X i)) = ((0 : k), (0 : Fin 27 → k)) ↔
      x T = 0 ∧ ∀ i, x (X i) = 0
    simp only [Prod.mk.injEq,funext_iff,Pi.zero_apply]
  rw [show tangent a z (h.word l (δ k τ)) (F x) ↔ tangent a z (ray k false) x from
    h.word_tangent l _ _,h.ray_tangent,← he]
  constructor
  · exact fun hx => ⟨⟨x,hx⟩,rfl⟩
  · rintro ⟨y,hy⟩
    have e : (y : V k) = x := F.injective hy
    exact e ▸ y.property

end
end ECT

namespace ECT
noncomputable section
variable {a : I → Λ} {z : Fin 126 → Λ}
set_option maxHeartbeats 2200000 in
lemma Frame.diagonal (h : Frame a z) (k : Type) [Field k] [IsAlgClosed k] [CharP k 3] :
        ∀ (R : Type) [CommRing R] (π : R →+* k), Function.Surjective π →
          (∀ r, π r ≠ 0 → IsUnit r) →
          let wt := fun (h : Fin 6 → R) (c : R) (i : I) =>
            (∑ j, h j * (pair (e (Fin.castAdd 2 j)) (a i) : R)) +
              c * (pair (e 6 + e 7) (a i) : R)
          let good := fun h => ∀ i, π (wt h 0 (P i)) ≠ 0 ∧ π (wt h 0 (X i)) ≠ 0
          (∃ h, good h) ∧
          ∀ h, good h → ∃ (u : R) (f g : Fin 27 → R),
            IsUnit u ∧ (∀ i, IsUnit (f i)) ∧
            ∀ (v : I → R) (c : R),
              (∑ i, ∑ j, if a i + a j = β then
                (s (a i) (a j) : R) * v i * wt h c j * v j else 0) =
                2 * (u * c * v τ * v T + ∑ i, (f i + c * g i) * v (P i) * v (X i)) := by
  classical
  intro R _ π _ unit wt good
  have po (i : I) (b : Λ) (hb : b 6 = b 7) : pair b (a (opp i)) = -pair b (a i) := by
    have hβ := pair_beta b
    rw [← h.compl i, pair_add_right, hb] at hβ
    omega
  have wo (H : Fin 6 → R) (c : R) (i : I) : wt H c (opp i) = -wt H c i := by
    have p (j : Fin 6) := po i (e (Fin.castAdd 2 j)) (by fin_cases j <;> rfl)
    have q := po i (e 6 + e 7) (by decide)
    dsimp [wt]
    simp only [p,q,Int.cast_neg,mul_neg,Finset.sum_neg_distrib]
    ring
  constructor
  · let b : Fin 6 → R := ![0,0,1,-1,-1,1]
    have lin (v : Λ) : pair (e 2) v - pair (e 3) v - pair (e 4) v + pair (e 5) v =
        3 * (v 2 - v 3 - v 4 + v 5) - v 6 := by
      norm_num [pair,D,e,Fin.sum_univ_succ]
      ring
    refine ⟨b, ?_⟩
    intro i
    have hh : wt b 0 (P i) =
        ((3 * (a (P i) 2 - a (P i) 3 - a (P i) 4 + a (P i) 5) - a (P i) 6 : ℤ) : R) := by
      rw [← lin]
      simp [wt,b,Fin.sum_univ_succ,Fin.castAdd]
      ring
    have p : π (wt b 0 (P i)) ≠ 0 := by
      rw [hh, (h.mid i).1]
      have hz : (3 : k) = 0 := by simpa using CharP.cast_eq_zero k 3
      simp [map_ofNat, hz]
    refine ⟨p, ?_⟩
    change π (wt b 0 (opp (P i))) ≠ 0
    rw [wo,map_neg]
    exact neg_ne_zero.mpr p
  · intro H hH
    have us (u v : Λ) : IsUnit (s u v : R) := by
      unfold s
      split <;> simp
    refine ⟨(s (a τ) (a T) : R), fun i => (s (a (P i)) (a (X i)) : R) * wt H 0 (X i),
      fun i => (s (a (P i)) (a (X i)) : R) * (pair (e 6 + e 7) (a (X i)) : R),
      us _ _, fun i => (us _ _).mul (unit _ (hH i).2), ?_⟩
    intro v c
    let t := fun i => (s (a i) (a (opp i)) : R) * v i * wt H c (opp i) * v (opp i)
    have tt (i : I) : t (opp i) = t i := by
      dsimp [t]
      rw [opp_opp,h.s_opp,wo,Int.cast_neg]
      ring
    have tw : wt H c T = c := by
      have top (j : Fin 6) := (h.endpoint_pairing j).2
      have ht : pair (e 6 + e 7) (a T) = 1 := by rw [h.high, pair_high]; decide
      simp [wt,top,ht]
    have td (i : I) :
        (∑ j, if a i + a j = β then
          (s (a i) (a j) : R) * v i * wt H c j * v j else 0) = t i := by
      rw [Finset.sum_eq_single (opp i)]
      · rw [ite_eq_left (h.compl i)]
      · intro j _ hj
        exact ite_eq_right (fun h' => hj (h.ai (add_left_cancel (h'.trans (h.compl i).symm))))
      · simp
    simp_rw [td]
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp only [Fintype.sum_unique]
    change t τ + ((∑ i, t (P i)) + ((∑ i, t (X i)) + t T)) = _
    have tX (i : Fin 27) : t (X i) = t (P i) := tt (P i)
    have tT : t T = t τ := tt τ
    have tτ : t τ = (s (a τ) (a T) : R) * c * v τ * v T := by
      change (s (a τ) (a T) : R) * v τ * wt H c T * v T = _
      rw [tw]
      ring
    have tP (i : Fin 27) : t (P i) =
        ((s (a (P i)) (a (X i)) : R) * wt H 0 (X i) +
          c * ((s (a (P i)) (a (X i)) : R) * (pair (e 6 + e 7) (a (X i)) : R))) *
          v (P i) * v (X i) := by
      change (s (a (P i)) (a (X i)) : R) * v (P i) * wt H c (X i) * v (X i) = _
      dsimp [wt]
      ring
    simp_rw [tT,tX,tτ,tP]
    ring
end
end ECT


theorem Conjectures.LanglandsBridges.PuncturedMomentConeFrame : (by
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
        let star : V := fun i => if i = τ then 1 else 0
        let act := fun (v : V) (p : Fin 126 × k) => v + p.2 • root p.1 v
        (∀ v : V, v ≠ 0 →
          (zero v ↔ ∃ (t : k) (l : List (Fin 126 × k)), t ≠ 0 ∧ v = t • l.foldl act star) ∧
          (zero v → ∃ b : Fin 28 → V, LinearIndependent k b ∧
            ∀ w : V, (tangent v w ↔ w ∈ Submodule.span k (Set.range b)))) ∧
        (∀ (R : Type) [CommRing R] (π : R →+* k), Function.Surjective π →
          (∀ r, π r ≠ 0 → IsUnit r) →
          let wt := fun (h : Fin 6 → R) (c : R) (i : I) =>
            (∑ j, h j * (pair (e (Fin.castAdd 2 j)) (a i) : R)) +
              c * (pair (e 6 + e 7) (a i) : R)
          let good := fun h => ∀ i, π (wt h 0 (P i)) ≠ 0 ∧ π (wt h 0 (X i)) ≠ 0
          (∃ h, good h) ∧
          ∀ h, good h → ∃ (u : R) (f g : Fin 27 → R),
            IsUnit u ∧ (∀ i, IsUnit (f i)) ∧
            ∀ (v : I → R) (c : R),
              (∑ i, ∑ j, if a i + a j = β then
                (s (a i) (a j) : R) * v i * wt h c j * v j else 0) =
                2 * (u * c * v τ * v T + ∑ i, (f i + c * g i) * v (P i) * v (X i)))) := by
  classical
  intro k _ _ _ Λ D e pair θ β I τ P X T a z hai har hzi hzr hl ht hm
    s V root tor br zero tangent star act
  have hf : ECT.Frame a z := ⟨hai,har,hzi,hzr,hl,ht,hm⟩
  exact ⟨fun v hv => ⟨hf.cone v hv,hf.cone_basis v hv⟩,hf.diagonal k⟩
