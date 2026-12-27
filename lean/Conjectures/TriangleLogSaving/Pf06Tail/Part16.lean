import Conjectures.TriangleLogSaving.Pf06Tail.Part15

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

open Matrix

variable {ι : Type} [Fintype ι] {U : ι → Finset ℕ}
  {w : ℕ → ℝ} {A B : Finset ℕ} {K : ℝ}

def gram (w : ℕ → ℝ) (A : Finset ℕ) (U : ι → Finset ℕ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => read w A (U i ∆ U j)

def synthesis (U : ι → Finset ℕ) (c : ι → ℝ) (x : ℕ) := ∑ i, c i * signAt (U i) x

omit [Fintype ι] in
theorem gram_hermitian : (gram w A U).IsHermitian := by
  ext i j
  rw [conjTranspose_apply,star_trivial,gram,of_apply,of_apply,symmDiff_comm]

theorem gram_eq (c : ι → ℝ) : c ⬝ᵥ gram w A U *ᵥ c =
    ∑ x ∈ A, w x * synthesis U c x ^ 2 := by
  simp only [dotProduct,mulVec,gram,of_apply,read,synthesis,sq,sum_mul,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  rw [← sign_diff]
  ring

theorem gram_pos (h : ∀ x ∈ A, 0 ≤ w x) (c : ι → ℝ) :
    0 ≤ c ⬝ᵥ gram w A U *ᵥ c := by
  rw [gram_eq]
  exact sum_nonneg fun x a => mul_nonneg (h _ a) (sq_nonneg _)

theorem read_dual (f : ℕ → ℝ) (c : ι → ℝ) :
    (∑ i, c i * read f B (U i)) = ∑ x ∈ B, f x * synthesis U c x := by
  simp only [synthesis,read,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun i _ => by ring

theorem gram_bessel (p : ∀ x ∈ A, 0 ≤ w x) (s : B ⊆ A) (a : ∀ x ∈ B, 1 ≤ w x)
    (kp : 0 ≤ K) (bound : ∀ c : ι → ℝ, c ⬝ᵥ gram w A U *ᵥ c ≤ K * (c ⬝ᵥ c))
    (f : ℕ → ℝ) : ∑ i, read f B (U i) ^ 2 ≤ K * ∑ x ∈ B, f x ^ 2 := by
  let c := fun i => read f B (U i)
  have front : 0 ≤ ∑ x ∈ B, f x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have t : (∑ x ∈ B, synthesis U c x ^ 2) ≤ K * (c ⬝ᵥ c) := by
    apply le_trans _ (bound c)
    rw [gram_eq]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg s (fun x hx _ =>
      mul_nonneg (p _ hx) (sq_nonneg _)))
    exact sum_le_sum fun x hx => le_mul_of_one_le_left (sq_nonneg _) (a x hx)
  have u := (sum_mul_sq_le_sq_mul_sq B f (synthesis U c)).trans
    (mul_le_mul_of_nonneg_left t front)
  rw [← read_dual] at u
  have eq : (∑ i, read f B (U i)^2) = c ⬝ᵥ c := by simp only [dotProduct,c,sq]
  rw [eq]
  rcases lt_or_ge 0 (c ⬝ᵥ c) with h|h
  · apply le_of_mul_le_mul_right _ h
    change (c ⬝ᵥ c)^2 ≤ _ at u
    linarith only [u]
  · exact h.trans (mul_nonneg kp front)

variable {k r : ℕ} {R D E α : ℝ} {S : Finset ℕ}

theorem sparse_bessel (o : Odd r) (a : r*(1-α) < 1) (i : 0 < k) (v : 0 ≤ R)
    (u : Function.Injective U) (s : ∀ j, U j ⊆ S) (t : S.card ≤ k)
    (m : (Fintype.card ι:ℝ) ≤ R^r) (p : ∀ x ∈ A, 0 ≤ w x) (y : 0 ≤ E)
    (d : ∑ x ∈ A, w x ≤ D)
    (e : ∀ V ⊆ S, V.Nonempty → (V.card:ℝ) ≤ α*k → |read w A V| ≤ E)
    (b : B ⊆ A) (h : ∀ x ∈ B, 1 ≤ w x) (f : ℕ → ℝ) :
    ∑ j, read f B (U j)^2 ≤
      (1+R)*(D+(Fintype.card ι:ℝ)*E)*(∑ x ∈ B, f x^2) := by
  have z := (sum_nonneg p).trans d
  refine gram_bessel p b h (by positivity) ?_ f
  refine two_parts o a i s t gram_hermitian (gram_pos p) m z y ?_ ?_
  · intro j
    simp only [gram,of_apply,symmDiff_self,bot_eq_empty,read_empty,abs_of_nonneg (sum_nonneg p)]
    exact d
  · intro j l ne lt
    exact e _ (symmDiff_subset_union.trans (union_subset (s j) (s l)))
      (nonempty_iff_ne_empty.mpr fun q => ne (u (Finset.symmDiff_eq_empty.mp q))) lt

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Correction
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {G : Matrix ι ι ℝ} {N : ℝ} {r : ℕ}

theorem quadratic_trace (h : G.IsHermitian) :
    ∑ i, (h.eigenvalues i)^2 = ∑ i, ∑ j, (G i j)^2 := by
  rw [← spectral_trace h,pow_two,trace]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply,Matrix.mul_apply]
  refine sum_congr rfl fun j _ => ?_
  have u := h.apply i j
  rw [star_trivial] at u
  rw [u,sq]

def weak (h : G.IsHermitian) (N : ℝ) : Finset ι :=
  univ.filter fun j => h.eigenvalues j < -N/2

theorem few (h : G.IsHermitian) (p : 0 < N)
    (a : 4 * (∑ i, ∑ j, (G i j)^2) < r*N^2) :
    (weak h N).card < r := by
  have b : (weak h N).card * N^2 ≤ 4 * (∑ i, (h.eigenvalues i)^2) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ (weak h N))
        (fun i _ _ => sq_nonneg (h.eigenvalues i))) (by norm_num : (0:ℝ) ≤ 4))
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have u := (mem_filter.mp hi).2
    nlinarith [mul_pos (show 0 < -N - 2*h.eigenvalues i by linarith)
      (show 0 < N - 2*h.eigenvalues i by linarith)]
  rw [quadratic_trace h] at b
  exact_mod_cast lt_of_mul_lt_mul_right (b.trans_lt a) (sq_nonneg _)

theorem unitary_product (U : unitary (Matrix ι ι ℝ)) (x y : ι → ℝ) :
    ((U.val *ᵥ x) ⬝ᵥ (U.val *ᵥ y)) = x ⬝ᵥ y := by
  have e : U.valᵀ * U.val = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial,← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self _
  rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,e,one_mulVec]

theorem away (h : G.IsHermitian) (p : 0 < N) (z : ι → ℝ)
    (a : ∀ i ∈ weak h N, z i = 0) :
    ∃ v : ι → ℝ, (∀ i, (h.eigenvalues i + N)*v i = z i) ∧
      N*(v ⬝ᵥ z) ≤ 2 * (z ⬝ᵥ z) := by
  let v (i : ι) := z i / (h.eigenvalues i + N)
  have b (i : ι) (hi : i ∉ weak h N) : N/2 ≤ h.eigenvalues i + N := by
    have q : ¬h.eigenvalues i < -N/2 := fun l => hi (mem_filter.mpr ⟨mem_univ _,l⟩)
    linarith
  refine ⟨v,?_,?_⟩
  · intro i
    by_cases e : i ∈ weak h N
    · simp [v,a _ e]
    · exact mul_div_cancel₀ _ (by linarith [b i e])
  · simp only [dotProduct,mul_sum]
    apply sum_le_sum
    intro i _
    by_cases e : i ∈ weak h N
    · simp [a _ e]
    · have k := b i e
      have t : 0 < h.eigenvalues i + N := by linarith
      unfold v
      rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ t]
      nlinarith only [mul_le_mul_of_nonneg_right k (sq_nonneg (z i))]

theorem solve (h : G.IsHermitian) (p : 0 < N) (y : ι → ℝ)
    (a : ∀ i ∈ weak h N, (star h.eigenvectorUnitary.val *ᵥ y) i = 0) :
    ∃ c : ι → ℝ, (G + N • (1 : Matrix ι ι ℝ)) *ᵥ c = y ∧
      N*(c ⬝ᵥ y) ≤ 2*(y ⬝ᵥ y) := by
  let U := h.eigenvectorUnitary
  let z := star U.val *ᵥ y
  have e : U.val *ᵥ z = y := by
    unfold z
    rw [mulVec_mulVec,show U.val * star U.val = 1 from Unitary.coe_mul_star_self U,one_mulVec]
  obtain ⟨v,b,d⟩ := away h p z a
  have f : (diagonal h.eigenvalues) *ᵥ v + N • v = z := by
    ext i
    simpa only [Pi.add_apply,mulVec_diagonal,Pi.smul_apply,smul_eq_mul,add_mul] using b i
  refine ⟨U.val *ᵥ v,?_,?_⟩
  · have eq := h.spectral_theorem
    rw [RCLike.ofReal_real_eq_id,Function.id_comp,Unitary.conjStarAlgAut_apply] at eq
    have l : G *ᵥ (U.val *ᵥ v) = U.val *ᵥ ((diagonal h.eigenvalues) *ᵥ v) := by
      conv_lhs => rw [eq]
      rw [mulVec_mulVec,Matrix.mul_assoc,Unitary.coe_star_mul_self,Matrix.mul_one,mulVec_mulVec]
    rw [add_mulVec,l,smul_mulVec,one_mulVec,← mulVec_smul,← mulVec_add,f,e]
  · have i := unitary_product U v z
    have j := unitary_product U z z
    rw [e] at i j
    rw [i,j]
    exact d

end Correction

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Correction
open Matrix

variable {ι : Type} [Fintype ι] {r : ℕ}

theorem normal (Y : Fin r → ι → ℝ) (k : Fintype.card ι < r) :
    ∃ a : Fin r → ℝ, (∀ i, |a i| ≤ 1) ∧ (∃ i, |a i| = 1) ∧ ∑ i, a i • Y i = 0 := by
  have h : ¬ LinearIndependent ℝ Y := by
    intro e
    have l := e.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_fin] at l
    exact k.not_ge l
  obtain ⟨b,w,i,p⟩ := Fintype.not_linearIndependent_iff.mp h
  obtain ⟨j,_,q⟩ := exists_max_image univ (fun x => |b x|) ⟨i,mem_univ _⟩
  have d : 0 < |b j| := (abs_pos.mpr p).trans_le (q i (mem_univ _))
  refine ⟨fun x => |b j|⁻¹ * b x,?_,⟨j,?_⟩,?_⟩
  · intro x
    rw [abs_mul,abs_inv,abs_abs,inv_mul_le_iff₀ d,mul_one]
    exact q x (mem_univ _)
  · rw [abs_mul,abs_inv,abs_abs,inv_mul_cancel₀ d.ne']
  · simp only [mul_smul,← smul_sum,w,smul_zero]

theorem mix_norm (Y : Fin r → ι → ℝ) {H : ℝ} (e : ∀ i, Y i ⬝ᵥ Y i ≤ H^2)
    (a : Fin r → ℝ) (p : ∀ i, |a i| ≤ 1) :
    (∑ i, a i • Y i) ⬝ᵥ (∑ i, a i • Y i) ≤ (r * H)^2 := by
  have q : (∑ i, a i ^ 2) ≤ (r:ℝ) := by
    have b := sum_le_sum (s := univ) (fun i _ => pow_le_pow_left₀ (abs_nonneg _) (p i) 2)
    simpa only [sq_abs,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using b
  simp only [dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← sq]
  have m (j : ι) : (∑ i, a i * Y i j)^2 ≤ (r:ℝ) * ∑ i, (Y i j)^2 :=
    (sum_mul_sq_le_sq_mul_sq univ a (fun i => Y i j)).trans
      (mul_le_mul_of_nonneg_right q (sum_nonneg fun _ _ => sq_nonneg _))
  apply (sum_le_sum (fun j _ => m j)).trans
  rw [← mul_sum,sum_comm]
  have v := sum_le_sum (s := univ) (fun i _ => e i)
  simp only [dotProduct,← sq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at v
  rw [mul_pow,pow_two, mul_assoc]
  exact mul_le_mul_of_nonneg_left v (Nat.cast_nonneg _)

variable [DecidableEq ι] {G : Matrix ι ι ℝ} {N H : ℝ}

theorem adjust (h : G.IsHermitian) (p : 0 < N)
    (b : 4*(∑ i, ∑ j, ((G - N • (1 : Matrix ι ι ℝ)) i j)^2) < r*N^2)
    (Y : Fin r → ι → ℝ) (e : ∀ i, Y i ⬝ᵥ Y i ≤ H^2) :
    ∃ (a : Fin r → ℝ) (c : ι → ℝ), (∀ i, |a i| ≤ 1) ∧ (∃ i, |a i| = 1) ∧
      G *ᵥ c = ∑ i, a i • Y i ∧ N*(c ⬝ᵥ G *ᵥ c) ≤ 2*(r * H)^2 := by
  let A := G - N • (1 : Matrix ι ι ℝ)
  have d : A.IsHermitian :=
    h.sub (isHermitian_one.smul (show IsSelfAdjoint N from star_trivial _))
  let B := weak d N
  let U := star d.eigenvectorUnitary.val
  have k : Fintype.card ↥B < r := by
    rw [Fintype.card_coe]
    exact few d p b
  obtain ⟨a,l,v,u⟩ := normal (fun i (j : ↥B) => (U *ᵥ Y i) j) k
  let y := ∑ i, a i • Y i
  have f (j : ι) (hj : j ∈ B) : (U *ᵥ y) j = 0 := by
    have w := congrFun u ⟨j,hj⟩
    simp only [y,mulVec_sum,mulVec_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    simpa using w
  obtain ⟨c,q,g⟩ := solve d p y f
  rw [show A + N • (1 : Matrix ι ι ℝ) = G from sub_add_cancel _ _] at q
  refine ⟨a,c,l,v,q,?_⟩
  rw [q]
  exact g.trans (mul_le_mul_of_nonneg_left (mix_norm Y e a l) (by norm_num))

end Correction

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Correction
open Matrix

variable {ι κ : Type} {r : ℕ} {Q : Finset ℕ} {W : κ → Finset ℕ}
  {j : Fin r → κ} {a : Fin r → ℝ} {U : ι → Finset ℕ}

def pulse (W : κ → Finset ℕ) (j : Fin r → κ) (a : Fin r → ℝ) (x : ℕ) :=
  ∑ i, if x ∈ W (j i) then a i else 0

def block (Q : Finset ℕ) (W : κ → Finset ℕ) (j : Fin r → κ) (U : ι → Finset ℕ)
    (i : Fin r) (l : ι) := read (fun _ => 1) (Q ∩ W (j i)) (U l)

theorem mixed_read (l : ι) : read (pulse W j a) Q (U l) =
    (∑ i, a i • block Q W j U i) l := by
  simp only [pulse,read,sum_mul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,block,
    one_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,← sum_filter]
  congr 1

theorem pulse_height (p : ∀ i, |a i| ≤ 1) (x : ℕ) : |pulse W j a x| ≤ r := by
  apply (abs_sum_le_sum_abs _ _).trans
  have b (i : Fin r) (_ : i ∈ (univ : Finset (Fin r))) :
      |if x ∈ W (j i) then a i else 0| ≤ 1 := by
    split
    · exact p _
    · norm_num
  simpa using sum_le_sum b

theorem pulse_total {H : ℝ} (p : ∀ i, |a i| ≤ 1)
    (b : ∀ v, ((Q ∩ W v).card:ℝ) ≤ H) : ∑ x ∈ Q, |pulse W j a x| ≤ r * H := by
  apply (sum_le_sum (s := Q) (fun x _ =>
    abs_sum_le_sum_abs (fun i => if x ∈ W (j i) then a i else 0) univ)).trans
  rw [sum_comm]
  have m (i : Fin r) (_ : i ∈ (univ : Finset (Fin r))) :
      (∑ x ∈ Q, |if x ∈ W (j i) then a i else 0|) ≤ H := by
    have e : (Q.filter fun x => x ∈ W (j i)) = Q ∩ W (j i) := by ext; simp
    simp only [apply_ite abs,abs_zero,← sum_filter,e,sum_const,nsmul_eq_mul]
    exact (mul_le_of_le_one_right (by positivity) (p i)).trans (b _)
  simpa using sum_le_sum m

theorem at_block (p : Pairwise (fun i k => Disjoint (W i) (W k)))
    (b : Function.Injective j) (i : Fin r) :
    ∑ x ∈ Q ∩ W (j i), pulse W j a x = (Q ∩ W (j i)).card * a i := by
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro x hx
  have h := (mem_inter.mp hx).2
  unfold pulse
  rw [sum_eq_single_of_mem i (mem_univ i),ite_eq_left h]
  intro l _ ne
  exact ite_eq_right fun w => disjoint_left.mp (p (b.ne ne)) w h

theorem off_block (p : Pairwise (fun i k => Disjoint (W i) (W k)))
    {v : κ} (b : v ∉ Set.range j) :
    ∑ x ∈ Q ∩ W v, pulse W j a x = 0 := by
  refine sum_eq_zero fun x hx => sum_eq_zero fun i _ => ?_
  apply ite_eq_right
  intro h
  exact disjoint_left.mp (p (show j i ≠ v from fun e => b ⟨i,e⟩)) h (mem_inter.mp hx).2

variable [Fintype ι]

theorem response (c : ι → ℝ) (i : ι) :
    read (synthesis U c) Q (U i) = (gram (fun _ => 1) Q U *ᵥ c) i := by
  simp only [read,synthesis,gram,mulVec,dotProduct,of_apply,sum_mul,one_mul]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun x _ => ?_
  rw [← sign_diff]
  ring

end Correction

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Correction
open Matrix

variable {ι κ : Type} [Fintype ι] [DecidableEq ι]

def defect (Q : Finset ℕ) (U : ι → Finset ℕ) :=
  ∑ i, ∑ j, ((gram (fun _ => 1) Q U - (Q.card:ℝ) • (1 : Matrix ι ι ℝ)) i j)^2

structure Room (Q : Finset ℕ) (W : κ → Finset ℕ) (U : ι → Finset ℕ)
    (r : ℕ) (b : ℝ) : Prop where
  pos : 0 < (Q.card:ℝ)
  low : 0 < b
  apart : Pairwise (fun i k => Disjoint (W i) (W k))
  sizes : ∀ v, b ≤ ((Q ∩ W v).card:ℝ) ∧ ((Q ∩ W v).card:ℝ) ≤ r*b
  energy : ∀ v, (∑ i, (read (fun _ => 1) (Q ∩ W v) (U i))^2) ≤ (r*b)^2
  spread : 4 * defect Q U < r*(Q.card:ℝ)^2

variable {Q : Finset ℕ} {W : κ → Finset ℕ} {U : ι → Finset ℕ}
  {r : ℕ} {b : ℝ}

theorem Room.correction (u : Room Q W U r b) (j : Fin r → κ) :
    ∃ (a : Fin r → ℝ) (f : ℕ → ℝ), (∀ i, |a i| ≤ 1) ∧ (∃ i, |a i| = 1) ∧
      (∀ i, read f Q (U i) = read (pulse W j a) Q (U i)) ∧
      Q.card * (∑ x ∈ Q, f x ^ 2) ≤ 2*((r:ℝ)^2*b)^2 := by
  have m (i : Fin r) : block Q W j U i ⬝ᵥ block Q W j U i ≤ (r*b)^2 := by
    simp only [block,dotProduct,← sq]
    exact u.energy _
  obtain ⟨a,c,l,k,v,w⟩ := adjust
    (gram_hermitian (w := fun _ => 1) (U := U) (A := Q)) u.pos u.spread _ m
  refine ⟨a,synthesis U c,l,k,?_,?_⟩
  · intro i
    rw [response,mixed_read,v]
  · rw [gram_eq] at w
    simp only [one_mul] at w
    rw [sq (r:ℝ),mul_assoc]
    exact w

omit [Fintype ι] [DecidableEq ι] in
theorem local_abs {f : ℕ → ℝ} {K : Finset ℕ} {T B : ℝ}
    (p : 0 < (Q.card:ℝ)) (s : K ⊆ Q) (e : Q.card * (∑ x ∈ Q, f x ^ 2) ≤ B)
    (l : 0 ≤ T) (u : K.card * B ≤ Q.card * T^2) :
    ∑ x ∈ K, |f x| ≤ T := by
  have c := sum_mul_sq_le_sq_mul_sq K (fun _ => (1:ℝ)) (fun x => |f x|)
  simp only [one_mul,one_pow,sq_abs,sum_const,nsmul_eq_mul,mul_one] at c
  have m : (∑ x ∈ K, |f x|)^2 ≤ T^2 := by
    apply le_of_mul_le_mul_left _ p
    apply le_trans _ u
    apply le_trans (mul_le_mul_of_nonneg_left c p.le)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg s (fun x _ _ => sq_nonneg (f x))) p.le).trans e)
      (Nat.cast_nonneg _)
  exact le_of_sq_le_sq m l

end Correction

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Correction

variable {ι κ : Type} [Fintype ι] [DecidableEq ι]
  {Q : Finset ℕ} {W : κ → Finset ℕ} {U : ι → Finset ℕ}
  {r : ℕ} {b h D N : ℝ}

structure Fits (N b h D : ℝ) (r : ℕ) : Prop where
  lanes : 1 ≤ h
  pos : 0 < D
  size : 2*D*r ≤ b
  point : 8 * (D * (r:ℝ)^2)^2 ≤ N
  segment : 2 * (16*h*(r:ℝ)^2)^2 * (r*b) ≤ N

theorem control_total {f : ℕ → ℝ} (p : 0 < (Q.card:ℝ)) (l : 0 < b)
    (e : Q.card * (∑ x ∈ Q, f x ^ 2) ≤ 2*((r:ℝ)^2*b)^2) :
    ∑ x ∈ Q, |f x| ≤ 2*((r:ℝ)^2*b) := by
  apply local_abs p (Subset.refl Q) e (by positivity)
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ((r:ℝ)^2*b)])
    (Nat.cast_nonneg _)

theorem control_point {f : ℕ → ℝ} (p : 0 < (Q.card:ℝ)) (l : 0 < b)
    (s : Fits Q.card b h D r)
    (e : Q.card * (∑ x ∈ Q, f x ^ 2) ≤ 2*((r:ℝ)^2*b)^2)
    (x : ℕ) (hx : x ∈ Q) : |f x| ≤ b/(2*D) := by
  have d := s.pos
  have y : ({x} : Finset ℕ) ⊆ Q := singleton_subset_iff.mpr hx
  rw [← sum_singleton (f := fun t => |f t|)]
  apply local_abs p y e (by positivity)
  rw [card_singleton,Nat.cast_one,one_mul,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_right s.point (sq_nonneg _))
  exact le_of_eq (by ring)

theorem control_block (u : Room Q W U r b) {f : ℕ → ℝ}
    (s : Fits Q.card b h D r)
    (e : Q.card * (∑ x ∈ Q, f x ^ 2) ≤ 2*((r:ℝ)^2*b)^2) (v : κ) :
    |∑ x ∈ Q ∩ W v, f x| ≤ b/(16*h) := by
  have l := u.low
  have m : 0 < h := by linarith [s.lanes]
  apply (abs_sum_le_sum_abs _ _).trans
  apply local_abs u.pos inter_subset_left e (by positivity)
  apply le_trans (mul_le_mul_of_nonneg_right (u.sizes v).2 (by positivity))
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_right s.segment (sq_nonneg _))
  exact le_of_eq (by ring)

end Correction

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Correction

variable {ι κ : Type} [Fintype ι] [DecidableEq ι]
  {Q : Finset ℕ} {W : κ → Finset ℕ} {U : ι → Finset ℕ}
  {r : ℕ} {b h D : ℝ} {j : Fin r → κ}

theorem real_block (u : Room Q W U r b) (s : Fits Q.card b h D r)
    (l : Function.Injective j) :
    ∃ g : ℕ → ℝ, (∀ x ∈ Q, |g x| ≤ 1) ∧
    (∑ x ∈ Q, |g x|) ≤ 3*(r:ℝ)^2*D ∧ (∀ i, read g Q (U i) = 0) ∧
    (∃ i, D - D/(16*h) ≤ |∑ x ∈ Q ∩ W (j i), g x|) ∧
    (∀ v ∉ Set.range j, |∑ x ∈ Q ∩ W v, g x| ≤ D/(16*h)) := by
  obtain ⟨a,f,ab,⟨i,ai⟩,z,e⟩ := u.correction j
  let g (x : ℕ) := D/b * (pulse W j a x - f x)
  have d := s.pos
  have bp := u.low
  have ph : 0 < h := by linarith [s.lanes]
  have pr : 0 < D/b := by positivity
  have sc : D/b * b = D := div_mul_cancel₀ D bp.ne'
  have sc' : D/b * (b/(16*h)) = D/(16*h) := by rw [← mul_div_assoc,sc]
  have delta (v : κ) :
      |∑ x ∈ Q ∩ W v, g x - D/b * ∑ x ∈ Q ∩ W v, pulse W j a x| ≤ D/(16*h) := by
    simp only [g,← mul_sum,sum_sub_distrib,← mul_sub]
    rw [sub_right_comm,sub_self,zero_sub,mul_neg,abs_neg,abs_mul,abs_of_pos pr]
    exact (mul_le_mul_of_nonneg_left (control_block u s e v) pr.le).trans sc'.le
  refine ⟨g,?_,?_,?_,⟨i,?_⟩,?_⟩
  · intro x hx
    unfold g
    rw [abs_mul,abs_of_pos pr]
    apply le_trans (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      (add_le_add (pulse_height ab x) (control_point u.pos bp s e x hx))) pr.le)
    have m : (r:ℝ) ≤ b/(2*D) := (le_div_iff₀ (by positivity)).mpr
      (by rw [mul_comm]; exact s.size)
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_left m _) pr.le)
    exact le_of_eq (by field_simp;ring)
  · simp only [g,abs_mul,abs_of_pos pr,← mul_sum]
    apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun x _ =>
      abs_sub (pulse W j a x) (f x))) pr.le)
    rw [sum_add_distrib]
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add
      (pulse_total ab (fun v => (u.sizes v).2)) (control_total u.pos bp e)) pr.le)
    exact le_of_eq (by field_simp;ring)
  · intro k
    simp only [read,g,mul_assoc,sub_mul,← mul_sum,sum_sub_distrib]
    have y := z k
    unfold read at y
    rw [y,sub_self,mul_zero]
  · have w : D ≤ |D/b * ∑ x ∈ Q ∩ W (j i), pulse W j a x| := by
      rw [at_block u.apart l,abs_mul,abs_of_pos pr,abs_mul,ai,mul_one,
        abs_of_nonneg (Nat.cast_nonneg _)]
      exact sc.ge.trans (mul_le_mul_of_nonneg_left (u.sizes _).1 pr.le)
    have k := delta (j i)
    rw [abs_sub_comm] at k
    linarith only [w,(abs_sub_abs_le_abs_sub _ _).trans k]
  · intro v hv
    simpa only [off_block u.apart hv,mul_zero,sub_zero] using delta v

end Correction

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Rounding

variable {Q : Finset ℕ} {u d : ℕ → ℝ}

theorem to_edge (p : ∀ x ∈ Q, 0 < u x ∧ u x < 1) (j : ∃ x ∈ Q, d x ≠ 0) :
    ∃ t : ℝ, (∀ x ∈ Q, 0 ≤ u x + t * d x ∧ u x + t * d x ≤ 1) ∧
      ∃ x ∈ Q, u x + t * d x = 0 ∨ u x + t * d x = 1 := by
  let S := Q.filter (fun x => d x ≠ 0)
  let b := fun x => if d x < 0 then -u x / d x else (1-u x) / d x
  obtain ⟨i,hi,mi⟩ := exists_min_image S b (by
    obtain ⟨x,a,e⟩ := j
    exact ⟨x,mem_filter.mpr ⟨a,e⟩⟩)
  have e (x : ℕ) (a : x ∈ S) : 0 < b x ∧
      (u x + b x * d x = 0 ∨ u x + b x * d x = 1) := by
    obtain ⟨q,z⟩ := mem_filter.mp a
    obtain ⟨w,v⟩ := p x q
    rcases z.lt_or_gt with h|h
    · rw [show b x = -u x / d x from ite_eq_left h,div_mul_cancel₀ _ z]
      exact ⟨div_pos_of_neg_of_neg (neg_neg_of_pos w) h,Or.inl (add_neg_cancel _)⟩
    · rw [show b x = (1-u x) / d x from ite_eq_right h.not_gt,div_mul_cancel₀ _ z]
      exact ⟨div_pos (sub_pos.mpr v) h,Or.inr (by ring)⟩
  obtain ⟨v,g⟩ := e i hi
  refine ⟨b i,?_,i,(mem_filter.mp hi).1,g⟩
  intro x hx
  obtain ⟨q,z⟩ := p x hx
  rcases lt_trichotomy (d x) 0 with h|h|h
  · have w := mi x (mem_filter.mpr ⟨hx,h.ne⟩)
    change _ ≤ (if d x < 0 then -u x / d x else (1-u x) / d x) at w
    rw [ite_eq_left h,le_div_iff_of_neg h] at w
    constructor <;> linarith only [w,z,mul_neg_of_pos_of_neg v h]
  · simp only [h,mul_zero,add_zero]
    exact ⟨q.le,z.le⟩
  · have w := mi x (mem_filter.mpr ⟨hx,h.ne'⟩)
    change _ ≤ (if d x < 0 then -u x / d x else (1-u x) / d x) at w
    rw [ite_eq_right h.not_gt,le_div_iff₀ h] at w
    constructor <;> linarith only [w,q,mul_pos v h]

variable {ι : Type} [Fintype ι]

theorem free_direction (V : ℕ → ι → ℝ) (h : Fintype.card ι < Q.card) :
    ∃ d : ℕ → ℝ, (∀ x ∉ Q, d x = 0) ∧ (∃ x ∈ Q, d x ≠ 0) ∧
      ∀ i, ∑ x ∈ Q, d x * V x i = 0 := by
  have n : ¬ LinearIndependent ℝ (fun x : ↥Q => V x) := by
    intro l
    have e := l.fintype_card_le_finrank
    rw [Fintype.card_coe,Module.finrank_pi] at e
    exact h.not_ge e
  obtain ⟨g,r,y,p⟩ := Fintype.not_linearIndependent_iff.mp n
  let d (x : ℕ) := if hx : x ∈ Q then g ⟨x,hx⟩ else 0
  refine ⟨d, fun x hx => dite_eq_right hx, ⟨y,y.property,by simpa [d,y.property]⟩, ?_⟩
  intro i
  rw [← sum_attach]
  have c := congrFun r i
  change ∑ x : ↥Q, d x * V x i = 0
  simpa [d] using c

def loose (Q : Finset ℕ) (u : ℕ → ℝ) : Finset ℕ :=
  Q.filter (fun x => 0 < u x ∧ u x < 1)

theorem compress {u : ℕ → ℝ} (V : ℕ → ι → ℝ) (p : ∀ x ∈ Q, 0 ≤ u x ∧ u x ≤ 1) :
    ∃ w : ℕ → ℝ, (∀ x ∈ Q, 0 ≤ w x ∧ w x ≤ 1) ∧
      (∀ i, ∑ x ∈ Q, w x * V x i = ∑ x ∈ Q, u x * V x i) ∧
      (loose Q w).card ≤ Fintype.card ι := by
  by_cases h : (loose Q u).card ≤ Fintype.card ι
  · exact ⟨u,p,fun _ => rfl,h⟩
  obtain ⟨d,s,j,z⟩ := free_direction V (lt_of_not_ge h)
  obtain ⟨t,q,x,hx,e⟩ := to_edge (u := u) (fun _ a => (mem_filter.mp a).2) j
  let v (a : ℕ) := u a + t * d a
  have out (y : ℕ) (hy : y ∉ loose Q u) : v y = u y := by
    simp [v,s y hy]
  have vp (y : ℕ) (hy : y ∈ Q) : 0 ≤ v y ∧ v y ≤ 1 := by
    by_cases a : y ∈ loose Q u
    · exact q y a
    · rw [out y a]; exact p y hy
  have dec : (loose Q v).card < (loose Q u).card := by
    apply card_lt_card
    have sub : loose Q v ⊆ loose Q u := by
      intro y hy
      by_contra a
      obtain ⟨b,c⟩ := mem_filter.mp hy
      rw [out y a] at c
      exact a (mem_filter.mpr ⟨b,c⟩)
    refine (ssubset_iff_of_subset sub).mpr ⟨x,hx,?_⟩
    intro a
    obtain ⟨_,b,c⟩ := mem_filter.mp a
    exact e.elim (fun eq => b.ne' eq) (fun eq => c.ne eq)
  obtain ⟨w,m,r,k⟩ := compress (u := v) V vp
  refine ⟨w,m,fun i => (r i).trans ?_,k⟩
  have b : ∑ a ∈ Q, d a * V a i = 0 :=
    (sum_subset (show loose Q u ⊆ Q from filter_subset _ _) (fun a _ ha => by rw [s a ha,zero_mul])).symm.trans (z i)
  simp only [v,add_mul,sum_add_distrib,mul_assoc,← mul_sum,b,mul_zero,add_zero]
termination_by (loose Q u).card

end Rounding

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Rounding

variable {ι : Type} [Fintype ι] {Q : Finset ℕ} {g : ℕ → ℝ}

def orient (x : ℝ) : ℤ := if x < 0 then -1 else 1

theorem orient_norm (x : ℝ) : |(orient x : ℝ)| = 1 := by
  unfold orient
  split <;> norm_num

theorem orient_eq (x : ℝ) : |x| * (orient x : ℝ) = x := by
  unfold orient
  split
  · next h => simp [abs_of_neg h]
  · next h => simp [abs_of_nonneg (le_of_not_gt h)]

def keep (Q : Finset ℕ) (g w : ℕ → ℝ) (x : ℕ) : ℤ :=
  if x ∈ Q ∧ w x = 1 then orient (g x) else 0

theorem keep_bound (w : ℕ → ℝ) (a : ∀ x ∈ Q, 0 ≤ w x ∧ w x ≤ 1)
    (x : ℕ) (hx : x ∈ Q) : |(keep Q g w x:ℝ)| ≤ w x := by
  unfold keep
  split
  · next h => rw [orient_norm,h.2]
  · simpa using (a x hx).1

theorem keep_difference (w : ℕ → ℝ) (a : ∀ x ∈ Q, 0 ≤ w x ∧ w x ≤ 1)
    (v : ℕ → ℝ) (b : ∀ x ∈ Q, |v x| ≤ 1) :
    |∑ x ∈ Q, (keep Q g w x:ℝ)*v x - ∑ x ∈ Q, w x * ((orient (g x):ℝ)*v x)| ≤
    (loose Q w).card := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  let E (x : ℕ) := if 0 < w x ∧ w x < 1 then (1:ℝ) else 0
  have eq : ∑ x ∈ Q, E x = (loose Q w).card := by
    simp [E,loose]
  rw [← eq]
  apply sum_le_sum
  intro x hx
  by_cases h : w x = 1
  · simp [keep,hx,h,E]
  by_cases k : w x = 0
  · simp [keep,hx,k,E]
  have q := a x hx
  have i : 0 < w x ∧ w x < 1 := ⟨q.1.lt_of_ne (Ne.symm k),q.2.lt_of_ne h⟩
  simp only [keep,h,hx,and_false,ite_false,Int.cast_zero,zero_mul,zero_sub,abs_neg,
    abs_mul,orient_norm,one_mul,E,ite_eq_left i,abs_of_nonneg q.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) q.2).trans (b x hx)

theorem signed (V : ι → ℕ → ℝ) (b : ∀ i, ∀ x ∈ Q, |V i x| ≤ 1)
    (a : ∀ x ∈ Q, |g x| ≤ 1) :
    ∃ f : ℕ → ℤ, (∀ x ∉ Q, f x = 0) ∧ (∀ x, |(f x:ℝ)| ≤ 1) ∧
      (∑ x ∈ Q, |(f x:ℝ)|) ≤ ∑ x ∈ Q, |g x| ∧
      ∀ i, |∑ x ∈ Q, (f x:ℝ) * V i x - ∑ x ∈ Q, g x * V i x| ≤
        (Fintype.card ι:ℝ) + 1 := by
  let T : ℕ → Option ι → ℝ := fun x i => i.elim 1 (fun j => (orient (g x):ℝ)*V j x)
  obtain ⟨w,p,r,k⟩ := compress T (u := fun x => |g x|) (Q := Q)
    (fun x hx => ⟨abs_nonneg _,a x hx⟩)
  have m : ∑ x ∈ Q, w x = ∑ x ∈ Q, |g x| := by simpa [T] using r none
  refine ⟨keep Q g w,fun x hx => by simp [keep,hx],?_,?_,?_⟩
  · intro x
    by_cases h : x ∈ Q
    · exact (keep_bound _ p x h).trans (p x h).2
    · simp [keep,h]
  · exact (sum_le_sum (keep_bound w p)).trans m.le
  · intro i
    have t : ∑ x ∈ Q, w x * ((orient (g x):ℝ)*V i x) = ∑ x ∈ Q, g x * V i x := by
      refine (r (some i)).trans (sum_congr rfl fun x _ => ?_)
      change |g x| * ((orient (g x):ℝ)*V i x) = _
      rw [← mul_assoc,orient_eq]
    rw [← t]
    apply (keep_difference w p _ (b i)).trans
    rw [Fintype.card_option] at k
    exact_mod_cast k

end Rounding

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Signal

abbrev Vec := ℕ → ℤ

def cost (P : Finset ℕ) (f : Vec) : ℝ := ∑ x ∈ P, |(f x:ℝ)|
def area (T : Finset ℕ) (f : Vec) : ℝ := ∑ x ∈ T, (f x:ℝ)
def value (P U : Finset ℕ) (f : Vec) := read (fun x => (f x:ℝ)) P U
def marks (P : Finset ℕ) (f : Vec) := P.filter fun x => f x ≠ 0

structure Simple (P : Finset ℕ) (f : Vec) : Prop where
  outside : ∀ x ∉ P, f x = 0
  bound : ∀ x, |(f x:ℝ)| ≤ 1

def Separate (f g : Vec) := ∀ x, f x = 0 ∨ g x = 0

variable {P Q T U : Finset ℕ} {f g : Vec}

theorem Simple.enlarge (a : Simple Q f) (s : Q ⊆ P) : Simple P f :=
  ⟨fun x h => a.outside x (fun b => h (s b)),a.bound⟩

theorem Simple.card (a : Simple P f) : ((marks P f).card:ℝ) = cost P f := by
  have m (x : ℕ) : (if f x ≠ 0 then (1:ℝ) else 0) = |(f x:ℝ)| := by
    split
    · next h =>
      have v : |f x| ≤ 1 := by exact_mod_cast a.bound x
      have l := abs_pos.mpr h
      exact_mod_cast (by omega : (1:ℤ) = |f x|)
    · next h => simp [not_ne_iff.mp h]
  simp only [cost,← m,← sum_filter,sum_const,nsmul_eq_mul,mul_one,marks]

theorem Simple.available (a : Simple Q f) (s : Q ⊆ P) : cost P f = cost Q f := by
  exact (sum_subset s fun x _ h => by simp [a.outside x h]).symm

theorem Simple.restrict (a : Simple Q f) (s : Q ⊆ P) : value P U f = value Q U f := by
  exact (sum_subset s fun x _ h => by simp [a.outside x h]).symm

theorem Simple.area_eq (a : Simple P f) : area T f = ∑ x ∈ P ∩ T, (f x:ℝ) := by
  exact (sum_subset (inter_subset_right (s₁ := P) (s₂ := T))
    (fun x h k => by simp [a.outside x (fun p => k (mem_inter.mpr ⟨p,h⟩))])).symm

theorem Simple.area_le (a : Simple P f) (T : Finset ℕ) : |area T f| ≤ cost P f := by
  rw [a.area_eq]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum_of_subset_of_nonneg
    inter_subset_left fun _ _ _ => abs_nonneg _)

theorem value_int (P U : Finset ℕ) (f : Vec) : ∃ z : ℤ, value P U f = z := by
  refine ⟨∑ x ∈ P, f x * (if signAt U x = 1 then 1 else -1),?_⟩
  simp only [value,read,Int.cast_sum,Int.cast_mul]
  refine sum_congr rfl fun x _ => ?_
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (sign_norm U x) with h|h <;> norm_num [h]

theorem Simple.neg (a : Simple P f) : Simple P (-f) :=
  ⟨fun x h => by simp [a.outside x h],fun x => by simpa using a.bound x⟩

theorem Simple.join (a : Simple P f) (b : Simple P g) (d : Separate f g) :
    Simple P (f + g) := by
  refine ⟨fun x h => by simp [a.outside x h,b.outside x h],?_⟩
  intro x
  rcases d x with h|h
  · simpa only [Pi.add_apply,h,zero_add] using b.bound x
  · simpa only [Pi.add_apply,h,add_zero] using a.bound x

theorem cost_add (d : Separate f g) (P : Finset ℕ) : cost P (f+g) = cost P f + cost P g := by
  simp only [cost,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rcases d x with h|h <;> simp [h]

theorem free_of_sdiff (s : Simple P f) (a : Simple (P \ Q) g) (b : marks P f ⊆ Q) :
    Separate f g := by
  intro x
  by_cases h : x ∈ P
  · by_cases m : f x = 0
    · exact Or.inl m
    · exact Or.inr (a.outside x fun w => (mem_sdiff.mp w).2 (b (mem_filter.mpr ⟨h,m⟩)))
  · exact Or.inl (s.outside x h)

end Signal

end
end GoldbachResearchTail.PF06.Balance
