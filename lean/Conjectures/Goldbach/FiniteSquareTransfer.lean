import Mathlib

open Finset Polynomial
namespace DigitSieve.Transfer
noncomputable section

def Test (d : ℕ) (A B : Finset ℝ) (u v : ℝ → ℝ) :=
  ∀ p : ℝ[X], p.natDegree ≤ d →
    ∑ x ∈ B, v x * (p.eval x)^2 ≤ ∑ x ∈ A, u x * (p.eval x)^2

def Safe (d r : ℕ) (A B : Finset ℝ) (c g : ℝ → ℝ) :=
  ∀ u v : ℝ → ℝ, (∀ x ∈ A, 0 ≤ u x) → (∀ x ∈ B, 0 ≤ v x) →
    Test (d+r) A B u v → Test d A B (fun x => u x * c x) (fun x => v x * g x)

def Cover (r : ℕ) (A B : Finset ℝ) (c g : ℝ → ℝ) :=
  ∃ p : ℝ[X], p.natDegree ≤ 2*r ∧ (∀ x, 0 ≤ p.eval x) ∧
    (∀ x ∈ A, p.eval x ≤ c x) ∧ (∀ x ∈ B, g x ≤ p.eval x)

variable {d r : ℕ} {A B : Finset ℝ} {c g u v : ℝ → ℝ}

private theorem remove_root {p : ℝ[X]} {a : ℝ} (hp : p.natDegree ≤ 2*(r+1))
    (hn : ∀ x, 0 ≤ p.eval x) (ha : p.eval a = 0) :
    ∃ q : ℝ[X], q.natDegree ≤ 2*r ∧ (∀ x, 0 ≤ q.eval x) ∧ p = (X-C a)^2 * q := by
  have hm : IsLocalMin (fun t => p.eval t) a :=
    (show IsMinOn (fun t => p.eval t) Set.univ a from
      fun x _ => ha.le.trans (hn x)).isLocalMin (Filter.univ_mem)
  have hz := hm.hasDerivAt_eq_zero (p.hasDerivAt a)
  obtain ⟨t,ht⟩ := dvd_iff_isRoot.mpr (show p.IsRoot a from ha)
  rw [ht,derivative_mul,derivative_X_sub_C] at hz
  have ht' : t.IsRoot a := by simpa [IsRoot.def] using hz
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr ht'
  have he : p = (X-C a)^2 * q := by rw [ht,hq,pow_two,mul_assoc]
  refine ⟨q,?_,?_,he⟩
  · by_cases h : q = 0
    · simp [h]
    rw [he,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero a)) h,
      natDegree_pow,natDegree_X_sub_C] at hp
    omega
  · have hi : ({a}ᶜ : Set ℝ) ⊆ {x : ℝ | 0 ≤ q.eval x} := by
      intro x hx
      have hn' := hn x
      rw [he,eval_mul,eval_pow,eval_sub,eval_X,eval_C] at hn'
      exact nonneg_of_mul_nonneg_right hn' (sq_pos_of_ne_zero (sub_ne_zero.mpr hx))
    have hc := closure_minimal hi (isClosed_le continuous_const q.continuous)
    rw [closure_compl_singleton] at hc
    exact fun x => hc (Set.mem_univ x)

private theorem many_roots {p : ℝ[X]} (hp : p.natDegree ≤ 2*r)
    (hn : ∀ x, 0 ≤ p.eval x) (ha : r < A.card) (h : ∀ x ∈ A, p.eval x = 0) : p = 0 := by
  induction r generalizing p A with
  | zero =>
    obtain ⟨a,hmem⟩ := card_pos.mp ha
    have he := h a hmem
    rw [eq_C_of_natDegree_eq_zero (by omega : p.natDegree = 0)] at he ⊢
    simpa using congrArg (C : ℝ → ℝ[X]) he
  | succ r ih =>
    obtain ⟨a,hmem⟩ := card_pos.mp (by omega : 0 < A.card)
    obtain ⟨q,hq,hnq,he⟩ := remove_root hp hn (h a hmem)
    have hq0 : q = 0 := by
      apply ih (A := A.erase a) hq hnq
      · rw [card_erase_of_mem hmem]; omega
      intro x hx
      obtain ⟨hxa,hx⟩ := mem_erase.mp hx
      simpa [he,sub_ne_zero.mpr hxa] using h x hx
    rw [he,hq0,mul_zero]

theorem Test.nonneg (h : Test r A B u v) (p : ℝ[X]) (hp : p.natDegree ≤ 2*r)
    (hn : ∀ x, 0 ≤ p.eval x) :
    ∑ x ∈ B, v x * p.eval x ≤ ∑ x ∈ A, u x * p.eval x := by
  induction r generalizing u v p with
  | zero =>
    have ht : ∑ x ∈ B, v x ≤ ∑ x ∈ A, u x := by simpa using h 1 (by simp)
    have hc := hn 0
    rw [eq_C_of_natDegree_eq_zero (by omega : p.natDegree = 0)] at hc ⊢
    simp only [eval_C, ← sum_mul] at hc ⊢
    exact mul_le_mul_of_nonneg_right ht hc
  | succ r ih =>
    obtain ⟨a,ha⟩ := p.exists_forall_norm_le
    have hm (x) : 0 ≤ (p-C (p.eval a)).eval x := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hn a),abs_of_nonneg (hn x),
        eval_sub,eval_C,sub_nonneg] using ha x
    have hdeg : (p-C (p.eval a)).natDegree ≤ 2*(r+1) :=
      (natDegree_sub_le _ _).trans (by rw [natDegree_C];omega)
    obtain ⟨q,hq,hnq,he⟩ := remove_root (a := a) hdeg hm (by simp)
    have ht : Test r A B (fun x => u x * (x-a)^2) (fun x => v x * (x-a)^2) := by
      intro z hz
      have hm := h ((X-C a)*z) (natDegree_mul_le.trans (by rw [natDegree_X_sub_C];omega))
      simpa only [eval_mul,eval_sub,eval_X,eval_C,mul_pow,mul_assoc] using hm
    have h₁ := ih ht q hq hnq
    have ht' : ∑ x ∈ B, v x ≤ ∑ x ∈ A, u x := by simpa using h 1 (by simp)
    have h₂ := mul_le_mul_of_nonneg_right ht' (hn a)
    have hid (x : ℝ) : p.eval x = (x-a)^2 * q.eval x + p.eval a := by
      simpa using congrArg (eval x) (sub_eq_iff_eq_add.mp he)
    calc
      _ = (∑ x ∈ B, v x * (x-a)^2 * q.eval x) + (∑ x ∈ B, v x) * p.eval a := by
        rw [sum_mul,← sum_add_distrib]
        exact sum_congr rfl fun x _ => by rw [hid x,mul_add,mul_assoc]
      _ ≤ (∑ x ∈ A, u x * (x-a)^2 * q.eval x) + (∑ x ∈ A, u x) * p.eval a :=
        by exact add_le_add h₁ h₂
      _ = _ := by
        rw [sum_mul,← sum_add_distrib]
        exact sum_congr rfl fun x _ => by rw [hid x,mul_add,mul_assoc]

theorem Cover.safe (h : Cover r A B c g) (d : ℕ) : Safe d r A B c g := by
  obtain ⟨p,hp,hn,ha,hb⟩ := h
  intro u v hu hv ht q hq
  have hm := ht.nonneg (p*q^2) (natDegree_mul_le.trans (by rw [natDegree_pow];omega))
    (fun x => by rw [eval_mul,eval_pow]; exact mul_nonneg (hn x) (sq_nonneg _))
  simp only [eval_mul,eval_pow,← mul_assoc] at hm
  exact le_trans (sum_le_sum fun x hx =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb x hx) (hv x hx)) (sq_nonneg _))
    (hm.trans (sum_le_sum fun x hx =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ha x hx) (hu x hx)) (sq_nonneg _)))

section Separation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem interior_convex {S : Set E} (hz : 0 ∈ S)
    (h : ∀ f : E →ₗ[ℝ] ℝ, (∀ x ∈ S, f x ≤ 0) → f = 0) :
    (0 : E) ∈ interior (convexHull ℝ S) := by
  let T := convexHull ℝ S
  have ht : Convex ℝ T := convex_convexHull _ _
  have hs : S ⊆ T := subset_convexHull _ _
  have h0 := subset_affineSpan ℝ T (hs hz)
  have hi : (interior T).Nonempty := by
    rw [ht.interior_nonempty_iff_affineSpan_eq_top,
      ← AffineSubspace.direction_eq_top_iff_of_nonempty ⟨0,h0⟩]
    by_contra hn
    obtain ⟨f,hf,hfk⟩ :=
      (affineSpan ℝ T).direction.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hn)
    apply hf
    apply h
    intro x hx
    have hy := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ T (hs hx)) h0
    rw [vsub_eq_sub,sub_zero] at hy
    exact (LinearMap.mem_ker.mp (hfk hy)).le
  by_contra hn
  obtain ⟨f,hf,hf'⟩ := geometric_hahn_banach_of_nonempty_interior_point ht hn hi
  have hz' : f.toLinearMap = 0 := h _ (fun x hx => by simpa using hf' x (hs hx))
  apply hf
  ext x
  exact LinearMap.congr_fun hz' x

private theorem shrink {ι : Type} {s : Finset ι} {z : ι → E} {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 < w i) (hsize : Module.finrank ℝ E < s.card) :
    ∃ t : Finset ι, ∃ u : ι → ℝ, t ⊂ s ∧ (∀ i ∈ t, 0 < u i) ∧
      ∑ i ∈ t, u i • z i = ∑ i ∈ s, w i • z i := by
  classical
  have hn : ¬ LinearIndependent ℝ (fun i : s => z i) := fun h => by
    have := h.fintype_card_le_finrank
    rw [Fintype.card_coe] at this
    omega
  obtain ⟨g,hg,j,hj⟩ := Fintype.not_linearIndependent_iff.mp hn
  let a := fun i : ι => if hi : i ∈ s then g j * g ⟨i,hi⟩ else 0
  have ha : ∑ i ∈ s, a i • z i = 0 := by
    rw [← sum_coe_sort s (fun i => a i • z i)]
    simpa [a,← smul_smul,← Finset.smul_sum] using congrArg (fun t : E => g j • t) hg
  have hj' : 0 < a j := by simpa [a] using mul_self_pos.mpr hj
  obtain ⟨k,hk,hmin⟩ := (s.filter fun i => 0 < a i).exists_min_image (fun i => w i/a i)
    ⟨j,mem_filter.mpr ⟨j.property,hj'⟩⟩
  obtain ⟨hks,hk'⟩ := mem_filter.mp hk
  let b := w k/a k
  have hb : 0 < b := div_pos (hw k hks) hk'
  let u := fun i => w i - b*a i
  have hu : ∀ i ∈ s, 0 ≤ u i := by
    intro i hi
    apply sub_nonneg.mpr
    by_cases hp : 0 < a i
    · exact (le_div_iff₀ hp).mp (hmin i (mem_filter.mpr ⟨hi,hp⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos hb.le (le_of_not_gt hp)).trans (hw i hi).le
  have hz : u k = 0 := by simp [u,b,ne_of_gt hk']
  refine ⟨s.filter (fun i => 0 < u i),u,⟨filter_subset _ _,?_⟩,
    fun i hi => (mem_filter.mp hi).2,?_⟩
  · intro hsub
    exact (lt_irrefl 0) (hz ▸ (mem_filter.mp (hsub hks)).2)
  · rw [sum_filter_of_ne (fun i hi hne => (hu i hi).lt_of_ne (fun h' =>
        hne (by rw [← h',zero_smul])))]
    simp only [u,sub_smul,mul_smul,sum_sub_distrib,← Finset.smul_sum,ha,smul_zero,sub_zero]

private theorem short_support {ι : Type} (s : Finset ι) (z : ι → E) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) :
    ∃ t : Finset ι, ∃ u : ι → ℝ, t.card ≤ Module.finrank ℝ E ∧ (∀ i ∈ t, 0 < u i) ∧
      ∑ i ∈ t, u i • z i = ∑ i ∈ s, w i • z i := by
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    rcases le_or_gt s.card (Module.finrank ℝ E) with h|h
    · exact ⟨s,w,h,hw,rfl⟩
    obtain ⟨t,v,ht,hv,he⟩ := shrink (z := z) hw h
    obtain ⟨a,b,ha,hb,hab⟩ := ih t ht v hv
    exact ⟨a,b,ha,hb,hab.trans he⟩

open Filter Topology in
private theorem short_cone {S : Set E} (hz : 0 ∈ S)
    (h : ∀ f : E →ₗ[ℝ] ℝ, (∀ x ∈ S, f x ≤ 0) → f = 0) (e : E) :
    ∃ (ι : Type) (s : Finset ι) (z : ι → E) (w : ι → ℝ) (b : ℝ),
      s.card ≤ Module.finrank ℝ E ∧ (∀ i, z i ∈ S) ∧ (∀ i ∈ s, 0 < w i) ∧
      0 < b ∧ ∑ i ∈ s, w i • z i = b • e := by
  have ht : Tendsto (fun b : ℝ => b • e) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun b : ℝ => b • e) := by fun_prop
    simpa using hc.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  have hi : ∀ᶠ b : ℝ in 𝓝[>] 0, b • e ∈ convexHull ℝ S :=
    ht.eventually (p := fun x => x ∈ convexHull ℝ S)
      (mem_interior_iff_mem_nhds.mp (interior_convex hz h))
  have hpos : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b := self_mem_nhdsWithin
  obtain ⟨b,hb,he⟩ := (hpos.and hi).exists
  obtain ⟨ι,inst,w,z,hw,_,hs,heq⟩ := mem_convexHull_iff_exists_fintype.mp he
  let t := univ.filter (fun i => 0 < w i)
  have ht' (i) (hmem : i ∈ t) := (mem_filter.mp hmem).2
  obtain ⟨a,u,ha,hu,hau⟩ := short_support t z w ht'
  refine ⟨ι,a,z,u,b,ha,hs,hu,hb,hau.trans ?_⟩
  unfold t
  rw [sum_filter_of_ne (fun i _ hne => (hw i).lt_of_ne (fun h' =>
    hne (by rw [← h',zero_smul])))]
  exact heq

end Separation

private abbrev Vec (r : ℕ) := ℝ × (Fin (2*r+1) → ℝ)
private def axis (r : ℕ) : Vec r := (1,0)
private def basisAt (r : ℕ) (i : Fin (2*r+1)) : Vec r := (0,Pi.single i 1)
private def moment (r : ℕ) (x : ℝ) : Fin (2*r+1) → ℝ := fun i => x^i.val

private def expand (r : ℕ) (f : Vec r →ₗ[ℝ] ℝ) : ℝ[X] :=
  ∑ i : Fin (2*r+1), C (f (basisAt r i)) * X^i.val

private theorem expand_degree (f : Vec r →ₗ[ℝ] ℝ) : (expand r f).natDegree ≤ 2*r := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X_pow,zero_add];exact Nat.le_of_lt_succ i.isLt)

private theorem vec_eq (z : Vec r) :
    z = z.1 • axis r + ∑ i, z.2 i • basisAt r i := by
  ext i
  · simp [axis,basisAt,Prod.fst_sum]
  · simp [axis,basisAt,Prod.snd_sum,Finset.sum_apply,Pi.single_apply]

private theorem eval_vec (f : Vec r →ₗ[ℝ] ℝ) (t b x : ℝ) :
    f (t,b • moment r x) = t * f (axis r) + b * (expand r f).eval x := by
  conv_lhs => rw [vec_eq (r := r) (t,b • moment r x)]
  simp only [expand,Polynomial.eval_finsetSum,eval_mul,eval_C,eval_X,eval_pow,
    map_add,map_smul,map_sum,smul_eq_mul,Pi.smul_apply,moment,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring

private theorem vec_ne (f : Vec r →ₗ[ℝ] ℝ) (h : f (axis r) = 0) (hp : expand r f = 0) :
    f = 0 := by
  have hi (i : Fin (2*r+1)) : f (basisAt r i) = 0 := by
    have he := congrArg (fun p : ℝ[X] => p.coeff i.val) hp
    simpa [expand,coeff_sum,coeff_C_mul_X_pow,Fin.val_inj] using he
  apply LinearMap.ext
  intro z
  conv_lhs => rw [vec_eq z]
  simp [h,hi]

private def extVal (B : Finset ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ := if x ∈ B then g x else 0

private def constraints (r : ℕ) (A B : Finset ℝ) (c g : ℝ → ℝ) : Set (Vec r) :=
  {z | ∃ x a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a*b = 0 ∧ (0 < a → x ∈ A) ∧
      z.1 ≤ b*extVal B g x - a*c x ∧ z.2 = (a-b) • moment r x}

private theorem constraints_zero (r : ℕ) (A B : Finset ℝ) (c g : ℝ → ℝ) :
    0 ∈ constraints r A B c g :=
  ⟨0,0,0,le_rfl,le_rfl,by simp,by simp,by simp,by simp⟩

private theorem constraints_span (ha : r < A.card) (hg : ∀ x ∈ B, 0 ≤ g x)
    (hn : ¬Cover r A B c g) (f : Vec r →ₗ[ℝ] ℝ)
    (hf : ∀ z ∈ constraints r A B c g, f z ≤ 0) : f = 0 := by
  let t := f (axis r)
  let p := expand r f
  have h0 : 0 ≤ t := by
    have he := hf (-(axis r)) ⟨0,0,0,le_rfl,le_rfl,by simp,by simp,
      by simp [axis],by simp [axis]⟩
    simpa [t] using he
  have hA (x) (hx : x ∈ A) : p.eval x ≤ t * c x := by
    have he := hf (-c x,(1:ℝ) • moment r x)
      ⟨x,1,0,by norm_num,le_rfl,by simp,fun _ => hx,by simp,by simp⟩
    rw [eval_vec] at he
    unfold p t
    linarith
  have hl (x) : t * extVal B g x ≤ p.eval x := by
    have he := hf (extVal B g x,(-1:ℝ) • moment r x)
      ⟨x,0,1,le_rfl,by norm_num,by simp,by simp,by simp,by simp⟩
    rw [eval_vec] at he
    unfold p t
    linarith
  have hp (x) : 0 ≤ p.eval x := le_trans (mul_nonneg h0 (by
    unfold extVal; split
    · exact hg x (by assumption)
    · exact le_rfl)) (hl x)
  rcases h0.eq_or_lt with he|ht
  · exact vec_ne f he.symm (many_roots (expand_degree f) hp ha
      fun x hx => le_antisymm ((hA x hx).trans (by rw [← he,zero_mul])) (hp x))
  exfalso
  apply hn
  refine ⟨C t⁻¹ * p,natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact expand_degree f),
    fun x => by rw [eval_mul,eval_C];exact mul_nonneg (by positivity) (hp x),?_,?_⟩
  · intro x hx
    rw [eval_mul,eval_C,inv_mul_le_iff₀ ht]
    exact hA x hx
  · intro x hx
    rw [eval_mul,eval_C,le_inv_mul_iff₀ ht]
    simpa [extVal,hx] using hl x

private theorem read_moments {ι : Type} (s : Finset ι) (x u v : ι → ℝ)
    (he : ∑ i ∈ s, (u i-v i) • moment r (x i) = 0)
    (p : ℝ[X]) (hp : p.natDegree ≤ 2*r) :
    ∑ i ∈ s, u i * p.eval (x i) = ∑ i ∈ s, v i * p.eval (x i) := by
  have hm (k : ℕ) (hk : k ∈ range (2*r+1)) : ∑ i ∈ s, (u i-v i) * (x i)^k = 0 := by
    simpa [moment,Finset.sum_apply] using congrFun he ⟨k,mem_range.mp hk⟩
  rw [← sub_eq_zero,← sum_sub_distrib]
  have hpoly (y) : p.eval y = ∑ k ∈ range (2*r+1), p.coeff k * y^k := by
    simpa only [Polynomial.eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X] using
      congrArg (eval y) (p.as_sum_range_C_mul_X_pow' (n := 2*r+1) (by omega))
  simp only [← sub_mul]
  simp only [hpoly,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro k hk
  calc
    _ = p.coeff k * ∑ i ∈ s, (u i-v i)*(x i)^k := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ = 0 := by rw [hm k hk,mul_zero]

private theorem sparse_relation (ha : r < A.card) (hg : ∀ x ∈ B, 0 ≤ g x)
    (hn : ¬Cover r A B c g) :
    ∃ (ι : Type) (s : Finset ι) (x u v : ι → ℝ),
      s.card ≤ 2*r+2 ∧
      (∀ i ∈ s, 0 ≤ u i ∧ 0 ≤ v i ∧ u i * v i = 0 ∧ (0 < u i → x i ∈ A)) ∧
      (∑ i ∈ s, u i * c (x i)) < (∑ i ∈ s, v i * extVal B g (x i)) ∧
      (∀ p : ℝ[X], p.natDegree ≤ 2*r →
        ∑ i ∈ s, u i * p.eval (x i) = ∑ i ∈ s, v i * p.eval (x i)) := by
  obtain ⟨ι,s,z,w,t,hs,hz,hw,ht,he⟩ := short_cone (constraints_zero r A B c g)
    (constraints_span ha hg hn) (axis r)
  unfold constraints at hz
  simp only [Set.mem_ofPred_eq] at hz
  choose x a b hab using hz
  refine ⟨ι,s,x,(fun i => w i*a i),(fun i => w i*b i),?_,?_,?_,?_⟩
  · simp [Vec,Module.finrank_prod] at hs
    omega
  · intro i hi
    obtain ⟨ha',hb',h0,hA,_⟩ := hab i
    refine ⟨mul_nonneg (hw i hi).le ha',mul_nonneg (hw i hi).le hb',?_,?_⟩
    · linear_combination (w i)^2 * h0
    · exact fun h => hA (pos_of_mul_pos_right h (hw i hi).le)
  · have he' : ∑ i ∈ s, w i * (z i).1 = t := by
      simpa [axis,Prod.fst_sum] using congrArg Prod.fst he
    rw [← sub_pos,← sum_sub_distrib]
    refine (ht.trans_le ?_)
    rw [← he']
    apply sum_le_sum
    intro i hi
    simp only [mul_assoc,← mul_sub]
    exact mul_le_mul_of_nonneg_left (hab i).2.2.2.2.1 (hw i hi).le
  · apply read_moments
    have hsnd : ∑ i ∈ s, w i • (z i).2 = 0 := by
      simpa [axis,Prod.snd_sum] using congrArg Prod.snd he
    rw [← hsnd]
    exact sum_congr rfl fun i _ => by rw [(hab i).2.2.2.2.2,smul_smul,mul_sub]

private def vanish (T : Finset ℝ) : ℝ[X] := ∏ a ∈ T, (X-C a)

private theorem vanish_degree (T : Finset ℝ) : (vanish T).natDegree ≤ T.card := by
  unfold vanish
  refine (natDegree_prod_le _ _).trans ?_
  simp

private theorem vanish_iff (T : Finset ℝ) (y : ℝ) : (vanish T).eval y = 0 ↔ y ∈ T := by
  simp [vanish,eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero]

private theorem few {ι : Type} {s : Finset ι} {x u v : ι → ℝ}
    (hs : s.card ≤ 2*r+2) (hu : ∀ i ∈ s, 0 ≤ u i)
    (hv : ∀ i ∈ s, u i * v i = 0)
    (hm : ∀ p : ℝ[X], p.natDegree ≤ 2*r →
      ∑ i ∈ s, u i * p.eval (x i) = ∑ i ∈ s, v i * p.eval (x i)) :
    ((s.filter (fun i => 0 < u i)).image x).card ≤ r+1 := by
  classical
  let t := s.filter (fun i => ¬0 < u i)
  let D := t.image x
  by_cases h : (s.filter (fun i => 0 < u i)).card ≤ r+1
  · exact card_image_le.trans h
  have ht : t.card ≤ r := by
    have := card_filter_add_card_filter_not (s := s) (fun i => 0 < u i)
    unfold t
    omega
  have hd : D.card ≤ r := card_image_le.trans ht
  have he := hm ((vanish D)^2) (by rw [natDegree_pow]; have := vanish_degree D; omega)
  simp only [eval_pow] at he
  have he' : ∑ i ∈ s, u i * ((vanish D).eval (x i))^2 = 0 := by
    rw [he]
    apply sum_eq_zero
    intro i hi
    by_cases hpos : 0 < u i
    · rw [(mul_eq_zero.mp (hv i hi)).resolve_left hpos.ne',zero_mul]
    · have hi' : x i ∈ D := mem_image_of_mem _ (mem_filter.mpr ⟨hi,hpos⟩)
      simp [(vanish_iff _ _).mpr hi']
  have hm0 := (sum_eq_zero_iff_of_nonneg fun i hi =>
    mul_nonneg (hu i hi) (sq_nonneg _)).mp he'
  apply le_trans (card_le_card (t := D) ?_) (by omega)
  intro a ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨hi,hpos⟩ := mem_filter.mp hi
  exact (vanish_iff _ _).mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (hm0 i hi)).resolve_left hpos.ne'))

private def collect {ι : Type} (s : Finset ι) (x w : ι → ℝ) (y : ℝ) : ℝ :=
  ∑ i ∈ s, if x i = y then w i else 0

private theorem collect_nn {ι : Type} {s : Finset ι} {x w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (y : ℝ) : 0 ≤ collect s x w y :=
  sum_nonneg fun i hi => ite_nonneg (hw i hi) le_rfl

private theorem collect_eq {ι : Type} (s : Finset ι) (x w : ι → ℝ)
    (D : Finset ℝ) (f : ℝ → ℝ) :
    ∑ y ∈ D, collect s x w y * f y = ∑ i ∈ s, w i * extVal D f (x i) := by
  simp only [collect,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp [ite_mul,extVal,mul_ite]

theorem obstruction (ha : r < A.card) (hg : ∀ x ∈ B, 0 ≤ g x)
    (hn : ¬Cover r A B c g) :
    ∃ S ⊆ A, S.card ≤ r+1 ∧ ∃ u v : ℝ → ℝ,
      (∀ y, 0 ≤ u y) ∧ (∀ y, 0 ≤ v y) ∧ Test r S B u v ∧
      (∑ y ∈ S, u y * c y) < ∑ y ∈ B, v y * g y := by
  obtain ⟨ι,s,x,u,v,hs,hw,ht,hm⟩ := sparse_relation ha hg hn
  let S := (s.filter (fun i => 0 < u i)).image x
  have hu (i) (hi : i ∈ s) := (hw i hi).1
  have hv (i) (hi : i ∈ s) := (hw i hi).2.1
  have he (f : ℝ → ℝ) : ∑ y ∈ S, collect s x u y * f y = ∑ i ∈ s, u i * f (x i) := by
    rw [collect_eq]
    refine sum_congr rfl fun i hi => ?_
    rcases (hu i hi).eq_or_lt with h|h
    · rw [← h,zero_mul,zero_mul]
    · have hmem : x i ∈ S := mem_image_of_mem _ (mem_filter.mpr ⟨hi,h⟩)
      simp [extVal,hmem]
  refine ⟨S,?_,few hs hu (fun i hi => (hw i hi).2.2.1) hm,
    collect s x u,collect s x v,collect_nn hu,collect_nn hv,?_,?_⟩
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨hi,hpos⟩ := mem_filter.mp hi
    exact (hw i hi).2.2.2 hpos
  · intro p hp
    rw [he (fun t => (p.eval t)^2),collect_eq _ _ _ B (fun t => (p.eval t)^2)]
    have hm' := hm (p^2) (by rw [natDegree_pow];omega)
    simp only [eval_pow] at hm'
    rw [hm']
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hv i hi)
    unfold extVal
    split
    · exact le_rfl
    · exact sq_nonneg _
  · rw [he c,collect_eq]
    exact ht

private theorem remove_many {p : ℝ[X]} (D : Finset ℝ)
    (hp : p.natDegree ≤ 2*(D.card+r)) (hn : ∀ x, 0 ≤ p.eval x)
    (hz : ∀ x ∈ D, p.eval x = 0) :
    ∃ t : ℝ[X], t.natDegree ≤ 2*r ∧ (∀ x, 0 ≤ t.eval x) ∧ p = (vanish D)^2 * t := by
  induction D using Finset.induction_on generalizing p with
  | empty =>
    exact ⟨p,by simpa using hp,hn,by simp [vanish]⟩
  | @insert a D ha ih =>
    rw [card_insert_of_notMem ha,add_right_comm] at hp
    obtain ⟨q,hq,hnq,he⟩ := remove_root hp hn (hz a (mem_insert_self _ _))
    have hqz (x) (hx : x ∈ D) : q.eval x = 0 := by
      have hxa : x ≠ a := fun h => ha (h ▸ hx)
      simpa [he,sub_ne_zero.mpr hxa] using hz x (mem_insert_of_mem hx)
    obtain ⟨t,ht,hnt,he'⟩ := ih hq hnq hqz
    refine ⟨t,ht,hnt,?_⟩
    rw [he,he']
    simp only [vanish,prod_insert ha,mul_pow,mul_assoc]

private theorem cover_for_test (ha : d+r < A.card) (hg : ∀ x ∈ B, 0 ≤ g x)
    (hs : Safe d r A B c g) {q : ℝ[X]} (hq : q.natDegree ≤ d) :
    Cover (d+r) A B (fun x => c x * (q.eval x)^2) (fun x => g x * (q.eval x)^2) := by
  by_contra hn
  obtain ⟨S,hS,_,u,v,hu,hv,ht,hbad⟩ :=
    obstruction ha (fun x hx => mul_nonneg (hg x hx) (sq_nonneg _)) hn
  have he (f : ℝ → ℝ) : ∑ x ∈ A, extVal S u x * f x = ∑ x ∈ S, u x * f x := by
    rw [← sum_subset hS (f := fun x => extVal S u x * f x) (fun x _ hx => by simp [extVal,hx])]
    exact sum_congr rfl fun x hx => by simp [extVal,hx]
  have ht' : Test (d+r) A B (extVal S u) v := by
    intro p hp
    rw [he (fun x => (p.eval x)^2)]
    exact ht p hp
  have h := hs (extVal S u) v (fun x _ => ite_nonneg (hu x) le_rfl)
    (fun x _ => hv x) ht' q hq
  simp only [mul_assoc] at h
  rw [he (fun x => c x * (q.eval x)^2)] at h
  exact hbad.not_ge h

private theorem cover_on_subset (ha : d+r < A.card) (hab : Disjoint A B)
    (hg : ∀ x ∈ B, 0 ≤ g x) (hs : Safe d r A B c g)
    {S : Finset ℝ} (hsub : S ⊆ A) (hsmall : S.card ≤ r+1) :
    Cover r S B c g := by
  have hd : d ≤ (A \ S).card := by rw [card_sdiff_of_subset hsub];omega
  obtain ⟨D,hD,hcard⟩ := exists_subset_card_eq hd
  obtain ⟨p,hp,hn,hA,hB⟩ := cover_for_test ha hg hs
    ((vanish_degree D).trans_eq hcard)
  have hz (x) (hx : x ∈ D) : p.eval x = 0 := by
    have h := hA x (mem_sdiff.mp (hD hx)).1
    simp only [(vanish_iff _ _).mpr hx,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero] at h
    exact le_antisymm h (hn x)
  obtain ⟨t,ht,hnt,he⟩ := remove_many (r := r) D (by rw [hcard];exact hp) hn hz
  refine ⟨t,ht,hnt,?_,?_⟩
  · intro x hx
    have hxD : x ∉ D := fun h => (mem_sdiff.mp (hD h)).2 hx
    have h := hA x (hsub hx)
    rw [he,eval_mul,eval_pow,mul_comm] at h
    exact le_of_mul_le_mul_right h (sq_pos_of_ne_zero (mt (vanish_iff D x).mp hxD))
  · intro x hx
    have hxD : x ∉ D := fun h => disjoint_left.mp hab (mem_sdiff.mp (hD h)).1 hx
    have h := hB x hx
    rw [he,eval_mul,eval_pow,mul_comm ((vanish D).eval x ^ 2)] at h
    exact le_of_mul_le_mul_right h (sq_pos_of_ne_zero (mt (vanish_iff D x).mp hxD))

theorem cover_iff_subsets (ha : r < A.card) (hg : ∀ x ∈ B, 0 ≤ g x) :
    Cover r A B c g ↔ ∀ S ⊆ A, S.card ≤ r+1 → Cover r S B c g := by
  constructor
  · rintro ⟨p,hp,hn,hA,hB⟩ S hS _
    exact ⟨p,hp,hn,fun x hx => hA x (hS hx),hB⟩
  · intro hall
    by_contra hn
    obtain ⟨S,hsub,hsmall,u,v,hu,hv,ht,hbad⟩ := obstruction ha hg hn
    obtain ⟨p,hp,hnp,hA,hB⟩ := hall S hsub hsmall
    apply hbad.not_ge
    exact (sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hB x hx) (hv x)).trans
      ((ht.nonneg p hp hnp).trans (sum_le_sum fun x hx =>
        mul_le_mul_of_nonneg_left (hA x hx) (hu x)))

theorem safe_iff_cover (ha : d+r < A.card) (hab : Disjoint A B)
    (hg : ∀ x ∈ B, 0 ≤ g x) :
    Safe d r A B c g ↔ Cover r A B c g := by
  exact ⟨fun hs => (cover_iff_subsets (by omega : r < A.card) hg).mpr
    (fun _ hsub hsmall => cover_on_subset ha hab hg hs hsub hsmall),fun h => h.safe d⟩

private theorem no_gain (ha : A.card ≤ d+r) (hab : Disjoint A B)
    (hc : ∀ x ∈ A, 0 ≤ c x) : Safe d r A B c g := by
  intro u v hu hv ht p _
  have h := ht (vanish A) ((vanish_degree A).trans ha)
  have hz : ∑ x ∈ A, u x * ((vanish A).eval x)^2 = 0 := by
    exact sum_eq_zero fun x hx => by simp [(vanish_iff _ _).mpr hx]
  rw [hz] at h
  have hnn (x) (hx : x ∈ B) := mul_nonneg (hv x hx) (sq_nonneg ((vanish A).eval x))
  have he := (sum_eq_zero_iff_of_nonneg hnn).mp (le_antisymm h (sum_nonneg hnn))
  apply le_trans _ (sum_nonneg (fun x hx =>
    mul_nonneg (mul_nonneg (hu x hx) (hc x hx)) (sq_nonneg _)))
  apply le_of_eq
  apply sum_eq_zero
  intro x hx
  have hx' : x ∉ A := fun h => disjoint_left.mp hab h hx
  have hne : (vanish A).eval x ≠ 0 := mt (vanish_iff _ _).mp hx'
  simp [(mul_eq_zero.mp (he x hx)).resolve_right (pow_ne_zero _ hne)]

theorem safe_iff (hab : Disjoint A B) (hc : ∀ x ∈ A, 0 ≤ c x) (hg : ∀ x ∈ B, 0 ≤ g x) :
    Safe d r A B c g ↔ A.card ≤ d+r ∨ Cover r A B c g := by
  rcases le_or_gt A.card (d+r) with h|h
  · exact iff_of_true (no_gain h hab hc) (Or.inl h)
  · rw [safe_iff_cover h hab hg,or_iff_right h.not_ge]

theorem finite_iff (ha : d+r < A.card) (hab : Disjoint A B)
    (hc : ∀ x ∈ A, 0 ≤ c x) (hg : ∀ x ∈ B, 0 ≤ g x) (hg' : ∃ x ∈ B, 0 < g x) :
    (∃ K : ℝ, 0 ≤ K ∧ Safe d r A B (fun x => K*c x) g) ↔
      (A.filter (fun x => c x = 0)).card ≤ r := by
  let Z := A.filter (fun x => c x = 0)
  constructor
  · rintro ⟨K,_,hk⟩
    obtain ⟨p,hp,hn,hA,hB⟩ := (safe_iff_cover ha hab hg).mp hk
    by_contra! h
    have hp0 : p = 0 := by
      apply many_roots hp hn h
      intro x hx
      obtain ⟨hx,hc0⟩ := mem_filter.mp hx
      exact le_antisymm ((hA x hx).trans (by simp [hc0])) (hn x)
    obtain ⟨x,hx,hx'⟩ := hg'
    exact hx'.not_ge ((hB x hx).trans (by simp [hp0]))
  · intro h
    let q := vanish Z
    have hp (x) (hx : x ∈ B) : 0 < (q.eval x)^2 := by
      apply sq_pos_of_ne_zero
      intro he
      exact disjoint_left.mp hab (mem_filter.mp ((vanish_iff Z x).mp he)).1 hx
    let L := ∑ x ∈ B, g x / (q.eval x)^2
    have hL : 0 ≤ L := sum_nonneg fun x hx => div_nonneg (hg x hx) (sq_nonneg _)
    let p := C L*q^2
    have hn (x) : 0 ≤ p.eval x := by
      simp only [p,eval_mul,eval_C,eval_pow]
      exact mul_nonneg hL (sq_nonneg _)
    let K := ∑ x ∈ A, p.eval x / c x
    have nn (x) (hx : x ∈ A) := div_nonneg (hn x) (hc x hx)
    refine ⟨K,sum_nonneg nn,Cover.safe ⟨p,?_,hn,?_,?_⟩ d⟩
    · have hq : q.natDegree ≤ r := (vanish_degree Z).trans h
      exact natDegree_mul_le.trans (by rw [natDegree_C,natDegree_pow]; omega)
    · intro x hx
      rcases (hc x hx).eq_or_lt with h0|hpos
      · have he : q.eval x = 0 := (vanish_iff Z x).mpr (mem_filter.mpr ⟨hx,h0.symm⟩)
        simp [p,he,← h0]
      · exact (div_le_iff₀ hpos).mp (single_le_sum nn hx)
    · intro x hx
      simp only [p,eval_mul,eval_C,eval_pow]
      exact (div_le_iff₀ (hp x hx)).mp
        (single_le_sum (fun y hy => div_nonneg (hg y hy) (sq_nonneg _)) hx)

end
end DigitSieve.Transfer

theorem Conjectures.Goldbach.FiniteSquareTransfer :
  (by
  classical
  exact ∀ (d r : ℕ) (A B : Finset ℝ) (c g : ℝ → ℝ),
    Disjoint A B → (∀ x ∈ A, 0 ≤ c x) → (∀ x ∈ B, 0 ≤ g x) →
    let test := fun (n : ℕ) (u v : ℝ → ℝ) =>
      ∀ p : Polynomial ℝ, p.natDegree ≤ n →
        ∑ x ∈ B, v x * (p.eval x)^2 ≤ ∑ x ∈ A, u x * (p.eval x)^2
    (∃ K : ℝ, 0 ≤ K ∧ ∀ u v : ℝ → ℝ, (∀ x ∈ A, 0 ≤ u x) → (∀ x ∈ B, 0 ≤ v x) →
      test (d+r) u v → test d (fun x => u x * (K*c x)) (fun x => v x * g x)) ↔
      A.card ≤ d+r ∨ (∀ x ∈ B, g x = 0) ∨ (A.filter fun x => c x = 0).card ≤ r) := by
  intro d r A B c g hab hc hg
  change (∃ K : ℝ, 0 ≤ K ∧ DigitSieve.Transfer.Safe d r A B (fun x => K*c x) g) ↔ _
  by_cases ha : A.card ≤ d+r
  · refine iff_of_true ⟨0, le_rfl, ?_⟩ (.inl ha)
    exact (DigitSieve.Transfer.safe_iff hab (fun x _ => by simp) hg).mpr (.inl ha)
  rw [or_iff_right ha]
  by_cases hz : ∀ x ∈ B, g x = 0
  · refine iff_of_true ⟨0, le_rfl, ?_⟩ (.inl hz)
    intro u v _ _ _ p _
    exact le_of_eq (by
      rw [Finset.sum_eq_zero (s:=B) (fun x hx => by simp [hz x hx])]
      simp)
  rw [or_iff_right hz]
  push Not at hz
  obtain ⟨x,hx,hne⟩ := hz
  exact DigitSieve.Transfer.finite_iff (lt_of_not_ge ha) hab hc hg
    ⟨x,hx,lt_of_le_of_ne (hg x hx) (Ne.symm hne)⟩
