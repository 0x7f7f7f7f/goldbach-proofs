import Mathlib

namespace InsepSub

noncomputable section

open Module

variable {k : Type} [Field k] {J X Y : Type} [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y]

def cut (B : J → X →ₗ[k] k) (I : Finset J) := ⨅ i ∈ I, LinearMap.ker (B i)

theorem mem_cut {B : J → X →ₗ[k] k} {I : Finset J} {x : X} :
    x ∈ cut B I ↔ ∀ i ∈ I, B i x = 0 := by
  simp [cut]

theorem cutRank [FiniteDimensional k X] (B : J → X →ₗ[k] k) (N : ℕ)
    (hN : finrank k X = N)
    (h : ∀ I : Finset J, I.card ≤ N → ∀ y : J → k, ∃ x, ∀ i ∈ I, B i x = y i)
    (I : Finset J) : finrank k (↥(cut B I) →ₗ[k] k) = N - I.card := by
  classical
  have aux (S : Finset J) (hs : S.card ≤ N) : finrank k (cut B S) = N - S.card := by
    let f : X →ₗ[k] (S → k) := LinearMap.pi (fun i => B i.val)
    have hf : Function.Surjective f := by
      intro y
      obtain ⟨x,hx⟩ := h S hs (fun i => if hi : i ∈ S then y ⟨i, hi⟩ else 0)
      exact ⟨x, funext fun i => by simpa [f, i.property] using hx i.val i.property⟩
    have hk : LinearMap.ker f = cut B S := by
      ext x
      simp [LinearMap.mem_ker, funext_iff, f, mem_cut]
    have he := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hf, finrank_top, finrank_pi, Fintype.card_coe, hk, hN] at he
    omega
  rw [Subspace.dual_finrank_eq]
  by_cases hI : I.card ≤ N
  · exact aux I hI
  obtain ⟨S,hs,he⟩ := Finset.exists_subset_card_eq (show N ≤ I.card by omega)
  have sub : cut B I ≤ cut B S := fun _ hx => mem_cut.mpr fun i hi => mem_cut.mp hx i (hs hi)
  have he' := Submodule.finrank_mono sub
  rw [aux S he.le] at he'
  omega

def General (B H : J → X →ₗ[k] k) (N m : ℕ) : Prop :=
  ∀ I S : Finset J, Disjoint I S → I.card + S.card ≤ N → S.card ≤ m →
    ∀ y : J → k, ∃ x : X, (∀ i ∈ I, B i x = y i) ∧ (∀ i ∈ S, H i x = y i)

theorem General.rank [FiniteDimensional k X] {B H : J → X →ₗ[k] k} {N m : ℕ}
    (h : General B H N m) (hN : finrank k X = N) (I : Finset J) :
    finrank k (↥(cut B I) →ₗ[k] k) = N - I.card := by
  apply cutRank B N hN _ I
  intro S hS y
  obtain ⟨x,hx,_⟩ := h S ∅ (by simp) (by simpa using hS) (by simp) y
  exact ⟨x,hx⟩

theorem General.indep {B H : J → X →ₗ[k] k} {N m : ℕ}
    (h : General B H N m) (I : Finset J) (C D : J → ↥(cut B I) →ₗ[k] k)
    (hcd : ∀ i (w : ↥(cut B I)), C i w = H i w.val ∧ D i w = B i w.val)
    {α : Type} [Fintype α] [DecidableEq α] (p : α ↪ J) (hp : ∀ i, p i ∉ I)
    (S : Finset α) (hs : S.card ≤ m) (hd : I.card + Fintype.card α ≤ N) :
    LinearIndependent k (fun i => if i ∈ S then C (p i) else D (p i)) := by
  classical
  let T := S.map p
  let R := Sᶜ.map p
  have hr (i : α) : p i ∈ R ↔ i ∉ S := by simp [R]
  have ht (i : α) : p i ∈ T ↔ i ∈ S := by simp [T]
  have dis : Disjoint (I ∪ R) T := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hj
    exact (Finset.mem_union.mp hi).elim (hp j) (fun e => (hr j).mp e ((ht j).mp hj))
  have card : (I ∪ R).card + T.card ≤ N := by
    have hc := Finset.card_union_le I R
    have h1 : R.card + T.card = Fintype.card α := by
      simp [R,T,Finset.card_compl_add_card]
    omega
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  obtain ⟨x,hx,hy⟩ := h _ _ dis card (by simpa [T] using hs)
    (fun j => if j = p i then 1 else 0)
  have hu : x ∈ cut B I := mem_cut.mpr fun j hj => by
    rw [hx _ (Finset.mem_union_left _ hj), ite_eq_right (show j ≠ p i by
      intro e
      exact hp i (e ▸ hj))]
  let w : cut B I := ⟨x,hu⟩
  have he (j : α) : (if j ∈ S then C (p j) else D (p j)) w = if j = i then 1 else 0 := by
    split
    next e => rw [(hcd _ _).1]; simpa [w] using hy _ ((ht j).mpr e)
    next e => rw [(hcd _ _).2]; simpa [w] using hx _ (Finset.mem_union_right _ ((hr j).mpr e))
  have eq := DFunLike.congr_fun hc w
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, he, smul_eq_mul] at eq
  simpa using eq

theorem recovery {j d : ℕ} (q : Y ≃ₗ[k] (Fin d → k)) (C D : Fin j → Y)
    (b : Fin j → k) (hb : ∀ i, b i ≠ 0) (hD : LinearIndependent k D)
    (hd : j = d) (z : (Fin j → k) → Fin d → k)
    (hz : ∀ x, z x = q (∑ i, (x i • C i + (b i * (x i)^2) • D i))) :
    ∃ (A : Matrix (Fin j) (Fin j) k) (R : Matrix (Fin j) (Fin d) k),
      ∀ x i, (x i) ^ 2 = A.mulVec x i + R.mulVec (z x) i := by
  let : FiniteDimensional k Y := Module.Finite.equiv q.symm
  have h : Fintype.card (Fin j) = finrank k Y := by rw [q.finrank_eq]; simp [hd]
  let e := basisOfLinearIndependentOfCardEqFinrank' D hD h
  let R : (Fin d → k) →ₗ[k] (Fin j → k) :=
    LinearMap.pi fun i => (b i)⁻¹ • ((LinearMap.proj i).comp
      (e.equivFun.toLinearMap.comp q.symm.toLinearMap))
  let A := -(R.comp (q.toLinearMap.comp (Fintype.linearCombination k C)))
  refine ⟨LinearMap.toMatrix' A, LinearMap.toMatrix' R, fun x i => ?_⟩
  have eD (v : Fin j → k) : e.equivFun (∑ i, v i • D i) = v := by
    have he : ∑ i, v i • D i = e.equivFun.symm v := by
      rw [Basis.equivFun_symm_apply]
      simp [e]
    rw [he, LinearEquiv.apply_symm_apply]
  rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, hz, Finset.sum_add_distrib,
    map_add, map_add, Pi.add_apply]
  change _ = -(R (q (∑ j, x j • C j)) i) + (_ + _)
  rw [neg_add_cancel_left]
  change _ = (b i)⁻¹ * e.equivFun (q.symm (q _)) i
  rw [LinearEquiv.symm_apply_apply, eD (fun j => b j * (x j)^2), inv_mul_cancel_left₀ (hb i)]

-- Polynomial certificates on a parameter space.
def Generic (P : (J → k) → Prop) : Prop :=
  ∃ p : MvPolynomial J k, p ≠ 0 ∧ ∀ s, MvPolynomial.eval s p ≠ 0 → P s

variable {P Q : (J → k) → Prop}

theorem Generic.mono (h : Generic P) (f : ∀ t, P t → Q t) : Generic Q := by
  obtain ⟨p,hp,h⟩ := h
  exact ⟨p,hp,fun s e => f s (h s e)⟩

theorem Generic.both (h : Generic P) (g : Generic Q) : Generic (fun t => P t ∧ Q t) := by
  obtain ⟨p,hp,h⟩ := h
  obtain ⟨q,hq,g⟩ := g
  refine ⟨p*q, mul_ne_zero hp hq, fun s e => ?_⟩
  rw [map_mul] at e
  exact ⟨h s (left_ne_zero_of_mul e), g s (right_ne_zero_of_mul e)⟩

theorem genericAll {α : Type} [Finite α] {F : (J → k) → α → Prop}
    (h : ∀ a, Generic (fun s => F s a)) : Generic (fun s => ∀ a, F s a) := by
  classical
  let := Fintype.ofFinite α
  choose p hp h using h
  refine ⟨∏ a, p a, Finset.prod_ne_zero_iff.mpr (fun a _ => hp a), fun s e a => h a s ?_⟩
  rw [map_prod] at e
  exact Finset.prod_ne_zero_iff.mp e a (Finset.mem_univ _)

theorem Generic.witness [Infinite k] (h : Generic P) : ∃ t, P t := by
  obtain ⟨p,hp,h⟩ := h
  by_contra! e
  apply hp
  apply MvPolynomial.funext
  intro t
  rw [map_zero]
  exact not_ne_iff.mp (fun he => e t (h t he))

theorem genericUnits [Finite J] : Generic (fun t : J → k => ∀ i, t i ≠ 0) :=
  genericAll fun i => ⟨MvPolynomial.X i, MvPolynomial.X_ne_zero _, by simp⟩

theorem clearInv (p : MvPolynomial J k) :
    ∃ q r : MvPolynomial J k, ∀ x : J → k, (∀ i, x i ≠ 0) →
      MvPolynomial.eval x r ≠ 0 ∧
      MvPolynomial.eval x q = MvPolynomial.eval x r * MvPolynomial.eval (fun i => (x i)⁻¹) p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨MvPolynomial.C a, 1, by simp⟩
  | add p q hp hq =>
    obtain ⟨a,b,ha⟩ := hp
    obtain ⟨c,d,hc⟩ := hq
    refine ⟨a*d+c*b,b*d,fun x hx => ?_⟩
    obtain ⟨hb,he⟩ := ha x hx
    obtain ⟨hd,hf⟩ := hc x hx
    simp only [map_add, map_mul, he, hf]
    exact ⟨mul_ne_zero hb hd, by ring⟩
  | mul_X p i hp =>
    obtain ⟨a,b,ha⟩ := hp
    refine ⟨a,b*MvPolynomial.X i,fun x hx => ?_⟩
    obtain ⟨hb,he⟩ := ha x hx
    simp only [map_mul, MvPolynomial.eval_X, he]
    exact ⟨mul_ne_zero hb (hx i), by field_simp [hx i]⟩

variable [IsAlgClosed k] [CharP k 2]

abbrev rt (k : Type) [Field k] [IsAlgClosed k] [CharP k 2] := (frobeniusEquiv k 2).symm

theorem rt_sq (x : k) : rt k (x ^ 2) = x := frobeniusEquiv_symm_pow k 2 x
theorem sq_rt (x : k) : rt k x ^ 2 = x := frobeniusEquiv_symm_pow_p k 2 x

theorem Generic.pull [Finite J] (h : Generic P) :
    Generic (fun b : J → k => (∀ i, b i ≠ 0) → P (fun i => rt k (b i)⁻¹)) := by
  obtain ⟨p,hp,h⟩ := h
  let p' := MvPolynomial.map (frobenius k 2) p
  have he (x : J → k) : MvPolynomial.eval x p' =
      (MvPolynomial.eval (fun i => rt k (x i)) p) ^ 2 := by
    change MvPolynomial.eval x (MvPolynomial.map (frobenius k 2) p) =
      frobenius k 2 (MvPolynomial.eval (fun i => rt k (x i)) p)
    clear h hp p'
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q ih jh => rw [map_add, map_add, map_add, map_add, ih, jh]
    | mul_X p i ih =>
      simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X, ih]
      rw [show frobenius k 2 (rt k (x i)) = x i from sq_rt _]
  obtain ⟨q,r,hr⟩ := clearInv p'
  have e (x : J → k) (hx : ∀ i, x i ≠ 0) :
      MvPolynomial.eval x q ≠ 0 ↔ MvPolynomial.eval (fun i => rt k (x i)⁻¹) p ≠ 0 := by
    rw [(hr x hx).2, he]
    simp [(hr x hx).1]
  refine ⟨q, ?_, fun x hq hx => h _ ((e x hx).mp hq)⟩
  have hh : Generic (fun t => MvPolynomial.eval t p ≠ 0) := ⟨p,hp,fun _ => id⟩
  obtain ⟨t,ht,ht'⟩ := (hh.both genericUnits).witness
  have hq := (e (fun i => (t i ^ 2)⁻¹) (by simp [ht'])).mpr (by simpa [rt_sq] using ht)
  intro eq
  simp [eq] at hq

-- Regular functions after finitely many inverse Frobenius operations.
def Reg (f : (J → k) → k) : Prop :=
  ∃ n : ℕ, ∃ p : MvPolynomial J k, ∀ t, f t ^ (2 ^ n) = MvPolynomial.eval t p

variable {f g : (J → k) → k}

theorem regConst (c : k) : Reg (fun _ : J → k => c) := ⟨0, MvPolynomial.C c, by simp⟩

theorem regVar (i : J) : Reg (fun t : J → k => t i) := ⟨0, MvPolynomial.X i, by simp⟩

theorem Reg.add (h : Reg f) (j : Reg g) : Reg (fun t => f t + g t) := by
  obtain ⟨n,p,hp⟩ := h
  obtain ⟨m,q,hq⟩ := j
  refine ⟨n+m, p^(2^m) + q^(2^n), fun t => ?_⟩
  dsimp only
  rw [add_pow_expChar_pow, map_add, map_pow, map_pow, ← hp, ← hq,
    ← pow_mul, ← pow_mul, mul_comm (2^m), pow_add]

theorem Reg.mul (h : Reg f) (j : Reg g) : Reg (fun t => f t * g t) := by
  obtain ⟨n,p,hp⟩ := h
  obtain ⟨m,q,hq⟩ := j
  refine ⟨n+m, p^(2^m) * q^(2^n), fun t => ?_⟩
  dsimp only
  rw [mul_pow, map_mul, map_pow, map_pow, ← hp, ← hq,
    ← pow_mul, ← pow_mul, mul_comm (2^m), pow_add]

theorem Reg.root (h : Reg f) : Reg (fun t => rt k (f t)) := by
  obtain ⟨n,p,hp⟩ := h
  exact ⟨n+1,p,fun t => by dsimp only; rw [pow_succ', pow_mul, sq_rt, hp]⟩

theorem regSum {α : Type} (s : Finset α) {v : (J → k) → α → k}
    (hv : ∀ i, Reg (fun t => v t i)) : Reg (fun t => ∑ i ∈ s, v t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (regConst (J := J) (0 : k))
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (hv i).add ih

theorem regProd {α : Type} (s : Finset α) {v : (J → k) → α → k}
    (hv : ∀ i, Reg (fun t => v t i)) : Reg (fun t => ∏ i ∈ s, v t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (regConst (J := J) (1 : k))
  | @insert i s hi ih => simpa only [Finset.prod_insert hi] using (hv i).mul ih

theorem Reg.nonzero (h : Reg f) (x : J → k) (hx : f x ≠ 0) : Generic (fun t => f t ≠ 0) := by
  obtain ⟨n,p,hp⟩ := h
  refine ⟨p, fun he => pow_ne_zero (2^n) hx ((hp x).trans (by rw [he,map_zero])), ?_⟩
  intro t ht e
  rw [← hp, e, zero_pow (by positivity)] at ht
  exact ht rfl

theorem genericLI {α : Type} [Fintype α] (v : (J → k) → α → Y)
    (hv : ∀ i (l : Y →ₗ[k] k), Reg (fun t => l (v t i)))
    (x : J → k) (hx : LinearIndependent k (v x)) :
    Generic (fun t => LinearIndependent k (v t)) := by
  classical
  obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_fintypeLinearCombination.mp hx))
  let M := fun t => Matrix.of (fun i j : α => L (v t j) i)
  have hM : M x = 1 := by
    ext i j
    have he := DFunLike.congr_fun hL (Pi.single j 1)
    simp only [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul,
      LinearMap.id_apply] at he
    simp [M, he, Pi.single_apply, Matrix.one_apply]
  have reg : Reg (fun t => (M t).det) := by
    simp only [Matrix.det_apply']
    apply regSum
    intro s
    apply Reg.mul (regConst _)
    apply regProd
    intro i
    exact hv i ((LinearMap.proj (s i)).comp L)
  apply (reg.nonzero x (by rw [hM, Matrix.det_one]; exact one_ne_zero)).mono
  intro t ht
  exact LinearIndependent.of_comp L (Matrix.linearIndependent_cols_of_det_ne_zero ht)

section Cyclic
variable {d : ℕ} (B : Basis (Fin d) k Y) (C : Fin d → Y)

-- The section of the quadratic part induces an inverse-Frobenius-semilinear operator.
def shift (s : Fin d → k) (x : Y) : Y :=
  ∑ i, (s i * rt k (B.equivFun x i)) • C i

theorem shift_add (s : Fin d → k) (x y : Y) :
    shift B C s (x + y) = shift B C s x + shift B C s y := by
  simp [shift, mul_add, add_smul, Finset.sum_add_distrib]

theorem shift_smul (s : Fin d → k) (c : k) (x : Y) :
    shift B C s (c • x) = rt k c • shift B C s x := by
  simp only [shift, map_smul, Pi.smul_apply, smul_eq_mul, map_mul, Finset.smul_sum, mul_smul]
  simp [smul_comm (rt k c)]

theorem shift_basis (s : Fin d → k) (i : Fin d) : shift B C s (B i) = s i • C i := by
  simp [shift, Basis.equivFun_self, apply_ite, ite_smul]

def VecReg (f : (J → k) → Y) := ∀ l : Y →ₗ[k] k, Reg (fun t => l (f t))

theorem vecConst (x : Y) : VecReg (k := k) (J := J) (fun _ => x) :=
  fun _ => regConst _

theorem VecReg.plus {f g : (J → k) → Y} (hf : VecReg f) (hg : VecReg g) :
    VecReg (fun t => f t + g t) := by
  intro l
  simp only [map_add]
  exact (hf l).add (hg l)

theorem vecShift {s : (J → k) → Fin d → k} {f : (J → k) → Y}
    (hs : ∀ i, Reg (fun t => s t i)) (hf : VecReg f) :
    VecReg (fun t => shift B C (s t) (f t)) := by
  intro l
  simp only [shift, map_sum, map_smul, smul_eq_mul]
  apply regSum
  intro i
  exact ((hs i).mul (hf ((LinearMap.proj i).comp B.equivFun.toLinearMap)).root).mul
    (regConst _)

def chain (a : ℕ) (s : Fin d → k) (v : Y) (i : Fin d) :=
  if i.val < a then (shift B C s)^[i.val] v else B i

theorem chainReg (a : ℕ) {s : (J → k) → Fin d → k} {v : (J → k) → Y}
    (hs : ∀ i, Reg (fun t => s t i)) (hv : VecReg v) (i : Fin d) :
    VecReg (fun t => chain B C a (s t) (v t) i) := by
  have reg (m : ℕ) : VecReg (fun t => (shift B C (s t))^[m] (v t)) := by
    induction m with
    | zero => exact hv
    | succ m ih =>
      simp only [Function.iterate_succ_apply']
      exact vecShift B C hs ih
  by_cases hi : i.val < a
  · simpa only [chain, ite_eq_left hi] using reg i.val
  · simpa only [chain, ite_eq_right hi] using (vecConst (k := k) (J := J) (B i))

variable [FiniteDimensional k Y]

omit [IsAlgClosed k] [CharP k 2] in
theorem liBySpan {v w : Fin d → Y} (hd : finrank k Y = d) (hv : LinearIndependent k v)
    (h : ∀ i, v i ∈ Submodule.span k (Set.range w)) : LinearIndependent k w := by
  have he : Fintype.card (Fin d) = finrank k Y := by simp [hd]
  have ht := hv.span_eq_top_of_card_eq_finrank' he
  have hw : ⊤ ≤ Submodule.span k (Set.range w) := by
    rw [← ht]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr h)
  rw [linearIndependent_iff_injective_fintypeLinearCombination]
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hd])).mpr
  rw [← LinearMap.range_eq_top, eq_top_iff]
  apply hw.trans
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨Pi.single i 1, by simp [Fintype.linearCombination_apply_single]⟩

theorem shift_span (s : Fin d → k) (W : Submodule k Y) {v : Fin d → Y}
    (hv : LinearIndependent k v) (h : ∀ i, shift B C s (v i) ∈ W) (x : Y) :
    shift B C s x ∈ W := by
  have htop := hv.span_eq_top_of_card_eq_finrank' (finrank_eq_card_basis B).symm
  have hx : x ∈ Submodule.span k (Set.range v) := by rw [htop]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨i,rfl⟩ := hy; exact h i
  | zero => simp [shift]
  | add x y _ _ hx hy => rw [shift_add]; exact W.add_mem hx hy
  | smul c x _ hx => rw [shift_smul]; exact W.smul_mem _ hx

def mix (h : ℕ) (v : Y) (i : Fin d) := if i.val < h then C i else if i.val = h then v else B i

theorem nextChain (h : ℕ) (hh : h < d) (s : Fin d → k) (v u : Y)
    (hmix : LinearIndependent k (mix B C h v))
    (hs : ∀ i, s i ≠ 0 ↔ i.val < h)
    (hli : LinearIndependent k (chain B C h s (v + shift B C s u))) :
    LinearIndependent k (chain B C (h+1) s (v + shift B C s u)) := by
  let w := v + shift B C s u
  let W := Submodule.span k (Set.range (chain B C (h+1) s w))
  have hW (i : Fin d) : chain B C (h+1) s w i ∈ W := Submodule.subset_span ⟨i,rfl⟩
  have hall (x : Y) : shift B C s x ∈ W := by
    apply shift_span B C s W hli _ x
    intro i
    by_cases e : i.val < h
    · have hi := hW ⟨i.val + 1, by omega⟩
      simpa only [chain, ite_eq_left e, ite_eq_left (Nat.succ_lt_succ e),
        Function.iterate_succ_apply', w] using hi
    · rw [chain, ite_eq_right e, shift_basis, not_ne_iff.mp (mt (hs i).mp e), zero_smul]
      exact W.zero_mem
  apply liBySpan ((finrank_eq_card_basis B).trans (Fintype.card_fin _)) hmix
  intro i
  change mix B C h v i ∈ W
  unfold mix
  split
  next hi =>
    have he := hall (B i)
    rw [shift_basis] at he
    simpa only [inv_smul_smul₀ ((hs i).mpr hi)] using W.smul_mem (s i)⁻¹ he
  next hi =>
    split
    next =>
      have hv : w ∈ W := by simpa [chain] using hW ⟨0, by omega⟩
      exact (show w - shift B C s u = v from add_sub_cancel_right _ _) ▸ W.sub_mem hv (hall u)
    next e => simpa only [chain, ite_eq_right (show ¬ i.val < h+1 by omega)] using hW i

def mask (h : ℕ) (s : Fin d → k) (i : Fin d) := if i.val < h then s i else 0

theorem chainWitness (a : ℕ) (ha : a ≤ d) (v u : Y)
    (hm : ∀ h < a, LinearIndependent k (mix B C h v)) :
    ∃ s, LinearIndependent k (chain B C a (mask a s) (v + shift B C (mask a s) u)) := by
  induction a with
  | zero =>
    refine ⟨0, ?_⟩
    unfold chain
    simpa using B.linearIndependent
  | succ a ih =>
    obtain ⟨s,hs⟩ := ih (by omega) (fun h hh => hm h (by omega))
    have rg (i : Fin d) : Reg (fun t : Fin d → k => mask a t i) := by
      by_cases e : i.val < a
      · simpa [mask,e] using (regVar (k := k) i)
      · simpa [mask,e] using regConst (J := Fin d) (0 : k)
    let w := fun t => v + shift B C (mask a t) u
    have hw : VecReg w := (vecConst v).plus (vecShift B C rg (vecConst u))
    have good := genericLI (fun t => chain B C a (mask a t) (w t))
      (chainReg B C a rg hw) s hs
    obtain ⟨t,ht,ht'⟩ := (good.both genericUnits).witness
    have hmask (i : Fin d) : mask a t i ≠ 0 ↔ i.val < a := by simp [mask,ht']
    have he : mask (a+1) (mask a t) = mask a t := by
      funext i
      unfold mask
      split
      · rfl
      · rw [ite_eq_right (by omega)]
    exact ⟨mask a t, by rw [he]; exact nextChain B C a ha _ v u (hm a (by omega)) hmask ht⟩

end Cyclic

section Coordinates
variable {j d a : ℕ}

def Poly (f : (Fin j → k) → Fin d → k) :=
  ∀ i : Fin d, ∃ p : MvPolynomial (Fin j) k, ∀ x, f x i = MvPolynomial.eval x p

def Change (u : (Fin j → k) ≃ (Fin j → k)) :=
  (∀ x y, u (x + y) = u x + u y) ∧ Poly u ∧ Poly u.symm

def Normal (a : ℕ) (z : (Fin j → k) → Fin d → k) : Prop :=
  Function.Surjective z ∧
  (∃ (u : (Fin j → k) ≃ (Fin j → k)) (v : (Fin d → k) ≃ (Fin d → k))
    (s : Fin d ↪ Fin j), Change u ∧ Change v ∧
    ∀ x i, v (z (u x)) i = if i.val < a then x (s i) else (x (s i)) ^ 2) ∧
  (∀ y, ∃ (f : (Fin (j - d) → k) → Fin j → k)
    (g : (Fin j → k) → Fin (j - d) → k),
    Poly f ∧ Poly g ∧ (∀ x, z (f x) = y ∧ g (f x) = x) ∧
    (∀ x, z x = y → f (g x) = x))

omit [IsAlgClosed k] [CharP k 2] in
theorem Poly.comp {n : ℕ} {f : (Fin d → k) → Fin n → k} {g : (Fin j → k) → Fin d → k}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => f (g x)) := by
  choose q hq using hg
  intro i
  obtain ⟨p,hp⟩ := hf i
  refine ⟨MvPolynomial.bind₁ q p, fun x => ?_⟩
  dsimp only
  rw [hp]
  have he : g x = fun i => MvPolynomial.eval x (q i) := funext (fun i => hq i x)
  rw [he]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q ih jh => simp only [map_add, ih, jh]
  | mul_X p i ih => simp [ih]

omit [IsAlgClosed k] [CharP k 2] in
theorem polyLinear (F : (Fin j → k) →ₗ[k] (Fin d → k)) : Poly F := by
  intro i
  let M := LinearMap.toMatrix' F
  refine ⟨∑ l, MvPolynomial.C (M i l) * MvPolynomial.X l, fun x => ?_⟩
  have he : M.mulVec x = F x := LinearMap.toMatrix'_mulVec F x
  rw [← he]
  simp [Matrix.mulVec, dotProduct]

omit [IsAlgClosed k] [CharP k 2] in
theorem changeLinear (e : (Fin j → k) ≃ₗ[k] (Fin j → k)) : Change e.toEquiv :=
  ⟨map_add e, polyLinear e.toLinearMap, polyLinear e.symm.toLinearMap⟩

omit [IsAlgClosed k] [CharP k 2] in
theorem Change.symm {u : (Fin j → k) ≃ (Fin j → k)} (h : Change u) : Change u.symm := by
  refine ⟨fun x y => u.injective ?_, h.2.2, h.2.1⟩
  rw [u.apply_symm_apply, h.1, u.apply_symm_apply, u.apply_symm_apply]

omit [IsAlgClosed k] [CharP k 2] in
theorem Change.trans {u v : (Fin j → k) ≃ (Fin j → k)} (h : Change u) (g : Change v) :
    Change (u.trans v) :=
  ⟨fun x y => by simp only [Equiv.trans_apply, h.1, g.1], g.2.1.comp h.2.1, h.2.2.comp g.2.2⟩

theorem shear (l : (Fin j → k) →ₗ[k] k) (v : Fin j → k) (h : l v = 0) :
    ∃ u : (Fin j → k) ≃ (Fin j → k), Change u ∧ ∀ x, u x = x + (l x)^2 • v := by
  let f := fun x => x + (l x)^2 • v
  have inv (x : Fin j → k) : f (f x) = x := by
    have hh : ∀ y : Fin j → k, y + y = 0 := by
      intro y
      ext i
      exact CharTwo.add_self_eq_zero _
    simp [f, h, add_assoc, hh]
  have poly : Poly f := by
    let M : (Fin j → k) →ₗ[k] (Fin 1 → k) := LinearMap.pi fun _ => l
    obtain ⟨p,hp⟩ := polyLinear M 0
    refine fun i => ⟨MvPolynomial.X i + p^2 * MvPolynomial.C (v i), fun x => ?_⟩
    have e : l x = MvPolynomial.eval x p := hp x
    simp [f,e]
  refine ⟨⟨f,f,inv,inv⟩, ⟨?_,poly,poly⟩, fun _ => rfl⟩
  intro x y
  change f (x + y) = f x + f y
  simp only [f, map_add, add_pow_char _ _ 2, add_smul]
  abel

theorem undo (F S : (Fin j → k) →ₗ[k] (Fin d → k)) (ha : a ≤ d)
    (hp : ∀ i : Fin d, i.val < a → ∃ v, F v = Pi.single i 1 ∧
      ∀ l : Fin d, i.val ≤ l.val → S v l = 0) :
    ∃ u : (Fin j → k) ≃ (Fin j → k), Change u ∧ ∀ x i,
      F (u x) i = if i.val < a then F x i + S x i ^ 2 else F x i := by
  suffices h : ∀ n ≤ a, ∃ u : (Fin j → k) ≃ (Fin j → k), Change u ∧
      (∀ x i, F (u x) i = if i.val < n then F x i + S x i ^ 2 else F x i) ∧
      ∀ x i, n ≤ i.val → S (u x) i = S x i by
    obtain ⟨u,hu,e,_⟩ := h a le_rfl
    exact ⟨u,hu,e⟩
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨Equiv.refl _, changeLinear (LinearEquiv.refl k _), by simp⟩
  | succ n ih =>
    intro hn
    let i : Fin d := ⟨n,by omega⟩
    obtain ⟨u,hu,he,hs⟩ := ih (by omega)
    obtain ⟨v,hv,hv'⟩ := hp i hn
    obtain ⟨w,hw,hw'⟩ := shear ((LinearMap.proj i).comp S) v (hv' i le_rfl)
    refine ⟨u.trans w,hu.trans hw,?_,?_⟩
    · intro x l
      simp only [Equiv.trans_apply, hw', map_add, map_smul, hv, Pi.add_apply, he,
        LinearMap.comp_apply, LinearMap.proj_apply, hs x i le_rfl, Pi.smul_apply, smul_eq_mul]
      by_cases e : l = i
      · subst l
        simp [i]
      · have h : l.val ≠ n := fun hh => e (Fin.ext hh)
        simp [Pi.single_eq_of_ne e, show l.val < n + 1 ↔ l.val < n by omega]
    · intro x l hl
      simp [hw',hv' l (show n ≤ l.val by omega),hs x l (by omega)]

def joinIdx (h : d ≤ j) : Fin d ⊕ Fin (j-d) ≃ Fin j :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))

omit [IsAlgClosed k] [CharP k 2] in
theorem splitLin (F : (Fin j → k) →ₗ[k] (Fin d → k)) (h : d ≤ j)
    (hf : Function.Surjective F) :
    ∃ e : (Fin j → k) ≃ₗ[k] (Fin j → k),
      ∀ x i, F (e x) i = x (joinIdx h (.inl i)) := by
  obtain ⟨R,hR⟩ := LinearMap.exists_rightInverse_of_surjective F (LinearMap.range_eq_top.mpr hf)
  have hk : finrank k (LinearMap.ker F) = j-d := by
    have he := F.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hf, finrank_top, finrank_pi, finrank_pi,
      Fintype.card_fin,Fintype.card_fin] at he
    omega
  let K := finBasisOfFinrankEq k (LinearMap.ker F) hk
  let A : (Fin j → k) →ₗ[k] (Fin d → k) := LinearMap.pi fun i => LinearMap.proj (joinIdx h (.inl i))
  let B : (Fin j → k) →ₗ[k] (Fin (j-d) → k) := LinearMap.pi fun i => LinearMap.proj (joinIdx h (.inr i))
  let M := R.comp A + (LinearMap.ker F).subtype.comp (K.equivFun.symm.toLinearMap.comp B)
  have he (x) : F (M x) = A x := by
    have h1 : F (R (A x)) = A x := DFunLike.congr_fun hR _
    change F (R (A x) + (K.equivFun.symm (B x)).val) = _
    rw [map_add,h1, LinearMap.mem_ker.mp (K.equivFun.symm (B x)).property]
    simp
  have hi : Function.Injective M := by
    intro x y hxy
    have ha : A x = A y := by rw [← he, hxy, he]
    change R (A x) + (K.equivFun.symm (B x)).val = R (A y) + (K.equivFun.symm (B y)).val at hxy
    rw [ha] at hxy
    have hb := K.equivFun.symm.injective (Subtype.ext (add_left_cancel hxy))
    funext i
    obtain ⟨i,rfl⟩ := (joinIdx h).surjective i
    cases i with
    | inl l => exact congrFun ha l
    | inr l => exact congrFun hb l
  exact ⟨LinearEquiv.ofBijective M ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩,
    fun x i => congrFun (he x) i⟩

theorem normalFibers (z : (Fin j → k) → Fin d → k) (h : d ≤ j)
    (u : (Fin j → k) ≃ (Fin j → k)) (v : (Fin d → k) ≃ (Fin d → k))
    (hu : Change u) (hv : Change v)
    (he : ∀ x i, v (z (u x)) i =
      if i.val < a then x (joinIdx h (.inl i)) else (x (joinIdx h (.inl i)))^2) :
    Normal a z := by
  have fiber (y : Fin d → k) : ∃ (f : (Fin (j - d) → k) → Fin j → k)
      (g : (Fin j → k) → Fin (j - d) → k),
      Poly f ∧ Poly g ∧ (∀ x, z (f x) = y ∧ g (f x) = x) ∧
      (∀ x, z x = y → f (g x) = x) := by
    let w := fun i : Fin d => if i.val < a then v y i else rt k (v y i)
    let f := fun (x : Fin (j-d) → k) i => Sum.elim w x ((joinIdx h).symm i)
    let g := fun (x : Fin j → k) (i : Fin (j-d)) => x (joinIdx h (.inr i))
    have hf : Poly f := by
      intro i
      obtain ⟨i,rfl⟩ := (joinIdx h).surjective i
      cases i with
      | inl i => exact ⟨MvPolynomial.C (w i), by simp [f]⟩
      | inr i => exact ⟨MvPolynomial.X i, by simp [f]⟩
    have hg : Poly g := fun i => ⟨MvPolynomial.X (joinIdx h (.inr i)),by simp [g]⟩
    refine ⟨_,_,hu.2.1.comp hf,hg.comp hu.2.2,?_,?_⟩
    · intro x
      constructor
      · apply v.injective
        ext i
        rw [he]
        by_cases e : i.val < a <;> simp [f,w,e]
      · funext i
        simp [f,g]
    · intro x hx
      obtain ⟨x,rfl⟩ := u.surjective x
      apply congrArg u
      funext i
      obtain ⟨i,rfl⟩ := (joinIdx h).surjective i
      cases i with
      | inr i => simp [f,g]
      | inl i =>
        have eq := he x i
        rw [hx] at eq
        by_cases e : i.val < a <;> simp [f,w,eq,e,rt_sq]
  refine ⟨?_,⟨u,v,⟨fun i => joinIdx h (.inl i),fun _ _ e =>
    Sum.inl.inj ((joinIdx h).injective e)⟩,hu,hv,he⟩,fiber⟩
  intro y
  obtain ⟨f,_,_,_,hf,_⟩ := fiber y
  exact ⟨f 0,(hf 0).1⟩

end Coordinates

section Count

open Polynomial
variable {a d : ℕ}

def back (b c : ℕ → k) : ℕ → Polynomial k
  | 0 => Polynomial.X
  | n+1 => Polynomial.C (b n) - (back b c n ^ 2 + Polynomial.C (c n) * Polynomial.X)

theorem backDegree (b c : ℕ → k) (n : ℕ) : (back b c n).natDegree = 2^n := by
  induction n with
  | zero => simp [back]
  | succ n ih =>
    have h : (Polynomial.C (c n) * Polynomial.X).natDegree ≤ 1 := by
      simpa using (natDegree_mul_le (p := Polynomial.C (c n)) (q := Polynomial.X))
    have h1 : 0 < 2 ^ n := by positivity
    rw [back, natDegree_sub_eq_right_of_natDegree_lt]
    · rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_pow, ih, pow_succ']
      rw [natDegree_pow,ih]
      omega
    · rw [natDegree_C, natDegree_add_eq_left_of_natDegree_lt, natDegree_pow, ih]
      · omega
      rw [natDegree_pow,ih]
      omega

theorem backRoots (b c : ℕ → k) (a : ℕ) (hc : 0 < a → c (a-1) ≠ 0) :
    {t | (back b c a).eval t = 0}.Finite ∧
    {t | (back b c a).eval t = 0}.ncard = 2^a := by
  have hn : back b c a ≠ 0 := by
    intro e
    have h := backDegree b c a
    rw [e,natDegree_zero] at h
    exact (by positivity : 0 < 2^a).ne h
  have hu : IsUnit (derivative (back b c a)) := by
    cases a with
    | zero => simp [back]
    | succ n =>
      have h : c n ≠ 0 := hc (Nat.succ_pos _)
      have h2 : (2 : k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 2
      simpa [back, derivative_pow, h2] using ((isUnit_iff_ne_zero.mpr h).map Polynomial.C).neg
  have he : {t | (back b c a).eval t = 0} = (back b c a).rootSet k := by
    ext t
    rw [mem_rootSet_of_ne hn]
    simp
  rw [he]
  refine ⟨Set.finite_coe_iff.mp (by infer_instance), ?_⟩
  have hs : (back b c a).Separable := by
    rw [separable_def]
    obtain ⟨v,hv⟩ := hu
    exact ⟨0,↑v⁻¹,by rw [← hv]; simp⟩
  rw [← Set.fintypeCard_eq_ncard, card_rootSet_eq_natDegree hs (IsAlgClosed.splits _),
    backDegree]

def valAt (x : Fin d → k) (n : ℕ) := if h : n < d then x ⟨n,h⟩ else 0

theorem triangularCount (ha : 0 < a) (had : a ≤ d) (b c : ℕ → k)
    (hc : c (a-1) ≠ 0) (r : Fin d → k) :
    let sol := {x : Fin d → k | (∀ i, a ≤ i.val → x i = r i) ∧
      ∀ n < a, (if n+1 < a then valAt x (a-1-(n+1)) else 0) =
       b n - ((valAt x (a-1-n))^2 + c n * valAt x (a-1))}
    sol.Finite ∧ sol.ncard = 2^a := by
  intro sol
  let f := fun (t : k) (i : Fin d) =>
    if i.val < a then (back b c (a-1-i.val)).eval t else r i
  have get (t : k) (n : ℕ) (hn : n < a) :
      valAt (f t) (a-1-n) = (back b c n).eval t := by
    simp [valAt,f,show a-1-n < d by omega, show a-1-n < a by omega,
      show a-1-(a-1-n) = n by omega]
  have first (t : k) : valAt (f t) (a-1) = t := by simpa [back] using get t 0 ha
  let Z := {t | (back b c a).eval t = 0}
  have hb : Set.BijOn f Z sol := by
    refine ⟨?_, fun t _ u _ h => (first t).symm.trans (by rw [h,first]), ?_⟩
    · intro t ht
      refine ⟨fun i hi => by simp [f,not_lt.mpr hi], fun n hn => ?_⟩
      rw [get t n hn,first]
      have he : (back b c (n+1)).eval t =
          b n - ((back b c n).eval t ^ 2 + c n * t) := by simp [back]
      rw [← he]
      split
      next h => exact get t _ h
      next h =>
        rw [show n+1 = a by omega]
        exact Eq.symm ht
    · rintro x ⟨hx,hh⟩
      let t := valAt x (a-1)
      have e (n : ℕ) (hn : n ≤ a) :
          (if n < a then valAt x (a-1-n) else 0) = (back b c n).eval t := by
        induction n with
        | zero => simp [ha,back,t]
        | succ n ih =>
          have en := ih (by omega)
          rw [ite_eq_left (by omega : n < a)] at en
          rw [hh n (by omega), en]
          simp [back,t]
      refine ⟨t, ?_, ?_⟩
      · have he := e a le_rfl
        simpa [Z] using he.symm
      · funext i
        by_cases hi : i.val < a
        · have he := e (a-1-i.val) (by omega)
          simp [show a-1-i.val < a by omega, show a-1-(a-1-i.val) = i.val by omega,
            valAt] at he
          simp [f,hi,he]
        · simp [f,hi,hx i (not_lt.mp hi)]
  have hr := backRoots b c a (fun _ => hc)
  exact ⟨(hr.1.image f).subset hb.surjOn, hb.ncard_eq.symm.trans hr.2⟩

theorem countSystem (ha : 0 < a) (had : a ≤ d) (A : (Fin d → k) →ₗ[k] (Fin d → k))
    (shifted : ∀ i : Fin d, ∀ _ : i.val + 1 < a,
      A (Pi.single i 1) = Pi.single (⟨i.val+1,by omega⟩ : Fin d) 1)
    (tail : ∀ x i, a ≤ i.val → A x i = 0)
    (nz : A (Pi.single ⟨a-1,by omega⟩ 1) ⟨0,by omega⟩ ≠ 0) (y : Fin d → k) :
    let sol := {x : Fin d → k | ∀ i, x i ^ 2 + A x i = y i}
    sol.Finite ∧ sol.ncard = 2^a := by
  intro sol
  let e : Fin d := ⟨a-1,by omega⟩
  let r := fun i : Fin d => rt k (y i)
  let t := fun i : Fin d => if i.val < a then (0:k) else r i
  let u := A (Pi.single e 1)
  let b := fun n => valAt y (a-1-n) - valAt (A t) (a-1-n)
  let c := fun n => valAt u (a-1-n)
  have hc : c (a-1) ≠ 0 := by simpa [c,valAt,u,e,show 0 < d by omega] using nz
  have key (x : Fin d → k) (ht : ∀ i, a ≤ i.val → x i = r i)
      (i : Fin d) (hi : i.val < a) :
      A x i = A t i + (u i * x e + (if 0 < i.val then valAt x (i.val-1) else 0)) := by
    let w : Fin d → k := fun j => if j.val + 1 < a then x j else 0
    have hex : x = t + (x e • Pi.single e 1 + w) := by
      ext j
      by_cases h : j = e
      · subst j
        simp [t,w,e,show a-1 < a by omega,show ¬ a-1+1 < a by omega]
      have hj : j.val ≠ a-1 := fun he => h (Fin.ext he)
      by_cases he : j.val < a
      · simp [w,t,h,he,show j.val+1 < a by omega]
      · simp [w,t,h,he,show ¬ j.val+1 < a by omega,ht j (by omega)]
    have hw : A w i = if 0 < i.val then valAt x (i.val-1) else 0 := by
      have he : w = ∑ j, w j • Pi.single j (1 : k) := by
        ext l
        simp [Finset.sum_apply, Pi.single_apply]
      rw [he,map_sum,Finset.sum_apply]
      have term (j : Fin d) : A (w j • Pi.single j 1) i =
          if i.val = j.val+1 then x j else 0 := by
        rw [map_smul,Pi.smul_apply]
        by_cases h : j.val+1 < a
        · rw [shifted j h]
          simp [w,h,Pi.single_apply,Fin.ext_iff]
        · simp [w,h,show i.val ≠ j.val+1 by omega]
      simp_rw [term]
      split
      next h =>
        let l : Fin d := ⟨i.val-1,by omega⟩
        rw [Finset.sum_eq_single l]
        · rw [ite_eq_left (show i.val = l.val + 1 by dsimp [l]; omega)]
          simp [l,valAt,show i.val-1 < d by omega]
        · intro j _ hj
          exact ite_eq_right (fun he => hj (Fin.ext (show j.val = i.val-1 by omega)))
        · simp
      next h => exact Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)
    conv_lhs => rw [hex]
    simp [hw,u,mul_comm]
  have he : sol = {x : Fin d → k | (∀ i, a ≤ i.val → x i = r i) ∧
      ∀ n < a, (if n+1 < a then valAt x (a-1-(n+1)) else 0) =
       b n - ((valAt x (a-1-n))^2 + c n * valAt x (a-1))} := by
    ext x
    have eq (ht : ∀ i, a ≤ i.val → x i = r i) (n : ℕ) (hn : n < a) :
        let i : Fin d := ⟨a-1-n, by omega⟩
        (x i ^ 2 + A x i = y i) ↔
        (if n+1 < a then valAt x (a-1-(n+1)) else 0) =
         b n - ((valAt x (a-1-n))^2 + c n * valAt x (a-1)) := by
      intro i
      rw [key x ht i (by dsimp [i]; omega)]
      simp only [show (0 < i.val) ↔ n+1 < a by dsimp [i]; omega,
        show i.val-1 = a-1-(n+1) by dsimp [i]; omega]
      simp only [b,c,valAt,dite_eq_left (show a-1-n < d by omega),dite_eq_left (show a-1 < d by omega),i,e]
      constructor <;> intro h <;> linear_combination (norm := ring) h
    constructor
    · intro h
      have ht : ∀ i, a ≤ i.val → x i = r i := by
        intro i hi
        have hh := h i
        rw [tail _ _ hi] at hh
        simp at hh
        exact (rt_sq (x i)).symm.trans (congrArg (rt k) hh)
      exact ⟨ht,fun n hn => (eq ht n hn).mp (h _)⟩
    · rintro ⟨ht,hh⟩ i
      by_cases hi : i.val < a
      · have e' := (eq ht (a-1-i.val) (by omega)).mpr (hh _ (by omega))
        simpa only [show a-1-(a-1-i.val) = i.val by omega] using e'
      · simp [tail x i (by omega),ht i (by omega),r]
  rw [he]
  exact triangularCount ha had b c hc r

end Count

section Flags
variable {d a j : ℕ} [FiniteDimensional k Y]
  (B : Basis (Fin d) k Y) (C : Fin d → Y)

def initialCols (a : ℕ) (i : Fin d) := if i.val < a then C i else B i

theorem bothChains (ha : a ≤ d) (v u : Y)
    (hm : ∀ h < a, LinearIndependent k (mix B C h v))
    (hi : LinearIndependent k (initialCols B C a)) :
    ∃ s, let T := shift B C s
         let w := v + T u
         LinearIndependent k (chain B C a s w) ∧
         LinearIndependent k (chain B C a s (T w)) := by
  obtain ⟨s,hs⟩ := chainWitness B C a ha v u hm
  have rg (i : Fin d) : Reg (fun t : Fin d → k => mask a t i) := by
    by_cases e : i.val < a
    · simpa [mask,e] using (regVar (k := k) i)
    · simpa [mask,e] using regConst (J := Fin d) (0 : k)
  let V := fun t => v + shift B C (mask a t) u
  have hw : VecReg V := (vecConst v).plus (vecShift B C rg (vecConst u))
  have good := genericLI (fun t => chain B C a (mask a t) (V t))
    (chainReg B C a rg hw) s hs
  obtain ⟨t,ht,ht'⟩ := (good.both genericUnits).witness
  let w := V t
  let T := shift B C (mask a t)
  let D := chain B C a (mask a t) (T w)
  let W := Submodule.span k (Set.range D)
  have hW (i) : D i ∈ W := Submodule.subset_span ⟨i,rfl⟩
  refine ⟨mask a t, ht, ?_⟩
  have all (x : Y) : T x ∈ W := by
    apply shift_span B C _ W ht _ x
    intro i
    by_cases he : i.val < a
    · simpa only [D,chain,ite_eq_left he,← Function.iterate_succ_apply,
        Function.iterate_succ_apply',T,w] using hW i
    · rw [chain,ite_eq_right he,shift_basis]
      simp [mask,he]
  apply liBySpan ((finrank_eq_card_basis B).trans (Fintype.card_fin _)) hi
  intro i
  change initialCols B C a i ∈ W
  unfold initialCols
  split
  next he =>
    have hh := all (B i)
    rw [show T (B i) = t i • C i by simp [T,shift_basis,mask,he]] at hh
    simpa only [inv_smul_smul₀ (ht' i)] using W.smul_mem (t i)⁻¹ hh
  next he => simpa only [D,chain,ite_eq_right he] using hW i

theorem genericChain [Finite J] (p : Fin d ↪ J) (ha : a ≤ d)
    (v u : Y) (V : (J → k) → Y) (hv : VecReg V)
    (hl : ∀ s : Fin d → k, ∃ t : J → k, t ∘ p = s ∧ V t = v + shift B C s u)
    (hm : ∀ h < a, LinearIndependent k (mix B C h v))
    (hi : LinearIndependent k (initialCols B C a)) :
    Generic (fun b : J → k => (∀ i, b i ≠ 0) →
      let t := fun i => rt k (b i)⁻¹
      let s := t ∘ p
      LinearIndependent k (chain B C a s (V t)) ∧
      LinearIndependent k (chain B C a s (shift B C s (V t)))) := by
  apply Generic.pull (P := fun t => LinearIndependent k (chain B C a (t ∘ p) (V t)) ∧
    LinearIndependent k (chain B C a (t ∘ p) (shift B C (t ∘ p) (V t))))
  obtain ⟨s,hs⟩ := bothChains B C ha v u hm hi
  obtain ⟨t,ht,he⟩ := hl s
  have hr (i : Fin d) : Reg (fun z : J → k => (z ∘ p) i) := regVar _
  exact (genericLI (fun z => chain B C a (z ∘ p) (V z)) (chainReg B C a hr hv)
    t (by rw [ht,he]; exact hs.1)).both
    (genericLI (fun z => chain B C a (z ∘ p) (shift B C (z ∘ p) (V z)))
      (chainReg B C a hr (vecShift B C hr hv)) t (by rw [ht,he]; exact hs.2))

theorem startVector (ha : a ≤ d)
    (hm : ∀ h : Fin a, LinearIndependent k (mix B C h.val (C (Fin.castLE ha h)))) :
    ∃ v ∈ Submodule.span k (Set.range C), ∀ h < a, LinearIndependent k (mix B C h v) := by
  let V := fun t : Fin d → k => ∑ i, t i • C i
  have hv : VecReg V := by
    intro l
    simp only [V,map_sum,map_smul,smul_eq_mul]
    apply regSum
    exact fun i => (regVar i).mul (regConst _)
  have good (h : Fin a) : Generic (fun t => LinearIndependent k (mix B C h.val (V t))) := by
    refine genericLI _ ?_ (Pi.single (Fin.castLE ha h) 1) ?_
    · intro i l
      by_cases he : i.val < h.val
      · simpa [mix,he] using regConst (J := Fin d) (l (C i))
      by_cases ee : i.val = h.val
      · simpa [mix,he,ee] using hv l
      · simpa [mix,he,ee] using regConst (J := Fin d) (l (B i))
    · have e : V (Pi.single (Fin.castLE ha h) 1) = C (Fin.castLE ha h) := by
        simp [V,Pi.single_apply,ite_smul]
      rw [e]
      exact hm h
  obtain ⟨t,ht⟩ := (genericAll (F := fun t h => LinearIndependent k (mix B C (h : Fin a).val (V t))) good).witness
  exact ⟨V t, Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩),fun h hh => ht ⟨h,hh⟩⟩

end Flags

section Charts
variable {d a j : ℕ}

def quad (D : Fin j → Y) (b x : Fin j → k) : Y :=
  ∑ i, (b i * x i ^ 2) • D i

theorem quad_add (D : Fin j → Y) (b x y : Fin j → k) :
    quad D b (x+y) = quad D b x + quad D b y := by
  simp [quad,add_pow_char _ _ 2,mul_add,add_smul,Finset.sum_add_distrib]

theorem quad_smul (D : Fin j → Y) (b : Fin j → k) (c : k) (x : Fin j → k) :
    quad D b (c • x) = c^2 • quad D b x := by
  simp only [quad,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_smul]
  congr 1
  ring

def rootCoord (E : Y ≃ₗ[k] (Fin d → k)) (D : Fin j → Y) (b : Fin j → k) :
    (Fin j → k) →ₗ[k] (Fin d → k) where
  toFun x i := rt k (E (quad D b x) i)
  map_add' x y := by ext; simp [quad_add]
  map_smul' c x := by ext; simp [quad_smul]

theorem rootCoord_sq (E : Y ≃ₗ[k] (Fin d → k)) (D : Fin j → Y) (b x : Fin j → k)
    (i : Fin d) : rootCoord E D b x i ^ 2 = E (quad D b x) i := sq_rt _

theorem sectionExists (B : Basis (Fin d) k Y) (C D : Fin j → Y) (p : Fin d ↪ Fin j)
    (hB : ∀ i, B i = D (p i)) (b : Fin j → k) (hb : ∀ i, b i ≠ 0) :
    let L := Fintype.linearCombination k C
    let T := shift B (C ∘ p) (fun i => rt k (b (p i))⁻¹)
    ∀ y, ∃ x, quad D b x = y ∧ L x = T y := by
  intro L T y
  let s := fun i => rt k (b (p i))⁻¹ * rt k (B.equivFun y i)
  let f := fun i => s i • (Pi.single (p i) 1 : Fin j → k)
  have single (i : Fin d) : quad D b (f i) = B.equivFun y i • B i := by
    have he : b (p i) * s i ^ 2 = B.equivFun y i := by
      simp only [s,mul_pow,sq_rt]
      rw [← mul_assoc,mul_inv_cancel₀ (hb _),one_mul]
    rw [hB,quad]
    rw [Finset.sum_eq_single (p i)]
    · simp [f,he]
    · intro l _ h
      simp [f,Pi.single_eq_of_ne h]
    · simp
  refine ⟨∑ i, f i,?_,?_⟩
  · let Q : (Fin j → k) →+ Y :=
      { toFun := quad D b, map_zero' := by simp [quad], map_add' := quad_add D b }
    change Q _ = y
    rw [map_sum]
    change ∑ i, quad D b (f i) = y
    simp_rw [single]
    exact B.sum_equivFun y
  · rw [map_sum]
    simp [f,L,Fintype.linearCombination_apply_single,shift,T,s]

omit [IsAlgClosed k] [CharP k 2] in
theorem tailZero [FiniteDimensional k Y] (E : Basis (Fin d) k Y)
    (W : Submodule k Y) (hw : finrank k W ≤ a) (ha : a ≤ d)
    (h : ∀ i : Fin d, i.val < a → E i ∈ W) :
    ∀ y ∈ W, ∀ i : Fin d, a ≤ i.val → E.equivFun y i = 0 := by
  let v := fun i : Fin a => E (Fin.castLE ha i)
  have hv : LinearIndependent k v := E.linearIndependent.comp _ (Fin.castLE_injective ha)
  have he : Submodule.span k (Set.range v) = W := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i => h _ i.isLt)
    rw [finrank_span_eq_card hv,Fintype.card_fin]
    exact hw
  intro y hy i hi
  rw [← he] at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l,rfl⟩ := hx
    have e : Fin.castLE ha l ≠ i := fun e => by
      have hh := congrArg Fin.val e
      simp at hh
      omega
    simp [v,Basis.equivFun_self,e,Ne.symm e]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,Pi.add_apply,hx,hy]; simp
  | smul c x _ hx => rw [map_smul,Pi.smul_apply,hx,smul_zero]

def Counted (a : ℕ) (z : (Fin j → k) → Fin d → k) :=
  ∀ y, ({x | z x = y} : Set (Fin j → k)).Finite ∧
    ({x | z x = y} : Set (Fin j → k)).ncard = 2 ^ a

theorem normalChart (ha : a ≤ d) (hd : d ≤ j)
    (M S : (Fin j → k) →ₗ[k] (Fin d → k)) (hs : Function.Surjective S)
    (ht : ∀ x i, a ≤ i.val → M x i = 0)
    (hp : ∀ i : Fin d, i.val < a → ∃ v, M v = Pi.single i 1 ∧
      ∀ l : Fin d, i.val ≤ l.val → S v l = 0)
    (z : (Fin j → k) → Fin d → k) (v : (Fin d → k) ≃ₗ[k] (Fin d → k))
    (hz : ∀ x i, v (z x) i = M x i + S x i ^ 2) : Normal a z := by
  let F : (Fin j → k) →ₗ[k] (Fin d → k) :=
    LinearMap.pi fun i => if i.val < a then (LinearMap.proj i).comp M
      else (LinearMap.proj i).comp S
  have fe (x i) : F x i = if i.val < a then M x i else S x i := by
    simp only [F,LinearMap.pi_apply]
    split <;> rfl
  have fp (i : Fin d) (hi : i.val < a) : ∃ w, F w = Pi.single i 1 ∧
      ∀ l : Fin d, i.val ≤ l.val → S w l = 0 := by
    obtain ⟨w,hw,hw'⟩ := hp i hi
    refine ⟨w,?_,hw'⟩
    ext l
    rw [fe,hw]
    split
    · rfl
    next h =>
      have he : l ≠ i := by intro e; subst l; contradiction
      rw [hw' l (by omega),Pi.single_eq_of_ne he]
  have hf : Function.Surjective F := by
    rw [← LinearMap.range_eq_top,eq_top_iff]
    intro y _
    obtain ⟨x,hx⟩ := hs y
    have h : y - F x ∈ LinearMap.range F := by
      have he (w : Fin d → k) : w = ∑ i, w i • Pi.single i (1 : k) := by
        ext l
        simp [Finset.sum_apply, Pi.single_apply]
      rw [he (y - F x)]
      apply Submodule.sum_mem
      intro i _
      by_cases hi : i.val < a
      · obtain ⟨w,hw,_⟩ := fp i hi
        exact Submodule.smul_mem _ _ (show Pi.single i (1 : k) ∈ LinearMap.range F from ⟨w,hw⟩)
      · simp [fe,hi,hx]
    simpa using (LinearMap.range F).add_mem h (LinearMap.mem_range_self F x)
  obtain ⟨e,he⟩ := splitLin F hd hf
  obtain ⟨w,hw,hw'⟩ := undo F S ha fp
  refine normalFibers z hd (e.toEquiv.trans w.symm) v.toEquiv
    ((changeLinear e).trans hw.symm) (changeLinear v) ?_
  intro x i
  change v (z (w.symm (e x))) i = _
  have h := hw' (w.symm (e x)) i
  rw [w.apply_symm_apply,he,fe] at h
  rw [hz,h]
  by_cases hi : i.val < a
  · simp [hi]
  · simp [hi,ht (w.symm (e x)) i (by omega)]

theorem squareChart (ha : a ≤ d) (ha' : 0 < a) (hd : j = d)
    (M S : (Fin j → k) →ₗ[k] (Fin d → k)) (hs : Function.Surjective S)
    (ht : ∀ x i, a ≤ i.val → M x i = 0)
    (hp : ∀ i : Fin d, ∀ h : i.val + 1 < a, ∃ x, S x = Pi.single i 1 ∧
      M x = Pi.single (⟨i.val+1,by omega⟩ : Fin d) 1)
    (hn : ∃ x, S x = Pi.single ⟨a-1,by omega⟩ 1 ∧ M x ⟨0,by omega⟩ ≠ 0)
    (z : (Fin j → k) → Fin d → k) (v : (Fin d → k) ≃ₗ[k] (Fin d → k))
    (hz : ∀ x i, v (z x) i = M x i + S x i ^ 2) : Counted a z := by
  have hi : Function.Injective S :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hd])).mpr hs
  let e := LinearEquiv.ofBijective S ⟨hi,hs⟩
  let A := M.comp e.symm.toLinearMap
  have shiftA (i : Fin d) (h : i.val + 1 < a) :
      A (Pi.single i 1) = Pi.single (⟨i.val+1,by omega⟩ : Fin d) 1 := by
    obtain ⟨x,hx,hx'⟩ := hp i h
    rw [← hx]
    change M (e.symm (e x)) = _
    rw [e.symm_apply_apply,hx']
  have hn' : A (Pi.single ⟨a-1,by omega⟩ 1) ⟨0,by omega⟩ ≠ 0 := by
    obtain ⟨x,hx,hx'⟩ := hn
    rw [← hx]
    change M (e.symm (e x)) _ ≠ 0
    rw [e.symm_apply_apply]
    exact hx'
  intro y
  obtain ⟨hf,hc⟩ := countSystem ha' ha A shiftA (fun x => ht _) hn' (v y)
  let Z := {x : Fin d → k | ∀ i, x i ^ 2 + A x i = v y i}
  have hZ : {x | z x = y} = e.symm '' Z := by
    ext x
    obtain ⟨w,rfl⟩ := e.symm.surjective x
    rw [show e.symm w ∈ e.symm '' Z ↔ w ∈ Z from
      ⟨by rintro ⟨y,hy,he⟩; exact e.symm.injective he ▸ hy,fun hw => ⟨_,hw,rfl⟩⟩]
    change z (e.symm w) = y ↔ ∀ i, w i ^ 2 + M (e.symm w) i = v y i
    rw [← v.injective.eq_iff, funext_iff]
    have eq : S (e.symm w) = w := e.apply_symm_apply w
    simp only [hz,eq,add_comm]
  rw [hZ,Set.ncard_image_of_injective _ e.symm.injective]
  exact ⟨hf.image _,hc⟩

variable [FiniteDimensional k Y]

set_option maxHeartbeats 1200000 in
theorem useChain (B : Basis (Fin d) k Y) (C D : Fin j → Y) (p : Fin d ↪ Fin j)
    (hB : ∀ i, B i = D (p i)) (b : Fin j → k) (hb : ∀ i, b i ≠ 0)
    (q : Y ≃ₗ[k] (Fin d → k)) (ha : a ≤ d) (ha' : 0 < a)
    (W : Submodule k Y) (hw : finrank k W ≤ a) (hC : ∀ i, C i ∈ W)
    (v : Y) (hv : v ∈ W)
    (pivot : d < j → ∃ x, quad D b x = 0 ∧ Fintype.linearCombination k C x = v)
    (z : (Fin j → k) → Fin d → k)
    (hz : ∀ x, z x = q (∑ i, (x i • C i + (b i * (x i)^2) • D i))) :
    let s := fun i => rt k (b (p i))⁻¹
    let T := shift B (C ∘ p) s
    LinearIndependent k (chain B (C ∘ p) a s v) →
    LinearIndependent k (chain B (C ∘ p) a s (T v)) →
    (d < j → Normal a z) ∧ (j = d → Counted a z) := by
  intro s T hE hE'
  let L := Fintype.linearCombination k C
  let E := basisOfLinearIndependentOfCardEqFinrank' _ hE (finrank_eq_card_basis B).symm
  have early (i : Fin d) (h : i.val < a) : E i = T^[i.val] v := by
    simp [E,chain,h,T]
  have late (i : Fin d) (h : a ≤ i.val) : E i = B i := by
    simp [E,chain,not_lt.mpr h]
  have hspan (i : Fin d) (hi : i.val < a) : E i ∈ W := by
    rw [early i hi]
    cases i.val with
    | zero => exact hv
    | succ n =>
      rw [Function.iterate_succ_apply']
      exact Submodule.sum_mem _ fun l _ => W.smul_mem _ (hC _)
  let S := rootCoord E.equivFun D b
  let M := E.equivFun.toLinearMap.comp L
  let V := q.symm.trans E.equivFun
  have trans (x i) : V (z x) i = M x i + S x i ^ 2 := by
    rw [hz,Finset.sum_add_distrib]
    change E.equivFun (q.symm (q (L x + quad D b x))) i = E.equivFun (L x) i + _
    rw [LinearEquiv.symm_apply_apply,map_add,Pi.add_apply]
    exact congrArg (_ + ·) (rootCoord_sq E.equivFun D b x i).symm
  have ht (x i) (hi : a ≤ i.val) : M x i = 0 := by
    apply tailZero E W hw ha hspan _ _ i hi
    rw [show L x = ∑ i, x i • C i from Fintype.linearCombination_apply _ _ _]
    exact Submodule.sum_mem _ fun l _ => W.smul_mem _ (hC _)
  have sec : ∀ y, ∃ x, quad D b x = y ∧ L x = T y := sectionExists B C D p hB b hb
  have hs : Function.Surjective S := by
    intro y
    obtain ⟨x,hx,_⟩ := sec (E.equivFun.symm (fun i => y i ^ 2))
    refine ⟨x,funext fun i => ?_⟩
    change rt k (E.equivFun (quad D b x) i) = _
    rw [hx,LinearEquiv.apply_symm_apply,rt_sq]
  have se (i : Fin d) : E.equivFun (E i) = Pi.single i 1 := by
    ext l
    simp [Basis.equivFun_self,Pi.single_apply,eq_comm]
  have sx (i : Fin d) : ∃ x, S x = Pi.single i 1 ∧ M x = E.equivFun (T (E i)) := by
    obtain ⟨x,hx,hx'⟩ := sec (E i)
    refine ⟨x, ?_, congrArg E.equivFun hx'⟩
    ext l
    change rt k (E.equivFun (quad D b x) l) = _
    rw [hx,se]
    simp [Pi.single_apply,apply_ite]
  have hp (i : Fin d) (h : i.val + 1 < a) : ∃ x, S x = Pi.single i 1 ∧
      M x = Pi.single (⟨i.val+1,by omega⟩ : Fin d) 1 := by
    obtain ⟨x,hx,hx'⟩ := sx i
    refine ⟨x,hx,?_⟩
    rw [hx',← se,early i (by omega),early _ h,Function.iterate_succ_apply']
  constructor
  · intro hd
    apply normalChart ha hd.le M S hs ht _ z V trans
    intro i hi
    by_cases h : i.val = 0
    · obtain ⟨x,hx,hx'⟩ := pivot hd
      refine ⟨x,?_,fun l _ => ?_⟩
      · change E.equivFun (L x) = _
        rw [hx',← se,early i hi,h]; rfl
      · change rt k (E.equivFun (quad D b x) l) = _
        simp [hx]
    · let l : Fin d := ⟨i.val-1,by omega⟩
      have e : l.val+1 = i.val := by simp [l]; omega
      obtain ⟨x,hx,hx'⟩ := hp l (by omega)
      refine ⟨x,hx'.trans (by rw [show (⟨l.val+1,by omega⟩ : Fin d) = i from Fin.ext e]),?_⟩
      intro m hm
      rw [hx,Pi.single_eq_of_ne (show m ≠ l by intro eq; subst m; omega)]
  · intro hd
    apply squareChart ha ha' hd M S hs ht hp _ z V trans
    let i : Fin d := ⟨a-1,by omega⟩
    let o : Fin d := ⟨0,by omega⟩
    obtain ⟨x,hx,hx'⟩ := sx i
    refine ⟨x,hx,?_⟩
    rw [hx']
    intro h
    let E' := basisOfLinearIndependentOfCardEqFinrank' _ hE' (finrank_eq_card_basis B).symm
    have vanish (l : Fin d) : E.equivFun (E' l) o = 0 := by
      rw [show E' l = chain B (C ∘ p) a s (T v) l by simp [E']]
      by_cases he : l.val < a
      · rw [chain,ite_eq_left he,← Function.iterate_succ_apply,Function.iterate_succ_apply']
        change E.equivFun (T (T^[l.val] v)) o = 0
        by_cases hh : l.val + 1 < a
        · let m : Fin d := ⟨l.val+1,by omega⟩
          have eq : T (T^[l.val] v) = E m := by
            rw [early m hh]; exact (Function.iterate_succ_apply' ..).symm
          rw [eq,se,Pi.single_eq_of_ne (show o ≠ m by simp [o,m,Fin.ext_iff])]
        · have eq : l = i := Fin.ext (by dsimp [i]; omega)
          rw [← early l he,eq]
          exact h
      · rw [chain,ite_eq_right he,← late l (by omega),se,Pi.single_eq_of_ne]
        intro e
        subst l
        exact he ha'
    have he : E.equivFun (E o) o = 0 := by
      rw [← E'.sum_equivFun (E o), map_sum,Finset.sum_apply]
      exact Finset.sum_eq_zero fun l _ => by rw [map_smul,Pi.smul_apply,vanish,smul_zero]
    simpa [se] using he

end Charts

section Global
variable {j d a : ℕ} [FiniteDimensional k Y]

def form (C D : Fin j → Y) (b : Fin j → k) (q : Y ≃ₗ[k] (Fin d → k)) (x : Fin j → k) :=
  q (∑ i, (x i • C i + (b i * (x i)^2) • D i))

def Result (C D : Fin j → Y) (a d : ℕ) (b : Fin j → k) :=
  ∀ q : Y ≃ₗ[k] (Fin d → k), (d < j → Normal a (form C D b q)) ∧
    (j = d → Counted a (form C D b q))

def Full (C D : Fin j → Y) (k : Type) [Field k] [Module k Y] (a d : ℕ) :=
  ∀ (f : Fin d ↪ Fin j) (S : Finset (Fin d)), S.card ≤ a →
    LinearIndependent k (fun i => if i ∈ S then C (f i) else D (f i))

omit [IsAlgClosed k] [CharP k 2] [FiniteDimensional k Y] in
theorem prefLI (C D : Fin j → Y) (hf : Full C D k a d)
    (p : Fin d ↪ Fin j) (h : ℕ) (ha : h ≤ a) : LinearIndependent k
      (fun i : Fin d => if i.val < h then C (p i) else D (p i)) := by
  let S := Finset.univ.filter fun i : Fin d => i.val < h
  have hc : S.card ≤ h := by
    let f : S → Fin h := fun i => ⟨i.val.val,(Finset.mem_filter.mp i.property).2⟩
    have hinj : Function.Injective f := fun _ _ he => Subtype.ext (Fin.ext (congrArg (@Fin.val h) he))
    simpa using Fintype.card_le_of_injective f hinj
  simpa [S] using hf p S (hc.trans ha)

omit [IsAlgClosed k] [CharP k 2] [FiniteDimensional k Y] in
theorem mixedLI (C D : Fin j → Y) (hf : Full C D k a d) (ha : a ≤ d)
    (p : Fin d ↪ Fin j) (h : ℕ) (hh : h < a)
    (e : Fin j) (he : ∀ i, p i = e → i.val = h) :
    LinearIndependent k (fun i : Fin d => if i.val < h then C (p i)
      else if i.val = h then C e else D (p i)) := by
  let f : Fin d ↪ Fin j := {
    toFun i := if i.val = h then e else p i
    inj' := by
      intro i l
      dsimp only
      split <;> split
      · intro; apply Fin.ext; omega
      · intro h'; have := he l h'.symm; contradiction
      · intro h'; have := he i h'; contradiction
      · intro he'; exact p.injective he'
  }
  have eq : (fun i : Fin d => if i.val < h+1 then C (f i) else D (f i)) =
      fun i : Fin d => if i.val < h then C (p i)
      else if i.val = h then C e else D (p i) := by
    funext i
    change (if i.val < h+1 then C (if i.val = h then e else p i) else
      D (if i.val = h then e else p i)) = _
    split_ifs <;> first | rfl | omega
  rw [← eq]
  exact prefLI C D hf f _ hh

theorem genericResult [Finite J] (C D : Fin j → Y) (P : Fin j ↪ J) (hd : d ≤ j)
    (ha : a ≤ d) (ha' : 0 < a) (hr : finrank k Y = d)
    (W : Submodule k Y) (hw : finrank k W ≤ a) (hC : ∀ i, C i ∈ W)
    (hf : Full C D k a d) :
    Generic (fun b : J → k => (∀ i, b i ≠ 0) → Result C D a d (b ∘ P)) := by
  classical
  let p := Fin.castLEEmb hd
  let R := p.trans P
  have hD : LinearIndependent k (D ∘ p) := by simpa [Function.comp_def] using prefLI C D hf p 0 (Nat.zero_le _)
  let B := basisOfLinearIndependentOfCardEqFinrank' _ hD (by simp [hr])
  have hB (i) : B i = D (p i) := by simp [B]
  have hi : LinearIndependent k (initialCols B (C ∘ p) a) := by
    unfold initialCols
    simpa only [hB,Function.comp_apply] using prefLI C D hf p a le_rfl
  let T := fun (t : J → k) => shift B (C ∘ p) (t ∘ R)
  have finish (v u : Y) (V : (J → k) → Y) (hv : VecReg V)
      (hl : ∀ s : Fin d → k, ∃ t : J → k, t ∘ R = s ∧ V t = v + shift B (C ∘ p) s u)
      (hm : ∀ h < a, LinearIndependent k (mix B (C ∘ p) h v)) (hW : ∀ t, V t ∈ W)
      (hp : d < j → ∀ b : J → k, (∀ i, b i ≠ 0) →
        ∃ x, quad D (b ∘ P) x = 0 ∧ Fintype.linearCombination k C x = V (fun i => rt k (b i)⁻¹)) :
      Generic (fun b : J → k => (∀ i, b i ≠ 0) → Result C D a d (b ∘ P)) := by
    apply (genericChain B (C ∘ p) R ha v u V hv hl hm hi).mono
    intro b hb h q
    exact useChain B C D p hB (b ∘ P) (fun i => h _) q ha ha' W hw hC _ (hW _)
      (fun e => hp e b h) _ (fun x => rfl) (hb h).1 (hb h).2
  by_cases hj : d < j
  · let e : Fin j := ⟨d,hj⟩
    have ne (i : Fin d) : p i ≠ e := fun he => (Nat.ne_of_lt i.isLt) (congrArg Fin.val he)
    let V := fun t : J → k => t (P e) • C e + T t (D e)
    apply finish (C e) (D e) V
    · apply VecReg.plus
      · intro l
        simp only [map_smul,smul_eq_mul]
        exact (regVar _).mul (regConst _)
      · exact vecShift B (C ∘ p) (s := fun t => t ∘ R) (fun i => regVar _) (vecConst _)
    · intro s
      let t := Function.extend R s (fun _ => 1)
      have he : t (P e) = 1 := Function.extend_apply' _ _ _ (by
        rintro ⟨i,hi⟩
        exact ne i (P.injective hi))
      have ht : t ∘ R = s := funext fun i => R.injective.extend_apply s (fun _ => 1) i
      exact ⟨t,ht,by simp only [V,T,he,ht,one_smul]⟩
    · intro h hh
      unfold mix
      simp only [hB,Function.comp_apply]
      exact mixedLI C D hf ha p h hh e (fun i eq => (ne i eq).elim)
    · intro t
      exact W.add_mem (W.smul_mem _ (hC _)) (Submodule.sum_mem _ fun i _ => W.smul_mem _ (hC _))
    · intro _ b hb
      let t := fun i => rt k (b i)⁻¹
      let x : Fin j → k := t (P e) • Pi.single e 1
      obtain ⟨y,hy,hy'⟩ := sectionExists B C D p hB (b ∘ P) (fun i => hb _) (D e)
      have hx : quad D (b ∘ P) x = D e := by
        rw [quad,Finset.sum_eq_single e]
        · simp [x,t,mul_inv_cancel₀ (hb _)]
        · intro l _ h
          simp [x,Pi.single_eq_of_ne h]
        · simp
      refine ⟨x+y,?_,?_⟩
      · rw [quad_add,hx,hy,← two_smul k,show (2:k) = 0 by exact_mod_cast CharP.cast_eq_zero k 2,
          zero_smul]
      · rw [map_add,hy']
        simp only [x,map_smul,Fintype.linearCombination_apply_single,one_smul]
        rfl
  · have hm (h : Fin a) :
        LinearIndependent k (mix B (C ∘ p) h.val ((C ∘ p) (Fin.castLE ha h))) := by
      unfold mix
      simp only [hB,Function.comp_apply]
      exact mixedLI C D hf ha p _ h.isLt _ (fun i hi => congrArg Fin.val (p.injective hi))
    obtain ⟨v,hv,hm'⟩ := startVector B (C ∘ p) ha hm
    have hv' : v ∈ W := Submodule.span_le.mpr
      (Set.range_subset_iff.mpr (fun i => hC (p i))) hv
    refine finish v 0 (fun _ => v) (vecConst _) ?_ hm' (fun _ => hv') (fun h => (hj h).elim)
    intro s
    exact ⟨Function.extend R s 0, funext fun i => R.injective.extend_apply s 0 i, by simp [shift]⟩

theorem emptyResult (C D : Fin j → Y) (b : Fin j → k) : Result C D 0 0 b := by
  intro q
  constructor
  · intro _
    exact normalFibers _ (Nat.zero_le _) (Equiv.refl _) (Equiv.refl _)
      (changeLinear (LinearEquiv.refl k _)) (changeLinear (LinearEquiv.refl k _))
      (fun _ i => Fin.elim0 i)
  · intro h y
    subst j
    have e : {x | form C D b q x = y} = Set.univ :=
      Set.eq_univ_of_forall (fun _ => Subsingleton.elim _ _)
    rw [e]
    exact ⟨Set.finite_univ, by simp⟩

end Global

section Assemble

variable [Finite J] [FiniteDimensional k X] {N m : ℕ} {B H : J → X →ₗ[k] k}

def restrictFamily (I : Finset J) (F : J → X →ₗ[k] k) (B : J → X →ₗ[k] k) :=
  fun i => (F i).comp (cut B I).subtype

theorem General.prepare (h : General B H N m) (hN : finrank k X = N)
    (hm : 0 < m) (W : X →ₗ[k] (Fin m → k)) (F : J → (Fin m → k) →ₗ[k] k)
    (hF : ∀ i, H i = (F i).comp W)
    (I : Finset J) (j : ℕ) (p : Fin j ↪ J) (hp : ∀ i, p i ∉ I) :
    Generic (fun b : J → k => (∀ i, b i ≠ 0) →
      let d := N - I.card
      let a := min m d
      let C := restrictFamily I H B ∘ p
      let D := restrictFamily I B B ∘ p
      d ≤ j → Result C D a d (b ∘ p) ∧ (j = d → LinearIndependent k D)) := by
  classical
  let d := N - I.card
  let a := min m d
  let C := restrictFamily I H B ∘ p
  let D := restrictFamily I B B ∘ p
  have hr := h.rank hN I
  change Generic (fun b : J → k => (∀ i, b i ≠ 0) →
    d ≤ j → Result C D a d (b ∘ p) ∧ (j = d → LinearIndependent k D))
  by_cases hj : d ≤ j
  · by_cases hd : d = 0
    · refine ⟨1,one_ne_zero,fun b _ _ _ => ?_⟩
      rw [show a = 0 by simp [a,hd],hd]
      refine ⟨emptyResult C D _,?_⟩
      intro e
      apply Fintype.linearIndependent_iff.mpr
      intro c _ i
      exact Fin.elim0 (Fin.cast e i)
    have hi : I.card + d ≤ N := by
      exact Nat.add_sub_of_le (Nat.le_of_not_gt (fun e => hd (Nat.sub_eq_zero_of_le e.le))) |>.le
    have hf : Full C D k a d := by
      intro f S hs
      apply h.indep I (restrictFamily I H B) (restrictFamily I B B)
        (fun _ _ => ⟨rfl,rfl⟩) (f.trans p) (fun i => hp _) S
        (hs.trans (min_le_left _ _))
      simpa only [Fintype.card_fin] using hi
    let M := (W.comp (cut B I).subtype).dualMap
    have hw : finrank k (LinearMap.range M) ≤ a := by
      refine le_min ?_ ((Submodule.finrank_le _).trans hr.le)
      apply M.finrank_range_le.trans
      rw [Subspace.dual_finrank_eq,finrank_pi,Fintype.card_fin]
    have hc (i) : C i ∈ LinearMap.range M := by
      refine ⟨F (p i),?_⟩
      change (F (p i)).comp (W.comp (cut B I).subtype) =
        (H (p i)).comp (cut B I).subtype
      rw [hF]
      rfl
    have ha : 0 < a := lt_min hm (Nat.pos_of_ne_zero hd)
    apply (genericResult C D p hj (min_le_right _ _) ha hr _ hw hc hf).mono
    intro b hb e _
    refine ⟨hb e,?_⟩
    intro eq
    have hl := prefLI C D hf (Fin.castLEEmb hj) 0 (Nat.zero_le _)
    subst j
    simpa using hl
  · exact ⟨1,one_ne_zero,fun _ _ _ e => (hj e).elim⟩

end Assemble

end

open Module

set_option maxHeartbeats 1600000 in
theorem assemble {k X : Type} [Field k] [IsAlgClosed k] [CharP k 2]
    [AddCommGroup X] [Module k X] [FiniteDimensional k X] (n r : ℕ) (hn : 0 < n)
    (hv : finrank k X = 24*n) (B : Fin r → X →ₗ[k] k)
    (W : X →ₗ[k] (Fin (9*n) → k)) (H : Fin r → (Fin (9*n) → k) →ₗ[k] k)
    (h : General B (fun i => (H i).comp W) (24*n) (9*n)) :
    ∃ A : MvPolynomial (Fin r) k, A ≠ 0 ∧
    ∀ b : Fin r → k, (∀ i, b i ≠ 0) → MvPolynomial.eval b A ≠ 0 →
      ∀ I : Finset (Fin r),
        let d := 24*n - I.card
        let a := min (9*n) d
        let j := r-I.card
        let U := cut B I
        let Q := ↥U →ₗ[k] k
        finrank k Q = d ∧
        ∀ (p : Fin j ≃ {i : Fin r // i ∉ I}) (q : Q ≃ₗ[k] (Fin d → k))
          (C D : Fin r → Q),
          (∀ i (w : ↥U), C i w = H i (W w.val) ∧ D i w = B i w.val) →
          let z := form (fun i => C (p i).val) (fun i => D (p i).val) (fun i => b (p i).val) q
          (24*n < r → Normal a z) ∧
          (r = 24*n → Counted a z ∧
            ∃ (A : Matrix (Fin j) (Fin j) k) (R : Matrix (Fin j) (Fin d) k),
              ∀ x i, (x i) ^ 2 = A.mulVec x i + R.mulVec (z x) i) := by
  classical
  let F := fun i => (H i).comp W
  let P := fun (I : Finset (Fin r)) (p : Fin (r-I.card) ≃ {i : Fin r // i ∉ I}) =>
    p.toEmbedding.trans (Function.Embedding.subtype (fun i => i ∉ I))
  let Good := fun (b : Fin r → k) (I : Finset (Fin r)) =>
    ∀ p : Fin (r-I.card) ≃ {i : Fin r // i ∉ I}, (∀ i, b i ≠ 0) →
      let d := 24*n - I.card
      let C := restrictFamily I F B ∘ P I p
      let D := restrictFamily I B B ∘ P I p
      d ≤ r-I.card → Result C D (min (9*n) d) d (b ∘ P I p) ∧
        (r-I.card = d → LinearIndependent k D)
  have good : Generic (fun b => ∀ I, Good b I) := by
    refine genericAll (F := Good) ?_
    intro I
    unfold Good
    apply genericAll
    intro p
    exact h.prepare hv (Nat.mul_pos (by decide) hn) W H (fun _ => rfl) I _ (P I p) (fun i => (p i).property)
  obtain ⟨A,hA,he⟩ := good
  refine ⟨A,hA,?_⟩
  intro b hb hAb I d a j U Q
  refine ⟨h.rank hv I,?_⟩
  intro p q C D hcd
  have ec : C = restrictFamily I F B :=
    funext fun i => LinearMap.ext fun w => (hcd i w).1
  have ed : D = restrictFamily I B B :=
    funext fun i => LinearMap.ext fun w => (hcd i w).2
  subst C D
  intro z
  have hgood := he b hAb I p hb
  constructor
  · intro hr
    by_cases hi : 24*n ≤ I.card
    · have hd : d = 0 := Nat.sub_eq_zero_of_le hi
      have ha : a = 0 := by simp [a,hd]
      change Normal a z
      rw [ha]
      exact normalFibers z (hd.le.trans (Nat.zero_le j)) (Equiv.refl _) (Equiv.refl _)
        (changeLinear (LinearEquiv.refl k _)) (changeLinear (LinearEquiv.refl k _))
        (fun _ i => Fin.elim0 (Fin.cast hd i))
    · have hl : d < j := Nat.sub_lt_sub_right (lt_of_not_ge hi).le hr
      exact ((hgood hl.le).1 q).1 hl
  · intro hr
    have eq : j = d := congrArg (fun m => m - I.card) hr
    obtain ⟨hh,hl⟩ := hgood eq.ge
    exact ⟨(hh q).2 eq, recovery q _ _ (b ∘ P I p) (fun i => hb _) (hl eq) eq z (fun _ => rfl)⟩

set_option maxHeartbeats 1600000 in
theorem inseparable_principal_part_affine_threshold_core
    (k : Type) [Field k] [IsAlgClosed k] [CharP k 2] (n r : ℕ) (hn : 0 < n) :
    ∀ (L : (Fin r) → (Fin (15 * n) → k) →ₗ[k] k) (H : (Fin r) → (Fin (9 * n) → k) →ₗ[k] k)
      (η : (Fin r) → k),
      ∀ B : (Fin r) → ((Fin (15 * n) → k) × (Fin (9 * n) → k)) →ₗ[k] k,
      (∀ i x, B i x = L i x.1 + η i * H i x.2) →
      (∀ I S : Finset (Fin r), Disjoint I S → I.card + S.card ≤ 24 * n → S.card ≤ 9 * n →
        ∀ y : (Fin r) → k, ∃ x : ((Fin (15 * n) → k) × (Fin (9 * n) → k)),
          (∀ i ∈ I, B i x = y i) ∧ (∀ i ∈ S, H i x.2 = y i)) →
      ∃ P : MvPolynomial (Fin r) k, P ≠ 0 ∧
      ∀ b : (Fin r) → k, (∀ i, b i ≠ 0) → MvPolynomial.eval b P ≠ 0 →
        ∀ I : Finset (Fin r),
          let d := 24 * n - I.card
          let a := min (9 * n) d
          let j := r - I.card
          let U := ⨅ i ∈ I, LinearMap.ker (B i)
          let Q := ↥U →ₗ[k] k
          Module.finrank k Q = d ∧
          ∀ (p : Fin j ≃ {i : (Fin r) // i ∉ I}) (q : Q ≃ₗ[k] (Fin d → k))
            (C D : (Fin r) → Q),
            (∀ i (w : ↥U), C i w = H i w.val.2 ∧ D i w = B i w.val) →
            let z := fun x : Fin j → k =>
              q (∑ i : Fin j,
                (x i • C (p i).val + (b (p i).val * (x i) ^ 2) • D (p i).val))
            (24 * n < r →
              Function.Surjective z ∧
              (∃ (u : (Fin j → k) ≃ (Fin j → k)) (v : (Fin d → k) ≃ (Fin d → k))
                (s : Fin d ↪ Fin j), Change u ∧ Change v ∧
                ∀ x i, v (z (u x)) i =
                  if i.val < a then x (s i) else (x (s i)) ^ 2) ∧
              (∀ y, ∃ (f : (Fin (j - d) → k) → Fin j → k)
                (g : (Fin j → k) → Fin (j - d) → k),
                Poly f ∧ Poly g ∧ (∀ x, z (f x) = y ∧ g (f x) = x) ∧
                (∀ x, z x = y → f (g x) = x))) ∧
            (r = 24 * n →
              (∀ y, ({x | z x = y} : Set (Fin j → k)).Finite ∧ ({x | z x = y} : Set (Fin j → k)).ncard = 2 ^ a) ∧
              ∃ (A : Matrix (Fin j) (Fin j) k) (R : Matrix (Fin j) (Fin d) k),
                ∀ x i, (x i) ^ 2 = A.mulVec x i + R.mulVec (z x) i) := by
  have hv : finrank k ((Fin (15*n) → k) × (Fin (9*n) → k)) = 24*n := by
    simp only [Module.finrank_prod,finrank_pi,Fintype.card_fin]
    rw [← Nat.add_mul]
  exact fun _ H _ B _ hg => assemble n r hn hv B (LinearMap.snd k _ _) H hg

end InsepSub

theorem Conjectures.LanglandsBridges.InseparablePrincipalPartAffineThreshold : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2] (n r : ℕ), 0 < n →
      let J := Fin r
      let V := (Fin (15*n) → k) × (Fin (9*n) → k)
      let poly := fun {s t : ℕ} (f : (Fin s → k) → Fin t → k) =>
        ∀ i : Fin t, ∃ p : MvPolynomial (Fin s) k, ∀ x, f x i = MvPolynomial.eval x p
      let change := fun {s : ℕ} (u : (Fin s → k) ≃ (Fin s → k)) =>
        (∀ x y, u (x+y) = u x + u y) ∧ poly u ∧ poly u.symm
      ∀ (L : J → (Fin (15*n) → k) →ₗ[k] k) (H : J → (Fin (9*n) → k) →ₗ[k] k)
        (η : J → k),
        ∀ B : J → V →ₗ[k] k,
        (∀ i x, B i x = L i x.1 + η i * H i x.2) →
        (∀ I S : Finset J, Disjoint I S → I.card + S.card ≤ 24*n → S.card ≤ 9*n →
          ∀ y : J → k, ∃ x : V,
            (∀ i ∈ I, B i x = y i) ∧ (∀ i ∈ S, H i x.2 = y i)) →
        ∃ P : MvPolynomial J k, P ≠ 0 ∧
        ∀ b : J → k, (∀ i, b i ≠ 0) → MvPolynomial.eval b P ≠ 0 →
          ∀ I : Finset J,
            let d := 24*n-I.card
            let a := min (9*n) d
            let j := r-I.card
            let U := ⨅ i ∈ I, LinearMap.ker (B i)
            let Q := ↥U →ₗ[k] k
            Module.finrank k Q = d ∧
            ∀ (p : Fin j ≃ {i : J // i ∉ I}) (q : Q ≃ₗ[k] (Fin d → k))
              (C D : J → Q),
              (∀ i (w : ↥U), C i w = H i w.val.2 ∧ D i w = B i w.val) →
              let z := fun x : Fin j → k =>
                q (∑ i : Fin j,
                  (x i • C (p i).val + (b (p i).val * (x i)^2) • D (p i).val))
              (24*n < r →
                Function.Surjective z ∧
                (∃ (u : (Fin j → k) ≃ (Fin j → k)) (v : (Fin d → k) ≃ (Fin d → k))
                  (s : Fin d ↪ Fin j), change u ∧ change v ∧
                  ∀ x i, v (z (u x)) i =
                    if i.val < a then x (s i) else (x (s i))^2) ∧
                (∀ y, ∃ (f : (Fin (j-d) → k) → Fin j → k)
                  (g : (Fin j → k) → Fin (j-d) → k),
                  poly f ∧ poly g ∧ (∀ x, z (f x) = y ∧ g (f x) = x) ∧
                  (∀ x, z x = y → f (g x) = x))) ∧
              (r = 24*n →
                (∀ y, ({x | z x = y} : Set (Fin j → k)).Finite ∧ ({x | z x = y} : Set (Fin j → k)).ncard = 2^a) ∧
                ∃ (A : Matrix (Fin j) (Fin j) k) (R : Matrix (Fin j) (Fin d) k),
                  ∀ x i, (x i)^2 = A.mulVec x i + R.mulVec (z x) i)) := by
  classical
  intro k _ _ _ n r hn J V poly change L H η B hB hgen
  exact InsepSub.inseparable_principal_part_affine_threshold_core k n r hn L H η B hB hgen
