import Mathlib

namespace DiagMultContr

theorem list_prod_update {I A : Type} [DecidableEq I] [Monoid A] (Y : I → A) (j : I) (x : A)
    (s t : List I) (hs : j ∉ s) (ht : j ∉ t) :
    ((s ++ j :: t).map (Function.update Y j x)).prod = (s.map Y).prod * x * (t.map Y).prod := by
  have h1 : s.map (Function.update Y j x) = s.map Y := by
    apply List.map_congr_left
    intro y hy
    have hne : y ≠ j := fun h => hs (h ▸ hy)
    rw [Function.update_apply, if_neg hne]
  have h2 : t.map (Function.update Y j x) = t.map Y := by
    apply List.map_congr_left
    intro y hy
    have hne : y ≠ j := fun h => ht (h ▸ hy)
    rw [Function.update_apply, if_neg hne]
  rw [List.map_append, List.map_cons, List.prod_append, List.prod_cons, h1, h2,
    Function.update_apply, if_pos rfl, mul_assoc]

theorem list_prod_update_not_mem {I A : Type} [DecidableEq I] [Monoid A] (Y : I → A) (j : I)
    (x : A) (l : List I) (hl : j ∉ l) :
    (l.map (Function.update Y j x)).prod = (l.map Y).prod := by
  congr 1
  apply List.map_congr_left
  intro y hy
  have hne : y ≠ j := fun h => hl (h ▸ hy)
  rw [Function.update_apply, if_neg hne]

theorem list_prod_single {I A : Type} [DecidableEq I] [Monoid A] (l : List I) (hl : l.Nodup)
    (j : I) (hj : j ∈ l) (x : A) :
    (l.map (Function.update (fun _ => (1 : A)) j x)).prod = x := by
  obtain ⟨s, t, hst⟩ := List.append_of_mem hj
  subst hst
  rw [List.nodup_middle, List.nodup_cons] at hl
  rw [list_prod_update _ j x s t (fun h => hl.1 (List.mem_append_left _ h))
    (fun h => hl.1 (List.mem_append_right _ h))]
  simp

theorem word_factor {N n κ : ℕ} {K : Type} [Field K] [DecidableEq (Fin N)]
    (blk : Fin N → Fin κ) (Y : Fin N → Matrix (Fin n) (Fin n) K) (j : Fin N) :
    ∃ P S : Matrix (Fin n) (Fin n) K, ∃ C : K, ∀ w : Matrix (Fin n) (Fin n) K,
      (∏ r : Fin κ, Matrix.trace
        ((((List.finRange N).filter fun i => blk i == r).map (Function.update Y j w)).prod))
        = Matrix.trace (P * w * S) * C := by
  have hj : j ∈ (List.finRange N).filter (fun i => blk i == blk j) := by
    rw [List.mem_filter]
    exact ⟨List.mem_finRange j, beq_self_eq_true _⟩
  obtain ⟨s, t, hst⟩ := List.append_of_mem hj
  have hnd : ((List.finRange N).filter fun i => blk i == blk j).Nodup :=
    (List.nodup_finRange N).filter _
  rw [hst, List.nodup_middle, List.nodup_cons] at hnd
  have hjs : j ∉ s := fun h => hnd.1 (List.mem_append_left _ h)
  have hjt : j ∉ t := fun h => hnd.1 (List.mem_append_right _ h)
  refine ⟨(s.map Y).prod, (t.map Y).prod,
    ∏ r ∈ (Finset.univ : Finset (Fin κ)).erase (blk j), Matrix.trace
      ((((List.finRange N).filter fun i => blk i == r).map Y).prod), ?_⟩
  intro w
  rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin κ)) _ (Finset.mem_univ (blk j))]
  beta_reduce
  rw [hst, list_prod_update Y j w s t hjs hjt]
  congr 1
  apply Finset.prod_congr rfl
  intro r hr
  rw [list_prod_update_not_mem]
  intro hmem
  rw [List.mem_filter] at hmem
  have hjr : blk j = r := by simpa using hmem.2
  exact (Finset.ne_of_mem_erase hr) hjr.symm

noncomputable def wordTrace {N n κ : ℕ} {K : Type} [Field K] (blk : Fin N → Fin κ) :
    MultilinearMap (RingHom.id K) (fun _ : Fin N => Matrix (Fin n) (Fin n) K) K where
  toFun Y := ∏ r : Fin κ, Matrix.trace
    ((((List.finRange N).filter fun i => blk i == r).map Y).prod)
  map_update_add' := by
    intro inst Y j x y
    obtain ⟨P, S, C, h⟩ := word_factor blk Y j
    simp only [h, mul_add, add_mul, Matrix.trace_add]
  map_update_smul' := by
    intro inst Y j e x
    obtain ⟨P, S, C, h⟩ := word_factor blk Y j
    simp only [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      RingHom.id_apply]
    ring

end DiagMultContr

open DiagMultContr in
theorem Conjectures.Liuxiv.DiagonalMultilinearContraction : (∀ (K : Type) [Field K] (N n d m : ℕ),
  let I := Fin N
  let A := Matrix (Fin n) (Fin n) K
  let D := Fin d
  let F := I → Option (I × D)
  ∀ (O : A) (L U : D → A) (c : K) (a : I → K) (b : A →ₗ[K] K)
    (q : Fin m → K) (k : Fin m → ℕ) (block : ∀ z, I → Fin (k z)),
    let slots := fun z r => (List.finRange N).filter fun j => block z j == r
    let Q : MvPolynomial ℕ K := ∑ z, MvPolynomial.C (q z) *
      ∏ r : Fin (k z), MvPolynomial.X (slots z r).length
    let live := fun f : F => Finset.univ.filter fun i : I => ∃ j u, f j = some (i, u)
    let weight := fun f : F =>
      ∑ S ∈ (Finset.univ : Finset I).powerset with live f ⊆ S, (-1 : K) ^ (N - S.card)
    let test := fun (f : F) j => (f j).elim O (fun e => c • U e.2)
    let old := fun (f : F) (i : I) => ((List.finRange N).map fun j =>
      (f j).elim (1 : A) (fun e => if e.1 = i then a i • L e.2 else 1)).prod
    let term := fun f : F =>
      (∑ z, q z * ∏ r : Fin (k z),
        Matrix.trace (((slots z r).map (test f)).prod)) •
          PiTensorProduct.tprod K (old f)
    let R := ∑ S ∈ (Finset.univ : Finset I).powerset,
      (-1 : K) ^ (N - S.card) • ∑ f : F with live f ⊆ S, term f
    let contract := PiTensorProduct.lift
      ((MultilinearMap.mkPiAlgebra K I K).compLinearMap (fun _ => b))
    let X := ∑ u, b (L u) • U u
    let v := MvPolynomial.eval (fun j => Matrix.trace (X ^ j)) Q
    (∀ f : F, weight f =
      if ∃ (σ : Equiv.Perm I) (u : I → D), ∀ j, f j = some (σ j, u j)
      then 1 else 0) ∧
    R = (∑ σ : Equiv.Perm I, ∑ u : I → D, term (fun j => some (σ j, u j))) ∧
    contract R = (N.factorial : K) * c ^ N * (∏ i, a i) * v ∧
    (CharZero K → c ≠ 0 → (∀ i, a i ≠ 0) → v ≠ 0 → R ≠ 0)) := by
  intro K _ N n d m I A D F O L U c a b q k block slots Q live weight test old term R contract X v
  have hcard : Fintype.card I = N := Fintype.card_fin N
  -- part 1: inclusion-exclusion weight
  have hlive : ∀ f : F, live f = Finset.univ ↔
      ∃ (σ : Equiv.Perm I) (u : I → D), ∀ j, f j = some (σ j, u j) := by
    intro f
    constructor
    · intro hf
      have hall : ∀ i : I, ∃ j : I, ∃ w : D, f j = some (i, w) := by
        intro i
        have hi : i ∈ live f := by rw [hf]; exact Finset.mem_univ i
        simpa [live] using hi
      choose g w hg using hall
      have ginj : Function.Injective g := by
        intro i i' h
        have h1 := hg i
        have h2 := hg i'
        rw [h] at h1
        rw [h1] at h2
        exact (Prod.mk.inj (Option.some.inj h2)).1
      have gbij : Function.Bijective g := ⟨ginj, Finite.injective_iff_surjective.mp ginj⟩
      refine ⟨(Equiv.ofBijective g gbij).symm, fun j => w ((Equiv.ofBijective g gbij).symm j),
        fun j => ?_⟩
      have hj : g ((Equiv.ofBijective g gbij).symm j) = j :=
        Equiv.ofBijective_apply_symm_apply g gbij j
      rw [← hg ((Equiv.ofBijective g gbij).symm j), hj]
    · rintro ⟨σ, u, h⟩
      apply Finset.eq_univ_of_forall
      intro i
      simp only [live, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨σ.symm i, u (σ.symm i), by rw [h]; simp⟩
  have hweight : ∀ f : F, weight f = if live f = Finset.univ then 1 else 0 := by
    intro f
    have h1 : weight f = ∑ T ∈ (live f)ᶜ.powerset, (-1 : K) ^ T.card := by
      show (∑ S ∈ (Finset.univ : Finset I).powerset with live f ⊆ S, (-1 : K) ^ (N - S.card)) = _
      apply Finset.sum_nbij' (fun S => Sᶜ) (fun T => Tᶜ)
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powerset] at hS
        rw [Finset.mem_powerset]
        exact Finset.compl_subset_compl.mpr hS.2
      · intro T hT
        rw [Finset.mem_powerset] at hT
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.subset_univ _, Finset.subset_compl_comm.mp hT⟩
      · intro S _
        exact compl_compl S
      · intro T _
        exact compl_compl T
      · intro S _
        rw [Finset.card_compl, hcard]
    rw [h1]
    have h2 : ∑ T ∈ (live f)ᶜ.powerset, (-1 : K) ^ T.card = ((-1 : K) + 1) ^ (live f)ᶜ.card := by
      rw [← Finset.sum_pow_mul_eq_add_pow]
      apply Finset.sum_congr rfl
      intro T _
      rw [one_pow, mul_one]
    rw [h2, neg_add_cancel]
    by_cases hL : live f = Finset.univ
    · rw [if_pos hL, hL, Finset.compl_univ, Finset.card_empty, pow_zero]
    · rw [if_neg hL]
      apply zero_pow
      intro h0
      apply hL
      rw [Finset.card_eq_zero, Finset.compl_eq_empty_iff] at h0
      exact h0
  have part1 : ∀ f : F, weight f =
      if ∃ (σ : Equiv.Perm I) (u : I → D), ∀ j, f j = some (σ j, u j) then 1 else 0 := by
    intro f
    rw [hweight f]
    exact if_congr (hlive f) rfl rfl
  -- part 2: only bijective assignments survive
  have part2 : R = ∑ σ : Equiv.Perm I, ∑ u : I → D, term (fun j => some (σ j, u j)) := by
    have h1 : R = ∑ f : F, weight f • term f := by
      show (∑ S ∈ (Finset.univ : Finset I).powerset,
        (-1 : K) ^ (N - S.card) • ∑ f : F with live f ⊆ S, term f) = _
      simp_rw [Finset.smul_sum]
      rw [Finset.sum_comm' (t' := Finset.univ)
        (s' := fun f => (Finset.univ : Finset I).powerset.filter (fun S => live f ⊆ S))]
      · apply Finset.sum_congr rfl
        intro f _
        rw [← Finset.sum_smul]
      · intro S f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    rw [h1]
    simp_rw [part1, ite_smul, one_smul, zero_smul]
    rw [← Finset.sum_filter,
      ← Fintype.sum_prod_type' (fun (σ : Equiv.Perm I) (u : I → D) => term (fun j => some (σ j, u j)))]
    symm
    apply Finset.sum_nbij (fun x : Equiv.Perm I × (I → D) => fun j => some (x.1 j, x.2 j))
    · intro x _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, x.1, x.2, fun j => rfl⟩
    · intro x _ y _ hxy
      have hj : ∀ j, x.1 j = y.1 j ∧ x.2 j = y.2 j := by
        intro j
        have := congrFun hxy j
        exact Prod.mk.inj (Option.some.inj this)
      exact Prod.ext (Equiv.ext fun j => (hj j).1) (funext fun j => (hj j).2)
    · intro f hf
      rw [Finset.mem_coe, Finset.mem_filter] at hf
      obtain ⟨σ, u, h⟩ := hf.2
      exact ⟨(σ, u), Finset.mem_coe.mpr (Finset.mem_univ _), funext fun j => (h j).symm⟩
    · intro x _
      rfl
  -- part 3: contraction
  have htest : ∀ (σ : Equiv.Perm I) (u : I → D),
      test (fun j => some (σ j, u j)) = fun j => c • U (u j) := by
    intro σ u
    rfl
  have hold : ∀ (σ : Equiv.Perm I) (u : I → D) (i : I),
      old (fun j => some (σ j, u j)) i = a i • L (u (σ.symm i)) := by
    intro σ u i
    show ((List.finRange N).map fun j => if σ j = i then a i • L (u j) else (1 : A)).prod = _
    have hcongr : ((List.finRange N).map fun j => if σ j = i then a i • L (u j) else (1 : A)) =
        (List.finRange N).map
          (Function.update (fun _ => (1 : A)) (σ.symm i) (a i • L (u (σ.symm i)))) := by
      apply List.map_congr_left
      intro j _
      by_cases hj : j = σ.symm i
      · subst hj
        simp
      · have hne : σ j ≠ i := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
        rw [if_neg hne, Function.update_apply, if_neg hj]
    rw [hcongr]
    exact list_prod_single _ (List.nodup_finRange N) _ (List.mem_finRange _) _
  have hcontract : ∀ f : F, contract (term f) =
      (∑ z, q z * ∏ r : Fin (k z), Matrix.trace (((slots z r).map (test f)).prod)) *
        ∏ i, b (old f i) := by
    intro f
    show contract ((∑ z, q z * ∏ r : Fin (k z), Matrix.trace (((slots z r).map (test f)).prod)) •
      PiTensorProduct.tprod K (old f)) = _
    rw [LinearMap.map_smul, smul_eq_mul]
    congr 1
    show PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra K I K).compLinearMap (fun _ => b))
      (PiTensorProduct.tprod K (old f)) = _
    rw [PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply]
  have hword : ∀ (z : Fin m) (u : I → D),
      (∏ r : Fin (k z), Matrix.trace (((slots z r).map (fun j => c • U (u j))).prod)) *
        ∏ j, b (L (u j))
        = wordTrace (n := n) (block z) (fun j => (b (L (u j)) * c) • U (u j)) := by
    intro z u
    have h1 := (wordTrace (n := n) (K := K) (block z)).map_smul_univ
      (fun j => b (L (u j))) (fun j => c • U (u j))
    have h2 : (fun j => (b (L (u j)) * c) • U (u j)) = (fun j => b (L (u j)) • (c • U (u j))) := by
      funext j
      rw [mul_smul]
    rw [h2, h1]
    simp only [RingHom.id_apply, smul_eq_mul]
    exact mul_comm _ _
  have hsumu : ∀ z : Fin m,
      ∑ u : I → D, wordTrace (n := n) (block z) (fun j => (b (L (u j)) * c) • U (u j))
        = c ^ N * ∏ r : Fin (k z), Matrix.trace (X ^ (slots z r).length) := by
    intro z
    have hms := (wordTrace (n := n) (K := K) (block z)).map_sum
      (fun (_ : I) (e : D) => (b (L e) * c) • U e)
    rw [← hms]
    have hX : (fun (_ : I) => ∑ e : D, (b (L e) * c) • U e) = fun (_ : I) => c • X := by
      funext j
      show ∑ e : D, (b (L e) * c) • U e = c • ∑ u, b (L u) • U u
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro e _
      rw [mul_comm, mul_smul]
    rw [hX]
    have h3 := (wordTrace (n := n) (K := K) (block z)).map_smul_univ (fun _ => c) (fun _ => X)
    rw [h3]
    simp only [RingHom.id_apply]
    rw [Finset.prod_const, Finset.card_univ, hcard, smul_eq_mul]
    congr 1
    show (∏ r : Fin (k z), Matrix.trace
      ((((List.finRange N).filter fun i => block z i == r).map (fun _ => X)).prod)) = _
    apply Finset.prod_congr rfl
    intro r _
    simp [List.map_const', List.prod_replicate]
    rfl
  have hinner : ∀ (σ : Equiv.Perm I) (u : I → D),
      contract (term (fun j => some (σ j, u j))) =
        (∏ i, a i) * ∑ z, q z *
          wordTrace (n := n) (block z) (fun j => (b (L (u j)) * c) • U (u j)) := by
    intro σ u
    rw [hcontract, htest]
    simp_rw [hold, LinearMap.map_smul, smul_eq_mul]
    rw [Finset.prod_mul_distrib, Equiv.prod_comp σ.symm (fun j => b (L (u j)))]
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [← hword z u]
    ring
  have hv : v = ∑ z, q z * ∏ r : Fin (k z), Matrix.trace (X ^ (slots z r).length) := by
    show MvPolynomial.eval (fun j => Matrix.trace (X ^ j)) Q = _
    simp only [Q, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
  have part3 : contract R = (N.factorial : K) * c ^ N * (∏ i, a i) * v := by
    rw [part2, map_sum]
    simp_rw [map_sum]
    calc ∑ σ : Equiv.Perm I, ∑ u : I → D, contract (term (fun j => some (σ j, u j)))
        = ∑ σ : Equiv.Perm I, ∑ u : I → D, (∏ i, a i) * ∑ z, q z *
            wordTrace (n := n) (block z) (fun j => (b (L (u j)) * c) • U (u j)) := by
          simp_rw [hinner]
      _ = (N.factorial : K) * ((∏ i, a i) * ∑ z, q z * ∑ u : I → D,
            wordTrace (n := n) (block z) (fun j => (b (L (u j)) * c) • U (u j))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, hcard, nsmul_eq_mul]
          congr 1
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          apply Finset.sum_congr rfl
          intro z _
          rw [Finset.mul_sum]
      _ = (N.factorial : K) * ((∏ i, a i) * ∑ z, q z *
            (c ^ N * ∏ r : Fin (k z), Matrix.trace (X ^ (slots z r).length))) := by
          simp_rw [hsumu]
      _ = (N.factorial : K) * c ^ N * (∏ i, a i) * v := by
          rw [hv]
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro z _
          ring
  refine ⟨part1, part2, part3, ?_⟩
  intro hK hc ha hv0 hR
  have h0 : contract R = 0 := by rw [hR]; exact map_zero contract
  rw [part3] at h0
  have hN : (N.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  have hP : (∏ i, a i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => ha i)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hN (pow_ne_zero N hc)) hP) hv0 h0
