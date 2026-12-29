import Mathlib


namespace LangRows

open Matrix

noncomputable abbrev K (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)
noncomputable def sigma (p : ℕ) [Fact p.Prime] (r : ℕ) : K p →+* K p :=
  iterateFrobenius (K p) p r

def Fixed {L I : Type} [Field L] [Fintype I] (f : L →+* L)
    (A : Matrix I I L) (x : I → L) : Prop :=
  (fun i => f (x i)) = Matrix.vecMul x A

def Descent {L I : Type} [Field L] [Fintype I] [DecidableEq I]
    (f : L →+* L) (A : Matrix I I L) : Prop :=
  ∀ S : Submodule L (I → L),
    (∀ x ∈ S, Matrix.vecMul (fun i => f (x i)) A⁻¹ ∈ S) →
    S ≤ Submodule.span L {x | x ∈ S ∧ Fixed f A x}


theorem separate (p : ℕ) [Fact p.Prime] (r d : ℕ) (hr : 0 < r) (hd : 0 < d)
    (c : Fin d → K p)
    (h : ∀ t : K p, t^(p^(r*d)) = t → ∑ i : Fin d, c i * t^(p^(r*i.val)) = 0) :
    ∀ i, c i = 0 := by
  let L := GaloisField p (r*d)
  have hrd : r * d ≠ 0 := (Nat.mul_pos hr hd).ne'
  let e : L →ₐ[ZMod p] K p := IsAlgClosed.lift
  let s : Fin d → Fin (Module.finrank (ZMod p) L) := fun i =>
    ⟨r * i.val, by
      rw [show Module.finrank (ZMod p) L = r*d from GaloisField.finrank p hrd]
      exact Nat.mul_lt_mul_of_pos_left i.isLt hr⟩
  let χ : Fin d → L →* K p := fun i =>
    { toFun := fun t => (e t) ^ (p ^ (r*i.val))
      map_one' := by simp
      map_mul' := by intro a b; rw [map_mul, mul_pow] }
  have hinj : Function.Injective χ := by
    intro i j hij
    have he : s i = s j := by
      apply (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) L).injective
      apply AlgEquiv.ext
      intro t
      rw [AlgEquiv.coe_pow, AlgEquiv.coe_pow,
        FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
        FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card]
      apply e.injective
      rw [map_pow, map_pow]
      exact DFunLike.congr_fun hij t
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hr (congrArg Fin.val he))
  apply Fintype.linearIndependent_iff.mp ((linearIndependent_monoidHom L (K p)).comp χ hinj) c
  funext t
  have ht : (e t) ^ (p ^ (r*d)) = e t := by
    have : Fintype L := Fintype.ofFinite _
    rw [← map_pow, ← GaloisField.card p (r*d) hrd, Nat.card_eq_fintype_card, FiniteField.pow_card]
  rw [Finset.sum_apply]
  exact h (e t) ht

theorem orbit (p : ℕ) [Fact p.Prime] (r : ℕ) {I : Type} [Fintype I]
    (B : Matrix I I (K p)) (x : I → K p)
    (hi : Function.Injective (fun y : I → K p => Matrix.vecMul (fun i => sigma p r (y i)) B)) :
    ∃ d : ℕ, 0 < d ∧ (fun y : I → K p => Matrix.vecMul (fun i => sigma p r (y i)) B)^[d] x = x := by
  let T := fun y : I → K p => Matrix.vecMul (fun i => sigma p r (y i)) B
  let S := Set.range x ∪ Set.range (fun ij : I × I => B ij.1 ij.2)
  have hS : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  have hfin : Finite S := hS.to_subtype
  let L := IntermediateField.adjoin (ZMod p) S
  have hfd : FiniteDimensional (ZMod p) L :=
    IntermediateField.finiteDimensional_adjoin (fun z _ => Algebra.IsIntegral.isIntegral z)
  have hL : Finite L := Module.finite_of_finite (ZMod p)
  have hs : S ⊆ L := IntermediateField.subset_adjoin (ZMod p) S
  have mem (n : ℕ) : ∀ i, T^[n] x i ∈ L := by
    induction n with
    | zero => exact fun i => hs (Or.inl ⟨i,rfl⟩)
    | succ n ih =>
      intro i
      rw [Function.iterate_succ_apply']
      change ∑ j, sigma p r (T^[n] x j) * B j i ∈ L
      apply L.sum_mem
      intro j _
      apply L.mul_mem _ (hs (Or.inr ⟨(j,i),rfl⟩))
      rw [sigma, iterateFrobenius_def]
      exact pow_mem (ih j) _
  let seq : ℕ → I → L := fun n i => ⟨T^[n] x i, mem n i⟩
  obtain ⟨m,n,hmn,h⟩ := Finite.exists_ne_map_eq_of_infinite seq
  have close (a b : ℕ) (hlt : a < b) (he : seq a = seq b) :
      ∃ d : ℕ, 0 < d ∧ T^[d] x = x := by
    refine ⟨b - a, Nat.sub_pos_of_lt hlt, (hi.iterate a) ?_⟩
    change T^[a] (T^[b-a] x) = T^[a] x
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le]
    exact funext fun i => congrArg Subtype.val (congrFun he.symm i)
  rcases lt_or_gt_of_ne hmn with hlt | hlt
  · exact close m n hlt h
  · exact close n m hlt h.symm



theorem classicalRowsEq {L I : Type} [Field L] [Fintype I] (f : L →+* L) (A g : Matrix I I L) :
    g.map f = g * A ↔ ∀ i, Fixed f A (g i) := by
  constructor
  · intro h i
    funext j
    exact congrArg (fun t : Matrix I I L => t i j) h
  · intro h
    ext i j
    exact congrFun (h i) j

theorem classicalRowsSL {L I : Type} [Field L] [Fintype I] [DecidableEq I]
    (f : L →+* L) (A g : Matrix I I L) (hA : A.det = 1) (hg : g.det ≠ 0)
    (he : g.map f = g * A) :
    ∃ g : Matrix I I L, g.det = 1 ∧ g.map f = g * A := by
  cases isEmpty_or_nonempty I with
  | inl h => exact ⟨g, Matrix.det_isEmpty, he⟩
  | inr h =>
    obtain ⟨i⟩ := h
    have hdet : f g.det = g.det := by
      rw [f.map_det]
      change (g.map f).det = _
      rw [he, Matrix.det_mul, hA, mul_one]
    refine ⟨g.updateRow i (g.det⁻¹ • g i), ?_, (classicalRowsEq f A _).mpr ?_⟩
    · rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, inv_mul_cancel₀ hg]
    have hf := (classicalRowsEq f A g).mp he
    intro j
    by_cases hij : j = i
    · subst j
      rw [Matrix.updateRow_self]
      unfold Fixed
      rw [Matrix.smul_vecMul, ← (show (fun k => f (g i k)) = Matrix.vecMul (g i) A from hf i)]
      funext k
      simp [hdet]
    · rw [Matrix.updateRow_ne hij]
      exact hf j

theorem classicalRowsUpper {L : Type} [Field L] (f : L →+* L) (n : ℕ)
    (A : Matrix (Fin n) (Fin n) L) (hA : A.det ≠ 0) (hd : Descent f A)
    (ht : A.BlockTriangular id) :
    ∃ g : Matrix (Fin n) (Fin n) L, (g.det ≠ 0 ∧ g.BlockTriangular id) ∧ g.map f = g * A := by
  let _ : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hA)
  have hinv := Matrix.blockTriangular_inv_of_blockTriangular ht
  have row (i : Fin n) : ∃ x : Fin n → L, (∀ j, j < i → x j = 0) ∧ Fixed f A x ∧ x i ≠ 0 := by
    let S : Submodule L (Fin n → L) := Submodule.pi (Set.Iio i) (fun _ => ⊥)
    have mem (x : Fin n → L) : x ∈ S ↔ ∀ j, j < i → x j = 0 := by
      simp only [S, Submodule.mem_pi, Set.mem_Iio, Submodule.mem_bot]
    have hs : ∀ x ∈ S, Matrix.vecMul (fun j => f (x j)) A⁻¹ ∈ S := by
      intro x hx
      refine (mem _).mpr fun j hj => ?_
      change (∑ k, f (x k) * A⁻¹ k j) = 0
      refine Finset.sum_eq_zero fun k _ => ?_
      rcases lt_or_ge k i with hk | hk
      · rw [(mem x).mp hx k hk, map_zero, zero_mul]
      · rw [hinv (show id j < id k from lt_of_lt_of_le hj hk), mul_zero]
    let e := fun j => if j = i then (1 : L) else 0
    have he : e ∈ S := (mem e).mpr fun j hj => by simp [e, hj.ne]
    have hes := hd S hs he
    by_contra! h
    have hz : e i = 0 := by
      refine Submodule.span_induction (p := fun x _ => x i = 0) ?_ ?_ ?_ ?_ hes
      · exact fun x hx => h x ((mem x).mp hx.1) hx.2
      · rfl
      · intro x y _ _ hx hy
        simp [hx, hy]
      · intro c x _ hx
        simp [hx]
    simp [e] at hz
  choose g hg using row
  let B := Matrix.of g
  have hB : B.IsUpperTriangular := fun i j hij => (hg i).1 j hij
  exact ⟨B, ⟨hB.det_ne_zero_iff.mpr (fun i => (hg i).2.2), hB⟩,
    (classicalRowsEq f A B).mpr (fun i => (hg i).2.1)⟩

theorem classicalRows {L : Type} [Field L] (f : L →+* L) (n : ℕ)
    (A : Matrix (Fin n) (Fin n) L) (hA : A.det ≠ 0) (hd : Descent f A) :
    (∃ g : Matrix (Fin n) (Fin n) L, g.det ≠ 0 ∧ g.map f = g * A) ∧
    (A.det = 1 → ∃ g : Matrix (Fin n) (Fin n) L, g.det = 1 ∧ g.map f = g * A) ∧
    (A.BlockTriangular id → ∃ g : Matrix (Fin n) (Fin n) L,
      (g.det ≠ 0 ∧ g.BlockTriangular id) ∧ g.map f = g * A) := by
  let s := {x : Fin n → L | x ∈ (⊤ : Submodule L (Fin n → L)) ∧ Fixed f A x}
  have hs : Submodule.span L s = ⊤ := top_unique (hd ⊤ (fun _ _ => Submodule.mem_top))
  have dim : Module.finrank L (Submodule.span L s) = n := by rw [hs]; simp
  have ex := Submodule.exists_fun_fin_finrank_span_eq L s
  rw [dim] at ex
  obtain ⟨u, hu, _, hli⟩ := ex
  let g := Matrix.of u
  have hg : g.det ≠ 0 :=
    (g.isUnit_iff_isUnit_det.mp (Matrix.linearIndependent_row_iff_isUnit.mp hli)).ne_zero
  have he : g.map f = g * A := (classicalRowsEq f A g).mpr fun i => (hu i).2
  exact ⟨⟨g, hg, he⟩, fun h => classicalRowsSL f A g h hg he, classicalRowsUpper f n A hA hd⟩

theorem periods (p : ℕ) [Fact p.Prime] (r : ℕ) (I : Type) [Fintype I] [DecidableEq I]
    (P : Matrix I I (K p) → Prop)
    (h : ∀ A, P A → ∃ g, P g ∧ g.map (sigma p r) = g * A) :
    let F := fun (k : ℕ) (A : Matrix I I (K p)) => A.map (fun x => x ^ (p ^ (r * k)))
    (∀ A, P A → ∃ g, P g ∧ F 1 g = g * A) ∧
    (∀ (d : ℕ) (c : ℕ → Matrix I I (K p)), 0 < d → c 0 = 1 → c d = 1 →
      (∀ i, P (c i)) → (∀ i j, c (i+j) = c i * F i (c j)) →
      ∃ g, P g ∧ F d g = g ∧ ∀ i, F i g = g * c i) := by
  intro F
  have h1 : ∀ A, P A → ∃ g, P g ∧ F 1 g = g * A := by
    unfold F
    rw [Nat.mul_one]
    exact h
  refine ⟨h1, ?_⟩
  intro d c _ h0 hd hc hmul
  obtain ⟨g, hg, he⟩ := h1 _ (hc 1)
  have fs (k : ℕ) : F (k + 1) g = F k (F 1 g) := by
    ext i j
    simp only [F, Matrix.map_apply, Nat.mul_add, Nat.mul_one]
    rw [Nat.add_comm (r*k) r, pow_add, pow_mul]
  have fm (k : ℕ) (A B : Matrix I I (K p)) : F k (A * B) = F k A * F k B := by
    change (A * B).map (sigma p (r*k)) = A.map (sigma p (r*k)) * B.map (sigma p (r*k))
    exact Matrix.map_mul
  have hall (k : ℕ) : F k g = g * c k := by
    induction k with
    | zero =>
      rw [h0, Matrix.mul_one]
      ext i j
      simp [F]
    | succ k ih =>
      rw [fs, he, fm, ih, hmul k 1, Matrix.mul_assoc]
  exact ⟨g, hg, by rw [hall, hd, Matrix.mul_one], hall⟩




theorem frame {L V : Type} [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    (n : ℕ) (dim : Module.finrank L V = 2 * n) (b : V →ₗ[L] V →ₗ[L] L)
    (alt : ∀ x, b x x = 0) (nd : ∀ x, (∀ y, b x y = 0) → x = 0) (S : Set V)
    (span : Submodule.span L S = ⊤) (sub : ∀ x ∈ S, ∀ y ∈ S, x - y ∈ S)
    (sc : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, b x y • z ∈ S)
    (div : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, (b x y)⁻¹ • z ∈ S) :
    ∃ u v : Fin n → V, (∀ i, u i ∈ S) ∧ (∀ i, v i ∈ S) ∧
    (∀ i j, b (u i) (u j) = 0) ∧ (∀ i j, b (v i) (v j) = 0) ∧
    (∀ i j, b (u i) (v j) = if i = j then 1 else 0) := by
  classical
  have rev (x y : V) (h : b x y = 0) : b y x = 0 := by
    simpa only [map_add, LinearMap.add_apply, h, alt, add_zero, zero_add] using alt (x+y)
  suffices all : ∀ k : ℕ, k ≤ n → ∃ u v : Fin k → V, (∀ i, u i ∈ S) ∧ (∀ i, v i ∈ S) ∧
      (∀ i j, b (u i) (u j) = 0) ∧ (∀ i j, b (v i) (v j) = 0) ∧
      (∀ i j, b (u i) (v j) = if i = j then 1 else 0) from all n le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨Fin.elim0, Fin.elim0, ?_, ?_, ?_, ?_, ?_⟩ <;> intro i <;> exact Fin.elim0 i
  | succ k ih =>
    intro hk
    obtain ⟨u,v,hu,hv,huu,hvv,huv⟩ := ih (by omega)
    let r : Fin k ⊕ Fin k → V := Sum.elim u v
    let U := Submodule.span L (Set.range r)
    have hlt : U < ⊤ := by
      apply Submodule.lt_top_of_finrank_lt_finrank
      have he : Module.finrank L U ≤ Fintype.card (Fin k ⊕ Fin k) :=
        finrank_range_le_card (R := L) r
      simp only [Fintype.card_sum, Fintype.card_fin] at he
      omega
    obtain ⟨x,hx,hxU⟩ : ∃ x ∈ S, x ∉ U := by
      by_contra! h
      have : Submodule.span L S ≤ U := Submodule.span_le.mpr h
      rw [span] at this
      exact hlt.not_ge this
    have hzero : (0 : V) ∈ S := by simpa using sub x hx x hx
    have hsum (f : Fin k → V) (hf : ∀ i, f i ∈ S) : ∑ i, f i ∈ S :=
      Finset.sum_induction f (· ∈ S) (fun y z hy hz => by
        simpa using sub y hy (0 - z) (sub 0 hzero z hz)) hzero (fun i _ => hf i)
    let proj (z : V) := z - (∑ i, b z (v i) • u i) - ∑ i, b (u i) z • v i
    have hs (z : V) (hz : z ∈ S) : proj z ∈ S :=
      sub _ (sub _ hz _ (hsum _ fun i => sc _ hz _ (hv i) _ (hu i))) _
        (hsum _ fun i => sc _ (hu i) _ hz _ (hv i))
    have hpu (z : V) (i : Fin k) : b (u i) (proj z) = 0 := by
      simp [proj, map_sum, huu, huv, smul_eq_mul, mul_ite]
    have hpv (z : V) (i : Fin k) : b (proj z) (v i) = 0 := by
      simp [proj, map_sum, LinearMap.sum_apply, hvv, huv, smul_eq_mul, mul_ite]
    let a := proj x
    have ha : a ∈ S := hs _ hx
    have hne : a ≠ 0 := by
      intro h
      apply hxU
      have hsub : x - (∑ i, b x (v i) • u i) = ∑ i, b (u i) x • v i := sub_eq_zero.mp h
      rw [sub_eq_iff_eq_add.mp hsub]
      exact U.add_mem (U.sum_mem fun i _ => U.smul_mem _ (Submodule.subset_span ⟨Sum.inr i,rfl⟩))
        (U.sum_mem fun i _ => U.smul_mem _ (Submodule.subset_span ⟨Sum.inl i,rfl⟩))
    obtain ⟨y,hy,hxy⟩ : ∃ y ∈ S, b a y ≠ 0 := by
      by_contra! h
      have hker : Submodule.span L S ≤ LinearMap.ker (b a) :=
        Submodule.span_le.mpr fun y hy => LinearMap.mem_ker.mpr (h y hy)
      rw [span] at hker
      exact hne (nd a fun y => LinearMap.mem_ker.mp (hker (Submodule.mem_top (x := y))))
    have hau (i : Fin k) : b a (u i) = 0 := rev _ _ (hpu x i)
    have hav (i : Fin k) : b a (v i) = 0 := hpv x i
    have happ : b a (proj y) = b a y := by
      simp [proj, map_sum, hau, hav]
    let d := (b a y)⁻¹ • proj y
    have hd : d ∈ S := div _ ha _ hy _ (hs _ hy)
    have had : b a d = 1 := by simp [d, happ, hxy]
    have hud (i : Fin k) : b (u i) d = 0 := by simp [d, hpu]
    have hdv (i : Fin k) : b d (v i) = 0 := by simp [d, hpv]
    have hua (i : Fin k) : b (u i) a = 0 := hpu x i
    have hvd (i : Fin k) : b (v i) d = 0 := rev _ _ (hdv i)
    refine ⟨Fin.cons a u, Fin.cons d v, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases <;> simp [ha, hu]
    · intro i
      cases i using Fin.cases <;> simp [hd, hv]
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [alt, hua, hau, huu]
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [alt, hvd, hdv, hvv]
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [had, hav, hud, huv, Ne.symm (Fin.succ_ne_zero _)]



noncomputable def pair {L I : Type} [Field L] [Fintype I] [DecidableEq I] :
    (I ⊕ I → L) →ₗ[L] (I ⊕ I → L) →ₗ[L] L := Matrix.toBilin' (J I L)

theorem pair_eq {L I : Type} [Field L] [Fintype I] [DecidableEq I] (x y : I ⊕ I → L) :
    pair x y = Matrix.vecMul x (Matrix.J I L) ⬝ᵥ y := by
  rw [pair, Matrix.toBilin'_apply', dotProduct_mulVec]

theorem pairProps {L I : Type} [Field L] [Fintype I] [DecidableEq I] (f : L →+* L)
    (A : Matrix (I ⊕ I) (I ⊕ I) L) (hA : A ∈ Matrix.symplecticGroup I L) :
    let S := {x | Fixed f A x}
    (∀ x : I ⊕ I → L, pair x x = 0) ∧
    (∀ x : I ⊕ I → L, (∀ y, pair x y = 0) → x = 0) ∧
    (∀ x ∈ S, ∀ y ∈ S, x - y ∈ S) ∧
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, pair x y • z ∈ S) ∧
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, (pair x y)⁻¹ • z ∈ S) := by
  intro S
  have hpair (x : I ⊕ I → L) (hx : x ∈ S) (y : I ⊕ I → L) (hy : y ∈ S) :
      f (pair x y) = pair x y := by
    change f ∘ x = x ᵥ* A at hx
    change f ∘ y = y ᵥ* A at hy
    have hm : f ∘ (x ᵥ* J I L) = (f ∘ x) ᵥ* J I L := by
      funext i
      rw [Function.comp_apply, f.map_vecMul, map_J]
    rw [pair_eq, f.map_dotProduct, hm, hx, hy, ← mulVec_transpose A y, dotProduct_mulVec,
      vecMul_vecMul, vecMul_vecMul, ← Matrix.mul_assoc, SymplecticGroup.mem_iff.mp hA]
  have hsmul (c : L) (hc : f c = c) (z : I ⊕ I → L) (hz : z ∈ S) : c • z ∈ S := by
    change Fixed f A z at hz
    change Fixed f A (c • z)
    unfold Fixed at hz ⊢
    rw [smul_vecMul, ← hz]
    funext i
    simp [hc]
  refine ⟨?_, ?_, ?_, fun x hx y hy => hsmul _ (hpair x hx y hy), ?_⟩
  · intro x
    rw [pair_eq, J, vecMul_fromBlocks]
    simp only [vecMul_zero, vecMul_neg, vecMul_one, zero_add, add_zero]
    have he := sumElim_dotProduct_sumElim (x ∘ Sum.inr) (x ∘ Sum.inl) (-(x ∘ Sum.inl)) (x ∘ Sum.inr)
    rw [Sum.elim_comp_inl_inr x, neg_dotProduct, dotProduct_comm (x ∘ Sum.inr), add_neg_cancel] at he
    exact he
  · intro x hx
    simp only [pair_eq] at hx
    have h := congrArg (fun v => v ᵥ* J I L) (dotProduct_eq_zero_iff.mp hx)
    simpa [vecMul_vecMul, J_squared, vecMul_neg] using h
  · intro x hx y hy
    change Fixed f A x at hx
    change Fixed f A y at hy
    change Fixed f A (x - y)
    unfold Fixed at hx hy ⊢
    rw [sub_vecMul, ← hx, ← hy]
    funext i
    simp
  · intro x hx y hy
    exact hsmul _ (by rw [map_inv₀, hpair x hx y hy])



theorem spanTwisted (p : ℕ) [Fact p.Prime] (r : ℕ) (hr : 0 < r)
    {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I (K p)) (hA : A.det ≠ 0) :
    Descent (sigma p r) A := by
  let T (y : I → K p) := vecMul (fun i => sigma p r (y i)) A⁻¹
  have Tmul (y : I → K p) : vecMul (T y) A = fun i => sigma p r (y i) := by
    unfold T
    rw [vecMul_vecMul, nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA), vecMul_one]
  have hi : Function.Injective T := by
    intro x y e
    have he := congrArg (fun v => vecMul v A) e
    rw [Tmul, Tmul] at he
    exact funext fun i => (sigma p r).injective (congrFun he i)
  intro S hS x hx
  obtain ⟨d,hd,period⟩ := orbit p r A⁻¹ x hi
  change T^[d] x = x at period
  have iter (i : ℕ) : T^[i] x ∈ S := by
    induction i with
    | zero => exact hx
    | succ n ih => rw [Function.iterate_succ_apply']; exact hS _ ih
  by_contra bad
  obtain ⟨l,hl,ker⟩ := Submodule.exists_le_ker_of_notMem bad
  let c : Fin d → K p := fun i => l (T^[i.val] x)
  have van (t : K p) (ht : t^(p^(r*d)) = t) : ∑ i : Fin d, c i * t^(p^(r*i.val)) = 0 := by
    let v (i : ℕ) := t^(p^(r*i)) • (T^[i] x)
    have vt (i : ℕ) : T (v i) = v (i+1) := by
      have es : (fun j => sigma p r (v i j)) =
          t^(p^(r*(i+1))) • (fun j => sigma p r (T^[i] x j)) := by
        funext j
        simp only [v, Pi.smul_apply, smul_eq_mul, map_mul]
        rw [show sigma p r (t^(p^(r*i))) = t^(p^(r*(i+1))) by
          rw [sigma, iterateFrobenius_def, ← pow_mul, ← pow_add, Nat.mul_add, Nat.mul_one]]
      change vecMul (fun j => sigma p r (v i j)) A⁻¹ = _
      rw [es, smul_vecMul, show v (i+1) = t^(p^(r*(i+1))) • T (T^[i] x) by
        unfold v
        rw [Function.iterate_succ_apply']]
    let z := ∑ i ∈ Finset.range d, v i
    have tz : T z = z := by
      have h1 : T z = ∑ i ∈ Finset.range d, v (i+1) := by
        have e : (fun j => sigma p r (z j)) =
            ∑ i ∈ Finset.range d, (fun j => sigma p r (v i j)) := by
          ext j
          simp [z, Finset.sum_apply]
        change vecMul (fun j => sigma p r (z j)) A⁻¹ = _
        rw [e, sum_vecMul]
        exact Finset.sum_congr rfl fun i _ => vt i
      have eq : v d = v 0 := by simp [v, ht, period]
      rw [h1]
      apply add_right_cancel (b := v 0)
      rw [← Finset.sum_range_succ', Finset.sum_range_succ, eq]
    have zs : z ∈ S := Submodule.sum_mem S fun i _ => S.smul_mem _ (iter i)
    have zf : Fixed (sigma p r) A z := (Tmul z).symm.trans (congrArg (fun w => vecMul w A) tz)
    have hzero : l z = 0 := ker (Submodule.subset_span ⟨zs,zf⟩)
    change l (∑ i ∈ Finset.range d, v i) = 0 at hzero
    rw [← Fin.sum_univ_eq_sum_range, map_sum] at hzero
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hzero
    unfold v c
    rw [map_smul, smul_eq_mul, mul_comm]
  exact hl (separate p r d hr hd c van ⟨0,hd⟩)

theorem symplecticRows {L : Type} [Field L] (f : L →+* L) (n : ℕ)
    (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) L)
    (hA : A ∈ Matrix.symplecticGroup (Fin n) L) (hd : Descent f A) :
    ∃ g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) L,
      g ∈ Matrix.symplecticGroup (Fin n) L ∧ g.map f = g * A := by
  let S := {x | Fixed f A x}
  have span : Submodule.span L S = ⊤ := by
    apply top_unique
    exact (hd ⊤ (fun _ _ => Submodule.mem_top)).trans
      (Submodule.span_mono fun _ h => h.2)
  have dim : Module.finrank L (Fin n ⊕ Fin n → L) = 2 * n := by
    simp [two_mul]
  obtain ⟨ha,hn,hsub,hsc,hdiv⟩ := pairProps f A hA
  obtain ⟨u,v,hu,hv,huu,hvv,huv⟩ := frame n dim pair ha hn S span hsub hsc hdiv
  have hvu (i j : Fin n) : pair (v i) (u j) = -(if j=i then 1 else 0) := by
    rw [eq_neg_iff_add_eq_zero, ← huv]
    simpa only [map_add, LinearMap.add_apply, ha, zero_add, add_zero] using ha (u j + v i)
  let g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) L := Matrix.of (Sum.elim v u)
  refine ⟨g, SymplecticGroup.mem_iff.mpr ?_, (classicalRowsEq f A g).mpr ?_⟩
  · apply Matrix.ext
    intro i j
    change vecMul (g i) (J (Fin n) L) ⬝ᵥ (g j) = _
    rw [← pair_eq]
    cases i with
    | inl i =>
      cases j with
      | inl j => exact (hvv i j).trans (by simp [J])
      | inr j =>
        change pair (v i) (u j) = _
        rw [hvu]
        simp [J, Matrix.one_apply, eq_comm]
    | inr i =>
      cases j with
      | inl j =>
        change pair (u i) (v j) = _
        rw [huv]
        simp [J, Matrix.one_apply]
      | inr j => exact (huu i j).trans (by simp [J])
  · rintro (i|i)
    · exact hv i
    · exact hu i

end LangRows

theorem Conjectures.Liuxiv.LangSteinbergClassical : (∀ (p : ℕ) [Fact p.Prime] (r n : ℕ), 0 < r →
  let K := AlgebraicClosure (ZMod p)
  let I := Fin n
  let solve := fun (J : Type) [Fintype J] [DecidableEq J]
      (P : Matrix J J K → Prop) =>
    let F := fun (k : ℕ) (A : Matrix J J K) => A.map (fun x => x ^ (p ^ (r * k)))
    (∀ A, P A → ∃ g, P g ∧ F 1 g = g * A) ∧
    (∀ (d : ℕ) (c : ℕ → Matrix J J K), 0 < d → c 0 = 1 → c d = 1 →
      (∀ i, P (c i)) → (∀ i j, c (i+j) = c i * F i (c j)) →
      ∃ g, P g ∧ F d g = g ∧ ∀ i, F i g = g * c i)
  solve I (fun A => A.det ≠ 0) ∧
  solve I (fun A => A.det = 1) ∧
  solve I (fun A => A.det ≠ 0 ∧ A.BlockTriangular id) ∧
  solve (I ⊕ I) (fun A => A ∈ Matrix.symplecticGroup I K)) := by
  intro p _ r n hr K I solve
  have hd {J : Type} [Fintype J] [DecidableEq J] (A : Matrix J J K) (h : A.det ≠ 0) :=
    LangRows.spanTwisted p r hr A h
  have hall (A : Matrix I I K) (h : A.det ≠ 0) :=
    LangRows.classicalRows (LangRows.sigma p r) n A h (hd A h)
  refine ⟨LangRows.periods p r I (fun A => A.det ≠ 0) ?_,
    LangRows.periods p r I (fun A => A.det = 1) ?_,
    LangRows.periods p r I (fun A => A.det ≠ 0 ∧ A.BlockTriangular id) ?_,
    LangRows.periods p r (I ⊕ I) (fun A => A ∈ Matrix.symplecticGroup I K) ?_⟩
  · exact fun A h => (hall A h).1
  · exact fun A h => (hall A (by rw [h]; exact one_ne_zero)).2.1 h
  · exact fun A h => (hall A h.1).2.2 h.2
  · intro A h
    exact LangRows.symplecticRows _ n A h (hd A (by
      rw [SymplecticGroup.det_eq_one h]
      exact one_ne_zero))
