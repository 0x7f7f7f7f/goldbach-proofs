import Mathlib

/-! Symplectic raising operators and a filtered rank estimate. -/
namespace SymplecticRank

noncomputable section
open Finset Module
open scoped Classical

abbrev Idx (r : ℕ) := Fin r × Fin 2
abbrev Space (K : Type) (r : ℕ) := Idx r → K
abbrev Ext (K : Type) [Field K] (r : ℕ) := ExteriorAlgebra K (Space K r)
variable (K : Type) [Field K] (r : ℕ)

def gen (i : Idx r) : Ext K r := ExteriorAlgebra.ι K (Pi.single i (1 : K) : Space K r)
def form : Ext K r := ∑ i : Fin r, gen K r (i,0) * gen K r (i,1)
def part (m : ℕ) : Submodule K (Ext K r) :=
  Submodule.span K (Set.range fun v : Fin m → Idx r =>
    (List.ofFn fun j => gen K r (v j)).prod)
def layer (n j : ℕ) : Submodule K (Ext K r) :=
  Submodule.span K {z | 2*j ≤ n ∧ ∃ y ∈ part K r (n-2*j), z = form K r ^ j * y}

def del (i : Idx r) : Ext K r →ₗ[K] Ext K r :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K (Space K r))) (LinearMap.proj i)

def lower : Ext K r →ₗ[K] Ext K r :=
  ∑ i : Fin r, (del K r (i,1)).comp (del K r (i,0))

def count (x : Ext K r) : Ext K r := ∑ i, gen K r i * del K r i x

theorem drop_gen (i j : Idx r) (x : Ext K r) :
    del K r i (gen K r j * x) =
      (if i = j then x else 0) - gen K r j * del K r i x := by
  unfold del gen ExteriorAlgebra.ι
  rw [CliffordAlgebra.contractLeft_ι_mul]
  by_cases h : i = j
  · subst j
    simp
  · simp [h]

/-- Distinct pairs commute. In the matching pair each of the two
coordinates contributes its own number operator. -/
private theorem pair_comm (i j : Fin r) (x : Ext K r) :
    del K r (i,1) (del K r (i,0) (gen K r (j,0) * gen K r (j,1) * x)) =
      gen K r (j,0) * gen K r (j,1) * del K r (i,1) (del K r (i,0) x) +
        if i = j then x - ∑ b : Fin 2, gen K r (i,b) * del K r (i,b) x else 0 := by
  by_cases h : i = j
  · subst j
    simp [mul_assoc, drop_gen, Fin.sum_univ_two, mul_sub]
    abel
  · simp [mul_assoc, drop_gen, h]

theorem comm (x : Ext K r) :
    lower K r (form K r * x) =
      form K r * lower K r x + (r : K) • x - count K r x := by
  have he (i : Fin r) :
      del K r (i,1) (del K r (i,0) (form K r * x)) =
        form K r * del K r (i,1) (del K r (i,0) x) +
          (x - ∑ b : Fin 2, gen K r (i,b) * del K r (i,b) x) := by
    simp only [form, Finset.sum_mul, map_sum, pair_comm, sum_add_distrib]
    simp
  simp only [lower, LinearMap.sum_apply, LinearMap.comp_apply, he]
  rw [sum_add_distrib, ← Finset.mul_sum, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, Nat.cast_smul_eq_nsmul, count, Fintype.sum_prod_type, add_sub_assoc]

private theorem gen_mem_succ{m : ℕ} {x : Ext K r} (i : Idx r) (hx : x ∈ part K r m) :
    gen K r i * x ∈ part K r (m+1) := by
  unfold part at *
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨v, rfl⟩ := h
    refine Submodule.subset_span ⟨Fin.cons i v, ?_⟩
    dsimp only
    rw [List.ofFn_succ, List.prod_cons]
    rfl
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ h g => rw [mul_add]; exact Submodule.add_mem _ h g
  | smul c x _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h

theorem raised {m : ℕ} {x : Ext K r} (hx : x ∈ part K r m) :
    form K r * x ∈ part K r (m+2) := by
  rw [form, Finset.sum_mul]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [mul_assoc]
  exact gen_mem_succ K r _ (gen_mem_succ K r _ hx)

private theorem degree_induction (P : ℕ → Ext K r → Prop)
    (one : P 0 1)
    (step : ∀ n i y, y ∈ part K r n → P n y → P (n+1) (gen K r i * y))
    (zero : ∀ n, P n 0)
    (add : ∀ n y z, P n y → P n z → P n (y+z))
    (smul : ∀ n (c : K) y, P n y → P n (c • y))
    {m : ℕ} {x : Ext K r} (hx : x ∈ part K r m) : P m x := by
  unfold part at hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨v, rfl⟩ := h
    induction m with
    | zero => simpa using one
    | succ m ih =>
      dsimp only
      rw [List.ofFn_succ, List.prod_cons]
      refine step m (v 0) _ ?_ (ih fun i => v i.succ)
      exact Submodule.subset_span ⟨fun i => v i.succ, rfl⟩
  | zero => exact zero m
  | add x y _ _ h g => exact add m x y h g
  | smul c x _ h => exact smul m c x h

private theorem del_unit (i : Idx r) : del K r i 1 = 0 :=
  CliffordAlgebra.contractLeft_one _ _


theorem counted {m : ℕ} {x : Ext K r} (hx : x ∈ part K r m) :
    count K r x = (m : K) • x := by
  refine degree_induction K r (fun n y => count K r y = (n : K) • y) ?_ ?_ ?_ ?_ ?_ hx
  · simp [count, del_unit]
  · intro n j y _ ih
    calc
      count K r (gen K r j * y) =
          ∑ i, ((if i = j then gen K r j * y else 0) +
            gen K r j * (gen K r i * del K r i y)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hswap : gen K r i * gen K r j = -(gen K r j * gen K r i) :=
          eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
        rw [drop_gen K r, mul_sub, ← mul_assoc, hswap, neg_mul, mul_assoc, sub_neg_eq_add]
        by_cases h : i = j <;> simp [h]
      _ = gen K r j * y + gen K r j * count K r y := by
        simp [count, Finset.sum_add_distrib, Finset.mul_sum]
      _ = ((n+1 : ℕ) : K) • (gen K r j * y) := by
        rw [ih, mul_smul_comm, Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_comm]
  · intro n
    simp [count]
  · intro n y z h g
    rw [smul_add, ← h, ← g]
    simp [count, mul_add, Finset.sum_add_distrib]
  · intro n c y h
    rw [smul_comm (n : K) c, ← h]
    simp [count, Finset.smul_sum]

theorem lowered {m : ℕ} {x : Ext K r} (hx : x ∈ part K r m) :
    lower K r x ∈ part K r (m-2) ∧ (m < 2 → lower K r x = 0) := by
  have hd (i : Idx r) {a : ℕ} {u : Ext K r} (hu : u ∈ part K r a) :
      del K r i u ∈ part K r (a-1) ∧ (a = 0 → del K r i u = 0) := by
    refine degree_induction K r (fun n y =>
      del K r i y ∈ part K r (n-1) ∧ (n = 0 → del K r i y = 0)) ?_ ?_ ?_ ?_ ?_ hu
    · simp [del_unit]
    · intro n j y hy ih
      rw [drop_gen K r, Nat.add_sub_cancel]
      refine ⟨Submodule.sub_mem _ ?_ ?_, by simp⟩
      · split
        · exact hy
        · exact Submodule.zero_mem _
      · by_cases h : n = 0
        · rw [ih.2 h, mul_zero]
          exact Submodule.zero_mem _
        · simpa only [Nat.sub_add_cancel (Nat.pos_of_ne_zero h)] using gen_mem_succ K r j ih.1
    · intro n
      simp
    · intro n y z h g
      rw [map_add]
      exact ⟨Submodule.add_mem _ h.1 g.1, fun e => by rw [h.2 e, g.2 e, add_zero]⟩
    · intro n c y h
      rw [map_smul]
      exact ⟨Submodule.smul_mem _ c h.1, fun e => by rw [h.2 e, smul_zero]⟩
  have h (i : Fin r) := hd (i,1) (hd (i,0) hx).1
  rw [lower, LinearMap.sum_apply]
  simp only [LinearMap.comp_apply]
  refine ⟨Submodule.sum_mem _ fun i _ => ?_, fun hm => Finset.sum_eq_zero fun i _ => ?_⟩
  · simpa only [Nat.sub_sub] using (h i).1
  · exact (h i).2 (by omega)

theorem part_rank (m : ℕ) :
    Module.finrank K ↥(part K r m) = (2*r).choose m := by
  let b := Pi.basisFun K (Idx r)
  have hb (v : Fin m → Idx r) :
      (List.ofFn fun j => gen K r (v j)).prod = ExteriorAlgebra.ιMulti K m (b ∘ v) := by
    simp only [ExteriorAlgebra.ιMulti_apply, Function.comp_apply, b, Pi.basisFun_apply, gen]
  have hp : part K r m = ⋀[K]^m (Space K r) := by
    rw [part, ← exteriorPower.ιMulti_span_fixedDegree_of_span_eq_top K m (Space K r) b.span_eq]
    apply congrArg (Submodule.span K)
    apply Set.ext
    intro z
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨b ∘ v, ?_, (hb v).symm⟩
      rintro _ ⟨j, rfl⟩
      exact ⟨v j, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      have h (j : Fin m) : ∃ i, b i = a j := ha (Set.mem_range_self j)
      choose v hv using h
      have h' : b ∘ v = a := funext hv
      exact ⟨v, (hb v).trans (congrArg (ExteriorAlgebra.ιMulti K m) h')⟩
  rw [hp, exteriorPower.finrank_eq]
  simp [Space, Idx, Nat.mul_comm]

private theorem raise_aux (j : ℕ) {m : ℕ} {x : Ext K r} (hx : x ∈ part K r m) :
    lower K r (form K r ^ (j+1) * x) =
      form K r ^ (j+1) * lower K r x +
        (((j : K)+1) * ((r : K)-m-j)) • (form K r ^ j * x) := by
  induction j generalizing m x with
  | zero =>
    simp only [pow_one, pow_zero, one_mul, Nat.cast_zero, zero_add, sub_zero, comm, counted K r hx]
    rw [sub_smul, add_sub_assoc]
  | succ j ih =>
    rw [pow_succ _ (j+1), mul_assoc, ih (raised K r hx), comm, counted K r hx]
    rw [mul_sub, mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc, ← mul_assoc, ← pow_succ _ j]
    push_cast
    module

/-- Injectivity up to the middle of the symplectic string, by descent on m+j. -/
theorem raise_inj [CharZero K] (m j : ℕ) (hm : m+j ≤ r) {x : Ext K r}
    (hx : x ∈ part K r m) (h : form K r ^ j * x = 0) : x = 0 := by
  induction w : m+j using Nat.strong_induction_on generalizing m j x with
  | ind w ih =>
    cases j with
    | zero => simpa using h
    | succ j =>
      have rel := raise_aux K r j hx
      rw [h, map_zero] at rel
      have low : lower K r x = 0 := by
        rcases lt_or_ge m 2 with hsmall | hbig
        · exact (lowered K r hx).2 hsmall
        apply ih (m-2+(j+2)) (by omega) (m-2) (j+2) (by omega) (lowered K r hx).1 _ rfl
        have hh := congrArg (fun y => form K r * y) rel
        rw [mul_zero, mul_add, mul_smul_comm, ← mul_assoc, ← mul_assoc,
          ← pow_succ', ← pow_succ', h, smul_zero, add_zero] at hh
        exact hh.symm
      have hn : ((j : K)+1) * ((r : K)-m-j) ≠ 0 := by
        refine mul_ne_zero ?_ (sub_ne_zero.mpr ?_)
        · exact_mod_cast Nat.succ_ne_zero j
        · rw [Ne, sub_eq_iff_eq_add]
          exact_mod_cast (show r ≠ j+m by omega)
      rw [low, mul_zero, zero_add] at rel
      exact ih (m+j) (by omega) m j (by omega) hx
        ((smul_eq_zero.mp rel.symm).resolve_left hn) rfl

theorem layer_range [CharZero K] {n j : ℕ} (hj : j ∈ Icc (n-r) (n/2)) :
    layer K r n j ≤ part K r n ∧
    layer K r n (j+1) ≤ layer K r n j ∧
    Module.finrank K ↥(layer K r n j) = (2*r).choose (n-2*j) ∧
    Module.finrank K ↥(layer K r n (j+1)) =
      if 2*j+2 ≤ n then (2*r).choose (n-2*j-2) else 0 := by
  obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
  have hdeg : 2*j ≤ n := by omega
  have hrank (i : ℕ) (hi : 2*i ≤ n) (hle : n-r ≤ i) :
      Module.finrank K ↥(layer K r n i) = (2*r).choose (n-2*i) := by
    let P := part K r (n-2*i)
    let f : P →ₗ[K] Ext K r := (LinearMap.mulLeft K (form K r ^ i)).comp P.subtype
    have him : layer K r n i = LinearMap.range f := by
      apply le_antisymm
      · apply Submodule.span_le.mpr
        rintro z ⟨_, y, hy, rfl⟩
        exact ⟨⟨y, hy⟩, rfl⟩
      · rintro z ⟨y, rfl⟩
        exact Submodule.subset_span ⟨hi, y, y.property, rfl⟩
    have hinj : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext
      apply sub_eq_zero.mp
      apply raise_inj K r (n-2*i) i (by omega) (P.sub_mem x.property y.property)
      rw [mul_sub]
      exact sub_eq_zero.mpr hxy
    rw [him, LinearMap.finrank_range_of_inj hinj]
    exact part_rank K r (n-2*i)
  refine ⟨?_, ?_, hrank j hdeg hj₁, ?_⟩
  · apply Submodule.span_le.mpr
    rintro z ⟨_, y, hy, rfl⟩
    have hpow (i : ℕ) : form K r ^ i * y ∈ part K r (n-2*j+2*i) := by
      induction i with
      | zero => simpa using hy
      | succ i ih =>
        rw [pow_succ', mul_assoc, show n-2*j+2*(i+1) = n-2*j+2*i+2 by omega]
        exact raised K r ih
    have hz := hpow j
    rw [Nat.sub_add_cancel hdeg] at hz
    exact hz
  · apply Submodule.span_le.mpr
    rintro z ⟨hi, y, hy, rfl⟩
    apply Submodule.subset_span
    refine ⟨hdeg, form K r * y, ?_, ?_⟩
    · rw [show n-2*j = n-2*(j+1)+2 by omega]
      exact raised K r hy
    · rw [pow_succ, mul_assoc]
  · split_ifs with hi
    · rw [hrank (j+1) (by omega) (by omega), show n-2*(j+1) = n-2*j-2 by omega]
    · have hzero : layer K r n (j+1) = ⊥ := by
        simp [layer, show ¬ 2*(j+1) ≤ n by omega]
      rw [hzero, finrank_bot]

theorem frames {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    {W V : Submodule K E} (hV : V ≤ W) {b : ℕ}
    (hb : b = Module.finrank K W - Module.finrank K V) :
    ∃ z : Fin b → E, (∀ l, z l ∈ W) ∧
      ∀ l, ∃ f : Module.Dual K E, (∀ v ∈ V, f v = 0) ∧
        ∀ l', f (z l') = if l' = l then 1 else 0 := by
  let S := V.submoduleOf W
  have hs : finrank K S = finrank K V :=
    (Submodule.submoduleOfEquivOfLe hV).finrank_eq
  have hd : finrank K (↥W ⧸ S) = b := by
    rw [hb, ← hs, ← S.finrank_quotient_add_finrank, Nat.add_sub_cancel]
  let e := finBasisOfFinrankEq K (↥W ⧸ S) hd
  choose y hy using fun i => S.mkQ_surjective (e i)
  obtain ⟨T, hT⟩ := W.exists_isCompl
  refine ⟨fun i => y i, fun i => (y i).property, fun i => ?_⟩
  refine ⟨(e.coord i).comp (S.mkQ.comp (W.projectionOnto T hT)), ?_, ?_⟩
  · intro v hv
    let u : W := ⟨v, hV hv⟩
    have hu : S.mkQ u = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hv
    change e.coord i (S.mkQ (W.projectionOnto T hT (u : E))) = 0
    rw [Submodule.projectionOnto_apply_left, hu, map_zero]
  · intro j
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.projectionOnto_apply_left,
      hy, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]

theorem detected {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    {A : Type} [Fintype A] (l : A → ℕ) (x : A → E)
    (h : ∀ a, ∃ f : Module.Dual K E,
      ∀ b, l b ≤ l a → f (x b) = if b = a then 1 else 0) :
    Fintype.card A ≤ Module.finrank K E := by
  suffices hi : LinearIndependent K x from hi.fintype_card_le_finrank
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c hc i
  by_contra hi
  let s := univ.filter fun a => c a ≠ 0
  have mem (a : A) : a ∈ s ↔ c a ≠ 0 := by simp [s]
  obtain ⟨a, ha, hmax⟩ := exists_max_image s l ⟨i, (mem i).mpr hi⟩
  obtain ⟨f, hf⟩ := h a
  have hsum := congrArg f hc
  rw [map_sum, map_zero, sum_eq_single a] at hsum
  · apply (mem a).mp ha
    simpa [map_smul, hf a le_rfl] using hsum
  · intro b _ hba
    by_cases hb : c b = 0
    · simp [hb]
    · rw [map_smul, hf b (hmax b ((mem b).mpr hb)), ite_eq_right hba, smul_zero]
  · simp

/-- Triangular detection through quotient frames, with a variable number
of coordinates per step of the filtration. -/
theorem filtered_rank {E M X : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M] [AddCommGroup X] [Module K X]
    (P : Submodule K E) (W : ℕ → Submodule K E) (S : Finset ℕ)
    (d prim : ℕ → ℕ) (t : ℕ)
    (Y Z : ℕ → Type) [∀ j, AddCommGroup (Y j)] [∀ j, Module K (Y j)]
    [∀ j, AddCommGroup (Z j)] [∀ j, Module K (Z j)]
    (u : M →ₗ[K] X) (top : ∀ j, (Fin (d j) → M) →ₗ[K] Y j)
    (red : ∀ j, Y j →ₗ[K] Z j) (ev : ∀ j, Fin t → E →ₗ[K] Y j)
    (hw : ∀ j ∈ S, W j ≤ P ∧ W (j+1) ≤ W j ∧
      prim j = Module.finrank K (W j) - Module.finrank K (W (j+1)))
    (ht : ∀ j ∈ S, LinearMap.range (top j) = LinearMap.ker (red j))
    (hr : ∀ j ∈ S, ∀ i : Fin t, ∀ z ∈ W j, red j (ev j i z) = 0)
    (hd : ∀ k ∈ S, ∀ (i : Fin t) (f : Module.Dual K E) (h : Fin (d k) → K),
      (∀ z ∈ W (k+1), f z = 0) →
      ∃ (a : Module.Dual K X) (q : ∀ j, Y j →ₗ[K] (Fin (d j) → K)),
        (∀ j ∈ S, j ≤ k → ∀ (y : Fin (d j) → M) (l : Fin (d j)), q j (top j y) l = a (u (y l))) ∧
        (∀ j ∈ S, j < k → ∀ l : Fin t, ∀ z ∈ P, q j (ev j l z) = 0) ∧
        ∀ l, ∀ z ∈ P, q k (ev k l z) = if l = i then f z • h else 0) :
    t * ∑ j ∈ S, d j * prim j ≤ Module.finrank K ↥(LinearMap.range u) := by
  have fr (j : ↥S) := frames K (hw j j.property).2.1 (hw j j.property).2.2
  choose z hz dual using fr
  have lift (j : ↥S) (i : Fin t) (m : Fin (prim j.1)) :
      ∃ y, top j y = ev j i (z j m) := by
    change ev j i (z j m) ∈ LinearMap.range (top j)
    rw [ht j j.property]
    exact hr j j.property i _ (hz j m)
  choose y hy using lift
  let A := Σ j : ↥S, Fin t × Fin (d j.1) × Fin (prim j.1)
  let x : A → LinearMap.range u := fun a =>
    u.rangeRestrict (y a.1 a.2.1 a.2.2.2 a.2.2.1)
  have hA : Fintype.card A = t * ∑ j ∈ S, d j * prim j := by
    simp only [A, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
      Finset.mul_sum]
    exact Finset.sum_coe_sort S (fun j => t * (d j * prim j))
  rw [← hA]
  apply detected K (fun a : A => a.1.1) x
  rintro ⟨k, i, l, m⟩
  obtain ⟨f, hf, hfm⟩ := dual k m
  obtain ⟨a, q, ha, hq, hk⟩ := hd k k.property i f (Pi.single l 1) hf
  refine ⟨a.comp (LinearMap.range u).subtype, ?_⟩
  rintro ⟨j, i', l', m'⟩ hj
  change j.1 ≤ k.1 at hj
  change a (u (y j i' m' l')) = _
  rw [← ha j j.property hj, hy]
  have hmem := (hw j j.property).1 (hz j m')
  rcases lt_or_eq_of_le hj with lt|eq
  · have ne : j ≠ k := fun e => lt.ne (congrArg Subtype.val e)
    rw [hq j j.property lt i' _ hmem]
    simp [A, ne]
  · have e : j = k := Subtype.ext eq
    subst j
    rw [hk i' _ hmem, hfm]
    by_cases hi : i' = i <;> by_cases hm : m' = m <;>
      simp [A, hi, hm, Pi.single_apply]

end
end SymplecticRank

open SymplecticRank

theorem Conjectures.LanglandsBridges.ConfigurationArtinResidueRankBounds : (by
  classical
  exact
    ∀ (K : Type) [Field K] [CharZero K] (g n t : ℕ), 1 < g →
      let w := 2 * g - 2
      let r := 124 * w
      let b := 2 * r
      let J := Fin r × Fin 2
      let V := J → K
      let E := ExteriorAlgebra K V
      let e := fun j : J => ExteriorAlgebra.ι K (Pi.single j (1 : K) : V)
      let L : E := ∑ i : Fin r, e (i,0) * e (i,1)
      let piece := fun m : ℕ => Submodule.span K
        (Set.range fun v : Fin m → J => (List.ofFn fun j => e (v j)).prod)
      let W := fun j : ℕ => Submodule.span K {z : E |
        2 * j ≤ n ∧ ∃ y ∈ piece (n - 2 * j), z = L ^ j * y}
      let S := Finset.Icc (n - r) (n / 2)
      let d := fun j : ℕ => Nat.choose (2 * g - 1 + j) j
      let U := fun j : ℕ => Fin (d j)
      let prim := fun j : ℕ =>
        Nat.choose b (n - 2 * j) -
          (if 2 * j + 2 ≤ n then Nat.choose b (n - 2 * j - 2) else 0)
      30 * w < n → n ≤ b →
      ∀ (M Q X : Type) [AddCommGroup M] [Module K M] [FiniteDimensional K M]
        [AddCommGroup Q] [Module K Q] [FiniteDimensional K Q]
        [AddCommGroup X] [Module K X]
        (Y Z : ℕ → Type)
        [∀ j, AddCommGroup (Y j)] [∀ j, Module K (Y j)]
        [∀ j, AddCommGroup (Z j)] [∀ j, Module K (Z j)]
        (p : M →ₗ[K] Q) (v : Q →ₗ[K] X) (u : M →ₗ[K] X)
        (top : ∀ j, (U j → M) →ₗ[K] Y j)
        (red : ∀ j, Y j →ₗ[K] Z j)
        (eval : ∀ j, Fin t → E →ₗ[K] Y j),
        v.comp p = u →
        (∀ j ∈ S, LinearMap.range (top j) = LinearMap.ker (red j)) →
        (∀ j ∈ S, ∀ i : Fin t, ∀ z ∈ W j, red j (eval j i z) = 0) →
        (∀ k ∈ S, ∀ (i : Fin t) (f : Module.Dual K E) (h : U k → K),
          (∀ z ∈ W (k + 1), f z = 0) →
          ∃ (a : Module.Dual K X) (q : ∀ j, Y j →ₗ[K] (U j → K)),
            (∀ j ∈ S, j ≤ k → ∀ (y : U j → M) (l : U j),
              q j (top j y) l = a (u (y l))) ∧
            (∀ j ∈ S, j < k → ∀ l : Fin t, ∀ z ∈ piece n, q j (eval j l z) = 0) ∧
            (∀ l, ∀ z ∈ piece n,
              q k (eval k l z) = if l = i then f z • h else 0)) →
        let B := t * ∑ j ∈ S, d j * prim j
        B ≤ Module.finrank K M ∧ B ≤ Module.finrank K Q ∧
        B ≤ Module.finrank K ↥(LinearMap.range u) ∧
        B ≤ Module.finrank K ↥(LinearMap.range v) ∧
        (n = b → B = t * Nat.choose (2 * g - 1 + r) r)) := by
  classical
  intro K _ _ g n t _ w r b J V E e L piece W S d U prim _ _
    M Q X _ _ _ _ _ _ _ _ Y Z _ _ _ _ p v u top red eval hvu ht hr hd B
  have hw : ∀ j ∈ S, W j ≤ piece n ∧ W (j+1) ≤ W j ∧
      prim j = Module.finrank K (W j) - Module.finrank K (W (j+1)) := by
    intro j hj
    obtain ⟨h, h', hj₀, hj₁⟩ := layer_range K r (n := n) (j := j) hj
    refine ⟨h, h', ?_⟩
    change prim j = Module.finrank K (layer K r n j) - Module.finrank K (layer K r n (j+1))
    rw [hj₀, hj₁]
  let : FiniteDimensional K (ExteriorAlgebra K (J → K)) :=
    Module.Finite.of_basis ((Pi.basisFun K J).reindex (Fintype.equivFin J)).ExteriorAlgebra
  have hu : B ≤ Module.finrank K (LinearMap.range u) :=
    filtered_rank K (piece n) W S d prim t Y Z u top red eval hw ht hr hd
  have hv : B ≤ Module.finrank K (LinearMap.range v) := by
    apply hu.trans
    apply Submodule.finrank_mono
    rw [← hvu]
    exact LinearMap.range_comp_le_range p v
  refine ⟨hu.trans u.finrank_range_le, hv.trans v.finrank_range_le, hu, hv, ?_⟩
  intro hn
  have he : n = 2*r := hn
  have hs : S = {r} := by
    ext i
    simp only [S, Finset.mem_Icc, Finset.mem_singleton]
    omega
  have hp : prim r = 1 := by
    dsimp only [prim]
    rw [show n-2*r = 0 by omega, ite_eq_right (by omega), Nat.choose_zero_right, Nat.sub_zero]
  dsimp only [B]
  rw [hs, Finset.sum_singleton, hp, mul_one]
