import Mathlib

open scoped Pointwise
open Module

namespace Axis100

variable {p : ℕ} [Fact p.Prime]

theorem freeCard {M : Type} [AddCommGroup M] [Module ℤ_[p] M]
    {ι : Type} [Fintype ι] (b : Basis ι ℤ_[p] M) (k : ℕ)
    (N : Submodule ℤ_[p] M) (h : ∀ x, x ∈ N ↔ ∃ y : M, (p : ℤ_[p])^k • y = x) :
    Nat.card (M ⧸ N) = p ^ (k * Fintype.card ι) := by
  let e := b.equivFun
  let r : ℤ_[p] →+* ZMod (p^k) := PadicInt.toZModPow k
  let f := fun x : M => fun i => r (e x i)
  have hf : Function.Surjective f := by
    intro z
    choose w hw using fun i => ZMod.ringHom_surjective r (z i)
    exact ⟨e.symm w, by funext i; simp [f, hw]⟩
  have he : ∀ x y, f x = f y ↔ (Submodule.Quotient.mk x : M ⧸ N) =
      Submodule.Quotient.mk y := by
    intro x y
    rw [Submodule.Quotient.eq, h, funext_iff]
    have aux (i : ι) : f x i = f y i ↔ (p : ℤ_[p])^k ∣ e (x-y) i := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
      simp only [map_sub, Pi.sub_apply, sub_eq_zero]
      rfl
    simp_rw [aux]
    constructor
    · intro hx
      choose w hw using hx
      refine ⟨e.symm w, e.injective ?_⟩
      rw [map_smul, LinearEquiv.apply_symm_apply]
      exact funext fun i => (hw i).symm
    · rintro ⟨w, hw⟩ i
      rw [← hw, map_smul]
      exact ⟨e w i, rfl⟩
  let g : M ⧸ N → ι → ZMod (p^k) := Quotient.lift f (fun x y hxy => (he x y).mpr (Quotient.sound hxy))
  have hg : Function.Bijective g := by
    constructor
    · intro x y
      induction x, y using Quotient.inductionOn₂ with
      | _ x y => exact (he x y).mp
    · intro z
      obtain ⟨w, hw⟩ := hf z
      exact ⟨Submodule.Quotient.mk w, hw⟩
  rw [Nat.card_congr (Equiv.ofBijective g hg), Nat.card_fun, Nat.card_eq_fintype_card,
    ZMod.card, Nat.card_eq_fintype_card, pow_mul]

variable {E : Type} [AddCommGroup E] [Module ℚ_[p] E] [Module ℤ_[p] E]
  [IsScalarTower ℤ_[p] ℚ_[p] E]

noncomputable def dil (z : ℚ_[p]) (M : Submodule ℤ_[p] E) :=
  M.map (z • (LinearMap.id : E →ₗ[ℤ_[p]] E))

theorem memDil (z : ℚ_[p]) (M : Submodule ℤ_[p] E) (x : E) :
    x ∈ dil z M ↔ ∃ y ∈ M, z • y = x := Iff.rfl

theorem basisDil {ι : Type} [Fintype ι] (M : Submodule ℤ_[p] E)
    (b : Basis ι ℤ_[p] M) (k : ℕ) :
    let D := dil (((p : ℚ_[p])^k)⁻¹) M
    Nonempty (Basis ι ℤ_[p] D) := by
  intro D
  let z := (p : ℚ_[p])^k
  have hz : z ≠ 0 := by exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  let f : M →ₗ[ℤ_[p]] D :=
    (z⁻¹ • M.subtype).codRestrict D (fun x => ⟨x, x.property, rfl⟩)
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have he : z⁻¹ • (x : E) = z⁻¹ • (y : E) := congrArg Subtype.val h
      exact Subtype.ext (by simpa [smul_smul, hz] using congrArg (z • ·) he)
    · rintro ⟨x, y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  exact ⟨b.map (LinearEquiv.ofBijective f hf)⟩

open MeasureTheory

noncomputable def count (p : ℕ) (s t : ℝ) := Nat.card {j : ℕ // (p : ℝ)^j*t < s}

theorem threshold {s t : ℝ} (ht : 0 < t) (j : ℕ) :
    j < count p s t ↔ (p : ℝ)^j*t < s := by
  classical
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have ex : ∃ m : ℕ, s ≤ (p : ℝ)^m*t := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (s/t) hp
    exact ⟨m, ((div_lt_iff₀ ht).mp hm).le⟩
  have h (i : ℕ) : i < Nat.find ex ↔ (p : ℝ)^i*t < s := by
    constructor
    · exact fun h => lt_of_not_ge (Nat.find_min ex h)
    · intro hi
      by_contra! hn
      exact hi.not_ge ((Nat.find_spec ex).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp.le hn) ht.le))
  have eq : {i : ℕ | (p : ℝ)^i*t < s} = Set.Iio (Nat.find ex) :=
    Set.ext fun i => (h i).symm
  change j < Nat.card (↥{i : ℕ | (p : ℝ)^i*t < s}) ↔ _
  rw [eq, Nat.card_eq_fintype_card, Fintype.card_Iio, Nat.card_Iio]
  exact h j

theorem fullBasis {n : ℕ} (M : Submodule ℤ_[p] (Fin n → ℚ_[p]))
    (fg : M.FG) (h : ∀ i, (2 : ℚ_[p]) • (Pi.single i 1 : Fin n → ℚ_[p]) ∈ M) :
    Nonempty (Basis (Fin n) ℤ_[p] M) := by
  have lat := Submodule.IsLattice.of_fg ℚ_[p] fg
  have top : Submodule.span ℚ_[p] (M : Set (Fin n → ℚ_[p])) = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun ℚ_[p] (Fin n)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hi := Submodule.smul_mem (Submodule.span ℚ_[p] (M : Set (Fin n → ℚ_[p])))
      (2 : ℚ_[p])⁻¹ (Submodule.subset_span (h i))
    simpa [smul_smul, Pi.basisFun_apply] using hi
  have dim := Submodule.IsLattice.finrank_span_eq_finrank ℚ_[p] M
  rw [top, finrank_top, finrank_pi, Fintype.card_fin] at dim
  obtain ⟨b, _⟩ := Submodule.IsLattice.exists_basis_linearIndependent ℚ_[p] M
  exact ⟨b.reindex (finCongr dim.symm)⟩

noncomputable def step (j : ℕ) (M : Submodule ℤ_[p] E) := dil (((p : ℚ_[p])^j)⁻¹) M

theorem stepMem (j : ℕ) (M : Submodule ℤ_[p] E) (x : E) :
    x ∈ step j M ↔ (p : ℚ_[p])^j • x ∈ M := by
  have hz : (p : ℚ_[p])^j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  constructor
  · rintro ⟨y, hy, rfl⟩
    change (p : ℚ_[p])^j • (((p : ℚ_[p])^j)⁻¹ • y) ∈ M
    simpa [smul_smul, hz] using hy
  · intro h
    exact ⟨_, h, inv_smul_smul₀ hz x⟩

theorem pMem {M : Submodule ℤ_[p] E} {x : E} (hx : x ∈ M) : (p : ℚ_[p]) • x ∈ M := by
  simpa only [← IsScalarTower.algebraMap_smul ℚ_[p] (p : ℤ_[p]), map_natCast] using
    M.smul_mem (p : ℤ_[p]) hx

theorem steps {i j : ℕ} {M N : Submodule ℤ_[p] E} (h : i ≤ j) (le : M ≤ N) :
    step i M ≤ step j N := by
  intro x hx
  rw [stepMem] at hx ⊢
  induction j, h using Nat.le_induction with
  | base => exact le hx
  | succ j _ ih => rw [pow_succ', mul_smul]; exact pMem ih

theorem stepSup (i : ℕ) (M N : Submodule ℤ_[p] E) :
    step i M ⊔ step i N = step i (M ⊔ N) := (Submodule.map_sup _ _ _).symm

theorem stepZero (M : Submodule ℤ_[p] E) : step 0 M = M := by
  ext x
  simp [stepMem]
theorem countMono {x y t : ℝ} (ht : 0 < t) (h : x ≤ y) : count p x t ≤ count p y t := by
  by_contra! hn
  exact (lt_irrefl (count p y t)) ((threshold ht _).mpr (((threshold ht _).mp hn).trans_le h))

theorem tick {a : ℝ} (ha : 0 < a) (j : ℕ) :
    count p a (a/(p : ℝ)^j) = j := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have eq (i : ℕ) : i < count p a (a/(p : ℝ)^j) ↔ i < j := by
    rw [threshold (by positivity), ← mul_div_assoc, div_lt_iff₀ (by positivity),
      mul_comm _ a, mul_lt_mul_iff_right₀ ha, pow_lt_pow_iff_right₀ hp]
  exact le_antisymm (le_of_not_gt fun h => (lt_irrefl j) ((eq j).mp h))
    (le_of_not_gt fun h => (lt_irrefl _) ((eq _).mpr h))

noncomputable def rk (M N : Submodule ℤ_[p] E) :=
  Nat.log p (Nat.card (↥M ⧸ N.comap M.subtype))

variable {V : Type} [AddCommGroup V] [Module ℚ_[2] V] [Module ℤ_[2] V]
  [IsScalarTower ℤ_[2] ℚ_[2] V]

noncomputable def idx (M N : Submodule ℤ_[2] V) :=
  Nat.card (↥M ⧸ N.comap M.subtype)

omit [Module ℚ_[2] V] [IsScalarTower ℤ_[2] ℚ_[2] V] in
theorem tower {M N K : Submodule ℤ_[2] V} (h : K ≤ N) (g : N ≤ M) :
    idx N K * idx M N = idx M K :=
  AddSubgroup.relIndex_mul_relIndex K.toAddSubgroup N.toAddSubgroup M.toAddSubgroup h g

omit [Module ℚ_[2] V] [IsScalarTower ℤ_[2] ℚ_[2] V] in
theorem cyclic {M K : Submodule ℤ_[2] V} {v : V} (hv : v ∈ M)
    (hd : (2 : ℤ_[2]) • v ∈ K) (h : M ≤ Submodule.span ℤ_[2] {v} ⊔ K) :
    idx M K ≤ 2 := by
  let r : ℤ_[2] →+* ZMod (2^1) := PadicInt.toZModPow 1
  choose w hw using fun i => ZMod.ringHom_surjective r i
  let f := fun i => Submodule.Quotient.mk (p := K.comap M.subtype) (w i • (⟨v,hv⟩ : M))
  have sur : Function.Surjective f := by
    intro q
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨u,hu,y,hy,he⟩ := Submodule.mem_sup.mp (h x.property)
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu
    refine ⟨r a, (Submodule.Quotient.eq _).mpr ?_⟩
    change w (r a) • v - (x : V) ∈ K
    have dv : (2 : ℤ_[2])^1 ∣ w (r a) - a := by
      change (↑(2:ℕ) : ℤ_[2])^1 ∣ _
      rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
      exact (map_sub r _ _).trans (sub_eq_zero.mpr (hw _))
    obtain ⟨b,hb⟩ := dv
    rw [← he, ← sub_sub, ← sub_smul, hb, pow_one, mul_comm, mul_smul]
    exact K.sub_mem (K.smul_mem b hd) hy
  simpa [idx, Nat.card_eq_fintype_card, ZMod.card] using Nat.card_le_card_of_surjective f sur

noncomputable def dbl (M : Submodule ℤ_[2] V) := dil (2 : ℚ_[2]) M

theorem doubleCard {n : ℕ} (M : Submodule ℤ_[2] V) (b : Basis (Fin n) ℤ_[2] M) :
    idx M (dbl M) = 2^n := by
  unfold idx
  rw [freeCard b 1, one_mul, Fintype.card_fin]
  intro x
  constructor
  · rintro ⟨y, hy, he⟩
    refine ⟨⟨y,hy⟩, Subtype.ext ?_⟩
    change (↑(2:ℕ) : ℤ_[2])^1 • y = (x : V)
    rw [pow_one, ← IsScalarTower.algebraMap_smul ℚ_[2], map_natCast]
    exact he
  · rintro ⟨y, rfl⟩
    refine ⟨y, y.property, ?_⟩
    change (2 : ℚ_[2]) • (y : V) = (↑(2:ℕ) : ℤ_[2])^1 • (y : V)
    rw [pow_one, ← IsScalarTower.algebraMap_smul ℚ_[2] (↑(2:ℕ) : ℤ_[2]), map_natCast]
    norm_num

theorem scaleIdx (M N : Submodule ℤ_[2] V) {z : ℚ_[2]} (hz : z ≠ 0) :
    idx (dil z M) (dil z N) = idx M N := by
  let f := (z • (LinearMap.id : V →ₗ[ℤ_[2]] V)).toAddMonoidHom
  have hf : Function.Injective f := by
    intro x y h
    change z • x = z • y at h
    simpa [hz] using congrArg (z⁻¹ • ·) h
  change (dil z N).toAddSubgroup.relIndex (dil z M).toAddSubgroup = N.toAddSubgroup.relIndex M.toAddSubgroup
  have aux (A : Submodule ℤ_[2] V) : (dil z A).toAddSubgroup = A.toAddSubgroup.map f := by ext x; rfl
  rw [aux, aux]
  exact AddSubgroup.relIndex_map_map_of_injective N.toAddSubgroup M.toAddSubgroup hf

theorem dblStep (M : Submodule ℤ_[2] V) (i : ℕ) :
    dbl (step (i+1) M) = step i M := by
  ext x
  rw [dbl, memDil, stepMem]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [stepMem, pow_succ, mul_smul] at hy
    exact hy
  · intro h
    refine ⟨(2 : ℚ_[2])⁻¹ • x, ?_, smul_inv_smul₀ (by norm_num) _⟩
    rw [stepMem, pow_succ, mul_smul]
    norm_num at h ⊢
    simpa using h

theorem slide {M N : Submodule ℤ_[2] V} (h : dbl M ≤ N) (i : ℕ) :
    step i M ≤ step (i+1) N := by
  intro x hx
  rw [stepMem, pow_succ', mul_smul]
  exact h ⟨_, (stepMem _ _ _).mp hx, rfl⟩

theorem chainCard (M N : Submodule ℤ_[2] V) (b : Basis (Fin 2) ℤ_[2] M)
    (hn : N ≤ M) (hd : dbl M ≤ N) (u : idx M N ≤ 2) (v : idx N (dbl M) ≤ 2)
    {i j : ℕ} (h : i ≤ j) (g : j ≤ i+1) :
    idx (step i M ⊔ step j N) M = 2^(i+j) := by
  have a := tower hd hn
  rw [doubleCard M b] at a
  have hv : idx N (dbl M) = 2 := by
    nlinarith
  have base (k : ℕ) : idx (step k M) M = 2^(k+k) := by
    induction k with
    | zero => rw [stepZero]; change M.toAddSubgroup.relIndex M.toAddSubgroup = _; simp
    | succ k ih =>
      have le : M ≤ step k M := by
        simpa [stepZero] using steps (M := M) (N := M) (Nat.zero_le k) le_rfl
      have t := tower le (steps (Nat.le_succ k) le_rfl)
      obtain ⟨c⟩ := basisDil M b (k+1)
      have e := doubleCard (step (k+1) M) c
      rw [dblStep] at e
      rw [← t, ih, e, ← pow_add]
      congr 1
      omega
  rcases h.eq_or_lt with rfl | lt
  · rw [sup_eq_left.mpr (steps le_rfl hn), base]
  · have eq : j = i+1 := by omega
    subst j
    have le : M ≤ step i M := by
      simpa [stepZero] using steps (M := M) (N := M) (Nat.zero_le i) le_rfl
    have e : idx (step (i+1) N) (step i M) = 2 := by
      rw [← scaleIdx _ _ (show (2:ℚ_[2]) ≠ 0 by norm_num)]
      change idx (dbl _) (dbl _) = _
      rw [dblStep]
      have comm : dbl (step i M) = step i (dbl M) := by
        unfold dbl step dil
        rw [← Submodule.map_comp, ← Submodule.map_comp]
        congr 1
        ext x
        simp [smul_smul, mul_comm]
      rw [comm]
      exact (scaleIdx N (dbl M) (inv_ne_zero (pow_ne_zero _ (by norm_num)))).trans hv
    rw [sup_eq_right.mpr (slide hd i), ← tower le (slide hd i), base, e, ← pow_succ, ← Nat.add_assoc]
theorem twoBounds (e : Fin 2 → V) :
    let Z := Submodule.span ℤ_[2] (Set.range e)
    let B := Submodule.span ℤ_[2]
      {v : V | ∃ i j, i ≠ j ∧ (v = e i - e j ∨ v = e i + e j)}
    B ≤ Z ∧ dbl Z ≤ B ∧ idx Z B ≤ 2 ∧ idx B (dbl Z) ≤ 2 := by
  intro Z B
  have ez (i) : e i ∈ Z := Submodule.subset_span (Set.mem_range_self i)
  have bz : B ≤ Z := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,j,_,rfl|rfl⟩
    · exact Z.sub_mem (ez i) (ez j)
    · exact Z.add_mem (ez i) (ez j)
  have d (i j) (h : i ≠ j) : e i - e j ∈ B :=
    Submodule.subset_span ⟨i,j,h,Or.inl rfl⟩
  have s (i j) (h : i ≠ j) : e i + e j ∈ B :=
    Submodule.subset_span ⟨i,j,h,Or.inr rfl⟩
  have t (i) : (2:ℚ_[2]) • e i ∈ B := by
    obtain ⟨j,hj⟩ := exists_ne i
    rw [two_smul, show e i + e i = (e i - e j) + (e j + e i) by abel]
    exact B.add_mem (d i j hj.symm) (s j i hj)
  have db : dbl Z ≤ B := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact t i
  refine ⟨bz,db,cyclic (ez 0) ?_ ?_,cyclic (d 0 1 (by decide)) ?_ ?_⟩
  · simpa only [two_smul] using t 0
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine Submodule.mem_sup.mpr ⟨e 0,Submodule.subset_span rfl,e i - e 0,?_,by abel⟩
    by_cases h : i = 0
    · simp [h]
    exact d _ _ h
  · exact ⟨_,bz (d 0 1 (by decide)),by change (2:ℚ_[2]) • (e 0 - e 1) = (2:ℤ_[2]) • (e 0 - e 1); simp [two_smul]⟩
  · let W := Submodule.span ℤ_[2] {e 0 - e 1} ⊔ dbl Z
    have dv : e 0 - e 1 ∈ W := Submodule.mem_sup_left (Submodule.subset_span rfl)
    have sv : e 0 + e 1 ∈ W := by
      have dy : (2:ℚ_[2]) • e 1 ∈ W := Submodule.mem_sup_right ⟨_,ez 1,rfl⟩
      rw [two_smul] at dy
      convert W.add_mem dv dy using 1
      abel
    apply Submodule.span_le.mpr
    rintro _ ⟨i,j,h,hv⟩
    fin_cases i <;> fin_cases j <;> try exact (h rfl).elim
    · rcases hv with rfl|rfl
      · exact dv
      · exact sv
    · rcases hv with rfl|rfl
      · change e 1 - e 0 ∈ W; rw [← neg_sub]; exact W.neg_mem dv
      · rw [add_comm]; exact sv

theorem jumpCard (M N : Submodule ℤ_[2] V) (b : Basis (Fin 2) ℤ_[2] M)
    (hn : N ≤ M) (hd : dbl M ≤ N) (u : idx M N ≤ 2) (v : idx N (dbl M) ≤ 2)
    {i j a c : ℕ} (h : i ≤ j) (g : j ≤ i+1)
    (ha : i+a ≤ j+c) (hc : j+c ≤ i+a+1) (ea : a ≤ 1) (ec : c ≤ 1) :
    let J := (if a = 1 then step i M else ⊥) ⊔ (if c = 1 then step j N else ⊥)
    let R := dbl (step i M ⊔ step j N)
    idx (J ⊔ R) R = 2^(a+c) := by
  intro J R
  have aux (A : Submodule ℤ_[2] V) (k l : ℕ) (hl : l ≤ 1) :
      (if l = 1 then step k A else ⊥) ⊔ dbl (step k A) = dbl (step (k+l) A) := by
    interval_cases l
    · simp
    · rw [if_pos rfl, dblStep, sup_eq_left.mpr]
      rintro _ ⟨y,hy,rfl⟩
      exact pMem hy
  have ds (A B : Submodule ℤ_[2] V) : dbl (A ⊔ B) = dbl A ⊔ dbl B :=
    Submodule.map_sup _ _ _
  have eq : J ⊔ R = dbl (step (i+a) M ⊔ step (j+c) N) := by
    unfold J R
    rw [ds, ds, sup_sup_sup_comm, aux M i a ea, aux N j c ec]
  rw [eq]
  unfold R dbl
  rw [scaleIdx _ _ (by norm_num)]
  have l : M ≤ step i M ⊔ step j N := by
    apply le_sup_of_le_left
    simpa [stepZero] using steps (M := M) (N := M) (Nat.zero_le i) le_rfl
  have t := tower l (sup_le_sup (steps (Nat.le_add_right i a) le_rfl)
    (steps (Nat.le_add_right j c) le_rfl))
  rw [chainCard M N b hn hd u v h g, chainCard M N b hn hd u v ha hc] at t
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^(i+j) by positivity)
  rw [t, ← pow_add]
  congr 1
  omega

theorem integralCount (p : ℕ) [Fact p.Prime] {s : ℝ} (hs : 0 < s) :
    (1 - 1/(p : ℝ)) * (∫ t in Set.Ioi (0 : ℝ), (count p s t : ℝ)) = s := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  let r := 1 / (p : ℝ)
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r < 1 := (div_lt_self zero_lt_one hp)
  let F := fun j : ℕ => (Set.Ioo 0 (s*r^j)).indicator (fun _ => (1 : ℝ))
  have int (j : ℕ) : Integrable (F j) := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Ioo
    exact integrableOn_const measure_Ioo_lt_top.ne
  have val (j : ℕ) : (∫ t, F j t) = s*r^j := by
    simp [F, Real.volume_real_Ioo, (mul_pos hs (pow_pos hr j)).le]
  have geom := hasSum_geometric_of_lt_one hr.le hr1
  have sn : Summable (fun j => ∫ t, ‖F j t‖) := by
    have pos (j : ℕ) (t : ℝ) : 0 ≤ F j t :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pos _ _), val] using
      (show Summable (fun j => s*r^j) from (geom.mul_left s).summable)
  have eq : (Set.Ioi (0 : ℝ)).indicator (fun t => (count p s t : ℝ)) =
      fun t => ∑' j, F j t := by
    funext t
    by_cases ht : 0 < t
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]
      have iff (j : ℕ) : t ∈ Set.Ioo 0 (s*r^j) ↔ j < count p s t := by
        rw [threshold ht, Set.mem_Ioo, and_iff_right ht]
        unfold r
        rw [div_pow, one_pow, ← mul_div_assoc, mul_one, lt_div_iff₀ (by positivity), mul_comm]
      rw [tsum_eq_sum (s := Finset.range (count p s t)) (fun j hj =>
        Set.indicator_of_notMem (mt (iff j).mp (mt Finset.mem_range.mpr hj)) _)]
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) (fun j hj =>
        Set.indicator_of_mem ((iff j).mpr (Finset.mem_range.mp hj)) _)]
      simp
    · simp [F, Set.indicator, ht]
  rw [← integral_indicator measurableSet_Ioi, eq, ← integral_tsum_of_summable_integral_norm int sn]
  simp_rw [val]
  rw [(geom.mul_left s).tsum_eq]
  change (1-r)*(s*(1-r)⁻¹) = s
  rw [mul_left_comm, mul_inv_cancel₀ (sub_ne_zero.mpr hr1.ne'), mul_one]


noncomputable def hit (s t : ℝ) : ℕ :=
  if s = (2:ℝ)^count 2 s t * t then 1 else 0

theorem closedTick {s t : ℝ} (ht : 0 < t) (j : ℕ) :
    j < count 2 s t + hit s t ↔ (2:ℝ)^j*t ≤ s := by
  have th (i : ℕ) : i < count 2 s t ↔ (2:ℝ)^i*t < s := by
    simpa using (threshold (p:=2) (s:=s) ht i)
  have l := le_of_not_gt (mt (th (count 2 s t)).mpr (lt_irrefl _))
  unfold hit
  split_ifs with e
  · rw [Nat.lt_succ_iff]
    conv_rhs => rhs; rw [e]
    rw [mul_le_mul_iff_left₀ ht, pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)]
  · rw [Nat.add_zero, th]
    refine ⟨fun h => h.le, fun h => h.lt_of_ne ?_⟩
    intro eq
    have a : j ≤ count 2 s t := by
      exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp
        ((mul_le_mul_iff_left₀ ht).mp (h.trans l))
    have b := le_of_not_gt (mt (th j).mp eq.not_lt)
    exact e (by rw [le_antisymm b a]; exact eq.symm)

theorem hitSum {s : ℝ} (hs : 0 < s) :
    HasSum (fun t : ℝ => if 0 < t then t/2*(hit s t:ℝ) else 0) s := by
  let f := fun j : ℕ => s/(2:ℝ)^j
  have tk (j) : count 2 s (f j) = j := by simpa [f] using tick (p:=2) hs j
  have inj : Function.Injective f := fun i j h => by rw [← tk i, h, tk j]
  refine (inj.hasSum_iff ?_).mp ?_
  · intro t ht
    have e : s ≠ (2:ℝ)^count 2 s t*t := fun h =>
      ht ⟨count 2 s t, (div_eq_iff (by positivity)).mpr (by rw [mul_comm]; exact h)⟩
    simp [hit,e]
  · have g := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_left (s/2)
    have val : s/2 * (1-1/2)⁻¹ = s := by ring
    rw [val] at g
    refine g.congr_fun fun j => ?_
    have ht : 0 < f j := by unfold f; positivity
    have e : s = (2:ℝ)^j * f j := by unfold f; field_simp
    simp only [Function.comp_apply, if_pos ht, hit, tk, if_pos e, Nat.cast_one, mul_one]
    unfold f
    rw [div_pow, one_pow]
    ring

theorem gaps {x y t : ℝ} (ht : 0 < t) (xy : x ≤ y) (yx : y ≤ 2*x) :
    count 2 x t ≤ count 2 y t ∧ count 2 y t ≤ count 2 x t + 1 ∧
    count 2 x t + hit x t ≤ count 2 y t + hit y t ∧
    count 2 y t + hit y t ≤ count 2 x t + hit x t + 1 := by
  refine ⟨countMono ht xy, ?_, ?_, ?_⟩
  · by_contra! h
    have l := (threshold ht _).mp h
    norm_num [pow_succ',mul_assoc] at l
    have a := mt (threshold (p:=2) (s:=x) ht (count 2 x t)).mpr (lt_irrefl _)
    norm_num at a
    linarith
  · by_contra! h
    exact (lt_irrefl _) ((closedTick ht _).mpr (((closedTick ht _).mp h).trans xy))
  · by_contra! h
    have l := (closedTick ht _).mp h
    rw [pow_succ', mul_assoc] at l
    have a := mt (closedTick (s:=x) ht (count 2 x t + hit x t)).mpr (lt_irrefl _)
    linarith

noncomputable def row (t s : ℝ) (M : Submodule ℤ_[2] V) :=
  if s = (2:ℝ)^count 2 s t * t then step (count 2 s t) M else ⊥

theorem pairRanks (M N : Submodule ℤ_[2] V) (b : Basis (Fin 2) ℤ_[2] M)
    (hn : N ≤ M) (hd : dbl M ≤ N) (u : idx M N ≤ 2) (v : idx N (dbl M) ≤ 2)
    {x y t : ℝ} (ht : 0 < t) (xy : x ≤ y) (yx : y ≤ 2*x) :
    let L := step (count 2 x t) M ⊔ step (count 2 y t) N
    let J := row t x M ⊔ row t y N
    idx L M = 2^(count 2 x t + count 2 y t) ∧
      idx (J ⊔ dbl L) (dbl L) = 2^(hit x t + hit y t) := by
  obtain ⟨a,c,d,e⟩ := gaps ht xy yx
  have l (s : ℝ) : hit s t ≤ 1 := by unfold hit; split <;> decide
  refine ⟨chainCard M N b hn hd u v a c, ?_⟩
  simpa [hit,row] using jumpCard M N b hn hd u v a c d e (l x) (l y)

theorem total {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (Q : Submodule ℤ_[2] V) (L J : ℝ → Submodule ℤ_[2] V)
    (h : ∀ t, 0 < t → idx (L t) Q = 2^(count 2 x t + count 2 y t) ∧
      idx (J t ⊔ dbl (L t)) (dbl (L t)) = 2^(hit x t + hit y t)) :
    (1 - 1/(↑(2:ℕ) : ℝ)) * (∫ t in Set.Ioi (0:ℝ), (rk (L t) Q : ℝ)) = x+y ∧
    HasSum (fun t => if 0 < t then t/2*(rk (J t ⊔ dbl (L t)) (dbl (L t)) : ℝ)
      else 0) (x+y) := by
  constructor
  · have int (s : ℝ) (hs : 0 < s) : IntegrableOn (fun t => (count 2 s t : ℝ)) (Set.Ioi 0) := by
      by_contra hn
      have eq := integralCount 2 hs
      rw [integral_undef hn, mul_zero] at eq
      exact hs.ne eq
    have e : ∫ t in Set.Ioi (0:ℝ), (rk (L t) Q : ℝ) =
        ∫ t in Set.Ioi (0:ℝ), ((count 2 x t:ℝ) + count 2 y t) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      change (Nat.log 2 (idx (L t) Q) : ℝ) = _
      rw [(h t ht).1, Nat.log_pow (by decide : 1 < 2), Nat.cast_add]
    rw [e, integral_add (int x hx) (int y hy), mul_add, integralCount 2 hx, integralCount 2 hy]
  · refine ((hitSum hx).add (hitSum hy)).congr_fun fun t => ?_
    by_cases ht : 0 < t
    · simp only [if_pos ht]
      change t/2 * (Nat.log 2 (idx (J t ⊔ dbl (L t)) (dbl (L t))) : ℝ) = _
      rw [(h t ht).2, Nat.log_pow (by decide : 1 < 2), Nat.cast_add, mul_add]
    · simp [ht]


end Axis100

open scoped Pointwise
open Module MeasureTheory
namespace Axis100
variable {V : Type} [AddCommGroup V] [Module ℚ_[2] V] [Module ℤ_[2] V]
  [IsScalarTower ℤ_[2] ℚ_[2] V]

theorem pairBoth (M N : Submodule ℤ_[2] V) (b : Basis (Fin 2) ℤ_[2] M)
    (bn : Basis (Fin 2) ℤ_[2] N)
    (hn : N ≤ M) (hd : dbl M ≤ N) (u : idx M N ≤ 2) (v : idx N (dbl M) ≤ 2)
    (C : Bool) {x y t : ℝ} (ht : 0 < t) (xy : x ≤ y) (yx : y ≤ 2*x) :
    let A := if C then dbl M else M
    let Q := A ⊔ N
    let a := if C then y else x
    let d := if C then x else y
    let L := step (count 2 a t) A ⊔ step (count 2 d t) N
    let J := row t a A ⊔ row t d N
    idx L Q = 2^(count 2 x t + count 2 y t) ∧
      idx (J ⊔ dbl L) (dbl L) = 2^(hit x t + hit y t) := by
  cases C
  · simpa only [Bool.false_eq_true, ite_false, sup_eq_left.mpr hn] using
      pairRanks M N b hn hd u v ht xy yx
  · have dn : dbl N ≤ dbl M := Submodule.map_mono hn
    have w : idx (dbl M) (dbl N) ≤ 2 := by
      unfold dbl
      rw [scaleIdx _ _ (by norm_num)]
      exact u
    simp only [ite_true, sup_eq_right.mpr hd]
    rw [sup_comm (step _ (dbl M)), sup_comm (row _ _ (dbl M))]
    exact pairRanks N (dbl M) bn hd dn v w ht xy yx

omit [Module ℚ_[2] V] [IsScalarTower ℤ_[2] ℚ_[2] V] in
theorem idxSup (M N : Submodule ℤ_[2] V) : idx (M ⊔ N) N = idx M N := by
  have eq : (M ⊔ N).toAddSubgroup = M.toAddSubgroup ⊔ N.toAddSubgroup := by
    ext x
    rw [Submodule.mem_toAddSubgroup, Submodule.mem_sup, AddSubgroup.mem_sup]
    rfl
  change N.toAddSubgroup.relIndex (M ⊔ N).toAddSubgroup = N.toAddSubgroup.relIndex M.toAddSubgroup
  rw [eq, AddSubgroup.relIndex_sup_right]

omit [Module ℚ_[2] V] [IsScalarTower ℤ_[2] ℚ_[2] V] in
theorem idxRel (M N : Submodule ℤ_[2] V) :
    idx M N = N.toAddSubgroup.relIndex M.toAddSubgroup := rfl

set_option maxHeartbeats 1600000 in
theorem rigid (J R U : ℝ → Submodule ℤ_[2] V)
    (hn : ∀ t, 0 < t → idx (J t ⊔ R t) (R t) ≠ 0)
    (hu : ∀ t, 0 < t → R t ≤ U t)
    {w z : ℝ} :
    let r := fun (K : ℝ → Submodule ℤ_[2] V) t =>
      if 0 < t then t/2*(rk (J t ⊔ K t) (K t):ℝ) else 0
    HasSum (r R) z → HasSum (r U) w → z ≤ w → (∀ t, r U t = r R t) ∧ w = z := by
  intro r hr hs hz
  have le : r U ≤ r R := by
    intro t
    unfold r
    split_ifs with ht
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Nat.cast_le.mpr
      apply Nat.log_mono_right
      change idx (J t ⊔ U t) (U t) ≤ idx (J t ⊔ R t) (R t)
      have e := hn t ht
      rw [idxSup] at e
      rw [idxSup, idxSup]
      rw [idxRel,idxRel]
      rw [idxRel] at e
      exact AddSubgroup.relIndex_le_of_le_left
        (show (R t).toAddSubgroup ≤ (U t).toAddSubgroup from hu t ht) e
    · exact le_rfl
  refine ⟨fun t => le_antisymm (le t) (le_of_not_gt fun h => ?_), hs.unique ?_⟩
  · exact hz.not_gt (hasSum_lt le h hs hr)
  · exact hr.congr_fun fun t => le_antisymm (le t) (le_of_not_gt fun h =>
      hz.not_gt (hasSum_lt le h hs hr))

theorem spanScale {ι : Type} (e : ι → V) (z : ℚ_[2]) :
    Submodule.span ℤ_[2] (Set.range (fun i => z • e i)) =
      dil z (Submodule.span ℤ_[2] (Set.range e)) := by
  unfold dil
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

theorem oneBound {n : ℕ} (hn : 2 ≤ n) (e : Fin n → V) (K : Submodule ℤ_[2] V)
    (hd : dbl (Submodule.span ℤ_[2] (Set.range e)) ≤ K)
    (hs : ∀ i j, e i - e j ∈ K) :
    rk (Submodule.span ℤ_[2] (Set.range e) ⊔ K) K ≤ 1 := by
  let M := Submodule.span ℤ_[2] (Set.range e)
  let i : Fin n := ⟨0,by omega⟩
  have hi : e i ∈ M := Submodule.subset_span ⟨i,rfl⟩
  have d : (2:ℤ_[2]) • e i ∈ K := hd ⟨_,hi,by
    change (2:ℚ_[2]) • e i = (2:ℤ_[2]) • e i
    simp [two_smul]⟩
  have l : M ≤ Submodule.span ℤ_[2] {e i} ⊔ K := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,Submodule.subset_span rfl,_,hs j i,by abel⟩
  change Nat.log 2 (idx (M ⊔ K) K) ≤ 1
  rw [idxSup]
  exact (Nat.log_mono_right (cyclic hi d l)).trans (by decide)

theorem dblMono {M N : Submodule ℤ_[2] V} (h : M ≤ N) : dbl M ≤ dbl N :=
  Submodule.map_mono h

theorem commute (M : Submodule ℤ_[2] V) (i : ℕ) : dbl (step i M) = step i (dbl M) := by
  unfold dbl step dil
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  ext x
  simp [smul_smul, mul_comm]

theorem freeTail {A B P : Submodule ℤ_[2] V} (pA : P ≤ step 1 A)
    {n : ℕ} (b : Basis (Fin n) ℤ_[2] A) {i j : ℕ} (hj : 1 ≤ j)
    (h : step i B ≤ step j A) (K : Submodule ℤ_[2] V)
    (lo : dbl (step j A ⊔ step i B) ≤ K)
    (hi : K ≤ dbl ((step j A ⊔ step i B) ⊔ P)) :
    rk (step j A ⊔ K) K = n := by
  rw [sup_eq_left.mpr h] at lo hi
  rw [sup_eq_left.mpr (pA.trans (steps hj le_rfl))] at hi
  have eq := le_antisymm hi lo
  subst K
  change Nat.log 2 (idx (step j A ⊔ dbl (step j A)) (dbl (step j A))) = n
  rw [idxSup]
  obtain ⟨c⟩ := basisDil A b j
  rw [doubleCard (step j A) c, Nat.log_pow (by decide : 1 < 2)]

theorem tailSeries {n : ℕ} (hn : 2 ≤ n) {c a : ℝ} (ha : 0 < a)
    (hc : c ≤ 1/(n:ℝ)) (s : ℕ → ℕ) (tail : ∀ j, 1 ≤ j → s j = n)
    (hs : HasSum (fun j => a/(2:ℝ)^j/2 * (s j:ℝ)) (c*n*a)) :
    1/2 ≤ c ∧ n = 2 ∧ c = 1/2 ∧ s 0 = 0 := by
  have h := (hasSum_nat_add_iff' 1).mpr hs
  have g := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_left (a/4*n)
  have e : c*n*a - a/2*s 0 = a/2*n := by
    simp only [Finset.sum_range_one, pow_zero, div_one] at h
    refine (h.unique (g.congr_fun (fun j => ?_))).trans ?_
    · rw [tail _ (by omega), pow_succ, div_pow, one_pow]
      ring
    · ring
  have nn : (2:ℝ) ≤ n := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have l : 1/2 ≤ c := by
    apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)*a by positivity)
    nlinarith [show 0 ≤ a/2*s 0 by positivity]
  have m := (le_div_iff₀ np).mp (l.trans hc)
  have eq : n = 2 := by exact_mod_cast (show (n:ℝ) = 2 by linarith)
  subst n
  norm_num at hc e
  have ce : c = 1/2 := by linarith
  subst c
  refine ⟨l,rfl,rfl,?_⟩
  have z : (s 0:ℝ) = 0 := by
    apply (mul_eq_zero.mp (show a*(s 0:ℝ) = 0 by linarith)).resolve_left ha.ne'
  exact_mod_cast z

end Axis100
namespace Axis100
variable {V : Type} [AddCommGroup V] [Module ℚ_[2] V] [Module ℤ_[2] V]
  [IsScalarTower ℤ_[2] ℚ_[2] V]

theorem cover (B K : Submodule ℤ_[2] V) (other : Bool) {t b : ℝ} (ht : 0 < t)
    (l : dbl (step (count 2 b t) B) ≤ K)
    (o : other = true → b = (2:ℝ)^count 2 b t*t → step (count 2 b t) B ≤ K)
    (j : ℕ) (le : (2:ℝ)^j*t ≤ b) (h : (2:ℝ)^j*t < b ∨ other = true) :
    step j B ≤ K := by
  rcases le.eq_or_lt with e|lt
  · have eq : count 2 b t = j := by
      have t' : t = b/(2:ℝ)^j := (eq_div_iff (by positivity)).mpr (by rw [mul_comm]; exact e)
      have hb : 0 < b := by rw [← e]; positivity
      rw [t']
      simpa using tick (p:=2) hb j
    exact (steps eq.ge le_rfl).trans (o (h.resolve_left e.not_lt) (by rw [eq,e]))
  · have a : j < count 2 b t := (threshold ht _).mpr (by simpa using lt)
    rw [← dblStep B j]
    exact (dblMono (steps a le_rfl)).trans l

theorem halfTick {x : ℝ} (hx : 0 < x) (i : ℕ) :
    2*x/(2:ℝ)^(i+1) = x/(2:ℝ)^i := by
  rw [pow_succ]
  field_simp

theorem shiftCol (M : Submodule ℤ_[2] V) (i : ℕ) :
    step (i+1) (dbl M) = step i M := by rw [← commute, dblStep]

theorem asDil (M : Submodule ℤ_[2] V) (i : ℕ) :
    step i (dbl M) = dil ((2:ℚ_[2]) / (↑(2:ℕ) : ℚ_[2])^i) M := by
  unfold step dbl dil
  rw [← Submodule.map_comp]
  congr 1
  ext x
  simp [smul_smul, div_eq_mul_inv, mul_comm]

theorem sameStep {M K : Submodule ℤ_[2] V} {ι : Type} (e : ι → V)
    (h : ∀ i j, e i - e j ∈ M) (k : ℕ) (hk : step k M ≤ K) (i j : ι) :
    ((↑(2:ℕ) : ℚ_[2])^k)⁻¹ • e i - ((↑(2:ℕ) : ℚ_[2])^k)⁻¹ • e j ∈ K := by
  rw [← smul_sub]
  exact hk ⟨_,h i j,rfl⟩

end Axis100

open Module Axis100
set_option maxHeartbeats 12000000 in

theorem Conjectures.EdgePublic.HcDyadicAxesAndRankTwoEquality : (by
  classical
  exact (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (C : Bool), p = 2 → 2 ≤ n →
    let E := Fin n → ℚ_[p]
    let e := fun i : Fin n => (Pi.single i (1 : ℚ_[p]) : E)
    let Z := Submodule.span ℤ_[p] (Set.range e)
    let ax := fun i => if C then (2 : ℚ_[p]) • e i else e i
    let A := Submodule.span ℤ_[p] (Set.range ax)
    let B := Submodule.span ℤ_[p]
      {v : E | ∃ i j, i ≠ j ∧ (v = e i - e j ∨ v = e i + e j)}
    let Q := A ⊔ B
    let P := if C then Z else Z ⊔ Submodule.span ℤ_[p]
      ({(2 : ℚ_[p])⁻¹ • ∑ i, e i} : Set E)
    let k := fun (s t : ℝ) => Nat.card {b : ℕ // (p : ℝ)^b*t < s}
    let dil := fun (z : ℚ_[p]) (M : Submodule ℤ_[p] E) =>
      M.map (z • (LinearMap.id : E →ₗ[ℤ_[p]] E))
    let L := fun (x y t : ℝ) =>
      dil (((p : ℚ_[p])^k (if C then y else x) t)⁻¹) A ⊔
      dil (((p : ℚ_[p])^k (if C then x else y) t)⁻¹) B
    let rank := fun (M N : Submodule ℤ_[p] E) =>
      Nat.log p (Nat.card (↥M ⧸ (N.comap M.subtype)))
    let μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ioi 0)
    let HQ := fun (x y : ℝ) => (1-1/(p:ℝ)) *
      MeasureTheory.integral μ (fun t => (rank (L x y t) Q : ℝ))
    let mass := fun (x y : ℝ) =>
      n*(if C then y else x) + (n:ℝ)*(n-1 : ℕ)*(if C then x else y)

    ∀ (x y c : ℝ), 0 < x → x ≤ y → y ≤ 2*x → 0 < c → c ≤ 1/(n:ℝ) →
    let a := if C then y else x
    let b := if C then x else y
    let τ := fun j : ℕ => a/(p:ℝ)^j
    let col := fun j : ℕ => dil (((p : ℚ_[p])^j)⁻¹) A
    let base := fun (other : Bool) (j : ℕ) =>
      if other && decide (b = (p:ℝ)^k b (τ j) * τ j) then
        dil (((p : ℚ_[p])^k b (τ j))⁻¹) B else ⊥
    let lo := fun other j => dil (p : ℚ_[p]) (L x y (τ j)) ⊔ base other j
    let hi := fun other j => dil (p : ℚ_[p]) (L x y (τ j) ⊔ P) ⊔ base other j
    let score := fun (K : ℕ → Submodule ℤ_[p] E) j => rank (col j ⊔ K j) (K j)

    let image := fun (j : ℕ) i => (((p : ℚ_[p])^j)⁻¹) • ax i
    let same := fun (K : ℕ → Submodule ℤ_[p] E) j =>
      ∀ i l, image j i - image j l ∈ K j
    let free := if C then y = 2*x else y = x
    let rows := fun (t : ℝ) (v : ℝ) (S : Submodule ℤ_[p] E) =>
      if v = (p:ℝ)^k v t * t then dil (((p : ℚ_[p])^k v t)⁻¹) S else ⊥
    let J := fun t => rows t a A ⊔ rows t b B
    let R := fun t => dil (p:ℚ_[p]) (L x y t)
    let r := fun (U : ℝ → Submodule ℤ_[p] E) (t : ℝ) =>
      if 0 < t then t/2*(rank (J t ⊔ U t) (U t) : ℝ) else 0
    (n = 2 → HQ x y = x+y ∧ HasSum (r R) (x+y)) ∧
    ∀ (other : Bool) (K : ℕ → Submodule ℤ_[p] E),
      (∀ j, lo other j ≤ K j ∧ K j ≤ hi other j) →
      (C = false →
        ((x < y ∨ other = true) → ∀ j, same K j) ∧
        (x = y → other = false → ∀ j, 1 ≤ j → score K j = n)) ∧
      (C = true →
        ((y < 2*x ∨ other = true) → ∀ j, same K j) ∧
        (y = 2*x → same K 0 ∧ (other = false → ∀ j, 1 ≤ j →
          L x y (τ j) = dil ((2:ℚ_[p]) / (p:ℚ_[p])^j) Z ∧ score K j = n))) ∧
      ((∀ j, score K j = 0 ∨ score K j = n) →
        HasSum (fun j => τ j/2 * (score K j:ℝ)) (c*n*a) →
        free ∧ other = false ∧ 1/2 ≤ c ∧ n = 2 ∧ c = 1/2 ∧
        ¬ ∃ (U : ℝ → Submodule ℤ_[p] E) (w : ℝ),
          (∀ t, 0 < t → R t ≤ U t) ∧ (∀ j, U (τ j) = K j) ∧
          HasSum (r U) w ∧ c*mass x y ≤ w) ∧
      (n = 2 → free → other = false →
        ∀ (U : ℝ → Submodule ℤ_[p] E) (w : ℝ),
        (∀ t, 0 < t → R t ≤ U t) → (∀ j, U (τ j) = K j) →
        HasSum (r U) w → x+y ≤ w →
        (∀ t, r U t = r R t) ∧ w = x+y ∧
        score K 0 = (if C then 1 else 2)))) := by
  classical
  intro p hp n C hp2 hn
  subst p
  intro E e Z ax A B Q P k dil L rank μ HQ mass x y c hx xy yx hc cn
  intro a b τ col base lo hi score image same free rows J R r
  have hy := hx.trans_le xy
  have ha : 0 < a := by unfold a; split <;> assumption
  have hb : 0 < b := by unfold b; split <;> assumption
  have ez (i) : e i ∈ Z := Submodule.subset_span ⟨i,rfl⟩
  have bz : B ≤ Z := by
    apply Submodule.span_le.mpr
    rintro v ⟨i,j,_,rfl|rfl⟩
    · exact Z.sub_mem (ez i) (ez j)
    · exact Z.add_mem (ez i) (ez j)
  have diff (i j) : e i - e j ∈ B := by
    by_cases h : i = j
    · simp [h]
    exact Submodule.subset_span ⟨i,j,h,Or.inl rfl⟩
  have ea : A = if C then dbl Z else Z := by
    by_cases h : C = true
    · simp only [A,ax,h,ite_true]
      exact spanScale e _
    · simp [A,ax,h,Z]
  have fg : Z.FG := Submodule.fg_span (Set.finite_range e)
  have bZ : Nonempty (Basis (Fin n) ℤ_[2] Z) :=
    fullBasis Z fg (fun i => by simpa using pMem (ez i))
  have bA : Nonempty (Basis (Fin n) ℤ_[2] A) := by
    have fga := Submodule.fg_span (R:=ℤ_[2]) (Set.finite_range ax)
    apply fullBasis A fga
    intro i
    change (2:ℚ_[2]) • e i ∈ A
    rw [ea]
    split
    · exact ⟨_,ez i,rfl⟩
    · simpa using pMem (ez i)
  have pairs (h : n = 2) (t : ℝ) (ht : 0 < t) :
      idx (L x y t) Q = 2^(count 2 x t + count 2 y t) ∧
      idx (J t ⊔ R t) (R t) = 2^(hit x t + hit y t) := by
    subst n
    obtain ⟨b₁⟩ := bZ
    obtain ⟨l,d,u,v⟩ := twoBounds e
    have bd : dbl Z ≤ B := d
    obtain ⟨b₂⟩ := fullBasis B (fg.of_le bz) (fun i => bd ⟨_,ez i,rfl⟩)
    change idx (step (count 2 a t) A ⊔ step (count 2 b t) B) (A ⊔ B) = _ ∧
      idx ((row t a A ⊔ row t b B) ⊔ dbl (step (count 2 a t) A ⊔ step (count 2 b t) B))
        (dbl (step (count 2 a t) A ⊔ step (count 2 b t) B)) = _
    rw [ea]
    exact pairBoth Z B b₁ b₂ bz bd u v C ht xy yx
  have first (h : n = 2) : HQ x y = x+y ∧ HasSum (r R) (x+y) :=
    total hx hy Q (L x y) J (pairs h)
  refine ⟨first, ?_⟩
  intro other K hK
  have tk (j) : count 2 a (τ j) = j := tick ha j
  have pt (j) : 0 < τ j := by unfold τ; positivity
  have atj (j) : (2:ℝ)^j * τ j = a := by
    unfold τ
    norm_num
    field_simp
  have Lj (j) : L x y (τ j) = step j A ⊔ step (count 2 b (τ j)) B := by
    change step (count 2 a (τ j)) A ⊔ step (count 2 b (τ j)) B = _
    rw [tk]
  have low (j) : dbl (L x y (τ j)) ≤ K j := le_sup_left.trans (hK j).1
  have high (o : other = false) (j) : K j ≤ dbl (L x y (τ j) ⊔ P) := by
    have w := (hK j).2
    simp only [hi,base,o,Bool.false_and,Bool.false_eq_true,ite_false,sup_bot_eq] at w
    exact w
  have cov (j i : ℕ) (le : (2:ℝ)^i * τ j ≤ b)
      (h : (2:ℝ)^i * τ j < b ∨ other = true) : step i B ≤ K j := by
    apply cover B (K j) other (pt j) _ _ i le h
    · exact (dblMono (show step (count 2 b (τ j)) B ≤ L x y (τ j) from le_sup_right)).trans (low j)
    · intro o eq
      have w : base other j ≤ K j := le_sup_right.trans (hK j).1
      have eq' : b = (↑(2:ℕ):ℝ)^k b (τ j)*τ j := by simpa [k,count] using eq
      have yes : (other && decide (b = (↑(2:ℕ):ℝ)^k b (τ j)*τ j)) = true := by
        rw [o, Bool.true_and, decide_eq_true eq']
      unfold base at w
      rw [if_pos yes] at w
      exact w
  have Psmall : P ≤ step 1 A := by
    rw [ea]
    unfold P
    split
    · rw [shiftCol Z 0, stepZero]
    · apply sup_le
      · simpa [stepZero] using steps (M:=Z) (N:=Z) (show 0 ≤ 1 by decide) le_rfl
      · apply Submodule.span_le.mpr
        rintro v (rfl : v = _)
        change (2:ℚ_[2])⁻¹ • (∑ i, e i) ∈ step 1 Z
        rw [stepMem]
        norm_num [smul_smul]
        exact Z.sum_mem fun i _ => ez i
  have tail (o : other = false) (j : ℕ) (hj : 1 ≤ j)
      (le : step (count 2 b (τ j)) B ≤ step j A) : score K j = n := by
    obtain ⟨ba⟩ := bA
    have l := low j
    have h := high o j
    rw [Lj] at l h
    exact freeTail Psmall ba hj le (K j) l h
  have fcase (cf : C = false) :
      ((x < y ∨ other = true) → ∀ j, same K j) ∧
      (x = y → other = false → ∀ j, 1 ≤ j → score K j = n) := by
    have aa : a = x := by simp [a,cf]
    have bb : b = y := by simp [b,cf]
    have az : A = Z := by simp [ea,cf]
    constructor
    · intro h j
      have w := cov j j (by rw [atj,aa,bb]; exact xy) (by rw [atj,aa,bb]; exact h)
      apply sameStep ax _ j w
      simpa [ax,cf] using diff
    · intro eq o j hj
      apply tail o j hj
      rw [show b = a by rw [aa,bb,eq], tk, az]
      exact steps le_rfl bz
  have tcase (ct : C = true) :
      ((y < 2*x ∨ other = true) → ∀ j, same K j) ∧
      (y = 2*x → same K 0 ∧ (other = false → ∀ j, 1 ≤ j →
          L x y (τ j) = dil ((2:ℚ_[2]) / (↑(2:ℕ):ℚ_[2])^j) Z ∧ score K j = n)) := by
    have aa : a = y := by simp [a,ct]
    have bb : b = x := by simp [b,ct]
    have az : A = dbl Z := by simp [ea,ct]
    have same' (j) (w : step j (dbl B) ≤ K j) : same K j := by
      apply sameStep ax _ j w
      intro i l
      simp only [ax,ct,ite_true,← smul_sub]
      exact ⟨_,diff i l,rfl⟩
    have z : same K 0 := by
      apply same' 0
      rw [stepZero]
      apply le_trans _ (low 0)
      apply dblMono
      apply le_sup_of_le_right
      change B ≤ step (count 2 b (τ 0)) B
      simpa [stepZero] using steps (M:=B) (N:=B) (Nat.zero_le (count 2 b (τ 0))) le_rfl
    constructor
    · intro h j
      cases j with
      | zero => exact z
      | succ i =>
        apply same'
        rw [shiftCol]
        have eq := atj (i+1)
        rw [pow_succ',mul_assoc,aa] at eq
        apply cov
        · rw [bb]; linarith
        · rw [bb]; exact h.imp_left fun lt => by linarith
    · intro eq
      refine ⟨z, ?_⟩
      intro o j hj
      have le : step (count 2 b (τ j)) B ≤ step j A := by
        cases j with
        | zero => omega
        | succ i =>
          have t : τ (i+1) = x/(↑(2:ℕ):ℝ)^i := by
            unfold τ
            rw [aa,eq]
            simpa using halfTick hx i
          rw [t,bb,tick hx,az,shiftCol]
          exact steps le_rfl bz
      refine ⟨?_,tail o j hj le⟩
      rw [Lj,sup_eq_left.mpr le,az]
      exact asDil Z j
  refine ⟨fcase,tcase,?_⟩
  have last (h : n = 2) (f : free) (_o : other = false)
      (U : ℝ → Submodule ℤ_[2] E) (w : ℝ)
      (hu : ∀ t, 0 < t → R t ≤ U t) (uk : ∀ j, U (τ j) = K j)
      (hs : HasSum (r U) w) (hw : x+y ≤ w) :
      (∀ t, r U t = r R t) ∧ w = x+y ∧ score K 0 = (if C then 1 else 2) := by
    have nz (t : ℝ) (ht : 0 < t) : idx (J t ⊔ R t) (R t) ≠ 0 := by
      rw [(pairs h t ht).2]
      positivity
    obtain ⟨sameR,eq⟩ := rigid J R U nz hu (first h).2 hs hw
    refine ⟨sameR,eq,?_⟩
    have u0 : U a = K 0 := by simpa [τ] using uk 0
    have tc (s : ℝ) (le : s ≤ a) : count 2 s a = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro g
      have l := (threshold ha 0).mp g
      simp at l
      exact le.not_gt l
    have ba : b ≤ a := by
      by_cases cf : C = true
      · simpa [a,b,cf] using xy
      · simp [free,cf] at f
        simp [a,b,cf,f]
    have ja : J a = col 0 := by
      change row a a A ⊔ row a b B = step 0 A
      unfold row
      rw [tc a le_rfl,tc b ba,pow_zero,one_mul,if_pos rfl]
      split_ifs with eba
      · have cf : C ≠ true := by
          intro ct
          simp [free,ct] at f
          simp [a,b,ct] at eba
          linarith
        rw [show A = Z by simp [ea,cf],sup_eq_left.mpr (steps le_rfl bz)]
      · exact sup_bot_eq _
    have r0 : rank (J a ⊔ R a) (R a) = (if C then 1 else 2) := by
      change Nat.log 2 (idx (J a ⊔ R a) (R a)) = _
      rw [(pairs h a ha).2,Nat.log_pow (by decide : 1 < 2)]
      by_cases ct : C = true
      · simp [free,ct] at f
        have xlt : x < a := by simp [a,ct]; linarith
        have ya : y = a := by simp [a,ct]
        unfold hit
        rw [tc x xlt.le,tc y ya.le]
        simp [ct,xlt.ne,ya]
      · simp [free,ct] at f
        have xa : x = a := by simp [a,ct]
        have ya := f.trans xa
        unfold hit
        rw [tc x xa.le,tc y ya.le]
        simp [ct,xa,ya]
    have e0 : r U a = r R a := sameR a
    simp only [r,if_pos ha] at e0
    have eq0 := (mul_left_cancel₀ (show a/2 ≠ 0 by positivity) e0)
    rw [r0,ja,u0] at eq0
    exact Nat.cast_injective (R:=ℝ) eq0
  refine ⟨?_,last⟩
  intro dich hs
  have forced : free ∧ other = false := by
    by_contra no
    have all (j) : same K j := by
      by_cases ct : C = true
      · apply (tcase ct).1 _ j
        by_cases o : other = true
        · exact Or.inr o
        exact Or.inl (yx.lt_of_ne fun e => no ⟨by simp [free,ct,e],by simpa using o⟩)
      · have cf : C = false := by simpa using ct
        apply (fcase cf).1 _ j
        by_cases o : other = true
        · exact Or.inr o
        exact Or.inl (xy.lt_of_ne fun e => no ⟨by simp [free,cf,e],by simpa using o⟩)
    have zero (j) : score K j = 0 := by
      have w : Submodule.span ℤ_[2] (Set.range (image j)) = col j := spanScale ax _
      have le : dbl (col j) ≤ K j := by
        apply le_trans _ (low j)
        rw [Lj]
        exact dblMono le_sup_left
      have bound := oneBound hn (image j) (K j) (by rw [w]; exact le) (all j)
      rw [w] at bound
      change score K j ≤ 1 at bound
      specialize dich j
      omega
    have z : c*n*a = 0 := hs.unique (by simp only [zero,Nat.cast_zero,mul_zero]; exact hasSum_zero)
    exact (show 0 < c*n*a by positivity).ne' z
  obtain ⟨f,o⟩ := forced
  have full (j) (hj : 1 ≤ j) : score K j = n := by
    by_cases ct : C = true
    · exact (((tcase ct).2 (by simpa [free,ct] using f)).2 o j hj).2
    · exact (fcase (by simpa using ct)).2 (by simpa [free,ct,eq_comm] using f) o j hj
  have sum : HasSum (fun j => a/(2:ℝ)^j/2 * (score K j:ℝ)) (c*n*a) := by
    simpa only [τ,Nat.cast_ofNat] using hs
  obtain ⟨cl,h,ce,z⟩ := tailSeries hn ha cn (score K) full sum
  refine ⟨f,o,cl,h,ce,?_⟩
  rintro ⟨U,w,hu,uk,hw,ge⟩
  have me : c*mass x y = x+y := by
    unfold mass
    rw [h,ce]
    split <;> norm_num <;> ring
  rw [me] at ge
  have bad := (last h f o U w hu uk hw ge).2.2
  rw [z] at bad
  split at bad <;> omega
