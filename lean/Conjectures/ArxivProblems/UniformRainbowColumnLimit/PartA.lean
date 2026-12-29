import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Combinatorics.Hall.Basic

section
namespace PartitionCuts.Square

open Finset
noncomputable section

variable {P X K I : Type} [DecidableEq X] [Field K]

lemma weights (s : Finset X) :
    ∃ w : X → ℕ, ∀ a ⊆ s, ∀ b ⊆ s, ∑ i ∈ a, w i = ∑ i ∈ b, w i → a = b := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, ?_⟩
    intro a ha b hb _
    simp_all
  | @insert x s hx ih =>
    obtain ⟨w, hw⟩ := ih
    let v := Function.update w x ((∑ i ∈ s, w i) + 1)
    have eq (a : Finset X) :
        ∑ i ∈ a, v i = ∑ i ∈ a.erase x, w i +
          if x ∈ a then (∑ i ∈ s, w i) + 1 else 0 := by
      have he : ∑ i ∈ a.erase x, v i = ∑ i ∈ a.erase x, w i :=
        sum_congr rfl fun i hi => Function.update_of_ne (mem_erase.mp hi).1 _ _
      rw [← he]
      by_cases h : x ∈ a
      · rw [ite_eq_left h, ← sum_erase_add _ v h]
        simp [v]
      · simp [h]
    have sub (a : Finset X) (ha : a ⊆ insert x s) : a.erase x ⊆ s := by
      intro i hi
      exact (mem_insert.mp (ha (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
    refine ⟨v, ?_⟩
    intro a ha b hb h
    rw [eq a, eq b] at h
    have la := sum_le_sum_of_subset (f := w) (sub a ha)
    have lb := sum_le_sum_of_subset (f := w) (sub b hb)
    have hab : x ∈ a ↔ x ∈ b := by split_ifs at h <;> first | tauto | omega
    have he : a.erase x = b.erase x :=
      hw _ (sub a ha) _ (sub b hb) (by simpa only [hab, add_left_inj] using h)
    ext i
    by_cases hi : i = x
    · exact hi ▸ hab
    · simpa [hi] using Finset.ext_iff.mp he i

abbrev Vec (K P X : Type) := P × Finset X → K

def shift (T : Finset X) : Vec K P X →ₗ[K] Vec K P X where
  toFun f z := if T ⊆ z.2 then f (z.1, z.2 \ T) else 0
  map_add' _ _ := by funext z; simp; split <;> simp
  map_smul' _ _ := by funext z; simp

lemma shift_apply (T : Finset X) (f : Vec K P X) (z : P × Finset X) :
    shift T f z = if T ⊆ z.2 then f (z.1, z.2 \ T) else 0 := rfl

@[simp] lemma shift_empty (f : Vec K P X) : shift ∅ f = f := by
  ext z
  simp [shift_apply]

lemma twice (A B : Finset X) (f : Vec K P X) :
    shift A (shift B f) = if Disjoint A B then shift (A ∪ B) f else 0 := by
  classical
  funext z
  have hx : B ⊆ z.2 \ A ↔ B ⊆ z.2 ∧ Disjoint A B := by
    simp only [Finset.subset_iff, mem_sdiff, Finset.disjoint_left]
    grind
  have hy : (z.2 \ A) \ B = z.2 \ (A ∪ B) := by
    ext
    simp
    tauto
  by_cases h : Disjoint A B
  · simp [h, shift_apply, hx, hy, union_subset_iff, ite_and]
  · simp [h, shift_apply, hx]

section Order

variable [Fintype P] [Fintype X]

lemma order_exists (P X : Type) [Fintype P] [Fintype X] [DecidableEq X] :
    ∃ key : P × Finset X → ℕ, Function.Injective key ∧
      ∀ (u v : P × Finset X) (T : Finset X), T ⊆ u.2 → T ⊆ v.2 →
        key u < key v → key (u.1, u.2 \ T) < key (v.1, v.2 \ T) := by
  obtain ⟨w, hw⟩ := weights (univ : Finset X)
  let a := Fintype.card P + 1
  let tag (p : P) := ((Fintype.equivFin P) p).val
  let key (u : P × Finset X) := a * (∑ x ∈ u.2, w x) + tag u.1
  have le (p : P) : tag p < a := Nat.lt_succ_of_lt ((Fintype.equivFin P) p).isLt
  have mono (u v : P × Finset X) (h : ∑ x ∈ u.2, w x < ∑ x ∈ v.2, w x) :
      key u < key v := by
    have he := Nat.mul_le_mul_left a h
    rw [Nat.mul_succ] at he
    have hh := le u.1
    unfold key
    omega
  refine ⟨key, ?_, ?_⟩
  · intro u v hv
    have he : ∑ x ∈ u.2, w x = ∑ x ∈ v.2, w x := by
      rcases lt_trichotomy (∑ x ∈ u.2, w x) (∑ x ∈ v.2, w x) with h|h|h
      · exact (ne_of_lt (mono u v h) hv).elim
      · exact h
      · exact (ne_of_lt (mono v u h) hv.symm).elim
    have hb := hw _ (subset_univ u.2) _ (subset_univ v.2) he
    unfold key at hv
    rw [he] at hv
    exact Prod.ext ((Fintype.equivFin P).injective (Fin.ext (Nat.add_left_cancel hv))) hb
  · intro u v T hu hv h
    have eq (z : P × Finset X) (hz : T ⊆ z.2) :
        key z = key (z.1, z.2 \ T) + a * ∑ x ∈ T, w x := by
      unfold key
      rw [← sum_sdiff (f := w) hz, Nat.mul_add]
      simp only
      omega
    rw [eq u hu, eq v hv] at h
    exact Nat.lt_of_add_lt_add_right h

end Order

variable [Fintype P] [Fintype X]

def First (key : P × Finset X → ℕ) (v : Vec K P X) (z : P × Finset X) : Prop :=
  v z ≠ 0 ∧ ∀ y, key y < key z → v y = 0

omit [DecidableEq X] in
lemma first_exists (key : P × Finset X → ℕ) {v : Vec K P X} (h : v ≠ 0) :
    ∃ z, First key v z := by
  classical
  let S := univ.filter (fun y => v y ≠ 0)
  have hs : S.Nonempty := by
    obtain ⟨y,hy⟩ := Function.ne_iff.mp h
    exact ⟨y, mem_filter.mpr ⟨mem_univ _,hy⟩⟩
  obtain ⟨z,hz,hm⟩ := S.exists_min_image key hs
  exact ⟨z,(mem_filter.mp hz).2,fun y hy => by
    by_contra he
    exact (hm y (mem_filter.mpr ⟨mem_univ _,he⟩)).not_gt hy⟩

variable {key : P × Finset X → ℕ}

omit [Fintype P] [Fintype X] in

lemma first_shift
    (hk : ∀ (u v : P × Finset X) (T : Finset X), T ⊆ u.2 → T ⊆ v.2 →
        key u < key v → key (u.1, u.2 \ T) < key (v.1, v.2 \ T))
    {v : Vec K P X} {c : P} {S T : Finset X} (h : First key v (c,S)) (hsub : S ⊆ T) :
    First key (shift (T \ S) v) (c,T) := by
  constructor
  · simpa only [shift_apply, ite_eq_left (Finset.sdiff_subset : T \ S ⊆ T), Finset.sdiff_sdiff_eq_self hsub] using h.1
  · intro y hy
    by_cases hu : T \ S ⊆ y.2
    · have lt := hk y (c,T) (T \ S) hu sdiff_subset hy
      simp only [Finset.sdiff_sdiff_eq_self hsub] at lt
      exact (shift_apply _ _ _).trans ((ite_eq_left hu).trans (h.2 _ lt))
    · simp [shift_apply, hu]

omit [Fintype P] [Fintype X] [DecidableEq X] in

lemma first_cancel (hk : Function.Injective key)
    {v w : Vec K P X} {z z' : P × Finset X} (hv : First key v z) (hw : First key w z)
    (hc : First key (v - (v z / w z) • w) z') : key z < key z' := by
  by_contra! h
  apply hc.1
  rcases h.eq_or_lt with he|hl
  · have e := hk he
    subst z'
    simp [div_mul_cancel₀ _ hw.1]
  · simp [hv.2 z' hl, hw.2 z' hl]

lemma component_width (G : Finset (P × Finset X))
    (hn : ∀ c S T, (c,S) ∈ G → (c,T) ∈ G → S ⊆ T → S = T) :
    G.card ≤ Fintype.card P * (Fintype.card X).choose (Fintype.card X / 2) := by
  classical
  have e : G = univ.filter (fun z => z ∈ G) := by ext; simp
  conv_lhs => rw [e, card_filter, Fintype.sum_prod_type]
  have hc : Fintype.card P * (Fintype.card X).choose (Fintype.card X / 2) =
      ∑ _ : P, (Fintype.card X).choose (Fintype.card X / 2) := by simp
  rw [hc]
  apply sum_le_sum
  intro c _
  let family := univ.filter fun S => (c,S) ∈ G
  have hant : IsAntichain (· ⊆ ·) (↑family : Set (Finset X)) := by
    intro S hS T hT hne hst
    exact hne (hn c S T (mem_filter.mp hS).2 (mem_filter.mp hT).2 hst)
  simpa only [family, card_filter] using hant.sperner

variable [Fintype I]

theorem shift_bound [DecidableEq I] (U : Submodule K (Vec K P X))
    (f : Vec K P X →ₗ[K] (I → K))
    (closed : ∀ v ∈ U, ∀ T : Finset X, T ≠ ∅ → shift T v ∈ U ∧ f (shift T v) = 0)
    (hits : ∀ i, ∃ v ∈ U, f v = Pi.single i 1) :
    Fintype.card I ≤ Fintype.card P * (Fintype.card X).choose (Fintype.card X / 2) := by
  classical
  obtain ⟨key,hkey,horder⟩ := order_exists P X
  let lead (z : P × Finset X) := ∃ v ∈ U, First key v z
  let G := univ.filter fun z => lead z ∧ ∀ S : Finset X, S ⊆ z.2 →
    lead (z.1,S) → S = z.2
  have hb : G.card ≤ Fintype.card P * (Fintype.card X).choose (Fintype.card X / 2) := by
    apply component_width
    intro c S T hS hT hst
    exact (mem_filter.mp hT).2.2 S hst (mem_filter.mp hS).2.1
  have pick (a : ↥G) : ∃ v ∈ U, First key v a.val := (mem_filter.mp a.property).2.1
  choose g hg hlead using pick
  let Z := Submodule.span K (Set.range fun a : ↥G => f (g a))
  have rep (z : P × Finset X) (hz : lead z) :
      ∃ w ∈ U, First key w z ∧ f w ∈ Z := by
    by_cases h : z ∈ G
    · exact ⟨g ⟨z,h⟩,hg _,hlead _,Submodule.subset_span ⟨⟨z,h⟩,rfl⟩⟩
    · have h' : ¬ ∀ S : Finset X, S ⊆ z.2 → lead (z.1,S) → S = z.2 :=
        fun he => h (mem_filter.mpr ⟨mem_univ _,hz,he⟩)
      push Not at h'
      obtain ⟨S,hsub,⟨w,hw,hl⟩,hne⟩ := h'
      have hn : z.2 \ S ≠ ∅ := by
        intro he
        exact hne (Subset.antisymm hsub (sdiff_eq_empty_iff_subset.mp he))
      obtain ⟨hu,hf⟩ := closed w hw _ hn
      exact ⟨_,hu,first_shift horder hl hsub,hf ▸ Z.zero_mem⟩
  have inside (v : Vec K P X) (hv : v ∈ U) : f v ∈ Z := by
    by_contra hvz
    let bad := univ.filter fun z => ∃ w ∈ U, First key w z ∧ f w ∉ Z
    have ex (w : Vec K P X) (hu : w ∈ U) (h : f w ∉ Z) :
        ∃ z ∈ bad, First key w z := by
      have hn : w ≠ 0 := fun he => h (by rw [he,map_zero]; exact Z.zero_mem)
      obtain ⟨z,hz⟩ := first_exists key hn
      exact ⟨z,mem_filter.mpr ⟨mem_univ _,w,hu,hz,h⟩,hz⟩
    obtain ⟨a,ha,_⟩ := ex v hv hvz
    obtain ⟨z,hz,hm⟩ := bad.exists_max_image key ⟨a,ha⟩
    obtain ⟨b,hu,hfirst,hout⟩ := (mem_filter.mp hz).2
    obtain ⟨w,hw,hfw,hin⟩ := rep z ⟨b,hu,hfirst⟩
    let c := b z / w z
    have hnew : f (b - c • w) ∉ Z := by
      rw [map_sub,map_smul]
      intro he
      exact hout (by simpa using Z.add_mem he (Z.smul_mem c hin))
    obtain ⟨y,hy,hly⟩ := ex _ (U.sub_mem hu (U.smul_mem c hw)) hnew
    exact (hm y hy).not_gt (first_cancel hkey hfirst hfw hly)
  have top : Z = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun K I).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨v,hv,he⟩ := hits i
    rw [Pi.basisFun_apply, ← he]
    exact inside v hv
  have hc : Module.finrank K Z ≤ Fintype.card ↥G := by
    apply le_trans (finrank_span_le_card (Set.range fun a : ↥G => f (g a)))
    rw [Set.toFinset_card]
    exact Fintype.card_range_le _
  rw [top,finrank_top,Module.finrank_pi,Fintype.card_coe] at hc
  exact hc.trans hb

theorem detect_bound [DecidableEq I] (v : I → Vec K P X)
    (f : Vec K P X →ₗ[K] (I → K)) (diag : ∀ i, f (v i) = Pi.single i 1)
    (vanish : ∀ i T, T ≠ ∅ → f (shift T (v i)) = 0) :
    Fintype.card I ≤ Fintype.card P * (Fintype.card X).choose (Fintype.card X / 2) := by
  classical
  let U : Submodule K (Vec K P X) :=
    { add_mem' := by
        intro a b ha hb T hT
        rw [map_add,map_add,ha T hT,hb T hT,add_zero]
      carrier := {a | ∀ T, T ≠ ∅ → f (shift T a) = 0}
      zero_mem' := by simp
      smul_mem' := by
        intro c a ha T hT
        rw [map_smul,map_smul,ha T hT,smul_zero] }
  apply shift_bound U f
  · intro w hw T ht
    refine ⟨?_,hw T ht⟩
    intro S hs
    rw [twice]
    split
    · exact hw _ (by simp [hs])
    · exact map_zero _
  · intro i
    exact ⟨v i,vanish i,diag i⟩

theorem paired_bound (v : I → Vec K P X)
    (test : I → (Vec K P X →ₗ[K] (Finset X → K)))
    (unit : ∀ i, test i (v i) ≠ 0)
    (cross : ∀ i j, i ≠ j → test i (v j) = 0)
    (compat : ∀ i j (T S : Finset X),
      test i (shift T (v j)) S = if T ⊆ S then test i (v j) (S \ T) else 0) :
    Fintype.card I ≤ Fintype.card P * (Fintype.card X).choose (Fintype.card X / 2) := by
  classical
  have minimal (i : I) : ∃ S, test i (v i) S ≠ 0 ∧ ∀ A ⊂ S, test i (v i) A = 0 := by
    obtain ⟨S,hS⟩ := Function.ne_iff.mp (unit i)
    let G := univ.filter fun T => test i (v i) T ≠ 0
    obtain ⟨A,ha,hm⟩ := G.exists_min_image Finset.card
      ⟨S, mem_filter.mpr ⟨mem_univ _, hS⟩⟩
    refine ⟨A,(mem_filter.mp ha).2,?_⟩
    intro T ht
    by_contra he
    exact (hm T (mem_filter.mpr ⟨mem_univ _,he⟩)).not_gt (card_lt_card ht)
  choose loc hloc hmin using minimal
  let f : Vec K P X →ₗ[K] (I → K) := LinearMap.pi fun i =>
    (test i (v i) (loc i))⁻¹ • ((LinearMap.proj (loc i)).comp (test i))
  have eval (a : Vec K P X) (i : I) :
      f a i = (test i (v i) (loc i))⁻¹ * test i a (loc i) := rfl
  apply detect_bound v f
  · intro i
    funext j
    rw [eval,Pi.single_apply]
    by_cases he : j = i
    · subst j
      simp [hloc i]
    · simp [he,cross j i he]
  · intro i T ht
    funext j
    rw [eval,compat]
    by_cases he : j = i
    · subst j
      by_cases hs : T ⊆ loc i
      · have hz := hmin i _ (Finset.sdiff_ssubset hs (Finset.nonempty_iff_ne_empty.mpr ht))
        simp [hs,hz]
      · simp [hs]
    · simp [cross j i he]

end
end PartitionCuts.Square
end

section
namespace PartitionCuts.Square

open Finset
noncomputable section

variable {K X : Type} [Field K] [DecidableEq X] [Fintype X]

abbrev Box (K X : Type) := Vec K Unit X

def operators (K X : Type) [Field K] [DecidableEq X] :
    Subalgebra K (Module.End K (Box K X)) :=
  { add_mem' := by
      intro f g hf hg T x
      simp [hf T x, hg T x]
    carrier := {f | ∀ (T : Finset X) v, f (shift T v) = shift T (f v)}
    mul_mem' := by
      intro f g hf hg T x
      simp [hg T x, hf T (g x)]
    zero_mem' := by intro T v; simp
    one_mem' := by intro T v; rfl
    algebraMap_mem' := by
      intro c T v
      change c • shift T v = shift T (c • v)
      rw [map_smul] }

def atom (S : Finset X) : operators K X := by
  refine ⟨shift S, ?_⟩
  intro T v
  rw [twice,twice]
  simp only [disjoint_comm,union_comm]

def origin (K X : Type) [Field K] [DecidableEq X] : Box K X :=
  fun z => if z.2 = ∅ then 1 else 0

omit [Fintype X] in
lemma at_atom (T S : Finset X) :
    shift T (origin K X) ((),S) = if S = T then 1 else 0 := by
  by_cases h : S = T
  · simp [shift_apply, origin, h]
  by_cases hst : T ⊆ S
  · have hn : S \ T ≠ ∅ := fun he => h
      (Subset.antisymm (sdiff_eq_empty_iff_subset.mp he) hst)
    simp [shift_apply,origin,h,hst,hn]
  · simp [shift_apply,h,hst]

lemma basis_sum (v : Box K X) :
    (∑ T : Finset X, v ((),T) • shift T (origin K X)) = v := by
  funext z
  obtain ⟨⟨⟩,S⟩ := z
  simp [at_atom]

lemma on_origin {a b : operators K X} (h : a.val (origin K X) = b.val (origin K X)) :
    a = b := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  rw [← basis_sum v, map_sum, map_sum]
  apply sum_congr rfl
  intro T _
  rw [map_smul,map_smul,a.property T,b.property T,h]

def read (S : Finset X) : operators K X →ₗ[K] K where
  toFun a := a.val (origin K X) ((),S)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype X] in
lemma read_atom (S T : Finset X) :
    read S (atom T : operators K X) = if S = T then 1 else 0 :=
  at_atom T S

omit [Fintype X] in
lemma read_mul (T S : Finset X) (a : operators K X) :
    read S (atom T * a) = if T ⊆ S then read (S \ T) a else 0 := rfl

lemma read_ext {a b : operators K X} (h : ∀ S, read S a = read S b) : a = b := by
  apply on_origin
  funext z
  obtain ⟨⟨⟩,S⟩ := z
  exact h S

lemma rebuild (a : operators K X) : (∑ S : Finset X, read S a • atom S) = a := by
  apply read_ext
  intro S
  simp [map_sum,read_atom]

omit [Fintype X] in
lemma atom_mul (S T : Finset X) :
    (atom S : operators K X) * atom T =
      if Disjoint S T then atom (S ∪ T) else 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  change shift S (shift T v) = _
  rw [twice]
  split <;> rfl

lemma commute_ops (a b : operators K X) : a*b = b*a := by
  rw [← rebuild a, ← rebuild b]
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  apply sum_congr rfl
  intro T _
  rw [smul_mul_smul_comm,smul_mul_smul_comm,atom_mul,atom_mul]
  simp only [disjoint_comm,union_comm,mul_comm]

instance operatorsCommRing (K X : Type) [Field K] [DecidableEq X] [Fintype X] :
    CommRing (operators K X) where
  __ := (inferInstance : Ring (operators K X))
  mul_comm := commute_ops

omit [Fintype X] in
lemma atom_unit : (atom (∅ : Finset X) : operators K X) = 1 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  exact shift_empty v

omit [Fintype X] in
lemma atom_sq {S : Finset X} (h : S ≠ ∅) :
    (atom S : operators K X) * atom S = 0 := by
  simp [atom_mul,h]

def polynomial : (Finset X → K) →ₗ[K] operators K X where
  toFun a := ∑ S : Finset X, a S • atom S
  map_add' a b := by simp [add_smul, sum_add_distrib]
  map_smul' c a := by simp [smul_sum,mul_smul]

lemma read_polynomial (f : Finset X → K) (S : Finset X) : read S (polynomial f) = f S := by
  change read S (∑ T : Finset X, f T • atom T) = f S
  simp [read_atom]

lemma polynomial_read (a : operators K X) : polynomial (fun S => read S a) = a := rebuild _

variable {P I : Type} [Fintype P] [Fintype I]

def testMap (b : P → operators K X) : Vec K P X →ₗ[K] (Finset X → K) where
  toFun f S := read S (∑ p, polynomial (fun T => f (p,T)) * b p)
  map_add' f g := by
    funext S
    have h (p : P) : (fun T => (f + g) (p,T)) =
        (fun T => f (p,T)) + (fun T => g (p,T)) := rfl
    simp only [h,map_add,add_mul,sum_add_distrib]
    rfl
  map_smul' c f := by
    funext S
    have h (p : P) : (fun T => (c • f) (p,T)) = c • (fun T => f (p,T)) := rfl
    simp only [h,map_smul,smul_mul_assoc,← smul_sum,RingHom.id_apply]
    rfl

theorem module_bound (a b : I → P → operators K X)
    (unit : ∀ i, (∑ p, a i p * b i p) ≠ 0)
    (cross : ∀ i j, i ≠ j → ∑ p, a i p * b j p = 0) :
    Fintype.card I ≤ Fintype.card P * (Fintype.card X).choose (Fintype.card X / 2) := by
  let v : I → Vec K P X := fun i z => read z.2 (a i z.1)
  have ev (i j : I) (S : Finset X) :
      testMap (b i) (v j) S = read S (∑ p, a j p * b i p) := by
    change read S (∑ p, polynomial (fun T => read T (a j p)) * b i p) = _
    simp only [polynomial_read]
  apply paired_bound v (fun i => testMap (b i))
  · intro i h
    apply unit i
    apply read_ext
    intro S
    rw [← ev,h]
    simp
  · intro i j h
    funext S
    simp [ev,cross j i h.symm]
  · intro i j T S
    have he (p : P) : (fun U => shift T (v j) (p,U)) =
        fun U => read U (atom T * a j p) := by
      funext U
      simp [shift_apply,read_mul,v]
    change read S (∑ p, polynomial (fun U => shift T (v j) (p,U)) * b i p) = _
    simp only [he,polynomial_read,mul_assoc,← mul_sum]
    rw [read_mul,ev]

lemma constant_mul (a b : operators K X) :
    read ∅ (a*b) = read ∅ a * read ∅ b := by
  have e : a*b = ∑ S : Finset X, read S a • (atom S * b) := by
    calc
      _ = (∑ S : Finset X, read S a • atom S) * b := by rw [rebuild]
      _ = _ := by rw [sum_mul]; simp only [smul_mul_assoc]
  rw [e,map_sum,sum_eq_single (∅ : Finset X)]
  · simp [atom_unit]
  · intro S _ h
    simp [read_mul,h]
  · simp

lemma cancel_add [CharP K 2] (a : operators K X) : a+a = 0 := by
  apply read_ext
  intro S
  simp [CharTwo.add_self_eq_zero]

lemma positive_sq [CharP K 2] (a : operators K X) (ha : read ∅ a = 0) :
    a*a = 0 := by
  have aux (s : Finset (Finset X)) :
      (∑ S ∈ s, read S a • atom S) * (∑ S ∈ s, read S a • atom S) = (0 : operators K X) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      let z : operators K X := read x a • atom x
      let u : operators K X := ∑ S ∈ s, read S a • atom S
      have hz : z*z = 0 := by
        by_cases h : x = ∅
        · simp [z,h,ha]
        · simp [z,atom_sq h]
      rw [sum_insert hx]
      change (z+u)*(z+u) = 0
      calc
        _ = z*z + (z*u+z*u) + u*u := by ring
        _ = 0 := by rw [hz,cancel_add,show u*u = 0 from ih]; simp
  simpa only [rebuild] using aux univ

end
end PartitionCuts.Square
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
open Module

variable {K V : Type} [Field K] [Fintype V]

def heads (k : Unit × Finset V → ℕ) (U : Submodule K (Box K V)) : Finset (Finset V) := by
  classical
  exact univ.filter (fun S => ∃ v ∈ U, First k v ((),S))

lemma in_heads (k : Unit × Finset V → ℕ) (U : Submodule K (Box K V)) (S : Finset V) :
    S ∈ heads k U ↔ ∃ v ∈ U, First k v ((),S) := by
  classical
  simp [heads]

lemma heads_card (k : Unit × Finset V → ℕ) (hk : Function.Injective k)
    (U : Submodule K (Box K V)) : (heads k U).card = finrank K U := by
  classical
  let A := heads k U
  have pick (i : ↥A) : ∃ v : ↥U, First k v.val ((),i.val) := by
    obtain ⟨v,hv,hf⟩ := (in_heads k U i.val).mp i.property
    exact ⟨⟨v,hv⟩,hf⟩
  choose v hv using pick
  have free : LinearIndependent K v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c he i
    by_contra hi
    let D := univ.filter (fun t => c t ≠ 0)
    obtain ⟨a,ha,hmin⟩ := D.exists_min_image (fun t => k ((),t.val))
      ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    have eq := congrArg (fun y : ↥U => y.val ((),a.val)) he
    simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
      smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply] at eq
    rw [sum_eq_single_of_mem a (mem_univ _)] at eq
    · exact (mul_ne_zero (mem_filter.mp ha).2 (hv a).1) eq
    · intro b _ hb
      by_cases hc : c b = 0
      · rw [hc,zero_mul]
      have lt : k ((),a.val) < k ((),b.val) :=
        lt_of_le_of_ne (hmin b (mem_filter.mpr ⟨mem_univ _,hc⟩)) fun e =>
          hb (Subtype.ext (congrArg Prod.snd (hk e.symm)))
      rw [(hv b).2 _ lt,mul_zero]
  have le := free.fintype_card_le_finrank
  rw [Fintype.card_coe] at le
  refine le_antisymm le ?_
  let f : ↥U →ₗ[K] (↥A → K) := {
    toFun := fun v a => v.val ((),a.val)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have inj : Function.Injective f := by
    intro a b he
    by_contra hn
    have ne : (a-b).val ≠ 0 := fun e => hn (sub_eq_zero.mp (Subtype.ext e))
    obtain ⟨⟨⟨⟩,S⟩,hs⟩ := first_exists k ne
    have hS : S ∈ A := (in_heads k U S).mpr ⟨_,(a-b).property,hs⟩
    exact hs.1 (sub_eq_zero.mpr (congrFun he ⟨S,hS⟩))
  have ge := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_pi,Fintype.card_coe] at ge
  exact ge

variable {I : Type} [Fintype I] [DecidableEq I] [DecidableEq V]

theorem two_families (U : Submodule K (Box K V))
    (f : Box K V →ₗ[K] (I → K))
    (closed : ∀ v ∈ U, ∀ T : Finset V, T ≠ ∅ → shift T v ∈ U ∧ f (shift T v) = 0)
    (hits : ∀ i, ∃ v ∈ U, f v = Pi.single i 1) :
    ∃ A B : Finset (Finset V), B ⊆ A ∧
      (∀ S ∈ A, ∀ T, S ⊂ T → T ∈ B) ∧
      A.card = finrank K U ∧ A.card = Fintype.card I + B.card := by
  classical
  obtain ⟨k,hk,horder⟩ := order_exists Unit V
  let q := f.domRestrict U
  let D := (LinearMap.ker q).map U.subtype
  have mem (v : Box K V) : v ∈ D ↔ v ∈ U ∧ f v = 0 := by
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a.property,ha⟩
    · rintro ⟨h,e⟩
      exact ⟨⟨v,h⟩,e,rfl⟩
  refine ⟨heads k U,heads k D,?_,?_,heads_card k hk U,?_⟩
  · intro S hS
    obtain ⟨v,hv,hs⟩ := (in_heads k D S).mp hS
    exact (in_heads k U S).mpr ⟨v,((mem v).mp hv).1,hs⟩
  · intro S hS T ht
    obtain ⟨v,hv,hs⟩ := (in_heads k U S).mp hS
    have h : T \ S ≠ ∅ := fun e => ht.2 (sdiff_eq_empty_iff_subset.mp e)
    exact (in_heads k D T).mpr
      ⟨_,(mem _).mpr (closed _ hv _ h),first_shift horder hs ht.1⟩
  · have full : LinearMap.range q = ⊤ := by
      apply top_unique
      rw [← (Pi.basisFun K I).span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      obtain ⟨v,hv,he⟩ := hits i
      rw [Pi.basisFun_apply]
      exact ⟨⟨v,hv⟩,he⟩
    have rank := q.finrank_range_add_finrank_ker
    rw [full,finrank_top,finrank_pi] at rank
    have rd : finrank K D = finrank K (LinearMap.ker q) :=
      LinearEquiv.finrank_eq ((LinearMap.ker q).equivMapOfInjective U.subtype
        U.subtype_injective).symm
    rw [heads_card k hk U,heads_card k hk D,rd,rank]

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
open Module

variable {K V : Type} [Field K] [Fintype V] [DecidableEq V]

def vol (g : operators K V) := finrank K (LinearMap.range g.val)

lemma vol_one : vol (1 : operators K V) = 2 ^ Fintype.card V := by
  change finrank K (LinearMap.range (LinearMap.id : Box K V →ₗ[K] Box K V)) = _
  rw [LinearMap.range_id,finrank_top,finrank_pi,Fintype.card_prod,Fintype.card_finset]
  simp

lemma vol_step (a b : operators K V) (ha : a*a = 0) :
    2 * vol (a*b) ≤ vol b := by
  let U := LinearMap.range b.val
  have land (x) (h : x ∈ U) : a.val x ∈ U := by
    obtain ⟨v,rfl⟩ := h
    refine ⟨a.val v,?_⟩
    change (b*a).val v = (a*b).val v
    rw [mul_comm]
  let f : ↥U →ₗ[K] ↥U := a.val.restrict land
  have sub : LinearMap.range f ≤ LinearMap.ker f := by
    rintro _ ⟨x,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change (a*a).val x.val = 0
    rw [ha]
    rfl
  have eq : (LinearMap.range f).map U.subtype = LinearMap.range (a*b).val := by
    ext v
    constructor
    · rintro ⟨y,⟨x,rfl⟩,rfl⟩
      obtain ⟨z,hz⟩ := x.property
      exact ⟨z,show a.val (b.val z) = a.val x.val from congrArg _ hz⟩
    · rintro ⟨x,rfl⟩
      let y : ↥U := ⟨b.val x,x,rfl⟩
      exact ⟨f y,⟨y,rfl⟩,rfl⟩
  have dim : vol (a*b) = finrank K (LinearMap.range f) := by
    unfold vol
    rw [← eq]
    exact LinearEquiv.finrank_eq ((LinearMap.range f).equivMapOfInjective U.subtype
      U.subtype_injective).symm
  have rank := f.finrank_range_add_finrank_ker
  have small := Submodule.finrank_mono sub
  change _ ≤ finrank K U
  rw [dim]
  omega

structure Layers (V : Type) [Fintype V] (size budget : ℕ) where
  top : Finset (Finset V)
  next : Finset (Finset V)
  sub : next ⊆ top
  grow : ∀ S ∈ top, ∀ T, S ⊂ T → T ∈ next
  bound : top.card ≤ budget
  diff : top.card = size + next.card

variable {I : Type} [Fintype I]

theorem hit_space (g : operators K V) (a b : I → operators K V)
    (unit : ∀ i, g * a i * b i ≠ 0)
    (cross : ∀ i j, i ≠ j → g * a i * b j = 0) :
    Nonempty (Layers V (Fintype.card I) (vol g)) := by
  classical
  let v (i : I) := (g*a i).val (origin K V)
  let test (i : I) := (b i).val
  have ev (i j : I) (S : Finset V) :
      test i (v j) ((),S) = read S (g*a j*b i) := by
    rw [mul_comm (g*a j)]
    rfl
  have diag (i : I) : ∃ S, test i (v i) ((),S) ≠ 0 ∧
      ∀ A ⊂ S, test i (v i) ((),A) = 0 := by
    let G := univ.filter fun S => test i (v i) ((),S) ≠ 0
    have hn : G.Nonempty := by
      by_contra h
      apply unit i
      apply read_ext
      intro S
      rw [← ev,map_zero]
      exact by_contra fun he => h ⟨S,mem_filter.mpr ⟨mem_univ _,he⟩⟩
    obtain ⟨A,ha,hmin⟩ := G.exists_min_image Finset.card hn
    exact ⟨A,(mem_filter.mp ha).2,fun T ht => by_contra fun he =>
      (hmin T (mem_filter.mpr ⟨mem_univ _,he⟩)).not_gt (card_lt_card ht)⟩
  choose loc nz small using diag
  let f : Box K V →ₗ[K] (I → K) := LinearMap.pi fun i =>
    (test i (v i) ((),loc i))⁻¹ • ((LinearMap.proj ((),loc i)).comp (test i))
  have out (x : Box K V) (i : I) : f x i =
      (test i (v i) ((),loc i))⁻¹ * test i x ((),loc i) := rfl
  have eq (i) : f (v i) = Pi.single i 1 := by
    funext j
    rw [out,Pi.single_apply]
    by_cases h : j = i
    · subst j
      simp [nz i]
    · simp [ev,cross i j (Ne.symm h),h]
  have van (i) (T : Finset V) (ht : T ≠ ∅) : f (shift T (v i)) = 0 := by
    funext j
    rw [out,show test j (shift T (v i)) = shift T (test j (v i)) from (b j).property _ _]
    simp only [shift_apply,Pi.zero_apply]
    by_cases h : j = i
    · subst j
      split
      · next hs =>
        rw [small i _ (Finset.sdiff_ssubset hs (Finset.nonempty_iff_ne_empty.mpr ht)),mul_zero]
      · rw [mul_zero]
    · simp [ev,cross i j (Ne.symm h)]
  let D : Submodule K (Box K V) :=
    { add_mem' := fun {x y} hx hy T ht => by rw [map_add,map_add,hx T ht,hy T ht,add_zero]
      carrier := {x | ∀ T, T ≠ ∅ → f (shift T x) = 0}
      zero_mem' := by simp
      smul_mem' := fun c x hx T ht => by rw [map_smul,map_smul,hx T ht,smul_zero] }
  let U := LinearMap.range g.val ⊓ D
  have closed (x) (hx : x ∈ U) (T : Finset V) (ht : T ≠ ∅) :
      shift T x ∈ U ∧ f (shift T x) = 0 := by
    have hd : ∀ A, A ≠ ∅ → f (shift A x) = 0 := hx.2
    refine ⟨⟨?_,?_⟩,hd T ht⟩
    · obtain ⟨y,hy⟩ := hx.1
      exact ⟨shift T y,(g.property T y).trans (congrArg _ hy)⟩
    · change ∀ A, A ≠ ∅ → f (shift A (shift T x)) = 0
      intro S hs
      rw [twice]
      split
      · exact hd _ (by simp [hs])
      · exact map_zero _
  have hits (i) : ∃ x ∈ U, f x = Pi.single i 1 :=
    ⟨v i,⟨⟨(a i).val (origin K V),rfl⟩,van i⟩,eq i⟩
  obtain ⟨A,B,hb,hg,ha,hd⟩ := two_families U f closed hits
  exact ⟨A,B,hb,hg,ha.le.trans (Submodule.finrank_mono (show U ≤ LinearMap.range g.val from inf_le_left)),hd⟩

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
open Real

variable {I J : Type} [Fintype I] [Fintype J]

def av (f : I → ℝ) := (∑ i, f i) / Fintype.card I

lemma av_eq (f : I → ℝ) [Nonempty I] :
    (Fintype.card I : ℝ) * av f = ∑ i, f i := by
  have h : (Fintype.card I : ℝ) ≠ 0 := by positivity
  unfold av
  field_simp

@[simp] lemma av_zero : av (fun _ : I => (0 : ℝ)) = 0 := by simp [av]

@[simp] lemma av_const (c : ℝ) [Nonempty I] : av (fun _ : I => c) = c := by
  rw [av,sum_const,card_univ,nsmul_eq_mul]
  field_simp

lemma av_congr {f g : I → ℝ} (h : ∀ i, f i = g i) : av f = av g :=
  congrArg av (funext h)

lemma av_mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

lemma av_nonneg {f : I → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ av f := by
  simpa only [av_zero] using av_mono h

lemma av_le [Nonempty I] {f : I → ℝ} {a : ℝ} (h : ∀ i, f i ≤ a) : av f ≤ a :=
  (av_mono h).trans_eq (av_const _)

lemma le_av [Nonempty I] {f : I → ℝ} {a : ℝ} (h : ∀ i, a ≤ f i) : a ≤ av f :=
  (av_const _).symm.trans_le (av_mono h)

lemma av_add (f g : I → ℝ) : av (fun i => f i + g i) = av f + av g := by
  simp [av,sum_add_distrib,add_div]

lemma av_sub (f g : I → ℝ) : av (fun i => f i - g i) = av f - av g := by
  simp [av,sum_sub_distrib,sub_div]

lemma av_mul (c : ℝ) (f : I → ℝ) : av (fun i => c * f i) = c * av f := by
  simp [av,← mul_sum,mul_div_assoc]

lemma av_rmul (f : I → ℝ) (c : ℝ) : av (fun i => f i * c) = av f * c := by
  rw [show (fun i => f i * c) = (fun i => c * f i) by ext; ring,av_mul,mul_comm]

lemma av_div (f : I → ℝ) (c : ℝ) : av (fun i => f i / c) = av f / c := by
  simp only [div_eq_mul_inv,av_rmul]

lemma av_sum {A : Type} (s : Finset A) (f : I → A → ℝ) :
    av (fun i => ∑ a ∈ s, f i a) = ∑ a ∈ s, av (fun i => f i a) := by
  simp only [av,← sum_div]
  rw [sum_comm]

lemma av_swap (f : I → J → ℝ) :
    av (fun i => av (f i)) = av (fun j => av (fun i => f i j)) := by
  simp only [av,← sum_div]
  rw [sum_comm,div_right_comm]

lemma av_equiv (f : I → ℝ) (e : I ≃ J) (g : J → ℝ) (h : ∀ i, f i = g (e i)) :
    av f = av g := by
  simp only [av,Fintype.card_congr e,Fintype.sum_equiv e f g h]

lemma av_invol (f : I → ℝ) {e : I → I} (he : Function.Involutive e) :
    av (fun i => f (e i)) = av f :=
  av_equiv _ (⟨e,e,he,he⟩ : I ≃ I) _ (fun _ => rfl)

lemma av_indicator (a : Finset I) [DecidableEq I] :
    av (fun i => if i ∈ a then (1 : ℝ) else 0) = a.card / (Fintype.card I : ℝ) := by
  simp [av]

lemma av_exp (f : I → ℝ) [Nonempty I] :
    exp (av f) ≤ av (fun i => exp (f i)) := by
  have tang (i : I) : (f i - av f + 1) * exp (av f) ≤ exp (f i) := by
    apply le_trans (mul_le_mul_of_nonneg_right (add_one_le_exp (f i - av f)) (exp_pos _).le)
    rw [← Real.exp_add,sub_add_cancel]
  have h := av_mono tang
  rwa [av_rmul,av_add,av_sub,av_const,av_const,sub_self,zero_add,one_mul] at h

lemma exists_small [Nonempty I] (f : I → ℝ) : ∃ i, f i ≤ av f := by
  obtain ⟨i,_,hi⟩ := univ.exists_min_image f univ_nonempty
  exact ⟨i,le_av fun j => hi j (mem_univ _)⟩

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
variable {V : Type} [DecidableEq V]

def turn (v : V) (S : Finset V) := symmDiff S {v}

def spin (v : V) (S : Finset V) : ℝ := if v ∈ S then 1 else -1

lemma turn_invol (v : V) : Function.Involutive (turn v) :=
  fun S => symmDiff_symmDiff_cancel_right _ S

@[simp] lemma turn_twice (v : V) (S : Finset V) : turn v (turn v S) = S :=
  turn_invol v S

lemma turn_swap (v w : V) (S : Finset V) :
    turn v (turn w S) = turn w (turn v S) := by
  ext u
  simp only [turn,mem_symmDiff,mem_singleton]
  tauto

@[simp] lemma turn_mem (v : V) (S : Finset V) : v ∈ turn v S ↔ v ∉ S := by
  simp [turn,mem_symmDiff]

lemma turn_mem' {v w : V} (h : v ≠ w) (S : Finset V) :
    v ∈ turn w S ↔ v ∈ S := by simp [turn,mem_symmDiff,h]

lemma turn_more {v : V} {S : Finset V} (h : v ∉ S) : S ⊂ turn v S := by
  exact ⟨fun u hu => (turn_mem' (show u ≠ v by rintro rfl; contradiction) S).mpr hu,
    fun he => h (he ((turn_mem _ _).mpr h))⟩

lemma turn_less {v : V} {S : Finset V} (h : v ∈ S) : turn v S ⊂ S := by
  simpa only [turn_twice] using turn_more (show v ∉ turn v S by simp [h])

@[simp] lemma spin_turn (v : V) (S : Finset V) : spin v (turn v S) = - spin v S := by
  by_cases h : v ∈ S <;> simp [spin,h]

lemma spin_turn' {v w : V} (h : v ≠ w) (S : Finset V) :
    spin v (turn w S) = spin v S := by simp [spin,turn_mem' h S]

@[simp] lemma spin_sq (v : V) (S : Finset V) : spin v S ^ 2 = 1 := by
  unfold spin
  split <;> norm_num

@[simp] lemma spin_abs (v : V) (S : Finset V) : |spin v S| = 1 := by
  unfold spin
  split <;> simp

def both (v : V) (f : Finset V → ℝ) (S : Finset V) : ℝ :=
  (f S + f (turn v S))/2

lemma both_turn (v : V) (f : Finset V → ℝ) (S : Finset V) :
    both v f (turn v S) = both v f S := by
  simp only [both,turn_twice,add_comm]

lemma steady {f : Finset V → ℝ} (h : ∀ v S, f (turn v S) = f S) (S : Finset V) :
    f S = f ∅ := by
  induction S using Finset.induction_on with
  | empty => rfl
  | @insert v S hv ih =>
    have e : insert v S = turn v S := by
      ext u
      by_cases he : u = v
      · simp [he,hv]
      · simp [turn_mem' he,he]
    rw [e,h,ih]

variable [Fintype V]

lemma av_both (v : V) (f : Finset V → ℝ) : av (both v f) = av f := by
  unfold both
  rw [av_div,av_add,av_invol f (turn_invol v)]
  ring

lemma av_odd (v : V) (f : Finset V → ℝ) (h : ∀ S, f (turn v S) = -f S) : av f = 0 := by
  rw [← av_both v f]
  have e : both v f = (fun _ => 0) := by funext S; simp [both,h]
  rw [e,av_zero]

@[simp] lemma av_spin (v : V) : av (spin v) = 0 := av_odd v _ (spin_turn v)

lemma sum_along (v : V) (f g : Finset V → ℝ)
    (h : ∀ S, v ∉ S → f S + f (turn v S) ≤ g S + g (turn v S)) :
    av f ≤ av g := by
  rw [← av_both v f,← av_both v g]
  apply av_mono
  intro S
  by_cases hv : v ∈ S
  · rw [← both_turn v f,← both_turn v g]
    exact div_le_div_of_nonneg_right (h _ (by simp [hv])) (by norm_num)
  · exact div_le_div_of_nonneg_right (h _ hv) (by norm_num)

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {n b : ℕ}

namespace Layers

def flag (A : Finset (Finset V)) (S : Finset V) : ℝ := if S ∈ A then 1 else 0

def mid (D : Layers V n b) := D.top \ D.next

def height (D : Layers V n b) (S : Finset V) := flag D.top S + flag D.next S - 1

lemma card_mid (D : Layers V n b) : D.mid.card = n := by
  rw [mid,card_sdiff_of_subset D.sub,D.diff,Nat.add_sub_cancel]

lemma upper (D : Layers V n b) (S : Finset V) : D.height S ≤ 1 := by
  unfold height flag
  split_ifs <;> norm_num

lemma lower (D : Layers V n b) (S : Finset V) : -1 ≤ D.height S := by
  unfold height flag
  split_ifs <;> norm_num

lemma edge (D : Layers V n b) {S T : Finset V} (h : S ⊂ T) :
    flag D.mid S + flag D.mid T ≤ D.height T - D.height S := by
  have hi := D.grow S
  have e : S ∈ D.top → T ∈ D.next := fun hS => hi hS T h
  have hs : S ∈ D.next → S ∈ D.top := fun hv => D.sub hv
  have ht : T ∈ D.next → T ∈ D.top := fun hv => D.sub hv
  simp only [height,mid,flag,mem_sdiff]
  split_ifs <;> norm_num <;> tauto

lemma flat (D : Layers V n b) (S : Finset V) : 0 ≤ flag D.mid S := by
  unfold flag
  split <;> norm_num

end Layers

lemma layers_of_anti (A : Finset (Finset V))
    (anti : ∀ S ∈ A, ∀ T ∈ A, S ⊆ T → S = T) :
    ∃ D : Layers V A.card (2^Fintype.card V), D.mid = A := by
  classical
  let B := univ.filter fun T => ∃ S ∈ A, S ⊆ T
  have sub : A ⊆ B := fun S hs => mem_filter.mpr ⟨mem_univ _,S,hs,Subset.rfl⟩
  have diff : B.card = A.card + (B \ A).card := by
    rw [add_comm,card_sdiff_add_card_eq_card sub]
  have grow (S) (hS : S ∈ B) (T) (h : S ⊂ T) : T ∈ B \ A := by
    obtain ⟨R,hR,hRS⟩ := (mem_filter.mp hS).2
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,R,hR,hRS.trans h.1⟩,?_⟩
    intro ht
    have e := anti R hR T ht (hRS.trans h.1)
    exact h.2 (e ▸ hRS : T ⊆ S)
  have bound : B.card ≤ 2 ^ Fintype.card V := by
    rw [← Fintype.card_finset]
    exact card_le_univ _
  exact ⟨⟨B,B \ A,sdiff_subset,grow,bound,diff⟩,Finset.sdiff_sdiff_eq_self sub⟩

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
open Real

lemma pos_from_derivative {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, 0 ≤ x → 0 ≤ g x) {x : ℝ} (hx : 0 ≤ x) : f 0 ≤ f x := by
  have mono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun y _ => (h y).continuousAt.continuousWithinAt)
      (fun y _ => (h y).hasDerivWithinAt)
      (fun y hy => hg y (interior_subset hy))
  exact mono (by simp) (Set.mem_Ici.mpr hx) hx

lemma sinh_estimate {x : ℝ} (hx : 0 ≤ x) : sinh x ≤ x * cosh x := by
  have d (y : ℝ) : HasDerivAt (fun z => z * cosh z - sinh z) (y * sinh y) y := by
    have hp := ((hasDerivAt_id' y).mul (hasDerivAt_cosh y)).sub (hasDerivAt_sinh y)
    convert hp using 1
    ring
  have s (y : ℝ) (hy : 0 ≤ y) : 0 ≤ y * sinh y := by
    apply mul_nonneg hy
    rw [sinh_eq]
    exact div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith))) (by norm_num)
  simpa using pos_from_derivative d s hx

lemma cosh_estimate_nn {x : ℝ} (hx : 0 ≤ x) : cosh x ≤ exp (x^2/2) := by
  have d (y : ℝ) : HasDerivAt (fun z => -(cosh z * exp (-(z^2/2))))
      ((y * cosh y - sinh y) * exp (-(y^2/2))) y := by
    have hp := ((hasDerivAt_cosh y).mul
      (((((hasDerivAt_id' y).pow 2).div_const 2).neg).exp)).neg
    convert hp using 1
    simp only [Pi.neg_apply,Pi.pow_apply]
    ring
  have h := pos_from_derivative d (fun y hy =>
    mul_nonneg (sub_nonneg.mpr (sinh_estimate hy)) (exp_pos _).le) hx
  have h' : cosh x * (exp (x^2/2))⁻¹ ≤ 1 := by
    simpa [Real.exp_neg] using h
  rwa [← div_eq_mul_inv,div_le_one (exp_pos _)] at h'

lemma cosh_estimate (x : ℝ) : cosh x ≤ exp (x^2/2) := by
  rcases le_total 0 x with h|h
  · exact cosh_estimate_nn h
  · simpa using cosh_estimate_nn (neg_nonneg.mpr h)

lemma exp_pair (x y b : ℝ) (h : |x-y| ≤ 2*b) :
    (exp x + exp y)/2 ≤ exp (b^2/2) * exp ((x+y)/2) := by
  have sq : ((x-y)/2)^2 ≤ b^2 := by
    rw [sq_le_sq]
    rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [le_abs_self b]
  calc
    _ = cosh ((x-y)/2) * exp ((x+y)/2) := by
      rw [cosh_eq,div_mul_eq_mul_div,add_mul,← exp_add,← exp_add]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_right ((cosh_estimate _).trans
      (exp_le_exp.mpr (by linarith))) (exp_pos _).le

lemma pin_offset :
    5/4 ≤ exp (0.223145) ∧ 3/4 ≤ exp (-0.28768) := by
  constructor
  · refine le_trans ?_ (sum_le_exp_of_nonneg (show (0:ℝ) ≤ 0.223145 by norm_num) 7)
    norm_num [sum_range_succ,Nat.factorial]
  · rw [exp_neg,le_inv_comm₀ (by norm_num) (exp_pos _)]
    refine le_trans (exp_bound' (show (0:ℝ) ≤ 0.28768 by norm_num)
      (by norm_num) (by decide : 0 < 7)) ?_
    norm_num [sum_range_succ,Nat.factorial]

lemma cosh_tangent (x : ℝ) : exp (x/4 - 0.03159) ≤ cosh x := by
  let t := x/4 - 0.03159
  have step (x a b : ℝ) (hb : 0 ≤ b) (h : b ≤ exp a) :
      b * (x-a-t+1) * exp t ≤ exp x := by
    calc
      _ ≤ b * exp (x-a-t) * exp t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_one_le_exp _) hb)
          (exp_pos t).le
      _ ≤ exp a * exp (x-a-t) * exp t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (exp_pos _).le)
          (exp_pos _).le
      _ = _ := by rw [← exp_add,← exp_add]; ring_nf
  have h₁ := step x _ _ (by norm_num) pin_offset.1
  have h₂ := step (-x) _ _ (by norm_num) pin_offset.2
  change exp t ≤ _
  rw [cosh_eq]
  have hz : 2 ≤ 5/4*(x-0.223145-t+1)+3/4*(-x- -0.28768-t+1) := by unfold t; linarith
  linarith [mul_le_mul_of_nonneg_right hz (exp_pos t).le]

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
open Real
variable {V : Type} [DecidableEq V]

def Diff (p : V → ℝ) (f : Finset V → ℝ) : Prop :=
  ∀ v S, |f S - f (turn v S)| ≤ 2 * p v

lemma Diff.both {p : V → ℝ} {f : Finset V → ℝ} (h : Diff p f) (v : V) :
    Diff p (Hits.both v f) := by
  intro w S
  unfold Hits.both
  rw [turn_swap v w]
  have h1 := abs_le.mp (h w S)
  have h2 := abs_le.mp (h w (turn v S))
  exact abs_le.mpr (by constructor <;> linarith)

lemma Diff.smul {p : V → ℝ} {f : Finset V → ℝ} (h : Diff p f)
    {t : ℝ} (ht : 0 ≤ t) : Diff (fun v => t * p v) (fun S => t * f S) := by
  intro v S
  rw [← mul_sub, abs_mul, abs_of_nonneg ht]
  nlinarith [mul_le_mul_of_nonneg_left (h v S) ht]

variable [Fintype V]

lemma cube_tail {p : V → ℝ} {f : Finset V → ℝ} (A : Finset V) (h : Diff p f)
    (fixed : ∀ v ∉ A, ∀ S, f (turn v S) = f S) :
    av (fun S => exp (f S)) ≤ exp (av f + (∑ v ∈ A, p v ^ 2)/2) := by
  induction A using Finset.induction_on generalizing f with
  | empty =>
    have e : f = fun _ => f ∅ := funext (steady (fun v => fixed v (notMem_empty _)))
    rw [e]
    simp
  | @insert v A hv ih =>
    have rest : ∀ w ∉ A, ∀ S, both v f (turn w S) = both v f S := by
      intro w hw S
      by_cases he : w = v
      · subst w
        exact both_turn v f S
      have hx : w ∉ insert v A := by simp [he,hw]
      unfold both
      rw [turn_swap v w,fixed w hx,fixed w hx]
    calc
      _ = av (both v (fun S => exp (f S))) := (av_both _ _).symm
      _ ≤ av (fun S => exp (p v^2/2) * exp (both v f S)) :=
        av_mono fun S => exp_pair _ _ _ (h v S)
      _ ≤ exp (p v^2/2) * exp (av (both v f) + (∑ w ∈ A, p w ^ 2)/2) := by
        rw [av_mul]
        exact mul_le_mul_of_nonneg_left (ih (h.both v) rest) (exp_pos _).le
      _ = _ := by
        rw [av_both,← Real.exp_add,sum_insert hv]
        ring_nf

lemma bounded_mgf {p : V → ℝ} {f : Finset V → ℝ} (h : Diff p f) :
    av (fun S => exp (f S)) ≤ exp (av f + (∑ v, p v ^ 2)/2) :=
  cube_tail univ h (by simp)

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
open Real
variable {V : Type} [DecidableEq V]

def Rising (f : Finset V → ℝ) : Prop := ∀ v w, v ≠ w →
  ∀ S, v ∉ S → w ∉ S → f (turn v S) + f (turn w S) ≤ f S + f (turn v (turn w S))

lemma Rising.smul {f : Finset V → ℝ} (h : Rising f) {t : ℝ} (ht : 0 ≤ t) :
    Rising (fun S => t*f S) := by
  intro v w he S hv hw
  dsimp only
  rw [← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (h v w he S hv hw) ht

variable [Fintype V]

def form (p : V → ℝ) (S : Finset V) := ∑ v, p v * spin v S

lemma form_turn (p : V → ℝ) (v : V) (S : Finset V) :
    form p (turn v S) = form p S - 2 * (p v * spin v S) := by
  unfold form
  rw [← sum_erase_add _ (fun w => p w * spin w (turn v S)) (mem_univ v),
    ← sum_erase_add _ (fun w => p w * spin w S) (mem_univ v),spin_turn]
  have e : ∑ w ∈ univ.erase v, p w * spin w (turn v S) =
      ∑ w ∈ univ.erase v, p w * spin w S :=
    sum_congr rfl fun w h => by rw [spin_turn' (mem_erase.mp h).1]
  rw [e]
  ring

lemma form_av (p : V → ℝ) : av (form p) = 0 := by
  unfold form
  rw [av_sum]
  simp [av_mul,av_spin]

lemma form_diff (p : V → ℝ) : Diff (fun v => |p v|) (form p) := by
  intro v S
  rw [form_turn,sub_sub_cancel,abs_mul,abs_mul,spin_abs]
  norm_num

lemma form_rise (p : V → ℝ) : Rising (form p) := by
  intro v w he S _ _
  rw [form_turn p v,form_turn p v (turn w S),form_turn p w,spin_turn' he]
  exact le_of_eq (by ring)

lemma abs_rise (p : V → ℝ) (hp : ∀ v, 0 ≤ p v) : Rising (fun S => |form p S|) := by
  intro v w he S hv hw
  change |form p (turn v S)| + |form p (turn w S)| ≤ |form p S| + |form p (turn v (turn w S))|
  rw [form_turn p v,form_turn p v (turn w S),form_turn p w,spin_turn' he]
  simp only [spin,hv,hw,↓reduceIte]
  have h1 := hp v
  have h2 := hp w
  rw [abs_eq_max_neg,abs_eq_max_neg,abs_eq_max_neg,abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> linarith

lemma form_l2 (p : V → ℝ) : av (fun S => (form p S)^2) = ∑ v, p v^2 := by
  have cross (v w : V) (he : w ≠ v) :
      av (fun S => spin v S * spin w S) = 0 :=
    av_odd v _ fun S => by rw [spin_turn,spin_turn' he]; ring
  have diag (v : V) : av (fun S => spin v S * spin v S) = 1 := by
    simp only [← sq,spin_sq,av_const]
  simp only [form,sq,sum_mul,mul_sum,av_sum]
  apply sum_congr rfl
  intro v _
  have factor (w : V) :
      av (fun S => p v * spin v S * (p w * spin w S)) =
      (p v * p w) * av (fun S => spin v S * spin w S) := by
    rw [← av_mul]
    exact av_congr fun S => by ring
  rw [sum_eq_single_of_mem v (mem_univ v),factor,diag,mul_one]
  intro w _ he
  have flip (i : Finset V) : p w * spin w i * (p v * spin v i) =
      p v * spin v i * (p w * spin w i) := mul_comm _ _
  rw [av_congr flip,factor,cross v w he,mul_zero]

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
open Real Layers

variable {V : Type} [DecidableEq V]

def score (f : Finset V → ℝ) (v : V) (S : Finset V) :=
  spin v S / (1 + exp (f S - f (turn v S)))

lemma score_bound (f : Finset V → ℝ) (v : V) (S : Finset V) : |score f v S| ≤ 1 := by
  unfold score
  rw [abs_div,spin_abs,abs_of_pos (by positivity),div_le_one (by positivity)]
  linarith [exp_pos (f S - f (turn v S))]

lemma score_change (f : Finset V → ℝ) (v : V) (S : Finset V) :
    exp (f (turn v S)) * score f v (turn v S) = -(exp (f S) * score f v S) := by
  unfold score
  rw [turn_twice,spin_turn,exp_sub,exp_sub]
  field_simp
  ring

lemma score_lower {f : Finset V → ℝ} {v : V} {S : Finset V} (hv : v ∉ S)
    (b : |f S - f (turn v S)| ≤ 1/2) :
    exp (f S) ≤ -3 * (exp (f S) * score f v S) ∧
    exp (f (turn v S)) ≤ -3 * (exp (f S) * score f v S) := by
  have h (T : Finset V) (he : f T - f (turn v T) ≤ 1/2) :
      1/3 ≤ 1/(1 + exp (f T - f (turn v T))) := by
    have l := exp_le_exp.mpr he
    have u := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  obtain ⟨hl,hr⟩ := abs_le.mp b
  constructor
  · have h1 : 1/3 ≤ -score f v S := by
      rw [score,spin,ite_eq_right hv,neg_div,neg_neg]
      exact h S hr
    linarith [mul_le_mul_of_nonneg_left h1 (exp_pos (f S)).le]
  · have h2 : 1/3 ≤ score f v (turn v S) := by
      unfold score
      rw [spin,ite_eq_left ((turn_mem _ _).mpr hv)]
      exact h _ (by rw [turn_twice]; linarith)
    have e := mul_le_mul_of_nonneg_left h2 (exp_pos (f (turn v S))).le
    rw [score_change] at e
    linarith

lemma score_down {f : Finset V → ℝ} (h : Rising f) {v w : V} (ne : v ≠ w)
    (S : Finset V) (hv : v ∉ S) : score f w (turn v S) ≤ score f w S := by
  unfold score
  rw [spin_turn' (Ne.symm ne),turn_swap w v]
  by_cases hw : w ∈ S
  · rw [spin,ite_eq_left hw]
    apply one_div_le_one_div_of_le (by positivity)
    have e := h v w ne (turn w S) (by rwa [turn_mem' ne]) (by simp [hw])
    rw [turn_twice] at e
    exact add_le_add_right (exp_le_exp.mpr (by linarith)) _
  · rw [spin,ite_eq_right hw,neg_div,neg_div,neg_le_neg_iff]
    apply one_div_le_one_div_of_le (by positivity)
    have e := h v w ne S hv hw
    exact add_le_add_right (exp_le_exp.mpr (by linarith)) _

variable [Fintype V]

lemma score_cross {f : Finset V → ℝ} (h : Rising f) {v w : V} (ne : v ≠ w) :
    av (fun S => exp (f S) * score f v S * score f w S) ≤ 0 := by
  rw [← av_zero (I := Finset V)]
  apply sum_along v
  intro S hv
  rw [score_change,zero_add,neg_mul,← sub_eq_add_neg,← mul_sub]
  have he : score f v S ≤ 0 := by
    simp only [score,spin,hv,↓reduceIte]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le he)
    (sub_nonneg.mpr (score_down h ne _ hv))

lemma score_test {n b : ℕ} (D : Layers V n b) {f : Finset V → ℝ} (v : V)
    (h : ∀ S, |f S - f (turn v S)| ≤ 1/2) :
    av (fun S => exp (f S)*flag D.mid S) ≤
      3*av (fun S => exp (f S)*score f v S*D.height S) := by
  rw [← av_mul]
  apply sum_along v
  intro S hv
  have e := D.edge (turn_more hv)
  obtain ⟨h₁,h₂⟩ := score_lower hv (h S)
  have h₃ : 0 ≤ -3 * (exp (f S) * score f v S) := (exp_pos _).le.trans h₁
  rw [score_change]
  linarith [mul_le_mul_of_nonneg_right h₁ (D.flat S),
    mul_le_mul_of_nonneg_right h₂ (D.flat (turn v S)),mul_le_mul_of_nonneg_left e h₃]

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
open Real Layers
variable {V : Type} [DecidableEq V] [Fintype V] {f : Finset V → ℝ}

def total (f : Finset V → ℝ) (S : Finset V) := ∑ v, score f v S

lemma score_row (h : Rising f) (v : V) :
    av (fun S => exp (f S)*score f v S*total f S) ≤ av (fun S => exp (f S)) := by
  simp only [total,mul_sum,av_sum]
  let R (w : V) := av (fun S => exp (f S)*score f v S*score f w S)
  rw [← sum_erase_add _ R (mem_univ v)]
  have hn : ∑ w ∈ univ.erase v, R w ≤ 0 :=
    sum_nonpos fun w hw => score_cross h (Ne.symm (mem_erase.mp hw).1)
  apply le_trans (add_le_of_nonpos_left hn)
  apply av_mono
  intro S
  have a := abs_le.mp (score_bound f v S)
  rw [mul_assoc]
  exact mul_le_of_le_one_right (exp_pos _).le (by nlinarith)

lemma score_second (h : Rising f) :
    av (fun S => exp (f S)*total f S ^ 2) ≤
      Fintype.card V * av (fun S => exp (f S)) := by
  have hv (S : Finset V) : exp (f S)*total f S ^ 2 =
      ∑ v, exp (f S)*score f v S*total f S := by
    rw [← sum_mul,← mul_sum,sq,mul_assoc]
    rfl
  rw [av_congr hv,av_sum]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s := (univ : Finset V)) fun v _ => score_row h v

lemma tilt_layer {n b : ℕ} (D : Layers V n b) (h : Rising f)
    (hz : ∀ v S, |f S - f (turn v S)| ≤ 1/2) :
    √(Fintype.card V : ℝ) * av (fun S => exp (f S) * flag D.mid S) ≤
      3 * av (fun S => exp (f S)) := by
  let m : ℝ := Fintype.card V
  rcases eq_or_ne m 0 with hm|hm
  · rw [show (Fintype.card V : ℝ) = 0 from hm,sqrt_zero,zero_mul]
    exact mul_nonneg (by norm_num) (av_nonneg fun _ => (exp_pos _).le)
  have pos : 0 < m := lt_of_le_of_ne (by unfold m; positivity) (Ne.symm hm)
  have he (S : Finset V) :
      2*√m * (exp (f S)*total f S * D.height S) ≤
        exp (f S)*total f S ^ 2 + m * exp (f S) := by
    have hlow := D.lower S
    have hupp := D.upper S
    have sq : D.height S ^ 2 ≤ 1 := by nlinarith
    have z : 2*√m * (total f S * D.height S) ≤ total f S ^ 2 + m := by
      have k := sq_nonneg (total f S - √m * D.height S)
      rw [sub_sq,mul_pow,sq_sqrt pos.le] at k
      nlinarith [mul_le_mul_of_nonneg_left sq pos.le]
    linarith [mul_le_mul_of_nonneg_left z (exp_pos (f S)).le]
  have eb := av_mono he
  rw [av_mul,av_add,av_mul m] at eb
  have low := sum_le_sum (s := (univ : Finset V)) fun v _ => score_test D v (hz v)
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_sum,← av_sum] at low
  simp only [← sum_mul,← mul_sum] at low
  have shape : m * av (fun S => exp (f S) * flag D.mid S) ≤
      3*av (fun S => exp (f S)*total f S * D.height S) := low
  have sec : av (fun S => exp (f S)*total f S ^ 2) ≤ m*av (fun S => exp (f S)) :=
    score_second h
  apply le_of_mul_le_mul_left _ pos
  change m * (√m * _) ≤ _
  linarith [mul_le_mul_of_nonneg_left shape (Real.sqrt_nonneg m)]

theorem tilt_anti (A : Finset (Finset V))
    (anti : ∀ S ∈ A, ∀ T ∈ A, S ⊆ T → S = T)
    (h : Rising f) (hz : ∀ v S, |f S - f (turn v S)| ≤ 1/2) :
    √(Fintype.card V : ℝ) * (∑ S ∈ A, exp (f S)) ≤
      3*(∑ S, exp (f S)) := by
  obtain ⟨D,hd⟩ := layers_of_anti A anti
  have b := tilt_layer D h hz
  rw [hd,av,av,← mul_div_assoc,← mul_div_assoc] at b
  have e : ∑ S, exp (f S)*flag A S = ∑ S ∈ A, exp (f S) := by
    simp [flag]
  rw [e] at b
  exact (div_le_div_iff_of_pos_right (by positivity)).mp b

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits.Slices

open Finset
noncomputable section
open Real Layers
variable {V : Type} [DecidableEq V] {f : Finset V → ℝ} {v : V} {S : Finset V}

lemma score_distance (hv : v ∉ S) :
    score f v (turn v S) - score f v S = 1 := by
  simp only [score,spin,turn_twice,turn_mem,hv,not_false_eq_true,ite_true,ite_false,exp_sub]
  field_simp
  ring

lemma second_pair {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : d-c = 1)
    (h : b*d = -(a*c)) : 4*(a*c*c+b*d*d) ≤ a+b := by
  have hs : -4*c*d ≤ 1 := by nlinarith [sq_nonneg (c+d),congrArg (fun x : ℝ => x^2) hc]
  have he : 4*(a*c*c+b*d*d) = (a+b)*(-4*c*d) := by
    linear_combination 4*(c+d)*h
  rw [he]
  exact mul_le_of_le_one_right (add_nonneg ha hb) hs

variable [Fintype V]

lemma score_var (f : Finset V → ℝ) (v : V) :
    av (fun S => exp (f S) * score f v S * score f v S) ≤
      1/4 * av (fun S => exp (f S)) := by
  rw [← av_mul]
  apply sum_along v
  intro S hv
  have he := second_pair (exp_pos _).le (exp_pos _).le (score_distance hv) (score_change f v S)
  linarith

lemma score_part (h : Rising f) (v : V) :
    av (fun S => exp (f S)*score f v S*total f S) ≤ 1/4 * av (fun S => exp (f S)) := by
  simp only [total,mul_sum,av_sum]
  let R (w : V) := av (fun S => exp (f S)*score f v S*score f w S)
  rw [← sum_erase_add _ R (mem_univ v)]
  have hn : ∑ w ∈ univ.erase v, R w ≤ 0 :=
    sum_nonpos fun w hw => score_cross h (Ne.symm (mem_erase.mp hw).1)
  apply le_trans (add_le_of_nonpos_left hn)
  exact score_var f v

lemma score_quarter (h : Rising f) :
    av (fun S => exp (f S)*total f S ^ 2) ≤
      Fintype.card V * (1/4 * av (fun S => exp (f S))) := by
  have hv (S : Finset V) : exp (f S)*total f S ^ 2 =
      ∑ v, exp (f S)*score f v S*total f S := by
    rw [← sum_mul,← mul_sum,sq,mul_assoc]
    rfl
  rw [av_congr hv,av_sum]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s := (univ : Finset V)) fun v _ => score_part h v

end
end PartitionCuts.Square.Hits.Slices
end

section
namespace PartitionCuts.Square.Hits.Slices

open Finset
noncomputable section
open Real Layers
variable {V : Type} [DecidableEq V] {f : Finset V → ℝ} {v : V} {S : Finset V} {c : ℝ}

lemma edge_price (hv : v ∉ S) (h : exp |f S - f (turn v S)| ≤ 2*c-1) :
    exp (f S) ≤ -(2*c) * (exp (f S) * score f v S) ∧
    exp (f (turn v S)) ≤ -(2*c) * (exp (f S) * score f v S) := by
  have h₁ : 1 ≤ 2*c * (-score f v S) := by
    rw [score,spin,ite_eq_right hv,neg_div,neg_neg,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith [(exp_le_exp.mpr (le_abs_self _)).trans h]
  have h₂ : 1 ≤ 2*c * score f v (turn v S) := by
    rw [score,spin,ite_eq_left ((turn_mem _ _).mpr hv),turn_twice,← mul_div_assoc,
      le_div_iff₀ (by positivity)]
    have he := h
    rw [abs_sub_comm] at he
    linarith [(exp_le_exp.mpr (le_abs_self _)).trans he]
  have he := mul_le_mul_of_nonneg_left h₂ (exp_pos (f (turn v S))).le
  rw [mul_left_comm,score_change] at he
  constructor <;> linarith [mul_le_mul_of_nonneg_left h₁ (exp_pos (f S)).le]

variable [Fintype V]

lemma sharp_test {n b : ℕ} (D : Layers V n b) (v : V)
    (h : ∀ S, exp |f S - f (turn v S)| ≤ 2*c-1) :
    av (fun S => exp (f S)*flag D.mid S) ≤
      (2*c)*av (fun S => exp (f S)*score f v S*D.height S) := by
  rw [← av_mul]
  apply sum_along v
  intro S hv
  have e := D.edge (turn_more hv)
  obtain ⟨h₁,h₂⟩ := edge_price hv (h S)
  have h₃ : 0 ≤ -(2*c) * (exp (f S) * score f v S) := (exp_pos _).le.trans h₁
  rw [score_change]
  linarith [mul_le_mul_of_nonneg_right h₁ (D.flat S),
    mul_le_mul_of_nonneg_right h₂ (D.flat (turn v S)),mul_le_mul_of_nonneg_left e h₃]

lemma sharp_tilt {n b : ℕ} (D : Layers V n b) (h : Rising f)
    (hc : 0 ≤ c) (hz : ∀ v S, exp |f S - f (turn v S)| ≤ 2*c-1) :
    √(Fintype.card V : ℝ) * av (fun S => exp (f S) * flag D.mid S) ≤
      c * av (fun S => exp (f S)) := by
  let m : ℝ := Fintype.card V
  rcases eq_or_ne m 0 with hm|hm
  · rw [show (Fintype.card V : ℝ) = 0 from hm,sqrt_zero,zero_mul]
    exact mul_nonneg hc (av_nonneg fun _ => (exp_pos _).le)
  have pos : 0 < m := lt_of_le_of_ne (by unfold m; positivity) (Ne.symm hm)
  have he (S : Finset V) :
      4*√m * (exp (f S)*total f S * D.height S) ≤
        4*(exp (f S)*total f S ^ 2) + m * exp (f S) := by
    have sq : D.height S ^ 2 ≤ 1 := by nlinarith [D.lower S,D.upper S]
    have z : 4*√m * (total f S * D.height S) ≤ 4*total f S ^ 2 + m := by
      have k := sq_nonneg (2*total f S - √m * D.height S)
      rw [sub_sq,mul_pow,mul_pow,sq_sqrt pos.le] at k
      nlinarith [mul_le_mul_of_nonneg_left sq pos.le]
    linarith [mul_le_mul_of_nonneg_left z (exp_pos (f S)).le]
  have eb := av_mono he
  rw [av_mul,av_add,av_mul,av_mul m] at eb
  have low := sum_le_sum (s := (univ : Finset V)) fun v _ => sharp_test D v (hz v)
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_sum,← av_sum] at low
  simp only [← sum_mul,← mul_sum] at low
  have shape : m * av (fun S => exp (f S) * flag D.mid S) ≤
      2*c*av (fun S => exp (f S)*total f S * D.height S) := low
  have sec : av (fun S => exp (f S)*total f S ^ 2) ≤ m*(1/4*av (fun S => exp (f S))) :=
    score_quarter h
  apply le_of_mul_le_mul_left _ pos
  change m * (√m * _) ≤ _
  linarith only [mul_le_mul_of_nonneg_left shape (Real.sqrt_nonneg m),
    mul_le_mul_of_nonneg_left eb hc,mul_le_mul_of_nonneg_left sec hc]

end
end PartitionCuts.Square.Hits.Slices
end

section
namespace PartitionCuts.Square.Hits.Slices

open Finset
noncomputable section
variable {X : Type} {s : Finset X} {u : ℕ}

def mean (s : Finset X) (u : ℕ) (f : Finset X → ℝ) :=
  av fun z : ↥(s.powersetCard u) => f z.val

lemma sample (hu : u ≤ s.card) : Nonempty ↥(s.powersetCard u) := by
  obtain ⟨t,ht,hc⟩ := exists_subset_card_eq hu
  exact ⟨⟨t,mem_powersetCard.mpr ⟨ht,hc⟩⟩⟩

lemma mean_congr {f g : Finset X → ℝ} (e : ∀ t ⊆ s, t.card = u → f t = g t) :
    mean s u f = mean s u g := by
  apply av_congr
  intro t
  obtain ⟨ht,hc⟩ := mem_powersetCard.mp t.property
  exact e t.val ht hc

lemma mean_mono {f g : Finset X → ℝ} (e : ∀ t ⊆ s, t.card = u → f t ≤ g t) :
    mean s u f ≤ mean s u g := by
  apply av_mono
  intro t
  obtain ⟨ht,hc⟩ := mem_powersetCard.mp t.property
  exact e t.val ht hc

lemma mean_eq (hu : u ≤ s.card) (f : Finset X → ℝ) :
    (s.card.choose u : ℝ) * mean s u f = ∑ t ∈ s.powersetCard u, f t := by
  let _ := sample hu
  have h := av_eq (fun t : ↥(s.powersetCard u) => f t.val)
  rw [Fintype.card_coe,card_powersetCard] at h
  exact h.trans (sum_attach _ _)

lemma mean_const (hu : u ≤ s.card) (a : ℝ) : mean s u (fun _ => a) = a := by
  let _ := sample hu
  exact av_const _

lemma mean_sub (s : Finset X) (u : ℕ) (f g : Finset X → ℝ) :
    mean s u (fun t => f t - g t) = mean s u f - mean s u g := av_sub _ _

lemma mean_add (s : Finset X) (u : ℕ) (f g : Finset X → ℝ) :
    mean s u (fun t => f t + g t) = mean s u f + mean s u g := av_add _ _

lemma mean_mul (s : Finset X) (u : ℕ) (a : ℝ) (f : Finset X → ℝ) :
    mean s u (fun t => a * f t) = a * mean s u f := av_mul _ _

lemma mean_rmul (s : Finset X) (u : ℕ) (f : Finset X → ℝ) (a : ℝ) :
    mean s u (fun t => f t * a) = mean s u f * a := av_rmul _ _

lemma mean_sum {J : Type} (s : Finset X) (u : ℕ) (a : Finset J) (f : Finset X → J → ℝ) :
    mean s u (fun t => ∑ j ∈ a, f t j) = ∑ j ∈ a, mean s u (fun t => f t j) := av_sum _ _

variable [DecidableEq X]

lemma mean_rest (hu : u ≤ s.card) (f : Finset X → ℝ) :
    mean s u (fun t => f (s \ t)) = mean s (s.card-u) f := by
  apply mul_left_cancel₀ (show (s.card.choose u : ℝ) ≠ 0 from
    (Nat.cast_pos.mpr (Nat.choose_pos hu)).ne')
  rw [mean_eq hu,← Nat.choose_symm hu,mean_eq (Nat.sub_le _ _)]
  apply sum_bij' (fun t _ => s \ t) (fun t _ => s \ t)
  · intro t ht
    obtain ⟨h,c⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset h,c]⟩
  · intro t ht
    obtain ⟨h,c⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset h,c]; omega⟩
  · intro t ht
    exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp ht).1
  · intro t ht
    exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp ht).1
  · intros
    rfl

end
end PartitionCuts.Square.Hits.Slices
end

section
namespace PartitionCuts.Square.Hits.Slices

open Finset
noncomputable section
variable {X : Type} [DecidableEq X] {s : Finset X} {x y z : X} {u : ℕ}

lemma swap_inside (hx : x ∈ s) (hy : y ∈ s) {v : X} (hv : v ∈ s) :
    Equiv.swap x y v ∈ s := by
  by_cases e : v = x
  · simpa [e] using hy
  by_cases g : v = y
  · simpa [g] using hx
  rwa [Equiv.swap_apply_of_ne_of_ne e g]

lemma swap_twice (x y : X) (t : Finset X) :
    (t.map (Equiv.swap x y).toEmbedding).map (Equiv.swap x y).toEmbedding = t := by
  ext v
  simp

lemma mean_swap (hu : u ≤ s.card) (hx : x ∈ s) (hy : y ∈ s) (f : Finset X → ℝ) :
    mean s u (fun t => f (t.map (Equiv.swap x y).toEmbedding)) = mean s u f := by
  apply mul_left_cancel₀ (show (s.card.choose u : ℝ) ≠ 0 from
    (Nat.cast_pos.mpr (Nat.choose_pos hu)).ne')
  rw [mean_eq hu,mean_eq hu]
  let g (t : Finset X) := t.map (Equiv.swap x y).toEmbedding
  have a (t : Finset X) (ht : t ∈ s.powersetCard u) : g t ∈ s.powersetCard u := by
    obtain ⟨h,c⟩ := mem_powersetCard.mp ht
    refine mem_powersetCard.mpr ⟨?_,by unfold g; rwa [card_map]⟩
    intro v hv
    obtain ⟨k,hk,rfl⟩ := mem_map.mp hv
    exact swap_inside hx hy (h hk)
  exact sum_bij' (fun t _ => g t) (fun t _ => g t) a a
    (fun t _ => swap_twice _ _ t) (fun t _ => swap_twice _ _ t) (fun _ _ => rfl)

lemma spin_image (x y v : X) (t : Finset X) :
    spin v (t.map (Equiv.swap x y).toEmbedding) = spin (Equiv.swap x y v) t := by
  simp [spin]

lemma spin_equal (hu : u ≤ s.card) (hx : x ∈ s) (hy : y ∈ s) :
    mean s u (spin x) = mean s u (spin y) := by
  rw [← mean_swap hu hx hy (spin x)]
  simp only [spin_image,Equiv.swap_apply_left]

lemma corr_equal (hu : u ≤ s.card) (hy : y ∈ s) (hz : z ∈ s)
    (h : x ≠ y) (h' : x ≠ z) :
    mean s u (fun t => spin x t * spin y t) = mean s u (fun t => spin x t * spin z t) := by
  rw [← mean_swap hu hy hz (fun t => spin x t * spin y t)]
  simp only [spin_image,Equiv.swap_apply_of_ne_of_ne h h',Equiv.swap_apply_left]

end
end PartitionCuts.Square.Hits.Slices
end

section
namespace PartitionCuts.Square.Hits.Slices

open Finset
noncomputable section
variable {X : Type} [DecidableEq X] {s : Finset X} {x y : X} {u : ℕ}

lemma spin_total {t : Finset X} (ht : t ⊆ s) :
    ∑ z ∈ s, spin z t = 2*t.card-(s.card:ℝ) := by
  have he (z : X) : spin z t = 2*(if z ∈ t then (1:ℝ) else 0) - 1 := by
    unfold spin
    split <;> norm_num
  have hs : s.filter (fun z => z ∈ t) = t := by
    ext z
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨ht h,h⟩⟩
  simp only [he,sum_sub_distrib,← mul_sum,sum_boole,hs,sum_const,nsmul_eq_mul,mul_one]

lemma mean_spin (hu : u ≤ s.card) (hx : x ∈ s) :
    (s.card:ℝ) * mean s u (spin x) = 2*u-(s.card:ℝ) := by
  have h : mean s u (fun t => ∑ z ∈ s, spin z t) =
      mean s u (fun _ => 2*u-(s.card:ℝ)) :=
    mean_congr fun t ht c => by rw [spin_total ht,c]
  rw [mean_sum,mean_const hu] at h
  have he : (∑ z ∈ s, mean s u (spin z)) = ∑ _z ∈ s, mean s u (spin x) :=
    sum_congr rfl fun _ hz => spin_equal hu hz hx
  rw [he,sum_const,nsmul_eq_mul] at h
  exact h

lemma spin_corr (hu : u ≤ s.card) (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) :
    0 ≤ 1 + ((s.card:ℝ)-1)*mean s u (fun t => spin x t * spin y t) := by
  have h : mean s u (fun t => ∑ z ∈ s, spin x t * spin z t) =
      mean s u (fun t => spin x t * (2*u-(s.card:ℝ))) := by
    apply mean_congr
    intro t ht c
    rw [← mul_sum,spin_total ht,c]
  rw [mean_sum,mean_rmul,← sum_erase_add _ _ hx] at h
  let B := mean s u (fun t => spin x t * spin y t)
  have he (z : X) (hz : z ∈ s.erase x) : mean s u (fun t => spin x t * spin z t) = B :=
    corr_equal hu (mem_erase.mp hz).2 hy (Ne.symm (mem_erase.mp hz).1) hne
  have hx2 : mean s u (fun t => spin x t * spin x t) = 1 := by
    simp only [← sq,spin_sq,mean_const hu]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,hx2,card_erase_of_mem hx,
    Nat.cast_sub (card_pos.mpr ⟨x,hx⟩),Nat.cast_one,add_comm] at h
  change 0 ≤ 1+((s.card:ℝ)-1)*B
  rw [h,← mean_spin hu hx]
  rw [mul_left_comm,← sq]
  exact mul_nonneg (by positivity) (sq_nonneg _)

end
end PartitionCuts.Square.Hits.Slices
end

section
namespace PartitionCuts.Square.Hits.Slices

open Finset
noncomputable section
variable {X : Type} [DecidableEq X] {s : Finset X} {x : X} {u : ℕ}

def signed (s : Finset X) (w : X → ℝ) (t : Finset X) :=
  ∑ y ∈ s, spin y t * w y

lemma mean_signed (hu : u ≤ s.card) (w : X → ℝ) :
    (s.card:ℝ) * mean s u (signed s w) =
      (2*u-(s.card:ℝ)) * ∑ y ∈ s, w y := by
  unfold signed
  rw [mean_sum,mul_sum,mul_sum]
  exact sum_congr rfl fun y hy => by rw [mean_rmul,← mul_assoc,mean_spin hu hy]

lemma signed_sub (w : X → ℝ) {t : Finset X} (ht : t ⊆ s) :
    signed s w t = (∑ y ∈ t, w y) - ∑ y ∈ s \ t, w y := by
  unfold signed
  rw [← sum_sdiff ht]
  have hr : ∀ y ∈ s \ t, spin y t * w y = -w y := by
    intro y hy
    simp [spin,(mem_sdiff.mp hy).2]
  have hl : ∀ y ∈ t, spin y t * w y = w y := by
    intro y hy
    simp [spin,hy]
  rw [sum_congr rfl hr,sum_congr rfl hl,sum_neg_distrib]
  ring

lemma signed_detect (hu : u ≤ s.card) (hx : x ∈ s) (w : X → ℝ) (hw : ∀ y, 0 ≤ w y) :
    (s.card:ℝ) * w x ≤ (∑ y ∈ s, w y) +
      (s.card-1:ℝ) * mean s u (fun t => |signed s w t|) := by
  have h₁ (y : X) (hy : y ∈ s) : (if x = y then (s.card:ℝ)*w x else 0) ≤
      w y + ((s.card:ℝ)-1)*mean s u (fun t => spin x t * spin y t * w y) := by
    rw [mean_rmul]
    by_cases e : x = y
    · subst y
      simp only [ite_true,← sq,spin_sq,mean_const hu]
      exact le_of_eq (by ring)
    · rw [ite_eq_right e]
      linarith [mul_nonneg (spin_corr hu hx hy e) (hw y)]
  have hb := sum_le_sum h₁
  rw [sum_add_distrib,← mul_sum,← mean_sum] at hb
  simp only [sum_ite_eq,hx,ite_true] at hb
  apply hb.trans
  apply add_le_add_right
  have hn : 1 ≤ (s.card : ℝ) := by exact_mod_cast (card_pos.mpr ⟨x,hx⟩)
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  apply mean_mono
  intro t _ _
  simp only [mul_assoc,← mul_sum]
  calc
    _ ≤ |spin x t * signed s w t| := le_abs_self _
    _ = _ := by rw [abs_mul,spin_abs,one_mul]

end
end PartitionCuts.Square.Hits.Slices
end

section
namespace PartitionCuts.Square

open Finset
noncomputable section

variable {K V : Type} [Field K] [DecidableEq V] [Fintype V]

def factor {A : Type} [CommRing A] (a : A) : Polynomial A :=
  1 + Polynomial.X * Polynomial.C a

@[simp] lemma factor_zero {A : Type} [CommRing A] : factor (0 : A) = 1 := by simp [factor]

lemma factor_add {A : Type} [CommRing A] {a b : A} (h : a*b = 0) :
    factor (a+b) = factor a * factor b := by
  have e : Polynomial.C a * Polynomial.C b = 0 := by rw [← map_mul,h,map_zero]
  unfold factor
  rw [map_add]
  linear_combination -(Polynomial.X : Polynomial A)^2 * e

def series (a : operators K V) : Polynomial (operators K V) :=
  ∏ S : Finset V, if S = ∅ then 1 else factor (read S a • (atom S : operators K V))

@[simp] lemma series_zero : series (0 : operators K V) = 1 := by simp [series]

lemma series_add (a b : operators K V) : series (a+b) = series a * series b := by
  unfold series
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro S _
  by_cases h : S = ∅
  · simp [h]
  · simp only [h,↓reduceIte,map_add,add_smul]
    apply factor_add
    simp [atom_sq h]

lemma series_sum {J : Type} (s : Finset J) (a : J → operators K V) :
    series (∑ i ∈ s, a i) = ∏ i ∈ s, series (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,series_add,ih]

lemma series_atom {T : Finset V} (h : T ≠ ∅) (c : K) :
    series (c • (atom T : operators K V)) = factor (c • (atom T : operators K V)) := by
  unfold series
  rw [prod_eq_single T]
  · simp [read_atom,h]
  · intro S _ hn
    simp [read_atom,hn]
  · simp

set_option maxHeartbeats 2400000 in
lemma series_piece {T : Finset V} (h : T ≠ ∅) (c : K) (b : operators K V) :
    series ((c • atom T) * b) = factor ((c • atom T) * b) := by
  have step (s : Finset (Finset V)) :
      series ((c • (atom T : operators K V)) * ∑ S ∈ s, read S b • (atom S : operators K V)) =
      factor ((c • (atom T : operators K V)) * ∑ S ∈ s, read S b • (atom S : operators K V)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert S s hS ih =>
      rw [sum_insert hS,mul_add,series_add,ih, factor_add]
      · congr 1
        rw [smul_mul_smul_comm,atom_mul]
        split
        · exact series_atom (by simp [h]) _
        · simp
      · rw [mul_mul_mul_comm]
        simp [atom_sq h]
  simpa only [rebuild] using step univ

theorem series_product [CharP K 2] {a b : operators K V}
    (ha : read ∅ a = 0) (hb : read ∅ b = 0) :
    series (a*b) = factor (a*b) := by
  have step (s : Finset (Finset V)) :
      series ((∑ S ∈ s, read S a • atom S) * b) =
      factor ((∑ S ∈ s, read S a • atom S) * b) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert S s hS ih =>
      rw [sum_insert hS,add_mul,series_add,ih,factor_add]
      · by_cases h : S = ∅
        · simp [h,ha]
        · rw [series_piece h]
      · rw [mul_mul_mul_comm,positive_sq b hb,mul_zero]
  simpa only [rebuild] using step univ

variable {K' W : Type} [Field K'] [DecidableEq W] [Fintype W]

lemma preserves_positive [CharP K 2] (φ : operators K V →+* operators K' W)
    {a : operators K V} (h : read ∅ a = 0) : read ∅ (φ a) = 0 := by
  have e : read ∅ (φ a) * read ∅ (φ a) = 0 := by
    rw [← constant_mul, ← map_mul, positive_sq a h, map_zero, map_zero]
  exact (mul_eq_zero.mp e).elim id id

theorem monomial_change [CharP K 2] [CharP K' 2]
    (φ : operators K V →+* operators K' W) (c : K) {S : Finset V} (hs : 2 ≤ S.card) :
    series (φ (c • atom S)) = factor (φ (c • atom S)) := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < S.card by omega)
  have hn : S.erase v ≠ ∅ := by
    rw [← Finset.nonempty_iff_ne_empty,← card_pos,card_erase_of_mem hv]
    omega
  have he : c • (atom S : operators K V) =
      (c • atom (S.erase v)) * atom {v} := by
    rw [smul_mul_assoc,atom_mul]
    simp [hv]
  rw [he,map_mul]
  apply series_product
  · exact preserves_positive φ (by simp [read_atom,Ne.symm hn])
  · exact preserves_positive φ (by simp [read_atom])

theorem series_change [CharP K 2] [CharP K' 2]
    (φ : operators K V →+* operators K' W) {a : operators K V}
    (ha : ∀ S : Finset V, S.card < 2 → read S a = 0) :
    series (φ a) = Polynomial.map φ (series a) := by
  have left : series (φ a) =
      ∏ S : Finset V, series (φ (read S a • atom S)) := by
    rw [← series_sum, ← map_sum,rebuild]
  rw [left,series,Polynomial.map_prod]
  apply prod_congr rfl
  intro S _
  by_cases h : 2 ≤ S.card
  · have hne : S ≠ ∅ := by rintro rfl; simp at h
    rw [monomial_change φ _ h]
    simp [hne,factor]
  · simp [ha S (by omega)]

def gamma (a : operators K V) (j : ℕ) : operators K V := (series a).coeff j

theorem gamma_change [CharP K 2] [CharP K' 2]
    (φ : operators K V →+* operators K' W) {a : operators K V}
    (ha : ∀ S : Finset V, S.card < 2 → read S a = 0) (j : ℕ) :
    gamma (φ a) j = φ (gamma a j) := by
  unfold gamma
  rw [series_change φ ha, Polynomial.coeff_map]

end
end PartitionCuts.Square
end

section
namespace PartitionCuts.Square

open Finset
noncomputable section

variable {A B D : Type} [CommRing A] [CommRing B] [CommRing D]

def previous (g : ℕ → A) : ℕ → A
  | 0 => 0
  | n+1 => g n

structure Peel (A B : Type) [CommRing A] [CommRing B] where
  up : B →+* A
  x : A
  y : A
  xx : x*x = 0
  yy : y*y = 0
  full : Function.Injective fun b => x*y*up b
  part : A → B
  fst : A → B
  snd : A → B
  rest : A → B
  expand (a : A) : a = up (part a) + x*up (fst a) + y*up (snd a) + x*y*up (rest a)

namespace Peel

variable (p : Peel A B)

def push : B →+ A where
  toFun b := p.x*p.y*p.up b
  map_zero' := by simp
  map_add' _ _ := by rw [map_add,mul_add]

lemma push_inj : Function.Injective p.push := p.full

lemma push_near (a : A) (b : B) : p.push b * a = p.push (b * p.part a) := by
  change p.x*p.y*p.up b * a = p.x*p.y*p.up (b * p.part a)
  rw [map_mul]
  conv_lhs => rhs; rw [p.expand a]
  simp only [mul_add]
  have hx : p.x*p.y*p.up b*p.x = 0 := by
    rw [show p.x*p.y*p.up b*p.x = p.x*p.x*p.y*p.up b by ring,p.xx]; simp
  have hy : p.x*p.y*p.up b*p.y = 0 := by
    rw [show p.x*p.y*p.up b*p.y = p.y*p.y*p.x*p.up b by ring,p.yy]; simp
  simp only [← mul_assoc,hx,hy,zero_mul,add_zero]

lemma push_up (b c : B) : p.push b * p.up c = p.push (b*c) := by
  change p.x*p.y*p.up b*p.up c = p.x*p.y*p.up (b*c)
  rw [map_mul,mul_assoc]

lemma cancel_top {a b : B} (h : p.up a + p.push b = 0) : a = 0 ∧ b = 0 := by
  have hh := congrArg (fun z => z * (p.x*p.y)) h
  have e : p.push b * (p.x*p.y) = 0 := by
    change p.x*p.y*p.up b * (p.x*p.y) = 0
    rw [show p.x*p.y*p.up b * (p.x*p.y) = p.x*p.x*p.y*p.y*p.up b by ring,p.xx]
    simp
  change (p.up a + p.push b) * (p.x*p.y) = 0 * (p.x*p.y) at hh
  rw [add_mul,e,add_zero,zero_mul,mul_comm] at hh
  have h0 : a = 0 := p.push_inj (show p.push a = p.push 0 by rw [map_zero]; exact hh)
  refine ⟨h0,p.push_inj ?_⟩
  simpa [h0] using h

def step (g : ℕ → B) (s : ℕ) := p.up (g s) + p.push (previous g s)

lemma split_prev (g : ℕ → B) (s : ℕ) :
    previous (p.step g) (s+1) = p.up (g s) + p.push (previous g s) := rfl

lemma step_zero {g : ℕ → B} {s : ℕ} (h : p.step g (s+1) = 0) :
    g (s+1) = 0 ∧ g s = 0 := p.cancel_top h

lemma pair_terms (a b : A) (u : B)
    (ha : u * p.part a = 0) (hb : u * p.part b = 0) :
    p.up u * a * b =
      p.push (u * p.fst a * p.snd b + u * p.snd a * p.fst b) := by
  have he : p.up u * p.up (p.part a) = 0 := by rw [← map_mul,ha,map_zero]
  have hf : p.up u * p.up (p.part b) = 0 := by rw [← map_mul,hb,map_zero]
  change p.up u * a * b = p.x*p.y*p.up (u * p.fst a * p.snd b + u * p.snd a * p.fst b)
  conv_lhs => lhs; rhs; rw [p.expand a]
  conv_lhs => rhs; rw [p.expand b]
  simp only [map_add,map_mul]
  linear_combination
    (p.up (p.part b) + p.x*p.up (p.fst b) + p.y*p.up (p.snd b) +
      p.x*p.y*p.up (p.rest b))*he +
    (p.x*p.up (p.fst a) + p.y*p.up (p.snd a) + p.x*p.y*p.up (p.rest a))*hf +
    (p.up u*(p.up (p.fst a)*p.up (p.fst b) +
      p.y*(p.up (p.fst a)*p.up (p.rest b)+p.up (p.rest a)*p.up (p.fst b)) +
      p.y*p.y*p.up (p.rest a)*p.up (p.rest b)))*p.xx +
    (p.up u*(p.up (p.snd a)*p.up (p.snd b) +
      p.x*(p.up (p.snd a)*p.up (p.rest b)+p.up (p.rest a)*p.up (p.snd b))))*p.yy

end Peel

structure Compression (f : ℕ → A) (D : Type) [CommRing D] (s n : ℕ) where
  emb : D →+ A
  injective : Function.Injective emb
  project : A → D
  compatible (z : D) (a : A) : emb z * a = emb (z * project a)
  val : D
  high : f s = emb val
  left : A → Fin n → D
  right : A → Fin n → D
  pair (a b : A) (ha : f s * a = 0) (hb : f s * b = 0) :
    previous f s * a * b = emb (∑ i, left a i * right b i)

namespace Compression

def start (g : ℕ → A) (s : ℕ) : Compression g A s (if s = 0 then 0 else 1) where
  emb := AddMonoidHom.id A
  injective := Function.injective_id
  project := id
  compatible _ _ := rfl
  val := g s
  high := rfl
  left a _ := previous g s * a
  right b _ := b
  pair a b _ _ := by
    simp only [AddMonoidHom.id_apply,Finset.sum_const,card_univ,Fintype.card_fin]
    cases s <;> simp [previous]

end Compression

variable {g : ℕ → B} {s n : ℕ}

def Compression.extend (p : Peel A B) (h : g (s+1) = 0) (c : Compression g D s n) :
    Compression (p.step g) D (s+1) (n+2) where
  emb := p.push.comp c.emb
  injective := p.push_inj.comp c.injective
  project := fun a => c.project (p.part a)
  compatible z a := by simp only [AddMonoidHom.comp_apply,p.push_near,c.compatible]
  val := c.val
  high := by
    change p.up (g (s+1)) + p.push (g s) = p.push (c.emb c.val)
    rw [h,map_zero,zero_add,c.high]
  left a := Fin.cons (c.val*c.project (p.fst a))
    (Fin.cons (c.val*c.project (p.snd a)) (c.left (p.part a)))
  right b := Fin.cons (c.project (p.snd b))
    (Fin.cons (c.project (p.fst b)) (c.right (p.part b)))
  pair a b ha hb := by
    have aux (w : A) (hw : p.step g (s+1) * w = 0) : g s * p.part w = 0 := by
      change (p.up (g (s+1)) + p.push (g s)) * w = 0 at hw
      rw [h,map_zero,zero_add,p.push_near] at hw
      apply p.push_inj
      rwa [map_zero]
    have ha' := aux a ha
    have hb' := aux b hb
    rw [p.split_prev,add_mul,add_mul,p.push_near,p.push_near,c.pair _ _ ha' hb',
        p.pair_terms _ _ _ ha' hb']
    simp only [c.high,c.compatible,AddMonoidHom.comp_apply,Fin.sum_univ_succ,Fin.cons_zero,
      Fin.cons_succ,map_add]
    abel

inductive Steps (u : ℕ → D) : {A : Type} → [CommRing A] → (ℕ → A) → ℕ → Prop where
  | done : Steps u u 0
  | more {A B : Type} [CommRing A] [CommRing B]
      {g : ℕ → B} {q : ℕ} (p : Peel A B)
      (sub : Steps u g q) : Steps u (p.step g) (q+1)

theorem Steps.compress {u : ℕ → D} {f : ℕ → A} {q s : ℕ}
    (chain : Steps u f q) (hq : q ≤ s) (hz : f (s+1) = 0) :
    Nonempty (Compression f D s (2*q + if q < s then 1 else 0)) := by
  induction chain generalizing s with
  | done =>
    have e : (2*0 + if 0 < s then 1 else 0) = if s = 0 then 0 else 1 := by
      split_ifs <;> omega
    rw [e]
    exact ⟨Compression.start _ _⟩
  | @more A B _ _ g q p _ ih =>
    cases s with
    | zero => omega
    | succ s =>
      have he : g (s+1) = 0 := (p.step_zero hz).2
      obtain ⟨t⟩ := ih (s := s) (by omega) he
      have e : 2*(q+1) + (if q+1 < s+1 then 1 else 0) =
          (2*q + if q < s then 1 else 0) + 2 := by split_ifs <;> omega
      rw [e]
      exact ⟨Compression.extend p he t⟩

variable {K X I : Type} [Field K] [DecidableEq X] [Fintype X] [Fintype I]

theorem short_bound {f : ℕ → A} {u : ℕ → operators K X} {q r : ℕ}
    (chain : Steps u f q) (hq : q ≤ r+1) (hz : f (r+2) = 0)
    (a b : I → A) (ha : ∀ i, f (r+1) * a i = 0) (hb : ∀ i, f (r+1) * b i = 0)
    (test : ∀ i j, f r * a i * b j ≠ 0 ↔ i = j) :
    Fintype.card I ≤ (2*q + if q ≤ r then 1 else 0) *
        (Fintype.card X).choose (Fintype.card X / 2) := by
  obtain ⟨c⟩ := chain.compress hq hz
  have e (i j : I) : c.emb (∑ l, c.left (a i) l * c.right (b j) l) =
      f r * a i * b j := (c.pair _ _ (ha i) (hb j)).symm
  have diag : ∀ i, ∑ l, c.left (a i) l * c.right (b i) l ≠ 0 := by
    intro i he
    apply (test i i).mpr rfl
    rw [← e,he,map_zero]
  have cross : ∀ i j, i ≠ j → ∑ l, c.left (a i) l * c.right (b j) l = 0 := by
    intro i j hn
    apply c.injective
    rw [e,map_zero]
    exact not_ne_iff.mp (fun h => hn ((test i j).mp h))
  simpa only [Fintype.card_fin,Nat.lt_succ_iff] using
    module_bound (fun i => c.left (a i)) (fun j => c.right (b j)) diag cross

end
end PartitionCuts.Square
end

section
namespace PartitionCuts.Square

open Finset
noncomputable section

variable {K V W : Type} [Field K] [DecidableEq V] [Fintype V]
    [DecidableEq W] [Fintype W]

def High (d : ℕ) (f : operators K V) : Prop :=
  ∀ S : Finset V, S.card < d → read S f = 0

variable {d t : ℕ} {a b : operators K V}

omit [Fintype V] in
lemma High.zero (d : ℕ) : High d (0 : operators K V) := fun _ _ => map_zero _

omit [Fintype V] in
lemma High.bot (a : operators K V) : High 0 a := fun _ h => (Nat.not_lt_zero _ h).elim

omit [Fintype V] in
lemma High.mono (h : High d a) (ht : t ≤ d) : High t a :=
  fun S hS => h S (hS.trans_le ht)

omit [Fintype V] in
lemma High.plus (ha : High d a) (hb : High d b) : High d (a+b) := by
  intro S hS
  rw [map_add,ha S hS,hb S hS,add_zero]

omit [Fintype V] in
lemma high_one : High 1 a ↔ read ∅ a = 0 := by
  constructor
  · exact fun ha => ha _ (by simp)
  · intro h S hs
    have he : S = ∅ := card_eq_zero.mp (by omega)
    rwa [he]

omit [Fintype V] in
lemma high_atom (S : Finset V) : High S.card (atom S : operators K V) := by
  intro U hu
  have ne : U ≠ S := fun he => (ne_of_lt hu) (congrArg card he)
  simp [read_atom,ne]

lemma High.mul (ha : High d a) (hb : High t b) : High (d+t) (a*b) := by
  intro S hS
  have e : a*b = ∑ T : Finset V, read T a • (atom T * b) := by
    calc
      _ = (∑ T : Finset V, read T a • atom T) * b := by rw [rebuild]
      _ = _ := by rw [sum_mul]; simp only [smul_mul_assoc]
  rw [e,map_sum]
  apply sum_eq_zero
  intro T _
  by_cases ht : T.card < d
  · simp [ha T ht]
  by_cases he : T ⊆ S
  · have hd : (S \ T).card < t := by have := card_le_card he; rw [card_sdiff_of_subset he]; omega
    simp [read_mul,he,hb _ hd]
  · simp [read_mul,he]

omit [Fintype V] in
lemma High.scalar (ha : High d a) (c : K) : High d (c • a) := by
  intro S hS
  simp [ha S hS]

lemma select_coeff (a : operators K V) (p : Polynomial (operators K V)) (n : ℕ) :
    (factor a * p).coeff (n+1) = p.coeff (n+1) + a*p.coeff n := by
  simp [factor,add_mul,mul_assoc,Polynomial.coeff_X_mul,Polynomial.coeff_C_mul]

lemma select_constant (a : operators K V) (p : Polynomial (operators K V)) :
    (factor a * p).coeff 0 = p.coeff 0 := by simp [factor,add_mul,mul_assoc]

lemma High.gamma (ha : High d a) (n : ℕ) : High (d*n) (Square.gamma a n) := by
  let entry (S : Finset V) : operators K V :=
    if S = ∅ then 0 else read S a • (atom S : operators K V)
  have ent (S : Finset V) : High d (entry S) := by
    unfold entry
    split
    · exact High.zero _
    · by_cases h : S.card < d
      · rw [ha _ h,zero_smul]
        exact High.zero _
      exact ((high_atom S).mono (by omega : d ≤ S.card)).scalar _
  have e : series a = ∏ S : Finset V, factor (entry S) := by
    unfold series
    apply prod_congr rfl
    intro S _
    unfold entry
    split <;> simp
  unfold Square.gamma
  rw [e]
  suffices aux : ∀ s : Finset (Finset V), ∀ j : ℕ,
      High (d*j) ((∏ S ∈ s, factor (entry S)).coeff j) from aux _ n
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro j
    cases j with
    | zero => rw [Nat.mul_zero]; exact High.bot _
    | succ j => rw [prod_empty,Polynomial.coeff_one]; simp; exact High.zero _
  | @insert S s h ih =>
    intro j
    rw [prod_insert h]
    cases j with
    | zero => rw [Nat.mul_zero]; exact High.bot _
    | succ j =>
      rw [select_coeff]
      exact (ih (j+1)).plus (by simpa only [Nat.mul_succ, Nat.add_comm] using (ent S).mul (ih j))

lemma gamma_zero (a : operators K V) : gamma a 0 = 1 := by
  unfold gamma series
  suffices aux : ∀ s : Finset (Finset V),
      (∏ S ∈ s, if S = ∅ then 1 else factor (read S a • (atom S : operators K V))).coeff 0 = 1
      from aux _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert S s h ih =>
    rw [prod_insert h]
    split
    · rwa [one_mul]
    · rwa [select_constant]

lemma gamma_one (ha : High 1 a) : gamma a 1 = a := by
  have aux (s : Finset (Finset V)) :
      gamma (∑ S ∈ s, read S a • (atom S : operators K V)) 1 = ∑ S ∈ s, read S a • (atom S : operators K V) := by
    induction s using Finset.induction_on with
    | empty => simp only [sum_empty,gamma,series_zero]; rw [Polynomial.coeff_one]; simp
    | @insert S s h ih =>
      rw [sum_insert h]
      by_cases he : S = ∅
      · rw [he,(high_one.mp ha),zero_smul,zero_add]
        exact ih
      unfold gamma
      rw [series_add,series_atom he,select_coeff]
      change gamma _ 1 + _ * gamma _ 0 = _
      rw [gamma_zero,ih,mul_one,add_comm]
  simpa only [rebuild] using aux univ

theorem gamma_peel [CharP K 2]
    (p : Peel (operators K V) (operators K W))
    {g : operators K W} (hg : High 2 g) :
    gamma (p.x*p.y + p.up g) = p.step (gamma g) := by
  have pos (u : operators K V) (h : u*u = 0) : read ∅ u = 0 := by
    have hz : read ∅ u * read ∅ u = 0 := by rw [← constant_mul,h,map_zero]
    exact (mul_eq_zero.mp hz).elim id id
  funext n
  cases n with
  | zero => simp [Peel.step,previous,gamma_zero]
  | succ n =>
    change (series _).coeff (n+1) = p.up (gamma g (n+1)) + p.x*p.y*p.up (gamma g n)
    rw [series_add,series_product (pos _ p.xx) (pos _ p.yy),select_coeff]
    exact congrArg₂ (· + ·) (gamma_change p.up hg _)
      (congrArg (p.x*p.y * ·) (gamma_change p.up hg n))

end
end PartitionCuts.Square
end

section
namespace PartitionCuts.Square

open Finset
noncomputable section

variable {K V W : Type} [Field K] [DecidableEq V] [Fintype V]
    [DecidableEq W] [Fintype W]

def renameLinear (e : W ↪ V) : operators K W →ₗ[K] operators K V where
  toFun a := ∑ S : Finset W, read S a • atom (S.map e)
  map_add' _ _ := by simp [add_smul,sum_add_distrib]
  map_smul' _ _ := by simp [smul_sum,mul_smul]

lemma rename_atom (e : W ↪ V) (S : Finset W) :
    renameLinear e (atom S : operators K W) = atom (S.map e) := by
  change (∑ T : Finset W, read T (atom S : operators K W) • atom (T.map e)) = _
  simp [read_atom]

lemma rename_mul (e : W ↪ V) (a b : operators K W) :
    renameLinear e (a*b) = renameLinear e a * renameLinear e b := by
  rw [← rebuild a, ← rebuild b]
  simp only [sum_mul,mul_sum,map_sum,map_smul]
  apply sum_congr rfl
  intro S _
  apply sum_congr rfl
  intro T _
  rw [smul_mul_smul_comm,map_smul,smul_mul_smul_comm,rename_atom,rename_atom,
    atom_mul,atom_mul]
  simp only [Finset.disjoint_map]
  split <;> simp [rename_atom,Finset.map_union]

def rename (e : W ↪ V) : operators K W →+* operators K V :=
  { (renameLinear e : operators K W →ₗ[K] operators K V).toAddMonoidHom with
    map_one' := by
      change renameLinear e (1 : operators K W) = 1
      rw [← atom_unit,rename_atom,map_empty,atom_unit]
    map_mul' := rename_mul e }

lemma renamed (e : W ↪ V) (a : operators K W) :
    rename e a = ∑ S : Finset W, read S a • atom (S.map e) := rfl

lemma rename_read (e : W ↪ V) (a : operators K W) (S : Finset W) :
    read (S.map e) (rename e a) = read S a := by
  rw [renamed]
  simp [read_atom]

lemma rename_zero (e : W ↪ V) (a : operators K W) (T : Finset V)
    (h : ∀ S : Finset W, T ≠ S.map e) : read T (rename e a) = 0 := by
  rw [renamed,map_sum]
  exact sum_eq_zero fun S _ => by simp [read_atom,h S]

lemma High.rename {d : ℕ} {a : operators K W} (ha : High d a) (e : W ↪ V) :
    High d (Square.rename e a) := by
  intro T ht
  by_cases h : ∃ S : Finset W, T = S.map e
  · obtain ⟨S,rfl⟩ := h
    rw [rename_read]
    exact ha _ (by simpa using ht)
  exact rename_zero e _ _ (not_exists.mp h)

abbrev Outside (U : Finset V) := {v : V // v ∉ U}

def away (U : Finset V) : Outside U ↪ V := Function.Embedding.subtype (· ∉ U)

omit [Fintype V] [DecidableEq V] in
lemma away_disjoint (U : Finset V) (S : Finset (Outside U)) :
    Disjoint U (S.map (away U)) := by
  apply Finset.disjoint_left.mpr
  intro i hi h
  obtain ⟨x,_,rfl⟩ := mem_map.mp h
  exact x.property hi

lemma read_off (U : Finset V) (S : Finset V) (b : operators K (Outside U))
    (h : ¬Disjoint U S) : read S (rename (away U) b) = 0 := by
  apply rename_zero
  rintro T rfl
  exact h (away_disjoint _ _)

def slice (U T : Finset V) (a : operators K V) : operators K (Outside U) :=
  polynomial fun S => read (T ∪ S.map (away U)) a

lemma on_slice (U T : Finset V) (a : operators K V) (S : Finset (Outside U)) :
    read S (slice U T a) = read (T ∪ S.map (away U)) a := read_polynomial _ _

lemma slice_high {U T : Finset V} {a : operators K V} {d : ℕ} (ht : T ⊆ U)
    (ha : High d a) : High (d-T.card) (slice U T a) := by
  intro S hs
  rw [on_slice]
  apply ha
  rw [card_union_of_disjoint ((away_disjoint U S).mono_left ht),card_map]
  omega

lemma read_lift (U : Finset V) (S : Finset (Outside U)) (b : operators K (Outside U)) :
    read (U ∪ S.map (away U)) (atom U * rename (away U) b) = read S b := by
  have hh : (U ∪ S.map (away U)) \ U = S.map (away U) := by
    ext x
    simp only [mem_sdiff,mem_union]
    have h : x ∈ U → x ∉ S.map (away U) := fun hx => Finset.disjoint_left.mp (away_disjoint U S) hx
    tauto
  rw [read_mul,ite_eq_left subset_union_left,hh,rename_read]

lemma slice_project {U T : Finset V} (ht : T ⊆ U) (a : operators K V) (S : Finset V) :
    read S (atom T * rename (away U) (slice U T a)) =
      if S ∩ U = T then read S a else 0 := by
  classical
  rw [read_mul]
  by_cases hh : S ∩ U = T
  · subst T
    let A := (S \ U).subtype (· ∉ U)
    have ea : A.map (away U) = S \ U :=
      Finset.subtype_map_of_mem (fun _ hi => (mem_sdiff.mp hi).2)
    rw [ite_eq_left rfl,ite_eq_left inter_subset_left,sdiff_inter_self_left,
        ← ea,rename_read,on_slice,ea,union_comm,sdiff_union_inter]
  rw [ite_eq_right hh]
  by_cases h : T ⊆ S
  · rw [ite_eq_left h]
    apply read_off
    intro he
    apply hh
    ext x
    have hd : x ∈ U → x ∉ S \ T := fun hx => Finset.disjoint_left.mp he hx
    simp only [mem_sdiff] at hd
    simp only [mem_inter]
    exact ⟨fun hx => by
        by_contra hn
        exact hd hx.2 ⟨hx.1,hn⟩, fun hx => ⟨h hx,ht hx⟩⟩
  exact ite_eq_right h

def plain (K : Type) [Field K] {x y : V} (hne : x ≠ y) :
    Peel (operators K V) (operators K (Outside {x,y})) where
  up := rename (away {x,y})
  x := atom {x}
  y := atom {y}
  xx := atom_sq (by simp)
  yy := atom_sq (by simp)
  full := by
    intro b c h
    simp [atom_mul,hne] at h
    apply read_ext
    intro S
    rw [← read_lift {x,y} S b,← read_lift {x,y} S c,h]
  part := slice {x,y} ∅
  fst := slice {x,y} {x}
  snd := slice {x,y} {y}
  rest := slice {x,y} {x,y}
  expand a := by
    have hm : (atom {x} : operators K V) * atom {y} = atom {x,y} := by
      simp [atom_mul,hne]
    apply read_ext
    intro S
    have h0 := slice_project (empty_subset ({x,y} : Finset V)) a S
    rw [atom_unit,one_mul] at h0
    rw [hm,map_add,map_add,map_add,h0,
      slice_project (by simp : ({x} : Finset V) ⊆ {x,y}) a S,
      slice_project (by simp : ({y} : Finset V) ⊆ {x,y}) a S,
      slice_project (Subset.rfl : ({x,y} : Finset V) ⊆ {x,y}) a S]
    have neq (b : V) : ({b} : Finset V) ≠ {x,y} := by
      intro he
      have hh := congrArg card he
      simp [hne] at hh
    have em : (∅ : Finset V) ≠ {x,y} := by
      intro he
      have hh := congrArg card he
      simp [hne] at hh
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · have e : S ∩ {x,y} = {x,y} := Finset.inter_eq_right.mpr (by intro z hz; simp at hz; grind)
      simp only [e,Ne.symm em,Ne.symm (neq x),Ne.symm (neq y),↓reduceIte,add_zero,zero_add]
    · have e : S ∩ {x,y} = {x} := by ext; simp; grind
      rw [e,ite_eq_right (neq x)]
      simp [hne]
    · have e : S ∩ {x,y} = {y} := by ext; simp; grind
      rw [e,ite_eq_right (neq y)]
      simp [Ne.symm hne]
    · have e : S ∩ {x,y} = ∅ := by ext; simp; grind
      rw [e,ite_eq_right em]
      simp

lemma drop_two {x y : V} (hne : x ≠ y) :
    Fintype.card (Outside {x,y}) + 2 = Fintype.card V := by
  have h : (({x,y} : Finset V)).card = 2 := card_eq_two.mpr ⟨x,y,hne,rfl⟩
  have he : Fintype.card (Outside {x,y}) = Fintype.card V - 2 := by
    unfold Outside
    rw [Fintype.card_subtype_compl (fun z => z ∈ ({x,y} : Finset V))]
    rw [Fintype.card_coe,h]
  have le := card_le_univ ({x,y} : Finset V)
  omega

end
end PartitionCuts.Square
end

section
namespace PartitionCuts.Square

open Finset
noncomputable section

namespace Peel
variable {A B : Type} [CommRing A] [CommRing B] (p : Peel A B)

def swap : Peel A B where
  up := p.up
  x := p.y
  y := p.x
  xx := p.yy
  yy := p.xx
  full := by rw [mul_comm p.y p.x]; exact p.full
  part := p.part
  fst := p.snd
  snd := p.fst
  rest := p.rest
  expand a := by
    conv_lhs => rw [p.expand a]
    ring

def scale (d w : B) (hd : d*w = 1) : Peel A B where
  up := p.up
  x := p.x*p.up d
  y := p.y
  xx := by rw [mul_mul_mul_comm,p.xx,zero_mul]
  yy := p.yy
  full := by
    intro a b h
    have he (z : B) : p.x * p.up d * p.y * p.up z = p.push (d*z) := by
      change _ = p.x*p.y*p.up (d*z)
      rw [map_mul]
      ring
    dsimp only at h
    rw [he,he] at h
    have hu := congrArg (· * w) (p.push_inj h)
    simpa only [mul_right_comm d _ w,hd,one_mul] using hu
  part := p.part
  fst a := w*p.fst a
  snd := p.snd
  rest a := w*p.rest a
  expand a := by
    have h : p.up d * p.up w = 1 := by rw [← map_mul,hd,map_one]
    conv_lhs => rw [p.expand a]
    simp only [map_mul]
    linear_combination -(p.x*p.up (p.fst a) + p.x*p.y*p.up (p.rest a))*h

lemma translated_inj (c : B) :
    Function.Injective fun b => (p.x+p.up c)*p.y*p.up b := by
  intro a b h
  have he (z : B) :
      p.x*((p.x+p.up c)*p.y*p.up z) = p.push (c*z) := by
    change _ = p.x*p.y*p.up (c*z)
    rw [map_mul]
    linear_combination (p.y*p.up z)*p.xx
  have hu := congrArg (p.x * ·) h
  rw [he,he] at hu
  have hc : p.up c*p.up a = p.up c*p.up b := by
    rw [← map_mul,← map_mul,p.push_inj hu]
  apply p.full
  linear_combination h - p.y*hc

def translate (c : B) (h : (p.x+p.up c)*(p.x+p.up c) = 0) : Peel A B where
  up := p.up
  x := p.x+p.up c
  y := p.y
  xx := h
  yy := p.yy
  full := p.translated_inj c
  part a := p.part a - c*p.fst a
  fst := p.fst
  snd a := p.snd a - c*p.rest a
  rest := p.rest
  expand a := by
    conv_lhs => rw [p.expand a]
    simp only [map_sub,map_mul]
    ring

end Peel

variable {K V W : Type} [Field K] [DecidableEq V] [Fintype V] [CharP K 2]
    [DecidableEq W] [Fintype W]

lemma invert_constant (a : operators K V) (ha : read ∅ a ≠ 0) :
    ∃ b, a*b = 1 := by
  let c := read ∅ a
  have h : read ∅ (a - c • (1 : operators K V)) = 0 := by
    have e : read ∅ (1 : operators K V) = 1 := by
      rw [← atom_unit,read_atom]
      simp
    simp [c,e]
  have hsq := positive_sq _ h
  let C := c • (1 : operators K V)
  have twice : a*C+a*C = 0 := cancel_add _
  have eq : a*a = C*C := by
    change (a-C)*(a-C) = 0 at hsq
    linear_combination hsq + twice - cancel_add (C*C)
  refine ⟨(c*c)⁻¹ • a, ?_⟩
  have hne : c*c ≠ 0 := mul_ne_zero ha ha
  rw [mul_smul_comm,eq]
  change (c*c)⁻¹ • ((c • (1 : operators K V))*(c • (1 : operators K V))) = 1
  rw [smul_mul_smul_comm,one_mul,smul_smul,inv_mul_cancel₀ hne,one_smul]

structure Pivot (a : operators K V) (W : Type) [DecidableEq W] [Fintype W] where
  p : Peel (operators K V) (operators K W)
  g : operators K W
  high : High 2 g
  value : a = p.x*p.y + p.up g
  embed {d : ℕ} {b : operators K W} : High d b → High d (p.up b)
  recover {d : ℕ} {b c : operators K W} :
    High (d+2) (p.up b + p.push c) → High d c

omit [CharP K 2] in
lemma original_recover {x y : V} (h : x ≠ y)
    (a b c d : operators K (Outside {x,y})) {n : ℕ}
    (hh : High (n+2) ((plain K h).up a +
      (plain K h).x*(plain K h).up b + (plain K h).y*(plain K h).up c +
      (plain K h).x*(plain K h).y*(plain K h).up d)) :
    High n d := by
  let U : Finset V := {x,y}
  intro S hs
  let T := U ∪ S.map (away U)
  have hx : x ∈ T := by simp [T,U]
  have hy : y ∈ T := by simp [T,U]
  have hT : T.card < n+2 := by
    unfold T
    rw [card_union_of_disjoint (away_disjoint U S),card_map]
    have hu : U.card = 2 := card_eq_two.mpr ⟨x,y,h,rfl⟩
    omega
  have off (z : operators K (Outside U)) : read T (rename (away U) z) = 0 :=
    read_off _ _ _ (fun e => Finset.disjoint_left.mp e (show x ∈ U by simp [U]) hx)
  have offx : read (T \ {x}) (rename (away U) b) = 0 := by
    apply read_off
    intro e
    apply Finset.disjoint_left.mp e (show y ∈ U by simp [U])
    simp [hy,Ne.symm h]
  have offy : read (T \ {y}) (rename (away U) c) = 0 := by
    apply read_off
    intro e
    apply Finset.disjoint_left.mp e (show x ∈ U by simp [U])
    simp [hx,h]
  have hm : (atom {x} : operators K V) * atom {y} = atom U := by simp [atom_mul,U,h]
  have ht := hh T hT
  change read T (rename (away U) a +
      atom {x}*rename (away U) b + atom {y}*rename (away U) c +
      atom {x}*atom {y}*rename (away U) d) = 0 at ht
  rw [map_add,map_add,map_add,hm,off,read_mul,read_mul,
      ite_eq_left (singleton_subset_iff.mpr hx),ite_eq_left (singleton_subset_iff.mpr hy),
      offx,offy,zero_add,zero_add,zero_add] at ht
  exact (read_lift U S d).symm.trans ht

set_option synthInstance.maxHeartbeats 100000 in

theorem make_pivot {x y : V} (hne : x ≠ y) (a : operators K V)
    (ha : High 2 a) (hc : read {x,y} a ≠ 0) :
    Nonempty (Pivot a (Outside {x,y})) := by
  let p := plain K hne
  let d := p.rest a
  let b := p.fst a
  let c := p.snd a
  let t := p.part a
  have hd : read ∅ d ≠ 0 := by
    change read ∅ (slice {x,y} {x,y} a) ≠ 0
    rw [on_slice,map_empty,union_empty]
    exact hc
  obtain ⟨w,hw⟩ := invert_constant d hd
  have ht : High 2 t := by
    change High 2 (slice {x,y} ∅ a)
    simpa only [card_empty, Nat.sub_zero] using slice_high (empty_subset ({x,y} : Finset V)) ha
  have hb : High 1 b := by
    change High 1 (slice {x,y} {x} a)
    simpa only [card_singleton] using slice_high (by simp : ({x} : Finset V) ⊆ {x,y}) ha
  have hc' : High 1 c := by
    change High 1 (slice {x,y} {y} a)
    simpa only [card_singleton] using slice_high (by simp : ({y} : Finset V) ⊆ {x,y}) ha
  let e := b*w
  have he : High 1 e := hb.mul (High.bot w)
  have px : High 1 p.x := high_atom {x}
  have py : High 1 p.y := high_atom {y}
  have hx : High 1 (p.x*p.up d + p.up c) :=
    (px.mul (High.bot _)).plus (hc'.rename _)
  have hy : High 1 (p.y+p.up e) := py.plus (he.rename _)
  let first := (p.scale d w hw).translate c (positive_sq _ (high_one.mp hx))
  let q := (first.swap.translate e (positive_sq _ (high_one.mp hy))).swap
  let g := t+c*e
  have hg : High 2 g := ht.plus (hc'.mul he)
  have eq : a = q.x*q.y + q.up g := by
    change a = (p.x*p.up d+p.up c)*(p.y+p.up e)+p.up (t+c*e)
    have de : d*e = b := by
      unfold e
      rw [mul_left_comm,hw,mul_one]
    have hd' : p.up d*p.up e = p.up b := by rw [← map_mul,de]
    have ht' : a = p.up t+p.x*p.up b+p.y*p.up c+p.x*p.y*p.up d := p.expand a
    rw [map_add p.up t (c*e),map_mul p.up c e]
    linear_combination ht' - p.x*hd' - cancel_add (p.up c*p.up e)
  refine ⟨⟨q,g,hg,eq,?_,?_⟩⟩
  · intro n f hf
    exact hf.rename _
  · intro n f z hf
    have hu : High n (d*z) := by
      apply original_recover hne (f+c*e*z) (d*e*z) (c*z)
      change High (n+2) (p.up (f+c*e*z) + p.x*p.up (d*e*z) + p.y*p.up (c*z) +
          p.x*p.y*p.up (d*z))
      have ee : p.up (f+c*e*z) + p.x*p.up (d*e*z) + p.y*p.up (c*z) +
          p.x*p.y*p.up (d*z) = p.up f + (p.x*p.up d+p.up c)*(p.y+p.up e)*p.up z := by
        simp only [map_add,map_mul]
        ring
      rw [ee]
      exact hf
    have e' := hu.mul (High.bot w)
    rwa [mul_right_comm,hw,one_mul,Nat.add_zero] at e'

end
end PartitionCuts.Square
end

section
namespace PartitionCuts.Square

open Finset
noncomputable section

variable {K V W : Type} [Field K] [DecidableEq V] [Fintype V]
    [DecidableEq W] [Fintype W] {q r : ℕ}

structure Height (a : operators K V) (q : ℕ) : Prop where
  pos : High 2 a
  sharp : ¬High (2*q+1) (gamma a q)
  above (j : ℕ) : q < j → High (2*j+1) (gamma a j)

lemma Height.edge {a : operators K V} (h : Height a (q+1)) :
    ∃ x y : V, x ≠ y ∧ read {x,y} a ≠ 0 := by
  by_contra! hn
  have high : High 3 a := by
    intro S hS
    by_cases he : S.card < 2
    · exact h.pos _ he
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp (show S.card = 2 by omega)
    exact hn x y hxy
  exact h.sharp ((high.gamma _).mono (by omega))

variable [CharP K 2]

lemma Pivot.lower {a : operators K V} (t : Pivot a W) (h : Height a (q+1)) :
    Height t.g q := by
  have eq : gamma a = t.p.step (gamma t.g) :=
    (congrArg gamma t.value).trans (gamma_peel _ t.high)
  have above (j : ℕ) (hj : q < j) : High (2*j+1) (gamma t.g j) := by
    apply t.recover (b := gamma t.g (j+1))
    have hu := h.above (j+1) (by omega)
    rw [eq] at hu
    change High (2*(j+1)+1) (t.p.up (gamma t.g (j+1)) + t.p.push (gamma t.g j)) at hu
    exact hu.mono (by omega)
  refine ⟨t.high,?_,above⟩
  intro hc
  have pos (z : operators K V) (hz : z*z = 0) : High 1 z := by
    rw [high_one]
    have he : read ∅ z * read ∅ z = 0 := by rw [← constant_mul,hz,map_zero]
    exact (mul_eq_zero.mp he).elim id id
  have hx := pos _ t.p.xx
  have hy := pos _ t.p.yy
  apply h.sharp
  rw [eq]
  change High (2*(q+1)+1) (t.p.up (gamma t.g (q+1)) + t.p.x*t.p.y*t.p.up (gamma t.g q))
  exact (t.embed (above (q+1) (by omega))).plus
    (((hx.mul hy).mul (t.embed hc)).mono (by omega))

theorem Height.reduce {a : operators K V} (h : Height a q) :
    ∃ (D : Type) (_ : DecidableEq D) (_ : Fintype D) (g : operators K D),
      Fintype.card D + 2*q = Fintype.card V ∧ Steps (gamma g) (gamma a) q := by
  induction q generalizing V with
  | zero => exact ⟨V,inferInstance,inferInstance,a,by simp,Steps.done⟩
  | succ q ih =>
    obtain ⟨x,y,he,ha⟩ := h.edge
    obtain ⟨t⟩ := make_pivot he a h.pos ha
    obtain ⟨D,dec,fin,g,hd,hg⟩ := ih (t.lower h)
    have e := drop_two he
    refine ⟨D,dec,fin,g,by omega,?_⟩
    have eq : gamma a = t.p.step (gamma t.g) :=
      (congrArg gamma t.value).trans (gamma_peel _ t.high)
    rw [eq]
    exact Steps.more t.p hg

theorem divided_bound {I : Type} [Fintype I] {a : operators K V}
    (h : Height a q) (hq : q ≤ r+1) (hz : gamma a (r+2) = 0)
    (f g : I → operators K V)
    (hf : ∀ i, gamma a (r+1) * f i = 0) (hg : ∀ i, gamma a (r+1) * g i = 0)
    (test : ∀ i j, gamma a r * f i * g j ≠ 0 ↔ i = j) :
    Fintype.card I ≤ (2*q + if q ≤ r then 1 else 0) *
      (Fintype.card V - 2*q).choose ((Fintype.card V - 2*q)/2) := by
  obtain ⟨D,dec,fin,u,hd,chain⟩ := h.reduce
  have he : Fintype.card V - 2*q = Fintype.card D := by omega
  rw [he]
  exact short_bound chain hq hz f g hf hg test

end
end PartitionCuts.Square
end
