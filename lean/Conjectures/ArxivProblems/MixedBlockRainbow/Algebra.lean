import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Tactic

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

section
namespace PartitionCuts.Square

open Finset
noncomputable section

variable {K V : Type} [Field K] [DecidableEq V] [Fintype V]

def Separate {E : Type} (z : E → K) : Prop :=
  ∀ n : ℕ, ∀ F : Finset (Finset E), F.Nonempty →
    (∀ s ∈ F, s.card = n) → (∑ s ∈ F, ∏ e ∈ s, z e) ≠ 0

abbrev Scalars (E : Type) := FractionRing (MvPolynomial E (ZMod 2))

def label {E : Type} (e : E) : Scalars E :=
  algebraMap (MvPolynomial E (ZMod 2)) (Scalars E) (MvPolynomial.X e)

theorem markers (E : Type) : Separate (label : E → Scalars E) := by
  classical
  intro n F hF hn h
  obtain ⟨s,hs⟩ := hF
  let Y (e : E) := (MvPolynomial.X e : MvPolynomial E (ZMod 2))
  have eq : (∑ t ∈ F, ∏ e ∈ t, Y e) = 0 := by
    apply IsFractionRing.injective (MvPolynomial E (ZMod 2)) (Scalars E)
    rw [map_sum,map_zero]
    simp only [map_prod]
    exact h
  let f (e : E) : ZMod 2 := if e ∈ s then 1 else 0
  have he := congrArg (MvPolynomial.eval f) eq
  simp only [map_sum,map_prod,map_zero,Y,MvPolynomial.eval_X] at he
  rw [sum_eq_single_of_mem s hs] at he
  · have prod : ∏ e ∈ s, f e = 1 := prod_eq_one fun i hi => by simp [f,hi]
    exact one_ne_zero (prod.symm.trans he)
  · intro t ht hne
    have hsub : ¬t ⊆ s := fun hts =>
      hne (eq_of_subset_of_card_le hts (by rw [hn s hs,hn t ht]))
    obtain ⟨e,he,he'⟩ := not_subset.mp hsub
    exact prod_eq_zero he (by simp [f,he'])

variable {H : Finset (Finset V)} {z : Finset V → K}

def menu (z : Finset V → K) (H : Finset (Finset V)) :=
  ∑ E ∈ H, z E • (atom E : operators K V)

def Large (H : Finset (Finset V)) : Prop := ∀ E ∈ H, 2 ≤ E.card

omit [Fintype V] in
lemma menu_high (h : Large H) (z : Finset V → K) : High 2 (menu z H) := by
  intro S hs
  unfold menu
  rw [map_sum]
  apply sum_eq_zero
  intro E he
  have ne : S ≠ E := fun e => (not_lt.mpr (h E he)) (e ▸ hs)
  simp [read_atom,ne]

lemma menu_series (h : Large H) (z : Finset V → K) :
    series (menu z H) = ∏ E ∈ H, factor (z E • (atom E : operators K V)) := by
  unfold menu
  rw [series_sum]
  exact prod_congr rfl fun E he => series_atom
    (by have := h E he; intro e; simp [e] at this) _

lemma series_coeff {J : Type} (s : Finset J) (w : J → operators K V) (n : ℕ) :
    (∏ i ∈ s, factor (w i)).coeff n =
      ∑ t ∈ s.powersetCard n, ∏ i ∈ t, w i := by
  classical
  let G (t : Finset J) := ∏ i ∈ t, Polynomial.X * Polynomial.C (w i)
  have eq (u : Finset (Finset J)) : (∑ t ∈ u, G t).coeff n = ∑ t ∈ u, (G t).coeff n := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert t u ht ih =>
      rw [sum_insert ht,sum_insert ht,Polynomial.coeff_add,ih]
  unfold factor
  rw [prod_one_add,eq,powersetCard_eq_filter,sum_filter]
  apply sum_congr rfl
  intro t _
  unfold G
  rw [prod_mul_distrib,prod_const,← map_prod,mul_comm,Polynomial.coeff_C_mul_X_pow]
  simp only [eq_comm]

lemma menu_coeff (h : Large H) (z : Finset V → K) (n : ℕ) :
    gamma (menu z H) n =
      ∑ s ∈ H.powersetCard n, (∏ E ∈ s, z E) • (∏ E ∈ s, atom E : operators K V) := by
  unfold gamma
  rw [menu_series h,series_coeff]
  exact sum_congr rfl fun s _ => prod_smul _ _ _

def Packing (s : Finset (Finset V)) : Prop := (↑s : Set (Finset V)).PairwiseDisjoint id

def Support (s : Finset (Finset V)) := s.biUnion id

omit [Fintype V] in
lemma insert_packing {s : Finset (Finset V)} {E : Finset V} (he : E ∉ s) :
    Packing (insert E s) ↔ Packing s ∧ Disjoint E (Support s) := by
  unfold Packing Support
  rw [coe_insert,Set.pairwiseDisjoint_insert,disjoint_biUnion_right]
  simp only [SetLike.mem_coe,id_eq]
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨h,fun j hj => h' j hj (by rintro rfl; contradiction)⟩
  · rintro ⟨h,h'⟩
    exact ⟨h,fun j hj _ => h' j hj⟩

open Classical in
lemma atom_packing (s : Finset (Finset V)) :
    (∏ E ∈ s, atom E : operators K V) =
      if Packing s then atom (Support s) else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Packing,Support,atom_unit]
  | @insert E s h ih =>
    rw [prod_insert h,ih]
    have e : Support (insert E s) = E ∪ Support s := by simp [Support]
    by_cases hp : Packing s
    · rw [ite_eq_left hp,atom_mul]
      simp only [insert_packing h,hp,true_and,e]
    · simp [hp,insert_packing h]

def Can (H : Finset (Finset V)) (n : ℕ) (A : Finset V) : Prop :=
  ∃ s ⊆ H, s.card = n ∧ Packing s ∧ Disjoint (Support s) A

lemma read_menu (h : Large H) (hz : Separate z) (n : ℕ) (A U : Finset V) :
    read U (gamma (menu z H) n * atom A) ≠ 0 ↔
      ∃ s ⊆ H, s.card = n ∧ Packing s ∧ Disjoint (Support s) A ∧ U = Support s ∪ A := by
  classical
  let good (s : Finset (Finset V)) :=
    Packing s ∧ Disjoint (Support s) A ∧ U = Support s ∪ A
  let F := (H.powersetCard n).filter good
  have eq : read U (gamma (menu z H) n * atom A) = ∑ s ∈ F, ∏ e ∈ s, z e := by
    unfold F
    rw [menu_coeff h z n,sum_mul,map_sum,sum_filter]
    apply sum_congr rfl
    intro s _
    rw [smul_mul_assoc,atom_packing]
    by_cases hp : Packing s
    · rw [ite_eq_left hp,atom_mul]
      by_cases hd : Disjoint (Support s) A
      · simp [hp,hd,read_atom]
      · simp [hp,hd]
    · simp [hp]
  rw [eq]
  constructor
  · intro hn
    obtain ⟨s,hs⟩ := nonempty_iff_ne_empty.mpr (show F ≠ ∅ by
      intro he
      exact hn (by rw [he,sum_empty]))
    obtain ⟨hs,hg⟩ := mem_filter.mp hs
    exact ⟨s,(mem_powersetCard.mp hs).1,(mem_powersetCard.mp hs).2,hg⟩
  · rintro ⟨s,hs,hn,hg⟩
    exact hz n F ⟨s,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hs,hn⟩,hg⟩⟩
      (fun _ hu => (mem_powersetCard.mp (mem_filter.mp hu).1).2)

lemma gamma_block (h : Large H) (hz : Separate z) (n : ℕ) (A : Finset V) :
    gamma (menu z H) n * atom A ≠ 0 ↔ Can H n A := by
  constructor
  · intro hv
    by_contra hn
    apply hv
    apply read_ext
    intro U
    rw [map_zero]
    by_contra hU
    obtain ⟨s,hs,hn',hp,hd,_⟩ := (read_menu h hz n A U).mp hU
    exact hn ⟨s,hs,hn',hp,hd⟩
  · rintro ⟨s,hs,hn,hp,hd⟩ he
    have hU := (read_menu h hz n A (Support s ∪ A)).mpr ⟨s,hs,hn,hp,hd,rfl⟩
    exact hU (by rw [he,map_zero])

lemma gamma_cross (h : Large H) (hz : Separate z) (n : ℕ) (A B : Finset V) :
    gamma (menu z H) n * atom A * atom B ≠ 0 ↔ Disjoint A B ∧ Can H n (A ∪ B) := by
  rw [mul_assoc,atom_mul]
  by_cases hd : Disjoint A B <;> simp [hd,gamma_block h hz]

def pairs (H : Finset (Finset V)) := H.filter (fun E => E.card = 2)

omit [Fintype V] in
lemma pair_subset (h : Large H) {s : Finset (Finset V)} (hs : s ⊆ H) (hp : Packing s) :
    (Support s).card ≤ 2*s.card ↔ s ⊆ pairs H := by
  unfold Support
  rw [card_biUnion hp]
  change (∑ E ∈ s, E.card) ≤ _ ↔ _
  constructor
  · intro hle E he
    refine mem_filter.mpr ⟨hs he,?_⟩
    have low := h E (hs he)
    by_contra hn
    have lt := sum_lt_sum (s := s) (f := fun _ => 2) (g := fun T => T.card)
      (fun i hi => h i (hs hi)) ⟨E,he,by omega⟩
    rw [sum_const,nsmul_eq_mul,mul_comm] at lt
    exact lt.not_ge hle
  · intro sub
    rw [sum_congr rfl (g := fun _ => 2) fun _ he => (mem_filter.mp (sub he)).2,
      sum_const,nsmul_eq_mul,mul_comm]
    simp

lemma gamma_two (h : Large H) (hz : Separate z) (n : ℕ) :
    ¬High (2*n+1) (gamma (menu z H) n) ↔ Can (pairs H) n ∅ := by
  have eq (U : Finset V) : read U (gamma (menu z H) n) ≠ 0 ↔
      ∃ s ⊆ H, s.card = n ∧ Packing s ∧ U = Support s := by
    simpa [atom_unit] using read_menu h hz n ∅ U
  constructor
  · intro hn
    unfold High at hn
    push Not at hn
    obtain ⟨U,hu,hv⟩ := hn
    obtain ⟨s,hs,hn,hp,rfl⟩ := (eq U).mp hv
    exact ⟨s,(pair_subset h hs hp).mp (by omega),hn,hp,by simp⟩
  · rintro ⟨s,hs,hn,hp,_⟩ he
    have sub : s ⊆ H := hs.trans (filter_subset _ _)
    have hc := (pair_subset h sub hp).mpr hs
    exact (eq _).mpr ⟨s,sub,hn,hp,rfl⟩ (he _ (by omega))

theorem menu_height (h : Large H) (hz : Separate z) {q : ℕ}
    (hq : IsGreatest {n | Can (pairs H) n ∅} q) : Height (menu z H) q := by
  refine ⟨menu_high h z,(gamma_two h hz q).mpr hq.1,?_⟩
  intro j hj
  by_contra hn
  exact hj.not_ge (hq.2 ((gamma_two h hz j).mp hn))

theorem matching_bound {I : Type} [Fintype I] {q r : ℕ} (h : Large H)
    (hq : IsGreatest {n | Can (pairs H) n ∅} q) (hz : ¬Can H (r+2) ∅)
    (A B : I → Finset V) (ha : ∀ i, ¬Can H (r+1) (A i))
    (hb : ∀ i, ¬Can H (r+1) (B i))
    (test : ∀ i j, Disjoint (A i) (B j) ∧ Can H r (A i ∪ B j) ↔ i = j) :
    Fintype.card I ≤ (2*q + if q ≤ r then 1 else 0) *
      (Fintype.card V - 2*q).choose ((Fintype.card V - 2*q)/2) := by
  classical
  have le : q ≤ r+1 := by
    by_contra hn
    obtain ⟨s,hs,he,hp,_⟩ := hq.1
    obtain ⟨t,ht,hc⟩ := exists_subset_card_eq (show r+2 ≤ s.card by omega)
    exact hz ⟨t,ht.trans (hs.trans (filter_subset _ _)),hc,
      fun ⦃_⦄ hi ⦃_⦄ hj hne => hp (ht hi) (ht hj) hne,by simp⟩
  have sep := markers (Finset V)
  have van : gamma (menu label H) (r+2) = 0 := by
    have z := not_ne_iff.mp (mt (gamma_block h sep (r+2) ∅).mp hz)
    simpa [atom_unit] using z
  exact divided_bound (menu_height h sep hq) le van (fun i => atom (A i)) (fun i => atom (B i))
    (fun i => not_ne_iff.mp (mt (gamma_block h sep _ _).mp (ha i)))
    (fun i => not_ne_iff.mp (mt (gamma_block h sep _ _).mp (hb i)))
    (fun i j => (gamma_cross h sep _ _ _).trans (test i j))

theorem two_sides {I : Type} [Fintype I] {q r : ℕ} (h : Large H)
    (hq : IsGreatest {n | Can (pairs H) n ∅} q) (hz : ¬Can H (r+2) ∅)
    (A : I → Bool → Finset V)
    (hne : ∀ i b, (A i b).Nonempty)
    (ha : ∀ i b, ¬Can H (r+1) (A i b))
    (good : ∀ i, Disjoint (A i false) (A i true) ∧ Can H r (A i false ∪ A i true))
    (bad : ∀ i j, i ≠ j → ∀ b c, Disjoint (A i b) (A j c) → ¬Can H r (A i b ∪ A j c)) :
    2 * Fintype.card I ≤ (2*q + if q ≤ r then 1 else 0) *
      (Fintype.card V - 2*q).choose ((Fintype.card V - 2*q)/2) := by
  have t := matching_bound h hq hz (fun p : I × Bool => A p.1 p.2)
    (fun p => A p.1 (!p.2)) (fun p => ha p.1 p.2) (fun p => ha p.1 (!p.2))
  rw [Fintype.card_prod,Fintype.card_bool,mul_comm (Fintype.card I)] at t
  apply t
  rintro ⟨i,b⟩ ⟨j,c⟩
  change Disjoint (A i b) (A j (!c)) ∧ Can H r (A i b ∪ A j (!c)) ↔ (i,b) = (j,c)
  constructor
  · rintro ⟨hd,hc⟩
    have e : i = j := by_contra fun he => bad i j he b (!c) hd hc
    subst j
    have he : b ≠ !c := by
      intro hbc
      rw [← hbc] at hd
      obtain ⟨v,hv⟩ := hne i b
      exact disjoint_left.mp hd hv hv
    cases b <;> cases c <;> simp_all only [Bool.not_false,Bool.not_true]
  · rintro e
    obtain rfl : i = j := (Prod.mk.inj e).1
    obtain rfl : b = c := (Prod.mk.inj e).2
    cases b
    · exact good i
    · exact ⟨(good i).1.symm,by rw [union_comm]; exact (good i).2⟩

end
end PartitionCuts.Square
end

section
namespace PartitionCuts.Square

open Finset
noncomputable section

variable {A B D : Type} [CommRing A] [CommRing B] [CommRing D]

structure Trace (A D : Type) [CommRing A] [CommRing D] where
  up : D →+* A
  out : A →+ D
  linear (w : D) (a : A) : out (up w * a) = w * out a
  faithful (a : A) : (∀ b, out (a*b) = 0) → a = 0

def Trace.comp (p : Trace A B) (t : Trace B D) : Trace A D where
  up := p.up.comp t.up
  out := t.out.comp p.out
  linear w a := by simp only [RingHom.comp_apply,AddMonoidHom.comp_apply,p.linear,t.linear]
  faithful a h := by
    apply p.faithful
    intro b
    apply t.faithful
    intro c
    rw [mul_comm,← p.linear,mul_comm (p.up c),mul_assoc]
    exact h _

def Trace.base (A : Type) [CommRing A] : Trace A A where
  up := RingHom.id _
  out := AddMonoidHom.id _
  linear _ _ := rfl
  faithful a h := by simpa using h 1

namespace Peel

variable (p : Peel A B)

def form (a b c d : B) := p.up a + p.x*p.up b + p.y*p.up c + p.x*p.y*p.up d

lemma rebuild (z : A) : p.form (p.part z) (p.fst z) (p.snd z) (p.rest z) = z :=
  (p.expand z).symm

lemma times_x (a b c d : B) :
    p.form a b c d * p.x = p.form 0 a 0 c := by
  simp only [form,map_zero,mul_zero,zero_add,add_zero]
  linear_combination (p.up b+p.y*p.up d)*p.xx

lemma times_y (a b c d : B) :
    p.form a b c d * p.y = p.form 0 0 a b := by
  simp only [form,map_zero,mul_zero,zero_add,add_zero]
  linear_combination (p.up c+p.x*p.up d)*p.yy

lemma times_xy (a b c d : B) :
    p.form a b c d * p.x * p.y = p.push a := by
  rw [p.times_x,p.times_y]
  change p.form 0 0 0 a = p.x*p.y*p.up a
  simp [form]

lemma unique {a b c d : B} (h : p.form a b c d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have ha : a = 0 := p.push_inj (by rw [← p.times_xy a b c d,h]; simp)
  subst a
  have hn := p.cancel_top (a := 0) (b := b)
  have hb : b = 0 := hn (by
    have he := p.times_y 0 b c d
    rw [h,zero_mul] at he
    change p.up 0 + p.x*p.y*p.up b = 0
    simpa [form] using he.symm) |>.2
  have hc : c = 0 := (p.cancel_top (a := 0) (b := c) (by
    have he := p.times_x 0 b c d
    rw [h,zero_mul] at he
    change p.up 0 + p.x*p.y*p.up c = 0
    simpa [form] using he.symm)).2
  subst b
  subst c
  exact ⟨rfl,rfl,rfl,p.push_inj (by
    change p.x*p.y*p.up d = p.push 0
    simpa [form] using h)⟩

lemma unform (a b c d : B) : p.rest (p.form a b c d) = d := by
  let z := p.form a b c d
  have h : p.form (p.part z-a) (p.fst z-b) (p.snd z-c) (p.rest z-d) = 0 := by
    have he := p.rebuild z
    change p.form _ _ _ _ = p.form a b c d at he
    simp only [form,map_sub] at *
    linear_combination he
  exact sub_eq_zero.mp (p.unique h).2.2.2

def top : A →+ B where
  toFun := p.rest
  map_zero' := by simpa [form] using p.unform 0 0 0 0
  map_add' a b := by
    have e : a+b = p.form (p.part a+p.part b) (p.fst a+p.fst b)
        (p.snd a+p.snd b) (p.rest a+p.rest b) := by
      simp only [form,map_add]
      linear_combination p.expand a + p.expand b
    rw [e,p.unform]

def trace : Trace A B where
  up := p.up
  out := p.top
  linear w a := by
    have e : p.up w*a = p.form (w*p.part a) (w*p.fst a) (w*p.snd a) (w*p.rest a) := by
      simp only [form,map_mul]
      linear_combination p.up w * p.expand a
    change p.rest (p.up w*a) = w * p.rest a
    rw [e,p.unform]
  faithful a h := by
    change ∀ b, p.rest (a*b) = 0 at h
    have ha := h (p.x*p.y)
    have hb := h p.y
    have hc := h p.x
    have hd := h 1
    rw [mul_one] at hd
    rw [← p.rebuild a,← mul_assoc,p.times_x,p.times_y,p.unform] at ha
    rw [← p.rebuild a,p.times_y,p.unform] at hb
    rw [← p.rebuild a,p.times_x,p.unform] at hc
    rw [p.expand a,ha,hb,hc,hd]
    simp

end Peel

end
end PartitionCuts.Square
end
