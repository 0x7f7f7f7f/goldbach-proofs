import Conjectures.LanglandsBridges.E8IntegralHistoryDistance.Roots
import Conjectures.LanglandsBridges.E8IntegralHistoryDistance.Origin

noncomputable section
namespace Hist.Raw
open MX8 AffO

abbrev I := Fin 240
abbrev J := Fin 8 ⊕ I
abbrev Mat (K : Type) := Matrix J J K

structure Lab where
  a : I → D
  inj : Function.Injective a
  mem : ∀ v, v ∈ Set.range a ↔ root v

variable (l : Lab) {K : Type} [Field K]

lemma Lab.root_at (i : I) : root (l.a i) := (l.mem _).mp ⟨i,rfl⟩

def Lab.index : I ≃ R :=
  Equiv.ofBijective (fun i => (⟨l.a i,l.root_at i⟩ : R))
    ⟨fun _ _ h => l.inj (congrArg Subtype.val h), by
      intro v
      obtain ⟨i,hi⟩ := (l.mem _).mpr v.2
      exact ⟨i,Subtype.ext hi⟩⟩

def Lab.flat (K : Type) [Field K] : M K ≃ₗ[K] (J → K) where
  toFun X := Sum.elim X.1 (fun i => X.2 (l.index i))
  invFun x := (fun i => x (.inl i),fun v => x (.inr (l.index.symm v)))
  left_inv X := by
    refine Prod.ext rfl ?_
    funext v
    change X.2 (l.index (l.index.symm v)) = X.2 v
    rw [Equiv.apply_symm_apply]
  right_inv x := by
    funext j
    cases j with
    | inl => rfl
    | inr i =>
      change x (.inr (l.index.symm (l.index i))) = x (.inr i)
      rw [Equiv.symm_apply_apply]
  map_add' X Y := by funext j; cases j <;> rfl
  map_smul' c X := by funext j; cases j <;> rfl

lemma Lab.flat_H (v : D) (i : Fin 8) : l.flat K (H v) (.inl i) = (v i : K) := rfl
lemma Lab.flat_H' (v : D) (i : I) : l.flat K (H v) (.inr i) = 0 := rfl
lemma Lab.flat_E (v : D) (i : Fin 8) : l.flat K (E v) (.inl i) = 0 := rfl
lemma Lab.flat_E' (v : D) (i : I) :
    l.flat K (E v) (.inr i) = if l.a i = v then 1 else 0 := rfl

def Lab.basis (K : Type) [Field K] : J → M K := Sum.elim (fun i => H (e i)) (fun i => E (l.a i))

lemma Lab.flat_basis (j : J) : l.flat K (l.basis K j) = Pi.single j 1 := by
  funext i
  cases i <;> cases j <;>
    simp only [basis,Sum.elim_inl,Sum.elim_inr,flat_H,flat_H',flat_E,flat_E',
      Pi.single_apply,Sum.inl.injEq,Sum.inr.injEq,l.inj.eq_iff]
  all_goals simp [e]

def Lab.alg (K : Type) [Field K] : EndM K ≃ₐ[K] Mat K :=
  ((l.flat K).conjAlgEquiv K).trans LinearMap.toMatrixAlgEquiv'

lemma Lab.act (A : EndM K) (X : M K) :
    (l.alg K A).mulVec (l.flat K X) = l.flat K (A X) := by
  change (LinearMap.toMatrix' ((l.flat K).conjAlgEquiv K A)).mulVec _ = _
  rw [LinearMap.toMatrix'_mulVec]
  change l.flat K (A ((l.flat K).symm (l.flat K X))) = _
  rw [LinearEquiv.symm_apply_apply]

lemma Lab.entry (A : EndM K) (i j : J) :
    l.alg K A i j = l.flat K (A (l.basis K j)) i := by
  have h := congrFun (l.act A (l.basis K j)) i
  rw [l.flat_basis,Matrix.mulVec_single_one, Matrix.col_apply] at h
  exact h

lemma Lab.basis_entry (i j : J) : l.flat K (l.basis K j) i = (1 : Mat K) i j := by
  rw [l.flat_basis,Pi.single_apply,Matrix.one_apply]

end Hist.Raw
end

noncomputable section
namespace Hist.Raw
open MX8 AffO

variable (l : Lab) {K : Type} [Field K]

def rawB (x y : D) := (∑ i, x i * y i) -
  (x 0 * (y 1 + y 2 + y 4) + x 2 * y 3 + x 4 * y 5 + x 5 * y 6 + x 6 * y 7)

def rawE (i j : Fin 8) := if i = j then (1 : ℤ) else 0
def scalar (x y : D) := rawB x y + rawB y x

lemma rawB_eq (x y : D) : rawB x y = B x y := by
  simp only [rawB,B,mul_add,add_assoc]

lemma rawE_eq (i : Fin 8) : rawE i = e i := by funext j; simp [rawE,e,eq_comm]
lemma scalar_eq (x y : D) : scalar x y = b x y := by
  rw [scalar,rawB_eq,rawB_eq,B_swap]

def Lab.mat (p : I × K) : Mat K :=
  let u := l.a p.1
  let s := p.2
  (1 : Mat K) + Matrix.of (fun i j : J =>
    match i, j with
    | Sum.inl _, Sum.inl _ => (0 : K)
    | Sum.inl q, Sum.inr v => if l.a v = -u then s * (u q : K) else 0
    | Sum.inr w, Sum.inl q =>
        if l.a w = u then s * ((rawB u (rawE q) + rawB (rawE q) u : ℤ) : K) else 0
    | Sum.inr w, Sum.inr v =>
        if l.a v = -u ∧ l.a w = u then s ^ 2 else
        if l.a w = u + l.a v then s else 0)

lemma Lab.mat_eq [CharP K 2] (p : I × K) : l.alg K (T (l.a p.1) p.2) = l.mat p := by
  apply Matrix.ext
  intro i j
  rw [l.entry,mat,Matrix.add_apply,Matrix.of_apply,←l.basis_entry]
  have hu := l.root_at p.1
  cases j with
  | inl q =>
    simp only [basis,Sum.elim_inl,T_H hu,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,CharTwo.sub_eq_add]
    cases i with
    | inl i => simp [l.flat_E]
    | inr w =>
      simp only [l.flat_E',rawB_eq,rawE_eq,B_swap,mul_ite,mul_zero,mul_one]
  | inr v =>
    have hv := l.root_at v
    simp only [basis,Sum.elim_inr,T_E hu hv]
    by_cases h : l.a v = -l.a p.1
    · rw [ite_eq_left h]
      cases i with
      | inl i =>
        simp only [map_add,map_sub,map_smul,Pi.add_apply,Pi.smul_apply,
          smul_eq_mul,CharTwo.sub_eq_add,l.flat_H,l.flat_E,ite_eq_left h,mul_zero,add_zero]
      | inr w =>
        have hn : l.a w ≠ l.a p.1 + l.a v := by
          rw [h,add_neg_cancel]
          exact root_ne_zero (l.root_at w)
        rw [h] at hn
        simp only [map_add,map_sub,map_smul,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
          smul_eq_mul,l.flat_H',l.flat_E',ite_eq_right hn,mul_zero,sub_zero,
          mul_ite,mul_one,h,true_and]
    · rw [ite_eq_right h]
      have hs : sg (l.a p.1) (l.a v) = (1 : K) := by simp [sg,CharTwo.neg_eq]
      cases i <;>
        simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,l.flat_E,
          l.flat_E',hs,h,mul_ite,mul_one,mul_zero,add_zero,false_and,ite_false]

end Hist.Raw
end

noncomputable section
namespace Hist.Raw
open MX8 AffO

variable (l : Lab) {k : Type} [Field k]

def Lab.trans (p : I × F k) : D × F k := (l.a p.1,p.2)

lemma Lab.trans_roots (w : List (I × F k)) : ∀ p ∈ w.map l.trans, root p.1 := by
  intro p hp
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
  exact l.root_at q.1

lemma Lab.trans_reg (w : List (I × F k)) :
    (∀ p ∈ w.map l.trans, root p.1 ∧ reg p.2) ↔ ∀ p ∈ w, reg p.2 := by
  constructor
  · intro h p hp
    exact (h (l.trans p) (List.mem_map_of_mem hp)).2
  · intro h p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact ⟨l.root_at q.1,h q hq⟩

lemma Lab.lift_word (w : List (D × F k)) (hw : ∀ p ∈ w, root p.1) :
    ∃ v : List (I × F k), v.map l.trans = w := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons p w ih =>
    obtain ⟨u,c⟩ := p
    obtain ⟨i,hi⟩ := (l.mem u).mpr (hw (u,c) (List.mem_cons_self ..))
    obtain ⟨v,hv⟩ := ih (fun q hq => hw _ (List.mem_cons_of_mem _ hq))
    exact ⟨(i,c)::v,by simp [hv,trans,hi]⟩

def Lab.diag (k : Type) [Field k] (d : D) : Mat (F k) :=
  Matrix.diagonal (fun j : J =>
    match j with
    | Sum.inl _ => (1 : F k)
    | Sum.inr i => t k ^ scalar d (l.a i))

lemma Lab.alg_tor (d : D) : l.alg (F k) (Tor k d) = l.diag k d := by
  apply Matrix.ext
  intro i j
  rw [l.entry,diag,Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst i
    cases j with
    | inl q =>
      simp only [basis,Sum.elim_inl,Tor_H,l.flat_H,e,ite_true,Int.cast_one]
    | inr v =>
      simp only [basis,Sum.elim_inr,Tor_E,map_smul,Pi.smul_apply,smul_eq_mul,
        l.flat_E',ite_true,mul_one,scalar_eq]
  rw [ite_eq_right hij]
  have hb : l.flat (F k) (l.basis (F k) j) i = 0 := by
    rw [l.basis_entry,Matrix.one_apply,ite_eq_right hij]
  cases j with
  | inl q =>
    change l.flat (F k) (Tor k d (H (e q))) i = 0
    rw [Tor_H]
    exact hb
  | inr v =>
    change l.flat (F k) (Tor k d (E (l.a v))) i = 0
    change l.flat (F k) (E (l.a v)) i = 0 at hb
    rw [Tor_E,map_smul,Pi.smul_apply,hb,smul_zero]

def Lab.acts (g : Mat (F k)) := ∃ w : List (I × F k), (w.map l.mat).prod = g
def Lab.origin (g : Mat (F k)) := ∃ w : List (I × F k),
    (∀ p ∈ w, reg p.2) ∧ (w.map l.mat).prod = g

def Lab.bound (n : ℕ) (g : Mat (F k)) :=
  ∃ (u v : Mat (F k)) (d : D), l.origin u ∧ l.origin v ∧
    (∀ i, 0 ≤ scalar d (rawE i)) ∧
    (∀ i, d i ≤ (n : ℤ) * θ i) ∧
    g = u * l.diag k d * v

variable [CharP k 2]

lemma Lab.alg_word (w : List (I × F k)) :
    l.alg (F k) (word (w.map l.trans)) = (w.map l.mat).prod := by
  rw [word,map_list_prod,List.map_map,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro p _
  let _ : CharP (F k) 2 := charP_of_injective_algebraMap (algebraMap k (F k)).injective 2
  exact l.mat_eq p

lemma Lab.acts_iff (A : EndM (F k)) : l.acts (l.alg (F k) A) ↔ Acts A := by
  constructor
  · rintro ⟨w,h⟩
    exact ⟨_,l.trans_roots w,(l.alg (F k)).injective ((l.alg_word w).trans h)⟩
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨v,rfl⟩ := l.lift_word w hw
    exact ⟨v,(l.alg_word v).symm⟩

lemma Lab.origin_iff (A : EndM (F k)) : l.origin (l.alg (F k) A) ↔ Origin A := by
  constructor
  · rintro ⟨w,hw,h⟩
    exact ⟨_,(l.trans_reg w).mpr hw,(l.alg (F k)).injective ((l.alg_word w).trans h)⟩
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨v,rfl⟩ := l.lift_word w (fun p hp => (hw p hp).1)
    exact ⟨v,(l.trans_reg v).mp hw,(l.alg_word v).symm⟩

lemma Lab.bound_iff (n : ℕ) (A : EndM (F k)) :
    l.bound n (l.alg (F k) A) ↔ Bound n A := by
  unfold bound Bound
  rw [(l.alg (F k)).surjective.exists₂]
  simp only [origin_iff,scalar_eq,rawE_eq,
    ← l.alg_tor,← map_mul,(l.alg (F k)).injective.eq_iff,Dom]

end Hist.Raw
end

noncomputable section
namespace Hist.Raw
open MX8 AffO

variable (l : Lab) {k : Type} [Field k]

def oddSeries (x : F k) := ∀ i : ℤ, x.coeff i ≠ 0 → 0 < i ∧ Odd i

def seedValue (r s z : F k) (d : D) :=
  if ht d = -1 then 1 else
  if d = ![2,1,1,0,1,0,0,0] then r else
  if d = ![2,1,1,0,2,2,1,0] then s else
  if d = ![4,2,3,2,3,2,1,0] then z else 0

def seed (r s z : F k) : M (F k) := (0,fun v => seedValue r s z v.1)

lemma oddSeries.zero {x : F k} (h : oddSeries x) {i : ℤ} (hi : i ≤ 0) : x.coeff i = 0 := by
  by_contra hn
  exact hi.not_gt (h i hn).1

lemma seed_initial (r s z : F k) (hr : oddSeries r) (hs : oddSeries s) (hz : oddSeries z) :
    Initial (seed r s z) := by
  refine ⟨rfl,?_,?_⟩
  · intro v i hi
    change (seedValue r s z v.1).coeff i = 0
    unfold seedValue
    split_ifs <;> simp [HahnSeries.coeff_one,hi.ne,hr.zero hi.le,hs.zero hi.le,hz.zero hi.le]
  · intro v
    change (seedValue r s z v.1).coeff 0 = _
    unfold seedValue
    split_ifs <;> simp [hr.zero le_rfl,hs.zero le_rfl,hz.zero le_rfl]

def Lab.start (r s z : F k) (j : J) : F k :=
  match j with
  | Sum.inl _ => 0
  | Sum.inr i => seedValue r s z (l.a i)

lemma Lab.flat_seed (r s z : F k) : l.flat (F k) (seed r s z) = l.start r s z := by
  funext j
  cases j <;> rfl

lemma Lab.flat_good (x : M (F k)) : (∀ i, reg (l.flat (F k) x i)) ↔ Good x := by
  constructor
  · intro h
    refine ⟨fun i => h (.inl i),?_⟩
    intro v
    obtain ⟨i,rfl⟩ := l.index.surjective v
    exact h (.inr i)
  · rintro ⟨h,h'⟩ (i|v)
    · exact h i
    · exact h' (l.index v)

def Lab.integral (A : J → F k) (g : Mat (F k)) :=
  l.acts g ∧ ∃ f : J → F k, (∀ i, reg (f i)) ∧ g.mulVec f = A

def route {Y : Type} [Mul Y] (orig intg : Y → Prop) (bd : ℕ → Y → Prop)
    (n : ℕ) (A : Y) :=
  ∃ X : ℕ → Y, orig (X 0) ∧ X n = A ∧ (∀ i, i ≤ n → intg (X i)) ∧
    ∀ i, i < n → ∃ h, bd 1 h ∧ X (i+1) = X i * h

variable [CharP k 2]

lemma Lab.integral_iff (a : M (F k)) (A : EndM (F k)) :
    l.integral (l.flat (F k) a) (l.alg (F k) A) ↔ Integral a A := by
  unfold integral Integral
  rw [l.acts_iff,(l.flat (F k)).surjective.exists]
  simp only [l.flat_good,l.act,(l.flat (F k)).injective.eq_iff]

lemma Lab.route_iff (a : M (F k)) (A : EndM (F k)) (n : ℕ) :
    route l.origin (l.integral (l.flat (F k) a)) l.bound n (l.alg (F k) A) ↔
    route Origin (Integral a) Bound n A := by
  have h : Function.Surjective (fun X : ℕ → EndM (F k) => l.alg (F k) ∘ X) := by
    intro X
    refine ⟨(l.alg (F k)).symm ∘ X,?_⟩
    funext i
    exact (l.alg (F k)).apply_symm_apply _
  unfold route
  rw [h.exists]
  simp only [Function.comp_apply,l.origin_iff,l.integral_iff,(l.alg (F k)).surjective.exists,
    l.bound_iff,←map_mul,(l.alg (F k)).injective.eq_iff]

def historyStatement (k : Type) [Field k] :=
  ∀ (a : M (F k)), Initial a → ∀ (g : EndM (F k)) (n : ℕ), Integral a g →
    (Bound n g ↔ route Origin (Integral a) Bound n g)

lemma Lab.solve (history : historyStatement k) (r s z : F k)
    (hr : oddSeries r) (hs : oddSeries s) (hz : oddSeries z) (g : Mat (F k)) (n : ℕ)
    (hg : l.integral (l.start r s z) g) :
    l.bound n g ↔ route l.origin (l.integral (l.start r s z)) l.bound n g := by
  obtain ⟨A,rfl⟩ := (l.alg (F k)).surjective g
  rw [← l.flat_seed] at hg ⊢
  rw [l.integral_iff] at hg
  rw [l.route_iff,l.bound_iff]
  exact history _ (seed_initial r s z hr hs hz) A n hg

end Hist.Raw
end
