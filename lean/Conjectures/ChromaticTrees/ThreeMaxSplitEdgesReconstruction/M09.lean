import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M08
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

noncomputable section

-- === StanleyM3.HFT.DirectionIndex ===
section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Branch
open Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {s t u v a b z : E} {j d r : ℕ} {A B : K[X]}

variable {f : E[X]} {T : ℕ → E}

structure Index (w : Valuation E Γ) (f : E[X]) (s z : E) (T : ℕ → E) : Prop where
  degree : 0 < f.natDegree
  prim : IsPrimitiveRoot z f.natDegree
  large : 1 < w s
  root : ∀ i, f.IsRoot (T i)
  near : ∀ i, w (z^i*s-T i) < w s

theorem Index.unit (h : Index w f s z T) : w z = 1 := power_unit h.degree h.prim.pow_eq_one w

theorem Index.size (h : Index w f s z T) (i : ℕ) : w (T i) = w s := by
  have hi := h.near i
  rw [w.map_sub_swap] at hi
  have he : w (z^i*s) = w s := by rw [map_mul,map_pow,h.unit,one_pow,one_mul]
  exact (near_value (hi.trans_eq he.symm)).trans he

theorem Index.same {K : Type} [Field K] [Algebra K E] (h : Index w f s z T)
    (hw : Place.Base K w) {i k : ℕ} (ht : w (z^i*s-T k) < w s) : z^i = z^k := by
  have he := h.near k
  rw [w.map_sub_swap] at he
  have hh := near_chain ht he
  have ha : IsAlgebraic K z := .of_pow h.degree (by rw [h.prim.pow_eq_one]; exact isAlgebraic_one)
  by_contra hn
  rw [← sub_mul,map_mul,unit_alg hw ((ha.pow _).sub (ha.pow _)) (sub_ne_zero.mpr hn),
    one_mul] at hh
  exact lt_irrefl _ hh

theorem Index.inject (h : Index w f s z T) (hw : Place.Base K w) :
    Function.Injective (fun i : Fin f.natDegree => T i.val) := by
  intro i k he
  change T i.val = T k.val at he
  exact Fin.ext (h.prim.pow_inj i.isLt k.isLt (h.same hw (he ▸ h.near i.val)))

theorem Index.covers (h : Index w f s z T) (hw : Place.Base K w) (ht : f.IsRoot t) :
    ∃ i : Fin f.natDegree, T i.val = t := by
  classical
  have hn := ne_zero_of_natDegree_gt h.degree
  let φ : Fin f.natDegree → f.roots.toFinset :=
    fun i => ⟨T i.val,Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (h.root _))⟩
  have hi : Function.Injective φ := fun _ _ e => h.inject hw (congrArg Subtype.val e)
  have hs := (hi.bijective_of_nat_card_le (by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,Nat.card_fin]
    exact f.roots.toFinset_card_le.trans f.card_roots')).2
  obtain ⟨i,he⟩ := hs ⟨t,Multiset.mem_toFinset.mpr ((mem_roots hn).mpr ht)⟩
  exact ⟨i,congrArg Subtype.val he⟩

theorem Index.unique (h : Index w f s z T) (hw : Place.Base K w) (ht : f.IsRoot t)
    {i : ℕ} (hi : i < f.natDegree) (he : w (z^i*s-t) < w s) : t = T i := by
  obtain ⟨k,rfl⟩ := h.covers hw ht
  rw [h.prim.pow_inj hi k.isLt (h.same hw he)]

theorem indexing [IsAlgClosed E] [CharZero E] (hw : Place.Base K w) (h : Shape A B j d)
    (hs : 1 < w s) (hu : w u < w s ^ j) (hf : (curve A B u v).IsRoot s) :
    ∃ z T, Index w (curve A B u v) s z T := by
  have hp := Nat.add_pos_left h.hj d
  let : NeZero (j+d) := ⟨hp.ne'⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E (j+d)
  have hh (i : ℕ) := direction hw h hs hu hf (z := z^i)
    (by rw [← pow_mul,Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow])
  choose T hT he using hh
  exact ⟨z,T,by rw [(h.monic u v).2]; exact hp,by rw [(h.monic u v).2]; exact hz,hs,hT,he⟩
end StanleyM3.HFT.Branch
end

-- === StanleyM3.HFT.ReflectRoot ===
section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Branch
open Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {s t u v a b z : E} {j d r : ℕ} {A B : K[X]}

theorem poly_mem (P : K[X]) (s : E) : aeval s P ∈ K⟮s⟯ :=
  (mem_adjoin_simple_iff _ _).mpr ⟨P,1,by rw [map_one,div_one]⟩

theorem curve_lift (hs : (curve A B u v).IsRoot s) (hu : u ∈ K⟮s⟯) :
    ∃ G : K⟮s⟯[X], G.map (algebraMap K⟮s⟯ E) = curve A B u v := by
  have hv : v ∈ K⟮s⟯ := by
    rw [root_equation hs]
    exact neg_mem (add_mem (poly_mem _ _) (mul_mem hu (poly_mem _ _)))
  refine ⟨A.map (algebraMap K K⟮s⟯) +
    C (⟨u,hu⟩ : K⟮s⟯) * B.map (algebraMap K K⟮s⟯) + C (⟨v,hv⟩ : K⟮s⟯),?_⟩
  simp only [curve,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_map,← IsScalarTower.algebraMap_eq,IntermediateField.algebraMap_apply]

variable [CharZero K] [IsAlgClosed E]

/-- Reflect a root while preserving its entire polynomial parameter. The
minimal polynomial is taken over K(s), so both u and v remain fixed. -/
theorem reflect_root (hc : Cyclotomic K) (hw : Place.Base K w)
    (h : Shape A B j d) (hs : (curve A B u v).IsRoot s) (ht : (curve A B u v).IsRoot t)
    (hl : 1 < w s) (hu : u ∈ K⟮s⟯)
    (hb : ∀ y, (curve A B u v).IsRoot y → w y ≤ w s)
    (hr : 0 < r) (hz : z^r = 1) (he : w (z*s-t) < w s)
    {P : K[X]} (hp : aeval t P = u) :
    ∃ y, (curve A B u v).IsRoot y ∧ aeval y P = u ∧ w (z⁻¹*s-y) < w s := by
  obtain ⟨F,hf⟩ := curve_lift hs hu
  let H := K⟮s⟯
  have ht' : aeval t F = 0 := by rw [aeval_def,← eval_map,hf]; exact ht
  have htr : IsAlgebraic H t :=
    ⟨F,fun hz => (h.monic u v).1.ne_zero (by rw [← hf,hz,Polynomial.map_zero]),ht'⟩
  let g := minpoly H t
  let G := g.map (algebraMap H E)
  have hm : G.Monic := (minpoly.monic htr.isIntegral).map _
  have htG : G.IsRoot t := by rw [IsRoot.def,show G = g.map (algebraMap H E) from rfl,eval_map,← aeval_def]; exact minpoly.aeval H t
  have lift (y : E) (hy : G.IsRoot y) : (curve A B u v).IsRoot y ∧ aeval y P = u := by
    have hy' : aeval y g = 0 := by rw [aeval_def,← eval_map]; exact hy
    constructor
    · rw [← hf,IsRoot.def,eval_map,← aeval_def]
      exact aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd H t ht') hy'
    · have he' : aeval t (P.map (algebraMap K H) - C (⟨u,hu⟩ : H)) = 0 := by
        rw [map_sub,aeval_map_algebraMap,aeval_C,hp,IntermediateField.algebraMap_apply,sub_self]
      have hy'' := aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd H t he') hy'
      rwa [map_sub,aeval_map_algebraMap,aeval_C,IntermediateField.algebraMap_apply,sub_eq_zero] at hy''
  have h₁ := near_eval hm htG he (fun y hy => w.map_sub_le
    (by rw [map_mul,power_unit hr hz,one_mul]) (hb y (lift y hy).1))
  unfold G at h₁
  rw [eval_map,← aeval_def,invert_value hc hw hl hr hz,aeval_def,← eval_map] at h₁
  obtain ⟨y,hy,hy'⟩ := near_root hm h₁
  exact ⟨y,(lift y hy).1,(lift y hy).2,hy'⟩

theorem step_two (hc : Cyclotomic K) (hw : Place.Base K w) (h : Shape A B j d)
    {T : ℕ → E} (hi : Index w (curve A B u v) s z T) (hu : w u < w s^j)
    (i : ℕ) (hm : u ∈ K⟮T (i+1)⟯)
    {P : K[X]} (he : aeval (T (i+2)) P = u) :
    aeval (T i) P = u := by
  have next (k : ℕ) : w (z * T k - T (k+1)) < w s := by
    have e := near_scale hi.unit (hi.near k)
    rw [← mul_assoc,← pow_succ',w.map_sub_swap] at e
    exact near_chain e (hi.near _)
  have hs := hi.size (i+1)
  obtain ⟨y,hy,hey,hz⟩ := reflect_root hc hw h (hi.root (i+1)) (hi.root (i+2))
    (hi.large.trans_eq hs.symm) hm
    (fun t ht => root_size_le hw h (hi.large.trans_eq hs.symm) (by rw [hs]; exact hu) (hi.root _) ht) hi.degree hi.prim.pow_eq_one
    ((next (i+1)).trans_eq hs.symm) he
  have hn := near_scale (z := z⁻¹) (by rw [map_inv₀,hi.unit,inv_one]) (hi.near (i+1))
  rw [pow_succ',mul_assoc,inv_mul_cancel_left₀ (hi.prim.ne_zero hi.degree.ne')] at hn
  rw [hs] at hz
  have h₀ := near_chain hn hz
  obtain ⟨k,hk⟩ := hi.covers hw hy
  rw [← hk] at h₀
  have hk' := hi.same hw h₀
  have hki : T i = y := by
    obtain ⟨l,hl⟩ := hi.covers hw (hi.root i)
    have hl' := hi.near i
    rw [← hl] at hl'
    have hel := hi.same hw hl'
    have hkl := hi.prim.pow_inj k.isLt l.isLt (hk'.symm.trans hel)
    rw [← hl,← hk,hkl]
  rwa [hki]

end StanleyM3.HFT.Branch
end

-- === StanleyM3.HFT.Parity ===
section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Branch
open Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {s t u v a b z : E} {j d r : ℕ} {A B : K[X]}

theorem degree_half [CharZero K] (hc : Cyclotomic K) (hr : 0 < r)
    (hz : IsPrimitiveRoot z r) {c e : K} (he : e ≠ 0)
    (hl : algebraMap K E e * z^j = algebraMap K E c) (hj : 0 < j) (hj' : j < r) :
    r = 2*j ∧ e = -c := by
  have hne := (map_ne_zero_iff _ (algebraMap K E).injective).mpr he
  have hp : z^j = algebraMap K E (c/e) := by
    rw [map_div₀,eq_div_iff hne,mul_comm,hl]
  have hd := pure_power hc hr hz hp
  have hm := (Nat.eq_of_dvd_of_lt_two_mul (by omega) hd (by omega)).symm
  have hh : (z^j)^2 = 1 := by rw [← pow_mul,Nat.mul_comm,← hm,hz.pow_eq_one]
  have hn : z^j ≠ 1 := fun h => hj'.not_ge (Nat.le_of_dvd hj (hz.dvd_of_pow_eq_one _ h))
  have heq := (sq_eq_one_iff.mp hh).resolve_left hn
  rw [heq,mul_neg_one] at hl
  exact ⟨hm,(algebraMap K E).injective (by rw [map_neg,← hl,neg_neg])⟩

variable {T : ℕ → E}
def Parameter (K : Type) [Field K] [Algebra K E] (u : E) (j : ℕ) (t : E) :=
  Transcendental K t ∧ ∃ P : K[X], 0 < P.natDegree ∧ P.natDegree < j ∧ aeval t P = u

theorem parity [CharZero K] [IsAlgClosed E] (hc : Cyclotomic K) (hw : Place.Base K w)
    (h : Shape A B j d) (base : (curve A B u v).IsRoot s) (hi : Index w (curve A B u v) s z T) (hu : w u < w s^j)
    (all : ∀ t, (curve A B u v).IsRoot t → Parameter K u j t) :
    ∃ P Q : K[X], 0 < P.natDegree ∧ P.natDegree < j ∧ j+d = 2*P.natDegree ∧
      Q.natDegree = P.natDegree ∧ Q.leadingCoeff = -P.leadingCoeff ∧
      ∀ i, aeval (T i) P = u ∨ aeval (T i) Q = u := by
  have ht := fun i => (all _ (hi.root i)).1
  choose R h₁ h₂ h₃ using (fun i => (all _ (hi.root i)).2)
  have he (i : ℕ) : R (i+2) = R i := by
    apply transcendental_iff_injective.mp (ht i)
    rw [h₃ i]
    apply step_two hc hw h hi hu i _ (h₃ (i+2))
    rw [← h₃ (i+1)]
    exact poly_mem _ _
  have hsame : ∀ i, R i = R 0 ∨ R i = R 1 := by
    intro i
    induction i using Nat.twoStepInduction with
    | zero => exact .inl rfl
    | one => exact .inr rfl
    | more i ih _ => rwa [he]
  have h₀ : T 0 = s := by
    exact (hi.unique hw base hi.degree (by rw [pow_zero,one_mul,sub_self,map_zero]; exact zero_lt_one.trans hi.large)).symm
  have e := hi.near 1
  rw [pow_one] at e
  obtain ⟨hdeg,hc'⟩ := leading_match hw hi.large hi.prim.pow_eq_one hi.degree e
    (h₁ 0) (h₁ 1) (by rw [h₃ 1,← h₀,h₃ 0])
  have hd := (h.monic u v).2
  have hlt := h₂ 0
  have hp := h.hd
  obtain ⟨hr,hs⟩ := degree_half hc hi.degree hi.prim
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (h₁ 1))) hc' (h₁ 0) (by omega)
  refine ⟨R 0,R 1,h₁ 0,h₂ 0,hd.symm.trans hr,hdeg,hs,?_⟩
  intro i
  rcases hsame i with hx|hx
  · exact Or.inl (hx ▸ h₃ i)
  exact Or.inr (hx ▸ h₃ i)
end StanleyM3.HFT.Branch
end

-- === StanleyM3.HFT.TwoFactors ===
section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Branch
open Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {s t u v a b z : E} {j d r : ℕ} {A B : K[X]}

def edge (P : K[X]) (u : E) := P.map (algebraMap K E) - C u

structure Two (f : E[X]) (u : E) (n : ℕ) (c : K) (P Q : K[X]) : Prop where
  nz : c ≠ 0
  pos : 0 < n
  dp : P.natDegree = n
  dq : Q.natDegree = n
  lp : P.leadingCoeff = c
  lq : Q.leadingCoeff = -c
  eq : f = C (algebraMap K E (-(c^2)⁻¹)) * (edge P u * edge Q u)

theorem edge_info (P : K[X]) (u : E) (hp : 0 < P.natDegree) :
    (edge P u).natDegree = P.natDegree ∧
    (edge P u).leadingCoeff = algebraMap K E P.leadingCoeff ∧ edge P u ≠ 0 := by
  have hd : (edge P u).natDegree = P.natDegree := by rw [edge,natDegree_sub_C,natDegree_map]
  refine ⟨hd,?_,ne_zero_of_natDegree_gt (hd.symm ▸ hp)⟩
  rw [edge,leadingCoeff_sub_of_degree_lt (degree_lt_degree (by rw [natDegree_C,natDegree_map]; exact hp)),
    leadingCoeff_map_of_injective (algebraMap K E).injective]

theorem assemble (hw : Place.Base K w) {f : E[X]} (hm : f.Monic)
    {T : ℕ → E} (hi : Index w f s z T) {P Q : K[X]}
    (hp : 0 < P.natDegree) (hd : f.natDegree = 2*P.natDegree)
    (hq : Q.natDegree = P.natDegree) (hl : Q.leadingCoeff = -P.leadingCoeff)
    (he : ∀ i, aeval (T i) P = u ∨ aeval (T i) Q = u) :
    Two f u P.natDegree P.leadingCoeff P Q := by
  have hn := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp)
  refine ⟨hn,hp,rfl,hq,rfl,hl,?_⟩
  let g := C (algebraMap K E (-(P.leadingCoeff^2)⁻¹)) * (edge P u * edge Q u)
  have hne := (map_ne_zero_iff _ (algebraMap K E).injective).mpr hn
  obtain ⟨dp,lp,pn⟩ := edge_info P u hp
  obtain ⟨dq,lq,qn⟩ := edge_info Q u (hq.symm ▸ hp)
  have hg : g.Monic := by
    unfold g
    rw [Monic.def,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_mul,
      lp,lq,hl,map_neg,map_neg,map_inv₀,map_pow]
    field_simp
  have dg : g.natDegree = f.natDegree := by
    have hn' : algebraMap K E (-(P.leadingCoeff^2)⁻¹) ≠ 0 := by
      rw [map_neg,map_inv₀,map_pow]; exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hne))
    unfold g
    rw [natDegree_C_mul hn',natDegree_mul pn qn,dp,dq,hq,hd,two_mul]
  change f = g
  apply sub_eq_zero.mp
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ (hi.inject hw)
  · intro i
    rw [eval_sub,IsRoot.def.mp (hi.root i.val),eval_zero]
    unfold g edge
    simp only [eval_mul,eval_sub,eval_map,← aeval_def,eval_C]
    rcases he i.val with e|e <;> rw [e] <;> simp
  rw [Fintype.card_fin,natDegree_zero,max_eq_left (Nat.zero_le _)]
  exact High.den_bound hm hg rfl dg hi.degree

theorem two_factors [CharZero E] [CharZero K] [IsAlgClosed E]
    (hc : Cyclotomic K) (h : Shape A B j d)
    (all : ∀ t, (curve A B u v).IsRoot t → Parameter K u j t) :
    ∃ (n : ℕ) (c : K) (P Q : K[X]), j+d = 2*n ∧ n < j ∧ Two (curve A B u v) u n c P Q := by
  obtain ⟨hm,hd⟩ := h.monic u v
  have hp : (curve A B u v).degree ≠ 0 := by
    rw [degree_eq_natDegree hm.ne_zero,hd]
    exact_mod_cast (Nat.add_pos_left h.hj d).ne'
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_root _ hp
  obtain ⟨ht,R,hr,hj,e⟩ := all s hs
  obtain ⟨W,hw,hl⟩ := infinity ht
  have hu : W.valuation u < W.valuation s ^ j := by
    rw [← e,hw.large hl (ne_zero_of_natDegree_gt hr)]
    exact pow_lt_pow_right₀ hl hj
  obtain ⟨z,T,hi⟩ := indexing hw h hl hu hs
  obtain ⟨P,Q,h₁,h₂,h₃,h₄,h₅,h₆⟩ := parity hc hw h hs hi hu all
  exact ⟨_,_,P,Q,h₃,h₂,assemble hw hm hi h₁ (hd.trans h₃) h₄ h₅ h₆⟩
end StanleyM3.HFT.Branch
end

-- === StanleyM3.HFT.Quadratic ===
section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Branch
open Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {s t u v a b z : E} {j d r : ℕ} {A B : K[X]}

variable {c e β γ : K} {P Q : K[X]} {n : ℕ}

def Quad (u v : E) (c β γ : K) : Prop :=
  v = algebraMap K E (-(c^2)⁻¹) * u^2 + algebraMap K E β * u + algebraMap K E γ

theorem Two.quadratic (h : Two (curve A B u v) u n c P Q) :
    ∃ β γ : K, Quad u v c β γ := by
  refine ⟨(c^2)⁻¹ * (P.eval 0 + Q.eval 0) - B.eval 0,
    -(c^2)⁻¹ * (P.eval 0 * Q.eval 0) - A.eval 0,?_⟩
  have he := congrArg (Polynomial.eval 0) h.eq
  simp only [curve,edge,eval_add,eval_sub,eval_mul,eval_C,← coeff_zero_eq_eval_zero,
    coeff_map] at he
  unfold Quad
  simp only [map_sub,map_add,map_mul,map_neg,← coeff_zero_eq_eval_zero] at *
  linear_combination he

theorem coefficients (hu : Transcendental K u) {a b c a' b' c' : K}
    (h : algebraMap K E a * u^2 + algebraMap K E b * u + algebraMap K E c =
      algebraMap K E a' * u^2 + algebraMap K E b' * u + algebraMap K E c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have he : C a * X^2 + C b * X + C c = C a' * X^2 + C b' * X + C c' := by
    apply transcendental_iff_injective.mp hu
    simp only [map_add,map_mul,map_pow,aeval_C,aeval_X,h]
  have hh := fun i => congrArg (fun f : K[X] => f.coeff i) he
  refine ⟨?_,?_,?_⟩
  · simpa [coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] using hh 2
  · simpa [coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] using hh 1
  · simpa [coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] using hh 0

theorem Quad.unique (hu : Transcendental K u) {β' γ' : K}
    (h : Quad u v c β γ) (h' : Quad u v e β' γ') :
    (e = c ∨ e = -c) ∧ β = β' ∧ γ = γ' := by
  obtain ⟨he,hb,hg⟩ := coefficients hu (Eq.trans (Eq.symm h) h')
  exact ⟨sq_eq_sq_iff_eq_or_eq_neg.mp (inv_injective (neg_injective he)).symm,hb,hg⟩

theorem Two.flip {f : E[X]} (h : Two f u n c P Q) : Two f u n (-c) Q P where
  nz := neg_ne_zero.mpr h.nz
  pos := h.pos
  dp := h.dq
  dq := h.dp
  lp := h.lq
  lq := by rw [h.lp,neg_neg]
  eq := by rw [neg_sq,mul_comm (edge Q u),← h.eq]

theorem oriented (hu : Transcendental K u) (hq : Quad u v c β γ)
    (h : Two (curve A B u v) u n e P Q) :
    ∃ P Q : K[X], Two (curve A B u v) u n c P Q := by
  obtain ⟨_,_,hq'⟩ := h.quadratic
  rcases (hq.unique hu hq').1 with h'|h'
  · subst e
    exact ⟨P,Q,h⟩
  · subst e
    exact ⟨Q,P,by simpa only [neg_neg] using h.flip⟩
end StanleyM3.HFT.Branch
end

-- === StanleyM3.HFT.Reflection ===
section
open Polynomial
namespace StanleyM3.HFT.High
open RTree Polynomial Unused Place
variable {r j n : ℕ} {x y z v w v' : RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E}
variable {s t' : Multiset RTree} {t : E}

open Branch

def Reflected (π : R →+* E) (r j : ℕ) (s t : Multiset RTree) : Prop :=
  ∃ (n : ℕ) (c β γ : lower π (j-1)), r = 2*n ∧ n < j ∧ c ≠ 0 ∧
    ∀ x ∈ s+t, x.order = r ∧ Quad (π (p j)) (π (translated r j x)) c β γ ∧
      ∃ P Q : (lower π (j-1))[X], Two (x.D.map π) (π (p j)) n c P Q

variable [IsAlgClosed E]

theorem tree_factors (d : Data π r j s t') (hb : r < 2*j)
    (hn : ∀ y ∈ s+t', y.order = r → NonAffine π r j y)
    (hx : x ∈ s+t') (ho : x.order = r) :
    ∃ (n : ℕ) (c β γ : lower π (j-1)) (P Q : (lower π (j-1))[X]),
      r = 2*n ∧ n < j ∧ Quad (π (p j)) (π (translated r j x)) c β γ ∧
      Two (x.D.map π) (π (p j)) n c P Q := by
  obtain ⟨z,v,h⟩ := child_exists d hb hx ho (hn x hx ho)
  have e := tree_curve π (short_of_max d.toSizes hx ho le_rfl) h ho hb
  obtain ⟨n,c,P,Q,hr,hj,ht⟩ := two_factors
    (lower_cyclotomic d.ind (Nat.lt_of_le_of_lt (Nat.sub_le j 1) d.lt))
    (tree_shape π h ho) (u := π (p j)) (v := π (translated r j x))
    (fun _ he => root_parameters d hb hn hx ho (e ▸ he))
  obtain ⟨β,γ,hq⟩ := ht.quadratic
  rw [e] at ht
  exact ⟨n,c,β,γ,P,Q,by rwa [Nat.add_sub_of_le d.lt.le] at hr,hj,hq,ht⟩

theorem reflect_family (d : Data π r j s t') (hb : r < 2*j)
    (hn : ∀ y ∈ s+t', y.order = r → NonAffine π r j y)
    (occ : ∃ x ∈ s+t', x.order = r) : Reflected π r j s t' := by
  obtain ⟨x,hx,ho⟩ := occ
  obtain ⟨n,c,β,γ,P,Q,hr,hj,hq,ht⟩ := tree_factors d hb hn hx ho
  refine ⟨n,c,β,γ,hr,hj,ht.nz,?_⟩
  intro y hy
  have he := no_small d hb hn hy
  obtain ⟨m,e,b,g,P',Q',hr',_,hq',ht'⟩ := tree_factors d hb hn hy he
  rw [translated_same ho he (common d x hx ho y hy he)] at hq' ⊢
  rw [show m = n by omega] at ht'
  refine ⟨he,hq,?_⟩
  rcases (hq.unique (independent_variable d.ind d.pos d.lt) hq').1 with he'|he'
  · subst e
    exact ⟨P',Q',ht'⟩
  · subst e
    exact ⟨Q',P',by simpa only [neg_neg] using ht'.flip⟩

end StanleyM3.HFT.High

namespace StanleyM3.HFT
open High Unused
/-- The two directions, with a single choice of the leading coefficient
and the quadratic relation for all maximal trees on both sides. -/
theorem reflection {f : R} {r j : ℕ} {s t : Multiset RTree}
    (hf : Factor f r) (b : Bags f r s t) (hs : Sizes r j s t)
    (hb : r < 2*j) (ha : Attained r j s t) :
    let _ := hf.base_domain
    let _ := Unused.char_zero hf
    let π := (algebraMap (Kf f r) (AlgebraicClosure (Kf f r))).comp (toK f r)
    Reflected π r j s t := by
  let _ := hf.base_domain
  let _ := Unused.char_zero hf
  let φ := algebraMap (Kf f r) (AlgebraicClosure (Kf f r))
  have d := from_bags hf b hs φ φ.injective
  exact reflect_family d hb (fun _ => forbid d hb (fun y hy =>
    (map_ne_zero_iff φ φ.injective).mpr (b.nonzero y hy)) ha) b.occurs
end StanleyM3.HFT
end

-- === StanleyM3.HFT.Completion ===
section
open Polynomial
namespace StanleyM3.HFT.Eliminate
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {j r d n i : ℕ} {u v c β γ : E} {A B P Q : E[X]}

/-- Completion with an explicit cutoff. -/
def L (r : ℕ) (p : ℕ → E) (F : E[X]) :=
  (∑ i ∈ Finset.Ico 1 (r+1), p i * F.coeff i) - F.coeff 0

variable {p' : ℕ → E}
theorem L_add (F G : E[X]) : L r p' (F+G) = L r p' F + L r p' G := by
  simp only [L,coeff_add,mul_add,Finset.sum_add_distrib]; ring
theorem L_sub (F G : E[X]) : L r p' (F-G) = L r p' F - L r p' G := by
  simp only [L,coeff_sub,mul_sub,Finset.sum_sub_distrib]; ring
theorem L_mul (c : E) (F : E[X]) : L r p' (C c*F) = c * L r p' F := by
  simp only [L,coeff_C_mul,mul_sub,Finset.mul_sum,mul_left_comm c]
theorem L_C (c : E) : L r p' (C c) = -c := by
  unfold L
  rw [Finset.sum_eq_zero,coeff_C_zero,zero_sub]
  intro i hi
  have := Finset.mem_Ico.mp hi
  rw [coeff_C,ite_eq_right (by omega),mul_zero]
theorem L_one : L r p' (1 : E[X]) = -1 := by simpa using (L_C (p' := p') (r := r) 1)
theorem L_tree (π : R →+* E) {x : RTree} (hx : x.order ≤ r) :
    L r (π ∘ p) (x.D.map π) = 0 := by
  unfold L
  rw [coeff_map,D_eq,coeff_add,core_zero,coeff_C_zero,zero_add,completion_sum x hx,map_sum π,sub_eq_zero]
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_Ico.mp hi
  rw [coeff_map,coeff_add,coeff_C,ite_eq_right (by omega),add_zero,map_mul]
  rfl

theorem L_cut (hp : P.natDegree ≤ r) : L r p' P = L P.natDegree p' P := by
  induction r,hp using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    rw [← ih,L,L,Finset.sum_Ico_succ_top (by omega),
      coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < m+1),mul_zero,add_zero]

variable [CharZero E] {π : R →+* E}

theorem lower_mono (π : R →+* E) (hi : n ≤ i) : lower π n ≤ lower π i :=
  IntermediateField.adjoin.mono _ _ _ (Set.image_mono (Set.Icc_subset_Icc_right hi))

theorem lower_p (π : R →+* E) (hi : 1 ≤ i) (hn : i ≤ n) : π (p i) ∈ lower π n :=
  IntermediateField.subset_adjoin _ _ ⟨i,⟨hi,hn⟩,rfl⟩

theorem L_degree (hi : Independent π r) (hp : P.natDegree < r)
    (hc : ∀ i, P.coeff i ∈ lower π n) (h : L r (π ∘ p) P = 0) : P.natDegree ≤ n := by
  by_contra! hn
  let k := P.natDegree
  have hk : 1 ≤ k := by unfold k; omega
  have ht := independent_variable hi hk hp
  let H := lower π (k-1)
  have hl (i : ℕ) : P.coeff i ∈ H := lower_mono π (by unfold k; omega : n ≤ k-1) (hc i)
  have hs : (∑ i ∈ Finset.Ico 1 k, (π ∘ p) i * P.coeff i) ∈ H := by
    apply sum_mem
    intro i hi
    have e := Finset.mem_Ico.mp hi
    exact mul_mem (lower_p π e.1 (by omega : i ≤ k-1)) (hl _)
  have hz : P.coeff k ≠ 0 :=
    leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hk)
  rw [L_cut hp.le,L,Finset.sum_Ico_succ_top hk,sub_eq_zero] at h
  have hem : π (p k) ∈ H := by
    have e : π (p k) = (P.coeff 0 - ∑ i ∈ Finset.Ico 1 k, (π ∘ p) i * P.coeff i) / P.coeff k := by
      rw [eq_div_iff hz,eq_sub_iff_add_eq',← h]; rfl
    rw [e]
    exact div_mem (sub_mem (hl _) hs) (hl _)
  exact ht (isAlgebraic_algebraMap (A := E) (⟨_,hem⟩ : H))
end StanleyM3.HFT.Eliminate
end

-- === StanleyM3.HFT.LowSquare ===
section
open Polynomial
namespace StanleyM3.HFT.Eliminate
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {j r d n i : ℕ} {u v c β γ : E} {A B P Q : E[X]}

def Over (H : IntermediateField K E) (P : E[X]) : Prop := ∀ i, P.coeff i ∈ H

variable {H : IntermediateField K E}
theorem Over.add (hp : Over H P) (hq : Over H Q) : Over H (P+Q) := by
  intro i
  rw [coeff_add]
  exact add_mem (hp _) (hq _)
theorem Over.sub (hp : Over H P) (hq : Over H Q) : Over H (P-Q) := by
  intro i
  rw [coeff_sub]
  exact sub_mem (hp _) (hq _)
theorem Over.mul (hp : Over H P) (hq : Over H Q) : Over H (P*Q) := by
  intro i
  rw [coeff_mul]
  exact sum_mem fun _ _ => mul_mem (hp _) (hq _)
theorem Over.const (hc : c ∈ H) : Over H (C c) := by
  intro i
  rw [coeff_C]
  split
  · exact hc
  exact zero_mem _
theorem Over.one (H : IntermediateField K E) : Over H 1 := by
  simpa using Over.const (one_mem H)

theorem square_step [CharZero E] (hd : P.natDegree = n) (hi : i < n)
    (hs : (P^2).coeff (i+n) ∈ H) (hh : ∀ k, i < k → P.coeff k ∈ H) :
    P.coeff i ∈ H := by
  have hm : (i,n) ∈ Finset.antidiagonal (i+n) := Finset.mem_antidiagonal.mpr rfl
  have hm' : (n,i) ∈ (Finset.antidiagonal (i+n)).erase (i,n) :=
    Finset.mem_erase.mpr ⟨by simp [hi.ne'],Finset.mem_antidiagonal.mpr (Nat.add_comm n i)⟩
  let S := ((Finset.antidiagonal (i+n)).erase (i,n)).erase (n,i)
  let b := ∑ a ∈ S, P.coeff a.1 * P.coeff a.2
  have hb : b ∈ H := by
    apply sum_mem
    rintro ⟨k,l⟩ ha
    simp only [S,Finset.mem_erase,Finset.mem_antidiagonal,ne_eq,Prod.mk.injEq] at ha
    by_cases hk : n < k
    · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hk),zero_mul]; exact zero_mem _
    by_cases hl : n < l
    · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hl),mul_zero]; exact zero_mem _
    exact mul_mem (hh k (by omega)) (hh l (by omega))
  have hn : P.coeff n ≠ 0 := by
    rw [← hd,← leadingCoeff]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0 < P.natDegree))
  have e : P.coeff i = ((P^2).coeff (i+n) - b) / (2 * P.coeff n) := by
    rw [sq,coeff_mul,← Finset.add_sum_erase _ _ hm,← Finset.add_sum_erase _ _ hm']
    change _ = (P.coeff i * P.coeff n + (P.coeff n * P.coeff i + b) - b) / _
    field_simp
    ring
  rw [e]
  exact div_mem (sub_mem hs hb) (mul_mem (by simpa only [one_add_one_eq_two] using add_mem (one_mem H) (one_mem H)) (hh _ hi))

/-- Descend the square root using only the coefficients at and above n. -/
theorem square_low [CharZero E] (hd : P.natDegree = n) (hc : P.leadingCoeff ∈ H)
    (hs : ∀ k, n ≤ k → (P^2).coeff k ∈ H) : Over H P := by
  have line (i : ℕ) (hi : i ≤ n) : ∀ k, i ≤ k → P.coeff k ∈ H := by
    induction hi using Nat.decreasingInduction with
    | self =>
      intro k hk
      rcases hk.eq_or_lt with e|e
      · rw [← e,← hd,← leadingCoeff]; exact hc
      rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt e)]; exact zero_mem _
    | of_succ i hi ih =>
      intro k hk
      rcases hk.eq_or_lt with e|e
      · rw [← e]
        exact square_step hd hi (hs _ (by omega)) ih
      exact ih k e
  exact fun k => line 0 (by omega) k (by omega)
end StanleyM3.HFT.Eliminate
end

-- === StanleyM3.HFT.FactorIdentities ===
section
open Polynomial
namespace StanleyM3.HFT.Eliminate
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {j r d n i : ℕ} {u v c β γ : E} {A B P Q : E[X]}

theorem scalar_compare (hu : Transcendental K u)
    {c a b x y β γ : K} (hc : c ≠ 0) (hq : Quad u v c β γ)
    (he : algebraMap K E a + u * algebraMap K E b + v =
      algebraMap K E (-(c^2)⁻¹) * ((algebraMap K E x-u)*(algebraMap K E y-u))) :
    x+y = c^2 * (b+β) ∧ x*y = -(c^2) * (a+γ) := by
  have h := coefficients hu (a := -(c^2)⁻¹) (a' := -(c^2)⁻¹) (b := b+β)
    (b' := (c^2)⁻¹ * (x+y)) (c := a+γ) (c' := -(c^2)⁻¹*(x*y)) (by
      unfold Quad at hq
      simp only [map_mul,map_neg,map_inv₀,map_add] at *
      linear_combination he - hq)
  rw [h.2.1,h.2.2]
  constructor <;> field_simp

theorem compare_factors [CharZero K] (hu : Transcendental K u)
    {c β γ : K} {P Q A B : K[X]} (hq : Quad u v c β γ)
    (ht : Two (curve A B u v) u n c P Q) :
    P+Q = C (c^2) * (B+C β) ∧ P*Q = -C (c^2) * (A+C γ) := by
  have h (a : K) := congrArg (Polynomial.eval (algebraMap K E a)) ht.eq
  have hh (a : K) := scalar_compare hu ht.nz hq (a := A.eval a) (b := B.eval a)
    (x := P.eval a) (y := Q.eval a) (by
      simpa only [curve,edge,eval_add,eval_mul,eval_sub,eval_C,eval_map_apply] using h a)
  constructor
  · apply Polynomial.funext
    intro a
    simpa only [eval_add,eval_mul,eval_C] using (hh a).1
  · apply Polynomial.funext
    intro a
    simpa only [eval_add,eval_mul,eval_neg,eval_C] using (hh a).2

structure Form (n : ℕ) (c β γ : E) (A B P Q : E[X]) : Prop where
  nz : c ≠ 0
  pos : 0 < n
  dp : P.natDegree = n
  dq : Q.natDegree = n
  lp : P.leadingCoeff = c
  lq : Q.leadingCoeff = -c
  sum : P+Q = C (c^2) * (B+C β)
  prod : P*Q = -C (c^2) * (A+C γ)

theorem form_map [CharZero K] (hu : Transcendental K u)
    {c β γ : K} {P Q A B : K[X]} (hq : Quad u v c β γ)
    (ht : Two (curve A B u v) u n c P Q) :
    let φ := algebraMap K E
    Form n (φ c) (φ β) (φ γ) (A.map φ) (B.map φ) (P.map φ) (Q.map φ) := by
  intro φ
  obtain ⟨ha,hb⟩ := compare_factors hu hq ht
  refine ⟨(map_ne_zero_iff _ φ.injective).mpr ht.nz,ht.pos,by rw [natDegree_map,ht.dp],
    by rw [natDegree_map,ht.dq],by rw [leadingCoeff_map_of_injective φ.injective,ht.lp],
    by rw [leadingCoeff_map_of_injective φ.injective,ht.lq,map_neg],?_,?_⟩
  · rw [← Polynomial.map_add,ha,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,Polynomial.map_C,map_pow]
  · rw [← Polynomial.map_mul,hb,Polynomial.map_mul,Polynomial.map_neg,Polynomial.map_add,
      Polynomial.map_C,Polynomial.map_C,map_pow]

theorem Form.flip (h : Form n c β γ A B P Q) : Form n (-c) β γ A B Q P :=
  ⟨neg_ne_zero.mpr h.nz,h.pos,h.dq,h.dp,h.lq,by rw [neg_neg,h.lp],
    by rw [add_comm,neg_sq,h.sum],by rw [mul_comm,neg_sq,h.prod]⟩

theorem Form.gap {A' B' Q' : E[X]} (h : Form n c β γ A B P Q)
    (g : Form n c β γ A' B' P Q') :
    Q-Q' = C (c^2)*(B-B') ∧ A-A' = -(P*(B-B')) := by
  have hd : Q-Q' = C (c^2)*(B-B') := by linear_combination h.sum - g.sum
  refine ⟨hd,?_⟩
  apply mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero 2 h.nz) : C (c^2) ≠ 0)
  linear_combination h.prod - g.prod - P*hd
end StanleyM3.HFT.Eliminate
end

-- === StanleyM3.HFT.Centered ===
section
open Polynomial
namespace StanleyM3.HFT.Eliminate
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {j r d n i : ℕ} {u v c β γ : E} {A B P Q : E[X]}

variable {H : IntermediateField K E}

theorem Form.square (h : Form n c β γ A B P Q) :
    (P-Q)^2 = (C (c^2)*B)^2 + C (4*c^2) * A +
      C (2*c^4*β)*B + C (c^4*β^2+4*c^2*γ) := by
  rw [show (P-Q)^2 = (P+Q)^2-4*(P*Q) by ring,h.sum,h.prod]
  simp only [map_pow,map_add,map_mul,map_ofNat]
  ring

variable [CharZero E]

theorem Form.over_diff (h : Form n c β γ A B P Q)
    (hc : c ∈ H) (ha : ∀ k, n ≤ k → A.coeff k ∈ H)
    (hb : Over H B) (hd : B.natDegree < n) : Over H (P-Q) := by
  have hp := h.pos
  have he : (P-Q).coeff n = 2*c := by
    rw [coeff_sub,show P.coeff n = c by rw [← h.dp,← leadingCoeff,h.lp],
      show Q.coeff n = -c by rw [← h.dq,← leadingCoeff,h.lq]]
    ring
  have hdeg : (P-Q).natDegree = n := natDegree_eq_of_le_of_coeff_ne_zero
    ((natDegree_sub_le P Q).trans (by rw [h.dp,h.dq,max_self]))
    (by rw [he]; exact mul_ne_zero (by norm_num) h.nz)
  have h₂ : (2 : E) ∈ H := by simp
  apply square_low hdeg
  · rw [leadingCoeff,hdeg,he]
    exact mul_mem h₂ hc
  intro k hk
  rw [h.square,coeff_add,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,
    coeff_eq_zero_of_natDegree_lt (hd.trans_le hk),mul_zero,add_zero,coeff_C,
    ite_eq_right (by omega),add_zero]
  have hB := (Over.const (pow_mem hc 2)).mul hb
  have h₄ : (4 : E) ∈ H := by simpa only [show (2:E)+2 = 4 by norm_num] using add_mem h₂ h₂
  rw [sq]
  exact add_mem (hB.mul hB _) (mul_mem (mul_mem h₄ (pow_mem hc 2)) (ha _ hk))

def shift (c β : E) := c^2*β/2

theorem Form.centered (h : Form n c β γ A B P Q)
    (hc : c ∈ H) (ha : ∀ k, n ≤ k → A.coeff k ∈ H)
    (hb : Over H B) (hd : B.natDegree < n) : Over H (P-C (shift c β)) := by
  have hh := h.over_diff hc ha hb hd
  have he : P-C (shift c β) = C (2:E)⁻¹ * ((P-Q)+C (c^2)*B) := by
    have e : C (2:E) * (P-C (shift c β)) = (P-Q)+C (c^2)*B := by
      have hs : C (2:E) * C (shift c β) = C (c^2)*C β := by
        rw [← map_mul,← map_mul,shift]
        congr 1; ring
      rw [mul_sub,hs,map_ofNat]
      linear_combination h.sum
    rw [← e,← mul_assoc,← map_mul,inv_mul_cancel₀ (by norm_num),map_one,one_mul]
  rw [he]
  have h₂ : (2 : E) ∈ H := by simp
  exact (Over.const (inv_mem h₂)).mul (hh.add ((Over.const (pow_mem hc 2)).mul hb))
end StanleyM3.HFT.Eliminate
end

-- === StanleyM3.HFT.SignedEdge ===
section
open Polynomial
namespace StanleyM3.HFT.Eliminate
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {j r d n i : ℕ} {u v c β γ : E} {A B P Q : E[X]}

variable [CharZero E] {π : R →+* E}
variable {M N F G : E[X]} {θ η α : E}

def normGap (M : E[X]) (θ : E) := C θ⁻¹ * M

/-- P is the parameter with the common translation subtracted, M is
the difference of the upper trees, θ is the constant correction. -/
structure Side (π : R →+* E) (r j n : ℕ) (α : E) (P M : E[X]) (θ : E) : Prop where
  dp : P.natDegree = n
  pos : 0 < n
  dm : 0 < M.natDegree
  cap : n+M.natDegree ≤ j
  lt : j < r
  lo : Over (lower π n) P
  lm : Over (lower π n) M
  lc : θ ∈ lower π n
  comp : L r (π ∘ p) M = 0
  edge : L r (π ∘ p) ((P-C α)*(M+C θ)) = 0

theorem Side.nonzero (h : Side π r j n α P M θ) (hi : Independent π r) : θ ≠ 0 := by
  intro e
  have he := h.edge
  rw [e,map_zero,add_zero,sub_mul,L_sub,L_mul,h.comp,mul_zero,sub_zero] at he
  have hd : (P*M).natDegree = n+M.natDegree := by
    rw [natDegree_mul (ne_zero_of_natDegree_gt (h.dp.symm ▸ h.pos))
      (ne_zero_of_natDegree_gt h.dm),h.dp]
  have ht := L_degree hi (hd.trans_lt (h.cap.trans_lt h.lt)) (h.lo.mul h.lm) he
  have := h.dm
  omega

structure Normal (π : R →+* E) (r j n : ℕ) (α : E) (P F : E[X]) : Prop where
  dp : P.natDegree = n
  pos : 0 < n
  cap : n+F.natDegree ≤ j
  lt : j < r
  lo : Over (lower π n) P
  lf : Over (lower π n) F
  comp : L r (π ∘ p) F = 0
  edge : L r (π ∘ p) ((P-C α)*(1+F)) = 0

theorem Side.normalize (h : Side π r j n α P M θ) (hi : Independent π r) :
    Normal π r j n α P (normGap M θ) := by
  have hn := h.nonzero hi
  refine ⟨h.dp,h.pos,by rw [normGap,natDegree_C_mul (inv_ne_zero hn)]; exact h.cap,h.lt,
    h.lo,(Over.const (inv_mem h.lc)).mul h.lm,by rw [normGap,L_mul,h.comp,mul_zero],?_⟩
  have e : 1+normGap M θ = C θ⁻¹ * (M+C θ) := by
    rw [normGap,mul_add,← map_mul,inv_mul_cancel₀ hn,map_one,add_comm]
  rw [e,mul_left_comm,L_mul,h.edge,mul_zero]

theorem Normal.value (h : Normal π r j n α P F) :
    L r (π ∘ p) (P*(1+F)) = -α := by
  have e := h.edge
  rw [sub_mul,L_sub,L_mul,L_add (1 : E[X]) F,L_one,h.comp] at e
  linear_combination e

theorem Normal.product (h : Normal π r j n α P F) : (P*(1+F)).natDegree ≤ j := by
  apply natDegree_mul_le.trans
  rw [h.dp]
  exact (Nat.add_le_add_left ((natDegree_add_le 1 F).trans
    (by rw [natDegree_one,max_eq_right (Nat.zero_le _)])) _).trans h.cap

theorem opposite (hi : Independent π r) (h : Normal π r j n α P F)
    (g : Normal π r j n α Q G) (hs : (P+Q).natDegree + j ≤ n+n) : G = -F := by
  let D := P*(1+F)-Q*(1+G)
  have hd : D.natDegree ≤ n := by
    have hl := (natDegree_sub_le _ _).trans (max_le h.product g.product)
    exact L_degree hi (hl.trans_lt h.lt)
      ((h.lo.mul ((Over.one _).add h.lf)).sub (g.lo.mul ((Over.one _).add g.lf)))
      (by rw [L_sub,h.value,g.value,sub_self])
  have ht : (P*(F+G)).natDegree ≤ n := by
    rw [show P*(F+G) = D-(P-Q)+(P+Q)*G by unfold D; ring]
    apply (natDegree_add_le _ _).trans
    refine max_le ((natDegree_sub_le _ _).trans (max_le hd ?_)) ?_
    · exact (natDegree_sub_le _ _).trans (max_le h.dp.le g.dp.le)
    · apply natDegree_mul_le.trans
      have := g.cap
      omega
  suffices F+G = 0 from eq_neg_of_add_eq_zero_right this
  by_contra hz
  rw [natDegree_mul (ne_zero_of_natDegree_gt (h.dp.symm ▸ h.pos)) hz,h.dp] at ht
  have he := eq_C_of_natDegree_eq_zero (by omega : (F+G).natDegree = 0)
  have hl : L r (π ∘ p) (F+G) = 0 := by rw [L_add,h.comp,g.comp,add_zero]
  rw [he,L_C,neg_eq_zero] at hl
  exact hz (he.trans (by rw [hl,map_zero]))

theorem square_completion {Q' : E[X]} (hi : Independent π r)
    (h : Side π r j n α P M θ)
    (g : Normal π r j n α Q F) (g' : Normal π r j n α Q' G)
    (hs : (P+Q).natDegree+j ≤ n+n) (hs' : (P+Q').natDegree+j ≤ n+n)
    (hc : c ≠ 0) (he : Q-Q' = C c * (M+C θ)) :
    L r (π ∘ p) (M^2) = -(θ^2) := by
  have e := g.edge
  have e' := g'.edge
  rw [opposite hi (h.normalize hi) g hs] at e
  rw [opposite hi (h.normalize hi) g' hs'] at e'
  have hd : L r (π ∘ p) ((Q-Q')*(1 + -normGap M θ)) = 0 := by
    rw [show Q-Q' = (Q-C α)-(Q'-C α) by ring,sub_mul,L_sub,e,e',sub_self]
  have hn := h.nonzero hi
  have hf : (M+C θ)*(1 + -normGap M θ) = C θ-C θ⁻¹*M^2 := by
    have ht : C θ⁻¹ * C θ = 1 := by rw [← map_mul,inv_mul_cancel₀ hn,map_one]
    unfold normGap
    linear_combination -M * ht
  rw [he,mul_assoc,hf,L_mul,L_sub,L_C,L_mul,mul_eq_zero] at hd
  have h₀ := hd.resolve_left hc
  field_simp at h₀
  linear_combination -h₀

end StanleyM3.HFT.Eliminate
end

-- === StanleyM3.HFT.Differentiate ===
section
open Polynomial
namespace StanleyM3.HFT.Eliminate
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {j r d n i : ℕ} {u v c β γ : E} {A B P Q : E[X]}

def raw (r : ℕ) (F : R[X]) := (∑ i ∈ Finset.Ico 1 (r+1), p i * F.coeff i) - F.coeff 0

theorem raw_map (π : R →+* E) (r : ℕ) (F : R[X]) :
    π (raw r F) = L r (π ∘ p) (F.map π) := by
  simp only [raw,L,map_sub,map_sum,map_mul,coeff_map,Function.comp_apply]

variable {F J : R[X]} {a : R}

theorem coeff_sum (hd : F.natDegree ≤ r) :
    (∑ i ∈ Finset.Ico 1 (r+1), F.coeff i) = F.eval 1 - F.eval 0 := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd) 1,
    Finset.sum_range_eq_add_Ico _ (by omega),← coeff_zero_eq_eval_zero]
  simp

theorem raw_bar (hd : F.natDegree ≤ r) :
    barR (raw r F) = X * barR (F.eval 1 - F.eval 0) - barR (F.eval 0) := by
  rw [raw,map_sub,map_sum,← coeff_sum hd,map_sum,Finset.mul_sum,← coeff_zero_eq_eval_zero]
  simp only [map_mul,show ∀ k, barR (p k) = X from fun k => by simp [p,barR]]

open MvPolynomial in
theorem raw_derivative (hd : F.natDegree ≤ r) (hi : 1 ≤ i) (hr : i ≤ r) :
    barR (pderiv i (raw r F)) = barR (F.coeff i) +
      Polynomial.X * barR (pderiv i (F.eval 1 - F.eval 0)) - barR (pderiv i (F.eval 0)) := by
  have he : (∑ k ∈ Finset.Ico 1 (r+1), F.coeff k * pderiv i (p k)) = F.coeff i := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_Ico.mpr ⟨hi,by omega⟩)]
    · rw [p,pderiv_X_self,mul_one]
    · intro k _ h
      rw [p,pderiv_X_of_ne h,mul_zero]
  rw [raw,map_sub,map_sum]
  simp only [Derivation.leibniz,smul_eq_mul]
  rw [Finset.sum_add_distrib,he,map_sub,map_add,add_comm,← coeff_sum hd,map_sum,
    map_sum,map_sum,Finset.mul_sum,← coeff_zero_eq_eval_zero]
  simp only [map_mul,show ∀ k, barR (p k) = Polynomial.X from fun k => by simp [p,barR]]

theorem square_vanish (ha : barR a = 0) (i : ℕ) :
    barR (MvPolynomial.pderiv i (a^2)) = 0 := by
  rw [sq,Derivation.leibniz]
  simp [smul_eq_mul,ha]

theorem square_zero (hd : (J^2).natDegree ≤ r)
    (h₁ : barR (J.eval 1) = 0) (h₀ : barR (J.eval 0) = 0)
    (he : raw r (J^2) = -(a^2)) : J.map barR = 0 := by
  have ha := raw_bar hd
  rw [he] at ha
  simp only [map_neg,map_pow,eval_pow,map_sub,h₁,h₀,zero_pow (by decide : 2 ≠ 0),
    sub_self,mul_zero,neg_eq_zero] at ha
  have hz : barR a = 0 := sq_eq_zero_iff.mp ha
  apply sq_eq_zero_iff.mp
  rw [← Polynomial.map_pow]
  ext i : 2
  rw [coeff_map,coeff_zero]
  by_cases h : i ≤ r
  · rcases Nat.eq_zero_or_pos i with e|e
    · rw [e,coeff_zero_eq_eval_zero,eval_pow,map_pow,h₀]; simp
    have h' := raw_derivative hd e h
    rw [he,map_neg,map_neg,square_vanish hz,map_sub,map_sub,eval_pow,eval_pow,
      square_vanish h₁,square_vanish h₀] at h'
    simpa using h'.symm
  rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (not_le.mp h)),map_zero]

theorem bar_contradiction {x y : RTree} (ho : x.order = y.order)
    (hd : ((x.D-y.D)^2).natDegree ≤ r)
    (he : raw r ((x.D-y.D)^2) = -(a^2)) : x = y := by
  apply barred_injective
  change x.D.map barR = y.D.map barR
  rw [← sub_eq_zero,← Polynomial.map_sub]
  refine square_zero hd ?_ ?_ he
  · rw [eval_sub,map_sub,← eval_map_apply,← eval_map_apply,map_one]
    exact sub_eq_zero.mpr ((barred_values x).1.trans (by rw [ho]; exact (barred_values y).1.symm))
  rw [eval_sub,map_sub,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,
    D_eq,D_eq,coeff_add,coeff_add,core_zero,core_zero,zero_add,zero_add,coeff_C_zero,coeff_C_zero,
    same_bar_U ho,sub_self]

theorem cut_raw (hd : F.natDegree < r) (hl : F.map (cut (r-1)).toRingHom = F) :
    cut (r-1) (raw r F) = raw r F := by
  have hh (k : ℕ) : cut (r-1) (F.coeff k) = F.coeff k :=
    (coeff_map _ _).symm.trans (congrArg (fun f : R[X] => f.coeff k) hl)
  rw [raw,map_sub,map_sum,hh]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  by_cases he : i < r
  · rw [map_mul,hh,cut_p (Finset.mem_Ico.mp hi).1 (by omega)]
  rw [coeff_eq_zero_of_natDegree_lt (hd.trans_le (not_lt.mp he)),mul_zero,map_zero]

theorem lift_square {π : R →+* E} (hi : Independent π r)
    {x y : RTree} (ho : x.order = y.order) (hb : 2*x.order < r)
    (ha : cut (r-1) a = a)
    (he : L r (π ∘ p) ((x.D.map π-y.D.map π)^2) = -(π a)^2) : x = y := by
  have hd : ((x.D-y.D)^2).natDegree < r := by
    apply natDegree_pow_le.trans_lt
    have := natDegree_sub_le x.D y.D
    rw [D_degree,D_degree,← ho,max_self] at this
    omega
  apply bar_contradiction ho hd.le (a := a)
  apply hi (r-1) (by omega)
  · apply cut_raw hd
    rw [Polynomial.map_pow,Polynomial.map_sub,
      cut_tree (by omega : x.order ≤ r-1),cut_tree (by omega : y.order ≤ r-1)]
  · rw [map_neg,map_pow,ha]
  · rw [raw_map,Polynomial.map_pow,Polynomial.map_sub,map_neg,map_pow,he]

end StanleyM3.HFT.Eliminate
end

-- === StanleyM3.HFT.LowWeights ===
section
open Polynomial
namespace StanleyM3.HFT.Eliminate
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {j r d n i : ℕ} {u v c β γ : E} {A B P Q : E[X]}

variable [CharZero E] {π : R →+* E} {x y z V W : RTree}
variable {s t : Multiset RTree}

theorem cut_below {a : R} (ha : Below (n+1) a) (hh : cut r a = a) (hn : n ≤ r) :
    cut n a = a := by
  let φ : R →ₐ[ℚ] R := MvPolynomial.aeval fun i => if i ≤ n then p i else 0
  have he : φ.comp (cut r) = cut n := by
    apply MvPolynomial.algHom_ext
    intro k
    by_cases h : 1 ≤ k ∧ k ≤ r
    · rw [AlgHom.comp_apply,cut_p h.1 h.2]
      simp [φ,cut,p,h.1]
    have h' : ¬ (1 ≤ k ∧ k ≤ n) := by omega
    simp [AlgHom.comp_apply,cut,p,h,h']
  have hf := ha φ (by intro i hi; simp [φ,p,show i ≤ n by omega])
  rwa [← he,AlgHom.comp_apply,hh]

theorem cut_high (x : RTree) (hr : x.order ≤ r) (hn : n ≤ r) (hi : x.order ≤ n+i) :
    cut n (x.D.coeff i) = x.D.coeff i := by
  by_cases he : i ≤ x.order
  · apply cut_below _ _ hn
    · rw [D_coeff x he]
      exact layer_below _ (by omega)
    exact (coeff_map _ _).symm.trans
      (congrArg (fun f : R[X] => f.coeff i) (cut_tree hr))
  rw [coeff_eq_zero_of_natDegree_lt (by rw [D_degree]; omega),map_zero]

theorem theta_cut (hx : x.order = r) (hj : j < r) (hh : r < 2*j)
    (hn : r-j ≤ n) (hu : n ≤ r) : cut n (theta j x) = theta j x := by
  have he := cut_high x hx.le hu (i := j) (by omega)
  rwa [D_eq,coeff_add,coeff_C,ite_eq_right (show j ≠ 0 by omega),add_zero] at he

def aa (π : R →+* E) (j : ℕ) (x : RTree) := (High.A j x).map π
def bb (π : R →+* E) (j : ℕ) (x V : RTree) := V.D.map π + C (π (theta j x))

theorem high_aa (π : R →+* E) (hx : x.order = 2*n) (hj : n < j) (hi : n ≤ i) :
    (aa π j x).coeff i ∈ lower π n := by
  have h₁ := cut_high x (r := j+2*n) (n := j-1) (i := i) (by omega) (by omega) (by omega)
  have h₂ := cut_high x (r := 2*n) (n := n) (i := i) hx.le (by omega) (by omega)
  rw [aa,High.A,coeff_map,coeff_map] 
  change π (cut (j-1) (x.D.coeff i)) ∈ _
  rw [h₁]
  exact h₂ ▸ low_mem π n (x.D.coeff i)

theorem low_D (π : R →+* E) (hv : V.order ≤ n) : Over (lower π n) (V.D.map π) := by
  intro k
  rw [coeff_map]
  have he := cut_high V hv le_rfl (i := k) (by omega)
  exact he ▸ low_mem π n (V.D.coeff k)

theorem low_bb (π : R →+* E) (hx : x.order = 2*n) (hj : n < j) (hj' : j < 2*n)
    (hv : V.order = 2*n-j) : Over (lower π n) (bb π j x V) := by
  have he := theta_cut hx hj' (by omega) (n := n) (by omega) (by omega)
  exact (low_D π (by omega : V.order ≤ n)).add (Over.const (he ▸ low_mem π _ _))

structure Vertex (π : R →+* E) (n j : ℕ) (c β γ : E) (x V : RTree) (P Q : E[X]) : Prop where
  hj : n < j
  hj' : j < 2*n
  order : x.order = 2*n
  short : Short j x
  child : ∃ z, WithChild j x z V
  form : Form n c β γ (aa π j x) (bb π j x V) P Q

omit [CharZero E]
theorem Vertex.size (h : Vertex π n j c β γ x V P Q) : V.order = 2*n-j := by
  obtain ⟨_,hz⟩ := h.child
  have := upper_order hz
  have := h.order
  omega

theorem Vertex.slope (h : Vertex π n j c β γ x V P Q) :
    (bb π j x V).Monic ∧ (bb π j x V).natDegree = 2*n-j := by
  have hd : (C (π (theta j x))).natDegree < (V.D.map π).natDegree := by
    rw [natDegree_C,V.D_monic.natDegree_map,D_degree]
    exact V.order_pos
  exact ⟨(V.D_monic.map π).add_of_left (degree_lt_degree hd),
    (natDegree_add_eq_left_of_natDegree_lt hd).trans (by
      rw [V.D_monic.natDegree_map,D_degree,h.size])⟩

theorem Vertex.flip (h : Vertex π n j c β γ x V P Q) :
    Vertex π n j (-c) β γ x V Q P :=
  ⟨h.hj,h.hj',h.order,h.short,h.child,h.form.flip⟩

theorem Vertex.sum_cap (h : Vertex π n j c β γ x V P Q) : (P+Q).natDegree + j ≤ n+n := by
  have hd := h.slope.2
  have := h.hj'
  rw [h.form.sum]
  have he := (natDegree_C_mul_le (c^2) (bb π j x V+C β)).trans (natDegree_add_le _ _)
  rw [natDegree_C,hd] at he
  omega

theorem Vertex.expand (h : Vertex π n j c β γ x V P Q) :
    x.D.map π = aa π j x + C (π (p j)) * bb π j x V + C (π (translated (2*n) j x)) := by
  obtain ⟨z,hz⟩ := h.child
  have := h.hj
  have := h.order
  rw [child_form h.short hz (by omega),h.order]
  simp only [aa,bb,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]

end StanleyM3.HFT.Eliminate
end

-- === StanleyM3.HFT.TreeEdge ===
section
open Polynomial
namespace StanleyM3.HFT.Eliminate
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {j r d n i : ℕ} {u v c β γ : E} {A B P Q : E[X]}

variable [CharZero E] {π : R →+* E} {x y z V W : RTree}
variable {s t : Multiset RTree}
variable {Q' : E[X]}

structure Link (π : R →+* E) (n j : ℕ) (c β γ : E) (x V y W : RTree)
    (P Q Q' : E[X]) : Prop where
  left : Vertex π n j c β γ x V P Q
  right : Vertex π n j c β γ y W P Q'
  ne : x ≠ y
  upper : ∀ i, j < i → y.L.coeff i = x.L.coeff i

def M (π : R →+* E) (V W : RTree) := V.D.map π - W.D.map π
def delta (π : R →+* E) (j : ℕ) (x y : RTree) := π (theta j x) - π (theta j y)

omit [CharZero E] in
theorem bb_sub (π : R →+* E) (j : ℕ) (x y V W : RTree) :
    bb π j x V - bb π j y W = M π V W + C (delta π j x y) := by
  rw [bb,bb,M,delta,map_sub]
  ring

omit [CharZero E] in
theorem M_comp (h : V.order ≤ r) (h' : W.order ≤ r) (π : R →+* E) :
    L r (π ∘ p) (M π V W) = 0 := by
  rw [M,L_sub,L_tree π h,L_tree π h',sub_self]

omit [CharZero E] in
theorem Link.diff (h : Link π n j c β γ x V y W P Q Q') :
    x.D.map π - y.D.map π = (C (π (p j))-P)*(bb π j x V-bb π j y W) := by
  rw [h.left.expand,h.right.expand,translated_same h.left.order h.right.order h.upper]
  linear_combination (h.left.form.gap h.right.form).2

omit [CharZero E] in
theorem Link.cap (h : Link π n j c β γ x V y W P Q Q') :
    (aa π j x-aa π j y).natDegree ≤ j := by
  rw [aa,aa,← Polynomial.map_sub]
  exact natDegree_map_le.trans (num_le h.upper)

omit [CharZero E] in
theorem Vertex.theta (h : Vertex π n j c β γ x V P Q) :
    (aa π j x).coeff j = π (High.theta j x) := by
  have := h.hj
  have := h.order
  rw [aa,coeff_map,high_coeff h.short (by omega) _ le_rfl]; rfl

omit [CharZero E] in
theorem Link.positive (hi : Independent π (2*n)) (h : Link π n j c β γ x V y W P Q Q') :
    0 < (M π V W).natDegree := by
  have hj := h.left.hj
  have hv := h.left.size
  have hw := h.right.size
  by_contra! hz
  have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hz)
  have hl := M_comp (by omega : V.order ≤ 2*n) (by omega : W.order ≤ 2*n) π
  rw [he,L_C,neg_eq_zero] at hl
  have hm := he.trans (by rw [hl,map_zero])
  have hb : bb π j x V - bb π j y W = C (delta π j x y) := by rw [bb_sub,hm,zero_add]
  have ha : (aa π j x-aa π j y).natDegree < j := by
    rw [(h.left.form.gap h.right.form).2,hb,natDegree_neg]
    exact (natDegree_mul_le).trans_lt (by rw [natDegree_C,h.left.form.dp]; omega)
  have he' := coeff_eq_zero_of_natDegree_lt ha
  rw [coeff_sub,h.left.theta,h.right.theta] at he'
  have hd := h.diff
  rw [hb,delta,he',map_zero,mul_zero] at hd
  exact h.ne (same_D hi h.left.hj' h.left.order h.right.order h.left.short
    h.right.short (sub_eq_zero.mp hd))

omit [CharZero E] in
theorem Link.degree (hi : Independent π (2*n)) (h : Link π n j c β γ x V y W P Q Q') :
    (aa π j x-aa π j y).natDegree = n + (M π V W).natDegree := by
  have hd : (bb π j x V-bb π j y W).natDegree = (M π V W).natDegree := by
    rw [bb_sub,natDegree_add_C]
  have hl := hd.trans_gt (h.positive hi)
  rw [(h.left.form.gap h.right.form).2,natDegree_neg,natDegree_mul
    (ne_zero_of_natDegree_gt (h.left.form.dp.symm ▸ h.left.form.pos)) (ne_zero_of_natDegree_gt hl),
    h.left.form.dp,hd]

theorem Link.low_lead (hi : Independent π (2*n)) (h : Link π n j c β γ x V y W P Q Q') :
    c ∈ lower π n := by
  have ha : (aa π j x-aa π j y).leadingCoeff ∈ lower π n := by
    rw [leadingCoeff,coeff_sub]
    have hd := h.degree hi
    exact sub_mem (high_aa π h.left.order h.left.hj (by omega))
      (high_aa π h.right.order h.right.hj (by omega))
  have hb := (low_bb π h.left.order h.left.hj h.left.hj' h.left.size).sub
    (low_bb π h.right.order h.right.hj h.right.hj' h.right.size)
  let D := bb π j x V-bb π j y W
  have hn : D.leadingCoeff ≠ 0 := by
    apply leadingCoeff_ne_zero.mpr
    apply ne_zero_of_natDegree_gt
    rw [show D = _ from bb_sub π j x y V W,natDegree_add_C]
    exact h.positive hi
  rw [(h.left.form.gap h.right.form).2,leadingCoeff_neg,leadingCoeff_mul,h.left.form.lp] at ha
  have hl : -(-(c*D.leadingCoeff)) / D.leadingCoeff ∈ lower π n := div_mem (neg_mem ha) (hb _)
  rwa [neg_neg,mul_div_cancel_right₀ _ hn] at hl

theorem Link.side (hi : Independent π (2*n)) (h : Link π n j c β γ x V y W P Q Q') :
    Side π (2*n) j n (π (p j) - shift c β) (P-C (shift c β))
      (M π V W) (delta π j x y) := by
  have hj := h.left.hj
  have hj' := h.left.hj'
  have hv := h.left.size
  have hw := h.right.size
  refine ⟨by rw [natDegree_sub_C,h.left.form.dp],h.left.form.pos,h.positive hi,
    (h.degree hi).symm.trans_le h.cap,hj',?_,?_,?_,M_comp (by omega) (by omega) π,?_⟩
  · exact h.left.form.centered (h.low_lead hi) (fun _ => high_aa π h.left.order hj)
      (low_bb π h.left.order hj hj' hv) (h.left.slope.2.trans_lt (by omega))
  · exact (low_D π (by omega : V.order ≤ n)).sub (low_D π (by omega : W.order ≤ n))
  · have hc (y : RTree) (hy : y.order = 2*n) : π (theta j y) ∈ lower π n :=
      theta_cut hy hj' (by omega) (n := n) (by omega) (by omega) ▸ low_mem π _ _
    exact sub_mem (hc _ h.left.order) (hc _ h.right.order)
  · have e := h.diff
    rw [bb_sub] at e
    rw [map_sub,show (P-C (shift c β)-(C (π (p j))-C (shift c β))) *
        (M π V W+C (delta π j x y)) = y.D.map π - x.D.map π by linear_combination e,
      L_sub,L_tree π h.left.order.le,L_tree π h.right.order.le,sub_self]

end StanleyM3.HFT.Eliminate
end

-- === StanleyM3.HFT.LocalEdges ===
section
open Polynomial
namespace StanleyM3.HFT.Eliminate
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {j r d n i : ℕ} {u v c β γ : E} {A B P Q : E[X]}

variable [CharZero E] {π : R →+* E} {x y z V W : RTree}
variable {s t : Multiset RTree}
variable {Q' : E[X]}

omit [CharZero E] in
theorem shifted_cap (h : Vertex π n j c β γ x V P Q) :
    (P-C (shift c β)+(Q-C (shift c β))).natDegree + j ≤ n+n := by
  rw [show P-C (shift c β)+(Q-C (shift c β)) =
    P+Q-C (shift c β+shift c β) by rw [map_add]; ring,natDegree_sub_C]
  exact h.sum_cap

/-- Only one positive match and a negative match at each of its endpoints
are needed. In particular no assumption of a simple matching graph. -/
theorem three_edges (hi : Independent π (2*n)) {z' V' W' : RTree} {Y Z : E[X]}
    (h : Link π n j c β γ x V y W P Q Q')
    (g : Link π n j (-c) β γ x V z V' Q P Y)
    (g' : Link π n j (-c) β γ y W z' W' Q' P Z) : False := by
  have l := ((g.side hi).normalize hi)
  have l' := ((g'.side hi).normalize hi)
  rw [show shift (-c) β = shift c β by rw [shift,neg_sq]; rfl] at l l'
  have eq := (h.left.form.gap h.right.form).1
  rw [bb_sub] at eq
  have hd : Q-C (shift c β)-(Q'-C (shift c β)) =
      C (c^2)*(M π V W + C (delta π j x y)) := by linear_combination eq
  have he := square_completion hi (h.side hi) l l' (shifted_cap h.left) (shifted_cap h.right)
    (pow_ne_zero _ h.left.form.nz) hd
  have hv := h.left.size
  have hw := h.right.size
  have hj := h.left.hj
  have hj' := h.left.hj'
  have ha : cut (2*n-1) (theta j x - theta j y) = theta j x - theta j y := by
    rw [map_sub,theta_cut h.left.order hj' (by omega) (by omega) (by omega),
      theta_cut h.right.order hj' (by omega) (by omega) (by omega)]
  rw [delta,← map_sub] at he
  have hVW := lift_square hi (hv.trans hw.symm) (by omega) ha he
  have hp := h.positive hi
  rw [M,hVW,sub_self,natDegree_zero] at hp
  exact lt_irrefl _ hp

section
omit [CharZero E]
variable [IsAlgClosed E] {c : K} {P Q : K[X]} {f : E[X]}

theorem first_root (h : Two f u n c P Q) : ∃ t, f.IsRoot t ∧ aeval t P = u := by
  obtain ⟨hd,_,he⟩ := edge_info P u (h.dp.symm ▸ h.pos)
  have hd' : (edge P u).degree ≠ 0 := by
    rw [degree_eq_natDegree he,hd,h.dp]
    exact_mod_cast h.pos.ne'
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root _ hd'
  refine ⟨t,?_,?_⟩
  · rw [IsRoot.def,h.eq,eval_mul,eval_mul,IsRoot.def.mp ht,zero_mul,mul_zero]
  rwa [IsRoot.def,edge,eval_sub,eval_map_algebraMap,eval_C,sub_eq_zero] at ht

omit [IsAlgClosed E] in
theorem root_sign [CharZero K] {t : E} {P' : K[X]} (h : Two f u n c P Q)
    (ht : f.IsRoot t) (ha : Transcendental K t)
    (hp : aeval t P' = u) (hl : P'.leadingCoeff = c) : P' = P := by
  have hn : algebraMap K E (-(c^2)⁻¹) ≠ 0 := by
    exact (map_ne_zero_iff _ (algebraMap K E).injective).mpr
      (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ h.nz)))
  rw [IsRoot.def,h.eq,eval_mul,eval_C,mul_eq_zero] at ht
  have h₀ := ht.resolve_left hn
  simp only [edge,eval_mul,eval_sub,eval_map_algebraMap,eval_C,mul_eq_zero,sub_eq_zero] at h₀
  rcases h₀ with e|e
  · exact transcendental_iff_injective.mp ha (hp.trans e.symm)
  have he := transcendental_iff_injective.mp ha (hp.trans e.symm)
  rw [he,h.lq] at hl
  exact (h.nz (neg_eq_self.mp hl)).elim
end
end StanleyM3.HFT.Eliminate
end

-- === StanleyM3.HFT.MatchedSigns ===
section
open Polynomial
namespace StanleyM3.HFT.Eliminate
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {j r d n i : ℕ} {u v c β γ : E} {A B P Q : E[X]}

variable [CharZero E] {π : R →+* E} {x y z V W : RTree}
variable {s t : Multiset RTree}

structure Both (π : R →+* E) (n j : ℕ) (c β γ : lower π (j-1))
    (x V : RTree) (P Q : (lower π (j-1))[X]) : Prop where
  two : Two (x.D.map π) (π (p j)) n c P Q
  vertex : Vertex π n j c.val β.val γ.val x V
    (P.map (algebraMap (lower π (j-1)) E)) (Q.map (algebraMap (lower π (j-1)) E))

variable {c β γ : lower π (j-1)} {P Q : (lower π (j-1))[X]}

theorem Both.flip (h : Both π n j c β γ x V P Q) : Both π n j (-c) β γ x V Q P :=
  ⟨h.two.flip,h.vertex.flip⟩

theorem build_both (d : Data π (2*n) j s t) (hj : n < j)
    (hx : x ∈ s+t) (ho : x.order = 2*n) (h : WithChild j x z V)
    (hq : Quad (π (p j)) (π (translated (2*n) j x)) c β γ)
    (ht : Two (x.D.map π) (π (p j)) n c P Q) : Both π n j c β γ x V P Q := by
  have hs := short_of_max d.toSizes hx ho le_rfl
  have hb : 2*n < 2*j := by omega
  refine ⟨ht,hj,d.lt,ho,hs,⟨z,h⟩,?_⟩
  rw [← tree_curve π hs h ho hb] at ht
  have hf := form_map (independent_variable d.ind d.pos d.lt) hq ht
  have hv := upper_order h
  have hl : LowPoly j (V.D+C (theta j x)) :=
    LowPoly.add (cut_tree (by omega : V.order ≤ j-1)) (low_theta hs (by omega))
  dsimp only [partA,partB] at hf
  rw [coord_back π (low_A j x),coord_back π hl,Polynomial.map_add,Polynomial.map_C] at hf
  exact hf

variable [IsAlgClosed E]
theorem Both.partner (d : Data π (2*n) j s t)
    (hn : ∀ y ∈ s+t, y.order = 2*n → NonAffine π (2*n) j y)
    (all : ∀ y ∈ s+t, ∃ W P Q, Both π n j c β γ y W P Q)
    (hx : x ∈ s+t) (h : Both π n j c β γ x V P Q) :
    ∃ y ∈ s+t, ∃ W Q', x ≠ y ∧ Both π n j c β γ y W P Q' := by
  obtain ⟨a,ha,hp⟩ := first_root h.two
  have := h.vertex.hj
  have ht := (root_parameters d (by omega) hn hx h.vertex.order ha).1
  obtain ⟨y,hy,hne,ha'⟩ := root_partner d hx ha
  obtain ⟨W,P',Q',h'⟩ := all y hy
  obtain rfl := root_sign h'.two ha' ht hp h.two.lp
  exact ⟨y,hy,W,Q',hne,h'⟩

theorem paired_impossible (d : Data π (2*n) j s t)
    (hn : ∀ y ∈ s+t, y.order = 2*n → NonAffine π (2*n) j y)
    (all : ∀ y ∈ s+t, ∃ W P Q, Both π n j c β γ y W P Q)
    (hx : x ∈ s+t) : False := by
  obtain ⟨V,P,Q,h⟩ := all x hx
  obtain ⟨y,hy,W,Q',hne,h'⟩ := Both.partner d hn all hx h
  have all' : ∀ y ∈ s+t, ∃ W P Q, Both π n j (-c) β γ y W P Q := by
    intro y hy
    obtain ⟨W,P,Q,g⟩ := all y hy
    exact ⟨W,Q,P,g.flip⟩
  obtain ⟨z,hz,V',Y,hxz,g⟩ := Both.partner d hn all' hx h.flip
  obtain ⟨z',hz',W',Z,hyz,g'⟩ := Both.partner d hn all' hy h'.flip
  exact three_edges d.ind
    ⟨h.vertex,h'.vertex,hne,common d x hx h.vertex.order y hy h'.vertex.order⟩
    ⟨h.flip.vertex,g.vertex,hxz,common d x hx h.vertex.order z hz g.vertex.order⟩
    ⟨h'.flip.vertex,g'.vertex,hyz,common d y hy h'.vertex.order z' hz' g'.vertex.order⟩
end StanleyM3.HFT.Eliminate
end

-- === StanleyM3.HFT.NoQuad ===
section
open Polynomial
namespace StanleyM3.HFT.Eliminate
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {j r d n i : ℕ} {u v c β γ : E} {A B P Q : E[X]}

variable [CharZero E] {π : R →+* E} {x y z V W : RTree}
variable {s t : Multiset RTree}

theorem no_family [IsAlgClosed E] (d : Data π r j s t) (hb : r < 2*j)
    (hn : ∀ y ∈ s+t, y.order = r → NonAffine π r j y)
    (occ : ∃ x ∈ s+t, x.order = r) (hr : Reflected π r j s t) : False := by
  obtain ⟨n,c,β,γ,rfl,hj,_,all⟩ := hr
  obtain ⟨x,hx,_⟩ := occ
  apply paired_impossible (c := c) (β := β) (γ := γ) d hn _ hx
  intro y hy
  obtain ⟨ho,hq,P,Q,ht⟩ := all y hy
  obtain ⟨z,V,h⟩ := child_exists d hb hy ho (hn _ hy ho)
  exact ⟨V,P,Q,build_both d hj hy ho h hq ht⟩
end StanleyM3.HFT.Eliminate

namespace StanleyM3.HFT
open High Unused Eliminate

theorem noquad {f : R} {r j : ℕ} {s t : Multiset RTree}
    (hf : Factor f r) (b : Bags f r s t) (hs : Sizes r j s t)
    (hb : r < 2*j) (ha : Attained r j s t) : False := by
  let _ := hf.base_domain
  let _ := Unused.char_zero hf
  let φ := algebraMap (Kf f r) (AlgebraicClosure (Kf f r))
  have d := from_bags hf b hs φ φ.injective
  exact no_family d hb (fun x hx ho => (noaffine hf b hs hb ha x hx ho).1)
    b.occurs (reflection hf b hs hb ha)
end StanleyM3.HFT
end

-- === StanleyM3.HFT.Bisection ===
section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Half
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {r j i n : ℕ} {u v t s z : E} {A B N P Q : K[X]}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}

variable [CharZero E] {π : R →+* E} {x y Z V Y W : RTree}
variable {l m : Multiset RTree}

theorem half_order (h : WithChild j x Z V) (hx : x.order = 2*j) : V.order = j := by
  have := upper_order h; omega

theorem half_core (h : WithChild j x Z V) (hx : x.order = 2*j) :
    x.L = High.core j x + C (p j) * V.L := by
  have hv := half_order h hx
  have e : x.L = V.L * Z.D := by
    rw [L_eq,h.2,Multiset.map_cons,Multiset.prod_cons,L_eq]; ring
  unfold High.core
  rw [e,Polynomial.map_mul,cut_core (fun _ ha => Nat.le_sub_one_of_lt ((child_lt ha).trans_eq hv)),
    show Z.D.map (cut (j-1)).toRingHom = High.A j Z from rfl,remove_top h.1]
  ring

/-- After removing the bisecting edge's contribution, each occurrence
of a j-component is counted once. -/
def scalar (j : ℕ) (x V : RTree) :=
  cut (j-1) (theta j x) + ∑ i ∈ Finset.Ico 1 j, p i * V.L.coeff i

theorem scalar_low (x : RTree) (hv : V.order = j) :
    cut (j-1) (scalar j x V) = scalar j x V := by
  rw [scalar,map_add,cut_nested le_rfl,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hi
  rw [map_mul,cut_p ha (by omega),cut_coeff (show Short (j-1) V from
    fun _ hy => Nat.le_sub_one_of_lt ((child_lt hy).trans_eq hv))]

theorem bisect (h : WithChild j x Z V) (hx : x.order = 2*j) (hs : Short j x) :
    x.D = High.A j x + C (p j) * (V.L + C (scalar j x V)) +
      C (translated (2*j) j x + p j ^ 2) := by
  have hv := half_order h hx
  have hj := hv ▸ V.order_pos
  have ht : theta j x = cut (j-1) (theta j x) + p j := by
    have he := congrArg (fun f : R[X] => f.coeff j) (half_core h hx)
    rw [coeff_add,High.core,coeff_map,coeff_C_mul,
      show V.L.coeff j = 1 by rw [← hv,← RTree.L_degree,V.L_monic.coeff_natDegree],mul_one] at he
    exact he
  rw [splitD hs (by omega) hj (half_core h hx),hx,ht,scalar]
  simp only [map_add,map_pow]
  ring

def slope (π : R →+* E) (j : ℕ) (x V : RTree) :=
  V.L.map (coord π (j-1)) + C (coord π (j-1) (scalar j x V))

theorem slope_map (π : R →+* E) (x : RTree) (hv : V.order = j) :
    (slope π j x V).map (algebraMap (lower π (j-1)) E) = S π V (π (scalar j x V)) := by
  rw [slope,Polynomial.map_add,Polynomial.map_C,coord_apply,scalar_low x hv,
    core_coord π (show Short (j-1) V from fun _ hy =>
      Nat.le_sub_one_of_lt ((child_lt hy).trans_eq hv))]
  rfl

theorem bisect_curve (π : R →+* E) (h : WithChild j x Z V)
    (hx : x.order = 2*j) (hs : Short j x) :
    curve (partA π j x) (slope π j x V) (π (p j))
      (π (translated (2*j) j x) + π (p j)^2) = x.D.map π := by
  rw [curve,partA,coord_back π (low_A j x),slope_map π x (half_order h hx),bisect h hx hs]
  simp only [S,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,map_add,map_pow]

theorem bisect_shape (π : R →+* E) (h : WithChild j x Z V) (hx : x.order = 2*j) :
    Shape (partA π j x) (slope π j x V) j j := by
  have hv := half_order h hx
  have hj : 0 < j := hv ▸ V.order_pos
  have hd : (C (coord π (j-1) (scalar j x V))).natDegree <
      (V.L.map (coord π (j-1))).natDegree := by rw [natDegree_C,V.L_monic.natDegree_map,RTree.L_degree,hv]; exact hj
  exact ⟨hj,hj,(monic_A j x).map _,(V.L_monic.map _).add_of_left (degree_lt_degree hd),
    by rw [partA,(monic_A j x).natDegree_map,deg_A,hx,two_mul],
    by rw [slope,natDegree_add_eq_left_of_natDegree_lt hd,V.L_monic.natDegree_map,RTree.L_degree,hv]⟩
end StanleyM3.HFT.Half
end

-- === StanleyM3.HFT.SlopeGap ===
section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Half
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {r j i n : ℕ} {u v t s z : E} {A B N P Q : K[X]}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}

variable [CharZero E] {π : R →+* E} {x y Z V Y W : RTree}
variable {l m : Multiset RTree}

omit [CharZero E] in
theorem equal_cores {a b : E}
    (hi : Independent π (2*j)) (hj : 0 < j) (hx : V.order = j) (hy : W.order = j)
    (he : (S π V a - S π W b).natDegree = 0) : V = W := by
  have hd := eq_C_of_natDegree_eq_zero he
  rw [coeff_sub,(slope_info _ _ _).2.2,(slope_info _ _ _).2.2,S,S,map_sub] at hd
  apply core_inj (hx.trans hy.symm)
  apply low_equal hi (by omega : j < 2*j) (low_core (fun _ ha => (child_lt ha).le.trans hx.le))
    (low_core (fun _ ha => (child_lt ha).le.trans hy.le))
  linear_combination hd

omit [CharZero E] in
theorem same_child (hi : Independent π (2*j)) (hj : 0 < j) (hx : x.order = 2*j)
    (h : WithChild j x Z V) (g : WithChild j y Y V)
    (ht : ∀ i, j < i → x.L.coeff i = y.L.coeff i) : x = y := by
  have hd := diff_degree π ht
  have he : x.D.map π - y.D.map π =
      V.L.map π * (Z.D.map π-Y.D.map π) + C (π x.U-π y.U) := by
    rw [D_decompose h,D_decompose g,map_sub]
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]; ring
  rw [he,natDegree_add_C] at hd
  have hz : Z = Y := by
    apply equal_cores (a := π Z.U) (b := π Y.U) hi hj h.1 g.1
    have hh : (Z.D.map π-Y.D.map π).natDegree = 0 := by
      by_cases h₀ : Z.D.map π-Y.D.map π = 0
      · rw [h₀,natDegree_zero]
      rw [natDegree_mul (V.L_monic.map π).ne_zero h₀,
        V.L_monic.natDegree_map,RTree.L_degree,half_order h hx] at hd
      omega
    rw [D_eq,D_eq,Polynomial.map_add,Polynomial.map_add,Polynomial.map_C,Polynomial.map_C] at hh
    exact hh
  have hh : x.children = y.children := by rw [h.2,g.2,hz]
  simpa using congrArg node hh

variable [IsAlgClosed E]

theorem slope_gap (d : Data π (2*j) j l m)
    (hx : x ∈ l+m) (hy : y ∈ l+m) (ho : x.order = 2*j) (ho' : y.order = 2*j)
    (h : WithChild j x Z V) (g : WithChild j y Y W) (hne : x ≠ y) :
    0 < (slope π j x V-slope π j y W).natDegree ∧
    (slope π j x V-slope π j y W).natDegree < j := by
  have hv := half_order h ho
  have hw := half_order g ho'
  have hs := bisect_shape π h ho
  have hs' := bisect_shape π g ho'
  refine ⟨?_,den_bound hs.mb hs'.mb hs.db hs'.db d.pos⟩
  by_contra! he
  have hd := natDegree_map (p := slope π j x V-slope π j y W) (algebraMap (lower π (j-1)) E)
  rw [Polynomial.map_sub,slope_map π x hv,slope_map π y hw,Nat.eq_zero_of_le_zero he] at hd
  obtain rfl := equal_cores d.ind d.pos hv hw hd
  exact hne (same_child d.ind d.pos ho h g (common d y hy ho' x hx ho))

theorem num_bound (d : Data π (2*j) j l m) (hx : x ∈ l+m) (hy : y ∈ l+m)
    (ho : x.order = 2*j) (ho' : y.order = 2*j) :
    (partA π j y - partA π j x).natDegree ≤ j := by
  rw [partA,partA,← Polynomial.map_sub]
  exact natDegree_map_le.trans (num_le (common d y hy ho' x hx ho))
end StanleyM3.HFT.Half
end

-- === StanleyM3.HFT.HalfParameters ===
section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Half
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {r j i n : ℕ} {u v t s z : E} {A B N P Q : K[X]}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}

variable [CharZero E] {π : R →+* E} {x y Z V Y W : RTree}
variable {l m : Multiset RTree}

variable [IsAlgClosed E]

def Every (j : ℕ) (l m : Multiset RTree) :=
  ∀ x ∈ l+m, x.order = 2*j → ∃ Z V, WithChild j x Z V

theorem balanced_match (d : Data π (2*j) j l m)
    (hx : x ∈ l+m) (hy : y ∈ l+m) (ho : x.order = 2*j) (ho' : y.order = 2*j)
    (h : WithChild j x Z V) (g : WithChild j y Y W) (hne : x ≠ y)
    (ht : (x.D.map π).IsRoot t) (ht' : (y.D.map π).IsRoot t) :
    Match (π (p j)) t j j (partA π j y - partA π j x) (slope π j x V-slope π j y W) := by
  rw [← bisect_curve π h ho (short_of_max d.toSizes hx ho le_rfl),
    IsRoot.def,curve_eval] at ht
  rw [← bisect_curve π g ho' (short_of_max d.toSizes hy ho' le_rfl),
    translated_same ho ho' (common d x hx ho y hy ho'),IsRoot.def,curve_eval] at ht'
  obtain ⟨hp,hq⟩ := slope_gap d hx hy ho ho' h g hne
  refine ⟨ne_zero_of_natDegree_gt hp,num_bound d hx hy ho ho',hq,fun _ he => (hp.ne' he).elim,?_⟩
  rw [map_sub,map_sub]
  linear_combination ht' - ht

def NoLine (π : R →+* E) (j : ℕ) (x : RTree) :=
  ∀ a b : E, IsAlgebraic (lower π (j-1)) a → IsAlgebraic (lower π (j-1)) b →
    π (translated (2*j) j x) + π (p j)^2 ≠ a * π (p j) + b

theorem all_balanced (d : Data π (2*j) j l m) (hall : Every j l m)
    (hx : x ∈ l+m) (ho : x.order = 2*j) (hn : NoLine π j x) : False := by
  obtain ⟨Z,V,h⟩ := hall x hx ho
  have e := bisect_curve π h ho (short_of_max d.toSizes hx ho le_rfl)
  have hs := bisect_shape π h ho
  have hh : ∀ t, (curve (partA π j x) (slope π j x V) (π (p j))
      (π (translated (2*j) j x) + π (p j)^2)).IsRoot t →
      Parameter (lower π (j-1)) (π (p j)) j t := by
    have hmatches : ∀ t, (x.D.map π).IsRoot t →
        ∃ N Q : (lower π (j-1))[X], Match (π (p j)) t j j N Q := by
      intro t ht
      have ht' := ht
      rw [← e] at ht'
      have htr := trans_root hn ht'
      obtain ⟨y,hy,hne,hy'⟩ := root_partner d hx ht
      rcases d.split y hy with ⟨ho',_⟩|he
      · obtain ⟨Y,W,g⟩ := hall y hy ho'
        exact ⟨_,_,balanced_match d hx hy ho ho' h g hne ht hy'⟩
      obtain ⟨_,hh'⟩ := small_match d.lt he htr hy'
      exact ⟨_,_,by rwa [show 2*j-j = j by omega] at hh'⟩
    intro t ht
    rw [← e] at hmatches
    obtain ⟨P,hp,hl,hv,_⟩ := parameters hs (independent_variable d.ind d.pos d.lt) hn hmatches t ht
    exact ⟨trans_root hn ht,P,hp,hl,hv⟩
  obtain ⟨n,_,_,_,hr,hj,_⟩ := two_factors
    (lower_cyclotomic d.ind ((Nat.sub_le _ _).trans_lt d.lt)) hs hh
  omega
end StanleyM3.HFT.Half
end

-- === StanleyM3.HFT.HalfLine ===
section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Half
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {r j i n : ℕ} {u v t s z : E} {A B N P Q : K[X]}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}

theorem affine_value (hw : Place.Base K w) (hu : 1 < w u)
    {a b : E} (ha : IsAlgebraic K a) (hb : IsAlgebraic K b) :
    w (a*u+b) ≤ w u := by
  apply (w.map_add _ _).trans
  rw [map_mul]
  exact max_le (mul_le_of_le_one_left zero_le (trivial_alg hw ha)) ((trivial_alg hw hb).trans hu.le)

theorem whole_factor (htr : Transcendental K t)
    {a b : E} (ha : IsAlgebraic K a) (hb : IsAlgebraic K b) (hv : v = a*u+b)
    (ht : (curve A B u v).IsRoot t) (hp : aeval t P = -u) :
    curve A B u v = (B.map (algebraMap K E)+C a) * (P.map (algebraMap K E)+C u) := by
  let H := algebraicClosure K E
  let l : H := ⟨a,mem_algebraicClosure_iff.mpr ha⟩
  let m : H := ⟨b,mem_algebraicClosure_iff.mpr hb⟩
  let φ := algebraMap K H
  have ht' := root_equation ht
  have e : A.map φ+C m = (B.map φ+C l)*P.map φ := by
    apply transcendental_iff_injective.mp (htr.extendScalars H)
    unfold φ
    simp only [map_add,map_mul,aeval_C,aeval_map_algebraMap,IntermediateField.algebraMap_apply,
      show m.val = b from rfl,show l.val = a from rfl,hp]
    linear_combination ht' - hv
  have he := congrArg (Polynomial.map (algebraMap H E)) e
  unfold φ at he
  simp only [Polynomial.map_add,Polynomial.map_C,Polynomial.map_mul,Polynomial.map_map,
    ← IsScalarTower.algebraMap_eq,IntermediateField.algebraMap_apply,show m.val = b from rfl,
    show l.val = a from rfl] at he
  rw [curve,hv,map_add,map_mul]
  linear_combination he

theorem match_too_small (hw : Place.Base K w) (hs : Shape A B j j)
    (ht : (curve A B u v).IsRoot t) (hl : 1 < w t) (hv : w v ≤ w u^2)
    (hm : Match u t j j N Q) (hp : 0 < Q.natDegree) : False := by
  have he : w (aeval t N) < w t ^ (j + Q.natDegree) := by
    by_cases hn : N = 0
    · rw [hn,map_zero,map_zero]; exact pow_pos (zero_lt_one.trans hl) _
    rw [hw.large hl hn]
    exact pow_lt_pow_right₀ hl (hm.num_le.trans_lt (Nat.lt_add_of_pos_right hp))
  rw [hm.eqn,map_mul,hw.large hl hm.den,pow_add] at he
  have hu := lt_of_mul_lt_mul_right he zero_le
  rw [hs.growth hw ht hl hu,← two_mul,Nat.mul_comm,pow_mul] at hv
  exact hv.not_gt ((pow_lt_pow_iff_left₀ zero_le zero_le (by decide : 2 ≠ 0)).mpr hu)

variable [CharZero E] {π : R →+* E} {x y Z V Y W : RTree}
variable {l m : Multiset RTree}

variable [IsAlgClosed E]

theorem half_large (d : Data π (2*j) j l m) (hx : x ∈ l+m) (ho : x.order = 2*j)
    (h : WithChild j x Z V) :
    ∃ (w : ValuationSubring E) (t : E), Place.Base (lower π (j-1)) w.valuation ∧
      1 < w.valuation (π (p j)) ∧ 1 < w.valuation t ∧
      (x.D.map π).IsRoot t ∧ Transcendental (lower π (j-1)) t := by
  obtain ⟨w,hw,hu⟩ := infinity (independent_variable d.ind d.pos d.lt)
  have e := bisect_curve π h ho (short_of_max d.toSizes hx ho le_rfl)
  have hs := bisect_shape π h ho
  obtain ⟨t,ht,hl⟩ := large_root (hs.monic _ _).1
    (hs.coeff_large hw hu (π (translated (2*j) j x) + π (p j)^2))
  exact ⟨w,t,hw,hu,hl,e ▸ ht,fun ha => hl.not_ge (trivial_alg hw ha)⟩

theorem all_no_line (d : Data π (2*j) j l m) (hall : Every j l m)
    (hx : x ∈ l+m) (ho : x.order = 2*j) (hn : π x.U ≠ 0) : NoLine π j x := by
  intro a b ha hb he
  obtain ⟨Z,V,h⟩ := hall x hx ho
  have e := bisect_curve π h ho (short_of_max d.toSizes hx ho le_rfl)
  have hs := bisect_shape π h ho
  obtain ⟨w,t,hw,hu,hl,ht,htr⟩ := half_large d hx ho h
  obtain ⟨y,hy,hne,ht'⟩ := root_partner d hx ht
  have ht₁ := ht
  rw [← e] at ht₁
  rcases d.split y hy with ⟨ho',_⟩|h₁
  · obtain ⟨Y,W,g⟩ := hall y hy ho'
    apply match_too_small hw hs ht₁ hl _ (balanced_match d hx hy ho ho' h g hne ht ht')
      (slope_gap d hx hy ho ho' h g hne).1
    rw [he]
    exact (affine_value hw hu ha hb).trans (by
      rw [sq]; exact le_mul_of_one_le_right zero_le hu.le)
  have hy' := (small_match d.lt h₁ htr ht').1
  have hh := whole_factor htr ha hb he ht₁ (whole_root hy' ht')
  apply collide_whole (c := π (scalar j x V)+a) d.ind d.lt le_rfl ho hy' h hn
  rw [e,slope_map π x (half_order h ho),partA,coord_back π (low_A _ _)] at hh
  rw [hh,remove_top hy',Polynomial.map_add,Polynomial.map_C,S,S,map_add,add_assoc]

end StanleyM3.HFT.Half
end

-- === StanleyM3.HFT.HalfPhase ===
section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Half
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {r j i n : ℕ} {u v t s z : E} {A B N P Q : K[X]}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}

variable {a b e : E} {c g : K}

/-- The principal term a*t^i has residue c. -/
def Phase (w : Valuation E Γ) (a t : E) (i : ℕ) (c : K) :=
  c ≠ 0 ∧ w (a*t^i - algebraMap K E c) < 1

theorem Phase.norm (hw : Place.Base K w) (h : Phase w a t i c) :
    w a * w t ^ i = 1 := by
  rw [← map_pow,← map_mul]
  exact (near_value (h.2.trans_eq (hw.eq h.1).symm)).trans (hw.eq h.1)

theorem Phase.compare (hw : Place.Base K w) (hs : 1 < w s)
    (hr : 0 < r) (hz : z^r = 1) (ht : w (z*s-t) < w s)
    (h₁ : Phase w a s i c) (h₂ : Phase w a t n g) :
    i = n ∧ z^i = algebraMap K E (g/c) := by
  have hsz : w (z*s) = w s := by rw [map_mul,power_unit hr hz,one_mul]
  have ht' := near_value ((w.map_sub_swap _ _).trans_lt (ht.trans_eq hsz.symm))
  have hts := ht'.trans hsz
  have ha : w a ≠ 0 := left_ne_zero_of_mul (show w a * w s^i ≠ 0 by rw [h₁.norm hw]; simp)
  have hi := h₂.norm hw
  rw [hts] at hi
  obtain rfl := (pow_right_strictMono₀ hs).injective (mul_left_cancel₀ ha ((h₁.norm hw).trans hi.symm))
  have h₀ : w (a*(z*s)^i-a*t^i) < 1 := by
    have h := near_pow (ht.trans_eq hts.symm) i
    rw [hts] at h
    rw [← mul_sub,map_mul]
    exact (mul_lt_mul_of_pos_left h (pos_iff_ne_zero.mpr ha)).trans_eq (h₁.norm hw)
  have h₃ := near_scale (z := z^i) (by rw [map_pow,power_unit hr hz,one_pow]) h₁.2
  rw [w.map_sub_swap,show z^i*(a*s^i) = a*(z*s)^i by ring] at h₃
  have hv := near_chain h₃ (near_chain h₀ h₂.2)
  refine ⟨rfl,?_⟩
  rw [map_div₀,eq_div_iff ((map_ne_zero_iff _ (algebraMap K E).injective).mpr h₁.1)]
  by_contra hn
  have hal : IsAlgebraic K z := .of_pow hr (by rw [hz]; exact isAlgebraic_one)
  have he := unit_alg hw (((hal.pow i).mul (isAlgebraic_algebraMap c)).sub
    (isAlgebraic_algebraMap g)) (sub_ne_zero.mpr hn)
  exact hv.ne he

theorem short_phase [CharZero K] (hc : Cyclotomic K) (hw : Place.Base K w) (hs : 1 < w s)
    (hj : 0 < j) (hz : IsPrimitiveRoot z (2*j)) (ht : w (z*s-t) < w s)
    {a₁ a₂ : K} (h₁ : Phase w (u+algebraMap K E c) s i (a₁ : K))
    (h₂ : Phase w (u+algebraMap K E g) t n (a₂ : K))
    (hi : 0 < i) (hi' : i < j) (hn : 0 < n) : False := by
  have hr : 0 < 2*j := by omega
  have he : w (z*s) = w s := by rw [map_mul,power_unit hr hz.pow_eq_one,one_mul]
  have ht' : 1 < w t := hs.trans_eq (he.symm.trans
    (near_value ((w.map_sub_swap _ _).trans_lt (ht.trans_eq he.symm))).symm)
  have lt {x y : Γ} (h : x*y = 1) (hy : 1 < y) : x < 1 :=
    lt_of_not_ge fun hx => hy.not_ge ((le_mul_of_one_le_left zero_le hx).trans h.le)
  have h₃ := lt (h₁.norm hw) (one_lt_pow₀ hs hi.ne')
  have h₄ := lt (h₂.norm hw) (one_lt_pow₀ ht' hn.ne')
  have eq : c = g := by
    by_contra hne
    have hh := (w.map_sub _ _).trans_lt (max_lt h₃ h₄)
    rw [add_sub_add_left_eq_sub,← map_sub,hw.eq (sub_ne_zero.mpr hne)] at hh
    exact lt_irrefl _ hh
  subst g
  have hh := (h₁.compare hw hs hr hz.pow_eq_one ht h₂).2
  have hd := Nat.le_of_dvd (by omega : 0 < 2*i) (pure_power hc hr hz hh)
  omega

theorem top_phase (hw : Place.Base K w) (ht : 1 < w t) (hu : 1 < w u)
    (hm : B.Monic) (hd : B.natDegree = j) (hN : N.natDegree ≤ j)
    (he : u * (u + aeval t B) = -aeval t N) :
    Phase w (-u)⁻¹ t j (1:K) := by
  have h₁ : w (u+aeval t B) < w t^j := by
    have hne := zero_lt_one.trans hu
    apply lt_of_mul_lt_mul_left _ hne.le
    rw [← map_mul,he,w.map_neg]
    apply lt_of_le_of_lt _ (lt_mul_of_one_lt_left (pow_pos (zero_lt_one.trans ht) j) hu)
    by_cases h : N = 0
    · rw [h,map_zero,map_zero]; exact zero_le
    rw [hw.large ht h]
    exact pow_le_pow_right₀ ht.le hN
  have h₂ : w (aeval t B-t^j) < w t^j := by
    have hh := leading hw ht B
    rwa [hm.leadingCoeff,map_one,one_mul,hd] at hh
  have hh : w (t^j - -u) < w t^j := by
    rw [show t^j - -u = (u+aeval t B)-(aeval t B-t^j) by ring]
    exact (w.map_sub _ _).trans_lt (max_lt h₁ h₂)
  have eq := near_value ((w.map_sub_swap _ _).trans_lt (hh.trans_eq (map_pow w t j).symm))
  have hn : -u ≠ 0 := neg_ne_zero.mpr (w.pos_iff.mp (zero_lt_one.trans hu))
  refine ⟨one_ne_zero,?_⟩
  rw [map_one,show (-u)⁻¹*t^j-1 = (-u)⁻¹*(t^j - -u) by rw [mul_sub,inv_mul_cancel₀ hn],
    map_mul,map_inv₀,inv_mul_lt_iff₀ (w.pos_iff.mpr hn),mul_one,eq,map_pow]
  exact hh

end StanleyM3.HFT.Half
end

-- === StanleyM3.HFT.HalfRemainder ===
section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Half
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {r j i n : ℕ} {u v t s z : E} {A B N P Q : K[X]}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}

def rem (j : ℕ) (B N : K[X]) :=
  C (N.coeff j)*B-N-C ((N.coeff j)^2)

theorem rem_degree (hj : 0 < j) (hm : B.Monic) (hd : B.natDegree = j)
    (hN : N.natDegree ≤ j) : (rem j B N).natDegree < j := by
  rw [rem,natDegree_sub_C]
  have h₁ := (natDegree_sub_le _ _).trans (max_le
    ((natDegree_C_mul_le (N.coeff j) B).trans hd.le) hN)
  apply h₁.lt_of_ne
  intro e
  have hz : (C (N.coeff j)*B-N).coeff j ≠ 0 := by
    nth_rw 2 [← e]
    rw [← leadingCoeff]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (e.symm ▸ hj))
  apply hz
  rw [coeff_sub,coeff_C_mul,show B.coeff j = 1 by rw [← hd,← leadingCoeff,hm.leadingCoeff],
    mul_one,sub_self]

theorem small_lead (hw : Place.Base K w) (ht : 1 < w t) (hj : 0 < j)
    (hm : B.Monic) (hd : B.natDegree = j) {a b : E} (ha : a ≠ 0) (hb : w b ≤ 1)
    (he : a * (aeval t B + b) = aeval t P) (hp : P.natDegree < j) :
    P ≠ 0 ∧ Phase w a t (j-P.natDegree) P.leadingCoeff := by
  have h₁ : w (aeval t B+b-t^j) < w t ^ j := by
    have hh := leading hw ht B
    rw [hm.leadingCoeff,map_one,one_mul,hd] at hh
    rw [add_sub_right_comm]
    exact (w.map_add _ _).trans_lt (max_lt hh (hb.trans_lt (one_lt_pow₀ ht hj.ne')))
  have eq := near_value (h₁.trans_eq (map_pow w t j).symm)
  rw [map_pow] at eq
  have hv := congrArg w he
  rw [map_mul,eq] at hv
  have hne : P ≠ 0 := by
    intro hz
    rw [hz,map_zero,map_zero] at hv
    exact (mul_pos (w.pos_iff.mpr ha) (pow_pos (zero_lt_one.trans ht) j)).ne' hv
  rw [hw.large ht hne] at hv
  refine ⟨hne,leadingCoeff_ne_zero.mpr hne,?_⟩
  have h₂ : w (a*t^j - aeval t P) < w t ^ P.natDegree := by
    rw [← he,← mul_sub,map_mul,w.map_sub_swap]
    exact (mul_lt_mul_of_pos_left h₁ (w.pos_iff.mpr ha)).trans_eq hv
  have h₃ := near_chain h₂ (leading hw ht P)
  apply lt_of_mul_lt_mul_right _ (zero_le : 0 ≤ w t ^ P.natDegree)
  rw [one_mul,← map_pow,← map_mul,sub_mul,mul_assoc,← pow_add,Nat.sub_add_cancel hp.le,map_pow w t]
  exact h₃

theorem bounded_phase (hw : Place.Base K w) (ht : 1 < w t) (hj : 0 < j)
    (hu : Transcendental K u) (hl : w u ≤ 1)
    (hm : B.Monic) (hd : B.natDegree = j) (hN : N.natDegree ≤ j)
    (he : u * (u + aeval t B) = -aeval t N)
    (hr : (rem j B N).natDegree = 0 → rem j B N = 0) :
    ∃ (b c : K) (i : ℕ), 0 < i ∧ i < j ∧ Phase w (u+algebraMap K E b) t i c := by
  let b := N.coeff j
  have ha : u+algebraMap K E b ≠ 0 := by
    intro h
    exact hu (by rw [eq_neg_of_add_eq_zero_left h]; exact (isAlgebraic_algebraMap b).neg)
  have hp := rem_degree hj hm hd hN
  obtain ⟨hn,hph⟩ := small_lead hw ht hj hm hd ha (w.map_sub_le hl (hw b))
    (P := rem j B N) (by
      rw [rem,map_sub,map_sub,map_mul,aeval_C,aeval_C,map_pow]
      unfold b
      linear_combination he) hp
  have h₀ := mt hr hn
  exact ⟨b,_,_,by omega,by omega,hph⟩
end StanleyM3.HFT.Half
end

-- === StanleyM3.HFT.HalfCompletion ===
section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Half
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {r j i n : ℕ} {u v t s z : E} {A B N P Q : K[X]}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}

def mix (u : E) (B N : K[X]) :=
  C u * (C u+B.map (algebraMap K E)) + N.map (algebraMap K E)

theorem split_mix (j : ℕ) (B N : K[X]) (u : E) :
    let b := algebraMap K E (N.coeff j)
    mix u B N = C (u+b) * (B.map (algebraMap K E)+C (u-b)) -
      (rem j B N).map (algebraMap K E) := by
  simp only [mix,rem,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,map_sub,
    map_add,map_pow]
  ring

theorem trans_product (hu : Transcendental K u) (a b c : K)
    (h : (u+algebraMap K E a)*algebraMap K E b + algebraMap K E c = 0) : c = 0 := by
  by_cases hb : b = 0
  · rw [hb,map_zero,mul_zero,zero_add] at h
    exact (algebraMap K E).injective (h.trans (map_zero _).symm)
  exfalso
  apply hu
  have he : u = algebraMap K E (-c/b-a) := by
    rw [map_sub,map_div₀,map_neg,eq_sub_iff_add_eq,eq_div_iff ((map_ne_zero_iff _
      (algebraMap K E).injective).mpr hb)]
    exact eq_neg_of_add_eq_zero_left h
  rw [he]
  exact isAlgebraic_algebraMap _

variable [CharZero E] {π : R →+* E} {x y Z V Y W : RTree}
variable {l m : Multiset RTree}

open Eliminate
variable {B N : (lower π (j-1))[X]}

theorem slope_completion (hj : 0 < j) (hm : B.Monic) (hd : B.natDegree = j) :
    Eliminate.L (2*j) (π ∘ p) (B.map (algebraMap (lower π (j-1)) E)) - π (p j)
      ∈ lower π (j-1) := by
  have he : (B.map (algebraMap (lower π (j-1)) E)).natDegree = j := by rw [natDegree_map,hd]
  rw [L_cut (he.trans_le (by omega : j ≤ 2*j)),he,Eliminate.L,
    Finset.sum_Ico_succ_top hj,coeff_map,show B.coeff j = 1 by simpa only [hd] using hm.coeff_natDegree,
    map_one,mul_one,Function.comp_apply,add_sub_right_comm,add_sub_cancel_right,coeff_map]
  apply sub_mem _ (B.coeff 0).property
  apply sum_mem
  intro k hk
  obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hk
  rw [coeff_map]
  exact mul_mem (lower_p π ha (by omega : k ≤ j-1)) (B.coeff k).property

theorem no_constant (hu : Transcendental (lower π (j-1)) (π (p j))) (hj : 0 < j)
    (hm : B.Monic) (hd : B.natDegree = j)
    (he : Eliminate.L (2*j) (π ∘ p) (mix (π (p j)) B N) = 0)
    (hr : (rem j B N).natDegree = 0) : rem j B N = 0 := by
  let H := lower π (j-1)
  let a := N.coeff j
  let b : H := ⟨_,slope_completion hj hm hd⟩
  let c := (rem j B N).coeff 0
  have hh : rem j B N = C c := eq_C_of_natDegree_eq_zero hr
  rw [split_mix j,hh,Polynomial.map_C,L_sub,L_mul,L_add,L_C,L_C] at he
  have hz : c = 0 := by
    apply trans_product hu a (b+a)
    rw [map_add]
    change (π (p j)+algebraMap H E a) * (Eliminate.L (2*j) (π ∘ p) (B.map (algebraMap H E)) -
      π (p j) + algebraMap H E a) + algebraMap H E c = 0
    unfold a c H at *
    linear_combination he
  rw [hh,hz,map_zero]
end StanleyM3.HFT.Half
end

end
