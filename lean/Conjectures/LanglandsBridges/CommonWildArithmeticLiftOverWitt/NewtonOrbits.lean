import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.ScalarObstructions

section WLOrbit

noncomputable section
open scoped Classical
namespace WL

/-! On a finite multiset stable under a power of Frobenius, a product
is a coboundary modulo p-th powers as soon as each orbit length is
divisible by p and the factors differ along an orbit by coboundaries. -/

namespace Difference

variable {L : Type} [Field L] {p : ℕ} {R : Subfield L} {t : L ≃+* L}

theorem mprod {ι : Type} (s : Multiset ι) (f : ι → L)
    (h : ∀ x ∈ s, Difference p R t (f x)) : Difference p R t (s.map f).prod := by
  apply Multiset.prod_induction (Difference p R t) _ (fun _ _ => mul) unit
  intro a ha
  obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp ha
  exact h x hx

open Function

theorem cycle_decomposition {ι : Type} (s : Multiset ι) (f : ι → ι) (hf : Injective f)
    (hs : s.map f = s) (a : ι) (ha : a ∈ s) (hper : a ∈ periodicPts f) :
    ∃ u v : Multiset ι, s = u+v ∧ v < s ∧ v.map f = v ∧
      u.card = minimalPeriod f a ∧ ∀ x ∈ u, ∃ i : ℕ, x = f^[i] a := by
  let n := minimalPeriod f a
  have hn : 0 < n := minimalPeriod_pos_of_mem_periodicPts hper
  let u := (Multiset.range n).map fun i => f^[i] a
  have nodup : u.Nodup := by
    refine Multiset.Nodup.map_on ?_ (Multiset.nodup_range n)
    exact fun i hi j hj => iterate_injOn_Iio_minimalPeriod
      (Multiset.mem_range.mp hi) (Multiset.mem_range.mp hj)
  have card : u.card = n := by simp [u]
  have aux (i : ℕ) : f^[i] a ∈ s := by
    induction i with
    | zero => exact ha
    | succ i ih =>
      rw [iterate_succ_apply',← hs]
      exact Multiset.mem_map.mpr ⟨_,ih,rfl⟩
  have hu : u ≤ s := by
    apply (Multiset.le_iff_subset nodup).mpr
    intro x hx
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
    exact aux i
  have he : u.map f = u := by
    refine Multiset.eq_of_le_of_card_le ?_ (by simp)
    apply (Multiset.le_iff_subset (nodup.map hf)).mpr
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hy
    rw [← iterate_succ_apply' f i a]
    rcases Nat.eq_or_lt_of_le (show i+1 ≤ n from Multiset.mem_range.mp hi) with h|h
    · have hn' : i.succ = n := h
      rw [hn', show f^[n] a = a from isPeriodicPt_minimalPeriod _ _]
      exact Multiset.mem_map.mpr ⟨0,Multiset.mem_range.mpr hn,rfl⟩
    · exact Multiset.mem_map.mpr ⟨i+1,Multiset.mem_range.mpr h,rfl⟩
  obtain ⟨v,ev⟩ := exists_add_of_le hu
  rw [ev,Multiset.map_add,he] at hs
  refine ⟨u,v,ev,?_,add_left_cancel hs,card,?_⟩
  · rw [ev]
    exact lt_add_of_pos_left v (pos_of_ne_zero (Multiset.card_pos.mp (card.symm ▸ hn)))
  · intro x hx
    obtain ⟨i,_,e⟩ := Multiset.mem_map.mp hx
    exact ⟨i,e.symm⟩

theorem by_orbits {ι : Type} (s : Multiset ι) (f : ι → ι) (hf : Injective f)
    (b : ι → L) (hs : s.map f = s)
    (hb : ∀ x ∈ s, b x ∈ R ∧ b x ≠ 0)
    (hr : ∀ x ∈ s, ∀ n : ℕ, Difference p R t (b (f^[n] x) / b x))
    (hper : ∀ x ∈ s, x ∈ periodicPts f ∧ p ∣ minimalPeriod f x) :
    Difference p R t (s.map b).prod := by
  induction s using Multiset.strongInductionOn with
  | _ s ih =>
    by_cases h : s = 0
    · rw [h,Multiset.map_zero,Multiset.prod_zero]
      exact unit
    obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero h
    obtain ⟨u,v,he,hlt,hv,hcard,hu⟩ := cycle_decomposition s f hf hs a ha (hper a ha).1
    have hsub : ∀ x ∈ v, x ∈ s := fun _ hx => Multiset.mem_of_le hlt.le hx
    have hv' := ih v hlt hv (fun x hx => hb x (hsub x hx))
      (fun x hx => hr x (hsub x hx)) (fun x hx => hper x (hsub x hx))
    rw [he,Multiset.map_add,Multiset.prod_add]
    refine mul ?_ hv'
    have hu' : Difference p R t (u.map fun x => b x / b a).prod := by
      apply mprod
      intro x hx
      obtain ⟨i,rfl⟩ := hu x hx
      exact hr a ha i
    rw [Multiset.prod_map_div,Multiset.map_const',Multiset.prod_replicate] at hu'
    have hp : p ∣ u.card := hcard.symm ▸ (hper a ha).2
    have hmul := hu'.mul (of_dvd (hb a ha).1 (hb a ha).2 hp)
    rwa [div_mul_cancel₀ _ (pow_ne_zero _ (hb a ha).2)] at hmul

end Difference

end WL

end

end WLOrbit

section WLNewton

noncomputable section
open scoped Classical
namespace WL

/-! Newton polygon calculation for the change of parameter.
The critical slope and the orbit test are related to the argument in
Liu, Theorem 4.5, as outlined in ProjectDXAI, Paper XXXIX, page 3,
and the community V221Part3WildInertiaDiscLifting. Here the calculation
is done directly in a valued field. -/

variable {F C κ Γ : Type} [Field F] [Field C] [Algebra F C]
    [Field κ] [LinearOrderedCommGroupWithZero Γ] {v : Valuation C Γ}
    {p q : ℕ} {σ : Gal(C/F)}

structure Scale (p q : ℕ) (σ : Gal(C/F)) (v : Valuation C Γ) (κ : Type)
    [Field κ] where
  qbig : 1 < q
  exponent : ∃ s : ℕ, 0 < s ∧ q = p^s
  rep : ∀ a : C, a ≠ 0 → ∃ b : C, σ b = b ∧ v b = v a
  red : C → κ
  sub : ∀ x y, v x ≤ 1 → v y ≤ 1 → red (x-y) = red x - red y
  pow : ∀ x, v x ≤ 1 → ∀ n : ℕ, red (x^n) = red x ^ n
  unit : ∀ x, v x = 1 → red x ≠ 0
  frob : ∀ x, v x ≤ 1 → ∀ n : ℕ, red ((σ^n) x) = (red x)^(q^n)

namespace Scale

theorem newton (v : Valuation C Γ) {Q : ℕ} (hQ : 1 < Q) {a b x : C}
    (h : v b ^ Q ≤ v a) (eq : x^Q - b^(Q-1)*x = a) :
    v x ^ Q = v a := by
  have hQ' : Q - 1 ≠ 0 := by omega
  have H : v x^(Q-1) * v x = v x^Q := by rw [← pow_succ,Nat.sub_add_cancel hQ.le]
  have B : v b^(Q-1) * v b = v b^Q := by rw [← pow_succ,Nat.sub_add_cancel hQ.le]
  by_cases hlt : v b < v x
  · have lt : v (b^(Q-1)*x) < v (x^Q) := by
      rw [map_mul,map_pow,map_pow,← H]
      exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt zero_le hQ')
        (lt_of_le_of_lt zero_le hlt)
    rw [← eq, v.map_sub_eq_of_lt_left lt,map_pow]
  have he : v a ≤ max (v x^Q) (v b^(Q-1)*v x) := by
    rw [← eq,← v.map_pow,← v.map_pow,← v.map_mul]
    exact v.map_sub _ _
  obtain hxb|hxb := (le_of_not_gt hlt).eq_or_lt
  · rw [hxb,B,max_self] at he
    rw [hxb]
    exact le_antisymm h he
  · have hb : 0 < v b := lt_of_le_of_lt zero_le hxb
    have lt : max (v x^Q) (v b^(Q-1)*v x) < v b^Q :=
      max_lt (pow_lt_pow_left₀ hxb zero_le (by omega))
        (B ▸ mul_lt_mul_of_pos_left hxb (pow_pos hb (Q-1)))
    exact absurd (h.trans he) (not_le.mpr lt)

theorem fixpow {b : C} (hb : σ b = b) (n : ℕ) : (σ^n) b = b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',AlgEquiv.mul_apply,ih,hb]

variable (D : Scale p q σ v κ)
include D

theorem coefficient [IsAlgClosed C] {a : C} (ha : a ≠ 0) (n : ℕ) :
    ∃ b : C, σ b = b ∧ v b ^ (q^n) = v a := by
  have hq := pow_pos (Nat.zero_lt_of_lt D.qbig) n
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq a hq
  have h0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hq.ne'] at hx
    exact ha hx.symm
  obtain ⟨b,hb,he⟩ := D.rep x h0
  exact ⟨b,hb, by rw [he,← map_pow,hx]⟩

theorem orbit_divides [Fact p.Prime] [CharP κ p] {n : ℕ} (hn : 0 < n) {a b x : C}
    (ha : a ≠ 0) (hσ : (σ^n) a = a) (hb : σ b = b)
    (hv : v b ^ (q^n) = v a) (hx : x^(q^n) - b^(q^n-1)*x = a)
    (d : ℕ) (hd : ((σ^n)^d) x = x) : p ∣ d := by
  let Q := q^n
  have hQ : 1 < Q := one_lt_pow₀ D.qbig hn.ne'
  have hva : v a ≠ 0 := (map_ne_zero v).mpr ha
  have hvb : v b ≠ 0 := by
    intro e
    rw [e,zero_pow (show q^n ≠ 0 from (lt_trans Nat.zero_lt_one hQ).ne')] at hv
    exact hva hv.symm
  have hb0 : b ≠ 0 := (map_ne_zero v).mp hvb
  have hvx : v x = v b :=
    (pow_left_inj₀ zero_le zero_le (show Q ≠ 0 by omega)).mp
      ((newton v hQ hv.le hx).trans hv.symm)
  let y := x/b
  let z := a/b^Q
  have hy : v y = 1 := by rw [show y = x/b from rfl,v.map_div,hvx,div_self hvb]
  have hz : v z = 1 := by
    unfold z Q
    rw [v.map_div,map_pow,hv,div_self hva]
  have eq : y^Q - y = z := by
    have aux : b^Q = b^(Q-1)*b := by rw [← pow_succ,Nat.sub_add_cancel hQ.le]
    unfold y z
    rw [div_pow,← hx]
    field_simp
    rw [aux]
    ring
  have he : D.red ((σ^n) y) = D.red y + D.red z := by
    rw [D.frob _ hy.le, ← eq, D.sub _ _ (by rw [map_pow,hy,one_pow]) hy.le, D.pow _ hy.le]
    dsimp only [Q]
    abel
  have hz' : (σ^n) z = z := by unfold z; rw [map_div₀,hσ,map_pow,fixpow hb]
  have H (m : ℕ) : D.red (((σ^n)^m) y) = D.red y + (m:κ)*D.red z := by
    have H' (i : ℕ) : D.red (((σ^n)^i) y) = D.red y ^ (Q^i) := by
      rw [← pow_mul, D.frob _ hy.le, pow_mul]
    rw [H']
    have hy' : D.red y ^ Q = D.red y + D.red z := (D.frob _ hy.le n).symm.trans he
    have hzq : D.red z ^ Q = D.red z := (D.frob _ hz.le n).symm.trans (congrArg D.red hz')
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ,pow_mul,ih]
      obtain ⟨l,_,hl⟩ := D.exponent
      have hq : Q = p^(l*n) := by unfold Q; rw [hl,pow_mul]
      let fs := iterateFrobenius κ p (l*n)
      have hs (u : κ) : fs u = u^Q := by rw [hq]; rfl
      rw [← hs,map_add,map_mul,map_natCast,hs,hs,hy',hzq,Nat.cast_succ]
      ring
  have hdy : ((σ^n)^d) y = y := by
    unfold y
    rw [map_div₀,hd,← pow_mul,fixpow hb]
  have h := H d
  rw [hdy] at h
  exact (CharP.cast_eq_zero_iff κ p d).mp
    ((mul_eq_zero.mp (add_eq_left.mp h.symm)).resolve_right (D.unit _ hz))
end Scale

end WL

end

end WLNewton

section WLLinearFactors

noncomputable section
open scoped Classical
namespace WL

open Polynomial

/-! Linear factors of the pullback by a shifted power, with multiplicities. -/

variable {C L F : Type} [Field C] [Field L] [Field F] [Algebra F C]
  {R : Subfield L} {t : L ≃+* L} {ι : C →+* L} {y : L} {σ : Gal(C/F)}
  {p Q : ℕ}

structure Line (ι : C →+* L) (R : Subfield L) (y : L) (t : L ≃+* L) (σ : Gal(C/F)) : Prop where
  constants : ∀ a, ι a ∈ R
  variable_mem : y ∈ R
  free : ∀ a, y ≠ ι a
  fixed : t y = y
  scalar : ∀ a, t (ι a) = ι (σ a)

def fiberPoly (Q : ℕ) (b a : C) : Polynomial C :=
  X^Q - (Polynomial.C (b^(Q-1)) * X + Polynomial.C a)

theorem fiberPoly_monic (b a : C) (hQ : 1 < Q) : (fiberPoly Q b a).Monic := by
  apply monic_X_pow_sub
  exact degree_add_le _ _ |>.trans_lt (max_lt
    ((degree_C_mul_X_le _).trans_lt (WithBot.coe_lt_coe.mpr hQ))
    (degree_C_le.trans_lt (by exact_mod_cast (Nat.zero_lt_of_lt hQ))))

theorem fiberPoly_root {b a x : C} (hQ : 1 < Q) (hx : x ∈ (fiberPoly Q b a).roots) :
    x^Q - b^(Q-1)*x = a := by
  have h := (mem_roots (fiberPoly_monic b a hQ).ne_zero).mp hx
  simp only [IsRoot.def,fiberPoly,eval_sub,eval_pow,eval_X,eval_add,eval_mul,eval_C] at h
  rw [sub_eq_zero.mp h, add_sub_cancel_left]

theorem fiberPoly_map [IsAlgClosed C] (Q : ℕ) {b a : C} (hb : σ b = b) (ha : σ a = a) :
    (fiberPoly Q b a).roots.map σ = (fiberPoly Q b a).roots := by
  let P := fiberPoly Q b a
  have e : P.map σ.toRingHom = P := by
    simp only [P,fiberPoly,Polynomial.map_sub,Polynomial.map_pow,map_X,
      Polynomial.map_add,Polynomial.map_mul,map_C]
    simp [hb,ha]
  exact ((IsAlgClosed.splits P).roots_map σ.toRingHom).symm.trans (congrArg roots e)

theorem fiberPoly_prod [IsAlgClosed C] (ι : C →+* L) (y : L) (b a : C) (hQ : 1 < Q) :
    y^Q - ι b^(Q-1)*y - ι a = ((fiberPoly Q b a).roots.map (fun x => y - ι x)).prod := by
  let P := fiberPoly Q b a
  have e : P.eval₂ ι y = y^Q - ι b^(Q-1)*y - ι a := by
    simp only [P,fiberPoly,eval₂_sub,eval₂_pow,eval₂_X,eval₂_mul,eval₂_C,
      map_pow,sub_add_eq_sub_sub]
  rw [← e]
  conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots_of_monic (fiberPoly_monic b a hQ)]
  rw [eval₂_multiset_prod, Multiset.map_map]
  simp [P]

namespace Line

theorem shift_ratio (d : Line ι R y t σ) (p : ℕ) (a : C) (n : ℕ) :
    Difference p R t ((y - ι ((σ^n) a)) / (y - ι a)) := by
  induction n with
  | zero =>
    rw [pow_zero,AlgEquiv.one_apply,div_self (sub_ne_zero.mpr (d.free a))]
    exact Difference.unit
  | succ n ih =>
    have z := Difference.ratio (p := p) (t := t)
      (R.sub_mem d.variable_mem (d.constants ((σ^n) a)))
      (sub_ne_zero.mpr (d.free _))
    rw [map_sub,d.fixed,d.scalar] at z
    have h := z.inv.mul ih
    rw [inv_div,div_mul_div_cancel₀ (sub_ne_zero.mpr (d.free _))] at h
    rw [pow_succ', AlgEquiv.mul_apply]
    exact h

theorem critical [IsAlgClosed C] [Algebra.IsAlgebraic F C]
    {κ Γ : Type} [Field κ] [Fact p.Prime] [CharP κ p]
    [LinearOrderedCommGroupWithZero Γ] {v : Valuation C Γ}
    {q d n : ℕ} (hd : 0 < d) (hn : 0 < n) (line : Line ι R y t (σ^d))
    (D : Scale p q σ v κ) {a b : C} (ha : a ≠ 0) (hfix : (σ^(d*n)) a = a)
    (hb : σ b = b) (hv : v b ^ (q^(d*n)) = v a) :
    Difference p R t (y^(q^(d*n)) - ι b^(q^(d*n)-1)*y - ι a) := by
  have hn' := Nat.mul_pos hd hn
  have hQ := one_lt_pow₀ D.qbig hn'.ne'
  rw [fiberPoly_prod ι y b a hQ]
  let τ := σ^(d*n)
  have hm := fiberPoly_map (q^(d*n)) (Scale.fixpow hb (d*n)) hfix
  apply Difference.by_orbits _ τ τ.injective _ hm
  · intro x _
    exact ⟨R.sub_mem line.variable_mem (line.constants x),sub_ne_zero.mpr (line.free _)⟩
  · intro x _ i
    rw [← AlgEquiv.coe_pow]
    unfold τ
    rw [pow_mul,← pow_mul (σ^d)]
    exact line.shift_ratio _ _ _
  · intro x hx
    have hper : x ∈ Function.periodicPts τ := by
      obtain ⟨m,hm',he⟩ := PL.Kum.period τ x
      rw [AlgEquiv.coe_pow] at he
      exact Function.mk_mem_periodicPts hm' he
    refine ⟨hper, D.orbit_divides hn' ha hfix hb hv (fiberPoly_root hQ hx) _ ?_⟩
    rw [AlgEquiv.coe_pow]
    exact Function.isPeriodicPt_minimalPeriod τ x

end Line

end WL

end

end WLLinearFactors

section WLChanges

noncomputable section
open scoped Classical
namespace WL

/-! An admissible change of the parameter acts trivially on constants.
We record the properties needed for composing finitely many changes. -/

variable {C L F Γ : Type} [Field C] [Field L] [Field F] [Algebra F C]
    [LinearOrderedCommGroupWithZero Γ]
    {ι : C →+* L} {R : Subfield L} {y : L} {t : L ≃+* L} {σ : Gal(C/F)}
    {v : Valuation C Γ} {q d e p : ℕ} {allow : (L ≃+* L) → Prop}

structure Changes (ι : C →+* L) (R : Subfield L) (t : L ≃+* L)
    (allow : (L ≃+* L) → Prop) : Prop where
  refl : allow (RingEquiv.refl L)
  compose : ∀ {S T}, allow S → allow T → allow (S.trans T)
  coe : ∀ {S}, allow S → ∀ a : C, S (ι a) = ι a
  maps : ∀ {S}, allow S → ∀ x ∈ R, S x ∈ R
  comm : ∀ {S}, allow S → ∀ x ∈ R, S (t x) = t (S x)

def CanShift (v : Valuation C Γ) (σ : Gal(C/F)) (q d e : ℕ)
    (ι : C →+* L) (y : L) (strict : Prop) (allow : (L ≃+* L) → Prop) : Prop :=
  ∀ (n : ℕ), 0 < n → e ∣ n → ∀ b : C, σ b = b → v b ≤ 1 → (strict → v b < 1) →
    ∃ S : L ≃+* L, allow S ∧ S y = y ^ (q^(d*n)) - ι b ^ (q^(d*n)-1) * y

namespace Changes

theorem preserve (A : Changes ι R t allow) {S} (hS : allow S)
    {x : L} (h : Difference p R t x) : Difference p R t (S x) :=
  h.map S (A.maps hS) (A.comm hS)

theorem common_period [Algebra.IsAlgebraic F C] (σ : Gal(C/F)) (d : ℕ) (e : ℕ) (he : 0 < e)
    (s : Finset C) :
    ∃ n : ℕ, 0 < n ∧ e ∣ n ∧ ∀ a ∈ s, (σ^(d*n)) a = a := by
  choose m hm h using fun a => PL.Kum.period (σ^d) a
  refine ⟨e * ∏ a ∈ s, m a,
    Nat.mul_pos he (Finset.prod_pos fun a _ => hm a),dvd_mul_right _ _,fun a ha => ?_⟩
  have hd : m a ∣ e * ∏ a ∈ s, m a :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem m ha) _
  rw [pow_mul]
  obtain ⟨u,hu⟩ := hd
  rw [hu,pow_mul]
  exact Scale.fixpow (h a) _

theorem fewer_values {s u : Finset C} {Q : ℕ} (hQ : Q ≠ 0)
    {c : C} (hc : c ∈ s) (hu : ∀ z ∈ u, ∃ a ∈ s, v a ≠ v c ∧ v z ^ Q = v a) :
    (u.image v).card < (s.image v).card := by
  let f := fun w : Γ => w^Q
  have hi : Function.Injective f := fun _ _ h =>
    (pow_left_inj₀ zero_le zero_le hQ).mp h
  have hsub : (u.image v).image f ⊆ s.image v := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨a,ha,_,he⟩ := hu z hz
    exact Finset.mem_image.mpr ⟨a,ha,he.symm⟩
  rw [← Finset.card_image_of_injective (u.image v) hi]
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset hsub).mpr ⟨v c,Finset.mem_image_of_mem _ hc,?_⟩
  intro hn
  obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hn
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨a,_,hne,he'⟩ := hu z hz
  exact hne (he'.symm.trans he)

theorem after_factorization [IsAlgClosed C] (A : Changes ι R t allow)
    {S T : L ≃+* L} (hS : allow S) {b a : C} {Q : ℕ} (hQ : 1 < Q)
    (he : S y = y^Q - ι b^(Q-1) * y)
    (h : ∀ x ∈ (fiberPoly Q b a).roots, Difference p R t (T (y - ι x))) :
    Difference p R t ((S.trans T) (y - ι a)) := by
  rw [RingEquiv.trans_apply,map_sub,he,A.coe hS,fiberPoly_prod ι y b a hQ,
      map_multiset_prod,Multiset.map_map]
  exact Difference.mprod _ _ h

end Changes

end WL

end

end WLChanges

section WLSweep

noncomputable section
open scoped Classical
namespace WL

/-! Descent on the finite set of distinct values on the support.
At a minimum the critical calculation handles the whole fibre.
All other values have a unique new value, whose Q-th power is the old one. -/

variable {C L F Γ κ : Type} [Field C] [Field L] [Field F] [Algebra F C]
    [LinearOrderedCommGroupWithZero Γ] [Field κ]
    {ι : C →+* L} {R : Subfield L} {y : L} {t : L ≃+* L} {σ : Gal(C/F)}
    {v : Valuation C Γ} {q d e p : ℕ} {allow : (L ≃+* L) → Prop} {strict : Prop}

namespace Changes

variable [IsAlgClosed C] [Algebra.IsAlgebraic F C] [Fact p.Prime] [CharP κ p]

theorem sweep_bound (A : Changes ι R t allow) (D : Scale p q σ v κ)
    (hd : 0 < d) (he : 0 < e) (line : Line ι R y t (σ^d))
    (shift : CanShift v σ q d e ι y strict allow)
    (l : ℕ) (s : Finset C) (hsize : (s.image v).card < l)
    (hzero : ∀ x ∈ s, x ≠ 0) (hu : strict → ∀ x ∈ s, v x ≠ 1) :
    ∃ (S : L ≃+* L) (w : Finset C), allow S ∧ (∀ x ∈ w, 1 < v x) ∧
      (strict → (∀ x ∈ s, v x < 1) → w = ∅) ∧
      ∀ T : L ≃+* L, allow T → (∀ x ∈ w, Difference p R t (T (y - ι x))) →
        ∀ x ∈ s, Difference p R t ((S.trans T) (y - ι x)) := by
  induction l generalizing s with
  | zero => exact absurd hsize (Nat.not_lt_zero _)
  | succ l ih =>
    by_cases hbase : ∀ x ∈ s, 1 < v x
    · refine ⟨_,s,A.refl,hbase,fun _ h => ?_,fun _ _ h => h⟩
      exact Finset.eq_empty_iff_forall_notMem.mpr fun x hx => (hbase x hx).not_gt (h x hx)
    push Not at hbase
    obtain ⟨a,ha,hva⟩ := hbase
    obtain ⟨c,hc,hmin⟩ := s.exists_min_image v ⟨a,ha⟩
    have hvc := (hmin a ha).trans hva
    obtain ⟨n,hn,hen,hfix⟩ := common_period σ d e he s
    let Q := q^(d*n)
    have hQ : 1 < Q := one_lt_pow₀ D.qbig (Nat.mul_pos hd hn).ne'
    have hQ0 : Q ≠ 0 := (Nat.zero_lt_of_lt hQ).ne'
    obtain ⟨b,hb,hvb⟩ := D.coefficient (hzero c hc) (d*n)
    have hb1 : v b ≤ 1 := le_of_pow_le_pow_left₀ hQ0 zero_le
      ((hvb.trans_le hvc).trans_eq (one_pow Q).symm)
    have hb2 (hst : strict) : v b < 1 := by
      apply lt_of_le_of_ne hb1
      intro eq
      exact hu hst c hc (hvb.symm.trans (by rw [eq,one_pow]))
    obtain ⟨S,hS,eS⟩ := shift n hn hen b hb hb1 hb2
    let u := (s.filter fun x => v x ≠ v c).biUnion fun x => (fiberPoly Q b x).roots.toFinset
    have desc (z : C) (hz : z ∈ u) : ∃ x ∈ s, v x ≠ v c ∧ v z ^ Q = v x := by
      obtain ⟨x,hx,hz'⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨hx,hnc⟩ := Finset.mem_filter.mp hx
      exact ⟨x,hx,hnc,Scale.newton v hQ (hvb.trans_le (hmin x hx))
        (fiberPoly_root hQ (Multiset.mem_toFinset.mp hz'))⟩
    have hsm : (u.image v).card < l :=
      lt_of_lt_of_le (fewer_values hQ0 hc desc) (Nat.lt_succ_iff.mp hsize)
    have nz (z : C) (hz : z ∈ u) : z ≠ 0 := by
      obtain ⟨x,hx,_,heq⟩ := desc z hz
      rintro rfl
      rw [map_zero,zero_pow hQ0] at heq
      exact (map_ne_zero v).mpr (hzero x hx) heq.symm
    have nu (hst : strict) (z : C) (hz : z ∈ u) : v z ≠ 1 := by
      obtain ⟨x,hx,_,heq⟩ := desc z hz
      intro eq
      exact hu hst x hx (heq.symm.trans (by rw [eq,one_pow]))
    obtain ⟨S',w,hS',hw,hemp,hind⟩ := ih u hsm nz nu
    refine ⟨S.trans S',w,A.compose hS hS',hw,?_,fun T hT h x hx => ?_⟩
    · refine fun st h => hemp st (fun z hz => ?_)
      obtain ⟨x,hx,_,heq⟩ := desc z hz
      exact lt_of_not_ge fun h' => (h x hx).not_ge (heq ▸ one_le_pow₀ h')
    have ht := A.compose hS' hT
    by_cases hh : v x = v c
    · have hcrit := line.critical hd hn D (hzero x hx) (hfix x hx) hb (hvb.trans hh.symm)
      change Difference p R t ((S'.trans T) (S (y - ι x)))
      rw [map_sub,eS,A.coe hS]
      exact A.preserve ht hcrit
    · apply A.after_factorization (T := S'.trans T) hS hQ eS
      intro z hz
      exact hind T hT h z (Finset.mem_biUnion.mpr
        ⟨x,Finset.mem_filter.mpr ⟨hx,hh⟩,Multiset.mem_toFinset.mpr hz⟩)

theorem sweep (A : Changes ι R t allow) (D : Scale p q σ v κ)
    (hd : 0 < d) (he : 0 < e) (line : Line ι R y t (σ^d))
    (shift : CanShift v σ q d e ι y strict allow) (s : Finset C)
    (hzero : ∀ x ∈ s, x ≠ 0) (hu : strict → ∀ x ∈ s, v x ≠ 1) :
    ∃ (S : L ≃+* L) (w : Finset C), allow S ∧ (∀ x ∈ w, 1 < v x) ∧
      (strict → (∀ x ∈ s, v x < 1) → w = ∅) ∧
      ∀ T : L ≃+* L, allow T → (∀ x ∈ w, Difference p R t (T (y - ι x))) →
        ∀ x ∈ s, Difference p R t ((S.trans T) (y - ι x)) := by
  exact A.sweep_bound D hd he line shift _ s (Nat.lt_succ_self _) hzero hu

end Changes

end WL

end

end WLSweep

section WLPowerChange

noncomputable section
open scoped Classical
namespace WL

/-! Start with a power substitution to dispose of the zero section.
For support of value greater than one, use the inverse coordinate. -/

variable {C L F Γ κ : Type} [Field C] [Field L] [Field F] [Algebra F C]
    [LinearOrderedCommGroupWithZero Γ] [Field κ]
    {ι : C →+* L} {R : Subfield L} {y : L} {t : L ≃+* L} {σ : Gal(C/F)}
    {v : Valuation C Γ} {q d e p : ℕ} {allow : (L ≃+* L) → Prop} {strict : Prop}

namespace Line

theorem inv (l : Line ι R y t σ) : Line ι R y⁻¹ t σ := by
  refine ⟨l.constants,R.inv_mem l.variable_mem,fun a h => ?_,?_,l.scalar⟩
  · exact l.free a⁻¹ (by rw [map_inv₀,← h,inv_inv])
  · rw [map_inv₀,l.fixed]

theorem nonzero (l : Line ι R y t σ) : y ≠ 0 := by
  simpa only [map_zero] using l.free 0

theorem constant [IsAlgClosed C] [Fact p.Prime] (l : Line ι R y t σ)
    {x : C} (hx : x ≠ 0) : Difference p R t (ι x) := by
  obtain ⟨b,rfl⟩ := IsAlgClosed.exists_pow_nat_eq x (Fact.out : p.Prime).pos
  rw [map_pow]
  exact Difference.power (l.constants _) ((map_ne_zero_iff _ ι.injective).mpr
    (fun hb => hx (by rw [hb,zero_pow (Fact.out : p.Prime).ne_zero])))

end Line

namespace Changes

variable [IsAlgClosed C] [Algebra.IsAlgebraic F C] [Fact p.Prime] [CharP κ p]

omit [Algebra.IsAlgebraic F C] [Fact p.Prime] [CharP κ p] in
theorem power_start (A : Changes ι R t allow) (D : Scale p q σ v κ) (hd : 0 < d)
    (he : 0 < e) (line : Line ι R y t (σ^d)) (shift : CanShift v σ q d e ι y strict allow)
    (s : Finset C) :
    ∃ (S : L ≃+* L) (w : Finset C), allow S ∧ (∀ x ∈ w, x ≠ 0) ∧
      ((∀ x ∈ s, v x < 1) → ∀ z ∈ w, v z < 1) ∧
      ∀ T : L ≃+* L, allow T → (∀ x ∈ w, Difference p R t (T (y - ι x))) →
        ∀ x ∈ s, Difference p R t ((S.trans T) (y - ι x)) := by
  let Q := q ^ (d*e)
  have hQ : 1 < Q := one_lt_pow₀ D.qbig (Nat.mul_pos hd he).ne'
  have hQ0 : Q ≠ 0 := (Nat.zero_lt_of_lt hQ).ne'
  have hdvd : p ∣ Q := by
    obtain ⟨m,hm,h⟩ := D.exponent
    unfold Q
    rw [h, ← pow_mul]
    exact dvd_pow_self p (Nat.mul_pos hm (Nat.mul_pos hd he)).ne'
  obtain ⟨S,hS,eS⟩ := shift e he (dvd_refl e) 0 (map_zero _) (by simp) (by simp)
  let w := (s.erase 0).biUnion fun x => (fiberPoly Q 0 x).roots.toFinset
  have comp (z : C) (hz : z ∈ w) : ∃ x ∈ s, x ≠ 0 ∧ v z ^ Q = v x := by
    obtain ⟨x,hx,hz'⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hx0,hx⟩ := Finset.mem_erase.mp hx
    refine ⟨x,hx,hx0,Scale.newton v hQ ?_ (fiberPoly_root hQ (Multiset.mem_toFinset.mp hz'))⟩
    rw [map_zero,zero_pow hQ0]
    exact zero_le
  refine ⟨S,w,hS,?_,?_,fun T hT h x hx => ?_⟩
  · intro z hz
    obtain ⟨x,_,hx0,hz'⟩ := comp z hz
    intro h
    rw [h,map_zero,zero_pow hQ0] at hz'
    exact (map_ne_zero v).mpr hx0 hz'.symm
  · intro h z hz
    obtain ⟨x,hx,_,hz'⟩ := comp z hz
    exact lt_of_not_ge fun hge => (h x hx).not_ge (hz' ▸ one_le_pow₀ hge)
  · by_cases heq : x = 0
    · change Difference p R t (T (S (y - ι x)))
      rw [heq,map_zero,sub_zero,eS,map_zero,zero_pow (show Q-1 ≠ 0 by omega),zero_mul,sub_zero]
      exact A.preserve hT (Difference.of_dvd line.variable_mem line.nonzero hdvd)
    · apply A.after_factorization hS hQ eS
      intro z hz
      exact h z (Finset.mem_biUnion.mpr
        ⟨x,Finset.mem_erase.mpr ⟨heq,hx⟩,Multiset.mem_toFinset.mpr hz⟩)

theorem small_factors (A : Changes ι R t allow) (D : Scale p q σ v κ) (hd : 0 < d)
    (he : 0 < e) (line : Line ι R y t (σ^d)) (shift : CanShift v σ q d e ι y True allow)
    (s : Finset C) (hs : ∀ x ∈ s, v x < 1) :
    ∃ S : L ≃+* L, allow S ∧ ∀ x ∈ s, Difference p R t (S (y - ι x)) := by
  obtain ⟨S,u,hS,hu,hu',h⟩ := A.power_start D hd he line shift s
  obtain ⟨T,w,hT,_,hw,h'⟩ := A.sweep D hd he line shift u hu
    (fun _ x hx => (hu' hs x hx).ne)
  have hw' := hw trivial (hu' hs)
  subst w
  exact ⟨S.trans T,A.compose hS hT,h T hT (h' _ A.refl (by simp))⟩

theorem large_factors (A : Changes ι R t allow) (D : Scale p q σ v κ) (hd : 0 < d)
    (he : 0 < e) (line : Line ι R y t (σ^d)) (shift : CanShift v σ q d e ι y⁻¹ True allow)
    (s : Finset C) (hs : ∀ x ∈ s, 1 < v x) :
    ∃ S : L ≃+* L, allow S ∧ ∀ x ∈ s, Difference p R t (S (y - ι x)) := by
  let z := insert 0 (s.image (fun x => x⁻¹))
  have hz (a) (ha : a ∈ z) : v a < 1 := by
    rcases Finset.mem_insert.mp ha with rfl|h
    · simp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ (hs x hx)
  obtain ⟨S,hS,h⟩ := A.small_factors D hd he line.inv shift z hz
  have invy := h 0 (Finset.mem_insert_self _ _)
  rw [map_zero,sub_zero] at invy
  refine ⟨S,hS,fun x hx => ?_⟩
  have h0 : x ≠ 0 := by
    intro e
    have he' := hs x hx
    rw [e,map_zero] at he'
    exact not_lt_of_ge zero_le_one he'
  have hinv := h x⁻¹ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))
  have expr : y - ι x = ι (-x) * (y⁻¹ - ι x⁻¹) / y⁻¹ := by
    have := (map_ne_zero_iff _ ι.injective).mpr h0
    have := line.nonzero
    rw [map_inv₀,map_neg]
    field_simp
    ring
  rw [expr,map_div₀,map_mul,A.coe hS]
  exact ((line.constant (neg_ne_zero.mpr h0)).mul hinv).div invy

theorem linear_factors (A : Changes ι R t allow) (D : Scale p q σ v κ) (hd : 0 < d)
    (he : 0 < e) (line : Line ι R y t (σ^d)) (shift : CanShift v σ q d e ι y False allow)
    (rev : CanShift v σ q d e ι y⁻¹ True allow) (s : Finset C) :
    ∃ S : L ≃+* L, allow S ∧ ∀ x ∈ s, Difference p R t (S (y - ι x)) := by
  obtain ⟨S,u,hS,hu,_,h⟩ := A.power_start D hd he line shift s
  obtain ⟨T,w,hT,hw,_,h'⟩ := A.sweep D hd he line shift u hu False.elim
  obtain ⟨P,hP,h''⟩ := A.large_factors D hd he line rev w hw
  exact ⟨S.trans (T.trans P),A.compose hS (A.compose hT hP),
    h _ (A.compose hT hP) (h' P hP h'')⟩

end Changes

end WL

end

end WLPowerChange

section WLRationalDifference

noncomputable section
open scoped Classical
namespace WL

/-! Clear the finitely many numerator and denominator supports all at
once, keeping track of the geometric rational subfield. -/

open Polynomial IntermediateField

variable {C L F Γ κ : Type} [Field C] [Field L] [Field F] [Algebra F C]
    [LinearOrderedCommGroupWithZero Γ] [Field κ]
    {ι : C →+* L} {R : Subfield L} {y : L} {t : L ≃+* L} {σ : Gal(C/F)}
    {v : Valuation C Γ} {q d e p : ℕ} {allow : (L ≃+* L) → Prop}

def RationalLine (ι : C →+* L) (R : Subfield L) (y : L) : Prop :=
  ∀ x ∈ R, ∃ f g : Polynomial C, x = f.eval₂ ι y / g.eval₂ ι y

theorem rational_simple [Algebra C L] (y : L) :
    RationalLine (algebraMap C L) (C⟮y⟯).toSubfield y := by
  intro x hx
  exact (IntermediateField.mem_adjoin_simple_iff C x).mp hx

namespace Changes

variable [IsAlgClosed C] [Fact p.Prime]

theorem polynomial_factors (A : Changes ι R t allow) (line : Line ι R y t σ)
    (P : Polynomial C) (hp : P.eval₂ ι y ≠ 0) {S} (hS : allow S)
    (h : ∀ a ∈ P.roots, Difference p R t (S (y - ι a))) :
    Difference p R t (S (P.eval₂ ι y)) := by
  have hne : P ≠ 0 := fun e => hp (by rw [e,eval₂_zero])
  have he : P.eval₂ ι y = ι P.leadingCoeff * (P.roots.map fun a => y - ι a).prod := by
    conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
    rw [eval₂_mul,eval₂_C,eval₂_multiset_prod,Multiset.map_map]
    simp
  rw [he,map_mul,A.coe hS,map_multiset_prod,Multiset.map_map]
  exact (line.constant (leadingCoeff_ne_zero.mpr hne)).mul (Difference.mprod _ _ h)

theorem support (A : Changes ι R t allow) (line : Line ι R y t σ)
    (rat : RationalLine ι R y) (p : ℕ) [Fact p.Prime] (x : L) (hx : x ∈ R) (hn : x ≠ 0) :
    ∃ s : Finset C, ∀ S, allow S → (∀ a ∈ s, Difference p R t (S (y - ι a))) →
      Difference p R t (S x) := by
  obtain ⟨f,g,e⟩ := rat x hx
  have hf : f.eval₂ ι y ≠ 0 := fun h => hn (by rw [e,h,zero_div])
  have hg : g.eval₂ ι y ≠ 0 := fun h => hn (by rw [e,h,div_zero])
  refine ⟨f.roots.toFinset ∪ g.roots.toFinset,fun S hS h => ?_⟩
  rw [e,map_div₀]
  exact (A.polynomial_factors line f hf hS
    (fun a ha => h a (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ha)))).div
    (A.polynomial_factors line g hg hS
      (fun a ha => h a (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ha))))

theorem rational [Algebra.IsAlgebraic F C] [CharP κ p]
    (A : Changes ι R t allow) (D : Scale p q σ v κ) (hd : 0 < d)
    (he : 0 < e) (line : Line ι R y t (σ^d)) (rat : RationalLine ι R y)
    (shift : CanShift v σ q d e ι y False allow)
    (rev : CanShift v σ q d e ι y⁻¹ True allow)
    {I : Type} [Finite I] (a : I → L) (ha : ∀ i, a i ∈ R) (ha0 : ∀ i, a i ≠ 0) :
    ∃ S : L ≃+* L, allow S ∧ ∀ i, Difference p R t (S (a i)) := by
  let _ := Fintype.ofFinite I
  choose s hs using fun i => A.support line rat p (a i) (ha i) (ha0 i)
  obtain ⟨S,hS,h⟩ := A.linear_factors D hd he line shift rev (Finset.univ.biUnion s)
  exact ⟨S,hS,fun i => hs i S hS fun z hz =>
    h z (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hz⟩)⟩

end Changes

end WL

end

end WLRationalDifference
