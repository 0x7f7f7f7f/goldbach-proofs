import Mathlib

section
open scoped Classical in
private theorem hcb3p0 : ((∀ (F:Type) [Field F] (n r:ℕ)
 (H:(Fin r → F) →ₗ[F] Matrix (Fin n) (Fin n) F)
 (x:Fin r → F) (U:Matrix (Fin n) (Fin n) F),
 Function.Injective H → (∀ y i j,i≠j → H y i j=0) →
 (∀ i j, j ≤ i → U i j = 0) →
 IsNilpotent (H x+U) → x=0)) := by
  classical
  intro F _ n r H x U hi hH hU hnil
  let M := H x + U
  have hup : M.IsUpperTriangular := by
    intro i j h
    change j < i at h
    simp [M,hH x i j h.ne',hU i j h.le]
  have hp (k:ℕ) (i:Fin n) : (M^k) i i = (M i i)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,Matrix.mul_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ i),ih,pow_succ]
      intro j _ hji
      rcases lt_or_gt_of_ne hji with hj|hj
      · exact mul_eq_zero_of_left (hup.pow k (i:=i) (j:=j) hj) _
      · exact mul_eq_zero_of_right _ (hup (i:=j) (j:=i) hj)
  obtain ⟨k,hk⟩ := hnil
  change M^k = 0 at hk
  apply hi
  rw [map_zero]
  ext i j
  by_cases h : i=j
  · subst j
    have hm : (M i i)^k=0 := by rw [← hp,hk]; rfl
    have hz := eq_zero_of_pow_eq_zero hm
    simpa [M,hU] using hz
  · exact hH _ _ _ h
end

section
open scoped Classical in
private theorem hcb3p1 : ((∀ (F:Type) [Field F] (n:ℕ)
 (E:Matrix (Fin n) (Fin n) F) (w:Fin n → ℤ),
 (∀ i j,E i j≠0 → w j<w i) →
 E^n=0 ∧ ∃ P:Matrix (Fin n) (Fin n) (Polynomial F),
 P.map (Polynomial.eval 0)=0 ∧ ∀ t:F,t≠0 →
 Matrix.diagonal (fun i => t^w i)*E*Matrix.diagonal (fun i => t^(-w i))=
   P.map (Polynomial.eval t))) := by
  classical
  intro F _ n E w hw
  let S (i:Fin n) := Finset.univ.filter fun t => w t < w i
  have count (k:ℕ) (i j:Fin n) (h:(E^k) i j≠0) : k≤(S i).card := by
    induction k generalizing i with
    | zero => omega
    | succ k ih =>
      rw [pow_succ', Matrix.mul_apply] at h
      obtain ⟨t,_,ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have hti := hw i t (left_ne_zero_of_mul ht)
      have hsub : S t ⊂ S i := by
        refine ⟨fun u hu => ?_,fun hbad => ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hu).2 hti⟩
        · have hh := hbad (show t ∈ S i from Finset.mem_filter.mpr ⟨Finset.mem_univ _,hti⟩)
          exact lt_irrefl _ (Finset.mem_filter.mp hh).2
      exact Nat.succ_le_of_lt ((ih t (right_ne_zero_of_mul ht)).trans_lt (Finset.card_lt_card hsub))
  constructor
  · ext i j
    by_contra h
    have hh := count n i j h
    have hsub : S i ⊂ Finset.univ := by
      apply Finset.ssubset_univ_iff.mpr
      intro hi
      have hmem : i∈S i := hi.symm ▸ Finset.mem_univ _
      exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
    have hlt : (S i).card < n := by simpa using Finset.card_lt_card hsub
    exact Nat.not_lt_of_le hh hlt
  · let P : Matrix (Fin n) (Fin n) (Polynomial F) :=
      Matrix.of fun i j => Polynomial.C (E i j) * Polynomial.X^(w i-w j).toNat
    refine ⟨P,?_,?_⟩
    · ext i j
      by_cases he : E i j = 0
      · simp [P,he]
      have h := hw i j he
      simp [P,zero_pow (show (w i-w j).toNat ≠ 0 by omega)]
    · intro t ht
      ext i j
      simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.map_apply,P,Matrix.of_apply,
        Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
      by_cases he : E i j = 0
      · simp [he]
      have h := hw i j he
      rw [← zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr h.le),
        sub_eq_add_neg,zpow_add₀ ht]
      ring
end

section
open scoped Classical in
private theorem hcb3p2 : ((∀ (F G:Type) [Field F] [Group G] (n r t:ℕ)
 (ρ:G →* (Matrix (Fin n) (Fin n) F)ˣ)
 (tor:(Fin r → Fˣ) →* G) (χ:Fin n → Fin r → ℤ)
 (simple:Matrix (Fin r) (Fin r) ℤ) (positive:Fin t → Fin r → ℕ)
 (E:Matrix (Fin n) (Fin n) F),
 Matrix.det (simple.map (Int.castRingHom ℚ))≠0 →
 (∀ k,0<∑ j,positive k j) →
 (∀ z,(ρ (tor z):Matrix (Fin n) (Fin n) F)=
   Matrix.diagonal (fun i => ∏ j,(z j:F)^(χ i j))) →
 (∀ i j,E i j≠0 → ∃ k,∀ l,χ i l-χ j l=∑ a,(positive k a:ℤ)*simple a l) →
 ∃ (d:Fin r → ℤ) (b:ℕ),0<b ∧
 (∀ a,∑ j,simple a j*d j=(b:ℤ)) ∧
 ∃ cochar:Fˣ →* G, (∀ z,cochar z=tor (fun j => z^(d j))) ∧
 ∃ P:Matrix (Fin n) (Fin n) (Polynomial F),
 P.map (Polynomial.eval 0)=0 ∧ ∀ z:Fˣ,
 (ρ (cochar z):Matrix (Fin n) (Fin n) F)*E*(↑(ρ (cochar z))⁻¹:Matrix (Fin n) (Fin n) F)=
   P.map (Polynomial.eval (z:F)))) := by
  classical
  intro F G _ _ n r t ρ tor χ simple positive E hdet hp hρ hE
  have hne : simple.det ≠ 0 := by
    intro h
    apply hdet
    change Matrix.det ((Int.castRingHom ℚ).mapMatrix simple) = 0
    rw [← RingHom.map_det,h,map_zero]
  let b : ℕ := (simple.det^2).toNat
  let d := simple.det • (simple.adjugate.mulVec (fun _ => (1:ℤ)))
  have hb : 0 < b := by unfold b; have h := sq_pos_of_ne_zero hne; omega
  have hd (a:Fin r) : ∑ j, simple a j*d j = (b:ℤ) := by
    change simple.mulVec d a = _
    unfold b d
    rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec,
      Matrix.one_mulVec,Int.toNat_of_nonneg (sq_nonneg _)]
    simp [sq]
  let w := fun i => ∑ l, d l * χ i l
  have hw (i j:Fin n) (he:E i j ≠ 0) : w j < w i := by
    obtain ⟨k,hk⟩ := hE _ _ he
    have hpos : (0:ℤ) < ∑ a, (positive k a : ℤ) := by exact_mod_cast hp k
    apply sub_pos.mp
    calc
      0 < (∑ a, (positive k a:ℤ)) * (b:ℤ) := mul_pos hpos (by exact_mod_cast hb)
      _ = ∑ a, (positive k a:ℤ) * ∑ l, simple a l*d l := by
        simp only [hd,Finset.sum_mul]
      _ = w i - w j := by
        unfold w
        rw [← Finset.sum_sub_distrib]
        simp_rw [← mul_sub,hk,Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
  let co₀ : Fˣ →* (Fin r → Fˣ) :=
    { toFun := fun z j => z^(d j)
      map_one' := by ext j; simp
      map_mul' := by intro z z'; funext j; exact mul_zpow _ _ _ }
  let co₁ := tor.comp co₀
  have hdiag (z:Fˣ) : (ρ (co₁ z):Matrix (Fin n) (Fin n) F) =
      Matrix.diagonal (fun i => (z:F)^w i) := by
    change (ρ (tor (fun j => z^(d j))):Matrix (Fin n) (Fin n) F) = _
    rw [hρ]
    congr 1
    funext i
    have hpow (S:Finset (Fin r)) : (∏ j ∈ S, ((z^(d j):Fˣ):F)^(χ i j)) =
        (z:F)^(∑ j∈S, d j*χ i j) := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha,Finset.sum_insert ha,zpow_add₀ z.ne_zero,ih,
          Units.val_zpow_eq_zpow_val,zpow_mul]
    exact hpow Finset.univ
  obtain ⟨_,P,hP,hEval⟩ := hcb3p1 F n E w hw
  refine ⟨d,b,hb,hd,co₁,fun _ => rfl,P,hP,fun z => ?_⟩
  rw [← map_inv,← map_inv,hdiag,hdiag]
  simpa only [Units.val_inv_eq_inv_val,inv_zpow,← zpow_neg] using hEval (z:F) z.ne_zero
end

section
namespace GN3
open Filter
open scoped Topology
variable {r : ℕ}

private def form (Q : Matrix (Fin r) (Fin r) ℚ) (u v : Fin r → ℚ) :=
  ∑ i,∑ j,Q i j*u i*v j

private theorem symm (Q : Matrix (Fin r) (Fin r) ℚ) (hs : ∀ i j,Q i j=Q j i)
    (u v : Fin r → ℚ) : form Q u v = form Q v u := by
  unfold form
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hs j i]
  ring

private theorem line (Q : Matrix (Fin r) (Fin r) ℚ) (hs : ∀ i j,Q i j=Q j i)
    (u v : Fin r → ℚ) (t : ℚ) :
    form Q (u + t • v) (u + t • v) =
      form Q u u + t * (form Q u v + form Q u v + t * form Q v v) := by
  conv_rhs => arg 2; arg 2; arg 1; arg 1; rw [symm Q hs u v]
  unfold form
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

private theorem first (Q : Matrix (Fin r) (Fin r) ℚ) (hs : ∀ i j,Q i j=Q j i)
    (u v : Fin r → ℚ) (h : ∀ᶠ t : ℚ in 𝓝[>] 0,
      form Q u u ≤ form Q (u+t • v) (u+t • v)) : 0 ≤ form Q u v := by
  let f := fun t : ℚ => form Q u v + form Q u v + t * form Q v v
  have hf : Continuous f := by unfold f; fun_prop
  have he : ∀ᶠ t : ℚ in 𝓝[>] 0, 0 ≤ f t := by
    filter_upwards [h,self_mem_nhdsWithin] with t ht hp
    rw [line Q hs,le_add_iff_nonneg_right] at ht
    exact (mul_nonneg_iff_of_pos_left hp).mp ht
  have hz : 0 ≤ f 0 := ge_of_tendsto (hf.tendsto 0 |>.mono_left nhdsWithin_le_nhds) he
  dsimp [f] at hz
  linarith

end GN3

open GN3 Filter in
open scoped Topology in
open scoped Classical in
private theorem hcb3p3 : ((∀ (r m:ℕ) (Q:Matrix (Fin r) (Fin r) ℚ)
 (α:Fin m → (Fin r → ℚ) →ₗ[ℚ] ℚ) (η:Fin r → ℚ),
 let B:=fun u v:Fin r → ℚ => ∑ i,∑ j,Q i j*u i*v j
 (∀ i j,Q i j=Q j i) → (∀ v,v≠0 → 0<B v v) →
 (∀ i,1≤α i η) →
 (∀ v,(∀ i,1≤α i v) → B η η≤B v v) →
 ∀ d:Fin r → ℚ,(∀ i,α i η=1 → 1≤α i d) → B η η≤B d d)) := by
  classical
  intro r m Q α η B hs hp hη hmin d hd
  have hf : ∀ᶠ t : ℚ in 𝓝[>] 0, ∀ i, 1 ≤ α i (η + t • (d-η)) := by
    apply eventually_all.mpr
    intro i
    simp only [map_add,map_smul,map_sub,smul_eq_mul]
    rcases (hη i).eq_or_lt with he | hl
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact he.trans_le (le_add_of_nonneg_right (mul_nonneg (le_of_lt ht)
        (sub_nonneg.mpr (he.symm.trans_le (hd i he.symm)))))
    have hc : Continuous (fun t : ℚ => α i η + t * (α i d - α i η)) := by fun_prop
    have h0 : 1 < α i η + 0 * (α i d - α i η) := by simpa
    exact ((hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds h0)).mono fun _ h => le_of_lt h
  have h1 := first Q hs η (d-η) (hf.mono fun _ h => hmin _ h)
  have h2 : 0 ≤ form Q (d-η) (d-η) := by
    by_cases hz : d-η = 0
    · rw [hz]; simp [form]
    exact (hp _ hz).le
  have he := line Q hs η (d-η) 1
  rw [one_smul,add_sub_cancel] at he
  change form Q η η ≤ form Q d d
  linarith
end

section
section
namespace GN4
noncomputable section
open Finset
variable {V ι:Type} [AddCommGroup V] [Module ℚ V]

def valid (f:ι → V →ₗ[ℚ] ℚ) (s:Finset ι) (x:V) : Prop := ∀ i∈s, 1 ≤ f i x
def tight (f:ι → V →ₗ[ℚ] ℚ) (s:Finset ι) (x:V) : Prop := ∀ i∈s, f i x=1
def tang (f:ι → V →ₗ[ℚ] ℚ) (s:Finset ι) : Submodule ℚ V := ⨅ i∈s,LinearMap.ker (f i)
def crit (B:V→ₗ[ℚ] V→ₗ[ℚ] ℚ) (f:ι → V →ₗ[ℚ] ℚ) (s:Finset ι) (x:V) : Prop :=
  tight f s x ∧ ∀ z∈tang f s, B x z=0

theorem mem_tang {f:ι → V →ₗ[ℚ] ℚ} {s:Finset ι} {x:V} :
    x ∈ tang f s ↔ ∀ i∈s, f i x=0 := by simp [tang,Submodule.mem_iInf]

theorem uniq {B:V→ₗ[ℚ] V→ₗ[ℚ] ℚ} (hb:∀ v,v≠0 → 0<B v v) {f:ι → V →ₗ[ℚ] ℚ}
    {s:Finset ι} {x y:V} (hx:crit B f s x) (hy:crit B f s y) : x=y := by
  have ht : x-y ∈ tang f s := mem_tang.mpr fun i hi => by
    rw [map_sub,hx.1 i hi,hy.1 i hi,sub_self]
  by_contra h
  have hh := hb _ (sub_ne_zero.mpr h)
  rw [map_sub B,LinearMap.sub_apply,hx.2 _ ht,hy.2 _ ht] at hh
  simp at hh

theorem proj [FiniteDimensional ℚ V] (B:V→ₗ[ℚ] V→ₗ[ℚ] ℚ) (hb:∀ v,v≠0 → 0<B v v) (S:Submodule ℚ V) (x:V) :
    ∃ y:V, x-y ∈ S ∧ ∀ z∈S,B y z=0 := by
  let T : S →ₗ[ℚ] Module.Dual ℚ S := S.dualRestrict.comp (B.comp S.subtype)
  have ht : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot]
    apply eq_bot_iff.mpr
    intro z hz
    change T z = 0 at hz
    change z=0
    by_contra hn
    have h0 : B z z=0 := DFunLike.congr_fun hz z
    exact (hb (z:V) (fun h => hn (Subtype.ext h))).ne' h0
  have hdim : Module.finrank ℚ S = Module.finrank ℚ (Module.Dual ℚ S) :=
    Subspace.dual_finrank_eq.symm
  obtain ⟨u,hu⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp ht
    (S.dualRestrict (B x))
  refine ⟨x-u,by simp,fun z hz => ?_⟩
  have he : B u z = B x z := DFunLike.congr_fun hu (⟨z,hz⟩:S)
  rw [map_sub,LinearMap.sub_apply,he,sub_self]
end
end GN4
end

section

namespace GN4
open Finset
variable {V ι:Type} [AddCommGroup V] [Module ℚ V]
  {B:V →ₗ[ℚ] V →ₗ[ℚ] ℚ} {f:ι → V →ₗ[ℚ] ℚ}

theorem next_wall (s:Finset ι) (x y:V) (hx:valid f s x) (hy:¬valid f s y) :
    ∃ t:ℚ, 0≤t ∧ t≤1 ∧ valid f s (y+t • (x-y)) ∧
      ∃ i∈s,f i y<1 ∧ f i (y+t • (x-y))=1 := by
  classical
  let T := s.filter (fun i => f i y<1)
  let r := fun i => (1-f i y)/(f i x-f i y)
  have hT : T.Nonempty := by
    unfold valid at hy
    push Not at hy
    obtain ⟨i,hi,hh⟩ := hy
    exact ⟨i,mem_filter.mpr ⟨hi,hh⟩⟩
  obtain ⟨i,hi,hmax⟩ := exists_max_image T r hT
  obtain ⟨his,hiy⟩ := mem_filter.mp hi
  have hix := hx i his
  have hp : 0 < f i x - f i y := by linarith
  have hr : 0 ≤ r i := div_nonneg (by linarith) hp.le
  have hr' : r i ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  refine ⟨r i,hr,hr',?_,i,his,hiy,?_⟩
  · intro j hj
    have hjx := hx j hj
    rw [map_add,map_smul,map_sub,smul_eq_mul]
    by_cases hjy : f j y<1
    · have h := (div_le_iff₀ (by linarith : 0<f j x-f j y)).mp
        (hmax j (mem_filter.mpr ⟨hj,hjy⟩))
      linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr (le_of_not_gt hjy)),
      mul_nonneg hr (sub_nonneg.mpr hjx)]
  rw [map_add,map_smul,map_sub,smul_eq_mul,show r i * (f i x-f i y)=1-f i y from
    div_mul_cancel₀ _ hp.ne']
  ring

theorem decrease (bs:∀ x y,B x y = B y x) (bp:∀ v,v≠0 → 0<B v v)
    (x y:V) (hy:B y (x-y)=0) (t:ℚ) (h0:0≤t) (h1:t≤1) :
    B (y+t • (x-y)) (y+t • (x-y)) ≤ B x x := by
  let z := x-y
  have hz : 0 ≤ B z z := by
    by_cases h:z=0
    · simp [h]
    exact (bp _ h).le
  have he (u:ℚ) : B (y+u • z) (y+u • z) = B y y+u^2*B z z := by
    have h : B y z=0 := hy
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,h,bs z y]
    ring
  have he' : B x x = B y y+1^2*B z z := by simpa only [one_smul,show y+z=x by unfold z;abel] using he 1
  exact (he t).le.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ h0 h1 2) hz)).trans_eq he'.symm)

-- At a feasible point on a maximal set of active walls below the given
-- cost, the orthogonal projection to those walls must remain feasible.
theorem stationary [FiniteDimensional ℚ V] (bs:∀ x y,B x y = B y x)
    (bp:∀ v,v≠0 → 0<B v v) (s:Finset ι) (x₀:V) (hx₀:valid f s x₀) :
    ∃ t⊆s,∃ y,valid f s y ∧ crit B f t y ∧ B y y≤B x₀ x₀ := by
  classical
  let U := s.powerset.filter fun t => ∃ x, valid f s x ∧ tight f t x ∧ B x x≤B x₀ x₀
  have hU : U.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),x₀,hx₀,?_,le_rfl⟩⟩
    simp [tight]
  obtain ⟨t,ht,hmax⟩ := exists_max_image U card hU
  obtain ⟨hts,x,hx,hxt,hb⟩ := mem_filter.mp ht
  obtain ⟨y,hxy,hy⟩ := proj B bp (tang f t) x
  have he (i) (hi:i∈t) : f i x = f i y := sub_eq_zero.mp (by
    rw [← map_sub]
    exact mem_tang.mp hxy i hi)
  have hc : crit B f t y := ⟨fun i hi => (he i hi).symm.trans (hxt i hi),hy⟩
  have hd (u:ℚ) (hu:0≤u) (hu':u≤1) :=
    (decrease bs bp x y (hy _ hxy) u hu hu').trans hb
  refine ⟨t,mem_powerset.mp hts,y,?_,hc,by simpa using hd 0 le_rfl zero_le_one⟩
  by_contra hf
  obtain ⟨u,hu,hu',hv,i,hi,hl,heq⟩ := next_wall s x y hx hf
  have hn : i∉t := fun hh => hl.ne (hc.1 i hh)
  apply (not_le_of_gt (card_lt_card (ssubset_insert hn))) (hmax _ ?_)
  refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi (mem_powerset.mp hts)),
    _,hv,?_,hd u hu hu'⟩
  intro j hj
  rcases mem_insert.mp hj with rfl|hj
  · exact heq
  rw [map_add,map_smul,map_sub,he j hj,sub_self,smul_zero,add_zero,hc.1 j hj]

end GN4
end

section
namespace GN4
open Finset

theorem attained {V ι A D:Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [Fintype ι] (B:V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (f:ι → V →ₗ[ℚ] ℚ)
    (S:A → Finset ι) (chart:A → V → D) (μ len:D → ℚ)
    (bs:∀ x y,B x y=B y x) (bp:∀ v,v≠0 → 0<B v v)
    (hs:∀ a,(S a).Nonempty) (hc:∀ d,∃ a v,chart a v=d)
    (hl:∀ a v,len (chart a v)=B v v)
    (he:∀ a v t,t≤μ (chart a v) ↔ ∀ i∈S a,t≤f i v)
    (hn:∃ d,0<μ d) :
    ∃ η,μ η=1 ∧ ∀ d,1≤μ d → len η≤len d := by
  classical
  let C := {y:V | (∃ a, valid f (S a) y) ∧ ∃ s,crit B f s y}
  have hf : C.Finite := by
    have h (s:Finset ι) : Set.Subsingleton {y|crit B f s y} := fun _ hx _ hy => uniq bp hx hy
    exact (Set.finite_iUnion (fun s => (h s).finite)).subset
      fun y hy => Set.mem_iUnion.mpr hy.2
  have reach (d:D) (hd:1≤μ d) : ∃ y∈C, B y y ≤ len d := by
    obtain ⟨a,x,rfl⟩ := hc d
    obtain ⟨s,_,y,hy,hc',hb⟩ := stationary bs bp (S a) x ((he a x 1).mp hd)
    exact ⟨y,⟨⟨a,hy⟩,s,hc'⟩,hb.trans_eq (hl a x).symm⟩
  have hC : C.Nonempty := by
    obtain ⟨d,hd⟩ := hn
    obtain ⟨a,x,rfl⟩ := hc d
    have hv : 1≤μ (chart a ((μ (chart a x))⁻¹ • x)) := by
      apply (he _ _ _).mpr
      intro i hi
      rw [map_smul,smul_eq_mul,inv_mul_eq_div,le_div_iff₀ hd,one_mul]
      exact (he a x _).mp le_rfl i hi
    obtain ⟨z,hz,_⟩ := reach _ hv
    exact ⟨z,hz⟩
  obtain ⟨y,hy,hmin⟩ := hf.toFinset.exists_min_image (fun v => B v v)
    (by simpa using hC)
  have hy' : y∈C := by simpa using hy
  obtain ⟨a,hv⟩ := hy'.1
  have hbest (d:D) (hd:1≤μ d) : B y y ≤ len d := by
    obtain ⟨u,hu,h⟩ := reach d hd
    exact (hmin u (by simpa using hu)).trans h
  refine ⟨chart a y,?_,fun d hd => (hl a y).trans_le (hbest d hd)⟩
  have hm := (he a y 1).mpr hv
  apply le_antisymm _ hm
  by_contra! hh
  have hp : 0 < μ (chart a y) := by linarith
  have hsc : 1 ≤ μ (chart a ((μ (chart a y))⁻¹ • y)) := by
    apply (he _ _ _).mpr
    intro i hi
    rw [map_smul,smul_eq_mul,inv_mul_eq_div,le_div_iff₀ hp,one_mul]
    exact (he a y _).mp le_rfl i hi
  have hy0 : y≠0 := by
    obtain ⟨i,hi⟩ := hs a
    intro hy0
    have := hv i hi
    rw [hy0,map_zero] at this
    norm_num at this
  have his : (μ (chart a y))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hh
  have hlt := mul_lt_of_lt_one_left (bp _ hy0) his
  have hlt' := mul_lt_of_lt_one_left (mul_pos (inv_pos.mpr hp) (bp _ hy0)) his
  have h := hbest _ hsc
  rw [hl,map_smul B,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul] at h
  exact h.not_gt (hlt'.trans hlt)

noncomputable def bil {r:ℕ} (Q:Matrix (Fin r) (Fin r) ℚ) :
    (Fin r → ℚ) →ₗ[ℚ] (Fin r → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun u v => ∑ i,∑ j,Q i j*u i*v j)
    (by intros;simp only [Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib])
    (by
      intros
      simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    (by intros;simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib])
    (by
      intros
      simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

noncomputable def row {r:ℕ} (u:Fin r → ℚ) : (Fin r → ℚ) →ₗ[ℚ] ℚ :=
  { toFun := fun x => ∑ i,u i*x i
    map_add' := by intros;simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
    map_smul' := by
      intros
      simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring }
end GN4
end

section

open GN3 Filter in
open scoped Topology in
open scoped Classical in
private theorem GNrest : ((∀ (A D T:Type) (r m:ℕ) (Q:Matrix (Fin r) (Fin r) ℚ)
 (α:Fin m → Fin r → ℚ) (S:A → Finset (Fin m))
 (chart:A → (Fin r → ℚ) → D) (μ len:D → ℚ) (flag:D → T),
 let B:=fun u v:Fin r → ℚ => ∑ i,∑ j,Q i j*u i*v j
 let opt:=fun η:D => μ η=1 ∧ ∀ d:D,1≤μ d → len η≤len d
 (∀ i j,Q i j=Q j i) → (∀ v,v≠0 → 0<B v v) →
 (∀ a,(S a).Nonempty) → (∀ d,∃ a v,chart a v=d) →
 (∀ a v,len (chart a v)=B v v) →
 (∀ a v t,t≤μ (chart a v) ↔ ∀ i∈S a,t≤∑ j,α i j*v j) →
 (∀ d e,∃ a u v,flag (chart a u)=flag d ∧ flag (chart a v)=flag e ∧
   len (chart a u)=len d ∧ len (chart a v)=len e ∧
   μ (chart a u)=μ d ∧ μ (chart a v)=μ e) →
 (∃ d,0<μ d) →
 (∃ η,opt η) →
 (∃ η,opt η) ∧
 (∀ a u v,opt (chart a u) → B u u*μ (chart a v)≤B u v) ∧
 (∀ η θ,opt η → opt θ → flag η=flag θ) ∧
 ∀ (G:Type) [Group G] [MulAction G D] [MulAction G T] (Z:Subgroup G),
 (∀ (g:G) (d:D),flag (g • d)=g • flag d) →
 (∀ g∈Z,∀ d,μ (g • d)=μ d ∧ len (g • d)=len d) →
 ∀ η,opt η → ∀ g∈Z,g • flag η=flag η)) := by
  classical
  intro A D T r m Q α S chart μ len flag B opt hs hp _ _ hl hμ hcommon _ hex
  have hineq (a : A) (u v : Fin r → ℚ) (ho : opt (chart a u)) :
      form Q u u * μ (chart a v) ≤ form Q u v := by
    let c := μ (chart a v)
    have hu : 1 ≤ μ (chart a u) := ho.1.ge
    have h0 : ∀ᶠ t : ℚ in 𝓝[>] 0, 0 < 1-t*c := by
      have hc : Continuous (fun t : ℚ => 1-t*c) := by fun_prop
      exact (hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds).eventually
        (lt_mem_nhds (by norm_num : (0:ℚ)<1-0*c))
    have h1 : 0 ≤ form Q u (v-c • u) := by
      apply GN3.first Q hs
      filter_upwards [h0,self_mem_nhdsWithin] with t ht ht'
      have hfe : 1 ≤ μ (chart a (u+t • (v-c • u))) := by
        apply (hμ _ _ _).mpr
        intro i hi
        have h2 := (hμ a u 1).mp hu i hi
        have h3 := (hμ a v c).mp le_rfl i hi
        calc
          1 = (1-t*c)*1+t*c := by ring
          _ ≤ (1-t*c)*(∑ j,α i j*u j)+t*(∑ j,α i j*v j) := add_le_add
            (mul_le_mul_of_nonneg_left h2 ht.le)
            (mul_le_mul_of_nonneg_left h3 (le_of_lt ht'))
          _ = _ := by
            rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
            ring
      have hh := ho.2 _ hfe
      rw [hl,hl] at hh
      exact hh
    have he : form Q u (v-c • u) = form Q u v - c * form Q u u := by
      unfold form
      simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [he,mul_comm c] at h1
    exact sub_nonneg.mp h1
  have hflag (η θ : D) (hη : opt η) (hθ : opt θ) : flag η = flag θ := by
    obtain ⟨a,u,v,fu,fv,lu,lv,mu,mv⟩ := hcommon η θ
    have hu : opt (chart a u) := ⟨mu.trans hη.1,fun d hd => lu.trans_le (hη.2 d hd)⟩
    have hv : opt (chart a v) := ⟨mv.trans hθ.1,fun d hd => lv.trans_le (hθ.2 d hd)⟩
    have h1 := hineq a u v hu
    have h2 := hineq a v u hv
    rw [hv.1,mul_one] at h1
    rw [hu.1,mul_one,GN3.symm Q hs v u] at h2
    have he : u = v := by
      by_contra hn
      have hpos : 0 < form Q (u-v) (u-v) := hp _ (sub_ne_zero.mpr hn)
      have eq := line Q hs u v (-1)
      rw [neg_one_smul,← sub_eq_add_neg] at eq
      linarith only [h1,h2,hpos,eq]
    subst v
    exact fu.symm.trans fv
  refine ⟨hex,hineq,hflag,?_⟩
  intro G _ _ _ Z hfg hz η hη g hg
  have hopt : opt (g • η) := ⟨(hz g hg η).1.trans hη.1,
    fun d hd => (hz g hg η).2.trans_le (hη.2 d hd)⟩
  rw [← hfg]
  exact hflag _ _ hopt hη
end

section

open scoped Classical in
private theorem hcb3p4 : ((∀ (A D T:Type) (r m:ℕ) (Q:Matrix (Fin r) (Fin r) ℚ)
 (α:Fin m → Fin r → ℚ) (S:A → Finset (Fin m))
 (chart:A → (Fin r → ℚ) → D) (μ len:D → ℚ) (flag:D → T),
 let B:=fun u v:Fin r → ℚ => ∑ i,∑ j,Q i j*u i*v j
 let opt:=fun η:D => μ η=1 ∧ ∀ d:D,1≤μ d → len η≤len d
 (∀ i j,Q i j=Q j i) → (∀ v,v≠0 → 0<B v v) →
 (∀ a,(S a).Nonempty) → (∀ d,∃ a v,chart a v=d) →
 (∀ a v,len (chart a v)=B v v) →
 (∀ a v t,t≤μ (chart a v) ↔ ∀ i∈S a,t≤∑ j,α i j*v j) →
 (∀ d e,∃ a u v,flag (chart a u)=flag d ∧ flag (chart a v)=flag e ∧
   len (chart a u)=len d ∧ len (chart a v)=len e ∧
   μ (chart a u)=μ d ∧ μ (chart a v)=μ e) →
 (∃ d,0<μ d) →
 (∃ η,opt η) ∧
 (∀ a u v,opt (chart a u) → B u u*μ (chart a v)≤B u v) ∧
 (∀ η θ,opt η → opt θ → flag η=flag θ) ∧
 ∀ (G:Type) [Group G] [MulAction G D] [MulAction G T] (Z:Subgroup G),
 (∀ (g:G) (d:D),flag (g • d)=g • flag d) →
 (∀ g∈Z,∀ d,μ (g • d)=μ d ∧ len (g • d)=len d) →
 ∀ η,opt η → ∀ g∈Z,g • flag η=flag η)) := by
  classical
  intro A D T r m Q α S chart μ len flag B opt hs hp hS hc hl he hf hn
  apply GNrest A D T r m Q α S chart μ len flag hs hp hS hc hl he hf hn
  exact GN4.attained (GN4.bil Q) (fun i => GN4.row (α i)) S chart μ len
    (GN3.symm Q hs) hp hS hc hl he hn
end
end

section
namespace GN5
open scoped TensorProduct

private theorem reduced (A S : Type) [CommRing A] [IsDomain A] [CommRing S]
    [Algebra A S] [Algebra.IsStandardEtale A S] : IsReduced S := by
  have : IsReduced (FractionRing A ⊗[A] S) :=
    Algebra.FormallyUnramified.isReduced_of_field (FractionRing A) _
  exact isReduced_of_injective (Algebra.TensorProduct.includeRight
    (R := A) (A := FractionRing A) (B := S))
    (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective A (FractionRing A)))

private theorem nil {K R : Type} [Field K] [IsAlgClosed K] [CommRing R] [Algebra K R]
    [Algebra.FiniteType K R] (x : R) (h : ∀ f : R →ₐ[K] K, f x = 0) : IsNilpotent x := by
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := K)
  rw [← mem_nilradical,nilradical,Ideal.radical_eq_jacobson,Ideal.jacobson,Ideal.mem_sInf]
  intro m hm
  have : m.IsMaximal := hm.2
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing K (R ⧸ m)
  let g : R ⧸ m →ₐ[K] K := IsAlgClosed.lift
  apply (Ideal.Quotient.eq_zero_iff_mem (I := m)).mp
  apply g.injective
  rw [map_zero]
  exact h (g.comp (Ideal.Quotient.mkₐ K m))

private theorem vanish {K R : Type} [Field K] [IsAlgClosed K] [CommRing R] [Algebra K R]
    [Algebra.FiniteType K R] [Algebra.Smooth K R] (x : R)
    (h : ∀ f : R →ₐ[K] K, f x = 0) : x = 0 := by
  by_contra hx
  let I : Ideal R := LinearMap.ker (LinearMap.mul R R x)
  have hn : I ≠ ⊤ := by
    intro he
    have h1 : (1:R) ∈ I := he.symm ▸ Submodule.mem_top
    change x * 1 = 0 at h1
    exact hx (by simpa using h1)
  obtain ⟨m,hm,hIm⟩ := Ideal.exists_le_maximal I hn
  obtain ⟨f,hf,n,_,_,_⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := K) (p := m)
  have : IsReduced (Localization.Away f) :=
    reduced (MvPolynomial (Fin n) K) (Localization.Away f)
  have he : algebraMap R (Localization.Away f) x = 0 :=
    IsReduced.eq_zero _ ((nil x h).map (algebraMap R (Localization.Away f)))
  obtain ⟨⟨_,k,rfl⟩,hk⟩ := (IsLocalization.map_eq_zero_iff (.powers f) _ _).mp he
  apply hf
  apply hm.isPrime.mem_of_pow_mem k
  apply hIm
  change x * f^k = 0
  rw [mul_comm]
  exact hk

end GN5

open scoped Classical in
private theorem hcb3p5 : ((∀ (K R:Type) [Field K] [IsAlgClosed K] [CommRing R] [Algebra K R]
 [Algebra.FiniteType K R] [Algebra.Smooth K R] (ε:R →ₐ[K] K),
 letI : Algebra R K:=ε.toAlgebra
 letI : IsScalarTower K R K:=IsScalarTower.of_algebraMap_eq (fun x => (ε.commutes x).symm)
 ∀ (n:ℕ) (a:Matrix (Fin n) (Fin n) R) (w:Fin n → ℚ),
 (∀ p:R →ₐ[K] K,∀ i j,w i<w j → p (a i j)=0) →
 (∀ i j,w i<w j → a i j=0) ∧
 ∀ D:Derivation K R K,∀ i j,w i<w j → D (a i j)=0)) := by
  classical
  intro K R _ _ _ _ _ _ ε n a w h
  have hz (i j : Fin n) (hij : w i < w j) : a i j = 0 :=
    GN5.vanish (K := K) _ (fun p => h p i j hij)
  exact ⟨hz,fun D i j hij => by rw [hz i j hij,map_zero]⟩
end

section
open scoped Classical in
private theorem hcb3p6 : (∀ (K:Type) [Field K] (n:ℕ) (w:Fin n → ℤ)
 (B C D:Matrix (Fin n) (Fin n) K),
 Matrix.det B≠0 →
 (∀ i j,w i+w j≠0 → B i j=0) →
 (∀ i j,w i≠w j+1 → C i j=0) →
 C.transpose*B+B*C=0 →
 (∀ x:Fin n → K,(∀ i,0≤w i → x i=0) → C.mulVec x=0 → x=0) →
 (∀ i j,w i≤w j+1 → D i j=C i j) →
 (∀ x:Fin n → K,(∀ i,w i<0 → x i=0) →
   ∀ i,w i<1 → D.mulVec x i=0) ∧
 ∀ y:Fin n → K,(∀ i,w i<1 → y i=0) →
   ∃ x:Fin n → K,(∀ i,w i<0 → x i=0) ∧ D.mulVec x=y) := by
  classical
  intro K _ n w B C D hd hb hc hsk hinj hD
  constructor
  · intro x hx i hi
    simp only [Matrix.mulVec,dotProduct]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : w j < 0
    · simp [hx j hj]
    rw [hD i j (by omega),hc i j (by omega),zero_mul]
  intro y hy
  let P : (Fin n → K) →ₗ[K] (Fin n → K) :=
    { toFun := fun x i => if 0 ≤ w i then x i else 0
      map_add' := fun x z => by ext i; by_cases hi : 0 ≤ w i <;> simp [hi]
      map_smul' := fun t x => by ext i; by_cases hi : 0 ≤ w i <;> simp [hi] }
  let T := D.mulVecLin.comp P
  suffices h : y ∈ LinearMap.range T by
    obtain ⟨x,hx⟩ := h
    exact ⟨P x,fun i hi => ite_eq_right (not_le.mpr hi),hx⟩
  by_contra h
  obtain ⟨f,hfy,hf⟩ := Submodule.exists_le_ker_of_notMem h
  let e (i : Fin n) : Fin n → K := Pi.single i (1:K)
  let c := fun i => f (e i)
  have rep (x : Fin n → K) : f x = ∑ i, x i * c i := by
    have hxx : x = ∑ i, x i • e i := by
      ext k
      simp [e,Finset.sum_apply,Pi.single_apply]
    conv => lhs;rw [hxx]
    simp [map_sum,c]
  let S := Finset.univ.filter (fun i => 1 ≤ w i ∧ c i ≠ 0)
  have hS : S.Nonempty := by
    by_contra h'
    apply hfy
    rw [rep]
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hw : w i < 1
    · simp [hy i hw]
    have hz : c i = 0 := by
      by_contra hne
      exact h' ⟨i,Finset.mem_filter.mpr ⟨hi,le_of_not_gt hw,hne⟩⟩
    rw [hz,mul_zero]
  obtain ⟨a,ha,hmax⟩ := S.exists_max_image w hS
  obtain ⟨ha1,hca⟩ := (Finset.mem_filter.mp ha).2
  have hcol (j : Fin n) (hj : 0 ≤ w j) : (∑ i, D i j * c i) = 0 := by
    have he : P (e j) = e j := by
      ext i
      by_cases hi : i = j
      · simp [P,hi,hj]
      · simp [P,e,Pi.single_eq_of_ne hi]
    have h0 : f (D.mulVec (e j)) = 0 := by
      apply hf
      exact ⟨e j,show D.mulVec (P (e j)) = _ by rw [he]⟩
    rw [rep,show D.mulVec (e j) = D.col j from Matrix.mulVec_single_one D j] at h0
    exact h0
  let c' := fun i => if w i = w a then c i else 0
  have hc' : C.transpose.mulVec c' = 0 := by
    ext j
    change (∑ i, C i j * c' i) = 0
    by_cases hj : w a = w j + 1
    · rw [← hcol j (by omega)]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases he : w i = w a
      · rw [hD i j (by omega),show c' i = c i from ite_eq_left he]
      rw [hc i j (by omega),zero_mul]
      by_cases hle : w i ≤ w j + 1
      · rw [hD i j hle,hc i j (by omega),zero_mul]
      have hz : c i = 0 := by
        by_contra hne
        have := hmax i (Finset.mem_filter.mpr ⟨hi,by omega,hne⟩)
        omega
      rw [hz,mul_zero]
    apply Finset.sum_eq_zero
    intro i _
    by_cases he : w i = w a
    · rw [hc i j (by omega),zero_mul]
    simp [c',he]
  let z := B⁻¹.mulVec c'
  let v := fun i => if w i = -(w a) then z i else 0
  have hz : B.mulVec z = c' := by
    rw [show z = B⁻¹.mulVec c' from rfl,Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),Matrix.one_mulVec]
  have hv : B.mulVec v = c' := by
    ext i
    by_cases hi : w i = w a
    · rw [← hz]
      simp only [Matrix.mulVec,dotProduct]
      apply Finset.sum_congr rfl
      intro j _
      by_cases he : w j = -(w a)
      · simp [v,he]
      rw [hb i j (by omega),zero_mul,zero_mul]
    rw [show c' i = 0 from ite_eq_right hi]
    simp only [Matrix.mulVec,dotProduct]
    apply Finset.sum_eq_zero
    intro j _
    by_cases he : w j = -(w a)
    · rw [hb i j (by omega),zero_mul]
    simp [v,he]
  have hCv : C.mulVec v = 0 := by
    apply Matrix.mulVec_injective_of_det_ne_zero hd
    have he := congrArg (fun M : Matrix (Fin n) (Fin n) K => M.mulVec v) hsk
    simp only [Matrix.add_mulVec,← Matrix.mulVec_mulVec,hv,hc',zero_add,Matrix.zero_mulVec] at he
    rw [he,Matrix.mulVec_zero]
  have hv0 := hinj v (fun i hi => ite_eq_right (by omega)) hCv
  apply hca
  simpa [hv0,c'] using (congrFun hv a).symm
end

theorem Conjectures.EdgePublic.HcGeometricNilpotenceAndOptimalWeights : (by
  classical
  exact ((∀ (F:Type) [Field F] (n r:ℕ)
 (H:(Fin r → F) →ₗ[F] Matrix (Fin n) (Fin n) F)
 (x:Fin r → F) (U:Matrix (Fin n) (Fin n) F),
 Function.Injective H → (∀ y i j,i≠j → H y i j=0) →
 (∀ i j, j ≤ i → U i j = 0) →
 IsNilpotent (H x+U) → x=0) ∧
(∀ (F:Type) [Field F] (n:ℕ)
 (E:Matrix (Fin n) (Fin n) F) (w:Fin n → ℤ),
 (∀ i j,E i j≠0 → w j<w i) →
 E^n=0 ∧ ∃ P:Matrix (Fin n) (Fin n) (Polynomial F),
 P.map (Polynomial.eval 0)=0 ∧ ∀ t:F,t≠0 →
 Matrix.diagonal (fun i => t^w i)*E*Matrix.diagonal (fun i => t^(-w i))=
   P.map (Polynomial.eval t)) ∧
(∀ (F G:Type) [Field F] [Group G] (n r t:ℕ)
 (ρ:G →* (Matrix (Fin n) (Fin n) F)ˣ)
 (tor:(Fin r → Fˣ) →* G) (χ:Fin n → Fin r → ℤ)
 (simple:Matrix (Fin r) (Fin r) ℤ) (positive:Fin t → Fin r → ℕ)
 (E:Matrix (Fin n) (Fin n) F),
 Matrix.det (simple.map (Int.castRingHom ℚ))≠0 →
 (∀ k,0<∑ j,positive k j) →
 (∀ z,(ρ (tor z):Matrix (Fin n) (Fin n) F)=
   Matrix.diagonal (fun i => ∏ j,(z j:F)^(χ i j))) →
 (∀ i j,E i j≠0 → ∃ k,∀ l,χ i l-χ j l=∑ a,(positive k a:ℤ)*simple a l) →
 ∃ (d:Fin r → ℤ) (b:ℕ),0<b ∧
 (∀ a,∑ j,simple a j*d j=(b:ℤ)) ∧
 ∃ cochar:Fˣ →* G, (∀ z,cochar z=tor (fun j => z^(d j))) ∧
 ∃ P:Matrix (Fin n) (Fin n) (Polynomial F),
 P.map (Polynomial.eval 0)=0 ∧ ∀ z:Fˣ,
 (ρ (cochar z):Matrix (Fin n) (Fin n) F)*E*(↑(ρ (cochar z))⁻¹:Matrix (Fin n) (Fin n) F)=
   P.map (Polynomial.eval (z:F))) ∧
(∀ (r m:ℕ) (Q:Matrix (Fin r) (Fin r) ℚ)
 (α:Fin m → (Fin r → ℚ) →ₗ[ℚ] ℚ) (η:Fin r → ℚ),
 let B:=fun u v:Fin r → ℚ => ∑ i,∑ j,Q i j*u i*v j
 (∀ i j,Q i j=Q j i) → (∀ v,v≠0 → 0<B v v) →
 (∀ i,1≤α i η) →
 (∀ v,(∀ i,1≤α i v) → B η η≤B v v) →
 ∀ d:Fin r → ℚ,(∀ i,α i η=1 → 1≤α i d) → B η η≤B d d) ∧
(∀ (A D T:Type) (r m:ℕ) (Q:Matrix (Fin r) (Fin r) ℚ)
 (α:Fin m → Fin r → ℚ) (S:A → Finset (Fin m))
 (chart:A → (Fin r → ℚ) → D) (μ len:D → ℚ) (flag:D → T),
 let B:=fun u v:Fin r → ℚ => ∑ i,∑ j,Q i j*u i*v j
 let opt:=fun η:D => μ η=1 ∧ ∀ d:D,1≤μ d → len η≤len d
 (∀ i j,Q i j=Q j i) → (∀ v,v≠0 → 0<B v v) →
 (∀ a,(S a).Nonempty) → (∀ d,∃ a v,chart a v=d) →
 (∀ a v,len (chart a v)=B v v) →
 (∀ a v t,t≤μ (chart a v) ↔ ∀ i∈S a,t≤∑ j,α i j*v j) →
 (∀ d e,∃ a u v,flag (chart a u)=flag d ∧ flag (chart a v)=flag e ∧
   len (chart a u)=len d ∧ len (chart a v)=len e ∧
   μ (chart a u)=μ d ∧ μ (chart a v)=μ e) →
 (∃ d,0<μ d) →
 (∃ η,opt η) ∧
 (∀ a u v,opt (chart a u) → B u u*μ (chart a v)≤B u v) ∧
 (∀ η θ,opt η → opt θ → flag η=flag θ) ∧
 ∀ (G:Type) [Group G] [MulAction G D] [MulAction G T] (Z:Subgroup G),
 (∀ (g:G) (d:D),flag (g • d)=g • flag d) →
 (∀ g∈Z,∀ d,μ (g • d)=μ d ∧ len (g • d)=len d) →
 ∀ η,opt η → ∀ g∈Z,g • flag η=flag η) ∧
(∀ (K R:Type) [Field K] [IsAlgClosed K] [CommRing R] [Algebra K R]
 [Algebra.FiniteType K R] [Algebra.Smooth K R] (ε:R →ₐ[K] K),
 letI : Algebra R K:=ε.toAlgebra
 letI : IsScalarTower K R K:=IsScalarTower.of_algebraMap_eq (fun x => (ε.commutes x).symm)
 ∀ (n:ℕ) (a:Matrix (Fin n) (Fin n) R) (w:Fin n → ℚ),
 (∀ p:R →ₐ[K] K,∀ i j,w i<w j → p (a i j)=0) →
 (∀ i j,w i<w j → a i j=0) ∧
 ∀ D:Derivation K R K,∀ i j,w i<w j → D (a i j)=0) ∧
∀ (K:Type) [Field K] (n:ℕ) (w:Fin n → ℤ)
 (B C D:Matrix (Fin n) (Fin n) K),
 Matrix.det B≠0 →
 (∀ i j,w i+w j≠0 → B i j=0) →
 (∀ i j,w i≠w j+1 → C i j=0) →
 C.transpose*B+B*C=0 →
 (∀ x:Fin n → K,(∀ i,0≤w i → x i=0) → C.mulVec x=0 → x=0) →
 (∀ i j,w i≤w j+1 → D i j=C i j) →
 (∀ x:Fin n → K,(∀ i,w i<0 → x i=0) →
   ∀ i,w i<1 → D.mulVec x i=0) ∧
 ∀ y:Fin n → K,(∀ i,w i<1 → y i=0) →
   ∃ x:Fin n → K,(∀ i,w i<0 → x i=0) ∧ D.mulVec x=y)) := by
  exact ⟨hcb3p0, hcb3p1, hcb3p2, hcb3p3, hcb3p4, hcb3p5, hcb3p6⟩
