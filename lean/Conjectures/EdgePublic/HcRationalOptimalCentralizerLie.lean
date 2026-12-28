import Mathlib

section
namespace H41

open LinearMap (BilinForm)

variable {r:ℕ}

theorem toForm (Q:Matrix (Fin r) (Fin r) ℚ) (hQ:∀ i j, Q i j=Q j i) :
    Q.toBilin'.IsSymm ∧
    ∀ u v, Q.toBilin' u v = ∑ i,∑ j, Q i j*u i*v j := by
  constructor
  · exact Matrix.isSymm_toBilin'_iff_isSymm.mpr (Matrix.ext (fun i j => hQ j i))
  · intro u v
    rw [Matrix.toBilin'_apply]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl
      (fun j _ => by rw [mul_comm (u i)]))

variable {V : Type} [AddCommGroup V] [Module ℚ V]

theorem pos {B : BilinForm ℚ V} (hp:∀ v:V, v≠0 → 0<B v v) (v:V) : 0 ≤ B v v := by
  by_cases h:v=0
  · simp [h]
  exact (hp v h).le

theorem square {B : BilinForm ℚ V} (hs : B.IsSymm) (x y:V) (t:ℚ) :
    B (x+t • y) (x+t • y) = B x x+2*t*B x y+t^2*B y y := by
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hs.eq y x]
  ring

theorem project [FiniteDimensional ℚ V] {B:BilinForm ℚ V} (hs:B.IsSymm)
    (hp:∀ v:V,v≠0 → 0<B v v) (C:Submodule ℚ V) (v:V) :
    ∃ u:V, (∀ z ∈ C,B u z=0) ∧ v-u∈C ∧ B u u≤B v v := by
  have h : IsCompl C (B.orthogonal C) := by
    apply (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hs.isRefl).mpr
    exact Submodule.disjoint_def.mpr (fun z hz hz' =>
      Classical.byContradiction fun hne => (hp z hne).ne' (hz' z hz))
  obtain ⟨u,hu,x,hx,rfl⟩ := Submodule.mem_sup.mp
    (show v∈B.orthogonal C ⊔ C by rw [h.symm.sup_eq_top]; exact Submodule.mem_top)
  have hh (z:V) (hz:z∈C) : B u z=0 := (hs.eq u z).trans (hu z hz)
  refine ⟨u,hh,by simpa using hx,?_⟩
  have hv := square hs u x 1
  rw [one_smul,hh x hx] at hv
  linarith [pos hp x]

theorem orthUnique {B:BilinForm ℚ V} (hp:∀ v:V,v≠0 → 0<B v v)
    {C:Submodule ℚ V} {u v:V} (hu:∀ z∈C,B u z=0) (hv:∀ z∈C,B v z=0)
    (h:u-v∈C) : u=v := by
  by_contra hn
  have ht := hp _ (sub_ne_zero.mpr hn)
  rw [map_sub B,LinearMap.sub_apply,hu _ h,hv _ h,sub_zero] at ht
  exact lt_irrefl _ ht

end H41


namespace H41
open LinearMap (BilinForm)
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℚ V] {m : ℕ}

def feasible (a : Fin m → V →ₗ[ℚ] ℚ) (S : Finset (Fin m)) (x:V) : Prop :=
  ∀ i ∈ S, 1 ≤ a i x

noncomputable def active (a : Fin m → V →ₗ[ℚ] ℚ) (S : Finset (Fin m)) (x:V) :=
  S.filter (fun i => a i x=1)

def tangent (a : Fin m → V →ₗ[ℚ] ℚ) (T : Finset (Fin m)) : Submodule ℚ V :=
  ⨅ i, ⨅ _ : i ∈ T, LinearMap.ker (a i)

lemma mem_tangent {a : Fin m → V →ₗ[ℚ] ℚ} {T : Finset (Fin m)} {z:V} :
    z ∈ tangent a T ↔ ∀ i∈T, a i z = 0 := by
  simp [tangent,Submodule.mem_iInf,LinearMap.mem_ker]

private lemma walk {B:BilinForm ℚ V} (hs:B.IsSymm)
    (hp:∀ v:V,v≠0 → 0<B v v) {a : Fin m → V →ₗ[ℚ] ℚ} {S:Finset (Fin m)}
    {x y:V} (hx:feasible a S x) (hy:¬ feasible a S y)
    (ha : ∀ i∈active a S x, a i y=1) (hle:B y y ≤ B x x) :
    ∃ z:V, feasible a S z ∧ active a S x ⊂ active a S z ∧ B z z ≤ B x x := by
  unfold feasible at hy
  push Not at hy
  let T := S.filter (fun i => a i y < 1)
  let f := fun i => (a i x-1)/(a i x-a i y)
  have ht : T.Nonempty := by
    obtain ⟨i,hi,hy'⟩ := hy
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,hy'⟩⟩
  obtain ⟨j,hj,hmin⟩ := T.exists_min_image f ht
  obtain ⟨hjS,hjy⟩ := Finset.mem_filter.mp hj
  have hjx : 1 < a j x := lt_of_le_of_ne (hx _ hjS) (fun he =>
    hjy.ne (ha j (Finset.mem_filter.mpr ⟨hjS,he.symm⟩)))
  let t := f j
  have hden : 0 < a j x-a j y := sub_pos.mpr (hjy.trans hjx)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hjx.le) hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
  let z := x + t • (y-x)
  have hz (i:Fin m) : a i z = a i x + t * (a i y-a i x) := by
    simp [z]
  refine ⟨z,?_,⟨?_,?_⟩,?_⟩
  · intro i hi
    rw [hz]
    have hi' := hx i hi
    by_cases hiy:a i y < 1
    · have h : t ≤ f i := hmin i (Finset.mem_filter.mpr ⟨hi,hiy⟩)
      have h' := (le_div_iff₀ (sub_pos.mpr (hiy.trans_le hi'))).mp h
      linarith
    · push Not at hiy
      nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hi'),
        mul_nonneg ht0 (sub_nonneg.mpr hiy)]
  · intro i hi
    obtain ⟨hiS,hix⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hiS,by rw [hz,ha i hi,hix]; ring⟩
  · intro h
    have he : a j z = 1 := by
      rw [hz]
      have he : t * (a j x-a j y) = a j x-1 := div_mul_cancel₀ _ hden.ne'
      linarith
    exact hjx.ne' (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨hjS,he⟩))).2
  · have hb := square hs x (y-x) 1
    rw [one_smul,add_sub_cancel] at hb
    have h' := mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (pos hp (y-x))
    have ht' := mul_le_mul_of_nonneg_left hle ht0
    have he := congrArg (fun c:ℚ => t*c) hb
    rw [show z=x+t • (y-x) from rfl,square hs]
    linarith

theorem pool [FiniteDimensional ℚ V] {B:BilinForm ℚ V} (hs:B.IsSymm)
    (hp:∀ v:V,v≠0 → 0<B v v) (a : Fin m → V →ₗ[ℚ] ℚ) :
    ∃ D:Finset V, ∀ S x, feasible a S x → ∃ y∈D, feasible a S y ∧ B y y ≤ B x x := by
  let Fit := fun (T:Finset (Fin m)) (y:V) =>
    (∀ i∈T,a i y=1) ∧ ∀ z∈tangent a T, B y z=0
  have hrep (T:Finset (Fin m)) : ∃ u:V, ∀ y, Fit T y → y=u := by
    by_cases h : ∃ u, Fit T u
    · obtain ⟨u,hu⟩ := h
      refine ⟨u,fun y hy => orthUnique hp hy.2 hu.2 ?_⟩
      exact mem_tangent.mpr (fun i hi => by rw [map_sub,hy.1 _ hi,hu.1 _ hi,sub_self])
    · exact ⟨0,fun y hy => (h ⟨y,hy⟩).elim⟩
  choose u hu using hrep
  let D := Finset.univ.image u
  refine ⟨D,?_⟩
  intro S
  have go (k:ℕ) (x:V) (hx:feasible a S x) (hk:S.card < (active a S x).card + k) :
      ∃ y∈D, feasible a S y ∧ B y y ≤ B x x := by
    induction k generalizing x with
    | zero =>
      have he : (active a S x).card ≤ S.card := Finset.card_filter_le _ _
      omega
    | succ k ih =>
      obtain ⟨y,hy,hxy,hle⟩ := project hs hp (tangent a (active a S x)) x
      have ha (i:Fin m) (hi:i∈active a S x) : a i y = 1 := by
        have h := mem_tangent.mp hxy i hi
        rw [map_sub,sub_eq_zero] at h
        exact h.symm.trans (Finset.mem_filter.mp hi).2
      by_cases hf : feasible a S y
      · exact ⟨y,Finset.mem_image.mpr ⟨active a S x,Finset.mem_univ _,
          (hu _ y ⟨ha,hy⟩).symm⟩,hf,hle⟩
      · obtain ⟨z,hz,hact,hzx⟩ := walk hs hp hx hf ha hle
        have hlt := Finset.card_lt_card hact
        obtain ⟨v,hv,hvf,hvz⟩ := ih z hz (by omega)
        exact ⟨v,hv,hvf,hvz.trans hzx⟩
  exact fun x hx => go (S.card+1) x hx (by omega)

open Filter
open scoped Topology

lemma rescale {a:Fin m → V →ₗ[ℚ] ℚ} {S:Finset (Fin m)} {y:V} {c:ℚ}
    (h:∀ i∈S, c ≤ a i y) (hc:0<c) : feasible a S (c⁻¹ • y) := by
  intro i hi
  rw [map_smul,smul_eq_mul,← div_eq_inv_mul,le_div_iff₀ hc,one_mul]
  exact h i hi

lemma first {B:BilinForm ℚ V} (hs:B.IsSymm) {a : Fin m → V →ₗ[ℚ] ℚ}
    {S:Finset (Fin m)} {x y:V} {b:ℚ} (hx:feasible a S x)
    (hmin:∀ z:V,feasible a S z → B x x≤B z z)
    (hy:∀ i∈S,b≤a i y) : B x x*b ≤ B x y := by
  let f := fun t:ℚ => 2*(B x y - B x x*b) + t*(B y y - B x x*b^2)
  have ht : Tendsto f (𝓝[>] (0:ℚ)) (𝓝 (f 0)) :=
    (show Continuous f by unfold f; fun_prop).continuousWithinAt
  have hg : ∀ᶠ t in 𝓝[>] (0:ℚ), 0 < 1+t*b := by
    have hc : Continuous (fun t:ℚ => 1+t*b) := by fun_prop
    exact (hc.continuousWithinAt.tendsto.eventually
      (lt_mem_nhds (show (0:ℚ)<1+0*b by norm_num)))
  have hz : 0 ≤ f 0 := by
    refine ge_of_tendsto ht ?_
    filter_upwards [hg,self_mem_nhdsWithin] with t ht' ht0
    change 0<t at ht0
    have he (i:Fin m) (hi:i∈S) : 1+t*b ≤ a i (x+t • y) := by
      rw [map_add,map_smul,smul_eq_mul]
      exact add_le_add (hx _ hi) (mul_le_mul_of_nonneg_left (hy i hi) ht0.le)
    have hle := hmin _ (rescale he ht')
    rw [map_smul B,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
      ← mul_assoc,← mul_inv,← div_eq_inv_mul,le_div_iff₀ (mul_pos ht' ht'),square hs] at hle
    apply nonneg_of_mul_nonneg_right _ ht0
    unfold f
    linarith
  unfold f at hz
  linarith

end H41


open scoped Classical in
private theorem hcb41p0 : ((∀ (r m : ℕ) (Q : Matrix (Fin r) (Fin r) ℚ)
 (α : Fin m → (Fin r → ℚ) →ₗ[ℚ] ℚ),
 let B := fun u v : Fin r → ℚ => ∑ i, ∑ j, Q i j*u i*v j
 (∀ i j, Q i j=Q j i) → (∀ v, v ≠ 0 → 0 < B v v) →
 let C := ⨅ i, LinearMap.ker (α i)
 ∀ v : Fin r → ℚ,
 ∃! u : Fin r → ℚ,
   (∀ z ∈ C, B u z=0) ∧ (∀ i, α i u=α i v) ∧
   v-u ∈ C ∧ B u u ≤ B v v ∧
   ∃ (N : ℕ) (z : Fin r → ℤ), 0 < N ∧ ∀ j, (N : ℚ)*u j=z j)) := by
  classical
  intro r m Q α B hQ hp C v
  obtain ⟨hs,he⟩ := H41.toForm Q hQ
  have hp' (x:Fin r → ℚ) (hx:x≠0) : 0 < Q.toBilin' x x := by
    rw [he]
    exact hp x hx
  obtain ⟨u,hu,hc,hle⟩ := H41.project hs hp' C v
  refine ⟨u,⟨fun z hz => (he u z).symm.trans (hu z hz),?_,hc,?_,?_⟩,?_⟩
  · intro i
    have h := LinearMap.mem_ker.mp ((show C ≤ LinearMap.ker (α i) from iInf_le _ i) hc)
    rw [map_sub] at h
    exact (sub_eq_zero.mp h).symm
  · rw [he,he] at hle
    exact hle
  · let N := ∏ j,(u j).den
    have hN : 0 < N := Finset.prod_pos (fun j _ => (u j).den_pos)
    have hd (j:Fin r) : (u j).den ∣ N :=
      Finset.dvd_prod_of_mem (fun i => (u i).den) (Finset.mem_univ j)
    choose k hk using hd
    refine ⟨N,fun j => (u j).num*(k j:ℤ),hN,?_⟩
    intro j
    rw [hk j,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,mul_right_comm, Rat.den_mul_eq_num]
  · intro y hy
    refine H41.orthUnique hp' ?_ hu ?_
    · exact fun z hz => (he y z).trans (hy.1 z hz)
    · have h := C.sub_mem hc hy.2.2.1
      rwa [sub_sub_sub_cancel_left] at h
end

section
open scoped Classical in
private theorem hcb41p1 : ((∀ (A D T : Type*) (r m : ℕ) (Q : Matrix (Fin r) (Fin r) ℚ)
 (α : Fin m → Fin r → ℚ) (S : A → Finset (Fin m))
 (chart : A → (Fin r → ℚ) → D) (μ len : D → ℚ) (flag : D → T),
 let B := fun u v : Fin r → ℚ => ∑ i, ∑ j, Q i j*u i*v j
 let opt := fun η : D => μ η=1 ∧ ∀ d : D, 1 ≤ μ d → len η ≤ len d
 (∀ i j, Q i j=Q j i) → (∀ v, v ≠ 0 → 0 < B v v) →
 (∀ a, (S a).Nonempty) →
 (∀ d, ∃ a v, chart a v=d) →
 (∀ a v, len (chart a v)=B v v) →
 (∀ a v t, t ≤ μ (chart a v) ↔ ∀ i ∈ S a, t ≤ ∑ j, α i j*v j) →
 (∀ d e, ∃ a u v, flag (chart a u)=flag d ∧ flag (chart a v)=flag e ∧
   len (chart a u)=len d ∧ len (chart a v)=len e ∧
   μ (chart a u)=μ d ∧ μ (chart a v)=μ e) →
 (∃ d, 0 < μ d) →
 (∃ η, opt η) ∧
 (∀ a u v, opt (chart a u) → B u u*μ (chart a v) ≤ B u v) ∧
 (∀ η θ, opt η → opt θ → len η=len θ ∧ flag η=flag θ) ∧
 ∀ (G : Type*) [Group G] [MulAction G D] [MulAction G T]
 (H : Subgroup G),
 (∀ (g : G) d, flag (g • d)=g • flag d) →
 (∀ g ∈ H, ∀ d, μ (g • d)=μ d ∧ len (g • d)=len d) →
 ∀ η, opt η → ∀ g ∈ H, g • flag η=flag η)) := by
  classical
  intro A D T r m Q α S chart μ len flag B opt hQ hp hS hchart hlen hmu hpair hpos
  obtain ⟨hs,he⟩ := H41.toForm Q hQ
  let L := Q.toBilin'
  let f : Fin m → (Fin r → ℚ) →ₗ[ℚ] ℚ := fun i =>
    { toFun := fun v => ∑ j, α i j*v j
      map_add' := fun x y => by simp [mul_add,Finset.sum_add_distrib]
      map_smul' := fun t x => by simp [Finset.mul_sum,mul_left_comm] }
  have hB (x y) : L x y = B x y := he x y
  have hP (x:Fin r → ℚ) (hx:x≠0) : 0<L x x := (hB _ _).symm ▸ hp x hx
  have hl (a:A) (v:Fin r → ℚ) : len (chart a v) = L v v := (hlen a v).trans (hB _ _).symm
  have hfeas (a:A) (v:Fin r → ℚ) : 1 ≤ μ (chart a v) ↔ H41.feasible f (S a) v :=
    hmu a v 1
  have hval (a:A) (v:Fin r → ℚ) : ∀ i∈S a, μ (chart a v) ≤ f i v :=
    (hmu a v _).mp le_rfl
  have hder (a:A) (x:Fin r → ℚ) (hx:H41.feasible f (S a) x)
      (hmin:∀ d:D, 1 ≤ μ d → len (chart a x) ≤ len d) (v:Fin r → ℚ) :
      L x x * μ (chart a v) ≤ L x v := by
    apply H41.first hs hx _ (hval a v)
    intro y hy
    have ht := hmin (chart a y) ((hfeas a y).mpr hy)
    rw [hl,hl] at ht
    exact ht
  have deriv (a:A) (u v:Fin r → ℚ) (h:opt (chart a u)) :
      B u u*μ (chart a v) ≤ B u v := by
    rw [← hB,← hB]
    exact hder a u ((hfeas a u).mp h.1.ge) h.2 v
  have unique (d e:D) (hd:opt d) (he':opt e) : len d=len e ∧ flag d=flag e := by
    refine ⟨le_antisymm (hd.2 _ he'.1.ge) (he'.2 _ hd.1.ge),?_⟩
    obtain ⟨a,x,y,hxd,hye,hxl,hyl,hxm,hym⟩ := hpair d e
    have hx : opt (chart a x) := ⟨hxm.trans hd.1,fun z hz => hxl.trans_le (hd.2 z hz)⟩
    have hy : opt (chart a y) := ⟨hym.trans he'.1,fun z hz => hyl.trans_le (he'.2 z hz)⟩
    have hxy := deriv a x y hx
    have hyx := deriv a y x hy
    rw [hy.1,mul_one,← hB,← hB] at hxy
    rw [hx.1,mul_one,← hB,← hB] at hyx
    have h : x=y := by
      by_contra h
      have hgt := hP _ (sub_ne_zero.mpr h)
      simp only [map_sub,LinearMap.sub_apply] at hgt
      linarith
    rw [← hxd,← hye,h]
  refine ⟨?_,deriv,unique,?_⟩
  · obtain ⟨R,hR⟩ := H41.pool hs hP f
    let U := R.filter (fun x => ∃ a:A,H41.feasible f (S a) x)
    have hu : U.Nonempty := by
      obtain ⟨d,hd⟩ := hpos
      obtain ⟨a,x,rfl⟩ := hchart d
      obtain ⟨u,hur,huf,_⟩ := hR _ _ (H41.rescale (hval a x) hd)
      exact ⟨u,Finset.mem_filter.mpr ⟨hur,a,huf⟩⟩
    obtain ⟨x,hx,hmin⟩ := U.exists_min_image (fun z => L z z) hu
    obtain ⟨_,a,hax⟩ := Finset.mem_filter.mp hx
    have ht (d:D) (hd:1≤μ d) : len (chart a x) ≤ len d := by
      obtain ⟨b,y,rfl⟩ := hchart d
      obtain ⟨v,hvr,hvf,hle⟩ := hR _ _ ((hfeas b y).mp hd)
      rw [hl,hl]
      exact (hmin v (Finset.mem_filter.mpr ⟨hvr,b,hvf⟩)).trans hle
    have hne : x≠0 := by
      obtain ⟨i,hi⟩ := hS a
      intro h
      have hh := hax i hi
      rw [h,map_zero] at hh
      exact (not_le_of_gt zero_lt_one) hh
    exact ⟨chart a x,le_antisymm (le_of_mul_le_mul_left
      ((hder a x hax ht x).trans_eq (mul_one _).symm) (hP x hne))
      ((hfeas a x).mpr hax),ht⟩
  · intro G _ _ _ H hg ha η hη g h
    have hη' : opt (g • η) :=
      ⟨(ha g h η).1.trans hη.1,fun z hz => (ha g h η).2.trans_le (hη.2 z hz)⟩
    exact (hg g η).symm.trans (unique _ _ hη' hη).2
end

section
namespace HC41
open MvPolynomial

theorem lift {F A : Type*} [Field F] [CommRing A] [Algebra F A] [Algebra.Smooth F A] :
    ∃ (n : ℕ) (q : MvPolynomial (Fin n) F →ₐ[F] A) (σ : Fin n → MvPolynomial (Fin n) F),
      Function.Surjective q ∧ (∀ i, σ i - X i ∈ RingHom.ker q) ∧
      (∀ p ∈ RingHom.ker q, aeval σ p ∈ (RingHom.ker q)^2) := by
  obtain ⟨n,q,hq⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType F A)
  obtain ⟨g,hg⟩ := (Algebra.FormallySmooth.iff_split_surjection q hq).mp inferInstance
  let I := RingHom.ker q
  let π := Ideal.Quotient.mkₐ F (I^2)
  choose σ hσ using fun i : Fin n => Ideal.Quotient.mkₐ_surjective F (I^2) (g (q (X i)))
  refine ⟨n,q,σ,hq,?_,?_⟩
  · intro i
    rw [RingHom.mem_ker,map_sub,sub_eq_zero]
    have h := congrArg q.kerSquareLift (hσ i)
    exact h.trans (DFunLike.congr_fun hg (q (X i)))
  · have he : π.comp (aeval σ) = g.comp q := by
      ext i
      rw [AlgHom.comp_apply,aeval_X]
      exact hσ i
    intro p hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change (π.comp (aeval σ)) p = 0
    exact (DFunLike.congr_fun he p).trans
      ((congrArg g (show q p = 0 from hp)).trans (map_zero g))

end HC41


namespace HC41
open MvPolynomial
open scoped Pointwise
variable {F : Type*} [Field F] {n : ℕ}

theorem subst (σ : Fin n → MvPolynomial (Fin n) F) (p : MvPolynomial (Fin n) F)
    (x : Fin n → F) : eval x (aeval σ p) = eval (fun i => eval x (σ i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X]

theorem linearized (I : Ideal (MvPolynomial (Fin n) F)) (x : Fin n → F)
    (σ : Fin n → MvPolynomial (Fin n) F)
    (hI : ∀ p ∈ I, eval x p = 0) (hσ : ∀ i, σ i - X i ∈ I)
    (p : MvPolynomial (Fin n) F) :
    aeval σ p - p - ∑ i, C (eval x (pderiv i p)) * (σ i - X i) ∈ RingHom.ker (eval x) * I := by
  have hx : (fun i => eval x (σ i)) = x := by
    funext i
    simpa only [map_sub,eval_X,sub_eq_zero] using hI _ (hσ i)
  let M := RingHom.ker (eval x)
  let d := fun p : MvPolynomial (Fin n) F => ∑ i, C (eval x (pderiv i p)) * (σ i - X i)
  have hd (p : MvPolynomial (Fin n) F) : d p ∈ I :=
    I.sum_mem fun i _ => I.mul_mem_left _ (hσ i)
  change aeval σ p - p - d p ∈ M * I
  induction p using MvPolynomial.induction_on with
  | C a => simp [d, MvPolynomial.algebraMap_eq]
  | add p q hp hq =>
    have he : d (p+q) = d p + d q := by
      simp only [d, map_add, add_mul, Finset.sum_add_distrib]
    rw [map_add, he]
    convert (M * I).add_mem hp hq using 1
    ring
  | mul_X p i hp =>
    have he : d (p * X i) = d p * C (x i) + C (eval x p) * (σ i - X i) := by
      simp only [d,pderiv_mul,map_add,map_mul,eval_X,add_mul,Finset.sum_add_distrib,
        Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => by ring
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          simp [pderiv_X_of_ne (Ne.symm hji)]
        · simp
    have h1 : aeval σ p - C (eval x p) ∈ M := by
      rw [show M = RingHom.ker (eval x) from rfl, RingHom.mem_ker, map_sub, eval_C,
        subst, hx, sub_self]
    have h2 : X i - C (x i) ∈ M := by
      exact RingHom.mem_ker.mpr (by simp)
    rw [map_mul, aeval_X, he]
    convert (M * I).add_mem ((M * I).mul_mem_left (X i) hp)
      ((M * I).add_mem (Ideal.mul_mem_mul h1 (hσ i)) (Ideal.mul_mem_mul h2 (hd p))) using 1
    ring


theorem equations (I : Ideal (MvPolynomial (Fin n) F)) (x : Fin n → F)
    (σ : Fin n → MvPolynomial (Fin n) F)
    (hI : ∀ p ∈ I, eval x p = 0) (hσ : ∀ i, σ i - X i ∈ I)
    (hsq : ∀ p ∈ I, aeval σ p ∈ I^2) :
    ∃ r : MvPolynomial (Fin n) F, eval x r = 1 ∧
    ∀ y : Fin n → F, eval y r ≠ 0 →
      (∀ i, eval y (σ i) - y i =
        ∑ j, eval x (pderiv j (σ i)) * (eval y (σ j) - y j)) →
      ∀ p ∈ I, eval y p = 0 := by
  classical
  let M := RingHom.ker (eval x)
  let g := fun i => σ i - X i
  let d := fun p : MvPolynomial (Fin n) F => ∑ i, C (eval x (pderiv i p)) * g i
  let J := Ideal.span (Set.range (fun i => g i - d (σ i)))
  have hi : I ≤ M := fun p hp => RingHom.mem_ker.mpr (hI p hp)
  have h2 : I^2 ≤ M * I := by rw [sq]; exact Ideal.mul_mono hi le_rfl
  have hg (i) : g i ∈ J ⊔ M * I := by
    have h1 : aeval σ (σ i) - σ i ∈ M * I := by
      simpa only [map_sub,aeval_X] using h2 (hsq _ (hσ i))
    have hl : aeval σ (σ i) - σ i - d (σ i) ∈ M * I := linearized I x σ hI hσ (σ i)
    have hh : d (σ i) ∈ M * I := by
      simpa only [sub_sub_cancel] using (M * I).sub_mem h1 hl
    exact Submodule.mem_sup.mpr ⟨_,Ideal.subset_span ⟨i,rfl⟩,_,hh,sub_add_cancel _ _⟩
  have hle : I ≤ J ⊔ M * I := by
    intro p hp
    have hd : d p ∈ J ⊔ M * I := (J ⊔ M * I : Ideal _).sum_mem fun i _ =>
      (J ⊔ M * I : Ideal _).mul_mem_left _ (hg i)
    have ht : aeval σ p - p - d p ∈ M * I := linearized I x σ hI hσ p
    have hs : aeval σ p - p ∈ J ⊔ M * I := by
      simpa only [sub_add_cancel] using (J ⊔ M * I : Ideal _).add_mem ((le_sup_right : M * I ≤ J ⊔ M * I) ht) hd
    simpa only [sub_sub_cancel] using (J ⊔ M * I : Ideal _).sub_mem ((le_sup_right : M * I ≤ J ⊔ M * I) (h2 (hsq p hp))) hs
  obtain ⟨r,hr,hr'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := M) (N := J) (IsNoetherian.noetherian I) le_rfl hle
  refine ⟨r,sub_eq_zero.mp ?_,?_⟩
  · simpa only [map_sub,map_one] using (RingHom.mem_ker.mp hr)
  intro y hy he p hp
  have hj : J ≤ RingHom.ker (eval y) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply RingHom.mem_ker.mpr
    simpa only [d,g,map_sub,eval_X,map_sum,map_mul,eval_C,sub_eq_zero] using he i
  have hh : eval y (r * p) = 0 := RingHom.mem_ker.mp (hj (hr' (Submodule.smul_mem_pointwise_smul p r I hp)))
  rw [map_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left hy
end HC41


namespace HC41
open MvPolynomial

variable {F : Type*} [NontriviallyNormedField F] {n : ℕ}

theorem ana (p : MvPolynomial (Fin n) F) (x : Fin n → F) :
    AnalyticAt F (fun y => eval y p) x := by
  have h (i : Fin n) : AnalyticAt F (fun y : Fin n → F => y i) x :=
    (ContinuousLinearMap.proj i : (Fin n → F) →L[F] F).analyticAt x
  simpa only [aeval_eq_eval,id_eq] using! AnalyticAt.aeval_mvPolynomial (f := id) h p

private theorem dadd (a b : MvPolynomial (Fin n) F) (x : Fin n → F) :
    fderiv F (fun y => eval y (a+b)) x =
      fderiv F (fun y => eval y a) x + fderiv F (fun y => eval y b) x := by
  simp only [map_add]
  exact fderiv_fun_add (ana a x).differentiableAt (ana b x).differentiableAt

private theorem dmul (a b : MvPolynomial (Fin n) F) (x : Fin n → F) :
    fderiv F (fun y => eval y (a*b)) x =
      eval x a • fderiv F (fun y => eval y b) x + eval x b • fderiv F (fun y => eval y a) x := by
  simp only [map_mul]
  exact fderiv_fun_mul (ana a x).differentiableAt (ana b x).differentiableAt

private theorem dX (j : Fin n) (x v : Fin n → F) :
    fderiv F (fun y => eval y (X j)) x v = v j := by
  simp only [eval_X]
  exact DFunLike.congr_fun
    (ContinuousLinearMap.proj j : (Fin n → F) →L[F] F).hasFDerivAt.fderiv v

theorem grad (p : MvPolynomial (Fin n) F) (x v : Fin n → F) :
    fderiv F (fun y => eval y p) x v = ∑ i, eval x (pderiv i p) * v i := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb =>
    rw [dadd,add_apply,ha,hb]
    simp only [map_add,add_mul,Finset.sum_add_distrib]
  | mul_X a j ha =>
    have hx : (∑ i, eval x (pderiv i (X j)) * v i) = v j := by
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · simp
      · intro i _ hi
        rw [pderiv_X_of_ne hi.symm,map_zero,zero_mul]
    have he (i : Fin n) : eval x (pderiv i (a * X j)) * v i =
        eval x a * (eval x (pderiv i (X j)) * v i) + x j * (eval x (pderiv i a) * v i) := by
      rw [pderiv_mul,map_add,map_mul,map_mul,eval_X]
      ring
    rw [dmul,add_apply,smul_apply,
      smul_apply,dX,ha,eval_X]
    simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,hx,smul_eq_mul]

theorem dsq (I : Ideal (MvPolynomial (Fin n) F)) (x : Fin n → F)
    (h : ∀ p ∈ I, eval x p = 0) (p : MvPolynomial (Fin n) F) (hp : p ∈ I^2) :
    fderiv F (fun y => eval y p) x = 0 := by
  rw [pow_two] at hp
  refine Submodule.mul_induction_on hp ?_ ?_
  · intro a ha b hb
    rw [dmul,h a ha,h b hb]
    ext v
    rw [add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,zero_mul,zero_mul,add_zero]
    rfl
  · intro a b ha hb
    rw [dadd,ha,hb,add_zero]

theorem tang {A : Type*} [CommRing A] [Algebra F A] (q : MvPolynomial (Fin n) F →ₐ[F] A)
    (x : A →ₐ[F] F) (D : A →ₗ[F] F) (hD : ∀ a b, D (a*b)=x a*D b+x b*D a)
    (p : MvPolynomial (Fin n) F) :
    fderiv F (fun y => eval y p) (fun i => x (q (X i))) (fun i => D (q (X i))) = D (q p) := by
  let z := fun i => x (q (X i))
  have he (a : MvPolynomial (Fin n) F) : eval z a = x (q a) := by
    rw [← aeval_eq_eval]
    exact DFunLike.congr_fun (aeval_unique (x.comp q)).symm a
  have hd : D 1 = 0 := by
    have h := hD 1 1
    rw [one_mul,map_one x,one_mul] at h
    exact (add_right_inj (D 1)).mp ((add_zero _).trans h).symm
  change fderiv F (fun y => eval y p) z _ = D (q p)
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hq : q (C a) = a • (1:A) := (q.commutes a).trans (by rw [Algebra.smul_def,mul_one])
    simp [hq,map_smul,hd]
  | add a b ha hb =>
    rw [dadd,add_apply,ha,hb,map_add,map_add]
  | mul_X a j ha =>
    rw [dmul,add_apply,smul_apply,
      smul_apply,dX,ha,he,he,map_mul,hD,smul_eq_mul,smul_eq_mul]

end HC41


namespace HC41
theorem path {F : Type*} [NontriviallyNormedField F] [CompleteSpace F] {n : ℕ}
    (x d : Fin n → F) (f : (Fin n → F) → Fin n → F) (hf : AnalyticAt F f x)
    (h : fderiv F f x = ContinuousLinearMap.id F (Fin n → F)) :
    ∃ c : F → Fin n → F, c 0 = x ∧ AnalyticAt F c 0 ∧ HasDerivAt c d 0 ∧
      ∀ᶠ t in nhds (0 : F), f (c t) = f x + t • d := by
  let i := ContinuousLinearEquiv.refl F (Fin n → F)
  have hd : HasStrictFDerivAt f (i : _ →L[F] _) x := by
    have h' := hf.hasStrictFDerivAt
    rw [h] at h'
    exact h'
  let e := hd.toOpenPartialHomeomorph f
  have hx : x ∈ e.source := hd.mem_toOpenPartialHomeomorph_source
  have hi : AnalyticAt F e.symm (f x) := e.analyticAt_symm' (i := i) hx hf h
  let l (t : F) := f x + t • d
  have h0 : l 0 = f x := by simp [l]
  have hl : AnalyticAt F l 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hld : HasDerivAt l d 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:F)).smul_const d).const_add (f x))
  refine ⟨e.symm ∘ l,?_,?_,?_,?_⟩
  · rw [Function.comp_apply,h0]
    exact e.left_inv hx
  · have hea : AnalyticAt F e.symm (l 0) := by rw [h0];exact hi
    exact hea.comp hl
  · exact hd.to_localInverse.hasFDerivAt.comp_hasDerivAt_of_eq 0 hld h0.symm
  have ht : Filter.Tendsto l (nhds 0) (nhds (f x)) := by
    rw [← h0]
    exact hl.continuousAt
  exact ht.eventually hd.eventually_right_inverse
end HC41


namespace HC41
open MvPolynomial Filter
variable {F : Type*} [NontriviallyNormedField F] [CompleteSpace F] {n : ℕ}

theorem curve (I : Ideal (MvPolynomial (Fin n) F)) (x d : Fin n → F)
    (σ : Fin n → MvPolynomial (Fin n) F)
    (hI : ∀ p ∈ I, eval x p = 0) (hσ : ∀ i, σ i - X i ∈ I)
    (hsq : ∀ p ∈ I, aeval σ p ∈ I^2)
    (hd : ∀ i, fderiv F (fun y => eval y (σ i)) x d = d i) :
    ∃ c : F → Fin n → F, c 0 = x ∧ AnalyticAt F c 0 ∧ HasDerivAt c d 0 ∧
    ∀ᶠ t in nhds (0 : F), ∀ p ∈ I, eval (c t) p = 0 := by
  let E := Fin n → F
  let s : E → E := fun y i => eval y (σ i)
  let P : E →L[F] E := ContinuousLinearMap.pi fun i => fderiv F (fun y => eval y (σ i)) x
  have hs : AnalyticAt F s x := AnalyticAt.pi fun i => ana (σ i) x
  have hsd : HasFDerivAt s P x :=
    hasFDerivAt_pi.mpr (fun i => (ana (σ i) x).differentiableAt.hasFDerivAt)
  have hx : s x = x := by
    funext i
    simpa only [map_sub,eval_X,sub_eq_zero] using hI _ (hσ i)
  have hp (v : E) : P (P v) = P v := by
    have h0 : HasFDerivAt s P (s x) := hx.symm ▸ hsd
    have h1 : HasFDerivAt (fun y => s (s y) - s y) (P.comp P - P) x :=
      (h0.comp x hsd).sub hsd
    have h2 : HasFDerivAt (fun y => s (s y) - s y)
        (ContinuousLinearMap.pi (fun _ : Fin n => (0 : E →L[F] F))) x := by
      apply hasFDerivAt_pi.mpr
      intro i
      have h := (ana (aeval σ (σ i - X i)) x).differentiableAt.hasFDerivAt
      rw [dsq I x hI _ (hsq _ (hσ i))] at h
      simpa only [subst, map_sub, eval_X, Pi.sub_apply, s] using! h
    have he := h1.unique h2
    exact sub_eq_zero.mp (congrArg (fun A : E →L[F] E => A v) he)
  let f : E → E := fun y => y - s y + P y
  have hf : AnalyticAt F f x := (analyticAt_id.sub hs).add (P.analyticAt x)
  have hf' : fderiv F f x = ContinuousLinearMap.id F E := by
    have ht := (((hasFDerivAt_id (𝕜:=F) x).sub hsd).add (P.hasFDerivAt (x := x))).fderiv
    exact ht.trans (sub_add_cancel _ _)
  obtain ⟨c,hc,ha,hc',he⟩ := path x d f hf hf'
  obtain ⟨r,hr,heq⟩ := equations I x σ hI hσ hsq
  have hne : ∀ᶠ t in nhds (0 : F), eval (c t) r ≠ 0 := by
    exact ha.continuousAt.eventually ((ana r (c 0)).continuousAt.eventually_ne
      (by rw [hc,hr]; exact one_ne_zero))
  refine ⟨c,hc,ha,hc',?_⟩
  filter_upwards [hne,he] with t ht he
  apply heq _ ht
  have hPd : P d = d := funext hd
  have hw : s (c t) - c t = P (c t) - (P x + t • d) := by
    change c t - s (c t) + P (c t) = x - s x + P x + t • d at he
    rw [hx,sub_self,zero_add] at he
    rw [← he]
    abel
  have hv : s (c t) - c t = P (s (c t) - c t) := by
    rw [hw,map_sub,map_add,map_smul,hp,hp,hPd]
  intro i
  exact (congrFun hv i).trans (grad (σ i) x (s (c t) - c t))
end HC41

open MvPolynomial Filter

open scoped Classical in
private theorem hcb41p2 : ((∀ (F A : Type*) [NontriviallyNormedField F] [CompleteSpace F]
 [CommRing A] [Algebra F A] [Algebra.Smooth F A]
 (x : A →ₐ[F] F) (D : A →ₗ[F] F),
 (∀ a b, D (a*b)=x a*D b+x b*D a) →
 ∃ curve : F → (A →ₐ[F] F), curve 0=x ∧
   ∀ a, AnalyticAt F (fun t => curve t a) 0 ∧
     HasDerivAt (fun t => curve t a) (D a) 0)) := by
  classical
  intro F A _ _ _ _ _ x D hD
  obtain ⟨n,q,σ,hq,hσ,hsq⟩ := HC41.lift (F := F) (A := A)
  let a : Fin n → F := fun i => x (q (X i))
  let d : Fin n → F := fun i => D (q (X i))
  have hv (p : MvPolynomial (Fin n) F) : eval a p = x (q p) := by
    rw [← aeval_eq_eval]
    exact DFunLike.congr_fun (aeval_unique (x.comp q)).symm p
  have hi (p) (hp : p ∈ RingHom.ker q) : eval a p = 0 := by
    rw [hv,RingHom.mem_ker.mp hp,map_zero]
  have hd (i) : fderiv F (fun y => eval y (σ i)) a d = d i := by
    have he : q (σ i) = q (X i) := sub_eq_zero.mp (by rw [← map_sub];exact hσ i)
    exact (HC41.tang q x D hD (σ i)).trans (congrArg D he)
  obtain ⟨c,hc,ha,hc',hk⟩ := HC41.curve (RingHom.ker q) a d σ hi hσ hsq hd
  let good := fun t => RingHom.ker q.toRingHom ≤ RingHom.ker
    (aeval (c t) : MvPolynomial (Fin n) F →ₐ[F] F).toRingHom
  have hg : ∀ᶠ t in nhds 0, good t := by
    filter_upwards [hk] with t ht
    intro p hp
    change aeval (c t) p = 0
    rw [aeval_eq_eval]
    exact ht p hp
  let γ : F → (A →ₐ[F] F) := fun t =>
    if h : good t then q.liftOfSurjective hq (aeval (c t)) h else x
  have hγ (p : MvPolynomial (Fin n) F) :
      (fun t => γ t (q p)) =ᶠ[nhds 0] (fun t => eval (c t) p) := by
    filter_upwards [hg] with t ht
    simp only [γ,dite_eq_left ht,AlgHom.liftOfSurjective_apply,aeval_eq_eval]
  refine ⟨γ,?_,?_⟩
  · ext z
    obtain ⟨p,rfl⟩ := hq z
    exact (hγ p).eq_of_nhds.trans (by rw [hc,hv])
  intro z
  obtain ⟨p,rfl⟩ := hq z
  have h := HC41.ana p (c 0)
  refine ⟨(h.comp ha).congr (hγ p).symm,?_⟩
  have hh := h.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hc'
  rw [hc,show fderiv F (fun y => eval y p) a d = D (q p) from HC41.tang q x D hD p] at hh
  exact hh.congr_of_eventuallyEq (hγ p)
end

section
open scoped Classical in
private theorem hcb41p3 : ((∀ (F : Type*) [NontriviallyNormedField F] [CompleteSpace F]
 (n : ℕ),
 let M := Matrix (Fin n) (Fin n) F
 let V := (Fin n × Fin n) ⊕ Unit
 let P := MvPolynomial V F
 let X : Fin n → Fin n → P := fun i j => MvPolynomial.X (Sum.inl (i,j) : V)
 let base : V → F := Sum.elim (fun ij => if ij.1=ij.2 then 1 else 0) (fun _ => 1)
 ∀ (I : Ideal P) (E : M) (β : Fin n → ℤ),
 Matrix.det (fun i j => X i j)*MvPolynomial.X (Sum.inr () : V)-1 ∈ I →
 (∀ p ∈ I, MvPolynomial.eval base p=0) →
 let J := I+Ideal.span {p : P | ∃ i j, p=∑ k, ((X i k)*MvPolynomial.C (E k j)-
    (MvPolynomial.C (E i k) : P)*(X k j))}
 Algebra.Smooth F (P ⧸ J) →
 (∀ g : Mˣ,
   (∀ p ∈ I, MvPolynomial.eval
     (Sum.elim (fun ij => (g:M) ij.1 ij.2) (fun _ => (Matrix.det (g:M))⁻¹)) p=0) →
   (g:M)*E=E*(g:M) → ∀ i j, β i < β j → (g:M) i j=0) →
 ∀ Y : M,
 (∀ p ∈ I, ∑ a : V, MvPolynomial.eval base (MvPolynomial.pderiv a p)*
   (Sum.elim (fun ij => Y ij.1 ij.2) (fun _ => -Matrix.trace Y) a)=0) →
 Y*E=E*Y → ∀ i j, β i < β j → Y i j=0)) := by
  classical
  intro F _ _ n M V P X base I E β hdet hI J hsm hwt Y hY hcom
  let v : V → F := Sum.elim (fun ij => Y ij.1 ij.2) (fun _ => -Matrix.trace Y)
  let ε : P →ₐ[F] F := MvPolynomial.aeval base
  let D : P →ₗ[F] F := ∑ a : V, v a •
    (ε.toLinearMap.comp (MvPolynomial.pderiv a).toLinearMap)
  have dval (p : P) : D p = ∑ a : V, MvPolynomial.eval base (MvPolynomial.pderiv a p)*v a := by
    unfold D
    rw [LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro a _
    exact mul_comm _ _
  have dprod (p q : P) : D (p*q)=ε p*D q+ε q*D p := by
    rw [dval,dval,dval,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    change ε (MvPolynomial.pderiv a (p*q))*v a =
      ε p*(ε (MvPolynomial.pderiv a q)*v a)+ ε q*(ε (MvPolynomial.pderiv a p)*v a)
    rw [MvPolynomial.pderiv_mul,map_add,map_mul,map_mul]
    ring
  have dx (i j : Fin n) : D (X i j) = Y i j := by
    rw [dval,Finset.sum_eq_single (Sum.inl (i,j) : V)]
    · simp [X,v]
    · intro a _ ha
      rw [show MvPolynomial.pderiv a (X i j) = 0 from MvPolynomial.pderiv_X_of_ne ha.symm,
        map_zero,zero_mul]
    simp
  have dc (c : F) : D (MvPolynomial.C c) = 0 := by rw [dval];simp
  have ex (i j : Fin n) : ε (X i j) = (1 : M) i j := by
    rw [Matrix.one_apply]
    exact MvPolynomial.aeval_X base _
  have ec (c : F) : ε (MvPolynomial.C c) = c := MvPolynomial.eval_C c
  let r (i j : Fin n) := ∑ k, (X i k*MvPolynomial.C (E k j)-
    (MvPolynomial.C (E i k) : P)*X k j)
  let S := {p : P | ∃ i j, p=r i j}
  have hJ : J=I ⊔ Ideal.span S := Ideal.add_eq_sup
  have hr (i j : Fin n) : ε (r i j)=0 ∧ D (r i j)=0 := by
    constructor
    · simp only [r,map_sum,map_sub,map_mul,ex,ec,Finset.sum_sub_distrib]
      change ((1:M)*E) i j-(E*(1:M)) i j = 0
      rw [one_mul,mul_one,sub_self]
    simp only [r,map_sum,map_sub,dprod,dc,dx,ec,mul_zero,zero_add,add_zero]
    simp_rw [mul_comm (E _ j) (Y i _)]
    rw [Finset.sum_sub_distrib]
    change (Y*E) i j-(E*Y) i j=0
    rw [hcom,sub_self]
  have hspan (p : P) (hp : p ∈ Ideal.span S) : ε p=0 ∧ D p=0 := by
    change p ∈ Submodule.span P S at hp
    induction hp using Submodule.span_induction with
    | mem p hp => obtain ⟨i,j,rfl⟩ := hp; exact hr i j
    | zero => simp
    | add a b _ _ ha hb => simp [ha,hb]
    | smul a b _ hb => rw [smul_eq_mul,dprod,map_mul,hb.1,hb.2];simp
  have hboth (p : P) (hp : p ∈ J) : ε p=0 ∧ D p=0 := by
    rw [hJ] at hp
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hp
    have h₁ : ε a=0 := hI a ha
    have h₂ : D a=0 := (dval a).trans (hY a ha)
    simp [h₁,h₂,(hspan b hb).1,(hspan b hb).2]
  let e : (P ⧸ J) →ₐ[F] F := Ideal.Quotient.liftₐ J ε (fun a ha => (hboth a ha).1)
  let d : (P ⧸ J) →ₗ[F] F := (J.restrictScalars F).liftQ D (fun {a} ha => (hboth a ha).2)
  have dd (a b : P ⧸ J) : d (a*b)=e a*d b+e b*d a := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul]
    exact dprod p q
  obtain ⟨curve,_,hd⟩ := hcb41p2 F (P ⧸ J) e d dd
  have hh (f : (P ⧸ J) →ₐ[F] F) :
      ∀ i j, β i<β j → f (Ideal.Quotient.mk J (X i j)) = 0 := by
    let ψ := f.comp (Ideal.Quotient.mkₐ F J)
    have hj (p : P) (hp : p ∈ J) : ψ p=0 := by
      change f (Ideal.Quotient.mk J p) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp,map_zero]
    have hji (p : P) (hp : p ∈ I) : ψ p=0 := hj p (by rw [hJ];exact Ideal.mem_sup_left hp)
    let A : M := Matrix.of fun i j => ψ (X i j)
    have hA : Matrix.det A * ψ (MvPolynomial.X (Sum.inr () : V)) = 1 := by
      have h := hji _ hdet
      have he : ψ (Matrix.det (Matrix.of X)) = Matrix.det A := AlgHom.map_det ψ (Matrix.of X)
      rw [← he]
      rw [map_sub,map_mul,map_one] at h
      exact sub_eq_zero.mp h
    have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr
      (isUnit_of_mul_isUnit_left (hA.symm ▸ isUnit_one))
    let g := hunit.unit
    have hε : MvPolynomial.aeval
        (Sum.elim (fun ij : Fin n × Fin n => A ij.1 ij.2) (fun _ : Unit => (Matrix.det A)⁻¹)) = ψ := by
      apply MvPolynomial.algHom_ext
      intro a
      rw [MvPolynomial.aeval_X]
      cases a with
      | inl a => rfl
      | inr a => exact (eq_inv_of_mul_eq_one_right hA).symm
    apply hwt g
    · intro p hp
      change MvPolynomial.aeval
        (Sum.elim (fun ij : Fin n × Fin n => A ij.1 ij.2) (fun _ : Unit => (Matrix.det A)⁻¹)) p = 0
      rw [hε]
      exact hji p hp
    ext i j
    have h := hj (r i j) (by rw [hJ];exact Ideal.mem_sup_right (Ideal.subset_span ⟨i,j,rfl⟩))
    have hce (a : F) : ψ (MvPolynomial.C a) = a := ψ.commutes a
    simp only [r,map_sum,map_sub,map_mul,hce,
      Finset.sum_sub_distrib] at h
    exact sub_eq_zero.mp h
  intro i j hij
  have hder := (hd (Ideal.Quotient.mk J (X i j))).2
  have hzero : (fun t => curve t (Ideal.Quotient.mk J (X i j))) = fun _ => 0 :=
    funext (fun t => hh (curve t) i j hij)
  rw [hzero] at hder
  exact (dx i j).symm.trans (hder.unique (hasDerivAt_const _ _))
end

theorem Conjectures.EdgePublic.HcRationalOptimalCentralizerLie : (by
  classical
  exact ((∀ (r m : ℕ) (Q : Matrix (Fin r) (Fin r) ℚ)
 (α : Fin m → (Fin r → ℚ) →ₗ[ℚ] ℚ),
 let B := fun u v : Fin r → ℚ => ∑ i, ∑ j, Q i j*u i*v j
 (∀ i j, Q i j=Q j i) → (∀ v, v ≠ 0 → 0 < B v v) →
 let C := ⨅ i, LinearMap.ker (α i)
 ∀ v : Fin r → ℚ,
 ∃! u : Fin r → ℚ,
   (∀ z ∈ C, B u z=0) ∧ (∀ i, α i u=α i v) ∧
   v-u ∈ C ∧ B u u ≤ B v v ∧
   ∃ (N : ℕ) (z : Fin r → ℤ), 0 < N ∧ ∀ j, (N : ℚ)*u j=z j) ∧
(∀ (A D T : Type*) (r m : ℕ) (Q : Matrix (Fin r) (Fin r) ℚ)
 (α : Fin m → Fin r → ℚ) (S : A → Finset (Fin m))
 (chart : A → (Fin r → ℚ) → D) (μ len : D → ℚ) (flag : D → T),
 let B := fun u v : Fin r → ℚ => ∑ i, ∑ j, Q i j*u i*v j
 let opt := fun η : D => μ η=1 ∧ ∀ d : D, 1 ≤ μ d → len η ≤ len d
 (∀ i j, Q i j=Q j i) → (∀ v, v ≠ 0 → 0 < B v v) →
 (∀ a, (S a).Nonempty) →
 (∀ d, ∃ a v, chart a v=d) →
 (∀ a v, len (chart a v)=B v v) →
 (∀ a v t, t ≤ μ (chart a v) ↔ ∀ i ∈ S a, t ≤ ∑ j, α i j*v j) →
 (∀ d e, ∃ a u v, flag (chart a u)=flag d ∧ flag (chart a v)=flag e ∧
   len (chart a u)=len d ∧ len (chart a v)=len e ∧
   μ (chart a u)=μ d ∧ μ (chart a v)=μ e) →
 (∃ d, 0 < μ d) →
 (∃ η, opt η) ∧
 (∀ a u v, opt (chart a u) → B u u*μ (chart a v) ≤ B u v) ∧
 (∀ η θ, opt η → opt θ → len η=len θ ∧ flag η=flag θ) ∧
 ∀ (G : Type*) [Group G] [MulAction G D] [MulAction G T]
 (H : Subgroup G),
 (∀ (g : G) d, flag (g • d)=g • flag d) →
 (∀ g ∈ H, ∀ d, μ (g • d)=μ d ∧ len (g • d)=len d) →
 ∀ η, opt η → ∀ g ∈ H, g • flag η=flag η) ∧
(∀ (F A : Type*) [NontriviallyNormedField F] [CompleteSpace F]
 [CommRing A] [Algebra F A] [Algebra.Smooth F A]
 (x : A →ₐ[F] F) (D : A →ₗ[F] F),
 (∀ a b, D (a*b)=x a*D b+x b*D a) →
 ∃ curve : F → (A →ₐ[F] F), curve 0=x ∧
   ∀ a, AnalyticAt F (fun t => curve t a) 0 ∧
     HasDerivAt (fun t => curve t a) (D a) 0) ∧
(∀ (F : Type*) [NontriviallyNormedField F] [CompleteSpace F]
 (n : ℕ),
 let M := Matrix (Fin n) (Fin n) F
 let V := (Fin n × Fin n) ⊕ Unit
 let P := MvPolynomial V F
 let X : Fin n → Fin n → P := fun i j => MvPolynomial.X (Sum.inl (i,j) : V)
 let base : V → F := Sum.elim (fun ij => if ij.1=ij.2 then 1 else 0) (fun _ => 1)
 ∀ (I : Ideal P) (E : M) (β : Fin n → ℤ),
 Matrix.det (fun i j => X i j)*MvPolynomial.X (Sum.inr () : V)-1 ∈ I →
 (∀ p ∈ I, MvPolynomial.eval base p=0) →
 let J := I+Ideal.span {p : P | ∃ i j, p=∑ k, ((X i k)*MvPolynomial.C (E k j)-
    (MvPolynomial.C (E i k) : P)*(X k j))}
 Algebra.Smooth F (P ⧸ J) →
 (∀ g : Mˣ,
   (∀ p ∈ I, MvPolynomial.eval
     (Sum.elim (fun ij => (g:M) ij.1 ij.2) (fun _ => (Matrix.det (g:M))⁻¹)) p=0) →
   (g:M)*E=E*(g:M) → ∀ i j, β i < β j → (g:M) i j=0) →
 ∀ Y : M,
 (∀ p ∈ I, ∑ a : V, MvPolynomial.eval base (MvPolynomial.pderiv a p)*
   (Sum.elim (fun ij => Y ij.1 ij.2) (fun _ => -Matrix.trace Y) a)=0) →
 Y*E=E*Y → ∀ i j, β i < β j → Y i j=0))) := by
  exact ⟨hcb41p0, hcb41p1, hcb41p2, hcb41p3⟩
