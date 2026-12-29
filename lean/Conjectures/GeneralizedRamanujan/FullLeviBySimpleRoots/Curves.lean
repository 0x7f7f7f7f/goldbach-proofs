import Conjectures.GeneralizedRamanujan.FullLeviBySimpleRoots.Semisimple

/- SPDX-License-Identifier: Apache-2.0 -/

section
/- SPDX-License-Identifier: Apache-2.0
   Matrix tangent spaces and their base change to square-zero elements. -/
namespace FL
noncomputable section
open ResearchSupport.Defs.Ramanujan.C3
open ST

variable {K : Type} [Field K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}

def jetI (K : Type) [Field K] : Ideal (Polynomial K) := Ideal.span {Polynomial.X}
abbrev Jet (K : Type) [Field K] (d : ℕ) := (Polynomial K) ⧸ (jetI K)^d
def tau (K : Type) [Field K] (d : ℕ) : Jet K d :=
  Ideal.Quotient.mk ((jetI K)^d) Polynomial.X

theorem tau_pow (K : Type) [Field K] (d : ℕ) : tau K d ^ d = 0 := by
  rw [tau,← map_pow,Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton _)) d

theorem tau_mem (K : Type) [Field K] (i : ℕ) :
    tau K (i+2) ^ (i+1) ∈ layer (jetI K) i := by
  rw [tau,← map_pow,layer_mk]
  exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton _)) _

def fromJet {R : Type} [CommRing R] [Algebra K R] (d : ℕ)
    (u : R) (hu : u ^ d = 0) : Jet K d →ₐ[K] R :=
  Ideal.Quotient.liftₐ _ (Polynomial.aeval u) (by
    change (jetI K)^d ≤ RingHom.ker (Polynomial.aeval (R := K) u)
    rw [jetI,Ideal.span_singleton_pow,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,
       map_pow,Polynomial.aeval_X]
    exact hu)

theorem fromJet_tau {R : Type} [CommRing R] [Algebra K R] (d : ℕ)
    (u : R) (hu : u ^ d = 0) : fromJet (K := K) d u hu (tau K d) = u :=
  Polynomial.aeval_X u

def infinitesimal (K : Type) [Field K] (n : ℕ) :
    Mat n K →ₗ[K] Mat n (Jet K 2) where
  toFun X := tau K 2 • X.map (algebraMap K (Jet K 2))
  map_add' X Y := by rw [Matrix.map_add _ (map_add _),smul_add]
  map_smul' a X := by
    ext i j
    change tau K 2 * algebraMap K (Jet K 2) (a * X i j) =
      a • (tau K 2 * algebraMap K (Jet K 2) (X i j))
    rw [map_mul,mul_left_comm]
    exact (Algebra.smul_def a (tau K 2 * algebraMap K (Jet K 2) (X i j))).symm

def tangent (H : Subgroup (MatGroup n K)) : Submodule K (Mat n K) :=
  (smallSpace H (layer (jetI K) 0) (layer_sq _ _)).comap (infinitesimal K n)

theorem mem_tangent_iff (H : Subgroup (MatGroup n K)) (X : Mat n K) :
    X ∈ tangent H ↔ ∃ g : ST.GroupMatrices n (Jet K 2), Point H g ∧
      g.val = 1 + tau K 2 • X.map (algebraMap K (Jet K 2)) := by
  constructor
  · rintro ⟨_,g,hg,h⟩
    exact ⟨g,hg,by change g.val = 1 + infinitesimal K n X; rw [← h]; abel⟩
  · rintro ⟨g,hg,he⟩
    refine ⟨?_,g,hg,?_⟩
    · intro i j
      have hx : tau K 2 ∈ layer (jetI K) 0 := by simpa using tau_mem K 0
      exact (layer (jetI K) 0).mul_mem_right _ hx
    · rw [he, add_sub_cancel_left]
      rfl

theorem tangent_lift {X : Mat n K} (hX : X ∈ tangent H)
    {R : Type} [CommRing R] [Algebra K R] (j : R) (hj : j*j=0) :
    ∃ g : ST.GroupMatrices n R, Point H g ∧ g.val = 1 + j • X.map (algebraMap K R) := by
  obtain ⟨g,hg,e⟩ := (mem_tangent_iff H X).mp hX
  have h2 : j^2=0 := by rw [pow_two,hj]
  let f := fromJet (K := K) 2 j h2
  refine ⟨_,hg.map f,?_⟩
  change f.toRingHom.mapMatrix g.val = _
  rw [e,map_add,map_one]
  congr 1
  ext a b
  change f (tau K 2 * algebraMap K (Jet K 2) (X a b)) = j * algebraMap K R (X a b)
  rw [map_mul, f.commutes,show f (tau K 2) = j from fromJet_tau _ _ _]

def stable (T : TorusChart r G) (H : Subgroup (MatGroup n K)) : Prop :=
  ∀ t, ∀ x ∈ H, T.t t * x * (T.t t)⁻¹ ∈ H

def weight (T : TorusChart r G) (a : Weight r) (X : Mat n K) : Prop :=
  ∀ t, (T.t t).val * X * ((T.t t)⁻¹).val = ST.ev a t • X

def occurs (T : TorusChart r G) (H : Subgroup (MatGroup n K)) (a : Weight r) : Prop :=
  ∃ X ∈ tangent H, X ≠ 0 ∧ weight T a X

end
end FL
end

section
namespace FL
noncomputable section
open ResearchSupport.Defs.Ramanujan.C3 ST
open PI.CQ.Tangent (OH atPoint)

variable {K : Type} [Field K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}

theorem conj_point {R : Type} [CommRing R] [Algebra K R] (x : MatGroup n K)
    (h : ∀ y ∈ H, x * y * x⁻¹ ∈ H) {g : GroupMatrices n R} (hg : Point H g) :
    Point H (extGL R x * g * (extGL R x)⁻¹) := by
  obtain ⟨f,rfl⟩ := realize hg
  let z := extGL (OH H) x * uni H * (extGL (OH H) x)⁻¹
  have hp : Point H z := by
    intro p hv
    apply Subtype.ext
    funext u
    let q := atPoint (OH H) u
    have hq : Matrix.GeneralLinearGroup.map q.toRingHom (uni H) = u.val := by
      apply Units.ext
      ext i j
      exact gen_eval (true,i,j) u
    have hz : Matrix.GeneralLinearGroup.map q.toRingHom z = x * u.val * x⁻¹ := by
      rw [show z = _ from rfl,map_mul,map_mul,map_inv,hq,map_extGL,extGL_self]
    have he : (fun i => q (vec z i)) = vec (x * u.val * x⁻¹) := by
      funext i
      change q.toRingHom (vec z i) = _
      rw [← vec_map q.toRingHom, hz]
    change q (MvPolynomial.aeval (vec z) p) = 0
    rw [MvPolynomial.comp_aeval_apply,he,MvPolynomial.aeval_eq_eval]
    exact hv ⟨_,h _ u.property⟩
  have hs := hp.map f
  unfold z at hs
  rw [map_mul,map_mul,map_inv,map_extGL] at hs
  exact hs

theorem conj_lead {R : Type} [CommRing R] [Algebra K R] (j : R) (x : MatGroup n K)
    (X : Mat n K) :
    (extGL R x).val * (j • X.map (algebraMap K R)) * ((extGL R x)⁻¹).val =
      j • (x.val * X * (x⁻¹).val).map (algebraMap K R) := by
  have hxi : (extGL R x)⁻¹ = extGL R x⁻¹ := (map_inv _ _).symm
  rw [hxi,extVal,extVal,Matrix.mul_smul,Matrix.smul_mul,Matrix.map_mul,Matrix.map_mul]

theorem tangent_conj (x : MatGroup n K) (h : ∀ y ∈ H, x * y * x⁻¹ ∈ H)
    {X : Mat n K} (hX : X ∈ tangent H) : x.val * X * (x⁻¹).val ∈ tangent H := by
  obtain ⟨g,hg,e⟩ := (mem_tangent_iff H X).mp hX
  refine (mem_tangent_iff H _).mpr ⟨_,conj_point x h hg,?_⟩
  rw [Units.val_mul,Units.val_mul,e,mul_add,mul_one,add_mul,
    show (extGL (Jet K 2) x).val * ((extGL (Jet K 2) x)⁻¹).val = 1 from
      (extGL (Jet K 2) x).val_inv,conj_lead]

theorem ev_add (a b : Weight r) (t : SplitPoints r K) :
    ev (a+b) t = ev a t * ev b t := congrArg Units.val (PI.CQ.character_add a b t)

theorem ev_sub (a b : Weight r) (t : SplitPoints r K) :
    ev (a-b) t = ev a t * ev b t⁻¹ := by
  have hm : wtEval (a-b) t = wtEval a t * wtEval b t⁻¹ := by
    simp only [wtEval,Pi.sub_apply,Pi.inv_apply,inv_zpow, zpow_sub,
      Finset.prod_mul_distrib,Finset.prod_inv_distrib]
  exact congrArg Units.val hm

theorem ev_nsmul (a : Weight r) (i : ℕ) (t : SplitPoints r K) :
    ev (i • a) t = ev a t ^ i := by
  induction i with
  | zero => simp [ev,wtEval]
  | succ i ih => rw [succ_nsmul,ev_add,ih,pow_succ]

theorem weight_zero (T : TorusChart r G) (a : Weight r) : weight T a 0 := by
  intro t
  simp

theorem weight_sub {T : TorusChart r G} {a : Weight r} {X Y : Mat n K}
    (hx : weight T a X) (hy : weight T a Y) : weight T a (X-Y) := by
  intro t
  rw [mul_sub,sub_mul,hx t,hy t,smul_sub]

theorem weight_smul {T : TorusChart r G} {a : Weight r} {X : Mat n K}
    (hx : weight T a X) (u : K) : weight T a (u • X) := by
  intro t
  rw [Matrix.mul_smul,Matrix.smul_mul,hx t,smul_comm]

theorem weight_mul {T : TorusChart r G} {a b : Weight r} {X Y : Mat n K}
    (hx : weight T a X) (hy : weight T b Y) : weight T (a+b) (X*Y) := by
  intro t
  rw [ev_add,← smul_smul,← Matrix.mul_smul,← Matrix.smul_mul,← hx t,← hy t]
  simp only [mul_assoc]
  rw [← mul_assoc ((T.t t)⁻¹).val (T.t t).val,
    show ((T.t t)⁻¹).val * (T.t t).val = 1 from (T.t t).inv_val,one_mul]

theorem weight_sum {T : TorusChart r G} {a : Weight r} {ι : Type}
    (s : Finset ι) (X : ι → Mat n K) (h : ∀ i ∈ s, weight T a (X i)) :
    weight T a (∑ i ∈ s, X i) := by
  intro t
  rw [Matrix.mul_sum,Matrix.sum_mul,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi t

variable [IsAlgClosed K]

theorem matrix_spectrum (T : TorusChart r G) :
    ∃ s : Finset (Weight r), ∀ X : Mat n K, ∃ f : Weight r → Mat n K,
      (∑ a ∈ s, f a) = X ∧ ∀ a ∈ s, weight T a (f a) := by
  classical
  obtain ⟨u,A,ha,hw⟩ := ST.decompose T
  let p := u ×ˢ u
  let d := fun a : Weight r × Weight r => a.1 - a.2
  let s := p.image d
  refine ⟨s,fun X => ?_⟩
  let C := fun b : Weight r × Weight r => A b.1 * X * A b.2
  refine ⟨fun a => ∑ b ∈ p with d b = a, C b, ?_, ?_⟩
  · rw [Finset.sum_fiberwise_of_maps_to
       (show ∀ b ∈ p, d b ∈ s from fun b hb => Finset.mem_image_of_mem d hb)]
    dsimp only [p,C]
    rw [Finset.sum_product]
    simp only [← Matrix.mul_sum,← Matrix.sum_mul,ha,one_mul,mul_one]
  · intro a _
    apply weight_sum
    intro b hb
    obtain ⟨hb', rfl⟩ := Finset.mem_filter.mp hb
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hb'
    intro t
    have top := (hw t b.1 h₁).1
    have bot := (hw t⁻¹ b.2 h₂).2
    rw [map_inv] at bot
    dsimp only [d,C]
    rw [← mul_assoc,← mul_assoc,top,mul_assoc _ _ ((T.t t)⁻¹).val,bot,
        Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,ev_sub,mul_comm]

end
end FL
end

section
namespace FL
noncomputable section
open ResearchSupport.Defs.Ramanujan.C3 ST

variable {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}

theorem extract {V : Type} [AddCommGroup V] [Module K V] (S : Submodule K V)
    (s : Finset (Weight r)) (f : Weight r → V)
    (h : ∀ t : SplitPoints r K, (∑ a ∈ s, ev a t • f a) ∈ S) :
    ∀ a ∈ s, f a ∈ S := by
  intro a ha
  by_contra he
  have hz : S.mkQ (f a) ≠ 0 := mt (Submodule.Quotient.mk_eq_zero S).mp he
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one K hz
  have lin : LinearIndependent K (fun (b : Weight r) (t : SplitPoints r K) => ev b t) :=
    PI.CQ.char_independent
  let c := fun b => l (S.mkQ (f b))
  have eq : ∑ b ∈ s, c b • (fun t : SplitPoints r K => ev b t) = 0 := by
    funext t
    have hb := congrArg l ((Submodule.Quotient.mk_eq_zero S).mpr (h t))
    change l (S.mkQ _) = _ at hb
    simp only [map_sum,map_smul,map_zero,smul_eq_mul] at hb
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,c]
    simpa only [mul_comm] using hb
  exact one_ne_zero (hl.symm.trans (linearIndependent_iff'.mp lin s c eq a ha))

theorem decomp (T : TorusChart r G) (H : Subgroup (MatGroup n K)) (hstable : stable T H)
    (X : Mat n K) (hx : X ∈ tangent H) :
    ∃ s : Finset (Weight r), ∃ f : Weight r → Mat n K, (∑ a ∈ s, f a) = X ∧
      ∀ a ∈ s, f a ∈ tangent H ∧ weight T a (f a) := by
  obtain ⟨s,hs⟩ := matrix_spectrum T
  obtain ⟨f,he,hf⟩ := hs X
  have hk : ∀ t : SplitPoints r K, (∑ a ∈ s, ev a t • f a) ∈ tangent H := by
    intro t
    have h := tangent_conj (T.t t) (hstable t) hx
    rw [← he,Matrix.mul_sum,Matrix.sum_mul] at h
    exact (Finset.sum_congr rfl fun a ha => hf a ha t) ▸ h
  exact ⟨s,f,he,fun a ha => ⟨extract _ s f hk _ ha,hf _ ha⟩⟩

theorem relative (T : TorusChart r G) (L : Submodule K (Mat n K)) (a : Weight r) (X : Mat n K)
    (h : ∀ t, (T.t t).val * X * ((T.t t)⁻¹).val - ev a t • X ∈ L) :
    ∃ Y : Mat n K, weight T a Y ∧ X - Y ∈ L := by
  classical
  obtain ⟨s,hs⟩ := matrix_spectrum T
  obtain ⟨f,he,hf⟩ := hs X
  let f' := fun b => if b ∈ s then f b else 0
  let e := fun b => if b = a then X else 0
  let u := insert a s
  have hq : ∀ t : SplitPoints r K, (∑ b ∈ u, ev b t • (f' b - e b)) ∈ L := by
    intro t
    simp only [smul_sub,Finset.sum_sub_distrib]
    have e₁ : ∑ b ∈ u, ev b t • f' b = (T.t t).val * X * ((T.t t)⁻¹).val := by
      rw [← he,Matrix.mul_sum,Matrix.sum_mul]
      symm
      refine (Finset.sum_congr rfl (fun b hb => ?_)).trans
        (Finset.sum_subset (show s ⊆ u from Finset.subset_insert _ _) (fun b _ hb => ?_))
      · simpa only [f',ite_eq_left hb] using hf b hb t
      · simp [f',hb]
    rw [e₁,Finset.sum_eq_single a]
    · simpa only [e,ite_true] using h t
    · intro b _ hb; simp [e,hb]
    · simp [u]
  have hx := extract L u (fun b => f' b - e b) hq a (Finset.mem_insert_self _ _)
  refine ⟨f' a,?_,?_⟩
  · by_cases ha : a ∈ s
    · simpa [f',ha] using hf a ha
    · simpa [f',ha] using weight_zero T a
  · simpa [e] using L.neg_mem hx

end
end FL
end

section
namespace FL
noncomputable section
open ST Polynomial
open ResearchSupport.Defs.Ramanujan.C3

variable {K : Type} [Field K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}

def cut (K : Type) [Field K] (d : ℕ) : K[X] →ₐ[K] Jet K d :=
  Ideal.Quotient.mkₐ K ((jetI K)^d)

theorem cut_X (K : Type) [Field K] (d : ℕ) : cut K d X = tau K d := rfl

theorem cut_C (K : Type) [Field K] (d : ℕ) (a : K) :
    cut K d (C a) = algebraMap K (Jet K d) a := (cut K d).commutes a

theorem cut_aeval (K : Type) [Field K] (d : ℕ) :
    Polynomial.aeval (R := K) (tau K d) = cut K d := by
  apply Polynomial.algHom_ext
  exact aeval_X _

theorem cut_eq {p q : K[X]} {d : ℕ} :
    cut K d p = cut K d q ↔ X^d ∣ p-q := by
  change Ideal.Quotient.mk _ p = Ideal.Quotient.mk _ q ↔ _
  rw [Ideal.Quotient.eq,jetI,Ideal.span_singleton_pow,Ideal.mem_span_singleton]

theorem cut_zero {p : K[X]} {d : ℕ} : cut K d p = 0 ↔ X^d ∣ p := by
  change Ideal.Quotient.mk _ p = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem,jetI,Ideal.span_singleton_pow,Ideal.mem_span_singleton]

theorem cut_all {p q : K[X]} (h : ∀ d : ℕ, 2 ≤ d → cut K d p = cut K d q) : p = q := by
  apply sub_eq_zero.mp
  ext i
  rw [coeff_zero]
  exact X_pow_dvd_iff.mp (cut_eq.mp (h (i+2) (by omega))) i (by omega)

def topCoeff (K : Type) [Field K] (i : ℕ) : Jet K (i+2) :=
  tau K (i+2) ^ (i+1)

theorem top_mem (K : Type) [Field K] (i : ℕ) : topCoeff K i ∈ layer (jetI K) i :=
  tau_mem K i

theorem top_sq (K : Type) [Field K] (i : ℕ) : topCoeff K i * topCoeff K i = 0 :=
  ST.small_mul (layer (jetI K) i) (layer_sq _ _) (top_mem K i) (top_mem K i)

theorem top_eval {i : ℕ} (p : K[X]) :
    topCoeff K i * cut K (i+2) p =
    topCoeff K i * algebraMap K (Jet K (i+2)) (p.coeff 0) := by
  change cut K (i+2) X ^ (i+1) * cut K (i+2) p = cut K (i+2) X ^ (i+1) * _
  rw [← cut_C,← map_pow,← map_mul,← map_mul,cut_eq,← mul_sub,pow_succ]
  exact mul_dvd_mul_left _ (X_dvd_iff.mpr (by simp))

theorem top_repr {i : ℕ} {x : Jet K (i+2)} (hx : x ∈ layer (jetI K) i) :
    ∃ a : K, x = topCoeff K i * algebraMap K (Jet K (i+2)) a := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [layer_mk,jetI,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hx
  obtain ⟨q,rfl⟩ := hx
  refine ⟨q.coeff 0,?_⟩
  change cut K (i+2) (X ^ (i+1) * q) = _
  rw [map_mul,map_pow,cut_X]
  exact top_eval q

theorem top_ne (K : Type) [Field K] (i : ℕ) : topCoeff K i ≠ 0 := by
  change cut K (i+2) X ^ (i+1) ≠ 0
  rw [← map_pow,ne_eq,cut_zero]
  intro h
  have hz := X_pow_dvd_iff.mp h (i+1) (by omega)
  simp at hz

theorem top_cancel {i : ℕ} {x y : K}
    (h : topCoeff K i * algebraMap K (Jet K (i+2)) x =
      topCoeff K i * algebraMap K (Jet K (i+2)) y) : x = y := by
  by_contra he
  have hu : IsUnit (algebraMap K (Jet K (i+2)) (x-y)) :=
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr he)).map _
  apply top_ne K i
  apply hu.mul_left_inj.mp
  rw [zero_mul,map_sub,mul_sub,h,sub_self]

def evaluateZero (K : Type) [Field K] (i : ℕ) : Jet K (i+1) →ₐ[K] K :=
  fromJet (i+1) 0 (zero_pow (Nat.succ_ne_zero _))

theorem at_zero_cut (p : K[X]) (i : ℕ) :
    evaluateZero K i (cut K (i+1) p) = p.coeff 0 := by
  change aeval (0 : K) p = _
  rw [aeval_def,coeff_zero_eq_eval_zero]
  exact eval₂_at_apply (RingHom.id K) (r := 0) (p := p)

theorem zero_iff {i : ℕ} {x : Jet K (i+2)} :
    evaluateZero K (i+1) x = 0 ↔ x ∈ baseIdeal (jetI K) i := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [baseIdeal_mk]
  change evaluateZero K (i+1) (cut K (i+2) p) = 0 ↔ p ∈ Ideal.span ({X} : Set K[X])
  rw [Ideal.mem_span_singleton,X_dvd_iff,at_zero_cut]

def toTop (K : Type) [Field K] (i : ℕ) : Jet K 2 →ₐ[K] Jet K (i+2) :=
  fromJet 2 (topCoeff K i) (by rw [pow_two,top_sq])

theorem toTop_tau (K : Type) [Field K] (i : ℕ) :
    toTop K i (tau K 2) = topCoeff K i := fromJet_tau _ _ _

theorem toTop_inj (K : Type) [Field K] (i : ℕ) : Function.Injective (toTop K i) := by
  rw [RingHom.injective_iff_ker_eq_bot,eq_bot_iff]
  intro x hx
  rw [RingHom.mem_ker] at hx
  have he : (evaluateZero K (i+1)).comp ((toTop K i).comp (cut K 2)) =
      (evaluateZero K 1).comp (cut K 2) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply,AlgHom.comp_apply,AlgHom.comp_apply,cut_X,toTop_tau,
      zero_iff.mpr (layer_le _ _ (top_mem K i))]
    exact (fromJet_tau 2 (0 : K) (zero_pow (by decide))).symm
  have hz : evaluateZero K 1 x = 0 := by
    obtain ⟨p,hp⟩ : ∃ p, cut K 2 p = x := Ideal.Quotient.mk_surjective x
    have h := DFunLike.congr_fun he p
    rw [AlgHom.comp_apply,AlgHom.comp_apply,AlgHom.comp_apply,hp,hx,map_zero] at h
    exact h.symm
  have hm : x ∈ layer (jetI K) 0 := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [layer_mk,pow_one]
    exact (baseIdeal_mk (jetI K) 0 p).mp (zero_iff.mp hz)
  obtain ⟨a,ha⟩ := top_repr hm
  rw [ha,topCoeff,pow_one,map_mul,toTop_tau,AlgHom.commutes] at hx
  have az : a = 0 := top_cancel (i := i) (by rw [hx,map_zero,mul_zero])
  rw [ha,az,map_zero,mul_zero]
  exact Ideal.zero_mem _

end
end FL
end

section
namespace FL
noncomputable section
open ST Polynomial
open ResearchSupport.Defs.Ramanujan.C3

variable {K : Type} [Field K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}

def dilation {R : Type} [CommRing R] [Algebra K R] (u : R) (X : Mat n K) : Mat n R :=
  u • X.map (algebraMap K R)

theorem dilation_map {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (f : R →ₐ[K] S) (u : R) (X : Mat n K) :
    f.toRingHom.mapMatrix (dilation u X) = dilation (f u) X := by
  ext i j
  change f (u * algebraMap K R (X i j)) = f u * algebraMap K S (X i j)
  rw [map_mul,AlgHom.commutes]

theorem dilation_add {R : Type} [CommRing R] [Algebra K R] (u : R) (X Y : Mat n K) :
    dilation u (X+Y) = dilation u X + dilation u Y := by
  rw [dilation,dilation,dilation,Matrix.map_add _ (map_add _),smul_add]

theorem dilation_sub {R : Type} [CommRing R] [Algebra K R] (u : R) (X Y : Mat n K) :
    dilation u (X-Y) = dilation u X - dilation u Y := by
  rw [dilation,dilation,dilation,Matrix.map_sub _ (map_sub _),smul_sub]

theorem dilation_scale {R : Type} [CommRing R] [Algebra K R] (u : R) (a : K) (X : Mat n K) :
    dilation u (a • X) = dilation (algebraMap K R a * u) X := by
  ext i j
  change u * algebraMap K R (a * X i j) = algebraMap K R a * u * algebraMap K R (X i j)
  rw [map_mul,mul_left_comm,mul_assoc]

theorem dilation_mul {R : Type} [CommRing R] [Algebra K R] (u v : R) (X Y : Mat n K) :
    dilation u X * dilation v Y = dilation (u*v) (X*Y) := by
  rw [dilation,dilation,dilation,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.map_mul]

theorem dilation_eq_zero {R : Type} [CommRing R] [Algebra K R] (u : R) :
    dilation u (0 : Mat n K) = 0 := by
  rw [dilation, Matrix.map_zero _ (map_zero _), smul_zero]

theorem dilation_zero {R : Type} [CommRing R] [Algebra K R] (X : Mat n K) :
    dilation (0 : R) X = 0 := by rw [dilation,zero_smul]

theorem dilation_inj {i : ℕ} : Function.Injective
    (dilation (topCoeff K i) : Mat n K → Mat n (Jet K (i+2))) := by
  intro x y h
  ext a b
  exact top_cancel (i := i) (congrArg (fun z : Mat n (Jet K (i+2)) => z a b) h)

theorem point_of_map {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (f : R →ₐ[K] S) (hf : Function.Injective f) {g : GroupMatrices n R}
    (h : Point H (Matrix.GeneralLinearGroup.map f.toRingHom g)) : Point H g := by
  intro p hp
  apply hf
  rw [map_zero,MvPolynomial.comp_aeval_apply]
  have hv : (fun i => f (vec g i)) = vec (Matrix.GeneralLinearGroup.map f.toRingHom g) :=
    funext (fun i => (vec_map f.toRingHom _ i).symm)
  rw [hv]
  exact h p hp

theorem smallUnit {R : Type} [CommRing R] [Algebra K R] (u : R) (hu : u*u = 0) (X : Mat n K) :
    (1 + dilation u X) * (1 - dilation u X) = 1 := by
  rw [add_mul,one_mul,mul_sub,mul_one,dilation_mul,hu,dilation_zero]
  abel

theorem tangent_of_top {X : Mat n K} {i : ℕ} (g : GroupMatrices n (Jet K (i+2)))
    (hg : Point H g) (he : g.val = 1 + dilation (topCoeff K i) X) : X ∈ tangent H := by
  let y := Units.mkOfMulEqOne _ _ (smallUnit (tau K 2) (by rw [← pow_two,tau_pow]) X)
  have h : Matrix.GeneralLinearGroup.map (toTop K i).toRingHom y = g := by
    apply Units.ext
    change (toTop K i).toRingHom.mapMatrix (1 + dilation (tau K 2) X) = g.val
    rw [he,map_add,map_one,dilation_map,toTop_tau]
  exact (mem_tangent_iff _ _).mpr ⟨y,point_of_map (toTop K i) (toTop_inj K i) (h.symm ▸ hg),rfl⟩

theorem top_vanish (X : Mat n K) (i : ℕ) {Y : Mat n (Jet K (i+2))}
    (hY : (evaluateZero K (i+1)).toRingHom.mapMatrix Y = 1) :
    dilation (topCoeff K i) X * Y = dilation (topCoeff K i) X := by
  have h : dilation (topCoeff K i) X * (Y - 1) = 0 := by
    apply ST.small_product _ _ (layer_mul (jetI K) i)
    · intro a b
      exact (layer (jetI K) i).mul_mem_right _ (top_mem K i)
    · intro a b
      apply zero_iff.mp
      have h := congrArg (fun M : Mat n K => M a b)
        (show (evaluateZero K (i+1)).toRingHom.mapMatrix (Y-1) = 0 by
          rw [map_sub,hY,map_one,sub_self])
      exact h
  rwa [mul_sub,mul_one,sub_eq_zero] at h

theorem diff_tangent {X : Mat n K} {i : ℕ} {g h : GroupMatrices n (Jet K (i+2))}
    (hg : Point H g) (hh : Point H h)
    (h0 : Matrix.GeneralLinearGroup.map (evaluateZero K (i+1)).toRingHom h = 1)
    (he : g.val - h.val = dilation (topCoeff K i) X) : X ∈ tangent H := by
  apply tangent_of_top (g*h⁻¹) (hg.mul hh.inv)
  have hv : (evaluateZero K (i+1)).toRingHom.mapMatrix (h⁻¹).val = 1 := by
    exact congrArg Units.val (show Matrix.GeneralLinearGroup.map
      (evaluateZero K (i+1)).toRingHom h⁻¹ = 1 by rw [map_inv,h0,inv_one])
  rw [Units.val_mul,← sub_add_cancel g.val h.val,he,add_mul,top_vanish X i hv,
      show h.val * (h⁻¹).val = 1 from h.val_inv]
  exact add_comm _ _

theorem tangent_adjust {i : ℕ} {g : GroupMatrices n (Jet K (i+2))}
    (hg : Point H g) (h0 : Matrix.GeneralLinearGroup.map (evaluateZero K (i+1)).toRingHom g = 1)
    {X : Mat n K} (hX : X ∈ tangent H) :
    ∃ y : GroupMatrices n (Jet K (i+2)), Point H y ∧
      y.val = g.val + dilation (topCoeff K i) X := by
  obtain ⟨u,hu,e⟩ := tangent_lift hX _ (top_sq K i)
  refine ⟨u*g,hu.mul hg,?_⟩
  have hv : (evaluateZero K (i+1)).toRingHom.mapMatrix g.val = 1 := congrArg Units.val h0
  rw [Units.val_mul,e,add_mul,one_mul]
  exact congrArg (g.val + ·) (top_vanish X i hv)

end
end FL
end

section
namespace FL
noncomputable section
open ST Polynomial
open ResearchSupport.Defs.Ramanujan.C3

variable {K : Type} [Field K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

def polyVal (u : R) : Mat n K[X] →+* Mat n R :=
  (Polynomial.aeval (R := K) u).toRingHom.mapMatrix

theorem polyVal_apply (u : R) (P : Mat n K[X]) (i j : Fin n) :
    polyVal u P i j = Polynomial.aeval u (P i j) := rfl

theorem map_polyVal (f : R →ₐ[K] S) (u : R) (P : Mat n K[X]) :
    f.toRingHom.mapMatrix (polyVal u P) = polyVal (f u) P := by
  ext i j
  exact (aeval_algHom_apply f u (P i j)).symm

theorem polyVal_top (u : R) (d : ℕ) (Y : Mat n K) :
    polyVal u (dilation (X^d : K[X]) Y) = dilation (u^d) Y := by
  change (aeval u).toRingHom.mapMatrix _ = _
  rw [dilation_map,aeval_X_pow]

def equivariant (T : TorusChart r G) (a : Weight r) (P : Mat n K[X]) : Prop :=
  ∀ {R : Type} [CommRing R] [Algebra K R] (u : R) (t : SplitPoints r K),
    (extGL R (T.t t)).val * polyVal u P * ((extGL R (T.t t))⁻¹).val =
      polyVal (algebraMap K R (ev a t)*u) P

theorem eqv_one (T : TorusChart r G) (a : Weight r) : equivariant T a 1 := by
  intro R _ _ u t
  rw [map_one,map_one,mul_one]
  exact (extGL R (T.t t)).val_inv

variable {T : TorusChart r G} {a : Weight r} {P Q : Mat n K[X]}

theorem equivariant.add (hP : equivariant T a P) (hQ : equivariant T a Q) :
    equivariant T a (P+Q) := by
  intro R _ _ u t
  rw [map_add,mul_add,add_mul,hP u t,hQ u t,map_add]

theorem equivariant.sub (hP : equivariant T a P) (hQ : equivariant T a Q) :
    equivariant T a (P-Q) := by
  intro R _ _ u t
  rw [map_sub,mul_sub,sub_mul,hP u t,hQ u t,map_sub]

theorem equivariant.mul (hP : equivariant T a P) (hQ : equivariant T a Q) :
    equivariant T a (P*Q) := by
  intro R _ _ u t
  rw [map_mul,map_mul,← hP u t,← hQ u t]
  let g := extGL R (T.t t)
  simp only [mul_assoc]
  rw [← mul_assoc (g⁻¹).val g.val, show (g⁻¹).val * g.val = 1 from g.inv_val, one_mul]

theorem eqv_mono (T : TorusChart r G) (a : Weight r) (d : ℕ) {Y : Mat n K}
    (hw : weight T (d • a) Y) :
    equivariant T a (dilation (X^d : K[X]) Y) := by
  intro R _ _ u t
  rw [polyVal_top,polyVal_top]
  change (extGL R (T.t t)).val * (u^d • Y.map (algebraMap K R)) *
    ((extGL R (T.t t))⁻¹).val = _
  rw [conj_lead, hw t, ev_nsmul,mul_pow,← map_pow]
  exact dilation_scale _ _ _

def subVar (P : Mat n K[X]) (c : K) := polyVal (C c * X) P

theorem eval_subVar (P : Mat n K[X]) (c : K) (u : R) :
    polyVal u (subVar P c) = polyVal (algebraMap K R c * u) P := by
  change (aeval u).toRingHom.mapMatrix (polyVal (C c * X) P) = _
  rw [map_polyVal,map_mul,aeval_C,aeval_X]

theorem equivariant.subVar (hP : equivariant T a P) (c : K) :
    equivariant T a (FL.subVar P c) := by
  intro R _ _ u t
  rw [eval_subVar,eval_subVar,hP _ t,mul_left_comm (algebraMap K R (ev a t))]

theorem polyVal_zero (P : Mat n K[X]) (R : Type) [CommRing R] [Algebra K R]
    (h : polyVal (0 : K) P = 1) : polyVal (0 : R) P = 1 := by
  have e := map_polyVal (Algebra.ofId K R) (0 : K) P
  rw [h,map_one,map_zero] at e
  exact e.symm

theorem layer_extract {i : ℕ} {Y : Mat n (Jet K (i+2))} (h :
    (down K (jetI K) i).toRingHom.mapMatrix Y = polyVal (tau K (i+1)) P) :
    ∃ Z : Mat n K, Y = polyVal (tau K (i+2)) P + dilation (topCoeff K i) Z := by
  let d := down K (jetI K) i
  have hd : d (tau K (i+2)) = tau K (i+1) := Ideal.Quotient.factor_mk (Ideal.pow_le_pow_right (I := jetI K) (show i+1 ≤ i+2 by omega)) X
  have he : d.toRingHom.mapMatrix (Y - polyVal (tau K (i+2)) P) = 0 := by
    rw [map_sub,map_polyVal,hd]
    exact sub_eq_zero.mpr h
  have hE (a b : Fin n) : (Y - polyVal (tau K (i+2)) P) a b ∈ layer (jetI K) i :=
    congrArg (fun M : Mat n (Jet K (i+1)) => M a b) he
  choose f hf using fun a b => top_repr (hE a b)
  refine ⟨Matrix.of f,?_⟩
  rw [add_comm (polyVal _ _),← sub_eq_iff_eq_add]
  exact Matrix.ext hf

theorem layer_cut {i : ℕ} (Z : Mat n K) :
    (down K (jetI K) i).toRingHom.mapMatrix (dilation (topCoeff K i) Z) = 0 := by
  have hz : down K (jetI K) i (topCoeff K i) = 0 := top_mem K i
  rw [dilation_map,hz,dilation_zero]

theorem top_reduce {i : ℕ} (Z : Mat n K) :
    (evaluateZero K (i+1)).toRingHom.mapMatrix (dilation (topCoeff K i) Z) = 0 := by
  have hz := zero_iff.mpr (layer_le (jetI K) i (top_mem K i))
  rw [dilation_map,hz,dilation_zero]

theorem polyVal_all {P Q : Mat n K[X]}
    (h : ∀ d : ℕ, 2 ≤ d → polyVal (tau K d) P = polyVal (tau K d) Q) : P = Q := by
  ext a b : 1
  apply cut_all
  intro d hd
  have e := congrArg (fun M : Mat n (Jet K d) => M a b) (h d hd)
  change polyVal (tau K d) P a b = polyVal (tau K d) Q a b at e
  rw [polyVal_apply,polyVal_apply,cut_aeval] at e
  exact e

end
end FL
end

section
namespace FL
noncomputable section
open ST Polynomial
open ResearchSupport.Defs.Ramanujan.C3

variable {K : Type} [Field K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}
variable {T : TorusChart r G} {a : Weight r} {P Q : Mat n K[X]}

def stretch (d : ℕ) (z : K) : Jet K d →ₐ[K] Jet K d :=
  fromJet d (algebraMap K (Jet K d) z * tau K d) (by
    rw [mul_pow,tau_pow,mul_zero])

theorem stretch_tau (d : ℕ) (z : K) :
    stretch d z (tau K d) = algebraMap K (Jet K d) z * tau K d := fromJet_tau _ _ _

theorem stretch_top (i : ℕ) (z : K) :
    stretch (i+2) z (topCoeff K i) =
      algebraMap K (Jet K (i+2)) (z^(i+1)) * topCoeff K i := by
  rw [topCoeff,map_pow,stretch_tau,mul_pow,map_pow]

theorem adj_top (i : ℕ) (x : MatGroup n K) (Y : Mat n K) :
    (extGL (Jet K (i+2)) x).val * dilation (topCoeff K i) Y *
      ((extGL (Jet K (i+2)) x)⁻¹).val =
        dilation (topCoeff K i) (x.val * Y * (x⁻¹).val) := conj_lead _ _ _

theorem leading_error {i : ℕ} {Y : Mat n K} {g : GroupMatrices n (Jet K (i+2))}
    (hP : equivariant T a P)
    (he : g.val = polyVal (tau K (i+2)) P + dilation (topCoeff K i) Y)
    (t : SplitPoints r K) :
    ((extGL (Jet K (i+2)) (T.t t)) * g * (extGL (Jet K (i+2)) (T.t t))⁻¹).val -
      (Matrix.GeneralLinearGroup.map (stretch (i+2) (ev a t)).toRingHom g).val =
        dilation (topCoeff K i) ((T.t t).val * Y * ((T.t t)⁻¹).val -
          ev ((i+1) • a) t • Y) := by
  let f := stretch (i+2) (ev a t)
  change _ - f.toRingHom.mapMatrix g.val = _
  dsimp only [f]
  rw [Units.val_mul,Units.val_mul,he,map_add,map_polyVal,stretch_tau,dilation_map,
    stretch_top,mul_add,add_mul,hP _ t,adj_top,dilation_sub,dilation_scale,ev_nsmul]
  abel

theorem correct_homogeneous [IsAlgClosed K] (hs : stable T H)
    {i : ℕ} {g : GroupMatrices n (Jet K (i+2))} (hg : Point H g)
    (hP : equivariant T a P) (h0 : polyVal (0 : K) P = 1)
    (h : (down K (jetI K) i).toRingHom.mapMatrix g.val = polyVal (tau K (i+1)) P) :
    ∃ (Y : Mat n K) (v : GroupMatrices n (Jet K (i+2))),
      weight T ((i+1) • a) Y ∧ Point H v ∧
      v.val = polyVal (tau K (i+2)) P + dilation (topCoeff K i) Y := by
  obtain ⟨Z,hZ⟩ := layer_extract h
  have base (X : Mat n K) {u : GroupMatrices n (Jet K (i+2))} (z : Jet K (i+2))
      (hz : evaluateZero K (i+1) z = 0)
      (he : u.val = polyVal z P + dilation (topCoeff K i) X) :
      Matrix.GeneralLinearGroup.map (evaluateZero K (i+1)).toRingHom u = 1 := by
    apply Units.ext
    change (evaluateZero K (i+1)).toRingHom.mapMatrix u.val = 1
    rw [he,map_add,map_polyVal,hz,h0,top_reduce,add_zero]
  have ht : evaluateZero K (i+1) (tau K (i+2)) = 0 := fromJet_tau _ _ _
  have hz (t : SplitPoints r K) : (T.t t).val * Z * ((T.t t)⁻¹).val -
      ev ((i+1) • a) t • Z ∈ tangent H := by
    let f := stretch (i+2) (ev a t)
    refine diff_tangent (conj_point _ (hs t) hg) (hg.map f) ?_ (leading_error hP hZ t)
    apply base ((ev a t)^(i+1) • Z) (f (tau K (i+2)))
    · rw [show f = _ from rfl,stretch_tau,map_mul,ht,mul_zero]
    · change f.toRingHom.mapMatrix g.val = _
      unfold f
      rw [hZ,map_add,map_polyVal,dilation_map,stretch_top,dilation_scale]
  obtain ⟨Y,hY,hy⟩ := relative T (tangent H) _ Z hz
  obtain ⟨v,hv,e⟩ := tangent_adjust hg (base Z _ ht hZ) ((tangent H).neg_mem hy)
  refine ⟨Y,v,hY,hv,?_⟩
  rw [e,hZ,neg_sub,dilation_sub]
  abel

theorem exact_top {i : ℕ} {Y Z : Mat n K} {g : GroupMatrices n (Jet K (i+2))}
    (hP : equivariant T a P)
    (hg : g.val = polyVal (tau K (i+2)) P + dilation (topCoeff K i) Y)
    (hQ : equivariant T a Q)
    (he : (g⁻¹).val = polyVal (tau K (i+2)) Q + dilation (topCoeff K i) Z)
    (hw : weight T ((i+1) • a) Y) :
    weight T ((i+1) • a) Z := by
  intro t
  have e := leading_error hP hg t
  rw [hw t, sub_self, dilation_eq_zero] at e
  let u := extGL (Jet K (i+2)) (T.t t)
  let f := stretch (i+2) (ev a t)
  have eg : u*g*u⁻¹ = Matrix.GeneralLinearGroup.map f.toRingHom g :=
    Units.ext (sub_eq_zero.mp e)
  have ei : u*g⁻¹*u⁻¹ = Matrix.GeneralLinearGroup.map f.toRingHom g⁻¹ := by
    rw [map_inv,← eg,mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc]
  have b := leading_error hQ he t
  rw [ei,sub_self] at b
  apply sub_eq_zero.mp
  exact dilation_inj (i := i) (b.symm.trans (dilation_eq_zero _).symm)

end
end FL
end

section
namespace FL
noncomputable section
open ST ResearchSupport.Defs.Ramanujan.C3

variable {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}

theorem finite_weights (T : TorusChart r G) :
    Set.Finite {a : Weight r | ∃ X : Mat n K, X ≠ 0 ∧ weight T a X} := by
  classical
  obtain ⟨s,hs⟩ := matrix_spectrum T
  apply s.finite_toSet.subset
  rintro a ⟨X,hX,hw⟩
  by_contra ha
  obtain ⟨f,he,hf⟩ := hs X
  let v := fun b : Weight r => if b = a then X else 0
  let w := fun b => if b ∈ s then f b else 0
  have h (t : SplitPoints r K) :
      ∑ b ∈ insert a s, ev b t • v b = ∑ b ∈ insert a s, ev b t • w b := by
    rw [Finset.sum_eq_single a]
    · unfold v
      rw [ite_eq_left rfl, ← hw t, ← he, Matrix.mul_sum, Matrix.sum_mul]
      refine (Finset.sum_congr rfl (fun b hb => ?_)).trans
        (Finset.sum_subset (Finset.subset_insert a s) (fun b _ hb => ?_))
      · simpa only [w,ite_eq_left hb] using hf b hb t
      · simp [w,hb]
    · intro b _ hb
      simp [v,hb]
    · simp
  have e := ST.coeffs _ v w h a (Finset.mem_insert_self _ _)
  change a ∉ s at ha
  exact hX (by simpa [v,w,ha] using e)

theorem finite_occurs (T : TorusChart r G) (H : Subgroup (MatGroup n K)) :
    Set.Finite {a : Weight r | occurs T H a} := by
  apply (finite_weights T).subset
  rintro a ⟨X,_,hx,hw⟩
  exact ⟨X,hx,hw⟩

theorem high (T : TorusChart r G) {a : Weight r} (ha : a ≠ 0) :
    ∃ N : ℕ, ∀ i : ℕ, N < i → ∀ X : Mat n K, weight T (i • a) X → X = 0 := by
  have hf := (finite_weights T).preimage (IsAddTorsionFree.nsmul_left_injective ha).injOn
  obtain ⟨N,hN⟩ := hf.bddAbove
  refine ⟨N, fun i hi X hw => ?_⟩
  by_contra hX
  exact hi.not_ge (hN (show i ∈ (fun m : ℕ => m • a) ⁻¹'
    {b : Weight r | ∃ Y : Mat n K, Y ≠ 0 ∧ weight T b Y} from ⟨X,hX,hw⟩))

end
end FL
end

section
namespace FL
noncomputable section
open ST Polynomial
open ResearchSupport.Defs.Ramanujan.C3

variable {K : Type} [Field K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}
variable {T : TorusChart r G} {a : Weight r} {P Q : Mat n K[X]}

def realized (H : Subgroup (MatGroup n K)) (d : ℕ) (P Q : Mat n K[X]) : Prop :=
  ∃ g : GroupMatrices n (Jet K d), Point H g ∧
    g.val = polyVal (tau K d) P ∧ (g⁻¹).val = polyVal (tau K d) Q

theorem down_tau (K : Type) [Field K] (i : ℕ) :
    down K (jetI K) i (tau K (i+2)) = tau K (i+1) :=
  Ideal.Quotient.factor_mk (Ideal.pow_le_pow_right (I := jetI K)
    (show i+1 ≤ i+2 by omega)) X

theorem realized.down {i : ℕ} (h : realized H (i+2) P Q) : realized H (i+1) P Q := by
  obtain ⟨g,hg,he,hq⟩ := h
  let f := ST.down K (jetI K) i
  refine ⟨_,hg.map f,?_,?_⟩
  · change f.toRingHom.mapMatrix g.val = _
    rw [he,map_polyVal,down_tau]
  · rw [← map_inv]
    change f.toRingHom.mapMatrix (g⁻¹).val = _
    rw [hq,map_polyVal,down_tau]

theorem realized.lower {d : ℕ} (h : realized H d P Q) (e : ℕ)
    (he : 1 ≤ e) (hle : e ≤ d) : realized H e P Q := by
  induction d,hle using Nat.le_induction with
  | base => exact h
  | succ d hd ih =>
    obtain ⟨j,rfl⟩ : ∃ j, d=j+1 := ⟨d-1,by omega⟩
    exact ih h.down

variable {Y : Mat n K}

structure Seed (T : TorusChart r G) (H : Subgroup (MatGroup n K))
    (a : Weight r) (Y : Mat n K) (i : ℕ) (P Q : Mat n K[X]) : Prop where
  ph : equivariant T a P
  qh : equivariant T a Q
  p0 : polyVal (0 : K) P = 1
  q0 : polyVal (0 : K) Q = 1
  p1 : polyVal (tau K 2) P = 1 + dilation (tau K 2) Y
  atJet : realized H (i+2) P Q

theorem first_seed (hy : Y ∈ tangent H) (hw : weight T a Y) :
    ∃ P Q, Seed T H a Y 0 P Q := by
  let Z := dilation (X^(1:ℕ) : K[X]) Y
  have he : equivariant T a Z := eqv_mono T a 1 (by simpa using hw)
  obtain ⟨g,hg,hg'⟩ := (mem_tangent_iff H Y).mp hy
  have hz : polyVal (0 : K) Z = 0 := by rw [show Z = _ from rfl,polyVal_top,pow_one,dilation_zero]
  have hz' : polyVal (tau K 2) Z = dilation (tau K 2) Y := by
    rw [show Z = _ from rfl,polyVal_top,pow_one]
  have hP : polyVal (tau K 2) (1 + Z) = 1 + dilation (tau K 2) Y := by
    rw [map_add,map_one,hz']
  refine ⟨1+Z,1-Z,equivariant.add (eqv_one T a) he,equivariant.sub (eqv_one T a) he,?_,?_,hP,?_⟩
  · rw [map_add,map_one,hz,add_zero]
  · rw [map_sub,map_one,hz,sub_zero]
  · refine ⟨g,hg,hg'.trans hP.symm,?_⟩
    change (g⁻¹).val = polyVal (tau K 2) (1-Z)
    rw [map_sub,map_one,hz']
    apply g.isUnit.mul_right_inj.mp
    rw [show g.val * (g⁻¹).val = 1 from g.val_inv,hg']
    exact (smallUnit (tau K 2) (by rw [← pow_two,tau_pow]) Y).symm

theorem polyVal_later (Z : Mat n K) {d : ℕ} (hd : 2 ≤ d) :
    polyVal (tau K 2) (dilation (X^d : K[X]) Z) = 0 := by
  rw [polyVal_top,pow_eq_zero_of_le hd (tau_pow K 2),dilation_zero]

theorem polyVal_base (Z : Mat n K) {d : ℕ} (hd : 0 < d) :
    polyVal (0 : K) (dilation (X^d : K[X]) Z) = 0 := by
  rw [polyVal_top,zero_pow hd.ne',dilation_zero]

variable [IsAlgClosed K]

theorem extend_pair (hi : ZIrreducible H) (hc : ZClosed H) (hs : stable T H)
    {i : ℕ} (h : realized H (i+1) P Q) (hP : equivariant T a P) (hQ : equivariant T a Q)
    (h0 : polyVal (0 : K) P = 1) :
    ∃ Z W : Mat n K, weight T ((i+1) • a) Z ∧ weight T ((i+1) • a) W ∧
      realized H (i+2) (P + dilation (X^(i+1) : K[X]) Z)
        (Q + dilation (X^(i+1) : K[X]) W) := by
  obtain ⟨g,hg,hp,hq⟩ := h
  let f := ST.down K (jetI K) i
  have hf : Function.Surjective f :=
    Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (I := jetI K)
      (show i+1 ≤ i+2 by omega))
  have hnil : IsNilpotent (RingHom.ker f) := ⟨2,layer_sq (jetI K) i⟩
  obtain ⟨u,hu,hug⟩ := ST.lift hi hc f hf hnil hg
  have hu' : f.toRingHom.mapMatrix u.val = polyVal (tau K (i+1)) P :=
    (congrArg Units.val hug).trans hp
  obtain ⟨Z,v,hZ,hv,he⟩ := correct_homogeneous hs hu hP h0 hu'
  have hv' : Matrix.GeneralLinearGroup.map f.toRingHom v = g := by
    apply Units.ext
    change f.toRingHom.mapMatrix v.val = g.val
    rw [he,map_add,map_polyVal,down_tau,layer_cut,hp,add_zero]
  have hr : f.toRingHom.mapMatrix (v⁻¹).val = polyVal (tau K (i+1)) Q := by
    have hh : Matrix.GeneralLinearGroup.map f.toRingHom v⁻¹ = g⁻¹ :=
      by rw [map_inv,hv']
    exact (congrArg Units.val hh).trans hq
  obtain ⟨W,hW⟩ := layer_extract hr
  refine ⟨Z,W,hZ,exact_top hP he hQ hW hZ,v,hv,?_,?_⟩
  · rw [map_add,polyVal_top]; exact he
  · rw [map_add,polyVal_top]; exact hW

theorem seed_step (hi : ZIrreducible H) (hc : ZClosed H) (hs : stable T H)
    {i : ℕ} (h : Seed T H a Y i P Q) :
    ∃ Z W : Mat n K, weight T ((i+2) • a) Z ∧ weight T ((i+2) • a) W ∧
      Seed T H a Y (i+1) (P + dilation (X^(i+2) : K[X]) Z)
        (Q + dilation (X^(i+2) : K[X]) W) := by
  obtain ⟨Z,W,hZ,hW,hw⟩ := extend_pair hi hc hs h.atJet h.ph h.qh h.p0
  refine ⟨Z,W,hZ,hW,equivariant.add h.ph (eqv_mono _ _ _ hZ),equivariant.add h.qh (eqv_mono _ _ _ hW),
    ?_,?_,?_,hw⟩
  · rw [map_add,h.p0,polyVal_base Z (by omega),add_zero]
  · rw [map_add,h.q0,polyVal_base W (by omega),add_zero]
  · rw [map_add,h.p1,polyVal_later Z (by omega),add_zero]

theorem realize_all (hi : ZIrreducible H) (hc : ZClosed H) (hs : stable T H)
    (ha : a ≠ 0) (hy : Y ∈ tangent H) (hw : weight T a Y) :
    ∃ P Q : Mat n K[X], Seed T H a Y 0 P Q ∧ ∀ i : ℕ, realized H (i+2) P Q := by
  have ex (i : ℕ) : ∃ P Q, Seed T H a Y i P Q := by
    induction i with
    | zero => exact first_seed hy hw
    | succ i ih =>
      obtain ⟨p,q,h⟩ := ih
      obtain ⟨Z,W,_,_,hz⟩ := seed_step hi hc hs h
      exact ⟨_,_,hz⟩
  obtain ⟨N,hn⟩ := high T ha
  obtain ⟨p,q,h⟩ := ex N
  have all (i : ℕ) (hi' : N ≤ i) : Seed T H a Y i p q := by
    induction i,hi' using Nat.le_induction with
    | base => exact h
    | succ i hni ih =>
      obtain ⟨Z,W,hZ,hW,hh⟩ := seed_step hi hc hs ih
      rw [hn _ (by omega) _ hZ,hn _ (by omega) _ hW,dilation_eq_zero,add_zero,add_zero] at hh
      exact hh
  have jets (i : ℕ) : realized H (i+2) p q :=
    (all (N+i) (by omega)).atJet.lower _ (by omega) (by omega)
  exact ⟨p,q,⟨h.ph,h.qh,h.p0,h.q0,h.p1,jets 0⟩,jets⟩

end
end FL
end

section
namespace FL
noncomputable section
open ST Polynomial
open ResearchSupport.Defs.Ramanujan.C3

variable {K : Type} [Field K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}
variable {T : TorusChart r G} {a : Weight r} {P Q : Mat n K[X]}

theorem actual (h : ∀ i, realized H (i+2) P Q) :
    ∃ g : GroupMatrices n K[X], Point H g ∧ g.val = P ∧ (g⁻¹).val = Q := by
  have hi : P * Q = 1 := by
    apply polyVal_all
    intro d hd
    obtain ⟨i,rfl⟩ : ∃ i, d = i+2 := ⟨d-2,by omega⟩
    obtain ⟨g,_,e,e'⟩ := h i
    rw [map_mul,map_one,← e,← e']
    exact g.val_inv
  let x : GroupMatrices n K[X] := Units.mkOfMulEqOne P Q hi
  refine ⟨x,?_,rfl,rfl⟩
  intro p hp
  apply cut_all
  intro d hd
  obtain ⟨i,rfl⟩ : ∃ i, d = i+2 := ⟨d-2,by omega⟩
  obtain ⟨g,hg,hp',_⟩ := h i
  let f := Polynomial.aeval (R := K) (tau K (i+2))
  have hm : Matrix.GeneralLinearGroup.map f.toRingHom x = g := Units.ext hp'.symm
  have hv : (fun j => f (vec x j)) = vec g := by
    rw [← hm]
    exact funext fun j => (vec_map f.toRingHom x j).symm
  rw [← cut_aeval,map_zero,MvPolynomial.comp_aeval_apply]
  exact (by rw [hv];exact hg p hp :
    (MvPolynomial.aeval (fun j => f (vec x j))) p = 0)

structure Curve (T : TorusChart r G) (H : Subgroup (MatGroup n K)) (a : Weight r)
    (Y : Mat n K) (g : GroupMatrices n K[X]) : Prop where
  mem : Point H g
  eqv : equivariant T a g.val
  eqvinv : equivariant T a (g⁻¹).val
  zero : polyVal (0 : K) g.val = 1
  one : polyVal (tau K 2) g.val = 1 + dilation (tau K 2) Y

theorem curve [IsAlgClosed K] (T : TorusChart r G) (H : Subgroup (MatGroup n K))
    (hi : ZIrreducible H) (hc : ZClosed H) (hs : stable T H)
    {a : Weight r} (ha : a ≠ 0) {Y : Mat n K} (hy : Y ∈ tangent H) (hw : weight T a Y) :
    ∃ g : GroupMatrices n K[X], Curve T H a Y g := by
  obtain ⟨P,Q,h,hj⟩ := realize_all hi hc hs ha hy hw
  obtain ⟨g,hg,rfl,rfl⟩ := actual hj
  exact ⟨g,hg,h.ph,h.qh,h.p0,h.p1⟩

def plug {R : Type} [CommRing R] [Algebra K R] (u : R) :
    GroupMatrices n K[X] →* GroupMatrices n R :=
  Matrix.GeneralLinearGroup.map (Polynomial.aeval (R := K) u).toRingHom

theorem plug_val {R : Type} [CommRing R] [Algebra K R] (u : R)
    (g : GroupMatrices n K[X]) : (plug u g).val = polyVal u g.val := rfl

theorem plug_conj {R : Type} [CommRing R] [Algebra K R] (u : R)
    (g : GroupMatrices n K[X]) (he : equivariant T a g.val) (t : SplitPoints r K) :
    extGL R (T.t t) * plug u g * (extGL R (T.t t))⁻¹ =
      plug (algebraMap K R (ev a t)*u) g := Units.ext (he u t)

theorem zero_plug {g : GroupMatrices n K[X]} (h0 : polyVal (0 : K) g.val = 1)
    (i : ℕ) : Matrix.GeneralLinearGroup.map (evaluateZero K (i+1)).toRingHom
    (plug (tau K (i+2)) g) = 1 := by
  apply Units.ext
  have ht : evaluateZero K (i+1) (tau K (i+2)) = 0 := fromJet_tau _ _ _
  change (evaluateZero K (i+1)).toRingHom.mapMatrix (polyVal _ g.val) = 1
  rw [map_polyVal,ht,h0]

theorem unique_curve (hm : ∀ i : ℕ, 2 ≤ i → ¬ occurs T H (i • a))
    {g h : GroupMatrices n K[X]} (hg : Point H g) (hh : Point H h)
    (eg : equivariant T a g.val) (eh : equivariant T a h.val)
    (h0 : polyVal (0 : K) h.val = 1)
    (h1 : polyVal (tau K 2) g.val = polyVal (tau K 2) h.val) : g = h := by
  apply Units.ext
  apply polyVal_all
  intro d hd
  induction d,hd using Nat.le_induction with
  | base => exact h1
  | succ d hd ih =>
    obtain ⟨i,rfl⟩ : ∃ i, d = i+1 := ⟨d-1,by omega⟩
    have hdown : (down K (jetI K) i).toRingHom.mapMatrix
        (polyVal (tau K (i+2)) g.val) = polyVal (tau K (i+1)) h.val := by
      rw [map_polyVal,down_tau,ih]
    obtain ⟨Z,hz⟩ := layer_extract hdown
    let f := Polynomial.aeval (R := K) (tau K (i+2))
    have ht : Z ∈ tangent H :=
      diff_tangent (hg.map f) (hh.map f) (zero_plug h0 i)
        (sub_eq_iff_eq_add'.mpr hz)
    have hw : weight T ((i+1) • a) Z := by
      intro t
      have heq := leading_error (g := plug (tau K (i+2)) g) eh hz t
      have he : Matrix.GeneralLinearGroup.map (stretch (i+2) (ev a t)).toRingHom
          (plug (tau K (i+2)) g) =
          plug (algebraMap K (Jet K (i+2)) (ev a t)*tau K (i+2)) g := by
        apply Units.ext
        change (stretch _ _).toRingHom.mapMatrix (polyVal _ g.val) = polyVal _ g.val
        rw [map_polyVal,stretch_tau]
      rw [plug_conj _ g eg t,he,sub_self] at heq
      exact sub_eq_zero.mp (dilation_inj (i := i) (heq.symm.trans (dilation_eq_zero _).symm))
    have zn : Z = 0 := by
      by_contra hZ
      exact hm _ hd ⟨Z,ht,hZ,hw⟩
    rw [hz,zn,dilation_eq_zero,add_zero]

end
end FL
end

section
namespace FL
noncomputable section
open ST Polynomial
open ResearchSupport.Defs.Ramanujan.C3

variable {K : Type} [Field K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}
variable {T : TorusChart r G} {a : Weight r} {P : Mat n K[X]}
variable {Y : Mat n K} {g : GroupMatrices n K[X]}

def resize (g : GroupMatrices n K[X]) (c : K) : GroupMatrices n K[X] :=
  plug (C c * X) g

theorem resize_val (g : GroupMatrices n K[X]) (c : K) :
    (resize g c).val = subVar g.val c := rfl

theorem Curve.fx (h : Curve T H a Y g) (c : K) :
    polyVal (tau K 2) (resize g c).val = 1 + dilation (tau K 2) (c • Y) := by
  have e := map_polyVal (stretch 2 c) (tau K 2) g.val
  rw [h.one,map_add,map_one,dilation_map,stretch_tau] at e
  rw [resize_val,eval_subVar,← e,dilation_scale]

theorem Curve.point (h : Curve T H a Y g) (hc : ZClosed H) (u : K) : plug u g ∈ H :=
  (h.mem.map (aeval u)).ofField hc

theorem Curve.actual_zero (h : Curve T H a Y g) : plug (0 : K) g = 1 :=
  Units.ext h.zero

theorem Curve.action (h : Curve T H a Y g) (t : SplitPoints r K) (u : K) :
    T.t t * plug u g * (T.t t)⁻¹ = plug (ev a t * u) g := by
  have e := plug_conj u g h.eqv t
  rw [extGL_self] at e
  exact e

theorem Curve.product (h : Curve T H a Y g)
    (hm : ∀ i : ℕ, 2 ≤ i → ¬ occurs T H (i • a)) (u v : K) :
    resize g (u+v) = resize g u * resize g v := by
  have hp (c : K) : Point H (resize g c) := h.mem.map (aeval (C c * X))
  have he (c : K) : equivariant T a (resize g c).val :=
    equivariant.subVar h.eqv c
  have hz (c : K) : polyVal (0 : K) (resize g c).val = 1 := by
    rw [resize_val,eval_subVar,mul_zero,h.zero]
  apply unique_curve hm (hp _) ((hp u).mul (hp v)) (he _) (equivariant.mul (he _) (he _))
  · rw [Units.val_mul,map_mul,hz,hz,one_mul]
  · rw [Units.val_mul,map_mul,h.fx,h.fx,h.fx,add_smul,dilation_add]
    rw [add_mul,one_mul,mul_add,mul_one,dilation_mul,← pow_two,tau_pow,dilation_zero]
    abel

theorem Curve.add (h : Curve T H a Y g)
    (hm : ∀ i : ℕ, 2 ≤ i → ¬ occurs T H (i • a)) (u v : K) :
    plug (u+v) g = plug u g * plug v g := by
  have e (c : K) : plug (1 : K) (resize g c) = plug c g := by
    apply Units.ext
    rw [plug_val,resize_val,eval_subVar,mul_one]
    rfl
  simpa only [map_mul,e] using congrArg (plug (1 : K)) (h.product hm u v)

theorem Curve.derivative (h : Curve T H a Y g) (i j : Fin n) :
    (g.val i j).coeff 1 = Y i j := by
  have hz : cut K 2 (g.val i j) =
      cut K 2 ((1 : Mat n K[X]) i j + X * C (Y i j)) := by
    rw [map_add,map_mul,cut_C,cut_X]
    have e := congrArg (fun M : Mat n (Jet K 2) => M i j) h.one
    dsimp only [polyVal_apply] at e
    rw [cut_aeval] at e
    have id : cut K 2 ((1 : Mat n K[X]) i j) = (1 : Mat n (Jet K 2)) i j :=
      congrArg (fun M : Mat n (Jet K 2) => M i j) (map_one (cut K 2).toRingHom.mapMatrix)
    rw [id]
    exact e
  have hl := X_pow_dvd_iff.mp (cut_eq.mp hz) 1 (by decide)
  rw [coeff_sub,sub_eq_zero,coeff_add,mul_comm X,coeff_C_mul,coeff_X] at hl
  have h1 : ((1 : Mat n K[X]) i j).coeff 1 = 0 := by
    rw [Matrix.one_apply]
    split
    · rw [← C_1,coeff_C]; simp
    · rw [coeff_zero]
  rw [h1,zero_add] at hl
  simpa using hl

end
end FL
end

section
namespace FL
noncomputable section
open ST Polynomial
open ResearchSupport.Defs.Ramanujan.C3

variable {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}
variable {T : TorusChart r G} {a : Weight r} {P : Mat n K[X]}
variable {Y : Mat n K} {g : GroupMatrices n K[X]}

theorem extract_pow {V : Type} [AddCommGroup V] [Module K V] (S : Submodule K V)
    (ha : a ≠ 0) (s : Finset ℕ) (f : ℕ → V)
    (h : ∀ t : SplitPoints r K, (∑ i ∈ s, (ev a t)^i • f i) ∈ S) :
    ∀ i ∈ s, f i ∈ S := by
  intro i hi
  by_contra he
  have hz : S.mkQ (f i) ≠ 0 := mt (Submodule.Quotient.mk_eq_zero S).mp he
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one K hz
  have lin : LinearIndependent K (fun (b : Weight r) (t : SplitPoints r K) => ev b t) :=
    PI.CQ.char_independent
  have lin' : LinearIndependent K (fun (j : ℕ) (t : SplitPoints r K) => ev a t ^ j) := by
    have hs := lin.comp (fun j : ℕ => j • a) (IsAddTorsionFree.nsmul_left_injective ha)
    simpa only [Function.comp_def,ev_nsmul] using hs
  let c := fun j => l (S.mkQ (f j))
  have eq : ∑ j ∈ s, c j • (fun t : SplitPoints r K => ev a t ^ j) = 0 := by
    funext t
    have hb := congrArg l ((Submodule.Quotient.mk_eq_zero S).mpr (h t))
    change l (S.mkQ _) = _ at hb
    simp only [map_sum,map_smul,map_zero,smul_eq_mul] at hb
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,c]
    simpa only [mul_comm] using hb
  exact one_ne_zero (hl.symm.trans (linearIndependent_iff'.mp lin' s c eq i hi))

theorem coefficient (S : Submodule K K[X]) (ha : a ≠ 0) (p : K[X])
    (h : ∀ t : SplitPoints r K, aeval (C (ev a t) * X) p ∈ S) :
    ∀ i : ℕ, C (p.coeff i) * X^i ∈ S := by
  intro i
  let d := p.natDegree+i+1
  have hsum (t : SplitPoints r K) :
      ∑ j ∈ Finset.range d, ev a t ^ j • (C (p.coeff j) * X^j) ∈ S := by
    have e : aeval (C (ev a t) * X) p =
        ∑ j ∈ Finset.range d, ev a t ^ j • (C (p.coeff j) * X^j) := by
      calc
        _ = aeval (C (ev a t) * X) (∑ j ∈ Finset.range d, C (p.coeff j) * X^j) :=
          congrArg _ (as_sum_range_C_mul_X_pow' p (by dsimp [d]; omega))
        _ = _ := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [map_mul,aeval_C,aeval_X_pow,mul_pow,Algebra.smul_def]
          change C (p.coeff j) * (C (ev a t)^j * X^j) =
            C (ev a t ^ j) * (C (p.coeff j)*X^j)
          rw [map_pow,mul_left_comm]
    rw [← e]
    exact h t
  exact extract_pow S ha (Finset.range d) (fun j => C (p.coeff j) * X^j) hsum i
    (Finset.mem_range.mpr (by dsimp [d]; omega))

omit [IsAlgClosed K] in
theorem evalX (P : Mat n K[X]) : polyVal (X : K[X]) P = P := by
  ext i j
  rw [polyVal_apply,aeval_X_left]
  rfl

def matrixAlg (g : GroupMatrices n K[X]) : Subalgebra K K[X] :=
  (MvPolynomial.aeval (R := K) (fun b : Fin n × Fin n => g.val b.1 b.2)).range

theorem coeff_in_matrixAlg (h : Curve T H a Y g) (ha : a ≠ 0) (i j : Fin n) (d : ℕ) :
    C ((g.val i j).coeff d) * X^d ∈ matrixAlg g := by
  apply coefficient (matrixAlg g).toSubmodule ha
  intro t
  let M := matrixAlg g
  have hM (k l : Fin n) : g.val k l ∈ M := ⟨MvPolynomial.X (k,l),MvPolynomial.aeval_X _ _⟩
  have e := h.eqv (X : K[X]) t
  rw [evalX] at e
  change polyVal (algebraMap K K[X] (ev a t) * X) g.val i j ∈ M
  rw [← e,Matrix.mul_apply]
  refine M.sum_mem fun k _ => M.mul_mem ?_ ?_
  · rw [Matrix.mul_apply]
    exact M.sum_mem fun l _ => M.mul_mem (M.algebraMap_mem _) (hM l k)
  · rw [show (extGL K[X] (T.t t))⁻¹ = extGL K[X] (T.t t)⁻¹ from (map_inv _ _).symm]
    exact M.algebraMap_mem _

theorem inversePolynomial (h : Curve T H a Y g) (ha : a ≠ 0) (hy : Y ≠ 0) :
    ∃ p : MvPolynomial (Fin n × Fin n) K, ∀ x : K,
      MvPolynomial.eval (fun b => (plug x g).val b.1 b.2) p = x := by
  obtain ⟨i,j,hij⟩ : ∃ i j, Y i j ≠ 0 := by
    by_contra! h
    exact hy (Matrix.ext h)
  have hm := coeff_in_matrixAlg h ha i j 1
  rw [h.derivative,pow_one] at hm
  have hX : X ∈ matrixAlg g := by
    have k := (matrixAlg g).mul_mem ((matrixAlg g).algebraMap_mem (Y i j)⁻¹) hm
    change C (Y i j)⁻¹ * (C (Y i j) * X) ∈ matrixAlg g at k
    rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ hij,map_one,one_mul] at k
  obtain ⟨p,hp⟩ := hX
  refine ⟨p,fun x => ?_⟩
  change MvPolynomial.aeval (R := K) (fun b : Fin n × Fin n => g.val b.1 b.2) p = X at hp
  have e := congrArg (Polynomial.aeval x) hp
  rw [MvPolynomial.comp_aeval_apply,Polynomial.aeval_X,MvPolynomial.aeval_eq_eval] at e
  exact e

end
end FL
end

section
namespace FL
noncomputable section
open ST Polynomial
open ResearchSupport.Defs.Ramanujan.C3

variable {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}
variable {T : TorusChart r G} {a : Weight r} {Y : Mat n K} {g : GroupMatrices n K[X]}

theorem Curve.rootMap (h : Curve T H a Y g) (hc : ZClosed H) (ha : a ≠ 0) (hy : Y ≠ 0)
    (hm : ∀ i : ℕ, 2 ≤ i → ¬ occurs T H (i • a)) :
    RootMap T H a (fun x => plug x g) := by
  refine ⟨ha,h.actual_zero,h.add hm,h.point hc,?_,inversePolynomial h ha hy,h.action⟩
  intro i j
  refine ⟨g.val i j, fun x => ?_⟩
  rw [plug_val,polyVal_apply,aeval_def]
  exact eval₂_at_apply (RingHom.id K) (r := x) (p := g.val i j)

theorem root (T : TorusChart r G) (H : Subgroup (MatGroup n K))
    (hi : ZIrreducible H) (hc : ZClosed H) (hs : stable T H)
    {a : Weight r} (ha : a ≠ 0) (ho : occurs T H a)
    (hm : ∀ i : ℕ, 2 ≤ i → ¬ occurs T H (i • a)) :
    Positive T H a := by
  obtain ⟨Y,hy,hn,hw⟩ := ho
  obtain ⟨g,hg⟩ := curve T H hi hc hs ha hy hw
  exact ⟨_,hg.rootMap hc ha hn hm⟩

end
end FL
end
