import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup016CoverCut
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup000Mapping

section zLangFree

/-! Changing a free coefficient avoids every unintended zero at the old factors. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

variable [IsAlgClosed K] [IsAlgClosed F] {z : F} {M : F[X]}

omit [IsAlgClosed K] [IsAlgClosed F] in
lemma free_at (hz : z ∉ Set.range (algebraMap K F))
    (hf : f ∈ lifts (algebraMap K F)) (hm : M ∈ lifts (algebraMap K F))
    {x : F} (hx : x ∈ Set.range (algebraMap K F)) (ha : M.eval x ≠ 0) :
    (f+C z*M).eval x ≠ 0 := by
  rw [eval_add,eval_mul,eval_C]
  exact free_nonzero hz (over_eval hx hf) (over_eval hx hm) ha

lemma free_primitive (hz : z ∉ Set.range (algebraMap K F))
    (hf : f ∈ lifts (algebraMap K F)) (hm : M ∈ lifts (algebraMap K F))
    (hg : g ∈ lifts (algebraMap K F)) (hn : g ≠ 0) (hc : IsCoprime g M) :
    IsCoprime (f+C z*M) g := by
  apply IsCoprime.symm
  apply no_common
  exact fun x hx => free_at hz hf hm (over_root hg hn hx) (no_both hc hx)

def shifted (L f M : F[X]) (z : F) :=
  L+C z*(2*f)+C z^2*M

omit [IsAlgClosed F] [IsAlgClosed K] in
lemma shifted_norm (he : f^2-D*g^2=M*L) (z : F) :
    (f+C z*M)^2-D*g^2 = M*shifted L f M z := by
  unfold shifted
  linear_combination he

lemma free_old (ho : (2:F)≠0) (hz : z ∉ Set.range (algebraMap K F))
    (hf : f ∈ lifts (algebraMap K F)) (hm : M ∈ lifts (algebraMap K F))
    (hl : L ∈ lifts (algebraMap K F)) (hn : M ≠ 0)
    (ha : ∀ x, M.eval x = 0 → f.eval x = 0 → L.eval x ≠ 0) :
    IsCoprime M (shifted L f M z) := by
  apply no_common
  intro x hx
  have he : (shifted L f M z).eval x = L.eval x+z*(2*f.eval x) := by
    simp [shifted,hx]
  rw [he]
  by_cases hy : f.eval x=0
  · simpa only [hy,mul_zero,add_zero] using ha x hx hy
  have hr := over_root hm hn hx
  apply free_nonzero hz (over_eval hr hl) _ (mul_ne_zero ho hy)
  obtain ⟨u,hu⟩ := over_eval hr hf
  exact ⟨2*u,by rw [dswRoot_map_mul,dswRoot_map_ofNat,hu]⟩

end DSWBlock.Lang

end

end zLangFree

section zLangFresh

/-! The moved norm and the shifted first coordinate have no common zero. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

variable {z : F} {M : F[X]}

lemma norm_root {x : F} (he : f^2-D*g^2=M*L)
    (hf : f.eval x=0) (hm : M.eval x=0 ∨ L.eval x=0) (hg : g.eval x≠0) :
    D.eval x=0 := by
  have hx := congrArg (eval x) he
  rw [eval_sub,eval_pow,eval_mul,eval_pow,eval_mul,hf,zero_pow (by decide : 2 ≠ 0),
    mul_eq_zero.mpr hm,zero_sub,neg_eq_zero] at hx
  exact (mul_eq_zero.mp hx).resolve_right (pow_ne_zero _ hg)

lemma free_new [IsAlgClosed K] [IsAlgClosed F] (hz : z ∉ Set.range (algebraMap K F))
    (hf : f ∈ lifts (algebraMap K F)) (hm : M ∈ lifts (algebraMap K F))
    (hd : D ∈ lifts (algebraMap K F)) (hn : D≠0)
    (he : f^2-D*g^2=M*L) (hc : IsCoprime (f+C z*M) g)
    (ha : IsCoprime M (shifted L f M z)) :
    IsCoprime (shifted L f M z) (f+C z*M) := by
  apply no_common
  intro x hx hy
  have hu := norm_root (shifted_norm he z) hy (.inr hx) (no_both hc hy)
  exact free_at hz hf hm (over_root hd hn hu) (no_both ha.symm hx) hy

lemma old_endpoint {W : F[X]} (he : f^2-D*g^2=U*W*L) (hu : U≠0)
    (hp : U ∣ f-B*g) (hb : B^2-D=U*A) (hc : IsCoprime U A)
    (hg : IsCoprime U g) {x : F} (hx : U.eval x=0) (hf : f.eval x=0) :
    L.eval x ≠ 0 := by
  obtain ⟨t,ht⟩ := hp
  have hh := sub_eq_iff_eq_add.mp ht
  have hw : W*L=t*(f+B*g)+A*g^2 := by
    apply mul_left_cancel₀ hu
    linear_combination -he + (f+B*g)*ht + g^2*hb
  have hn := no_both hg hx
  have ha := no_both hc hx
  have hz : B.eval x=0 := by
    have e := congrArg (eval x) hh
    rw [hf,eval_add,eval_mul,eval_mul,hx,zero_mul,zero_add] at e
    exact (mul_eq_zero.mp e.symm).resolve_right hn
  intro hl
  have e := congrArg (eval x) hw
  simp [hl,hz,hf,ha,hn] at e

end DSWBlock.Lang

end

end zLangFresh

section zLangGood

/-! Combination of the coprimality tests for the prescribed factor and the two moving factors. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

variable {W : F[X]}

structure Ready (D U B W f g : F[X]) : Prop where
  nonzero : D≠0
  shape : U*W≠0
  prime : IsCoprime g (U*W)
  congr : U ∣ f-B*g
  norm : U*W ∣ f^2-D*g^2
  simple : IsCoprime W D
  residue : ∃ A, B^2-D=U*A ∧ IsCoprime U A

lemma Ready.old (hr : Ready D U B W f g) (he : f^2-D*g^2=U*W*L)
    (x : F) (hx : (U*W).eval x=0) (hf : f.eval x=0) : L.eval x ≠ 0 := by
  have hg := no_both hr.prime.symm hx
  have hd := norm_root he hf (.inl hx) hg
  have hu := (mul_eq_zero.mp (by rwa [eval_mul] at hx : U.eval x*W.eval x=0)).resolve_right
    (no_both hr.simple.symm hd)
  obtain ⟨A,hb,hc⟩ := hr.residue
  exact old_endpoint he (left_ne_zero_of_mul hr.shape) hr.congr hb hc
    hr.prime.symm.of_mul_left_left hu hf

structure Fresh (D U W f g L : F[X]) : Prop where
  norm : f^2-D*g^2=U*W*L
  prim : IsCoprime f g
  separate : IsCoprime (U*W) L
  away : IsCoprime (W*L) f

lemma Ready.fresh [IsAlgClosed K] [IsAlgClosed F] {z : F} (hr : Ready D U B W f g)
    (ho : (2:F)≠0) (hz : z ∉ Set.range (algebraMap K F))
    (hf : f ∈ lifts (algebraMap K F)) (hg : g ∈ lifts (algebraMap K F))
    (hm : U*W ∈ lifts (algebraMap K F)) (hd : D ∈ lifts (algebraMap K F))
    (hn : g≠0) :
    ∃ L, Fresh D U W (f+C z*(U*W)) g L := by
  let R := (f^2-D*g^2)/(U*W)
  have he : f^2-D*g^2=U*W*R := (EuclideanDomain.mul_div_cancel' hr.shape hr.norm).symm
  have hl : R ∈ lifts (algebraMap K F) := by
    obtain ⟨a,ha⟩ := (mem_lifts _).mp hf
    obtain ⟨b,hb⟩ := (mem_lifts _).mp hg
    obtain ⟨c,hc⟩ := (mem_lifts _).mp hd
    obtain ⟨d,hq⟩ := (mem_lifts _).mp hm
    exact (mem_lifts _).mpr ⟨(a^2-c*b^2)/d,by
      simp only [R,sq,Polynomial.map_div,Polynomial.map_mul,Polynomial.map_sub,ha,hb,hc,hq]⟩
  have ha := free_old ho hz hf hm hl hr.shape (hr.old he)
  have hp := free_primitive hz hf hm hg hn hr.prime
  have he' := shifted_norm he z
  refine ⟨_,he',hp,ha,IsCoprime.mul_left ?_ (free_new hz hf hm hd hr.nonzero he hp ha)⟩
  apply no_common
  intro x hx hy
  have hh : (U*W).eval x=0 := by rw [eval_mul,hx,mul_zero]
  exact no_both hr.simple hx (norm_root he' hy (.inl hh) (no_both hp hy))

end DSWBlock.Lang

end

end zLangGood

section zLangSize

/-! Degrees and primitivity of the residual norm polynomial. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

lemma norm_top (hf : f.Monic) (he : g.natDegree+n < f.natDegree)
    (hd : D.natDegree ≤ 2*n) :
    (f^2-D*g^2).Monic ∧ (f^2-D*g^2).natDegree = 2*f.natDegree := by
  have hl : (D*g^2).natDegree < (f^2).natDegree := by
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [natDegree_pow,natDegree_pow]
    omega
  exact ⟨(hf.pow 2).sub_of_left (degree_lt_degree hl),
    (natDegree_sub_eq_left_of_natDegree_lt hl).trans (natDegree_pow _ _)⟩

lemma Fresh.size {W : F[X]} (hr : Fresh D U W f g L) (hf : f.Monic)
    (hu : U.Monic) (hw : W.Monic) (he : g.natDegree+n < f.natDegree)
    (hd : D.natDegree ≤ 2*n) :
    L.Monic ∧ (U*W).natDegree+L.natDegree=2*f.natDegree := by
  obtain ⟨hm,hy⟩ := norm_top hf he hd
  rw [hr.norm] at hm hy
  have hl := (hu.mul hw).of_mul_monic_left hm
  exact ⟨hl,(natDegree_mul (hu.mul hw).ne_zero hl.ne_zero).symm.trans hy⟩

lemma Fresh.moving (hr : Fresh D U (h*V) f g L) (hf : f.Monic)
    (hu : U.Monic) (hh : h.Monic) (hv : V.Monic)
    (hg : g.natDegree+n < f.natDegree) (hd : D.natDegree ≤ 2*n)
    (hn : h.natDegree = n) (hy : U ∣ f-B*g) (hc : IsCoprime U V)
    (hq : ∀ i, V.coeff i = h.coeff i ^ q) :
    Moving q D U B L f g h V := by
  have he := hr.size hf hu (hh.mul hv) hg hd
  have hz := hr.separate.of_mul_left_left
  refine ⟨hf,hr.prim,hq,?_,(norm_top hf hg hd).1.ne_zero,hy,?_,
    hc.symm.mul_left hz.symm,?_⟩
  · rw [hr.norm]
    ring
  · have ha := hr.away
    rw [mul_assoc] at ha
    exact ha.of_mul_left_right
  rw [natDegree_mul (hv.mul he.1).ne_zero hu.ne_zero,natDegree_mul hv.ne_zero he.1.ne_zero]
  have hp := he.2
  rw [natDegree_mul hu.ne_zero (hh.mul hv).ne_zero,natDegree_mul hh.ne_zero hv.ne_zero] at hp
  omega

end DSWBlock.Lang

end

end zLangSize

section zLangFill

/-! Independent coefficient windows for the two polynomials in the moving norm. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

def fill (a : Fin n → F) := ∑ i, C (a i) * X ^ i.val

lemma fill_apply (a : Fin n → F) (i : Fin n) :
    (fill a).coeff i = a i := by
  rw [fill,finsetSum_coeff,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [coeff_C_mul,coeff_X_pow]
  intro j _ hj
  have he : i.val ≠ j.val := fun h => hj (Fin.ext h.symm)
  simp [coeff_C_mul,coeff_X_pow,he]

lemma fill_lt (a : Fin n → F) (i : ℕ) (hi : n ≤ i) :
    (fill a).coeff i = 0 := by
  rw [fill,finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [coeff_C_mul,coeff_X_pow,ite_eq_right (show i ≠ j.val by omega),mul_zero]

lemma fill_lift (a : Fin n → F) (ha : ∀ i, a i ∈ Set.range (algebraMap K F)) :
    fill a ∈ lifts (algebraMap K F) := by
  choose b hb using ha
  exact (mem_lifts _).mpr ⟨fill b,by simp [fill,Polynomial.map_sum,hb]⟩

def front (z : F) (a : Fin n → F) := X*fill a+C z

lemma front_zero (z : F) (a : Fin n → F) : (front z a).coeff 0=z := by
  simp [front]

lemma front_apply (z : F) (a : Fin n → F) (i : Fin n) :
    (front z a).coeff (i.val+1)=a i := by
  simp [front,fill_apply]

lemma front_degree (z : F) (a : Fin n → F) : (front z a).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  rintro (_|i) hi
  · omega
  simp [front,fill_lt a i (by omega)]

lemma front_ne {z : F} (hz : z≠0) (a : Fin n → F) : front z a ≠ 0 := by
  intro h
  exact hz (by rw [← front_zero z a,h,coeff_zero])

lemma front_lift {z : F} (hz : z ∈ Set.range (algebraMap K F)) (a : Fin n → F)
    (ha : ∀ i, a i ∈ Set.range (algebraMap K F)) :
    front z a ∈ lifts (algebraMap K F) := by
  choose b hb using ha
  obtain ⟨z,rfl⟩ := hz
  exact (mem_lifts _).mpr ⟨front z b,by simp [front,fill,Polynomial.map_sum,hb]⟩

end DSWBlock.Lang

end

end zLangFill

section zLangCap

/-! A monic polynomial with a high free window and one more free coefficient at the modulus degree. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

def cap (m : ℕ) (a : Fin n → F) :=
  X^(n+(m+1)) + X^(m+1)*fill a

lemma cap_lift (m : ℕ) (a : Fin n → F) (ha : ∀ i, a i ∈ Set.range (algebraMap K F)) :
    cap m a ∈ lifts (algebraMap K F) := by
  choose b hb using ha
  exact (mem_lifts _).mpr ⟨cap m b,by simp [cap,fill,Polynomial.map_sum,hb]⟩

lemma cap_size (m : ℕ) (a : Fin n → F) :
    (cap m a).Monic ∧ (cap m a).natDegree=n+(m+1) := by
  have ht : (X^(m+1)*fill a).natDegree < n+(m+1) := by
    rw [Nat.lt_iff_add_one_le]
    rw [show n+(m+1) = n+m+1 by omega,Nat.add_le_add_iff_right]
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_X_pow_mul',ite_eq_left (by omega),fill_lt a _ (by omega)]
  have he := degree_lt_degree (ht.trans_eq
    (natDegree_X_pow (R:=F) (n+(m+1))).symm)
  exact ⟨(monic_X_pow _).add_of_left he,by
    rw [cap,natDegree_add_eq_left_of_natDegree_lt
      (by rwa [natDegree_X_pow]),natDegree_X_pow]⟩

variable {M p : F[X]}

lemma cap_insert (hM : M.Monic) (hp : p.natDegree < M.natDegree)
    (z : F) (a : Fin n → F) :
    let f := cap M.natDegree a + p + C z*M
    f.Monic ∧ f.natDegree = n+(M.natDegree+1) ∧ f.coeff M.natDegree=z ∧
      ∀ i : Fin n, f.coeff (i.val+(M.natDegree+1))=a i := by
  obtain ⟨hm,he⟩ := cap_size M.natDegree a
  have hz : (C z*M).natDegree ≤ M.natDegree :=
    natDegree_mul_le.trans (by rw [natDegree_C,zero_add])
  have ht : p.natDegree < (cap M.natDegree a).natDegree := by omega
  have hy := natDegree_add_eq_left_of_natDegree_lt ht
  have hh : (C z*M).natDegree < (cap M.natDegree a+p).natDegree := by omega
  refine ⟨(hm.add_of_left (degree_lt_degree ht)).add_of_left (degree_lt_degree hh),
    (natDegree_add_eq_left_of_natDegree_lt hh).trans (hy.trans he),?_,?_⟩
  · simp [cap,coeff_X_pow,coeff_X_pow_mul',coeff_C_mul,hM.coeff_natDegree,
      coeff_eq_zero_of_natDegree_lt hp,show M.natDegree ≠ n+(M.natDegree+1) by omega]
  intro i
  rw [coeff_add,coeff_eq_zero_of_natDegree_lt (by omega :
      (C z*M).natDegree < i.val+(M.natDegree+1)),add_zero,coeff_add,
    coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i.val+(M.natDegree+1)),add_zero]
  simp [cap,coeff_X_pow,coeff_X_pow_mul,fill_apply,show i.val ≠ n by omega]

end DSWBlock.Lang

end

end zLangCap

section zLangOmit

/-! Separating a specified free parameter from all the others by a closed intermediate field. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

variable {ι : Type} {x : ι → F}

theorem separate_parameter [IsAlgClosed F] (hx : AlgebraicIndependent K x) (i : ι) :
    ∃ S : IntermediateField K F, IsAlgClosed S ∧ x i ∉ Set.range (algebraMap S F) ∧
        ∀ j, j ≠ i → x j ∈ Set.range (algebraMap S F) := by
  let A := IntermediateField.adjoin K (x '' ({i} : Set ι)ᶜ)
  let B := algebraicClosure A F
  have ht : Transcendental A (x i) := IntermediateField.transcendental_adjoin_iff.mpr
    (hx.transcendental_adjoin (s:=({i} : Set ι)ᶜ) (by simp))
  have hB : IsAlgClosed B := IsAlgClosure.isAlgClosed A
  refine ⟨B.restrictScalars K,hB,?_,?_⟩
  · rintro ⟨b,hb⟩
    apply ht
    rw [← hb,← mem_algebraicClosure_iff]
    exact b.property
  intro j hj
  have he : x j ∈ A := IntermediateField.subset_adjoin _ _ ⟨j,hj,rfl⟩
  refine ⟨⟨x j,?_⟩,rfl⟩
  exact B.algebraMap_mem (⟨x j,he⟩ : A)

lemma outside_parameter [IsAlgClosed F] (hx : AlgebraicIndependent K x) (i : ι) :
    x i ∉ Set.range (algebraMap K F) := by
  obtain ⟨S,_,hs,_⟩ := separate_parameter hx i
  rintro ⟨a,rfl'⟩
  exact hs ⟨⟨algebraMap K F a,S.algebraMap_mem a⟩,rfl'⟩

end DSWBlock.Lang

end

end zLangOmit

section zLangNodes

/-! Free interpolation nodes for a quadratic norm, and their Frobenius images. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

variable {ι : Type} [Fintype ι] (x : ι → F)

def nodes := ∏ i, (X-C (x i))

lemma nodes_monic : (nodes x).Monic := monic_prod_X_sub_C x _

lemma nodes_degree : (nodes x).natDegree=Fintype.card ι := by
  rw [nodes,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

lemma nodes_map (σ : F →+* F) : (nodes x).map σ = nodes (σ ∘ x) := by
  simp only [nodes,Polynomial.map_prod,Polynomial.map_sub,map_X,map_C,Function.comp_apply]

lemma nodes_root (y : F) : (nodes x).eval y=0 ↔ ∃ i, y=x i := by
  simp [nodes,eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero]

variable {x}

lemma nodes_lift (hx : ∀ i, x i ∈ Set.range (algebraMap K F)) :
    nodes x ∈ lifts (algebraMap K F) := by
  choose y hy using hx
  exact (mem_lifts _).mpr ⟨nodes y,by
    simp only [nodes,Polynomial.map_prod,Polynomial.map_sub,map_X,map_C,hy]⟩

lemma flip_lift (σ : F →+* F) (he : ∀ t, σ t=t^q)
    (hf : f ∈ lifts (algebraMap K F)) : f.map σ ∈ lifts (algebraMap K F) := by
  rw [lifts_iff_coeff_lifts]
  intro j
  obtain ⟨a,ha⟩ := (lifts_iff_coeff_lifts f).mp hf j
  exact ⟨a^q,by rw [dswRoot_map_pow,ha,coeff_map,he]⟩

lemma nodes_sqrt [IsAlgClosed K] (hx : ∀ i, x i ∈ Set.range (algebraMap K F))
    (hi : Function.Injective x) (hd : D ∈ lifts (algebraMap K F)) :
    ∃ v : F[X], v ∈ lifts (algebraMap K F) ∧ nodes x ∣ v^2-D := by
  obtain ⟨d,rfl⟩ := (mem_lifts _).mp hd
  choose y hy using hx
  have hj : Function.Injective y := fun i j h => hi (by rw [← hy i,← hy j,h])
  choose a ha using fun i => IsAlgClosed.exists_pow_nat_eq (d.eval (y i)) (by decide : 0 < (2:ℕ))
  let v := Lagrange.interpolate Finset.univ y a
  refine ⟨v.map (algebraMap K F),(mem_lifts _).mpr ⟨v,rfl⟩,?_⟩
  have hm : (nodes y).map (algebraMap K F) = nodes x := by
    simp only [nodes,Polynomial.map_prod,Polynomial.map_sub,map_X,map_C,hy]
  rw [← hm,← Polynomial.map_pow,← Polynomial.map_sub,map_dvd_map']
  apply Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hj)
  intro i
  rw [dvd_iff_isRoot,IsRoot.def,eval_sub,eval_pow,
    Lagrange.eval_interpolate_at_node a hj.injOn (Finset.mem_univ i),ha,sub_self]

end DSWBlock.Lang

end

end zLangNodes

section zLangSeparate

/-! Coprimality of the moving factors and their twists with all fixed nonzero polynomials. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

variable {ι : Type} [Fintype ι] {x : ι → F}
variable [IsAlgClosed K] [IsAlgClosed F]

lemma nodes_separate (hx : AlgebraicIndependent K x)
    (σ : F →+* F) (he : ∀ t, σ t=t^q) (hq : 1<q) :
    IsCoprime (nodes x) ((nodes x).map σ) := by
  rw [nodes_map]
  apply no_common
  intro t ht ht'
  obtain ⟨i,rfl⟩ := (nodes_root x t).mp ht
  obtain ⟨j,hj⟩ := (nodes_root _ _).mp ht'
  rw [Function.comp_apply,he] at hj
  by_cases hij : j=i
  · subst j
    apply outside_parameter hx i
    have hp : (X^q-X : F[X]) ∈ lifts (algebraMap K F) :=
      (mem_lifts _).mpr ⟨X^q-X,by simp⟩
    exact over_root hp (X_pow_sub_X_ne_zero hq) (by rw [eval_sub,eval_pow,eval_X,← hj,sub_self])
  obtain ⟨S,_,hs,hs'⟩ := separate_parameter hx i
  obtain ⟨a,ha⟩ := hs' j hij
  exact hs ⟨a^q,by rw [dswRoot_map_pow,ha,← hj]⟩

lemma nodes_away (hx : AlgebraicIndependent K x)
    (σ : F →+* F) (he : ∀ t, σ t=t^q) (hq : 1<q)
    (hf : f ∈ lifts (algebraMap K F)) (hn : f≠0) :
    IsCoprime (nodes x*(nodes x).map σ) f := by
  rw [nodes_map]
  apply no_common
  intro t ht ht'
  have hm := over_root hf hn ht'
  rw [eval_mul,mul_eq_zero,nodes_root,nodes_root] at ht
  rcases ht with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact outside_parameter hx i hm
  obtain ⟨b,hb⟩ := hm
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq b (by omega : 0<q)
  apply outside_parameter hx i
  exact ⟨a,σ.injective (by rw [he (algebraMap K F a),← dswRoot_map_pow,ha,hb]; rfl)⟩

end DSWBlock.Lang

end

end zLangSeparate

section zLangCRT

/-! Two congruences over a coefficient subfield and a monic degree prescription. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

variable {T M a b : F[X]}

lemma join_two (h : IsCoprime U V) (hu : U ∈ lifts (algebraMap K F))
    (hv : V ∈ lifts (algebraMap K F)) (ha : a ∈ lifts (algebraMap K F))
    (hb : b ∈ lifts (algebraMap K F)) :
    ∃ t : F[X], t ∈ lifts (algebraMap K F) ∧ U ∣ t-a ∧ V ∣ t-b := by
  obtain ⟨u,rfl⟩ := (mem_lifts _).mp hu
  obtain ⟨v,rfl⟩ := (mem_lifts _).mp hv
  obtain ⟨c,rfl⟩ := (mem_lifts _).mp ha
  obtain ⟨d,rfl⟩ := (mem_lifts _).mp hb
  obtain ⟨r,s,he⟩ := (isCoprime_map _).mp h
  let t := c + r*u*(d-c)
  refine ⟨t.map (algebraMap K F),(mem_lifts _).mpr ⟨_,rfl⟩,?_,?_⟩
  · rw [← Polynomial.map_sub,map_dvd_map']
    exact ⟨r*(d-c),by unfold t; ring⟩
  rw [← Polynomial.map_sub,map_dvd_map']
  exact ⟨s*(c-d),by unfold t; linear_combination (d-c)*he⟩

lemma set_cap (ha : a ∈ lifts (algebraMap K F)) (ht : T ∈ lifts (algebraMap K F))
    (hm : M ∈ lifts (algebraMap K F)) (hp : M.natDegree ≠ 0) :
    ∃ p : F[X], p ∈ lifts (algebraMap K F) ∧ p.natDegree < M.natDegree ∧ M ∣ a+p-T := by
  refine ⟨(T-a) % M,?_,natDegree_mod_lt _ hp,?_⟩
  · obtain ⟨c,rfl⟩ := (mem_lifts _).mp ha
    obtain ⟨t,rfl⟩ := (mem_lifts _).mp ht
    obtain ⟨b,rfl⟩ := (mem_lifts _).mp hm
    exact (mem_lifts _).mpr ⟨(t-c) % b,by rw [Polynomial.map_mod,Polynomial.map_sub]⟩
  exact ⟨-((T-a)/M),by rw [EuclideanDomain.mod_eq_sub_mul_div]; ring⟩

lemma pass {s t a : F[X]} (hu : U ∣ M) (hs : M ∣ s-t) (ht : U ∣ t-a) :
    U ∣ s-a := by
  simpa only [sub_add_sub_cancel] using dvd_add (hu.trans hs) ht

lemma norm_dvd (hc : U ∣ f-B*g) (hb : U ∣ B^2-D) : U ∣ f^2-D*g^2 := by
  have he : f^2-D*g^2 = (f-B*g)*(f+B*g)+(B^2-D)*g^2 := by ring
  rw [he]
  exact dvd_add (dvd_mul_of_dvd_left hc _) (dvd_mul_of_dvd_left hb _)

end DSWBlock.Lang

end

end zLangCRT

section zLangThree

/-! Simultaneous congruences at the fixed factor and the two moving factors. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

variable {v w t : F[X]}

structure Congr (U h V B v w f g : F[X]) : Prop where
  fixed : U ∣ f-B*g
  first : h ∣ f-(-v)*g
  last : V ∣ f-w*g

lemma Congr.change (hc : Congr U h V B v w f g) (ht : U*(h*V) ∣ t-f) :
    Congr U h V B v w t g where
  fixed := pass (dvd_mul_right _ _) ht hc.fixed
  first := pass (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) ht hc.first
  last := pass (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) ht hc.last

lemma Congr.norm (hc : Congr U h V B v w f g)
    (hu : IsCoprime U (h*V)) (hh : IsCoprime h V)
    (hb : U ∣ B^2-D) (hv : h ∣ v^2-D) (hw : V ∣ w^2-D) :
    U*(h*V) ∣ f^2-D*g^2 := by
  exact hu.mul_dvd (norm_dvd hc.fixed hb) (hh.mul_dvd
    (norm_dvd hc.first (by rwa [neg_sq])) (norm_dvd hc.last hw))

lemma build_congr (hu : IsCoprime U (h*V)) (hh : IsCoprime h V)
    (hU : U ∈ lifts (algebraMap K F)) (hh' : h ∈ lifts (algebraMap K F))
    (hV : V ∈ lifts (algebraMap K F)) (hB : B ∈ lifts (algebraMap K F))
    (hv : v ∈ lifts (algebraMap K F)) (hw : w ∈ lifts (algebraMap K F))
    (hg : g ∈ lifts (algebraMap K F)) :
    ∃ t : F[X], t ∈ lifts (algebraMap K F) ∧ Congr U h V B v w t g := by
  have hm : -v ∈ lifts (algebraMap K F) := by
    obtain ⟨a,rfl⟩ := (mem_lifts _).mp hv
    exact (mem_lifts _).mpr ⟨-a,by rw [Polynomial.map_neg]⟩
  obtain ⟨s,hs,hs₁,hs₂⟩ := join_two hh hh' hV (mul_mem hm hg) (mul_mem hw hg)
  obtain ⟨t,ht,ht₁,ht₂⟩ := join_two hu hU (mul_mem hh' hV) (mul_mem hB hg) hs
  exact ⟨t,ht,ht₁,pass (dvd_mul_right _ _) ht₂ hs₁, pass (dvd_mul_left _ _) ht₂ hs₂⟩

end DSWBlock.Lang

end

end zLangThree

section zLangSystem

/-! Fixed data of the polynomial norm equation and the generic moving divisor. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

structure LangSystemData (K : Type) [Field K] [Algebra K F] (σ : F →+* F)
    (q n u : ℕ) (D U B : F[X]) : Prop where
  odd : (2:F)≠0
  char : (q:F)=0
  large : 1<q
  flip : ∀ t, σ t=t^q
  pos : 0<n
  fixed : D.map σ = D
  nonzero : D≠0
  degree : D.natDegree ≤ 2*n
  monic : U.Monic
  size : U.natDegree = 2*u
  defD : D ∈ lifts (algebraMap K F)
  defU : U ∈ lifts (algebraMap K F)
  defB : B ∈ lifts (algebraMap K F)
  residue : ∃ A, B^2-D=U*A ∧ IsCoprime U A

variable {u k : ℕ} {σ : F →+* F} {x : Fin n → F} {c : F}

def modulus (U : F[X]) (σ : F →+* F) (x : Fin n → F) :=
  U*(nodes x*(nodes x).map σ)

lemma LangSystemData.mod_monic (s : LangSystemData K σ q n u D U B) (x : Fin n → F) :
    (modulus U σ x).Monic :=
  s.monic.mul ((nodes_monic x).mul ((nodes_monic x).map σ))

lemma LangSystemData.mod_degree (s : LangSystemData K σ q n u D U B) (x : Fin n → F) :
    (modulus U σ x).natDegree=2*u+2*n := by
  have hm := nodes_monic x
  have he := hm.map σ
  rw [modulus,natDegree_mul s.monic.ne_zero (hm.mul he).ne_zero,
    natDegree_mul hm.ne_zero he.ne_zero,natDegree_map,nodes_degree,Fintype.card_fin,s.size]
  omega

lemma LangSystemData.mod_lift (s : LangSystemData K σ q n u D U B) (S : IntermediateField K F)
    (hx : ∀ i, x i ∈ Set.range (algebraMap S F)) :
    modulus U σ x ∈ lifts (algebraMap S F) :=
  mul_mem (extend_lift S s.defU) (mul_mem (nodes_lift hx) (flip_lift σ s.flip (nodes_lift hx)))

lemma LangSystemData.front_coprime [IsAlgClosed F] {a : Fin k → F}
    (s : LangSystemData K σ q n u D U B) (S : IntermediateField K F) [IsAlgClosed S]
    (hx : ∀ i, x i ∈ Set.range (algebraMap S F))
    (ha : ∀ i, a i ∈ Set.range (algebraMap S F)) (hc : c ∉ Set.range (algebraMap S F)) :
    IsCoprime (front c a) (modulus U σ x) := by
  have hX : X ∈ lifts (algebraMap S F) := (mem_lifts _).mpr ⟨X,map_X _⟩
  have hr := free_primitive (M:=(1:F[X])) hc (mul_mem hX (fill_lift a ha)) (one_mem _)
    (s.mod_lift S hx) (s.mod_monic x).ne_zero (isCoprime_one_right)
  simpa only [front,mul_one] using hr

end DSWBlock.Lang

end

end zLangSystem

section zLangStage

/-! Prescribing the signs at the moving roots before inserting the last free coefficient. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

variable {u : ℕ} {σ : F →+* F} {x : Fin n → F} {a : F[X]}
variable [IsAlgClosed K] [IsAlgClosed F]

theorem LangSystemData.prepare (s : LangSystemData K σ q n u D U B) (hi : AlgebraicIndependent K x)
    (S : IntermediateField K F) [IsAlgClosed S]
    (hx : ∀ i, x i ∈ Set.range (algebraMap S F)) (hg : g ∈ lifts (algebraMap S F))
    (ha : a ∈ lifts (algebraMap S F)) (hc : IsCoprime g (modulus U σ x)) :
    ∃ v p : F[X], (nodes x ∣ v^2-D) ∧ p ∈ lifts (algebraMap S F) ∧
      p.natDegree < (modulus U σ x).natDegree ∧
      Congr U (nodes x) ((nodes x).map σ) B v (v.map σ) (a+p) g ∧
      Ready D U B (nodes x*(nodes x).map σ) (a+p) g := by
  have hu := (nodes_away hi σ s.flip s.large s.defU s.monic.ne_zero).symm
  have hh := nodes_separate hi σ s.flip s.large
  obtain ⟨v,hv,hv'⟩ := nodes_sqrt hx hi.injective (extend_lift S s.defD)
  have hw : (nodes x).map σ ∣ (v.map σ)^2-D := by
    rw [← Polynomial.map_pow,← s.fixed,← Polynomial.map_sub,map_dvd_map']
    exact hv'
  obtain ⟨t,ht,hc'⟩ := build_congr hu hh (extend_lift S s.defU)
    (nodes_lift hx) (flip_lift σ s.flip (nodes_lift hx)) (extend_lift S s.defB)
    hv (flip_lift σ s.flip hv) hg
  have hn : (modulus U σ x).natDegree≠0 := by rw [s.mod_degree]; have := s.pos; omega
  obtain ⟨p,hp,hp',he⟩ := set_cap ha ht (s.mod_lift S hx) hn
  have hy := hc'.change he
  obtain ⟨A,hA,_⟩ := s.residue
  exact ⟨v,p,hv',hp,hp',hy,s.nonzero,(s.mod_monic x).ne_zero,hc,hy.fixed,
    hy.norm hu hh ⟨A,hA⟩ hv' hw,nodes_away hi σ s.flip s.large s.defD s.nonzero,s.residue⟩

end DSWBlock.Lang

end

end zLangStage

section zLangInsert

/-! An actual monic numerator with all divisibility, primitivity and coefficient conditions. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

variable {u b : ℕ} {σ : F →+* F} {x : Fin n → F} {z : F} {w : Fin b → F}
variable [IsAlgClosed K] [IsAlgClosed F]

theorem LangSystemData.insert (s : LangSystemData K σ q n u D U B) (hi : AlgebraicIndependent K x)
    (S : IntermediateField K F) [IsAlgClosed S]
    (hx : ∀ i, x i ∈ Set.range (algebraMap S F)) (hg : g ∈ lifts (algebraMap S F))
    (hw : ∀ i, w i ∈ Set.range (algebraMap S F)) (hz : z ∉ Set.range (algebraMap S F))
    (hc : IsCoprime g (modulus U σ x)) (hn : g ≠ 0) :
    ∃ v f L : F[X], (nodes x ∣ v^2-D) ∧ f.Monic ∧
      f.natDegree=b+(2*u+2*n+1) ∧ f.coeff (2*u+2*n)=z ∧
      (∀ i : Fin b, f.coeff (i.val+(2*u+2*n+1))=w i) ∧
      Congr U (nodes x) ((nodes x).map σ) B v (v.map σ) f g ∧
      Fresh D U (nodes x*(nodes x).map σ) f g L := by
  let M := modulus U σ x
  let a := cap M.natDegree w
  have ha : a ∈ lifts (algebraMap S F) := cap_lift _ _ hw
  obtain ⟨v,p,hv,hp,hp',hy,hr⟩ := s.prepare hi S hx hg ha hc
  let f := a+p+C z*M
  obtain ⟨L,hL⟩ := hr.fresh s.odd hz (add_mem ha hp) hg (s.mod_lift S hx)
    (extend_lift S s.defD) hn
  have he : M ∣ f-(a+p) := by rw [show f=a+p+C z*M from rfl,add_sub_cancel_left]; exact dvd_mul_left _ _
  obtain ⟨hm,hf,hf',hf''⟩ := cap_insert (s.mod_monic x) hp' z w
  change f.natDegree = b+((modulus U σ x).natDegree+1) at hf
  change f.coeff (modulus U σ x).natDegree = z at hf'
  change ∀ i : Fin b, f.coeff (i.val+((modulus U σ x).natDegree+1))=w i at hf''
  rw [s.mod_degree] at hf hf' hf''
  exact ⟨v,f,L,hv,hm,hf,hf',hf'',hy.change he,hL⟩

end DSWBlock.Lang

end

end zLangInsert

section zLangSample

/-! Obtaining the complete set of independent parameters from a single indexed family. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

abbrev Seed (n k b : ℕ) := Fin n ⊕ Fin k ⊕ Fin b ⊕ Bool

variable {u k b : ℕ} {σ : F →+* F}
variable [IsAlgClosed K] [IsAlgClosed F]

theorem LangSystemData.sample (s : LangSystemData K σ q n u D U B) {t : Seed n k b → F}
    (hi : AlgebraicIndependent K t) :
    ∃ x : Fin n → F, ∃ v f g L : F[X], AlgebraicIndependent K x ∧
      (nodes x ∣ v^2-D) ∧ f.Monic ∧ f.natDegree=b+(2*u+2*n+1) ∧
      g.natDegree ≤ k ∧ Congr U (nodes x) ((nodes x).map σ) B v (v.map σ) f g ∧
      Fresh D U (nodes x*(nodes x).map σ) f g L ∧
      ∀ i, (nodes x).eval (t i) = 0 ∨ (∃ j, t i = f.coeff j) ∨ ∃ j, t i = g.coeff j := by
  let x (i : Fin n) := t (.inl i)
  let a (i : Fin k) := t (.inr (.inl i))
  let w (i : Fin b) := t (.inr (.inr (.inl i)))
  let c : F := t (.inr (.inr (.inr false)))
  let z : F := t (.inr (.inr (.inr true)))
  let g := front c a
  have hx : AlgebraicIndependent K x := hi.comp Sum.inl Sum.inl_injective
  have hc : IsCoprime g (modulus U σ x) := by
    obtain ⟨S,hS,hs,hs'⟩ := separate_parameter hi (.inr (.inr (.inr false)))
    exact s.front_coprime S (fun i => hs' _ (by simp)) (fun i => hs' _ (by simp)) hs
  have hn : g ≠ 0 := front_ne (hi.ne_zero _) _
  obtain ⟨S,hS,hs,hs'⟩ := separate_parameter hi (.inr (.inr (.inr true)))
  have hg : g ∈ lifts (algebraMap S F) :=
    front_lift (hs' _ (by simp)) _ (fun i => hs' _ (by simp))
  obtain ⟨v,f,L,hv,hm,hf,hz,hw,hy,hr⟩ := s.insert (z:=z) (w:=w) hx S
    (fun i => hs' _ (by simp)) hg (fun i => hs' _ (by simp)) hs hc hn
  refine ⟨x,v,f,g,L,hx,hv,hm,hf,front_degree _ _,hy,hr,?_⟩
  rintro (i|i|i|(_|_))
  · exact .inl ((nodes_root x _).mpr ⟨i,rfl⟩)
  · exact .inr (.inr ⟨_,(front_apply c a i).symm⟩)
  · exact .inr (.inl ⟨_,(hw i).symm⟩)
  · exact .inr (.inr ⟨_,(front_zero c a).symm⟩)
  exact .inr (.inl ⟨_,hz.symm⟩)

end DSWBlock.Lang

end

end zLangSample

section zLangGenerate

/-! Counting parameters and passing to independent residual roots of the prescribed degree. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

structure Presentation (σ : F →+* F) (n u l : ℕ) (D U B h v f g L : F[X]) : Prop where
  base : h.Monic
  baseDegree : h.natDegree=n
  baseSimple : IsCoprime h (h.map σ)
  baseFixed : IsCoprime (h*h.map σ) (U*D)
  branch : h ∣ v^2-D
  top : f.Monic
  size : f.natDegree = u+n+l
  small : g.natDegree+n < f.natDegree
  signs : Congr U h (h.map σ) B v (v.map σ) f g
  norm : Fresh D U (h*h.map σ) f g L

variable {u k b : ℕ} {σ : F →+* F}
variable [IsAlgClosed K] [IsAlgClosed F]

theorem LangSystemData.generate (s : LangSystemData K σ q n u D U B) {t : Seed n k b → F}
    (hi : IsTranscendenceBasis K t) (hk : k+1=u+l) (hb : b+1+u+n=l) :
    ∃ x : Fin n → F, ∃ v f g : F[X], ∃ y : Fin (2*l) → F,
      AlgebraicIndependent K x ∧ IsTranscendenceBasis K y ∧
      Presentation σ n u l D U B (nodes x) v f g (nodes y) := by
  obtain ⟨x,v,f,g,L,hx,hv,hm,hf,hg,hy,hr,hc⟩ := s.sample hi.1
  have hdeg : g.natDegree+n < f.natDegree := by omega
  have hh := nodes_monic x
  have hn : (nodes x).natDegree = n := by rw [nodes_degree,Fintype.card_fin]
  have hu := nodes_away hx σ s.flip s.large s.defU s.monic.ne_zero
  have hd := nodes_away hx σ s.flip s.large s.defD s.nonzero
  have hsize := hr.size hm s.monic (hh.mul (hh.map σ)) hdeg s.degree
  have he := hsize.2
  change (modulus U σ x).natDegree + L.natDegree = _ at he
  rw [s.mod_degree] at he
  have hcard : Fintype.card (Seed n k b)=2*l := by simp [Seed]; omega
  have mv := hr.moving hm s.monic hh (hh.map σ) hdeg s.degree hn hy.fixed
    hu.of_mul_left_right.symm (q:=q) (fun i => by rw [coeff_map,s.flip])
  have hy' := mv.residual hi s.odd s.char s.defD s.defU s.defB hsize.1
    (IsAlgClosed.splits L) (by omega) hc
  rw [hcard] at hy'
  obtain ⟨y,ht,rfl⟩ := hy'
  exact ⟨x,v,f,g,y,hx,ht,hh,hn,nodes_separate hx σ s.flip s.large,hu.mul_right hd,
    hv,hm,by omega,hdeg,hy,hr⟩

end DSWBlock.Lang

end

end zLangGenerate
