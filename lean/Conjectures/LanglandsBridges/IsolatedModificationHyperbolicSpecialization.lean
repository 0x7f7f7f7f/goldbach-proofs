import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Ideal.Quotient.Operations

theorem Conjectures.LanglandsBridges.IsolatedModificationHyperbolicSpecialization : (by
  classical
  exact
    ∀ (k A R E : Type) [Field k] [CommRing A] [CommRing R]
      [Algebra k A] [Algebra k R] [Field E] [CharZero E]
      (d : ℕ), 1 ≤ d →
      ∀ (coord : Fin d → R) (crit : Fin d → A) (s : R →ₐ[k] A)
        (ev : A →ₐ[k] k) (n : ℕ) (b : Fin n → A),
        let p := Ideal.span (Set.range coord)
        let I := Ideal.span (Set.range crit)
        let linearCombination := fun x : Fin n → R => ∑ i, s (x i) * b i
        (∀ i, s (coord i) = crit i) →
        (∀ i, ev (crit i) = 0) →
        (∀ x : R, (x ∈ p ↔ ev (s x) = 0)) →
        Function.Bijective linearCombination →
        0 < n ∧ Module.finrank k (A ⧸ I) = n ∧
        ∀ (j : ℤ) (u v : ℤ → ℕ)
          (sp : ∀ l, (Fin (u l) → E) ≃ₗ[E] (Fin (v l) → E))
          (D Q C P Z : Type)
          [AddCommGroup D] [Module E D] [AddCommGroup Q] [Module E Q]
          [AddCommGroup C] [Module E C] [AddCommGroup P] [Module E P]
          [AddCommGroup Z] [Module E Z]
          (toBase : (Fin (v (j+2)) → E) →ₗ[E] C)
          (bd : C →ₗ[E] (Fin (u (j+3)) → E))
          (axis : ℕ → D →ₗ[E] Q)
          (first : D →ₗ[E] P) (last : P →ₗ[E] Z)
          (cross : Q →ₗ[E] D) (pull : D →ₗ[E] Z) (trace : Z →ₗ[E] D),
          ((LinearMap.range (sp (j+2)).toLinearMap = LinearMap.ker toBase) →
           LinearMap.range toBase = LinearMap.ker bd →
           LinearMap.range bd = LinearMap.ker (sp (j+3)).toLinearMap →
           (∀ i : ℕ, (i < d → ∃ a : D →ₗ[E] C, ∃ c : C →ₗ[E] Q,
             axis i + axis (i+1) = c.comp a)) →
           (∀ x, cross (axis d x) = x) →
           (∀ z : P, z = 0) →
           (∀ x, last (first x) = pull (cross (axis 0 x))) →
           (∀ x, trace (pull x) = ∑ _ : Fin n, x) →
           (∀ i : ℕ, (i ≤ d → ∀ x, axis i x = (-1 : E)^i • axis 0 x)) ∧
           (∀ x, trace (last (first x)) = (((-1 : E)^d) * (n : E)) • x) ∧
           ∀ x : D, x = 0)) := by
  classical
  intro k A R E _ _ _ _ _ _ _ d hd coord crit s ev n b p I lc sc ec zero bij
  have pos : 0 < n := by
    by_contra hn
    have eq : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    obtain ⟨x,hx⟩ := bij.2 1
    have one : (0 : A) = 1 := by simpa [lc] using hx
    exact zero_ne_one (show (0:k)=1 by simpa using congrArg ev one)
  have send : p ≤ I.comap s.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change s (coord i) ∈ I
    rw [sc]
    exact Ideal.subset_span ⟨i,rfl⟩
  have lift (z : A) (hz : z ∈ I) : ∀ a : A,
      ∃ x : Fin n → R, lc x = a*z ∧ ∀ i, ev (s (x i)) = 0 := by
    change z ∈ Submodule.span A (Set.range crit) at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      intro a
      obtain ⟨y,rfl⟩ := bij.2 a
      refine ⟨fun j => coord i * y j,?_,?_⟩
      · unfold lc
        rw [mul_comm _ (crit i),Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [map_mul,sc,mul_assoc]
      · intro j
        rw [map_mul,sc,map_mul,ec,zero_mul]
    | zero =>
      intro a
      exact ⟨fun _ => 0,by simp [lc],fun _ => by simp⟩
    | add y z _ _ hy hz =>
      intro a
      obtain ⟨x,hx,fx⟩ := hy a
      obtain ⟨v,hv,fv⟩ := hz a
      refine ⟨fun j => x j + v j,?_,fun j => by rw [map_add,map_add,fx,fv,add_zero]⟩
      rw [mul_add,← hx,← hv]
      simp only [lc,map_add,add_mul,Finset.sum_add_distrib]
    | smul c z _ hz =>
      intro a
      rw [smul_eq_mul,← mul_assoc]
      exact hz (a*c)
  let F : (Fin n → k) →ₗ[k] A := ∑ i, (LinearMap.proj i).smulRight (b i)
  have fval (x : Fin n → k) : F x = lc (fun i => algebraMap k R (x i)) := by
    simp [F,lc,LinearMap.sum_apply,Algebra.smul_def]
  let T := (I.mkQ.restrictScalars k).comp F
  have inj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot]
    apply le_bot_iff.mp
    intro x hx
    change Ideal.Quotient.mk I (F x) = 0 at hx
    obtain ⟨y,hy,fy⟩ := lift _ (Ideal.Quotient.eq_zero_iff_mem.mp hx) 1
    rw [one_mul,fval] at hy
    have eq := bij.1 hy
    rw [Submodule.mem_bot]
    funext i
    have hi := fy i
    rw [eq,s.commutes,ev.commutes] at hi
    exact hi
  have surj : Function.Surjective T := by
    intro z
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨x,rfl⟩ := bij.2 a
    refine ⟨fun i => ev (s (x i)),?_⟩
    change Ideal.Quotient.mk I (F _) = Ideal.Quotient.mk I (lc x)
    rw [fval,Ideal.Quotient.eq]
    unfold lc
    rw [← Finset.sum_sub_distrib]
    apply I.sum_mem
    intro i _
    rw [← sub_mul,← map_sub]
    apply Ideal.mul_mem_right
    apply send
    rw [zero,map_sub,s.commutes,map_sub,ev.commutes]
    exact sub_self (ev (s (x i)))
  have dim : Module.finrank k (A ⧸ I) = n := by
    rw [← (LinearEquiv.ofBijective T ⟨inj,surj⟩).finrank_eq,Module.finrank_pi,Fintype.card_fin]
  refine ⟨pos,dim,?_⟩
  intro j u v sp D Q C P Z _ _ _ _ _ _ _ _ _ _ toBase bd axis first last cross pull trace pre mid post fact recov trivial link count
  have cz (x : C) : x = 0 := by
    have hb : bd x = 0 := by
      apply (sp (j+3)).injective
      rw [map_zero]
      exact LinearMap.mem_ker.mp (post ▸ LinearMap.mem_range_self bd x)
    obtain ⟨y,rfl⟩ := show x ∈ LinearMap.range toBase by rw [mid];exact hb
    exact LinearMap.mem_ker.mp (by rw [← pre];exact (sp (j+2)).surjective y)
  have sign (i : ℕ) (hi : i ≤ d) (x : D) : axis i x = (-1:E)^i • axis 0 x := by
    induction i with
    | zero => rw [pow_zero,one_smul]
    | succ i ih =>
      obtain ⟨a,c,he⟩ := fact i hi
      have zh := DFunLike.congr_fun he x
      change axis i x + axis (i+1) x = c (a x) at zh
      rw [cz (a x),map_zero,add_comm] at zh
      rw [eq_neg_iff_add_eq_zero.mpr zh,ih (by omega),pow_succ',mul_smul,neg_one_smul]
  have tr (x : D) : trace (last (first x)) = (((-1:E)^d)*(n:E)) • x := by
    have cr := recov x
    rw [sign d le_rfl,map_smul] at cr
    have inv : cross (axis 0 x) = (-1:E)^d • x := by
      have hsq : ((-1:E)^d)*((-1:E)^d)=1 := by rw [← mul_pow,neg_one_mul,neg_neg,one_pow]
      exact (show cross (axis 0 x) = (-1:E)^d • ((-1:E)^d • cross (axis 0 x)) by rw [← mul_smul,hsq,one_smul]).trans (congrArg (fun y => (-1:E)^d • y) cr)
    rw [link,count,inv,Finset.sum_const,Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul E,← mul_smul,mul_comm]
  refine ⟨sign,tr,?_⟩
  intro x
  have hx := tr x
  rw [trivial (first x),map_zero,map_zero] at hx
  exact (smul_eq_zero.mp hx.symm).resolve_left (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (Nat.cast_ne_zero.mpr pos.ne'))
