import Mathlib

private theorem woA : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2] [IsAlgClosed k],
      (∀ (K : Type) [Field K] [CharP K 2] [Algebra k K]
        (σ : K ≃ₐ[k] K) (c a b u v : K),
        (∀ t : K, t ^ 2 ≠ c) → σ c = c → σ a = a → σ b = b →
        let Z := Fin 5 → K
        let X := (K × K) × Z
        let kz : K → K → Z := fun x y => ![x,x,y,c*y,0]
        let rev : Z → Z := fun V => ![σ (V 1),σ (V 0),σ (V 2),σ (V 3),σ (V 4)]
        let mul : X → X → X := fun x y =>
          (x.1 + y.1, x.2 + y.2 +
            kz (x.1.1*y.1.1+c*x.1.2*y.1.2) (x.1.1*y.1.2+x.1.2*y.1.1))
        let C : Z := ![u,u,v,c*v,b]
        let h : X := ((a,b),C)
        let A := a ^ 2 + c*b ^ 2
        let D := kz A 0
        rev C + D = C →
        ∀ M : Z →ₗ[K] (Fin 8 → K),
          (∀ w, (M w = 0 ↔ ∃ x y, w = kz x y)) →
          let disp : X → (Fin 8 → K) := fun g => M (g.2 - ![0,0,0,0,g.1.2])
          let corr : Z := ![A,0,0,0,0] + kz (a*a) (a*b)
          ∀ T : K × K → X, T = (fun p =>
            ((p.1*a,p.1*b), p.1 • C + (p.1 + p.1^2) • corr + p.2 • D)) →
          T (1,0) = h ∧
          (∀ r s y z, T (r+y,s+z+r*y) = mul (T (r,s)) (T (y,z))) ∧
          (∀ r s, rev (T (r,s)).2 + (σ r)^2 • D = (T (σ r,σ s)).2) ∧
          ((a,b) = (0,0) →
            (∀ r s, T (r+s,0) = mul (T (r,0)) (T (s,0))) ∧
            ∀ r, disp (T (r,0)) = 0) ∧
          ((a,b) ≠ (0,0) → Function.Injective T ∧
            (∃ g : X →ₗ[K] K, ∃ l : Z →ₗ[K] K, ∀ r s, g (T (r,s)) = r ∧
              l ((T (r,s)).2 - (r • C + (r + r^2) • corr)) = s) ∧ M corr ≠ 0 ∧
            (∀ r s, disp (T (r,s)) = (r^2+r) • M corr) ∧
            (∀ r s, (disp (T (r,s)) = 0 ↔ r = 0 ∨ r = 1))))) := by
  classical
  intro k _ _ _ K _ _ _ σ c a b u v hc hσc hσa hσb Z X kz rev mul C h A D hC M hM disp corr T hT
  have hD : rev D = D := by
    funext i
    fin_cases i <;> simp [rev, D, kz, A, hσc, hσa, hσb]
  have hσA : σ A = A := by simp [A, hσa, hσb, hσc]
  have hcorr : rev corr = corr + D := by
    funext i
    fin_cases i <;> simp [Z, rev, corr, D, kz, hσA, hσc, hσa, hσb]
    · rw [add_comm A _, CharTwo.add_cancel_right]
    · rw [add_comm A]
  have hrev (x y : Z) : rev (x + y) = rev x + rev y := by
    funext i
    fin_cases i <;> simp [Z, rev]
  have hsmul (r : K) (x : Z) : rev (r • x) = σ r • rev x := by
    funext i
    fin_cases i <;> simp [Z, rev]
  have hmul (r s y z : K) : T (r+y,s+z+r*y) = mul (T (r,s)) (T (y,z)) := by
    have hxy : kz (r*a*(y*a)+c*(r*b)*(y*b)) (r*a*(y*b)+r*b*(y*a)) = (r*y) • D := by
      rw [show r*a*(y*b) = r*b*(y*a) by ring, CharTwo.add_self_eq_zero]
      funext i
      fin_cases i <;> simp [Z, kz, D, A] <;> ring
    rw [hT]
    apply Prod.ext
    · exact Prod.ext (add_mul _ _ _) (add_mul _ _ _)
    · dsimp only [mul]
      rw [hxy, CharTwo.add_sq]
      simp only [add_smul]
      abel
  have hdisp (r s : K) : disp (T (r,s)) = (r^2+r) • M corr := by
    have ha : C - ![0,0,0,0,b] = kz u v := by
      funext i
      fin_cases i <;> simp [Z, C, kz]
    have hb : ![0,0,0,0,r*b] = r • (![0,0,0,0,b] : Z) := by
      funext i
      fin_cases i <;> simp
    have hz : M (kz u v) = 0 := (hM _).mpr ⟨_, _, rfl⟩
    have hd : M D = 0 := (hM _).mpr ⟨_, _, rfl⟩
    rw [hT]
    dsimp only [disp]
    rw [hb, add_sub_right_comm, add_sub_right_comm, ← smul_sub, ha,
      map_add, map_add, map_smul, map_smul, map_smul, hz, hd,
      smul_zero, smul_zero, zero_add, add_zero, add_comm]
  refine ⟨?_, hmul, ?_, ?_, ?_⟩
  · simp [hT, h, CharTwo.add_self_eq_zero]
  · intro r s
    have hc' : rev C = C + D := CharTwo.add_eq_iff_eq_add.mp hC
    rw [hT]
    dsimp only
    rw [hrev, hrev, hsmul, hsmul, hsmul, hc', hcorr, hD, map_add, map_pow]
    simp only [smul_add, add_smul]
    abel_nf
    simp [CharTwo.two_eq_zero (R := Z)]
  · intro hab
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
    have hz : D = 0 := by
      funext i
      fin_cases i <;> simp [Z, D, kz, A]
    have hcz : corr = 0 := by
      funext i
      fin_cases i <;> simp [Z, corr, kz, A]
    constructor
    · intro r s
      rw [← hmul]
      simp [hT, hz]
    · intro r
      rw [hdisp, hcz, map_zero, smul_zero]
  · intro hab
    have hA : A ≠ 0 := by
      intro hz
      have he : a^2 = c*b^2 := CharTwo.add_eq_zero.mp hz
      by_cases hb : b = 0
      · have ha : a = 0 := by simpa [hb] using he
        exact hab (Prod.ext ha hb)
      · exact hc (a/b) (by rw [div_pow, he, mul_div_cancel_right₀ _ (pow_ne_zero 2 hb)])
    have hd : D ≠ 0 := fun he => hA (congrFun he 0)
    have hM' : M corr ≠ 0 := by
      intro hz
      obtain ⟨x,y,hxy⟩ := (hM _).mp hz
      have he : corr 0 = corr 1 := by rw [hxy]; rfl
      exact hA (by simpa [Z, corr, kz] using he)
    obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one K (show (a,b) ≠ 0 from hab)
    obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one K hd
    let G : X →ₗ[K] K := g.comp (LinearMap.fst K (K × K) Z)
    have read (r s : K) :
        G (T (r,s)) = r ∧ l ((T (r,s)).2 - (r • C + (r+r^2) • corr)) = s := by
      rw [hT]
      constructor
      · change g (r • (a,b)) = r
        rw [map_smul, hg, smul_eq_mul, mul_one]
      · dsimp only
        rw [add_sub_cancel_left, map_smul, hl, smul_eq_mul, mul_one]
    refine ⟨?_, ⟨G, l, read⟩, hM', hdisp, ?_⟩
    · rintro ⟨r,s⟩ ⟨y,z⟩ he
      have hr : r = y := by rw [← (read r s).1, he, (read y z).1]
      subst y
      have hs : s = z := by rw [← (read r s).2, he, (read r z).2]
      rw [hs]
    · intro r s
      rw [hdisp, smul_eq_zero, or_iff_left hM', show r^2+r = r*(r+1) by ring,
        mul_eq_zero, CharTwo.add_eq_zero]

private theorem woB : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2] [IsAlgClosed k],
      (∀ (K : Type) [Field K] [CharP K 2] (O : Subring K) (t d a b c : K),
        t ∈ O → d ∈ O → c ∈ O →
        let pole := fun (x : K) (n : ℕ) => t ^ n * x ∈ O
        let deep := fun (x : K) (n : ℕ) => ∃ y ∈ O, x = t ^ n * y
        let A := (a + d*b)^2 + (t*c)*b^2
        (∀ i j : ℕ,
          let m := min i j
          let z := (i+j)/2
          pole (a+d*b) (m/2) → pole b ((m+1)/2) →
          pole (A+a*(a+d*b)) z ∧ pole (a*(a+d*b)) z ∧
          pole (a*b) (if Even i ∧ Even j then z else z+1) ∧
          pole (d*A+t*c*a*b) (if Odd i ∧ Odd j then z-1 else z)) ∧
        (∀ n e : ℕ, 2*e ≤ n → deep a (n-e) → deep b n →
          deep (a^2+c*b^2) n ∧ deep (a*a) n ∧ deep (a*b) n))) := by
  intro k _ _ _ K _ _ O t d a b c ht hd hc pole deep A
  have up {x : K} {l n : ℕ} (hx : pole x l) (h : l ≤ n) : pole x n := by
    change t ^ n * x ∈ O
    rw [← Nat.sub_add_cancel h, pow_add, mul_assoc]
    exact O.mul_mem (O.pow_mem ht _) hx
  have times {x y : K} {i j n : ℕ} (hx : pole x i) (hy : pole y j)
      (h : i + j ≤ n) : pole (x*y) n := by
    apply up _ h
    change t ^ (i+j) * (x*y) ∈ O
    rw [pow_add, mul_mul_mul_comm]
    exact O.mul_mem hx hy
  have plus {x y : K} {n : ℕ} (hx : pole x n) (hy : pole y n) : pole (x+y) n := by
    change t ^ n * (x + y) ∈ O
    rw [mul_add]
    exact O.add_mem hx hy
  have scale {x : K} {n : ℕ} (hx : pole x n) : pole (d*x) n := by
    change t ^ n * (d*x) ∈ O
    rw [mul_left_comm]
    exact O.mul_mem hd hx
  have shift {x : K} {n : ℕ} (hx : pole x (n+1)) : pole (t*c*x) n := by
    change t ^ n * (t*c*x) ∈ O
    rw [show t ^ n * (t*c*x) = c * (t ^ (n+1) * x) by rw [pow_succ]; ring]
    exact O.mul_mem hc hx
  constructor
  · intro i j m z hx hb
    have ha : pole a ((m+1)/2) := by
      have hx' := up hx (show m/2 ≤ (m+1)/2 by omega)
      have hd' := scale hb
      change t ^ ((m+1)/2) * a ∈ O
      simpa only [← mul_sub, add_sub_cancel_right] using O.sub_mem hx' hd'
    have hax : pole (a * (a+d*b)) z := times ha hx (by omega)
    have hA : pole A z := by
      unfold A
      rw [pow_two, pow_two]
      exact plus (times hx hx (by omega)) (shift (times hb hb (by omega)))
    refine ⟨plus hA hax, hax, times ha hb ?_, ?_⟩
    · split
      · obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := ‹Even i ∧ Even j›
        omega
      · omega
    · rw [show d*A+t*c*a*b = d*((a+d*b)*(a+d*b)) + t*c*((a+d*b)*b) by
        unfold A
        ring]
      apply plus
      · apply scale
        apply times hx hx
        split
        · obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := ‹Odd i ∧ Odd j›
          omega
        · omega
      · apply shift
        apply times hx hb
        split <;> omega
  · intro n e he ha hb
    have muldeep {x y : K} {i j : ℕ} (hx : deep x i) (hy : deep y j) (h : n ≤ i + j) :
        deep (x*y) n := by
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨v, hv, rfl⟩ := hy
      refine ⟨t ^ (i+j-n) * (u*v), O.mul_mem (O.pow_mem ht _) (O.mul_mem hu hv), ?_⟩
      rw [mul_mul_mul_comm, ← pow_add, ← mul_assoc (t ^ n), ← pow_add, Nat.add_sub_of_le h]
    have haa := muldeep ha ha (by omega)
    refine ⟨?_, haa, muldeep ha hb (by omega)⟩
    obtain ⟨u, hu, hau⟩ := haa
    obtain ⟨v, hv, hbv⟩ := muldeep hb hb (by omega)
    refine ⟨u+c*v, O.add_mem hu (O.mul_mem hc hv), ?_⟩
    rw [pow_two, pow_two, hau, hbv]
    ring

private theorem woC : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2] [IsAlgClosed k],
      (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
        let E := AlgebraicClosure (Padic p)
        ∀ (V U : Type) [AddCommGroup V] [Module E V] [FiniteDimensional E V]
          [AddCommGroup U] [Module E U] [FiniteDimensional E U]
          (H F : Module.End E V) (L : k → V ≃ₗ[E] V)
          (pull : U →ₗ[E] V) (tr : V →ₗ[E] U),
          (∀ r x, L (r+1) x = L r (H x)) →
          (∀ x, H (F x) = F (H x)) →
          (∀ x, tr (pull x) = (2 : E) • x) →
          (∀ x, pull (tr x) = x + H x) →
          let plus := LinearMap.ker (H - (1 : Module.End E V))
          let neg := LinearMap.ker (H + (1 : Module.End E V))
          H * H = 1 ∧ IsCompl plus neg ∧
          (∀ r, (∀ x ∈ plus, L (r+1) x = L r x) ∧
            (∀ x ∈ neg, L (r+1) x = -L r x)) ∧
          Function.Injective pull ∧ LinearMap.range pull = plus ∧
          LinearMap.ker tr = neg ∧
          (∀ z r : k, ∀ n : ℕ, z = r^2+r → z^(2^n) = z →
            let ε := ∑ i ∈ Finset.range n, z ^ (2^i)
            (ε = 0 ∨ ε = 1) ∧ r^(2^n) = r+ε ∧
            (∀ x ∈ plus, L (r^(2^n)) (F x) = L r (F x)) ∧
            (∀ x ∈ neg, L (r^(2^n)) (F x) =
              (if ε = 0 then L r (F x) else -L r (F x)))) ∧
          ((∀ r x, L r x = L 0 x) → neg = ⊥ ∧
            LinearMap.trace E V (H * F) = LinearMap.trace E V F))) := by
  intro k _ _ _ p _ _ E V U _ _ _ _ _ _ H F L pull tr hL hF ht hp plus neg
  have h₂ : (2 : E) ≠ 0 := by norm_num
  have hi (x : V) : H (H x) = x := by
    apply (L 0).injective
    rw [← hL, ← hL, zero_add, CharTwo.add_self_eq_zero]
  have pos_iff (x : V) : x ∈ plus ↔ H x = x := by
    change H x - x = 0 ↔ _
    exact sub_eq_zero
  have neg_iff (x : V) : x ∈ neg ↔ H x = -x := by
    change H x + x = 0 ↔ _
    exact eq_neg_iff_add_eq_zero.symm
  have hdis : Disjoint plus neg := by
    apply Submodule.disjoint_def.mpr
    intro x hx hy
    have hzero : (2 : E) • x = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp (((pos_iff x).mp hx).symm.trans ((neg_iff x).mp hy))
    exact (smul_eq_zero.mp hzero).resolve_left h₂
  have hcod : Codisjoint plus neg := by
    rw [codisjoint_iff, eq_top_iff]
    intro x _
    apply ((plus ⊔ neg : Submodule E V).smul_mem_iff h₂).mp
    refine Submodule.mem_sup.mpr ⟨x + H x, (pos_iff _).mpr ?_,
      x - H x, (neg_iff _).mpr ?_, ?_⟩
    · rw [map_add, hi, add_comm]
    · rw [map_sub, hi, neg_sub]
    · rw [two_smul]
      abel
  have hsign (r : k) : (∀ x ∈ plus, L (r+1) x = L r x) ∧
      (∀ x ∈ neg, L (r+1) x = -L r x) := by
    constructor
    · intro x hx
      rw [hL, (pos_iff x).mp hx]
    · intro x hx
      rw [hL, (neg_iff x).mp hx, map_neg]
  have hinj : Function.Injective pull := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hz : (2 : E) • x = 0 := by rw [← ht, hx, map_zero]
    exact (smul_eq_zero.mp hz).resolve_left h₂
  refine ⟨LinearMap.ext hi, ⟨hdis,hcod⟩, hsign, hinj, ?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      apply (pos_iff _).mpr
      apply add_left_cancel (a := pull x)
      rw [← hp, ht, map_smul, two_smul]
    · intro x hx
      apply ((LinearMap.range pull).smul_mem_iff h₂).mp
      exact ⟨tr x, by rw [hp, (pos_iff x).mp hx, two_smul]⟩
  · ext x
    rw [LinearMap.mem_ker, neg_iff, ← hinj.eq_iff, hp, map_zero, add_comm,
      eq_neg_iff_add_eq_zero]
  · intro z r n hz hn ε
    have hstep (m : ℕ) : z^(2^m) = (r^(2^m))^2 + r^(2^m) := by
      rw [hz, add_pow_char_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    have htel (m : ℕ) : r^(2^m) = r + ∑ i ∈ Finset.range m, z^(2^i) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ← ih, hstep, pow_succ, pow_mul]
        rw [add_comm ((r ^ (2 ^ m)) ^ 2), CharTwo.add_cancel_left]
    have hr : r^(2^n) = r+ε := htel n
    have he : ε = 0 ∨ ε = 1 := by
      have h := hstep n
      rw [hn, hz, hr, add_pow_char] at h
      have hz' : ε * (ε+1) = 0 := by
        apply add_left_cancel (a := r^2+r)
        rw [add_zero]
        refine Eq.trans ?_ h.symm
        ring
      exact (mul_eq_zero.mp hz').imp_right fun h =>
        (eq_neg_iff_add_eq_zero.mpr h).trans (CharTwo.neg_eq _)
    refine ⟨he,hr,?_,?_⟩
    · intro x hx
      have hf : F x ∈ plus := (pos_iff _).mpr (by rw [hF, (pos_iff _).mp hx])
      rw [hr]
      rcases he with h | h
      · rw [h, add_zero]
      · rw [h, (hsign r).1 _ hf]
    · intro x hx
      have hf : F x ∈ neg := (neg_iff _).mpr (by rw [hF, (neg_iff _).mp hx, map_neg])
      rw [hr]
      rcases he with h | h
      · rw [ite_eq_left h, h, add_zero]
      · rw [h, ite_eq_right one_ne_zero, (hsign r).2 _ hf]
  · intro hc
    have he (x : V) : H x = x := (L 0).injective ((hL 0 x).symm.trans (hc _ x))
    constructor
    · rw [eq_bot_iff]
      intro x hx
      exact Submodule.disjoint_def.mp hdis x ((pos_iff _).mpr (he x)) hx
    · rw [show H = 1 from LinearMap.ext he, one_mul]

private theorem woD : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2] [IsAlgClosed k],
      (∀ (X Y : Type) [TopologicalSpace X] [One Y]
        (S : Set X) (u : ℕ → X → Y),
        Dense S → (∀ i, IsClosed {x | u i x = 1}) →
        (∀ x, u 0 x = 1) → (∀ i x, x ∈ S → u (i+1) x = u i x) →
        ∀ i x, u i x = 1)) := by
  classical
  intro k _ _ _ X Y _ _ S u hS hclosed h0 hstep i x
  have h (n : ℕ) (a : X) (ha : a ∈ S) : u n a = 1 := by
    induction n with
    | zero => exact h0 a
    | succ m ih => exact (hstep m a ha).trans ih
  exact closure_minimal (s := S) (t := {y | u i y = 1}) (fun a ha => h i a ha)
    (hclosed i) (hS x)

theorem Conjectures.LanglandsBridges.WittOrbitReturnSign : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2] [IsAlgClosed k],
      (∀ (K : Type) [Field K] [CharP K 2] [Algebra k K]
        (σ : K ≃ₐ[k] K) (c a b u v : K),
        (∀ t : K, t ^ 2 ≠ c) → σ c = c → σ a = a → σ b = b →
        let Z := Fin 5 → K
        let X := (K × K) × Z
        let kz : K → K → Z := fun x y => ![x,x,y,c*y,0]
        let rev : Z → Z := fun V => ![σ (V 1),σ (V 0),σ (V 2),σ (V 3),σ (V 4)]
        let mul : X → X → X := fun x y =>
          (x.1 + y.1, x.2 + y.2 +
            kz (x.1.1*y.1.1+c*x.1.2*y.1.2) (x.1.1*y.1.2+x.1.2*y.1.1))
        let C : Z := ![u,u,v,c*v,b]
        let h : X := ((a,b),C)
        let A := a ^ 2 + c*b ^ 2
        let D := kz A 0
        rev C + D = C →
        ∀ M : Z →ₗ[K] (Fin 8 → K),
          (∀ w, (M w = 0 ↔ ∃ x y, w = kz x y)) →
          let disp : X → (Fin 8 → K) := fun g => M (g.2 - ![0,0,0,0,g.1.2])
          let corr : Z := ![A,0,0,0,0] + kz (a*a) (a*b)
          ∀ T : K × K → X, T = (fun p =>
            ((p.1*a,p.1*b), p.1 • C + (p.1 + p.1^2) • corr + p.2 • D)) →
          T (1,0) = h ∧
          (∀ r s y z, T (r+y,s+z+r*y) = mul (T (r,s)) (T (y,z))) ∧
          (∀ r s, rev (T (r,s)).2 + (σ r)^2 • D = (T (σ r,σ s)).2) ∧
          ((a,b) = (0,0) →
            (∀ r s, T (r+s,0) = mul (T (r,0)) (T (s,0))) ∧
            ∀ r, disp (T (r,0)) = 0) ∧
          ((a,b) ≠ (0,0) → Function.Injective T ∧
            (∃ g : X →ₗ[K] K, ∃ l : Z →ₗ[K] K, ∀ r s, g (T (r,s)) = r ∧
              l ((T (r,s)).2 - (r • C + (r + r^2) • corr)) = s) ∧ M corr ≠ 0 ∧
            (∀ r s, disp (T (r,s)) = (r^2+r) • M corr) ∧
            (∀ r s, (disp (T (r,s)) = 0 ↔ r = 0 ∨ r = 1)))) ∧
      (∀ (K : Type) [Field K] [CharP K 2] (O : Subring K) (t d a b c : K),
        t ∈ O → d ∈ O → c ∈ O →
        let pole := fun (x : K) (n : ℕ) => t ^ n * x ∈ O
        let deep := fun (x : K) (n : ℕ) => ∃ y ∈ O, x = t ^ n * y
        let A := (a + d*b)^2 + (t*c)*b^2
        (∀ i j : ℕ,
          let m := min i j
          let z := (i+j)/2
          pole (a+d*b) (m/2) → pole b ((m+1)/2) →
          pole (A+a*(a+d*b)) z ∧ pole (a*(a+d*b)) z ∧
          pole (a*b) (if Even i ∧ Even j then z else z+1) ∧
          pole (d*A+t*c*a*b) (if Odd i ∧ Odd j then z-1 else z)) ∧
        (∀ n e : ℕ, 2*e ≤ n → deep a (n-e) → deep b n →
          deep (a^2+c*b^2) n ∧ deep (a*a) n ∧ deep (a*b) n)) ∧
      (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
        let E := AlgebraicClosure (Padic p)
        ∀ (V U : Type) [AddCommGroup V] [Module E V] [FiniteDimensional E V]
          [AddCommGroup U] [Module E U] [FiniteDimensional E U]
          (H F : Module.End E V) (L : k → V ≃ₗ[E] V)
          (pull : U →ₗ[E] V) (tr : V →ₗ[E] U),
          (∀ r x, L (r+1) x = L r (H x)) →
          (∀ x, H (F x) = F (H x)) →
          (∀ x, tr (pull x) = (2 : E) • x) →
          (∀ x, pull (tr x) = x + H x) →
          let plus := LinearMap.ker (H - (1 : Module.End E V))
          let neg := LinearMap.ker (H + (1 : Module.End E V))
          H * H = 1 ∧ IsCompl plus neg ∧
          (∀ r, (∀ x ∈ plus, L (r+1) x = L r x) ∧
            (∀ x ∈ neg, L (r+1) x = -L r x)) ∧
          Function.Injective pull ∧ LinearMap.range pull = plus ∧
          LinearMap.ker tr = neg ∧
          (∀ z r : k, ∀ n : ℕ, z = r^2+r → z^(2^n) = z →
            let ε := ∑ i ∈ Finset.range n, z ^ (2^i)
            (ε = 0 ∨ ε = 1) ∧ r^(2^n) = r+ε ∧
            (∀ x ∈ plus, L (r^(2^n)) (F x) = L r (F x)) ∧
            (∀ x ∈ neg, L (r^(2^n)) (F x) =
              (if ε = 0 then L r (F x) else -L r (F x)))) ∧
          ((∀ r x, L r x = L 0 x) → neg = ⊥ ∧
            LinearMap.trace E V (H * F) = LinearMap.trace E V F)) ∧
      (∀ (X Y : Type) [TopologicalSpace X] [One Y]
        (S : Set X) (u : ℕ → X → Y),
        Dense S → (∀ i, IsClosed {x | u i x = 1}) →
        (∀ x, u 0 x = 1) → (∀ i x, x ∈ S → u (i+1) x = u i x) →
        ∀ i x, u i x = 1)) := by
  classical
  intro k _ _ _
  exact ⟨woA k, woB k, woC k, woD k⟩
