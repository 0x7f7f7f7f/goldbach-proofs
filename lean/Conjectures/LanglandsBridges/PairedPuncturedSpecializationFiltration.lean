import Mathlib

private theorem pairedAlt {R B : Type} [CommRing R] [Ring B] (I : Type) [Fintype I] [DecidableEq I] (d : ℕ) (hs : Fintype.card I * Fintype.card I < d)
    (φ : B →+* Matrix I I R) (X Y : Fin d → B) (z : B) :
    φ (∑ σ : Equiv.Perm (Fin d), (((Equiv.Perm.sign σ : ℤ) : B) *
      ((List.finRange d).map (fun i => Y i * X (σ i))).prod * z)) = 0 := by
  classical
  let M := Matrix I I R
  let f := (MultilinearMap.mkPiAlgebraFin R d M).compLinearMap
    (fun i : Fin d => LinearMap.mulLeft R (φ (Y i)))
  have hf : MultilinearMap.alternatization f = 0 := by
    apply Module.Basis.ext_alternating (Matrix.stdBasis R I I)
    intro g hg
    have := Fintype.card_le_of_injective g hg
    simp only [Fintype.card_fin,Fintype.card_prod] at this
    omega
  have he := DFunLike.congr_fun hf (fun i => φ (X i))
  rw [MultilinearMap.alternatization_apply,AlternatingMap.zero_apply] at he
  rw [map_sum]
  refine Eq.trans ?_ (show (∑ σ : Equiv.Perm (Fin d),
    Equiv.Perm.sign σ • (MultilinearMap.domDomCongr σ f) (fun i => φ (X i))) * φ z = 0 from by
      rw [he,zero_mul])
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro g _
  simp only [map_mul,map_intCast,map_list_prod,List.map_map,Function.comp_def,
    Units.smul_def,zsmul_eq_mul,MultilinearMap.domDomCongr_apply,f,
    MultilinearMap.compLinearMap_apply,MultilinearMap.mkPiAlgebraFin_apply,
    LinearMap.mulLeft_apply,List.ofFn_eq_map]

private lemma pairedCoeff (P : Polynomial ℕ) (l : ℕ) :
    P.coeff l ≤ P.eval 1 := by
  by_cases le : l ≤ P.natDegree
  · rw [Polynomial.eval_eq_sum_range]
    simp only [one_pow,mul_one]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le le))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    exact Nat.zero_le _

theorem Conjectures.LanglandsBridges.PairedPuncturedSpecializationFiltration : (by
  classical
  exact
    ∀ (O R Γ A M : Type) [CommRing O] [CommRing R] [Algebra O R] [Group Γ]
      [AddCommGroup A] [Module R A] [AddCommGroup M] [Module R M]
      (n : ℕ), 0 < n →
      let B := MonoidAlgebra O Γ
      let N := 12 ^ n
      let d := N ^ 2 + 1
      let alt := fun (X Y : Fin d → B) (z : B) =>
        ∑ σ : Equiv.Perm (Fin d), (((Equiv.Perm.sign σ : ℤ) : B) *
          ((List.finRange d).map (fun i => Y i * X (σ i))).prod * z)
      let atom := fun b : B =>
        ∃ (l r z : B) (X Y : Fin d → B), b = l * alt X Y z * r
      let J := {b : B | ∃ w : List B, (∀ x ∈ w, atom x) ∧ b = w.sum}
      let C := Finset (Fin n)
      let c := fun l e : ℕ =>
        ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ)^l).coeff (l+e)
      ∀ (idx : C → ℕ) (H : ℕ → Type) [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)],
        let I := fun i : ℕ => Σ s : {s : C // s.card = i},
          ((↥s.val → Fin (c 2 0)) × Fin (c (2*(n-i)) (idx s.val)))
        let V := fun i => I i → A
        ∀ (act : ∀ i, B →+* Module.End R (H i)) (out : B →+* Module.End R M)
          (mat : ∀ i, B →+* Matrix (I i) (I i) R)
          (u : ∀ i, H i →ₗ[R] H (i + 1))
          (v : ∀ i, H (i + 1) →ₗ[R] V i)
          (inc : M →ₗ[R] H (n + 1)) (pr : H (n + 1) →ₗ[R] M)
          (g : ∀ i, ℤ → Module.End R (H i)) (deg : ℤ → Module.End R M),
          let rho := fun (i : ℕ) (b : B) (a : V i) (j : I i) =>
            ∑ t, mat i b j t • a t
          Subsingleton (H 0) →
          (∀ x, pr (inc x) = x) →
          (∀ b x, inc (out b x) = act (n + 1) b (inc x)) →
          (∀ j x, inc (deg j x) = g (n + 1) j (inc x)) →
          (∀ i : ℕ, (i ≤ n →
            LinearMap.range (u i) = LinearMap.ker (v i) ∧
            (∀ b x, u i (act i b x) = act (i + 1) b (u i x)) ∧
            (∀ b x, v i (act (i + 1) b x) = rho i b (v i x)) ∧
            (∀ j x, g (i + 1) j (u i x) = u i (g i j x)) ∧
            (∀ j : ℤ, (10 * (n : ℤ) < |j| → ∀ x,
              g (i + 1) j (g (i + 1) j x) = g (i + 1) j x ∧
              v i (g (i + 1) j x) = 0)))) →
          (∀ i : ℕ, (i ≤ n →
            Fintype.card (I i) ≤ Nat.choose n i * 3^i * 9^(n-i))) ∧
          (∑ i ∈ Finset.range (n+1), Fintype.card (I i)) ≤ N ∧
          (∃ (F : ℕ → Submodule R M) (L : ∀ i, Submodule R (V i × M)),
            F 0 = ⊥ ∧ F (n+1) = ⊤ ∧
            ∀ i : ℕ, (i ≤ n →
              F i ≤ F (i+1) ∧
              (∀ b x, (x ∈ F i → out b x ∈ F i)) ∧
              (∀ y, (y ∈ F (i+1) ↔ ∃ x, (x,y) ∈ L i)) ∧
              (∀ y, (y ∈ F i ↔ ((0 : V i),y) ∈ L i)) ∧
              (∀ b x y, ((x,y) ∈ L i → (rho i b x, out b y) ∈ L i)) ∧
              (∀ b ∈ J, ∀ y ∈ F (i+1), out b y ∈ F i))) ∧
          (∀ j : ℤ, (10 * (n : ℤ) < |j| → deg j = 0)) ∧
          (∀ w : List B, (w.length = n+1 → (∀ b ∈ w, b ∈ J) → out w.prod = 0))) := by
  classical
  intro O R Γ A M _ _ _ _ _ _ _ _ n hn B N d alt atom J C c idx H _ _ I V act out mat u v inc pr g deg rho
    hsub retr hinc hdeg hstep
  have c2 : c 2 0 = 3 := by
    change ((1 + Polynomial.X + Polynomial.X^2 : Polynomial ℕ)^2).coeff 2 = 3
    rw [show (1 + Polynomial.X + Polynomial.X^2 : Polynomial ℕ)^2 =
       1 + Polynomial.X + Polynomial.X + Polynomial.X^2 + Polynomial.X^2 + Polynomial.X^2 +
       Polynomial.X^3 + Polynomial.X^3 + Polynomial.X^4 by ring]
    norm_num [Polynomial.coeff_add,Polynomial.coeff_X_pow,Polynomial.coeff_one,Polynomial.coeff_X]
  have ec (l e) : c (2*l) e ≤ 9^l := by
    refine (pairedCoeff _ _).trans ?_
    rw [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_one,
      Polynomial.eval_X,Polynomial.eval_pow,Polynomial.eval_X,pow_mul]
    exact le_rfl
  let r := fun i => Fintype.card (I i)
  have point (i) (_ : i ≤ n) : r i ≤ Nat.choose n i * 3^i * 9^(n-i) := by
    unfold r I
    rw [Fintype.card_sigma]
    let S := {s : C // s.card = i}
    calc
      _ ≤ ∑ _s : S, 3^i * 9^(n-i) := by
        apply Finset.sum_le_sum
        intro s _
        rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe,s.property,c2]
        exact Nat.mul_le_mul_left _ (ec _ _)
      _ = _ := by
        rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
        unfold S C
        rw [Fintype.card_finset_len,Fintype.card_fin,mul_assoc]
  have total : (∑ i ∈ Finset.range (n+1), r i) ≤ N := by
    have he : N = (3+9)^n := rfl
    rw [he,add_pow]
    apply Finset.sum_le_sum
    intro i hi
    convert point i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) using 1
    rw [Nat.cast_id];ring
  have bound (i : ℕ) (hi : i ≤ n) : r i ≤ N :=
    (Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))).trans total
  have mat0 (i : ℕ) (hi : i ≤ n) (b : B) (hb : b ∈ J) : mat i b = 0 := by
    obtain ⟨l,hl,rfl⟩ := hb
    have tiny (x : B) (h : atom x) : mat i x = 0 := by
      obtain ⟨l,r₀,z,X,Y,rfl⟩ := h
      have hle : r i * r i < d := by
        unfold d
        rw [sq]
        exact Nat.lt_succ_of_le (Nat.mul_le_mul (bound i hi) (bound i hi))
      rw [map_mul,map_mul,show mat i (alt X Y z) = 0 from pairedAlt (I i) d hle (mat i) X Y z,mul_zero,zero_mul]
    induction l with
    | nil => rw [List.sum_nil,map_zero]
    | cons x l ih =>
      rw [List.sum_cons,map_add,tiny x (hl _ (by simp)),ih (by intro y hy;exact hl y (by simp [hy])),add_zero]
  have vanish (i : ℕ) (hi : i ≤ n) (j : ℤ) (hj : (10:ℤ)*n < |j|) (x : H (i+1)) :
      g (i+1) j x = 0 := by
    induction i with
    | zero =>
      obtain ⟨hr,_,_,hc,hd⟩ := hstep 0 hi
      obtain ⟨he,hz⟩ := hd j hj x
      have hv : g 1 j x ∈ LinearMap.range (u 0) := by rw [hr];exact hz
      obtain ⟨y,hy⟩ := hv
      rw [← hy,Subsingleton.elim y 0,map_zero]
    | succ i ih =>
      obtain ⟨hr,_,_,hc,hd⟩ := hstep (i+1) hi
      obtain ⟨he,hz⟩ := hd j hj x
      have hv : g (i+2) j x ∈ LinearMap.range (u (i+1)) := by rw [hr];exact hz
      obtain ⟨y,hy⟩ := hv
      rw [← he,← hy,hc,ih (by omega),map_zero]
  have acts (m : ℕ) (hm : m ≤ n+1) (w : List B) (hw : w.length = m)
      (hb : ∀ b ∈ w, b ∈ J) (x : H m) : act m w.prod x = 0 := by
    induction m generalizing w with
    | zero => exact Subsingleton.elim _ _
    | succ m ih =>
      induction w using List.reverseRecOn with
      | nil => simp at hw
      | append_singleton l b _ =>
        have ht : m ≤ n := by omega
        obtain ⟨hr,hu,hv,_⟩ := hstep m ht
        have hz : act (m+1) b x ∈ LinearMap.range (u m) := by
          rw [hr,LinearMap.mem_ker,hv]
          funext j
          simp [rho,V,mat0 m ht b (hb b (by simp))]
        obtain ⟨y,hy⟩ := hz
        rw [List.prod_append,List.prod_singleton,map_mul,Module.End.mul_apply,← hy,← hu,
          ih (by omega) l (by simpa using hw) (by intro c h;exact hb c (by simp [h])),map_zero]
  refine ⟨point,total,?_,?_,?_⟩
  case refine_2 =>
    intro j hj
    refine LinearMap.ext fun x => ?_
    have h := hdeg j x
    rw [vanish n le_rfl _ hj] at h
    exact (retr _).symm.trans ((congrArg pr h).trans (map_zero _))
  case refine_3 =>
    intro w hw hb
    refine LinearMap.ext fun x => ?_
    have h := hinc w.prod x
    rw [acts _ le_rfl _ hw hb] at h
    exact (retr _).symm.trans ((congrArg pr h).trans (map_zero _))
  have chain (k : ℕ) (hk : k ≤ n+1) :
      ∃ m : ∀ i, H i →ₗ[R] H (n+1), m (n+1) = LinearMap.id ∧
        ∀ i, k ≤ i → i ≤ n → m i = (m (i+1)).comp (u i) := by
    induction hk using Nat.decreasingInduction with
    | self =>
      let f : ∀ i, H i →ₗ[R] H (n+1) := fun i => 0
      exact ⟨Function.update f (n+1) LinearMap.id,Function.update_self _ _ _,fun i hi hi' => by omega⟩
    | of_succ k hk ih =>
      obtain ⟨m,hm,he⟩ := ih
      refine ⟨Function.update m k ((m (k+1)).comp (u k)),?_,?_⟩
      · rw [Function.update_of_ne (by omega),hm]
      intro i h₁ h₂
      rw [Function.update_of_ne (show i+1 ≠ k by omega)]
      by_cases hi : i = k
      · subst i;rw [Function.update_self]
      · rw [Function.update_of_ne hi,he i (by omega) h₂]
  obtain ⟨m,hm,he⟩ := chain 0 (Nat.zero_le _)
  have commute (i : ℕ) (hi : i ≤ n+1) (b : B) (x : H i) :
      m i (act i b x) = act (n+1) b (m i x) := by
    induction hi using Nat.decreasingInduction with
    | self => rw [hm];rfl
    | of_succ i hi ih =>
      have h := (hstep i (by omega)).2.1
      rw [he i (Nat.zero_le i) (by omega),LinearMap.comp_apply,LinearMap.comp_apply,h,ih]
  let F := fun i => (LinearMap.range (m i)).comap inc
  let L := fun i => (LinearMap.range ((v i).prod (m (i+1)))).comap
    ((LinearMap.id : V i →ₗ[R] V i).prodMap inc)
  refine ⟨F,L,?_,?_,?_⟩
  · apply eq_bot_iff.mpr
    rintro y ⟨x,hx⟩
    rw [Subsingleton.elim x 0,map_zero] at hx
    exact (retr y).symm.trans ((congrArg pr hx.symm).trans (map_zero _))
  · unfold F
    rw [hm,LinearMap.range_id]
    exact Submodule.comap_top _
  intro i hi
  have hr := (hstep i hi).1
  have hv := (hstep i hi).2.2.1
  have hg : m i = (m (i+1)).comp (u i) := he i (Nat.zero_le _) hi
  have drop (z : H (i+1)) (hz : v i z = 0) (y : M) (hy : m (i+1) z = inc y) : y ∈ F i := by
    have uz : z ∈ LinearMap.range (u i) := by rw [hr,LinearMap.mem_ker];exact hz
    obtain ⟨x,rfl⟩ := uz
    exact ⟨x,by rw [hg];exact hy⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rintro y ⟨x,hx⟩
    exact ⟨u i x,by rw [hg] at hx;exact hx⟩
  · rintro b y ⟨x,hx⟩
    exact ⟨act i b x,by rw [commute i (by omega),hx,hinc]⟩
  · intro y
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨v i x,x,Prod.ext rfl hx⟩
    · rintro ⟨x,z,hz⟩
      exact ⟨z,congrArg Prod.snd hz⟩
  · intro y
    constructor
    · rintro ⟨x,hx⟩
      have hz : v i (u i x) = 0 := by
        rw [← LinearMap.mem_ker,← hr]
        exact ⟨_,rfl⟩
      rw [hg] at hx
      exact ⟨u i x,Prod.ext hz hx⟩
    · rintro ⟨z,hz⟩
      exact drop z (congrArg Prod.fst hz) y (congrArg Prod.snd hz)
  · rintro b x y ⟨z,hz⟩
    have hx : v i z = x := congrArg Prod.fst hz
    have hy : m (i+1) z = inc y := congrArg Prod.snd hz
    refine ⟨act (i+1) b z,Prod.ext ?_ ?_⟩
    · subst x
      exact hv b z
    · change m (i+1) (act (i+1) b z) = inc (out b y)
      rw [commute (i+1) (by omega),hy,hinc]
  · rintro b hb y ⟨z,hz⟩
    refine drop (act (i+1) b z) ?_ _ ?_
    · rw [hv]
      funext j
      simp [rho,V,mat0 i hi b hb]
    · rw [commute (i+1) (by omega),hz,hinc]
