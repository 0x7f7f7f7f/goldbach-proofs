import Mathlib

namespace Punc

lemma count (n : ℕ) (h : Finset (Fin n) → ℕ) :
    (∑ i ∈ Finset.range (n + 1), ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
      6 ^ i * Nat.choose (4 * (n - i)) (h S)) ≤ 22 ^ n := by
  rw [show (22 : ℕ) = 6 + 16 by rfl, add_pow]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
        6^i * 2^(4 * (n-i)) :=
      Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, pow_mul (2:ℕ), show (2:ℕ)^4 = 16 by rfl]
      simp only [Nat.cast_id]
      ring

end Punc


namespace Punc
section
variable {R B : Type} [CommRing R] [Ring B] {s d : ℕ}

lemma alt_zero (h : s*s < d) (mat : B →+* Matrix (Fin s) (Fin s) R)
    (X Y : Fin d → B) (z : B) :
    mat (∑ σ : Equiv.Perm (Fin d), (((Equiv.Perm.sign σ : ℤ) : B) *
        ((List.finRange d).map (fun i => Y i * X (σ i))).prod * z)) = 0 := by
  let D := Matrix (Fin s) (Fin s) R
  let m := (MultilinearMap.mkPiAlgebraFin R d D).compLinearMap
    (fun i => LinearMap.mulLeft R (mat (Y i)))
  have hz : m.alternatization = 0 := by
    apply (Matrix.stdBasis R (Fin s) (Fin s)).ext_alternating
    intro v hv
    have hle := Fintype.card_le_of_injective v hv
    simp only [Fintype.card_fin,Fintype.card_prod] at hle
    exact False.elim (h.not_ge hle)
  have he : m.alternatization (fun i => mat (X i)) = 0 := by rw [hz]; rfl
  rw [← Finset.sum_mul, map_mul]
  suffices h0 : mat (∑ σ : Equiv.Perm (Fin d), (((Equiv.Perm.sign σ : ℤ) : B) *
      ((List.finRange d).map (fun i => Y i * X (σ i))).prod)) = 0 by
    rw [h0,zero_mul]
  simpa only [m,D,MultilinearMap.alternatization_apply,MultilinearMap.domDomCongr_apply,
    MultilinearMap.compLinearMap_apply,MultilinearMap.mkPiAlgebraFin_apply,
    LinearMap.mulLeft_apply,Units.smul_def,zsmul_eq_mul,List.ofFn_eq_map,map_sum,
    map_mul,map_intCast,map_list_prod,List.map_map,Function.comp_def] using he

end
end Punc

namespace Punc
noncomputable section

variable {R B : Type} [CommRing R] [Ring B]
  {H V : ℕ → Type} [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]

def toEnd (u : ∀ i, H i →ₗ[R] H (i+1)) (N i : ℕ) : H i →ₗ[R] H N :=
  if hi : i < N then (toEnd u N (i+1)).comp (u i)
  else if he : i = N then by subst i; exact LinearMap.id else 0
termination_by N-i

lemma filtration (n : ℕ) (u : ∀ i, H i →ₗ[R] H (i+1)) (v : ∀ i, H (i+1) →ₗ[R] V i)
    (act : ∀ i, B →+* Module.End R (H i)) (rho : ∀ i, B → V i → V i)
    (hz : Subsingleton (H 0))
    (he : ∀ i, i ≤ n → (u i).range = (v i).ker)
    (ha : ∀ i, i ≤ n → ∀ b x, u i (act i b x) = act (i+1) b (u i x))
    (hv : ∀ i, i ≤ n → ∀ b x, v i (act (i+1) b x) = rho i b (v i x)) :
    ∃ (F : ℕ → Submodule R (H (n + 1))) (L : ∀ i, Submodule R (V i × H (n + 1))),
      F 0 = ⊥ ∧ F (n + 1) = ⊤ ∧
      ∀ i : ℕ, (i ≤ n →
        F i ≤ F (i + 1) ∧
        (∀ b x, (x ∈ F i → act (n + 1) b x ∈ F i)) ∧
        (∀ y, (y ∈ F (i + 1) ↔ ∃ x, (x,y) ∈ L i)) ∧
        (∀ y, (y ∈ F i ↔ ((0 : V i),y) ∈ L i)) ∧
        (∀ b x y, ((x,y) ∈ L i → (rho i b x, act (n + 1) b y) ∈ L i))) := by
  let T := toEnd u (n+1)
  have ht : T (n+1) = LinearMap.id := by
    unfold T
    rw [toEnd,dite_eq_right (lt_irrefl _),dite_eq_left rfl]
  have hc (i) (hi : i ≤ n) : T i = (T (i+1)).comp (u i) := by
    unfold T
    rw [toEnd,dite_eq_left (Nat.lt_succ_of_le hi)]
  have hcom (i) (hi : i ≤ n+1) : ∀ b x, T i (act i b x) = act (n+1) b (T i x) := by
    induction hi using Nat.decreasingInduction with
    | self => intro b x; simp only [ht,LinearMap.id_apply]
    | of_succ j hj ih =>
      intro b x
      rw [hc j (by omega),LinearMap.comp_apply,LinearMap.comp_apply,ha j (by omega),ih]
  refine ⟨fun i => (T i).range,fun i => ((v i).prod (T (i+1))).range,?_,?_,?_⟩
  · apply LinearMap.range_eq_bot.mpr
    ext x
    rw [Subsingleton.elim x 0,map_zero,LinearMap.zero_apply]
  · change (T (n+1)).range = ⊤
    rw [ht,LinearMap.range_id]
  intro i hi
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨u i x,by rw [hc i hi,LinearMap.comp_apply]⟩
  · rintro b _ ⟨x,rfl⟩
    exact ⟨act i b x,hcom i (by omega) b x⟩
  · intro y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨v i x,x,rfl⟩
    · rintro ⟨x,a,ha'⟩
      exact ⟨a,congrArg Prod.snd ha'⟩
  · intro y
    constructor
    · rintro ⟨x,rfl⟩
      have hzero : v i (u i x) = 0 := LinearMap.mem_ker.mp
        ((he i hi) ▸ LinearMap.mem_range_self (u i) x)
      refine ⟨u i x,?_⟩
      change (v i (u i x),T (i+1) (u i x)) = _
      rw [hzero,hc i hi,LinearMap.comp_apply]
    · rintro ⟨a,ha'⟩
      have hzero : v i a = 0 := congrArg Prod.fst ha'
      have hmem : a ∈ (u i).range := (he i hi).symm ▸ LinearMap.mem_ker.mpr hzero
      obtain ⟨x,rfl⟩ := hmem
      refine ⟨x,?_⟩
      rw [hc i hi,LinearMap.comp_apply]
      exact congrArg Prod.snd ha'
  · rintro b x y ⟨a,ha'⟩
    change (v i a,T (i+1) a) = (x,y) at ha'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ha'
    refine ⟨act (i+1) b a,?_⟩
    change (v i (act (i+1) b a),T (i+1) (act (i+1) b a)) = _
    rw [hv i hi,hcom (i+1) (by omega)]

end
end Punc

namespace Punc

variable {R B : Type} [CommRing R] [Ring B]
  {H V : ℕ → Type} [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]

lemma products (n : ℕ) (u : ∀ i, H i →ₗ[R] H (i+1)) (v : ∀ i, H (i+1) →ₗ[R] V i)
    (act : ∀ i, B →+* Module.End R (H i)) (J : Set B)
    (hz : Subsingleton (H 0))
    (he : ∀ i, i ≤ n → (u i).range = (v i).ker)
    (ha : ∀ i, i ≤ n → ∀ b x, u i (act i b x) = act (i+1) b (u i x))
    (hk : ∀ i, i ≤ n → ∀ b ∈ J, ∀ x, v i (act (i+1) b x) = 0)
    (w : List B) :
    ∀ i, i ≤ n+1 → w.length = i → (∀ b ∈ w, b ∈ J) → ∀ x, act i w.prod x = 0 := by
  induction w using List.reverseRecOn with
  | nil =>
    intro i _ hi _ x
    subst i
    exact Subsingleton.elim _ _
  | append_singleton l b ih =>
    intro i hi hw hm x
    rw [List.length_append,List.length_singleton] at hw
    subst i
    have hl : l.length ≤ n := by omega
    have hm' : ∀ c ∈ l, c ∈ J := fun c hc => hm c (List.mem_append_left _ hc)
    have hb : b ∈ J := hm b (by simp)
    have hmem : act (l.length+1) b x ∈ (u l.length).range := by
      rw [he _ hl]
      exact LinearMap.mem_ker.mpr (hk _ hl b hb x)
    obtain ⟨y,hy⟩ := hmem
    rw [List.prod_append,List.prod_singleton,map_mul,mul_apply_eq_comp,← hy,
      ← ha _ hl,ih _ (by omega) rfl hm',map_zero]

lemma idem (n : ℕ) (u : ∀ i, H i →ₗ[R] H (i+1)) (v : ∀ i, H (i+1) →ₗ[R] V i)
    (g : ∀ i, Module.End R (H i))
    (hz : Subsingleton (H 0))
    (he : ∀ i, i ≤ n → (u i).range = (v i).ker)
    (hu : ∀ i, i ≤ n → ∀ x, g (i+1) (u i x) = u i (g i x))
    (hk : ∀ i, i ≤ n → ∀ x, g (i+1) (g (i+1) x) = g (i+1) x ∧ v i (g (i+1) x) = 0)
    (i : ℕ) (hi : i ≤ n+1) : ∀ x, g i x = 0 := by
  induction i with
  | zero => exact fun _ => Subsingleton.elim _ _
  | succ i ih =>
    intro x
    have hl : i ≤ n := by omega
    obtain ⟨h1,h2⟩ := hk i hl x
    have hmem : g (i+1) x ∈ (u i).range := (he i hl).symm ▸ LinearMap.mem_ker.mpr h2
    obtain ⟨y,hy⟩ := hmem
    exact h1.symm.trans (by rw [← hy,hu _ hl,ih (by omega),map_zero])

end Punc

theorem Conjectures.LanglandsBridges.PuncturedRankOnePermutationBound : (by
  classical
  exact
    ∀ (R B A M : Type) [CommRing R] [Ring B] [AddCommGroup A] [Module R A]
      [AddCommGroup M] [Module R M] (n : ℕ), 0 < n →
      let N := 22 ^ n
      let d := N ^ 2 + 1
      let alt := fun (X Y : Fin d → B) (z : B) =>
        ∑ σ : Equiv.Perm (Fin d), (((Equiv.Perm.sign σ : ℤ) : B) *
          ((List.finRange d).map (fun i => Y i * X (σ i))).prod * z)
      let atom := fun b : B =>
        ∃ (l r z : B) (X Y : Fin d → B), b = l * alt X Y z * r
      let J := {b : B | ∃ w : List B, (∀ x ∈ w, atom x) ∧ b = w.sum}
      let C := Finset (Fin n)
      ∀ (h : C → ℕ) (H : ℕ → Type)
        [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)],
        let r := fun i : ℕ =>
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
            6 ^ i * Nat.choose (4 * (n - i)) (h S)
        let V := fun i : ℕ => Fin (r i) → A
        ∀ (act : ∀ i, B →+* Module.End R (H i)) (out : B →+* Module.End R M)
          (mat : ∀ i, B →+* Matrix (Fin (r i)) (Fin (r i)) R)
          (u : ∀ i, H i →ₗ[R] H (i + 1))
          (v : ∀ i, H (i + 1) →ₗ[R] V i)
          (inc : M →ₗ[R] H (n + 1)) (pr : H (n + 1) →ₗ[R] M)
          (g : ∀ i, ℤ → Module.End R (H i)) (deg : ℤ → Module.End R M),
          let rho := fun (i : ℕ) (b : B) (a : V i) (j : Fin (r i)) =>
            ∑ t, mat i b j t • a t
          Subsingleton (H 0) →
          (∀ x, pr (inc x) = x) →
          (∀ b x, inc (out b x) = act (n + 1) b (inc x)) →
          (∀ b x, pr (act (n + 1) b x) = out b (pr x)) →
          (∀ j x, inc (deg j x) = g (n + 1) j (inc x)) →
          (∀ i : ℕ, (i ≤ n → LinearMap.range (u i) = LinearMap.ker (v i) ∧
            (∀ b x, u i (act i b x) = act (i + 1) b (u i x)) ∧
            (∀ b x, v i (act (i + 1) b x) = rho i b (v i x)) ∧
            (∀ j x, g (i + 1) j (u i x) = u i (g i j x)) ∧
            (∀ j : ℤ, ((10 : ℤ) * n < |j| → ∀ x,
              g (i + 1) j (g (i + 1) j x) = g (i + 1) j x ∧
              v i (g (i + 1) j x) = 0)))) →
          (∑ i ∈ Finset.range (n + 1), r i) ≤ N ∧
          (∃ (F : ℕ → Submodule R (H (n + 1)))
            (L : ∀ i, Submodule R (V i × H (n + 1))),
            F 0 = ⊥ ∧ F (n + 1) = ⊤ ∧
            ∀ i : ℕ, (i ≤ n →
              F i ≤ F (i + 1) ∧
              (∀ b x, (x ∈ F i → act (n + 1) b x ∈ F i)) ∧
              (∀ y, (y ∈ F (i + 1) ↔ ∃ x, (x,y) ∈ L i)) ∧
              (∀ y, (y ∈ F i ↔ ((0 : V i),y) ∈ L i)) ∧
              (∀ b x y, ((x,y) ∈ L i → (rho i b x, act (n + 1) b y) ∈ L i)))) ∧
          (∀ j : ℤ, ((10 : ℤ) * n < |j| → deg j = 0)) ∧
          (∀ w : List B, (w.length = n + 1 → (∀ b ∈ w, b ∈ J) → out w.prod = 0))) := by
  intro R B A M _ _ _ _ _ _ n _ N d alt atom J C h H _ _ r V act out mat u v inc pr g deg rho
    hz hpr hinc _ hdeg hf
  have hc : (∑ i ∈ Finset.range (n+1), r i) ≤ N := Punc.count n h
  have he := fun i hi => (hf i hi).1
  have ha := fun i hi => (hf i hi).2.1
  have hv := fun i hi => (hf i hi).2.2.1
  have hinj : Function.Injective inc := Function.LeftInverse.injective hpr
  refine ⟨hc,Punc.filtration n u v act rho hz he ha hv,?_,?_⟩
  · intro j hj
    ext x
    apply hinj
    rw [LinearMap.zero_apply,hdeg,map_zero]
    exact Punc.idem n u v (fun i => g i j) hz he
      (fun i hi => (hf i hi).2.2.2.1 j) (fun i hi => (hf i hi).2.2.2.2 j hj)
      (n+1) le_rfl (inc x)
  · have hmat (i : ℕ) (hi : i ≤ n) (b : B) (hb : b ∈ J) : mat i b = 0 := by
      have hle : r i ≤ N := le_trans
        (Finset.single_le_sum (f:=r) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))) hc
      have hd : r i * r i < d := by
        unfold d
        rw [sq]
        exact Nat.lt_succ_of_le (Nat.mul_le_mul hle hle)
      obtain ⟨w,hw,rfl⟩ := hb
      rw [map_list_sum]
      apply List.sum_eq_zero
      intro a ha'
      obtain ⟨c,hc',rfl⟩ := List.mem_map.mp ha'
      obtain ⟨l,r',z,X,Y,rfl⟩ := hw c hc'
      unfold alt
      rw [map_mul,map_mul,Punc.alt_zero hd, mul_zero,zero_mul]
    have hk (i : ℕ) (hi : i ≤ n) (b : B) (hb : b ∈ J) (x : H (i+1)) :
        v i (act (i+1) b x) = 0 := by
      rw [hv i hi]
      funext j
      simp only [rho,hmat i hi b hb,Matrix.zero_apply,zero_smul,Finset.sum_const_zero]
      rfl
    intro w hw hm
    ext x
    apply hinj
    rw [LinearMap.zero_apply,hinc,map_zero]
    exact Punc.products n u v act J hz he ha hk w (n+1) le_rfl hw hm (inc x)
