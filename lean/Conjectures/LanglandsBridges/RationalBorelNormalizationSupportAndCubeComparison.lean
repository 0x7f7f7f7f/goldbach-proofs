import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Int.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Choose

private theorem nr_dim {k T : Type} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime]
    [CharP k p] [CommRing T] [Algebra k T] {Z : Type} [AddCommGroup Z] [Module k Z] [FiniteDimensional k Z]
    (K : Submodule k Z) (R : Submodule k T) (e : ↥K ≃ ↥R)
    (he : ∀ v w : ↥K, e (v + w) = e v + e w)
    (hs : ∀ (a : k) (v : ↥K), e (a • v) = a ^ p • e v) :
    Module.finrank k ↥R = Module.finrank k ↥K ∧ FiniteDimensional k ↥R := by
  classical
  let I := Fin (Module.finrank k ↥K)
  let b : (I → k) ≃ₗ[k] ↥K := (Module.finBasis k ↥K).equivFun.symm
  let σ := (frobeniusEquiv k p).symm
  let t : (I → k) ≃ (I → k) := Equiv.arrowCongr (Equiv.refl I) σ.toEquiv
  have htadd (x y : I → k) : t (x + y) = t x + t y := by
    funext i
    exact map_add σ (x i) (y i)
  have htsmul (a : k) (x : I → k) : t (a • x) = σ a • t x := by
    funext i
    exact map_mul σ a (x i)
  have hpow (a : k) : (σ a) ^ p = a := frobeniusEquiv_symm_pow_p k p a
  let L : (I → k) ≃ₗ[k] ↥R :=
    { t.trans (b.toEquiv.trans e) with
      map_add' := by
        intro x y
        change e (b (t (x + y))) = e (b (t x)) + e (b (t y))
        rw [htadd, map_add, he]
      map_smul' := by
        intro a x
        change e (b (t (a • x))) = a • e (b (t x))
        rw [htsmul, map_smul, hs, hpow] }
  exact ⟨L.finrank_eq.symm.trans b.finrank_eq, Module.Finite.of_surjective L.toLinearMap L.surjective⟩

private theorem nr_diff {k T : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [CommRing T] [Algebra k T] [IsReduced T] {Z : Type} [AddCommGroup Z] [Module k Z] (d : T →ₗ[k] Z)
    (N V B : Submodule k T) (hV : ∀ x : T, (x ∈ V ↔ x ∈ N ∧ d x = 0))
    (hB : ∀ y : T, (y ∈ B ↔ ∃ x ∈ V, x ^ p = y)) (x y : T)
    (hx : x ∈ N) (hy : y ∈ N) : x ^ p - y ^ p ∈ B ↔ d x = d y := by
  rcases subsingleton_or_nontrivial T with hT | hT
  · rw [Subsingleton.elim x y, sub_self]
    exact iff_of_true B.zero_mem rfl
  let : CharP T p :=
    CharP.of_ringHom_of_ne_zero (algebraMap k T) p (Fact.out : p.Prime).ne_zero
  rw [← sub_pow_char (p := p) x y, hB, ← sub_eq_zero, ← map_sub]
  constructor
  · rintro ⟨z, hz, he⟩
    have he' : z = x - y := frobenius_inj T p he
    rw [← he']
    exact ((hV z).mp hz).2
  · intro hd
    exact ⟨x - y, (hV _).mpr ⟨N.sub_mem hx hy, hd⟩, rfl⟩

private theorem nr_equiv {k T : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [CommRing T] [Algebra k T] {Z : Type} [AddCommGroup Z] [Module k Z] (d : T →ₗ[k] Z)
    (N B R : Submodule k T) (K : Submodule k Z)
    (hd : ∀ v, ∃ x ∈ N, d x = v) (e : ↥K ≃ ↥R)
    (he : ∀ (v : ↥K) (x : T), x ∈ N → d x = v.val → x ^ p - (e v).val ∈ B)
    (hdis : Disjoint R B) :
    (∀ v w : ↥K, e (v + w) = e v + e w) ∧
    (∀ (a : k) (v : ↥K), e (a • v) = a ^ p • e v) := by
  have huniq (u v : ↥R) (t : T) (hu : t - u.val ∈ B) (hv : t - v.val ∈ B) : u = v := by
    have hs := B.sub_mem hv hu
    rw [sub_sub_sub_cancel_left] at hs
    exact Subtype.ext (sub_eq_zero.mp (Submodule.disjoint_def.mp hdis _
      (R.sub_mem u.property v.property) hs))
  have hadd (x y : T) : (x + y) ^ p = x ^ p + y ^ p := by
    rcases subsingleton_or_nontrivial T with h | h
    · exact h.elim _ _
    · let : CharP T p := CharP.of_ringHom_of_ne_zero (algebraMap k T) p
        (Fact.out : p.Prime).ne_zero
      exact add_pow_char x y p
  constructor
  · intro v w
    obtain ⟨x, hx, dx⟩ := hd v.val
    obtain ⟨y, hy, dy⟩ := hd w.val
    refine huniq _ _ ((x + y) ^ p) (he (v + w) _ (N.add_mem hx hy) ?_) ?_
    · exact (map_add d x y).trans (congrArg₂ (· + ·) dx dy)
    change (x + y) ^ p - ((e v).val + (e w).val) ∈ B
    rw [hadd, ← sub_add_sub_comm]
    exact B.add_mem (he v x hx dx) (he w y hy dy)
  · intro a v
    obtain ⟨x, hx, dx⟩ := hd v.val
    refine huniq _ _ ((a • x) ^ p) (he (a • v) _ (N.smul_mem a hx) ?_) ?_
    · exact (map_smul d a x).trans (congrArg (a • ·) dx)
    change (a • x) ^ p - a ^ p • (e v).val ∈ B
    rw [smul_pow, ← smul_sub]
    exact B.smul_mem _ (he v x hx dx)

private theorem rb_transfer {k T Z : Type} [Field k] [IsAlgClosed k] (p : ℕ)
    [Fact p.Prime] [CharP k p] [CommRing T] [Algebra k T] [IsReduced T]
    [AddCommGroup Z] [Module k Z] [FiniteDimensional k Z] (F : Z → Z)
    (d D : T →ₗ[k] Z) (N V W C R B : Submodule k T) (K : Submodule k Z)
    (hd : ∀ v : Z, ∃ x ∈ N, d x = v)
    (hV : ∀ x : T, (x ∈ V ↔ x ∈ N ∧ d x = 0))
    (hD : ∀ x ∈ N, D (x ^ p) = F (d x))
    (hW : ∀ x ∈ N, (x ^ p ∈ W ↔ D (x ^ p) = 0))
    (hB : ∀ y : T, (y ∈ B ↔ ∃ x ∈ V, x ^ p = y))
    (hC : ∀ y : T, (y ∈ C ↔ y ∈ W ∧ ∃ x ∈ N, x ^ p = y))
    (hdis : Disjoint R B) (hsum : R ⊔ B = C)
    (hK : ∀ v : Z, (v ∈ K ↔ F v = 0)) :
    Module.finrank k ↥R = Module.finrank k ↥K ∧ FiniteDimensional k ↥R := by
  classical
  have diff := nr_diff p d N V B hV hB
  have ex : ∀ v : ↥K, ∃ r : ↥R, ∀ x ∈ N, d x = v.val → x ^ p - r.val ∈ B := by
    intro v
    obtain ⟨y, hy, dy⟩ := hd v.val
    have hyc : y ^ p ∈ R ⊔ B := by
      rw [hsum, hC]
      refine ⟨(hW y hy).mpr ?_, y, hy, rfl⟩
      rw [hD y hy, dy]
      exact (hK _).mp v.property
    obtain ⟨r, hr, b, hb, heq⟩ := Submodule.mem_sup.mp hyc
    refine ⟨⟨r,hr⟩, ?_⟩
    intro x hx dx
    have hxy := (diff x y hx hy).mpr (dx.trans dy.symm)
    change x ^ p - r ∈ B
    have hbr : y ^ p - r ∈ B := by rw [← heq, add_sub_cancel_left]; exact hb
    rw [← sub_add_sub_cancel (x ^ p) (y ^ p) r]
    exact B.add_mem hxy hbr
  choose f hf using ex
  have inj : Function.Injective f := by
    intro v w hvw
    obtain ⟨x, hx, dx⟩ := hd v.val
    obtain ⟨y, hy, dy⟩ := hd w.val
    have h₁ := hf v x hx dx
    rw [hvw] at h₁
    have h₂ := B.sub_mem h₁ (hf w y hy dy)
    rw [sub_sub_sub_cancel_right] at h₂
    exact Subtype.ext (dx.symm.trans (((diff x y hx hy).mp h₂).trans dy))
  have sur : Function.Surjective f := by
    intro r
    have hrc : r.val ∈ C := hsum ▸ (Submodule.mem_sup_left (T := B) r.property)
    obtain ⟨hw,x,hx,hxr⟩ := (hC _).mp hrc
    have hk : d x ∈ K := by
      rw [hK, ← hD x hx, ← hW x hx, hxr]
      exact hw
    let v : ↥K := ⟨d x,hk⟩
    have hb := hf v x hx rfl
    rw [hxr] at hb
    exact ⟨v, Subtype.ext (sub_eq_zero.mp ((Submodule.disjoint_def.mp hdis) _
      (R.sub_mem r.property (f v).property) hb)).symm⟩
  let e : ↥K ≃ ↥R := Equiv.ofBijective f ⟨inj,sur⟩
  obtain ⟨ha,hs⟩ := nr_equiv p d N B R K hd e hf hdis
  exact nr_dim p K R e ha hs

private theorem rb_defect {E : Type} [Field E] (a b : ℤ → ℕ)
    (f : ∀ i, (Fin (a i) → E) →ₗ[E] (Fin (b i) → E))
    (h : ∀ i, Module.finrank E ↥(LinearMap.ker (f (i + 1))) +
      Module.finrank E ((Fin (b i) → E) ⧸ LinearMap.range (f i)) = 0) :
    ∀ i, Function.Bijective (f i) := by
  intro i
  constructor
  · have hprev := h (i - 1)
    rw [sub_add_cancel] at hprev
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    exact le_antisymm ((Nat.le_add_right _ _).trans hprev.le) (Nat.zero_le _)
  · have hq : Module.finrank E ((Fin (b i) → E) ⧸ LinearMap.range (f i)) = 0 :=
      le_antisymm ((Nat.le_add_left _ _).trans (h i).le) (Nat.zero_le _)
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    have ht := (LinearMap.range (f i)).finrank_quotient_add_finrank
    rw [hq, zero_add] at ht
    exact ht

private theorem rb_zero {A : Type} [Zero A] (D : A → ℤ → ℕ) (L T : ℤ → ℤ → ℕ)
    (hl : ∀ q i, L q i = T q i + T q (i - 1))
    (hz : ∀ q i, L q i = if i = 0 then D 0 q else 0)
    (hs : ∀ x i, D x i ≠ 0 → x = 0) :
    (∀ x i, D x i = 0) ∧ (∀ q i, L q i = 0) := by
  have hzero (q : ℤ) : D 0 q = 0 := by
    have hp := hl q 1
    have hn := hl q (-1)
    have ho := hl q 0
    rw [hz, ite_eq_right (by omega), show (1 : ℤ) - 1 = 0 by omega] at hp
    rw [hz, ite_eq_right (by omega)] at hn
    rw [hz, ite_eq_left rfl, show (0 : ℤ) - 1 = -1 by omega] at ho
    omega
  constructor
  · intro x i
    exact Classical.byContradiction fun h => h (by rw [hs x i h, hzero])
  · intro q i
    simp [hz, hzero]

private theorem rb_compl {k A : Type} [Field k] [AddCommGroup A] [Module k A]
    (R B V M : Submodule k A) (hd : Disjoint R B) (hs : R ⊔ B = V)
    (hb : B ≤ M) (hm : M ≤ V) :
    Disjoint (R ⊓ M) B ∧ (R ⊓ M) ⊔ B = M := by
  refine ⟨hd.mono_left inf_le_left, ?_⟩
  rw [sup_comm (R ⊓ M) B, ← sup_inf_assoc_of_le R hb, sup_comm B R, hs,
    inf_eq_right.mpr hm]
set_option maxHeartbeats 1200000 in

theorem Conjectures.LanglandsBridges.RationalBorelNormalizationSupportAndCubeComparison : (by
  classical
  exact
    ∀ (k A Z E : Type) [Field k] [IsAlgClosed k] [CommRing A]
      [IsReduced A] [Algebra k A] [AddCommGroup Z] [Module k Z]
      [FiniteDimensional k Z] [Field E] [CharZero E]
      (p h : ℕ) [Fact p.Prime] [CharP k p] [CharP A p] (extra : Bool),
      ((p = 2 ∧ h = 3 ∧ extra = false) ∨ (p = 3 ∧ h = 4)) →
      ∀ (V W B M : ℕ → Submodule k A) (δ : ℕ → A →ₗ[k] Z)
        (F : Z → Z) (N : Submodule k Z)
        (R S : Submodule k A),
        (∀ z, (z ∈ N ↔ F z = 0)) →
        (∀ j : ℕ, (2 ≤ j →
          FiniteDimensional k ↥(W j) ∧
          (∀ z, ∃ x ∈ W j, δ j x = z) ∧
          (∀ x : A, (x ∈ V j ↔ x ∈ W j ∧ δ j x = 0)) ∧
          (∀ x : A, (x ^ p ∈ W (p * j) ↔ x ∈ W j)) ∧
          (∀ x : A, (x ∈ W j → δ (p * j) (x ^ p) = F (δ j x))) ∧
          (∀ x : A, (x ∈ B j ↔ ∃ y ∈ V j, y ^ p = x)) ∧
          (∀ x : A, (x ∈ M j ↔ x ∈ V (p * j) ∧ ∃ y ∈ W j, y ^ p = x)))) →
        Disjoint R (B h) → R ⊔ B h = V (p * h) →
        (if extra then Disjoint S (B 10) ∧ S ⊔ B 10 = M 10 else S = ⊥) →
        let κ := Module.finrank k ↥N
        let P := R ⊓ M h
        let X := A × A
        ∀ (D : X → ℤ → ℕ) (L T : ℤ → ℤ → ℕ)
          (I a b : ℤ → ℕ) (s : ℤ)
          (f : ∀ i, (Fin (a i) → E) →ₗ[E] (Fin (b i) → E)),
          let defect := fun i : ℤ =>
            Module.finrank E ↥(LinearMap.ker (f (i + 1))) +
            Module.finrank E ((Fin (b i) → E) ⧸ LinearMap.range (f i))
          (∀ x i, (D x i ≠ 0 → x.1 ∈ R ∧ x.2 ∈ S ∧ ∃ y : A, y ^ p = x.1)) →
          (∀ q i, L q i = T q i + T q (i - 1)) →
          ((∀ x i, (D x i ≠ 0 → x = 0)) →
            ∀ q i, L q i = if i = 0 then D 0 q else 0) →
          ((∀ x i, D x i = 0) → ∀ i, I i = 0) →
          (∀ i, I (i + s) = defect i + defect (i - 1)) →
          Module.finrank k ↥P = κ ∧
          Module.finrank k ↥S = (if extra then κ else 0) ∧
          Module.finrank k (↥P × ↥S) = (if extra then 2 else 1) * κ ∧
          (∀ x i, (D x i ≠ 0 → x.1 ∈ P ∧ x.2 ∈ S)) ∧
          (κ = 0 → (∀ x i, D x i = 0) ∧ (∀ q i, L q i = 0) ∧
            (∀ i, Function.Bijective (f i)))) := by
  classical
  intro k A Z E _ _ _ _ _ _ _ _ _ _ p h _ _ _ extra hp V W B M δ F N R S hN hw hd hr hs
    κ P X D L T I a b s f defect hD hL hz hI hdef
  have hp2 := (Fact.out : p.Prime).two_le
  have hh : 2 ≤ h := by rcases hp with ⟨_,e,_⟩ | ⟨_,e⟩ <;> omega
  have hpj (j : ℕ) (hj : 2 ≤ j) : 2 ≤ p*j :=
    hj.trans (Nat.le_mul_of_pos_left _ (by omega))
  have step (j : ℕ) (hj : 2 ≤ j) (U : Submodule k A) (hdis : Disjoint U (B j))
      (heq : U ⊔ B j = M j) : Module.finrank k ↥U = κ ∧ FiniteDimensional k ↥U := by
    obtain ⟨_,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hw j hj
    have h₇ := (hw (p*j) (hpj j hj)).2.2.1
    apply rb_transfer p F (δ j) (δ (p*j)) (W j) (V j) (V (p*j)) (M j) U (B j) N
      h₁ h₂ h₄ _ h₅ h₆ hdis heq hN
    intro x hx
    rw [h₇, and_iff_right ((h₃ x).mpr hx)]
  have rv : R ≤ V (p*h) := hr ▸ (le_sup_left : R ≤ R ⊔ B h)
  obtain ⟨_,_,hv,hwph,_,hb,hm⟩ := hw h hh
  have hvp := (hw (p*h) (hpj h hh)).2.2.1
  have hbm : B h ≤ M h := by
    intro x hx
    obtain ⟨y,hy,hyx⟩ := (hb x).mp hx
    have hxv : x ∈ V (p*h) := by rw [← hr]; exact Submodule.mem_sup_right hx
    exact (hm x).mpr ⟨hxv, y, ((hv y).mp hy).1, hyx⟩
  have hmv : M h ≤ V (p*h) := fun x hx => ((hm x).mp hx).1
  obtain ⟨hdp,hep⟩ := rb_compl R (B h) (V (p*h)) (M h) hd hr hbm hmv
  obtain ⟨hP, hfinP⟩ := step h hh P hdp hep
  have hS' : Module.finrank k ↥S = (if extra then κ else 0) ∧ FiniteDimensional k ↥S := by
    cases extra
    · simp only [Bool.false_eq_true, ite_false] at hs
      subst S
      exact ⟨by simp, by infer_instance⟩
    · simp only [ite_true] at hs
      exact step 10 (by decide) S hs.1 hs.2
  obtain ⟨hS,hfinS⟩ := hS'
  have supp (x : X) (i : ℤ) (hx : D x i ≠ 0) : x.1 ∈ P ∧ x.2 ∈ S := by
    obtain ⟨xr,xs,y,hy⟩ := hD x i hx
    have hyw : y ∈ W h := (hwph y).mp (by rw [hy]; exact ((hvp _).mp (rv xr)).1)
    exact ⟨⟨xr,(hm _).mpr ⟨rv xr,y,hyw,hy⟩⟩,xs⟩
  refine ⟨hP,hS,?_,supp,?_⟩
  · rw [Module.finrank_prod, hP, hS]
    cases extra <;> simp [two_mul]
  intro hk
  have hbP := Submodule.finrank_eq_zero.mp (hP.trans hk)
  have hbS : S = ⊥ := Submodule.finrank_eq_zero.mp (by rw [hS, hk]; simp)
  have hsu : ∀ x i, D x i ≠ 0 → x = 0 := by
    intro x i hx
    obtain ⟨hx₁,hx₂⟩ := supp x i hx
    exact Prod.ext ((P.eq_bot_iff).mp hbP _ hx₁) ((S.eq_bot_iff).mp hbS _ hx₂)
  obtain ⟨hd0,hl0⟩ := rb_zero D L T hL (hz hsu) hsu
  refine ⟨hd0,hl0,rb_defect a b f ?_⟩
  intro i
  have hi := hI hd0 (i+s)
  rw [hdef] at hi
  exact (Nat.add_eq_zero.mp hi).1
