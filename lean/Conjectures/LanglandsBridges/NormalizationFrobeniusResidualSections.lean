import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Reduced
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Choose
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

private theorem nr_dim {k T : Type} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime]
    [CharP k p] [CommRing T] [Algebra k T] {m : ℕ}
    (K : Submodule k (Fin m → k)) (R : Submodule k T) (e : ↥K ≃ ↥R)
    (he : ∀ v w : ↥K, e (v + w) = e v + e w)
    (hs : ∀ (a : k) (v : ↥K), e (a • v) = a ^ p • e v) :
    Module.finrank k ↥R = Module.finrank k ↥K := by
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
  exact L.finrank_eq.symm.trans b.finrank_eq

private theorem nr_diff {k T : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [CommRing T] [Algebra k T] [IsReduced T] {m : ℕ} (d : T →ₗ[k] (Fin m → k))
    (N V B : Submodule k T) (hV : ∀ x : T, (x ∈ V ↔ x ∈ N ∧ d x = 0))
    (hB : ∀ y : T, (y ∈ B ↔ ∃ x ∈ V, x ^ p = y)) (x y : T)
    (hx : x ∈ N) (hy : y ∈ N) : x ^ p - y ^ p ∈ B ↔ d x = d y := by
  rcases subsingleton_or_nontrivial T with hT | hT
  · rw [Subsingleton.elim x y, sub_self]
    exact iff_of_true B.zero_mem rfl
  letI : CharP T p :=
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
    [CommRing T] [Algebra k T] {m : ℕ} (d : T →ₗ[k] (Fin m → k))
    (N B R : Submodule k T) (K : Submodule k (Fin m → k))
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
    · letI : CharP T p := CharP.of_ringHom_of_ne_zero (algebraMap k T) p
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
set_option maxHeartbeats 800000 in

theorem Conjectures.LanglandsBridges.NormalizationFrobeniusResidualSections : (by
  classical
  exact
    ∀ (k T : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
      [CommRing T] [Algebra k T] [IsReduced T] (m : ℕ),
      let Q := Fin m → k
      let pow := fun v : Q => fun i => v i ^ p
      ∀ (F : Q →ₗ[k] Q) (d D : T →ₗ[k] Q)
        (N V W C R B : Submodule k T) (K : Submodule k Q),
        (∀ v : Q, ∃ x ∈ N, d x = v) →
        (∀ x : T, (x ∈ V ↔ x ∈ N ∧ d x = 0)) →
        (∀ x ∈ N, D (x ^ p) = F (pow (d x))) →
        (∀ x ∈ N, (x ^ p ∈ W ↔ D (x ^ p) = 0)) →
        (∀ y : T, (y ∈ B ↔ ∃ x ∈ V, x ^ p = y)) →
        (∀ y : T, (y ∈ C ↔ y ∈ W ∧ ∃ x ∈ N, x ^ p = y)) →
        Disjoint R B → R ⊔ B = C →
        (∀ v : Q, (v ∈ K ↔ F (pow v) = 0)) →
        Module.finrank k ↥R = Module.finrank k ↥K ∧
        (∃ e : ↥K ≃ ↥R,
          (∀ v w : ↥K, e (v + w) = e v + e w) ∧
          (∀ (a : k) (v : ↥K), e (a • v) = a ^ p • e v) ∧
          (∀ (v : ↥K) (x : T), x ∈ N → d x = v.val → x ^ p - (e v).val ∈ B)) ∧
        (K = ⊥ ↔ R = ⊥)) := by
  classical
  intro k T _ _ p _ _ _ _ _ m Q pow F d D N V W C R B K hd hV hD hW hB hC hdis hsum hK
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
  refine ⟨nr_dim p K R e ha hs, ⟨e, ha, hs, hf⟩, ?_⟩
  constructor
  · intro h
    apply (R.eq_bot_iff).mpr
    intro y hy
    have he : e.symm ⟨y,hy⟩ = e.symm 0 :=
      Subtype.ext (((K.eq_bot_iff).mp h _ (e.symm ⟨y,hy⟩).property).trans
        ((K.eq_bot_iff).mp h _ (e.symm 0).property).symm)
    exact congrArg Subtype.val (e.symm.injective he)
  · intro h
    apply (K.eq_bot_iff).mpr
    intro y hy
    have he : e ⟨y,hy⟩ = e 0 :=
      Subtype.ext (((R.eq_bot_iff).mp h _ (e ⟨y,hy⟩).property).trans
        ((R.eq_bot_iff).mp h _ (e 0).property).symm)
    exact congrArg Subtype.val (e.injective he)
