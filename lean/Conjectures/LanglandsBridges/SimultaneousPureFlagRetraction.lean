import Mathlib



private lemma spNilFromIdem {R : Type} [CommRing R] [IsArtinianRing R] (x : R)
    (h : ∀ b : R, IsIdempotentElem (b*x) → b*x = 0) : IsNilpotent x := by
  obtain ⟨d, hd⟩ := IsArtinian.range_smul_pow_stabilizes R x
  have hx : x ^ d ∈ LinearMap.range (x ^ d • LinearMap.id : R →ₗ[R] R) :=
    ⟨1, by simp⟩
  rw [hd (d+d+1) (by omega)] at hx
  obtain ⟨b, hb⟩ := hx
  change x ^ (d+d+1) * b = x ^ d at hb
  let e := (x ^ d * b) * x
  have he : e * x ^ d = x ^ d := by
    rw [pow_succ, pow_add] at hb
    exact (show e * x ^ d = x ^ d * x ^ d * x * b by unfold e; ring).trans hb
  have hid : IsIdempotentElem e := by
    change e * (x ^ d * b * x) = e
    rw [← mul_assoc, ← mul_assoc, he]
  have hz : e = 0 := h _ hid
  exact ⟨d, by rw [hz, zero_mul] at he; exact he.symm⟩

lemma spUnit {K : Type} [Field K] [CharZero K] {n : ℕ}
    (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) (M : Matrix (Fin n) (Fin n) K)
    (h : M ∈ A) (z : K) (hz : z ≠ 0)
    (ht : ∀ a : ↥A, Matrix.trace (a.val * (M - z • (1 : Matrix (Fin n) (Fin n) K))) = 0) :
    IsUnit M := by
  let N := M - z • (1 : Matrix (Fin n) (Fin n) K)
  let B := Algebra.adjoin K ({N} : Set (Matrix (Fin n) (Fin n) K))
  have hBA : B ≤ A := by
    apply Algebra.adjoin_le
    exact Set.singleton_subset_iff.mpr (A.sub_mem h (A.smul_mem A.one_mem z))
  let x : B := ⟨N, Algebra.subset_adjoin (Set.mem_singleton N)⟩
  letI : IsArtinianRing B := isArtinian_of_tower K inferInstance
  have hn : IsNilpotent x := by
    apply spNilFromIdem
    intro b hb
    let E := (b * x).val
    have he : IsIdempotentElem E := congrArg Subtype.val hb
    have he' : IsIdempotentElem E.toLin' := by
      change E.toLin' * E.toLin' = E.toLin'
      rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, he.eq]
    have htr : E.trace = 0 := ht ⟨b.val,hBA b.property⟩
    have he0 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero he'
      (by rw [Matrix.trace_toLin'_eq,htr])
    apply Subtype.ext
    exact Matrix.toLin'.injective (he0.trans (map_zero _).symm)
  have hn' : IsNilpotent N := hn.map B.val
  have hu : IsUnit (z • (1 : Matrix (Fin n) (Fin n) K)) := by
    rw [Algebra.smul_def, mul_one]
    exact (isUnit_iff_ne_zero.mpr hz).map _
  have hc : Commute N (z • (1 : Matrix (Fin n) (Fin n) K)) := by
    rw [Algebra.smul_def,mul_one]
    exact (Algebra.commutes z N).symm
  simpa only [N, sub_add_cancel] using hn'.isUnit_add_right_of_commute hu hc


open CategoryTheory
set_option maxHeartbeats 400000 in
theorem Conjectures.LanglandsBridges.SimultaneousPureFlagRetraction : (by
  classical
  exact
    ∀ (K : Type) [Field K] [CharZero K]
      (X Y : Type) [CategoryTheory.Category.{0} X] [CategoryTheory.Category.{0} Y]
      (P : CategoryTheory.Functor X Y) (m : ℕ),
      let I := Fin m
      let H : X → X → Type := fun a b => Quiver.Hom a b
      let J : Y → Y → Type := fun a b => Quiver.Hom a b
      let c : {a b d : X} → H a b → H b d → H a d :=
        fun {a b d} f g => CategoryTheory.CategoryStruct.comp f g
      let e : {a b d : Y} → J a b → J b d → J a d :=
        fun {a b d} f g => CategoryTheory.CategoryStruct.comp f g
      let ix := fun a : X => CategoryTheory.CategoryStruct.id a
      let iy := fun b : Y => CategoryTheory.CategoryStruct.id b
      let iso := fun {a b : Y} (f : J a b) =>
        ∃ g : J b a, e f g = iy a ∧ e g f = iy b
      ∀ (A B C W : X) (r : H A B) (u : H C A)
        (supp : Finset I → Set X),
        1 ≤ m → B ∈ supp Finset.univ → C ∈ supp Finset.univ →
        W ∈ supp Finset.univ →
        (∃ j : J (P.obj W) (P.obj A), iso j) →
        (∀ Z Z', Z ∈ supp Finset.univ → Z' ∈ supp Finset.univ →
          Function.Bijective (fun f : H Z Z' => P.map f)) →
        (∀ Z, (Z ∈ supp Finset.univ →
          (∀ f : H A Z, ∃ g : H B Z, c r g = f) ∧
          (∀ f : H Z A, ∃ g : H Z C, c g u = f))) →
        (∀ S T : Finset I, ∀ Z Z', (Z ∈ supp S → Z' ∈ supp T →
          ∀ f : H Z Z', ∃ D ∈ supp (S ∪ T), ∃ (p : H Z D) (q : H D Z'), c p q = f)) →
        ∀ (L : Type) (n : L → ℕ)
          (test : ∀ l, H A A → Matrix (Fin (n l)) (Fin (n l)) K)
          (alg : ∀ l, Subalgebra K (Matrix (Fin (n l)) (Fin (n l)) K))
          (f : I → H A A),
          (∀ g : H A A, ((∀ l, IsUnit (test l g)) → iso (P.map g))) →
          (∀ i : I, ∃ Z ∈ supp {i}, ∃ (a : H A Z) (b : H Z A), f i = c a b) →
          (∀ i l, test l (f i) ∈ alg l ∧ ∃ z : K, z ≠ 0 ∧
            ∀ a : ↥(alg l), Matrix.trace
              (a.val * (test l (f i) - z • (1 : Matrix (Fin (n l)) (Fin (n l)) K))) = 0) →
          ∃ (d : H B C) (p : H A W) (j : H W A) (v : J (P.obj B) (P.obj A)),
            iso (e (P.map r) (e (P.map d) (P.map u))) ∧
            e (P.map r) v = iy (P.obj A) ∧
            c j p = ix W ∧ P.map (c p j) = iy (P.obj A)) := by
  classical
  intro K _ _ X Y _ _ P m I H J c e ix iy iso A B C W r u supp hm hB hC hW hw
    hf hru hfac L n test alg f htest hsingle htrace
  have hi (i : I) : iso (P.map (f i)) := by
    apply htest
    intro l
    obtain ⟨ha,z,hz,ht⟩ := htrace i l
    exact spUnit (alg l) _ ha z hz ht
  have hcomp {Z : Y} (a b : Z ⟶ Z) (ha : iso a) (hb : iso b) : iso (a ≫ b) := by
    obtain ⟨a',ha₁,ha₂⟩ := ha
    obtain ⟨b',hb₁,hb₂⟩ := hb
    dsimp only [e,iy] at ha₁ ha₂ hb₁ hb₂
    refine ⟨b' ≫ a', ?_, ?_⟩
    · change (a ≫ b) ≫ b' ≫ a' = 𝟙 Z
      rw [Category.assoc, ← Category.assoc b, hb₁, Category.id_comp, ha₁]
    · change (b' ≫ a') ≫ a ≫ b = 𝟙 Z
      rw [Category.assoc, ← Category.assoc a', ha₂, Category.id_comp, hb₂]
  have hs (S : Finset I) (hne : S.Nonempty) :
      ∃ Z ∈ supp S, ∃ (a : A ⟶ Z) (b : Z ⟶ A), iso (P.map (a ≫ b)) := by
    induction S using Finset.induction_on with
    | empty => simp at hne
    | @insert i S _ ih =>
      obtain ⟨Z,hZ,a,b,hab⟩ := hsingle i
      have hab' : iso (P.map (a ≫ b)) := by
        dsimp only [c] at hab
        rw [← hab]
        exact hi i
      by_cases h : S.Nonempty
      · obtain ⟨Z',hZ',a',b',ha'⟩ := ih h
        obtain ⟨D,hD,p,q,hpq⟩ := hfac {i} S Z Z' hZ hZ' (b ≫ a')
        rw [Finset.singleton_union] at hD
        refine ⟨D,hD,a ≫ p,q ≫ b',?_⟩
        have he : (a ≫ p) ≫ q ≫ b' = (a ≫ b) ≫ a' ≫ b' := by
          dsimp only [c] at hpq
          rw [Category.assoc, ← Category.assoc p, hpq]
          simp only [Category.assoc]
        rw [he, P.map_comp (a ≫ b)]
        exact hcomp _ _ hab' ha'
      · rw [Finset.not_nonempty_iff_eq_empty.mp h]
        exact ⟨Z,hZ,a,b,hab'⟩
  obtain ⟨D,hD,a,b,hD'⟩ := hs Finset.univ ⟨⟨0,hm⟩,Finset.mem_univ _⟩
  obtain ⟨a',ha⟩ := (hru D hD).1 a
  obtain ⟨b',hb⟩ := (hru D hD).2 b
  let d : B ⟶ C := a' ≫ b'
  have hd : iso (P.map r ≫ P.map d ≫ P.map u) := by
    dsimp only [c] at ha hb
    rw [← ha, ← hb] at hD'
    simpa only [d, P.map_comp, Category.assoc] using hD'
  obtain ⟨t,ht,ht'⟩ := hd
  dsimp only [e,iy] at ht ht'
  let v := (P.map d ≫ P.map u) ≫ t
  have hv : P.map r ≫ v = 𝟙 (P.obj A) := by
    simpa only [v,Category.assoc] using ht
  let k := t ≫ P.map r ≫ P.map d
  have hk : k ≫ P.map u = 𝟙 (P.obj A) := by
    simpa only [k,Category.assoc] using ht'
  obtain ⟨z,z',hz,hz'⟩ := hw
  dsimp only [e,iy] at hz hz'
  obtain ⟨pw,hp⟩ := (hf B W hB hW).2 (v ≫ z')
  obtain ⟨jw,hj⟩ := (hf W C hW hC).2 (z ≫ k)
  have hp' : P.map (r ≫ pw) = z' := by
    change P.map pw = _ at hp
    rw [P.map_comp,hp,← Category.assoc,hv,Category.id_comp]
  have hj' : P.map (jw ≫ u) = z := by
    change P.map jw = _ at hj
    rw [P.map_comp,hj,Category.assoc,hk,Category.comp_id]
  refine ⟨d,r ≫ pw,jw ≫ u,v,⟨t,ht,ht'⟩,hv,?_,?_⟩
  · apply (hf W W hW hW).1
    change P.map ((jw ≫ u) ≫ (r ≫ pw)) = P.map (𝟙 W)
    rw [P.map_comp,hj',hp',hz,P.map_id]
  · change P.map ((r ≫ pw) ≫ (jw ≫ u)) = 𝟙 _
    rw [P.map_comp,hp',hj',hz']

