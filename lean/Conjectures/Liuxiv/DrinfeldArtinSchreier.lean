import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Tactic.Ring

private lemma charP_of_zmod_algebra (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [Nontrivial R]
    [Algebra (ZMod p) R] : CharP R p := by
  refine ⟨fun n => ?_⟩
  have h1 : (n : R) = algebraMap (ZMod p) R (n : ZMod p) := by simp
  rw [h1, map_eq_zero_iff _ (RingHom.injective _), CharP.cast_eq_zero_iff (ZMod p) p n]

private lemma eq_algebraMap_of_pow_sub_eq_zero (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]
    [IsDomain R] [Algebra (ZMod p) R] (a : R) (ha : a ^ p - a = 0) :
    ∃ c : ZMod p, algebraMap (ZMod p) R c = a := by
  classical
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  let Q : Polynomial R := Polynomial.X ^ p - Polynomial.X
  have hdegX : (Polynomial.X : Polynomial R).natDegree < (Polynomial.X ^ p : Polynomial R).natDegree := by
    rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
    exact hp
  have hdegQ : Q.natDegree = p := by
    dsimp [Q]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdegX, Polynomial.natDegree_X_pow]
  have hQne : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdegQ
    omega
  let s : Finset R := Finset.univ.image (algebraMap (ZMod p) R)
  have hscard : s.card = p := by
    rw [Finset.card_image_of_injective _ (RingHom.injective _), Finset.card_univ, ZMod.card]
  have hle : s.val ≤ Q.roots := by
    rw [Multiset.le_iff_subset s.nodup]
    intro x hx
    rw [Finset.mem_val, Finset.mem_image] at hx
    rcases hx with ⟨c, _, rfl⟩
    rw [Polynomial.mem_roots hQne, Polynomial.IsRoot.def]
    dsimp [Q]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← map_pow, ← map_sub, ZMod.pow_card, sub_self, map_zero]
  have hcard_le : Q.roots.card ≤ s.val.card := by
    calc Q.roots.card ≤ Q.natDegree := Polynomial.card_roots' Q
      _ = p := hdegQ
      _ = s.card := hscard.symm
      _ = s.val.card := rfl
  have heq : s.val = Q.roots := Multiset.eq_of_le_of_card_le hle hcard_le
  have hmem : a ∈ Q.roots := by
    rw [Polynomial.mem_roots hQne, Polynomial.IsRoot.def]
    dsimp [Q]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    exact ha
  rw [← heq, Finset.mem_val, Finset.mem_image] at hmem
  rcases hmem with ⟨c, _, hc⟩
  exact ⟨c, hc⟩

private noncomputable def artinSchreierMap (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]
    [Nontrivial R] [Algebra (ZMod p) R] : R →ₗ[ZMod p] R :=
  letI : CharP R p := charP_of_zmod_algebra p R
  { toFun := fun r => r ^ p - r
    map_add' := fun x y => by
      rw [add_pow_char]
      ring
    map_smul' := fun c x => by
      simp only [RingHom.id_apply, smul_pow, ZMod.pow_card, smul_sub] }

private lemma exists_artinSchreier_retract (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]
    [IsDomain R] [Algebra (ZMod p) R] (ε : R →ₐ[ZMod p] ZMod p) :
    ∃ s : R →ₗ[ZMod p] R,
      (∀ r, artinSchreierMap p R (s (artinSchreierMap p R r)) = artinSchreierMap p R r) ∧
      (∀ r, s (artinSchreierMap p R r) = r - algebraMap (ZMod p) R (ε r)) := by
  let φ := artinSchreierMap p R
  let K : Submodule (ZMod p) R := LinearMap.ker ε.toLinearMap
  let ψ : K →ₗ[ZMod p] R := φ.comp K.subtype
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 : x.1 ^ p - x.1 = 0 := hx
    rcases eq_algebraMap_of_pow_sub_eq_zero p R x.1 h0 with ⟨c, hc⟩
    have hc0 : c = 0 := by
      have hkx : ε x.1 = 0 := x.2
      rw [← hc, AlgHom.commutes] at hkx
      simpa using hkx
    apply Subtype.ext
    rw [← hc, hc0, map_zero]
    rfl
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range ψ)
  let proj : R →ₗ[ZMod p] K := LinearMap.linearProjOfIsCompl W ψ hψ_inj hW
  let s : R →ₗ[ZMod p] R := K.subtype.comp proj
  have hkey : ∀ r : R, ∃ x : K, x.1 = r - algebraMap (ZMod p) R (ε r) ∧ ψ x = φ r := by
    intro r
    have hmem : r - algebraMap (ZMod p) R (ε r) ∈ K := by
      change ε (r - algebraMap (ZMod p) R (ε r)) = 0
      rw [map_sub, AlgHom.commutes]
      simp
    refine ⟨⟨r - algebraMap (ZMod p) R (ε r), hmem⟩, rfl, ?_⟩
    change φ (r - algebraMap (ZMod p) R (ε r)) = φ r
    rw [map_sub]
    have hconst : φ (algebraMap (ZMod p) R (ε r)) = 0 := by
      change (algebraMap (ZMod p) R (ε r)) ^ p - algebraMap (ZMod p) R (ε r) = 0
      rw [← map_pow, ZMod.pow_card, sub_self]
    rw [hconst, sub_zero]
  refine ⟨s, ?_, ?_⟩
  · intro r
    rcases hkey r with ⟨x, _, hψx⟩
    change φ (K.subtype (proj (φ r))) = φ r
    rw [← hψx, LinearMap.linearProjOfIsCompl_apply_left]
    rfl
  · intro r
    rcases hkey r with ⟨x, hx1, hψx⟩
    change K.subtype (proj (φ r)) = r - algebraMap (ZMod p) R (ε r)
    rw [← hψx, LinearMap.linearProjOfIsCompl_apply_left]
    exact hx1

private lemma artinSchreierPoly_monic_and_natDegree (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    [Nontrivial R] (f : R) :
    ((Polynomial.X : Polynomial R) ^ p - Polynomial.X - Polynomial.C f).Monic ∧
    ((Polynomial.X : Polynomial R) ^ p - Polynomial.X - Polynomial.C f).natDegree = p := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have h1 : ((Polynomial.X : Polynomial R) + Polynomial.C f).degree <
      ((Polynomial.X : Polynomial R) ^ p).degree := by
    calc ((Polynomial.X : Polynomial R) + Polynomial.C f).degree
        ≤ max (Polynomial.X : Polynomial R).degree (Polynomial.C f).degree := Polynomial.degree_add_le _ _
      _ ≤ max 1 0 := max_le_max (by rw [Polynomial.degree_X]) Polynomial.degree_C_le
      _ = 1 := by simp
      _ < (p : WithBot ℕ) := by exact_mod_cast hp
      _ = ((Polynomial.X : Polynomial R) ^ p).degree := by rw [Polynomial.degree_X_pow]
  have heq : (Polynomial.X : Polynomial R) ^ p - Polynomial.X - Polynomial.C f =
      (Polynomial.X : Polynomial R) ^ p - ((Polynomial.X : Polynomial R) + Polynomial.C f) := by
    ring
  rw [heq]
  refine ⟨(Polynomial.monic_X_pow p).sub_of_left h1, ?_⟩
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · exact Polynomial.natDegree_X_pow p
  · rw [Polynomial.natDegree_X_pow]
    calc ((Polynomial.X : Polynomial R) + Polynomial.C f).natDegree
        ≤ max (Polynomial.X : Polynomial R).natDegree (Polynomial.C f).natDegree :=
          Polynomial.natDegree_add_le _ _
      _ ≤ max 1 0 := max_le_max (by rw [Polynomial.natDegree_X]) (by rw [Polynomial.natDegree_C])
      _ = 1 := by simp
      _ < p := hp

theorem Conjectures.Liuxiv.DrinfeldArtinSchreier : (∀ (p : ℕ) [Fact p.Prime] (A B : Type) [CommRing A] [CommRing B]
      [IsDomain A] [IsDomain B] [Algebra (ZMod p) A] [Algebra (ZMod p) B]
      (α : A →ₐ[ZMod p] ZMod p) (β : B →ₐ[ZMod p] ZMod p),
    let T := TensorProduct (ZMod p) A B
    let i : A →ₐ[ZMod p] T := Algebra.TensorProduct.includeLeft
    let j : B →ₐ[ZMod p] T := Algebra.TensorProduct.includeRight
    ∀ (F G : T →ₐ[ZMod p] T),
    (∀ a b, F (i a * j b) = i (a^p) * j b) →
    (∀ a b, G (i a * j b) = i a * j (b^p)) →
    ∀ f g : T,
    (F f - f = g^p - g ↔
      ∃ (a : A) (b : B) (h : T),
        f = i a + j b + (h^p - h) ∧ g = i a + (F h - h)) ∧
    (F f - f = g^p - g →
      let P : Polynomial T := (Polynomial.X : Polynomial T)^p - Polynomial.X - Polynomial.C f
      let Y := AdjoinRoot P
      let z := AdjoinRoot.root P
      let ι := algebraMap T Y
      Algebra.Etale T Y ∧ Module.Free T Y ∧ Module.finrank T Y = p ∧
      ∃ σ τ : Y →+* Y,
        (∀ x, σ (ι x) = ι (F x) ∧ τ (ι x) = ι (G x)) ∧
        σ z = z + ι g ∧ τ z = z + ι (f - G g) ∧
        ∀ y, σ (τ y) = y^p ∧ τ (σ y) = y^p) ∧
    ∀ (a : A) (b : B), α a = 0 → β b = 0 →
      ((∃ h : T, i a + j b = h^p - h) ↔
        (∃ u : A, a = u^p - u) ∧ (∃ v : B, b = v^p - v))) := by
  intro p hp A B _ _ _ _ _ _ α β T i j F G hF hG f g
  let aug : T →ₐ[ZMod p] ZMod p :=
    Algebra.TensorProduct.lift α β (fun _ _ => Commute.all _ _)
  have : Nontrivial T := RingHom.domain_nontrivial aug.toRingHom
  have : CharP A p := charP_of_zmod_algebra p A
  have : CharP B p := charP_of_zmod_algebra p B
  have : CharP T p := charP_of_zmod_algebra p T
  have htmul : ∀ (a : A) (b : B), i a * j b = a ⊗ₜ[ZMod p] b := fun a b => by
    change (a ⊗ₜ[ZMod p] (1 : B)) * ((1 : A) ⊗ₜ[ZMod p] b) = a ⊗ₜ[ZMod p] b
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hFi : ∀ a : A, F (i a) = i (a ^ p) := fun a => by
    simpa using hF a 1
  have hFj : ∀ b : B, F (j b) = j b := fun b => by
    simpa using hF 1 b
  have hGi : ∀ a : A, G (i a) = i a := fun a => by
    simpa using hG a 1
  have hGj : ∀ b : B, G (j b) = j (b ^ p) := fun b => by
    simpa using hG 1 b
  have hFG : ∀ x : T, F (G x) = x ^ p := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      rw [← htmul, hG, hF, mul_pow, map_pow, map_pow]
    | add x y hx hy =>
      rw [map_add, map_add, hx, hy, add_pow_char]
  have hGF : ∀ x : T, G (F x) = x ^ p := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      rw [← htmul, hF, hG, mul_pow, map_pow, map_pow]
    | add x y hx hy =>
      rw [map_add, map_add, hx, hy, add_pow_char]
  let πA : T →ₐ[ZMod p] A :=
    Algebra.TensorProduct.lift (AlgHom.id (ZMod p) A) ((Algebra.ofId (ZMod p) A).comp β)
      (fun _ _ => Commute.all _ _)
  let πB : T →ₐ[ZMod p] B :=
    Algebra.TensorProduct.lift ((Algebra.ofId (ZMod p) B).comp α) (AlgHom.id (ZMod p) B)
      (fun _ _ => Commute.all _ _)
  have hπAi : ∀ a : A, πA (i a) = a := fun a => by
    dsimp [πA, i]
    rw [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.lift_tmul]
    simp
  have hπAj : ∀ b : B, πA (j b) = algebraMap (ZMod p) A (β b) := fun b => by
    dsimp [πA, j]
    rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul]
    simp
  have hπBi : ∀ a : A, πB (i a) = algebraMap (ZMod p) B (α a) := fun a => by
    dsimp [πB, i]
    rw [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.lift_tmul]
    simp
  have hπBj : ∀ b : B, πB (j b) = b := fun b => by
    dsimp [πB, j]
    rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul]
    simp
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hfg
      obtain ⟨sA, hsA1, hsA2⟩ := exists_artinSchreier_retract p A α
      obtain ⟨sB, hsB1, hsB2⟩ := exists_artinSchreier_retract p B β
      let φA := artinSchreierMap p A
      let φB := artinSchreierMap p B
      let dF : T →ₗ[ZMod p] T := TensorProduct.map φA LinearMap.id
      let dG : T →ₗ[ZMod p] T := TensorProduct.map LinearMap.id φB
      let tA : T →ₗ[ZMod p] T := TensorProduct.map sA LinearMap.id
      let tB : T →ₗ[ZMod p] T := TensorProduct.map LinearMap.id sB
      let tAB : T →ₗ[ZMod p] T := TensorProduct.map sA sB
      have hdF_eq : ∀ x : T, dF x = F x - x := by
        intro x
        induction x using TensorProduct.inductionOn with
        | tmul a b =>
          change (a ^ p - a) ⊗ₜ[ZMod p] b = F (a ⊗ₜ[ZMod p] b) - a ⊗ₜ[ZMod p] b
          rw [TensorProduct.sub_tmul, ← htmul, ← htmul, hF]
        | add x y hx hy =>
          rw [map_add, map_add, hx, hy]
          ring
      have hdG_eq : ∀ x : T, dG x = G x - x := by
        intro x
        induction x using TensorProduct.inductionOn with
        | tmul a b =>
          change a ⊗ₜ[ZMod p] (b ^ p - b) = G (a ⊗ₜ[ZMod p] b) - a ⊗ₜ[ZMod p] b
          rw [TensorProduct.tmul_sub, ← htmul, ← htmul, hG]
        | add x y hx hy =>
          rw [map_add, map_add, hx, hy]
          ring
      have hdF_dG_comm : ∀ x : T, dF (dG x) = dG (dF x) := by
        intro x
        have h1 : dF.comp dG = TensorProduct.map φA φB := by
          dsimp [dF, dG]
          rw [← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
        have h2 : dG.comp dF = TensorProduct.map φA φB := by
          dsimp [dF, dG]
          rw [← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id]
        exact LinearMap.congr_fun (h1.trans h2.symm) x
      have htB_dG : ∀ x : T, tB (dG x) = x - i (πA x) := by
        intro x
        induction x using TensorProduct.inductionOn with
        | tmul a b =>
          change a ⊗ₜ[ZMod p] (sB (φB b)) = a ⊗ₜ[ZMod p] b - i (πA (a ⊗ₜ[ZMod p] b))
          rw [hsB2, TensorProduct.tmul_sub, ← htmul, map_mul, hπAi, hπAj, map_mul, htmul]
          congr 1
          dsimp [i]
          rw [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeLeft_apply,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one, Algebra.algebraMap_eq_smul_one,
            Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, TensorProduct.smul_tmul]
        | add x y hx hy =>
          rw [map_add, map_add, map_add, map_add, hx, hy]
          ring
      have htA_dF : ∀ x : T, tA (dF x) = x - j (πB x) := by
        intro x
        induction x using TensorProduct.inductionOn with
        | tmul a b =>
          change (sA (φA a)) ⊗ₜ[ZMod p] b = a ⊗ₜ[ZMod p] b - j (πB (a ⊗ₜ[ZMod p] b))
          rw [hsA2, TensorProduct.sub_tmul, ← htmul, map_mul, hπBi, hπBj, map_mul, htmul]
          congr 1
          dsimp [j]
          rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeRight_apply,
            Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.algebraMap_eq_smul_one,
            Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, TensorProduct.smul_tmul]
        | add x y hx hy =>
          rw [map_add, map_add, map_add, map_add, hx, hy]
          ring
      have hkey : dF (f - G g) = dG g := by
        rw [hdF_eq, hdG_eq, map_sub, hFG]
        calc F f - g ^ p - (f - G g) = (F f - f) - g ^ p + G g := by ring
          _ = (g ^ p - g) - g ^ p + G g := by rw [hfg]
          _ = G g - g := by ring
      let h : T := tAB (dG g)
      have hdh : dF (dG h) = dG g := by
        have hcomp1 : (dF.comp dG).comp tAB =
            (TensorProduct.map (φA.comp sA) LinearMap.id).comp
              (TensorProduct.map LinearMap.id (φB.comp sB)) := by
          dsimp [dF, dG, tAB]
          rw [← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp,
            ← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
        have hstep1 : TensorProduct.map LinearMap.id (φB.comp sB) (dG g) = dG g := by
          have hc : (TensorProduct.map LinearMap.id (φB.comp sB)).comp dG = dG := by
            dsimp [dG]
            rw [← TensorProduct.map_comp, LinearMap.id_comp]
            congr 1
            ext b
            exact hsB1 b
          exact LinearMap.congr_fun hc g
        have hstep2 : TensorProduct.map (φA.comp sA) LinearMap.id (dF (f - G g)) = dF (f - G g) := by
          have hc : (TensorProduct.map (φA.comp sA) LinearMap.id).comp dF = dF := by
            dsimp [dF]
            rw [← TensorProduct.map_comp, LinearMap.id_comp]
            congr 1
            ext a
            exact hsA1 a
          exact LinearMap.congr_fun hc (f - G g)
        calc dF (dG h) = ((dF.comp dG).comp tAB) (dG g) := rfl
          _ = TensorProduct.map (φA.comp sA) LinearMap.id
                (TensorProduct.map LinearMap.id (φB.comp sB) (dG g)) := by
              rw [hcomp1]; rfl
          _ = TensorProduct.map (φA.comp sA) LinearMap.id (dG g) := by rw [hstep1]
          _ = TensorProduct.map (φA.comp sA) LinearMap.id (dF (f - G g)) := by rw [← hkey]
          _ = dF (f - G g) := hstep2
          _ = dG g := hkey
      have hdG_zero : dG (g - dF h) = 0 := by
        rw [map_sub, ← hdF_dG_comm, hdh, sub_self]
      let a : A := πA (g - dF h)
      have hg_eq : g = i a + (F h - h) := by
        have hsub := htB_dG (g - dF h)
        rw [hdG_zero, map_zero] at hsub
        have h1 : g - dF h = i a := eq_of_sub_eq_zero hsub.symm
        rw [hdF_eq] at h1
        calc g = (g - (F h - h)) + (F h - h) := by ring
          _ = i a + (F h - h) := by rw [h1]
      have hrem_eq : f - G g - dG h = f - i a - (h ^ p - h) := by
        rw [hg_eq, map_add, map_sub, hGi, hGF, hdG_eq]
        ring
      have hdF_zero : dF (f - i a - (h ^ p - h)) = 0 := by
        rw [← hrem_eq, map_sub, hkey, hdh, sub_self]
      let b : B := πB (f - i a - (h ^ p - h))
      have hf_eq : f = i a + j b + (h ^ p - h) := by
        have hsub := htA_dF (f - i a - (h ^ p - h))
        rw [hdF_zero, map_zero] at hsub
        have h1 : f - i a - (h ^ p - h) = j b := eq_of_sub_eq_zero hsub.symm
        calc f = i a + (f - i a - (h ^ p - h)) + (h ^ p - h) := by ring
          _ = i a + j b + (h ^ p - h) := by rw [h1]
      exact ⟨a, b, h, hf_eq, hg_eq⟩
    · rintro ⟨a, b, h, hf, hg⟩
      rw [hf, hg]
      simp only [map_add, map_sub, map_pow, hFi, hFj]
      rw [add_pow_char, sub_pow_char]
      ring
  · intro hfg
    dsimp only
    let P : Polynomial T := (Polynomial.X : Polynomial T) ^ p - Polynomial.X - Polynomial.C f
    let Y := AdjoinRoot P
    let z := AdjoinRoot.root P
    let ι := algebraMap T Y
    have hP_monic : P.Monic := (artinSchreierPoly_monic_and_natDegree p f).1
    have hP_deg : P.natDegree = p := (artinSchreierPoly_monic_and_natDegree p f).2
    let pb : PowerBasis T Y := AdjoinRoot.powerBasis' hP_monic
    have hfree : Module.Free T Y := Module.Free.of_basis pb.basis
    have hfinrank : Module.finrank T Y = p := by
      rw [Module.finrank_eq_card_basis pb.basis, Fintype.card_fin]
      exact hP_deg
    have : Nontrivial Y := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      have h0 : Module.finrank T Y = 0 := Module.finrank_zero_of_subsingleton
      rw [hfinrank] at h0
      exact (Fact.out : p.Prime).ne_zero h0
    have : CharP Y p := by
      let : Algebra (ZMod p) Y := RingHom.toAlgebra (ι.comp (algebraMap (ZMod p) T))
      exact charP_of_zmod_algebra p Y
    have hP_deriv : Polynomial.derivative P = -1 := by
      dsimp [P]
      simp only [Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_X,
        Polynomial.derivative_C, mul_one, sub_zero]
      rw [CharP.cast_eq_zero T p, map_zero, zero_mul, zero_sub]
    have hetale : Algebra.Etale T Y := by
      let sep : StandardEtalePair T :=
        { f := P
          monic_f := hP_monic
          g := 1
          cond := by
            rw [hP_deriv]
            exact ⟨-1, 0, by simp⟩ }
      have e1 : sep.Ring ≃ₐ[T] Localization.Away (AdjoinRoot.mk P (1 : Polynomial T)) :=
        sep.equivAwayAdjoinRoot
      have hmk1 : AdjoinRoot.mk P (1 : Polynomial T) = (1 : Y) := map_one _
      have e2 : Y ≃ₐ[T] Localization.Away (AdjoinRoot.mk P (1 : Polynomial T)) :=
        (IsLocalization.atUnits Y (Submonoid.powers (AdjoinRoot.mk P (1 : Polynomial T)))
          (S := Localization.Away (AdjoinRoot.mk P (1 : Polynomial T)))
          (by
            intro x hx
            rcases hx with ⟨n, rfl⟩
            change IsUnit (AdjoinRoot.mk P (1 : Polynomial T) ^ n)
            rw [hmk1, one_pow]
            exact isUnit_one)).restrictScalars T
      exact Algebra.Etale.of_equiv (e1.trans e2.symm)
    have hz_eq : z ^ p - z = ι f := by
      have hr : Polynomial.eval₂ ι z P = 0 := AdjoinRoot.eval₂_root P
      dsimp [P] at hr
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_C] at hr
      exact sub_eq_zero.mp hr
    have hσ_root : Polynomial.eval₂ (ι.comp F.toRingHom) (z + ι g) P = 0 := by
      dsimp [P]
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_C, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      rw [add_pow_char]
      calc z ^ p + ι g ^ p - (z + ι g) - ι (F f)
          = (z ^ p - z) + ι g ^ p - ι g - ι (F f) := by ring
        _ = ι f + ι (g ^ p) - ι g - ι (F f) := by rw [hz_eq, map_pow]
        _ = ι (f + g ^ p - g - F f) := by simp only [map_add, map_sub]
        _ = ι 0 := by
            congr 1
            calc f + g ^ p - g - F f = (g ^ p - g) - (F f - f) := by ring
              _ = 0 := by rw [hfg, sub_self]
        _ = 0 := map_zero ι
    have hτ_root : Polynomial.eval₂ (ι.comp G.toRingHom) (z + ι (f - G g)) P = 0 := by
      dsimp [P]
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_C, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      rw [add_pow_char]
      calc z ^ p + ι (f - G g) ^ p - (z + ι (f - G g)) - ι (G f)
          = (z ^ p - z) + ι ((f - G g) ^ p) - ι (f - G g) - ι (G f) := by rw [map_pow]; ring
        _ = ι f + ι (f ^ p - G g ^ p) - ι (f - G g) - ι (G f) := by rw [hz_eq, sub_pow_char]
        _ = ι (f + (f ^ p - G g ^ p) - (f - G g) - G f) := by simp only [map_add, map_sub]
        _ = ι (G (F f - f - (g ^ p - g))) := by
            congr 1
            rw [map_sub, map_sub, map_sub, map_pow, hGF]
            ring
        _ = ι 0 := by rw [hfg, sub_self, map_zero]
        _ = 0 := map_zero ι
    let σ : Y →+* Y := AdjoinRoot.lift (ι.comp F.toRingHom) (z + ι g) hσ_root
    let τ : Y →+* Y := AdjoinRoot.lift (ι.comp G.toRingHom) (z + ι (f - G g)) hτ_root
    have hσι : ∀ x : T, σ (ι x) = ι (F x) := fun x => by
      exact AdjoinRoot.lift_of hσ_root
    have hτι : ∀ x : T, τ (ι x) = ι (G x) := fun x => by
      exact AdjoinRoot.lift_of hτ_root
    have hσz : σ z = z + ι g := AdjoinRoot.lift_root hσ_root
    have hτz : τ z = z + ι (f - G g) := AdjoinRoot.lift_root hτ_root
    have hστ_eq : σ.comp τ = frobenius Y p := by
      apply AdjoinRoot.ringHom_ext
      · apply RingHom.ext
        intro x
        change σ (τ (ι x)) = (ι x) ^ p
        rw [hτι, hσι, hFG, map_pow]
      · change σ (τ z) = z ^ p
        rw [hτz, map_add, hσz, hσι, map_sub, hFG]
        calc z + ι g + ι (F f - g ^ p)
            = z + ι (g + F f - g ^ p) := by simp only [map_add, map_sub]; ring
          _ = z + ι f := by
              congr 2
              calc g + F f - g ^ p = (F f - f) - (g ^ p - g) + f := by ring
                _ = f := by rw [hfg, sub_self, zero_add]
          _ = z + (z ^ p - z) := by rw [hz_eq]
          _ = z ^ p := by ring
    have hτσ_eq : τ.comp σ = frobenius Y p := by
      apply AdjoinRoot.ringHom_ext
      · apply RingHom.ext
        intro x
        change τ (σ (ι x)) = (ι x) ^ p
        rw [hσι, hτι, hGF, map_pow]
      · change τ (σ z) = z ^ p
        rw [hσz, map_add, hτz, hτι]
        calc z + ι (f - G g) + ι (G g)
            = z + ι (f - G g + G g) := by rw [map_add]; ring
          _ = z + ι f := by ring_nf
          _ = z + (z ^ p - z) := by rw [hz_eq]
          _ = z ^ p := by ring
    refine ⟨hetale, hfree, hfinrank, σ, τ, ?_, hσz, hτz, ?_⟩
    · intro x
      exact ⟨hσι x, hτι x⟩
    · intro y
      exact ⟨RingHom.congr_fun hστ_eq y, RingHom.congr_fun hτσ_eq y⟩
  · intro a b ha hb
    constructor
    · rintro ⟨h, hh⟩
      refine ⟨⟨πA h, ?_⟩, ⟨πB h, ?_⟩⟩
      · have h1 := congr_arg πA hh
        simp only [map_add, map_sub, map_pow, hπAi, hπAj, hb, map_zero, add_zero] at h1
        exact h1
      · have h1 := congr_arg πB hh
        simp only [map_add, map_sub, map_pow, hπBi, hπBj, ha, map_zero, zero_add] at h1
        exact h1
    · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
      refine ⟨i u + j v, ?_⟩
      rw [hu, hv, add_pow_char]
      simp only [map_sub, map_pow]
      ring
