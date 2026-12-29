import Mathlib

namespace TriFlag
open Finset
open scoped Classical

variable {K : Type} [Field K] {n : ℕ}

def Rigid (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) : Prop :=
  ∀ (a : G → G), ((∀ g, a g = g) ∨ ∃ u : G, ∀ g, a g = g*u*g⁻¹) →
    ∀ (E : Type) [AddCommGroup E] [Module K E] (S : Finset K)
      (L : K → Matrix (Fin n) (Fin n) K →ₗ[K] E),
      (∀ g, ∃ t ∈ S, L t (a g).val.val = 0) →
      ∃ t ∈ S, ∀ g, L t (a g).val.val = 0

def HasLine (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) : Prop :=
  ∀ (U : Type) [AddCommGroup U] [Module K U] [FiniteDimensional K U] [Nontrivial U]
    (ρ : G →* Module.End K U)
    (L : Matrix (Fin n) (Fin n) K →ₗ[K] Module.End K U),
    (∀ g : G, L g.val.val = ρ g) →
    ∃ v : U, v ≠ 0 ∧ ∀ g, ∃ c : K, ρ g v = c • v

end TriFlag

namespace TriFlag
open Finset
open scoped Classical
variable {K : Type} [Field K] {n : ℕ}

theorem chooseCoordinate {E : Type} [AddCommGroup E] [Module K E]
    {v : E} (hv : v ≠ 0) : ∃ ℓ : E →ₗ[K] K, ℓ v ≠ 0 := by
  let b := Module.Free.chooseBasis K E
  by_contra! h
  apply hv
  apply b.repr.injective
  rw [map_zero]
  ext i
  exact h (b.coord i)

theorem matrixSplit (A : Matrix (Fin n) (Fin n) K) :
    A = ∑ i, ∑ j, A i j • Matrix.single i j (1 : K) := by
  ext r c
  rw [Matrix.sum_apply, Fintype.sum_eq_single r]
  · rw [Matrix.sum_apply, Fintype.sum_eq_single c]
    · simp
    · intro j hj
      simp [hj]
  · intro i hi
    rw [Matrix.sum_apply]
    apply sum_eq_zero
    intro j _
    simp [hi]

theorem polyCoordinate
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) K))
    (ℓ : Matrix (Fin n) (Fin n) K →ₗ[K] K) :
    ∃ P : MvPolynomial (Fin n × Fin n) K,
      ∀ ev : MvPolynomial (Fin n × Fin n) K →+* K, (∀ x, ev (MvPolynomial.C x) = x) →
        ev P = ℓ (ev.mapMatrix M) := by
  refine ⟨∑ i, ∑ j, M i j * MvPolynomial.C (ℓ (Matrix.single i j 1)), ?_⟩
  intro ev hc
  rw [matrixSplit (ev.mapMatrix M)]
  simp only [map_sum, map_mul, hc, RingHom.mapMatrix_apply, Matrix.map_apply, map_smul,
    smul_eq_mul]

theorem polyAction (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (a : G → G) (ha : (∀ g, a g = g) ∨ ∃ u : G, ∀ g, a g = g*u*g⁻¹) :
    let ev := fun (g : G) => MvPolynomial.eval (fun ij : Fin n × Fin n => g.val.val ij.1 ij.2)
    ∃ M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) K),
      ∀ g : G, ∃ d : K, d ≠ 0 ∧ (ev g).mapMatrix M = d • (a g).val.val := by
  intro ev
  let X : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) K) :=
    Matrix.of fun i j => MvPolynomial.X (i,j)
  have hX (g : G) : (ev g).mapMatrix X = g.val.val := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, X, Matrix.of_apply, ev,
      MvPolynomial.eval_X]
  rcases ha with hid | ⟨u, hu⟩
  · refine ⟨X, fun g => ⟨1, one_ne_zero, ?_⟩⟩
    rw [one_smul, hid, hX]
  let U := u.val.val.map (MvPolynomial.C (σ := Fin n × Fin n))
  have hU (g : G) : (ev g).mapMatrix U = u.val.val := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, U, ev, MvPolynomial.eval_C]
  refine ⟨X * U * X.adjugate, ?_⟩
  intro g
  have hunit : IsUnit g.val.val := g.val.isUnit
  have hdet := ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  refine ⟨g.val.val.det, hdet, ?_⟩
  have hinv : (g⁻¹).val.val * g.val.val = 1 := g.val.inv_val
  have hadj : g.val.val.adjugate = g.val.val.det • (g⁻¹).val.val := by
    calc
      _ = (g⁻¹).val.val * (g.val.val * g.val.val.adjugate) := by rw [← mul_assoc, hinv, one_mul]
      _ = _ := by rw [Matrix.mul_adjugate, Matrix.mul_smul, mul_one]
  rw [map_mul, map_mul, RingHom.map_adjugate, hX, hU, hadj, Matrix.mul_smul, hu]
  rfl

theorem rigid {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (hpoly :
      let ev := fun (g : G) => MvPolynomial.eval (fun ij : Fin n × Fin n => g.val.val ij.1 ij.2)
      ∀ P Q : MvPolynomial (Fin n × Fin n) K, (∀ g, ev g (P*Q) = 0) →
        (∀ g, ev g P = 0) ∨ (∀ g, ev g Q = 0)) : Rigid G := by
  intro a ha E _ _ S L hcover
  let ev := fun (g : G) => MvPolynomial.eval (fun ij : Fin n × Fin n => g.val.val ij.1 ij.2)
  obtain ⟨M, hM⟩ := polyAction G a ha
  have witness (t : K) : ∃ P : MvPolynomial (Fin n × Fin n) K,
      (∀ g : G, L t (a g).val.val = 0 → ev g P = 0) ∧
      ((∀ g : G, ev g P = 0) → ∀ g : G, L t (a g).val.val = 0) := by
    by_cases h : ∀ g : G, L t (a g).val.val = 0
    · exact ⟨0, fun g _ => map_zero _, fun _ => h⟩
    obtain ⟨g₀, h₀⟩ := not_forall.mp h
    obtain ⟨ℓ, hℓ⟩ := chooseCoordinate (K := K) h₀
    obtain ⟨P, heval⟩ := polyCoordinate M (ℓ.comp (L t))
    have htest (g : G) : ev g P = 0 ↔ ℓ (L t (a g).val.val) = 0 := by
      obtain ⟨d, hd, hdm⟩ := hM g
      change (ev g).mapMatrix M = _ at hdm
      rw [heval (ev g) (fun x => MvPolynomial.eval_C x), hdm, map_smul,
        LinearMap.comp_apply, smul_eq_mul, mul_eq_zero, or_iff_right hd]
    refine ⟨P, ?_, ?_⟩
    · intro g hg
      exact (htest g).mpr (by rw [hg, map_zero])
    · intro hz
      exact (hℓ ((htest g₀).mp (hz g₀))).elim
  choose P hP hQ using witness
  have prodVanishing (T : Finset K) (h : ∀ g, ev g (∏ t ∈ T, P t) = 0) :
      ∃ t ∈ T, ∀ g, L t (a g).val.val = 0 := by
    induction T using Finset.induction_on with
    | empty =>
      have hz := h (1 : G)
      rw [prod_empty, map_one] at hz
      exact (one_ne_zero hz).elim
    | @insert t T ht ih =>
      simp only [prod_insert ht] at h
      rcases hpoly _ _ h with h | h
      · exact ⟨t, mem_insert_self _ _, hQ t h⟩
      · obtain ⟨u, hu, hu'⟩ := ih h
        exact ⟨u, mem_insert_of_mem hu, hu'⟩
  apply prodVanishing S
  intro g
  obtain ⟨t, ht, hg⟩ := hcover g
  rw [map_prod]
  exact prod_eq_zero ht (hP t g hg)

end TriFlag

namespace TriFlag
open scoped Classical
open Module
variable {K : Type} [Field K] {n : ℕ} {U : Type} [AddCommGroup U] [Module K U]
  {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} {ρ : G →* Module.End K U}
  {L : Matrix (Fin n) (Fin n) K →ₗ[K] Module.End K U}


def Preserved (ρ : G →* Module.End K U) (A : Set G) (T : Submodule K U) : Prop :=
  ∀ a ∈ A, ∀ x ∈ T, ρ a x ∈ T

variable [FiniteDimensional K U]

theorem chooseMin (ρ : G →* Module.End K U) (A : Set G) (S : Submodule K U)
    (hs : S ≠ ⊥) (ho : Preserved ρ A S) :
    ∃ T ≤ S, T ≠ ⊥ ∧ Preserved ρ A T ∧
      ∀ W ≤ T, W ≠ ⊥ → Preserved ρ A W → W = T := by
  have h : ∃ m : ℕ, ∃ T ≤ S, T ≠ ⊥ ∧ Preserved ρ A T ∧ finrank K T = m :=
    ⟨_,S,le_rfl,hs,ho,rfl⟩
  obtain ⟨T,hTS,hT,hP,hM⟩ := Nat.find_spec h
  refine ⟨T,hTS,hT,hP,?_⟩
  intro W hW hn hp
  exact Submodule.eq_of_le_of_finrank_le hW (hM.le.trans
    (Nat.find_min' h ⟨W,hW.trans hTS,hn,hp,rfl⟩))

theorem inSpace [IsAlgClosed K] {S : Submodule K U} (hs : S ≠ ⊥)
    (A : Module.End K U) (hh : ∀ x ∈ S, A x ∈ S) :
    ∃ (μ : K) (x : U), x ∈ S ∧ x ≠ 0 ∧ A x = μ • x := by
  let _ : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hs
  obtain ⟨μ,hμ⟩ := Module.End.exists_eigenvalue (A.restrict hh)
  obtain ⟨v,hv,h0⟩ := hμ.exists_hasEigenvector
  refine ⟨μ,v,v.2,fun he => h0 (Subtype.ext he),?_⟩
  exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hv)

omit [FiniteDimensional K U] in
theorem nz (ρ : G →* Module.End K U) {v : U} (hv : v ≠ 0) (g : G) : ρ g v ≠ 0 := by
  intro hh
  have h := congrArg (ρ g⁻¹) hh
  change (ρ g⁻¹ * ρ g) v = ρ g⁻¹ 0 at h
  rw [← map_mul,inv_mul_cancel,map_one,one_apply_eq_self,map_zero] at h
  exact hv h

theorem uniqueValue (hr : Rigid G) (hL : ∀ g : G, L g.val.val = ρ g)
    (a : G → G) (ha : (∀ g, a g = g) ∨ ∃ u : G, ∀ g, a g = g*u*g⁻¹)
    (A : Module.End K U) {v : U} (hv : v ≠ 0)
    (hall : ∀ g, ∃ c : K, A (ρ (a g) v) = c • ρ (a g) v) :
    ∃ c : K, ∀ g, A (ρ (a g) v) = c • ρ (a g) v := by
  let f := fun c : K => (A - c • (1 : Module.End K U)).comp (L.flip v)
  let S := A.finite_hasEigenvalue.toFinset
  have eqn (g : G) (c : K) :
      f c g.val.val = 0 ↔ A (ρ g v) = c • ρ g v := by
    change (A - c • (1 : Module.End K U)) (L g.val.val v) = 0 ↔ _
    rw [hL,LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,sub_eq_zero]
  have hh (g) : ∃ t ∈ S, f t (a g).val.val = 0 := by
    obtain ⟨c,hc⟩ := hall g
    refine ⟨c,?_,(eqn _ _).mpr hc⟩
    unfold S
    rw [Set.Finite.mem_toFinset]
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hc,nz ρ hv _⟩
  obtain ⟨c,_,hc⟩ := hr a ha U S f hh
  exact ⟨c,fun g => (eqn _ _).mp (hc g)⟩


open scoped commutatorElement
variable {T : Submodule K U} {D : Subgroup G}

theorem sameSpace (hr : Rigid G) (hL : ∀ g : G, L g.val.val = ρ g)
    (hT : Preserved ρ Set.univ T) [D.Normal]
    (hD : ∀ z ∈ ⁅D,D⁆, ∀ v ∈ T, ∃ c : K, ρ z v = c • v)
    {a : G} (ha : a ∈ D) {v : U} (hv : v ∈ T)
    {μ : K} (he : ρ a v = μ • v) (g : G) :
    ρ a (ρ (g*a*g⁻¹) v) = μ • ρ (g*a*g⁻¹) v := by
  by_cases h0 : v = 0
  · simp [h0]
  let r := fun l : G => l*a*l⁻¹
  have hall (l : G) : ∃ c : K, ρ a (ρ (r l) v) = c • ρ (r l) v := by
    have hd : r l ∈ D := Subgroup.Normal.conj_mem a ha l
    obtain ⟨c,hc⟩ := hD _ (Subgroup.commutator_mem_commutator ha hd) (ρ (r l * a) v)
      (hT _ (Set.mem_univ _) _ hv)
    have heq : ⁅a,r l⁆ * (r l * a) = a * r l := by rw [commutatorElement_def]; group
    refine ⟨c*μ,?_⟩
    change (ρ ⁅a,r l⁆ * ρ (r l * a)) v = _ at hc
    rw [← map_mul,heq,map_mul ρ a (r l),map_mul ρ (r l) a] at hc
    change ρ a (ρ (r l) v) = c • ρ (r l) (ρ a v) at hc
    rw [he,map_smul,smul_smul] at hc
    exact hc
  obtain ⟨c,hc⟩ := uniqueValue hr hL r (Or.inr ⟨a,fun _ => rfl⟩) (ρ a) h0 hall
  have hi := hc 1
  rw [show r 1 = a by simp [r]] at hi
  have hu : ρ a (ρ a v) = μ • ρ a v := by
    conv_lhs => rw [he,map_smul]
  have hμ : μ = c := smul_left_injective K (nz ρ h0 a) (hu.symm.trans hi)
  rw [hμ]
  exact hc g

theorem conjugatesLine [IsAlgClosed K] (hr : Rigid G) (hL : ∀ g : G, L g.val.val = ρ g)
    (hT : Preserved ρ Set.univ T) (ht : T ≠ ⊥) [D.Normal]
    (hD : ∀ z ∈ ⁅D,D⁆, ∀ v ∈ T, ∃ c : K, ρ z v = c • v)
    {a : G} (ha : a ∈ D) :
    ∃ v ∈ T, v ≠ 0 ∧ ∀ g : G, ∃ c : K, ρ (g*a*g⁻¹) v = c • v := by
  let S := Set.range fun g : G => g*a*g⁻¹
  obtain ⟨M,hMT,hM,hm,hmin⟩ := chooseMin ρ S T ht (fun b _ => hT b (Set.mem_univ _))
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM
  refine ⟨v,hMT hv,hv0,?_⟩
  intro g
  let b := g*a*g⁻¹
  have hbm : b ∈ S := ⟨g,rfl⟩
  have hbd : b ∈ D := Subgroup.Normal.conj_mem a ha g
  obtain ⟨μ,w,hw,hn,he⟩ := inSpace hM (ρ b) (hm b hbm)
  let Y := M ⊓ (ρ b).eigenspace μ
  have hy : Y ≠ ⊥ := by
    have hw' : w ∈ Y := ⟨hw,Module.End.mem_eigenspace_iff.mpr he⟩
    exact fun h => hn (Submodule.mem_bot K |>.mp (h ▸ hw'))
  have hyeq : Y = M := by
    apply hmin Y inf_le_left hy
    rintro z ⟨l,rfl⟩ u ⟨hu,hue⟩
    refine ⟨hm _ ⟨l,rfl⟩ _ hu,Module.End.mem_eigenspace_iff.mpr ?_⟩
    have hco : l*a*l⁻¹ = (l*g⁻¹)*b*(l*g⁻¹)⁻¹ := by unfold b; group
    dsimp only
    rw [hco]
    exact sameSpace hr hL hT hD hbd (hMT hu) (Module.End.mem_eigenspace_iff.mp hue) _
  have hvY : v ∈ Y := hyeq.symm ▸ hv
  exact ⟨μ,Module.End.mem_eigenspace_iff.mp hvY.2⟩


theorem descent [IsAlgClosed K] (hr : Rigid G) (hL : ∀ g : G, L g.val.val = ρ g)
    (ht : T ≠ ⊥) (hT : Preserved ρ Set.univ T)
    (hmin : ∀ W ≤ T, W ≠ ⊥ → Preserved ρ Set.univ W → W = T) [D.Normal]
    (hD : ∀ z ∈ ⁅D,D⁆, ∀ v ∈ T, ∃ c : K, ρ z v = c • v) :
    ∀ a ∈ D, ∀ v ∈ T, ∃ c : K, ρ a v = c • v := by
  intro a ha v hv
  obtain ⟨w,hw,hw0,he⟩ := conjugatesLine hr hL hT ht hD ha
  have hall (g : G) : ∃ c : K, ρ a (ρ g w) = c • ρ g w := by
    obtain ⟨c,hc⟩ := he g⁻¹
    refine ⟨c,?_⟩
    have h := congrArg (ρ g) hc
    change (ρ g * ρ (g⁻¹*a*(g⁻¹)⁻¹)) w = _ at h
    rw [← map_mul,show g*(g⁻¹*a*(g⁻¹)⁻¹)=a*g by group,map_mul,map_smul] at h
    exact h
  obtain ⟨c,hc⟩ := uniqueValue hr hL id (Or.inl (fun _ => rfl)) (ρ a) hw0 hall
  let H := Submodule.span K (Set.range fun g : G => ρ g w)
  have hH : H ≤ T := Submodule.span_le.mpr (by
    rintro _ ⟨g,rfl⟩
    exact hT _ (Set.mem_univ _) w hw)
  have hH0 : H ≠ ⊥ := by
    have hwH : w ∈ H := Submodule.subset_span ⟨1,by simp⟩
    intro hh
    rw [hh,Submodule.mem_bot] at hwH
    exact hw0 hwH
  have hpres : Preserved ρ Set.univ H := by
    intro g _ x hx
    have heq : H ≤ H.comap (ρ g) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact Submodule.subset_span ⟨g*j,by dsimp only;rw [map_mul];rfl⟩
    exact heq hx
  have hle : H ≤ (ρ a).eigenspace c := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact Module.End.mem_eigenspace_iff.mpr (hc g)
  rw [hmin H hH hH0 hpres] at hle
  exact ⟨c,Module.End.mem_eigenspace_iff.mp (hle hv)⟩

theorem line [IsAlgClosed K] (hr : Rigid G) (hs : Group.IsSolvable G) : HasLine G := by
  intro U _ _ _ _ ρ L hL
  obtain ⟨T,_,ht,hT,hmin⟩ := chooseMin ρ Set.univ ⊤ top_ne_bot (by intro _ _ _ _;trivial)
  obtain ⟨v,hv,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ht
  let Q := fun i : ℕ => ∀ a ∈ Subgroup.derivedSeries G i, ∀ v ∈ T, ∃ c : K, ρ a v = c • v
  have step (i) (hi : Q (i+1)) : Q i := by
    let _ := Subgroup.derivedSeries_normal G i
    exact descent hr hL ht hT hmin hi
  have desc (i) : Q i → Q 0 := by
    induction i with
    | zero => exact id
    | succ i ih => exact fun h => ih (step i h)
  obtain ⟨i,hi⟩ := hs.solvable
  have hbot : Q i := by
    intro a ha w _
    rw [hi,Subgroup.mem_bot] at ha
    exact ⟨1,by simp [ha]⟩
  exact ⟨v,h0,fun g => desc i hbot g (by simp) v hv⟩

end TriFlag

namespace TriFlag
open Module
open scoped Classical

variable {K : Type} [Field K] {n : ℕ}

noncomputable def stdRep (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    G →* Module.End K (Fin n → K) where
  toFun g := Matrix.toLin' g.val.val
  map_one' := Matrix.toLin'_one
  map_mul' g h := Matrix.toLin'_mul g.val.val h.val.val

theorem lineAbove (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (hl : HasLine G) (S : Submodule K (Fin n → K)) (hne : S ≠ ⊤)
    (hst : ∀ g : G, S ≤ S.comap (stdRep G g)) :
    ∃ w : Fin n → K, w ∉ S ∧ ∀ g : G, ∃ c : K, stdRep G g w - c • w ∈ S := by
  let _ : Nontrivial ((Fin n → K) ⧸ S) := Submodule.Quotient.nontrivial_iff.mpr hne
  let ρ : G →* Module.End K ((Fin n → K) ⧸ S) := {
    toFun := fun g => S.mapQ S (stdRep G g) (hst g)
    map_one' := by
      apply LinearMap.ext
      intro y
      obtain ⟨w, rfl⟩ := S.mkQ_surjective y
      change S.mkQ (stdRep G 1 w) = S.mkQ w
      rw [map_one]
      rfl
    map_mul' := by
      intro g h
      apply LinearMap.ext
      intro y
      obtain ⟨w, rfl⟩ := S.mkQ_surjective y
      change S.mkQ (stdRep G (g*h) w) = S.mkQ (stdRep G g (stdRep G h w))
      rw [map_mul]
      rfl }
  obtain ⟨σ, hσ⟩ := S.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr S.mkQ_surjective)
  let L : Matrix (Fin n) (Fin n) K →ₗ[K] Module.End K ((Fin n → K) ⧸ S) := {
    toFun := fun M => S.mkQ.comp ((Matrix.toLin' M).comp σ)
    map_add' := by
      intro M N
      apply LinearMap.ext
      intro y
      change S.mkQ (Matrix.toLin' (M+N) (σ y)) =
        S.mkQ (Matrix.toLin' M (σ y)) + S.mkQ (Matrix.toLin' N (σ y))
      rw [map_add, LinearMap.add_apply, map_add]
    map_smul' := by
      intro c M
      apply LinearMap.ext
      intro y
      change S.mkQ (Matrix.toLin' (c • M) (σ y)) = c • S.mkQ (Matrix.toLin' M (σ y))
      rw [map_smul, LinearMap.smul_apply, map_smul] }
  have he (g : G) : L g.val.val = ρ g := by
    apply LinearMap.ext
    intro y
    have h : S.mkQ (σ y) = y := LinearMap.congr_fun hσ y
    exact (congrArg (ρ g) h)
  obtain ⟨v, hv, heig⟩ := hl _ ρ L he
  obtain ⟨w, hw⟩ := S.mkQ_surjective v
  refine ⟨w, fun h => hv ?_, ?_⟩
  · rw [← hw]
    exact (Submodule.Quotient.mk_eq_zero S).mpr h
  intro g
  obtain ⟨c, hc⟩ := heig g
  refine ⟨c, ?_⟩
  rw [← S.ker_mkQ, LinearMap.mem_ker, map_sub, map_smul]
  change ρ g (S.mkQ w) - c • S.mkQ w = 0
  rw [hw, hc, sub_self]

noncomputable def tier (b : Fin n → Fin n → K) (k : ℕ) : Submodule K (Fin n → K) :=
  Submodule.span K {v | ∃ i : Fin n, i.val < k ∧ b i = v}

theorem tierStep (b : Fin n → Fin n → K) {k : ℕ} (hk : k < n) (w : Fin n → K) :
    let b' := fun i : Fin n => if i.val = k then w else b i
    (∀ l ≤ k, tier b' l = tier b l) ∧
      tier b' (k+1) = tier b k ⊔ Submodule.span K {w} := by
  intro b'
  constructor
  · intro l hl
    unfold tier
    apply congrArg (Submodule.span K)
    ext v
    simp only [Set.mem_ofPred_eq]
    exact exists_congr (fun i => and_congr_right fun hi => by
      rw [show b' i = b i from ite_eq_right (by omega)])
  · unfold tier
    rw [sup_comm, ← Submodule.span_insert]
    apply congrArg (Submodule.span K)
    ext v
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases h : i.val = k
      · exact Or.inl (ite_eq_left h)
      · exact Or.inr ⟨i, by omega, (ite_eq_right h).symm⟩
    · rintro (rfl|⟨i, hi, rfl⟩)
      · exact ⟨⟨k, hk⟩, Nat.lt_succ_self _, ite_eq_left rfl⟩
      · exact ⟨i, by omega, ite_eq_right (by omega)⟩

theorem stableTiers (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (hl : HasLine G) (k : ℕ) (hk : k ≤ n) :
    ∃ b : Fin n → Fin n → K, finrank K (tier b k) = k ∧
      ∀ l ≤ k, ∀ g : G, tier b l ≤ (tier b l).comap (stdRep G g) := by
  induction k with
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · have he : {v : Fin n → K | ∃ i : Fin n, i.val < 0 ∧ (0 : Fin n → Fin n → K) i = v} = ∅ := by
        ext v
        simp
      unfold tier
      rw [he, Submodule.span_empty]
      simp
    · intro l hl'
      have h0 : l = 0 := by omega
      simp [tier, h0]
  | succ k ih =>
    obtain ⟨b, hr, hb⟩ := ih (by omega)
    have hn : tier b k ≠ ⊤ := by
      intro htop
      rw [htop, finrank_top, finrank_pi, Fintype.card_fin] at hr
      omega
    obtain ⟨w, hw, hline⟩ := lineAbove G hl _ hn (hb k le_rfl)
    let b' := fun i : Fin n => if i.val = k then w else b i
    obtain ⟨hlo, hhi⟩ := tierStep b hk w
    refine ⟨b', ?_, ?_⟩
    · rw [show tier b' (k+1) = _ from hhi, Submodule.finrank_sup_span_singleton hw, hr]
    intro l hle g
    rcases Nat.eq_or_lt_of_le hle with h|h
    · subst l
      rw [show tier b' (k+1) = _ from hhi]
      apply sup_le
      · intro v hv
        exact (le_sup_left : tier b k ≤ tier b k ⊔ Submodule.span K {w}) (hb k le_rfl g hv)
      · apply Submodule.span_le.mpr
        intro v hv
        have hv' : v = w := hv
        subst v
        obtain ⟨c, hc⟩ := hline g
        let U := tier b k ⊔ Submodule.span K {w}
        have h1 : stdRep G g w - c • w ∈ U := (le_sup_left : tier b k ≤ U) hc
        have h2 : w ∈ U := (le_sup_right : Submodule.span K {w} ≤ U)
          (Submodule.subset_span (Set.mem_singleton w))
        change stdRep G g w ∈ U
        simpa only [sub_neg_eq_add, sub_add_cancel] using U.sub_mem h1 (U.neg_mem (U.smul_mem c h2))
    · have he : tier b' l = tier b l := hlo l (by omega)
      rw [he]
      exact hb l (by omega) g

theorem characterFromLine (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (hl : HasLine G) (hn : 0 < n) : ∃ v : Fin n → K, v ≠ 0 ∧ ∃ χ : G →* Kˣ,
      ∀ g : G, g.val.val.mulVec v = (χ g : K) • v := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨v, hv, hc⟩ := hl _ (stdRep G) Matrix.toLin'.toLinearMap (fun _ => rfl)
  choose c he using hc
  let χ : G →* K := {
    toFun := c
    map_one' := by
      apply smul_left_injective K hv
      change c 1 • v = (1 : K) • v
      rw [← he, map_one, one_smul]
      rfl
    map_mul' := by
      intro g h
      apply smul_left_injective K hv
      change c (g*h) • v = (c g * c h) • v
      rw [← he, map_mul, mul_apply_eq_comp, he, map_smul, he, mul_comm, mul_smul] }
  exact ⟨v, hv, χ.toHomUnits, he⟩

theorem finish {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) (hl : HasLine G) :
    (∃ b : Matrix.GeneralLinearGroup (Fin n) K, ∀ g : G,
      (b⁻¹ * g.val * b).val.BlockTriangular id) ∧
    (0 < n → ∃ v : Fin n → K, v ≠ 0 ∧ ∃ χ : G →* Kˣ,
      ∀ g : G, g.val.val.mulVec v = (χ g : K) • v) := by
  refine ⟨?_, characterFromLine G hl⟩
  obtain ⟨b, hr, hs⟩ := stableTiers G hl n le_rfl
  let B : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => b j i
  have htop : tier b n = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [hr, finrank_pi, Fintype.card_fin])
  have hu : IsUnit B := by
    apply Matrix.mulVec_surjective_iff_isUnit.mp
    change Function.Surjective B.mulVecLin
    rw [← LinearMap.range_eq_top, Matrix.range_mulVecLin]
    apply top_unique
    rw [← htop]
    apply Submodule.span_mono
    rintro v ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩
  let U : Matrix.GeneralLinearGroup (Fin n) K := hu.unit
  refine ⟨U, ?_⟩
  intro g i j hji
  let row := (LinearMap.proj i).comp (U⁻¹).val.mulVecLin
  have hz : tier b i.val ≤ LinearMap.ker row := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, hl, rfl⟩
    change ((U⁻¹).val * U.val) i l = 0
    rw [show (U⁻¹).val * U.val = 1 from U.inv_val]
    exact Matrix.one_apply_ne (show i ≠ l by omega)
  have hj : b j ∈ tier b i.val := Submodule.subset_span ⟨j, hji, rfl⟩
  have he : row (stdRep G g (b j)) = 0 :=
    LinearMap.mem_ker.mp (hz (hs _ i.isLt.le g hj))
  change ((U⁻¹).val * g.val.val * U.val) i j = 0
  rw [Matrix.mul_assoc]
  exact he

end TriFlag


theorem Conjectures.Liuxiv.BorelFixedPointFlag : (∀ (K : Type) [Field K] [IsAlgClosed K] (n : ℕ)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)), Group.IsSolvable G →
  let ev := fun (g : G) => MvPolynomial.eval (fun ij : Fin n × Fin n => g.val.val ij.1 ij.2)
  (∀ P Q : MvPolynomial (Fin n × Fin n) K, (∀ g, ev g (P*Q) = 0) →
    (∀ g, ev g P = 0) ∨ (∀ g, ev g Q = 0)) →
  (∃ b : Matrix.GeneralLinearGroup (Fin n) K, ∀ g : G,
    (b⁻¹ * g.val * b).val.BlockTriangular id) ∧
  (0 < n → ∃ v : Fin n → K, v ≠ 0 ∧ ∃ χ : G →* Kˣ,
    ∀ g : G, g.val.val.mulVec v = (χ g : K) • v)) := by
  intro K _ _ n G hs ev hp
  exact TriFlag.finish G (TriFlag.line (TriFlag.rigid G hp) hs)

