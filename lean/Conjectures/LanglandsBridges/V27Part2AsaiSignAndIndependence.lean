import Mathlib
import Conjectures.LanglandsBridges.AsaiFlipLocalFactor
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.RedSS
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.SSRed
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Schur

/-!
A representation on two summands and their tensor product realizes the
tensor action as a polynomial graph. Its two projections reduce the
unipotent subgroup test to the separate factors. We use the verified
reductivity criteria of UnitaryParameterExtensionClassification and
average a projection over the two cosets. The comparison of signs
and the fixed line use Schur's lemma. The nonsplit local determinant
uses the verified AsaiFlipLocalFactor computation.
-/

namespace AsaiProof
noncomputable section

open scoped Kronecker

abbrev Mat (k : Type) (n : ℕ) := Matrix (Fin n) (Fin n) k
abbrev Big (k : Type) (n : ℕ) := Matrix (Fin n × Fin n) (Fin n × Fin n) k

variable {Γ H k : Type} [Group Γ] [Group H] [Field k] {n : ℕ}

def ten (A B : Mat k n) : Big k n := A ⊗ₖ B

def flip (A B : Mat k n) : Big k n :=
  Matrix.of fun i j => A i.1 j.2 * B i.2 j.1

def conj (t : H ≃* H) (a h : H) := a * t h * a⁻¹

def sq (t : H ≃* H) (u a : H) := a * t a * u

def form (t : H ≃* H) (r : H →* Mat k n) (a : H) (B : Mat k n) : Prop :=
  ∀ h, (r h).transpose * B * r (conj t a h) = B

def sign (t : H ≃* H) (u : H) (r : H →* Mat k n) (a : H) (B : Mat k n) (d : k) : Prop :=
  B.transpose = d • (B * r (sq t u a))

def asai {S : Subgroup Γ} (s : Γ) (t : S ≃* S) (u : S)
    (r : S →* Mat k n) (a : S) (e : k) (R : Γ →* Big k n) : Prop :=
  (∀ h : S, R h = ten (r h) (r (conj t a h))) ∧
    R ((a : Γ)*s) = e • flip 1 (r (sq t u a))

def invariant {ι : Type} [Fintype ι] (r : H → Matrix ι ι k)
    (U : Submodule k (ι → k)) : Prop :=
  ∀ h, ∀ x ∈ U, (r h).mulVec x ∈ U

def complete {ι : Type} [Fintype ι] (r : H → Matrix ι ι k) : Prop :=
  ∀ U, invariant r U → ∃ V, invariant r V ∧ IsCompl U V

def irr (r : H →* Mat k n) : Prop :=
  0 < n ∧ ∀ U, invariant r U → U = ⊥ ∨ U = ⊤

def mult (R : Γ →* Big k n) : ℕ :=
  Module.finrank k ↥(Submodule.span k {x : Fin n × Fin n → k | ∀ g, (R g).mulVec x = x})

def pm (d : k) : Prop := d = 1 ∨ d = -1

end
end AsaiProof

namespace AsaiProof
noncomputable section

namespace Complements

variable {k : Type} [Field k]

/-- An invariant complement in a larger space restricts along an injective
intertwiner. The complement is pulled back, and the original subspace maps
into the given summand. -/
private theorem restrict {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]
    (f : V →ₗ[k] W) (hf : Function.Injective f) (U : Submodule k V) (Z : Submodule k W)
    (h : IsCompl (U.map f) Z) : IsCompl U (Z.comap f) := by
  constructor
  · apply Submodule.disjoint_def.mpr
    intro x hx hx'
    apply hf
    rw [map_zero]
    exact Submodule.disjoint_def.mp h.disjoint (f x) (Submodule.mem_map.mpr ⟨x,hx,rfl⟩) hx'
  · apply codisjoint_iff.mpr
    apply Submodule.eq_top_iff'.mpr
    intro x
    have hx : f x ∈ U.map f ⊔ Z := by rw [h.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨_,hu,z,hz,he⟩ := Submodule.mem_sup.mp hx
    obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hu
    refine Submodule.mem_sup.mpr ⟨y,hy,x-y,?_,add_sub_cancel _ _⟩
    rw [Submodule.mem_comap, map_sub, ← he, add_sub_cancel_left]
    exact hz

end Complements

theorem second_complete {G k I J : Type} [Group G] [Field k] [Fintype I] [Fintype J]
    (A : G → Matrix I I k) (B : G → Matrix J J k)
    (h : complete (fun g => Matrix.fromBlocks (A g) 0 0 (B g))) :
    complete B := by
  let f : (J → k) →ₗ[k] (I ⊕ J → k) :=
    { toFun := fun x => Sum.elim 0 x
      map_add' := fun x y => by
        funext i
        cases i <;> simp
      map_smul' := fun c x => by
        funext i
        cases i <;> simp }
  have hf : Function.Injective f := by
    intro x y he
    exact funext fun j => congrFun he (.inr j)
  have he (g : G) (x : J → k) :
      (Matrix.fromBlocks (A g) 0 0 (B g)).mulVec (f x) = f ((B g).mulVec x) := by
    rw [Matrix.fromBlocks_mulVec]
    change Sum.elim ((A g).mulVec 0 + Matrix.mulVec 0 x)
      (Matrix.mulVec 0 (0 : I → k) + (B g).mulVec x) = _
    rw [Matrix.mulVec_zero, Matrix.zero_mulVec, Matrix.zero_mulVec, zero_add, zero_add]
    rfl
  intro U hU
  have hmap : invariant (fun g => Matrix.fromBlocks (A g) 0 0 (B g)) (U.map f) := by
    intro g y hy
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hy
    exact Submodule.mem_map.mpr ⟨_,hU g x hx,(he g x).symm⟩
  obtain ⟨Z,hZ,hc⟩ := h _ hmap
  refine ⟨Z.comap f, ?_, Complements.restrict f hf U Z hc⟩
  intro g x hx
  rw [Submodule.mem_comap, ← he]
  exact hZ g _ hx

variable {Γ k J : Type} [Group Γ] [Field k] [Fintype J]

namespace Complements

variable {E : Type} [AddCommGroup E] [Module k E]

private def transported (ρ : Γ →* Module.End k E) (p : Module.End k E) (a : Γ) :=
  ρ a⁻¹ * p * ρ a

private theorem transported_move (ρ : Γ →* Module.End k E) (p : Module.End k E) (a g : Γ) :
    transported ρ p a * ρ g = ρ g * transported ρ p (a * g) := by
  simp only [transported, mul_inv_rev, map_mul, ← mul_assoc]
  rw [← map_mul, mul_inv_cancel, map_one, one_mul]

private theorem transported_coset (ρ : Γ →* Module.End k E) (p : Module.End k E)
    (h a : Γ) (hh : p * ρ h = ρ h * p) :
    transported ρ p (h * a) = transported ρ p a := by
  simp only [transported, mul_inv_rev, map_mul]
  calc
    _ = ρ a⁻¹ * (ρ h⁻¹ * (p * ρ h)) * ρ a := by simp only [mul_assoc]
    _ = _ := by rw [hh, ← mul_assoc (ρ h⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul]

/-- Right multiplication permutes the two cosets. The sum of the two
transported projections therefore commutes with the entire group. -/
private theorem sum_commutes (H : Subgroup Γ) (s : Γ)
    (hs : s ∉ H) (hcover : ∀ g : Γ, g ∈ H ∨ g*s⁻¹ ∈ H)
    (ρ : Γ →* Module.End k E) (p : Module.End k E)
    (hp : ∀ h ∈ H, p * ρ h = ρ h * p) (g : Γ) :
    (transported ρ p 1 + transported ρ p s) * ρ g =
    ρ g * (transported ρ p 1 + transported ρ p s) := by
  have hin (a : Γ) (ha : a ∈ H) : transported ρ p a = transported ρ p 1 := by
    simpa only [mul_one] using transported_coset ρ p a 1 (hp _ ha)
  have hout (a : Γ) (ha : a ∉ H) : transported ρ p a = transported ρ p s := by
    have h := (hcover a).resolve_left ha
    simpa only [inv_mul_cancel_right] using transported_coset ρ p (a*s⁻¹) s (hp _ h)
  rw [add_mul, transported_move, transported_move, one_mul, ← mul_add]
  by_cases hg : g ∈ H
  · have hsg : s * g ∉ H := fun h => hs ((H.mul_mem_cancel_right hg).mp h)
    rw [hin _ hg, hout _ hsg]
  · have hsg : s * g ∈ H := by
      rcases hcover (s * g) with h | h
      · exact h
      · rw [mul_assoc] at h
        exact (hs ((H.mul_mem_cancel_right ((hcover g).resolve_left hg)).mp h)).elim
    rw [hout _ hg, hin _ hsg, add_comm]

private theorem avg_projection [CharZero k] (ρ : Γ →* Module.End k E) (p : Module.End k E)
    {U : Submodule k E} (hp : LinearMap.IsProj U p)
    (hU : ∀ g, ∀ x ∈ U, ρ g x ∈ U) (s : Γ) :
    LinearMap.IsProj U ((2 : k)⁻¹ • (transported ρ p 1 + transported ρ p s)) := by
  have hmem (a : Γ) (x : E) : transported ρ p a x ∈ U :=
    hU a⁻¹ _ (hp.map_mem (ρ a x))
  have hfix (a : Γ) (x : E) (hx : x ∈ U) : transported ρ p a x = x := by
    change ρ a⁻¹ (p (ρ a x)) = x
    rw [hp.map_id _ (hU a x hx), ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
    rfl
  constructor
  · intro x
    rw [LinearMap.smul_apply, LinearMap.add_apply]
    exact U.smul_mem _ (U.add_mem (hmem 1 x) (hmem s x))
  · intro x hx
    rw [LinearMap.smul_apply, LinearMap.add_apply, hfix _ _ hx, hfix _ _ hx,
      ← two_smul k x, inv_smul_smul₀ two_ne_zero]

end Complements

open Complements in
theorem cover_complete [CharZero k] [DecidableEq J] (H : Subgroup Γ) (s : Γ)
    (hs : s ∉ H) (hcover : ∀ g : Γ, g ∈ H ∨ g*s⁻¹ ∈ H)
    (R : Γ →* Matrix J J k) (hc : complete (fun h : H => R (h : Γ))) :
    complete R := by
  intro U hU
  obtain ⟨V,hV,hUV⟩ := hc U (fun h => hU h)
  let ρ : Γ →* Module.End k (J → k) := Matrix.toLinAlgEquiv'.toMonoidHom.comp R
  let p : Module.End k (J → k) := U.projection V hUV
  have hp : LinearMap.IsProj U p :=
    ⟨Submodule.projection_apply_mem hUV, fun _ => Submodule.projection_apply_of_mem_left hUV⟩
  have hu (g : Γ) : ∀ x ∈ U, ρ g x ∈ U := hU g
  have hcP (h : Γ) (hh : h ∈ H) : p * ρ h = ρ h * p := by
    apply LinearMap.ext
    intro x
    have hy : ρ h (p x) ∈ U := hu _ _ (hp.map_mem x)
    have hz : ρ h x - ρ h (p x) ∈ V := by
      rw [← map_sub]
      exact hV ⟨h,hh⟩ _ (Submodule.sub_projection_mem hUV x)
    have hzero : p (ρ h x - ρ h (p x)) = 0 :=
      Submodule.projection_apply_of_mem_right hUV hz
    rw [map_sub, sub_eq_zero, hp.map_id _ hy] at hzero
    exact hzero
  let q := (2 : k)⁻¹ • (transported ρ p 1 + transported ρ p s)
  have hq : LinearMap.IsProj U q := avg_projection ρ p hp hu s
  refine ⟨LinearMap.ker q, ?_, hq.isCompl⟩
  intro g x hx
  have he : q * ρ g = ρ g * q := by
    unfold q
    rw [smul_mul_assoc, mul_smul_comm, sum_commutes H s hs hcover ρ p hcP]
  change q (ρ g x) = 0
  rw [← mul_apply_eq_comp, he, mul_apply_eq_comp, LinearMap.mem_ker.mp hx, map_zero]

end
end AsaiProof

namespace AsaiProof.Graph
noncomputable section

open Matrix
open scoped Kronecker
variable {k G : Type} [Field k] [Group G] {n m : ℕ}

abbrev Index (n : ℕ) := (Fin n ⊕ Fin n) ⊕ (Fin n × Fin n)
abbrev Two (k : Type) (n : ℕ) := Mat k n × Mat k n

/-- Keep both factors as well as their tensor product in the representation. -/
def blocks (p : Two k n) : Matrix (Index n) (Index n) k :=
  fromBlocks (fromBlocks p.1 0 0 p.2) 0 0 (ten p.1 p.2)

def diag (e : Index n ≃ Fin m) : Two k n →* Mat k m where
  toFun p := reindexAlgEquiv k k e (blocks p)
  map_one' := by
    simp only [blocks, Prod.fst_one, Prod.snd_one, ten, one_kronecker_one, fromBlocks_one, map_one]
  map_mul' p q := by
    rw [← map_mul]
    simp only [blocks, Prod.fst_mul, Prod.snd_mul, ten, mul_kronecker_mul, fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

def fst (e : Index n ≃ Fin m) (i : Fin n) := e (.inl (.inl i))

def snd (e : Index n ≃ Fin m) (i : Fin n) := e (.inl (.inr i))

def tens (e : Index n ≃ Fin m) (i : Fin n × Fin n) := e (.inr i)

theorem mat_entry (e : Index n ≃ Fin m) (p : Two k n) (i j : Index n) :
    diag e p (e i) (e j) = blocks p i j := by
  change reindexAlgEquiv k k e (blocks p) (e i) (e j) = _
  simp only [coe_reindexAlgEquiv, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]

theorem fst_entry (e : Index n ≃ Fin m) (p : Two k n) (i j : Fin n) :
    diag e p (fst e i) (fst e j) = p.1 i j := by
  rw [fst, fst, mat_entry]
  rfl

theorem snd_entry (e : Index n ≃ Fin m) (p : Two k n) (i j : Fin n) :
    diag e p (snd e i) (snd e j) = p.2 i j := by
  rw [snd, snd, mat_entry]
  rfl

theorem tensor_entry (e : Index n ≃ Fin m) (p : Two k n) (i j : Fin n × Fin n) :
    diag e p (tens e i) (tens e j) = p.1 i.1 j.1 * p.2 i.2 j.2 := by
  rw [tens, tens, mat_entry]
  rfl

theorem diag_injective (e : Index n ≃ Fin m) : Function.Injective (diag (k := k) e) := by
  intro p q h
  apply Prod.ext
  · ext i j
    rw [← fst_entry e p, ← fst_entry e q, h]
  · ext i j
    rw [← snd_entry e p, ← snd_entry e q, h]

end
end AsaiProof.Graph

namespace AsaiProof.Graph
noncomputable section

open Matrix
variable {k G : Type} [Field k] [Group G] {n m : ℕ}

open MvPolynomial

def Zcl (ρ : G → Mat k m) (x : Mat k m) : Prop :=
  ∀ p : MvPolynomial (Fin m × Fin m) k,
    (∀ h, eval (fun i => ρ h i.1 i.2) p = 0) → eval (fun i => x i.1 i.2) p = 0

omit [Group G] in
theorem Zcl.submatrix {ρ : G → Mat k m} {x : Mat k m} (hx : Zcl ρ x)
    (l : Fin n → Fin m) :
    Zcl (fun h => (ρ h).submatrix l l) (x.submatrix l l) := by
  intro p hp
  let f : Fin n × Fin n → Fin m × Fin m := fun i => (l i.1, l i.2)
  have h := hx (rename f p) (by intro g; rw [eval_rename]; exact hp g)
  rw [eval_rename] at h
  exact h

omit [Group G] in
theorem Zcl.zero {ρ : G → Mat k m} {x : Mat k m} (hx : Zcl ρ x)
    {i j : Fin m} (h : ∀ g, ρ g i j = 0) : x i j = 0 := by
  simpa only [eval_X] using hx (X (i, j)) (by intro g; rw [eval_X]; exact h g)

/- The off-diagonal entries vanish and each tensor entry is a quadratic
polynomial in the two remaining blocks, also on the Zariski closure. -/
omit [Group G] in
theorem inRange (e : Index n ≃ Fin m) {p : G → Two k n} {x : Mat k m}
    (hx : Zcl (fun g => diag e (p g)) x) : ∃ z, diag e z = x := by
  refine ⟨(x.submatrix (fst e) (fst e), x.submatrix (snd e) (snd e)), ?_⟩
  ext i j
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  rw [mat_entry]
  rcases i with (i | i) | i <;> rcases j with (j | j) | j
  all_goals try first | rfl | (symm; apply hx.zero; intro g; rw [mat_entry]; rfl)
  have ht := hx (X (tens e i, tens e j) -
    X (fst e i.1, fst e j.1) * X (snd e i.2, snd e j.2)) (by
      intro g
      simp only [map_sub, map_mul, eval_X, tensor_entry, fst_entry, snd_entry, sub_self])
  simp only [map_sub, map_mul, eval_X, sub_eq_zero] at ht
  exact ht.symm

end
end AsaiProof.Graph

namespace AsaiProof.Graph
noncomputable section

open Matrix
variable {k G : Type} [Field k] [Group G] {n m : ℕ}

private theorem bound {A : Mat k n} (ha : IsNilpotent A) : A ^ n = 0 := by
  let E := Matrix.toLinAlgEquiv' (R := k) (n := Fin n)
  have h := LinearMap.aeval_self_charpoly (E A)
  rw [(ha.map E).charpoly_eq_X_pow_finrank, map_pow, Polynomial.aeval_X] at h
  apply E.injective
  rw [map_pow, map_zero]
  simpa only [Module.finrank_pi, Fintype.card_fin] using h

private theorem sub_blocks {I J : Type} [DecidableEq I] [DecidableEq J]
    (A : Matrix I I k) (B : Matrix J J k) :
    fromBlocks A 0 0 B - 1 = fromBlocks (A - 1) 0 0 (B - 1) := by
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

theorem power (e : Index n ≃ Fin m) (z : Two k n)
    (h : (diag e z - 1) ^ m = 0) : (z.1 - 1) ^ n = 0 ∧ (z.2 - 1) ^ n = 0 := by
  have hh : (blocks z - 1) ^ m = 0 := by
    apply (reindexAlgEquiv k k e).injective
    rw [map_pow, map_sub, map_one, map_zero]
    exact h
  rw [blocks, sub_blocks, sub_blocks, fromBlocks_diagonal_pow, fromBlocks_diagonal_pow,
    ← fromBlocks_zero (n := Fin n ⊕ Fin n) (l := Fin n ⊕ Fin n)
      (m := Fin n × Fin n) (o := Fin n × Fin n), fromBlocks_inj] at hh
  have h₀ := hh.1
  rw [← fromBlocks_zero (n := Fin n) (l := Fin n) (m := Fin n) (o := Fin n),
    fromBlocks_inj] at h₀
  exact ⟨bound ⟨m, h₀.1⟩, bound ⟨m, h₀.2.2.2⟩⟩

end
end AsaiProof.Graph

namespace AsaiProof.Graph
noncomputable section

open Matrix
variable {k G : Type} [Field k] [Group G] {n m : ℕ}

variable [CharZero k] [IsAlgClosed k]

theorem projection (p : G →* Two k n) (π : Two k n →* Mat k n)
    (hss : UPEC.SS (π.comp p)) (T : Submonoid (Two k n))
    (hinv : ∀ z ∈ T, ∃ w ∈ T, z * w = 1)
    (hnorm : ∀ z ∈ T, ∀ g, p g * z * p (g⁻¹) ∈ T)
    (hpow : ∀ z ∈ T, (π z - 1) ^ n = 0)
    (hcl : ∀ z ∈ T, Zcl (π.comp p) (π z)) :
    ∀ z ∈ T, π z = 1 := by
  have ht : ∀ x ∈ T.map π, x = 1 := by
    apply UPEC.red_of_ss (π.comp p) hss
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨?_, hpow z hz, hcl z hz⟩
      obtain ⟨w, hw, hzw⟩ := hinv z hz
      refine ⟨w, hw, (Matrix.inv_eq_right_inv ?_).symm⟩
      rw [← map_mul, hzw, map_one]
    · rintro _ ⟨z, hz, rfl⟩ g
      refine ⟨_, hnorm z hz g, ?_⟩
      rw [map_mul, map_mul]
      rfl
  exact fun z hz => ht _ ⟨z, hz, rfl⟩

end
end AsaiProof.Graph

namespace AsaiProof.Graph
noncomputable section

open Matrix
variable {k G : Type} [Field k] [Group G] {n m : ℕ}

variable [CharZero k] [IsAlgClosed k]

/-- The graph of the tensor construction adds no unipotent normal subgroup.
Both projections are controlled by complete reducibility of the factors. -/
theorem graph_red (e : Index n ≃ Fin m) (r s : G →* Mat k n)
    (hr : UPEC.SS r) (hs : UPEC.SS s) : UPEC.Red ((diag e).comp (r.prod s)) := by
  let p := r.prod s
  intro N hN hnormal
  let T := N.comap (diag e)
  have hcl : ∀ x ∈ N, Zcl (fun g => diag e (p g)) x := fun x hx => (hN x hx).2.2
  have hinv : ∀ z ∈ T, ∃ w ∈ T, z * w = 1 := by
    intro z hz
    have hy := hN (diag e z) hz
    obtain ⟨w, hw⟩ := inRange e (hcl _ hy.1)
    refine ⟨w, show diag e w ∈ N from hw.symm ▸ hy.1, diag_injective e ?_⟩
    have hnil : IsNilpotent (diag e z - 1) := ⟨m, hy.2.1⟩
    have hu := hnil.isUnit_one_add
    rw [show 1 + (diag e z - 1) = diag e z by abel] at hu
    rw [map_mul, hw, map_one]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hnorm : ∀ z ∈ T, ∀ g, p g * z * p (g⁻¹) ∈ T := by
    intro z hz g
    change diag e (p g * z * p (g⁻¹)) ∈ N
    rw [map_mul, map_mul]
    exact hnormal _ hz g
  have hpow := fun z (hz : z ∈ T) => power e z (hN _ hz).2.1
  have hf (z : Two k n) : (diag e z).submatrix (fst e) (fst e) = z.1 := by
    ext i j
    exact fst_entry e z i j
  have hsnd (z : Two k n) : (diag e z).submatrix (snd e) (snd e) = z.2 := by
    ext i j
    exact snd_entry e z i j
  have left : ∀ z ∈ T, z.1 = 1 := by
    refine projection p (MonoidHom.fst _ _) hr T hinv hnorm (fun z hz => (hpow z hz).1) ?_
    intro z hz
    have hz' := (hcl (diag e z) hz).submatrix (fst e)
    simp only [hf] at hz'
    exact hz'
  have right : ∀ z ∈ T, z.2 = 1 := by
    refine projection p (MonoidHom.snd _ _) hs T hinv hnorm (fun z hz => (hpow z hz).2) ?_
    intro z hz
    have hz' := (hcl (diag e z) hz).submatrix (snd e)
    simp only [hsnd] at hz'
    exact hz'
  intro x hx
  obtain ⟨z, rfl⟩ := inRange e (hcl _ hx)
  have hz : z = 1 := Prod.ext (left z hx) (right z hx)
  rw [hz, map_one]

end
end AsaiProof.Graph

namespace AsaiProof.Graph
noncomputable section

open Matrix
variable {k G : Type} [Field k] [Group G] {n m : ℕ}

omit [Group G] in
theorem unindex {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ Fin m)
    (A : G → Matrix I I k) (h : complete (fun g => reindexAlgEquiv k k e (A g))) :
    complete A := by
  let F := LinearEquiv.funCongrLeft k k e
  have hf (g : G) (x : Fin m → k) :
      F ((reindexAlgEquiv k k e (A g)).mulVec x) = (A g).mulVec (F x) := by
    rw [coe_reindexAlgEquiv, reindex_apply, submatrix_mulVec_equiv]
    funext i
    change (A g).mulVec (x ∘ e) (e.symm (e i)) = (A g).mulVec (x ∘ e) i
    rw [Equiv.symm_apply_apply]
  intro U hU
  obtain ⟨V, hV, hUV⟩ := h (U.comap F.toLinearMap) (by
    intro g x hx
    rw [Submodule.mem_comap, LinearEquiv.coe_coe, hf]
    exact hU g _ hx)
  refine ⟨V.map F.toLinearMap, ?_, ?_⟩
  · rintro g _ ⟨x, hx, rfl⟩
    exact ⟨_, hV g x hx, hf g x⟩
  · have h' := Submodule.isCompl_map F hUV
    rwa [Submodule.map_comap_eq_of_surjective (f := F.toLinearMap) F.surjective] at h'

end
end AsaiProof.Graph

namespace AsaiProof.Graph
noncomputable section

open Matrix
variable {k G : Type} [Field k] [Group G] {n m : ℕ}

variable [CharZero k] [IsAlgClosed k]

theorem tensor_complete (r s : G →* Mat k n) (hr : complete r) (hs : complete s) :
    complete (fun g => ten (r g) (s g)) := by
  let e := Fintype.equivFin (Index n)
  have ht := UPEC.ss_of_red _ (graph_red e r s hr hs)
  have hb : complete (fun g => blocks (r g, s g)) :=
    unindex e (fun g => blocks (r g, s g)) ht
  exact second_complete (fun g => fromBlocks (r g) 0 0 (s g))
    (fun g => ten (r g) (s g)) hb

theorem asai_complete {H : Subgroup G} (s : G) (t : H ≃* H) (u : H)
    (r : H →* Mat k n) (hs : s ∉ H) (hcover : ∀ g : G, g ∈ H ∨ g*s⁻¹ ∈ H)
    (e : k) (R : G →* Big k n) (hR : asai s t u r 1 e R) (hr : complete r) :
    complete R := by
  apply cover_complete H s hs hcover R
  have ht : complete (r.comp t.toMonoidHom) := by
    intro U hU
    obtain ⟨V, hV, hUV⟩ := hr U (by
      intro g
      obtain ⟨h, rfl⟩ := t.surjective g
      exact hU h)
    exact ⟨V, fun g => hV (t g), hUV⟩
  have h : (fun g : H => R (g : G)) = fun g => ten (r g) (r (t g)) := by
    funext g
    rw [hR.1]
    simp [AsaiProof.conj]
  rw [h]
  exact tensor_complete r _ hr ht

end
end AsaiProof.Graph

noncomputable section
open scoped Matrix
namespace AsaiProof.Forms

variable {Γ k L : Type} [Group Γ] [Group L] [Field k] {n : ℕ}
  {H : Subgroup Γ} {t : L ≃* L} {u : L} {r : L →* Mat k n}
  {a : L} {B C : Mat k n} {d : k}

theorem inverse_exists (h : IsUnit B) : ∃ T : Mat k n, B*T = 1 ∧ T*B = 1 := by
  exact ⟨↑h.unit⁻¹, h.unit.mul_inv, h.unit.inv_mul⟩

theorem r_unit (r : L →* Mat k n) (a : L) : IsUnit (r a) :=
  (Group.isUnit a).map r

theorem conj_one (t : L ≃* L) (h : L) : conj t 1 h = t h := by
  simp [conj]

theorem sq_one (t : L ≃* L) (u : L) : sq t u 1 = u := by
  simp [sq]

theorem conj_onto (t : L ≃* L) (a : L) : Function.Surjective (conj t a) := by
  intro h
  obtain ⟨z,hz⟩ := t.surjective (a⁻¹ * h * a)
  exact ⟨z, by rw [conj, hz]; group⟩

theorem twist_sq (s : Γ) (t : H ≃* H) (u : H)
    (ht : ∀ h : H, (t h : Γ) = s * (h : Γ) * s⁻¹) (hu : (u : Γ) = s*s) (h : H) :
    t (t h) = u * h * u⁻¹ := by
  apply Subtype.ext
  change (t (t h) : Γ) = (u : Γ) * (h : Γ) * (u : Γ)⁻¹
  rw [ht, ht, hu]
  group

theorem twist_fix (s : Γ) (t : H ≃* H) (u : H)
    (ht : ∀ h : H, (t h : Γ) = s * (h : Γ) * s⁻¹) (hu : (u : Γ) = s*s) :
    t u = u := by
  apply Subtype.ext
  rw [ht, hu]
  group

theorem form_base (hf : form t r 1 B) (h : L) : (r h)ᵀ * B * r (t h) = B := by
  simpa only [conj_one] using hf h

theorem sign_base (hd : sign t u r 1 B d) : Bᵀ = d • (B * r u) := by
  simpa only [sign, sq_one] using hd

theorem transposed_form (hf : form t r 1 B) (h : L) :
    (r (t h))ᵀ * Bᵀ * r h = Bᵀ := by
  have htr := congrArg Matrix.transpose (form_base hf h)
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, mul_assoc] using htr

theorem intertwining (hf : form t r a B) (h : L) :
    B * r (conj t a h) = (r (h⁻¹))ᵀ * B := by
  have hi : (r (h⁻¹))ᵀ * (r h)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.transpose_one]
  calc
    _ = ((r (h⁻¹))ᵀ * (r h)ᵀ) * B * r (conj t a h) := by rw [hi, one_mul]
    _ = _ := by rw [mul_assoc, mul_assoc, ← mul_assoc (r h)ᵀ, hf h]

theorem from_intertwining
    (hB : ∀ h, B * r (t h) = (r (h⁻¹))ᵀ * B) : form t r 1 B := by
  intro h
  rw [conj_one, mul_assoc, hB, ← mul_assoc, ← Matrix.transpose_mul,
      ← map_mul, inv_mul_cancel, map_one, Matrix.transpose_one, one_mul]

/-- Multiplying by the inverse of one perfect form produces an ordinary
endomorphism of the representation. Schur's lemma determines it. -/
theorem proportional [IsAlgClosed k] (hir : irr r) (hB : IsUnit B)
    (hf : form t r a B) (hg : form t r a C) : ∃! x : k, C = x • B := by
  let : NeZero n := ⟨hir.1.ne'⟩
  obtain ⟨T, hBT, _⟩ := inverse_exists hB
  have hC : B * (T * C) = C := by rw [← mul_assoc, hBT, one_mul]
  have hh : T * C ∈ UPEC.HomSpace r r := by
    intro h
    obtain ⟨z,rfl⟩ := conj_onto t a h
    apply hB.mul_right_inj.mp
    rw [← mul_assoc B (r (conj t a z)), intertwining hf z,
        mul_assoc, hC, ← intertwining hg z, ← mul_assoc B (T*C), hC]
  obtain ⟨x,hx⟩ := UPEC.hom_scalar (show UPEC.Irr r from hir.2) hh
  have he : C = x • B := by rw [← hC, hx, Matrix.mul_smul, mul_one]
  refine ⟨x, he, fun y hy => ?_⟩
  exact smul_left_injective k hB.ne_zero (hy.symm.trans he)

end AsaiProof.Forms
end

namespace AsaiProof
noncomputable section
open scoped Classical Matrix

namespace Forms

variable {L k : Type} [Group L] [Field k] {n : ℕ}
  {t : L ≃* L} {u : L} {r : L →* Mat k n} {B : Mat k n} {d : k}

/-- The adjoint corrected by the square of the coset representative
is again a form for the same twisted action. -/
theorem adjoint_form (htt : ∀ h, t (t h) = u*h*u⁻¹) (hf : form t r 1 B) :
    form t r 1 (Bᵀ * r (u⁻¹)) := by
  intro h
  obtain ⟨g,rfl⟩ := t.surjective h
  have ht : u⁻¹ * t (t g) = g * u⁻¹ := by rw [htt]; group
  calc
    _ = (r (t g))ᵀ * Bᵀ * (r (u⁻¹) * r (t (t g))) := by
      simp only [conj_one, mul_assoc]
    _ = (r (t g))ᵀ * Bᵀ * r g * r (u⁻¹) := by
      rw [← map_mul, ht, map_mul, ← mul_assoc]
    _ = _ := by rw [transposed_form hf g]

theorem translated_form (hf : form t r 1 B) (a : L) :
    form t r a (B * r (a⁻¹)) := by
  intro h
  have ha : a⁻¹ * conj t a h = t h * a⁻¹ := by unfold conj; group
  calc
    _ = (r h)ᵀ * B * (r (a⁻¹) * r (conj t a h)) := by simp only [mul_assoc]
    _ = (r h)ᵀ * B * r (t h) * r (a⁻¹) := by rw [← map_mul, ha, map_mul, ← mul_assoc]
    _ = _ := by rw [form_base hf h]

theorem translated_sign (hf : form t r 1 B) (hd : sign t u r 1 B d) (a : L) :
    sign t u r a (B * r (a⁻¹)) d := by
  have ha : a⁻¹ * sq t u a = t a * u := by unfold sq; group
  have hi := intertwining hf a
  rw [conj_one] at hi
  rw [sign, Matrix.transpose_mul, sign_base hd, Matrix.mul_smul, ← mul_assoc,
    ← hi, mul_assoc, ← map_mul, ← ha, map_mul r (a⁻¹), ← mul_assoc]

theorem reverse_sign (htu : t u = u) (hf : form t r 1 B) (hd : sign t u r 1 B d) :
    (r u)ᵀ * Bᵀ = d • B := by
  have hu := form_base hf u
  rw [htu] at hu
  rw [sign_base hd, Matrix.mul_smul, ← mul_assoc, hu]

theorem sign_pm (hn : 0 < n) (htu : t u = u) (hB : IsUnit B)
    (hf : form t r 1 B) (hd : sign t u r 1 B d) : pm d := by
  let : NeZero n := ⟨hn.ne'⟩
  apply mul_self_eq_one_iff.mp
  apply smul_left_injective k hB.ne_zero
  change (d*d) • B = (1 : k) • B
  rw [← smul_smul, ← reverse_sign htu hf hd, ← Matrix.transpose_mul,
      ← Matrix.transpose_smul, ← sign_base hd, Matrix.transpose_transpose, one_smul]

theorem sign_unique (hn : 0 < n) (hB : IsUnit B) {c : k}
    (hc : sign t u r 1 B c) (hd : sign t u r 1 B d) : c = d := by
  let : NeZero n := ⟨hn.ne'⟩
  exact smul_left_injective k (hB.mul (r_unit r u)).ne_zero
    ((sign_base hc).symm.trans (sign_base hd))

theorem sign_exists [IsAlgClosed k] (htt : ∀ h, t (t h) = u*h*u⁻¹)
    (hir : irr r) (hB : IsUnit B) (hf : form t r 1 B) :
    ∃ d : k, sign t u r 1 B d := by
  obtain ⟨d, hd, _⟩ := proportional hir hB hf (adjoint_form htt hf)
  refine ⟨d, ?_⟩
  rw [sign, sq_one]
  calc
    Bᵀ = Bᵀ * r (u⁻¹) * r u := by rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
    _ = _ := by rw [hd, Matrix.smul_mul]

end Forms

theorem pairing {Γ k : Type} [Group Γ] [Field k] [IsAlgClosed k] [CharZero k]
    {n : ℕ} {H : Subgroup Γ} (s : Γ) (t : H ≃* H) (u : H) (r : H →* Mat k n)
    (_hs : s ∉ H) (_hcover : ∀ g : Γ, g ∈ H ∨ g*s⁻¹ ∈ H)
    (ht : ∀ h : H, (t h : Γ) = s*(h : Γ)*s⁻¹) (hu : (u : Γ) = s*s)
    (hir : irr r) (h : ∃ T : Mat k n, IsUnit T ∧ ∀ h, T * r (t h) = (r (h⁻¹)).transpose * T) :
    ∃ B : Mat k n, IsUnit B ∧ form t r 1 B ∧
    ∃! d : k, pm d ∧ sign t u r 1 B d ∧
      ∀ a : H, form t r a (B * r (a⁻¹)) ∧ sign t u r a (B * r (a⁻¹)) d ∧
        ∀ C : Mat k n, form t r a C → ∃! x : k, C = x • (B * r (a⁻¹)) := by
  obtain ⟨B, hB, hi⟩ := h
  have hf := Forms.from_intertwining hi
  obtain ⟨d, hd⟩ := Forms.sign_exists (Forms.twist_sq s t u ht hu) hir hB hf
  have hp := Forms.sign_pm hir.1 (Forms.twist_fix s t u ht hu) hB hf hd
  refine ⟨B, hB, hf, d, ⟨hp, hd, ?_⟩, ?_⟩
  · intro a
    have ha := Forms.translated_form hf a
    exact ⟨ha, Forms.translated_sign hf hd a, fun _ hC =>
      Forms.proportional hir (hB.mul (Forms.r_unit r (a⁻¹))) ha hC⟩
  · exact fun _ hc => Forms.sign_unique hir.1 hB hc.2.1 hd

end
end AsaiProof

noncomputable section
open scoped Matrix
namespace AsaiProof.Forms

variable {Γ k : Type} [Group Γ] [Field k] {n : ℕ} {H : Subgroup Γ}
  {s : Γ} {t : H ≃* H} {u : H} {r : H →* Mat k n}
  {e d : k} {R : Γ →* Big k n} {B T : Mat k n}

/-- Mathlib vectorizes a matrix column by column. -/
theorem ten_vec (A B X : Mat k n) :
    (ten A B).mulVec X.vec = (B * X * Aᵀ).vec :=
  Matrix.kronecker_mulVec_vec B X A

theorem flip_vec (A B X : Mat k n) :
    (flip A B).mulVec X.vec = (B * Xᵀ * Aᵀ).vec := by
  rw [← ten_vec]
  funext i
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun j => rfl)

theorem vec_nonzero (hn : 0 < n) (hBT : B * T = 1) : T.vec ≠ 0 := by
  let : NeZero n := ⟨hn.ne'⟩
  intro he
  have hT : T = 0 := Matrix.vec_inj.mp (he.trans Matrix.vec_zero.symm)
  rw [hT, mul_zero] at hBT
  exact zero_ne_one hBT

theorem subgroup_fixed_iff (hR : asai s t u r 1 e R) (hB : IsUnit B)
    (hf : form t r 1 B) (X : Mat k n) (h : H) :
    (R h).mulVec X.vec = X.vec ↔ r (t h) * (X * B) = (X * B) * r (t h) := by
  rw [hR.1 h, conj_one, ten_vec, Matrix.vec_inj]
  have heq : r (t h) * X * (r h)ᵀ * (B * r (t h)) = r (t h) * (X * B) := by
    rw [mul_assoc _ (r h)ᵀ, ← mul_assoc (r h)ᵀ, form_base hf h, mul_assoc]
  rw [← (hB.mul (r_unit r (t h))).mul_left_inj (c := X),
      heq, ← mul_assoc X B]

theorem subgroup_fixed_inverse (hR : asai s t u r 1 e R) (hB : IsUnit B)
    (hf : form t r 1 B) (hTB : T * B = 1) (h : H) :
    (R h).mulVec T.vec = T.vec := by
  rw [subgroup_fixed_iff hR hB hf, hTB, mul_one, one_mul]

theorem subgroup_fixed_scalar [IsAlgClosed k] (hR : asai s t u r 1 e R)
    (hir : irr r) (hB : IsUnit B) (hf : form t r 1 B) (hBT : B * T = 1)
    (x : Fin n × Fin n → k) (hx : ∀ h : H, (R h).mulVec x = x) :
    ∃ c : k, x = c • T.vec := by
  let X : Mat k n := Matrix.of fun i j => x (j,i)
  have hv : X.vec = x := rfl
  have hhom : X * B ∈ UPEC.HomSpace r r := by
    intro h
    obtain ⟨g,rfl⟩ := t.surjective h
    apply (subgroup_fixed_iff hR hB hf X g).mp
    rw [hv, hx]
  obtain ⟨c,hc⟩ := UPEC.hom_scalar (show UPEC.Irr r from hir.2) hhom
  have hX : X = c • T := by
    calc
      X = X * B * T := by rw [mul_assoc, hBT, mul_one]
      _ = _ := by rw [hc, Matrix.smul_mul, one_mul]
  exact ⟨c, by rw [← hv, hX, Matrix.vec_smul]⟩

/-- The remaining generator s acts on the subgroup-fixed line by e*d. -/
theorem flip_inverse (hR : asai s t u r 1 e R) (htu : t u = u) (hB : IsUnit B)
    (hf : form t r 1 B) (hd : sign t u r 1 B d)
    (hBT : B * T = 1) (hTB : T * B = 1) :
    (R s).mulVec T.vec = (e*d) • T.vec := by
  have hbr : B * r u = d • Bᵀ := by
    have hz := congrArg Matrix.transpose (reverse_sign htu hf hd)
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_smul] using hz
  have heq : r u * Tᵀ = d • T := by
    apply hB.mul_right_inj.mp
    rw [← mul_assoc, hbr, Matrix.smul_mul, ← Matrix.transpose_mul,
      hTB, Matrix.transpose_one, Matrix.mul_smul, hBT]
  have hs : R s = e • flip 1 (r u) := by
    simpa only [sq_one, Subgroup.coe_one, one_mul] using hR.2
  rw [hs, Matrix.smul_mulVec, flip_vec, Matrix.transpose_one, mul_one, heq,
    Matrix.vec_smul, smul_smul]

theorem fixed_of_cover (hcover : ∀ g : Γ, g ∈ H ∨ g*s⁻¹ ∈ H)
    {x : Fin n × Fin n → k} (hh : ∀ h : H, (R h).mulVec x = x)
    (hs : (R s).mulVec x = x) (g : Γ) : (R g).mulVec x = x := by
  rcases hcover g with hg | hg
  · exact hh ⟨g,hg⟩
  · let a : H := ⟨g*s⁻¹,hg⟩
    have he : g = (a : Γ)*s := by simp [a]
    rw [he, map_mul, ← Matrix.mulVec_mulVec, hs, hh]

end AsaiProof.Forms
end

namespace AsaiProof
noncomputable section
open scoped Classical

/-- The subgroup-fixed line survives precisely when the sign matches the twist. -/
theorem multiplicity {Γ k : Type} [Group Γ] [Field k] [IsAlgClosed k] [CharZero k]
    {n : ℕ} {H : Subgroup Γ} (s : Γ) (t : H ≃* H) (u : H) (r : H →* Mat k n)
    (_hs : s ∉ H) (hcover : ∀ g : Γ, g ∈ H ∨ g*s⁻¹ ∈ H)
    (ht : ∀ h : H, (t h : Γ) = s*(h : Γ)*s⁻¹) (hu : (u : Γ) = s*s)
    (e : k) (he : pm e) (R : Γ →* Big k n) (hR : asai s t u r 1 e R)
    (hir : irr r) (B : Mat k n) (d : k) (hB : IsUnit B) (hf : form t r 1 B)
    (hd : sign t u r 1 B d) :
    mult R = (if d = e then 1 else 0) := by
  obtain ⟨T,hBT,hTB⟩ := Forms.inverse_exists hB
  have hn := Forms.vec_nonzero hir.1 hBT
  have hact := Forms.flip_inverse hR (Forms.twist_fix s t u ht hu) hB hf hd hBT hTB
  have hee : e*e = 1 := mul_self_eq_one_iff.mpr he
  let V := {x : Fin n × Fin n → k | ∀ g, (R g).mulVec x = x}
  have scalar (x : Fin n × Fin n → k) (hx : x ∈ V) : ∃ c : k, x = c • T.vec :=
    Forms.subgroup_fixed_scalar hR hir hB hf hBT x (fun h => hx h)
  change Module.finrank k ↥(Submodule.span k V) = _
  by_cases hde : d = e
  · have hv : T.vec ∈ V := by
      apply Forms.fixed_of_cover hcover (Forms.subgroup_fixed_inverse hR hB hf hTB)
      rw [hact, hde, hee, one_smul]
    have hspan : Submodule.span k V = Submodule.span k {T.vec} := by
      apply le_antisymm
      · apply Submodule.span_le.mpr
        intro x hx
        obtain ⟨c,hc⟩ := scalar x hx
        exact Submodule.mem_span_singleton.mpr ⟨c,hc.symm⟩
      · exact Submodule.span_mono (Set.singleton_subset_iff.mpr hv)
    rw [hspan, ite_eq_left hde]
    exact finrank_span_singleton hn
  · have hzero : Submodule.span k V = ⊥ := by
      apply Submodule.span_eq_bot.mpr
      intro x hx
      by_contra hn'
      obtain ⟨c,hc⟩ := scalar x hx
      have hfixed : (e*d) • x = x := by
        calc
          _ = (R s).mulVec x := by rw [hc, Matrix.mulVec_smul, hact, smul_comm]
          _ = x := hx s
      have hed : e*d = 1 := smul_left_injective k hn' (hfixed.trans (one_smul k x).symm)
      apply hde
      calc
        d = (e*e)*d := by rw [hee, one_mul]
        _ = e := by rw [mul_assoc, hed, mul_one]
    rw [hzero, ite_eq_right hde, finrank_bot]

end
end AsaiProof

namespace AsaiProof
noncomputable section
open scoped Classical

namespace Action

variable {Γ : Type} [Group Γ] {H : Subgroup Γ}

theorem two_cosets {s : Γ} (hcover : ∀ g : Γ, g ∈ H ∨ g*s⁻¹ ∈ H) (g : Γ) :
    (∃ h : H, g = (h : Γ)) ∨ (∃ h : H, g = (h : Γ)*s) := by
  rcases hcover g with hg | hg
  · exact Or.inl ⟨⟨g, hg⟩, rfl⟩
  · exact Or.inr ⟨⟨g*s⁻¹, hg⟩, (inv_mul_cancel_right g s).symm⟩

theorem change_coset {s : Γ} (hcover : ∀ g : Γ, g ∈ H ∨ g*s⁻¹ ∈ H) (a : H) :
    ∀ g : Γ, g ∈ H ∨ g*((a : Γ)*s)⁻¹ ∈ H := by
  intro g
  rcases hcover g with hg | hg
  · exact Or.inl hg
  · right
    rw [show g*((a : Γ)*s)⁻¹ = g*s⁻¹*(a : Γ)⁻¹ by group]
    exact H.mul_mem hg (H.inv_mem a.property)

/-- The lift is determined by its values on the subgroup and on one
coset representative. The conjugation and square relations suffice. -/
theorem lift_index_two {M : Type} [Monoid M] (s : Γ) (t : H → H) (u : H)
    (hs : s ∉ H) (hcover : ∀ g : Γ, g ∈ H ∨ g*s⁻¹ ∈ H)
    (ht : ∀ h : H, s*(h : Γ) = (t h : Γ)*s) (hu : s*s = (u : Γ))
    (ρ : H →* M) (F : M) (hF : ∀ h, F * ρ h = ρ (t h) * F)
    (hFF : F * F = ρ u) :
    ∃! R : Γ →* M, (∀ h : H, R h = ρ h) ∧ R s = F := by
  let f : Γ → M := fun g =>
    if hg : g ∈ H then ρ ⟨g, hg⟩ else ρ ⟨g*s⁻¹, (hcover g).resolve_left hg⟩ * F
  have fH (a : H) : f a = ρ a := by simp [f, a.property]
  have fS (a : H) : f ((a : Γ)*s) = ρ a * F := by
    have ha : (a : Γ)*s ∉ H := fun h => hs ((H.mul_mem_cancel_left a.property).mp h)
    simp [f, ha]
  have fs : f s = F := by simpa using fS 1
  have left (a : H) (g : Γ) : f ((a : Γ)*g) = ρ a * f g := by
    rcases two_cosets hcover g with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [← Subgroup.coe_mul, fH, fH, map_mul]
    · rw [← mul_assoc, ← Subgroup.coe_mul, fS, fS, map_mul, mul_assoc]
  have leftS (g : Γ) : f (s*g) = F * f g := by
    rcases two_cosets hcover g with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [ht, fS, fH, hF]
    · rw [← mul_assoc, ht, mul_assoc, hu, left, fH, fS, ← mul_assoc, hF, mul_assoc, hFF]
  have hm (g h : Γ) : f (g*h) = f g * f h := by
    rcases two_cosets hcover g with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [left, fH]
    · rw [mul_assoc, left, leftS, fS, mul_assoc]
  let R : Γ →* M := ⟨⟨f, (fH 1).trans (map_one ρ)⟩, hm⟩
  refine ⟨R, ⟨fH, fs⟩, ?_⟩
  rintro S ⟨hH, hS⟩
  apply MonoidHom.ext
  intro g
  change S g = f g
  rcases two_cosets hcover g with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rw [hH, fH]
  · rw [map_mul, hH, hS, fS]

variable {k : Type} [Field k] {n : ℕ}

theorem ten_mul (A B C D : Mat k n) :
    ten A B * ten C D = ten (A*C) (B*D) :=
  (Matrix.mul_kronecker_mul A C B D).symm

theorem ten_flip (A B C D : Mat k n) :
    ten A B * flip C D = flip (A*C) (B*D) :=
  AsaiLocal.kt _ _ _ _

theorem flip_ten (A B C D : Mat k n) :
    flip A B * ten C D = flip (A*D) (B*C) :=
  AsaiLocal.tk _ _ _ _

theorem flip_mul (A B C D : Mat k n) :
    flip A B * flip C D = ten (A*D) (B*C) :=
  AsaiLocal.tt _ _ _ _

theorem ten_one : ten (1 : Mat k n) 1 = 1 := Matrix.one_kronecker_one

theorem pm_square {e : k} (he : pm e) : e * e = 1 := by
  rcases he with rfl | rfl <;> simp

/-- For the representative a s, its conjugation on H is τ and its
square is q. These two identities also give the two matrix relations. -/
theorem unique_action (s : Γ) (t : H ≃* H) (u : H) (r : H →* Mat k n)
    (hs : s ∉ H) (hcover : ∀ g : Γ, g ∈ H ∨ g*s⁻¹ ∈ H)
    (ht : ∀ h : H, (t h : Γ) = s*(h : Γ)*s⁻¹) (hu : (u : Γ) = s*s)
    (e : k) (he : pm e) (a : H) :
    ∃! R : Γ →* Big k n, asai s t u r a e R := by
  let v := (a : Γ)*s
  let τ := t.trans (MulAut.conj a)
  let q := sq t u a
  have hv : v ∉ H := fun h => hs ((H.mul_mem_cancel_left a.property).mp h)
  have hc (h : H) : v*(h : Γ) = (τ h : Γ)*v := by
    change (a : Γ)*s*h = ((a * t h * a⁻¹ : H) : Γ)*((a : Γ)*s)
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, ht]
    group
  have hq : v*v = (q : Γ) := by
    change (a : Γ)*s*((a : Γ)*s) = ((a * t a * u : H) : Γ)
    rw [Subgroup.coe_mul, Subgroup.coe_mul, ht, hu]
    group
  have hτq : τ q = q := by
    apply Subtype.ext
    apply mul_right_cancel (b := v)
    rw [← hc, ← hq]
    exact (mul_assoc v v v).symm
  have hττ (h : H) : q*h = τ (τ h)*q := by
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hq, mul_assoc, hc,
      ← mul_assoc, hc, mul_assoc]
  let ρ : H →* Big k n :=
    { toFun := fun h => ten (r h) (r (τ h))
      map_one' := by simp only [map_one, ten_one]
      map_mul' := by intro h h'; simp only [map_mul, ten_mul] }
  let F := e • flip (1 : Mat k n) (r q)
  have hF (h : H) : F * ρ h = ρ (τ h) * F := by
    change e • flip 1 (r q) * ten (r h) (r (τ h)) =
      ten (r (τ h)) (r (τ (τ h))) * e • flip 1 (r q)
    rw [Matrix.smul_mul, Matrix.mul_smul, flip_ten, ten_flip, one_mul, mul_one,
      ← map_mul, hττ, map_mul]
  have hFF : F * F = ρ q := by
    change e • flip 1 (r q) * e • flip 1 (r q) = ten (r q) (r (τ q))
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pm_square he, one_smul,
      flip_mul, one_mul, mul_one, hτq]
  exact lift_index_two v τ q hv (change_coset hcover a) hc hq ρ F hF hFF

variable {s : Γ} {t : H ≃* H} {u : H} {r : H →* Mat k n}
  {e : k} {R : Γ →* Big k n}

theorem on_subgroup (hR : asai s t u r 1 e R) (h : H) :
    R h = ten (r h) (r (t h)) := by
  simpa only [conj, one_mul, inv_one, mul_one] using hR.1 h

theorem on_coset (hR : asai s t u r 1 e R) (h : H) :
    R ((h : Γ)*s) = e • flip (r h) (r (t h * u)) := by
  have hs : R s = e • flip 1 (r u) := by
    simpa only [Subgroup.coe_one, sq, map_one, one_mul] using hR.2
  rw [map_mul, on_subgroup hR, hs, Matrix.mul_smul, ten_flip, mul_one, map_mul]

/-- Only the second tensor factor changes when s is replaced by a s. -/
theorem comparison (hcover : ∀ g : Γ, g ∈ H ∨ g*s⁻¹ ∈ H)
    (hR : asai s t u r 1 e R) (a : H) (S : Γ →* Big k n) (hS : asai s t u r a e S) :
    let P := ten 1 (r a)
    IsUnit P ∧ ∀ g, S g * P = P * R g := by
  intro P
  have hprod (x y : H) : ten 1 (r x) * ten 1 (r y) = ten 1 (r (x*y)) := by
    rw [ten_mul, one_mul, map_mul]
  have hunit : IsUnit P := by
    refine isUnit_iff_exists.mpr ⟨ten 1 (r a⁻¹), ?_, ?_⟩
    · rw [show P = ten 1 (r a) from rfl, hprod, mul_inv_cancel, map_one, ten_one]
    · rw [show P = ten 1 (r a) from rfl, hprod, inv_mul_cancel, map_one, ten_one]
  have hH (h : H) : S h * P = P * R h := by
    have hc : conj t a h * a = a * t h := by simp [conj, mul_assoc]
    rw [show P = ten 1 (r a) from rfl, hS.1, on_subgroup hR, ten_mul, ten_mul,
      one_mul, mul_one, ← map_mul, hc, map_mul]
  have hv : S ((a : Γ)*s) * P = P * R ((a : Γ)*s) := by
    have hq : sq t u a = a * (t a * u) := mul_assoc _ _ _
    rw [show P = ten 1 (r a) from rfl, hS.2, on_coset hR, Matrix.smul_mul,
      Matrix.mul_smul, flip_ten, ten_flip, one_mul, mul_one, hq, map_mul]
  refine ⟨hunit, ?_⟩
  intro g
  rcases two_cosets (change_coset hcover a) g with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact hH h
  · rw [map_mul S, map_mul R, mul_assoc, hv, ← mul_assoc, hH, mul_assoc]

theorem inert_factor (he : pm e) (hR : asai s t u r 1 e R)
    (h : H) (P Q : Mat k n) (hp : P*Q = 1) (hq : Q*P = 1) :
    let D := P * r (sq t u h) * Q
    (∀ i j : Fin n, j < i → D i j = 0) →
    ∀ z : k, Matrix.det (1 - z • R ((h : Γ)*s)) =
      (∏ i, (1 - e*z*D i i)) *
      ∏ i, ∏ j ∈ Finset.Ioi i, (1 - z^2 * D i i * D j j) := by
  intro D hD z
  have hfac := (Conjectures.LanglandsBridges.AsaiFlipLocalFactor
    k n (r h) (r (t h * u))).2 P Q hp hq
  have hprod : r h * r (t h * u) = r (sq t u h) := by
    rw [← map_mul, sq, mul_assoc]
  rw [hprod] at hfac
  rw [on_coset hR, smul_smul, mul_comm z e]
  have he2 : e^2 = 1 := by rw [pow_two, pm_square he]
  simpa only [flip, mul_pow, he2, one_mul] using hfac hD (e*z)

end Action

theorem action {Γ k : Type} [Group Γ] [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}
    {H : Subgroup Γ} (s : Γ) (t : H ≃* H) (u : H) (r : H →* Mat k n)
    (hs : s ∉ H) (hcover : ∀ g : Γ, g ∈ H ∨ g*s⁻¹ ∈ H)
    (ht : ∀ h : H, (t h : Γ) = s*(h : Γ)*s⁻¹) (hu : (u : Γ) = s*s)
    (e : k) (he : pm e) :
    (∀ a : H, ∃! R : Γ →* Big k n, asai s t u r a e R) ∧
    ∀ R : Γ →* Big k n, asai s t u r 1 e R →
      (∀ a : H, ∀ S : Γ →* Big k n, asai s t u r a e S →
        let P := ten 1 (r a)
        IsUnit P ∧ ∀ g, S g * P = P * R g) ∧
      (∀ h : H, ∀ z : k, Matrix.det (1 - z • R h) =
        Matrix.det (1 - z • ten (r h) (r (t h)))) ∧
      ∀ (h : H) (P Q : Mat k n), P*Q = 1 → Q*P = 1 →
        let D := P * r (sq t u h) * Q
        (∀ i j : Fin n, j < i → D i j = 0) →
        ∀ z : k, Matrix.det (1 - z • R ((h : Γ)*s)) =
          (∏ i, (1 - e*z*D i i)) *
          ∏ i, ∏ j ∈ Finset.Ioi i, (1 - z^2 * D i i * D j j) := by
  refine ⟨Action.unique_action s t u r hs hcover ht hu e he, ?_⟩
  intro R hR
  refine ⟨Action.comparison hcover hR, ?_, Action.inert_factor he hR⟩
  intro h z
  rw [Action.on_subgroup hR]

end
end AsaiProof

theorem Conjectures.LanglandsBridges.V27Part2AsaiSignAndIndependence : (by
  classical
  exact
    ∀ (Γ k : Type) [Group Γ] [Field k] [IsAlgClosed k] [CharZero k]
      (H : Subgroup Γ) (s : Γ) (t : H ≃* H) (u : H)
      (n : ℕ) (r : H →* Matrix (Fin n) (Fin n) k),
      s ∉ H → (∀ g : Γ, g ∈ H ∨ g*s⁻¹ ∈ H) →
      (∀ h : H, (t h : Γ) = s*(h : Γ)*s⁻¹) → (u : Γ) = s*s →
      let I := Fin n
      let J := I × I
      let M := Matrix I I k
      let N := Matrix J J k
      let ten := fun (A B : M) =>
        Matrix.of fun i j : J => A i.1 j.1 * B i.2 j.2
      let flip := fun (A B : M) =>
        Matrix.of fun i j : J => A i.1 j.2 * B i.2 j.1
      let stable := fun (U : Submodule k (I → k)) =>
        ∀ h : H, ∀ x ∈ U, (r h).mulVec x ∈ U
      let ss := ∀ U, stable U → ∃ V, stable V ∧ IsCompl U V
      let irr := 0 < n ∧ ∀ U, stable U → U = ⊥ ∨ U = ⊤
      let ev := fun (X : M) (p : MvPolynomial (I × I) k) =>
        MvPolynomial.eval (fun i : I × I => X i.1 i.2) p
      let red := ∀ L : Submonoid M,
        (∀ x ∈ L, x⁻¹ ∈ L ∧ (x-1)^n = 0 ∧
          ∀ p, (∀ h, ev (r h) p = 0) → ev x p = 0) →
        (∀ x ∈ L, ∀ h, r h * x * r (h⁻¹) ∈ L) → ∀ x ∈ L, x = 1
      let conj := fun (a h : H) => a * t h * a⁻¹
      let sq := fun a : H => a * t a * u
      let form := fun (a : H) (B : M) =>
        ∀ h, (r h).transpose * B * r (conj a h) = B
      let sign := fun (a : H) (B : M) (d : k) =>
        B.transpose = d • (B * r (sq a))
      let asai := fun (a : H) (e : k) (R : Γ →* N) =>
        (∀ h : H, R h = ten (r h) (r (conj a h))) ∧
        R ((a : Γ)*s) = e • flip 1 (r (sq a))
      let stableR := fun (R : Γ →* N) (U : Submodule k (J → k)) =>
        ∀ g, ∀ x ∈ U, (R g).mulVec x ∈ U
      let mult := fun (R : Γ →* N) =>
        Module.finrank k ↥(Submodule.span k {x : J → k | ∀ g, (R g).mulVec x = x})
      let pm := fun d : k => d = 1 ∨ d = -1
      (red → ss) ∧
      (irr → (∃ T : M, IsUnit T ∧ ∀ h,
        T * r (t h) = (r (h⁻¹)).transpose * T) →
        ∃ B : M, IsUnit B ∧ form 1 B ∧
        ∃! d : k, pm d ∧ sign 1 B d ∧
          ∀ a : H, form a (B * r (a⁻¹)) ∧ sign a (B * r (a⁻¹)) d ∧
            ∀ C : M, (form a C → ∃! x : k, C = x • (B * r (a⁻¹)))) ∧
      ∀ e : k, pm e →
        (∀ a : H, ∃! R : Γ →* N, asai a e R) ∧
        ∀ R : Γ →* N, asai 1 e R →
          (∀ a : H, ∀ S : Γ →* N, (asai a e S →
            let P := ten 1 (r a)
            IsUnit P ∧ ∀ g, S g * P = P * R g)) ∧
          (ss → ∀ U, stableR R U → ∃ V, stableR R V ∧ IsCompl U V) ∧
          (irr → ∀ (B : M) (d : k), (IsUnit B → form 1 B → sign 1 B d →
            mult R = (if d = e then 1 else 0))) ∧
          (∀ (h : H) (z : k), Matrix.det (1 - z • R h) =
            Matrix.det (1 - z • ten (r h) (r (t h)))) ∧
          ∀ (h : H) (P Q : M), P*Q = 1 → Q*P = 1 →
            let D := P * r (sq h) * Q
            (∀ i j : I, j < i → D i j = 0) →
            ∀ z : k, Matrix.det (1 - z • R ((h : Γ)*s)) =
              (∏ i, (1 - e*z*D i i)) *
              ∏ i, ∏ j ∈ Finset.Ioi i, (1 - z^2 * D i i * D j j)) := by
  classical
  intro Γ k _ _ _ _ H s t u n r hs hcover ht hu
  refine ⟨UPEC.ss_of_red r, AsaiProof.pairing s t u r hs hcover ht hu, ?_⟩
  intro e he
  obtain ⟨hex, hall⟩ := AsaiProof.action s t u r hs hcover ht hu e he
  refine ⟨hex, ?_⟩
  intro R hR
  obtain ⟨hchange, hdet⟩ := hall R hR
  exact ⟨hchange, AsaiProof.Graph.asai_complete s t u r hs hcover e R hR,
    AsaiProof.multiplicity s t u r hs hcover ht hu e he R hR, hdet⟩
