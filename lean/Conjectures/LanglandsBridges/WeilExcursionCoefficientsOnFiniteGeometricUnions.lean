import Mathlib

noncomputable section
namespace WeilRep

variable {k L : Type} [Field k] [Group L] {n : ℕ}

def read (A : L →* Matrix (Fin n) (Fin n) k) (m : ℕ)
    (p : MvPolynomial (Fin m × Fin n × Fin n) k) (x : Fin m → L) :=
  MvPolynomial.eval (fun i => A (x i.1) i.2.1 i.2.2) p

def regular (A : L →* Matrix (Fin n) (Fin n) k) (m : ℕ) (f : (Fin m → L) → k) :=
  ∃ p : MvPolynomial (Fin m × Fin n × Fin n) k, ∀ x, f x = read A m p x

def tr {m : ℕ} (h : (Fin m → L) → k) (g : Fin (m+1) → L) (t : Fin m → L) :=
  h (fun i => (g 0)⁻¹ * t i * g i.succ)

end WeilRep
end

noncomputable section
namespace WeilRep

variable {k L W T Y : Type} [Field k] [Group L] [Group W] {n : ℕ}
  (A : L →* Matrix (Fin n) (Fin n) k) (r : Y → W →* L)

def coord (f : Y → k) : Prop :=
  ∃ (m : ℕ) (γ : Fin m → W) (p : MvPolynomial (Fin m × Fin n × Fin n) k),
    ∀ z, f z = read A m p (fun i => r z (γ i))

theorem coordConst (x : k) : coord A r (fun _ => x) := by
  refine ⟨0, Fin.elim0, MvPolynomial.C x, ?_⟩
  simp [read]

theorem coordOp (op : k → k → k)
    (hop : ∀ (m : ℕ) (p q : MvPolynomial (Fin m × Fin n × Fin n) k),
      ∃ t, ∀ x, op (read A m p x) (read A m q x) = read A m t x)
    {f g : Y → k} (hf : coord A r f) (hg : coord A r g) :
    coord A r (fun z => op (f z) (g z)) := by
  obtain ⟨a, α, p, hp⟩ := hf
  obtain ⟨b, β, q, hq⟩ := hg
  obtain ⟨s, hs⟩ := hop (a + b)
    (MvPolynomial.rename (fun j => (Fin.castAdd b j.1, j.2)) p)
    (MvPolynomial.rename (fun j => (Fin.natAdd a j.1, j.2)) q)
  refine ⟨a+b, Fin.append α β, s, fun z => ?_⟩
  dsimp only
  rw [hp, hq, ← hs]
  simp [read, MvPolynomial.eval_rename, Function.comp_def]

theorem coordAdd {f g : Y → k} (hf : coord A r f) (hg : coord A r g) :
    coord A r (fun z => f z + g z) :=
  coordOp A r (· + ·) (fun _ p q => ⟨p + q, fun _ => (map_add _ _ _).symm⟩) hf hg

theorem coordMul {f g : Y → k} (hf : coord A r f) (hg : coord A r g) :
    coord A r (fun z => f z * g z) :=
  coordOp A r (· * ·) (fun _ p q => ⟨p * q, fun _ => (map_mul _ _ _).symm⟩) hf hg

theorem coordSum (s : Finset T) {f : T → Y → k} (hf : ∀ i, coord A r (f i)) :
    coord A r (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using coordConst A r 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact coordAdd A r (hf a) ih

theorem coordProd (s : Finset T) {f : T → Y → k} (hf : ∀ i, coord A r (f i)) :
    coord A r (fun z => ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using coordConst A r 1
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact coordMul A r (hf a) ih

theorem coordTrace (d : W) : coord A r (fun z => (A (r z d)).trace) := by
  apply coordSum A r Finset.univ (f := fun i z => A (r z d) i i)
  intro i
  refine ⟨1, fun _ => d, MvPolynomial.X (0, i, i), ?_⟩
  simp [read]

theorem glue [Fintype T] (D : Subgroup W) (kind : Y → T) (v : Y → k)
    (hsep : ∀ a b : T, a ≠ b → ∃ d ∈ D, ∃ x y : k, x ≠ y ∧
      (∀ z, kind z = a → (A (r z d)).trace = x) ∧
      (∀ z, kind z = b → (A (r z d)).trace = y))
    (hv : ∀ a : T, ∃ (m : ℕ) (γ : Fin m → W)
      (p : MvPolynomial (Fin m × Fin n × Fin n) k),
      ∀ z, kind z = a → v z = read A m p (fun i => r z (γ i))) :
    coord A r v := by
  classical
  have hpiece (a : T) : coord A r (fun z => if kind z = a then v z else 0) := by
    have step (b : T) : ∃ f : Y → k, coord A r f ∧
        (∀ z, kind z = a → f z = 1) ∧ (a ≠ b → ∀ z, kind z = b → f z = 0) := by
      by_cases hab : a = b
      · exact ⟨_, coordConst A r 1, fun _ _ => rfl, fun h => (h hab).elim⟩
      obtain ⟨d, _, x, y, hxy, hx, hy⟩ := hsep a b hab
      refine ⟨_, coordMul A r (coordAdd A r (coordTrace A r d) (coordConst A r (-y)))
        (coordConst A r (x-y)⁻¹), ?_, ?_⟩
      · intro z hz
        simpa only [hx z hz, sub_eq_add_neg] using mul_inv_cancel₀ (sub_ne_zero.mpr hxy)
      · intro _ z hz
        simp [hy z hz]
    choose f hf ha hb using step
    obtain ⟨m, γ, p, hp⟩ := hv a
    let u := fun z => read A m p (fun i => r z (γ i))
    have hu : coord A r u := ⟨m, γ, p, fun _ => rfl⟩
    convert coordMul A r (coordProd A r Finset.univ hf) hu using 1
    funext z
    by_cases hz : kind z = a
    · simp [hz, fun b => ha b z hz, u, hp z hz]
    · have hp0 : (∏ b, f b z) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (kind z)) (hb _ (Ne.symm hz) z rfl)
      simp [hz, hp0]
  convert coordSum A r Finset.univ hpiece using 1
  funext z
  simp

end WeilRep
end

noncomputable section
namespace WeilRep

variable {k L : Type} [Field k] [Group L] {n m : ℕ}
  {A : L →* Matrix (Fin n) (Fin n) k}

private abbrev Triple (L : Type) (m : ℕ) (V : Type) :=
  (Fin (m+1) → L) → (Fin (m+1) → L) → (Fin m → L) → V

-- Only the first variable needs polynomial dependence. The other variables
-- carry all further translates and evaluation points simultaneously.
private def separated (A : L →* Matrix (Fin n) (Fin n) k) (m : ℕ)
    (F : Triple L m k) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι),
    ∃ p : ι → MvPolynomial (Fin (m+1) × Fin n × Fin n) k,
    ∃ q : ι → (Fin (m+1) → L) → (Fin m → L) → k,
      ∀ g f t, F g f t = ∑ i, read A (m+1) (p i) g * q i f t

private lemma sepRight (v : (Fin (m+1) → L) → (Fin m → L) → k) :
    separated A m (fun _ f t => v f t) := by
  refine ⟨Unit, inferInstance, fun _ => 1, fun _ => v, ?_⟩
  intro g f t
  simp [read]

private lemma sepAdd {F G : Triple L m k} (hF : separated A m F) (hG : separated A m G) :
    separated A m (fun g f t => F g f t + G g f t) := by
  obtain ⟨I, iI, p, q, hp⟩ := hF
  obtain ⟨J, iJ, r, s, hr⟩ := hG
  refine ⟨I ⊕ J, inferInstance, Sum.elim p r, Sum.elim q s, ?_⟩
  intro g f t
  simp [hp, hr, Fintype.sum_sum_type]

private lemma sepMul {F G : Triple L m k} (hF : separated A m F) (hG : separated A m G) :
    separated A m (fun g f t => F g f t * G g f t) := by
  obtain ⟨I, iI, p, q, hp⟩ := hF
  obtain ⟨J, iJ, r, s, hr⟩ := hG
  refine ⟨I × J, inferInstance, fun i => p i.1 * r i.2,
    fun i f t => q i.1 f t * s i.2 f t, ?_⟩
  intro g f t
  dsimp only
  rw [hp, hr, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [read, map_mul]
  ring

private lemma sepSum {I : Type} (S : Finset I) (F : I → Triple L m k)
    (hF : ∀ i, separated A m (F i)) :
    separated A m (fun g f t => ∑ i ∈ S, F i g f t) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact sepRight (fun _ _ => 0)
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact sepAdd (hF i) ih

private def separatedMat (A : L →* Matrix (Fin n) (Fin n) k) (m : ℕ)
    (F : Triple L m (Matrix (Fin n) (Fin n) k)) :=
  ∀ i j, separated A m (fun g f t => F g f t i j)

private lemma sepMatMul {F G : Triple L m (Matrix (Fin n) (Fin n) k)}
    (hF : separatedMat A m F) (hG : separatedMat A m G) :
    separatedMat A m (fun g f t => F g f t * G g f t) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact sepSum Finset.univ (fun z g f t => F g f t i z * G g f t z j)
    (fun z => sepMul (hF i z) (hG z j))

private lemma sepCoordinate (hi : ∀ i j, ∃ b : Matrix (Fin n) (Fin n) k,
    ∀ g, A g⁻¹ i j = ∑ u, ∑ z, b u z * A g u z) (i : Fin m) (u z : Fin n) :
    separated A m (fun g f t => A (((g*f) 0)⁻¹ * t i * (g*f) i.succ) u z) := by
  have hleft : separatedMat A m (fun _ f _ => A (f 0)⁻¹) :=
    fun a b => sepRight (fun f _ => A (f 0)⁻¹ a b)
  have hinv : separatedMat A m (fun g _ _ => A (g 0)⁻¹) := by
    intro a b
    obtain ⟨d, hd⟩ := hi a b
    refine ⟨Unit, inferInstance, fun _ =>
      ∑ l, ∑ j, MvPolynomial.C (d l j) * MvPolynomial.X (0,l,j), fun _ _ _ => 1, ?_⟩
    intro g f t
    simp [read, hd]
  have hmid : separatedMat A m (fun _ _ t => A (t i)) :=
    fun a b => sepRight (fun _ t => A (t i) a b)
  have hvar : separatedMat A m (fun g _ _ => A (g i.succ)) := by
    intro a b
    refine ⟨Unit, inferInstance, fun _ => MvPolynomial.X (i.succ,a,b),
      fun _ _ _ => 1, ?_⟩
    intro g f t
    simp [read]
  have hright : separatedMat A m (fun _ f _ => A (f i.succ)) :=
    fun a b => sepRight (fun f _ => A (f i.succ) a b)
  simp only [Pi.mul_apply, mul_inv_rev, map_mul]
  exact sepMatMul (sepMatMul (sepMatMul hleft hinv) hmid) (sepMatMul hvar hright) u z

private lemma sepEval {σ : Type} (Y : Triple L m (σ → k))
    (hY : ∀ i, separated A m (fun g f t => Y g f t i)) (p : MvPolynomial σ k) :
    separated A m (fun g f t => MvPolynomial.eval (Y g f t) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact sepRight (fun _ _ => a)
  | add p q hp hq =>
    simp only [map_add]
    exact sepAdd hp hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact sepMul hp (hY i)

theorem translates {k L : Type} [Field k] [Group L] {n : ℕ}
    (A : L →* Matrix (Fin n) (Fin n) k)
    (hi : ∀ i j, ∃ b : Matrix (Fin n) (Fin n) k,
      ∀ g, A g⁻¹ i j = ∑ u, ∑ z, b u z * A g u z) {m : ℕ}
    (h : (Fin m → L) → k) (hh : regular A m h) :
    ∃ N : ℕ, ∃ p : Fin N → MvPolynomial (Fin (m+1) × Fin n × Fin n) k,
      ∃ q : Fin N → (Fin (m+1) → L) → (Fin m → L) → k,
        ∀ (g f : Fin (m+1) → L) (t : Fin m → L),
          tr h (g*f) t = ∑ i, read A (m+1) (p i) g * q i f t := by
  obtain ⟨p,hp⟩ := hh
  have hs : separated A m (fun g f t => tr h (g*f) t) := by
    simp only [tr, hp, read]
    apply sepEval
    intro i
    exact sepCoordinate hi i.1 i.2.1 i.2.2
  obtain ⟨I, iI, P, Q, hPQ⟩ := hs
  let e := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, P ∘ e, Q ∘ e, ?_⟩
  intro g f t
  refine (hPQ g f t).trans ?_
  exact (e.sum_comp (fun i => read A (m+1) (P i) g * Q i f t)).symm

end WeilRep
end

noncomputable section
namespace WeilRep

variable {k L : Type} [Field k] [Group L] {n m : ℕ}

private def move (g : Fin (m+1) → L) :
    ((Fin m → L) → k) →ₗ[k] ((Fin m → L) → k) where
  toFun h := tr h g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma move_one (h : (Fin m → L) → k) : move 1 h = h := by
  funext t
  change tr h 1 t = h t
  simp [tr]

private lemma move_mul (g f : Fin (m+1) → L) (h : (Fin m → L) → k) :
    move (g*f) h = move g (move f h) := by
  funext t
  change tr h (g*f) t = tr (tr h f) g t
  simp [tr, mul_assoc]

private def cyclic (h : (Fin m → L) → k) : Submodule k ((Fin m → L) → k) :=
  Submodule.span k (Set.range (tr h))

private lemma move_mem (h : (Fin m → L) → k) (g : Fin (m+1) → L) :
    move g h ∈ cyclic h := Submodule.subset_span ⟨g, rfl⟩

private lemma stable_move (h : (Fin m → L) → k) (g : Fin (m+1) → L)
    (x : (Fin m → L) → k) (hx : x ∈ cyclic h) : move g x ∈ cyclic h := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    change move g (move f h) ∈ cyclic h
    rw [← move_mul]
    exact move_mem _ _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

private def act (h : (Fin m → L) → k) :
    (Fin (m+1) → L) →* Module.End k ↥(cyclic h) where
  toFun g := ((move g).domRestrict (cyclic h)).codRestrict (cyclic h)
    (fun x => stable_move h g x.1 x.2)
  map_one' := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (move_one x.1)
  map_mul' := by
    intro g f
    apply LinearMap.ext
    intro x
    exact Subtype.ext (move_mul g f x.1)

private def matRep (h : (Fin m → L) → k) {l : ℕ}
    (B : Module.Basis (Fin l) k ↥(cyclic h)) :
    (Fin (m+1) → L) →* Matrix (Fin l) (Fin l) k where
  toFun g := LinearMap.toMatrix B B (act h g)
  map_one' := by rw [map_one]; exact LinearMap.toMatrix_id B
  map_mul' := by intro g f; rw [map_mul, LinearMap.toMatrix_mul]

private lemma matRep_action (h : (Fin m → L) → k) {l : ℕ}
    (B : Module.Basis (Fin l) k ↥(cyclic h)) (g : Fin (m+1) → L) (x : ↥(cyclic h)) :
    (matRep h B g).mulVec (B.equivFun x) = B.equivFun (act h g x) :=
  LinearMap.toMatrix_mulVec_repr B B (act h g) x

section

variable (A : L →* Matrix (Fin n) (Fin n) k) (h : (Fin m → L) → k)
    {N : ℕ} (p : Fin N → MvPolynomial (Fin (m+1) × Fin n × Fin n) k)
    (q : Fin N → (Fin (m+1) → L) → (Fin m → L) → k)
    (htr : ∀ (g f : Fin (m+1) → L) (t : Fin m → L),
      tr h (g*f) t = ∑ i, read A (m+1) (p i) g * q i f t)

include htr in
private lemma expansion (g f : Fin (m+1) → L) :
    move g (move f h) = ∑ i, read A (m+1) (p i) g • q i f := by
  rw [← move_mul]
  funext t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact htr g f t

include htr in
private lemma cyclic_finite : Module.Finite k ↥(cyclic h) := by
  let U := Submodule.span k (Set.range (fun i => q i 1))
  have hf : Module.Finite k ↥U := Module.Finite.span_of_finite _ (Set.finite_range _)
  have hle : cyclic h ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    change move g h ∈ U
    have he := expansion A h p q htr g 1
    rw [move_one] at he
    rw [he]
    exact U.sum_mem fun i _ => U.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

include htr in
private lemma regular_move (ψ : ((Fin m → L) → k) →ₗ[k] k)
    (x : (Fin m → L) → k) (hx : x ∈ cyclic h) :
    regular A (m+1) (fun g => ψ (move g x)) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    refine ⟨∑ i, p i * MvPolynomial.C (ψ (q i f)), ?_⟩
    intro g
    change ψ (move g (move f h)) = _
    rw [expansion A h p q htr]
    simp [read, map_sum]
  | zero =>
    exact ⟨0, by intro g; simp [read]⟩
  | add x y _ _ hx hy =>
    obtain ⟨p', hp⟩ := hx
    obtain ⟨q', hq⟩ := hy
    exact ⟨p'+q', by intro g; simp [read, hp, hq]⟩
  | smul a x _ hx =>
    obtain ⟨p', hp⟩ := hx
    exact ⟨MvPolynomial.C a * p', by intro g; simp [read, hp]⟩

include htr in
private lemma matRep_regular {l : ℕ} (B : Module.Basis (Fin l) k ↥(cyclic h))
    (i j : Fin l) : regular A (m+1) (fun g => matRep h B g i j) := by
  obtain ⟨P, hP⟩ := (cyclic h).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (cyclic h).subtype_injective)
  have hleft (x : ↥(cyclic h)) : P x.val = x := LinearMap.congr_fun hP x
  obtain ⟨p', hp⟩ := regular_move A h p q htr ((B.coord i).comp P) _ (B j).2
  refine ⟨p', fun g => ?_⟩
  rw [← hp g]
  change LinearMap.toMatrix B B (act h g) i j = B.coord i (P (act h g (B j)).val)
  rw [LinearMap.toMatrix_apply, hleft, Module.Basis.coord_apply]

end

/-- Take the cyclic space of translates, with a new coordinate for the common
left translation. Evaluation at the identity tuple is diagonal-invariant. -/
theorem realize {W Y : Type} [Group W]
    (A : L →* Matrix (Fin n) (Fin n) k) (K : Subgroup L)
    (r : Y → W →* L) (v : Y → k) (m : ℕ) (γ : Fin m → W)
    (h : (Fin m → L) → k) (_hh : regular A m h)
    (hinvar : ∀ x : Fin m → L, ∀ g ∈ K, h (fun i => g * x i * g⁻¹) = h x)
    (heval : ∀ z, v z = h (fun i => r z (γ i)))
    (hex : ∃ N : ℕ, ∃ p : Fin N → MvPolynomial (Fin (m+1) × Fin n × Fin n) k,
        ∃ q : Fin N → (Fin (m+1) → L) → (Fin m → L) → k,
        ∀ (g f : Fin (m+1) → L) (t : Fin m → L),
          tr h (g*f) t = ∑ i, read A (m+1) (p i) g * q i f t) :
    ∃ (m l : ℕ) (γ : Fin m → W)
      (R : (Fin m → L) →* Matrix (Fin l) (Fin l) k)
      (x : Fin l → k) (ξ : (Fin l → k) →ₗ[k] k),
        (∀ a b, regular A m (fun g => R g a b)) ∧
        (∀ g ∈ K, (R (fun _ => g)).mulVec x = x ∧
           ∀ u, ξ ((R (fun _ => g)).mulVec u) = ξ u) ∧
        (∀ z, v z = ξ ((R (fun i => r z (γ i))).mulVec x)) := by
  obtain ⟨N, p, q, htr⟩ := hex
  let _ := cyclic_finite A h p q htr
  let B := Module.finBasis k ↥(cyclic h)
  let x : ↥(cyclic h) := ⟨h, by simpa only [move_one] using move_mem h 1⟩
  let ev : ↥(cyclic h) →ₗ[k] k :=
    (LinearMap.proj (fun _ : Fin m => (1 : L))).comp (cyclic h).subtype
  let ξ := ev.comp B.equivFun.symm.toLinearMap
  have hξ (u : ↥(cyclic h)) : ξ (B.equivFun u) = u.val (fun _ => 1) := by
    change ev (B.equivFun.symm (B.equivFun u)) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  let γ' : Fin (m+1) → W := Fin.cons (α := fun _ => W) 1 γ
  refine ⟨m+1, _, γ', matRep h B, B.equivFun x, ξ,
    matRep_regular A h p q htr B, ?_, ?_⟩
  · intro g hg
    constructor
    · have hf : act h (fun _ => g) x = x := by
        apply Subtype.ext
        funext t
        change h (fun i => g⁻¹ * t i * g) = h t
        simpa only [inv_inv] using hinvar t (g⁻¹) (K.inv_mem hg)
      rw [matRep_action, hf]
    · intro u
      obtain ⟨w, rfl⟩ := B.equivFun.surjective u
      rw [matRep_action, hξ, hξ]
      change w.val (fun _ => g⁻¹ * 1 * g) = w.val (fun _ => 1)
      simp
  · intro z
    rw [matRep_action, hξ]
    change v z = h (fun i : Fin m => (r z (γ' 0))⁻¹ * 1 * r z (γ' i.succ))
    simpa [γ'] using heval z


end WeilRep
end

theorem Conjectures.LanglandsBridges.WeilExcursionCoefficientsOnFiniteGeometricUnions : (by
  classical
  exact
    ∀ (k L W Y T : Type) [Field k] [CharZero k] [IsAlgClosed k]
      [Group L] [Group W] [Fintype T] (K : Subgroup L) (D : Subgroup W)
      (n : ℕ) (A : L →* Matrix (Fin n) (Fin n) k)
      (kind : Y → T) (r : Y → W →* L) (v : Y → k),
      let P := fun m => MvPolynomial (Fin m × Fin n × Fin n) k
      let read := fun (m : ℕ) (p : P m) (x : Fin m → L) =>
        MvPolynomial.eval (fun i => A (x i.1) i.2.1 i.2.2) p
      let regular := fun (m : ℕ) (f : (Fin m → L) → k) =>
        ∃ p : P m, ∀ x, f x = read m p x
      let conj := fun (m : ℕ) (g : L) (x : Fin m → L) =>
        fun i => g * x i * g⁻¹
      0 < n →
      (∀ i j, ∃ b : Matrix (Fin n) (Fin n) k,
        ∀ g, A g⁻¹ i j = ∑ u, ∑ z, b u z * A g u z) →
      (∀ y, ∀ g ∈ K, ∃ y' : Y, kind y' = kind y ∧ v y' = v y ∧
        ∀ w, r y' w = g * r y w * g⁻¹) →
      (∀ a b : T, (a ≠ b → ∃ d ∈ D, ∃ x y : k, x ≠ y ∧
        (∀ z, (kind z = a → (A (r z d)).trace = x)) ∧
        (∀ z, (kind z = b → (A (r z d)).trace = y)))) →
      (∀ a : T, ∃ (m : ℕ) (γ : Fin m → W) (p : P m),
        ∀ z, (kind z = a → v z = read m p (fun i => r z (γ i)))) →
      (∀ (m : ℕ) (B : Set (Fin m → L)) (f : (Fin m → L) → k),
        (regular m f →
          (∀ x ∈ B, ∀ g ∈ K, conj m g x ∈ B ∧ f (conj m g x) = f x) →
          ∃ h, regular m h ∧ (∀ x ∈ B, h x = f x) ∧
            (∀ x, ∀ g ∈ K, h (conj m g x) = h x))) →
      ∃ (m l : ℕ) (γ : Fin m → W)
        (R : (Fin m → L) →* Matrix (Fin l) (Fin l) k)
        (x : Fin l → k) (ξ : (Fin l → k) →ₗ[k] k),
        (∀ a b, regular m (fun g => R g a b)) ∧
        (∀ g ∈ K, (R (fun _ => g)).mulVec x = x ∧
           ∀ u, ξ ((R (fun _ => g)).mulVec u) = ξ u) ∧
        (∀ z, v z = ξ ((R (fun i => r z (γ i))).mulVec x))) := by
  classical
  intro k L W Y T _ _ _ _ _ _ K D n A kind r v P read regular conj _ hi hc hsep hv hext
  obtain ⟨m, γ, p, hp⟩ := WeilRep.glue A r D kind v hsep hv
  let ev (z : Y) := fun i => r z (γ i)
  let B := Set.range ev
  have hclosed : ∀ x ∈ B, ∀ g ∈ K, conj m g x ∈ B ∧
      read m p (conj m g x) = read m p x := by
    rintro _ ⟨z, rfl⟩ g hg
    obtain ⟨z', _, hv', hr⟩ := hc z g hg
    have he : ev z' = conj m g (ev z) := funext fun i => hr (γ i)
    refine ⟨⟨z', he⟩, ?_⟩
    rw [← he]
    exact (hp z').symm.trans (hv'.trans (hp z))
  obtain ⟨h, hh, he, hinvar⟩ := hext m B (read m p) ⟨p, fun _ => rfl⟩ hclosed
  have heval : ∀ z, v z = h (ev z) :=
    fun z => (hp z).trans (he (ev z) ⟨z, rfl⟩).symm
  exact WeilRep.realize A K r v m γ h hh hinvar heval (WeilRep.translates A hi h hh)
