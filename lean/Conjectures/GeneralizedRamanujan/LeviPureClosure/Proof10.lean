import Conjectures.GeneralizedRamanujan.LeviPureClosure.Proof09

namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}

theorem involution_unipotent (x : Square m) (hu : IsNilpotent (x - 1))
    (h : x ^ 2 = 1) : x = 1 := by
  have e : (x - 1) * (x - 1) = (-2 : ℂ) • (x - 1) := by
    rw [neg_smul,two_smul,sub_mul,mul_sub,← pow_two,h,one_mul,mul_one]
    abel
  have pow (i : ℕ) : (x - 1) ^ (i+1) = (-2 : ℂ) ^ i • (x - 1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,ih,smul_mul_assoc,e,smul_smul,pow_succ]
  obtain ⟨k,hk⟩ := hu
  have hz := pow k
  rw [pow_succ,hk,zero_mul] at hz
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz.symm).resolve_left (by norm_num))

theorem reflection_four : reflection ^ 4 = 1 := by
  have sq : reflection * reflection = -1 := by
    apply Subtype.ext
    change reflection.val * reflection.val = -1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [reflection,Matrix.mul_apply,Fin.sum_univ_two]
  rw [show (4 : ℕ) = 2 * 2 from rfl,pow_mul,pow_two reflection,sq,neg_sq,one_pow]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds

namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Integration
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}

theorem rank_one_not_unipotent (φ : RankOne →* GLPoints m ℂ)
    (hu : RootMap T (neutral B) b u) (hv : RootMap T (neutral B) (-b) v)
    (he : ∀ z, φ (elementary z) = u z) (hf : ∀ z, φ (negative z) = v z)
    (L : Subgroup (GLPoints m ℂ)) (hl : AllUnipotent L) (hr : φ.range ≤ L) : False := by
  let g := φ reflection
  have hg : g ∈ L := hr ⟨_,rfl⟩
  have h4 : (g^2)^2 = 1 := by
    rw [← pow_mul]
    change φ reflection ^ 4 = 1
    rw [← map_pow,reflection_four,map_one]
  have h2 : g^2 = 1 := Units.ext (involution_unipotent _ (hl _ (L.pow_mem hg 2))
    (by rw [← Units.val_pow_eq_pow_val,h4]; rfl))
  have h1 : g = 1 := Units.ext (involution_unipotent _ (hl _ hg)
    (by rw [← Units.val_pow_eq_pow_val,h2]; rfl))
  apply hu.1
  funext i
  have a := pair_inverts φ he hf hu hv (Pi.mulSingle i rotation) (Pi.mulSingle i rotation)
    (by change g * _ * g⁻¹ = _;rw [h1,one_mul,inv_one,mul_one])
  have e : rotation ^ b i = (rotation ^ b i)⁻¹ := by
    simpa [wtEval,Pi.mulSingle_apply] using a
  have h : b i = -(b i) := rotation_injective (by dsimp; rw [zpow_neg];exact e)
  change b i = 0
  omega

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds

namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}

local instance (priority := 100) {A : Type} [Ring A] : LieRing A := LieRing.ofAssociativeRing

theorem no_opposite_unipotent (L : Subgroup (GLPoints m ℂ)) (hl : AllUnipotent L)
    (hL : L ≤ neutral B) (h : RootMap T L b u)
    (ht : SupportsTriple T b u) : ¬ Positive T L (-b) := by
  obtain ⟨v,a,hv,hs⟩ := ht
  rintro ⟨w,hw⟩
  have hu : RootMap T (neutral B) b u :=
    ⟨h.1,h.2.1,h.2.2.1,fun z => hL (h.2.2.2.1 z),h.2.2.2.2⟩
  have hw' : RootMap T (neutral B) (-b) w :=
    ⟨hw.1,hw.2.1,hw.2.2.1,fun z => hL (hw.2.2.2.1 z),hw.2.2.2.2⟩
  obtain ⟨c,hc⟩ := scale_unique_velocity community_criterion hu hv hw' (triple_scale hu hv hs)
  have e := line_unique hv hw' _ hc
  obtain ⟨φ,he,hf⟩ := triple_integrate hu hv hs
  have ha : a ≠ 0 := fun e => hs.h_ne_zero (by rw [e,zero_smul,lie_zero])
  apply rank_one_not_unipotent φ hu (scaled_root hv ha) he hf L hl
  apply pair_range φ he hf L h.2.2.2.1
  intro z
  have hz := hw.2.2.2.1 ((c⁻¹ : ℂˣ).val * (a*z))
  rw [e,← mul_assoc,Units.mul_inv,one_mul] at hz
  exact hz

variable {L : Subgroup (GLPoints m ℂ)}
theorem unipotent_isolated_sum (hcL : ZClosed L) (hi : L ≤ neutral B) (hun : AllUnipotent L) (red : GeomReductive (neutral B)) {x : Weight r} (hx : Positive T L x)
    (l : List (Weight r)) (hl : ∀ y ∈ l, Positive T L y)
    (hn : ∀ y ∈ l, ¬ Positive T L (x+y)) : x+l.sum ≠ 0 := by
  obtain ⟨u,hu⟩ := hx
  have hs := reductive_triple Conjectures.GeneralizedRamanujan.SolvableNilpotentProducts
    Conjectures.GeneralizedRamanujan.UnipotentIrreducible red (root_enlarge hi hu)
  obtain ⟨t,hx',he⟩ := commuting_slopes (root_enlarge hi hu) hs
  have ho := no_opposite_unipotent L hun hi hu hs
  have h (y) (hy : y ∈ l) : ∃ n, rootSlope t y n := by
    obtain ⟨v,hv⟩ := hl y hy
    apply he (root_enlarge hi hv)
    by_contra hc
    have hne : x+y ≠ 0 := fun e => ho ((eq_neg_of_add_eq_zero_right e) ▸ hl y hy)
    exact hn y hy (bracket_positive hcL hi hu hv hne hc)
  obtain ⟨n,hns⟩ := rootSlope.sum l h
  intro e
  have k := (hx'.add hns).2
  rw [e,show (fun z => (wtEval (0 : Weight r) (t z) : ℂ)) = fun _ => 1 by
    funext; simp [wtEval]] at k
  have p := k.unique (hasDerivAt_const (0 : ℂ) (1 : ℂ))
  exact (Nat.cast_ne_zero.mpr (by omega : 2+n ≠ 0)) p

theorem unipotent_list_nonzero (hcL : ZClosed L) (hi : L ≤ neutral B) (hun : AllUnipotent L) (red : GeomReductive (neutral B)) (l : List (Weight r))
    (hne : l ≠ []) (hl : ∀ y ∈ l, Positive T L y) : l.sum ≠ 0 := by
  induction l using (measure List.length).wf.induction with
  | h l ih =>
    cases l with
    | nil => exact (hne rfl).elim
    | cons x l =>
      rw [List.sum_cons]
      have hx := hl x (by simp)
      by_cases h : ∃ y ∈ l, Positive T L (x+y)
      · obtain ⟨y,hy,hxy⟩ := h
        obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp hy
        have e : x + (s ++ y :: t).sum = ((x+y) :: (s ++ t)).sum := by
          rw [List.sum_append,List.sum_cons,List.sum_cons,List.sum_append]
          abel
        rw [e]
        apply ih _ _ (List.cons_ne_nil _ _)
        · intro z hz
          rcases List.mem_cons.mp hz with rfl|hz
          · exact hxy
          apply hl
          simp only [List.mem_cons,List.mem_append] at hz ⊢
          tauto
        change ((x+y) :: (s ++ t)).length < (x :: (s ++ y :: t)).length
        simp
      push Not at h
      exact unipotent_isolated_sum hcL hi hun red hx l (fun y hy => hl y (List.mem_cons_of_mem _ hy)) h

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds

namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}

variable {g : GLPoints m ℂ} {q : SplitPoints r ℂ → SplitPoints r ℂ}
  (eq : ∀ t, g * T.t t * g⁻¹ = T.t (q t))

include eq in
theorem normalizer_weight (i : Fin r) :
    ∃ a : Weight r, ∀ t, wtEval a t = q t i := by
  have h1 : q 1 = 1 := T.injective (by rw [← eq,map_one,mul_one,mul_inv_cancel])
  have hm (t s) : q (t*s) = q t * q s := by
    apply T.injective
    rw [← eq,map_mul,map_mul,← eq,← eq]
    group
  let χ : SplitPoints r ℂ →* ℂ := {
    toFun := fun t => q t i
    map_one' := by simp [h1]
    map_mul' := by intro a b; simp [hm] }
  obtain ⟨p,hp⟩ := T.inverse i
  let P := rightShift (MvPolynomial.bind₁ (leftSlots g) p) g⁻¹
  have e : ⇑χ = fun t => MvPolynomial.eval (entriesInv (T.t t)) P := by
    funext t
    unfold P
    rw [eval_rightShift,eval_leftShift,← mul_assoc,eq]
    exact (hp (q t)).symm
  obtain ⟨a,h⟩ := weightSpan.character χ (by rw [e];exact T.regular_span (RingHom.id ℂ) P)
  exact ⟨a,fun t => Units.ext (DFunLike.congr_fun h t)⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds

namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open  Integration
open Matrix hiding zpow_add zpow_mul
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}

variable {g : GLPoints m ℂ} {q : SplitPoints r ℂ → SplitPoints r ℂ}
  (eq : ∀ t, g * T.t t * g⁻¹ = T.t (q t))

theorem weight_ext {x y : Weight r} (e : ∀ t : SplitPoints r ℂ, wtEval x t = wtEval y t) : x = y :=
  character_injective (MonoidHom.ext fun t => congrArg Units.val (e t))

include eq in
theorem normalizer_action :
    ∃ A : Weight r →+ Weight r, ∀ x t, wtEval (A x) t = wtEval x (q t) := by
  choose a ha using normalizer_weight eq
  let A : Weight r →+ Weight r := {
    toFun := fun x => ∑ i, x i • a i
    map_zero' := by simp
    map_add' := by intro x y; simp [add_smul,Finset.sum_add_distrib] }
  refine ⟨A,fun x t => ?_⟩
  change (∏ j, t j ^ ((∑ i, x i • a i : Weight r) j)) = ∏ i, (q t i) ^ x i
  have prod (u : ℂˣ) (s : Finset (Fin r)) (f : Fin r → ℤ) :
      u ^ (∑ i ∈ s, f i) = ∏ i ∈ s, u ^ (f i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,zpow_add,ih]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,prod]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  rw [← ha i t,wtEval,← Finset.prod_zpow]
  apply Finset.prod_congr rfl
  intro j _
  rw [← zpow_mul,mul_comm]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds

namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}

theorem rank_one_action (φ : RankOne →* GLPoints m ℂ)
    (hu : ∀ z, φ (elementary z) = u z) (hv : ∀ z, φ (negative z) = v z)
    (hp : RootMap T (neutral B) b u) (hn : RootMap T (neutral B) (-b) v) :
    ∃ A : Weight r →+ Weight r, Function.Involutive A ∧ A b = -b ∧
      ∀ t, ∃ s, φ reflection * T.t t * (φ reflection)⁻¹ = T.t s ∧
        ∀ x, wtEval (A x) t = wtEval x s := by
  let w := φ reflection
  choose q eq using pair_normalizes φ hu hv hp hn
  obtain ⟨A,hA⟩ := normalizer_action eq
  refine ⟨A,?_,?_,fun t => ⟨_,eq t,fun x => hA x t⟩⟩
  · have k : w*w ∈ T.t.range := by
      rw [show w*w = φ (reflection * reflection) from (map_mul φ _ _).symm]
      apply pair_diagonal φ hu hv hp hn <;>
        rw [show ∀ a b : RankOne, (a*b).val = a.val * b.val from fun _ _ => rfl] <;>
        simp [reflection,Matrix.mul_apply,Fin.sum_univ_two]
    obtain ⟨a,ha⟩ := k
    have e (t) : q (q t) = t := by
      apply T.injective
      rw [← eq,← eq]
      change w * (w * T.t t * w⁻¹) * w⁻¹ = _
      rw [show w * (w * T.t t * w⁻¹) * w⁻¹ = (w*w) * T.t t * (w*w)⁻¹ by group,
        ← ha,← map_mul, mul_comm a t,map_mul,mul_inv_cancel_right]
    intro x
    apply weight_ext
    intro t
    rw [hA,hA,e]
  apply weight_ext
  intro t
  rw [hA,pair_inverts φ hu hv hp hn t _ (eq t)]
  simp [wtEval]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds

namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}

variable {L U : Subgroup (GLPoints m ℂ)} {g : GLPoints m ℂ}
    {A : Weight r →+ Weight r} (hi : Function.Involutive A)
    (he : ∀ t, ∃ s, g * T.t t * g⁻¹ = T.t s ∧ ∀ x, wtEval (A x) t = wtEval x s)

include hi he in
theorem move_normal_weight (hU : U ≤ neutral B) (hn : NormalIn U L) (hg : g ∈ L) (x : Weight r)
    (hx : Positive T U x) : Positive T U (A x) := by
  obtain ⟨f,hf⟩ := hx
  have h0 : A x ≠ 0 := fun h => hf.1 (hi.injective (h.trans (map_zero A).symm))
  refine ⟨reflectedLine g f,h0,?_,?_,?_,reflected_polynomial (root_enlarge hU hf) g,?_,?_⟩
  · simp [reflectedLine,hf.2.1]
  · intro y z
    unfold reflectedLine
    rw [hf.2.2.1]
    group
  · intro z
    have h := hn.2 g⁻¹ (L.inv_mem hg) (f z) (hf.2.2.2.1 z)
    rw [inv_inv] at h
    exact h
  · obtain ⟨p,hp⟩ := hf.2.2.2.2.2.1
    refine ⟨MvPolynomial.bind₁ (readConjugate g⁻¹) p,?_⟩
    intro z
    rw [eval_conjugate,show (g⁻¹)⁻¹ * reflectedLine g f z * g⁻¹ = f z by
      unfold reflectedLine; group,hp]
  · intro t y
    obtain ⟨s,es,hs⟩ := he t
    unfold reflectedLine
    rw [hs,← hf.2.2.2.2.2.2,← es]
    group

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds

namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}

variable {L U : Subgroup (GLPoints m ℂ)} {s : Finset (Weight r)}
  (hs : ∀ x, x ∈ s ↔ Positive D.target U x)
  (hl : L ≤ neutral B) (hn : NormalIn U L)

theorem rootDot_sum (D : BasedDual G B r) (s : Finset (Weight r)) (x : Weight r) :
    rootDot D (∑ z ∈ s, z) x = ∑ z ∈ s, rootDot D z x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rootDot,pairing]
  | @insert y s h ih => rw [Finset.sum_insert h,Finset.sum_insert h,rootDot_add,ih]

include hs hl hn in
theorem reflected_sum_zero (hb : b ∈ rootWeights D) {g : GLPoints m ℂ} (hg : g ∈ L)
    (A : Weight r →+ Weight r) (hi : Function.Involutive A) (ha : A b = -b)
    (he : ∀ t, ∃ t', g * D.target.t t * g⁻¹ = D.target.t t' ∧
      ∀ x, wtEval (A x) t = wtEval x t') : rootDot D (∑ z ∈ s, z) b = 0 := by
  have hm : Set.MapsTo A (rootWeights D) (rootWeights D) :=
    fun x hx => move_normal_weight hi he le_rfl
      ⟨le_rfl,fun y hy a h => (neutral B).mul_mem ((neutral B).mul_mem hy h)
        ((neutral B).inv_mem hy)⟩ (hl hg) x hx
  have hU := hn.1.trans hl
  have hA (x) (hx : x ∈ s) : A x ∈ s :=
    (hs _).mpr (move_normal_weight hi he hU hn hg _ ((hs x).mp hx))
  have h (x) (hx : x ∈ s) : x ∈ rootWeights D := by
    obtain ⟨u,hu⟩ := (hs x).mp hx
    exact ⟨u,root_enlarge hU hu⟩
  have e : (∑ x ∈ s, rootDot D x b) = ∑ x ∈ s, -rootDot D x b := by
    apply Finset.sum_bij (fun x _ => A x) hA (fun _ _ _ _ e => hi.injective e)
      (fun x hx => ⟨A x,hA x hx,hi x⟩)
    intro x hx
    have k := rootDot_invariant hm hi (h x hx) hb
    rw [ha] at k
    simpa [rootDot,pairing] using k.symm
  rw [Finset.sum_neg_distrib] at e
  rw [rootDot_sum]
  omega

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds

namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}

variable {L U : Subgroup (GLPoints m ℂ)} {s : Finset (Weight r)}
  (hs : ∀ x, x ∈ s ↔ Positive D.target U x)
  (hl : L ≤ neutral B) (hn : NormalIn U L)

include hs hl hn in
theorem paired_sum_zero (hu : RootMap D.target (neutral B) b u)
    (hp : ∀ (f : ℂ → GLPoints m ℂ), RootMap D.target (neutral B) b f → ∀ z, f z ∈ L)
    (hm : ∀ (f : ℂ → GLPoints m ℂ), RootMap D.target (neutral B) (-b) f → ∀ z, f z ∈ L) :
    rootDot D (∑ z ∈ s, z) b = 0 := by
  obtain ⟨v,φ,hv,h₁,h₂⟩ := reductive_pair D.red hu
  have hr := pair_range φ h₁ h₂ L (hp u hu) (hm v hv)
  obtain ⟨A,hi,ha,he⟩ := rank_one_action φ h₁ h₂ hu hv
  exact reflected_sum_zero hs hl hn ⟨u,hu⟩ (hr ⟨reflection,rfl⟩) A hi ha he

variable {v₀ : Ramanujan.Place F} {C : PinnedAction D} {p : PlaceLift v₀}
    {S : StandardLevi (G.group.localPoints v₀) r} (K : DualLeviAt C p S)

theorem levi_root_mem (a b : Weight r)
    (h₁ : SimpleWeight S.torus S.G.borel.geom a) (h₂ : Positive S.torus S.L.geom a)
    (h₃ : CorootOf S.torus a b) (f : ℂ → GLPoints m ℂ)
    (hf : RootMap D.target (neutral B) b f ∨ RootMap D.target (neutral B) (-b) f)
    (z : ℂ) : f z ∈ leviGroup K := by
  change asGL m (f z) ∈ K.frame.J
  rw [K.generated]
  exact ⟨_,Subgroup.subset_closure (Or.inr ⟨a,b,f,z,h₁,h₂,h₃,hf,rfl⟩),rfl⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds

namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}

def dotForm (D : BasedDual G B r) (x : Weight r) : Weight r →+ ℤ where
  toFun := rootDot D x
  map_zero' := by simp [rootDot,pairing]
  map_add' := by
    intro a b
    simp only [rootDot,map_add,pairing,Pi.add_apply,mul_add,Finset.sum_add_distrib]

def dualDot (D : BasedDual G B r) (x : Weight r) : Weight r :=
  fun i => dotForm D x (Pi.single i 1)

theorem dualDot_pairing (D : BasedDual G B r) (x y : Weight r) :
    pairing y (dualDot D x) = rootDot D x y := by
  have h : (∑ i, y i • (Pi.single i 1 : Weight r)) = y := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  have e := congrArg (dotForm D x) h
  rw [map_sum] at e
  simp only [map_zsmul,smul_eq_mul] at e
  exact e

theorem sum_dot_pos (s : Finset (Weight r)) (hs : ∀ x ∈ s, x ∈ rootWeights D)
    (h : (∑ x ∈ s, x) ≠ 0) : 0 < rootDot D (∑ x ∈ s, x) (∑ x ∈ s, x) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  apply Finset.sum_pos'
  · exact fun f _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  refine ⟨rootSym.unit D,Finset.mem_univ _,?_⟩
  have he : (rootSym.unit D).lift (∑ x ∈ s, x) = ∑ x ∈ s, x := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun x hx => (rootSym.unit D).eval ⟨x,hs x hx⟩
  rw [he]
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _)
    ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds

namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}

variable {L U : Subgroup (GLPoints m ℂ)} {s : Finset (Weight r)}
  (hs : ∀ x, x ∈ s ↔ Positive D.target U x)
variable {v₀ : Ramanujan.Place F} {C : PinnedAction D} {p : PlaceLift v₀}
    {S : StandardLevi (G.group.localPoints v₀) r} (K : DualLeviAt C p S)

  (hn : NormalIn U (leviGroup K))

def sumElement (D : BasedDual G B r) (s : Finset (Weight r)) :=
  D.target.t (coEval (dualDot D (∑ x ∈ s, x)) rotation)

theorem sum_root_commute (hu : RootMap D.target (neutral B) b u)
    (hz : rootDot D (∑ x ∈ s, x) b = 0) (z : ℂ) :
    Commute (sumElement D s) (u z) := by
  have h := hu.2.2.2.2.2.2 (coEval (dualDot D (∑ x ∈ s, x)) rotation) z
  rw [eval_pair,dualDot_pairing,hz,zpow_zero,Units.val_one,one_mul] at h
  exact mul_inv_eq_iff_eq_mul.mp h

include hs hn in
theorem sum_central (x : GLPoints m ℂ) (hx : x ∈ leviGroup K) :
    Commute (sumElement D s) x := by
  change asGL m x ∈ K.frame.J at hx
  rw [K.generated] at hx
  obtain ⟨y,hy,he⟩ := hx
  have ey : y = x := (asGL m).injective he
  subst x
  clear he
  induction hy using Subgroup.closure_induction with
  | one => exact Commute.one_right _
  | mul _ _ _ _ h k => exact h.mul_right k
  | inv _ _ h => exact h.inv_right
  | mem g h =>
    rcases h with ⟨t,rfl⟩|⟨a,b,f,z,h₁,h₂,h₃,hf,rfl⟩
    · exact (Commute.all _ _).map D.target.t
    have pos (u) (h : RootMap D.target (neutral B) b u) :=
      levi_root_mem K a b h₁ h₂ h₃ u (Or.inl h)
    have neg (u) (h : RootMap D.target (neutral B) (-b) u) :=
      levi_root_mem K a b h₁ h₂ h₃ u (Or.inr h)
    rcases hf with h|h
    · exact sum_root_commute h (paired_sum_zero hs (levi_le K) hn h pos neg) z
    exact sum_root_commute h (paired_sum_zero hs (levi_le K) hn h neg (by rwa [neg_neg])) z

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds

namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}

variable {L U : Subgroup (GLPoints m ℂ)} {s : Finset (Weight r)}
  (hs : ∀ x, x ∈ s ↔ Positive D.target U x)
variable {v₀ : Ramanujan.Place F} {C : PinnedAction D} {p : PlaceLift v₀}
    {S : StandardLevi (G.group.localPoints v₀) r} (K : DualLeviAt C p S)

  (hn : NormalIn U (leviGroup K))

include hs hn in
theorem sum_annihilates (x : Weight r) (hx : x ∈ s) :
    rootDot D (∑ a ∈ s, a) x = 0 := by
  obtain ⟨u,hu⟩ := (hs x).mp hx
  have c := (sum_central hs K hn _ (hn.1 (hu.2.2.2.1 1))).eq
  have h := hu.2.2.2.2.2.2 (coEval (dualDot D (∑ z ∈ s, z)) rotation) 1
  unfold sumElement at c
  rw [c,mul_inv_cancel_right,eval_pair,dualDot_pairing,mul_one] at h
  obtain ⟨f,hf⟩ := hu.2.2.2.2.2.1
  apply rotation_injective
  apply Units.ext
  dsimp only
  rw [zpow_zero,Units.val_one,← hf 1,h]
  exact (hf _).symm

include hn in
theorem radical_no_root (hc : ZClosed U) (hu : AllUnipotent U) (x : Weight r) :
    ¬ Positive D.target U x := by
  intro hx
  have le := hn.1.trans (levi_le K)
  have sub : {a | Positive D.target U a} ⊆ rootWeights D := by
    rintro z ⟨u,h⟩
    exact ⟨u,root_enlarge le h⟩
  let s := ((finite_rootWeights D).subset sub).toFinset
  have ht (a) : a ∈ s ↔ Positive D.target U a := Set.Finite.mem_toFinset _
  have he : s.Nonempty := ⟨x,(ht x).mpr hx⟩
  have e : (∑ a ∈ s, a) ≠ 0 := by
    rw [← Finset.sum_toList]
    exact unipotent_list_nonzero hc le hu D.red s.toList
      (by simpa using he.ne_empty) (fun a ha => (ht a).mp (Finset.mem_toList.mp ha))
  have hp := sum_dot_pos s (fun a ha => sub ((ht a).mp ha)) e
  have hz : dotForm D (∑ a ∈ s, a) (∑ a ∈ s, a) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero (sum_annihilates ht K hn)
  exact hp.ne' hz

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds

namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}

theorem nil_eigen_right (Y X : Square m) (a : ℂ) (h : Y * X = a • Y)
    (hn : IsNilpotent X) : Y * X = 0 := by
  have e (n : ℕ) : Y * X^n = a^n • Y := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,← mul_assoc,ih,smul_mul_assoc,h,smul_smul,pow_succ]
  obtain ⟨n,hx⟩ := hn
  have he := e n
  rw [hx,mul_zero] at he
  by_cases ha : a = 0
  · rw [h,ha,zero_smul]
  rw [(smul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ ha),zero_mul]

theorem torus_unipotent (t : SplitPoints r ℂ) (hu : IsNilpotent ((T.t t).val - 1)) :
    T.t t = 1 := by
  let A := torusCoefficients T
  have e : (∑ a ∈ A.support, A.coeff a) = 1 := by
    ext i j
    rw [Matrix.sum_apply,A.total]
  apply Units.ext
  change (T.t t).val = 1
  apply sub_eq_zero.mp
  rw [← one_mul ((T.t t).val - 1),← e,Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro a ha
  rw [e]
  apply nil_eigen_right _ _ (weightCharacter ℂ a t - 1) _ hu
  rw [mul_sub,mul_one,sub_smul,one_smul]
  congr 1
  ext i j
  rw [A.eigen t i j a ha,Matrix.smul_apply,smul_eq_mul,mul_comm]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds

namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Integration MvPolynomial
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}
variable (J : Subgroup (GLPoints m ℂ))
theorem normal_ideal (g : GLPoints m ℂ) (hg : ∀ x ∈ J, g*x*g⁻¹ ∈ J) (p : Reg m ℂ)
    (hp : p ∈ matrixIdeal J) : bind₁ (conjSlots g) p ∈ matrixIdeal J := by
  intro x hx
  rw [conj_eval]
  have e : (fun i : MatrixSlot m => actMatrix g (readBlock (entriesInv x) i.1) i.2.1 i.2.2) =
      entriesInv (g*x*g⁻¹) := by
    funext i
    rcases i with ⟨b,i,j⟩
    cases b
    · change (g.val * (x⁻¹).val * (g⁻¹).val) i j = ((g*x*g⁻¹)⁻¹).val i j
      rw [mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc]
      rfl
    · rfl
  rw [e]
  exact hp _ (hg x hx)

theorem normal_lie (g : GLPoints m ℂ) (hg : ∀ x ∈ J, g*x*g⁻¹ ∈ J) (Y : Square m) (hy : Y ∈ lieSpace J) :
    actMatrix g Y ∈ lieSpace J := by
  rw [mem_lieSpace] at hy ⊢
  intro p hp
  have h := matrix_diff (bind₁ (conjSlots g) p) Y
  rw [hy _ (normal_ideal J g hg p hp)] at h
  simp_rw [line_conj_eval] at h
  exact (matrix_diff _ _).unique h

variable {Y : Square m} {L : Subgroup (GLPoints m ℂ)}
theorem normal_component (A : OrbitExpansion T Y) (ht : ∀ t, ∀ x ∈ L, T.t t * x * (T.t t)⁻¹ ∈ L)
    (hy : Y ∈ lieSpace L) (b : Weight r) (hb : b ∈ A.support) :
    A.coeff b ∈ lieSpace L := by
  rw [mem_lieSpace]
  intro p hp
  apply A.zero (fun a => matrixDiff p (A.coeff a)) _ b hb
  intro t
  have h := (mem_lieSpace L _).mp (normal_lie L _ (ht t) Y hy) p hp
  rw [A.matrix_sum,map_sum] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro a _

  rw [map_smul,smul_eq_mul,mul_comm]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds

namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}

variable {U : Subgroup (GLPoints m ℂ)} {Y : Square m}

theorem rootless_fixed (hc : ZClosed U) (hl : U ≤ neutral B)
    (ht : ∀ t, ∀ x ∈ U, T.t t * x * (T.t t)⁻¹ ∈ U)
    (h : ∀ b, ¬ Positive T U b) (hy : Y ∈ lieSpace U) (t : SplitPoints r ℂ) :
    actMatrix (T.t t) Y = Y := by
  let A := orbitExpansion T Y
  rw [A.matrix_sum]
  refine Eq.trans ?_ A.total.symm
  apply Finset.sum_congr rfl
  intro b hb
  have k := normal_component A ht hy b hb
  by_cases e : b = 0
  · simp [e,weightCharacter,wtEval]
  by_cases hz : A.coeff b = 0
  · simp [hz]
  have hr := nonzero_weight_root (T := T) (lie_mono _ _ hl k) hz b e (fun s => A.eigen s b hb)
  exact (h b ⟨_,hr.1,hr.2.1,hr.2.2.1,subgroup_exp hc k,hr.2.2.2.2⟩).elim

open scoped Matrix.Norms.Operator
theorem fixed_uni_zero (hc : ZClosed U) (hl : U ≤ neutral B) (hu : AllUnipotent U)
    (hy : Y ∈ lieSpace U) (he : ∀ t, actMatrix (T.t t) Y = Y) : Y = 0 := by
  have h (z : ℂ) : expMatrix Y z = 1 := by
    have comm (t) : Commute (asGL m (T.t t)).val (lin Y) := by
      have e := congrArg (fun M : Square m => M * (T.t t).val) (he t)
      simp only [actMatrix,mul_assoc,Units.inv_mul,mul_one] at e
      change lin (T.t t).val * lin Y = lin Y * lin (T.t t).val
      rw [← map_mul,← map_mul,e]
    obtain ⟨t,ht⟩ := exp_in_torus (T := T) (lie_tangent (lie_mono _ _ hl hy)) comm z
    have e : T.t t = expMatrix Y z := (asGL m).eq_symm_apply.mpr ht
    exact e.symm.trans (torus_unipotent t (hu _ (e.symm ▸ subgroup_exp hc hy z)))
  have d := expMatrix_deriv Y
  simp_rw [h] at d
  exact d.unique (hasDerivAt_const _ _)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds

namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}

variable {L U : Subgroup (GLPoints m ℂ)} {s : Finset (Weight r)}
  (hs : ∀ x, x ∈ s ↔ Positive D.target U x)
variable {v₀ : Ramanujan.Place F} {C : PinnedAction D} {p : PlaceLift v₀}
    {S : StandardLevi (G.group.localPoints v₀) r} (K : DualLeviAt C p S)

  (hn : NormalIn U (leviGroup K))

open MvPolynomial
theorem bot_closed : ZClosed (⊥ : Subgroup (GLPoints m ℂ)) := by
  intro x hx
  apply Subgroup.mem_bot.mpr
  apply Units.ext
  ext i j
  have e := hx (X (true,i,j) - MvPolynomial.C ((1 : Square m) i j)) (by
    intro y hy
    rw [Subgroup.mem_bot.mp hy]
    simp [entriesInv])
  simpa [entriesInv,sub_eq_zero] using e

theorem levi_radical_free : LeviRadicalFree K := by
  intro U hc hi hn hu
  apply le_bot_iff.mp
  apply subgroup_of_lie U ⊥ hc hi bot_closed bot_le
  intro Y hy
  have hl := hn.1.trans (levi_le K)
  have ht (t) := hn.2 _ ((leviTorus K).inside ⟨t,rfl⟩)
  have hg := rootless_fixed (T := D.target) hc hl ht (radical_no_root K hn hc hu) hy
  rw [fixed_uni_zero hc hl hu hy hg]
  exact Submodule.zero_mem _

theorem dual_levi_radical : DualLeviRadicalGoal := by
  intro F _ n m r v G B D C p S K
  exact levi_radical_free K

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

theorem levi_separation (C : PinnedAction D) (p : PlaceLift v) : LeviSeparation C p :=
  separation_from_radical Reynolds.dual_levi_radical C p

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}

open SatakeTest
theorem identity_of_words (ρ τ : W →* B.G)
    (h : jointValue (J := B.J) ρ = jointValue τ)
    (w : W) (ht : τ w = 1) (hs : UnitSpan (ρ w).val.val) : ρ w = 1 := by
  apply Subtype.ext
  apply Units.ext
  change (ρ w).val.val = 1
  apply LinearMap.ext
  intro x
  have hx : x ∈ Submodule.span ℂ {y | ∃ z : ℂ, ‖z‖ = 1 ∧ (ρ w).val.val y = z • y} :=
    hs.symm ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z,_,hz⟩ := hx
    by_cases e : x = 0
    · simp [e]
    have hn : (1 : Fin 2) ≠ 0 := by decide
    have he := congrFun h (word 0 (1 : Fin 2) z w)
    rw [evaluate _ _ _ _ ρ hn,evaluate _ _ _ _ τ hn] at he
    have a : (ρ w).val.val.HasEigenvalue z := End.hasEigenvalue_of_hasEigenvector
      (show (ρ w).val.val.HasEigenvector z x from ⟨End.mem_eigenspace_iff.mpr hz,e⟩)
    have b : (τ w).val.val.HasEigenvalue z := by
      rw [End.hasEigenvalue_iff_mem_spectrum,spectrum.mem_iff,LinearMap.isUnit_iff_isUnit_det] at a ⊢
      exact he ▸ a
    obtain ⟨y,hy,ny⟩ := b.exists_hasEigenvector
    have k := End.mem_eigenspace_iff.mp hy
    rw [ht] at k
    have ez : z = 1 := smul_left_injective ℂ ny (k.symm.trans (one_smul ℂ y).symm)
    rw [hz,ez,one_smul,one_apply_eq_self]
  | zero => simp
  | add _ _ _ _ a b => rw [map_add,map_add,a,b]
  | smul c _ _ a => rw [map_smul,map_smul,a]

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}

theorem finite_range_of_smaller_kernel {X Y : Type} [Group X] [Group Y]
    (f g : X →* Y) (h : g.ker ≤ f.ker) [Finite g.range] : Finite f.range := by
  let a : g.range → f.range := fun y => f.rangeRestrict y.property.choose
  apply Finite.of_surjective a
  rintro ⟨y,x,rfl⟩
  refine ⟨g.rangeRestrict x,Subtype.ext ?_⟩
  let z := (g.rangeRestrict x).property.choose
  have e : g z = g x := (g.rangeRestrict x).property.choose_spec
  change f z = f x
  exact inv_mul_eq_one.mp (by
    rw [← map_inv,← map_mul]
    exact h (by rw [MonoidHom.mem_ker,map_mul,map_inv,e,inv_mul_cancel]))

variable (P : LocalWD D B) (ρ : W →* B.G)
    (φ : W × SL →* B.G)
theorem inertia_from_words [IsTopologicalGroup W] (h : jointValue (J := B.J) ρ = jointValue P.r)
    (hd : ∀ a, φ (a,diagonal (D.half a)) = ρ a) (hb : BoundedWeil (B := B) φ) :
    Finite (inertiaImage ρ D.degree.ker) ∧
    IsOpen ((ρ.comp D.degree.ker.subtype).ker : Set D.degree.ker) := by
  have le : (P.r.comp D.degree.ker.subtype).ker ≤ (ρ.comp D.degree.ker.subtype).ker := by
    intro a ha
    apply identity_of_words ρ P.r h a.val ha
    have e := hd a.val
    have he : D.half a.val = 1 := halfNorm_inertia _ _ _ a
    rw [he,map_one] at e
    rw [← e]
    exact bounded_unit_span (weilAction φ) hb a.val
  have : Finite (P.r.comp D.degree.ker.subtype).range := P.inertiaFinite
  refine ⟨finite_range_of_smaller_kernel _ _ le,?_⟩
  exact Subgroup.isOpen_of_mem_nhds _ (g := 1)
    (Filter.mem_of_superset (P.inertiaSmooth.mem_nhds (Subgroup.one_mem _)) le)

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}

open Algebra Module.End
theorem eigen_span_ss {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A : End ℂ V) (h : Submodule.span ℂ {v | ∃ z : ℂ, A v = z • v} = ⊤) :
    A.IsSemisimple := by
  obtain ⟨N,hN,S,hS,hn,hs,he⟩ := exists_isNilpotent_isSemisimple (f := A)
  have hc : Commute S N := commute_of_mem_adjoin_singleton_of_commute hN
    ((commute_of_mem_adjoin_singleton_of_commute hS (Commute.refl A)).symm)
  suffices A = S by rwa [this]
  rw [← sub_eq_zero,← LinearMap.ker_eq_top,← top_le_iff,← h]
  apply Submodule.span_le.mpr
  rintro x ⟨z,hz⟩
  have e : x ∈ A.genEigenspace z ⊤ := eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.mpr hz)
  rw [he,add_comm,nil_shift_space hc hn hs] at e
  rw [SetLike.mem_coe,LinearMap.mem_ker,LinearMap.sub_apply,hz,mem_eigenspace_iff.mp e,sub_self]

theorem bounded_ss (φ : W × SL →* B.G) (hb : BoundedWeil (B := B) φ) (w : W) :
    (weilAction φ w).IsSemisimple := by
  apply eigen_span_ss
  apply top_unique
  rw [← show Submodule.span ℂ _ = ⊤ from bounded_unit_span (weilAction φ) hb w]
  exact Submodule.span_mono fun x ⟨z,_,e⟩ => ⟨z,e⟩

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}

open Reynolds Matrix.SpecialLinearGroup
variable (φ : W × SL →* B.G)
def RegularSlice : Prop :=
  ∀ v : Fin m → ℂ, ∀ l : (Fin m → ℂ) →ₗ[ℂ] ℂ, ∃ p : Poly, ∀ s,
    l ((φ (1,s)).val.val v) = MvPolynomial.eval (entries s) p

def axisRep : ℂˣ →* End ℂ (Fin m → ℂ) :=
  (wdValue φ).comp ((MonoidHom.inr W SL).comp diagonal)

theorem axis_entry (a : Coord) :
    (fun t : SplitPoints 1 ℂ => entries (diagonal (t 0)) a) ∈ weightSpan ℂ 1 := by
  have hd (t : ℂˣ) : diagonal t = diag2 (t : ℂ) (Units.ne_zero t) := rfl
  rcases a with ⟨i,j⟩
  fin_cases i <;> fin_cases j
  · apply Submodule.subset_span
    refine ⟨fun _ => 1,?_⟩
    funext t
    simp [weightCharacter,wtEval,entries,hd,diag2_coe]
  · simp [entries,hd,diag2_coe];exact (weightSpan ℂ 1).zero_mem
  · simp [entries,hd,diag2_coe];exact (weightSpan ℂ 1).zero_mem
  · apply Submodule.subset_span
    refine ⟨fun _ => -1,?_⟩
    funext t
    simp [weightCharacter,wtEval,entries,hd,diag2_coe]

theorem axis_span (hr : RegularSlice φ) (v : Fin m → ℂ) (l : Dual ℂ (Fin m → ℂ)) :
    (fun t : SplitPoints 1 ℂ => l (axisRep φ (t 0) v)) ∈ weightSpan ℂ 1 := by
  obtain ⟨p,hp⟩ := hr v l
  change (fun t : SplitPoints 1 ℂ => l ((φ (1,diagonal (t 0))).val.val v)) ∈ _
  simp_rw [hp]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C z =>
    simp only [MvPolynomial.eval_C]
    have e : (fun _ : SplitPoints 1 ℂ => z) = z • (1 : SplitPoints 1 ℂ → ℂ) := by ext; simp
    rw [e]
    exact Submodule.smul_mem _ z weightSpan.one
  | add p q hp hq =>
    simp only [map_add]
    exact Submodule.add_mem _ hp hq
  | mul_X p a hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact weightSpan.mul hp (axis_entry a)

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
open Reynolds
variable (φ : W × SL →* B.G)

theorem lattice_bound_scalar {f : SplitPoints 1 ℂ → ℂ} (h : f ∈ weightSpan ℂ 1) :
    ∃ c : ℝ, ∀ s, ‖f (lattice rotation s)‖ ≤ c := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a,rfl⟩ := hf
    exact ⟨1,fun s => (rotation_weight a s).le⟩
  | zero => exact ⟨0,fun _ => (norm_zero : ‖(0 : ℂ)‖ = 0).le⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨a,u⟩ := ha
    obtain ⟨b,v⟩ := hb
    exact ⟨a+b,fun s => (norm_add_le _ _).trans (add_le_add (u s) (v s))⟩
  | smul c f _ hf =>
    obtain ⟨a,u⟩ := hf
    refine ⟨‖c‖ * a,fun s => ?_⟩
    rw [Pi.smul_apply,norm_smul]
    exact mul_le_mul_of_nonneg_left (u s) (norm_nonneg _)

def rotationAction : Multiplicative (Weight 1) →* End ℂ (Fin m → ℂ) :=
  (axisRep φ).comp ((Pi.evalMonoidHom _ 0).comp (lattice rotation))

theorem rotation_span (hr : RegularSlice φ) : UnitSpan (axisRep φ rotation) := by
  have h : UniformEntries (rotationAction φ) := fun v l =>
    lattice_bound_scalar (axis_span φ hr v l)
  have e := bounded_unit_span _ h (Multiplicative.ofAdd (1 : Weight 1))
  change UnitSpan (axisRep φ (Reynolds.rotation ^ (1 : ℤ))) at e
  rwa [zpow_one] at e

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
open Reynolds
variable (φ : W × SL →* B.G)

theorem diagonal_ss (hr : RegularSlice φ) (a : ℂˣ) :
    (axisRep φ a).IsSemisimple := by
  apply eigen_span_ss
  apply top_unique
  rw [← show Submodule.span ℂ _ = ⊤ from rotation_span φ hr]
  apply Submodule.span_mono
  rintro x ⟨z,hz,hx⟩
  by_cases h : x = 0
  · exact ⟨0,by simp [h]⟩
  suffices he : axisRep φ a x ∈ Submodule.span ℂ ({x} : Set (Fin m → ℂ)) by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp he
    exact ⟨c,hc.symm⟩
  let S := Submodule.span ℂ ({x} : Set (Fin m → ℂ))
  change axisRep φ a x ∈ S
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := S),Submodule.mem_dualCoannihilator]
  intro l hl
  have ex := (Submodule.mem_dualAnnihilator l).mp hl x (Submodule.subset_span (Set.mem_singleton x))
  have e := lattice_dense Reynolds.rotation rotation_injective (axis_span φ hr x l)
    (fun s => norm_eq_zero.mp ((eigen_int_norm (axisRep φ) _ h hz hx (s.toAdd 0) l).trans
      (by rw [ex,norm_zero])))
  exact congrFun e (fun _ => a)

theorem limit_frobenius (hr : RegularSlice φ) (hb : BoundedWeil (B := B) φ)
    (w : W) (a : ℂˣ) : (wdValue φ (w,diagonal a)).IsSemisimple := by
  have hc : Commute (weilAction φ w) (axisRep φ a) :=
    (show Commute (w,(1 : SL)) ((1 : W),diagonal a) from by
      unfold Commute SemiconjBy; simp).map (wdValue φ)
  rw [show (w,diagonal a) = (w,(1 : SL)) * ((1 : W),diagonal a) by simp,map_mul]
  exact End.IsSemisimple.mul_of_commute hc (bounded_ss φ hb w) (diagonal_ss φ hr a)

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}

def JointApprox {X I : Type} (f : X → I → ℂ) (y : I → ℂ) : Prop :=
  ∀ s : Finset I, ∀ ε : ℝ, 0 < ε → ∃ x, ∀ i ∈ s, ‖f x i - y i‖ < ε

theorem joint_compact {X I : Type} [TopologicalSpace X] [CompactSpace X]
    (f : X → I → ℂ) (y : I → ℂ)
    (hc : ∀ i, Continuous (fun x => f x i)) (ha : JointApprox f y) :
    ∃ x, f x = y := by
  classical
  let R := {ε : ℝ // 0 < ε}
  let t := fun j : I × R => {x | ‖f x j.1 - y j.1‖ ≤ j.2.val}
  have closed (j) : IsClosed (t j) :=
    isClosed_le ((hc _).sub continuous_const).norm continuous_const
  have h (s : Finset (I × R)) : (Set.univ ∩ ⋂ i ∈ s, t i).Nonempty := by
    have he : ∃ ε : ℝ, 0 < ε ∧ ∀ j ∈ s, ε ≤ j.2.val := by
      induction s using Finset.induction_on with
      | empty => exact ⟨1,one_pos,by simp⟩
      | insert j s _ ih =>
        obtain ⟨ε,hε,h⟩ := ih
        refine ⟨min ε j.2.val,lt_min hε j.2.property,?_⟩
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl|k
        · exact min_le_right _ _
        exact (min_le_left _ _).trans (h i k)
    obtain ⟨ε,hε,le⟩ := he
    obtain ⟨x,hx⟩ := ha (s.image Prod.fst) ε hε
    refine ⟨x,Set.mem_univ _,Set.mem_iInter₂.mpr fun i hi => ?_⟩
    exact (hx i.1 (Finset.mem_image_of_mem _ hi)).le.trans (le i hi)
  obtain ⟨x,_,hx⟩ := isCompact_univ.inter_iInter_nonempty t closed h
  refine ⟨x,funext fun i => ?_⟩
  by_contra ne
  have e := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have he : ‖f x i - y i‖ ≤ ‖f x i - y i‖ / 2 :=
    Set.mem_iInter.mp hx (i,⟨_,half_pos e⟩)
  exact (not_lt.mpr he) (half_lt_self e)

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}

structure BoundedSlice (D : WeilFrame W) (B : DualFrame W (Fin m → ℂ)) where
  r : W →* B.G
  overAction : ∀ w, B.proj (r w) = B.action w
  N : End ℂ (Fin m → ℂ)
  tangent : Tangent B.J N
  covariance : ∀ w, conjMap (r w).val N = (D.half w : ℂ)^2 • N
  φ : W × SL →* B.G
  realizes : RealizesWD r D.half N φ
  inside : ∀ s, (φ (1,s)).val ∈ B.J
  algebraic : RegularSlice φ
  bounded : BoundedWeil (B := B) φ

theorem pure_of_slice [IsTopologicalGroup W] (P : LocalWD D B) (A : BoundedSlice D B)
    (he : jointValue (J := B.J) A.r = jointValue P.r) :
    ∃ Q : LocalWD D B, PureZero Q ∧ Q.r = A.r := by
  obtain ⟨hf,hs⟩ := inertia_from_words P A.r A.φ he A.realizes.1 A.bounded
  have hd : (A.r D.frob).val.val.IsSemisimple := by
    rw [← A.realizes.1]
    exact limit_frobenius A.φ A.algebraic A.bounded _ _
  obtain ⟨n,_,hn,_⟩ := A.realizes.2
  exact ⟨⟨A.r,A.overAction,hf,hs,hd,A.N,A.tangent,⟨n,hn⟩,A.covariance⟩,
    ⟨A.φ,⟨A.realizes,A.inside,A.algebraic⟩,A.bounded⟩,rfl⟩

variable {X : Type} [TopologicalSpace X] [CompactSpace X] (A : X → BoundedSlice D B)

def SliceContinuous : Prop :=
  ∀ w : W, ∀ l : Dual ℂ (End ℂ (Fin m → ℂ)),
    Continuous (fun x => l ((A x).r w).val.val)

omit [CompactSpace X] in
theorem word_continuous (hc : SliceContinuous A) (i : ExcursionWord W B.G B.J) :
    Continuous (fun x => jointValue (A x).r i) := by
  unfold jointValue tupleEval
  let f := fun (x : X) (b : Fin i.arity × Bool × Dual ℂ (End ℂ (Fin m → ℂ))) =>
    b.2.2 (if b.2.1 then ((A x).r (i.legs b.1)).val.val else (((A x).r (i.legs b.1)).val⁻¹).val)
  suffices h : Continuous f from (MvPolynomial.continuous_eval i.test).comp h
  apply continuous_pi
  rintro ⟨j,b,l⟩
  cases b
  · have h := hc (i.legs j)⁻¹ l
    simp only [map_inv] at h
    exact h
  exact hc (i.legs j) l

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}

open Conjectures.GeneralizedRamanujan
theorem pure_representative (P Q : LocalWD D B) (hq : PureZero Q)
    (g : B.G) (hg : g.val ∈ B.J) (e : ∀ w, g * Q.r w * g⁻¹ = P.r w) :
    ∃ Z : LocalWD D B, Z.r = P.r ∧ PureZero Z := by
  let Z : LocalWD D B := { P with
    N := conjMap g.val Q.N
    tangent := TangentConjugation _ B.J g.val (B.normal _ g.property) Q.N Q.tangent
    nilpotent := by
      obtain ⟨n,h⟩ := Q.nilpotent
      exact ⟨n,by rw [← conjugate_power,h,map_zero]⟩
    covariance := by
      intro w
      rw [← e]
      apply rebase_covariance g.val (Q.r w).val
      exact Q.covariance w }
  have h : Matches Q Z := ⟨g,hg,e,rfl⟩
  exact ⟨Z,rfl,(PureZeroTransport _ _ _ _ Q Z h).mp hq⟩

def CompactApproximation (P : LocalWD D B) : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (A : X → BoundedSlice D B),
    SliceContinuous A ∧
    JointApprox (fun x => jointValue (J := B.J) (A x).r) (jointValue P.r)

theorem compact_limit [IsTopologicalGroup W] (P : LocalWD D B) (ha : CompactApproximation P) :
    ∃ Q : LocalWD D B, PureZero Q ∧ jointValue (J := B.J) Q.r = jointValue P.r := by
  obtain ⟨X,_,_,A,hc,h⟩ := ha
  obtain ⟨x,hx⟩ := joint_compact _ _ (word_continuous A hc) h
  obtain ⟨Q,hq,he⟩ := pure_of_slice P (A x) hx
  exact ⟨Q,hq,by rw [he];exact hx⟩

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p}

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

theorem levi_compact_completion (P : LocalWD p.frame K.frame) (ha : CompactApproximation P) :
    ∃ Z : LocalWD p.frame K.frame, Z.r = P.r ∧ PureZero Z := by
  obtain ⟨Q,hq,he⟩ := compact_limit P ha
  obtain ⟨g,hg,e⟩ := levi_weil_compare K Q (levi_separation C p) P (fun b _ => congrFun he b)
  exact pure_representative P Q hq g hg e

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}

namespace ModelSpace
open Reynolds Matrix.SpecialLinearGroup
variable {X : Type} [TopologicalSpace X] [TopologicalSpace B.G]
  (K : Set B.G) (j : X → SL →* B.G)

def valid : Set (X × (W → K)) :=
  {a | (a.2 1).val = 1 ∧
    (∀ u v, (a.2 (u*v)).val = (a.2 u).val * (a.2 v).val) ∧
    (∀ w, B.proj (a.2 w).val = B.action w) ∧
    ∀ w s, (a.2 w).val * j a.1 s = j a.1 s * (a.2 w).val}

theorem closed_all {Y I : Type} [TopologicalSpace Y] {p : Y → I → Prop}
    (h : ∀ i, IsClosed {y | p y i}) : IsClosed {y | ∀ i, p y i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

theorem compact_valid [T2Space B.G] [IsTopologicalGroup B.G] [CompactSpace X]
    (hk : IsCompact K) (hj : ∀ s, Continuous fun x => j x s)
    (hp : ∀ w, IsClosed {g : B.G | B.proj g = B.action w}) :
    IsCompact (valid K j) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have b (w : W) : Continuous (fun a : X × (W → K) => (a.2 w).val) :=
    by fun_prop
  have c (s : SL) : Continuous (fun a : X × (W → K) => j a.1 s) :=
    (hj s).comp continuous_fst
  apply IsClosed.isCompact
  unfold valid
  simp only [Set.ofPred_and]
  refine (isClosed_eq (b 1) continuous_const).inter (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact closed_all fun u => closed_all fun v => isClosed_eq (b (u*v)) ((b u).mul (b v))
  · exact closed_all fun w => (hp w).preimage (b w)
  exact closed_all fun w => closed_all fun s =>
    isClosed_eq ((b w).mul (c s)) ((c s).mul (b w))

end ModelSpace
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}

namespace ModelSpace

variable {X : Type} 
  (K : Set B.G) (j : X → SL →* B.G)
variable (a : valid K j)

def product : W × SL →* B.G where
  toFun z := (a.val.2 z.1).val * j a.val.1 z.2
  map_one' := by change (a.val.2 1).val * j a.val.1 1 = 1; rw [a.property.1,map_one,mul_one]
  map_mul' := by
    rintro ⟨u,s⟩ ⟨v,t⟩
    simp only [Prod.mk_mul_mk,a.property.2.1,map_mul,mul_assoc]
    rw [← mul_assoc (j _ s),← a.property.2.2.2,mul_assoc]

theorem left_value (w : W) : product K j a (w,1) = (a.val.2 w).val := by
  change _ * j a.val.1 1 = _
  rw [map_one,mul_one]

theorem right_value (s : SL) : product K j a (1,s) = j a.val.1 s := by
  change (a.val.2 1).val * _ = _
  rw [a.property.1,one_mul]

theorem upper_cov (φ : W × SL →* B.G) (N : End ℂ (Fin m → ℂ))
    (hn : ∃ n : ℕ, 2 ≤ n ∧ N^n = 0 ∧ ∀ t, wdValue φ (1,upper t) = truncated n N t)
    (w : W) (z : ℂˣ) : conjMap (φ (w,diagonal z)).val N = (z : ℂ)^2 • N := by
  obtain ⟨n,_,he,h⟩ := hn
  have hv : Velocity (fun t => wdValue φ (1,upper t)) N := by
    simp_rw [h]
    exact truncVelocity _ _ he
  have eq (t : ℂ) : (w,diagonal z) * (1,upper t) * (w,diagonal z)⁻¹ =
      (1,upper ((z : ℂ)^2*t)) := by
    ext1
    · simp
    · simp [diagUpper]
  have hl := (Velocity.const (φ (w,diagonal z)).val.val).mul hv
  have hr := (hv.reparam (f := fun t => (z : ℂ)^2*t)
    (by simp) ((hasDerivAt_id' (0 : ℂ)).const_mul _)).mul (Velocity.const (φ (w,diagonal z)).val.val)
  have e := hl.unique (hr.congr (Filter.Eventually.of_forall fun t => by
    simpa only [map_mul] using! congrArg (wdValue φ) (mul_inv_eq_iff_eq_mul.mp (eq t))))
  simp only [zero_mul,add_zero,zero_add,mul_zero,mul_one] at e
  rw [conj_apply,e,mul_assoc,Units.mul_inv,mul_one]

end ModelSpace
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}

namespace ModelSpace
open Reynolds
variable {X : Type} [TopologicalSpace X] [TopologicalSpace B.G]
  (K : Set B.G) (j : X → SL →* B.G)
variable (a : valid K j)

structure Family (K : Set B.G) (j : X → SL →* B.G) where
  compact : IsCompact K
  cont : ∀ s, Continuous fun x => j x s
  fibers : ∀ w, IsClosed {g : B.G | B.proj g = B.action w}
  coeff : ∀ l : Dual ℂ (End ℂ (Fin m → ℂ)), Continuous (fun g : B.G => l g.val.val)
  N : X → End ℂ (Fin m → ℂ)
  tangent : ∀ x, Tangent B.J (N x)
  exp : ∀ x, ∃ n : ℕ, 2 ≤ n ∧ (N x)^n = 0 ∧
    ∀ t, (j x (Integration.upper t)).val.val = truncated n (N x) t
  inside : ∀ x s, (j x s).val ∈ B.J
  alg : ∀ x (v : Fin m → ℂ) (l : Dual ℂ (Fin m → ℂ)), ∃ p : Poly, ∀ s,
    l ((j x s).val.val v) = MvPolynomial.eval (entries s) p

variable (H : Family K j)
include H in
theorem product_bound : BoundedWeil (B := B) (product K j a) := by
  intro v l
  have hc : Continuous (fun g : B.G => ‖l (g.val.val v)‖) :=
    (H.coeff (l.comp (LinearMap.applyₗ (R := ℂ) v))).norm
  obtain ⟨c,h⟩ := H.compact.bddAbove_image hc.continuousOn
  refine ⟨c,fun w => ?_⟩
  rw [left_value]
  exact h ⟨_,(a.val.2 w).property,rfl⟩

def slice (D : WeilFrame W) : BoundedSlice D B :=
  have he : ∃ n : ℕ, 2 ≤ n ∧ H.N a.val.1 ^ n = 0 ∧
      ∀ t, wdValue (product K j a) (1,Integration.upper t) = truncated n (H.N a.val.1) t := by
    obtain ⟨n,hn,hz,h⟩ := H.exp a.val.1
    refine ⟨n,hn,hz,fun t => ?_⟩
    change (product K j a (1,Integration.upper t)).val.val = _
    rw [right_value,h]
  { r := (product K j a).comp ((MonoidHom.id W).prod (diagonal.comp D.half))
    overAction := by
      intro w
      let _ := B.groupDelta
      change B.proj ((a.val.2 w).val * j a.val.1 (diagonal (D.half w))) = _
      rw [map_mul,(B.kernel _).mpr (H.inside _ _),mul_one]
      exact a.property.2.2.1 w
    N := H.N a.val.1
    tangent := H.tangent _
    covariance := fun w => upper_cov (product K j a) (H.N a.val.1) he w (D.half w)
    φ := product K j a
    realizes := ⟨fun _ => rfl, he⟩
    inside := fun s => by rw [right_value]; exact H.inside _ _
    algebraic := by
      intro v l
      obtain ⟨p,h⟩ := H.alg a.val.1 v l
      exact ⟨p,fun s => by rw [right_value];exact h s⟩
    bounded := product_bound K j a H }

end ModelSpace
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}

namespace ModelSpace
open Reynolds
variable {X : Type} [TopologicalSpace X] [TopologicalSpace B.G]
  (K : Set B.G) (j : X → SL →* B.G)
variable (a : valid K j)

variable (H : Family K j)

theorem slice_continuous [IsTopologicalGroup B.G] (D : WeilFrame W) :
    SliceContinuous (fun u => slice K j u H D) := by
  intro w l
  have b : Continuous (fun u : valid K j => (u.val.2 w).val) :=
    continuous_subtype_val.comp ((continuous_apply w).comp (continuous_snd.comp continuous_subtype_val))
  have c := (H.cont (diagonal (D.half w))).comp (continuous_fst.comp
    (continuous_subtype_val (p := fun z => z ∈ valid K j)))
  exact (H.coeff l).comp (b.mul c)

end ModelSpace

open ModelSpace
def UniformFamily (D : WeilFrame W) (B : DualFrame W (Fin m → ℂ)) : Prop :=
  ∃ (_ : TopologicalSpace B.G) (_ : IsTopologicalGroup B.G) (_ : T2Space B.G)
    (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X)
    (K : Set B.G) (j : X → SL →* B.G) (H : Family K j),
    ∀ Q : LocalWD D B, PureZero Q → ∃ a : valid K j,
      jointValue (J := B.J) (slice K j a H D).r = jointValue Q.r

def PureApprox (P : LocalWD D B) : Prop :=
  JointApprox (fun Q : {Q : LocalWD D B // PureZero Q} =>
    jointValue (J := B.J) Q.val.r) (jointValue P.r)

theorem pure_approx_compact (P : LocalWD D B) (h : UniformFamily D B) (ha : PureApprox P) :
    CompactApproximation P := by
  obtain ⟨_,_,_,X,_,_,K,j,H,hu⟩ := h
  have hc := compact_valid K j H.compact H.cont H.fibers
  refine ⟨valid K j,inferInstance,isCompact_iff_compactSpace.mp hc,_,slice_continuous K j H D,?_⟩
  intro s ε he
  obtain ⟨Q,hq⟩ := ha s ε he
  obtain ⟨a,e⟩ := hu Q.val Q.property
  refine ⟨a,fun i hi => ?_⟩
  dsimp only
  rw [e]
  exact hq i hi

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}

namespace ModelSpace
open Reynolds
variable {X : Type} 
  (K : Set B.G) (j : X → SL →* B.G)
variable (a : valid K j)

theorem admits (D : WeilFrame W) (r : W →* B.G) (hr : ∀ w, B.proj (r w) = B.action w) (φ : W × SL →* B.G)
    (he : ∀ w, φ (w,diagonal (D.half w)) = r w)
    (hk : ∀ w, φ (w,1) ∈ K) (x : X) (hx : ∀ s, φ (1,s) = j x s) (hi : ∀ s, (j x s).val ∈ B.J) :
    ∃ u : valid K j, product K j u = φ := by
  let _ := B.groupDelta
  let a : X × (W → K) := (x,fun w => ⟨φ (w,1),hk w⟩)
  have h (w : W) (s : SL) : φ (w,1) * j x s = φ (w,s) := by
    rw [← hx,← map_mul];simp
  have ha : a ∈ valid K j := by
    refine ⟨φ.map_one,fun u v => ?_,fun w => ?_,fun w s => ?_⟩
    · change φ (u*v,1) = φ (u,1) * φ (v,1)
      rw [← map_mul];simp
    · change B.proj (φ (w,1)) = _
      have e := hr w
      rw [← he,← h,map_mul,(B.kernel _).mpr (hi _),mul_one] at e
      exact e
    change φ (w,1) * j x s = j x s * φ (w,1)
    rw [h,← hx,← map_mul];simp
  exact ⟨⟨a,ha⟩,MonoidHom.ext fun z => h z.1 z.2⟩

end ModelSpace
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}

namespace ModelSpace
open Reynolds
variable {X : Type} [TopologicalSpace X] [TopologicalSpace B.G]
  (K : Set B.G) (j : X → SL →* B.G)
variable (a : valid K j)

end ModelSpace
open ModelSpace
def SimultaneousModels (D : WeilFrame W) (B : DualFrame W (Fin m → ℂ)) : Prop :=
  ∃ (_ : TopologicalSpace B.G) (_ : IsTopologicalGroup B.G) (_ : T2Space B.G)
    (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X)
    (K : Set B.G) (j : X → SL →* B.G) (_ : Family K j),
    ∀ (Q : LocalWD D B) (φ : W × SL →* B.G), Completes Q φ → BoundedWeil (B := B) φ →
      ∃ (g : B.G) (x : X), g.val ∈ B.J ∧ (∀ w, g * φ (w,1) * g⁻¹ ∈ K) ∧
        ∀ s, g * φ (1,s) * g⁻¹ = j x s

theorem uniform_models (hm : SimultaneousModels D B) : UniformFamily D B := by
  obtain ⟨t,ht,h₂,X,tx,hx,K,j,H,h⟩ := hm
  refine ⟨t,ht,h₂,X,tx,hx,K,j,H,?_⟩
  rintro Q ⟨φ,hc,hb⟩
  obtain ⟨g,x,hg,hk,hj⟩ := h Q φ hc hb
  let _ := B.groupDelta
  let c := (MulAut.conj g).toMonoidHom
  have hr (w : W) : B.proj ((c.comp Q.r) w) = B.action w := by
    change B.proj (g * Q.r w * g⁻¹) = _
    rw [map_mul,map_mul,map_inv,(B.kernel _).mpr hg,Q.overAction,one_mul,inv_one,mul_one]
  have he (w : W) : (c.comp φ) (w,diagonal (D.half w)) = (c.comp Q.r) w := by
    rw [MonoidHom.comp_apply,hc.1.1];rfl
  obtain ⟨u,hu⟩ := admits K j D (c.comp Q.r) hr (c.comp φ) he hk x hj (H.inside x)
  refine ⟨u,(jointValue_conj Q.r (slice K j u H D).r g hg ?_).symm⟩
  intro w
  change (c.comp Q.r) w = product K j u (w,diagonal (D.half w))
  rw [hu,he]

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p}

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

def LeviModels (C : PinnedAction D) (p : PlaceLift v) : Prop :=
  ∀ (R : StandardLevi (G.group.localPoints v) r) (K : DualLeviAt C p R),
    SimultaneousModels p.frame K.frame

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

variable [TopologicalSpace (End ℂ (Fin m → ℂ))ˣ] (hc : ∀ l : Dual ℂ (End ℂ (Fin m → ℂ)), Continuous fun u : (End ℂ (Fin m → ℂ))ˣ => l u.val)
include hc in
theorem closed_neutral (B : DualFrame W (Fin m → ℂ)) : IsClosed (B.J : Set (End ℂ (Fin m → ℂ))ˣ) := by
  have h : (B.J : Set (End ℂ (Fin m → ℂ))ˣ) = {u | ∀ p : MatrixTest (Fin m → ℂ), Vanishes B.J p → test p u.val = 0} :=
    Set.ext fun u => ⟨fun hu p hp => hp u hu,B.closed u⟩
  rw [h]
  apply ModelSpace.closed_all
  intro p
  by_cases hp : Vanishes B.J p
  · simp only [hp,true_implies]
    exact isClosed_eq ((MvPolynomial.continuous_eval p).comp (continuous_pi hc)) continuous_const
  simp [hp]

include hc in
theorem closed_fiber [IsTopologicalGroup (End ℂ (Fin m → ℂ))ˣ] (B : DualFrame W (Fin m → ℂ)) (w : W) :
    IsClosed {g : B.G | B.proj g = B.action w} := by
  let _ := B.groupDelta
  by_cases h : ∃ x : B.G, B.proj x = B.action w
  · obtain ⟨x,hx⟩ := h
    have e : {g : B.G | B.proj g = B.action w} =
        (fun g : B.G => g.val * x.val⁻¹) ⁻¹' (B.J : Set (End ℂ (Fin m → ℂ))ˣ) := by
      ext g
      change B.proj g = B.action w ↔ (g*x⁻¹).val ∈ B.J
      rw [← B.kernel,map_mul,map_inv,mul_inv_eq_one,hx]
    rw [e]
    exact (closed_neutral hc B).preimage (continuous_subtype_val.mul continuous_const)
  push Not at h
  simp [h]

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

structure Kind (m : ℕ) where
  f : SL →* (End ℂ (Fin m → ℂ))ˣ
  N : (End ℂ (Fin m → ℂ))
  exp : ∃ n : ℕ, 2 ≤ n ∧ N ^ n = 0 ∧
    ∀ t, (f (upper t)).val = truncated n N t
  regular : ∀ (v : (Fin m → ℂ)) (l : Dual ℂ (Fin m → ℂ)), ∃ p : Poly, ∀ s,
    l ((f s).val v) = MvPolynomial.eval (entries s) p

variable (k : Kind m) (u : (End ℂ (Fin m → ℂ))ˣ)
def orbitMap : SL →* (End ℂ (Fin m → ℂ))ˣ := (MulAut.conj u).toMonoidHom.comp k.f

theorem orbit_exp : ∃ n : ℕ, 2 ≤ n ∧ (conjMap u k.N) ^ n = 0 ∧
    ∀ t, (orbitMap k u (upper t)).val = truncated n (conjMap u k.N) t := by
  obtain ⟨n,hn,hz,h⟩ := k.exp
  refine ⟨n,hn,by rw [← conjugate_power,hz,map_zero],fun t => ?_⟩
  change conjMap u (k.f (upper t)).val = _
  rw [h,conjugate_truncated]

theorem orbit_regular (v : (Fin m → ℂ)) (l : Dual ℂ (Fin m → ℂ)) : ∃ p : Poly, ∀ s,
    l ((orbitMap k u s).val v) = MvPolynomial.eval (entries s) p :=
  k.regular ((u⁻¹).val v) (l.comp u.val)

theorem orbit_tangent (J : Subgroup (End ℂ (Fin m → ℂ))ˣ) (h : ∀ s, orbitMap k u s ∈ J) :
    Tangent J (conjMap u k.N) := by
  obtain ⟨n,hn,hz,e⟩ := orbit_exp k u
  apply UniCurve.velocity_tangent (fun t => orbitMap k u (upper t)) (fun t => h _)
  · rw [e,truncated_zero_time n hn]
  simp_rw [e]
  exact truncVelocity _ _ hz

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

def op (m : ℕ) : (End ℂ (Fin m → ℂ)) →* ((Fin m → ℂ) →L[ℂ] (Fin m → ℂ)) where
  toFun := LinearMap.toContinuousLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

def GLop (m : ℕ) := Units.map (op m)
abbrev analytic (m : ℕ) : TopologicalSpace (End ℂ (Fin m → ℂ))ˣ :=
  TopologicalSpace.induced (GLop m) inferInstance
local instance (d : ℕ) : TopologicalSpace (End ℂ (Fin d → ℂ))ˣ := analytic d

theorem embedding (m : ℕ) : Topology.IsEmbedding (GLop m) := by
  refine ⟨Topology.IsInducing.induced _,fun x y e => Units.ext ?_⟩
  exact congrArg (fun g : ((Fin m → ℂ) →L[ℂ] (Fin m → ℂ))ˣ => g.val.toLinearMap) e

local instance analytic_group : IsTopologicalGroup (End ℂ (Fin m → ℂ))ˣ := isTopologicalGroup_induced (GLop m)
local instance analytic_t2 : T2Space (End ℂ (Fin m → ℂ))ˣ := (embedding m).t2Space

theorem analytic_coeff (l : Dual ℂ (End ℂ (Fin m → ℂ))) : Continuous fun u : (End ℂ (Fin m → ℂ))ˣ => l u.val := by
  let e : (End ℂ (Fin m → ℂ)) ≃ₗ[ℂ] ((Fin m → ℂ) →L[ℂ] (Fin m → ℂ)) := LinearMap.toContinuousLinearMap
  exact (l.comp e.symm.toLinearMap).continuous_of_finiteDimensional.comp
    (Units.continuous_val.comp (embedding m).continuous)

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels
local instance (d : ℕ) : TopologicalSpace (End ℂ (Fin d → ℂ))ˣ := analytic d
local instance (d : ℕ) : IsTopologicalGroup (End ℂ (Fin d → ℂ))ˣ := analytic_group
local instance (d : ℕ) : T2Space (End ℂ (Fin d → ℂ))ˣ := analytic_t2

theorem closed_op (m : ℕ) : Topology.IsClosedEmbedding (GLop m) := by
  have h : Function.Surjective (GLop m) := by
    intro x
    refine ⟨⟨x.val.toLinearMap,x.inv.toLinearMap,?_,?_⟩,rfl⟩
    · exact congrArg ContinuousLinearMap.toLinearMap x.val_inv
    exact congrArg ContinuousLinearMap.toLinearMap x.inv_val
  exact ⟨embedding m,by rw [h.range_eq];exact isClosed_univ⟩

def ball (m : ℕ) (R : ℝ) : Set (End ℂ (Fin m → ℂ))ˣ :=
  {u | ‖(GLop m u).val‖ ≤ R ∧ ‖(GLop m u).inv‖ ≤ R}

theorem compact_ball (m : ℕ) (R : ℝ) : IsCompact (ball m R) := by
  let S := Metric.closedBall (0 : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ)) R
  have hs : IsCompact S := isCompact_closedBall _ _
  have hc := (closed_op m).isCompact_preimage
    (Units.isClosedEmbedding_embedProduct.isCompact_preimage
      (hs.prod (hs.image MulOpposite.continuous_op)))
  convert hc using 1
  ext u
  change _ ↔ (GLop m u).val ∈ S ∧ MulOpposite.op (GLop m u).inv ∈ MulOpposite.op '' S
  have e (x : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ)) : MulOpposite.op x ∈ MulOpposite.op '' S ↔ x ∈ S := by
    constructor
    · rintro ⟨y,hy,h⟩
      exact MulOpposite.op_injective h ▸ hy
    exact fun h => ⟨_,h,rfl⟩
  rw [e]
  simp [S,ball,Metric.mem_closedBall]

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels
local instance (d : ℕ) : TopologicalSpace (End ℂ (Fin d → ℂ))ˣ := analytic d
local instance (d : ℕ) : IsTopologicalGroup (End ℂ (Fin d → ℂ))ˣ := analytic_group
local instance (d : ℕ) : T2Space (End ℂ (Fin d → ℂ))ˣ := analytic_t2

theorem group_closed (B : DualFrame W (Fin m → ℂ)) : IsClosed (B.G : Set (End ℂ (Fin m → ℂ))ˣ) := by
  let _ := B.groupDelta
  let _ := B.finiteDelta
  let t : Set.range B.proj → B.G := fun d => d.property.choose
  have ht (d : Set.range B.proj) : B.proj (t d) = d.val := d.property.choose_spec
  have e : (B.G : Set (End ℂ (Fin m → ℂ))ˣ) =
      ⋃ d : Set.range B.proj, (fun u : (End ℂ (Fin m → ℂ))ˣ => u * (t d).val⁻¹) ⁻¹' (B.J : Set (End ℂ (Fin m → ℂ))ˣ) := by
    ext u
    rw [Set.mem_iUnion]
    constructor
    · intro hu
      let x : B.G := ⟨u,hu⟩
      let d : Set.range B.proj := ⟨B.proj x,x,rfl⟩
      refine ⟨d,?_⟩
      change (x * (t d)⁻¹).val ∈ B.J
      rw [← B.kernel,map_mul,map_inv,ht]
      exact mul_inv_cancel _
    rintro ⟨d,hd⟩
    have h : u * (t d).val⁻¹ ∈ B.G := B.sub hd
    simpa using B.G.mul_mem h (t d).property
  rw [e]
  exact isClosed_iUnion_of_finite fun d => (closed_neutral analytic_coeff B).preimage
    (continuous_id.mul continuous_const)

theorem compact_cut (B : DualFrame W (Fin m → ℂ)) (R : ℝ) :
    IsCompact {u : B.G | u.val ∈ ball m R} :=
  (group_closed B).isClosedEmbedding_subtypeVal.isCompact_preimage (compact_ball m R)

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

def compactRank : Set SL := {s | s.val.conjTranspose * s.val = 1}

def UniformBound (D : WeilFrame W) (B : DualFrame W (Fin m → ℂ)) : Prop :=
  ∃ R : ℝ, ∀ (Q : LocalWD D B) (φ : W × SL →* B.G), Completes Q φ →
    BoundedWeil (B := B) φ → ∃ g : B.G, g.val ∈ B.J ∧
    (∀ w, ‖(GLop m (g * φ (w,1) * g⁻¹).val).val‖ ≤ R) ∧
    ∀ s ∈ compactRank, ‖(GLop m (g * φ (1,s) * g⁻¹).val).val‖ ≤ R

def RankBound (m : ℕ) : Prop :=
  ∀ R : ℝ, ∃ (S : ℝ) (n : ℕ) (k : Fin n → Kind m),
    ∀ f : Kind m, (∀ s ∈ compactRank, ‖(GLop m (f.f s)).val‖ ≤ R) →
      ∃ (i : Fin n) (u : (End ℂ (Fin m → ℂ))ˣ), u ∈ ball m S ∧ ∀ s, f.f s = orbitMap (k i) u s

def baseKind (Q : LocalWD D B) (φ : W × SL →* B.G) (h : Completes Q φ) :
    Kind m where
  f := B.G.subtype.comp (φ.comp (MonoidHom.inr W SL))
  N := Q.N
  exp := h.1.2
  regular := h.2.2

def shifted (k : Kind m) (u : (End ℂ (Fin m → ℂ))ˣ) : Kind m where
  f := orbitMap k u
  N := conjMap u k.N
  exp := orbit_exp k u
  regular := orbit_regular k u

theorem in_ball (R : ℝ) (φ : W × SL →* B.G) (g : B.G)
    (h : ∀ w, ‖(GLop m (g * φ (w,1) * g⁻¹).val).val‖ ≤ R) (w : W) :
    (g * φ (w,1) * g⁻¹).val ∈ ball m R := by
  refine ⟨h w,?_⟩
  change ‖((GLop m (g * φ (w,1) * g⁻¹).val)⁻¹).val‖ ≤ R
  rw [← map_inv,← Subgroup.coe_inv,mul_inv_rev,mul_inv_rev,inv_inv,← map_inv]
  simpa [mul_assoc] using h w⁻¹

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p}

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

open AmbientModels
def LeviBound (C : PinnedAction D) (p : PlaceLift v) : Prop :=
  ∀ (R : StandardLevi (G.group.localPoints v) r) (K : DualLeviAt C p R),
    UniformBound p.frame K.frame

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

theorem degree_nil (k : Kind m) : k.N ^ (m+2) = 0 := by
  obtain ⟨n,_,h,_⟩ := k.exp
  have e := End.ker_pow_le_ker_pow_finrank k.N n
  rw [LinearMap.ker_eq_top.mpr h,top_le_iff,LinearMap.ker_eq_top] at e
  simp only [finrank_pi,Fintype.card_fin] at e
  exact pow_eq_zero_of_le (by omega : m ≤ m+2) e

theorem fixed_exp (k : Kind m) (t : ℂ) :
    (k.f (upper t)).val = truncated (m+2) k.N t := by
  obtain ⟨n,_,hz,h⟩ := k.exp
  exact (h t).trans (trunc_length _ hz (degree_nil k) t)

def ev (m : ℕ) : SL →* (Kind m → (End ℂ (Fin m → ℂ))) where
  toFun s k := (k.f s).val
  map_one' := by funext k; simp
  map_mul' x y := by funext k; simp

def lowPowers (m : ℕ) : Submodule ℂ (Kind m → (End ℂ (Fin m → ℂ))) :=
  Submodule.span ℂ (Set.range (fun i : Fin (m+2) => fun k : Kind m => k.N ^ i.val))

theorem upper_mem (m : ℕ) (t : ℂ) : ev m (upper t) ∈ lowPowers m := by
  have e : ev m (upper t) = ∑ i ∈ Finset.range (m+2),
      (t^i / (i.factorial : ℂ)) • (fun k : Kind m => k.N ^ i) := by
    funext k
    simp only [Finset.sum_apply,Pi.smul_apply]
    exact fixed_exp k t
  rw [e]
  apply Submodule.sum_mem
  intro i hi
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,Finset.mem_range.mp hi⟩,rfl⟩)

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3
