import Mathlib
/- Jihao Liu, Global Langlands functoriality over function fields,
liuxiv:2612.0205v1, Theorem 6.3(1), pp. 109–115, especially pp. 111–112.
Transport on the orbit, finite kernel errors, finite-index restriction,
algebraic projection in characteristic zero and the weight filtration. -/

namespace EAF
variable {Γ B E I C : Type} [Group Γ] [Group B] [Group E] [Group C]
lemma small {T S : Set E} (h : T.Finite) (hf : ∀ x ∈ S, ∀ y ∈ S, x*y⁻¹ ∈ T) : S.Finite := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨y,hy⟩
  · exact Set.finite_empty
  exact (h.image (· * y)).subset fun x hx => ⟨_,hf x hx y hy,inv_mul_cancel_right x y⟩
lemma fixedSmall {σ : Γ →* B} {Z : Subgroup B} {f : E →* B} {r : Γ →* MulAut E}
    (hf : ∀ γ x, f (r γ x) = σ γ * f x * (σ γ)⁻¹)
    (hz : Set.Finite {x : E | f x ∈ Z})
    (hc : ∃ L : Finset B, ∀ x : E, ((∀ γ, Commute (f x) (σ γ)) →
          ∃ y ∈ L, f x * y⁻¹ ∈ Z)) :
    Set.Finite {x : E | ∀ γ, r γ x=x} := by
  obtain ⟨L,hL⟩ := hc
  have ht (b : B) : Set.Finite {x : E | f x*b⁻¹ ∈ Z} := by
    apply small hz
    intro x hx y hy
    change f (x*y⁻¹) ∈ Z
    have hh := Z.mul_mem (show f x*b⁻¹ ∈ Z from hx) (Z.inv_mem (show f y*b⁻¹ ∈ Z from hy))
    simpa [mul_assoc] using hh
  refine (L.finite_toSet.biUnion (t:=fun b => {x : E | f x*b⁻¹ ∈ Z}) (fun b _ => ht b)).subset ?_
  intro x hx
  have hh (γ : Γ) : Commute (f x) (σ γ) := by
    have he := hf γ x
    rw [hx γ] at he
    exact eq_mul_inv_iff_mul_eq.mp he
  obtain ⟨b,hb,he⟩ := hL x hh
  exact Set.mem_biUnion hb he
lemma errors {Q : E →* (I → C)} {r : Γ →* MulAut E}
    (hk : Set.Finite (Q.ker : Set E))
    (ht : Set.Finite {x : E | ∀ γ, r γ x=x})
    (hF : ∃ F : Finset Γ, ∀ x : E, ((∀ γ ∈ F, r γ x = x) → ∀ γ, r γ x = x)) :
    Set.Finite {x : E | ∀ γ, Q (r γ x)=Q x} := by
  obtain ⟨F,hF⟩ := hF
  letI : Finite ↥Q.ker := Set.finite_coe_iff.mpr hk
  classical
  letI : Fintype ↥Q.ker := Fintype.ofFinite _
  let S := fun v : ↥F → ↥Q.ker => {x : E | ∀ γ : ↥F, x⁻¹ * r γ.val x = (v γ).val}
  have hS (v : ↥F → ↥Q.ker) : (S v).Finite := by
    apply small ht
    intro x hx y hy
    apply hF
    intro γ hγ
    have he := (hx ⟨γ,hγ⟩).trans (hy ⟨γ,hγ⟩).symm
    have hg : r γ x = x*(y⁻¹*r γ y) := inv_mul_eq_iff_eq_mul.mp he
    rw [map_mul,map_inv,hg];group
  refine (Set.finite_iUnion hS).subset ?_
  intro x hx
  exact Set.mem_iUnion.mpr ⟨fun g => ⟨x⁻¹*r g.val x,by
    rw [MonoidHom.mem_ker,map_mul,map_inv,hx g.val,inv_mul_cancel]⟩,fun _ => rfl⟩
lemma transport {a : Γ →* Equiv.Perm I} {o : I} {H : Subgroup C}
    {Q : E →* (I → C)} {u : Γ → I → C} {G : Subgroup Γ}
    {δ : ↥G →* C} {r : Γ →* MulAut E}
    (hn : H.Normal) (hst : ∀ γ, (γ ∈ G ↔ a γ o = o))
    (ho : ∀ i, ∃ γ, a γ o = i)
    (hu : ∀ g h i, u (g*h) i = u g (a h i) * u h i)
    (hd : ∀ g : ↥G, δ g = u g o)
    (hq : ∀ γ x i, Q (r γ x) (a γ i) = u γ i * Q x i * (u γ i)⁻¹)
    (hs : ∀ h : I → C, ((∀ i, h i ∈ H) → ∃ x : E, Q x = h))
    (ht : Set.Finite {x : E | ∀ γ, Q (r γ x)=Q x}) :
    Set.Finite {x : C | x ∈ H ∧ ∀ g, Commute x (δ g)} := by
  classical
  choose t ht' using ho
  refine (ht.image (fun x => Q x o)).subset ?_
  rintro x ⟨hx,hc⟩
  let b (i : I) := u (t i) o*x*(u (t i) o)⁻¹
  have hb (i : I) (g : Γ) (hg : a g o=i) : b i=u g o*x*(u g o)⁻¹ := by
    let d := g⁻¹*t i
    have he : g*d=t i := mul_inv_cancel_left _ _
    have ha : a d o=o := by
      apply (a g).injective
      rw [← Equiv.Perm.mul_apply,← map_mul,he,ht',hg]
    have hh := (hc ⟨d,(hst d).mpr ha⟩).eq
    rw [hd] at hh
    change x*u d o=u d o*x at hh
    unfold b
    rw [← he,hu,ha,mul_assoc (u g o) (u d o) x,← hh];group
  obtain ⟨y,hy⟩ := hs b (fun i => hn.conj_mem _ hx _)
  refine ⟨y,?_,?_⟩
  · intro γ
    funext i
    obtain ⟨j,rfl⟩ := (a γ).surjective i
    rw [hq,hy,hb (a γ j) (γ*t j) (by rw [map_mul,Equiv.Perm.mul_apply,ht']),hu,ht']
    unfold b;group
  · change Q y o=x
    rw [hy,hb o 1 (by simp)]
    have he := hu 1 1 o
    simp at he
    simp [he]
end EAF

namespace EAF
variable {Γ k : Type} [Group Γ] [Field k] {m : ℕ}
abbrev Mat (k : Type) (m : ℕ) := Matrix (Fin m) (Fin m) k
abbrev Vec (k : Type) (m : ℕ) := Fin m → k
abbrev Space (k : Type) [Field k] (m : ℕ) := Submodule k (Vec k m)
def stab (b : Γ →* Mat k m) (J : Subgroup Γ) (U : Space k m) :=
  ∀ g ∈ J, ∀ x ∈ U, (b g).mulVec x ∈ U
def semi (b : Γ →* Mat k m) :=
  ∀ U : Space k m, (∀ g, ∀ x ∈ U, (b g).mulVec x ∈ U) →
    ∃ L : Space k m, (∀ g, ∀ x ∈ L, (b g).mulVec x ∈ L) ∧ IsCompl U L
variable (b : Γ →* Mat k m) (J : Subgroup Γ)
def maximal (U : Space k m) :=
  stab b J U ∧ U≠⊤ ∧ ∀ V, stab b J V → U < V → V=⊤
def radical := sInf {U | maximal b J U}
def pull (g : Γ) : Space k m ≃o Space k m where
  toFun U := U.comap (Matrix.toLin' (b g))
  invFun U := U.comap (Matrix.toLin' (b g⁻¹))
  left_inv U := by
    ext x; simp [Matrix.mulVec_mulVec,← map_mul]
  right_inv U := by
    ext x; simp [Matrix.mulVec_mulVec,← map_mul]
  map_rel_iff' := by
    intro U V
    constructor
    · intro hv x hx
      have he := @hv ((b g⁻¹).mulVec x) (by
        simpa [Matrix.mulVec_mulVec,← map_mul] using hx)
      simpa [Matrix.mulVec_mulVec,← map_mul] using he
    · exact Submodule.comap_mono
variable [J.Normal]
lemma stabPull {U : Space k m} (h : stab b J U) (g : Γ) : stab b J (pull b g U) := by
  intro d hd x hx
  change (b g).mulVec ((b d).mulVec x) ∈ U
  have hn := h _ (Subgroup.Normal.conj_mem d hd g) _ hx
  simpa only [Matrix.toLin'_apply,Matrix.mulVec_mulVec,← map_mul,inv_mul_cancel_right] using hn
lemma radicalStable (g : Γ) (x : Vec k m) (hx : x ∈ radical b J) :
    (b g).mulVec x ∈ radical b J := by
  refine Submodule.mem_sInf.mpr ?_
  rintro U ⟨hu,ht,hm⟩
  change x ∈ pull b g U
  refine Submodule.mem_sInf.mp hx _ ⟨stabPull b J hu g,?_,?_⟩
  · exact fun h => ht ((pull b g).injective (h.trans (map_top _).symm))
  · intro V hv hlt
    have he := hm ((pull b g).symm V) (stabPull b J hv g⁻¹)
      ((pull b g).lt_symm_apply.mpr hlt)
    exact (pull b g).symm.injective (he.trans (map_top _).symm)
omit [J.Normal] in
lemma maximalOver {L : Space k m} (hl : stab b J L) (ht : L≠⊤) :
    ∃ M, maximal b J M ∧ L ≤ M := by
  let S := {U : Space k m | stab b J U ∧ U≠⊤ ∧ L ≤ U}
  have hw : WellFoundedGT (Space k m) := IsNoetherian.wf inferInstance
  obtain ⟨M,⟨hm,hn,he⟩,hh⟩ := hw.has_min S ⟨L,hl,ht,le_rfl⟩
  refine ⟨M,⟨hm,hn,?_⟩,he⟩
  intro V hv hlt
  by_contra hne
  exact hh V ⟨hv,hne,he.trans hlt.le⟩ hlt
lemma radBot (hs : semi b) : radical b J = ⊥ := by
  obtain ⟨L,hl,hc⟩ := hs _ (radicalStable b J)
  by_cases h : L=⊤
  · simpa [h] using hc.inf_eq_bot
  obtain ⟨M,hm,he⟩ := maximalOver b J (L:=L) (fun g _ => hl g) h
  have ht : radical b J ≤ M := sInf_le hm
  exact (hm.2.1 (top_unique (hc.sup_eq_top ▸ sup_le ht he))).elim
omit [J.Normal] in
lemma plusStable {U V : Space k m} (hu : stab b J U) (hv : stab b J V) : stab b J (U ⊔ V) := by
  intro g hg x hx
  obtain ⟨a,ha,c,hc,rfl⟩ := Submodule.mem_sup.mp hx
  exact Submodule.mem_sup.mpr ⟨_,hu g hg a ha,_,hv g hg c hc,(Matrix.mulVec_add ..).symm⟩
omit [J.Normal] in
lemma meetStable {U V : Space k m} (hu : stab b J U) (hv : stab b J V) : stab b J (U ⊓ V) :=
  fun g hg x hx => ⟨hu g hg x hx.1,hv g hg x hx.2⟩
lemma normalSplit (hs : semi b) (U : Space k m) (hu : stab b J U) :
    ∃ L, stab b J L ∧ IsCompl U L := by
  let S := {L : Space k m | stab b J L ∧ U ⊔ L = ⊤}
  obtain ⟨L,⟨hl,he⟩,hm⟩ := (measure (fun W : Space k m => Module.finrank k ↥W)).wf.has_min
    S ⟨⊤,fun _ _ _ _ => Submodule.mem_top,sup_top_eq _⟩
  refine ⟨L,hl,⟨disjoint_iff.mpr ?_,codisjoint_iff.mpr he⟩⟩
  rw [← radBot b J hs]
  apply le_antisymm _ (by rw [radBot b J hs];exact bot_le)
  apply le_sInf
  rintro M ⟨hM,_,hmax⟩
  by_contra hn
  have ht := hmax (M ⊔ U ⊓ L) (plusStable b J hM (meetStable b J hu hl))
    (lt_of_le_of_ne le_sup_left fun heq => hn (heq.symm ▸ le_sup_right))
  have hl' : L ⊓ M ⊔ U ⊓ L = L := by rw [inf_sup_assoc_of_le M inf_le_right,ht,inf_top_eq]
  have hh : U ⊔ L ⊓ M = ⊤ := by
    apply top_unique
    rw [← he]
    exact sup_le le_sup_left (by
      calc
        L = L ⊓ M ⊔ U ⊓ L := hl'.symm
        _ ≤ _ := sup_le le_sup_right (le_trans inf_le_left le_sup_left))
  exact hm _ ⟨meetStable b J hl hM,hh⟩ (Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne inf_le_left fun h => hn (le_trans inf_le_right (h ▸ inf_le_right))))
end EAF

namespace EAF
variable {Γ k I : Type} [Group Γ] [Field k] {m : ℕ}
  (b : Γ →* Mat k m) (a : Γ →* Equiv.Perm I)
lemma projectionComm {J : Subgroup Γ} {U L : Space k m} (hu : stab b J U)
    (hl : stab b J L) (hc : IsCompl U L) (g : Γ) (hg : g∈J) (x : Vec k m) :
    U.projection L hc ((b g).mulVec x) = (b g).mulVec (U.projection L hc x) := by
  obtain ⟨u,h1,v,h2,rfl⟩ := Submodule.mem_sup.mp
    (show x ∈ U ⊔ L from hc.sup_eq_top.symm ▸ Submodule.mem_top)
  have hP (x) (hx : x ∈ U) : U.projection L hc x=x :=
    Submodule.projection_apply_left hc ⟨x,hx⟩
  have hQ (y) (hy : y ∈ L) : U.projection L hc y=0 :=
    Submodule.projection_apply_right hc ⟨y,hy⟩
  rw [Matrix.mulVec_add,map_add,hP _ (hu g hg _ h1),hQ _ (hl g hg _ h2),map_add,
    hP _ h1,hQ _ h2,add_zero,add_zero]
def conjug (p : Vec k m →ₗ[k] Vec k m) (g : Γ) :=
  (Matrix.toLin' (b g)).comp (p.comp (Matrix.toLin' (b g⁻¹)))
lemma conjug_apply (p : Vec k m →ₗ[k] Vec k m) (g : Γ) (x : Vec k m) :
    conjug b p g x=(b g).mulVec (p ((b g⁻¹).mulVec x)) := rfl
lemma conjug_same (p : Vec k m →ₗ[k] Vec k m)
    (hp : ∀ g ∈ a.ker, ∀ x, p ((b g).mulVec x)=(b g).mulVec (p x))
    {g h : Γ} (he : a g=a h) : conjug b p g = conjug b p h := by
  have ht : h⁻¹*g ∈ a.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,he,inv_mul_cancel]
  apply LinearMap.ext;intro x
  rw [conjug_apply,conjug_apply]
  have hh := hp _ ht ((b g⁻¹).mulVec x)
  rw [Matrix.mulVec_mulVec,← map_mul,mul_inv_cancel_right] at hh
  rw [hh,Matrix.mulVec_mulVec,← map_mul,mul_inv_cancel_left]
lemma conjug_action (p : Vec k m →ₗ[k] Vec k m) (g h : Γ) (x : Vec k m) :
    conjug b p (g*h) ((b g).mulVec x)=(b g).mulVec (conjug b p h x) := by
  rw [conjug_apply,conjug_apply,Matrix.mulVec_mulVec,← map_mul,mul_inv_rev,
    inv_mul_cancel_right,Matrix.mulVec_mulVec,← map_mul]
variable [CharZero k] [Finite I]
include a in
lemma average (G : Subgroup Γ) (hG : a.ker ≤ G) (U : Space k m) (hu : stab b G U)
    (L : Space k m) (hl : stab b a.ker L) (hc : IsCompl U L) :
    ∃ N, stab b G N ∧ IsCompl U N := by
  classical
  let d := a.comp G.subtype
  letI : Fintype I := Fintype.ofFinite _
  letI : Fintype d.range := Fintype.ofFinite _
  have ht (i : d.range) : ∃ g : ↥G, d g=i.val := i.property
  choose t he using ht
  let p := U.projection L hc
  have hp : ∀ g ∈ a.ker, ∀ x, p ((b g).mulVec x)=(b g).mulVec (p x) :=
    projectionComm b (fun g hg => hu g (hG hg)) hl hc
  let f := fun i : d.range => conjug b p (t i).val
  let P := ∑ i, f i
  let c : k := Fintype.card d.range
  have hn : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hP (x : Vec k m) : P x ∈ U := by
    rw [show P=∑ i,f i from rfl,LinearMap.sum_apply]
    exact U.sum_mem fun i _ => hu _ (t i).property _ (Submodule.projection_apply_mem hc _)
  have hU (x : Vec k m) (hx : x∈U) : P x=c • x := by
    have h (i : d.range) : f i x=x := by
      have hu' := hu _ (G.inv_mem (t i).property) _ hx
      have hq : p ((b (t i).val⁻¹).mulVec x)=(b (t i).val⁻¹).mulVec x :=
        Submodule.projection_apply_left hc ⟨_,hu'⟩
      rw [show f i=conjug b p (t i).val from rfl,conjug_apply,hq,Matrix.mulVec_mulVec,
        ← map_mul,mul_inv_cancel,map_one,Matrix.one_mulVec]
    simp only [P,LinearMap.sum_apply,h,c,Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]
  have hcom (g : ↥G) (x : Vec k m) : P ((b g.val).mulVec x)=(b g.val).mulVec (P x) := by
    let j : d.range := ⟨d g,g,rfl⟩
    rw [show P=∑ i,f i from rfl,LinearMap.sum_apply,LinearMap.sum_apply,
      ← Equiv.sum_comp (Equiv.mulLeft j) (fun i => f i ((b g.val).mulVec x))]
    change _ = Matrix.toLin' (b g.val) _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hh : a (t (j*i)).val=a (g.val*(t i).val) := by
      change d (t (j*i))=d (g*t i)
      rw [he,map_mul,he];rfl
    change conjug b p (t (j*i)).val _ = _
    rw [conjug_same b a p hp hh,conjug_action];rfl
  refine ⟨LinearMap.ker P,?_,⟨Submodule.disjoint_def.mpr ?_,codisjoint_iff.mpr ?_⟩⟩
  · intro g hg x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [hcom ⟨g,hg⟩,hx,Matrix.mulVec_zero]
  · intro x hx he
    rw [LinearMap.mem_ker,hU x hx,smul_eq_zero] at he
    exact he.resolve_left hn
  · apply Submodule.eq_top_iff'.mpr
    intro x
    refine Submodule.mem_sup.mpr ⟨c⁻¹ • P x,U.smul_mem _ (hP x),x-c⁻¹ • P x,?_,by abel⟩
    rw [LinearMap.mem_ker,map_sub,map_smul,hU _ (hP x),inv_smul_smul₀ hn,sub_self]
lemma restrict (G : Subgroup Γ) (hG : a.ker ≤ G) (hs : semi b) : semi (b.comp G.subtype) := by
  intro U hu
  have hU : stab b G U := fun g hg => hu ⟨g,hg⟩
  obtain ⟨L,hl,hc⟩ := normalSplit b a.ker hs U (fun g hg => hU g (hG hg))
  obtain ⟨N,hn,h⟩ := average b a G hG U hU L hl hc
  exact ⟨N,fun g => hn g.val g.property,h⟩
end EAF

namespace EAF
variable {Γ C k : Type} [Group Γ] [Group C] [NontriviallyNormedField k] {n : ℕ}
  {D : C →* Mat k n} {δ : Γ →* C} {w : Fin n → ℤ}
def Flag (w : Fin n → ℤ) (M : Mat k n) := ∀ i j, w i < w j → M i j=0
def Block (w : Fin n → ℤ) (M : Mat k n) := ∀ i j, w i ≠ w j → M i j=0
def torus (w : Fin n → ℤ) (t : kˣ) : Mat k n := Matrix.diagonal fun i => ((t^w i : kˣ) : k)
noncomputable def basisChange (D : C →* Mat k n) (P : Mat k n) (hu : IsUnit P) : C →* Mat k n where
  toFun x := P⁻¹ * D x * P
  map_one' := by rw [map_one,mul_one,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det P).mp hu)]
  map_mul' := by
    intro x y
    rw [map_mul,← mul_assoc,← mul_assoc,← mul_assoc,
      Matrix.mul_nonsing_inv_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det P).mp hu)]
lemma basisInjective (hi : Function.Injective D) {P : Mat k n} (hu : IsUnit P) :
    Function.Injective (basisChange D P hu) := by
  intro x y he
  change P⁻¹ * D x * P = P⁻¹ * D y * P at he
  have hd := (Matrix.isUnit_iff_isUnit_det P).mp hu
  have ht := congrArg (fun X => P*X*P⁻¹) he
  simp only [← mul_assoc,Matrix.mul_nonsing_inv P hd,one_mul,Matrix.mul_nonsing_inv_cancel_right P _ hd] at ht
  exact hi ht
lemma flagDense [TopologicalSpace Γ] {W : Subgroup Γ} (hw : Dense (W : Set Γ))
    (ht : ∀ i j, Continuous (fun g => D (δ g) i j)) (P : Mat k n)
    (hf : ∀ x ∈ W, Flag w (P⁻¹*D (δ x)*P)) :
    ∀ x, Flag w (P⁻¹*D (δ x)*P) := by
  have ha : Continuous (fun g => D (δ g)) := continuous_matrix ht
  have hc : Continuous (fun g => P⁻¹*D (δ g)*P) :=
    (continuous_const.matrix_mul ha).matrix_mul continuous_const
  intro x i j hij
  exact closure_minimal (t:={y | (P⁻¹*D (δ y)*P) i j=0})
    (fun y hy => hf y hy i j hij) (isClosed_eq (hc.matrix_elem i j) continuous_const) (hw x)
lemma blockComm (t : kˣ) {M : Mat k n} (hb : Block w M) : Commute (torus w t) M := by
  show torus w t * M = M * torus w t
  ext i j
  rw [torus,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases hh : w i=w j
  · rw [hh,mul_comm]
  · rw [hb i j hh,mul_zero,zero_mul]
variable [CharZero k]
lemma twoPow (z : ℤ) (hz : z≠0) : (2:k)^z≠1 := by
  have h (n : ℕ) (hn : n≠0) : (2:k)^n≠1 := by
    exact_mod_cast (ne_of_gt (one_lt_pow₀ (by decide : 1<(2:ℕ)) hn))
  cases z with
  | ofNat n => simpa using h n (fun h => hz (by rw [h];rfl))
  | negSucc n =>
    rw [show Int.negSucc n = -((n+1:ℕ):ℤ) by omega,zpow_neg,zpow_natCast,ne_eq,inv_eq_one]
    exact h (n+1) (by omega)
lemma weightsZero {μ : kˣ →* C} {H : Subgroup C} (hn : H.Normal)
    (hf : Set.Finite {x : C | x ∈ H ∧ ∀ g, Commute x (δ g)})
    (hi : Function.Injective D) (hm : μ.range ≤ H) (hd : ∀ t, D (μ t)=torus w t)
    (c : C) (hb : ∀ g, Block w (D (c * δ g * c⁻¹))) : ∀ i, w i=0 := by
  have hc (t : kˣ) (g : Γ) : Commute (μ t) (c*δ g*c⁻¹) := by
    apply hi
    rw [map_mul,map_mul D (c*δ g*c⁻¹),hd]
    exact blockComm t (hb g)
  let u : kˣ := Units.mk0 2 (by norm_num)
  let f : ℕ → C := fun l => c⁻¹ * μ (u^l) * c
  have hs : (Set.range f).Finite := by
    refine hf.subset ?_
    rintro _ ⟨l,rfl⟩
    refine ⟨by simpa [f] using hn.conj_mem (μ (u^l)) (hm ⟨_,rfl⟩) c⁻¹,fun g => ?_⟩
    have he := congrArg (fun X => c⁻¹ * X * c) (hc (u^l) g).eq
    change f l * δ g = δ g * f l
    simpa [f,mul_assoc] using he
  intro i
  by_contra he
  refine Set.infinite_range_of_injective (f:=f) ?_ hs
  intro l m h
  have hh : μ (u^l)=μ (u^m) := mul_left_cancel (mul_right_cancel h)
  have hd' := congrArg D hh
  rw [hd,hd] at hd'
  have heq := congrArg (fun X : Mat k n => X i i) hd'
  simp only [torus,Matrix.diagonal_apply_eq,Units.val_zpow_eq_zpow_val,Units.val_pow_eq_pow_val,
    u,Units.val_mk0] at heq
  rw [← zpow_natCast,← zpow_natCast,← zpow_mul,← zpow_mul] at heq
  by_contra hne
  apply twoPow (k:=k) (((l:ℤ)-m)*w i) (mul_ne_zero (by omega) he)
  rw [sub_mul,zpow_sub₀ (by norm_num : (2:k)≠0),heq,div_self (by exact zpow_ne_zero _ (by norm_num))]
end EAF

namespace EAF
variable {k : Type} [NontriviallyNormedField k] {n : ℕ} {w : Fin n → ℤ} {d e : ℤ} {A B : Mat k n}
def deep (w : Fin n → ℤ) (d : ℤ) (A : Mat k n) := ∀ i j, w i-w j<d → A i j=0
lemma deep.zero (w : Fin n → ℤ) (d : ℤ) : deep w d (0 : Mat k n) :=
  fun _ _ _ => rfl
lemma deep.mono (ha : deep w d A) (he : e ≤ d) : deep w e A :=
  fun i j h => ha i j (h.trans_le he)
lemma deep.add (ha : deep w d A) (hb : deep w d B) : deep w d (A+B) := by
  intro i j h
  rw [Matrix.add_apply,ha i j h,hb i j h,add_zero]
lemma deep.smul (ha : deep w d A) (t : k) : deep w d (t • A) := by
  intro i j h
  rw [Matrix.smul_apply,ha i j h,smul_zero]
lemma deep.sub (ha : deep w d A) (hb : deep w d B) : deep w d (A-B) := by
  intro i j h
  rw [Matrix.sub_apply,ha i j h,hb i j h,sub_zero]
lemma deep.mul (ha : deep w d A) (hb : deep w e B) : deep w (d+e) (A*B) := by
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases ht : w i-w l < d
  · rw [ha i l ht,zero_mul]
  · rw [hb l j (by omega),mul_zero]
lemma deep.left (ha : deep w d A) (hb : deep w 0 B) : deep w d (B*A) :=
  by simpa using hb.mul ha
lemma deep.right (ha : deep w d A) (hb : deep w 0 B) : deep w d (A*B) :=
  by simpa using ha.mul hb
lemma deep.one (w : Fin n → ℤ) : deep w 0 (1 : Mat k n) := by
  intro i j h
  rw [Matrix.one_apply,ite_eq_right (show i≠j by rintro rfl;omega)]
lemma deep.whole (ha : deep w d (A-1)) (h : 0 ≤ d) : deep w 0 A := by
  simpa using (ha.mono h).add (deep.one w)
lemma deep.torusD (t : kˣ) : deep w 0 (torus w t) := by
  intro i j h
  rw [torus,Matrix.diagonal_apply_ne _ (show i≠j by rintro rfl;omega)]
lemma deep.torusCom (t : kˣ) (ha : deep w 0 A) : deep w 1 (A*torus w t-torus w t*A) := by
  intro i j h
  rw [Matrix.sub_apply,torus,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases he : w i=w j
  · rw [he,mul_comm,sub_self]
  · rw [ha i j (by omega),mul_zero,zero_mul,sub_zero]
lemma deep.shift (t : kˣ) (ha : deep w d A) :
    deep w (d+1) (torus w t*A - (t.val^d) • (A*torus w t)) := by
  intro i j h
  rw [Matrix.sub_apply,Matrix.smul_apply,torus,Matrix.mul_diagonal,Matrix.diagonal_mul,
    Units.val_zpow_eq_zpow_val,Units.val_zpow_eq_zpow_val,smul_eq_mul]
  by_cases he : w i-w j<d
  · rw [ha i j he];ring
  rw [show w i = d+w j by omega,zpow_add₀ t.ne_zero];ring
lemma deep.shiftConj (t : kˣ) (ha : deep w d A) :
    deep w (d+1) (torus w t*A*torus w t⁻¹ - (t.val^d) • A) := by
  have ht : torus w t*torus w t⁻¹=1 := by
    rw [torus,torus,Matrix.diagonal_mul_diagonal]
    simp;funext i;exact mul_inv_cancel₀ (zpow_ne_zero _ t.ne_zero)
  have hh := (ha.shift t).right (deep.torusD t⁻¹)
  rwa [sub_mul,smul_mul_assoc,mul_assoc A,ht,mul_one] at hh
lemma rootScale [IsAlgClosed k] (hd : 0<d) (x : k) (hx : x ≠ 0) :
    ∃ t : kˣ, t.val^d=x := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq x (show 0<d.toNat by omega)
  have hn : u≠0 := by rintro rfl;rw [zero_pow (by omega : d.toNat≠0)] at hu;exact hx hu.symm
  exact ⟨Units.mk0 u hn,by simpa [Int.toNat_of_nonneg hd.le] using
    (show (u:k)^((d.toNat:ℕ):ℤ)=x by rw [zpow_natCast,hu])⟩
end EAF

namespace EAF
variable {C k : Type} [Group C] [NontriviallyNormedField k] {n : ℕ}
  {w : Fin n → ℤ} {D : C →* Mat k n} {d : ℤ} {X A B : Mat k n}
def lifted (D : C →* Mat k n) (w : Fin n → ℤ) (d : ℤ) (X A : Mat k n) :=
  ∃ c : C, deep w d (D c - 1) ∧ deep w 0 (D c⁻¹) ∧ deep w (d+1) ((D c-1)*X-A)
lemma lifted.zero : lifted D w d X 0 := by
  refine ⟨1,?_,?_,?_⟩ <;> simp [deep.zero,deep.one]
lemma lifted.add (ha : lifted D w d X A) (hb : lifted D w d X B)
    (hd : 0<d) (hx : deep w 0 X) : lifted D w d X (A+B) := by
  obtain ⟨a,hu,hv,he⟩ := ha
  obtain ⟨b,hp,hq,hf⟩ := hb
  have hg : deep w (d+1) ((D a-1)*(D b-1)) := (hu.mul hp).mono (by omega)
  refine ⟨a*b,?_,?_,?_⟩
  · rw [map_mul,show D a*D b-1=(D a-1)+(D b-1)+(D a-1)*(D b-1) by noncomm_ring]
    exact (hu.add hp).add (hg.mono (by omega))
  · rw [mul_inv_rev,map_mul];exact hq.right hv
  · rw [map_mul,show (D a*D b-1)*X-(A+B)=
        ((D a-1)*X-A)+((D b-1)*X-B)+(D a-1)*(D b-1)*X by noncomm_ring]
    exact (he.add hf).add (hg.right hx)
lemma lifted.scale [IsAlgClosed k] {μ : kˣ →* C} (hμ : ∀ t, D (μ t)=torus w t)
    (hd : 0<d) (hx : deep w 0 X) (ha : lifted D w d X A) (t : k) :
    lifted D w d X (t • A) := by
  by_cases ht : t=0
  · rw [ht,zero_smul];exact lifted.zero
  obtain ⟨a,hu,hv,he⟩ := ha
  obtain ⟨u,rfl⟩ := rootScale hd t ht
  have hi : D (μ u)*D (μ u⁻¹)=1 := by rw [← map_mul,← map_mul,mul_inv_cancel,map_one,map_one]
  have hh : D (μ u*a*μ u⁻¹)-1=torus w u*(D a-1)*torus w u⁻¹ := by
    rw [map_mul,map_mul,← hμ,← hμ,mul_sub,mul_one,sub_mul,hi]
  refine ⟨μ u*a*μ u⁻¹,?_,?_,?_⟩
  · rw [hh];exact (hu.left (deep.torusD u)).right (deep.torusD _)
  · rw [mul_inv_rev,mul_inv_rev,← map_inv,← map_inv,inv_inv,map_mul,map_mul,hμ,hμ]
    exact (hv.right (deep.torusD _)).left (deep.torusD _)
  · have hh' := ((hu.shiftConj u).right hx).add (he.smul (u.val^d))
    rw [sub_mul,smul_mul_assoc,smul_sub,sub_add_sub_cancel] at hh'
    rw [hh];exact hh'
def balanced {Γ : Type} [Group Γ] (b : Γ →* Mat k n) :=
  ∀ X : Mat k n, ∃ A ∈ Submodule.span k (Set.range (fun g => b g*X*b g⁻¹-X)),
    ∀ g, b g*(X+A)=(X+A)*b g
lemma liftSpan [IsAlgClosed k] {μ : kˣ →* C} (hμ : ∀ t, D (μ t)=torus w t)
    (hd : 0<d) (hx : deep w 0 X) {S : Set (Mat k n)} (h : ∀ Y ∈ S, lifted D w d X Y)
    (ha : A ∈ Submodule.span k S) : lifted D w d X A := by
  induction ha using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => exact lifted.zero
  | add x y _ _ hx' hy => exact hx'.add hy hd hx
  | smul a x _ hx' => exact lifted.scale hμ hd hx hx' a
end EAF

namespace EAF
variable {Γ C k : Type} [Group Γ] [Group C] [NontriviallyNormedField k] {n : ℕ}
  {w : Fin n → ℤ} {D : C →* Mat k n} {d : ℤ} {δ : Γ →* C} {μ : kˣ →* C}
  {t : kˣ} {A : Mat k n}
lemma liftGen (hμ : ∀ t, D (μ t)=torus w t) (x : C) (hp : deep w 0 (D x))
    (hn : deep w 0 (D x⁻¹))
    (he : deep w d (D x*torus w t-torus w t*D x)) :
    lifted D w d (torus w t) (D x*torus w t*D x⁻¹-torus w t) := by
  have ht : torus w t * torus w t⁻¹=1 := by rw [← hμ,← hμ,← map_mul,← map_mul,mul_inv_cancel,map_one,map_one]
  have hu : torus w t⁻¹ * torus w t=1 := by rw [← hμ,← hμ,← map_mul,← map_mul,inv_mul_cancel,map_one,map_one]
  refine ⟨x*μ t*x⁻¹*μ t⁻¹,?_,?_,?_⟩
  · have hh := (he.right hn).right (deep.torusD t⁻¹)
    rw [sub_mul,mul_assoc (torus w t),← map_mul,mul_inv_cancel,map_one,mul_one,sub_mul,ht] at hh
    rw [map_mul,map_mul,map_mul D x,hμ,hμ];exact hh
  · rw [mul_inv_rev,mul_inv_rev,mul_inv_rev,inv_inv,← map_inv,← map_inv,inv_inv,
      map_mul,map_mul,map_mul,hμ,hμ]
    exact ((hn.left (deep.torusD _)).left hp).left (deep.torusD _)
  · rw [map_mul,map_mul,map_mul D x,hμ,hμ,sub_mul,mul_assoc _ (torus w t⁻¹),hu,mul_one,
      one_mul,sub_self]
    exact deep.zero _ _
lemma adjust (hd : 0<d) (hn : 1-t.val^d≠0)
    (ha : lifted D w d (torus w t) A)
    (hb : lifted D w d (torus w t) ((1-t.val^d)⁻¹ • A)) :
    ∃ z, deep w 0 (D z) ∧ deep w 0 (D z⁻¹) ∧
      deep w (d+1) (D z*torus w t-(torus w t+A)*D z) := by
  obtain ⟨a,hu,_,hv⟩ := ha
  obtain ⟨z,hz,hi,he⟩ := hb
  have hA : deep w d A := by
    have hh := (hu.right (deep.torusD t)).sub (hv.mono (show d ≤ d+1 by omega))
    rwa [sub_sub_cancel] at hh
  refine ⟨z,hz.whole hd.le,hi,?_⟩
  have hh := ((he.smul (1-t.val^d)).sub (hz.shift t)).sub ((hA.mul hz).mono (show d+1 ≤ d+d by omega))
  rw [smul_sub,smul_inv_smul₀ hn,sub_smul,one_smul] at hh
  convert hh using 1
  simp only [sub_mul,mul_sub,mul_one,one_mul,add_mul]
  abel
lemma adjustCom {X Y Z B Z' : Mat k n} (hz : Z*Z'=1) (hz' : Z'*Z=1) (hb : deep w 0 B)
    (hp : deep w 0 Z) (hn : deep w 0 Z') (hc : B*Y=Y*B)
    (he : deep w d (Z*X-Y*Z)) :
    deep w d ((Z'*B*Z)*X-X*(Z'*B*Z)) := by
  have ht := ((he.left hb).sub (((he.right hn).right hb).right hp)).left hn
  rw [mul_sub,sub_mul,mul_assoc Y Z Z',hz,mul_one,sub_mul,sub_mul] at ht
  simp only [← mul_assoc,← hc] at ht
  convert ht using 1
  simp only [mul_sub,← mul_assoc,hz',one_mul]
  abel
end EAF

namespace EAF
variable {Γ C k : Type} [Group Γ] [Group C] [NontriviallyNormedField k] {n : ℕ}
  {w : Fin n → ℤ} {D : C →* Mat k n} {δ : Γ →* C} {μ : kˣ →* C}
def shifted (D : C →* Mat k n) (δ : Γ →* C) (c : C) : Γ →* Mat k n :=
  D.comp ((MulAut.conj c).toMonoidHom.comp δ)
lemma shifted_apply (c : C) (g : Γ) : shifted D δ c g = D (c*δ g*c⁻¹) := rfl
lemma shifted_inv (c : C) (g : Γ) : shifted D δ c g⁻¹ = D (c*δ g*c⁻¹)⁻¹ := by
  rw [shifted_apply,map_inv,mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc]
lemma shifted_move (z c : C) (g : Γ) :
    shifted D δ (z⁻¹*c) g=D z⁻¹*shifted D δ c g*D z := by
  rw [shifted_apply,shifted_apply,← map_mul,← map_mul]
  congr 1;group
variable [IsAlgClosed k] [CharZero k]
lemma iterate (hμ : ∀ t, D (μ t)=torus w t)
    (hbal : ∀ c, balanced (shifted D δ c))
    (hflag : ∀ g, Flag w (D (δ g))) (t : kˣ) (ht : t.val=2) (l : ℕ) :
    ∃ c, (∀ g, deep w 0 (shifted D δ c g)) ∧
      ∀ g, deep w (l+1) (shifted D δ c g*torus w t-torus w t*shifted D δ c g) := by
  induction l with
  | zero =>
    have hd (g : Γ) : deep w 0 (shifted D δ 1 g) := by
      simp only [shifted_apply,one_mul,inv_one,mul_one]
      exact fun i j hh => hflag g i j (by omega)
    exact ⟨1,hd,fun g => by simpa using deep.torusCom t (hd g)⟩
  | succ l ih =>
    obtain ⟨c,hc,hg⟩ := ih
    obtain ⟨A,ha,hcom⟩ := hbal c (torus w t)
    have hl : lifted D w (l+1) (torus w t) A := by
      refine liftSpan hμ (by omega) (deep.torusD t) ?_ ha
      rintro _ ⟨g,rfl⟩
      have hn := hc g⁻¹
      simp only [shifted_inv] at hn ⊢
      exact liftGen hμ _ (hc g) hn (hg g)
    have hn : 1-t.val^((l:ℤ)+1)≠0 := sub_ne_zero.mpr (by
      rw [ht];exact Ne.symm (twoPow _ (by omega)))
    obtain ⟨z,hp,hq,he⟩ := adjust (by omega) hn hl (lifted.scale hμ (by omega) (deep.torusD t) hl _)
    refine ⟨z⁻¹*c,?_,?_⟩
    · intro g
      rw [shifted_move];exact ((hc g).left hq).right hp
    · intro g
      rw [shifted_move,Nat.cast_succ]
      exact adjustCom (by rw [← map_mul,mul_inv_cancel,map_one])
        (by rw [← map_mul,inv_mul_cancel,map_one]) (hc g) hp hq (hcom g) he
lemma blockEnd (hμ : ∀ t, D (μ t)=torus w t)
    (hbal : ∀ c, balanced (shifted D δ c))
    (hflag : ∀ g, Flag w (D (δ g))) :
    ∃ c, ∀ g, Block w (D (c*δ g*c⁻¹)) := by
  let t : kˣ := Units.mk0 2 (by norm_num)
  let l := Finset.univ.sup (fun p : Fin n × Fin n => (w p.1-w p.2).toNat)
  obtain ⟨c,_,hc⟩ := iterate hμ hbal hflag t rfl l
  refine ⟨c,fun g i j hij => ?_⟩
  have hl : (w i-w j).toNat ≤ l := Finset.le_sup (f:=fun p : Fin n × Fin n => (w p.1-w p.2).toNat)
    (Finset.mem_univ (i,j))
  have he := hc g i j (by omega)
  rw [Matrix.sub_apply,torus,Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm _ (shifted D δ c g i j),
    ← mul_sub,Units.val_zpow_eq_zpow_val,Units.val_zpow_eq_zpow_val] at he
  refine (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr ?_)
  intro hh
  have ht : t.val=(2:k) := rfl
  apply twoPow (k:=k) (w j-w i) (by omega)
  rw [← ht,zpow_sub₀ t.ne_zero,hh,div_self (zpow_ne_zero _ t.ne_zero)]
end EAF

namespace EAF
variable {Γ B C K k : Type} [Group Γ] [TopologicalSpace Γ] [Group B] [Group C]
  [Field K] [NontriviallyNormedField k] [Algebra K k] [Algebra.IsAlgebraic K k]
  {m n : ℕ} {σ : Γ →* B} {G : Subgroup Γ} {δ : ↥G →* C}
  {A : B →* Matrix (Fin m) (Fin m) k} {D : C →* Matrix (Fin n) (Fin n) k}
def coefficients (K : Type) [Field K] [Algebra K k] {J : Type} [Group J]
    (b : J →* Matrix (Fin m) (Fin m) k) :=
  ∃ L : Subalgebra K k, FiniteDimensional K ↥L ∧ ∀ g i j, b g i j ∈ L
lemma extend (L : Subalgebra K k) [FiniteDimensional K ↥L] (S : Set k) (h : S.Finite) :
    ∃ R : Subalgebra K k, FiniteDimensional K ↥R ∧ L ≤ R ∧ S ⊆ R := by
  classical
  let b := Module.finBasis K ↥L
  let U := S ∪ Set.range (fun i => (b i).val)
  let R := Algebra.adjoin K U
  have hu : U.Finite := h.union (Set.finite_range _)
  refine ⟨R,Algebra.finite_adjoin_of_finite_of_isIntegral hu
    (fun x _ => Algebra.IsIntegral.isIntegral x),?_,fun x hx => Algebra.subset_adjoin (Or.inl hx)⟩
  intro x hx
  have ht : (⟨x,hx⟩ : ↥L).val ∈ R := by
    rw [← b.sum_repr (⟨x,hx⟩ : ↥L)]
    change L.val.toLinearMap _ ∈ R
    rw [map_sum]
    simp_rw [map_smul]
    exact R.toSubmodule.sum_mem fun i _ => R.toSubmodule.smul_mem _ (Algebra.subset_adjoin
      (Or.inr (Set.mem_range_self i)))
  exact ht
lemma transfer (hp : ∀ i j, ∃ p : MvPolynomial (Fin m × Fin m) k, ∀ g : ↥G,
          D (δ g) i j = MvPolynomial.eval (fun l => A (σ g) l.1 l.2) p)
    (hc : coefficients K (A.comp σ))
    (ht : ∀ i j, Continuous (fun g => A (σ g) i j)) (hinj : Function.Injective D) :
    coefficients K (D.comp δ) ∧ (∀ i j, Continuous (fun g => D (δ g) i j)) ∧
      ∀ g : ↥G, σ g = 1 → δ g = 1 := by
  classical
  choose p he using hp
  obtain ⟨L,hL,hc⟩ := hc
  let S := ⋃ i, ⋃ j, ((p i j).coeffs : Set k)
  obtain ⟨R,hR,hr,hs⟩ := extend L S (Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
    (p i j).coeffs.finite_toSet)
  refine ⟨⟨R,hR,?_⟩,?_,?_⟩
  · intro g i j
    rw [MonoidHom.comp_apply,he]
    exact MvPolynomial.eval_mem (fun d hd => hs (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr
      ⟨j,MvPolynomial.mem_coeffs_iff.mpr ⟨d,hd,rfl⟩⟩⟩)) fun l => hr (hc g.val l.1 l.2)
  · intro i j
    simp_rw [he]
    exact (MvPolynomial.continuous_eval (p i j)).comp
      (continuous_pi fun l => (ht l.1 l.2).comp continuous_subtype_val)
  · intro g hg
    apply hinj
    rw [← map_one δ]
    ext i j
    rw [he,he,hg,Subgroup.coe_one,map_one σ]
end EAF

namespace EAF
variable {Γ k : Type} [Group Γ] [NontriviallyNormedField k] {m n : ℕ}
def projected (b : Γ →* Mat k m) (c : Γ →* Mat k n) :=
  ∀ i j, ∃ p : MvPolynomial (Fin m × Fin m) k,
    ∀ g, c g i j=MvPolynomial.eval (fun l => b g l.1 l.2) p
def hasBalance (b : Γ →* Mat k m) :=
  ∀ n, ∀ c : Γ →* Mat k n, projected b c → balanced c
lemma semiBalanced (b : Γ →* Mat k n) (hb : balanced b) : semi b := by
  intro U hu
  obtain ⟨V,hc⟩ := Submodule.exists_isCompl U
  let P := Matrix.toLin'.symm (U.projection V hc)
  have hP (x : Vec k n) : P.mulVec x ∈ U := by
    rw [← Matrix.toLin'_apply,show Matrix.toLin' P=_ from Matrix.toLin'.apply_symm_apply _]
    exact Submodule.projection_apply_mem hc x
  have hU (x : Vec k n) (hx : x∈U) : P.mulVec x=x := by
    rw [← Matrix.toLin'_apply,show Matrix.toLin' P=_ from Matrix.toLin'.apply_symm_apply _]
    exact Submodule.projection_apply_left hc ⟨x,hx⟩
  obtain ⟨A,ha,he⟩ := hb P
  have ht (x : Vec k n) : A.mulVec x ∈ U ∧ (x ∈ U → A.mulVec x=0) := by
    clear he
    induction ha using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g,rfl⟩ := hy
      simp only [Matrix.sub_mulVec,← Matrix.mulVec_mulVec]
      refine ⟨U.sub_mem (hu g _ (hP _)) (hP _),fun hx => ?_⟩
      rw [hU _ (hu g⁻¹ _ hx),hU _ hx,Matrix.mulVec_mulVec,← map_mul,mul_inv_cancel,map_one,
        Matrix.one_mulVec,sub_self]
    | zero => simp
    | add X Y _ _ h1 h2 =>
      rw [Matrix.add_mulVec]
      exact ⟨U.add_mem h1.1 h2.1,fun hx => by rw [h1.2 hx,h2.2 hx,add_zero]⟩
    | smul a x' _ hh =>
      rw [Matrix.smul_mulVec]
      exact ⟨U.smul_mem a hh.1,fun hx => by rw [hh.2 hx,smul_zero]⟩
  let L := Matrix.toLin' (P+A)
  have hL (x : Vec k n) (hx : x∈U) : L x=x := by
    rw [show L=Matrix.toLin' (P+A) from rfl,Matrix.toLin'_apply,Matrix.add_mulVec,hU _ hx,(ht x).2 hx,add_zero]
  refine ⟨LinearMap.ker L,?_,⟨Submodule.disjoint_def.mpr ?_,codisjoint_iff.mpr ?_⟩⟩
  · intro g x hx
    change (P+A).mulVec x=0 at hx
    change (P+A).mulVec ((b g).mulVec x)=0
    rw [Matrix.mulVec_mulVec,← he,← Matrix.mulVec_mulVec,hx,Matrix.mulVec_zero]
  · intro x hx he
    rw [LinearMap.mem_ker,hL x hx] at he
    exact he
  · apply Submodule.eq_top_iff'.mpr
    intro x
    have hp : L x∈U := by
      change (P+A).mulVec x∈U
      rw [Matrix.add_mulVec]
      exact U.add_mem (hP x) (ht x).1
    refine Submodule.mem_sup.mpr ⟨L x,hp,x-L x,?_,by abel⟩
    rw [LinearMap.mem_ker,map_sub,hL _ hp,sub_self]
lemma projChange {C : Type} [Group C] {δ : Γ →* C} {D : C →* Mat k n}
    {b : Γ →* Mat k m} (hp : projected b (D.comp δ))
    (P : Mat k n) (hu : IsUnit P) (c : C) :
    projected b (shifted (basisChange D P hu) δ c) := by
  classical
  choose p he using hp
  intro i j
  let A := P⁻¹*D c
  let B := D c⁻¹*P
  refine ⟨∑ l, ∑ s, MvPolynomial.C (A i s)*p s l*MvPolynomial.C (B l j),?_⟩
  intro g
  have ht : shifted (basisChange D P hu) δ c g=A*(D.comp δ) g*B := by
    change P⁻¹*D (c*δ g*c⁻¹)*P=A*D (δ g)*B
    rw [map_mul,map_mul]
    unfold A B; simp only [mul_assoc]
  rw [ht,Matrix.mul_apply]
  simp only [Matrix.mul_apply,he,map_sum,map_mul,MvPolynomial.eval_C,Finset.sum_mul]
end EAF

noncomputable section
namespace EAF.Alg
variable {Γ k : Type} [Group Γ] [Field k] {m : ℕ}
abbrev MM (k : Type) (m : ℕ) := Matrix (Fin m) (Fin m) k
variable (b : Γ →* MM k m)
def entries : Set (Γ → k) :=
  Set.range (fun i : Fin m × Fin m => fun g => b g i.1 i.2) ∪
  Set.range (fun i : Fin m × Fin m => fun g => b g⁻¹ i.1 i.2)
def R : Subalgebra k (Γ → k) := Algebra.adjoin k (entries b)
lemma reg (i j : Fin m) : (fun g => b g i j) ∈ R b :=
  Algebra.subset_adjoin (Or.inl ⟨(i,j),rfl⟩)
lemma invreg (i j : Fin m) : (fun g => b g⁻¹ i j) ∈ R b :=
  Algebra.subset_adjoin (Or.inr ⟨(i,j),rfl⟩)
lemma konst (x : k) : (fun _ : Γ => x) ∈ R b := (R b).algebraMap_mem x
lemma sumReg {ι : Type} [Fintype ι] (f : ι → Γ → k) (h : ∀ i, f i ∈ R b) :
    (fun g => ∑ i, f i g) ∈ R b := by
  rw [show (fun g => ∑ i, f i g) = ∑ i, f i by funext g;rw [Finset.sum_apply]]
  exact (R b).sum_mem fun i _ => h i
lemma shiftReg (a c : Γ) {f : Γ → k} (h : f ∈ R b) : (fun g => f (a*g*c)) ∈ R b := by
  induction h using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨⟨i,j⟩,rfl⟩|⟨⟨i,j⟩,rfl⟩
    · simp only [map_mul,Matrix.mul_apply]
      apply sumReg
      intro l
      apply (R b).mul_mem _ (konst b _)
      apply sumReg
      intro p
      exact (R b).mul_mem (konst b _) (reg b p l)
    · simp only [mul_inv_rev,map_mul,Matrix.mul_apply]
      apply sumReg
      intro l
      apply (R b).mul_mem (konst b _)
      apply sumReg
      intro p
      exact (R b).mul_mem (invreg b l p) (konst b _)
  | algebraMap x => exact konst b x
  | add x y _ _ hx hy => exact (R b).add_mem hx hy
  | mul x y _ _ hx hy => exact (R b).mul_mem hx hy
def shift (a c : Γ) : R b →ₐ[k] R b where
  toFun f := ⟨_,shiftReg b a c f.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
abbrev ls (g : Γ) := shift b g 1
abbrev rs (g : Γ) := shift b 1 g
lemma ls_apply (g h : Γ) (f : R b) : (ls b g f).val h=f.val (g*h) := by
  change f.val (g*h*1)=_;rw [mul_one]
lemma rs_apply (g h : Γ) (f : R b) : (rs b g f).val h=f.val (h*g) := by
  change f.val (1*h*g)=_;rw [one_mul]
lemma ls_ls (g h : Γ) (f : R b) : ls b h (ls b g f)=ls b (g*h) f := by
  apply Subtype.ext;funext x;simp only [ls_apply,mul_assoc]
lemma rs_rs (g h : Γ) (f : R b) : rs b g (rs b h f)=rs b (g*h) f := by
  apply Subtype.ext;funext x;simp only [rs_apply,mul_assoc]
lemma ls_rs (g h : Γ) (f : R b) : ls b g (rs b h f)=rs b h (ls b g f) := by
  apply Subtype.ext;funext x;simp only [ls_apply,rs_apply,mul_assoc]
lemma ls_one (f : R b) : ls b 1 f=f := by apply Subtype.ext;funext x;rw [ls_apply,one_mul]
lemma rs_one (f : R b) : rs b 1 f=f := by apply Subtype.ext;funext x;rw [rs_apply,mul_one]
def ev (g : Γ) : R b →ₐ[k] k where
  toFun f := f.val g
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
lemma ev_apply (g : Γ) (f : R b) : ev b g f=f.val g := rfl
end EAF.Alg
end

noncomputable section
namespace EAF.Alg
variable {Γ k : Type} [Group Γ] [Field k] {m : ℕ} {b : Γ →* MM k m}
def diff (b : Γ →* MM k m) : Submodule k (Module.End k (R b)) :=
  { add_mem' := by
      rintro D E ⟨hd,hl⟩ ⟨he,hk⟩
      constructor
      · intro f g; simp only [LinearMap.add_apply,hd,he];ring
      · intro h f; simp only [LinearMap.add_apply,hl,hk,map_add]
    carrier := {D | (∀ f g, D (f*g)=D f*g+f*D g) ∧ ∀ h f, D (ls b h f)=ls b h (D f)}
    zero_mem' := by simp
    smul_mem' := by
      rintro r D ⟨hd,hl⟩
      constructor
      · intro f g; simp only [LinearMap.smul_apply,hd,smul_add,smul_mul_assoc,mul_smul_comm]
      · intro h f; simp only [LinearMap.smul_apply,hl,map_smul] }
lemma leib (D : diff b) (f g : R b) :
    D.val (f*g)=D.val f*g+f*D.val g := D.property.1 f g
lemma invariant (D : diff b) (g : Γ) (f : R b) : D.val (ls b g f)=ls b g (D.val f) :=
  D.property.2 g f
lemma done' (D : diff b) : D.val 1=0 := by
  have h := leib D 1 1
  simp at h
  exact h
lemma scalar (D : diff b) (a : k) : D.val (algebraMap k (R b) a)=0 := by
  rw [Algebra.algebraMap_eq_smul_one,map_smul,done',smul_zero]
lemma comMem (D E : diff b) : D.val*E.val-E.val*D.val ∈ diff b := by
  constructor
  · intro f g
    simp only [LinearMap.sub_apply,Module.End.mul_apply,leib,map_add];ring
  · intro h f
    simp only [LinearMap.sub_apply,Module.End.mul_apply,invariant,map_sub]
def com (D E : diff b) : diff b := ⟨_,comMem D E⟩
lemma comApply (D E : diff b) (f : R b) :
    (com D E).val f=D.val (E.val f)-E.val (D.val f) := rfl
def adj (g : Γ) (D : diff b) : diff b := by
  refine ⟨(rs b g).toLinearMap.comp (D.val.comp (rs b g⁻¹).toLinearMap),?_,?_⟩
  · intro f u
    simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_mul,leib,map_add,
      rs_rs,mul_inv_cancel,rs_one]
  · intro h f
    simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,← ls_rs,invariant]
lemma adjApply (g : Γ) (D : diff b) (f : R b) :
    (adj g D).val f=rs b g (D.val (rs b g⁻¹ f)) := rfl
def atOne (D : diff b) : R b →ₗ[k] k := (ev b 1).toLinearMap.comp D.val
lemma atOne_apply (D : diff b) (f : R b) (g : Γ) : atOne D (ls b g f)=ev b g (D.val f) := by
  change (D.val (ls b g f)).val 1=_
  rw [invariant,ls_apply,mul_one];rfl
end EAF.Alg
end

noncomputable section
namespace EAF.Alg
variable {Γ k : Type} [Group Γ] [Field k] {m : ℕ} {b : Γ →* MM k m}
lemma extR {f g : R b} (he : ∀ x,ev b x f=ev b x g) : f=g := Subtype.ext (funext he)
lemma splitCoeff (f : R b) : ∃ (ι : Type) (_ : Fintype ι) (v u : ι → R b),
    ∀ g h, f.val (g*h)=∑ i, (v i).val g * (u i).val h := by
  obtain ⟨f,hf⟩ := f
  change ∃ (ι : Type) (_ : Fintype ι) (v u : ι → R b),
    ∀ g h, f (g*h)=∑ i, (v i).val g * (u i).val h
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨⟨i,j⟩,rfl⟩|⟨⟨i,j⟩,rfl⟩
    · refine ⟨Fin m,inferInstance,fun l => ⟨_,reg b i l⟩,fun l => ⟨_,reg b l j⟩,?_⟩
      intro g h;simp [Matrix.mul_apply]
    · refine ⟨Fin m,inferInstance,fun l => ⟨_,invreg b l j⟩,fun l => ⟨_,invreg b i l⟩,?_⟩
      intro g h;simp [Matrix.mul_apply,mul_comm]
  | algebraMap x =>
    refine ⟨Unit,inferInstance,fun _ => ⟨_,konst b x⟩,fun _ => 1,?_⟩
    intro g h;rw [Fintype.sum_unique];exact (mul_one x).symm
  | add x y _ _ hx hy =>
    obtain ⟨I,hI,v,u,he⟩ := hx
    obtain ⟨J,hJ,s,t,hf⟩ := hy
    refine ⟨I ⊕ J,inferInstance,Sum.elim v s,Sum.elim u t,?_⟩
    intro g h;rw [Pi.add_apply,he,hf,Fintype.sum_sum_type];rfl
  | mul x y _ _ hx hy =>
    obtain ⟨I,hI,v,u,he⟩ := hx
    obtain ⟨J,hJ,s,t,hf⟩ := hy
    refine ⟨I × J,inferInstance,fun i => v i.1*s i.2,fun i => u i.1*t i.2,?_⟩
    intro g h;rw [Pi.mul_apply,he,hf,Fintype.sum_prod_type,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _=(v i).val g*(s j).val g*((u i).val h*(t j).val h)
    ring
lemma splitLeft (f : R b) : ∃ (ι : Type) (_ : Fintype ι) (v u : ι → R b),
    ∀ g, ls b g f=∑ i, (v i).val g • u i := by
  obtain ⟨I,hI,v,u,he⟩ := splitCoeff f
  refine ⟨I,hI,v,u,fun g => extR fun h => ?_⟩
  rw [ev_apply,ls_apply,he,map_sum]
  simp only [map_smul,smul_eq_mul,ev_apply]
lemma linearReg (l : R b →ₗ[k] k) (f : R b) : (fun g => l (ls b g f)) ∈ R b := by
  obtain ⟨I,hI,v,u,he⟩ := splitLeft f
  simp_rw [he,map_sum,map_smul,smul_eq_mul]
  apply sumReg
  intro i
  exact (R b).mul_mem (v i).property (konst b _)
def liftFun (l : R b →ₗ[k] k) : Module.End k (R b) where
  toFun f := ⟨_,linearReg l f⟩
  map_add' f g := by
    apply Subtype.ext;funext x
    change l (ls b x (f+g))=l (ls b x f)+l (ls b x g)
    rw [map_add,map_add]
  map_smul' c f := by
    apply Subtype.ext;funext x
    change l (ls b x (c • f))=c*l (ls b x f)
    rw [map_smul,map_smul,smul_eq_mul]
lemma liftFun_apply (l : R b →ₗ[k] k) (f : R b) (g : Γ) :
    (liftFun l f).val g=l (ls b g f) := rfl
lemma liftDiff (l : R b →ₗ[k] k) (hl : ∀ f g, l (f*g)=l f*g.val 1+f.val 1*l g) :
    liftFun l ∈ diff b := by
  constructor
  · intro f g
    apply Subtype.ext;funext x
    change l (ls b x (f*g))=l (ls b x f)*g.val x+f.val x*l (ls b x g)
    rw [map_mul,hl,ls_apply,ls_apply,mul_one]
  · intro h f
    apply Subtype.ext;funext x
    rw [ls_apply,liftFun_apply,liftFun_apply,ls_ls]
end EAF.Alg
end

noncomputable section
namespace EAF.Alg
variable {Γ k : Type} [Group Γ] [Field k] {m : ℕ} (b : Γ →* MM k m)
theorem noether : IsNoetherianRing (R b) := by
  letI : Algebra.FiniteType k (R b) := Algebra.FiniteType.adjoin_of_finite
    ((Set.finite_range _).union (Set.finite_range _))
  exact Algebra.FiniteType.isNoetherianRing k _
def aug : Ideal (R b) := RingHom.ker (ev b 1).toRingHom
lemma aug_mem (f : R b) : f ∈ aug b ↔ ev b 1 f=0 := Iff.rfl
def dx : R b →ₗ[k] (R b ⧸ (aug b)^2) :=
  (Ideal.Quotient.mkₐ k ((aug b)^2)).toLinearMap.comp
    (LinearMap.id - (Algebra.linearMap k (R b)).comp (ev b 1).toLinearMap)
def red (f : R b) := f-algebraMap k (R b) (ev b 1 f)
lemma red_aug (f : R b) : red b f ∈ aug b := by rw [aug_mem,red,map_sub,AlgHom.commutes];exact sub_self _
lemma dx_apply (f : R b) : dx b f=Ideal.Quotient.mkₐ k (aug b^2) (red b f) := rfl
lemma dx_mem (f : R b) (h : f ∈ aug b) : dx b f=Ideal.Quotient.mkₐ k (aug b^2) f := by
  rw [dx_apply,red,(aug_mem b f).mp h,map_zero,sub_zero]
lemma mapScalarQ {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (p : A →ₐ[k] B) (c d : k) (x y z : A) (h : p (y*z)=0)
    (he : x-(c • y+d • z)=y*z) : p x=c • p y+d • p z := by
  rw [← sub_eq_zero]
  have ht := congrArg p he
  rwa [map_sub,map_add,map_smul,map_smul,h] at ht
lemma dx_leib (f g : R b) :
    dx b (f*g)=ev b 1 g • dx b f+ev b 1 f • dx b g := by
  have hx : Ideal.Quotient.mkₐ k (aug b^2) (red b f*red b g)=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [sq];exact Ideal.mul_mem_mul (red_aug b _) (red_aug b _))
  exact mapScalarQ (Ideal.Quotient.mkₐ k (aug b^2)) (ev b 1 g) (ev b 1 f)
    (red b (f*g)) (red b f) (red b g) hx (by
      simp only [red,map_mul,Algebra.smul_def];ring)
lemma dx_fin : FiniteDimensional k (LinearMap.range (dx b)) := by
  letI := noether b
  obtain ⟨S,hS,hs⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian (aug b))
  let W := Submodule.span k (dx b '' S)
  have ht : ∀ f ∈ aug b, dx b f ∈ W := by

    intro f hf
    rw [← hs] at hf
    induction hf using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (Set.mem_image_of_mem _ hx)
    | zero => rw [map_zero];exact W.zero_mem
    | add x y _ _ hx hy => rw [map_add];exact W.add_mem hx hy
    | smul a x hx he =>
      rw [smul_eq_mul,dx_leib,(aug_mem b x).mp (hs ▸ hx),zero_smul,zero_add]
      exact W.smul_mem _ he
  have hle : LinearMap.range (dx b) ≤ W := by
    rintro _ ⟨x,rfl⟩
    have hx := ht _ (red_aug b x)
    rwa [dx_mem b _ (red_aug b x),← dx_apply] at hx
  letI : Module.Finite k W := Module.Finite.of_fg (Submodule.fg_span (hS.image _))
  have hg : W ≤ LinearMap.range (dx b) := Submodule.span_le.mpr (by rintro _ ⟨x,_,rfl⟩;exact ⟨x,rfl⟩)
  rw [le_antisymm hle hg];exact this
def part (l : LinearMap.range (dx b) →ₗ[k] k) : diff b := by
  let l' := l.comp (dx b).rangeRestrict
  refine ⟨liftFun l',liftDiff l' ?_⟩
  intro f g
  have he : (dx b).rangeRestrict (f*g)=ev b 1 g • (dx b).rangeRestrict f+
      ev b 1 f • (dx b).rangeRestrict g := Subtype.ext (dx_leib b f g)
  simp only [l',LinearMap.comp_apply,he,map_add,map_smul,smul_eq_mul,ev_apply]
  ring
lemma part_apply (l : LinearMap.range (dx b) →ₗ[k] k) (x : R b) :
    ev b 1 ((part b l).val x)=l ((dx b).rangeRestrict x) := by
  change l ((dx b).rangeRestrict (ls b 1 x))=_
  rw [ls_one]
end EAF.Alg
end

noncomputable section
namespace EAF.Alg
variable {Γ k : Type} [Group Γ] [Field k] {m : ℕ} (b : Γ →* MM k m)
lemma subrepr {V ι : Type} [AddCommGroup V] [Module k V] {W : Submodule k V} [Fintype ι]
    (B : Module.Basis ι k W) (x : W) : ∑ i, B.coord i x • (B i).val=x.val := by
  have h := congrArg W.subtype (B.sum_repr x)
  rw [map_sum] at h
  simp_rw [map_smul] at h
  exact h
lemma freeOverField (F V : Type) [Field F] [AddCommGroup V] [Module F V] : Module.Free F V := inferInstance
set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma euler : ∃ E : R b → R b,
    (∀ x y, E (x+y)=E x+E y) ∧ (∀ x y, E (x*y)=E x*y+x*E y) ∧
    (∀ x, E x ∈ aug b) ∧ (∀ x ∈ aug b, E x-x∈aug b^2) ∧
    ∀ x, (∀ D : diff b, D.val x=0) → E x=0 := by
  classical
  letI := dx_fin b
  letI := freeOverField k (LinearMap.range (dx b))
  let B := Module.finBasis k (LinearMap.range (dx b))
  choose u hu using fun i => (B i).property
  let v := fun i => red b (u i)
  let T := fun i => part b (B.coord i)
  let E := fun x : R b => ∑ i, v i*(T i).val x
  have hv (i) : v i ∈ aug b := red_aug b _
  have he (x : R b) : E x ∈ aug b :=
    (aug b).sum_mem fun i _ => (aug b).mul_mem_right _ (hv i)
  refine ⟨E,?_,?_,he,?_,?_⟩
  · intro x y;simp only [E,map_add,mul_add,Finset.sum_add_distrib]
  · intro x y
    simp only [E,leib,mul_add,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => (mul_assoc ..).symm
    · exact Finset.sum_congr rfl fun i _ => mul_left_comm ..
  · intro x hx
    have hh : dx b (E x)=dx b x := by
      unfold E
      rw [map_sum]
      have hh := subrepr B ((dx b).rangeRestrict x)
      refine Eq.trans ?_ hh
      apply Finset.sum_congr rfl
      intro i _
      rw [dx_leib,(aug_mem b _).mp (hv i),zero_smul,add_zero]
      change ev b 1 ((part b (B.coord i)).val x) • dx b (red b (u i)) = _ • (B i).val
      rw [part_apply,dx_mem b _ (red_aug b _),← dx_apply,hu]
    rw [dx_mem b _ (he x),dx_mem b _ hx] at hh
    exact Ideal.Quotient.eq_zero_iff_mem.mp (show Ideal.Quotient.mkₐ k (aug b^2) (E x-x)=0 by
      rw [map_sub,hh,sub_self])
  · intro x hx;simp [E,hx]
lemma eulerOrder {E : R b → R b}
    (ha : ∀ x y, E (x+y)=E x+E y) (hm : ∀ x y, E (x*y)=E x*y+x*E y)
    (h0 : ∀ x, E x ∈ aug b) (h1 : ∀ x ∈ aug b, E x-x∈aug b^2)
    (n : ℕ) (x : R b) (hx : x∈aug b^n) :
    E x-(n:k) • x ∈ aug b^(n+1) := by
  induction n generalizing x with
  | zero => simpa using h0 x
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro y hy z hz
      have ht := Ideal.mul_mem_mul (ih y hy) hz
      have hu := Ideal.mul_mem_mul hy (h1 z hz)
      rw [← pow_succ] at ht
      rw [← pow_add] at hu
      convert (aug b^(n+1+1)).add_mem ht hu using 1
      rw [hm,Nat.cast_succ,add_smul,one_smul,sub_mul,mul_sub,smul_mul_assoc]
      abel
    · intro x y hx hy
      rw [ha,smul_add,add_sub_add_comm]
      exact (aug b^_).add_mem hx hy
variable [CharZero k]
lemma germZero (x : R b) (hx : x∈aug b) (hd : ∀ D : diff b, D.val x=0) :
    ∃ r : R b, ev b 1 r=0 ∧ r*x=x := by
  letI := noether b
  obtain ⟨E,ha,hm,h0,h1,he⟩ := euler b
  have hall (n : ℕ) : x∈aug b^(n+1) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      have ht := eulerOrder b ha hm h0 h1 (n+1) x ih
      rw [he x hd,zero_sub,neg_mem_iff] at ht
      have hn : ((n+1:ℕ):k)≠0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      change x ∈ ((aug b)^(n+1+1)).restrictScalars k
      simpa only [inv_smul_smul₀ hn] using ((aug b)^(n+1+1)).restrictScalars k |>.smul_mem
        (((n+1:ℕ):k)⁻¹) ht
  have ht : x ∈ ⨅ n : ℕ, (aug b)^n • (⊤ : Submodule (R b) (R b)) := by
    apply (Submodule.mem_iInf _).mpr
    intro n
    rw [Ideal.smul_eq_mul,Ideal.mul_top]
    exact Ideal.pow_le_pow_right (Nat.le_succ n) (hall n)
  obtain ⟨r,hr⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff (aug b) x).mp ht
  exact ⟨_,r.property,hr⟩
end EAF.Alg
end

noncomputable section
namespace EAF.Alg
variable {Γ k : Type} [Group Γ] [Field k] {m : ℕ} {b : Γ →* MM k m}
lemma finiteViaSupport (f : R b)
    (h : ∀ x : Γ, ∃ p : R b, ev b x p≠0 ∧ ∀ y, ev b y p≠0 → f.val y=f.val x) :
    (Set.range f.val).Finite := by
  classical
  letI := noether b
  let A := fun p : R b => f.val '' {x | ev b x p≠0}
  let S : Ideal (R b) :=
    { add_mem' := by
        intro x y hx hy
        refine ((show (A x).Finite from hx).union hy).subset ?_
        rintro _ ⟨g,hg,rfl⟩
        by_cases he : ev b g x=0
        · right;exact ⟨g,fun hh => hg (by rw [map_add,he,hh,zero_add]),rfl⟩
        · left;exact ⟨g,he,rfl⟩
      carrier := {p | (A p).Finite}
      zero_mem' := by simp [A]
      smul_mem' := by
        intro a x hx
        refine (show (A x).Finite from hx).subset ?_
        rintro _ ⟨g,hg,rfl⟩
        exact ⟨g,fun hh => hg (by rw [smul_eq_mul,map_mul,hh,mul_zero]),rfl⟩ }
  obtain ⟨T,hT,he⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian S)
  have ht (p) (hp : p∈T) : (A p).Finite := by
    change p ∈ S
    rw [← he];exact Submodule.subset_span hp
  refine (hT.biUnion ht).subset ?_
  rintro _ ⟨x,rfl⟩
  obtain ⟨p,hp,hf⟩ := h x
  have hS : p ∈ S := by
    refine (Set.finite_singleton (f.val x)).subset ?_
    rintro _ ⟨y,hy,rfl⟩;exact hf y hy
  by_contra hn
  have hle : S ≤ RingHom.ker (ev b x).toRingHom := by
    rw [← he]
    apply Submodule.span_le.mpr
    intro q hq
    show ev b x q=0
    by_contra hh
    exact hn (Set.mem_biUnion hq ⟨x,hh,rfl⟩)
  exact hp (hle hS)
lemma finiteValues [CharZero k] (f : R b) (hf : ∀ D : diff b, D.val f=0) :
    (Set.range f.val).Finite := by
  apply finiteViaSupport
  intro x
  have hd (D : diff b) : D.val (red b (ls b x f))=0 := by
    rw [red,map_sub,invariant,hf,scalar,map_zero,sub_zero]
  obtain ⟨r,hr,he⟩ := germZero b _ (red_aug b _) hd
  refine ⟨1-ls b x⁻¹ r,?_,?_⟩
  · rw [map_sub,map_one,ev_apply,ls_apply,inv_mul_cancel,← ev_apply,hr,sub_zero];exact one_ne_zero
  intro y hy
  have ht := congrArg (ev b (x⁻¹*y)) he
  simp only [map_mul,red,map_sub,AlgHom.commutes,ev_apply,ls_apply,
    mul_inv_cancel_left,mul_one] at ht
  change r.val (x⁻¹*y)*(f.val y-f.val x)=f.val y-f.val x at ht
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show ev b y (1-ls b x⁻¹ r)*(f.val y-f.val x)=0 from ?_)).resolve_left hy
  rw [map_sub,map_one,ev_apply,ls_apply,sub_mul,one_mul,ht,sub_self]
end EAF.Alg
end

noncomputable section
namespace EAF.Alg
open Module
variable {Γ k : Type} [Group Γ] [Field k] {m : ℕ} {b : Γ →* MM k m}
lemma smallDim {V : Type} [AddCommGroup V] [Module k V] {U W : Submodule k V}
    [FiniteDimensional k W] (h : U ≤ W) : FiniteDimensional k U :=
  FiniteDimensional.of_injective (Submodule.inclusion h : U →ₗ[k] W) (Submodule.inclusion_injective h)
lemma locFin (D : diff b) (f : R b) :
    ∃ U : Submodule k (R b), FiniteDimensional k U ∧ f ∈ U ∧ ∀ x ∈ U, D.val x ∈ U := by
  obtain ⟨I,hI,v,u,he⟩ := splitLeft f
  let W := Submodule.span k (Set.range v)
  let U := Submodule.span k (Set.range fun j : ℕ => (D.val^j) f)
  have hleft (j : ℕ) (g : Γ) (x : R b) :
      (D.val^j) (ls b g x)=ls b g ((D.val^j) x) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ',mul_apply_eq_comp,ih,invariant,mul_apply_eq_comp]
  have ht : U ≤ W := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    have hh : (D.val^j) f=∑ i, ev b 1 ((D.val^j) (u i)) • v i := by
      apply extR
      intro g
      have hs := congrArg (fun x => ev b 1 ((D.val^j) x)) (he g)
      rw [hleft,ev_apply,ls_apply,mul_one] at hs
      rw [ev_apply,hs,map_sum,map_sum,map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,ev_apply b g,mul_comm]
    change (D.val^j) f ∈ W
    rw [hh]
    exact W.sum_mem fun i _ => W.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  letI : Module.Finite k W := Module.Finite.of_fg (Submodule.fg_span (Set.finite_range _))
  refine ⟨U,smallDim ht,
    Submodule.subset_span ⟨0,by simp⟩,?_⟩
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    exact Submodule.subset_span ⟨j+1,by dsimp only;rw [pow_succ',mul_apply_eq_comp]⟩
  | zero => rw [map_zero];exact U.zero_mem
  | add x y _ _ hx hy => rw [map_add];exact U.add_mem hx hy
  | smul a x _ hx => rw [map_smul];exact U.smul_mem a hx
set_option maxHeartbeats 600000 in
lemma spectral [IsAlgClosed k] (D : diff b) : ⨆ a, D.val.maxGenEigenspace a=⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro f
  obtain ⟨U,hU,hf,hu⟩ := locFin D f
  have hm : (⟨f,hf⟩ : U) ∈ ⨆ a, Module.End.maxGenEigenspace (R:=k) (M:=↥U) (D.val.restrict hu) a := by
    rw [Module.End.iSup_maxGenEigenspace_eq_top];exact Submodule.mem_top
  change (⟨f,hf⟩ : U) ∈ (⨆ a, D.val.maxGenEigenspace a).comap U.subtype
  have he : (⨆ a, Module.End.maxGenEigenspace (R:=k) (M:=↥U) (D.val.restrict hu) a) ≤
      (⨆ a, D.val.maxGenEigenspace a).comap U.subtype := by
    apply iSup_le
    intro a
    rw [Module.End.maxGenEigenspace,Module.End.genEigenspace_restrict]
    exact Submodule.comap_mono (le_iSup D.val.maxGenEigenspace a)
  exact he hm
lemma rescale [IsAlgClosed k] (D : diff b) (s : k →+ k) :
    ∃ E : End k (R b), ∀ a x, x ∈ D.val.maxGenEigenspace a → E x=s a • x := by
  classical
  let A := D.val.maxGenEigenspace
  have h : DirectSum.IsInternal A := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    D.val.independent_maxGenEigenspace (spectral D)
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap A) h
  let T := DirectSum.toModule k k (R b) (fun i => s i • (A i).subtype)
  refine ⟨T.comp e.symm.toLinearMap,fun a x hx => ?_⟩
  have he : e.symm x=DirectSum.lof k k (fun i => ↥(A i)) a ⟨x,hx⟩ :=
    e.symm_apply_eq.mpr (DirectSum.coeLinearMap_lof A a ⟨x,hx⟩).symm
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,he]
  unfold T;rw [DirectSum.toModule_lof];rfl
end EAF.Alg
end

noncomputable section
namespace EAF.Alg
open Module
variable {Γ k : Type} [Group Γ] [Field k] {m : ℕ} {b : Γ →* MM k m}
lemma productPow (D : diff b) (a c : k) (x y : R b) (i j : ℕ)
    (hx : ((D.val-a • 1)^i) x=0) (hy : ((D.val-c • 1)^j) y=0) :
    ((D.val-(a+c) • 1)^(i+j)) (x*y)=0 := by
  induction i generalizing x y j with
  | zero =>
    simp at hx
    simp [hx]
  | succ i ih =>
    induction j generalizing y with
    | zero => simp at hy;simp [hy]
    | succ j jh =>
      have ha := ih ((D.val-a • 1) x) y (j+1)
        (by rw [pow_succ,mul_apply_eq_comp] at hx;exact hx) hy
      have hb := jh ((D.val-c • 1) y)
        (by rw [pow_succ,mul_apply_eq_comp] at hy;exact hy)
      have he : (D.val-(a+c) • 1) (x*y)=((D.val-a • 1) x)*y+x*((D.val-c • 1) y) := by
        simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,leib,add_smul,
          mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc];abel
      rw [show i.succ+j.succ=(i.succ+j)+1 by omega,pow_succ,mul_apply_eq_comp,he,map_add,hb,add_zero]
      rwa [show i.succ+j=i+(j+1) by omega]
lemma shiftPow (D : diff b) (a : k) (x : R b) (g : Γ) (i : ℕ) :
    ((D.val-a • 1)^i) (ls b g x)=ls b g (((D.val-a • 1)^i) x) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,mul_apply_eq_comp]
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,invariant,map_sub,map_smul]
lemma grade [IsAlgClosed k] (D : diff b) (s : k →+ k) :
    ∃ E : diff b, ∀ a x, x ∈ D.val.maxGenEigenspace a → E.val x=s a • x := by
  obtain ⟨E,hE⟩ := rescale D s
  have htop (x : R b) : x ∈ ⨆ a, D.val.maxGenEigenspace a := by
    rw [spectral];exact Submodule.mem_top
  refine ⟨⟨E,?_,?_⟩,hE⟩
  · intro x y
    revert y
    refine Submodule.iSup_induction (motive:=fun x => ∀ y, E (x*y)=E x*y+x*E y) _ (htop x) ?_ ?_ ?_
    · intro a x hx y
      refine Submodule.iSup_induction (motive:=fun y => E (x*y)=E x*y+x*E y) _ (htop y) ?_ ?_ ?_
      · intro c y hy
        have hxy : x*y ∈ D.val.maxGenEigenspace (a+c) := by
          obtain ⟨i,hi⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hx
          obtain ⟨j,hj⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hy
          exact (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨_,productPow D a c x y i j hi hj⟩
        rw [hE _ _ hxy,hE _ _ hx,hE _ _ hy,map_add,add_smul,smul_mul_assoc,mul_smul_comm]
      · simp
      · intro y z hy hz;rw [mul_add,map_add,hy,hz,map_add,mul_add,mul_add];abel
    · simp
    · intro x z hx hz y;rw [add_mul,map_add,hx,hz,map_add,add_mul,add_mul];abel
  · intro g x
    refine Submodule.iSup_induction (motive:=fun x => E (ls b g x)=ls b g (E x)) _ (htop x) ?_ ?_ ?_
    · intro a y hy
      have hs : ls b g y ∈ D.val.maxGenEigenspace a := by
        obtain ⟨i,hi⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hy
        exact (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨i,by rw [shiftPow,hi,map_zero]⟩
      rw [hE _ _ hs,hE _ _ hy,map_smul]
    · simp
    · intro x y hx hy;rw [map_add,map_add,hx,hy,map_add,map_add]
end EAF.Alg
end

noncomputable section
namespace EAF.Alg
open Module
variable {Γ k V : Type} [Group Γ] [Field k] {m : ℕ} {b : Γ →* MM k m}
  [AddCommGroup V] [Module k V]
structure Rep (b : Γ →* MM k m) (V : Type) [AddCommGroup V] [Module k V] where
  act : Γ →* End k V
  ok : ∀ (v : V) (l : Dual k V), (fun g => l (act g v)) ∈ R b
namespace Rep
variable (ρ : Rep b V)
def coeff (v : V) (l : Dual k V) : R b := ⟨_,ρ.ok v l⟩
lemma coeff_apply (v : V) (l : Dual k V) (g : Γ) : (ρ.coeff v l).val g=l (ρ.act g v) := rfl
lemma coeff_left (v : V) (l : Dual k V) (g : Γ) :
    ls b g (ρ.coeff v l)=ρ.coeff v (l.comp (ρ.act g)) := by
  apply Subtype.ext;funext x;rw [ls_apply,coeff_apply,map_mul];rfl
lemma coeff_right (v : V) (l : Dual k V) (g : Γ) :
    rs b g (ρ.coeff v l)=ρ.coeff (ρ.act g v) l := by
  apply Subtype.ext;funext x;rw [rs_apply,coeff_apply,map_mul];rfl
def coeffL (v : V) : Dual k V →ₗ[k] R b where
  toFun l := ρ.coeff v l
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def coeffR (l : Dual k V) : V →ₗ[k] R b where
  toFun v := ρ.coeff v l
  map_add' x y := by
    apply Subtype.ext;funext g
    change l (ρ.act g (x+y))=l (ρ.act g x)+l (ρ.act g y)
    rw [map_add,map_add]
  map_smul' a x := by
    apply Subtype.ext;funext g
    change l (ρ.act g (a • x))=a • l (ρ.act g x)
    rw [map_smul,map_smul]
variable [FiniteDimensional k V]
lemma sep {x y : V} (h : ∀ l : Dual k V, l x=l y) : x=y := by
  apply (Module.evalEquiv k V).injective
  apply LinearMap.ext;exact h
def tangent (D : diff b) : End k V where
  toFun v := (Module.evalEquiv k V).symm ((atOne D).comp (ρ.coeffL v))
  map_add' x y := by
    rw [← map_add]
    congr 1
    apply LinearMap.ext
    intro l
    exact congrArg (atOne D) ((ρ.coeffR l).map_add x y) |>.trans (map_add _ _ _)
  map_smul' a x := by
    change _=a • _
    rw [← map_smul]
    congr 1
    apply LinearMap.ext
    intro l
    exact congrArg (atOne D) ((ρ.coeffR l).map_smul a x) |>.trans (map_smul _ _ _)
lemma tanEval (D : diff b) (v : V) (l : Dual k V) :
    l (ρ.tangent D v)=atOne D (ρ.coeff v l) := by
  exact congrArg (fun h : Dual k (Dual k V) => h l)
    ((Module.evalEquiv k V).apply_symm_apply ((atOne D).comp (ρ.coeffL v)))
def d : diff b →ₗ[k] End k V where
  toFun D := ρ.tangent D
  map_add' D E := by
    apply LinearMap.ext
    intro x
    apply sep (k:=k);intro l
    rw [LinearMap.add_apply,map_add,tanEval,tanEval,tanEval];rfl
  map_smul' a D := by
    apply LinearMap.ext
    intro x
    apply sep (k:=k);intro l
    change l (ρ.tangent _ _)=l (a • ρ.tangent D x)
    rw [map_smul,tanEval,tanEval];rfl
lemma dEval (D : diff b) (v : V) (l : Dual k V) :
    l (ρ.d D v)=atOne D (ρ.coeff v l) := ρ.tanEval D v l
lemma intertwine (D : diff b) (v : V) (l : Dual k V) :
    D.val (ρ.coeff v l)=ρ.coeff (ρ.d D v) l := by
  apply extR;intro g
  rw [← atOne_apply,coeff_left,← dEval,ev_apply,coeff_apply];rfl
lemma dCom (D E : diff b) : ρ.d (com D E)=ρ.d D * ρ.d E-ρ.d E * ρ.d D := by
  apply LinearMap.ext
  intro v
  apply sep (k:=k);intro l
  rw [LinearMap.sub_apply,map_sub,mul_apply_eq_comp,mul_apply_eq_comp,dEval,dEval,dEval]
  change ev b 1 ((com D E).val _) = _
  rw [comApply]
  simp only [atOne,LinearMap.comp_apply,AlgHom.toLinearMap_apply,intertwine,map_sub]
lemma dAdj (g : Γ) (D : diff b) : ρ.d (adj g D)=ρ.act g*ρ.d D*ρ.act g⁻¹ := by
  apply LinearMap.ext
  intro v
  apply sep (k:=k);intro l
  rw [dEval,mul_apply_eq_comp,mul_apply_eq_comp]
  change ((adj g D).val (ρ.coeff v l)).val 1=_
  rw [adjApply,rs_apply,coeff_right,intertwine,one_mul,coeff_apply]
lemma dShift (a : k) (D : diff b) (i : ℕ) (v : V) (l : Dual k V) :
    ((D.val-a • 1)^i) (ρ.coeff v l)=ρ.coeff (((ρ.d D-a • 1)^i) v) l := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',pow_succ' (ρ.d D-a • 1),mul_apply_eq_comp,mul_apply_eq_comp,ih,
      LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,intertwine,
      LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self]
    exact (map_sub (ρ.coeffR l) _ _ |>.trans
      (congrArg (_ - ·) (map_smul (ρ.coeffR l) a _))).symm
lemma dGrade {D E : diff b} {s : k →+ k}
    (he : ∀ a x, x ∈ D.val.maxGenEigenspace a → E.val x=s a • x)
    (a : k) (v : V) (hv : v ∈ (ρ.d D).maxGenEigenspace a) : ρ.d E v=s a • v := by
  apply sep (k:=k);intro l
  obtain ⟨i,hi⟩ := (End.mem_maxGenEigenspace _ _ _).mp hv
  have hm : ρ.coeff v l ∈ D.val.maxGenEigenspace a := by
    exact (End.mem_maxGenEigenspace _ _ _).mpr ⟨i,by rw [dShift,hi];exact (ρ.coeffR l).map_zero⟩
  rw [dEval]
  change ev b 1 (E.val (ρ.coeff v l))=_
  rw [he _ _ hm,map_smul,map_smul l,ev_apply,coeff_apply,map_one,one_apply_eq_self]
end Rep
end EAF.Alg
end

noncomputable section
namespace EAF.Alg
variable {Γ k : Type} [Group Γ] [Field k] {m : ℕ} (b : Γ →* MM k m)
lemma regLinear {V : Type} [AddCommGroup V] [Module k V] {ι : Type} [Fintype ι]
    (B : Module.Basis ι k V) (v : Γ → V)
    (hv : ∀ i, (fun g => B.coord i (v g)) ∈ R b) (l : Module.Dual k V) :
    (fun g => l (v g)) ∈ R b := by
  have he : (fun g => l (v g))=(fun g => ∑ i, B.coord i (v g)*l (B i)) := by
    funext g
    have h := congrArg l (B.sum_repr (v g))
    rw [map_sum] at h
    simp_rw [map_smul,smul_eq_mul] at h
    exact h.symm
  rw [he]
  apply sumReg
  intro i
  exact (R b).mul_mem (hv i) (konst b _)
def main : Rep b (Fin m → k) where
  act := { toFun := fun g => Matrix.toLin' (b g)
           map_one' := by rw [map_one,Matrix.toLin'_one];rfl
           map_mul' := by intro g h;rw [map_mul,Matrix.toLin'_mul];rfl }
  ok := by
    intro v l
    apply regLinear b (Pi.basisFun k (Fin m)) _ _ l
    intro i
    change (fun g => (Pi.basisFun k (Fin m)).repr ((b g).mulVec v) i) ∈ R b
    simp only [Pi.basisFun_repr,Matrix.mulVec,dotProduct]
    apply sumReg
    intro j
    exact (R b).mul_mem (reg b i j) (konst b _)
def matrixB : MM (R b) m := Matrix.of fun i j => ⟨_,reg b i j⟩
def matrixInv : MM (R b) m := Matrix.of fun i j => ⟨_,invreg b i j⟩
lemma matrixUnit : matrixB b * matrixInv b=1 := by
  apply Matrix.ext;intro i j
  apply extR
  intro g
  have he : b g*b g⁻¹=1 := by rw [← map_mul,mul_inv_cancel,map_one]
  rw [Matrix.mul_apply,map_sum]
  simp only [map_mul,show ∀ i j,ev b g (matrixB b i j)=b g i j from fun _ _ => rfl,
    show ∀ i j,ev b g (matrixInv b i j)=b g⁻¹ i j from fun _ _ => rfl]
  rw [← Matrix.mul_apply,he,Matrix.one_apply,Matrix.one_apply,apply_ite (ev b g),map_one,map_zero]
lemma mainZero (D : diff b) (h : (main b).d D=0) (i j : Fin m) :
    D.val (matrixB b i j)=0 := by
  have he : matrixB b i j=(main b).coeff (Pi.single j 1) (LinearMap.proj i) := by
    apply Subtype.ext;funext g
    change b g i j=(b g).mulVec (Pi.single j 1) i
    simp [Matrix.mulVec,dotProduct,Pi.single_apply]
  rw [he,Rep.intertwine,h,LinearMap.zero_apply]
  exact ((main b).coeffR _).map_zero
lemma invZero (D : diff b) (h : (main b).d D=0) (i j : Fin m) :
    D.val (matrixInv b i j)=0 := by
  have ht : matrixInv b*matrixB b=1 := by
    exact mul_eq_one_comm.mp (matrixUnit b)
  let X : MM (R b) m := Matrix.of fun i j => D.val (matrixInv b i j)
  have he : matrixB b*X=0 := by
    apply Matrix.ext;intro a c
    have hh := congrArg D.val (congrArg (fun A : MM (R b) m => A a c) (matrixUnit b))
    simp only [Matrix.mul_apply,map_sum,leib,mainZero b D h,zero_mul,zero_add,
      Matrix.one_apply,apply_ite D.val,done',map_zero,ite_self] at hh
    exact hh
  have hz : X=0 := by
    rw [← one_mul X,← ht,mul_assoc,he,mul_zero]
  exact congrArg (fun A : MM (R b) m => A i j) hz
def diffGroup : AddCommGroup (diff b) := @Submodule.addCommGroup k (Module.End k (R b)) _ _ _ (diff b)
lemma faithful : Function.Injective (main b).d := by
  letI : AddCommGroup (diff b) := diffGroup b
  intro D₁ D₂ he
  apply sub_eq_zero.mp
  let D := D₁-D₂
  have h : (main b).d D=0 := by rw [show D = D₁-D₂ from rfl,map_sub,he,sub_self]
  apply Subtype.ext
  apply LinearMap.ext
  rintro ⟨f,hf⟩
  change D.val ⟨f,hf⟩=0
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨⟨i,j⟩,rfl⟩|⟨⟨i,j⟩,rfl⟩
    · exact mainZero b D h i j
    · exact invZero b D h i j
  | algebraMap x => exact scalar D x
  | add x y hx hy h1 h2 =>
    change D.val (⟨x,hx⟩+⟨y,hy⟩)=0
    rw [map_add,h1,h2,add_zero]
  | mul x y hx hy h1 h2 =>
    change D.val (⟨x,hx⟩*⟨y,hy⟩)=0
    rw [leib,h1,h2,zero_mul,mul_zero,add_zero]
end EAF.Alg
end

noncomputable section
namespace EAF.Alg
open Module LinearMap
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
lemma nilAux (X : End k V) (h : ∀ v, ∃ i : ℕ, (X^i) v=0) : IsNilpotent X := by
  have he : X.maxGenEigenspace 0=⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro v
    rw [End.mem_maxGenEigenspace,zero_smul,sub_zero]
    exact h v
  rw [End.maxGenEigenspace_eq,End.genEigenspace_nat,zero_smul,sub_zero,LinearMap.ker_eq_top] at he
  exact ⟨_,he⟩
lemma nilShift [IsAlgClosed k] (X Z : End k V) (f : k → k)
    (hf : ∀ a v, v ∈ X.maxGenEigenspace a → Z v=f a • ((X-a • 1) v)) : IsNilpotent Z := by
  apply nilAux
  intro v
  have ht : v ∈ ⨆ a, X.maxGenEigenspace a := by
    rw [End.iSup_maxGenEigenspace_eq_top];exact Submodule.mem_top
  have h : v ∈ Z.maxGenEigenspace 0 := by
    refine Submodule.iSup_induction (motive:=fun v => v ∈ Z.maxGenEigenspace 0) _ ht ?_ (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
    intro a u hu
    rw [End.mem_maxGenEigenspace,zero_smul,sub_zero]
    obtain ⟨i,hi⟩ := (End.mem_maxGenEigenspace _ _ _).mp hu
    refine ⟨i,?_⟩
    clear hu
    induction i generalizing u with
    | zero => simpa using hi
    | succ i ih =>
      rw [pow_succ,mul_apply_eq_comp,hf a u ((End.mem_maxGenEigenspace _ _ _).mpr ⟨_,hi⟩),map_smul]
      rw [pow_succ,mul_apply_eq_comp] at hi
      rw [ih _ hi,smul_zero]
  simpa using (End.mem_maxGenEigenspace _ _ _).mp h
lemma traceDiag {ι : Type} [Fintype ι] (B : Basis ι k V) (X : End k V)
    (l : ι → k) (h : ∀ i, X (B i)=l i • B i) : trace k V X=∑ i,l i := by
  classical
  rw [trace_eq_matrix_trace k B,Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.diag_apply,LinearMap.toMatrix_apply,h]
variable [CharZero k]
lemma rationalTrick {ι : Type} [Fintype ι] (a : ι → k)
    (hf : ∀ f : Dual ℚ k, ∑ i,(f (a i)) • a i=0) (i : ι) : a i=0 := by
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro f
  have he : ∑ i, (f (a i))^2=0 := by
    simpa only [map_sum,map_smul,map_zero,smul_eq_mul,sq] using congrArg f (hf f)
  exact eq_zero_of_pow_eq_zero ((Finset.sum_eq_zero_iff_of_nonneg
    (fun x _ => sq_nonneg (f (a x)))).mp he i (Finset.mem_univ _))
variable {Γ : Type} [Group Γ] {m : ℕ} {b : Γ →* MM k m} [IsAlgClosed k]
lemma traceNil (ρ : Rep b V) (D : diff b)
    (h : ∀ s : k →+ k, ∀ E : diff b,
      (∀ a x, x ∈ D.val.maxGenEigenspace a → E.val x=s a • x) →
      trace k V (ρ.d D*ρ.d E)=0) : IsNilpotent (ρ.d D) := by
  classical
  let X := ρ.d D
  let B := (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    X.independent_maxGenEigenspace X.iSup_maxGenEigenspace_eq_top)
  let ι := (a : k) × Fin (finrank k (X.maxGenEigenspace a))
  let v : Basis ι k V := B.collectedBasis (fun a => Module.finBasis k _)
  letI := FiniteDimensional.fintypeBasisIndex v
  let a : ι → k := Sigma.fst
  have hv (i : ι) : v i ∈ X.maxGenEigenspace (a i) := B.collectedBasis_mem _ i
  obtain ⟨S,hs⟩ := grade D (AddMonoidHom.id k)
  have hS (r : k) (u : V) (hu : u∈X.maxGenEigenspace r) : ρ.d S u=r • u :=
    ρ.dGrade hs r u hu
  have hn : IsNilpotent (X-ρ.d S) := by
    apply nilShift X _ (fun _ => 1)
    intro r u hu
    rw [LinearMap.sub_apply,hS _ _ hu,one_smul,LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self]
  suffices ρ.d S=0 by rwa [this,sub_zero] at hn
  suffices ∀ i, a i=0 by
    apply v.ext
    intro i
    rw [hS _ _ (hv i),this,zero_smul,LinearMap.zero_apply]
  apply rationalTrick
  intro f
  let s : k →+ k := (algebraMap ℚ k).toAddMonoidHom.comp f.toAddMonoidHom
  obtain ⟨E,he⟩ := grade D s
  have hh : IsNilpotent (X*ρ.d E-ρ.d S*ρ.d E) := by
    apply nilShift X _ s
    intro r u hu
    rw [LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,ρ.dGrade he _ _ hu,
      map_smul,map_smul,hS _ _ hu,LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,smul_sub]
  have ht := isNilpotent_iff_eq_zero.mp (LinearMap.isNilpotent_trace_of_isNilpotent hh)
  rw [map_sub,sub_eq_zero] at ht
  have hd : trace k V (ρ.d S*ρ.d E) = ∑ i, (f (a i)) • a i := by
    apply traceDiag v
    intro i
    rw [mul_apply_eq_comp,ρ.dGrade he _ _ (hv i),map_smul,hS _ _ (hv i),smul_smul,Algebra.smul_def]
    rfl
  exact hd.symm.trans (ht.symm.trans (h s E he))
end EAF.Alg
end

noncomputable section
namespace EAF.Alg
open Module
variable {Γ k V : Type} [Group Γ] [Field k] {m : ℕ} {b : Γ →* MM k m}
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
def invariantSpace (ρ : Rep b V) (U : Submodule k V) :=
  ∀ g x, x∈U → ρ.act g x∈U
def completely (ρ : Rep b V) :=
  ∀ U, invariantSpace ρ U → ∃ L, invariantSpace ρ L ∧ IsCompl U L
def closed (J : Submodule k (diff b)) :=
  (∀ g D, D∈J → adj g D ∈ J) ∧ (∀ D E, E∈J → com D E ∈ J)
lemma stableD (ρ : Rep b V) {U : Submodule k V} (hu : invariantSpace ρ U)
    (D : diff b) (x : V) (hx : x∈U) : ρ.d D x∈U := by
  apply (Submodule.Quotient.mk_eq_zero U).mp
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro l
  change (l.comp U.mkQ) (ρ.d D x)=0
  rw [ρ.dEval]
  have ht : ρ.coeff x (l.comp U.mkQ)=0 := by
    apply Subtype.ext;funext g
    rw [Rep.coeff_apply,LinearMap.comp_apply,Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero U).mpr (hu g x hx),map_zero];rfl
  rw [ht,map_zero]
lemma engel (ρ : Rep b V) (hs : completely ρ)
    (J : Submodule k (diff b)) (hc : closed J) (hn : ∀ D ∈ J, IsNilpotent (ρ.d D)) :
    ∀ D ∈ J, ρ.d D=0 := by
  letI : LieRing (End k V) := LieRing.ofAssociativeRing
  let L : LieSubalgebra k (End k V) :=
    { toSubmodule := J.map ρ.d
      lie_mem' := by
        rintro _ _ ⟨D,hd,rfl⟩ ⟨E,he,rfl⟩
        exact ⟨_,hc.2 D E he,ρ.dCom D E⟩ }
  have hn' : LieModule.IsNilpotent L V := by
    apply (LieModule.isNilpotent_iff_forall' (R:=k)).mpr
    rintro ⟨_,D,hd,rfl⟩
    exact hn D hd
  let U := ⨅ D : J, LinearMap.ker (ρ.d D.val)
  have hU (x : V) : x∈U ↔ ∀ D ∈ J, ρ.d D x=0 := by
    simp only [U,Submodule.mem_iInf,LinearMap.mem_ker,Subtype.forall]
  have hu : invariantSpace ρ U := by
    intro g x hx
    apply (hU _).mpr
    intro D hd
    have hh := (hU x).mp hx _ (hc.1 g⁻¹ D hd)
    rw [ρ.dAdj,inv_inv,mul_apply_eq_comp,mul_apply_eq_comp] at hh
    have he := congrArg (ρ.act g) hh
    rwa [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self,map_zero] at he
  obtain ⟨W,hw,hp⟩ := hs U hu
  have h0 (i : ℕ) (x : V) (hx : x∈W) (hi : x∈LieSubmodule.ucs i (⊥ : LieSubmodule k L V)) :
      x=0 := by
    induction i generalizing x with
    | zero => exact (LieSubmodule.mem_bot _).mp hi
    | succ i ih =>
      rw [LieSubmodule.ucs_succ] at hi
      apply Submodule.disjoint_def.mp hp.disjoint x _ hx
      apply (hU _).mpr
      intro D hd
      have hmem : ρ.d D∈L := ⟨D,hd,rfl⟩
      exact ih _ (stableD ρ hw D x hx) (hi ⟨_,hmem⟩)
  obtain ⟨i,hi⟩ := (LieModule.isNilpotent_iff_exists_ucs_eq_top k).mp hn'
  have hz : W=⊥ := W.eq_bot_iff.mpr fun x hx => h0 i x hx (by rw [hi];exact LieSubmodule.mem_top _)
  have he : U=⊤ := by simpa [hz] using hp.sup_eq_top
  intro D hd
  apply LinearMap.ext
  intro x
  exact (hU x).mp (by rw [he];exact Submodule.mem_top) _ hd
end EAF.Alg
end

noncomputable section
namespace EAF.Alg
open Module LinearMap
variable {Γ k V : Type} [Group Γ] [Field k] {m : ℕ} {b : Γ →* MM k m}
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
def test (ρ : Rep b V) (J : Submodule k (diff b)) : diff b →ₗ[k] Dual k J where
  toFun X :=
    { toFun := fun Y => trace k V (ρ.d X * ρ.d Y.val)
      map_add' := by intro Y Z;simp [mul_add]
      map_smul' := by intro a Y;simp [mul_smul_comm] }
  map_add' := by
    intro X Y;apply LinearMap.ext;intro Z
    simp [add_mul]
  map_smul' := by
    intro a X;apply LinearMap.ext;intro Z
    simp [smul_mul_assoc]
def perp (ρ : Rep b V) (J : Submodule k (diff b)) := ker (test ρ J)
lemma perp_def (ρ : Rep b V) (J : Submodule k (diff b)) (D : diff b) :
    D∈perp ρ J ↔ ∀ E∈J, trace k V (ρ.d D*ρ.d E)=0 := by
  change test ρ J D=0 ↔ _
  constructor
  · intro h E he
    change test ρ J D ⟨E,he⟩=0
    rw [h];rfl
  · intro h
    apply LinearMap.ext
    intro E
    exact h _ E.property
lemma kerClosed (ρ : Rep b V) : closed (ker ρ.d) := by
  constructor
  · intro g D h;rw [mem_ker,ρ.dAdj,mem_ker.mp h,mul_zero,zero_mul]
  · intro D E h;rw [mem_ker,ρ.dCom,mem_ker.mp h,mul_zero,zero_mul,sub_self]
lemma perpClosed (ρ : Rep b V) {J : Submodule k (diff b)} (h : closed J) :
    closed (perp ρ J) := by
  constructor
  · intro g D hd
    apply (perp_def ..).mpr
    intro E he
    have ht := (perp_def ..).mp hd _ (h.1 g⁻¹ E he)
    rw [ρ.dAdj,inv_inv] at ht
    rw [ρ.dAdj,mul_assoc,mul_assoc,trace_mul_comm]
    simpa only [mul_assoc] using ht
  · intro D E he
    apply (perp_def ..).mpr
    intro F hf
    have ht := (perp_def ..).mp he _ (h.2 D F hf)
    rw [ρ.dCom,mul_sub,map_sub,sub_eq_zero] at ht
    rw [ρ.dCom,sub_mul,map_sub,sub_eq_zero,mul_assoc,mul_assoc,trace_mul_comm]
    simpa only [mul_assoc] using ht.symm
variable [CharZero k] [IsAlgClosed k]
lemma noIntersection (hs : completely (main b)) (ρ : Rep b V) :
    Disjoint (perp ρ ⊤) (perp (main b) (ker ρ.d)) := by
  let J := perp ρ ⊤ ⊓ perp (main b) (ker ρ.d)
  have h0 := perpClosed ρ (J:=⊤) ⟨fun _ _ _ => Submodule.mem_top,fun _ _ _ => Submodule.mem_top⟩
  have h1 := perpClosed (main b) (kerClosed ρ)
  have hc : closed J :=
    ⟨fun g D h => ⟨h0.1 g D h.1,h1.1 g D h.2⟩,fun D E h => ⟨h0.2 D E h.1,h1.2 D E h.2⟩⟩
  have hn (D : diff b) (hd : D∈J) : IsNilpotent ((main b).d D) := by
    have he := traceNil ρ D (fun _ E _ => (perp_def ..).mp hd.1 E Submodule.mem_top)
    apply traceNil
    intro s E hE
    apply (perp_def ..).mp hd.2
    rw [mem_ker]
    apply LinearMap.ext
    intro v
    have hv : v∈(ρ.d D).maxGenEigenspace 0 := by
      obtain ⟨n,hn⟩ := he
      rw [End.mem_maxGenEigenspace,zero_smul,sub_zero]
      exact ⟨n,by rw [hn];rfl⟩
    rw [ρ.dGrade hE _ _ hv,map_zero,zero_smul];rfl
  apply Submodule.disjoint_def.mpr
  intro D hD hK
  exact (faithful b) ((engel (main b) hs J hc hn D ⟨hD,hK⟩).trans (map_zero _).symm)
lemma dimFix {W : Type} [AddCommMonoid W] [Module k W] (f : W →ₗ[k] V) (hf : Function.Injective f)
    (K I : Submodule k W) (h : K ≤ I) (g : W →ₗ[k] Dual k K) (hd : Disjoint I (ker g)) :
    K=I := by
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup k
  letI : FiniteDimensional k W := FiniteDimensional.of_injective f hf
  let L := g.comp I.subtype
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    exact Subtype.ext (Submodule.disjoint_def.mp hd _ x.property (mem_ker.mpr hx))
  have he := LinearMap.finrank_le_finrank_of_injective hi
  rw [Subspace.dual_finrank_eq] at he
  exact Submodule.eq_of_le_of_finrank_le h he
lemma nondeg (hs : completely (main b)) (ρ : Rep b V) (D : diff b)
    (h : ∀ E, trace k V (ρ.d D * ρ.d E)=0) : ρ.d D=0 := by
  let I := perp ρ ⊤
  let K := ker ρ.d
  have hle : K ≤ I := by
    intro X hx
    apply (perp_def ..).mpr
    intro Y _
    rw [mem_ker.mp hx,zero_mul,map_zero]
  have heq := dimFix (main b).d (faithful b) K I hle (test (main b) K) (noIntersection hs ρ)
  apply mem_ker.mp
  change D ∈ K
  rw [heq]
  exact (perp_def ..).mpr fun E _ => h E
end EAF.Alg
end

noncomputable section
namespace EAF.Alg
open Module LinearMap
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {J : Submodule k (End k V)}
def trPair (J : Submodule k (End k V)) : J →ₗ[k] Dual k J where
  toFun X :=
    { toFun := fun Y => trace k V (X.val*Y.val)
      map_add' := by intro Y Z;simp [mul_add]
      map_smul' := by intro a Y;simp [mul_smul_comm] }
  map_add' := by intro X Y;apply LinearMap.ext;intro Z;simp [add_mul]
  map_smul' := by intro a X;apply LinearMap.ext;intro Z;simp [smul_mul_assoc]
lemma injDualSurj (f : V →ₗ[k] Dual k V) (hf : Function.Injective f) : Function.Surjective f :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=f)
    (by rw [Subspace.dual_finrank_eq])).mp hf
lemma dualExists (h : Function.Injective (trPair J)) (l : Dual k J) :
    ∃ Y : J, ∀ X : J, trace k V (Y.val*X.val)=l X := by
  obtain ⟨Y,hy⟩ := injDualSurj _ h l
  refine ⟨Y,fun X => ?_⟩
  change trPair J Y X=l X
  rw [hy]
variable {ι : Type} [Fintype ι] (B : Basis ι k J) (Y : ι → J)
def cas := ∑ i, (B i).val * (Y i).val
lemma casTrace (hy : ∀ i (X : J), trace k V ((Y i).val*X.val)=B.coord i X) :
    trace k V (cas B Y) = (Fintype.card ι : k) := by
  classical
  rw [cas,map_sum]
  have he (i : ι) : trace k V ((B i).val*(Y i).val)=1 := by
    rw [trace_mul_comm,hy];simp
  simp [he]
lemma casComm (hy : ∀ i (X : J), trace k V ((Y i).val*X.val)=B.coord i X)
    (hi : Function.Injective (trPair J)) (g r : End k V) (hg : g*r=1) (hr : r*g=1)
    (h1 : ∀ X∈J, g*X*r∈J) (h2 : ∀ X∈J, r*X*g∈J) :
    g*cas B Y=cas B Y*g := by
  let F : J →ₗ[k] J :=
    { toFun := fun X => ⟨_,h1 _ X.property⟩
      map_add' := by intro X Z;apply Subtype.ext;simp [mul_add,add_mul]
      map_smul' := by intro a X;apply Subtype.ext;simp [smul_mul_assoc,mul_smul_comm] }
  let R (X : J) : J := ⟨_,h2 _ X.property⟩
  have hin (X : J) : F (R X)=X := by
    apply Subtype.ext
    change g*(r*X.val*g)*r=X.val
    rw [← mul_assoc,← mul_assoc,hg,one_mul,mul_assoc,hg,mul_one]
  have htrace (i) (X : J) : trace k V ((F (Y i)).val*X.val)=B.coord i (R X) := by
    rw [← hy]
    change trace k V (g*(Y i).val*r*X.val)=trace k V ((Y i).val*(r*X.val*g))
    rw [mul_assoc,mul_assoc,trace_mul_comm];simp only [mul_assoc]
  have hsum (j : ι) : ∑ i, B.coord j (F (B i)) • F (Y i)=Y j := by
    apply hi
    apply LinearMap.ext
    intro X
    change trace k V ((∑ i, B.coord j (F (B i)) • F (Y i) : J).val*X.val)=
      trace k V ((Y j).val*X.val)
    rw [Submodule.coe_sum,Finset.sum_mul,map_sum,hy]
    have hh := congrArg (fun Z => B.coord j (F Z)) (B.sum_repr (R X))
    rw [map_sum,map_sum,hin] at hh
    rw [← hh]
    apply Finset.sum_congr rfl
    intro i _
    rw [Submodule.coe_smul_of_tower,smul_mul_assoc,map_smul,htrace,map_smul,map_smul]
    exact mul_comm _ _
  have H : g*cas B Y*r=cas B Y := by
    calc
      _ = ∑ i, (F (B i)).val*(F (Y i)).val := by
        rw [cas,Finset.mul_sum,Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        change _=g*(B i).val*r*(g*(Y i).val*r)
        simp only [mul_assoc,← mul_assoc r g,hr,one_mul]
      _ = ∑ i, ∑ j, (B j).val*(B.coord j (F (B i)) • (F (Y i)).val) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => lhs;rw [← B.sum_repr (F (B i)),Submodule.coe_sum]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [Submodule.coe_smul_of_tower,smul_mul_assoc,mul_smul_comm];rfl
      _ = _ := by
        rw [Finset.sum_comm,cas]
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.mul_sum]
        have hh := congrArg J.subtype (hsum j)
        rw [map_sum] at hh
        simp_rw [map_smul] at hh
        exact congrArg ((B j).val * ·) hh
  exact (show g*cas B Y=g*cas B Y*r*g by rw [mul_assoc,hr,mul_one]).trans (congrArg (· * g) H)
end EAF.Alg
end

noncomputable section
namespace EAF.Alg
open Module LinearMap
variable {Γ k V W : Type} [Group Γ] [Field k] {m : ℕ} {b : Γ →* MM k m}
  [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup W] [Module k W]
lemma reduceEnd [IsAlgClosed k] (ρ : Rep b V) (q : V →ₗ[k] W) (X : End k V)
    (hn : trace k V X≠0) (hc : ∀ g, ρ.act g*X=X*ρ.act g)
    (hq : ∀ x, q (X x)=0) (v : V) :
    ∃ U : Submodule k V, invariantSpace ρ U ∧ U≠⊤ ∧ ∃ y∈U, q y=q v := by
  let U := X.maxGenEigenspace 0
  have hU (x : V) : x∈U ↔ ∃ n : ℕ, (X^n) x=0 := by
    rw [show U=X.maxGenEigenspace 0 from rfl,End.mem_maxGenEigenspace,zero_smul,sub_zero]
  refine ⟨U,?_,?_,?_⟩
  · intro g x hx
    obtain ⟨n,hn⟩ := (hU x).mp hx
    apply (hU _).mpr
    refine ⟨n,?_⟩
    rw [← mul_apply_eq_comp,← (show Commute (ρ.act g) X from hc g).pow_right n |>.eq,
      mul_apply_eq_comp,hn,map_zero]
  · intro he
    have hnil := nilAux X (fun x => (hU x).mp (by rw [he];exact Submodule.mem_top))
    exact hn (isNilpotent_iff_eq_zero.mp (isNilpotent_trace_of_isNilpotent hnil))
  · have ht : v ∈ ⨆ a, X.maxGenEigenspace a := by
      rw [End.iSup_maxGenEigenspace_eq_top];exact Submodule.mem_top
    refine Submodule.iSup_induction (motive:=fun x => ∃ y∈U, q y=q x) _ ht ?_
      ⟨0,U.zero_mem,rfl⟩ ?_
    · intro a x hx
      by_cases ha : a=0
      · subst a;exact ⟨x,hx,rfl⟩
      obtain ⟨n,hn⟩ := (End.mem_maxGenEigenspace _ _ _).mp hx
      refine ⟨0,U.zero_mem,?_⟩
      rw [map_zero,eq_comm]
      have h (j : ℕ) : q (((X-a • 1)^j) x)=(-a)^j • q x := by
        induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ',mul_apply_eq_comp,LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,
            map_sub,hq,map_smul,ih,pow_succ',mul_smul,neg_smul,zero_sub]
      have he := h n
      rw [hn,map_zero,eq_comm,smul_eq_zero] at he
      exact he.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr ha))
    · rintro x y ⟨u,hu,he⟩ ⟨v,hv,hf⟩
      exact ⟨u+v,U.add_mem hu hv,by rw [map_add,he,hf,map_add]⟩
lemma kills (ρ : Rep b V) (q : V →ₗ[k] W) (hq : ∀ g x, q (ρ.act g x)=q x)
    (D : diff b) (x : V) : q (ρ.d D x)=0 := by
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro l
  change (l.comp q) (ρ.d D x)=0
  rw [ρ.dEval]
  have hh : ρ.coeff x (l.comp q)=algebraMap k (R b) (l (q x)) := by
    apply Subtype.ext;funext g;rw [Rep.coeff_apply,comp_apply,hq];rfl
  rw [hh]
  change ev b 1 (D.val _)=_
  rw [scalar,map_zero]
variable [CharZero k] [IsAlgClosed k]
lemma finiteSub (J : Submodule k (End k V)) : FiniteDimensional k J := inferInstance
set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 120000 in
lemma shrink (hs : completely (main b)) (ρ : Rep b V) (q : V →ₗ[k] W)
    (hq : ∀ g x, q (ρ.act g x)=q x) (v : V) (h : ¬ ∀ D, ρ.d D=0) :
    ∃ U : Submodule k V, invariantSpace ρ U ∧ U≠⊤ ∧ ∃ y∈U, q y=q v := by
  classical
  let J := LinearMap.range ρ.d
  have hI : Function.Injective (trPair J) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨_,D,rfl⟩ he
    apply Subtype.ext
    apply nondeg hs ρ D
    intro E
    change trPair J ⟨ρ.d D,⟨_,rfl⟩⟩ ⟨ρ.d E,⟨_,rfl⟩⟩=0
    rw [he];rfl
  have hJ (g : Γ) (X) (hx : X∈J) : ρ.act g*X*ρ.act g⁻¹∈J := by
    obtain ⟨D,rfl⟩ := hx
    exact ⟨_,ρ.dAdj g D⟩
  letI := finiteSub J
  letI := freeOverField k J
  let B := finBasis k J
  choose Y hy using fun i => dualExists hI (B.coord i)
  refine reduceEnd ρ q (cas B Y) ?_ ?_ ?_ v
  · rw [casTrace B Y hy,Fintype.card_fin]
    have hn : J≠⊥ := by
      intro h0;apply h;intro D
      exact (Submodule.eq_bot_iff _).mp h0 (ρ.d D) ⟨D,rfl⟩
    letI := Submodule.nontrivial_iff_ne_bot.mpr hn
    exact Nat.cast_ne_zero.mpr (finrank_pos (R:=k) (M:=J)).ne'
  · intro g
    refine casComm B Y hy hI _ (ρ.act g⁻¹) ?_ ?_ (hJ g) ?_
    · rw [← map_mul,mul_inv_cancel,map_one]
    · rw [← map_mul,inv_mul_cancel,map_one]
    · simpa only [inv_inv] using hJ g⁻¹
  · intro x
    rw [cas,LinearMap.sum_apply,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨D,hD⟩ := (B i).property
    rw [mul_apply_eq_comp,← hD]
    exact kills ρ q hq D _
end EAF.Alg
end

noncomputable section
namespace EAF.Alg
open Module
variable {Γ k V W : Type} [Group Γ] [Field k] {m : ℕ} {b : Γ →* MM k m}
  [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup W] [Module k W]
def subRep (ρ : Rep b V) (U : Submodule k V) (hu : invariantSpace ρ U) : Rep b U where
  act :=
    { toFun := fun g => (ρ.act g).restrict (hu g)
      map_one' := by
        apply LinearMap.ext;intro v
        apply Subtype.ext
        change ρ.act 1 v.val=v.val
        rw [map_one,one_apply_eq_self]
      map_mul' := by
        intro g h
        apply LinearMap.ext;intro v
        apply Subtype.ext
        change ρ.act (g*h) v.val=ρ.act g (ρ.act h v.val)
        rw [map_mul,mul_apply_eq_comp] }
  ok := by
    intro v l
    obtain ⟨p,rfl⟩ := LinearMap.exists_extend l
    exact ρ.ok v.val p
variable [CharZero k]
lemma finiteOrbit (ρ : Rep b V) (h : ∀ D, ρ.d D=0) (v : V) :
    (Set.range (fun g => ρ.act g v)).Finite := by
  classical
  let B := finBasis k V
  let S := Set.range (fun g => ρ.act g v)
  let F := fun i => Set.range (ρ.coeff v (B.coord i)).val
  have hf (i) : (F i).Finite := finiteValues _ (fun D => by
    rw [ρ.intertwine,h,LinearMap.zero_apply]
    exact (ρ.coeffR _).map_zero)
  letI : ∀ i, Fintype (F i) := fun i => (hf i).fintype
  have ht (x : S) (i) : B.coord i x.val ∈ F i := by
    obtain ⟨y,g,rfl⟩ := x
    exact ⟨g,rfl⟩
  apply Set.finite_coe_iff.mp
  refine Finite.of_injective (fun x : S => fun i => (⟨_,ht x i⟩ : ↥(F i))) ?_
  intro x y he
  apply Subtype.ext
  apply B.repr.injective
  ext i
  exact congrArg Subtype.val (congrFun he i)
lemma orbitAvg (ρ : Rep b V) (q : V →ₗ[k] W) (hq : ∀ g x, q (ρ.act g x)=q x)
    (v : V) (h : ∀ D, ρ.d D=0) :
    ∃ x, q x=q v ∧ ∀ g, ρ.act g x=x := by
  classical
  let S := Set.range (fun g => ρ.act g v)
  letI : Fintype S := (finiteOrbit ρ h v).fintype
  letI : Nonempty S := ⟨⟨_,1,rfl⟩⟩
  let c : k := Fintype.card S
  have hn : c≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨c⁻¹ • ∑ x : S,x.val,?_,?_⟩
  · have he (x : S) : q x.val=q v := by obtain ⟨_,g,rfl⟩ := x;exact hq g v
    rw [map_smul,map_sum]
    simp only [he,Finset.sum_const,Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul k,inv_smul_smul₀ hn]
  · intro g
    have hm (a : Γ) (x : S) : ρ.act a x.val∈S := by
      obtain ⟨_,t,rfl⟩ := x
      exact ⟨a*t,by change ρ.act (a*t) v=_;rw [map_mul,mul_apply_eq_comp]⟩
    let e : S ≃ S :=
      { toFun := fun x => ⟨_,hm g x⟩
        invFun := fun x => ⟨_,hm g⁻¹ x⟩
        left_inv := fun x => Subtype.ext (show ρ.act g⁻¹ (ρ.act g x.val)=x.val by
          rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self])
        right_inv := fun x => Subtype.ext (show ρ.act g (ρ.act g⁻¹ x.val)=x.val by
          rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self]) }
    rw [map_smul,map_sum]
    exact congrArg (c⁻¹ • ·) (Equiv.sum_comp e (fun x : S => x.val))
variable [IsAlgClosed k]
lemma fixedAux (hs : completely (main b)) (N : ℕ) :
    ∀ (M : Type) [AddCommGroup M] [Module k M] [FiniteDimensional k M],
      finrank k M ≤ N → ∀ (ρ : Rep b M) (q : M →ₗ[k] W), (∀ g x, q (ρ.act g x)=q x) →
      ∀ v, ∃ x, q x=q v ∧ ∀ g, ρ.act g x=x := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro M _ _ _ hN ρ q hq v
    by_cases h : ∀ D, ρ.d D=0
    · exact orbitAvg ρ q hq v h
    obtain ⟨U,hu,hU,y,hy,he⟩ := shrink hs ρ q hq v h
    obtain ⟨z,hz,hf⟩ := ih (finrank k U) ((Submodule.finrank_lt hU).trans_le hN)
      U le_rfl (subRep ρ U hu) (q.comp U.subtype) (fun g x => hq g x.val) ⟨y,hy⟩
    exact ⟨z.val,hz.trans he,fun g => congrArg Subtype.val (hf g)⟩
end EAF.Alg
end

noncomputable section
namespace EAF.Alg
open Module
variable {Γ k V : Type} [Group Γ] [Field k] {m n : ℕ} {b : Γ →* MM k m}
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
lemma fixedOrbit [CharZero k] [IsAlgClosed k] (hs : completely (main b)) (ρ : Rep b V) (x : V) :
    ∃ y ∈ Submodule.span k (Set.range fun g => ρ.act g x-x), ∀ g, ρ.act g (x+y)=x+y := by
  let M := Submodule.span k (Set.range fun g => ρ.act g x-x)
  let F := Submodule.span k (Set.range fun g => ρ.act g x)
  have hx : x ∈ F := Submodule.subset_span ⟨1,by simp⟩
  have hh (g : Γ) : M.mkQ (ρ.act g x)=M.mkQ x :=
    (Submodule.Quotient.eq M).mpr (Submodule.subset_span ⟨g,rfl⟩)
  have hf (g : Γ) (v : V) (hv : v∈F) : ρ.act g v ∈ F ∧ M.mkQ (ρ.act g v)=M.mkQ v := by
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a,rfl⟩ := hy
      change ρ.act g (ρ.act a x) ∈ F ∧ M.mkQ (ρ.act g (ρ.act a x))=M.mkQ (ρ.act a x)
      rw [← mul_apply_eq_comp,← map_mul]
      exact ⟨Submodule.subset_span ⟨_,rfl⟩,(hh _).trans (hh _).symm⟩
    | zero => simp
    | add x y _ _ h1 h2 =>
      rw [map_add,map_add,h1.2,h2.2,map_add]
      exact ⟨F.add_mem h1.1 h2.1,rfl⟩
    | smul a x _ h =>
      rw [map_smul,map_smul,h.2,map_smul]
      exact ⟨F.smul_mem _ h.1,rfl⟩
  let ρ' := subRep ρ F (fun g v hv => (hf g v hv).1)
  obtain ⟨v,he,hv⟩ := fixedAux hs (finrank k F) F le_rfl ρ' (M.mkQ.comp F.subtype)
    (fun g z => (hf g _ z.property).2) ⟨x,hx⟩
  refine ⟨v.val-x,(Submodule.Quotient.eq M).mp he,fun g => ?_⟩
  rw [add_sub_cancel]
  exact congrArg Subtype.val (hv g)
lemma polyReg {ι : Type} (p : MvPolynomial ι k) (f : Γ → ι → k)
    (hf : ∀ i, (fun g => f g i) ∈ R b) : (fun g => MvPolynomial.eval (f g) p) ∈ R b := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C];exact konst b a
  | add p q hp hq => simp only [map_add];exact (R b).add_mem hp hq
  | mul_X p i hp => simp only [map_mul,MvPolynomial.eval_X];exact (R b).mul_mem hp (hf i)
lemma regMatLinear (v : Γ → MM k n) (hv : ∀ i j, (fun g => v g i j) ∈ R b)
    (l : Module.Dual k (MM k n)) : (fun g => l (v g)) ∈ R b := by
  have he (x : MM k n) : l x=∑ i, ∑ j, x i j*l (Matrix.single i j 1) := by
    have hh := congrArg l x.matrix_eq_sum_single
    rw [map_sum] at hh
    refine hh.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show Matrix.single i j (x i j) = x i j • Matrix.single i j (1:k) by
      ext p q;simp [Matrix.single_apply,ite_mul,mul_ite],map_smul,smul_eq_mul]
  rw [funext (fun g => he (v g))]
  apply sumReg
  intro i
  apply sumReg
  intro j
  exact (R b).mul_mem (hv i j) (konst b _)
def conjRep (c : Γ →* MM k n) (hp : ∀ i j, ∃ p : MvPolynomial (Fin m × Fin m) k,
    ∀ g, c g i j=MvPolynomial.eval (fun l => b g l.1 l.2) p) : Rep b (MM k n) where
  act :=
    { toFun := fun g =>
        { toFun := fun X => c g*X*c g⁻¹
          map_add' := by intro X Y;rw [mul_add,add_mul]
          map_smul' := by intro a X;simp [mul_smul_comm,smul_mul_assoc] }
      map_one' := by
        apply LinearMap.ext;intro X
        change c 1*X*c (1:Γ)⁻¹=X
        rw [inv_one,map_one,one_mul,mul_one]
      map_mul' := by
        intro g h;apply LinearMap.ext;intro X
        change c (g*h)*X*c (g*h)⁻¹=c g*(c h*X*c h⁻¹)*c g⁻¹
        rw [map_mul,mul_inv_rev,map_mul];simp only [mul_assoc] }
  ok := by
    intro X l
    apply regMatLinear _ _ l
    intro i j
    change (fun g => (c g*X*c g⁻¹) i j) ∈ R b
    choose p he using hp
    simp only [Matrix.mul_apply,he]
    apply sumReg
    intro r
    apply (R b).mul_mem
    · apply sumReg
      intro s
      exact (R b).mul_mem (polyReg (p i s) _ (fun a => reg b a.1 a.2)) (konst b _)
    · exact polyReg (p r j) _ (fun a => invreg b a.1 a.2)
end EAF.Alg
end

namespace EAF
lemma reynolds (Γ k : Type) [Group Γ] [NontriviallyNormedField k]
    [CharZero k] [IsAlgClosed k] {m : ℕ} (b : Γ →* Mat k m) (hs : semi b) : hasBalance b := by
  intro n c hp X
  have ht : Alg.completely (Alg.main b) := hs
  obtain ⟨Y,hy,he⟩ := Alg.fixedOrbit ht (Alg.conjRep (b:=b) c hp) X
  refine ⟨Y,hy,?_⟩
  intro g
  have hh : c g*(X+Y)*c g⁻¹=X+Y := he g
  exact (show c g*(X+Y)=c g*(X+Y)*c g⁻¹*c g by
    rw [mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]).trans (congrArg (· * c g) hh)
end EAF

open EAF


theorem Conjectures.LanglandsBridges.EllipticPresentationAbsoluteFactorCentralizers : (by
  classical
  exact
    ∀ (Γ B E I C V K k : Type) [Group Γ] [TopologicalSpace Γ] [Group B]
      [Group E] [Group C] [Field K] [NontriviallyNormedField k] [CharZero k]
      [IsAlgClosed k] [Algebra K k] [Algebra.IsAlgebraic K k]
      (σ : Γ →* B) (Z : Subgroup B) (f : E →* B) (r : Γ →* MulAut E)
      (a : Γ →* Equiv.Perm I) (o : I) (H : Subgroup C)
      (Q : E →* (I → C)) (u : Γ → I → C) (G : Subgroup Γ)
        (δ : ↥G →* C) (W : Subgroup ↥G) (inertia : V → Subgroup ↥G)
        (m n : ℕ) (A : B →* Matrix (Fin m) (Fin m) k)
        (D : C →* Matrix (Fin n) (Fin n) k),
        let M := Matrix (Fin n) (Fin n) k
        let stable := fun {J : Type} [Group J] {d : ℕ}
            (b : J →* Matrix (Fin d) (Fin d) k) (U : Submodule k (Fin d → k)) =>
          ∀ g, ∀ x ∈ U, (b g).mulVec x ∈ U
        let ss := fun {J : Type} [Group J] {d : ℕ}
            (b : J →* Matrix (Fin d) (Fin d) k) =>
          ∀ U, (stable b U → ∃ L, stable b L ∧ IsCompl U L)
        let coef := fun {J : Type} [Group J] {d : ℕ}
            (b : J →* Matrix (Fin d) (Fin d) k) =>
          ∃ L : Subalgebra K k, FiniteDimensional K ↥L ∧
            ∀ g i j, b g i j ∈ L
        let irr := ∀ (μ : kˣ →* C) (P : M) (w : Fin n → ℤ), μ.range ≤ H →
          IsUnit P →
          (∀ t : kˣ, D (μ t) * P = P * Matrix.diagonal (fun i => ((t^w i : kˣ) : k))) →
          let par := fun x : C => ∀ i j, (w i < w j → (P⁻¹ * D x * P) i j = 0)
          (∀ x ∈ W, par (δ x)) → ∀ y : C, par y
        Finite I → H.Normal → Dense (W : Set ↥G) →
        (∀ γ, (γ ∈ G ↔ a γ o = o)) →
        (∀ i, ∃ γ, a γ o = i) →
        (∀ g h i, u (g*h) i = u g (a h i) * u h i) →
        (∀ g : ↥G, δ g = u g o) →
        (∀ γ x, f (r γ x) = σ γ * f x * (σ γ)⁻¹) →
        (∀ γ x i, Q (r γ x) (a γ i) = u γ i * Q x i * (u γ i)⁻¹) →
        (∀ h : I → C, ((∀ i, h i ∈ H) → ∃ x : E, Q x = h)) →
        Set.Finite (Q.ker : Set E) →
        Set.Finite {x : E | f x ∈ Z} →
        (∃ L : Finset B, ∀ x : E, ((∀ γ, Commute (f x) (σ γ)) →
          ∃ y ∈ L, f x * y⁻¹ ∈ Z)) →
        (∃ F : Finset Γ, ∀ x : E, ((∀ γ ∈ F, r γ x = x) →
          ∀ γ, r γ x = x)) →
        Function.Injective D →
        (∀ X : M, (IsUnit X →
          (∀ p : MvPolynomial (Fin n × Fin n) k,
            ((∀ x : C, MvPolynomial.eval (fun j => D x j.1 j.2) p = 0) →
              MvPolynomial.eval (fun j => X j.1 j.2) p = 0)) →
          X ∈ Set.range D)) →
        ss (A.comp σ) → coef (A.comp σ) →
        (∀ i j, Continuous (fun g => A (σ g) i j)) →
        (∀ i j, ∃ p : MvPolynomial (Fin m × Fin m) k, ∀ g : ↥G,
          D (δ g) i j = MvPolynomial.eval (fun l => A (σ g) l.1 l.2) p) →
        (∀ v, ∀ g ∈ inertia v, σ g = 1) →
        ss (D.comp δ) ∧ coef (D.comp δ) ∧
        (∀ i j, Continuous (fun g => D (δ g) i j)) ∧
        (∀ v, ∀ g ∈ inertia v, δ g = 1) ∧
        Set.Finite {x : C | x ∈ H ∧ ∀ g, Commute x (δ g)} ∧ irr) := by
  classical
  intro Γ B E I C V K k _ _ _ _ _ _ _ _ _ _ _ σ Z f r a o H Q u G δ W inertia m n A D
  intro M stable ss coef irr hI hn hw hst ho hu hd hf hq hs hk hz hc hF hinj _hclosed hss hcoef hcont hp hur
  have hg : a.ker ≤ G := by
    intro g hg
    rw [hst,MonoidHom.mem_ker.mp hg];rfl
  have hb := restrict (A.comp σ) a G hg hss
  have hproj : projected ((A.comp σ).comp G.subtype) (D.comp δ) := hp
  have hbal := reynolds _ _ _ hb
  obtain ⟨hc',ht,hi⟩ := transfer (K:=K) (A:=A) (σ:=σ) (δ:=δ) hp hcoef hcont hinj
  have hfin := transport hn hst ho hu hd hq hs (errors hk (fixedSmall hf hz hc) hF)
  refine ⟨semiBalanced _ (hbal n _ hproj),hc',ht,fun v g hv => hi g (hur v g hv),hfin,?_⟩
  intro μ P w hm hP he par hpar y i j hij
  have hμ (t : kˣ) : basisChange D P hP (μ t)=torus w t := by
    change P⁻¹*D (μ t)*P=_
    rw [mul_assoc,he,← mul_assoc,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det P).mp hP),one_mul]
    rfl
  have hflag : ∀ x, Flag w (basisChange D P hP (δ x)) := flagDense hw ht P hpar
  obtain ⟨c,hb'⟩ := blockEnd hμ (fun z => hbal n _ (projChange hproj P hP z)) hflag
  have h0 := weightsZero hn hfin (basisInjective hinj hP) hm hμ c hb'
  rw [h0,h0] at hij
  exact (lt_irrefl _ hij).elim
