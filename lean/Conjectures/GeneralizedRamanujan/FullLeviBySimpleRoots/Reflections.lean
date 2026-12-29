import Mathlib
import Conjectures.GeneralizedRamanujan.FullLeviBySimpleRoots.Semisimple
import Conjectures.GeneralizedRamanujan.SmoothInductionReciprocity

/- SPDX-License-Identifier: Apache-2.0 -/

section
namespace FL
open ResearchSupport.Defs.Ramanujan.C3

def extreme {r : ℕ} (P : Set (Weight r)) (a : Weight r) : Prop :=
  a ∈ P ∧ ∀ b c : Weight r, b ∈ P → c ∈ P → ∀ k : ℤ, 0 < k → b + c = k • a → b = a

variable {r : ℕ}

/-- Average the finitely many restrictions of integral height functions.
The maps need only permute a finite set, and we never need finiteness of
the group acting on the entire character lattice. -/
theorem finite_average (A M : Set (Weight r)) (h : Weight r →+ ℤ)
    (ha : A.Finite) (hm : M ⊆ A) (hp : ∀ a ∈ M, 0 < h a) :
    ∃ F : Weight r →+ ℤ, (∀ a ∈ M, 0 < F a) ∧
      ∀ e : Weight r ≃+ Weight r, Set.BijOn e M M → Set.BijOn e A A →
        ∀ a ∈ A, F (e a) = F a := by
  classical
  let J := h '' A
  let Ω := {f : A → J // (∀ x : A, x.val ∈ M → 0 < (f x).val) ∧
    ∃ L : Weight r →+ ℤ, ∀ x : A, (f x).val = L x.val}
  let _ : Fintype A := ha.fintype
  let _ : Fintype J := (ha.image h).fintype
  let _ : Fintype Ω := Fintype.ofFinite Ω
  let base : Ω := ⟨fun x => ⟨h x.val, Set.mem_image_of_mem h x.property⟩,
    fun x hx => hp x.val hx, h, fun _ => rfl⟩
  let _ : Nonempty Ω := ⟨base⟩
  choose L hL using fun f : Ω => f.property.2
  let F : Weight r →+ ℤ :=
    { toFun := fun a => ∑ f : Ω, L f a
      map_zero' := by simp
      map_add' := by intros; simp [Finset.sum_add_distrib] }
  refine ⟨F, ?_, ?_⟩
  · intro a hma
    refine Finset.sum_pos (s:=Finset.univ) (f:=fun f : Ω => L f a) ?_ Finset.univ_nonempty
    intro f _
    exact (hL f ⟨a,hm hma⟩) ▸ f.property.1 ⟨a,hm hma⟩ hma
  intro e hem hea a hA
  let E : A ≃ A := hea.equiv
  let act : Ω → Ω := fun f =>
    ⟨f.val ∘ E,fun x hx => f.property.1 (E x) (hem.mapsTo hx),
      (L f).comp e.toAddMonoidHom, fun x => hL f (E x)⟩
  have hi : Function.Injective act := by
    intro f g hfg
    apply Subtype.ext
    funext x
    obtain ⟨y,rfl⟩ := E.surjective x
    exact congrArg (fun u : Ω => u.val y) hfg
  let σ : Equiv.Perm Ω := Equiv.ofBijective act (Finite.injective_iff_bijective.mp hi)
  have hσ (f : Ω) : L f (e a) = L (σ f) a :=
    (hL f (E ⟨a,hA⟩)).symm.trans (hL (σ f) ⟨a,hA⟩)
  change (∑ f : Ω, L f (e a)) = ∑ f : Ω, L f a
  simp_rw [hσ]
  exact Equiv.sum_comp σ (fun f => L f a)

def face (P Q : Set (Weight r)) : Prop :=
  ∀ a ∈ Q, ∀ b c : Weight r, b ∈ P → c ∈ P → ∀ k : ℤ, 0 < k →
    b + c = k • a → b ∈ Q ∧ c ∈ Q

def slope (h L : Weight r →+ ℤ) (a : Weight r) : ℚ := (L a : ℚ) / (h a : ℚ)

theorem split_slope (h L : Weight r →+ ℤ) {a b c : Weight r} {k : ℤ}
    (ha : 0 < h a) (hb : 0 < h b) (hc : 0 < h c) (he : b + c = k • a)
    (hba : slope h L b ≤ slope h L a) (hca : slope h L c ≤ slope h L a) :
    slope h L b = slope h L a ∧ slope h L c = slope h L a := by
  have h1 : (0:ℚ) < h a := by exact_mod_cast ha
  have h2 : (0:ℚ) < h b := by exact_mod_cast hb
  have h3 : (0:ℚ) < h c := by exact_mod_cast hc
  have eq (f : Weight r →+ ℤ) : (f b : ℚ) + f c = (k : ℚ)*f a := by
    have := congrArg f he
    rw [map_add,map_zsmul,zsmul_eq_mul] at this
    exact_mod_cast this
  unfold slope at *
  rw [div_le_div_iff₀ h2 h1] at hba
  rw [div_le_div_iff₀ h3 h1] at hca
  rw [div_eq_div_iff h2.ne' h1.ne',div_eq_div_iff h3.ne' h1.ne']
  have hs : (L b:ℚ)*h a + (L c:ℚ)*h a = (L a:ℚ)*h b + (L a:ℚ)*h c := by
    rw [←add_mul,←mul_add,eq,eq]
    ring
  constructor <;> linarith

theorem maximize (P Q : Set (Weight r)) (h L : Weight r →+ ℤ)
    (hf : P.Finite) (hp : ∀ a ∈ P, 0 < h a) (hn : Q.Nonempty) (hs : Q ⊆ P)
    (hQ : face P Q) :
    ∃ T : Set (Weight r), T.Nonempty ∧ T ⊆ Q ∧ face P T ∧
      ∀ x ∈ T, ∀ y ∈ Q, slope h L y ≤ slope h L x := by
  classical
  have f := hf.subset hs
  obtain ⟨a,ha,hm⟩ := f.toFinset.exists_max_image (slope h L)
    (by obtain ⟨b,hb⟩ := hn; exact ⟨b,(Set.Finite.mem_toFinset _).mpr hb⟩)
  simp only [Set.Finite.mem_toFinset] at ha hm
  let T := {x ∈ Q | slope h L x = slope h L a}
  refine ⟨T,⟨a,ha,rfl⟩,fun x hx => hx.1,?_,?_⟩
  · intro x hx b c hb hc k hk he
    obtain ⟨hbq,hcq⟩ := hQ x hx.1 b c hb hc k hk he
    obtain ⟨e₁,e₂⟩ := split_slope h L (hp x (hs hx.1)) (hp b hb) (hp c hc) he
      ((hm b hbq).trans_eq hx.2.symm) ((hm c hcq).trans_eq hx.2.symm)
    exact ⟨⟨hbq,e₁.trans hx.2⟩,⟨hcq,e₂.trans hx.2⟩⟩
  · exact fun x hx y hy => (hm y hy).trans_eq hx.2.symm

def coordForm (i : Fin r) : Weight r →+ ℤ :=
  { toFun := fun x => x i
    map_zero' := rfl
    map_add' := fun _ _ => rfl }

theorem face_has_extreme (P Q : Set (Weight r)) (h : Weight r →+ ℤ) (hf : P.Finite)
    (hp : ∀ a ∈ P, 0 < h a) (hn : Q.Nonempty) (hs : Q ⊆ P) (hQ : face P Q)
    (hred : ∀ a ∈ P, ∀ b ∈ P, ∀ i j : ℤ, 0 < i → 0 < j → i • a = j • b → a=b) :
    ∃ a ∈ Q, extreme P a := by
  classical
  have refine_all (D : Finset (Fin r)) :
      ∃ T : Set (Weight r), T.Nonempty ∧ T ⊆ Q ∧ face P T ∧
        ∀ x ∈ T, ∀ y ∈ T, ∀ i ∈ D, slope h (coordForm i) x = slope h (coordForm i) y := by
    induction D using Finset.induction_on with
    | empty => exact ⟨Q,hn,Set.Subset.rfl,hQ,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨T,hT,ht,htf,he⟩ := ih
      obtain ⟨U,hU,hu,huf,hm⟩ := maximize P T h (coordForm i) hf hp hT (ht.trans hs) htf
      refine ⟨U,hU,hu.trans ht,huf,?_⟩
      intro x hx y hy j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact le_antisymm (hm y hy x (hu hx)) (hm x hx y (hu hy))
      exact he x (hu hx) y (hu hy) j hj
  obtain ⟨T,⟨a,ha⟩,ht,htf,he⟩ := refine_all Finset.univ
  have hap := hs (ht ha)
  refine ⟨a,ht ha,hap,?_⟩
  intro b c hb hc k hk heq
  have ht' := (htf a ha b c hb hc k hk heq).1
  refine hred b hb a hap (h a) (h b) (hp _ hap) (hp _ hb) ?_
  funext i
  have hi := he b ht' a ha i (Finset.mem_univ i)
  change (b i:ℚ) / h b = (a i:ℚ) / h a at hi
  have hb' : (0:ℚ) < h b := by exact_mod_cast hp _ hb
  have ha' : (0:ℚ) < h a := by exact_mod_cast hp _ hap
  rw [div_eq_div_iff hb'.ne' ha'.ne',mul_comm,mul_comm (a i:ℚ)] at hi
  change h a * b i = h b * a i
  exact_mod_cast hi

theorem no_missing {r : ℕ} (P M : Set (Weight r)) (height : Weight r →+ ℤ)
    (hf : P.Finite) (hp : ∀ a ∈ P, 0 < height a) (hm : M ⊆ P)
    (hred : ∀ a ∈ P, ∀ b ∈ P, ∀ i j : ℤ, 0 < i → 0 < j → i • a = j • b → a=b)
    (he : ∀ a, extreme P a → ∃ e : Weight r ≃+ Weight r, e a = -a ∧ Set.BijOn e M M ∧
      Set.BijOn e (P ∪ (fun x => -x) '' P) (P ∪ (fun x => -x) '' P)) : M = ∅ := by
  classical
  by_contra hne
  obtain ⟨m,hmm⟩ := Set.nonempty_iff_ne_empty.mpr hne
  let A := P ∪ (fun x => -x) '' P
  have hA : A.Finite := hf.union (hf.image _)
  have hPA : P ⊆ A := Set.subset_union_left
  obtain ⟨F,hF,hperm⟩ := finite_average A M height hA (hm.trans hPA) (fun x hx => hp x (hm hx))
  have hface : face P P := fun _ _ _ _ hb hc _ _ _ => ⟨hb,hc⟩
  obtain ⟨Q,hQ,hq,hQf,hmax⟩ :=
    maximize P P height F hf hp ⟨m,hm hmm⟩ Set.Subset.rfl hface
  obtain ⟨a,ha,hae⟩ := face_has_extreme P Q height hf hp hQ hq hQf hred
  obtain ⟨e,hea,hem,heA⟩ := he a hae
  have hz := hperm e hem heA a (hPA hae.1)
  rw [hea,map_neg] at hz
  have hz' : F a = 0 := by omega
  have hpos : 0 < slope height F m :=
    div_pos (by exact_mod_cast hF m hmm) (by exact_mod_cast hp m (hm hmm))
  have hgt := hpos.trans_le (hmax a ha m (hm hmm))
  simp [slope,hz'] at hgt

end FL
end

section
namespace FL
open ResearchSupport.Defs.Ramanujan.C3
noncomputable section

variable {K : Type} [Field K] {n r : ℕ} {G : Subgroup (MatGroup n K)}

def CorootIn (T : TorusChart r G) (L : Subgroup (MatGroup n K))
    (a b : Weight r) : Prop :=
  pairing a b = 2 ∧ ∃ g ∈ L, ∀ t, g * T.t t * g⁻¹ =
    T.t (t * coEval b (wtEval a t)⁻¹)

theorem corootIn_group (T : TorusChart r G) (a b : Weight r) :
    CorootIn T G a b ↔ CorootOf T a b := Iff.rfl

theorem pair_add (v w b : Weight r) : pairing (v+w) b = pairing v b + pairing w b := by
  simp only [pairing,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem pair_sub_mul (v a b : Weight r) (z : ℤ) :
    pairing (v - z • a) b = pairing v b - z * pairing a b := by
  have e : ∀ i, (z • a) i = z * a i := fun _ => rfl
  simp only [pairing,Pi.sub_apply,e,sub_mul,mul_assoc,
    Finset.sum_sub_distrib,Finset.mul_sum]

def reflWeight (a b v : Weight r) : Weight r := v - pairing v b • a

theorem reflWeight_sq {a b : Weight r} (hab : pairing a b = 2) (v : Weight r) :
    reflWeight a b (reflWeight a b v) = v := by
  unfold reflWeight
  rw [pair_sub_mul,hab,show pairing v b - pairing v b * 2 = -pairing v b by omega,neg_smul]
  abel

def reflection (a b : Weight r) (hab : pairing a b = 2) : Weight r ≃+ Weight r where
  toFun := reflWeight a b
  invFun := reflWeight a b
  left_inv := reflWeight_sq hab
  right_inv := reflWeight_sq hab
  map_add' u v := by unfold reflWeight; rw [pair_add,add_smul]; abel

theorem reflection_self {a b : Weight r} (hab : pairing a b = 2) :
    reflection a b hab a = -a := by
  change a - pairing a b • a = -a
  rw [hab,show (2:ℤ) = 1+1 by norm_num,add_smul,one_smul]
  abel

theorem wt_reflect (a b v : Weight r) (t : SplitPoints r K) :
    wtEval (reflWeight a b v) t = wtEval v (t * coEval b (wtEval a t)⁻¹) := by
  let z := pairing v b
  have h₁ : wtEval (reflWeight a b v) t = wtEval v t * ((wtEval a t)⁻¹)^z := by
    rw [inv_zpow,←zpow_neg]
    unfold wtEval
    rw [← Finset.prod_zpow,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [←zpow_mul,←zpow_add]
    change t i ^ (v i - z * a i) = t i ^ (v i + a i * -z)
    congr 1
    ring
  rw [h₁, show z = pairing v b from rfl,← eval_pair]
  simp only [wtEval,Pi.mul_apply,mul_zpow,Finset.prod_mul_distrib]

theorem reflect_positive (T : TorusChart r G) {L U : Subgroup (MatGroup n K)}
    (hLU : L ≤ U) {a b v : Weight r} (he : CorootIn T L a b)
    (hv : Positive T U v) : Positive T U (reflWeight a b v) := by
  classical
  obtain ⟨hab,g,hg,he⟩ := he
  obtain ⟨u,hv,h0,hm,hin,hr,⟨F,hF⟩,ht⟩ := hv
  let w := fun x => g⁻¹ * u x * g
  refine ⟨w,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (reflection a b hab).map_ne_zero_iff.mpr hv
  · simp [w,h0]
  · intro x y
    dsimp only [w]
    rw [hm]
    group
  · intro x
    exact U.mul_mem (U.mul_mem (U.inv_mem (hLU hg)) (hin _)) (hLU hg)
  · choose p hp using hr
    intro i j
    refine ⟨∑ k, (∑ l, Polynomial.C ((g⁻¹).val i l) * p l k) *
      Polynomial.C (g.val k j),fun x => ?_⟩
    simp only [w,Units.val_mul,Matrix.mul_apply,Polynomial.eval_finsetSum,
      Polynomial.eval_mul,Polynomial.eval_C,hp]
  · let f : Fin n × Fin n → MvPolynomial (Fin n × Fin n) K := fun ij =>
      ∑ k, (∑ l, MvPolynomial.C (g.val ij.1 l) * MvPolynomial.X (l,k)) *
        MvPolynomial.C ((g⁻¹).val k ij.2)
    refine ⟨MvPolynomial.bind₁ f F, fun x => ?_⟩
    have e : (fun ij => MvPolynomial.eval (fun b : Fin n × Fin n => (w x).val b.1 b.2)
        (f ij)) = (fun b : Fin n × Fin n => (u x).val b.1 b.2) := by
      have eq : g * w x * g⁻¹ = u x := by dsimp only [w]; group
      funext ij
      have h := congrArg (fun z : MatGroup n K => z.val ij.1 ij.2) eq
      simp only [Units.val_mul,Matrix.mul_apply] at h
      simpa only [f,map_mul,map_sum,MvPolynomial.eval_C,MvPolynomial.eval_X] using h
    have heval : ∀ z : Fin n × Fin n → K,
        MvPolynomial.eval z (MvPolynomial.bind₁ f F) =
          MvPolynomial.eval (fun i => MvPolynomial.eval z (f i)) F :=
      fun z => MvPolynomial.eval₂Hom_bind₁ (RingHom.id K) z f F
    rw [heval,e,hF]
  · intro t x
    dsimp only [w]
    rw [wt_reflect,← ht,← he]
    group

theorem pos_mono (T : TorusChart r G) {H H' : Subgroup (MatGroup n K)}
    (hs : H ≤ H') {a : Weight r} (ha : Positive T H a) : Positive T H' a := by
  obtain ⟨u,hn,h0,hadd,hmem,hm⟩ := ha
  exact ⟨u,hn,h0,hadd,fun x => hs (hmem x),hm⟩

theorem pos_neg (T : TorusChart r G) {L : Subgroup (MatGroup n K)}
    (h : ∀ a, Positive T L a → ∃ b, CorootIn T L a b) {a : Weight r}
    (ha : Positive T L a) : Positive T L (-a) := by
  obtain ⟨b,hb⟩ := h a ha
  rw [← reflection_self hb.1]
  exact reflect_positive T le_rfl hb ha

theorem extreme_simple (T : TorusChart r G) (B : Subgroup (MatGroup n K))
    (a : Weight r) (ha : extreme {v | Positive T B v} a) : SimpleWeight T B a := by
  refine ⟨ha.1,?_⟩
  rintro ⟨b,c,hb,hc,he⟩
  have e := ha.2 b c hb hc 1 (by decide) (by rw [one_smul,he])
  rw [e] at he
  exact hc.choose_spec.1 (add_left_cancel (he.trans (add_zero _).symm))

theorem onto_of_square {X : Type} [Add X] (e : X ≃+ X) (s : Set X)
    (he : ∀ x, e (e x) = x) (h : Set.MapsTo e s s) : Set.BijOn e s s :=
  ⟨h,e.injective.injOn,fun x hx => ⟨e x,h hx,he x⟩⟩

theorem roots_in_levi (T : TorusChart r G) (B L : Subgroup (MatGroup n K))
    (hLG : L ≤ G) (hBG : B ≤ G) (height : Weight r →+ ℤ)
    (hf : Set.Finite {a | Positive T B a})
    (hp : ∀ a, Positive T B a → 0 < height a)
    (hred : ∀ a, Positive T B a → ∀ b, Positive T B b → ∀ i j : ℤ,
      0 < i → 0 < j → i • a = j • b → a = b)
    (hcover : ∀ a, Positive T G a → Positive T B a ∨ Positive T B (-a))
    (hG : ∀ a, Positive T G a → ∃ b, CorootOf T a b)
    (hL : ∀ a, Positive T L a → ∃ b, CorootIn T L a b)
    (hsimple : ∀ a b, SimpleWeight T B a → CorootOf T a b → Positive T L a) :
    ∀ a, Positive T G a → Positive T L a := by
  classical
  let P := {a | Positive T B a}
  let M := {a ∈ P | ¬ Positive T L a}
  let S := P ∪ (fun x => -x) '' P
  have allRoots : ∀ x, x ∈ S ↔ Positive T G x := by
    intro x
    constructor
    · rintro (hx|⟨y,hy,rfl⟩)
      · exact pos_mono T hBG hx
      exact pos_neg T hG (pos_mono T hBG hy)
    · intro hx
      rcases hcover x hx with hb|hb
      · exact Or.inl hb
      exact Or.inr ⟨-x,hb,neg_neg x⟩
  have emp : M = ∅ := by
    refine no_missing P M height hf hp (fun x h => h.1) hred ?_
    intro a ha
    obtain ⟨b,hb⟩ := hG a (pos_mono T hBG ha.1)
    have hal := hsimple a b (extreme_simple T B a ha) hb
    obtain ⟨d,hd⟩ := hL a hal
    let e := reflection a d hd.1
    have sq : ∀ x, e (e x) = x := reflWeight_sq hd.1
    refine ⟨e,reflection_self hd.1,onto_of_square e M sq ?_,onto_of_square e S sq ?_⟩
    · intro x hx
      have hxg := reflect_positive T hLG hd (pos_mono T hBG hx.1)
      refine ⟨?_,?_⟩
      · rcases hcover (e x) hxg with h|h
        · exact h
        have he : x + -(e x) = pairing x d • a := by
          change x + -(x - pairing x d • a) = pairing x d • a
          abel
        have hsum := congrArg height he
        rw [map_add,map_zsmul,zsmul_eq_mul] at hsum
        have hpos : 0 < pairing x d := by
          have hgt := add_pos (hp x hx.1) (hp _ h)
          rw [hsum] at hgt
          exact pos_of_mul_pos_left hgt (hp a ha.1).le
        exact False.elim (hx.2 ((ha.2 x _ hx.1 h _ hpos he).symm ▸ hal))
      · intro hl
        have hz : Positive T L (e (e x)) := reflect_positive T le_rfl hd hl
        exact hx.2 (sq x ▸ hz)
    · intro x hx
      exact (allRoots _).mpr (reflect_positive T hLG hd ((allRoots _).mp hx))
  have pos (a : Weight r) (ha : Positive T B a) : Positive T L a := by
    by_contra h
    have hx : a ∈ M := ⟨ha,h⟩
    rw [emp] at hx
    exact hx
  intro a ha
  rcases hcover a ha with h|h
  · exact pos a h
  simpa only [neg_neg] using pos_neg T hL (pos _ h)

end
end FL
end

section
/-! Extracting integral coroots without assuming that a character has
a section. In positive characteristic a statement about the kernel on
field points alone need not recover integral exponents. We instead use
matrix coefficients in the subalgebra generated by all powers. -/
namespace FL
open ResearchSupport.Defs.Ramanujan.C3
noncomputable section

variable {K : Type} [Field K] {n r : ℕ} {H : Subgroup (MatGroup n K)}

theorem wt_mul (a : Weight r) (s t : SplitPoints r K) :
    wtEval a (s*t) = wtEval a s * wtEval a t := by
  simp only [wtEval,Pi.mul_apply,mul_zpow,Finset.prod_mul_distrib]

theorem wt_smul (a : Weight r) (t : SplitPoints r K) (m : ℤ) :
    wtEval (m • a) t = wtEval a t ^ m := by
  unfold wtEval
  rw [← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [←zpow_mul,mul_comm]
  rfl

theorem wt_sub (a b : Weight r) (t : SplitPoints r K) :
    wtEval (a-b) t = wtEval a t / wtEval b t := by
  simp only [wtEval,Pi.sub_apply,zpow_sub,Finset.prod_mul_distrib,Finset.prod_inv_distrib,div_eq_mul_inv]

def rayChar (a : Weight r) (m : ℤ) : SplitPoints r K →* K where
  toFun t := ((wtEval a t)^m : Kˣ)
  map_one' := by simp [wtEval]
  map_mul' := by intros; rw [wt_mul,mul_zpow,Units.val_mul]

def rayMonoid (a : Weight r) : Submonoid (SplitPoints r K → K) where
  carrier := Set.range fun m : ℤ => ((rayChar a m : SplitPoints r K →* K) : _ → K)
  one_mem' := ⟨0,by funext t; simp [rayChar]⟩
  mul_mem' := by
    rintro _ _ ⟨m,rfl⟩ ⟨n,rfl⟩
    exact ⟨m+n,by funext t; simp [rayChar,zpow_add]⟩

def rayAlg (a : Weight r) : Subalgebra K (SplitPoints r K → K) :=
  Algebra.adjoin K ((rayMonoid (K:=K) a) : Set (SplitPoints r K → K))

theorem power_mem (a : Weight r) (m : ℤ) :
    (fun t : SplitPoints r K => ((wtEval a t)^m : Kˣ).val) ∈ rayAlg a :=
  Algebra.subset_adjoin (s:=((rayMonoid (K:=K) a) : Set (SplitPoints r K → K))) ⟨m,rfl⟩

theorem hom_in_ray (a : Weight r) (f : SplitPoints r K →* K)
    (hf : (f : SplitPoints r K → K) ∈ rayAlg a) : ∃ m : ℤ, f = rayChar a m := by
  by_contra! hn
  have hne : f ∉ Set.range (rayChar a : ℤ → SplitPoints r K →* K) := by
    rintro ⟨m,hm⟩
    exact hn m hm.symm
  apply (linearIndependent_monoidHom (SplitPoints r K) K).notMem_span_image hne
  change (f : SplitPoints r K → K) ∈ (rayAlg a).toSubmodule at hf
  rw [rayAlg,Algebra.adjoin_eq_span,Submonoid.closure_eq] at hf
  refine Submodule.span_mono ?_ hf
  rintro _ ⟨m,rfl⟩
  exact ⟨rayChar a m,⟨m,rfl⟩,rfl⟩

theorem const_mem (a : Weight r) (c : K) :
    (fun _ : SplitPoints r K => c) ∈ rayAlg a :=
  (rayAlg a).algebraMap_mem c

def rayEntries (a : Weight r) (f : SplitPoints r K → MatGroup n K) : Prop :=
  ∀ i j, (fun t => (f t).val i j) ∈ rayAlg a

theorem entries_const (a : Weight r) (g : MatGroup n K) :
    rayEntries a (fun _ => g) := fun _ _ => const_mem a _

theorem entries_mul {a : Weight r} {f g : SplitPoints r K → MatGroup n K}
    (hf : rayEntries a f) (hg : rayEntries a g) : rayEntries a (fun t => f t * g t) := by
  intro i j
  have he : (fun t => (f t * g t).val i j) =
      ∑ k, (fun t => (f t).val i k) * (fun t => (g t).val k j) := by
    funext t
    simp only [Units.val_mul,Matrix.mul_apply,Finset.sum_apply,Pi.mul_apply]
  rw [he]
  exact Subalgebra.sum_mem _ fun k _ => Subalgebra.mul_mem _ (hf _ _) (hg _ _)

def aligned (T : TorusChart r H) (a : Weight r) : Subgroup (MatGroup n K) where
  carrier := {g | rayEntries a (fun t => T.t t * g * (T.t t)⁻¹) ∧
    rayEntries a (fun t => T.t t * g⁻¹ * (T.t t)⁻¹)}
  one_mem' := by simpa using And.intro (entries_const a (1:MatGroup n K)) (entries_const a (1:MatGroup n K))
  mul_mem' := by
    intro g h hg hh
    refine ⟨?_,?_⟩
    · convert entries_mul hg.1 hh.1 using 1
      funext t
      group
    · convert entries_mul hh.2 hg.2 using 1
      funext t
      group
  inv_mem' := by
    intro g hg
    exact ⟨hg.2,by rw [inv_inv]; exact hg.1⟩

theorem poly_ray (a : Weight r) (w : SplitPoints r K → K) (hw : w ∈ rayAlg a)
    (p : Polynomial K) : (fun t => p.eval (w t)) ∈ rayAlg a := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact (rayAlg a).add_mem hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact (rayAlg a).mul_mem (const_mem a c) ((rayAlg a).pow_mem hw n)

theorem root_aligned (T : TorusChart r H) (L : Subgroup (MatGroup n K))
    (a : Weight r) (m : ℤ) (u : K → MatGroup n K) (hu : RootMap T L (m • a) u) (x : K) :
    u x ∈ aligned T a := by
  obtain ⟨_,ho,hm,_,hp,_,he⟩ := hu
  have h (x : K) : rayEntries a (fun t => T.t t * u x * (T.t t)⁻¹) := by
    intro i j
    obtain ⟨p,hp⟩ := hp i j
    simp only [he,hp,wt_smul]
    exact poly_ray a _ ((rayAlg a).mul_mem (power_mem a m) (const_mem a x)) _
  have hi : (u x)⁻¹ = u (-x) := inv_eq_of_mul_eq_one_right (by rw [←hm,add_neg_cancel,ho])
  exact ⟨h x,by rw [hi]; exact h (-x)⟩

theorem torus_aligned (T : TorusChart r H) (a : Weight r) :
    T.t.range ≤ aligned T a := by
  rintro _ ⟨x,rfl⟩
  have h (x : SplitPoints r K) : rayEntries a (fun t => T.t t * T.t x * (T.t t)⁻¹) := by
    simp only [←map_mul,←map_inv,mul_comm _ x,mul_inv_cancel_right]
    exact entries_const a _
  exact ⟨h x,by rw [←map_inv]; exact h x⁻¹⟩

theorem poly_many {ι : Type} (a : Weight r) (w : SplitPoints r K → ι → K)
    (hw : ∀ i, (fun t => w t i) ∈ rayAlg a) (p : MvPolynomial ι K) :
    (fun t => MvPolynomial.eval (w t) p) ∈ rayAlg a := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact const_mem a _
  | add p q hp hq => simp only [map_add]; exact (rayAlg a).add_mem hp hq
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact (rayAlg a).mul_mem hp (hw i)

theorem extract_weights (T : TorusChart r H) (a : Weight r) (g : MatGroup n K)
    (hg : g ∈ aligned T a) (φ : SplitPoints r K →* SplitPoints r K)
    (hφ : ∀ t, g * T.t t * g⁻¹ = T.t (φ t)) :
    ∃ b : Weight r, ∀ t, φ t = t * coEval b (wtEval a t)⁻¹ := by
  let ψ := (MonoidHom.id (SplitPoints r K)) / φ
  have hc (t : SplitPoints r K) :
      T.t (ψ t) = T.t t * g * (T.t t)⁻¹ * g⁻¹ := by
    change T.t (t / φ t) = _
    rw [map_div,←hφ,div_eq_mul_inv]
    group
  have hr : rayEntries a (fun t => T.t (ψ t)) := by
    simp_rw [hc]
    exact entries_mul hg.1 (entries_const a _)
  have hi : rayEntries a (fun t => (T.t (ψ t))⁻¹) := by
    have e (t : SplitPoints r K) : (T.t (ψ t))⁻¹ = g * (T.t t * g⁻¹ * (T.t t)⁻¹) := by
      rw [hc]
      group
    simp_rw [e]
    exact entries_mul (entries_const a _) hg.2
  let χ (i : Fin r) : SplitPoints r K →* K :=
    { toFun := fun t => ((ψ t i):K)
      map_one' := by simp
      map_mul' := by intros; simp }
  have hx (i : Fin r) : (χ i : SplitPoints r K → K) ∈ rayAlg a := by
    obtain ⟨p,hp⟩ := T.inverse i
    let w := fun (t : SplitPoints r K) (b : MatrixSlot n) =>
      if b.1 then (T.t (ψ t)).val b.2.1 b.2.2 else ((T.t (ψ t))⁻¹).val b.2.1 b.2.2
    have he : (χ i : SplitPoints r K → K) = fun t => MvPolynomial.eval (w t) p :=
      funext fun t => (hp (ψ t)).symm
    rw [he]
    refine poly_many a w ?_ p
    rintro ⟨b,j,k⟩
    cases b
    · exact hi j k
    · exact hr j k
  choose b hb using fun i => hom_in_ray a (χ i) (hx i)
  refine ⟨b,fun t => ?_⟩
  have hψ : t / φ t = coEval b (wtEval a t) := by
    funext i
    exact Units.ext (DFunLike.congr_fun (hb i) t)
  rw [show coEval b (wtEval a t)⁻¹ = (coEval b (wtEval a t))⁻¹ from by
    funext i; exact inv_zpow _ _,←hψ]
  rw [inv_div,mul_comm,div_mul_cancel]

theorem finite_reflection (s : Finset (Weight r)) (a b : Weight r) (ha : a ≠ 0)
    (hs : ∀ v ∈ s, reflWeight a b v ∈ s)
    (ht : ∀ v ∈ s, ∃ u ∈ s, reflWeight a b u = v)
    (hn : ∃ v ∈ s, pairing v b ≠ 0) : pairing a b = 2 := by
  classical
  obtain ⟨v,hv,hv0⟩ := hn
  obtain ⟨w,hw,hmax⟩ := s.exists_max_image (fun w => (pairing w b)^2) ⟨v,hv⟩
  have hpos : 0 < (pairing w b)^2 := (sq_pos_of_ne_zero hv0).trans_le (hmax v hv)
  have hle := hmax _ (hs w hw)
  change pairing (reflWeight a b w) b ^ 2 ≤ pairing w b ^ 2 at hle
  rw [reflWeight,pair_sub_mul,show pairing w b - pairing w b * pairing a b =
    pairing w b * (1-pairing a b) by ring,mul_pow] at hle
  have hbd : (1-pairing a b)^2 ≤ 1 :=
    le_of_mul_le_mul_left (by rw [mul_one];exact hle) hpos
  have hn : pairing a b ≠ 1 := by
    intro h
    obtain ⟨u,_,rfl⟩ := ht v hv
    apply hv0
    rw [reflWeight,pair_sub_mul,h,mul_one,sub_self]
  have h0 : pairing a b ≠ 0 := by
    intro h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
    change a i ≠ 0 at hi
    let x := - (pairing v b * a i)
    have hx : x ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hv0 hi)
    let T := s.filter (fun w => pairing w b = pairing v b)
    obtain ⟨u,hu,hmax'⟩ := T.exists_max_image (fun w => x * w i)
      ⟨v,Finset.mem_filter.mpr ⟨hv,rfl⟩⟩
    obtain ⟨hus,hue⟩ := Finset.mem_filter.mp hu
    have hh : reflWeight a b u ∈ T := by
      refine Finset.mem_filter.mpr ⟨hs _ hus,?_⟩
      rw [reflWeight,pair_sub_mul,h,mul_zero,sub_zero,hue]
    have hc : x * (u i - pairing u b * a i) ≤ x * u i := hmax' _ hh
    rw [hue,sub_eq_add_neg] at hc
    exact (sq_pos_of_ne_zero hx).not_ge (by
      change x * (u i + x) ≤ x * u i at hc
      nlinarith only [hc])
  have h1 : 0 ≤ pairing a b := by nlinarith
  have h2 : pairing a b ≤ 2 := by nlinarith
  omega

theorem coroot_formula [IsAlgClosed K] (T : TorusChart r H)
    (L : Subgroup (MatGroup n K)) (hL : L ≤ H) (a : Weight r) (ha : a ≠ 0)
    (g : MatGroup n K) (hg : g ∈ L) (hn : g ∉ T.t.range) (hu : g ∈ aligned T a)
    (hnorm : ∀ t, g * T.t t * g⁻¹ ∈ T.t.range) : ∃ b, pairing a b = 2 ∧ ∀ t, g * T.t t * g⁻¹ = T.t (t * coEval b (wtEval a t)⁻¹) := by
  classical
  choose y hy using fun t => show ∃ y, T.t y = g * T.t t * g⁻¹ from hnorm t
  let φ : SplitPoints r K →* SplitPoints r K :=
    { toFun := y
      map_one' := T.injective (by rw [hy,map_one,mul_one,mul_inv_cancel])
      map_mul' := by
        intro t s
        apply T.injective
        rw [hy,map_mul,map_mul,hy,hy]
        group }
  have hφ (t : SplitPoints r K) : g * T.t t * g⁻¹ = T.t (φ t) := (hy t).symm
  obtain ⟨b,hb⟩ := extract_weights T a g hu φ hφ
  refine ⟨b,?_,fun t => (hφ t).trans (congrArg T.t (hb t))⟩
  obtain ⟨S,A,hA,hE⟩ := ST.decompose T
  let s := S.filter (fun v => A v ≠ 0)
  have hsum : ∑ i ∈ s, A i = 1 := by
    rw [←hA]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun i hi he =>
      Classical.byContradiction fun h => he (Finset.mem_filter.mpr ⟨hi,h⟩)
  have hmat (t : SplitPoints r K) : (T.t (φ t)).val * g.val = g.val * (T.t t).val := by
    have h : T.t (φ t) * g = g * T.t t := by rw [←hφ,inv_mul_cancel_right]
    exact congrArg Units.val h
  have coeff (i j : Weight r) (hi : i ∈ S) (hj : j ∈ S)
      (hij : A i * g.val * A j ≠ 0) : reflWeight a b i = j := by
    apply PI.CQ.character_unique (K:=K)
    intro t
    change ST.ev (reflWeight a b i) t = ST.ev j t
    have hw : ST.ev (reflWeight a b i) t = ST.ev i (φ t) := by
      rw [hb]
      exact congrArg Units.val (wt_reflect a b i t)
    rw [hw]
    have he : ST.ev i (φ t) • (A i * g.val * A j) = ST.ev j t • (A i * g.val * A j) := by
      calc
        _ = A i * (T.t (φ t)).val * g.val * A j := by
          rw [(hE _ _ hi).2,smul_mul_assoc,smul_mul_assoc]
        _ = A i * g.val * ((T.t t).val * A j) := by
          rw [mul_assoc (A i) _ g.val,hmat,← mul_assoc (A i) g.val,mul_assoc]
        _ = _ := by rw [(hE _ _ hj).1,mul_smul_comm]
    exact (smul_eq_zero.mp (show (ST.ev i (φ t) - ST.ev j t) • (A i * g.val * A j) = 0
      by rw [sub_smul,he,sub_self])).resolve_right hij |> sub_eq_zero.mp
  refine finite_reflection s a b ha ?_ ?_ ?_
  · intro i hi
    obtain ⟨his,hine⟩ := Finset.mem_filter.mp hi
    have hw : ∃ j ∈ s, A i * g.val * A j ≠ 0 := by
      by_contra! h
      have hh : ∑ j ∈ s, A i * g.val * A j = 0 := Finset.sum_eq_zero h
      rw [← Finset.mul_sum,hsum,mul_one] at hh
      apply hine
      calc A i = A i * g.val * g.inv := by rw [mul_assoc,g.val_inv,mul_one]
           _ = 0 := by rw [hh,zero_mul]
    obtain ⟨j,hj,hij⟩ := hw
    rwa [coeff i j his (Finset.mem_filter.mp hj).1 hij]
  · intro j hj
    obtain ⟨hjs,hjne⟩ := Finset.mem_filter.mp hj
    have hw : ∃ i ∈ s, A i * g.val * A j ≠ 0 := by
      by_contra! h
      have hh : ∑ i ∈ s, A i * g.val * A j = 0 := Finset.sum_eq_zero h
      rw [← Finset.sum_mul,← Finset.sum_mul,hsum,one_mul] at hh
      apply hjne
      calc A j = g.inv * (g.val * A j) := by rw [←mul_assoc,g.inv_val,one_mul]
           _ = 0 := by rw [hh,mul_zero]
    obtain ⟨i,hi,hij⟩ := hw
    exact ⟨i,hi,coeff i j (Finset.mem_filter.mp hi).1 hjs hij⟩
  · by_contra! h
    apply hn
    apply T.maximal _ (hL hg)
    intro t
    have he : T.t (φ t) = T.t t := by
      apply Units.ext
      have eq : (T.t (φ t)).val * (∑ i ∈ s, A i) = (T.t t).val * (∑ i ∈ s, A i) := by
        rw [Finset.mul_sum,Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have his := (Finset.mem_filter.mp hi).1
        have hh : wtEval i (φ t) = wtEval i t := by
          rw [hb,←wt_reflect,reflWeight,h i hi,zero_smul,sub_zero]
        rw [(hE _ _ his).1,(hE _ _ his).1]
        simp only [ST.ev,hh]
      rwa [hsum,mul_one,mul_one] at eq
    have hh := hφ t
    rw [he] at hh
    exact mul_inv_eq_iff_eq_mul.mp hh

theorem coroot_normalized [IsAlgClosed K] (T : TorusChart r H)
    (L : Subgroup (MatGroup n K)) (hL : L ≤ H) (a : Weight r) (ha : a ≠ 0)
    (g : MatGroup n K) (hg : g ∈ L) (hn : g ∉ T.t.range) (hu : g ∈ aligned T a)
    (hnorm : ∀ t, g * T.t t * g⁻¹ ∈ T.t.range) : ∃ b, CorootIn T L a b := by
  obtain ⟨b,he,hr⟩ := coroot_formula T L hL a ha g hg hn hu hnorm
  exact ⟨b,he,g,hg,hr⟩

end
end FL
end

section
/-! Weight expansions of arbitrary finite-dimensional regular representations.
The matrix-coefficient assembly follows ST.decompose, with no faithfulness
or maximality imposed on the target representation. -/
namespace FL
open ResearchSupport.Defs.Ramanujan.C3
open PI PI.SS ST
noncomputable section

variable {K : Type} [Field K] {n r : ℕ} {G : Subgroup (MatGroup n K)}
    {V : Type} [AddCommGroup V] [Module K V]

def torusMon (T : TorusChart r G) : SplitPoints r K →* G :=
  T.t.codRestrict G (fun t => T.inside ⟨t,rfl⟩)

def VWeight (T : TorusChart r G) (ρ : G →* Module.End K V)
    (a : Weight r) (v : V) : Prop :=
  ∀ t, ρ (torusMon T t) v = ST.ev a t • v

structure VSplit (T : TorusChart r G) (ρ : G →* Module.End K V) where
  S : Finset (Weight r)
  P : Weight r → Module.End K V
  total : (∑ a ∈ S, P a) = 1
  left : ∀ t, ∀ a ∈ S, ρ (torusMon T t) * P a = ST.ev a t • P a
  right : ∀ t, ∀ a ∈ S, P a * ρ (torusMon T t) = ST.ev a t • P a

def allChars (r : ℕ) (K : Type) [Field K] : Submonoid (SplitPoints r K → K) where
  carrier := Set.range (fun a : Weight r => (ST.ev a : SplitPoints r K → K))
  one_mem' := ⟨0,by funext t; simp [ST.ev,wtEval]⟩
  mul_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b,funext fun t => congrArg Units.val (PI.CQ.character_add a b t)⟩

def charAlg (r : ℕ) (K : Type) [Field K] : Subalgebra K (SplitPoints r K → K) :=
  Algebra.adjoin K (allChars r K : Set (SplitPoints r K → K))

theorem laurent_iff (f : SplitPoints r K → K) : LaurentCoord f ↔ f ∈ charAlg r K := by
  change LaurentCoord f ↔ f ∈ (charAlg r K).toSubmodule
  rw [charAlg,Algebra.adjoin_eq_span,Submonoid.closure_eq]
  change LaurentCoord f ↔ f ∈ Submodule.span K (Set.range
    (fun a : Weight r => (ST.ev a : SplitPoints r K → K)))
  constructor
  · rintro ⟨s,c,h⟩
    have he : f = ∑ a ∈ s, c a • (ST.ev a : SplitPoints r K → K) := by
      funext t
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h t
    rw [he]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,rfl⟩)
  · intro h
    obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
    refine ⟨c.support,c,fun t => ?_⟩
    simp only [Finsupp.sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem reg_torus (T : TorusChart r G) (f : G → K)
    (hf : RegOn (ST.coords G) f) : LaurentCoord (fun t => f (torusMon T t)) := by
  have h (i : PI.Slot n) :
      (fun t => ST.coords G (torusMon T t) i) ∈ charAlg r K := by
    rcases i with ⟨b,i,j⟩
    rw [← laurent_iff]
    cases b
    · change LaurentCoord fun t => ((T.t t)⁻¹).val i j
      obtain ⟨s,c,hc⟩ := T.regular i j
      change ∀ t, (T.t t).val i j = ∑ a ∈ s, c a * (wtEval a t : K) at hc
      let p := fun a : Weight r => -a
      refine ⟨s.image p,fun a => c (-a),fun t => ?_⟩
      change ((T.t t)⁻¹).val i j = _
      rw [←map_inv,hc t⁻¹,Finset.sum_image (show Set.InjOn p s from neg_injective.injOn)]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [p,neg_neg,wtEval,Pi.neg_apply,Pi.inv_apply,inv_zpow,zpow_neg]
    exact T.regular i j
  obtain ⟨p,hp⟩ := hf
  rw [laurent_iff]
  simp_rw [hp]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact (charAlg _ _).algebraMap_mem _
  | add p q hp hq => simp only [map_add]; exact (charAlg _ _).add_mem hp hq
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact (charAlg _ _).mul_mem hp (h i)

open Finset
variable [IsAlgClosed K]

theorem matrix_split {d : ℕ} (M : SplitPoints r K →* ST.WeightMatrix d K)
    (hr : ∀ i j, LaurentCoord fun t => M t i j) :
    ∃ s : Finset (Weight r), ∃ A : Weight r → ST.WeightMatrix d K,
      (∑ a ∈ s, A a) = 1 ∧
      ∀ t : SplitPoints r K, ∀ a ∈ s, M t * A a = ev a t • A a ∧
        A a * M t = ev a t • A a := by
  classical
  choose S c h using hr
  let s := (univ : Finset (Fin d × Fin d)).biUnion (fun p => S p.1 p.2)
  let A := fun a : Weight r => Matrix.of fun i j =>
    if a ∈ S i j then c i j a else 0
  have ht (t : SplitPoints r K) : M t = ∑ a ∈ s, ev a t • A a := by
    apply Matrix.ext
    intro i j
    rw [Matrix.sum_apply]
    refine (h i j t).trans ?_
    have hsub : S i j ⊆ s := fun b hb =>
      mem_biUnion.mpr ⟨(i,j),mem_univ _,hb⟩
    symm
    refine (sum_subset hsub ?_).symm.trans ?_
    · intro b _ hb
      simp [A,hb]
    · refine sum_congr rfl fun b hb => ?_
      simp [A,hb,ev,mul_comm]
  refine ⟨s,A,?_,?_⟩
  · simpa [ev,wtEval] using (ht 1).symm
  intro t
  have aux (u : SplitPoints r K) : M (t*u) = ∑ a ∈ s, ev a u • (ev a t • A a) := by
    rw [ht]
    refine sum_congr rfl fun a _ => ?_
    simp only [ev,wtEval,Pi.mul_apply,mul_zpow,prod_mul_distrib,Units.val_mul,smul_smul]
    rw [mul_comm]
  have l : ∀ a ∈ s, M t * A a = ev a t • A a := by
    apply ST.coeffs s (fun a => M t * A a) (fun a => ev a t • A a)
    intro u
    rw [← aux,map_mul,ht u,Finset.mul_sum]
    simp only [mul_smul_comm]
  have r' : ∀ a ∈ s, A a * M t = ev a t • A a := by
    apply ST.coeffs s (fun a => A a * M t) (fun a => ev a t • A a)
    intro u
    rw [← aux,mul_comm t u,map_mul,ht u,Finset.sum_mul]
    simp only [smul_mul_assoc]
  exact fun a ha => ⟨l a ha,r' a ha⟩

theorem split_rep [Module.Finite K V] (T : TorusChart r G)
    (ρ : G →* Module.End K V) (hr : Regular (ST.coords G) ρ) :
    Nonempty (VSplit T ρ) := by
  classical
  let b := Module.finBasis K V
  let e := LinearMap.toMatrixAlgEquiv b
  let M := e.toAlgHom.toMonoidHom.comp (ρ.comp (torusMon T))
  have h (i j) : LaurentCoord fun t => M t i j := by
    have h' := reg_torus T _ (hr (b j) (b.coord i)).1
    change LaurentCoord fun t => LinearMap.toMatrix b b (ρ (torusMon T t)) i j
    simp only [LinearMap.toMatrix_apply]
    exact h'
  obtain ⟨s,A,hA,hE⟩ := matrix_split M h
  refine ⟨s,fun a => e.symm (A a),?_,?_,?_⟩
  · rw [←map_sum,hA,map_one]
  · intro t a ha
    exact e.injective (by rw [map_mul,map_smul,e.apply_symm_apply];exact (hE t a ha).1)
  · intro t a ha
    exact e.injective (by rw [map_mul,map_smul,e.apply_symm_apply];exact (hE t a ha).2)

namespace VSplit
variable {T : TorusChart r G} {ρ : G →* Module.End K V} (D : VSplit T ρ)

omit [IsAlgClosed K] in
theorem apply_total (v : V) : ∑ a ∈ D.S, D.P a v = v := by
  rw [← LinearMap.sum_apply,D.total,one_apply_eq_self]

omit [IsAlgClosed K] in
theorem is_weight {a : Weight r} (ha : a ∈ D.S) (v : V) :
    VWeight T ρ a (D.P a v) := by
  intro t
  rw [←mul_apply_eq_comp,D.left t a ha,LinearMap.smul_apply]

omit [IsAlgClosed K] in
theorem decompose_action (v : V) (t : SplitPoints r K) :
    ρ (torusMon T t) v = ∑ a ∈ D.S, ST.ev a t • D.P a v := by
  conv_lhs => rw [← D.apply_total v,map_sum]
  exact Finset.sum_congr rfl fun a ha => D.is_weight ha v t

omit [IsAlgClosed K] in
theorem supported {v : V} (hv : v ≠ 0) : ∃ a ∈ D.S, D.P a v ≠ 0 := by
  by_contra! h
  exact hv ((D.apply_total v).symm.trans (Finset.sum_eq_zero h))

theorem project_eq {a b : Weight r} {v : V} (hv : VWeight T ρ a v)
    (hb : b ∈ D.S) (hne : D.P b v ≠ 0) : a = b := by
  apply PI.CQ.character_unique (K:=K)
  intro t
  have he : ST.ev a t • D.P b v = ST.ev b t • D.P b v := by
    rw [← map_smul,←hv t,←mul_apply_eq_comp,D.right t b hb,LinearMap.smul_apply]
  exact sub_eq_zero.mp ((smul_eq_zero.mp
    (show (ST.ev a t - ST.ev b t) • D.P b v = 0 by rw [sub_smul,he,sub_self])).resolve_right hne)

theorem project_self {a : Weight r} {v : V} (hv : VWeight T ρ a v) (hne : v ≠ 0) :
    a ∈ D.S ∧ D.P a v = v := by
  obtain ⟨b,hb,hp⟩ := D.supported hne
  obtain rfl := D.project_eq hv hb hp
  refine ⟨hb,?_⟩
  have hh := D.apply_total v
  rw [Finset.sum_eq_single_of_mem _ hb] at hh
  · exact hh
  · exact fun j hj ne => Classical.byContradiction fun h => ne (D.project_eq hv hj h).symm

omit [IsAlgClosed K] in
theorem fixed_weight {v : V} (hne : v ≠ 0)
    (hf : ∀ t, ∃ c : K, ρ (torusMon T t) v = c • v) :
    ∃ a ∈ D.S, VWeight T ρ a v := by
  obtain ⟨a,ha,hp⟩ := D.supported hne
  refine ⟨a,ha,fun t => ?_⟩
  obtain ⟨c,hc⟩ := hf t
  have he : c • D.P a v = ST.ev a t • D.P a v := by
    rw [← map_smul,←hc,←mul_apply_eq_comp,D.right t a ha,LinearMap.smul_apply]
  have eq := sub_eq_zero.mp ((smul_eq_zero.mp
    (show (c - ST.ev a t) • D.P a v = 0 by rw [sub_smul,he,sub_self])).resolve_right hp)
  rwa [←eq]
end VSplit

end
end FL
end

section
/- SPDX-License-Identifier: Apache-2.0 -/
namespace FL
open MvPolynomial
noncomputable section

variable (K : Type) [Field K] {V : Type} [AddCommGroup V] [Module K V]

def ClosedCone (C : Set V) : Prop :=
  (∀ (a : K) v, v ∈ C → a • v ∈ C) ∧
  ∀ v : V, (∀ p : MvPolynomial (V →ₗ[K] K) K,
    (∀ w ∈ C, MvPolynomial.eval (fun l => l w) p = 0) →
      MvPolynomial.eval (fun l => l v) p = 0) → v ∈ C

end
end FL
end

section
namespace FL
open ResearchSupport.Defs.Ramanujan.C3
open PI PI.SS ST Finset
noncomputable section

variable {K : Type} [Field K] {n r : ℕ} {G : Subgroup (MatGroup n K)}
    {V : Type} [AddCommGroup V] [Module K V]

/-- A separating integral cocharacter. The polynomial argument is the
first step of ST.separate, retaining the integral exponents. -/
theorem sep_height (s : Finset (Weight r)) :
    ∃ b : Weight r, Set.InjOn (fun a => pairing a b) (s : Set (Weight r)) := by
  classical
  let d := (s ×ˢ s).filter (fun p => p.1 ≠ p.2)
  let l (a : Weight r) : MvPolynomial (Fin r) ℤ :=
    ∑ i, MvPolynomial.C (a i) * MvPolynomial.X i
  have ev (a b : Weight r) : MvPolynomial.eval b (l a) = pairing a b := by
    simp [l,pairing]
  have li : Function.Injective l := by
    intro a b he
    funext i
    have eq := congrArg (MvPolynomial.eval (Pi.single i (1:ℤ))) he
    rw [ev,ev] at eq
    simpa [pairing,Pi.single_apply] using eq
  obtain ⟨b,hb⟩ : ∃ b : Weight r, ∀ p ∈ d, pairing p.1 b ≠ pairing p.2 b := by
    by_contra! bad
    have hz : ∏ p ∈ d, (l p.1 - l p.2) = 0 := by
      apply MvPolynomial.funext
      intro b
      obtain ⟨p,hp,h⟩ := bad b
      rw [map_zero,map_prod]
      exact prod_eq_zero hp (by rw [map_sub,ev,ev,h,sub_self])
    exact (prod_ne_zero_iff.mpr (fun p hp =>
      sub_ne_zero.mpr (li.ne (mem_filter.mp hp).2))) hz
  refine ⟨b,?_⟩
  intro a ha c hc he
  by_contra hn
  exact hb (a,c) (mem_filter.mpr ⟨mem_product.mpr ⟨ha,hc⟩,hn⟩) he

theorem cone_curve_zero [Infinite K] (C : Set V) (hC : ClosedCone K C)
    (f : K → V) (hc : ∀ t, t ≠ 0 → f t ∈ C)
    (hf : ∀ l : V →ₗ[K] K, ∃ p : Polynomial K, ∀ t, l (f t) = p.eval t) :
    f 0 ∈ C := by
  choose p hp using hf
  apply hC.2
  intro q hq
  let P := MvPolynomial.aeval p q
  have eq (t : K) : P.eval t = MvPolynomial.eval (fun l => l (f t)) q := by
    let φ : Polynomial K →ₐ[K] K := Polynomial.aeval t
    have he : (fun l => φ (p l)) = (fun l => l (f t)) := funext fun l => (hp l t).symm
    change φ (MvPolynomial.aeval p q) = _
    rw [MvPolynomial.comp_aeval_apply,he,MvPolynomial.aeval_eq_eval]
  have hz : P = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_univ.sdiff (Set.finite_singleton (0:K))).mono ?_
    intro t ht
    change P.eval t = Polynomial.eval t 0
    rw [eq,hq _ (hc _ ht.2),Polynomial.eval_zero]
  rw [← eq,hz,Polynomial.eval_zero]

namespace VSplit
variable {T : TorusChart r G} {ρ : G →* Module.End K V} (D : VSplit T ρ)

def contract (v : V) (a b : Weight r) (t : K) :=
  ∑ i ∈ D.S, t ^ (pairing a b - pairing i b).toNat • D.P i v

theorem contract_poly (v : V) (a b : Weight r) (l : V →ₗ[K] K) :
    ∃ p : Polynomial K, ∀ t, l (D.contract v a b t) = p.eval t := by
  refine ⟨∑ i ∈ D.S, Polynomial.X ^ (pairing a b - pairing i b).toNat *
    Polynomial.C (l (D.P i v)),fun t => ?_⟩
  simp only [contract,map_sum,map_smul,Polynomial.eval_finsetSum,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,smul_eq_mul]

theorem contract_eq (v : V) (a b : Weight r)
    (h : ∀ i ∈ D.S, D.P i v ≠ 0 → i ≠ a → pairing i b < pairing a b) (t : Kˣ) :
    D.contract v a b t = (t ^ pairing a b : Kˣ).val •
      ρ (torusMon T (coEval b t⁻¹)) v := by
  rw [contract,D.decompose_action,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases hn : D.P i v = 0
  · simp [hn]
  have hle : pairing i b ≤ pairing a b :=
    (eq_or_ne i a).elim (fun e => by rw [e]) (fun hne => (h i hi hn hne).le)
  rw [smul_smul,ST.ev,eval_pair,←Units.val_mul,inv_zpow,←zpow_sub,
    ←Int.toNat_of_nonneg (sub_nonneg.mpr hle),zpow_natCast,Units.val_pow_eq_pow_val]
  simp [max_eq_left (sub_nonneg.mpr hle)]

theorem contract_zero (v : V) (a b : Weight r) (ha : a ∈ D.S)
    (h : ∀ i ∈ D.S, D.P i v ≠ 0 → i ≠ a → pairing i b < pairing a b) :
    D.contract v a b 0 = D.P a v := by
  classical
  rw [contract,Finset.sum_eq_single_of_mem _ ha]
  · simp
  · intro i hi hn
    by_cases he : D.P i v = 0
    · simp [he]
    have hh := h i hi he hn
    have hne : 0 < (pairing a b - pairing i b).toNat := by omega
    rw [zero_pow hne.ne',zero_smul]

theorem highest [Infinite K] {C : Set V} (hC : ClosedCone K C)
    (hst : ∀ t, ∀ v ∈ C, ρ (torusMon T t) v ∈ C)
    (v : V) (hv : v ∈ C) (a b : Weight r) (ha : a ∈ D.S)
    (h : ∀ i ∈ D.S, D.P i v ≠ 0 → i ≠ a → pairing i b < pairing a b) : D.P a v ∈ C := by
  rw [← D.contract_zero v a b ha h]
  refine cone_curve_zero C hC _ ?_ (D.contract_poly v a b)
  intro t ht
  rw [show t = (Units.mk0 t ht).val from rfl,D.contract_eq v a b h]
  exact hC.1 _ _ (hst _ _ hv)

end VSplit

def FixWeights (T : TorusChart r G) (ρ : G →* Module.End K V) (C : Set V) : Set (Weight r) :=
  {a | ∃ v ∈ C, v ≠ 0 ∧ VWeight T ρ a v}

namespace VSplit
variable {T : TorusChart r G} {ρ : G →* Module.End K V} (D : VSplit T ρ)

def cloud (C : Set V) : Set (Weight r) := {a ∈ D.S | ∃ v ∈ C, D.P a v ≠ 0}

theorem fixed_cloud [IsAlgClosed K] (C : Set V) :
    FixWeights T ρ C ⊆ D.cloud C := by
  rintro a ⟨v,hv,hn,h⟩
  obtain ⟨ha,he⟩ := D.project_self h hn
  exact ⟨ha,v,hv,he.trans_ne hn⟩

theorem peak [Infinite K] {C : Set V} (hC : ClosedCone K C)
    (hn : ∃ v ∈ C, v ≠ 0) (hst : ∀ t, ∀ v ∈ C, ρ (torusMon T t) v ∈ C) :
    ∃ a b : Weight r, a ∈ FixWeights T ρ C ∧
      (∀ i ∈ D.cloud C, i ≠ a → pairing i b < pairing a b) ∧ ∀ v ∈ C, D.P a v ∈ C := by
  classical
  obtain ⟨v,hv,hne⟩ := hn
  obtain ⟨i,hi,hn⟩ := D.supported hne
  obtain ⟨b,hb⟩ := sep_height D.S
  let s := D.S.filter (fun j => ∃ v ∈ C, D.P j v ≠ 0)
  obtain ⟨a,ha,hm⟩ := s.exists_max_image (fun x => pairing x b)
    ⟨i,mem_filter.mpr ⟨hi,v,hv,hn⟩⟩
  obtain ⟨has,u,hu,hnu⟩ := mem_filter.mp ha
  have high : ∀ i ∈ D.cloud C, i ≠ a → pairing i b < pairing a b :=
    fun j hj ne => lt_of_le_of_ne (hm j (mem_filter.mpr hj))
      (fun eq => ne (hb hj.1 has eq))
  have mem (v : V) (hv : v ∈ C) : D.P a v ∈ C := D.highest hC hst v hv a b has
    (fun j hj he => high j ⟨hj,v,hv,he⟩)
  exact ⟨a,b,⟨D.P a u,mem u hu,hnu,D.is_weight has _⟩,high,mem⟩

end VSplit

end
end FL
end
