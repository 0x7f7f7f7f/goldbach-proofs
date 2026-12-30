import Mathlib
import Conjectures.GeneralizedRamanujan.FullLeviBySimpleRoots.Semisimple

section
namespace LangDiagonal

open ResearchSupport.Defs.Ramanujan.C3

variable {I K R : Type} [Fintype I] [DecidableEq I] [Field K] [Fintype R]

omit [DecidableEq I] in
/-- Use the simultaneous weight separation from the verified Levi theorem. -/
theorem sep [IsAlgClosed K] (w : I → R → ℤ) :
    ∃ a : R → Kˣ, ∀ i j, w i ≠ w j → (∏ r, a r ^ w i r) ≠ ∏ r, a r ^ w j r := by
  classical
  let e := Fintype.equivFin R
  let v (i : I) : Weight (Fintype.card R) := fun r => w i (e.symm r)
  obtain ⟨b,h⟩ := ST.separate (K := K) (Finset.univ.image v)
  have hm (i : I) : v i ∈ (↑(Finset.univ.image v) : Set (Weight (Fintype.card R))) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have he (i : I) : (∏ r, b (e r) ^ w i r) = wtEval (v i) b := by
    unfold wtEval
    apply Fintype.prod_equiv e
    intro r
    simp [v]
  refine ⟨fun r => b (e r), fun i j hij heq => ?_⟩
  rw [he i, he j] at heq
  have hv := h (hm i) (hm j) (congrArg Units.val heq)
  exact hij (funext (fun r => by simpa only [v, Equiv.symm_apply_apply] using congrFun hv (e r)))

theorem commute_all (D : Matrix I I K) (c b : I → K)
    (h : D * Matrix.diagonal c = Matrix.diagonal c * D)
    (he : ∀ i j, c i = c j → b i = b j) :
    D * Matrix.diagonal b = Matrix.diagonal b * D := by
  ext i j
  have hh := congrArg (fun A => A i j) h
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hh ⊢
  by_cases h0 : D i j = 0
  · simp [h0]
  rw [mul_comm (c i)] at hh
  rw [he j i (mul_left_cancel₀ h0 hh),mul_comm]

theorem map_tr {G : Type} [Group G] (F : G ≃* G) (g c : G) (H : Subgroup G)
    (hg : F g * c = g)
    (hh : H.map F.toMonoidHom = H.map (MulAut.conj c).toMonoidHom) :
    (H.map (MulAut.conj g).toMonoidHom).map F.toMonoidHom =
      H.map (MulAut.conj g).toMonoidHom := by
  have he : F.toMonoidHom.comp (MulAut.conj g).toMonoidHom =
      (MulAut.conj (F g)).toMonoidHom.comp F.toMonoidHom := by
    ext x
    simp [MulAut.conj_apply]
  rw [Subgroup.map_map,he,← Subgroup.map_map,hh,Subgroup.map_map]
  congr 1
  ext x
  change F g * (c * x * c⁻¹) * (F g)⁻¹ = g * x * g⁻¹
  conv_rhs => rw [← hg]
  group

end LangDiagonal
end

section
namespace LangMap

open Matrix

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]
variable (G : Subgroup (Matrix.GeneralLinearGroup I K))


def raw (s : Bool × I × I) (x : G) : K :=
  (if s.1 then x⁻¹.val.val else x.val.val) s.2.1 s.2.2

noncomputable def coord : Subalgebra K (G → K) := Algebra.adjoin K (Set.range (raw G))

noncomputable def gen (s : Bool × I × I) : coord G :=
  ⟨raw G s, Algebra.subset_adjoin (Set.mem_range_self s)⟩

theorem gen_ind {p : coord G → Prop}
    (hv : ∀ s, p (gen G s)) (hc : ∀ a : K, p (algebraMap K (coord G) a))
    (ha : ∀ x y, p x → p y → p (x+y)) (hm : ∀ x y, p x → p y → p (x*y))
    (x : coord G) : p x := by
  rcases x with ⟨x,hx⟩
  apply Algebra.adjoin_induction (p := fun x hx => p ⟨x,hx⟩) _ _ _ _ hx
  · rintro _ ⟨s,rfl⟩
    exact hv s
  · exact hc
  · exact fun x y hx hy => ha ⟨x,hx⟩ ⟨y,hy⟩
  · exact fun x y hx hy => hm ⟨x,hx⟩ ⟨y,hy⟩

def ev (p : MvPolynomial (I × I) K) (g : Matrix.GeneralLinearGroup I K) : K :=
  MvPolynomial.eval (fun ij => g.val ij.1 ij.2) p

theorem invadj (g : Matrix.GeneralLinearGroup I K) :
    adjugate g.val = g.val.det • g⁻¹.val := by
  calc
    _ = adjugate g.val * (g.val * g⁻¹.val) := by rw [g.mul_inv,mul_one]
    _ = _ := by rw [← mul_assoc, Matrix.adjugate_mul,smul_mul_assoc,one_mul]

theorem represent (x : coord G) :
    ∃ p q : MvPolynomial (I × I) K, ∀ g : G, ev q g.val ≠ 0 ∧ ev p g.val = x.val g * ev q g.val := by
  induction x using gen_ind G with
  | hv s =>
    rcases s with ⟨(_|_),i,j⟩
    · exact ⟨MvPolynomial.X (i,j),1,fun g => by simp [ev,gen,raw]⟩
    let M : Matrix I I (MvPolynomial (I × I) K) := .of fun i j => MvPolynomial.X (i,j)
    refine ⟨M.adjugate i j,M.det,?_⟩
    intro g
    let f := MvPolynomial.eval (fun ij : I × I => g.val.val ij.1 ij.2)
    have he : f.mapMatrix M = g.val.val := by
      ext i j
      simp [M,f]
    have hd : f M.det = g.val.val.det := by rw [f.map_det,he]
    have hj : f (M.adjugate i j) = (g.val.val.det • g.val⁻¹.val) i j := by
      change (f.mapMatrix M.adjugate) i j = _
      rw [f.map_adjugate,he,invadj]
    change f M.det ≠ 0 ∧ f (M.adjugate i j) = g.val⁻¹.val i j * f M.det
    rw [hd,hj, Matrix.smul_apply,smul_eq_mul,mul_comm]
    exact ⟨((Matrix.isUnit_iff_isUnit_det _).mp g.val.isUnit).ne_zero,rfl⟩
  | hc a =>
    refine ⟨MvPolynomial.C a,1,?_⟩
    intro g
    change ev _ _ ≠ 0 ∧ ev _ _ = a * ev _ _
    simp [ev]
  | ha x y hx hy =>
    obtain ⟨p,q,hp⟩ := hx
    obtain ⟨r,s,hr⟩ := hy
    refine ⟨p*s+r*q,q*s,fun g => ?_⟩
    change _ ∧ _ = (x.val g + y.val g) * _
    obtain ⟨hq,h1⟩ := hp g
    obtain ⟨hs,h2⟩ := hr g
    unfold ev at *
    rw [map_add,map_mul,map_mul,map_mul,h1,h2]
    exact ⟨mul_ne_zero hq hs,by ring⟩
  | hm x y hx hy =>
    obtain ⟨p,q,hp⟩ := hx
    obtain ⟨r,s,hr⟩ := hy
    refine ⟨p*r,q*s,fun g => ?_⟩
    change _ ∧ _ = (x.val g * y.val g) * _
    obtain ⟨hq,h1⟩ := hp g
    obtain ⟨hs,h2⟩ := hr g
    unfold ev at *
    rw [map_mul,map_mul,h1,h2]
    exact ⟨mul_ne_zero hq hs,by ring⟩

theorem domain
    (hirr : ∀ p r, (∀ g ∈ G, ev p g * ev r g = 0) →
        (∀ g ∈ G, ev p g = 0) ∨ (∀ g ∈ G, ev r g = 0)) : IsDomain (coord G) := by
  refine (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr ⟨⟨?_⟩,inferInstance⟩
  intro x y h
  obtain ⟨p,q,hp⟩ := represent G x
  obtain ⟨r,s,hr⟩ := represent G y
  have hm (g : G) : x.val g * y.val g = 0 := congrArg (fun t : coord G => t.val g) h
  have hz (g) (hg : g ∈ G) : ev p g * ev r g = 0 := by
    let u : G := ⟨g,hg⟩
    change ev p u.val * ev r u.val = 0
    rw [(hp u).2,(hr u).2,mul_mul_mul_comm,hm,zero_mul]
  rcases hirr _ _ hz with h1 | h2
  · left
    exact Subtype.ext (funext fun g => (mul_eq_zero.mp ((hp g).2.symm.trans (h1 _ g.property))).resolve_right (hp g).1)
  · right
    exact Subtype.ext (funext fun g => (mul_eq_zero.mp ((hr g).2.symm.trans (h2 _ g.property))).resolve_right (hr g).1)

theorem ft : Algebra.FiniteType K (coord G) := by
  constructor
  rw [Subalgebra.fg_def]
  refine ⟨Set.range (gen G),Set.finite_range _,eq_top_iff.mpr ?_⟩
  intro x _
  exact gen_ind G (p := fun z => z ∈ Algebra.adjoin K (Set.range (gen G)))
    (fun i => Algebra.subset_adjoin (Set.mem_range_self i)) (fun a => Subalgebra.algebraMap_mem _ a)
    (fun _ _ => add_mem) (fun _ _ => mul_mem) x

end LangMap
end

section
namespace LangMap

open Matrix

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]
variable (G : Subgroup (Matrix.GeneralLinearGroup I K))


noncomputable def mat (d : Bool) : Matrix I I (coord G) := .of fun i j => gen G (d,i,j)

noncomputable def pt (x : G) : coord G →ₐ[K] K :=
  (Pi.evalAlgHom K (fun _ : G => K) x).comp (coord G).val

theorem pt_apply (x : G) (u : coord G) : pt G x u = u.val x := rfl

theorem mat_pt (x : G) (d : Bool) :
    (mat G d).map (pt G x) = (if d then x⁻¹.val.val else x.val.val) := by
  ext i j
  rfl

theorem sep {x y : coord G} (h : ∀ g : G, pt G g x = pt G g y) : x = y :=
  Subtype.ext (funext h)

theorem mat_sep {X Y : Matrix I I (coord G)}
    (h : ∀ g : G, X.map (pt G g) = Y.map (pt G g)) : X = Y := by
  apply Matrix.ext
  intro i j
  exact sep G (fun g => congrArg (fun M : Matrix I I K => M i j) (h g))

theorem mat_unit :
    mat G false * mat G true = 1 ∧ mat G true * mat G false = 1 := by
  constructor
  · apply mat_sep G
    intro g
    rw [Matrix.map_mul,mat_pt,mat_pt, Matrix.map_one _ (map_zero _) (map_one _)]
    exact g.val.mul_inv
  · apply mat_sep G
    intro g
    rw [Matrix.map_mul,mat_pt,mat_pt, Matrix.map_one _ (map_zero _) (map_one _)]
    exact g.val.inv_mul

theorem realize
    (hclosed : ∀ x ∉ G, ∃ p, ev p x ≠ 0 ∧ ∀ y ∈ G, ev p y = 0)
    (u : coord G →ₐ[K] K) :
    ∃ x : G, (mat G false).map u = x.val.val := by
  let x : Matrix.GeneralLinearGroup I K :=
    ⟨(mat G false).map u, (mat G true).map u, by
      rw [← Matrix.map_mul, (mat_unit G).1, Matrix.map_one _ (map_zero _) (map_one _)], by
      rw [← Matrix.map_mul, (mat_unit G).2, Matrix.map_one _ (map_zero _) (map_one _)]⟩
  have hx : x ∈ G := by
    by_contra hn
    obtain ⟨p,hp,hz⟩ := hclosed x hn
    let a : I × I → coord G := fun s => gen G (false,s)
    have he (v : coord G →ₐ[K] K) :
        v (MvPolynomial.aeval a p) = MvPolynomial.eval (fun s => v (a s)) p := by
      clear hp hz
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p r hp hr => rw [map_add,map_add,map_add,hp,hr]
      | mul_X p i hp => rw [map_mul,map_mul,map_mul,hp,MvPolynomial.aeval_X,MvPolynomial.eval_X]
    have h0 : MvPolynomial.aeval a p = 0 := by
      apply sep G
      intro g
      rw [he,map_zero]
      exact hz _ g.property
    have hu := he u
    rw [h0,map_zero] at hu
    exact hp hu.symm
  exact ⟨⟨x,hx⟩,rfl⟩

variable (F : G ≃* G) (q : ℕ) (hF : ∀ x, (F x).val.val = x.val.val.map (fun a => a ^ q))

def L (x : G) := x⁻¹ * F x

include hF in
theorem pull_mem (f : coord G) :
    (fun g => f.val (L G F g)) ∈ coord G := by
  induction f using gen_ind G with
  | hv s =>
    rcases s with ⟨(_|_),i,j⟩
    · let M := mat G true * (mat G false).map (fun a => a ^ q)
      have h : (fun g => (gen G (false,i,j)).val (L G F g)) = (M i j).val := by
        funext g
        change (L G F g).val.val i j = pt G g (M i j)
        have he : M.map (pt G g) = (L G F g).val.val := by
          have hq : ((mat G false).map (fun a => a ^ q)).map (pt G g) = (F g).val.val := by
            ext i j
            rw [hF]
            simp only [Matrix.map_apply,map_pow]
            rfl
          unfold M
          rw [Matrix.map_mul,hq,mat_pt]
          rfl
        exact congrArg (fun N : Matrix I I K => N i j) he.symm
      rw [h]
      exact (M i j).property
    · let M := (mat G true).map (fun a => a ^ q) * mat G false
      have h : (fun g => (gen G (true,i,j)).val (L G F g)) = (M i j).val := by
        funext g
        change (L G F g)⁻¹.val.val i j = pt G g (M i j)
        have he : M.map (pt G g) = (L G F g)⁻¹.val.val := by
          have hq : ((mat G true).map (fun a => a ^ q)).map (pt G g) = (F g⁻¹).val.val := by
            ext i j
            rw [hF]
            simp only [Matrix.map_apply,map_pow]
            rfl
          unfold M L
          rw [Matrix.map_mul,hq,mat_pt,show (g⁻¹ * F g)⁻¹ = (F g)⁻¹ * g by group,map_inv]
          rfl
        exact congrArg (fun N : Matrix I I K => N i j) he.symm
      rw [h]
      exact (M i j).property
  | hc a => exact (coord G).algebraMap_mem a
  | ha x y hx hy => exact add_mem hx hy
  | hm x y hx hy => exact mul_mem hx hy

noncomputable def pull (h : ∀ x, (F x).val.val = x.val.val.map (fun a => a ^ q)) :
    coord G →ₐ[K] coord G where
  toFun f := ⟨_,pull_mem G F q h f⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

end LangMap
end

section
/-! Finite endomorphisms of a domain and lifting closed points. -/
namespace LangAux

theorem inj (K R : Type) [Field K] [CommRing R] [Algebra K R]
    [IsDomain R] [IsNoetherianRing R]
    (f : R →ₐ[K] R) (hf : Algebra.IsIntegral f.range R) : Function.Injective f := by
  have hn : ∀ I : Ideal R, I.IsPrime → I < I.comap f → False := by
    intro I
    have hw : WellFounded ((· > ·) : Ideal R → Ideal R → Prop) := wellFounded_gt
    induction I using hw.induction with
    | h I ih =>
      intro hi hl
      apply ih (I.comap f) hl (Ideal.comap_isPrime f I)
      apply lt_of_le_not_ge (Ideal.comap_mono hl.le)
      intro hr
      apply (Ideal.IsIntegral.under_lt_under (R := f.range) hl).not_ge
      intro y hy
      obtain ⟨x, hx⟩ := y.property
      rw [Ideal.mem_under] at hy ⊢
      change f y.val ∈ I at hy
      change y.val ∈ I
      rw [← hx] at hy ⊢
      exact hr (show x ∈ (I.comap f).comap f from hy)
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_comap_bot]
  by_contra h
  exact hn ⊥ inferInstance (bot_lt_iff_ne_bot.mpr h)

theorem extend (K R : Type) [Field K] [IsAlgClosed K] [CommRing R] [Algebra K R]
    (f : R →ₐ[K] R) (hf : Algebra.IsIntegral f.range R) (hi : Function.Injective f)
    (g : R →ₐ[K] K) : ∃ u : R →ₐ[K] K, ∀ x, u (f x) = g x := by
  let e := AlgEquiv.ofInjective f hi
  let φ : f.range →ₐ[K] K := g.comp e.symm.toAlgHom
  have hs : Function.Surjective φ := fun z =>
    ⟨algebraMap K f.range z, by rw [φ.commutes]; rfl⟩
  have hm := RingHom.ker_isMaximal_of_surjective φ hs
  obtain ⟨J,hJ,h⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := R)
    (RingHom.ker φ) (by
      rw [(RingHom.injective_iff_ker_eq_bot (algebraMap f.range R)).mp
        (show Function.Injective (algebraMap f.range R) from Subtype.val_injective)]
      exact bot_le)
  have he (y : f.range) : Ideal.Quotient.mk J y.val = algebraMap K (R ⧸ J) (φ y) := by
    rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq]
    have hh : y - algebraMap K f.range (φ y) ∈ J.under f.range := by
      rw [h, RingHom.mem_ker, map_sub, φ.commutes]
      exact sub_self _
    exact hh
  have ht : (algebraMap K (R ⧸ J)).IsIntegral := by
    apply RingHom.IsIntegral.tower_top φ.toRingHom
    rw [show (algebraMap K (R ⧸ J)).comp φ.toRingHom =
          (Ideal.Quotient.mk J).comp (algebraMap f.range R) by
      ext y
      exact (he y).symm]
    exact RingHom.IsIntegral.trans _ _ (fun y => hf.isIntegral y)
      (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective)
  have : Algebra.IsIntegral K (R ⧸ J) := ⟨ht⟩
  let w : R ⧸ J →ₐ[K] K := IsAlgClosed.lift
  refine ⟨w.comp (Ideal.Quotient.mkₐ K J), fun x => ?_⟩
  change w (Ideal.Quotient.mk J (e x).val) = g x
  rw [he, w.commutes]
  change g (e.symm (e x)) = g x
  rw [e.symm_apply_apply]

end LangAux
end

section
namespace LangMap

open Matrix

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]
variable (G : Subgroup (Matrix.GeneralLinearGroup I K))


variable (F : G ≃* G) (q : ℕ) (hF : ∀ x, (F x).val.val = x.val.val.map (fun a => a ^ q))

theorem mat_pow :
    (mat G false).map (fun a => a ^ q) =
      mat G false * (mat G false).map (pull G F q hF) ∧
    (mat G true).map (fun a => a ^ q) =
      (mat G true).map (pull G F q hF) * mat G true := by
  have hp (g : G) (d : Bool) :
      ((mat G d).map (pull G F q hF)).map (pt G g) =
      (mat G d).map (pt G (L G F g)) := by
    apply Matrix.ext
    intro i j
    rfl
  constructor
  · apply mat_sep G
    intro g
    have hl : ((mat G false).map (fun a => a ^ q)).map (pt G g) = (F g).val.val := by
      ext i j
      rw [hF]
      simp only [Matrix.map_apply,map_pow]
      rfl
    rw [hl,Matrix.map_mul,hp,mat_pt,mat_pt]
    change (F g).val.val = (g * L G F g).val.val
    rw [L,mul_inv_cancel_left]
  · apply mat_sep G
    intro g
    have hl : ((mat G true).map (fun a => a ^ q)).map (pt G g) = (F g⁻¹).val.val := by
      ext i j
      rw [hF]
      simp only [Matrix.map_apply,map_pow]
      rfl
    rw [hl,Matrix.map_mul,hp,mat_pt,mat_pt]
    change (F g⁻¹).val.val = ((L G F g)⁻¹ * g⁻¹).val.val
    rw [map_inv,show (L G F g)⁻¹ * g⁻¹ = (F g)⁻¹ by unfold L;group]

theorem gen_pow (s : Bool × I × I) :
    gen G s ^ q ∈ Submodule.span (pull G F q hF).range (Set.range (gen G)) := by
  let T := pull G F q hF
  let W := Submodule.span T.range (Set.range (gen G))
  have h (x : coord G) (s : Bool × I × I) : T x * gen G s ∈ W :=
    W.smul_mem (⟨T x,⟨x,rfl⟩⟩ : T.range) (Submodule.subset_span (Set.mem_range_self s))
  rcases s with ⟨(_|_),i,j⟩
  · change ((mat G false).map (fun a => a ^ q)) i j ∈ W
    rw [(mat_pow G F q hF).1,Matrix.mul_apply]
    apply W.sum_mem
    intro a _
    rw [mul_comm]
    exact h _ (false,i,a)
  · change ((mat G true).map (fun a => a ^ q)) i j ∈ W
    rw [(mat_pow G F q hF).2,Matrix.mul_apply]
    apply W.sum_mem
    intro a _
    exact h _ (true,a,j)

theorem integral_of_gen
    (hg : ∀ s, IsIntegral (pull G F q hF).range (gen G s)) :
    Algebra.IsIntegral (pull G F q hF).range (coord G) := by
  let S := (pull G F q hF).range
  constructor
  intro x
  apply gen_ind G hg _ _ _ x
  · intro a
    exact isIntegral_algebraMap (R := S) (x := algebraMap K S a)
  · exact fun _ _ hx hy => hx.add hy
  · exact fun _ _ hx hy => hx.mul hy

theorem surjective [IsAlgClosed K]
    (hclosed : ∀ x ∉ G, ∃ p, ev p x ≠ 0 ∧ ∀ y ∈ G, ev p y = 0)
    (hirr : ∀ p r, (∀ g ∈ G, ev p g * ev r g = 0) →
        (∀ g ∈ G, ev p g = 0) ∨ (∀ g ∈ G, ev r g = 0))
    (hint : Algebra.IsIntegral (pull G F q hF).range (coord G)) :
    ∀ c : G, ∃ x : G, x⁻¹ * F x = c := by
  intro c
  let T := pull G F q hF
  let _ : IsDomain (coord G) := domain G hirr
  let _ : Algebra.FiniteType K (coord G) := ft G
  let _ : IsNoetherianRing (coord G) := Algebra.FiniteType.isNoetherianRing K (coord G)
  have hi : Function.Injective T := LangAux.inj K _ T hint
  obtain ⟨φ,hφ⟩ := LangAux.extend K _ T hint hi (pt G c)
  obtain ⟨x,hx⟩ := realize G hclosed φ
  have hh : ((mat G false).map T).map φ = c.val.val := by
    apply Matrix.ext
    intro i j
    exact hφ (gen G (false,i,j))
  have he : ((mat G false).map (fun a => a ^ q)).map φ = (F x).val.val := by
    rw [hF,← hx]
    ext i j
    simp only [Matrix.map_apply,map_pow]
  rw [(mat_pow G F q hF).1, Matrix.map_mul,hx,hh] at he
  refine ⟨x,?_⟩
  have hf : F x = x * c := Subtype.ext (Units.ext he.symm)
  rw [hf,inv_mul_cancel_left]

end LangMap
end

section
namespace LangPower

/-- Once each q-th power lies in the original linear span, every monomial
reduces to monomials whose individual exponents are strictly below q. -/
theorem finite (S R I : Type) [CommRing S] [CommRing R] [Algebra S R] [Fintype I]
    (f : I → R) (q : ℕ) (hq : 1 < q)
    (hf : ∀ i, f i ^ q ∈ Submodule.span S (Set.range f)) :
    ∀ i, IsIntegral S (f i) := by
  classical
  let mon (a : I → ℕ) := ∏ i, f i ^ a i
  let wt (a : I → ℕ) := ∑ i, a i
  let small (a : I → Fin q) := mon fun i => (a i).val
  let M := Submodule.span S (Set.range small)
  have madd (a b : I → ℕ) : mon (a+b) = mon a * mon b := by
    simp only [mon, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  have wadd (a b : I → ℕ) : wt (a+b) = wt a + wt b := by
    simp only [wt, Pi.add_apply, Finset.sum_add_distrib]
  have ms (i : I) (t : ℕ) : mon (Pi.single i t) = f i ^ t := by
    simp [mon, Pi.single_apply]
  have ws (i : I) (t : ℕ) : wt (Pi.single i t) = t := by
    simp [wt]
  have hall (a : I → ℕ) : mon a ∈ M := by
    induction h : wt a using Nat.strong_induction_on generalizing a with
    | ind n ih =>
      by_cases he : ∀ i, a i < q
      · exact Submodule.subset_span ⟨(fun i => ⟨a i,he i⟩ : I → Fin q),rfl⟩
      push Not at he
      obtain ⟨i,hi⟩ := he
      let b : I → ℕ := a - Pi.single i q
      have hab : Pi.single i q + b = a := by
        funext j
        by_cases heq : j = i
        · subst j
          simp [b, Nat.add_sub_of_le hi]
        · simp [b, heq]
      have hs := congrArg wt hab
      rw [wadd, ws,h] at hs
      rw [← hab, madd, ms]
      refine Submodule.span_induction (p := fun x _ => x * mon b ∈ M) ?_ ?_ ?_ ?_ (hf i)
      · rintro _ ⟨j,rfl⟩
        rw [← pow_one (f j), ← ms, ← madd]
        exact ih (1 + wt b) (by omega) _ (by rw [wadd,ws])
      · rw [zero_mul]
        exact M.zero_mem
      · intro x y _ _ hx hy
        rw [add_mul]
        exact M.add_mem hx hy
      · intro c x _ hx
        rw [smul_mul_assoc]
        exact M.smul_mem _ hx
  have hone : (1 : R) ∈ M := by simpa [mon] using hall 0
  have hmul (x y : R) (hx : x ∈ M) (hy : y ∈ M) : x*y ∈ M := by
    refine Submodule.span_induction₂ (p := fun u v _ _ => u*v ∈ M)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
    · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      unfold small
      rw [← madd]
      exact hall _
    · intro y _
      rw [zero_mul]
      exact M.zero_mem
    · intro x _
      rw [mul_zero]
      exact M.zero_mem
    · intro a b c _ _ _ h1 h2
      rw [add_mul]
      exact M.add_mem h1 h2
    · intro a b c _ _ _ h1 h2
      rw [mul_add]
      exact M.add_mem h1 h2
    · intro a b c _ _ h
      rw [smul_mul_assoc]
      exact M.smul_mem _ h
    · intro a b c _ _ h
      rw [mul_smul_comm]
      exact M.smul_mem _ h
  intro i
  apply IsIntegral.of_mem_of_fg (M.toSubalgebra hone hmul)
    (Submodule.fg_span (Set.finite_range small))
  change f i ∈ M
  rw [← pow_one (f i), ← ms]
  exact hall _

end LangPower
end

section
namespace LangMap

theorem main : (∀ (k I : Type) [Field k] [Fintype k] [Fintype I] [DecidableEq I],
    let K := AlgebraicClosure k
    let q := Fintype.card k
    let L := Matrix.GeneralLinearGroup I K
    ∀ (G : Subgroup L) (F : G ≃* G),
      (∀ g, (F g).val.val = g.val.val.map (fun a => a ^ q)) →
      let ev := fun (p : MvPolynomial (I × I) K) (g : L) =>
        MvPolynomial.eval (fun ij => g.val ij.1 ij.2) p
      (∀ x ∉ G, ∃ p, ev p x ≠ 0 ∧ ∀ y ∈ G, ev p y = 0) →
      (∀ p r, (∀ g ∈ G, ev p g * ev r g = 0) →
        (∀ g ∈ G, ev p g = 0) ∨ (∀ g ∈ G, ev r g = 0)) →
      (∀ c : G, ∃ x : G, x⁻¹ * F x = c)) := by
  intro k I _ _ _ _ K q L G F hF ev hclosed hirr
  have hq : 1 < q := Fintype.one_lt_card
  exact surjective G F q hF hclosed hirr (integral_of_gen G F q hF
    (LangPower.finite (pull G F q hF).range (coord G) _ (gen G) q hq (gen_pow G F q hF)))

end LangMap
end

section
namespace LangIter

variable (k I : Type) [Field k] [Fintype k] [Fintype I] [DecidableEq I]

theorem power (G : Subgroup (Matrix.GeneralLinearGroup I (AlgebraicClosure k)))
    (F : G ≃* G)
    (hF : ∀ x : G, (F x).val.val = x.val.val.map (fun y => y ^ Fintype.card k))
    (x : G) (d : ℕ) :
    ((F^[d]) x).val.val = x.val.val.map (fun a => a ^ (Fintype.card k ^ d)) := by
  induction d with
  | zero =>
    ext i j
    simp
  | succ d ih =>
    rw [Function.iterate_succ_apply',hF,ih]
    ext i j
    simp only [Matrix.map_apply, pow_succ (Fintype.card k),pow_mul]

omit [Fintype I] in
theorem diagonal (R : Type) [Fintype R] (w : I → R → ℤ)
    (a : R → (AlgebraicClosure k)ˣ) (d : ℕ) :
    (Matrix.diagonal (fun i => (∏ r, a r ^ w i r).val)).map
      (fun x => x ^ (Fintype.card k ^ d)) =
      Matrix.diagonal (fun i => (∏ r, (a r ^ (Fintype.card k ^ d)) ^ w i r).val) := by
  have hq : Fintype.card k ^ d ≠ 0 := pow_ne_zero _ Fintype.card_ne_zero
  ext i j
  by_cases h : i = j
  · subst j
    simp only [Matrix.map_apply,Matrix.diagonal_apply_eq,← Units.val_pow_eq_pow_val,
      ← Finset.prod_pow]
    congr 1
    apply Finset.prod_congr rfl
    intro r _
    rw [← zpow_natCast,← zpow_natCast,← zpow_mul,← zpow_mul,mul_comm]
  · simp [h,zero_pow hq]

end LangIter
end

section
namespace LangPeriod

theorem exists_d (k : Type) [Field k] [Fintype k]
    (S : Set (AlgebraicClosure k)) (hf : S.Finite) (N : ℕ) :
    ∃ d : ℕ, 0 < d ∧ N < (Fintype.card k)^d - 1 ∧
      ∀ x ∈ S, x ^ ((Fintype.card k)^d) = x := by
  classical
  let E := IntermediateField.adjoin k S
  have : Finite S := hf
  have : FiniteDimensional k E := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  let : Fintype E := Fintype.ofEquiv _ (Module.finBasis k E).equivFun.toEquiv.symm
  have ht : Fintype.card E = Fintype.card k ^ Module.finrank k E := Module.card_eq_pow_finrank
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (N + 1) (Fintype.one_lt_card (α := E))
  have hp : 0 < m := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, pow_zero] at hm
    omega
  refine ⟨Module.finrank k E * m, Nat.mul_pos Module.finrank_pos hp, ?_, ?_⟩
  · rw [pow_mul, ← ht]
    omega
  · intro x hx
    rw [pow_mul, ← ht]
    let y : E := ⟨x, IntermediateField.subset_adjoin k S hx⟩
    exact congrArg Subtype.val (FiniteField.pow_card_pow m y)

end LangPeriod
end

theorem Conjectures.Liuxiv.LangRationalPair : (∀ (k I : Type) [Field k] [Fintype k] [Fintype I] [DecidableEq I],
    let K := AlgebraicClosure k
    let q := Fintype.card k
    let L := Matrix.GeneralLinearGroup I K
    ∀ (G : Subgroup L) (F : G ≃* G),
      (∀ g, (F g).val.val = g.val.val.map (fun a => a ^ q)) →
      let ev := fun (p : MvPolynomial (I × I) K) (g : L) =>
        MvPolynomial.eval (fun ij => g.val ij.1 ij.2) p
      (∀ x ∉ G, ∃ p, ev p x ≠ 0 ∧ ∀ y ∈ G, ev p y = 0) →
      (∀ p r, (∀ g ∈ G, ev p g * ev r g = 0) →
        (∀ g ∈ G, ev p g = 0) ∨ (∀ g ∈ G, ev r g = 0)) →
      (∀ c : G, ∃ x : G, x⁻¹ * F x = c) ∧
      ∀ (B T : Subgroup G) (R : Type) [Fintype R] [DecidableEq R]
        (w : I → R → ℤ) (P : L) (t : (R → Kˣ) →* G),
        T ≤ B → t.range = T → Function.Injective t →
        (∀ a, (P⁻¹ * (t a).val * P).val =
          Matrix.diagonal (fun i => (∏ r, a r ^ w i r).val)) →
        let tr := fun (g : G) (H : Subgroup G) => H.map (MulAut.conj g).toMonoidHom
        (∃ c : G, B.map F.toMonoidHom = tr c B ∧ T.map F.toMonoidHom = tr c T) →
        ∃ g : G, (tr g B).map F.toMonoidHom = tr g B ∧
          (tr g T).map F.toMonoidHom = tr g T ∧
          ∀ N : ℕ, ∃ (d : ℕ) (a : R → Kˣ), 0 < d ∧ N < q ^ d - 1 ∧
            (∀ b, (F^[d]) (g * t b * g⁻¹) = g * t (fun r => b r ^ (q ^ d)) * g⁻¹) ∧
            let s := g * t a * g⁻¹
            (F^[d]) s = s ∧ s ^ (q ^ d - 1) = 1 ∧
              (∀ i j, w i ≠ w j → (∏ r, a r ^ w i r) ≠ ∏ r, a r ^ w j r) ∧
              Subgroup.centralizer ({s} : Set G) = Subgroup.centralizer (tr g T : Set G) ∧
              (Subgroup.centralizer (T : Set G) = T →
                Subgroup.centralizer ({s} : Set G) = tr g T)) := by
  intro k I _ _ _ _ K q L G F hF ev hclosed hirr
  have hlang := LangMap.main k I G F hF hclosed hirr
  refine ⟨hlang, ?_⟩
  intro B T R _ _ w P t _ hT _ ht tr hex
  obtain ⟨c, hB, hc⟩ := hex
  obtain ⟨g,hg⟩ := hlang c⁻¹
  have hgc : F g * c = g := by rw [inv_mul_eq_iff_eq_mul.mp hg, inv_mul_cancel_right]
  refine ⟨g,LangDiagonal.map_tr F g c B hgc hB,LangDiagonal.map_tr F g c T hgc hc,?_⟩
  intro N
  obtain ⟨a,ha⟩ := LangDiagonal.sep (K := K) w
  let Q : L := g.val * P
  let φ := MulAut.conj g
  let weights (b : R → Kˣ) (i : I) := (∏ r, b r ^ w i r).val
  have hdiag (b : R → Kˣ) :
      (Q⁻¹ * (φ (t b)).val * Q).val = Matrix.diagonal (weights b) := by
    have eq : Q⁻¹ * (φ (t b)).val * Q = P⁻¹ * (t b).val * P := by
      change (g.val * P)⁻¹ * (g.val * (t b).val * g.val⁻¹) * (g.val * P) = _
      group
    rw [eq]
    exact ht b
  let coeff := fun (M : L) (p : I × I) => M.val p.1 p.2
  let S : Set K := Set.range (fun r => (a r).val) ∪ Set.range (coeff Q) ∪ Set.range (coeff Q⁻¹)
  obtain ⟨d, hd, hN, hper⟩ := LangPeriod.exists_d k S
    (((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)) N
  let f : K →ₐ[k] K := (FiniteField.frobeniusAlgHom k K)^d
  have hf (x : K) : f x = x ^ (q ^ d) := by
    change ((FiniteField.frobeniusAlgHom k K)^d) x = _
    rw [AlgHom.coe_pow]
    exact congrFun (pow_iterate q d) x
  have hmat (M : L) (h : Set.range (coeff M) ⊆ S) : M.val.map f = M.val := by
    ext i j
    rw [Matrix.map_apply,hf]
    exact hper _ (h ⟨(i,j),rfl⟩)
  have hQ := hmat Q (Set.Subset.trans Set.subset_union_right Set.subset_union_left)
  have hQi := hmat Q⁻¹ Set.subset_union_right
  have hq (b : R → Kˣ) :
      (F^[d]) (φ (t b)) = φ (t (fun r => b r ^ (q^d))) := by
    have H := congrArg (fun M => Matrix.map M f) (hdiag b)
    change (Q⁻¹.val * (φ (t b)).val.val * Q.val).map f = (Matrix.diagonal (weights b)).map f at H
    rw [Matrix.map_mul, Matrix.map_mul, hQ, hQi] at H
    have H' : (φ (t b)).val.val.map f = ((F^[d]) (φ (t b))).val.val := by
      rw [LangIter.power k I G F hF]
      ext i j
      exact hf _
    rw [H'] at H
    have HH : (Matrix.diagonal (weights b)).map f = Matrix.diagonal (weights (fun r => b r ^ (q^d))) := by
      rw [show ⇑f = fun x => x^(q^d) from funext hf]
      exact LangIter.diagonal k I R w b d
    rw [HH, ← hdiag] at H
    apply Subtype.ext
    apply mul_left_cancel (a := Q⁻¹)
    apply mul_right_cancel (b := Q)
    exact Units.ext H
  have ha' : a^(q^d) = a := by
    ext r
    exact hper _ (Or.inl (Or.inl ⟨r,rfl⟩))
  have hpow : a^(q^d-1) = 1 := by
    apply mul_right_cancel (b := a)
    rw [← pow_succ, Nat.sub_add_cancel (by unfold q; omega : 1 ≤ q ^ d), ha',one_mul]
  refine ⟨d,a,hd,hN,hq,?_,?_,ha,?_⟩
  · change (F^[d]) (φ (t a)) = φ (t a)
    rw [hq]
    exact congrArg (fun z => φ (t z)) ha'
  · change φ (t a) ^ _ = 1
    rw [← map_pow,← map_pow,hpow,map_one,map_one]
  · let H := tr g T
    have hmem : φ (t a) ∈ H := by
      exact ⟨t a,by rw [← hT]; exact ⟨a,rfl⟩,rfl⟩
    have hcent : Subgroup.centralizer ({φ (t a)} : Set G) = Subgroup.centralizer (H : Set G) := by
      apply le_antisymm
      · intro x hx y hy
        obtain ⟨z,hz,rfl⟩ := hy
        rw [← hT] at hz
        obtain ⟨b,rfl⟩ := hz
        let ψ : G →* L := (MulAut.conj Q⁻¹).toMonoidHom.comp G.subtype
        have he (b : R → Kˣ) : (ψ (φ (t b))).val = Matrix.diagonal (weights b) := by
          simpa only [ψ,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,Subgroup.coe_subtype,
            MulAut.conj_apply, inv_inv] using hdiag b
        have hi : Function.Injective ψ := (MulAut.conj Q⁻¹).injective.comp Subtype.val_injective
        have hx' := congrArg (fun z : G => (ψ z).val)
          (Subgroup.mem_centralizer_singleton_iff.mp hx).eq
        simp only [map_mul] at hx'
        change (ψ x).val * (ψ (φ (t a))).val = (ψ (φ (t a))).val * (ψ x).val at hx'
        rw [he] at hx'
        have hmat' := LangDiagonal.commute_all (ψ x).val (weights a) (weights b) hx' (by
          intro i j h
          have eq : w i = w j := Classical.byContradiction fun h' => ha i j h' (Units.ext h)
          simp [weights,eq])
        change φ (t b) * x = x * φ (t b)
        apply hi
        rw [map_mul,map_mul]
        apply Units.ext
        change (ψ (φ (t b))).val * (ψ x).val = (ψ x).val * (ψ (φ (t b))).val
        rw [he]
        exact hmat'.symm
      · exact fun x hx => Subgroup.mem_centralizer_singleton_iff.mpr ((hx _ hmem).symm)
    refine ⟨hcent, fun hC => ?_⟩
    change Subgroup.centralizer ({φ (t a)} : Set G) = H
    rw [hcent]
    apply le_antisymm
    · intro x hx
      refine ⟨φ.symm x, ?_, φ.apply_symm_apply x⟩
      rw [← hC]
      intro y hy
      apply φ.injective
      rw [map_mul,map_mul,φ.apply_symm_apply]
      exact hx (φ y) ⟨y,hy,rfl⟩
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := hx
      intro z hz
      obtain ⟨w,hw,rfl⟩ := hz
      have hy' := (show y ∈ Subgroup.centralizer (T : Set G) by rwa [hC])
      change φ w * φ y = φ y * φ w
      rw [← map_mul,← map_mul,hy' _ hw]
