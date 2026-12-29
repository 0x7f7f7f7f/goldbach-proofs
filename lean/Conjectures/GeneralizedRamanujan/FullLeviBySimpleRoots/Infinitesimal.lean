import Conjectures.GeneralizedRamanujan.FullLeviBySimpleRoots.Curves
import Conjectures.GeneralizedRamanujan.FullLeviBySimpleRoots.Semisimple

/- SPDX-License-Identifier: Apache-2.0 -/

section
namespace FL
open ST PI PI.SS InnerForms
open ResearchSupport.Defs.Ramanujan.C3
open MvPolynomial
noncomputable section
variable {K : Type} [Field K] {n r : ℕ}
    {G B H : Subgroup (MatGroup n K)}

/- Finiteness of the component relation. The induction on vanishing
   ideals follows PI.SS.finite_of_discrete. -/
theorem component_image {Y : Type} (D : Subgroup (MatGroup n K)) (f : MatGroup n K → Y)
    (hf : ∀ x ∈ D, ∀ y ∈ D, x⁻¹*y ∈ partGroup D → f x = f y) :
    (f '' (D : Set (MatGroup n K))).Finite := by
  have aux (I : Ideal (Reg n K)) : ∀ S : Set (MatGroup n K), S ⊆ D → van S = I →
      (f '' S).Finite := by
    induction I using WellFoundedGT.induction with
    | ind I ih =>
      intro S hs e
      subst I
      by_cases hi : Irr S
      · apply Set.Subsingleton.finite
        rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
        apply hf x (hs hx) y (hs hy)
        refine ⟨_,irr_translate hi x⁻¹ 1,?_,⟨x,hx,by simp⟩,⟨y,hy,mul_one _⟩⟩
        rintro _ ⟨z,hz,rfl⟩
        exact D.mul_mem (D.mul_mem (D.inv_mem (hs hx)) (hs hz)) D.one_mem
      have cut (p : Reg n K) (h : ∃ x ∈ S, eval (entriesInv x) p ≠ 0) :
          (f '' {x ∈ S | eval (entriesInv x) p = 0}).Finite := by
        refine ih (van {x ∈ S | eval (entriesInv x) p = 0}) ?_ _ (fun _ hx => hs hx.1) rfl
        refine lt_of_le_of_ne (fun q hq => mem_van.mpr fun x hx => mem_van.mp hq x hx.1) ?_
        obtain ⟨x,hx,hn⟩ := h
        intro e
        apply hn
        apply mem_van.mp _ x hx
        rw [e]
        exact mem_van.mpr fun _ hh => hh.2
      unfold Irr at hi
      push Not at hi
      obtain ⟨p,q,hp,hq,hpq⟩ := hi
      apply ((cut p hp).union (cut q hq)).subset
      rintro _ ⟨x,hx,rfl⟩
      by_cases he : eval (entriesInv x) p = 0
      · exact Or.inl ⟨x,⟨hx,he⟩,rfl⟩
      exact Or.inr ⟨x,⟨hx,hpq x hx he⟩,rfl⟩
  exact aux _ _ (Set.Subset.refl _) rfl

theorem uniform_power_part (D : Subgroup (MatGroup n K)) :
    ∃ m : ℕ, 0 < m ∧ ∀ x ∈ D, x^m ∈ partGroup D := by
  let f : MatGroup n K → MatGroup n K ⧸ partGroup D := QuotientGroup.mk
  have h := component_image D f (fun _ _ _ _ h => QuotientGroup.eq.mpr h)
  let I := f '' (D : Set (MatGroup n K))
  let _ : Fintype I := h.fintype
  let N := Fintype.card I
  refine ⟨N.factorial, Nat.factorial_pos _, ?_⟩
  intro x hx
  let q : Fin (N+1) → I := fun k => ⟨_, x^k.val, D.pow_mem hx _,rfl⟩
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt q
    (by rw [Fintype.card_fin];exact Nat.lt_succ_self _)
  have rep (i j : Fin (N+1)) (hij : i < j) (he : q i = q j) : x^N.factorial ∈ partGroup D := by
    have eq : f (x^i.val) = f (x^j.val) := congrArg Subtype.val he
    have e : (x^i.val)⁻¹*x^j.val ∈ partGroup D := QuotientGroup.eq.mp eq
    have hlt : i.val < j.val := hij
    rw [show x^j.val = x^i.val * x^(j.val-i.val) by
      rw [← pow_add, Nat.add_sub_of_le hlt.le],inv_mul_cancel_left] at e
    obtain ⟨b,hb⟩ := Nat.dvd_factorial (show 0 < j.val - i.val by omega)
      (show j.val-i.val ≤ N by omega)
    rw [hb,pow_mul]
    exact (partGroup D).pow_mem e _
  rcases lt_or_gt_of_ne hij with l | l
  · exact rep i j l he
  · exact rep j i l he.symm

theorem split_part [IsAlgClosed K] (D : Subgroup (MatGroup n K))
    (s : SplitPoints r K →* MatGroup n K) (hs : s.range ≤ D) :
    s.range ≤ partGroup D := by
  obtain ⟨m,hm,h⟩ := uniform_power_part D
  rintro _ ⟨t,rfl⟩
  have roots (i : Fin r) : ∃ x : Kˣ, x^m = t i := by
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (t i : K) hm
    have hn : x ≠ 0 := by
      rintro rfl
      exact (t i).ne_zero (hx.symm.trans (zero_pow hm.ne'))
    exact ⟨Units.mk0 x hn, Units.ext hx⟩
  choose q hq using roots
  have ht : q^m = t := funext fun i => (Pi.pow_apply _ _ _).trans (hq i)
  rw [← ht,map_pow]
  exact h _ (hs ⟨_,rfl⟩)

theorem torus_irred [IsAlgClosed K] (T : TorusChart r G) : ZIrreducible T.t.range := by
  have he : partGroup T.t.range = T.t.range :=
    le_antisymm (part_subset _) (split_part _ T.t le_rfl)
  exact he ▸ (show ZIrreducible (partGroup T.t.range) from irr_part _)

end
end FL
end

section
namespace FL
open ST PI PI.SS InnerForms
open ResearchSupport.Defs.Ramanujan.C3
open MvPolynomial
noncomputable section
variable {K : Type} [Field K] {n r : ℕ}
    {G B H : Subgroup (MatGroup n K)}


variable [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem torus_comm (T : TorusChart r G) {x y : MatGroup n K}
    (hx : x ∈ T.t.range) (hy : y ∈ T.t.range) : Commute x y := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  exact (Commute.all u v).map T.t

omit [IsAlgClosed K] in
theorem torus_norm (T : TorusChart r G) {w : MatGroup n K} (hw : w ∈ G)
    (h : ∀ z ∈ T.t.range, w*z*w⁻¹ ∈ T.t.range) :
    w ∈ Subgroup.normalizer T.t.range := by
  intro z
  refine ⟨h z,fun hz => ?_⟩
  have hzg : z ∈ G := by
    simpa [mul_assoc] using G.mul_mem (G.mul_mem (G.inv_mem hw) (T.inside hz)) hw
  apply T.maximal _ hzg
  intro t
  apply (MulAut.conj w).injective
  rw [map_mul,map_mul]
  exact (torus_comm T hz (h _ ⟨t,rfl⟩)).eq

omit [IsAlgClosed K] in
theorem normalizer_of_regular (T : TorusChart r G) {w : MatGroup n K} (hw : w ∈ G)
    (t : SplitPoints r K) (ht : ∀ g ∈ G, g * T.t t = T.t t * g → g ∈ T.t.range)
    (h : w*T.t t*w⁻¹ ∈ T.t.range) :
    w ∈ Subgroup.normalizer T.t.range := by
  apply (Subgroup.inv_mem_iff _).mp
  apply torus_norm T (G.inv_mem hw)
  intro z hz
  have hzg := T.inside hz
  apply ht _ (G.mul_mem (G.mul_mem (G.inv_mem hw) hzg) (G.inv_mem (G.inv_mem hw)))
  apply (MulAut.conj w).injective
  rw [map_mul _ _ (T.t t), map_mul _ (T.t t) _]
  have e : MulAut.conj w (w⁻¹*z*w⁻¹⁻¹) = z := by simp [MulAut.conj_apply,mul_assoc]
  rw [e]
  exact (torus_comm T hz h).eq

/-- A T-fixed coset of a closed subgroup which contains the torus has a
normalizer representative. The subgroup itself need not be connected. -/
theorem fixed_lift (T : TorusChart r G) (D : Subgroup (MatGroup n K))
    (hc : ZClosed D) (hd : D ≤ G) (hb : T.t.range ≤ D)
    (g : MatGroup n K) (hg : g ∈ G) (h : ∀ t, g⁻¹*T.t t*g ∈ D) :
    ∃ w ∈ G, w ∈ Subgroup.normalizer T.t.range ∧ ∃ d ∈ D, w*d = g := by
  let U := partGroup D
  let s := (MulAut.conj g⁻¹).toMonoidHom.comp T.t
  have hs : s.range ≤ D := by
    rintro _ ⟨t,rfl⟩
    simpa only [s,MonoidHom.comp_apply,MulEquiv.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass,MulAut.conj_apply,inv_inv] using h t
  obtain ⟨t,ht⟩ := ST.reg_element T
  have hx : g⁻¹*T.t t*g ∈ U := by
    have hh := split_part D s hs (show s t ∈ s.range from ⟨t,rfl⟩)
    change g⁻¹*T.t t*g⁻¹⁻¹ ∈ U at hh
    rwa [inv_inv] at hh
  have hy : T.t t ∈ U := split_part D T.t hb ⟨t,rfl⟩
  have hG : U ≤ G := fun _ hu => hd (part_subset _ hu)
  have hx' := ST.torus_semisimple T ⟨_,hG hx⟩ ⟨⟨g,hg⟩,t,Subtype.ext (by
    change g*(g⁻¹*T.t t*g)*g⁻¹ = T.t t
    group)⟩
  have hy' := ST.torus_semisimple T ⟨_,hG hy⟩ ⟨1,t,by simp⟩
  obtain ⟨d,he⟩ := ST.commute_semisimple (H := U) (irr_part D) (part_closed D hc)
    ⟨_,hx⟩ ⟨_,hy⟩ hx' hy'
  have hdd := hG d.property
  let w := d.val * g⁻¹
  have hw : w ∈ G := G.mul_mem hdd (G.inv_mem hg)
  have hw' : w*T.t t*w⁻¹ ∈ T.t.range := by
    apply ht _ (G.mul_mem (G.mul_mem hw (T.inside ⟨t,rfl⟩)) (G.inv_mem hw))
    rw [show w*T.t t*w⁻¹ = d.val * (g⁻¹*T.t t*g) * d.val⁻¹ by dsimp only [w];group]
    exact he.eq
  exact ⟨w⁻¹,G.inv_mem hw,(Subgroup.normalizer (T.t.range : Set (MatGroup n K))).inv_mem
    (normalizer_of_regular T hw t ht hw'),d.val,part_subset _ d.property,by dsimp only [w];group⟩

end
end FL
end

section
namespace FL
open ST PI PI.SS InnerForms
open ResearchSupport.Defs.Ramanujan.C3
open MvPolynomial
noncomputable section
variable {K : Type} [Field K] {n r : ℕ}
    {G B H : Subgroup (MatGroup n K)}


variable {R : Type} [CommRing R] [Algebra K R]

/- Testing a square-zero deformation by all linear coordinate
   functionals reduces equations over arbitrary rings to dual numbers. -/
def linchange (ℓ : R →ₗ[K] K) (a : K) (y : R) : Jet K 2 :=
  algebraMap K _ a + tau K 2 * algebraMap K _ (ℓ (y - algebraMap K R a))

theorem linchange_eval {ι : Type} (J : Ideal R) (hj : J^2 = ⊥)
    (ℓ : R →ₗ[K] K) (v : ι → K) (u : ι → R)
    (hd : ∀ i, u i - algebraMap K R (v i) ∈ J) (p : MvPolynomial ι K) :
    aeval (fun i => linchange ℓ (v i) (u i)) p =
        linchange ℓ (eval v p) (aeval u p) ∧
      aeval u p - algebraMap K R (eval v p) ∈ J := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [linchange]
  | add p q p₁ q₁ =>
    rw [map_add,map_add,map_add,p₁.1,q₁.1,map_add]
    have e : aeval u p + aeval u q - (algebraMap K R (eval v p) + algebraMap K R (eval v q)) =
        (aeval u p - algebraMap K R (eval v p)) + (aeval u q - algebraMap K R (eval v q)) := by abel
    refine ⟨?_,e.symm ▸ J.add_mem p₁.2 q₁.2⟩
    unfold linchange
    rw [map_add,map_add,e,map_add,map_add]
    ring
  | mul_X p i ih =>
    rw [map_mul,map_mul,map_mul,aeval_X,aeval_X,eval_X,ih.1]
    let a := eval v p
    let b := v i
    let x := aeval u p
    let y := u i
    have e : x*y - algebraMap K R (a*b) =
        a • (y - algebraMap K R b) + b • (x - algebraMap K R a) := by
      have h := ST.small_mul J hj ih.2 (hd i)
      rw [map_mul,Algebra.smul_def,Algebra.smul_def]
      change (x - algebraMap K R a) * (y - algebraMap K R b) = 0 at h
      linear_combination h
    change linchange ℓ a x * linchange ℓ b y = linchange ℓ (a*b) (x*y) ∧ _
    refine ⟨?_,?_⟩
    · unfold linchange
      rw [e,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,map_mul]
      have hz := tau_pow K 2
      linear_combination
        (algebraMap K (Jet K 2) (ℓ (x-algebraMap K R a)) *
          algebraMap K (Jet K 2) (ℓ (y-algebraMap K R b))) * hz
    · change x*y - algebraMap K R (a*b) ∈ J
      rw [e]
      exact J.add_mem (J.smul_of_tower_mem _ (hd i)) (J.smul_of_tower_mem _ ih.2)

theorem unitLin {g : GroupMatrices n R} (J : Ideal R) (hJ : J^2 = ⊥)
    (hd : ∀ i j, (g.val - 1) i j ∈ J) :
    (g⁻¹).val = 1 - (g.val - 1) := by
  apply Units.inv_eq_of_mul_eq_one_right
  have e := jmul_zero J hJ hd hd
  have ha : g.val = 1 + (g.val - 1) := by abel
  generalize g.val - 1 = v at e ha ⊢
  rw [ha,add_mul,one_mul,mul_sub,mul_one,e]
  abel

theorem deformed (X : Mat n K) :
    ∃ g : GroupMatrices n (Jet K 2), g.val = 1 + dilation (tau K 2) X ∧
      (g⁻¹).val = 1 - dilation (tau K 2) X := by
  let M := dilation (tau K 2) X
  have he : M*M = 0 := by
    have hx : ∀ i j, M i j ∈ layer (jetI K) 0 := by
      intro i j
      have h : tau K 2 ∈ layer (jetI K) 0 := by simpa using tau_mem K 0
      exact (layer (jetI K) 0).mul_mem_right _ h
    exact jmul_zero _ (layer_sq _ _) hx hx
  refine ⟨⟨1+M,1-M,?_,?_⟩,rfl,rfl⟩
  · rw [add_mul,one_mul,mul_sub,mul_one,he];abel
  · rw [sub_mul,one_mul,mul_add,mul_one,he];abel

theorem point_tangent_iff (J : Ideal R) (hJ : J^2 = ⊥)
    (g : GroupMatrices n R) (hd : ∀ i j, (g.val - 1) i j ∈ J) :
    Point H g ↔ ∀ ℓ : R →ₗ[K] K, (g.val - 1).map ℓ ∈ tangent H := by
  let base := coord (1 : MatGroup n K)
  let u := vec g
  have hi := unitLin J hJ hd
  have e (i : Slot n) : algebraMap K R (base i) = vec (1 : GroupMatrices n R) i := by
    have h := vec_map (algebraMap K R) (1 : MatGroup n K) i
    rw [map_one] at h
    exact h.symm
  have he (i : Slot n) : u i - algebraMap K R (base i) ∈ J := by
    rw [e]
    rcases i with ⟨b,i,j⟩
    cases b
    · change (g⁻¹).val i j - (1 : Mat n R) i j ∈ J
      rw [hi,Matrix.sub_apply,sub_right_comm,sub_self,zero_sub]
      exact J.neg_mem (hd i j)
    · exact hd i j
  have evs (ℓ : R →ₗ[K] K) (w : GroupMatrices n (Jet K 2))
      (hw : w.val = 1 + dilation (tau K 2) ((g.val-1).map ℓ))
      (hw' : (w⁻¹).val = 1 - dilation (tau K 2) ((g.val-1).map ℓ)) :
      vec w = fun i => linchange ℓ (base i) (u i) := by
    have e' (i : Slot n) : algebraMap K (Jet K 2) (base i) = vec (1 : GroupMatrices n (Jet K 2)) i := by
      have h := vec_map (algebraMap K (Jet K 2)) (1 : MatGroup n K) i
      rw [map_one] at h
      exact h.symm
    funext i
    dsimp only [linchange]
    rw [e,e']
    rcases i with ⟨b,i,j⟩
    cases b <;> simp only [u,vec, Bool.false_eq_true,↓reduceIte,hw,hw',hi,
      Units.val_one,inv_one,dilation,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul]
    rw [sub_right_comm,sub_self,zero_sub,map_neg,map_neg]
    ring
  constructor
  · intro hg ℓ
    obtain ⟨w,hw,hw'⟩ := deformed ((g.val-1).map ℓ)
    refine (mem_tangent_iff _ _).mpr ⟨w,?_,hw⟩
    intro p hp
    rw [evs ℓ w hw hw',(linchange_eval J hJ ℓ base u he p).1]
    have h0 : eval base p = 0 := hp 1
    have hz : aeval u p = 0 := hg p hp
    simp [h0,hz,linchange]
  · intro h p hp
    apply (Module.forall_dual_apply_eq_zero_iff K _).mp
    intro ℓ
    obtain ⟨w,hw,hw'⟩ := deformed ((g.val-1).map ℓ)
    obtain ⟨z,hz,heq⟩ := (mem_tangent_iff _ _).mp (h ℓ)
    have eq : z = w := Units.ext (heq.trans hw.symm)
    subst z
    have h0 : eval base p = 0 := hp 1
    have h1 := hz p hp
    rw [evs ℓ w hw hw',(linchange_eval J hJ ℓ base u he p).1,h0] at h1
    simp only [linchange,map_zero,sub_zero,zero_add] at h1
    by_contra hn
    have ht : tau K 2 = 0 := by
      have uni : IsUnit (algebraMap K (Jet K 2) (ℓ (aeval u p))) :=
        (isUnit_iff_ne_zero.mpr hn).map _
      exact uni.mul_left_inj.mp (by simpa using h1)
    have hh : (Polynomial.X : Polynomial K)^2 ∣ Polynomial.X := cut_zero.mp ht
    have := Polynomial.X_pow_dvd_iff.mp hh 1 (by decide)
    simp at this

end
end FL
end

section
namespace FL
open ST PI PI.SS InnerForms
open ResearchSupport.Defs.Ramanujan.C3
open MvPolynomial
noncomputable section
variable {K : Type} [Field K] {n r : ℕ}
    {G B H : Subgroup (MatGroup n K)}


variable {R : Type} [CommRing R] [Algebra K R]

theorem point_mono {g : GroupMatrices n R} (h : H ≤ G) (hg : Point H g) : Point G g := by
  intro p hp
  exact hg p fun x => hp ⟨_,h x.property⟩

theorem tangent_mono (h : H ≤ G) : tangent H ≤ tangent G := by
  intro X hX
  obtain ⟨g,hg,hx⟩ := (mem_tangent_iff H X).mp hX
  exact (mem_tangent_iff _ _).mpr ⟨g,point_mono h hg,hx⟩

theorem jet_mem [IsAlgClosed K] (h : H ≤ G) (hc : ZClosed H) (hi : ZIrreducible H)
    (ht : tangent G ≤ tangent H) (m : Ideal R) (y : GroupMatrices n R)
    (hG : Point G y) (h0 : Point H (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk m) y))
    (i : ℕ) : Point H (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (m^(i+1))) y) := by
  induction i with
  | zero =>
    have hh (M : Ideal R) (he : M = m) :
        Point H (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk M) y) := by
      subst M
      exact h0
    exact hh _ (pow_one m)
  | succ i ih =>
    let f := down K m i
    let g := Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (m^(i+2))) y
    have hp : Point G g := hG.map (Ideal.Quotient.mkₐ K _)
    have hf : Function.Surjective f :=
      Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (I:=m) (show i+1 ≤ i+2 by omega))
    obtain ⟨u,hu,he⟩ := ST.lift hi hc f hf ⟨2,layer_sq m i⟩ ih
    have hg : Matrix.GeneralLinearGroup.map f.toRingHom g =
        Matrix.GeneralLinearGroup.map f.toRingHom u := by
      rw [he]
      apply Units.ext
      apply Matrix.ext
      intro a b
      rfl
    have hd : ∀ a b, ((u⁻¹*g).val-1) a b ∈ layer m i := by
      apply (diff_ker_iff f.toRingHom _ 1).mpr
      rw [map_mul,map_inv,hg,inv_mul_cancel,map_one]
    have ht' := (point_tangent_iff _ (layer_sq m i) _ hd).mp ((point_mono h hu).inv.mul hp)
    have hd' : Point H (u⁻¹*g) := (point_tangent_iff _ (layer_sq m i) _ hd).mpr
      (fun ℓ => ht (ht' ℓ))
    have hfull := hu.mul hd'
    rwa [mul_inv_cancel_left] at hfull

/-- A closed connected subgroup with full tangent space equals its
    connected ambient matrix group. -/
theorem equal_of_tangent [IsAlgClosed K] (h : H ≤ G) (hc : ZClosed H) (hi : ZIrreducible H)
    (gi : ZIrreducible G) (ht : tangent G ≤ tangent H) :
    H = G := by
  let _ := ST.domain G gi
  let _ := ST.finiteCoord G
  let _ : IsNoetherianRing (PI.CQ.Tangent.OH G) :=
    Algebra.FiniteType.isNoetherianRing K (PI.CQ.Tangent.OH G)
  let m := mx (1 : G)
  have h1 : Point (R := (PI.CQ.Tangent.OH G) ⧸ m) H (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk m) (uni G)) := by
    rw [mx_eval]
    exact Point.const H.one_mem
  have all := jet_mem h hc hi ht m (uni G) (point_uni G) h1
  have hU : Point (R := PI.CQ.Tangent.OH G) H (uni G) := by
    intro p hp
    apply embedJets_injective K m (mx_proper (1 : G))
    funext i
    let f := Ideal.Quotient.mkₐ K (m^(i+1))
    change f (aeval (vec (uni G)) p) = f 0
    refine (MvPolynomial.comp_aeval_apply (vec (uni G)) f p).trans (Eq.trans ?_ (map_zero f).symm)
    have hv := all i p hp
    have e : vec (Matrix.GeneralLinearGroup.map f.toRingHom (uni G)) =
        fun j => f (vec (uni G) j) := funext (vec_map _ _)
    exact (congrArg (fun v => aeval v p) e.symm).trans hv
  apply le_antisymm h
  intro x hx
  have hy := hU.map (PI.CQ.Tangent.atPoint (PI.CQ.Tangent.OH G) ⟨x,hx⟩)
  have eq : Matrix.GeneralLinearGroup.map
      (PI.CQ.Tangent.atPoint (PI.CQ.Tangent.OH G) ⟨x,hx⟩).toRingHom (uni G) = x := by
    apply Units.ext
    apply Matrix.ext
    intro a b
    exact gen_eval (true,a,b) ⟨x,hx⟩
  rw [eq] at hy
  exact hy.ofField hc


end
end FL
end

section
namespace FL
open ST PI PI.SS InnerForms PI.CQ.Tangent
open ResearchSupport.Defs.Ramanujan.C3
open MvPolynomial
noncomputable section
variable {K : Type} [Field K] {n r : ℕ}
    {G B H : Subgroup (MatGroup n K)}


def commIdeal (G : Subgroup (MatGroup n K)) (x : MatGroup n K) : Ideal (OH G) :=
  Ideal.span (Set.range (fun ij : Fin n × Fin n =>
    ((err x (uni G)).val - 1) ij.1 ij.2))

theorem kills_comm (x : MatGroup n K) {R : Type} [CommRing R] [Algebra K R]
    (f : OH G →ₐ[K] R) : commIdeal G x ≤ RingHom.ker f ↔
      Commute (Matrix.GeneralLinearGroup.map f.toRingHom (uni G)) (extGL R x) := by
  rw [commIdeal,Ideal.span_le]
  have hr : Set.range (fun ij : Fin n × Fin n => ((err x (uni G)).val-1) ij.1 ij.2) ⊆
      (RingHom.ker f : Set (OH G)) ↔
        ∀ i j, ((err x (uni G)).val - 1) i j ∈ RingHom.ker f := by
    rw [Set.range_subset_iff]
    exact ⟨fun h i j => h (i,j),fun h a => h a.1 a.2⟩
  rw [hr]
  refine (diff_ker_iff f.toRingHom (err x (uni G)) 1).trans ?_
  unfold err
  rw [map_mul,map_mul,map_mul,map_inv,map_inv,map_extGL,map_one]
  constructor
  · intro h
    apply Commute.symm
    exact (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h)).trans rfl
  · intro h
    rw [← h.eq]
    group

theorem vanishes_on_comm [IsAlgClosed K] (hc : ZClosed G) (x : MatGroup n K)
    (p : Reg n K) (hp : ∀ y ∈ G, Commute y x → eval (coord y) p = 0) :
    ∃ k : ℕ, 0 < k ∧ ∀ (R : Type) [CommRing R] [Algebra K R] (g : GroupMatrices n R),
      Point G g → Commute g (extGL R x) → (aeval (vec g) p)^k = 0 := by
  let _ := finiteCoord G
  let I := commIdeal G x
  let a := aeval (gen G) p
  let q := Ideal.Quotient.mkₐ K I
  have hn : IsNilpotent (q a) := by
    refine PI.SS.nilpotent_of_vanishes (K := K) (A := (OH G) ⧸ I) (q a) ?_
    intro f
    let φ := f.comp q
    have hz : commIdeal G x ≤ RingHom.ker φ := by
      intro b hb
      change f (Ideal.Quotient.mk I b) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb,map_zero]
    let u := Matrix.GeneralLinearGroup.map φ.toRingHom (uni G)
    have hG : u ∈ G := ((point_uni G).map φ).ofField hc
    have hco : Commute u x := by
      simpa only [extGL_self] using (kills_comm x φ).mp hz
    have hev := hp u hG hco
    change φ (aeval (gen G) p) = 0
    refine (MvPolynomial.comp_aeval_apply (gen G) φ p).trans ?_
    have eq : (fun i => φ (gen G i)) = vec u := by
      funext i
      rw [gen_uni]
      exact (vec_map _ _ _).symm
    rw [eq,aeval_eq_eval]
    exact hev
  obtain ⟨k,hk⟩ := hn
  have hmem : a^(k+1) ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (a^(k+1)) = 0
    rw [map_pow,pow_succ,hk,zero_mul]
  refine ⟨k+1,Nat.succ_pos _,?_⟩
  intro R _ _ g hg hcom
  obtain ⟨φ,rfl⟩ := realize hg
  have hz : φ (a^(k+1)) = 0 := ((kills_comm x φ).mpr hcom) hmem
  have e : vec (Matrix.GeneralLinearGroup.map φ.toRingHom (uni G)) =
      fun i => φ (gen G i) := by
    funext i
    rw [vec_map,gen_uni]
    rfl
  rw [map_pow] at hz
  rw [e,← comp_aeval_apply]
  exact hz

end
end FL
end

section
namespace FL
open ST PI PI.SS InnerForms PI.CQ.Tangent
open ResearchSupport.Defs.Ramanujan.C3
open MvPolynomial
noncomputable section
variable {K : Type} [Field K] {n r : ℕ}
    {G B H : Subgroup (MatGroup n K)}


variable {A : Type} [CommRing A] [Algebra K A]

set_option maxHeartbeats 1600000 in
theorem correct_strong (m : Ideal A) (i : ℕ) (x : MatGroup n K) (hx : x ∈ H)
    (hs : (⨆ z : K, Module.End.eigenspace (Matrix.toLin' x.val) z) = ⊤)
    (c : ST.GroupMatrices n (A ⧸ m^(i+2))) (hp : Point H c)
    (hb : Matrix.GeneralLinearGroup.map (residue K m i).toRingHom
      (Matrix.GeneralLinearGroup.map (down K m i).toRingHom c) = extGL _ x)
    (hd : Commute (Matrix.GeneralLinearGroup.map (down K m i).toRingHom c) (extGL _ x)) :
    ∃ u : ST.GroupMatrices n (A ⧸ m^(i+2)), Point H u ∧ Matrix.GeneralLinearGroup.map (down K m i).toRingHom u = 1 ∧ Commute (u*c*u⁻¹) (extGL _ x) ∧
      Matrix.GeneralLinearGroup.map (residue K m (i+1)).toRingHom (u*c*u⁻¹) = extGL _ x := by
  let I := baseIdeal m i
  let J := layer m i
  have hc : ∀ a b, (c.val - (extGL (A ⧸ m^(i+2)) x).val) a b ∈ I := by
    apply (diff_ker_iff (residue K m (i+1)).toRingHom c _).mpr
    rw [map_extGL,project_comp,hb]
  have he : ∀ a b, ((err x c).val - 1) a b ∈ J := by
    apply (diff_ker_iff (down K m i).toRingHom (err x c) 1).mpr
    unfold err
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,map_extGL,map_one,← hd.eq]
    group
  have hX : Point H (extGL (A ⧸ m^(i+2)) x) := Point.const hx
  have hh : Point H (err x c) := ((hX.mul hp).mul hX.inv).mul hp.inv
  have im := err_image x I J (layer_le m i) (layer_mul m i) c hc he
  obtain ⟨u,hu,huJ,heq⟩ := correction x hx hs J (layer_sq m i) _ hh he im
  have hu0 : Matrix.GeneralLinearGroup.map (down K m i).toRingHom u = 1 := by
    rw [← map_one (Matrix.GeneralLinearGroup.map (down K m i).toRingHom)]
    exact (diff_ker_iff _ _ _).mp huJ
  refine ⟨u,hu,hu0,adjust x I J (layer_le m i) (layer_mul m i) c hc he u huJ heq,?_⟩
  rw [project_comp]
  simp only [map_mul,map_inv,hu0,one_mul,inv_one,mul_one,hb]


def toTwo (K : Type) [Field K] [Algebra K A] (m : Ideal A) (i : ℕ) :
    A ⧸ m^(i+2) →ₐ[K] A ⧸ m^2 := Ideal.Quotient.factorₐ K
      (Ideal.pow_le_pow_right (I:=m) (show 2 ≤ i+2 by omega))

theorem two_comp (m : Ideal A) (i : ℕ) :
    (toTwo K m i).toRingHom.comp (down K m (i+1)).toRingHom =
      (toTwo K m (i+1)).toRingHom := by
  apply RingHom.ext
  intro x
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

theorem lift_comm [IsAlgClosed K] (hi : ZIrreducible H) (hc : ZClosed H)
    (m : Ideal A) (x : MatGroup n K) (hx : x ∈ H)
    (hs : (⨆ z : K, Module.End.eigenspace (Matrix.toLin' x.val) z) = ⊤)
    (y : GroupMatrices n (A ⧸ m^2)) (hy : Point H y)
    (h0 : Matrix.GeneralLinearGroup.map (residue K m 1).toRingHom y = extGL _ x)
    (hxy : Commute y (extGL _ x)) (i : ℕ) :
    ∃ z : GroupMatrices n (A ⧸ m^(i+2)), Point H z ∧ Commute z (extGL _ x) ∧
      Matrix.GeneralLinearGroup.map (residue K m (i+1)).toRingHom z = extGL _ x ∧
      Matrix.GeneralLinearGroup.map (toTwo K m i).toRingHom z = y := by
  induction i with
  | zero =>
    refine ⟨y,hy,hxy,h0,Units.ext ?_⟩
    apply Matrix.ext
    intro a b
    change toTwo K m 0 (y.val a b) = y.val a b
    obtain ⟨w,hw⟩ := Ideal.Quotient.mk_surjective (y.val a b)
    rw [← hw]
    rfl
  | succ i ih =>
    obtain ⟨z,hz,hcom,hbase,htwo⟩ := ih
    let f := down K m (i+1)
    have hf : Function.Surjective f :=
      Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (I:=m) (show i+1+1 ≤ i+1+2 by omega))
    obtain ⟨c,hc',he⟩ := ST.lift hi hc f hf ⟨2,layer_sq m (i+1)⟩ hz
    have he' : Matrix.GeneralLinearGroup.map (down K m (i+1)).toRingHom c = z := he
    obtain ⟨u,hu,hu0,hfix,hred⟩ := correct_strong m (i+1) x hx hs c hc'
      (by rw [he'];exact hbase) (by rw [he'];exact hcom)
    refine ⟨_,(hu.mul hc').mul hu.inv,hfix,hred,?_⟩
    rw [← two_comp,← map_twice]
    have eq : Matrix.GeneralLinearGroup.map (down K m (i+1)).toRingHom (u*c*u⁻¹) = z := by
      rw [map_mul,map_mul,map_inv,hu0,he',one_mul,inv_one,mul_one]
    rw [eq,htwo]

theorem nil_jet_two {k : ℕ} (hk : 0 < k)
    (a : Jet K (2*k+2)) (ha : a^k = 0) : toTwo K (jetI K) (2*k) a = 0 := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  change (cut K (2*k+2) p)^k = 0 at ha
  rw [← map_pow] at ha
  have h := cut_zero.mp ha
  change cut K 2 p = 0
  apply cut_zero.mpr
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hk.ne').mp
  rw [← pow_mul]
  exact dvd_trans (pow_dvd_pow _ (show 2*k ≤ 2*k+2 by omega)) h

theorem dual_comm [IsAlgClosed K] (hi : ZIrreducible H) (hc : ZClosed H)
    (x : MatGroup n K) (hx : x ∈ H)
    (hs : (⨆ z : K, Module.End.eigenspace (Matrix.toLin' x.val) z) = ⊤)
    (y : GroupMatrices n (Jet K 2)) (hy : Point H y)
    (h0 : Matrix.GeneralLinearGroup.map (residue K (jetI K) 1).toRingHom y = extGL _ x)
    (hxy : Commute y (extGL _ x))
    (hf : ∀ a ∈ H, Commute a x → a ∈ B) : Point B y := by
  intro p hp
  obtain ⟨k,hk,hv⟩ := vanishes_on_comm hc x p (fun a ha h => hp ⟨a,hf _ ha h⟩)
  obtain ⟨z,hz,hcom,_,he⟩ := lift_comm hi hc (jetI K) x hx hs y hy h0 hxy (2*k)
  rw [← he]
  let f := toTwo K (jetI K) (2*k)
  have e : vec (Matrix.GeneralLinearGroup.map f.toRingHom z) = fun i => f (vec z i) :=
    funext (vec_map _ _)
  refine (congrArg (fun t => aeval t p) e).trans ?_
  refine (comp_aeval_apply (vec z) f p).symm.trans ?_
  exact nil_jet_two hk _ (hv _ z hz hcom)

end
end FL
end

section
namespace FL
open ST PI PI.SS InnerForms
open ResearchSupport.Defs.Ramanujan.C3
open MvPolynomial
noncomputable section
variable {K : Type} [Field K] {n r : ℕ}
    {G B H : Subgroup (MatGroup n K)}


theorem infinitesimal_comm (x : MatGroup n K) (X : Mat n K)
    (he : x.val * X * (x⁻¹).val = X) (g : GroupMatrices n (Jet K 2))
    (hg : g.val = 1 + tau K 2 • X.map (algebraMap K (Jet K 2))) :
    Commute g (extGL (Jet K 2) x) := by
  let u := extGL (Jet K 2) x
  have h : u*g*u⁻¹ = g := by
    apply Units.ext
    rw [Units.val_mul,Units.val_mul,hg,mul_add,mul_one,add_mul,Units.mul_inv]
    exact congrArg (fun v => (1 : Mat n (Jet K 2)) + v)
      ((conj_lead (tau K 2) x X).trans (by rw [he]))
  exact Commute.symm (mul_inv_eq_iff_eq_mul.mp h)

theorem infinitesimal_base (X : Mat n K) (g : GroupMatrices n (Jet K 2))
    (hg : g.val = 1 + tau K 2 • X.map (algebraMap K (Jet K 2))) :
    Matrix.GeneralLinearGroup.map (residue K (jetI K) 1).toRingHom g = 1 := by
  let f := residue K (jetI K) 1
  have hz : f (tau K 2) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (show Polynomial.X ∈ jetI K from Ideal.subset_span (Set.mem_singleton _))
  apply Units.ext
  change f.toRingHom.mapMatrix g.val = 1
  rw [hg,map_add,map_one,add_eq_left]
  apply Matrix.ext
  intro i j
  change f (tau K 2 * algebraMap K _ (X i j)) = 0
  rw [map_mul,hz,zero_mul]

theorem zero_weight_le [IsAlgClosed K] (T : TorusChart r G) (hi : ZIrreducible G)
    (hc : ZClosed G) (X : Mat n K) (hX : X ∈ tangent G) (hw : weight T 0 X) :
    X ∈ tangent T.t.range := by
  obtain ⟨t,ht⟩ := ST.reg_element T
  have hx := T.inside (show T.t t ∈ T.t.range from ⟨t,rfl⟩)
  have hs := ST.torus_semisimple T ⟨_,hx⟩ ⟨1,t,by simp⟩
  obtain ⟨g,hg,hval⟩ := (mem_tangent_iff G X).mp hX
  have he : (T.t t).val * X * ((T.t t)⁻¹).val = X := by
    simpa [ST.ev,wtEval] using hw t
  have hcom := infinitesimal_comm _ X he g hval
  let v := extGL (Jet K 2) (T.t t)
  have hy : Point G (g*v) := hg.mul (Point.const hx)
  have hb : Matrix.GeneralLinearGroup.map (residue K (jetI K) 1).toRingHom (g*v) =
      extGL _ (T.t t) := by
    dsimp only [v]
    rw [map_mul,infinitesimal_base X g hval,map_extGL,one_mul]
  have hc' : Commute (g*v) v := hcom.mul_left (Commute.refl _)
  have hmem : Point T.t.range (g*v) := dual_comm hi hc _ hx hs _ hy hb hc' (fun a ha h => ht a ha h.eq)
  have hvt : Point T.t.range v := Point.const (show T.t t ∈ T.t.range from ⟨t,rfl⟩)
  refine (mem_tangent_iff _ _).mpr ⟨g,?_,hval⟩
  simpa only [mul_inv_cancel_right] using hmem.mul hvt.inv

theorem group_of_weights [IsAlgClosed K] (T : TorusChart r G) (hi : ZIrreducible G)
    (hc : ZClosed G) (hL : H ≤ G) (hiL : ZIrreducible H) (hcL : ZClosed H)
    (ht : T.t.range ≤ H)
    (hroot : ∀ a : Weight r, a ≠ 0 → ∀ X : Mat n K, X ∈ tangent G → weight T a X →
      X ∈ tangent H) : G ≤ H := by
  apply le_of_eq
  symm
  apply equal_of_tangent hL hcL hiL hi
  have hs : stable T G := by
    intro t x hx
    have h := T.inside (show T.t t ∈ T.t.range from ⟨_,rfl⟩)
    exact G.mul_mem (G.mul_mem h hx) (G.inv_mem h)
  intro X hX
  obtain ⟨s,f,he,hf⟩ := decomp T G hs X hX
  rw [← he]
  apply Submodule.sum_mem
  intro a ha
  obtain ⟨hy,hw⟩ := hf a ha
  by_cases h : a = 0
  · subst a
    exact tangent_mono ht (zero_weight_le T hi hc _ hy hw)
  exact hroot a h _ hy hw

end
end FL
end
