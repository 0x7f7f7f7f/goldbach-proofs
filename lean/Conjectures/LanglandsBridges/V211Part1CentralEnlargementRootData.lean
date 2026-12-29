import Mathlib

set_option maxHeartbeats 2000000 in
private lemma centralPart1 : (by
  classical
  exact
    (∀ (r m : ℕ),
      let I := Fin r
      let J := Fin m
      let dot := fun v w : (I → ℤ) => ∑ i, v i * w i
      let unit := fun i : I => (Pi.single i 1 : (I → ℤ))
      ∀ (mark : J ↪ I) (A B : (I → ℤ) →+ (I → ℤ)) (h : (I → ℤ)),
        let n := fun j : J => (h (mark j) + 1) / 2
        let z := fun j : J => 2*n j - h (mark j)
        let W := fun a : (J → ℤ) => ∑ j, a j • unit (mark j)
        let U := fun a : (J → ℤ) => W (fun j => n j * a j)
        let ok := fun x : ((I → ℤ) × (J → ℤ)) => x.1 - W x.2 ∈ Set.range A
        let row := fun x : ((I → ℤ) × (J → ℤ)) => (A (x.1 - U x.2) + W x.2, x.2)
        let cor := fun v : (I → ℤ) =>
          (B v, fun j : J => v (mark j) - n j * B v (mark j))
        let pair := fun x y : ((I → ℤ) × (J → ℤ)) => dot x.1 y.1 + ∑ j, x.2 j * y.2 j
        let kappa : ((I → ℤ) × (J → ℤ)) := ((fun _ => 1), 0)
        Function.Injective A → Function.Injective B →
        (∀ v w, dot (A v) w = dot v (B w)) →
        (∀ v, ∃ w a, v = A w + W a) →
        B h = (fun _ => 2) →
        (∀ x y, row (x+y) = row x + row y) ∧
        Function.Injective row ∧ (∀ x, (x ∈ Set.range row ↔ ok x)) ∧
        (∀ v, ∃ x, (row x).1 = v) ∧
        (∀ x v, pair x (cor v) = dot (row x).1 v) ∧
        (∀ v, (∃ w, dot w v = 1) → ∃ x, pair x (cor v) = 1) ∧
        (∀ x : ((I → ℤ) × (J → ℤ)), ((∀ i, pair (unit i,0) x = 1) ∧ x.2 = 0 ↔ x = kappa)) ∧
        (2:ℕ) • kappa = cor h + (0,z) ∧
        (∀ j, (z j = 0 ↔ Even (h (mark j))) ∧ (z j = 0 ∨ z j = 1)) ∧
        (z = 0 ↔ ∀ i, Even (h i)) ∧ (z = 0 ↔ ∃ v, cor v = kappa) ∧
        (∀ (u : Equiv.Perm I) (v : Equiv.Perm J),
          (∀ j, mark (v j) = u (mark j)) →
          (∀ x : (I → ℤ), A (x ∘ u) = A x ∘ u) →
          (∀ x : (I → ℤ), B (x ∘ u) = B x ∘ u) →
          (let act := fun x : ((I → ℤ) × (J → ℤ)) => (x.1 ∘ u, x.2 ∘ v)
           act kappa = kappa ∧ ∀ x, row (act x) = act (row x))) ∧
        ∃ (i : (I → ℤ) →ₗ[ℤ] ((I → ℤ) × (J → ℤ))) (p : ((I → ℤ) × (J → ℤ)) →ₗ[ℤ] (I → ℤ)),
          (∀ v, i v = cor v) ∧ p.comp i = LinearMap.id ∧
          Module.Free ℤ (((I → ℤ) × (J → ℤ)) ⧸ LinearMap.range i) ∧
          Module.finrank ℤ (((I → ℤ) × (J → ℤ)) ⧸ LinearMap.range i) = m)) := by
  intro r m I J dot unit mark A B h n z W U ok row cor pair kappa hA hB hadj hcov hh
  have hunit (i : I) (v : (I → ℤ)) : dot (unit i) v = v i := by
    simp [dot,unit,Pi.single_apply,ite_mul]
  have hW (x y : (J → ℤ)) : W (x+y) = W x + W y := by
    simp only [W,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  have hU (x y : (J → ℤ)) : U (x+y) = U x + U y := by
    unfold U
    rw [← hW]
    congr 1
    ext j
    simp [mul_add]
  have hdot (x y v : (I → ℤ)) : dot (x+y) v = dot x v + dot y v := by
    simp [dot,add_mul,Finset.sum_add_distrib]
  have hsub (x y v : (I → ℤ)) : dot (x-y) v = dot x v - dot y v := by
    simp [dot,sub_mul,Finset.sum_sub_distrib]
  have hmark (a : (J → ℤ)) (v : (I → ℤ)) : dot (W a) v = ∑ j, a j * v (mark j) := by
    simp only [dot, W, Finset.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [unit, Pi.single_apply, ite_mul]
  have hcor (x y : (I → ℤ)) : cor (x+y) = cor x + cor y := by
    apply Prod.ext
    · exact map_add _ _ _
    · funext j
      simp [cor, mul_add]
      ring
  have hpadd (w x y : ((I → ℤ) × (J → ℤ))) : pair w (x+y) = pair w x + pair w y := by
    simp [pair,dot,mul_add,Finset.sum_add_distrib]
    ring
  have hs (v : (I → ℤ)) : ∃ x, (row x).1 = v := by
    obtain ⟨w,a,e⟩ := hcov v
    exact ⟨(w+U a,a),by simp only [row,add_sub_cancel_right,e]⟩
  have hp (x : ((I → ℤ) × (J → ℤ))) (v : (I → ℤ)) : pair x (cor v) = dot (row x).1 v := by
    have hsum : (∑ j, x.2 j * (v (mark j) - n j * B v (mark j))) =
        (∑ j, x.2 j * v (mark j)) - (∑ j, n j * x.2 j * B v (mark j)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    dsimp only [pair,cor,row,U]
    rw [hdot,hadj,hsub,hmark,hmark,hsum]
    ring
  have hk : (2:ℕ) • kappa = cor h + (0,z) := by
    rw [two_smul]
    apply Prod.ext
    · funext i
      simp [kappa, cor, hh]
    · funext j
      simp [kappa,cor,hh,z]
      ring
  have hz (j : J) : (z j = 0 ↔ Even (h (mark j))) ∧ (z j = 0 ∨ z j = 1) := by
    rw [Int.even_iff]
    dsimp only [z,n]
    omega
  have hcz (e : z = 0) : kappa+kappa = cor h := by
    rw [two_smul,e,show ((0:(I → ℤ)),(0:(J → ℤ)))=(0:((I → ℤ) × (J → ℤ))) from rfl,add_zero] at hk
    exact hk
  have heven : z = 0 ↔ ∀ i, Even (h i) := by
    constructor
    · intro e i
      obtain ⟨x,hx⟩ := hs (unit i)
      refine ⟨pair x kappa,?_⟩
      rw [← hpadd, hcz e,hp,hx,hunit]
    · intro e
      funext j
      exact (hz j).1.mpr (e _)
  refine ⟨?_,?_,?_,hs,hp,?_,?_,hk,hz,heven,?_,?_,?_⟩
  · intro x y
    apply Prod.ext
    · dsimp only [row, Prod.fst_add, Prod.snd_add]
      rw [hW, hU, show x.1 + y.1 - (U x.2 + U y.2) = (x.1 - U x.2) + (y.1 - U y.2) by abel,
        map_add]
      abel
    · rfl
  · rintro ⟨v,a⟩ ⟨w,b⟩ he
    have hab : a = b := congrArg Prod.snd he
    subst b
    have ht : A (v - U a) + W a = A (w - U a) + W a := congrArg Prod.fst he
    have : v = w := sub_left_inj.mp (hA (add_right_cancel ht))
    rw [this]
  · rintro ⟨v,a⟩
    constructor
    · rintro ⟨⟨w,t⟩,he⟩
      have ht : t = a := congrArg Prod.snd he
      subst t
      have hv : A (w - U a) + W a = v := congrArg Prod.fst he
      exact ⟨w - U a,by dsimp; rw [← hv,add_sub_cancel_right]⟩
    · rintro ⟨w,hw⟩
      change A w = v - W a at hw
      exact ⟨(w+U a,a),by simp only [row,add_sub_cancel_right,hw,sub_add_cancel]⟩
  · rintro v ⟨w,hw⟩
    obtain ⟨x,hx⟩ := hs w
    exact ⟨x,by rw [hp,hx,hw]⟩
  · intro x
    have hu (i : I) : pair (unit i,0) x = x.1 i := by simp [pair,hunit]
    constructor
    · rintro ⟨h1,h2⟩
      exact Prod.ext (funext fun i => (hu i).symm.trans (h1 i)) h2
    · rintro rfl
      exact ⟨fun i => hu i,rfl⟩
  · constructor
    · intro e
      choose v hv using (show ∀ i, ∃ t : ℤ, h i = t + t from heven.mp e)
      have he : v + v = h := funext fun i => (hv i).symm
      have eq : cor v + cor v = kappa + kappa := by rw [← hcor,he,hcz e]
      refine ⟨v,Prod.ext ?_ ?_⟩
      · funext i
        have ht := congrFun (congrArg Prod.fst eq) i
        simp only [Prod.fst_add,Pi.add_apply] at ht
        omega
      · funext i
        have ht := congrFun (congrArg Prod.snd eq) i
        simp only [Prod.snd_add,Pi.add_apply] at ht
        omega
    · rintro ⟨v,hv⟩
      have he : B v = (fun _ => 1) := congrArg Prod.fst hv
      have h2 : h = v+v := by
        apply hB
        rw [hh,map_add,he]
        funext i
        rfl
      exact heven.mpr (fun i => ⟨v i,congrFun h2 i⟩)
  · intro u v hm hua hub act
    have hhu : h ∘ u = h := hB (by rw [hub,hh];rfl)
    have hn (i : J) : n (v i) = n i := by
      have he : h (u (mark i)) = h (mark i) := congrFun hhu _
      dsimp only [n]
      rw [hm,he]
    have hw (a : (J → ℤ)) : W (a ∘ v) = W a ∘ u := by
      funext i
      change (∑ j, (a ∘ v) j • unit (mark j)) i = (∑ j, a j • unit (mark j)) (u i)
      rw [← Equiv.sum_comp v (fun j => a j • unit (mark j))]
      simp [Finset.sum_apply,unit,Pi.single_apply,hm]
    have huu (a : (J → ℤ)) : U (a ∘ v) = U a ∘ u := by
      unfold U
      rw [← hw]
      congr 1
      funext j
      simp only [Function.comp_apply,hn]
    refine ⟨rfl,fun x => Prod.ext ?_ rfl⟩
    dsimp only [act,row]
    rw [hw,huu,show x.1 ∘ u - U x.2 ∘ u = (x.1 - U x.2) ∘ u from rfl,hua]
    rfl
  · choose t ht using fun i => hs (unit i)
    let il : (I → ℤ) →+ ((I → ℤ) × (J → ℤ)) := {toFun := cor, map_zero' := by simp [cor]; rfl, map_add' := hcor}
    let pl : ((I → ℤ) × (J → ℤ)) →+ (I → ℤ) :=
      { toFun := fun x i => pair (t i) x
        map_zero' := by ext; simp [pair,dot]
        map_add' := fun x y => funext fun i => hpadd (t i) x y }
    let i := il.toIntLinearMap
    let p := pl.toIntLinearMap
    have hr (x : (I → ℤ)) : p (i x) = x := by
      funext j
      change pair (t j) (cor x) = x j
      rw [hp,ht,hunit]
    refine ⟨i,p,fun _ => rfl,LinearMap.ext hr,?_,?_⟩
    · let q := i.rangeRestrict.comp p
      have hq : ∀ x : LinearMap.range i, q x = x := by
        intro x
        apply Subtype.ext
        change i (p x.val) = x.val
        obtain ⟨v,hv⟩ := x.property
        rw [← hv,hr]
      exact Module.Free.of_equiv
        ((LinearMap.range i).quotientEquivOfIsCompl _ (LinearMap.isCompl_of_proj hq)).symm
    · have hinj : Function.Injective i := Function.LeftInverse.injective (g := p) hr
      have he := (LinearMap.range i).finrank_quotient_add_finrank
      rw [LinearMap.finrank_range_of_inj hinj] at he
      simpa [I,J,Module.finrank_prod,Module.finrank_pi,add_comm] using he

set_option maxHeartbeats 2000000 in
private lemma centralPart2 : (by
  classical
  exact
    (∀ (G T J : Type) [Group G] [CommGroup T] [Group J]
      (a : G →* J) (b : T →* J)
      (i : ↥(Subgroup.center G) →* T),
      Function.Injective i →
      (∀ g t, a g * b t = b t * a g) →
      (∀ j, ∃ g t, j = a g * b t) →
      (∀ g t, (a g * b t = 1 ↔
        ∃ z : ↥(Subgroup.center G), g = z.val ∧ t = (i z)⁻¹)) →
      Function.Injective a ∧ Function.Injective b ∧
      b.range = Subgroup.center J ∧
      (∀ z : ↥(Subgroup.center G), a z.val = b (i z)) ∧
      (∀ x y : J, x*y*x⁻¹*y⁻¹ ∈ a.range))) := by
  intro G T J _ _ _ a b i hi hcomm hgen hk
  have ha : Function.Injective a := by
    apply (injective_iff_map_eq_one a).mpr
    intro g hg
    obtain ⟨z,rfl,hz⟩ := (hk g 1).mp (by simp [hg])
    have he : z = 1 := hi (by simpa using hz.symm)
    rw [he]
    rfl
  have hb : Function.Injective b := by
    apply (injective_iff_map_eq_one b).mpr
    intro t ht
    obtain ⟨z,hz,rfl⟩ := (hk 1 t).mp (by simp [ht])
    have he : z = 1 := Subtype.ext hz.symm
    simp [he]
  have hz (z : ↥(Subgroup.center G)) : a z.val = b (i z) := by
    have h := (hk z.val (i z)⁻¹).mpr ⟨z,rfl,rfl⟩
    rw [map_inv] at h
    exact mul_inv_eq_one.mp h
  have hbc (t : T) : b t ∈ Subgroup.center J := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨g,u,rfl⟩ := hgen y
    rw [mul_assoc, ← map_mul, mul_comm u, map_mul, ← mul_assoc, hcomm g t, mul_assoc]
  refine ⟨ha,hb,le_antisymm ?_ ?_,hz,?_⟩
  · rintro _ ⟨t,rfl⟩
    exact hbc _
  · intro y hy
    obtain ⟨g,t,rfl⟩ := hgen y
    have hga : a g ∈ Subgroup.center J := by
      simpa using (Subgroup.center J).mul_mem hy ((Subgroup.center J).inv_mem (hbc t))
    have hg : g ∈ Subgroup.center G := by
      apply Subgroup.mem_center_iff.mpr
      intro x
      apply ha
      rw [map_mul,map_mul, Subgroup.mem_center_iff.mp hga]
    refine ⟨i ⟨g,hg⟩ * t, ?_⟩
    rw [map_mul, ← hz]
  · intro x y
    obtain ⟨g,t,rfl⟩ := hgen x
    obtain ⟨h,u,rfl⟩ := hgen y
    refine ⟨g*h*g⁻¹*h⁻¹, ?_⟩
    simp only [map_mul, map_inv, mul_inv_rev]
    have hmove : a g * b t * (a h * b u) = a g * (a h * b u) * b t := by
      rw [mul_assoc, mul_assoc, ← Subgroup.mem_center_iff.mp (hbc t)]
    rw [hmove, ← mul_assoc _ (b t)⁻¹, mul_inv_cancel_right, ← mul_assoc (a g) (a h) (b u),
      mul_assoc (a g * a h) (b u), ← Subgroup.mem_center_iff.mp (hbc u) ((a g)⁻¹)]
    group

set_option maxHeartbeats 2000000 in
private lemma centralPart3 : (by
  classical
  exact
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
      (h : Fin n → ℤ) (j : Finset (Fin n)),
      let diag := fun r : Fin n → ℤ => ∀ i, A.mulVec r i = 2
      let cover := ∀ v : Fin n → ℤ, ∃ w : Fin n → ℤ,
        ∀ i, i ∉ j → v i = A.transpose.mulVec w i
      A.det ≠ 0 → diag h →
      (∀ x, diag x → x = h) ∧
      ((A.det = 1 ∨ A.det = -1) → cover ∧ ∀ i, Even (h i)))) := by
  intro n A h j diag cover hd hh
  have hu : Function.Injective A.mulVec := Matrix.mulVec_injective_of_det_ne_zero hd
  refine ⟨fun x hx => hu (funext fun i => (hx i).trans (hh i).symm), ?_⟩
  intro he
  have hd' : IsUnit A.det := by rcases he with e|e <;> simp [e]
  constructor
  · intro v
    obtain ⟨w, hw⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det A.transpose).mpr (by simpa using hd')) v
    exact ⟨w,fun i _ => (congrFun hw i).symm⟩
  · obtain ⟨w,hw⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det A).mpr hd') (fun _ => 1)
    have ht : h = w+w := by
      apply hu
      rw [Matrix.mulVec_add,hw]
      funext i
      exact hh i
    intro i
    exact ⟨w i,congrFun ht i⟩

set_option maxHeartbeats 2000000 in
private lemma centralPart4 : (by
  classical
  exact
    ((!![2,-1;-3,2] : Matrix (Fin 2) (Fin 2) ℤ).det = 1) ∧
    ((!![2,-1,0,0;-1,2,-2,0;0,-1,2,-1;0,0,-1,2] : Matrix (Fin 4) (Fin 4) ℤ).det = 1) ∧
    ((!![2,-1,-1,0,-1,0,0,0;-1,2,0,0,0,0,0,0;-1,0,2,-1,0,0,0,0;0,0,-1,2,0,0,0,0;
         -1,0,0,0,2,-1,0,0;0,0,0,0,-1,2,-1,0;0,0,0,0,0,-1,2,-1;0,0,0,0,0,0,-1,2] :
         Matrix (Fin 8) (Fin 8) ℤ).det = 1) ∧
    (∀ v : Fin 4 → ℤ, ∃ w : Fin 4 → ℤ, 2*w 0-w 1-w 2-w 3 = v 0) ∧
    (∀ v : Fin 6 → ℤ, ∃ w : Fin 6 → ℤ, 2*w 0-w 1-w 2-w 4 = v 0 ∧
      2*w 1-w 0 = v 1 ∧ 2*w 2-w 0-w 3 = v 2 ∧ 2*w 4-w 0-w 5 = v 4) ∧
    (∀ v : Fin 7 → ℤ, ∃ w : Fin 7 → ℤ, 2*w 0-w 1-w 2-w 4 = v 0 ∧
      2*w 1-w 0 = v 1 ∧ 2*w 2-w 0-w 3 = v 2 ∧ 2*w 3-w 2 = v 3 ∧
      2*w 4-w 0-w 5 = v 4 ∧ 2*w 5-w 4-w 6 = v 5) ∧
    (∀ u : Fin 4 → ℤ,
     (!![2,-1,-1,-1;-1,2,0,0;-1,0,2,0;-1,0,0,2] : Matrix (Fin 4) (Fin 4) ℤ).mulVec u =
       (fun _ => 2) → u = ![10,6,6,6] ∧ (∀ i : Fin 4, i ≠ 0 → (u i + 1) / 2 = 3)) ∧
    (∀ u : Fin 6 → ℤ,
      (!![2,-1,-1,0,-1,0;-1,2,0,0,0,0;-1,0,2,-1,0,0;0,0,-1,2,0,0;
         -1,0,0,0,2,-1;0,0,0,0,-1,2] : Matrix (Fin 6) (Fin 6) ℤ).mulVec u =
        (fun _ => 2) → u = ![42,22,30,16,30,16] ∧
        (u 3+1)/2 = 8 ∧ (u 5+1)/2 = 8) ∧
    ∀ u : Fin 7 → ℤ,
      (!![2,-1,-1,0,-1,0,0;-1,2,0,0,0,0,0;-1,0,2,-1,0,0,0;0,0,-1,2,0,0,0;
         -1,0,0,0,2,-1,0;0,0,0,0,-1,2,-1;0,0,0,0,0,-1,2] :
         Matrix (Fin 7) (Fin 7) ℤ).mulVec u = (fun _ => 2) →
       u = ![96,49,66,34,75,52,27] ∧
       (u 6+1)/2 = 14 ∧ 2*((u 6+1)/2)-u 6 = 1) := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · let σ : Equiv.Perm (Fin 8) := Equiv.swap 0 3
    have he : (CartanMatrix.E 8).det = 1 := by rw [CartanMatrix.E_det (by decide)]; norm_num
    have hm : (!![2,-1,-1,0,-1,0,0,0;-1,2,0,0,0,0,0,0;-1,0,2,-1,0,0,0,0;0,0,-1,2,0,0,0,0;
         -1,0,0,0,2,-1,0,0;0,0,0,0,-1,2,-1,0;0,0,0,0,0,-1,2,-1;0,0,0,0,0,0,-1,2] :
         Matrix (Fin 8) (Fin 8) ℤ) =
        (CartanMatrix.E 8).submatrix σ σ := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    exact (congrArg Matrix.det hm).trans ((Matrix.det_submatrix_equiv_self σ _).trans he)
  · intro v
    exact ⟨![0,-v 0,0,0], by simp⟩
  · intro v
    refine ⟨![v 1,v 1,0,-v 1 - v 2,v 1 - v 0,2*(v 1 - v 0)-v 1-v 4], ?_⟩
    norm_num
    omega
  · intro v
    let a := 3*v 1+2*v 2+4*v 3
    let b := 2*v 1+v 2+2*v 3
    let c := 2*v 1+2*v 2+3*v 3
    let d := v 1+v 2+2*v 3
    let e := 2*a-b-c-v 0
    let f := 2*e-a-v 4
    refine ⟨![a,b,c,d,e,f,2*f-e-v 5],?_⟩
    norm_num [a,b,c,d,e,f]
    omega
  · intro u hu
    have h0 := congrFun hu 0
    have h1 := congrFun hu 1
    have h2 := congrFun hu 2
    have h3 := congrFun hu 3
    norm_num [Matrix.mulVec,dotProduct,Fin.sum_univ_succ] at h0 h1 h2 h3
    constructor
    · funext i
      fin_cases i <;> norm_num <;> omega
    · intro i hi; fin_cases i <;> norm_num at * <;> omega
  · intro u hu
    have h0 := congrFun hu 0
    have h1 := congrFun hu 1
    have h2 := congrFun hu 2
    have h3 := congrFun hu 3
    have h4 := congrFun hu 4
    have h5 := congrFun hu 5
    norm_num [Matrix.mulVec,dotProduct,Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5
    constructor
    · funext i
      fin_cases i <;> norm_num <;> omega
    · omega
  · intro u hu
    have h0 := congrFun hu 0
    have h1 := congrFun hu 1
    have h2 := congrFun hu 2
    have h3 := congrFun hu 3
    have h4 := congrFun hu 4
    have h5 := congrFun hu 5
    have h6 := congrFun hu 6
    norm_num [Matrix.mulVec,dotProduct,Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5 h6
    constructor
    · funext i
      fin_cases i <;> norm_num <;> omega
    · omega

theorem Conjectures.LanglandsBridges.V211Part1CentralEnlargementRootData : (by
  classical
  exact
    (∀ (r m : ℕ),
      let I := Fin r
      let J := Fin m
      let V := I → ℤ
      let Z := J → ℤ
      let X := V × Z
      let dot := fun v w : V => ∑ i, v i * w i
      let unit := fun i : I => (Pi.single i 1 : V)
      ∀ (mark : J ↪ I) (A B : V →+ V) (h : V),
        let n := fun j : J => (h (mark j) + 1) / 2
        let z := fun j : J => 2*n j - h (mark j)
        let W := fun a : Z => ∑ j, a j • unit (mark j)
        let U := fun a : Z => W (fun j => n j * a j)
        let ok := fun x : X => x.1 - W x.2 ∈ Set.range A
        let row := fun x : X => (A (x.1 - U x.2) + W x.2, x.2)
        let cor := fun v : V =>
          (B v, fun j : J => v (mark j) - n j * B v (mark j))
        let pair := fun x y : X => dot x.1 y.1 + ∑ j, x.2 j * y.2 j
        let kappa : X := ((fun _ => 1), 0)
        Function.Injective A → Function.Injective B →
        (∀ v w, dot (A v) w = dot v (B w)) →
        (∀ v, ∃ w a, v = A w + W a) →
        B h = (fun _ => 2) →
        (∀ x y, row (x+y) = row x + row y) ∧
        Function.Injective row ∧ (∀ x, (x ∈ Set.range row ↔ ok x)) ∧
        (∀ v, ∃ x, (row x).1 = v) ∧
        (∀ x v, pair x (cor v) = dot (row x).1 v) ∧
        (∀ v, (∃ w, dot w v = 1) → ∃ x, pair x (cor v) = 1) ∧
        (∀ x : X, ((∀ i, pair (unit i,0) x = 1) ∧ x.2 = 0 ↔ x = kappa)) ∧
        (2:ℕ) • kappa = cor h + (0,z) ∧
        (∀ j, (z j = 0 ↔ Even (h (mark j))) ∧ (z j = 0 ∨ z j = 1)) ∧
        (z = 0 ↔ ∀ i, Even (h i)) ∧ (z = 0 ↔ ∃ v, cor v = kappa) ∧
        (∀ (u : Equiv.Perm I) (v : Equiv.Perm J),
          (∀ j, mark (v j) = u (mark j)) →
          (∀ x : V, A (x ∘ u) = A x ∘ u) →
          (∀ x : V, B (x ∘ u) = B x ∘ u) →
          (let act := fun x : X => (x.1 ∘ u, x.2 ∘ v)
           act kappa = kappa ∧ ∀ x, row (act x) = act (row x))) ∧
        ∃ (i : V →ₗ[ℤ] X) (p : X →ₗ[ℤ] V),
          (∀ v, i v = cor v) ∧ p.comp i = LinearMap.id ∧
          Module.Free ℤ (X ⧸ LinearMap.range i) ∧
          Module.finrank ℤ (X ⧸ LinearMap.range i) = m) ∧
    (∀ (G T J : Type) [Group G] [CommGroup T] [Group J]
      (a : G →* J) (b : T →* J)
      (i : ↥(Subgroup.center G) →* T),
      Function.Injective i →
      (∀ g t, a g * b t = b t * a g) →
      (∀ j, ∃ g t, j = a g * b t) →
      (∀ g t, (a g * b t = 1 ↔
        ∃ z : ↥(Subgroup.center G), g = z.val ∧ t = (i z)⁻¹)) →
      Function.Injective a ∧ Function.Injective b ∧
      b.range = Subgroup.center J ∧
      (∀ z : ↥(Subgroup.center G), a z.val = b (i z)) ∧
      (∀ x y : J, x*y*x⁻¹*y⁻¹ ∈ a.range)) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
      (h : Fin n → ℤ) (j : Finset (Fin n)),
      let diag := fun r : Fin n → ℤ => ∀ i, A.mulVec r i = 2
      let cover := ∀ v : Fin n → ℤ, ∃ w : Fin n → ℤ,
        ∀ i, i ∉ j → v i = A.transpose.mulVec w i
      A.det ≠ 0 → diag h →
      (∀ x, diag x → x = h) ∧
      ((A.det = 1 ∨ A.det = -1) → cover ∧ ∀ i, Even (h i))) ∧
    ((!![2,-1;-3,2] : Matrix (Fin 2) (Fin 2) ℤ).det = 1) ∧
    ((!![2,-1,0,0;-1,2,-2,0;0,-1,2,-1;0,0,-1,2] : Matrix (Fin 4) (Fin 4) ℤ).det = 1) ∧
    ((!![2,-1,-1,0,-1,0,0,0;-1,2,0,0,0,0,0,0;-1,0,2,-1,0,0,0,0;0,0,-1,2,0,0,0,0;
         -1,0,0,0,2,-1,0,0;0,0,0,0,-1,2,-1,0;0,0,0,0,0,-1,2,-1;0,0,0,0,0,0,-1,2] :
         Matrix (Fin 8) (Fin 8) ℤ).det = 1) ∧
    (∀ v : Fin 4 → ℤ, ∃ w : Fin 4 → ℤ, 2*w 0-w 1-w 2-w 3 = v 0) ∧
    (∀ v : Fin 6 → ℤ, ∃ w : Fin 6 → ℤ, 2*w 0-w 1-w 2-w 4 = v 0 ∧
      2*w 1-w 0 = v 1 ∧ 2*w 2-w 0-w 3 = v 2 ∧ 2*w 4-w 0-w 5 = v 4) ∧
    (∀ v : Fin 7 → ℤ, ∃ w : Fin 7 → ℤ, 2*w 0-w 1-w 2-w 4 = v 0 ∧
      2*w 1-w 0 = v 1 ∧ 2*w 2-w 0-w 3 = v 2 ∧ 2*w 3-w 2 = v 3 ∧
      2*w 4-w 0-w 5 = v 4 ∧ 2*w 5-w 4-w 6 = v 5) ∧
    (∀ u : Fin 4 → ℤ,
     (!![2,-1,-1,-1;-1,2,0,0;-1,0,2,0;-1,0,0,2] : Matrix (Fin 4) (Fin 4) ℤ).mulVec u =
       (fun _ => 2) → u = ![10,6,6,6] ∧ (∀ i : Fin 4, i ≠ 0 → (u i + 1) / 2 = 3)) ∧
    (∀ u : Fin 6 → ℤ,
      (!![2,-1,-1,0,-1,0;-1,2,0,0,0,0;-1,0,2,-1,0,0;0,0,-1,2,0,0;
         -1,0,0,0,2,-1;0,0,0,0,-1,2] : Matrix (Fin 6) (Fin 6) ℤ).mulVec u =
        (fun _ => 2) → u = ![42,22,30,16,30,16] ∧
        (u 3+1)/2 = 8 ∧ (u 5+1)/2 = 8) ∧
    ∀ u : Fin 7 → ℤ,
      (!![2,-1,-1,0,-1,0,0;-1,2,0,0,0,0,0;-1,0,2,-1,0,0,0;0,0,-1,2,0,0,0;
         -1,0,0,0,2,-1,0;0,0,0,0,-1,2,-1;0,0,0,0,0,-1,2] :
         Matrix (Fin 7) (Fin 7) ℤ).mulVec u = (fun _ => 2) →
       u = ![96,49,66,34,75,52,27] ∧
       (u 6+1)/2 = 14 ∧ 2*((u 6+1)/2)-u 6 = 1) := by
  exact ⟨centralPart1, centralPart2, centralPart3, centralPart4⟩
