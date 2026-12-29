import Conjectures.LanglandsBridges.FundamentalMatchingExponentialDetection.Representations

/- Jihao Liu, Global Langlands functoriality over function fields,
   liuxiv:2612.0205v1, Theorem 31.1.
   Invariant trilinears, simple reflections, symmetry and the binary cubic (p. 1577, equation (6)). -/

namespace MatchingB
noncomputable section
open Module Matrix
variable {E : Type} [Field E] [CharZero E]
abbrev Tri (E : Type) [Field E] := Vec E →ₗ[E] Vec E →ₗ[E] Vec E →ₗ[E] E
def Inv (C : Tri E) (X : Mat E) := ∀ x y z,
  C (op X x) y z + C x (op X y) z + C x y (op X z) = 0
def Invariant (C : Tri E) (e f h : Node → Mat E) :=
  ∀ i, Inv C (e i) ∧ Inv C (f i) ∧ Inv C (h i)
def contra (e : Node → Mat E) (i : Node) := -(e i)ᵀ
theorem contra_rel {e f h : Node → Mat E} (hr : Relations e f h) :
    Relations (contra e) (contra f) (contra h) := by
  intro i j
  obtain ⟨a,b,c,d⟩ := hr i j
  have hb := congrArg Matrix.transpose b
  have hc := congrArg Matrix.transpose c
  have hd := congrArg Matrix.transpose d
  simp only [transpose_sub,transpose_mul,transpose_smul] at hb hc hd
  simp only [contra,neg_mul,mul_neg,neg_neg,smul_neg]
  refine ⟨by simpa using congrArg Matrix.transpose a.symm,?_,?_,?_⟩
  · rw [← neg_sub,hb]
  · rw [← neg_sub,hc]
  · rw [← neg_sub,hd];split <;> simp
theorem contra_nz {e : Node → Mat E} (he : e ≠ 0) : contra e ≠ 0 := by
  intro hz;apply he
  funext i
  simpa [contra] using congrArg Matrix.transpose (congrFun hz i)
def contracted (d : Vec E →ₗ[E] Pair → E) : Tri E where
  toFun x := {
    toFun := fun y => {
      toFun := fun z => tensor x y ⬝ᵥ d z
      map_add' := by intros;simp [dotProduct_add]
      map_smul' := by intros;simp [dotProduct_smul]}
    map_add' := by intros;ext;simp [add_dotProduct]
    map_smul' := by intros;ext;simp [smul_dotProduct]}
  map_add' := by intros;ext;simp [add_dotProduct]
  map_smul' := by intros;ext;simp [smul_dotProduct]
theorem inv_contr {d : Vec E →ₗ[E] Pair → E} {X : Mat E}
    (hd : ∀ z, d (op (-Xᵀ) z) = (deriv X).toLin' (d z)) :
    Inv (contracted d) (-Xᵀ) := by
  intro x y z
  change tensor (op (-Xᵀ) x) y ⬝ᵥ d z + tensor x (op (-Xᵀ) y) ⬝ᵥ d z +
    tensor x y ⬝ᵥ d (op (-Xᵀ) z) = 0
  have ht : deriv (-Xᵀ) = -(deriv X)ᵀ := by
    ext a b
    simp only [deriv_apply,Matrix.neg_apply,Matrix.transpose_apply]
    by_cases h : a.1 = b.1 <;> by_cases k : a.2 = b.2 <;>
      simp [h,k,Ne.symm,neg_add,add_comm]
  rw [← add_dotProduct,← tensor_deriv,ht,hd,map_neg,LinearMap.neg_apply,
    neg_dotProduct,dotProduct_comm _ (d z)]
  simp only [Matrix.toLin'_apply,Matrix.dotProduct_transpose_mulVec,neg_add_cancel]
end
end MatchingB

namespace MatchingB
noncomputable section
open Module Matrix
variable {E : Type} [Field E] [CharZero E] {e f h : Node → Mat E} {C : Tri E}
theorem get_tensor [IsAlgClosed E] {P : Big E} (hr : Relations e f h) (he : e ≠ 0)
    (sp : Split e f h P) :
    ∃ d : Vec E →ₗ[E] Pair → E, Invariant (contracted d) (contra e) (contra f) (contra h) ∧
    (∀ z, P.toLin' (d z) = d z) ∧ Function.Injective d := by
  obtain ⟨g,hg⟩ := intertwine (contra_rel hr) (contra_nz he) hr he
  let d := sp.d.comp g.toLinearMap
  have hi (X : Mat E) (hx : Covariant X sp.d) (hy : Along (-Xᵀ) X g) :
      Inv (contracted d) (-Xᵀ) := by
    apply inv_contr
    intro z
    change sp.d (g (op (-Xᵀ) z)) = _
    rw [show g (op (-Xᵀ) z) = op X (g z) from hy z,hx]
    rfl
  refine ⟨d,fun i => ⟨hi _ (sp.de i) (hg i).1,hi _ (sp.df i) (hg i).2.1,
    hi _ (sp.dh i) (hg i).2.2⟩,?_,?_⟩
  · intro z
    change P.toLin' (sp.d (g z)) = sp.d (g z)
    rw [← sp.dr,sp.rd]
  · intro x y heq
    apply g.injective
    exact (sp.rd (g x)).symm.trans ((congrArg sp.r heq).trans (sp.rd (g y)))
theorem contracted_ne {d : Vec E →ₗ[E] Pair → E} (hd : Function.Injective d) :
    contracted d ≠ 0 := by
  intro hz
  have hzero (x : Vec E) : d x = 0 := by
    funext p
    obtain ⟨i,j⟩ := p
    have he := DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hz
      (Pi.single i 1)) (Pi.single j 1)) x
    change tensor (Pi.single i 1) (Pi.single j 1) ⬝ᵥ d x = 0 at he
    simpa [dotProduct,Fintype.sum_prod_type,tensor_apply,Pi.single_apply,ite_mul] using he
  exact one_ne_zero (hd ((hzero 1).trans (hzero 0).symm))
theorem tri_unique (hr : Relations e f h) (hc : Invariant C e f h)
    {a b : Vec E} (ha : a ≠ 0) (hwa : wt h short a) (hb : b ≠ 0) (hwb : wt (-h) short b)
    (hz : C a b = 0) : C = 0 := by
  have h1 : LinearMap.ker (C a) = ⊤ := by
    apply cyclic (opposite hr) _ ⟨b,hb,hwb,hz⟩
    intro i y hy
    have hh : C a y = 0 := hy
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext;intro z
    have he := (hc i).1 a y z
    rw [highest_annihilated hr ha hwa i,map_zero,LinearMap.zero_apply,LinearMap.zero_apply,
      hh,LinearMap.zero_apply,zero_add,add_zero] at he
    exact he
  have h2 : LinearMap.ker C = ⊤ := by
    apply cyclic hr
    · intro i x hx
      have hh : C x = 0 := hx
      apply LinearMap.mem_ker.mpr
      apply LinearMap.ext;intro y;apply LinearMap.ext;intro z
      have he := (hc i).2.1 x y z
      rw [hh,LinearMap.zero_apply,LinearMap.zero_apply,LinearMap.zero_apply,
        LinearMap.zero_apply,add_zero,add_zero] at he
      exact he
    · exact ⟨a,ha,hwa,LinearMap.ker_eq_top.mp h1⟩
  exact LinearMap.ker_eq_top.mp h2
theorem tri_weight (hc : Invariant C e f h)
    {x y z : Vec E} {a b c : Weight} (hx : wt h a x) (hy : wt h b y) (hz : wt h c z)
    (hne : a+b+c ≠ 0) : C x y z = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have hh := (hc i).2.2 x y z
  rw [hx i,hy i,hz i] at hh
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,← add_mul] at hh
  have he : (a i:E) + b i + c i ≠ 0 := by
    rw [← Int.cast_add,← Int.cast_add];exact_mod_cast (show a i + b i + c i ≠ 0 from hi)
  exact (mul_eq_zero.mp hh).resolve_left he
end
end MatchingB

namespace MatchingB
noncomputable section
open Module End
open scoped Classical
variable {E : Type} [Field E] [CharZero E] {e f h : Node → Mat E}
structure Frame (e f h : Node → Mat E) where
  u : Vec E
  v : Vec E
  a : Vec E
  b : Vec E
  hu : wt h (col 2) u
  hv : wt h (col 3) v
  hu0 : u ≠ 0
  hv0 : v ≠ 0
  ha : wt h 0 a
  hb : wt h 0 b
  ha2 : op (e 2) a = (2:E) • u
  ha3 : op (e 3) a = v
  hb2 : op (e 2) b = u
  hb3 : op (e 3) b = (2:E) • v
  fa : op (f 2) u = a
  fb : op (f 3) v = b
  indep : ∀ c d : E, c • a + d • b = 0 → c = 0 ∧ d = 0
theorem frame_exists (hr : Relations e f h) (hs : occurs h short) :
    Nonempty (Frame e f h) := by
  have ha : occurs h (col 2 + col 3) := by
    rw [show col 2 + col 3 = vec4 (0,-1,1,1) by funext i;fin_cases i <;> rfl]
    exact short_orbit hr hs _ (by decide)
  obtain ⟨x,hx,hxw⟩ := ha
  let u := op (f 3) x
  let v := op (f 2) x
  have hu : wt h (col 2) u := by simpa only [add_sub_cancel_right] using step_f hr hxw 3
  have hv : wt h (col 3) v := by simpa only [add_sub_cancel_left] using step_f hr hxw 2
  have hu3 : op (e 3) u = x := by
    have he := raising hr hxw 3 (outside hr hs (step_e hr hxw 3) (by decide))
    rwa [show (col 2 + col 3) 3 = 1 from rfl,Int.cast_one,one_smul] at he
  have hv2 : op (e 2) v = x := by
    have he := raising hr hxw 2 (outside hr hs (step_e hr hxw 2) (by decide))
    rwa [show (col 2 + col 3) 2 = 1 from rfl,Int.cast_one,one_smul] at he
  let a := op (f 2) u
  let b := op (f 3) v
  have ha2 : op (e 2) a = (2:E) • u := by
    have he := raising hr hu 2 (outside hr hs (step_e hr hu 2) (by decide))
    rwa [show (col 2) 2 = 2 from rfl,Int.cast_ofNat] at he
  have hb3 : op (e 3) b = (2:E) • v := by
    have he := raising hr hv 3 (outside hr hs (step_e hr hv 3) (by decide))
    rwa [show (col 3) 3 = 2 from rfl,Int.cast_ofNat] at he
  have ha3 : op (e 3) a = v := by unfold a;rw [cross hr (by decide : (3:Node) ≠ 2),hu3]
  have hb2 : op (e 2) b = u := by unfold b;rw [cross hr (by decide : (2:Node) ≠ 3),hv2]
  have hu0 : u ≠ 0 := by intro he;rw [he,map_zero] at hu3;exact hx hu3.symm
  have hv0 : v ≠ 0 := by intro he;rw [he,map_zero] at hv2;exact hx hv2.symm
  refine ⟨⟨u,v,a,b,hu,hv,hu0,hv0,by simpa only [sub_self] using step_f hr hu 2,
    by simpa only [sub_self] using step_f hr hv 3,ha2,ha3,hb2,hb3,rfl,rfl,?_⟩⟩
  intro c d he
  have p := congrArg (fun y => op (e 3) (op (e 2) y)) he
  have q := congrArg (fun y => op (e 2) (op (e 3) y)) he
  simp only [map_add,map_smul,map_zero,ha2,hb2,hu3,smul_smul,← add_smul] at p
  simp only [map_add,map_smul,map_zero,ha3,hb3,hv2,smul_smul,← add_smul] at q
  have p' := (smul_eq_zero.mp p).resolve_right hx
  have q' := (smul_eq_zero.mp q).resolve_right hx
  constructor
  · apply mul_left_cancel₀ (by norm_num : (3:E) ≠ 0)
    linear_combination 2*p' - q'
  · apply mul_left_cancel₀ (by norm_num : (3:E) ≠ 0)
    linear_combination 2*q' - p'
theorem frame_basis (hr : Relations e f h) (hs : occurs h short) (F : Frame e f h) :
    ∃ B : Basis Slot E (Vec E), B (.inl 0) = F.a ∧ B (.inl 1) = F.b ∧
       ∀ i, wt h (weight i) (B i) := by
  obtain ⟨u,v,a,b,_,_,_,_,ha,hb,_,_,_,_,_,_,hab⟩ := F
  let z : Fin 2 → Vec E := ![a,b]
  have hz : LinearIndependent E z := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    rw [Fin.sum_univ_two] at hc
    have he := hab _ _ hc
    fin_cases i
    · exact he.1
    · exact he.2
  have hzw (i : Fin 2) : wt h 0 (z i) := by fin_cases i;exact ha;exact hb
  choose x hx hxw using fun i : Root => short_orbit hr hs i.val (List.mem_toFinset.mp i.property)
  let eig := fun χ : Node → E => ⨅ j, (op (h j)).maxGenEigenspace (χ j)
  let χ := fun i : Root => fun j => (vec4 i.val j : E)
  have hi : Function.Injective χ := by
    intro i k he
    exact Subtype.ext (vec_inj (funext fun j => Int.cast_injective (congrFun he j)))
  have hd : iSupIndep eig := independent_iInf_maxGenEigenspace_of_forall_mapsTo (fun i => op (h i))
    (fun i j => mapsTo_maxGenEigenspace_of_comm (show Commute (op (h j)) (op (h i)) from
      act_comm (hr j i).1))
  have hm (i : Root) : x i ∈ eig (χ i) := by
    simp only [eig,Submodule.mem_iInf]
    intro j
    apply genEigenspace_le_maximal _ _ 1
    exact mem_eigenspace_iff.mpr (hxw i j)
  have hl : LinearIndependent E x := (hd.comp hi).linearIndependent _ hm hx
  have hzx : Disjoint (Submodule.span E (Set.range z)) (Submodule.span E (Set.range x)) := by
    apply (hd 0).mono
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      simp only [SetLike.mem_coe,eig,Submodule.mem_iInf]
      intro j
      apply genEigenspace_le_maximal _ _ 1
      exact mem_eigenspace_iff.mpr (by simpa using hzw i j)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      have hn : χ i ≠ 0 := by
        intro he;apply nz_root i
        funext j
        exact Int.cast_injective (by simpa [χ] using congrFun he j : (vec4 i.val j:E) = ((0:Weight) j:E))
      exact (show eig (χ i) ≤ ⨆ c ≠ 0, eig c from (le_iSup (fun _ : χ i ≠ 0 => eig (χ i)) hn).trans (le_iSup (fun c => ⨆ _ : c ≠ 0, eig c) (χ i))) (hm i)
  have hcard : Fintype.card Slot = finrank E (Vec E) := by rw [cardSlot];simp [Vec]
  let β := basisOfLinearIndependentOfCardEqFinrank' _ (hz.sum_type hl hzx) hcard
  refine ⟨β,by change (β : Slot → Vec E) _ = a;rw [show (β : Slot → Vec E) = Sum.elim z x from Basis.coe_mk ..];rfl,by change (β : Slot → Vec E) _ = b;rw [show (β : Slot → Vec E) = Sum.elim z x from Basis.coe_mk ..];rfl,?_⟩
  intro i
  change wt h _ ((β : Slot → Vec E) i)
  rw [show (β : Slot → Vec E) = Sum.elim z x from Basis.coe_mk ..]
  cases i with
  | inl i => exact hzw i
  | inr i => exact hxw i
end
end MatchingB

namespace MatchingB
noncomputable section
open Module End
open scoped Classical
variable {E : Type} [Field E] [CharZero E] {e f h : Node → Mat E}
variable {C : Tri E}
theorem wt_neg {x : Vec E} {w : Weight} (hx : wt (-h) w x) : wt h (-w) x := by
  intro i
  have he := hx i
  simpa [op] using congrArg Neg.neg he
theorem at_first (hr : Relations e f h) (hc : Invariant C e f h) (F : Frame e f h)
    {x y : Vec E} (hx : x ≠ 0) (wx : wt h short x) (wy : wt (-h) short y) :
    C x y F.a = 0 := by
  have hh := (hc 2).2.1 x y F.u
  have hs : occurs h short := ⟨x,hx,wx⟩
  have hx2 := outside hr hs (step_f hr wx 2) (by decide)
  have hy2 := outside hr hs (step_f hr (wt_neg wy) 2) (by decide)
  simpa [hx2,hy2,F.fa] using hh
theorem at_second (hr : Relations e f h) (hc : Invariant C e f h) (F : Frame e f h)
    {x y : Vec E} (hx : x ≠ 0) (wx : wt h short x) (hy : y ≠ 0) (wy : wt (-h) short y)
    (hz : C x y F.b = 0) : C = 0 := by
  apply tri_unique hr hc hx wx hy wy
  obtain ⟨B,ha,hb,hw⟩ := frame_basis hr ⟨x,hx,wx⟩ F
  apply B.ext
  intro i
  rw [LinearMap.zero_apply]
  cases i with
  | inl j =>
    fin_cases j
    · change C x y (B (.inl 0)) = 0;rw [ha];exact at_first hr hc F hx wx wy
    · change C x y (B (.inl 1)) = 0;rw [hb];exact hz
  | inr i =>
    exact tri_weight hc wx (wt_neg wy) (hw (.inr i)) (by
      rw [add_neg_cancel,zero_add];exact nz_root i)
def delta (C D : Tri E) (a : E) : Tri E where
  toFun x := C x - a • D x
  map_add' x y := by rw [map_add,map_add,smul_add];abel
  map_smul' c x := by
    apply LinearMap.ext;intro y;apply LinearMap.ext;intro z
    simp only [map_smul,LinearMap.sub_apply,LinearMap.smul_apply,RingHom.id_apply,smul_eq_mul];ring
theorem delta_apply (C D : Tri E) (a : E) (x y z : Vec E) :
    delta C D a x y z = C x y z - a * D x y z := rfl
theorem inv_sub {D : Tri E} {X : Mat E} (hc : Inv C X) (hd : Inv D X) (a : E) :
    Inv (delta C D a) X := by
  intro x y z
  simp only [delta_apply]
  linear_combination hc x y z - a * hd x y z
theorem multiplicity {D : Tri E} (hr : Relations e f h) (hs : occurs h short)
    (hc : Invariant C e f h) (hd : Invariant D e f h) (hne : D ≠ 0) :
    ∃ a : E, ∀ x y z, C x y z = a * D x y z := by
  obtain ⟨F⟩ := frame_exists hr hs
  have ht : occurs (-h) short := by simpa using opposite_occurs (negative hr hs)
  obtain ⟨x,hx,wx⟩ := hs
  obtain ⟨y,hy,wy⟩ := ht
  have hn : D x y F.b ≠ 0 := fun h => hne (at_second hr hd F hx wx hy wy h)
  let a := C x y F.b / D x y F.b

  have hg : Invariant (delta C D a) e f h :=
    fun i => ⟨inv_sub (hc i).1 (hd i).1 _,inv_sub (hc i).2.1 (hd i).2.1 _,
      inv_sub (hc i).2.2 (hd i).2.2 _⟩
  have h0 := at_second hr hg F hx wx hy wy (by
    rw [delta_apply,show a = C x y F.b / D x y F.b from rfl,div_mul_cancel₀ _ hn,sub_self])
  refine ⟨a,fun x y z => sub_eq_zero.mp ?_⟩
  rw [← delta_apply,h0];rfl
end
end MatchingB

namespace MatchingB
noncomputable section
open Module Matrix
open scoped Classical
variable {E : Type} [Field E] [CharZero E] {e f h : Node → Mat E}
theorem support {B : Basis Slot E (Vec E)} (hw : ∀ i, wt h (weight i) (B i))
    {x : Vec E} {w : Weight} (hx : wt h w x) (i : Slot) (hne : weight i ≠ w) :
    B.repr x i = 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  have H : (B.coord i).comp (op (h j)) = (weight i j:E) • B.coord i := by
    apply B.ext
    intro k
    rw [LinearMap.comp_apply,hw k j,map_smul,LinearMap.smul_apply]
    by_cases he : k = i
    · subst k;rfl
    · simp [Basis.coord_apply,Finsupp.single_apply,he,Ne.symm he]
  have he := DFunLike.congr_fun H x
  rw [LinearMap.comp_apply,hx j,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at he
  exact (mul_eq_mul_right_iff.mp he).resolve_left (by exact_mod_cast Ne.symm hj)
theorem single_line {B : Basis Slot E (Vec E)} (hw : ∀ i, wt h (weight i) (B i))
    (i : Root) {x : Vec E} (hx : wt h (vec4 i.val) x) :
    x = (B.repr x (.inr i)) • B (.inr i) := by
  apply B.repr.injective
  rw [map_smul,B.repr_self]
  ext j
  by_cases he : j = .inr i
  · subst j;simp
  · have hd : weight j ≠ vec4 i.val := by
      cases j with
      | inl _ => exact (nz_root i).symm
      | inr k => exact fun h => he (congrArg Sum.inr (Subtype.ext (vec_inj h)))
    simp [support hw hx _ hd,Finsupp.single_apply,he,Ne.symm he]
theorem root_line (hr : Relations e f h) (hs : occurs h short)
    {u : Weight} (hu : u ≠ 0) {x y : Vec E} (hx : wt h u x) (hy : wt h u y)
    (hn : y ≠ 0) : ∃ c : E, x = c • y := by
  have hi := in_spectrum hr hs (show occurs h u from ⟨y,hn,hy⟩)
  have hi' : unpack u ∈ shorts := by
    rcases List.mem_cons.mp hi with he|h'
    · apply False.elim;apply hu
      rw [← repack u,he];funext i;fin_cases i <;> rfl
    · exact h'
  let i : Root := ⟨unpack u,List.mem_toFinset.mpr hi'⟩
  obtain ⟨B,hB⟩ := weight_basis hr hs
  have hx' := single_line hB i (x := x) (by change wt h (vec4 (unpack u)) x; rwa [repack])
  have hy' := single_line hB i (x := y) (by change wt h (vec4 (unpack u)) y; rwa [repack])
  have hc : B.repr y (.inr i) ≠ 0 := by intro h0;rw [h0,zero_smul] at hy';contradiction
  let c := B.repr x (.inr i)/B.repr y (.inr i)
  refine ⟨c,hx'.trans ?_⟩
  rw [congrArg (c • ·) hy',smul_smul];unfold c;rw [div_mul_cancel₀ _ hc]
end
end MatchingB

namespace MatchingB
noncomputable section
open Module Matrix
variable {E : Type} [Field E] [CharZero E] {e f h : Node → Mat E} {C : Tri E}
def flip0 (e f : Node → Mat E) (i : Node) (w : Vec E) := w - op (f i) (op (e i) w)
theorem one_step (hr : Relations e f h) (hs : occurs h short) (hc : Invariant C e f h)
    {u : Weight} {x y : Vec E} (hx : wt h u x) (hy : wt h (-u) y)
    (i : Node) (hp : u i = 1) (he : unpack (u + col i) ∉ allWeights)
    (hf : unpack (-u - col i) ∉ allWeights) (w : Vec E) :
    C (op (f i) x) (op (e i) y) w = -C x y (flip0 e f i w) := by
  have hx' := raising hr hx i (outside hr hs (step_e hr hx i) he)
  rw [hp,Int.cast_one,one_smul] at hx'
  have hy' := outside hr hs (step_f hr hy i) hf
  have p := (hc i).1 (op (f i) x) y w
  have q := (hc i).2.1 x y (op (e i) w)
  rw [hx'] at p
  rw [hy',map_zero,LinearMap.zero_apply,add_zero] at q
  rw [flip0,map_sub]
  linear_combination p - q
variable {F : Frame e f h}
def central (F : Frame e f h) (a b : E) := a • F.a + b • F.b
theorem flip2 (F : Frame e f h) (a b : E) :
    flip0 e f 2 (central F a b) = central F (-a-b) b := by
  simp only [flip0,central,map_add,map_smul,F.ha2,F.hb2,F.fa]
  module
theorem flip3 (F : Frame e f h) (a b : E) :
    flip0 e f 3 (central F a b) = central F a (-b-a) := by
  simp only [flip0,central,map_add,map_smul,F.ha3,F.hb3,F.fb]
  module
theorem flip01 (hr : Relations e f h) (hs : occurs h short) (F : Frame e f h)
    (i : Node) (hi : i = 0 ∨ i = 1) (a b : E) :
    flip0 e f i (central F a b) = central F a b := by
  have hi' : unpack (0 + col i) ∉ allWeights := by rcases hi with rfl|rfl <;> decide
  have ha := outside hr hs (step_e hr F.ha i) hi'
  have hb := outside hr hs (step_e hr F.hb i) hi'
  simp [flip0,central,ha,hb]
end
end MatchingB

namespace MatchingB
noncomputable section
open Module Matrix
variable {E : Type} [Field E] [CharZero E] {e f h : Node → Mat E} {C : Tri E}
def Block (C : Tri E) (F : Frame e f h) (u : Weight) (A B : E) :=
  ∃ x y, wt h u x ∧ wt h (-u) y ∧ ∀ a b, C x y (central F a b) = a*A + b*B
theorem start_block (hr : Relations e f h) (hs : occurs h short) (hc : Invariant C e f h)
    (hn : C ≠ 0) (F : Frame e f h) : Block C F short 0 1 := by
  have ht : occurs (-h) short := by simpa using opposite_occurs (negative hr hs)
  obtain ⟨x,hx,wx⟩ := hs
  obtain ⟨y,hy,wy⟩ := ht
  have hn' : C x y F.b ≠ 0 := fun hz => hn (at_second hr hc F hx wx hy wy hz)
  let c := (C x y F.b)⁻¹
  refine ⟨x,c • y,wx,?_,?_⟩
  · intro i;rw [map_smul,wt_neg wy i,smul_comm]
  · intro a b
    simp only [central,map_add,map_smul,LinearMap.smul_apply,smul_eq_mul,
      at_first hr hc F hx wx wy,mul_zero,mul_one,zero_add]
    unfold c
    field_simp
def shift (i : Node) (A B : E) :=
  if i = 2 then (A,A-B) else if i = 3 then (B-A,B) else (-A,-B)
theorem move_block (hr : Relations e f h) (hs : occurs h short) (hc : Invariant C e f h)
    {F : Frame e f h} {u : Weight} {A B : E} (hb : Block C F u A B)
    (i : Node) (hp : u i = 1) (he : unpack (u + col i) ∉ allWeights)
    (hf : unpack (-u - col i) ∉ allWeights) :
    Block C F (u-col i) (shift i A B).1 (shift i A B).2 := by
  obtain ⟨x,y,hx,hy,hw⟩ := hb
  refine ⟨op (f i) x,op (e i) y,step_f hr hx i,?_,?_⟩
  · rw [neg_sub,sub_eq_add_neg,add_comm]
    exact step_e hr hy i
  · intro a b
    rw [one_step hr hs hc hx hy i hp he hf]
    fin_cases i
    · rw [flip01 hr hs F _ (by decide),hw];norm_num [shift,Node];ring
    · rw [flip01 hr hs F _ (by decide),hw];norm_num [shift,Node];ring
    · change -C x y (flip0 e f 2 (central F a b)) = _;rw [flip2,hw];norm_num [shift,Node];ring
    · change -C x y (flip0 e f 3 (central F a b)) = _;rw [flip3,hw];norm_num [shift,Node];ring
end
end MatchingB

namespace MatchingB
noncomputable section
open Module Matrix
variable {E : Type} [Field E] [CharZero E] {e f h : Node → Mat E} {C : Tri E}
def positives : List Four := shorts.take 12
theorem propagate (hr : Relations e f h) (hs : occurs h short) (hc : Invariant C e f h)
    (hn : C ≠ 0) (F : Frame e f h) :
    Block C F (col 2) 0 (-1) ∧ ∀ p ∈ positives,
      ∃ A B : E, Block C F (vec4 p) A B ∧ A + 3*B ≠ 0 := by
  have h0 : Block C F (vec4 (0,0,0,1)) 0 1 := start_block hr hs hc hn F
  have h1 : Block C F (vec4 (0, 0, 1, -1)) 1 1 := by
    have hh := move_block hr hs hc h0 3 (by decide) (by decide) (by decide)
    rw [show vec4 (0, 0, 0, 1) - col 3 = vec4 (0, 0, 1, -1) by funext j;fin_cases j <;> rfl] at hh
    norm_num [shift,Node] at hh ⊢
    exact hh
  have h2 : Block C F (vec4 (0, 1, -1, 0)) 1 0 := by
    have hh := move_block hr hs hc h1 2 (by decide) (by decide) (by decide)
    rw [show vec4 (0, 0, 1, -1) - col 2 = vec4 (0, 1, -1, 0) by funext j;fin_cases j <;> rfl] at hh
    norm_num [shift,Node] at hh ⊢
    exact hh
  have h3 : Block C F (vec4 (1, -1, 1, 0)) (-1) 0 := by
    have hh := move_block hr hs hc h2 1 (by decide) (by decide) (by decide)
    rw [show vec4 (0, 1, -1, 0) - col 1 = vec4 (1, -1, 1, 0) by funext j;fin_cases j <;> rfl] at hh
    norm_num [shift,Node] at hh ⊢
    exact hh
  have h4 : Block C F (vec4 (-1, 0, 1, 0)) 1 0 := by
    have hh := move_block hr hs hc h3 0 (by decide) (by decide) (by decide)
    rw [show vec4 (1, -1, 1, 0) - col 0 = vec4 (-1, 0, 1, 0) by funext j;fin_cases j <;> rfl] at hh
    norm_num [shift,Node] at hh ⊢
    exact hh
  have h5 : Block C F (vec4 (1, 0, -1, 1)) (-1) (-1) := by
    have hh := move_block hr hs hc h3 2 (by decide) (by decide) (by decide)
    rw [show vec4 (1, -1, 1, 0) - col 2 = vec4 (1, 0, -1, 1) by funext j;fin_cases j <;> rfl] at hh
    norm_num [shift,Node] at hh ⊢
    exact hh
  have h6 : Block C F (vec4 (-1, 1, -1, 1)) 1 1 := by
    have hh := move_block hr hs hc h4 2 (by decide) (by decide) (by decide)
    rw [show vec4 (-1, 0, 1, 0) - col 2 = vec4 (-1, 1, -1, 1) by funext j;fin_cases j <;> rfl] at hh
    norm_num [shift,Node] at hh ⊢
    exact hh
  have h7 : Block C F (vec4 (1, 0, 0, -1)) 0 (-1) := by
    have hh := move_block hr hs hc h5 3 (by decide) (by decide) (by decide)
    rw [show vec4 (1, 0, -1, 1) - col 3 = vec4 (1, 0, 0, -1) by funext j;fin_cases j <;> rfl] at hh
    norm_num [shift,Node] at hh ⊢
    exact hh
  have h8 : Block C F (vec4 (0, -1, 1, 1)) (-1) (-1) := by
    have hh := move_block hr hs hc h6 1 (by decide) (by decide) (by decide)
    rw [show vec4 (-1, 1, -1, 1) - col 1 = vec4 (0, -1, 1, 1) by funext j;fin_cases j <;> rfl] at hh
    norm_num [shift,Node] at hh ⊢
    exact hh
  have h9 : Block C F (vec4 (-1, 1, 0, -1)) 0 1 := by
    have hh := move_block hr hs hc h6 3 (by decide) (by decide) (by decide)
    rw [show vec4 (-1, 1, -1, 1) - col 3 = vec4 (-1, 1, 0, -1) by funext j;fin_cases j <;> rfl] at hh
    norm_num [shift,Node] at hh ⊢
    exact hh
  have h10 : Block C F (vec4 (0, 0, -1, 2)) (-1) 0 := by
    have hh := move_block hr hs hc h8 2 (by decide) (by decide) (by decide)
    rw [show vec4 (0, -1, 1, 1) - col 2 = vec4 (0, 0, -1, 2) by funext j;fin_cases j <;> rfl] at hh
    norm_num [shift,Node] at hh ⊢
    exact hh
  have h11 : Block C F (vec4 (0, -1, 2, -1)) 0 (-1) := by
    have hh := move_block hr hs hc h8 3 (by decide) (by decide) (by decide)
    rw [show vec4 (0, -1, 1, 1) - col 3 = vec4 (0, -1, 2, -1) by funext j;fin_cases j <;> rfl] at hh
    norm_num [shift,Node] at hh ⊢
    exact hh
  constructor
  · rw [show col 2 = vec4 (0,-1,2,-1) by funext j;fin_cases j <;> rfl];exact h11
  · simp only [positives,shorts,List.take_succ_cons,List.take_zero,List.forall_mem_cons]
    exact ⟨⟨_,_,h0,by norm_num⟩,
      ⟨_,_,h1,by norm_num⟩,
      ⟨_,_,h2,by norm_num⟩,
      ⟨_,_,h3,by norm_num⟩,
      ⟨_,_,h4,by norm_num⟩,
      ⟨_,_,h5,by norm_num⟩,
      ⟨_,_,h6,by norm_num⟩,
      ⟨_,_,h7,by norm_num⟩,
      ⟨_,_,h8,by norm_num⟩,
      ⟨_,_,h9,by norm_num⟩,
      ⟨_,_,h10,by norm_num⟩,
      ⟨_,_,h11,by norm_num⟩,by simp⟩
end
end MatchingB

namespace MatchingB
noncomputable section
open Module Matrix
variable {E : Type} [Field E] [CharZero E] {e f h : Node → Mat E} {C : Tri E}
theorem pair_sym (hr : Relations e f h) (hs : occurs h short) (hc : Invariant C e f h)
    (hn : C ≠ 0) : ∃ x y z, C x y z ≠ 0 ∧ C x y z = C y x z := by
  obtain ⟨F⟩ := frame_exists hr hs
  obtain ⟨x,y,hx,hy,hb⟩ := (propagate hr hs hc hn F).1
  let z := central F (-1) 2
  have hz : op (e 2) z = 0 := by
    simp only [z,central,map_smul,map_add,F.ha2,F.hb2]
    module
  have hxy : C x y z ≠ 0 := by unfold z;rw [hb];norm_num
  have hx0 : x ≠ 0 := by intro h0;apply hxy;simp [h0]
  have hy0 : y ≠ 0 := by intro h0;apply hxy;simp [h0]
  let u := op (e 2) y
  have hu : wt h 0 u := by simpa only [neg_add_cancel] using step_e hr hy 2
  have hfy := outside hr hs (step_f hr hy 2) (by decide)
  have hu' : op (f 2) u = (2:E) • y := by
    have hrow : wt (-h) (col 2) y := by
      intro i;simpa [op] using congrArg Neg.neg (hy i)
    have hh := raising (opposite hr) hrow 2 hfy
    rwa [show col 2 2 = 2 from rfl,Int.cast_ofNat] at hh
  have huu : u ≠ 0 := by
    intro he
    rw [he,map_zero] at hu'
    exact smul_ne_zero (by norm_num : (2:E) ≠ 0) hy0 hu'.symm
  have he2 : op (e 2) u ≠ 0 := by
    intro hh
    have ht := raising hr hu 2 hh
    rw [hu',map_smul,Pi.zero_apply,Int.cast_zero,zero_smul] at ht
    exact smul_ne_zero (by norm_num : (2:E) ≠ 0) huu ht
  have hw : wt h (col 2) (op (e 2) u) := by simpa using step_e hr hu 2
  have hcol : col 2 ≠ 0 := by intro he;have h2 := congrFun he 2;exact (by decide : (2:ℤ) ≠ 0) h2
  obtain ⟨c,rfl⟩ := root_line hr hs hcol hx hw he2
  have h1 := (hc 2).1 u y z
  have h2 := (hc 2).1 y u z
  rw [hz,map_zero,add_zero] at h1 h2
  refine ⟨_,_,_,hxy,?_⟩
  have he : C (op (e 2) u) y z = C y (op (e 2) u) z := by
    change C _ _ _ + C u u z = 0 at h1
    change C u u z + C _ _ _ = 0 at h2
    linear_combination h1 - h2
  simp only [map_smul,LinearMap.smul_apply,he]
theorem sym12 (hr : Relations e f h) (hs : occurs h short) (hc : Invariant C e f h)
    (hn : C ≠ 0) (x y z : Vec E) : C x y z = C y x z := by
  have hinv (X : Mat E) (hi : Inv C X) : Inv C.flip X := by
    intro x y z
    simpa only [LinearMap.flip_apply,add_comm,add_left_comm,add_assoc] using hi y x z
  have hf : Invariant C.flip e f h :=
    fun i => ⟨hinv _ (hc i).1,hinv _ (hc i).2.1,hinv _ (hc i).2.2⟩
  obtain ⟨a,ha⟩ := multiplicity hr hs hf hc hn
  obtain ⟨u,v,w,h0,he⟩ := pair_sym hr hs hc hn
  have h1 : a = 1 := mul_right_cancel₀ h0 ((ha u v w).symm.trans (he.symm.trans (one_mul _).symm))
  exact ((ha x y z).trans (by rw [h1,one_mul])).symm
def swap23 (C : Tri E) : Tri E where
  toFun x := (C x).flip
  map_add' x y := by apply LinearMap.ext;intro a;apply LinearMap.ext;intro b;simp
  map_smul' c x := by apply LinearMap.ext;intro a;apply LinearMap.ext;intro b;simp
theorem sym23 (hr : Relations e f h) (hs : occurs h short) (hc : Invariant C e f h)
    (hn : C ≠ 0) (x y z : Vec E) : C x y z = C x z y := by
  have hinv (X : Mat E) (hi : Inv C X) : Inv (swap23 C) X := by
    intro x y z
    simpa only [swap23,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.flip_apply,add_comm,add_left_comm,add_assoc] using hi x z y
  have hf : Invariant (swap23 C) e f h :=
    fun i => ⟨hinv _ (hc i).1,hinv _ (hc i).2.1,hinv _ (hc i).2.2⟩
  have h0 : swap23 C ≠ 0 := by
    intro he;apply hn
    apply LinearMap.ext;intro u;apply LinearMap.ext;intro v;apply LinearMap.ext;intro w
    exact DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun he u) w) v
  have p (u v w : Vec E) : C u v w = C w v u := sym12 hr hs hf h0 u w v
  rw [p,sym12 hr hs hc hn z y x,p y z x]
end
end MatchingB

namespace MatchingB
noncomputable section
open Module Matrix
variable {E : Type} [Field E] [CharZero E] {e f h : Node → Mat E} {C : Tri E}
theorem zero_cubic (hr : Relations e f h) (hs : occurs h short) (hc : Invariant C e f h)
    (hn : C ≠ 0) (i : Node) {u a : Vec E} (hu : wt h (col i) u) (ha : wt h 0 a)
    (hf : op (f i) u = a) (ho : unpack (0 - col i - col i) ∉ allWeights) :
    C a a a = 0 := by
  let y := op (f i) a
  have hfy := outside hr hs (step_f hr (step_f hr ha i) i) ho
  have p := (hc i).2.1 u u y
  have q := (hc i).2.1 u a a
  change op (f i) y = 0 at hfy
  rw [hfy,map_zero,hf,add_zero,sym12 hr hs hc hn a u y] at p
  rw [hf,sym23 hr hs hc hn u (op (f i) a) a] at q
  change C a a a + C u a y + C u a y = 0 at q
  linear_combination q - p
theorem hessian (hr : Relations e f h) (hs : occurs h short) (hc : Invariant C e f h)
    (hn : C ≠ 0) (F : Frame e f h) :
    C F.a F.a F.a = 0 ∧ C F.b F.b F.b = 0 ∧
    C F.a F.a F.b = C F.a F.b F.b ∧ C F.a F.a F.b ≠ 0 := by
  have ha := zero_cubic hr hs hc hn 2 F.hu F.ha F.fa (by decide)
  have hb := zero_cubic hr hs hc hn 3 F.hv F.hb F.fb (by decide)
  let y := op (f 2) F.a
  have hy : wt h (-col 2) y := by simpa using step_f hr F.ha 2
  have ey : op (e 2) y = (2:E) • F.a := by
    have he : op (e 2) * op (f 2) - op (f 2) * op (e 2) = op (h 2) := by
      simpa only [op,map_sub,Matrix.toLin'_mul,Module.End.mul_eq_comp,if_true] using
        congrArg Matrix.toLin' (hr 2 2).2.2.2
    unfold y
    rw [← Module.End.mul_apply,sub_eq_iff_eq_add.mp he,LinearMap.add_apply,F.ha 2,
      Pi.zero_apply,Int.cast_zero,zero_smul,zero_add,Module.End.mul_apply,F.ha2,map_smul,F.fa]
  have yn : y ≠ 0 := by
    have an : F.a ≠ 0 := by
      intro he
      have := F.ha3;rw [he,map_zero] at this;exact F.hv0 this.symm
    intro he;rw [he,map_zero] at ey
    exact smul_ne_zero (by norm_num : (2:E) ≠ 0) an ey.symm
  have hcol : col 2 ≠ 0 := by intro he;exact (by decide : (2:ℤ) ≠ 0) (congrFun he 2)
  have hyb : C y F.u F.b ≠ 0 := by
    obtain ⟨x,z,hx,hz,hb'⟩ := (propagate hr hs hc hn F).1
    obtain ⟨r,rfl⟩ := root_line hr hs hcol hx F.hu F.hu0
    obtain ⟨s,rfl⟩ := root_line hr hs (neg_ne_zero.mpr hcol) hz hy yn
    intro he
    have ht := hb' 0 1
    rw [sym12 hr hs hc hn (r • F.u) (s • y)] at ht
    simp [central,he] at ht
  have p := (hc 2).1 y F.a F.a
  have q := (hc 2).1 y F.a F.b
  have r := (hc 2).1 y F.b F.b
  simp only [ey,F.ha2,F.hb2,map_smul,LinearMap.smul_apply,smul_eq_mul,ha,
    sym23 hr hs hc hn y F.a F.u,sym23 hr hs hc hn y F.b F.u] at p q r
  refine ⟨ha,hb,?_,?_⟩
  · apply mul_left_cancel₀ (by norm_num : (8:E) ≠ 0)
    linear_combination 4*q - 4*r - p
  · intro he; apply hyb
    rw [he] at q
    apply mul_left_cancel₀ (by norm_num : (8:E) ≠ 0)
    linear_combination 4*q - p
end
end MatchingB

namespace MatchingB
noncomputable section
open Module Matrix Finset
open scoped Classical
variable {E : Type} [Field E] [CharZero E] {e f h : Node → Mat E} {C : Tri E}
theorem central_wt (F : Frame e f h) (a b : E) : wt h 0 (central F a b) := by
  intro i;simp [central,F.ha i,F.hb i]
theorem perfect_zero (hr : Relations e f h) (hs : occurs h short) (hc : Invariant C e f h)
    (hn : C ≠ 0) (F : Frame e f h) (c d : E)
    (hz : ∀ y, C (central F c d) y (central F 1 3) = 0) : central F c d = 0 := by
  obtain ⟨ha,hb,hab,hnz⟩ := hessian hr hs hc hn F
  have p := hz F.a
  have q := hz F.b
  simp only [central,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    sym12 hr hs hc hn F.b F.a F.a,sym12 hr hs hc hn F.b F.a F.b,
    sym23 hr hs hc hn F.a F.b F.a,sym23 hr hs hc hn F.b F.b F.a,
    ha,hb,← hab] at p q
  have h0 : (13:E) * C F.a F.a F.b ≠ 0 := mul_ne_zero (by norm_num) hnz
  have h1 : c = 0 := by
    apply mul_left_cancel₀ h0
    linear_combination 4*q - p
  have h2 : d = 0 := by
    apply mul_left_cancel₀ h0
    linear_combination 4*p - 3*q
  simp [central,h1,h2]
theorem root_pair (hr : Relations e f h) (hs : occurs h short) (hc : Invariant C e f h)
    (hn : C ≠ 0) (F : Frame e f h) (i : Root) :
    ∃ x y, wt h (vec4 i.val) x ∧ wt h (-vec4 i.val) y ∧ C x y (central F 1 3) ≠ 0 := by
  have hpos : ∀ p ∈ positives, ∃ x y, wt h (vec4 p) x ∧ wt h (-vec4 p) y ∧
      C x y (central F 1 3) ≠ 0 := by
    intro p hp
    obtain ⟨A,B,⟨x,y,hx,hy,hh⟩,hne⟩ := (propagate hr hs hc hn F).2 p hp
    exact ⟨x,y,hx,hy,by rwa [hh,one_mul]⟩
  have hall : ∀ p ∈ shorts, p ∈ positives ∨ unpack (-vec4 p) ∈ positives := by decide
  rcases hall _ (List.mem_toFinset.mp i.property) with hp|hp
  · exact hpos _ hp
  obtain ⟨x,y,hx,hy,hn'⟩ := hpos _ hp
  rw [repack] at hx hy
  rw [neg_neg] at hy
  exact ⟨y,x,hy,hx,by rwa [sym12 hr hs hc hn y x]⟩
theorem perfect (hr : Relations e f h) (hs : occurs h short) (hc : Invariant C e f h)
    (hn : C ≠ 0) : ∃ z, ∀ v, (∀ y, C v y z = 0) → v = 0 := by
  obtain ⟨F⟩ := frame_exists hr hs
  obtain ⟨B,ha,hb,hw⟩ := frame_basis hr hs F
  let z := central F 1 3
  refine ⟨z,?_⟩
  intro v hv
  have hm (i : Root) : B.repr v (.inr i) = 0 := by
    obtain ⟨x,y,hx,hy,hxy⟩ := root_pair hr hs hc hn F i
    obtain ⟨c,rfl⟩ := root_line hr hs (nz_root i) hx (hw (.inr i)) (B.ne_zero _)
    have hby : C (B (.inr i)) y z ≠ 0 := by
      simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at hxy
      exact right_ne_zero_of_mul hxy
    have he := hv y
    rw [← B.sum_repr v] at he
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul] at he
    rw [sum_eq_single (.inr i)] at he
    · exact (mul_eq_zero.mp he).resolve_right hby
    · intro j _ hj
      have hne : weight j ≠ vec4 i.val := by
        cases j with
        | inl _ => exact (nz_root i).symm
        | inr k => exact fun h => hj (congrArg Sum.inr (Subtype.ext (vec_inj h)))
      exact mul_eq_zero_of_right _ (tri_weight hc (hw j) hy (central_wt F 1 3)
        (by rwa [add_zero,← sub_eq_add_neg,Ne,sub_eq_zero]))
    · simp
  have he : v = central F (B.repr v (.inl 0)) (B.repr v (.inl 1)) := by
    exact (B.sum_repr v).symm.trans (by
      rw [Fintype.sum_sum_type,Fin.sum_univ_two,ha,hb]
      simp [hm,central])
  exact he.trans (perfect_zero hr hs hc hn F _ _ (by rw [← he];exact hv))
end
end MatchingB
