import Mathlib

/- Jihao Liu, Global Langlands functoriality over function fields,
   liuxiv:2612.0205v1, Theorem 27.9(1), pp. 1370–1376.
   Cubic polarization, trace annihilator, tensor products and supported splitting. -/
namespace PolarB
noncomputable section
open Module Matrix
abbrev J := Fin 27
abbrev V (E : Type) := J → E
abbrev M (E : Type) := Matrix J J E
abbrev Cubic (E : Type) [Field E] := V E →ₗ[E] V E →ₗ[E] V E →ₗ[E] E
variable {E : Type} [Field E] [CharZero E] {C : Cubic E} {G : Submodule E (M E)}
def Symm (C : Cubic E) := ∀ x y z, C x y z = C y x z ∧ C x y z = C x z y
def Acts (C : Cubic E) (G : Submodule E (M E)) :=
  ∀ g ∈ G, trace g = 0 ∧ ∀ u v w, C (g.mulVec u) v w + C u (g.mulVec v) w +
    C u v (g.mulVec w) = 0
def P (C : Cubic E) (v : V E) : M E := vecMulVec v (fun j => C v v (Pi.single j 1))
def image (C : Cubic E) := Submodule.span E (Set.range (P C))
def orth (G : Submodule E (M E)) (v : M E) := ∀ g ∈ G, trace (g*v) = 0
def small (G : Submodule E (M E)) (v : M E) := orth G v ∧ trace v = 0
def tracePair : M E →ₗ[E] Module.Dual E (M E) where
  toFun v := {
    toFun g := trace (g*v)
    map_add' := by intros; rw [add_mul,trace_add]
    map_smul' := by intros; rw [smul_mul_assoc,trace_smul];rfl}
  map_add' := by intros;apply LinearMap.ext;intro g;simp [mul_add]
  map_smul' := by intros;apply LinearMap.ext;intro g;simp [mul_smul_comm]
set_option maxHeartbeats 800000 in
def traceEquiv : M E ≃ₗ[E] Module.Dual E (M E) :=
  by
    have h : Function.Injective (tracePair (E := E)) := by
      intro x y he
      exact Matrix.ext_iff_trace_mul_left.mpr fun g => DFunLike.congr_fun he g
    have hf : finrank E (M E) = finrank E (Module.Dual E (M E)) := Subspace.dual_finrank_eq.symm
    exact LinearEquiv.ofBijective tracePair ⟨h,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := tracePair) hf).mp h⟩
theorem dot_at (l : V E →ₗ[E] E) (x : V E) :
    x ⬝ᵥ (fun j => l (Pi.single j 1)) = l x := by
  have hx : ∑ j, x j • Pi.single j (1:E) = x := by
    funext i;simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = l (∑ j, x j • Pi.single j (1:E)) := by simp [map_sum,dotProduct]
    _ = _ := by rw [hx]
theorem traceP (C : Cubic E) (x : V E) : trace (P C x) = C x x x := by
  rw [P,trace_vecMulVec,dot_at]
theorem orthP (hs : Symm C) (ha : Acts C G) (x : V E) : orth G (P C x) := by
  intro g hg
  rw [P,mul_vecMulVec,trace_vecMulVec,dot_at]
  have h := (ha g hg).2 x x x
  rw [(hs _ _ _).1,(hs x (g.mulVec x) x).2] at h
  apply mul_left_cancel₀ (by norm_num : (3:E) ≠ 0)
  linear_combination h
theorem comm_formula (hs : Symm C) (ha : Acts C G) {g : M E} (hg : g ∈ G) (x : V E) :
    let y := g.mulVec x
    P C (x+y) - P C (x-y) - (2:E) • P C y = (2:E) • (g * P C x - P C x * g) := by
  intro y
  rw [show g * P C x = vecMulVec y (fun j => C x x (Pi.single j 1)) from mul_vecMulVec _ _ _,
    show P C x * g = vecMulVec x ((fun j => C x x (Pi.single j 1)) ᵥ* g) from vecMulVec_mul _ _ _]
  ext i j
  let z : V E := Pi.single j 1
  have he : ((fun k => C x x (Pi.single k 1)) ᵥ* g) j = C x x (g.mulVec z) := by
    rw [← dot_at (C x x) (g.mulVec z),dotProduct_comm]
    simp [z,vecMul,dotProduct]
  simp only [P,Matrix.sub_apply,Matrix.smul_apply,vecMulVec_apply,smul_eq_mul,he,
    Pi.add_apply,Pi.sub_apply,map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply]
  have h := (ha g hg).2 x x z
  change C y x z + C x y z + C x x (g.mulVec z) = 0 at h
  unfold z at *
  linear_combination 2*x i*h
end
end PolarB
namespace PolarB
noncomputable section
open Module Matrix
variable {E : Type} [Field E] [CharZero E] {C : Cubic E} {G : Submodule E (M E)}
def ann (G : Submodule E (M E)) := G.dualAnnihilator.comap (traceEquiv (E := E)).toLinearMap
theorem ann_iff (b : M E) : b ∈ ann G ↔ orth G b := by
  rw [ann,Submodule.mem_comap,Submodule.mem_dualAnnihilator]
  rfl
theorem ann_size (hg : finrank E G = 78) : finrank E (ann G) = 651 := by
  have he : finrank E (ann G) = finrank E G.dualAnnihilator :=
    (traceEquiv.ofSubmodule' G.dualAnnihilator).finrank_eq
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq G
  have hm : finrank E (M E) = 729 := by simp [M,J,Module.finrank_matrix]
  omega
theorem comm_stable (hs : Symm C) (ha : Acts C G) {g : M E} (hg : g ∈ G) {b : M E}
    (hb : b ∈ image C) : g*b-b*g ∈ image C := by
  have hp (x : V E) : P C x ∈ image C := Submodule.subset_span ⟨x,rfl⟩
  induction hb using Submodule.span_induction with
  | mem b h =>
    obtain ⟨x,rfl⟩ := h
    have hh := (image C).sub_mem ((image C).sub_mem (hp (x+g.mulVec x)) (hp (x-g.mulVec x)))
      ((image C).smul_mem (2:E) (hp (g.mulVec x)))
    rw [comm_formula hs ha hg x] at hh
    have ht := (image C).smul_mem (2:E)⁻¹ hh
    rwa [inv_smul_smul₀ (by norm_num : (2:E) ≠ 0)] at ht
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add,add_mul,add_sub_add_comm]
    exact (image C).add_mem hx hy
  | smul a x _ hx =>
    rw [mul_smul_comm,smul_mul_assoc,← smul_sub];exact (image C).smul_mem _ hx
theorem nonscalar {v : V E} (hv : C v v v ≠ 0) {a : E} (he : P C v = a • (1:M E)) : False := by
  have hn : v ≠ 0 := by intro h;subst v;simp at hv
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  obtain ⟨j,hj⟩ := exists_ne i
  have hp := congrArg (fun X : M E => X i j) he
  simp only [P,vecMulVec_apply,Matrix.smul_apply,Matrix.one_apply,if_neg hj.symm,smul_zero] at hp
  have hz := (mul_eq_zero.mp hp).resolve_left hi
  have hd := congrArg (fun X : M E => X j j) he
  simp [P,vecMulVec_apply,hz] at hd
  have ht := traceP C v
  rw [he,← hd,zero_smul,trace_zero] at ht
  exact hv ht.symm
theorem image_eq (hs : Symm C) (ha : Acts C G) (hv : ∃ v, C v v v ≠ 0)
    (hc : ∀ b, (∀ g ∈ G, Commute b g) → ∃ c : E, b = c • (1 : M E))
    (hi : ∀ S : Submodule E (M E), (∀ b ∈ S, small G b) →
      (∀ g ∈ G, ∀ b ∈ S, g*b-b*g ∈ S) → S = ⊥ ∨ ∀ b, small G b → b ∈ S) :
    image C = ann G := by
  obtain ⟨v,hv⟩ := hv
  have hp : P C v ∈ image C := Submodule.subset_span ⟨v,rfl⟩
  have hl : image C ≤ ann G := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact (ann_iff _).mpr (orthP hs ha x)
  let S := image C ⊓ LinearMap.ker (Matrix.traceLinearMap J E E)
  have hm (b : M E) (hb : b ∈ S) : small G b :=
    ⟨(ann_iff _).mp (hl hb.1),hb.2⟩
  have hk (g : M E) (hg : g ∈ G) (b : M E) (hb : b ∈ image C) : g*b-b*g ∈ S :=
    ⟨comm_stable hs ha hg hb,show trace (g*b-b*g) = 0 by rw [trace_sub,trace_mul_comm,sub_self]⟩
  rcases hi S hm (fun g hg b hb => hk g hg b hb.1) with h0|hfull
  · have hcomm (g : M E) (hg : g ∈ G) : Commute (P C v) g := by
      have hh := hk g hg _ hp
      rw [h0,Submodule.mem_bot,sub_eq_zero] at hh
      exact hh.symm
    obtain ⟨c,hc⟩ := hc _ hcomm
    exact (nonscalar hv hc).elim
  · refine le_antisymm hl ?_
    intro b hb
    let k := trace b / C v v v
    have ht : b-k • P C v ∈ S := by
      apply hfull
      refine ⟨(ann_iff _).mp ((ann G).sub_mem hb ((ann G).smul_mem k (hl hp))),?_⟩
      rw [trace_sub,trace_smul,smul_eq_mul,traceP,show k = trace b / C v v v from rfl,
        div_mul_cancel₀ _ hv,sub_self]
    exact ((image C).sub_mem_iff_left ((image C).smul_mem k hp)).mp ht.1
end
end PolarB
namespace PolarB
noncomputable section
open Module Matrix Finset
open scoped Classical
variable {E I : Type} [Field E] [CharZero E] [Fintype I]
abbrev A (I E : Type) := Matrix (I → J) (I → J) E
def box (b : I → M E) : A I E := Matrix.of fun j l => ∏ i, b i (j i) (l i)
def block : MultilinearMap (RingHom.id E) (fun _ : I => M E) (A I E) where
  toFun := box
  map_update_add' b i x y := by
    ext j k
    have he (v : M E) : box (Function.update b i v) j k =
        v (j i) (k i) * ∏ a ∈ univ.erase i, b a (j a) (k a) := by
      rw [box,Matrix.of_apply,← mul_prod_erase _ _ (mem_univ i),Function.update_self]
      exact congrArg _ (prod_congr rfl fun a ha => by rw [Function.update_of_ne (mem_erase.mp ha).1])
    rw [Matrix.add_apply,he,he,he,Matrix.add_apply,add_mul]
  map_update_smul' b i c x := by
    ext j k
    have he (v : M E) : box (Function.update b i v) j k =
        v (j i) (k i) * ∏ a ∈ univ.erase i, b a (j a) (k a) := by
      rw [box,Matrix.of_apply,← mul_prod_erase _ _ (mem_univ i),Function.update_self]
      exact congrArg _ (prod_congr rfl fun a ha => by rw [Function.update_of_ne (mem_erase.mp ha).1])
    rw [Matrix.smul_apply,he,he,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,mul_assoc,RingHom.id_apply]
theorem box_span {ι : Type} (p : I → ι → M E) (S : Submodule E (A I E))
    (hp : ∀ v : I → ι, box (fun i => p i (v i)) ∈ S)
    (b : I → M E) (hb : ∀ i, b i ∈ Submodule.span E (Set.range (p i))) : box b ∈ S := by
  simp only [Finsupp.mem_span_range_iff_exists_finsupp] at hb
  choose c hc using hb
  change block b ∈ S
  simp_rw [← funext hc,Finsupp.sum,MultilinearMap.map_sum_finset,MultilinearMap.map_smul_univ]
  exact Submodule.sum_mem _ fun v _ => S.smul_mem _ (hp v)
theorem trace_box (a b : I → M E) :
    trace (box a * box b) = ∏ i, trace (a i * b i) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,box,Matrix.of_apply]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro v _
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib]
end
end PolarB
namespace PolarB
noncomputable section
open Module Matrix Finset
open scoped Classical
variable {E I : Type} [Field E] [CharZero E] [Fintype I] {G : I → Submodule E (M E)}
def D (G : I → Submodule E (M E)) := Submodule.span E
  {y : A I E | ∃ b : I → M E, (∀ i, orth (G i) (b i)) ∧ y = box b}
theorem box_range {ι : Type} {p : I → ι → M E}
    (he : ∀ i, Submodule.span E (Set.range (p i)) = ann (G i)) :
    Submodule.span E (Set.range (fun v : I → ι => box (fun i => p i (v i)))) = D G := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    refine Submodule.subset_span ⟨fun i => p i (v i),fun i => (ann_iff _).mp ?_,rfl⟩
    rw [← he]
    exact Submodule.subset_span ⟨_,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨b,hb,rfl⟩
    refine box_span p _ ?_ b ?_
    · exact fun v => Submodule.subset_span ⟨v,rfl⟩
    intro i
    rw [he,ann_iff]
    exact hb i
theorem dual_basis (S : Submodule E (M E)) (B : Basis (Fin 651) E S) :
    ∃ q : Fin 651 → M E, ∀ l k, trace ((B l).val * q k) = if l = k then 1 else 0 := by
  obtain ⟨r,hr⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  refine ⟨fun k => traceEquiv.symm ((B.coord k).comp r),?_⟩
  intro l k
  change traceEquiv (traceEquiv.symm ((B.coord k).comp r)) (S.subtype (B l)) = _
  rw [LinearEquiv.apply_symm_apply,LinearMap.comp_apply,← LinearMap.comp_apply r S.subtype,hr,
    LinearMap.id_apply,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
theorem size (hg : ∀ i, finrank E (G i) = 78) : finrank E (D G) = 651 ^ Fintype.card I := by
  let B := fun i => finBasisOfFinrankEq E (ann (G i)) (ann_size (hg i))
  let p := fun i k => (B i k).val
  have he (i : I) : Submodule.span E (Set.range (p i)) = ann (G i) := by
    have h := congrArg (Submodule.map (ann (G i)).subtype) (B i).span_eq
    rw [Submodule.map_span,← Set.range_comp,Submodule.map_top,Submodule.range_subtype] at h
    exact h
  choose q hq using fun i => dual_basis _ (B i)
  let x := fun v : I → Fin 651 => box (fun i => p i (v i))
  let y := fun v : I → Fin 651 => box (fun i => q i (v i))
  have hd (v u : I → Fin 651) : trace (x v * y u) = if v = u then 1 else 0 := by
    unfold x y p
    rw [trace_box]
    by_cases h : v = u
    · subst v
      simp [hq]
    · rw [ite_eq_right h]
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      exact prod_eq_zero (mem_univ i) (by rw [hq,ite_eq_right hi])
  have hl : LinearIndependent E x := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hh := congrArg (fun m : A I E => trace (m * y i)) hc
    simp only [Finset.sum_mul,smul_mul_assoc,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,
      zero_mul,trace_zero,hd] at hh
    simpa using hh
  rw [← box_range he,finrank_span_eq_card hl,Fintype.card_fun,Fintype.card_fin]
end
end PolarB
open CategoryTheory in

theorem Conjectures.LanglandsBridges.CubicPolarizationSupportedRetract : (by
  classical
  exact
    ∀ (E I : Type) [Field E] [CharZero E] [Fintype I]
      (U : Type) [AddCommGroup U] [Module E U] [FiniteDimensional E U],
      let J := Fin 27
      let V := J → E
      let M := Matrix J J E
      let A := Matrix (I → J) (I → J) E
      let box := fun (b : I → M) => (Matrix.of fun j l : I → J => ∏ i, b i (j i) (l i))
      ∀ (C : I → V →ₗ[E] V →ₗ[E] V →ₗ[E] E) (G : I → Submodule E M)
        (gen : (I → V) → U) (a : U →ₗ[E] A),
        let P := fun i (v : V) => (Matrix.of fun j l : J =>
          v j * C i v v (Pi.single l 1))
        let orth := fun i (v : M) => ∀ g ∈ G i, Matrix.trace (g*v) = 0
        let small := fun i (v : M) => orth i v ∧ Matrix.trace v = 0
        let D := Submodule.span E {y : A | ∃ b : I → M, (∀ i, orth i (b i)) ∧ y = box b}
        (∀ i u v w, C i u v w = C i v u w ∧ C i u v w = C i u w v) →
        (∀ i, ∃ v, C i v v v ≠ 0) →
        (∀ i, Module.finrank E ↥(G i) = 78) →
        (∀ i, ∀ g ∈ G i, Matrix.trace g = 0 ∧
          ∀ u v w, C i (g.mulVec u) v w + C i u (g.mulVec v) w +
            C i u v (g.mulVec w) = 0) →
        (∀ i b, ((∀ g ∈ G i, Commute b g) → ∃ c : E, b = c • (1 : M))) →
        (∀ i (S : Submodule E M), ((∀ b ∈ S, small i b) →
          (∀ g ∈ G i, ∀ b ∈ S, g*b-b*g ∈ S) →
          S = ⊥ ∨ ∀ b, (small i b → b ∈ S))) →
        Submodule.span E (Set.range gen) = ⊤ →
        (∀ v, a (gen v) = box (fun i => P i (v i))) →
        (∀ i, (↑(Submodule.span E (Set.range (P i))) : Set M) = {b | orth i b} ∧
          Module.finrank E ↥(Submodule.span E (Set.range (P i))) = 651) ∧
        LinearMap.range a = D ∧ Module.finrank E ↥D = 651 ^ Fintype.card I ∧
        ∃ (j : ↥D →ₗ[E] U) (r : A →ₗ[E] ↥D),
          a.comp j = D.subtype ∧ r.comp D.subtype = LinearMap.id ∧
          ∀ (B : Type) [CategoryTheory.Category.{0} B] (X Y T S O Z : B),
            let H := fun R W : B => Quiver.Hom R W
            let c := fun {R W L : B} (x : H R W) (y : H W L) =>
              CategoryTheory.CategoryStruct.comp x y
            ∀ (J0 : (↥D →ₗ[E] U) → H T X) (P0 : (A →ₗ[E] ↥D) → H Y T)
              (op : (U →ₗ[E] A) → H X Y) (endD : Module.End E ↥D → H T T)
              (u : H X S) (forget : H S Y) (compare : H S O)
              (ev : H Y Z) (down : H O Z) (back : H Z Y),
              (∀ x y z, c (J0 x) (c (op y) (P0 z)) = endD (z.comp (y.comp x))) →
              endD LinearMap.id = CategoryTheory.CategoryStruct.id T →
              c u forget = op a → c forget ev = c compare down →
              c ev back = CategoryTheory.CategoryStruct.id Y →
              c (c (J0 j) u) (c compare (c down (c back (P0 r)))) =
                CategoryTheory.CategoryStruct.id T) := by
  classical
  intro E I _ _ _ U _ _ _ J V M A box C G gen a P orth small D hs hv hg ha hc hi hgen hval
  have he (i : I) : Submodule.span E (Set.range (P i)) = PolarB.ann (G i) :=
    PolarB.image_eq (C := C i) (hs i) (ha i) (hv i) (hc i) (hi i)
  have hD : LinearMap.range a = D := by
    rw [← Submodule.map_top,← hgen,Submodule.map_span,← Set.range_comp,
      show a ∘ gen = fun v => box (fun i => P i (v i)) from funext hval]
    exact PolarB.box_range (p := P) he
  refine ⟨?_,hD,PolarB.size hg,?_⟩
  · intro i
    rw [he]
    exact ⟨Set.ext fun x => PolarB.ann_iff x,PolarB.ann_size (hg i)⟩
  let f := a.codRestrict D (fun x => by rw [← hD]; exact ⟨x,rfl⟩)
  have hf : LinearMap.range f = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro y
    have hy : y.val ∈ LinearMap.range a := by rw [hD]; exact y.property
    obtain ⟨x,hx⟩ := hy
    exact ⟨x,Subtype.ext hx⟩
  obtain ⟨j,hj⟩ := f.exists_rightInverse_of_surjective hf
  obtain ⟨r,hr⟩ := D.subtype.exists_leftInverse_of_injective D.ker_subtype
  have hj' : a.comp j = D.subtype := by
    apply LinearMap.ext
    intro x
    exact congrArg Subtype.val (LinearMap.congr_fun hj x)
  refine ⟨j,r,hj',hr,?_⟩
  intro B _ X Y T S O Z H c J0 P0 op endD u forget compare ev down back hfun hid hop hcmp hback
  change (J0 j ≫ u) ≫ compare ≫ down ≫ back ≫ P0 r = 𝟙 T
  change u ≫ forget = op a at hop
  change forget ≫ ev = compare ≫ down at hcmp
  change ev ≫ back = 𝟙 Y at hback
  rw [Category.assoc,← Category.assoc compare,← hcmp,Category.assoc forget,
    ← Category.assoc ev,hback,Category.id_comp,← Category.assoc u,hop]
  exact (hfun j a r).trans (by rw [hj',hr,hid])
