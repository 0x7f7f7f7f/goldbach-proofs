import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

-- The minimal fixed-space argument adapts RamifiedLevelSimultaneousSatakeConstituent.
set_option maxHeartbeats 2000000 in

theorem Conjectures.LanglandsBridges.CuspidalExcursionLevelAndSphericalConstituent : (by
  classical
  exact
    ∀ (G V I P : Type) [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      (R : G →* Module.End ℂ V) (ν : G →* ℂˣ) (K : Subgroup G)
      (p : Module.End ℂ V) (U : P → Subgroup G) (E : I → Module.End ℂ V) (a : I → ℂ)
      (L : P → Type) (d len : ∀ v, L v → ℕ)
      (s : ∀ v, L v → I)
      (r : ∀ v, ∀ y : L v, Fin (len v y) → G)
      (c : ∀ v, ∀ y : L v, Fin (len v y) → ℂ)
      (S N : ∀ v, ∀ y : L v, Matrix (Fin (d v y)) (Fin (d v y)) ℂ),
      let inv := fun x : V => ∀ h ∈ K, R h x = x
      let stable := fun B : Submodule ℂ V => ∀ g, ∀ x ∈ B, R g x ∈ B
      let eig := fun x : V => ∀ i, E i x = a i • x
      let gen := fun x : V => inv x ∧ ∀ i, ∃ n : ℕ, 0 < n ∧
        ((E i - a i • (1 : Module.End ℂ V)) ^ n) x = 0
      let cyc := fun x : V => Submodule.span ℂ (Set.range fun g : G => R g x)
      let irr := fun B : Submodule ℂ V => B ≠ ⊥ ∧ stable B ∧
        ∀ A : Submodule ℂ V, (A ≤ B → stable A → A = ⊥ ∨ A = B)
      let T := fun v (y : L v) (x : V) => ∑ j, c v y j • R (r v y j) x
      let realizes := fun x : V => x ≠ 0 ∧ inv x ∧ eig x ∧
        (∀ v, ∀ h ∈ U v, R h x = x) ∧
        (∀ v, ∀ y : L v, T v y x = (S v y).trace • x) ∧
        irr (cyc x) ∧
        ∀ z ∈ cyc x, (inv z → eig z ∧
          (∀ v, ∀ y : L v, T v y z = (S v y).trace • z))
      (∀ g x y, inner ℂ (R g x) (R g y) =
        inner ℂ ((ν g : ℂ) • x) ((ν g : ℂ) • y)) →
      (∀ h ∈ K, ν h = 1) →
      (∀ x, inv (p x) ∧
        p x ∈ Submodule.span ℂ (Set.range fun k : ↥K => R k.val x) ∧
        ∀ w, (inv w → inner ℂ (p x) w = inner ℂ x w)) →
      (∃ W : Submodule ℂ V, FiniteDimensional ℂ ↥W ∧ ∀ x, (x ∈ W ↔ inv x)) →
      (∀ v, U v ≤ K) →
      (∀ i j, Commute (E i) (E j)) →
      (∀ i x, (inv x → inv (E i x))) →
      (∀ i g x, (inv x → E i (p (R g x)) = p (R g (E i x)))) →
      (∀ v, ∀ y : L v, Commute (S v y) (N v y) ∧
        IsNilpotent (N v y - 1) ∧
        a (s v y) = (S v y * N v y).trace ∧
        ∀ x, (inv x → T v y x = E (s v y) x)) →
      (∀ x : V, (x ≠ 0 → inv x → eig x →
        ∃ z ∈ cyc x, realizes z ∧
          (∀ w ∈ cyc z, inner ℂ (x-z) w = 0))) ∧
      ((∃ x : V, x ≠ 0 ∧ gen x ∧ ∀ y, (gen y → ∃ b : ℂ, y = b • x)) →
        ∀ x : V, (x ≠ 0 → gen x → realizes x ∧
          ∀ y ∈ cyc x, (inv y → ∃ b : ℂ, y = b • x)))) := by
  classical
  intro G V I P _ _ _ R ν K p U E a L d len s r c S N inv stable eig gen cyc irr T realizes
    conformal _ avg fixed small comm preserve compat matrix
  obtain ⟨W,fin,hW⟩ := fixed
  have mem (x : V) : x ∈ cyc x := by
    apply Submodule.subset_span
    exact ⟨1,by simp⟩
  have contains (B : Submodule ℂ V) (hB : stable B) (x : V) (hx : x ∈ B) : cyc x ≤ B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact hB g x hx
  have orbit (x : V) : stable (cyc x) := by
    intro g y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b,rfl⟩ := hy
      apply Submodule.subset_span
      exact ⟨g*b,by simp only [map_mul,mul_apply_eq_comp]⟩
    | zero => rw [map_zero]; exact (cyc x).zero_mem
    | add y z _ _ u v => rw [map_add]; exact (cyc x).add_mem u v
    | smul t y _ u => rw [map_smul]; exact (cyc x).smul_mem _ u
  have inside (B : Submodule ℂ V) (hB : stable B) (x : V) (hx : x ∈ B) : p x ∈ B := by
    apply (show Submodule.span ℂ (Set.range fun k : ↥K => R k.val x) ≤ B from ?_)
      (avg x).2.1
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact hB k.val x hx
  have project (x : V) (hx : inv x) : p x = x := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    have hi : inv (p x - x) := by
      intro h hh
      rw [map_sub,(avg x).1 h hh,hx h hh]
    rw [inner_sub_left,(avg x).2.2 _ hi,sub_self]
  have orth (x y : V) (hx : inv x) : inner ℂ x (p y) = inner ℂ x y := by
    rw [← inner_conj_symm, (avg y).2.2 _ hx, inner_conj_symm]
  have detects (x y : V) (hy : y ∈ cyc x)
      (h : ∀ g, inner ℂ x (R g y) = 0) : y = 0 := by
    have aux (w : V) (hw : w ∈ cyc x) : inner ℂ w y = 0 := by
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨g,rfl⟩ := hw
        have eq := conformal g x (R g⁻¹ y)
        rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self,
          inner_smul_left,inner_smul_right,h,mul_zero,mul_zero] at eq
        exact eq
      | zero => simp
      | add u v _ _ hu hv => rw [inner_add_left,hu,hv,add_zero]
      | smul t u _ hu => rw [inner_smul_left,hu,mul_zero]
    exact inner_self_eq_zero.mp (aux y hy)
  have propagate (x : V) (hi : inv x) (he : eig x) (y : V)
      (hy : y ∈ cyc x) (iy : inv y) : eig y := by
    intro i
    have aux (w : V) (hw : w ∈ cyc x) : E i (p w) = a i • p w := by
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨g,rfl⟩ := hw
        rw [compat i g x hi,he i,map_smul,map_smul]
      | zero => simp
      | add u v _ _ hu hv => rw [map_add,map_add,hu,hv,smul_add]
      | smul t u _ hu => rw [map_smul,map_smul,hu,smul_comm]
    simpa only [project y iy] using aux y hy
  have matching (x : V) (hi : inv x) (he : eig x) (v : P) (y : L v) :
      T v y x = (S v y).trace • x := by
    obtain ⟨hcom,hn,ha,ht⟩ := matrix v y
    have ne := (Matrix.isNilpotent_trace_of_isNilpotent
      ((hcom.sub_right (Commute.one_right _)).isNilpotent_mul_left hn)).eq_zero
    rw [mul_sub,mul_one,Matrix.trace_sub,sub_eq_zero] at ne
    rw [ht x hi,he _,ha,ne]
  have realize (x : V) (hne : x ≠ 0) (hi : inv x) (he : eig x)
      (hir : irr (cyc x)) : realizes x := by
    refine ⟨hne,hi,he,fun v h hh => hi h (small v hh),matching x hi he,hir,?_⟩
    intro z hz iz
    have ez := propagate x hi he z hz iz
    exact ⟨ez,matching z iz ez⟩
  have select (x : V) (hne : x ≠ 0) (hi : inv x) (he : eig x) :
      ∃ z ∈ cyc x, realizes z ∧ ∀ w ∈ cyc z, inner ℂ (x-z) w = 0 := by
    let cut := fun y => W ⊓ cyc y
    let pred (m : ℕ) := ∃ y, y ≠ 0 ∧ inv y ∧ y ∈ cyc x ∧ Module.finrank ℂ (cut y) = m
    have existsDim : ∃ m, pred m := ⟨_,x,hne,hi,mem x,rfl⟩
    obtain ⟨y,yn,yi,yx,yd⟩ := Nat.find_spec existsDim
    have ysub := contains _ (orbit x) y yx
    have fd : FiniteDimensional ℂ (cut y) :=
      Submodule.finiteDimensional_of_le (show cut y ≤ W from inf_le_left)
    have simple : irr (cyc y) := by
      refine ⟨fun h => yn (by simpa only [h,Submodule.mem_bot] using mem y),orbit y,?_⟩
      intro B hb stb
      by_cases bot : B = ⊥
      · exact Or.inl bot
      right
      obtain ⟨w,wb,wn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot bot
      obtain ⟨g,hg⟩ : ∃ g, p (R g w) ≠ 0 := by
        by_contra! h
        apply wn
        apply detects y w (hb wb)
        intro g
        rw [← orth y _ yi,h g,inner_zero_right]
      let t := p (R g w)
      have tb : t ∈ B := inside _ stb _ (stb g w wb)
      have ts := contains _ stb t tb
      have le : cut t ≤ cut y := inf_le_inf_left W (ts.trans hb)
      have bound := Nat.find_min' existsDim (m := Module.finrank ℂ (cut t))
        ⟨t,hg,(avg _).1,ysub (hb tb),rfl⟩
      have eq : cut t = cut y := Submodule.eq_of_le_of_finrank_eq le
        (le_antisymm (Submodule.finrank_mono le) (yd.le.trans bound))
      have yt : y ∈ cut t := eq.symm ▸ (show y ∈ cut y from ⟨(hW y).mpr yi,mem y⟩)
      exact le_antisymm hb (contains _ stb _ (ts yt.2))
    obtain ⟨z,hz,ho⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := cut y) x
    have zi := (hW z).mp hz.1
    have zc := contains _ (orbit y) z hz.2
    have iz : inv (x-z) := by
      intro h hh
      rw [map_sub,hi h hh,zi h hh]
    have orthAll (w : V) (hw : w ∈ cyc y) : inner ℂ (x-z) w = 0 := by
      rw [← orth _ _ iz]
      exact ((cut y).mem_orthogonal' _).mp ho _ ⟨(hW _).mpr (avg w).1, inside _ (orbit y) _ hw⟩
    have nz : z ≠ 0 := by
      intro zero
      apply yn
      apply detects x y yx
      intro g
      simpa only [zero,sub_zero] using orthAll _ (orbit y g y (mem y))
    have eq : cyc z = cyc y := (simple.2.2 _ zc (orbit z)).resolve_left
      (fun h => nz (by simpa only [h,Submodule.mem_bot] using mem z))
    have zx := ysub hz.2
    exact ⟨z,zx,realize z nz zi (propagate x hi he z zx zi) (eq.symm ▸ simple),
      fun w hw => orthAll w (zc hw)⟩
  refine ⟨select,?_⟩
  rintro ⟨u,_,_,line⟩ x xn hx
  obtain ⟨b,hb⟩ := line x hx
  have bn : b ≠ 0 := by
    intro h
    exact xn (by rw [hb,h,zero_smul])
  have spanLine (y : V) (hy : gen y) : ∃ t : ℂ, y = t • x := by
    obtain ⟨d',hd⟩ := line y hy
    exact ⟨d'*b⁻¹,by rw [hb,← mul_smul,mul_assoc,inv_mul_cancel₀ bn,mul_one,hd]⟩
  have each (i : I) : gen (E i x) := by
    refine ⟨preserve i _ hx.1,?_⟩
    intro j
    obtain ⟨m,mp,hm⟩ := hx.2 j
    have cm := ((comm i j).sub_right ((Commute.one_right (E i)).smul_right (a j))).pow_right m
    refine ⟨m,mp,?_⟩
    rw [← mul_apply_eq_comp,← cm.eq,mul_apply_eq_comp,hm,map_zero]
  have ex : eig x := by
    intro i
    obtain ⟨t,ht⟩ := spanLine _ (each i)
    obtain ⟨m,_,hm⟩ := hx.2 i
    let H := E i - a i • (1 : Module.End ℂ V)
    have h : H x = (t-a i) • x := by
      simp [H,ht,sub_smul]
    have pow (n : ℕ) : (H^n) x = (t-a i)^n • x := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ,mul_apply_eq_comp,h,map_smul,ih,smul_smul,← pow_succ']
    change (H^m) x = 0 at hm
    rw [pow m] at hm
    have eq : t = a i := sub_eq_zero.mp (by
      by_contra hne
      exact (smul_ne_zero (pow_ne_zero m hne) xn) hm)
    rw [ht,eq]
  have lineCyc (y : V) (hy : y ∈ cyc x) (iy : inv y) : ∃ t : ℂ, y = t • x := by
    apply spanLine
    refine ⟨iy,?_⟩
    intro i
    refine ⟨1,by decide,?_⟩
    simp [propagate x hx.1 ex y hy iy i]
  obtain ⟨z,hz,rz,_⟩ := select x xn hx.1 ex
  obtain ⟨t,ht⟩ := lineCyc z hz rz.2.1
  have tn : t ≠ 0 := by
    intro h
    exact rz.1 (by rw [ht,h,zero_smul])
  have xz : x ∈ cyc z := by
    have eq : t⁻¹ • z = x := by rw [ht,← mul_smul,inv_mul_cancel₀ tn,one_smul]
    exact eq ▸ (cyc z).smul_mem t⁻¹ (mem z)
  have eq : cyc x = cyc z :=
    le_antisymm (contains _ (orbit z) _ xz) (contains _ (orbit x) _ hz)
  exact ⟨realize x xn hx.1 ex (by rw [eq]; exact rz.2.2.2.2.2.1),lineCyc⟩
