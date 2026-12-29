import Mathlib
namespace SplitTest
variable {E G I : Type} [Field E] [Group G] [Fintype I] [DecidableEq I]
    (d : I → ℕ) (r s : G →* Matrix I I E) (q : G →* Eˣ)
    (htri : ∀ z i j, d j < d i → r z i j = 0)
    (hs : ∀ z i j, s z i j = if d i = d j then r z i j else 0)
    (hqq : ∀ z, (q z : E) * (q z : E) = 1)
    (zero : ∀ x : I → E, (∀ z, (s z).mulVec x = (q z : E) • x) → x = 0)
include htri hs hqq zero
lemma vanVec (x : I → E) (hx : ∀ z, (q z : E) • (r z).mulVec x = x) : x = 0 := by
  classical
  by_contra hne
  let D := Finset.univ.filter fun i => x i ≠ 0
  have nd : D.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨b,hb,hmax⟩ := D.exists_max_image d nd
  let u : I → E := fun i => if d i = d b then x i else 0
  have hu : u = 0 := by
    apply zero
    intro z
    have hz : (r z).mulVec x = (q z:E) • x := by
      calc
        _ = (q z:E) • (q z:E) • (r z).mulVec x := by rw [← mul_smul,hqq,one_smul]
        _ = _ := by rw [hx]
    funext i
    by_cases hi : d i = d b
    · change (s z).mulVec u i = (q z:E) • (u i)
      rw [show u i = x i from if_pos hi]
      refine Eq.trans ?_ (congrFun hz i)
      simp only [Matrix.mulVec,dotProduct]
      refine Finset.sum_congr rfl ?_
      intro j _
      by_cases hj : d j = d b
      · simp [hs,u,hi,hj]
      · have e : r z i j * x j = 0 := by
          by_cases h : x j = 0
          · rw [h,mul_zero]
          have := hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
          rw [htri z i j (by omega),zero_mul]
        rw [e,show u j = 0 from if_neg hj,mul_zero]
    · change (s z).mulVec u i = (q z:E) • (u i)
      rw [show u i = 0 from if_neg hi,smul_zero]
      refine Finset.sum_eq_zero ?_
      intro j _
      by_cases hj : d j = d b
      · simp [hs,hj,hi]
      · simp [u,hj]
  exact (Finset.mem_filter.mp hb).2 (by simpa [u] using congrFun hu b)

lemma vanCov
    (hc : ∀ U : Submodule E (I → E), ((∀ z x, x ∈ U → (s z).mulVec x ∈ U) →
      ∃ W : Submodule E (I → E), (∀ z x, x ∈ W → (s z).mulVec x ∈ W) ∧ IsCompl U W))
    (f : Module.Dual E (I → E)) (hf : ∀ z x, f ((q z:E) • (r z).mulVec x) = f x) : f = 0 := by
  classical
  let a : I → E := fun i => f (Pi.single i 1)
  have sum (x : I → E) : f x = ∑ j, x j * a j := by
    have he : (∑ j, x j • (Pi.single j 1 : I → E)) = x := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    calc
      _ = f (∑ j, x j • (Pi.single j 1 : I → E)) := congrArg f he.symm
      _ = _ := by simp [map_sum,a]
  by_contra hne
  let D := Finset.univ.filter fun i => a i ≠ 0
  have nd : D.Nonempty := by
    by_contra h
    apply hne
    apply LinearMap.ext
    intro x
    rw [sum]
    refine Finset.sum_eq_zero ?_
    intro i hi
    have hz : a i = 0 := by
      by_contra hx
      exact h ⟨i,Finset.mem_filter.mpr ⟨hi,hx⟩⟩
    rw [hz,mul_zero]
  obtain ⟨b,hb,hmin⟩ := D.exists_min_image d nd
  let cut : (I → E) →ₗ[E] (I → E) :=
    { toFun := fun x i => if d i = d b then x i else 0
      map_add' := by intro x y; funext i; by_cases h : d i = d b <;> simp [h]
      map_smul' := by intro c x; funext i; by_cases h : d i = d b <;> simp [h] }
  let g := f.comp cut
  have cdef (x : I → E) (i : I) : cut x i = if d i = d b then x i else 0 := rfl
  have eq (z : G) (x : I → E) : g ((q z:E) • (s z).mulVec x) = g x := by
    change f (cut _) = f (cut x)
    rw [← hf z (cut x),map_smul,map_smul,map_smul,sum,sum]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases hi : a i = 0
    · rw [hi,mul_zero,mul_zero]
    have hl := hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
    rw [cdef]
    by_cases he : d i = d b
    · rw [if_pos he]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro j _
      by_cases hj : d j = d b
      · simp [hs,he,cdef,hj]
      · simp [hs,he,cdef,hj,Ne.symm hj]
    · rw [if_neg he,zero_mul]
      have hz : (r z).mulVec (cut x) i = 0 := by
        refine Finset.sum_eq_zero ?_
        intro j _
        by_cases hj : d j = d b
        · exact mul_eq_zero_of_left (htri z i j (by omega)) _
        · simp [cdef,hj]
      rw [hz,zero_mul]
  have hq (z : G) (x : I → E) : g ((s z).mulVec x) = (q z:E) • g x := by
    have h := eq z x
    rw [map_smul] at h
    rw [← h,← mul_smul,hqq,one_smul]
  obtain ⟨W,hw,hco⟩ := hc (LinearMap.ker g) (by
    intro z x hx
    rw [LinearMap.mem_ker,hq,LinearMap.mem_ker.mp hx,smul_zero])
  have wt : W ≤ ⊥ := by
    intro x hx
    change x = 0
    apply zero
    intro z
    apply sub_eq_zero.mp
    exact Submodule.disjoint_def.mp hco.disjoint ((s z).mulVec x - (q z:E) • x)
      (LinearMap.mem_ker.mpr (by rw [map_sub,hq,map_smul,sub_self]))
      (W.sub_mem (hw z x hx) (W.smul_mem _ hx))
  have top : LinearMap.ker g = ⊤ := by
    simpa [eq_bot_iff.mpr wt] using hco.sup_eq_top
  have gb : g (Pi.single b 1) = 0 := LinearMap.mem_ker.mp (by rw [top]; exact Submodule.mem_top)
  have cs : cut (Pi.single b 1) = Pi.single b 1 := by
    funext i
    rw [cdef]
    by_cases h : i = b
    · simp [h]
    · simp [Pi.single_apply,h]
  exact (Finset.mem_filter.mp hb).2 (by simpa [g,cs] using gb)
end SplitTest

open SplitTest in

set_option maxHeartbeats 1700000 in
theorem Conjectures.LanglandsBridges.QuadraticSplitErrorCharacterTests : (by
  classical
  exact
    ∀ (E G : Type) [Field E] [CharZero E] [Group G],
      let I := Fin 248
      let V := I → E
      let X := G →* Eˣ
      ∀ (d : I → ℕ) (r s : G →* Matrix I I E)
        (q : X) (J : Type) [Fintype J] (χ : J → X) (l : J → ℤ)
        (g : ℕ),
        let act := fun (t : G →* Matrix I I E) (a : G) => (t a).mulVec
        let M := fun a : X => Submodule.span E
          {x : V | ∀ z, act s z x = (a z : E) • x}
        let m := fun a : X => Module.finrank E ↥(M a)
        let cnt := fun a : X => (Finset.univ.filter fun j => χ j = a).card
        let upper := (Finset.univ.filter fun j => χ j = q ∧
          ∃ n : ℕ, l j = (g : ℤ) + 2 * n).card
        let copies : ℕ := if q = 1 then 3 else 2
        let noVec := ∀ x : V, ((∀ z, (q z : E) • act r z x = x) → x = 0)
        let noCov := ∀ f : Module.Dual E V,
          ((∀ z x, f ((q z : E) • act r z x) = f x) → f = 0)
        let semisimpleR := ∃ h : V ≃ₗ[E] V, ∀ z x, h (act r z x) = act s z (h x)
        let stable := fun U : Submodule E V => ∀ z x, (x ∈ U → act s z x ∈ U)
        1 < g → q ^ 2 = 1 →
        (∀ z i j, (d j < d i → r z i j = 0)) →
        (∀ z i j, s z i j = if d i = d j then r z i j else 0) →
        (∀ U, (stable U → ∃ W, stable W ∧ IsCompl U W)) →
        (∀ j, ∃ e : Fin 3 → V, LinearIndependent E e ∧
          ∀ (i : Fin 3) (z : G), act s z (e i) =
            ((![1,χ j z,(χ j z)⁻¹] i : Eˣ) : E) • e i) →
        let rank := Nat.choose (248*(g-1)+2*g-1) (2*g)
        ∀ (Y : Type) [TopologicalSpace Y] (y : Y) (bad : Fin 4 → Set Y)
          (stalk : Fin 4 → ℕ)
          (A : Type) (R : A → Type) [∀ a, CommRing (R a)]
          (b : ℕ) (B C : A → Fin 4 → Type)
          [∀ a i, AddCommGroup (B a i)] [∀ a i, Module (R a) (B a i)]
          [∀ a i, AddCommGroup (C a i)] [∀ a i, Module (R a) (C a i)]
          (u : ∀ a i, (Fin b → R a) →ₗ[R a] B a i)
          (v : ∀ a i, C a i →ₗ[R a] (Fin b → R a)),
          let twists := ∀ a i, u a i = 0 ∧ Function.Surjective (v a i)
          let punctured := ∀ i, ∀ U : Set Y, (IsOpen U → y ∈ U → ∃ x ∈ U, x ≠ y ∧ x ∈ bad i)
          (noVec → noCov → ∀ i, stalk i * rank ≤ upper) →
          (noVec → noCov → upper < rank → punctured) →
          (noVec → noCov → cnt q = 0 → twists) →
          (0 < cnt q → copies ≤ m q) ∧
          (m q < copies → cnt q = 0) ∧
          (m q = 0 → noVec ∧ noCov) ∧
          (semisimpleR → noVec → m q = 0) ∧
          ((m q = 0 ∨ (semisimpleR ∧ noVec) ∨ (m q < copies ∧ noVec ∧ noCov)) →
            cnt q = 0 ∧ twists ∧ (∀ i, stalk i = 0) ∧ punctured)) := by
  classical
  intro E G _ _ _ I V X d r s q J _ χ l g act M m cnt upper copies noVec noCov semisimpleR stable hg hq ht hs hc hj rank Y _ y bad stalk A R _ b B C _ _ _ _ u v twists punctured hl hp hw
  have hqq (z : G) : (q z : E) * (q z : E) = 1 := by
    have hh := DFunLike.congr_fun hq z
    rw [sq] at hh
    exact congrArg (fun u : Eˣ => (u:E)) hh
  have member (x : V) (h : ∀ z, act s z x = (q z:E) • x) : x ∈ M q :=
    Submodule.subset_span h
  have cm : 0 < cnt q → copies ≤ m q := by
    intro h
    obtain ⟨j,hj'⟩ := Finset.card_pos.mp h
    have e : χ j = q := (Finset.mem_filter.mp hj').2
    obtain ⟨w,hw',ha⟩ := hj j
    have h1 : w 1 ∈ M q := member _ (by
      intro z
      rw [ha,e]
      rfl)
    have h2 : w 2 ∈ M q := member _ (by
      intro z
      rw [ha,e]
      have he : (q z)⁻¹ = q z := inv_eq_of_mul_eq_one_right (by
        apply Units.ext
        exact hqq z)
      change ((q z)⁻¹:Eˣ).val • w 2 = _
      rw [he])
    by_cases one : q = 1
    · have h0 : w 0 ∈ M q := member _ (by
        intro z
        rw [ha,one]
        rfl)
      have all (i : Fin 3) : w i ∈ M q := by fin_cases i <;> assumption
      let f : Fin 3 → M q := fun i => ⟨w i,all i⟩
      have li : LinearIndependent E f := LinearIndependent.of_comp (M q).subtype
        (show LinearIndependent E ((M q).subtype ∘ f) from hw')
      rw [show copies = 3 from if_pos one]
      simpa only [Fintype.card_fin] using li.fintype_card_le_finrank
    · have all (i : Fin 2) : w i.succ ∈ M q := by fin_cases i <;> first | exact h1 | exact h2
      let f : Fin 2 → M q := fun i => ⟨w i.succ,all i⟩
      have li : LinearIndependent E f := LinearIndependent.of_comp (M q).subtype
        (show LinearIndependent E ((M q).subtype ∘ f) from hw'.comp Fin.succ (Fin.succ_injective 2))
      simpa [copies,one,m] using li.fintype_card_le_finrank
  have cz : m q < copies → cnt q = 0 := by
    intro h
    by_contra hn
    exact (not_le.mpr h) (cm (Nat.pos_of_ne_zero hn))
  have both (h : m q = 0) : noVec ∧ noCov := by
    have hz : M q = ⊥ := Submodule.finrank_eq_zero.mp h
    have zero (x : V) (h : ∀ z, act s z x = (q z:E) • x) : x = 0 := show x ∈ (⊥ : Submodule E V) from hz ▸ member x h
    exact ⟨vanVec d r s q ht hs hqq zero,vanCov d r s q ht hs hqq zero hc⟩
  have rev : semisimpleR → noVec → m q = 0 := by
    rintro ⟨e,he⟩ hn
    apply Submodule.finrank_eq_zero.mpr
    apply eq_bot_iff.mpr
    apply Submodule.span_le.mpr
    intro x hx
    change ∀ z, act s z x = (q z:E) • x at hx
    change x = 0
    have h : e.symm x = 0 := by
      apply hn
      intro z
      apply e.injective
      rw [map_smul,he,e.apply_symm_apply,hx,← mul_smul,hqq,one_smul]
    exact e.symm.injective (by rw [h,map_zero])
  refine ⟨cm,cz,both,rev,?_⟩
  have cr : 0 < copies := by dsimp only [copies]; split <;> decide
  have rp : 0 < rank := Nat.choose_pos (by omega)
  intro h
  have hh : m q < copies ∧ noVec ∧ noCov := by
    rcases h with h|⟨h,k⟩|h
    · exact ⟨h.symm ▸ cr,both h⟩
    · have z := rev h k
      exact ⟨z.symm ▸ cr,both z⟩
    · exact h
  obtain ⟨hh',hv,hc'⟩ := hh
  have z := cz hh'
  have zu : upper = 0 := by
    have le : upper ≤ cnt q := by
      apply Finset.card_le_card
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi).2.1⟩
    omega
  refine ⟨z,hw hv hc' z,?_,hp hv hc' (by omega)⟩
  intro i
  have hle := hl hv hc' i
  by_contra hn
  have := Nat.mul_pos (Nat.pos_of_ne_zero hn) rp
  omega
