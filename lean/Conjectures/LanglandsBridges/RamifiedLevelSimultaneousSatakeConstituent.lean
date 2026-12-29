import Mathlib

set_option maxHeartbeats 850000 in
theorem Conjectures.LanglandsBridges.RamifiedLevelSimultaneousSatakeConstituent : (by
  classical
  exact
    ∀ (G V U k : Type) [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      [Field k] (ι : k ≃+* ℂ) (ρ : G →* Module.End ℂ V)
      (K : Subgroup G) (P : Module.End ℂ V)
      (H : U → Subgroup G) (Q : U → Module.End ℂ V)
      (I : U → Type) (d : ∀ v, I v → ℕ),
      let fixed := fun (L : Subgroup G) (x : V) => ∀ h ∈ L, ρ h x = x
      let cyc := fun x : V => Submodule.span ℂ (Set.range (fun g => ρ g x))
      let invariant := fun A : Submodule ℂ V => ∀ g, ∀ x ∈ A, ρ g x ∈ A
      let M := fun v i => Matrix (Fin (d v i)) (Fin (d v i)) k
      ∀ (A B C : ∀ v i, M v i)
        (exc sat : ∀ v, I v → Module.End ℂ V) (f : V),
        let val := fun v i => ι (Matrix.trace (A v i * C v i))
        (∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y) →
        (∀ x, fixed K (P x)) →
        (∀ x, ∃ (s : Finset G) (b : G → ℂ),
          (∀ g ∈ s, g ∈ K) ∧ (∑ g ∈ s, b g) = 1 ∧
          P x = ∑ g ∈ s, b g • ρ g x) →
        FiniteDimensional ℂ ↥(LinearMap.range P) →
        (∀ v, H v ≤ K) →
        (∀ v x, (Q v x = x ↔ fixed (H v) x)) →
        (∀ v i g, Commute (sat v i) (Q v * ρ g * Q v)) →
        (∀ v i, IsNilpotent (B v i - C v i) ∧
          Commute (A v i) (B v i - C v i)) →
        f ≠ 0 → fixed K f →
        (∀ v i, exc v i f = ι (Matrix.trace (A v i * B v i)) • f) →
        (∀ v i, sat v i f = exc v i f) →
        (∀ v i, sat v i f = val v i • f) ∧
        ∃ w : V, w ≠ 0 ∧ fixed K w ∧ w ∈ cyc f ∧
          cyc w ≠ ⊥ ∧ invariant (cyc w) ∧
          (∀ L : Submodule ℂ V, (L ≤ cyc w → invariant L →
            L = ⊥ ∨ L = cyc w)) ∧
          (∀ v, fixed (H v) w ∧
            ∀ x ∈ cyc w, (fixed (H v) x → ∀ i : I v, sat v i x = val v i • x))) := by
  classical
  intro G V U k _ _ _ _ ι ρ K P H Q I d fixed cyc inv M A B C exc sat f val
    ip pk avg fin leK hQ comm nil f0 fk he hs
  have eig (v : U) (i : I v) : sat v i f = val v i • f := by
    have hh := Matrix.isNilpotent_trace_of_isNilpotent
      ((nil v i).2.isNilpotent_mul_left (nil v i).1)
    rw [mul_sub,Matrix.trace_sub,isNilpotent_iff_eq_zero,sub_eq_zero] at hh
    rw [hs,he,hh]
  have mem (x : V) : x ∈ cyc x :=
    Submodule.subset_span (show x ∈ Set.range (fun g => ρ g x) from ⟨1, by simp⟩)
  have stable (x : V) : inv (cyc x) := by
    intro g y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a,rfl⟩ := hy
      exact Submodule.subset_span (show ρ g (ρ a x) ∈ Set.range (fun b => ρ b x) from
        ⟨g*a,by simp only [map_mul]; rfl⟩)
    | zero => simp
    | add y z _ _ a b => rw [map_add]; exact (cyc x).add_mem a b
    | smul c y _ a => rw [map_smul]; exact (cyc x).smul_mem c a
  have sub (L : Submodule ℂ V) (hl : inv L) (x : V) (hx : x ∈ L) : cyc x ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact hl g x hx
  have pm (L : Submodule ℂ V) (hl : inv L) (x : V) (hx : x ∈ L) : P x ∈ L := by
    obtain ⟨s,b,_,_,e⟩ := avg x
    rw [e]
    exact L.sum_mem (fun g _ => L.smul_mem _ (hl g _ hx))
  have proj (x : V) (hx : fixed K x) : P x = x := by
    obtain ⟨s,b,hk,ha,e⟩ := avg x
    rw [e, Finset.sum_congr rfl (g:=fun g => b g • x) (fun g hg => by rw [hx g (hk g hg)]),
      ← Finset.sum_smul,ha,one_smul]
  have test (w : V) (hw : fixed K w) (x : V) :
      inner ℂ w (P x) = inner ℂ w x := by
    obtain ⟨s,b,hk,ha,e⟩ := avg x
    rw [e,inner_sum]
    calc
      _ = ∑ g ∈ s, b g * inner ℂ w x := by
        refine Finset.sum_congr rfl fun g hg => ?_
        have hh := ip g w x
        rw [hw g (hk g hg)] at hh
        rw [inner_smul_right,hh]
      _ = _ := by rw [← Finset.sum_mul,ha,one_mul]
  let cut := fun w => (cyc w).map P
  let pred := fun n : ℕ => ∃ w, w ≠ 0 ∧ fixed K w ∧ w ∈ cyc f ∧ Module.finrank ℂ (cut w) = n
  have ex : ∃ n, pred n := ⟨_,f,f0,fk,mem f,rfl⟩
  obtain ⟨w,w0,wk,wf,dim⟩ := Nat.find_spec ex
  have wc := sub _ (stable f) w wf
  refine ⟨eig,w,w0,wk,wf,fun e => w0 (by simpa only [e,Submodule.mem_bot] using mem w),stable w,?_,?_⟩
  · intro L hl hL
    by_cases hb : L = ⊥
    · exact Or.inl hb
    obtain ⟨x,hx,x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    have nz : ∃ g, P (ρ g x) ≠ 0 := by
      by_contra! hh
      have orth (y : V) (hy : y ∈ cyc w) : inner ℂ y x = 0 := by
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨g,rfl⟩ := hy
          rw [← ip g⁻¹, ← mul_apply_eq_comp, ← map_mul,inv_mul_cancel,map_one,
            one_apply_eq_self,← test w wk,hh,inner_zero_right]
        | zero => simp
        | add y z _ _ a b => rw [inner_add_left,a,b,add_zero]
        | smul c y _ a => rw [inner_smul_left,a,mul_zero]
      exact x0 (inner_self_eq_zero.mp (orth x (hl hx)))
    obtain ⟨g,hg⟩ := nz
    let z := P (ρ g x)
    have zl : z ∈ L := pm L hL _ (hL g _ hx)
    have sz := sub L hL z zl
    have : FiniteDimensional ℂ (cut w) :=
      Submodule.finiteDimensional_of_le (show cut w ≤ LinearMap.range P by
        rintro _ ⟨v,_,rfl⟩; exact ⟨v,rfl⟩)
    have cl : cut z ≤ cut w := Submodule.map_mono (sz.trans hl)
    have hdim := Nat.find_min' ex (m:=Module.finrank ℂ (cut z))
      ⟨z,hg,pk _,wc (hl zl),rfl⟩
    have ce := Submodule.eq_of_le_of_finrank_eq cl
      (le_antisymm (Submodule.finrank_mono cl) (dim.symm ▸ hdim))
    have wm : w ∈ cut z := ce.symm ▸ (show w ∈ cut w from ⟨w,mem w,proj w wk⟩)
    obtain ⟨u,hu,rfl⟩ := wm
    exact Or.inr (le_antisymm hl (sub _ hL _ (pm _ hL _ (sz hu))))
  · intro v
    have hk (t : V) (ht : fixed K t) : fixed (H v) t := fun g hg => ht _ (leK v hg)
    refine ⟨hk _ wk,?_⟩
    intro x hx fx i
    have qf := (hQ v f).mpr (hk f fk)
    have main (y : V) (hy : y ∈ cyc f) : sat v i (Q v y) = val v i • Q v y := by
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨g,rfl⟩ := hy
        have eq := DFunLike.congr_fun (comm v i g).eq f
        simp only [mul_apply_eq_comp,qf,eig,map_smul] at eq
        exact eq
      | zero => simp
      | add y z _ _ a b => rw [map_add,map_add,a,b,smul_add]
      | smul c y _ a => rw [map_smul,map_smul,a,smul_comm]
    simpa only [(hQ v x).mpr fx] using main x (wc hx)
