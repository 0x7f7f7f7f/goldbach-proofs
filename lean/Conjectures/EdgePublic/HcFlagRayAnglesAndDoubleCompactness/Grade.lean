import Mathlib

-- Reused from the verified Jordan flags proof by allezgavin (GPT-6.3-Astra, Codex).
namespace RayJFlag

section
variable {F : Type*} [Field F] {a r : ℕ} {len : Fin r → ℕ}
  (e : (Σ c : Fin r, Fin (len c)) ≃ Fin a)
  (b : Module.Basis (Fin a) F (Fin a → F))
  (E : Matrix (Fin a) (Fin a) F)
  (step : ∀ (c : Fin r) (k : Fin (len c)), E.mulVec (b (e ⟨c,k⟩)) =
    if h : k.val+1 < len c then b (e ⟨c,⟨k.val+1,h⟩⟩) else 0)

private def wtG (i : Fin a) : ℤ :=
  1 - (len (e.symm i).1 : ℤ) + 2 * (e.symm i).2.val

private theorem wtE (c : Fin r) (j : Fin (len c)) :
    wtG e (e ⟨c,j⟩) = 1 - (len c : ℤ) + 2 * j.val := by
  exact congrArg (fun t : Σ c, Fin (len c) => 1 - (len t.1 : ℤ) + 2 * t.2.val) (e.symm_apply_apply ⟨c,j⟩)

private theorem sumG : ∑ i, wtG e i = 0 := by
  rw [← e.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_eq_zero fun c _ => ?_
  have h := Equiv.sum_comp (Fin.revPerm (n := len c)) (fun j => wtG e (e ⟨c,j⟩))
  have h' : ∀ j : Fin (len c), wtG e (e ⟨c,Fin.revPerm j⟩) = -wtG e (e ⟨c,j⟩) := by
    intro j
    rw [wtE, wtE]
    change 1 - (len c : ℤ) + 2 * (j.rev.val : ℤ) = _
    rw [Fin.val_rev]
    omega
  simp only [h', Finset.sum_neg_distrib] at h
  omega

private def filG (t : ℤ) : Submodule F (Fin a → F) :=
  Submodule.span F {v | ∃ i, t ≤ wtG e i ∧ v = b i}

private theorem memG (t : ℤ) (v : Fin a → F) :
    v ∈ filG e b t ↔ ∀ i, b.repr v i ≠ 0 → t ≤ wtG e i := by
  unfold filG
  rw [show {x | ∃ i, t ≤ wtG e i ∧ x = b i} = b '' {i | t ≤ wtG e i} by
        ext x
        simp [eq_comm], b.mem_span_image]
  simp [Set.subset_def]

private theorem basisG {t : ℤ} {i : Fin a} (hi : t ≤ wtG e i) :
    b i ∈ filG e b t :=
  Submodule.subset_span ⟨i, hi, rfl⟩

private theorem mapG (T : (Fin a → F) →ₗ[F] (Fin a → F)) (t u : ℤ)
    (h : ∀ c j, t ≤ wtG e (e ⟨c,j⟩) → T (b (e ⟨c,j⟩)) ∈ filG e b u) :
    ∀ v ∈ filG e b t, T v ∈ filG e b u := by
  suffices filG e b t ≤ (filG e b u).comap T from fun _ hv => this hv
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,hi,rfl⟩
  obtain ⟨⟨c,j⟩,rfl⟩ := e.surjective i
  exact h c j hi

include step

private theorem powG (s : ℕ) (c : Fin r) (j : Fin (len c)) :
    (E^s).mulVec (b (e ⟨c,j⟩)) =
    if h : j.val+s < len c then b (e ⟨c,⟨j.val+s,h⟩⟩) else 0 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    split
    · rw [step]
      rfl
    · rw [Matrix.mulVec_zero, dite_eq_right (by omega)]

private theorem coordG (s : ℕ) (c : Fin r) (j : Fin (len c)) (h : j.val+s < len c)
    (v : Fin a → F) :
    b.repr ((E^s).mulVec v) (e ⟨c,⟨j.val+s,h⟩⟩) = b.repr v (e ⟨c,j⟩) := by
  suffices (b.coord (e ⟨c,⟨j.val+s,h⟩⟩)).comp (E^s).mulVecLin = b.coord (e ⟨c,j⟩) from
    DFunLike.congr_fun this v
  apply b.ext
  intro i
  obtain ⟨⟨d,k⟩,rfl⟩ := e.surjective i
  rw [LinearMap.comp_apply, Matrix.mulVecLin_apply, powG e b E step]
  by_cases hd : d = c
  · subst d
    split
    · simp [Module.Basis.coord_apply, Finsupp.single_apply, Fin.ext_iff]
    · have hne : k ≠ j := by rintro rfl; omega
      simp [Module.Basis.coord_apply, hne]
  · split <;> simp [Module.Basis.coord_apply, hd]

private theorem lowG (s : ℕ) (c : Fin r) (j : Fin (len c)) (h : j.val < s)
    (v : Fin a → F) :
    b.repr ((E^s).mulVec v) (e ⟨c,j⟩) = 0 := by
  suffices (b.coord (e ⟨c,j⟩)).comp (E^s).mulVecLin = 0 from
    DFunLike.congr_fun this v
  apply b.ext
  intro i
  obtain ⟨⟨d,k⟩,rfl⟩ := e.surjective i
  rw [LinearMap.comp_apply, Matrix.mulVecLin_apply, powG e b E step]
  split
  · rename_i hk
    have hne : (⟨d,⟨k.val+s,hk⟩⟩ : Σ c, Fin (len c)) ≠ ⟨c,j⟩ := by
      intro he
      have := congrArg (fun t : Σ c, Fin (len c) => t.2.val) he
      change k.val+s = j.val at this
      omega
    simp [Module.Basis.coord_apply, e.injective.eq_iff, hne]
  · simp

private theorem commutingG (Z : Matrix (Fin a) (Fin a) F) (hZ : Z*E=E*Z) (t : ℤ) :
    ∀ v ∈ filG e b t, Z.mulVec v ∈ filG e b t := by
  have hc (s : ℕ) (x : Fin a → F) :
      (E^s).mulVec (Z.mulVec x) = Z.mulVec ((E^s).mulVec x) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ((show Commute Z E from hZ).pow_right s).eq]
  apply mapG e b Z.mulVecLin t t
  intro c j hj
  rw [wtE] at hj
  rw [Matrix.mulVecLin_apply, memG]
  intro i
  obtain ⟨⟨d,k⟩,rfl⟩ := e.surjective i
  intro hn
  have h₁ : j.val ≤ k.val := by
    by_contra! h
    have h0 := lowG e b E step j.val d k h (Z.mulVec (b (e ⟨c,⟨0,by omega⟩⟩)))
    rw [hc, powG e b E step, dite_eq_left (by dsimp; omega)] at h0
    exact hn (by simpa using h0)
  have h₂ : len d ≤ k.val + (len c - j.val) := by
    by_contra! h
    apply hn
    rw [← coordG e b E step _ _ _ h, hc, powG e b E step,
      dite_eq_right (by omega), Matrix.mulVec_zero, map_zero, Finsupp.zero_apply]
  rw [wtE]
  omega

private theorem raisesG (s : ℕ) (t u : ℤ) (htu : u = t + 2*s) :
    ∀ v ∈ filG e b t, (E^s).mulVec v ∈ filG e b u := by
  apply mapG e b (E^s).mulVecLin t u
  intro c j hj
  rw [Matrix.mulVecLin_apply, powG e b E step]
  split
  · apply basisG
    rw [wtE] at hj ⊢
    dsimp
    omega
  · exact Submodule.zero_mem _

private theorem kernelG (s : ℕ) (v : Fin a → F) (hv : v ∈ filG e b (-(s:ℤ)))
    (hz : (E^s).mulVec v ∈ filG e b ((s:ℤ)+1)) :
    v ∈ filG e b (-(s:ℤ)+1) := by
  rw [memG] at hv hz ⊢
  intro i
  obtain ⟨⟨c,j⟩,rfl⟩ := e.surjective i
  intro hn
  specialize hv _ hn
  rw [wtE] at hv ⊢
  by_contra! h
  have hjs : j.val + s < len c := by omega
  specialize hz (e ⟨c,⟨j.val+s,hjs⟩⟩) (by rw [coordG e b E step]; exact hn)
  rw [wtE] at hz
  dsimp at hz
  omega

private theorem liftG (s : ℕ) (v : Fin a → F) (hv : v ∈ filG e b s) :
    ∃ x ∈ filG e b (-(s:ℤ)), (E^s).mulVec x - v ∈ filG e b ((s:ℤ)+1) := by
  unfold filG at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,hi,rfl⟩ := hv
    obtain ⟨⟨c,j⟩,rfl⟩ := e.surjective i
    by_cases h : (s:ℤ)+1 ≤ wtG e (e ⟨c,j⟩)
    · refine ⟨0, Submodule.zero_mem _, ?_⟩
      rw [Matrix.mulVec_zero, zero_sub]
      exact Submodule.neg_mem _ (basisG e b h)
    rw [wtE] at hi h
    have hj : s ≤ j.val := by omega
    refine ⟨b (e ⟨c,⟨j.val-s,by omega⟩⟩), basisG e b ?_, ?_⟩
    · rw [wtE]
      dsimp
      omega
    · rw [powG e b E step, dite_eq_left (by dsimp; omega)]
      simp [Nat.sub_add_cancel hj]
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add v w _ _ iv iw =>
    obtain ⟨x,hx,h⟩ := iv
    obtain ⟨y,hy,h'⟩ := iw
    refine ⟨x+y, Submodule.add_mem _ hx hy, ?_⟩
    rw [Matrix.mulVec_add, add_sub_add_comm]
    exact Submodule.add_mem _ h h'
  | smul a v _ iv =>
    obtain ⟨x,hx,h⟩ := iv
    refine ⟨a • x, Submodule.smul_mem _ a hx, ?_⟩
    rw [Matrix.mulVec_smul, ← smul_sub]
    exact Submodule.smul_mem _ a h

private theorem isoG (s : ℕ) :
    let gr := fun t : ℤ => (filG e b t) ⧸
      Submodule.comap (filG e b t).subtype (filG e b (t+1))
    ∃ u : gr (-(s:ℤ)) ≃ₗ[F] gr s, ∀ v : filG e b (-(s:ℤ)), ∃ z : filG e b s,
      z.val = (E^s).mulVec v.val ∧ u (Submodule.Quotient.mk v) = Submodule.Quotient.mk z := by
  intro gr
  let P (t : ℤ) := Submodule.comap (filG e b t).subtype (filG e b (t+1))
  let f : filG e b (-(s:ℤ)) →ₗ[F] filG e b s :=
    (E^s).mulVecLin.restrict (raisesG e b E step s _ _ (by omega))
  have hp : P (-(s:ℤ)) ≤ (P s).comap f := by
    intro v hv
    exact raisesG e b E step s (-(s:ℤ)+1) ((s:ℤ)+1) (by omega) v.val hv
  let g : gr (-(s:ℤ)) →ₗ[F] gr s := (P (-(s:ℤ))).mapQ (P s) f hp
  have eval (x : filG e b (-(s:ℤ))) :
      g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) :=
    Submodule.mapQ_apply _ _ _ x
  have hi : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y
    obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective (P (-(s:ℤ))) y
    rw [eval, Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
    exact kernelG e b E step s v.val v.property
  have hs : Function.Surjective g := by
    intro y
    obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective (P s) y
    obtain ⟨x,hx,h⟩ := liftG e b E step s v.val v.property
    refine ⟨Submodule.Quotient.mk (⟨x,hx⟩ : filG e b (-(s:ℤ))), ?_⟩
    rw [eval, Submodule.Quotient.eq]
    exact h
  exact ⟨LinearEquiv.ofBijective g ⟨hi,hs⟩, fun x => ⟨f x,rfl,eval x⟩⟩

end

theorem grade : ∀ (F:Type*) [Field F] (a r:ℕ) (len:Fin r → ℕ)
 (e:(Σ c:Fin r,Fin (len c)) ≃ Fin a)
 (b:Module.Basis (Fin a) F (Fin a → F)) (E:Matrix (Fin a) (Fin a) F),
 (∀ c,0<len c) →
 (∀ (c:Fin r) (k:Fin (len c)), E.mulVec (b (e ⟨c,k⟩))=
   if h:k.val+1<len c then b (e ⟨c,⟨k.val+1,h⟩⟩) else 0) →
 let w := fun i:Fin a => (1:ℤ)-(len (e.symm i).1:ℤ)+2*(e.symm i).2.val
 let fil := fun k:ℤ => Submodule.span F {v | ∃ i, k≤w i ∧ v=b i}
 let gr := fun k:ℤ => (fil k) ⧸ Submodule.comap (fil k).subtype (fil (k+1))
 (∑ i,w i)=0 ∧
 (∀ (s:ℕ), 0<s → ∃ u:gr (-(s:ℤ)) ≃ₗ[F] gr s,
   ∀ v:fil (-(s:ℤ)), ∃ z:fil s,
     z.val=(E^s).mulVec v.val ∧ u (Submodule.Quotient.mk v)=Submodule.Quotient.mk z) ∧
 (∀ Z:Matrix (Fin a) (Fin a) F, Z*E=E*Z → ∀ k v, v∈fil k → Z.mulVec v∈fil k) := by
  intro F _ a r len e b E _ step w fil gr
  exact ⟨sumG e, fun s _ => isoG e b E step s, commutingG e b E step⟩

end RayJFlag
