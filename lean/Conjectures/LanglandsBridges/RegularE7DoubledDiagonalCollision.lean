import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin

namespace DoubleESeven
open Matrix

variable {E G A : Type} [Field E] [Fintype A] [DecidableEq A]

theorem scalar [Nonempty A] [IsAlgClosed E] (a : G → Matrix A A E)
    (h : ∀ v : A → E, v ≠ 0 → Submodule.span E (Set.range fun g => (a g).mulVec v) = ⊤)
    (M : Matrix A A E) (hc : ∀ g, Commute M (a g)) :
    ∃ x : E, M = x • (1 : Matrix A A E) := by
  obtain ⟨x,hx⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
  obtain ⟨v,hv⟩ := hx.exists_hasEigenvector
  have he : M.mulVec v = x • v := hv.apply_eq_smul
  refine ⟨x, Matrix.toLin'.injective (LinearMap.ext_on (h v hv.2) ?_)⟩
  rintro _ ⟨g,rfl⟩
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
    (hc g).eq, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul,
    Matrix.smul_mulVec, Matrix.one_mulVec]

theorem expand (ad : (A → E) →ₗ[E] Matrix A A E)
    (x : A → E) (i j : A) :
    ad x i j = ∑ a, x a * ad (Pi.single a 1) i j := by
  have h := (Pi.basisFun E A).sum_repr x
  simp only [Pi.basisFun_repr,Pi.basisFun_apply] at h
  simpa only [map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using
    congrArg (fun v => (ad v) i j) h.symm

theorem recoverMatrix (ad : (A → E) →ₗ[E] Matrix A A E) (dual : Matrix A A E →ₗ[E] (A → E))
    (K : Matrix (A × A) (A × A) E)
    (hd : ∀ x, dual (ad x) = x)
    (h₁ : ∀ r s : A, ∃ x, ad x = Matrix.of fun i j => K (i,r) (j,s))
    (h₂ : ∀ i j : A, ∃ x, ad x = Matrix.of fun r s => K (i,r) (j,s)) :
    let Z := fun i j => dual (Matrix.of fun r s => K (i,r) (j,s))
    let W := fun b => Matrix.of fun i j => Z i j b
    K = Matrix.of fun i j => ∑ a, ∑ b, dual (W b) a * ad (Pi.single a 1) i.1 j.1 *
      ad (Pi.single b 1) i.2 j.2 := by
  intro Z W
  have hsub (b : A) : W b ∈ LinearMap.range ad := by
    have aux (X : Matrix A A E) : dual X b = ∑ r, ∑ s, dual (Matrix.single r s 1) b * X r s := by
      have hx : X = ∑ r, ∑ s, (X r s) • Matrix.single r s (1:E) := by
        simp only [Matrix.smul_single,smul_eq_mul,mul_one,← Matrix.matrix_eq_sum_single]
      have he := congrArg (fun B => dual B b) hx
      simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using he
    have hw : W b = ∑ r, ∑ s, dual (Matrix.single r s 1) b • (Matrix.of fun i j => K (i,r) (j,s)) := by
      ext i j
      simp only [W,Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
      exact aux _
    rw [hw]
    exact Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun s _ =>
      Submodule.smul_mem _ _ (show _ ∈ LinearMap.range ad from h₁ r s)
  have inv (X : Matrix A A E) (hX : X ∈ LinearMap.range ad) : ad (dual X) = X := by
    obtain ⟨x,rfl⟩ := hX
    rw [hd]
  ext ⟨i,r⟩ ⟨j,s⟩
  simp only [Matrix.of_apply]
  rw [Finset.sum_comm (f := fun a b => dual (W b) a * ad (Pi.single a 1) i j * ad (Pi.single b 1) r s)]
  simp_rw [← Finset.sum_mul, ← expand, inv _ (hsub _)]
  change K (i,r) (j,s) = ad (Z i j) r s
  exact (congrArg (fun B : Matrix A A E => B r s) (inv _ (h₂ i j))).symm
end DoubleESeven

namespace DoubleESeven

theorem ranks {E : Type} [Field E] (t c : ℕ)
    (H : Type) [AddCommGroup H] [Module E H] [FiniteDimensional E H]
    (P : Type) [AddCommGroup P] [Module E P] [FiniteDimensional E P]
    (hh : Module.finrank E H = (133^2)*t) (hp : Module.finrank E P = 336*t)
    (put : P →ₗ[E] H) :
    let C := Fin c → E
    let EndH := Module.End E H
    ∀ (X O X' O' N D : Type)
          [AddCommGroup X] [Module E X] [AddCommGroup O] [Module E O]
          [AddCommGroup X'] [Module E X'] [AddCommGroup O'] [Module E O']
          [AddCommGroup N] [Module E N] [AddCommGroup D] [Module E D]
          (r f : Bool → ℕ)
          (pure : Bool → H →ₗ[E] C) (gen : Bool → C →ₗ[E] H)
          (bd : ∀ i, C →ₗ[E] (Fin (f i) → E))
          (ret : ∀ i, (Fin (f i) → E) →ₗ[E] H)
          (loc : ∀ i, (Fin (f i) → E) →ₗ[E] H)
          (cost : ∀ i, H →ₗ[E] (Fin (r i) → E))
          (g : Bool → X) (o : Bool → O)
          (kernel base : X × O)
          (classOf : X × O →ₗ[E] EndH)
          (pull : Bool → X →ₗ[E] X') (res : Bool → O →ₗ[E] O')
          (d : N →ₗ[E] X') (j : N →ₗ[E] O')
          (idDiv : D →ₗ[E] X') (cone : D →ₗ[E] N)
          (eval : ∀ i, X' × O' →ₗ[E] (H →ₗ[E] (Fin (r i) → E))),
          (∀ i x, gen i (pure i x) = x) →
          (∀ i, LinearMap.range (pure i) = LinearMap.ker (bd i)) →
          (∀ i, LinearMap.range (bd i) = LinearMap.ker (ret i)) →
          (∀ i, LinearMap.range (ret i) = LinearMap.ker (pure i)) →
          (∀ i, LinearMap.range (loc i) = LinearMap.ker (cost i)) →
          (∀ z, d (cone z) = idDiv z ∧ j (cone z) = 0) →
          (∀ i, ∃ (a : N) (z : D), pull i (g i) = d a + idDiv z ∧
            res i (o i) = j a) →
          (∀ i a, eval i (d a,j a) = 0) →
          (∀ i, (cost i).comp (classOf (g i,o i)) =
            eval i (pull i (g i),res i (o i))) →
          (g true,o true) - (g false,o false) = kernel - base →
          Function.Injective ((classOf (kernel - base)).comp put) →
          336*t ≤ f true + f false ∧
          (133^2 + 138)*t ≤ c ∧ (c ≤ (133^2+134)*t → t = 0) := by
  intro C EndH X O X' O' N D _ _ _ _ _ _ _ _ _ _ _ _ r f pure gen bd ret loc cost
    g o kernel base classOf pull res d j idDiv cone eval hgen h1 h2 h3 hloc hcone
    hgo heval hcost hdiff hinj
  have hdim (i : Bool) : f i + 133^2*t = c := by
    have hpi : Function.Injective (pure i) := Function.LeftInverse.injective (hgen i)
    have hzero : LinearMap.range (ret i) = ⊥ :=
      (h3 i).trans (LinearMap.ker_eq_bot.mpr hpi)
    have htop : LinearMap.ker (ret i) = ⊤ :=
      LinearMap.ker_eq_top.mpr (LinearMap.range_eq_bot.mp hzero)
    have he := (bd i).finrank_range_add_finrank_ker
    rw [h2 i,htop,finrank_top,Module.finrank_fin_fun,← h1 i,
      LinearMap.finrank_range_of_inj hpi,hh] at he
    simpa only [C,Module.finrank_fin_fun] using he
  have hmem (i : Bool) (x : H) : classOf (g i,o i) x ∈ LinearMap.range (loc i) := by
    obtain ⟨a,z,ha,hb⟩ := hgo i
    have he : (cost i).comp (classOf (g i,o i)) = 0 := by
      rw [hcost,ha,hb]
      simpa only [map_add,(hcone z).1,(hcone z).2,add_zero] using heval i (a+cone z)
    rw [hloc,LinearMap.mem_ker]
    exact DFunLike.congr_fun he x
  have hle : LinearMap.range ((classOf (kernel-base)).comp put) ≤
      LinearMap.range (loc true) ⊔ LinearMap.range (loc false) := by
    rintro _ ⟨x,rfl⟩
    rw [← hdiff,map_sub,LinearMap.comp_apply,LinearMap.sub_apply]
    exact Submodule.mem_sup.mpr ⟨_,hmem true (put x),_,
      (LinearMap.range (loc false)).neg_mem (hmem false (put x)),(sub_eq_add_neg _ _).symm⟩
  have hb := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj hinj,hp] at hb
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (loc true)) (LinearMap.range (loc false))
  have hl (i : Bool) : Module.finrank E (LinearMap.range (loc i)) ≤ f i := by
    simpa only [Module.finrank_fin_fun] using (loc i).finrank_range_le
  have hlt := hl true
  have hlf := hl false
  have ht := hdim true
  have hf := hdim false
  norm_num at ht hf ⊢
  omega
end DoubleESeven

namespace DoubleESeven
theorem slots {T : Type} [AddCommGroup T] :
      let idx := Fin 8 × Fin 8
      let Cell := idx × idx
      let Slot := Bool × Fin 8 × Fin 7 × Fin 3
      let nextJ := fun (i : Fin 8) (j : Fin 7) =>
        (⟨(i.val+j.val+1) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8)
      let step := fun (j : Fin 7) (d : Fin 3) =>
        (⟨(j.val+d.val+1) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7)
      let pick := fun s : Slot =>
        let i := s.2.1
        let a := nextJ i s.2.2.1
        let b := nextJ i (step s.2.2.1 s.2.2.2)
        if s.1 then ((i,a),(i,b)) else ((a,i),(b,i))
      let sparse := fun (v : Slot → T) (p : Cell) =>
        ∑ s : Slot, if pick s = p then v s else 0
      let good := fun p : Cell => p.1.1 ≠ p.2.2 ∧ p.1.2 ≠ p.2.1
      ∀ (v : Slot → T) (s : Slot),
        ∃ p : Cell, good p ∧ sparse v p = 0 ∧
          sparse v ((p.2.1,p.1.2),(p.1.1,p.2.2)) +
          sparse v ((p.1.1,p.2.2),(p.2.1,p.1.2)) = v s := by
  intro idx Cell Slot nextJ step pick sparse good v
  have hj (i : Fin 8) : Function.Injective (nextJ i) := by
    intro x y h
    simp only [nextJ,Fin.ext_iff] at h
    omega
  have hi (i : Fin 8) (j : Fin 7) : nextJ i j ≠ i := by
    simp only [nextJ,ne_eq,Fin.ext_iff]
    omega
  have hs (j : Fin 7) : Function.Injective (step j) := by
    intro d e h
    simp only [step,Fin.ext_iff] at h
    omega
  have hd (i : Fin 8) (j : Fin 7) (d : Fin 3) : nextJ i j ≠ nextJ i (step j d) := by
    intro he
    have h := hj i he
    simp only [step,Fin.ext_iff] at h
    omega
  have hr (i : Fin 8) (j l : Fin 7) (d e : Fin 3)
      (h : nextJ i j = nextJ i (step l e))
      (h' : nextJ i (step j d) = nextJ i l) : False := by
    have hx := hj i h
    have hy := hj i h'
    simp only [step,Fin.ext_iff] at hx hy
    omega
  have hinj : Function.Injective pick := by
    rintro ⟨s,i,j,d⟩ ⟨t,k,l,e⟩ h
    cases s <;> cases t <;>
      simp only [pick,Bool.false_eq_true,ite_false,ite_true,Prod.mk.injEq] at h
    · obtain ⟨⟨h,rfl⟩,h',_⟩ := h
      obtain rfl := hj i h
      obtain rfl := hs j (hj i h')
      rfl
    · exact (hd i j d (h.1.1.trans h.2.1.symm)).elim
    · exact (hd i j d (h.1.2.trans h.2.2.symm)).elim
    · obtain ⟨⟨rfl,h⟩,_,h'⟩ := h
      obtain rfl := hj i h
      obtain rfl := hs j (hj i h')
      rfl
  have hrev (s t : Slot) : pick s ≠ (pick t).swap := by
    obtain ⟨s,i,j,d⟩ := s
    obtain ⟨t,k,l,e⟩ := t
    intro h
    cases s <;> cases t <;>
      simp only [pick,Bool.false_eq_true,ite_false,ite_true,Prod.swap_prod_mk,Prod.mk.injEq] at h
    · obtain ⟨⟨h,rfl⟩,h',_⟩ := h
      exact hr i j l d e h h'
    · exact hd i j d (h.1.1.trans h.2.1.symm)
    · exact hd i j d (h.1.2.trans h.2.2.symm)
    · obtain ⟨⟨rfl,h⟩,_,h'⟩ := h
      exact hr i j l d e h h'
  have hhit (s : Slot) : sparse v (pick s) = v s := by
    unfold sparse
    rw [Finset.sum_eq_single s]
    · exact ite_eq_left rfl
    · exact fun t _ h => ite_eq_right (fun he : pick t = pick s => h (hinj he))
    · simp
  have hmiss (s : Slot) : sparse v (pick s).swap = 0 :=
    Finset.sum_eq_zero fun t _ => ite_eq_right (hrev t s)
  intro s
  refine ⟨(pick s).swap,?_,hmiss s,?_⟩
  · obtain ⟨s,i,j,d⟩ := s
    cases s <;> simp [good,pick,hi,fun j => (hi i j).symm]
  · have ht := hhit s
    have hz := hmiss s
    obtain ⟨s,i,j,d⟩ := s
    cases s
    · exact (congrArg₂ (· + ·) ht hz).trans (add_zero _)
    · exact (congrArg₂ (· + ·) hz ht).trans (zero_add _)
end DoubleESeven

set_option maxHeartbeats 1800000 in

theorem Conjectures.LanglandsBridges.RegularE7DoubledDiagonalCollision : (by
  classical
  exact
    ∀ (E G : Type) [Field E] [CharZero E] [IsAlgClosed E] [Group G]
      (t c : ℕ),
      let A := Fin 133
      let V := A → E
      let T := Fin t → E
      let H := A × A → T
      let C := Fin c → E
      let M := Matrix A A E
      let Q := Matrix (A × A) (A × A) E
      let EndH := Module.End E H
      let idx := Fin 8 × Fin 8
      let Cell := idx × idx
      let Slot := Bool × Fin 8 × Fin 7 × Fin 3
      let nextJ := fun (i : Fin 8) (j : Fin 7) =>
        (⟨(i.val+j.val+1) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8)
      let step := fun (j : Fin 7) (d : Fin 3) =>
        (⟨(j.val+d.val+1) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7)
      let pick := fun s : Slot =>
        let i := s.2.1
        let a := nextJ i s.2.2.1
        let b := nextJ i (step s.2.2.1 s.2.2.2)
        if s.1 then ((i,a),(i,b)) else ((a,i),(b,i))
      let sparse := fun (v : Slot → T) (p : Cell) =>
        ∑ s : Slot, if pick s = p then v s else 0
      let good := fun p : Cell => p.1.1 ≠ p.2.2 ∧ p.1.2 ≠ p.2.1
      ∀ (act : G →* M)
        (ad : V →ₗ[E] M) (dual : M →ₗ[E] V)
        (K : Q) (lead : Q →ₗ[E] E) (cas : Q →ₗ[E] EndH)
        (put : (Slot → T) →ₗ[E] H)
        (read : H →ₗ[E] (Cell → T)),
        let e := fun i : A => (Pi.single i (1:E) : V)
        let bracket := fun x y : V => (ad x).mulVec y
        let der := fun a : M => ∀ x y : V, a.mulVec (bracket x y) =
          bracket (a.mulVec x) y + bracket x (a.mulVec y)
        let one := fun (q : Q) (i j : A) =>
          (Matrix.of fun a b : A => q (a,i) (b,j))
        let two := fun (q : Q) (i j : A) =>
          (Matrix.of fun a b : A => q (i,a) (j,b))
        let recover := fun q : Q => Matrix.of fun a b : A =>
          dual (Matrix.of fun i j : A => dual (two q i j) b) a
        let mix := fun w : M => Matrix.of fun i j : A × A =>
          ∑ a : A, ∑ b : A, w a b * ad (e a) i.1 j.1 * ad (e b) i.2 j.2
        let square := fun g : G => Matrix.of fun i j : A × A =>
          act g i.1 j.1 * act g i.2 j.2
        (∀ v : V, v ≠ 0 →
          Submodule.span E (Set.range fun g => (act g).mulVec v) = ⊤) →
        (∀ x, dual (ad x) = x) →
        (∀ a : M, der a → ∃ x, ad x = a) →
        (∀ i j, der (one K i j) ∧ der (two K i j)) →
        (∀ g, Commute K (square g)) →
        (∀ q : Q, (∀ g, Commute q (square g)) → ∀ g, Commute (recover q) (act g)) →
        lead (mix 1) = 2 → lead K = 2*2^2 + 64 →
        (∀ v, read (put v) = sparse v) →
        (∀ v p, good p →
          read (cas (mix 1) (put v)) p =
            sparse v ((p.2.1,p.1.2),(p.1.1,p.2.2)) +
            sparse v ((p.1.1,p.2.2),(p.2.1,p.1.2))) →
        ∀ (X O X' O' N D : Type)
          [AddCommGroup X] [Module E X] [AddCommGroup O] [Module E O]
          [AddCommGroup X'] [Module E X'] [AddCommGroup O'] [Module E O']
          [AddCommGroup N] [Module E N] [AddCommGroup D] [Module E D]
          (r f : Bool → ℕ)
          (pure : Bool → H →ₗ[E] C) (gen : Bool → C →ₗ[E] H)
          (bd : ∀ i, C →ₗ[E] (Fin (f i) → E))
          (ret : ∀ i, (Fin (f i) → E) →ₗ[E] H)
          (loc : ∀ i, (Fin (f i) → E) →ₗ[E] H)
          (cost : ∀ i, H →ₗ[E] (Fin (r i) → E))
          (g : Bool → X) (o : Bool → O)
          (kernel base : X × O)
          (classOf : X × O →ₗ[E] EndH)
          (pull : Bool → X →ₗ[E] X') (res : Bool → O →ₗ[E] O')
          (d : N →ₗ[E] X') (j : N →ₗ[E] O')
          (idDiv : D →ₗ[E] X') (cone : D →ₗ[E] N)
          (eval : ∀ i, X' × O' →ₗ[E] (H →ₗ[E] (Fin (r i) → E)))
          (old : Module.End E T),
          (∀ i x, gen i (pure i x) = x) →
          (∀ i, LinearMap.range (pure i) = LinearMap.ker (bd i)) →
          (∀ i, LinearMap.range (bd i) = LinearMap.ker (ret i)) →
          (∀ i, LinearMap.range (ret i) = LinearMap.ker (pure i)) →
          (∀ i, LinearMap.range (loc i) = LinearMap.ker (cost i)) →
          (∀ z, d (cone z) = idDiv z ∧ j (cone z) = 0) →
          (∀ i, ∃ (a : N) (z : D), pull i (g i) = d a + idDiv z ∧
            res i (o i) = j a) →
          (∀ i a, eval i (d a,j a) = 0) →
          (∀ i, (cost i).comp (classOf (g i,o i)) =
            eval i (pull i (g i),res i (o i))) →
          (g true,o true) - (g false,o false) = kernel - base →
          classOf kernel = (3:E) • cas K →
          (∀ v p, read (classOf base (put v)) p = old (sparse v p)) →
          (recover K = (36:E) • (1 : M)) ∧ K = mix (recover K) ∧
          Function.Injective ((classOf (kernel - base)).comp put) ∧
          336*t ≤ f true + f false ∧
          (133^2 + 138)*t ≤ c ∧ (c ≤ (133^2+134)*t → t = 0)) := by
  classical
  intro E G _ _ _ _ t c A V T H C M Q EndH idx Cell Slot nextJ step pick sparse good
    act ad dual K lead cas put read e bracket der one two recover mix square
    hspan hdual hder hk hcom hrec hl hlk hread hcas
    X O X' O' N D _ _ _ _ _ _ _ _ _ _ _ _
    r f pure gen bd ret loc cost g o kernel base classOf pull res d j idDiv cone eval old
    hgen hbd hret hpure hcost hcone hdiag heval he hg hker hbase
  have hK : K = mix (recover K) :=
    DoubleESeven.recoverMatrix ad dual K hdual
      (fun i j => hder _ (hk i j).1) (fun i j => hder _ (hk i j).2)
  have hmix (x : E) : mix (x • (1:M)) = x • mix 1 := by
    ext i j
    dsimp [mix]
    have sc (i j : A) : (x • (1:M)) i j = x * (1:M) i j := rfl
    simp only [sc,Finset.mul_sum,mul_assoc]
  obtain ⟨s,hs⟩ := DoubleESeven.scalar (fun g => act g) hspan _ (hrec K hcom)
  have hs' : s = 36 := by
    rw [hK,hs,hmix,map_smul,hl,smul_eq_mul] at hlk
    apply (mul_right_cancel₀ (by norm_num : (2:E) ≠ 0))
    rw [hlk]
    norm_num
  subst s
  have hid : K = (36:E) • mix 1 := hK.trans ((congrArg mix hs).trans (hmix 36))
  have hinj : Function.Injective ((classOf (kernel-base)).comp put) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    change classOf (kernel-base) (put v) = 0 at hv
    funext s
    obtain ⟨p,hp,hz,hsum⟩ := DoubleESeven.slots v s
    change sparse v p = 0 at hz
    have hh : read (cas (mix 1) (put v)) p = v s := (hcas v p hp).trans hsum
    rw [map_sub,hker,hid,map_smul] at hv
    change (3:E) • (36:E) • cas (mix 1) (put v) - classOf base (put v) = 0 at hv
    have hr := congrArg (fun z : H => read z p) hv
    simp only [map_sub,map_smul,Pi.smul_apply,Pi.sub_apply,hh,hbase,hz,map_zero,Pi.zero_apply,sub_zero] at hr
    exact (smul_eq_zero.mp ((smul_eq_zero.mp hr).resolve_left
      (by norm_num : (3:E) ≠ 0))).resolve_left (by norm_num : (36:E) ≠ 0)
  have hh : Module.finrank E H = (133^2)*t := by
    unfold H A T
    simp [Module.finrank_pi_fintype]
  have hp : Module.finrank E (Slot → T) = 336*t := by
    unfold Slot T
    simp [Module.finrank_pi_fintype]
  refine ⟨hs,hK,hinj,?_⟩
  exact DoubleESeven.ranks t c H (Slot → T) hh hp put X O X' O' N D
    r f pure gen bd ret loc cost g o kernel base classOf pull res d j idDiv cone eval
    hgen hbd hret hpure hcost hcone hdiag heval he hg hinj
