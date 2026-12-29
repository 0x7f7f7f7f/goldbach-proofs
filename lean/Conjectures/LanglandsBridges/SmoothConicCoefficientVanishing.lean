import Mathlib

namespace ConicVanish

open Module

variable {G k : Type} [Group G] [Field k] {X Y : G → k}

def C (X : G → k) : Prop :=
  ∃ (m : ℕ) (ρ : G →* Matrix (Fin m) (Fin m) k), ∀ g, X g = (ρ g).trace

def rev (X : G → k) := fun g => X g⁻¹

def standard (X : G → k) := fun g => (2 : k) * (X g ^ 3 - X (g ^ 3)) / 3

section Basic

variable {M N P : Type} [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    [AddCommGroup N] [Module k N] [FiniteDimensional k N]
    [AddCommGroup P] [Module k P] [FiniteDimensional k P]

lemma ofRep (ρ : Representation k G M) : C ρ.character := by
  let b := Module.finBasis k M
  refine ⟨_,(LinearMap.toMatrixAlgEquiv b).toAlgHom.toMonoidHom.comp ρ, fun g => ?_⟩
  exact LinearMap.trace_eq_matrix_trace k b (ρ g)

noncomputable def toRep {ι : Type} [Fintype ι] [DecidableEq ι]
    (r : G →* Matrix ι ι k) : Representation k G (ι → k) :=
  (Matrix.toLinAlgEquiv (Pi.basisFun k ι)).toAlgHom.toMonoidHom.comp r

lemma toRep_trace {ι : Type} [Fintype ι] [DecidableEq ι]
    (r : G →* Matrix ι ι k) (g : G) : (toRep r).character g = (r g).trace := by
  let b := Pi.basisFun k ι
  rw [Representation.character, LinearMap.trace_eq_matrix_trace k b]
  exact congrArg Matrix.trace ((Matrix.toLinAlgEquiv b).symm_apply_apply (r g))

lemma C.realize (h : C X) : ∃ (m : ℕ) (ρ : Representation k G (Fin m → k)), X = ρ.character := by
  obtain ⟨m,r,hr⟩ := h
  exact ⟨m,toRep r,funext fun g => (hr g).trans (toRep_trace r g).symm⟩

lemma zero : C (0 : G → k) := ⟨0,1,fun g => by simp [Matrix.trace]⟩
lemma one : C (1 : G → k) := ⟨1,1,fun g => by simp⟩

lemma C.add (h : C X) (h' : C Y) : C (X+Y) := by
  obtain ⟨_,ρ,rfl⟩ := h.realize
  obtain ⟨_,σ,rfl⟩ := h'.realize
  let T : Representation k G _ :=
    { toFun := fun g => (ρ g).prodMap (σ g)
      map_one' := by simp
      map_mul' := fun g h => by rw [map_mul,map_mul,LinearMap.prodMap_mul] }
  have e : ρ.character + σ.character = T.character :=
    funext fun g => (LinearMap.trace_prodMap' (ρ g) (σ g)).symm
  rw [e]
  exact ofRep _

lemma C.mul (h : C X) (h' : C Y) : C (X*Y) := by
  obtain ⟨_,ρ,rfl⟩ := h.realize
  obtain ⟨_,σ,rfl⟩ := h'.realize
  rw [← Representation.char_tensor]
  exact ofRep _

lemma C.pow (h : C X) (n : ℕ) : C (X^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma C.scale (h : C X) (n : ℕ) : C (n • X) := by
  induction n with
  | zero => rw [zero_smul]; exact zero
  | succ n ih => rw [succ_nsmul]; exact ih.add h

lemma C.rev (h : C X) : C (ConicVanish.rev X) := by
  obtain ⟨_,ρ,rfl⟩ := h.realize
  have e : ConicVanish.rev ρ.character = ρ.dual.character := funext fun g => (ρ.char_dual g).symm
  rw [e]
  exact ofRep _

lemma exactTrace (ρ : Representation k G M) (σ : Representation k G N)
    (τ : Representation k G P) (i : M →ₗ[k] N) (p : N →ₗ[k] P)
    (hi : Function.Injective i) (hp : Function.Surjective p) (h : i.range = p.ker)
    (ei : ∀ g m, i (ρ g m) = σ g (i m)) (ep : ∀ g u, p (σ g u) = τ g (p u)) :
    σ.character = ρ.character + τ.character := by
  obtain ⟨s,hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  obtain ⟨t,ht⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have si (m) : t (i m) = m := LinearMap.congr_fun ht m
  have sp (u) : p (s u) = u := LinearMap.congr_fun hs u
  let r := t.comp (LinearMap.id - s.comp p)
  have ri (m) : r (i m) = m := by
    have h0 : p (i m) = 0 := LinearMap.mem_ker.mp (h ▸ (show i m ∈ i.range from ⟨m,rfl⟩))
    simp [r,h0,si]
  have hsum : i.comp r + s.comp p = LinearMap.id := by
    apply LinearMap.ext
    intro v
    have hm : v - s (p v) ∈ i.range := by rw [h,LinearMap.mem_ker,map_sub,sp,sub_self]
    obtain ⟨u,hu⟩ := hm
    change i (t (v - s (p v))) + s (p v) = v
    rw [← hu,si,hu,sub_add_cancel]
  funext g
  have he : σ g = i.comp (r.comp (σ g)) + s.comp (p.comp (σ g)) := by
    exact (LinearMap.ext fun v => LinearMap.congr_fun hsum (σ g v)).symm
  have h₁ : (r.comp (σ g)).comp i = ρ g :=
    LinearMap.ext fun m => by simp only [LinearMap.comp_apply,← ei, ri]
  have h₂ : (p.comp (σ g)).comp s = τ g :=
    LinearMap.ext fun m => by simp only [LinearMap.comp_apply,ep,sp]
  rw [Pi.add_apply,Representation.character,he,map_add,
    LinearMap.trace_comp_comm', LinearMap.trace_comp_comm' (p.comp (σ g)) s,h₁,h₂]
  rfl

end Basic

section Fixed
variable {M : Type} [AddCommGroup M] [Module k M] [FiniteDimensional k M]

lemma subChar (ρ : Representation k G M) (v : M) (hv : v ≠ 0) (e : ∀ g, ρ g v = v) :
    C (ρ.character - 1) := by
  let i : k →ₗ[k] M := (LinearMap.id : k →ₗ[k] k).smulRight v
  have h : Function.Injective i := smul_left_injective k hv
  have he (g : G) (x : k) : i (Representation.trivial k G k g x) = ρ g (i x) := by
    change x • v = ρ g (x • v)
    rw [map_smul,e]
  have hs (g : G) : i.range ≤ i.range.comap (ρ g) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,he g x⟩
  have ht : (Representation.trivial k G k).character = 1 := by
    funext g
    change LinearMap.trace k k 1 = 1
    rw [LinearMap.trace_one,finrank_self,Nat.cast_one]
  have hc := exactTrace _ ρ (ρ.quotient _ hs) i i.range.mkQ h i.range.mkQ_surjective
    (Submodule.ker_mkQ _).symm he (fun _ _ => rfl)
  rw [hc,ht,add_sub_cancel_left]
  exact ofRep _

lemma subDual (ρ : Representation k G M) [Nontrivial M] :
    C (ρ.character * rev ρ.character - 1) := by
  have e : ρ.character * rev ρ.character = (ρ.linHom ρ).character := by
    funext g
    rw [Pi.mul_apply,Representation.char_linHom,mul_comm]
    rfl
  rw [e]
  apply subChar _ (1 : Module.End k M) one_ne_zero
  intro g
  rw [Representation.linHom_apply]
  change ρ g * (1 * ρ g⁻¹) = 1
  rw [one_mul,← map_mul,mul_inv_cancel,map_one]

end Fixed

section Generation

variable {M N : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (ρ : Representation k G M) (σ : Representation k G N)

def linear (f : M →ₗ[k] N) := ∀ g x, f (ρ g x) = σ g (f x)

def covers := ∀ W : Submodule k N, (∀ f, linear ρ σ f → ∀ x, f x ∈ W) → W = ⊤

def stable (U : Submodule k M) := ∀ g, U ≤ U.comap (ρ g)

def cut (U : Submodule k M) : Submodule k N :=
  ⨆ f : {f : M →ₗ[k] N // linear ρ σ f}, U.map f.val

variable {ρ σ}

lemma inCut {U : Submodule k M} (h : M →ₗ[k] N) (hh : linear ρ σ h) {x : M} (hx : x ∈ U) :
    h x ∈ cut ρ σ U :=
  Submodule.mem_iSup_of_mem (⟨h,hh⟩ : {f : M →ₗ[k] N // linear ρ σ f})
    (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)

lemma stableCut {U : Submodule k M} (hU : stable ρ U) :
    stable σ (cut ρ σ U) := by
  intro g
  apply iSup_le
  intro f y hy
  obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hy
  change σ g (f.val x) ∈ cut ρ σ U
  rw [← f.property g x]
  exact inCut _ f.property (hU g hx)

lemma coverCut {U : Submodule k M} (hU : stable ρ U) :
    covers (ρ.subrepresentation U hU)
      (σ.subrepresentation (cut ρ σ U) (stableCut hU)) := by
  intro W hW
  have h : cut ρ σ U ≤ W.map (cut ρ σ U).subtype := by
    apply iSup_le
    intro f y hy
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hy
    let g : ↥U →ₗ[k] ↥(cut ρ σ U) := (f.val.comp U.subtype).codRestrict _
      (fun z => inCut f.val f.property z.property)
    have hg : linear (ρ.subrepresentation U hU)
        (σ.subrepresentation (cut ρ σ U) (stableCut hU)) g :=
      fun t z => Subtype.ext (f.property t z.val)
    exact Submodule.mem_map.mpr ⟨_,hW _ hg ⟨x,hx⟩,rfl⟩
  apply top_unique
  intro y _
  obtain ⟨z,hz,e⟩ := Submodule.mem_map.mp (h y.property)
  exact (show z = y from Subtype.ext e) ▸ hz

lemma coverQ (h : covers ρ σ) {W : Submodule k N} (hW : stable σ W) :
    covers ρ (σ.quotient W hW) := by
  intro U hU
  have e : U.comap W.mkQ = ⊤ := h _ fun f hf x =>
    hU (W.mkQ.comp f) (fun g z => by rw [LinearMap.comp_apply,hf]; rfl) x
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩ := W.mkQ_surjective y
  exact (show x ∈ U.comap W.mkQ by rw [e]; trivial)

lemma coverCutQ (h : covers ρ σ) {U : Submodule k M} (hU : stable ρ U) :
    covers (ρ.quotient U hU) (σ.quotient (cut ρ σ U) (stableCut hU)) := by
  let W := cut ρ σ U
  intro L hL
  have e : L.comap W.mkQ = ⊤ := by
    apply h
    intro f hf x
    let g := U.mapQ W f (fun _ hx => inCut f hf hx)
    have hg : linear (ρ.quotient U hU) (σ.quotient W (stableCut hU)) g := by
      intro t v
      obtain ⟨z,rfl⟩ := U.mkQ_surjective v
      exact congrArg W.mkQ (hf t z)
    exact hL g hg (U.mkQ x)
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩ := W.mkQ_surjective y
  exact (show x ∈ L.comap W.mkQ by rw [e]; trivial)

variable [FiniteDimensional k M]

def simple (ρ : Representation k G M) :=
  ∀ U : Submodule k M, stable ρ U → U = ⊥ ∨ U = ⊤

lemma copies (hs : simple ρ) (d : ℕ) :
    ∀ (T : Type) [AddCommGroup T] [Module k T] [FiniteDimensional k T]
      (τ : Representation k G T), covers ρ τ → finrank k T = d →
      ∃ m : ℕ, τ.character = m • ρ.character ∧ finrank k T = finrank k M * m := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro T _ _ _ τ h hd
    by_cases hbot : (⊥ : Submodule k T) = ⊤
    · have ht : Subsingleton T := ⟨fun x y => sub_eq_zero.mp
        ((show x-y ∈ (⊥ : Submodule k T) by rw [hbot];trivial))⟩
      refine ⟨0,?_,by rw [mul_zero]; exact Module.finrank_zero_of_subsingleton⟩
      rw [zero_smul]
      funext g
      rw [Representation.character, Subsingleton.elim (τ g) 0,map_zero]
      rfl
    have hh : ∃ f, linear ρ τ f ∧ ∃ v : M, f v ≠ 0 := by
      by_contra! hn
      exact hbot (h _ fun f hf x => hn f hf x)
    obtain ⟨f,hf,v,hv⟩ := hh
    have hi : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot]
      apply (hs f.ker ?_).resolve_right
      · intro e
        exact hv (LinearMap.mem_ker.mp (show v ∈ f.ker by rw [e];trivial))
      · intro g x hx
        change f (ρ g x) = 0
        rw [hf,LinearMap.mem_ker.mp hx,map_zero]
    have hw : stable τ f.range := by
      intro g y hy
      obtain ⟨x,rfl⟩ := hy
      exact ⟨_,hf g x⟩
    have hdim := f.range.finrank_quotient_add_finrank
    rw [LinearMap.finrank_range_of_inj hi] at hdim
    have hp : 0 < finrank k M := Module.finrank_pos_iff.mpr
      ⟨v,0,fun e => hv (by rw [e,map_zero])⟩
    have lt : finrank k (T ⧸ f.range) < d := by omega
    obtain ⟨m,he,hm⟩ := ih _ lt _ (τ.quotient _ hw) (coverQ h hw) rfl
    refine ⟨m+1,?_,?_⟩
    · rw [exactTrace ρ τ (τ.quotient _ hw) f f.range.mkQ hi f.range.mkQ_surjective
        (Submodule.ker_mkQ _).symm hf (fun _ _ => rfl),he,succ_nsmul,add_comm]
    · rw [mul_add,mul_one,← hm]
      exact hdim.symm

def portion (X : G → k) (a t : ℕ) : Prop :=
  ∃ (Y Z : G → k) (m : ℕ), C Y ∧ C Z ∧ C (Y * rev Y - 1) ∧ X = m • Y + Z ∧ t ≤ a*m

lemma combine {a b t u : ℕ} (ha : 0 < a) (hle : a*u ≤ b*t) (hY : C Y)
    (hX : portion X a t) : portion (X+Y) (a+b) (t+u) := by
  obtain ⟨A,B,m,hA,hB,hC,rfl,hm⟩ := hX
  refine ⟨A,B+Y,m,hA,hB.add hY,hC,add_assoc _ _ _,?_⟩
  rw [add_mul]
  apply Nat.add_le_add hm
  apply Nat.le_of_mul_le_mul_left _ ha
  exact hle.trans ((Nat.mul_le_mul_left b hm).trans (by rw [mul_left_comm]))

lemma portionInd (a : ℕ) :
    ∀ (M N : Type) [AddCommGroup M] [Module k M] [FiniteDimensional k M]
      [AddCommGroup N] [Module k N] [FiniteDimensional k N]
      (ρ : Representation k G M) (σ : Representation k G N),
      covers ρ σ → finrank k M = a → 0 < finrank k M → 0 < finrank k N →
      portion σ.character (finrank k M) (finrank k N) := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro B T _ _ _ _ _ _ β τ h he hb ht
    by_cases hs : simple β
    · have hn : Nontrivial B := Module.finrank_pos_iff.mp hb
      obtain ⟨m,hm,hd⟩ := copies hs _ T τ h rfl
      exact ⟨_,0,m,ofRep β,zero,subDual β,hm.trans (add_zero _).symm,hd.le⟩
    unfold simple at hs
    push Not at hs
    obtain ⟨U,hU,hu,hu'⟩ := hs
    let W := cut β τ U
    have hw : stable τ W := stableCut hU
    have hsplit := exactTrace (τ.subrepresentation W hw) τ
      (τ.quotient W hw) W.subtype W.mkQ W.subtype_injective W.mkQ_surjective
      (by rw [Submodule.range_subtype, Submodule.ker_mkQ]) (fun _ _ => rfl) (fun _ _ => rfl)
    have ha₁ : 0 < finrank k U :=
      Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hu)
    have ha₂ := Submodule.finrank_lt_finrank_of_lt
      (show U < ⊤ from lt_top_iff_ne_top.mpr hu')
    rw [finrank_top] at ha₂
    have huq := U.finrank_quotient_add_finrank
    have hwq := W.finrank_quotient_add_finrank
    rw [hsplit, ← huq, ← hwq, add_comm (finrank k (B ⧸ U)), add_comm (finrank k (T ⧸ W))]
    rcases le_total (finrank k U * finrank k (T ⧸ W)) (finrank k (B ⧸ U) * finrank k W)
      with hle | hle
    · have pos : 0 < finrank k W := by
        by_contra! e
        have hpos : 0 < finrank k (T ⧸ W) := by omega
        have hp := Nat.mul_pos ha₁ hpos
        rw [show finrank k W = 0 by omega,mul_zero] at hle
        omega
      apply combine ha₁ hle (ofRep _)
      exact ih _ (by omega : finrank k U < a) _ _ _ _ (coverCut hU) rfl ha₁ pos
    · have hpos : 0 < finrank k (B ⧸ U) := by omega
      have pos : 0 < finrank k (T ⧸ W) := by
        by_contra! e
        have hp := Nat.mul_pos hpos (show 0 < finrank k W by omega)
        rw [show finrank k (T ⧸ W) = 0 by omega,mul_zero] at hle
        omega
      rw [add_comm,add_comm (finrank k U),add_comm (finrank k W)]
      apply combine hpos hle (ofRep _)
      exact ih _ (by omega : finrank k (B ⧸ U) < a) _ _ _ _ (coverCutQ h hU) rfl hpos pos

lemma representationPortion (ρ : Representation k G M) (hp : 0 < finrank k M) :
    portion ρ.character (finrank k (Submodule.span k (Set.range ρ))) (finrank k M) := by
  let N := Submodule.span k (Set.range ρ)
  let L : Representation k G (Module.End k M) :=
    (Algebra.lmul k (Module.End k M)).toMonoidHom.comp ρ
  have hN : stable L N := by
    intro g
    apply Submodule.span_le.mpr
    rintro _ ⟨h,rfl⟩
    exact Submodule.subset_span ⟨g*h,map_mul ρ g h⟩
  let β := L.subrepresentation N hN
  have h1 : (1 : Module.End k M) ∈ N := Submodule.subset_span ⟨1,map_one ρ⟩
  have gen : covers β ρ := by
    intro W hW
    apply top_unique
    intro x _
    let e : N →ₗ[k] M := (LinearMap.applyₗ (R := k) (M₂ := M) x).comp N.subtype
    have hc : linear β ρ e := fun _ _ => rfl
    exact hW e hc ⟨1,h1⟩
  have : Nontrivial M := Module.finrank_pos_iff.mp hp
  have hn : Nontrivial ↥N := ⟨⟨1,h1⟩,0,fun eq => one_ne_zero (congrArg Subtype.val eq)⟩
  exact portionInd _ _ _ _ _ gen rfl (Module.finrank_pos_iff.mpr hn) hp

end Generation

section Powers
open Finset

abbrev Index := Fin 26
abbrev Mat (k : Type) := Matrix Index Index k
abbrev Word (n : ℕ) := Fin n → Index
abbrev Count (n : ℕ) := Index × Index → Fin (n+1)

variable (R : G →* Mat k) (n : ℕ)

def power : G →* Matrix (Word n) (Word n) k where
  toFun g := Matrix.of fun i j => ∏ l : Fin n, R g (i l) (j l)
  map_one' := by
    ext i j
    rw [Matrix.of_apply,map_one,Matrix.one_apply]
    by_cases e : i = j
    · subst j
      simp
    · rw [ite_eq_right e]
      obtain ⟨l,hl⟩ := Function.ne_iff.mp e
      exact Finset.prod_eq_zero (mem_univ l) (by rw [Matrix.one_apply,ite_eq_right hl])
  map_mul' := by
    intro g h
    ext i j
    simp only [map_mul,Matrix.mul_apply,Matrix.of_apply]
    rw [Fintype.prod_sum (fun l a => R g (i l) a * R h a (j l))]
    apply sum_congr rfl
    intro u _
    exact Finset.prod_mul_distrib

lemma charPower :
    (toRep (power R n)).character = (fun g => (R g).trace)^n := by
  funext g
  rw [toRep_trace,Pi.pow_apply]
  change (∑ i : Word n, ∏ l : Fin n, R g (i l) (i l)) = _
  rw [← Fintype.prod_sum (fun (_ : Fin n) (i : Index) => R g i i),prod_const,card_univ,Fintype.card_fin]
  rfl

def counts (i j : Word n) : Count n := fun a =>
  ⟨(univ.filter (fun l : Fin n => (i l,j l) = a)).card,
    Nat.lt_succ_of_le (by simpa using (Finset.card_filter_le univ
      (fun l : Fin n => (i l,j l) = a)))⟩

lemma powerSpan :
    finrank k (Submodule.span k (Set.range (toRep (power R n)))) ≤ (n+1)^676 := by
  let A : Count n → Matrix (Word n) (Word n) k :=
    fun a => Matrix.of fun i j => if a = counts n i j then 1 else 0
  let v (g : G) (a : Count n) := ∏ p, (R g p.1 p.2) ^ (a p).val
  have expand (g : G) : power R n g = ∑ a, v g a • A a := by
    ext i j
    rw [Matrix.sum_apply,Finset.sum_eq_single (counts n i j)]
    · simp only [Matrix.smul_apply,A,Matrix.of_apply,ite_true,smul_eq_mul,mul_one]
      change (∏ l, R g (i l) (j l)) = ∏ p, _ ^ _
      rw [← prod_fiberwise univ (fun l => (i l,j l)) (fun l => R g (i l) (j l))]
      refine prod_congr rfl ?_
      intro p _
      change _ = (R g p.1 p.2) ^ (univ.filter (fun l => (i l,j l) = p)).card
      rw [← Finset.prod_const]
      apply prod_congr rfl
      intro l hl
      rw [← (mem_filter.mp hl).2]
    · intro a _ h
      simp [A,h]
    · simp
  let B := Matrix.toLinAlgEquiv (Pi.basisFun k (Word n))
  have hl : Submodule.span k (Set.range (toRep (power R n))) ≤
      Submodule.span k (Set.range (fun a => B (A a))) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    change B (power R n g) ∈ Submodule.span k _
    rw [expand,map_sum]
    apply Submodule.sum_mem
    intro a _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,rfl⟩)
  have hh := (Submodule.finrank_mono hl).trans
    (finrank_range_le_card (R := k) (fun a => B (A a)))
  simpa [Count,Fintype.card_fun,Index] using hh

lemma powerPortion :
    portion ((fun g => (R g).trace)^n) ((n+1)^676) (26^n) := by
  have hd : finrank k (Word n → k) = 26 ^ n := by simp [Word,Index]
  obtain ⟨Y,Z,m,hy,hz,hc,he,hm⟩ :=
    representationPortion (toRep (power R n)) (by rw [hd]; positivity)
  refine ⟨Y,Z,m,hy,hz,hc,(charPower R n).symm.trans he,?_⟩
  exact hd.ge.trans (hm.trans (Nat.mul_le_mul_right _ (powerSpan R n)))

end Powers

section Projector

variable {M : Type} [AddCommGroup M] [Module k M] [FiniteDimensional k M]

lemma projected (ρ : Representation k G M) (P : Module.End k M)
    (hp : P * P = P) (hc : ∀ g, P * ρ g = ρ g * P) :
    C (fun g => LinearMap.trace k M (ρ g * P)) := by
  have hs (g) : P.range ≤ P.range.comap (ρ g) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨ρ g x,LinearMap.congr_fun (hc g) x⟩
  let σ := ρ.subrepresentation P.range hs
  have he : (fun g => LinearMap.trace k M (ρ g * P)) = σ.character := by
    funext g
    have e : ρ g * P = ((ρ g).comp P.range.subtype).comp P.rangeRestrict := rfl
    have e' : P.rangeRestrict.comp ((ρ g).comp P.range.subtype) = σ g := by
      apply LinearMap.ext
      rintro ⟨_,x,rfl⟩
      apply Subtype.ext
      change P (ρ g (P x)) = ρ g (P x)
      rw [← mul_apply_eq_comp,hc]
      exact congrArg (ρ g) (LinearMap.congr_fun hp x)
    rw [e,LinearMap.trace_comp_comm',e']
    rfl
  rw [he]
  exact ofRep _

lemma projectedMatrix {ι : Type} [Fintype ι] [DecidableEq ι]
    (r : G →* Matrix ι ι k) (P : Matrix ι ι k)
    (hp : P * P = P) (hc : ∀ g, P * r g = r g * P) :
    C (fun g => (P * r g).trace) := by
  let b := Pi.basisFun k ι
  let B := Matrix.toLinAlgEquiv b
  have h : ∀ g, B P * (toRep r) g = (toRep r) g * B P := by
    intro g
    change B P * B (r g) = B (r g) * B P
    rw [← map_mul, ← map_mul,hc]
  have e : (fun g => (P * r g).trace) =
      (fun g => LinearMap.trace k (ι → k) (toRep r g * B P)) := by
    funext g
    change _ = LinearMap.trace k (ι → k) (B (r g) * B P)
    rw [hc, ← map_mul, LinearMap.trace_eq_matrix_trace k b]
    exact (congrArg Matrix.trace (B.symm_apply_apply _)).symm
  rw [e]
  exact projected (toRep r) (B P) (by rw [← map_mul,hp]) h

end Projector

section Cubic
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Triple (ι : Type) := ι × ι × ι

def triple (A : Matrix ι ι k) : Matrix (Triple ι) (Triple ι) k :=
  Matrix.of fun i j => A i.1 j.1 * A i.2.1 j.2.1 * A i.2.2 j.2.2

omit [DecidableEq ι] in
lemma traceTriple (A : Matrix ι ι k) : (triple A).trace = A.trace ^ 3 := by
  simp only [Matrix.trace,Triple,Fintype.sum_prod_type,Matrix.diag_apply,triple,Matrix.of_apply,
    ← Finset.mul_sum, ← Finset.sum_mul]
  ring

def cubeRep (r : G →* Matrix ι ι k) : G →* Matrix (Triple ι) (Triple ι) k where
  toFun g := triple (r g)
  map_one' := by
    ext ⟨i,j,l⟩ ⟨a,b,c⟩
    simp [triple,Matrix.one_apply,Prod.mk.injEq,mul_ite]
    split_ifs <;> simp_all
  map_mul' := by
    intro g h
    ext ⟨i,j,l⟩ ⟨a,b,c⟩
    simp only [triple,map_mul,Matrix.of_apply,Matrix.mul_apply,Triple,Fintype.sum_prod_type]
    rw [Finset.sum_mul,Finset.sum_mul]
    apply sum_congr rfl
    intro p _
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    apply sum_congr rfl
    intro q _
    simp only [Finset.mul_sum]
    apply sum_congr rfl
    intro s _
    ring

def rot (i : Triple ι) : Triple ι := (i.2.1, i.2.2, i.1)

def P : Matrix (Triple ι) (Triple ι) k := Matrix.of fun i j => if rot i = j then 1 else 0

lemma Pmul (A : Matrix (Triple ι) (Triple ι) k) (i j) : ((P : Matrix (Triple ι) (Triple ι) k) * A) i j = A (rot i) j := by
  simp [Matrix.mul_apply,P,ite_mul]

lemma cubeP : (P : Matrix (Triple ι) (Triple ι) k) * (P * P) = 1 := by
  ext i j
  rw [Pmul,Pmul,Matrix.one_apply]
  rfl

lemma Pcomm (A : Matrix ι ι k) : P * triple A = triple A * P := by
  ext i j
  rw [Pmul,Matrix.mul_apply]
  rw [Finset.sum_eq_single (rot (rot j))]
  · have hh : rot (rot (rot j)) = j := rfl
    simp only [P,Matrix.of_apply,hh,ite_true,mul_one,triple]
    dsimp [rot]
    ring
  · intro a _ ha
    have e : rot a ≠ j := fun h => ha (by rw [← h];rfl)
    simp [P,e]
  · simp

lemma traceP (A : Matrix ι ι k) : (P * triple A).trace = (A ^ 3).trace := by
  rw [show (3 : ℕ) = 1+1+1 from rfl,pow_succ,pow_succ,pow_one]
  simp only [Matrix.trace,Triple,Fintype.sum_prod_type, Matrix.diag_apply,Pmul]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => sum_congr rfl (fun l _ => ?_)))
  simp only [triple,Matrix.of_apply,rot]
  ring

lemma tracePP (A : Matrix ι ι k) : (P * (P * triple A)).trace = (A ^ 3).trace := by
  rw [show (3 : ℕ) = 1+1+1 from rfl,pow_succ',pow_succ',pow_one]
  simp only [Matrix.trace,Triple,Fintype.sum_prod_type,Matrix.diag_apply,Pmul]
  simp only [Matrix.mul_apply, Finset.mul_sum]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => sum_congr rfl (fun l _ => ?_)))
  simp only [triple,Matrix.of_apply,rot]
  ring

lemma projectedCubic [CharZero k] (r : G →* Matrix ι ι k) :
    C (standard (fun g => (r g).trace)) := by
  let R : Matrix (Triple ι) (Triple ι) k := P
  let U := 1 + R + R * R
  let T := (3 : k)⁻¹ • U
  have ru : R * U = U := by
    unfold U
    rw [mul_add, mul_add,mul_one,show R * (R*R) = 1 from cubeP]
    ac_rfl
  have uu : U * U = (3 : k) • U := by
    calc
      U * U = (1 + R + R * R) * U := rfl
      _ = U + U + U := by rw [add_mul,add_mul,one_mul,mul_assoc,ru,ru]
      _ = (3 : k) • U := by
        rw [show (3 : k) = 1 + 1 + 1 by norm_num,add_smul,add_smul,one_smul]
  have tt : T * T = T := by
    unfold T
    rw [smul_mul_assoc,mul_smul_comm,uu,inv_smul_smul₀ (by norm_num : (3 : k) ≠ 0)]
  have he : (1 - T) * (1 - T) = 1 - T := by
    rw [sub_mul,one_mul,mul_sub,mul_one,tt,sub_self,sub_zero]
  have hc (g : G) : (1 - T) * cubeRep r g = cubeRep r g * (1 - T) := by
    have h : Commute R (cubeRep r g) := Pcomm (r g)
    have u : Commute U (cubeRep r g) :=
      ((Commute.one_left _).add_left h).add_left (h.mul_left h)
    simp only [T,sub_mul,mul_sub,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,u.eq]
  have hs : standard (fun g => (r g).trace) =
      (fun g => ((1 - T) * cubeRep r g).trace) := by
    funext g
    change 2 * ((r g).trace ^ 3 - (r (g^3)).trace) / 3 =
      ((1 - T) * triple (r g)).trace
    unfold T U R
    rw [map_pow, sub_mul,one_mul,smul_mul_assoc,add_mul,add_mul,one_mul,
      mul_assoc,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_add,Matrix.trace_add,
      traceP,tracePP,traceTriple,smul_eq_mul]
    ring
  rw [hs]
  exact projectedMatrix (cubeRep r) _ he hc

lemma C.standard [CharZero k] (h : C X) : C (ConicVanish.standard X) := by
  obtain ⟨m,r,hr⟩ := h
  rw [show X = fun g => (r g).trace from funext hr]
  exact projectedCubic _

end Cubic

section Positive

lemma positiveStd [CharZero k] (u : C X) (v : C Y) :
    C (2 • standard (X + X + (Y+Y+Y)) - (X + X + (Y+Y+Y))^3) := by
  have he : 2 • standard (X + X + (Y+Y+Y)) - (X + X + (Y+Y+Y))^3 =
      (4 : ℕ) • standard X + (6 : ℕ) • standard Y +
      (12 : ℕ) • (X^2*Y) + (18 : ℕ) • (X*Y^2) + (5 : ℕ) • Y^3 := by
    funext g
    simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, standard,
      nsmul_eq_mul]
    norm_num
    ring
  rw [he]
  exact ((((u.standard.scale 4).add (v.standard.scale 6)).add
    (((u.pow 2).mul v).scale 12)).add ((u.mul (v.pow 2)).scale 18)).add ((v.pow 3).scale 5)

lemma dualBound {a d : ℕ} (hp : portion X a d) :
    ∃ m : ℕ, d ≤ a*m ∧ C (X * rev X - (m*m) • (1 : G → k)) := by
  obtain ⟨A,B,m,hA,hB,hE,rfl,hd⟩ := hp
  refine ⟨m,hd,?_⟩
  have e :
      (m • A + B) * rev (m • A + B) - (m*m) • (1 : G → k) =
      (m*m) • (A*rev A - 1) + m • (A * rev B + B * rev A) + B * rev B := by
    funext g
    simp only [rev,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.one_apply,Pi.smul_apply]
    simp only [nsmul_eq_mul,
      Nat.cast_mul]
    ring
  rw [e]
  exact ((hE.scale _).add (((hA.mul hB.rev).add (hB.mul hA.rev)).scale _)).add (hB.mul hB.rev)

lemma lower (R : G →* Mat k) (sym : ∀ g, (R g⁻¹).trace = (R g).trace) (n : ℕ) :
    ∃ m : ℕ, 26^n ≤ (n+1)^676*m ∧
      C ((fun g => (R g).trace)^(2*n) - (m*m) • (1 : G → k)) := by
  have e : rev ((fun g => (R g).trace)^n) = ((fun g => (R g).trace)^n) := by
    funext g
    simp only [rev,Pi.pow_apply,sym]
  have h := dualBound (powerPortion R n)
  rwa [e,← sq,← pow_mul'] at h

def additive (D : (G → k) → ℤ → ℕ) : Prop :=
  ∀ U W, C U → C W → ∀ j, D (U+W) j = D U j + D W j

def bounded (D : (G → k) → ℤ → ℕ) : Prop :=
  ∀ U, C U → ∃ b : ℤ, ∀ i, b < i → D U i = 0

def step (X : G → k) (D : (G → k) → ℤ → ℕ) : Prop :=
  ∀ W, C W → ∀ j : ℤ,
    (∀ m : ℕ, m ≤ 2 → ∀ i : ℤ, j < i → D (W * X^m) i = 0) →
    D (W * standard X) j ≤ 12 * D (W * X^2) j + 3 * D (W * X) j

variable {D : (G → k) → ℤ → ℕ}

lemma scaleD (h : additive D) (hx : C X) (j : ℤ) (m : ℕ) :
    D (m • X) j = m * D X j := by
  induction m with
  | zero =>
    have e := h 0 0 zero zero j
    rw [zero_add] at e
    rw [zero_smul,zero_mul]
    omega
  | succ n ih =>
    rw [succ_nsmul,h _ _ (hx.scale _) hx,ih,Nat.succ_mul]

lemma boundD (h : additive D) (hx : C X) (hy : C (Y - X)) (j : ℤ) :
    D X j ≤ D Y j := by
  have e := h _ _ hx hy j
  rw [add_sub_cancel] at e
  omega

lemma comparable (h : additive D) (hw : C X) (hy : C (Y - 1)) (j : ℤ) :
    D X j ≤ D (X * Y) j := by
  apply boundD h hw
  simpa only [mul_sub,mul_one] using hw.mul hy

end Positive

section Regular

lemma regular [Finite G] :
    ∃ R : G → k, C R ∧ C (R - 1) ∧ ∀ g, g ≠ 1 → R g = 0 := by
  classical
  let _ := Fintype.ofFinite G
  let r : Representation k G (G → k) :=
    { toFun := fun g =>
        { toFun := fun f t => f (g⁻¹ * t)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_one' := by ext f t; simp
      map_mul' := by intro g h; ext f t; simp [mul_assoc] }
  refine ⟨r.character,ofRep r,subChar r (fun _ => 1) ?_ (fun _ => rfl),?_⟩
  · intro e
    exact one_ne_zero (congrFun e 1)
  · intro g hg
    rw [Representation.character,LinearMap.trace_eq_matrix_trace k (Pi.basisFun k G),Matrix.trace]
    apply Finset.sum_eq_zero
    intro i _
    have h : g⁻¹*i ≠ i := fun he => hg
      (inv_eq_one.mp (mul_right_cancel (he.trans (one_mul i).symm)))
    rw [Matrix.diag_apply,LinearMap.toMatrix_apply,Pi.basisFun_apply,Pi.basisFun_repr]
    exact Pi.single_eq_of_ne h 1

lemma descend (P : ℤ → Prop) (b : ℤ) (hb : ∀ i, b < i → P i)
    (hs : ∀ j, (∀ i, j < i → P i) → P j) : ∀ j, P j := by
  have h (n : ℕ) : ∀ j : ℤ, b - j < n → P j := by
    induction n with
    | zero =>
      intro j hj
      exact hb j (by omega)
    | succ n ih =>
      intro j hj
      apply hs
      intro i hi
      exact ih i (by omega)
  exact fun j => h (b-j+1).toNat j (by omega)

lemma finiteCase [Finite G] [CharZero k] {D : (G → k) → ℤ → ℕ}
    (hx : X 1 = 26) (ha : additive D) (hb : bounded D) (hs : step X D)
    (hY : C Y) : ∀ j : ℤ, D Y j = 0 := by
  obtain ⟨R,hr,hc,hreg⟩ := regular (G := G) (k := k)
  have scale (Z : G → k) (m : ℕ) (e : Z 1 = m) : R * Z = m • R := by
    funext g
    rw [Pi.mul_apply,Pi.smul_apply,nsmul_eq_mul]
    by_cases hg : g = 1
    · rw [hg,e,mul_comm]
    · rw [hreg g hg,mul_zero,zero_mul]
  have hm (m : ℕ) : R * X ^ m = ((26 : ℕ)^m) • R := by
    apply scale
    simp only [Pi.pow_apply,hx,Nat.cast_pow]
    norm_num
  have hx' : R * X = (26 : ℕ) • R := by
    apply scale
    norm_num [hx]
  have ht : R * standard X = (11700 : ℕ) • R := by
    apply scale
    norm_num [standard,hx]
  obtain ⟨b,hb'⟩ := hb R hr
  have h : ∀ j, D R j = 0 := by
    apply descend _ b hb'
    intro j ih
    have hd := hs R hr j (by
      intro m _ i hi
      rw [hm,scaleD ha hr,ih i hi,mul_zero])
    rw [ht,hm,hx',scaleD ha hr,scaleD ha hr,scaleD ha hr] at hd
    norm_num at hd
    omega
  obtain ⟨m,ρ,rfl⟩ := hY.realize
  have e : ρ.character * R = m • R := by
    rw [mul_comm]
    apply scale
    simp
  intro j
  have hl := comparable ha (ofRep ρ) hc j
  rw [e,scaleD ha hr,h,mul_zero] at hl
  omega

end Regular

section Numeric

open Filter

lemma beats (b K : ℕ) : ∃ n : ℕ, (n+1)^b * (625^n * K) < 676^n := by
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one b
    (show (0:ℝ) ≤ 625/676 by norm_num) (by norm_num)
  have he := (ht.mul_const ((676/625 : ℝ) * K)).eventually
    (gt_mem_nhds (show (0:ℝ) * (676/625 * K) < 1 by norm_num))
  obtain ⟨N,hN,hp⟩ := (he.and (eventually_gt_atTop (0 : ℕ))).exists
  cases N with
  | zero => omega
  | succ n =>
    have e : (((n+1 : ℕ) : ℝ)^b * (625/676 : ℝ)^(n+1)) * (676/625 * K) =
        (((n+1 : ℕ) : ℝ)^b * ((625 : ℝ)^n * K)) / 676^n := by
      rw [pow_succ,div_pow]
      ring
    rw [e,div_lt_iff₀ (by positivity), one_mul] at hN
    exact ⟨n,by exact_mod_cast hN⟩

lemma growth (a : ℕ → ℕ)
    (h : ∀ n, a (n+3) ≤ 24 * a (n+2) + 6 * a (n+1)) :
    ∃ K : ℕ, ∀ n, a n ≤ 25^n * K := by
  let K := a 0 + a 1 + a 2
  refine ⟨K,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rw [pow_zero,one_mul]; unfold K; omega
    | 1 => norm_num [K]; omega
    | 2 => norm_num [K]; omega
    | m+3 =>
      have hh := h m
      have h₂ := ih (m+2) (by omega)
      have h₁ := ih (m+1) (by omega)
      rw [pow_succ] at h₂
      rw [pow_succ,pow_succ]
      linarith only [hh,h₂,h₁,Nat.zero_le (25^(m+1)*K)]

lemma impossibleGrowth (d K : ℕ)
    (h : ∀ n : ℕ, ∃ m : ℕ, 26^n ≤ (n+1)^d*m ∧ m*m ≤ 25^(2*n)*K) : False := by
  obtain ⟨n,hn⟩ := beats (d*2) K
  obtain ⟨m,hm,hl⟩ := h n
  have hh := Nat.pow_le_pow_left hm 2
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n 2, pow_mul, sq m] at hh
  rw [pow_mul] at hl
  exact hn.not_ge (hh.trans (Nat.mul_le_mul_left _ hl))

end Numeric

section Conclusion

variable [CharZero k] {D : (G → k) → ℤ → ℕ} {W : G → k}

lemma next (hx : C X) (hp : C (2 • standard X - X^3))
    (ha : additive D) (hs : step X D) (hw : C W) (n : ℕ) (j : ℤ)
    (hi : ∀ m : ℕ, m ≤ 2 → ∀ i : ℤ, j < i → D (W * X^(n+m)) i = 0) :
    D (W * X^(n+3)) j ≤ 24 * D (W * X^(n+2)) j + 6 * D (W * X^(n+1)) j := by
  have hu := hw.mul (hx.pow n)
  have h := hs _ hu j (by
    intro m hm i hi'
    rw [mul_assoc,← pow_add]
    exact hi m hm i hi')
  have hc := hu.mul hp
  rw [mul_sub,mul_smul_comm] at hc
  have h' := boundD ha (hu.mul (hx.pow 3)) hc j
  rw [scaleD ha (hu.mul hx.standard)] at h'
  rw [pow_add,← mul_assoc,pow_add X n 2,← mul_assoc, pow_succ X n,← mul_assoc]
  omega

lemma vanish (hx : C X) (hp : C (2 • standard X - X^3))
    (ha : additive D) (hs : step X D) (hw : C W)
    (hlo : ∀ n : ℕ, ∃ m : ℕ, 26^n ≤ (n+1)^676*m ∧
      C (X^(2*n) - (m*m) • (1 : G → k)))
    (j : ℤ) (hi : ∀ i : ℤ, j < i → ∀ n : ℕ, D (W * X^n) i = 0) :
    D W j = 0 := by
  obtain ⟨K,hK⟩ := growth (fun n => D (W * X^n) j) (fun n =>
    next hx hp ha hs hw n j (fun _ _ i e => hi i e _))
  by_contra e
  apply impossibleGrowth 676 K
  intro n
  obtain ⟨m,hm,hc⟩ := hlo n
  have he := hw.mul hc
  rw [mul_sub,mul_smul_comm,mul_one] at he
  have h' := boundD ha (hw.scale (m*m)) he j
  rw [scaleD ha hw] at h'
  refine ⟨m,hm,?_⟩
  exact (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero e)).trans (h'.trans (hK _))

lemma infiniteCase (hx : C X) (hp : C (2 • standard X - X^3))
    (ha : additive D) (hb : bounded D) (hs : step X D) (hw : C W)
    (hlo : ∀ n : ℕ, ∃ m : ℕ, 26^n ≤ (n+1)^676*m ∧
      C (X^(2*n) - (m*m) • (1 : G → k))) :
    ∀ j : ℤ, D W j = 0 := by
  obtain ⟨a,h₀⟩ := hb _ (hw.mul (hx.pow 0))
  obtain ⟨b,h₁⟩ := hb _ (hw.mul (hx.pow 1))
  obtain ⟨c,h₂⟩ := hb _ (hw.mul (hx.pow 2))
  let d := max a (max b c)
  have high (n : ℕ) : ∀ i, d < i → D (W*X^n) i = 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i hi
      match n with
      | 0 => exact h₀ i (by omega)
      | 1 => exact h₁ i (by omega)
      | 2 => exact h₂ i (by omega)
      | m+3 =>
        have h := next hx hp ha hs hw m i (by
          intro l hl j hj
          exact ih (m+l) (by omega) j (by omega))
        rw [ih (m+2) (by omega) i hi,ih (m+1) (by omega) i hi] at h
        omega
  have all (j : ℤ) : ∀ n : ℕ, D (W * X^n) j = 0 := by
    refine descend (fun i => ∀ n : ℕ, D (W*X^n) i = 0) d
      (fun i hi n => high n i hi) ?_ j
    intro i h n
    apply vanish hx hp ha hs (hw.mul (hx.pow n)) hlo i
    intro l hl m
    rw [mul_assoc,← pow_add]
    exact h l hl _
  intro j
  simpa using all j 0

end Conclusion

end ConicVanish

theorem Conjectures.LanglandsBridges.SmoothConicCoefficientVanishing : (by
  classical
  exact
    ∀ (G E : Type) [Group G] [Field E] [CharZero E] [IsAlgClosed E]
      (V : G →* Matrix (Fin 26) (Fin 26) E),
      let χ := fun g => (V g).trace
      let character := fun W : G → E =>
        ∃ (m : ℕ) (ρ : G →* Matrix (Fin m) (Fin m) E), ∀ g, W g = (ρ g).trace
      let std := fun g : G => (2 : E) * ((χ g)^3 - χ (g^3)) / 3
      (∀ g, χ (g⁻¹) = χ g) →
      ∀ D : (G → E) → ℤ → ℕ,
        (∀ W U, character W → character U → ∀ j, D (W+U) j = D W j + D U j) →
        (∀ W, character W → ∃ b : ℤ, ∀ i, b < i → D W i = 0) →
        (∀ W, character W → ∀ j : ℤ,
          (∀ m : ℕ, m ≤ 2 → ∀ i : ℤ, j < i → D (W * χ^m) i = 0) →
          D (W * std) j ≤ 12 * D (W * χ^2) j + 3 * D (W * χ) j) →
        (Finite G ∨ (∃ U Z : G → E, character U ∧ character Z ∧
          χ = U+U+(Z+Z+Z))) →
        ∀ W, character W → ∀ j : ℤ, D W j = 0) := by
  classical
  intro G E _ _ _ _ V χ character std sym D ha hb hs cases W hw
  have hx : ConicVanish.C χ := ⟨26,V,fun _ => rfl⟩
  rcases cases with fin | ⟨U,Z,hu,hz,e⟩
  · have h : χ 1 = 26 := by simp [χ]
    exact ConicVanish.finiteCase h ha hb hs hw
  · have hp : ConicVanish.C (2 • ConicVanish.standard χ - χ^3) := by
      rw [e]
      exact ConicVanish.positiveStd hu hz
    exact ConicVanish.infiniteCase hx hp ha hb hs hw (ConicVanish.lower V sym)
