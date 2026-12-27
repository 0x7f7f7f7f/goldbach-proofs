import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup008FullPlane

section zInflate

/-! The constant function on primitive pairs in the first factor. -/

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {R S : Type} [CommRing R] [CommRing S] {G : Vec S}

def prim (a : R × R) : Prop := IsCoprime a.1 a.2

lemma prim_scale {x y u : R} (hu : IsUnit u) : IsCoprime (u*x) (u*y) ↔ IsCoprime x y := by
  rw [IsCoprime.mul_left_iff, and_iff_right (regular_unit hu).symm]
  rw [isCoprime_comm, IsCoprime.mul_left_iff, and_iff_right (regular_unit hu).symm,
    isCoprime_comm]

lemma prim_T (t x y : R) : IsCoprime (x+t*y) y ↔ IsCoprime x y :=
  ⟨fun h => h.of_add_mul_right_left,fun h => h.add_mul_right_left _⟩

lemma prim_W (x y : R) : IsCoprime (-y) x ↔ IsCoprime x y :=
  ⟨fun h => by simpa using h.symm.neg_right, fun h => h.symm.neg_left⟩

lemma prim_pair {x y : R} {u v : S} (h : IsCoprime x y) (g : IsCoprime u v) :
    IsCoprime (x,u) (y,v) := by
  obtain ⟨a,b,h⟩ := h
  obtain ⟨s,t,g⟩ := g
  exact ⟨(a,s),(b,t),Prod.ext h g⟩

def inflate (R : Type) [CommRing R] (g : Vec S) : Vec (R × S) :=
  WithLp.toLp 2 fun z => if IsCoprime z.1.1 z.2.1 then g (z.1.2,z.2.2) else 0

omit [CommRing S] in
lemma inflate_xy (g : Vec S) (a : R × R) (b : S × S) :
    inflate R g (xy a b) = if prim a then g b else 0 := rfl

omit [CommRing S] in
lemma right_inflate (g : Vec S) (a : R × R) :
    right (inflate R g) a = if prim a then g else 0 := by
  refine PiLp.ext fun b => ?_
  change inflate R g (xy a b) = _
  rw [inflate_xy]
  split <;> rfl

lemma Regular.inflate (R : Type) [CommRing R] (h : Regular G) :
    Regular (inflate R G) where
  scale := by
    intro u x y
    have h1 : IsUnit (u:R × S).1 := u.isUnit.map (RingHom.fst R S)
    have h2 : IsUnit (u:R × S).2 := u.isUnit.map (RingHom.snd R S)
    simp only [Plane.inflate,WithLp.ofLp_toLp,Prod.fst_mul,Prod.snd_mul,prim_scale h1,
      h.scale.scaled h2]
  vanish := by
    intro x y hn
    simp only [Plane.inflate,WithLp.ofLp_toLp]
    split
    · rename_i h'
      exact h.vanish _ _ fun he => hn (prim_pair h' he)
    rfl

lemma T_inflate (g : Vec S) (u : R × S) :
    T u (inflate R g) = inflate R (T u.2 g) := by
  refine PiLp.ext fun ⟨x,y⟩ => ?_
  simp only [T_eval,inflate,WithLp.ofLp_toLp,Prod.fst_add,Prod.fst_mul,Prod.snd_add,
    Prod.snd_mul,prim_T]

lemma W_inflate (R : Type) [CommRing R] (g : Vec S) :
    W (inflate R g) = inflate R (W g) := by
  refine PiLp.ext fun ⟨x,y⟩ => ?_
  simp only [W_eval,inflate,WithLp.ofLp_toLp,Prod.fst_neg,Prod.snd_neg,prim_W]

variable [Fintype R] [Fintype S]

lemma A_inflate (R : Type) [CommRing R] [Fintype R] (g : Vec S) :
    A (inflate R g) = inflate R (A g) := by
  refine slices_ext fun a b => ?_
  rw [A_def,PiLp.smul_apply,eval_sum,inflate_xy]
  simp only [T_inflate,inflate_xy]
  by_cases h : prim a
  · simp only [ite_eq_left h,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,
      sum_const,card_univ,nsmul_eq_mul,smul_eq_mul,A_def,PiLp.smul_apply,eval_sum]
    rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left₀ (card_ne R)]
  simp [h]

lemma N_inflate (R : Type) [CommRing R] [Fintype R] (g : Vec S) :
    N (inflate R g) = inflate R (N g) := by rw [N_def,N_def,W_inflate,A_inflate]

def primCount (R : Type) [CommRing R] [Fintype R] := (univ.filter (prim (R:=R))).card

lemma primCount_pos (R : Type) [CommRing R] [Fintype R] : 0 < primCount R :=
  card_pos.mpr ⟨(0,1),mem_filter.mpr ⟨mem_univ _, regular_unit isUnit_one⟩⟩

omit [CommRing S] [Fintype S] in
lemma collapse_inflate (R : Type) [CommRing R] [Fintype R] (g : Vec S) :
    collapse (inflate R g) = (primCount R:ℂ) • g := by
  simp only [collapse_def,right_inflate,← sum_filter,sum_const,primCount,Nat.cast_smul_eq_nsmul]

omit [CommRing S] in
lemma norm_inflate (R : Type) [CommRing R] [Fintype R] (g : Vec S) :
    ‖inflate R g‖^2 = (primCount R:ℝ) * ‖g‖^2 := by
  rw [norm_right,primCount,← nsmul_eq_mul,← sum_const,sum_filter]
  refine sum_congr rfl fun a _ => ?_
  rw [right_inflate]
  split <;> simp

end DSWBlock.Plane

end

end zInflate

section zProdMix

/-! The contraction is stable under direct products, without any loss. -/

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {R S : Type} [CommRing R] [CommRing S] [Fintype R] [Fintype S]
variable {F : Vec (R × S)} {G : Vec S} {q : ℕ}

lemma orth_inflate (h : Regular F) (ht : collapse F = 0) (G : Vec S) :
    ⟪F,inflate R G⟫_ℂ = 0 := by
  have he : ⟪F,inflate R G⟫_ℂ = ⟪collapse F,G⟫_ℂ := by
    rw [PiLp.inner_apply,sum_xy,collapse_def,sum_inner]
    refine sum_congr rfl fun a _ => ?_
    rw [PiLp.inner_apply]
    refine sum_congr rfl fun b _ => ?_
    rw [inflate_xy]
    by_cases ha : prim a
    · rw [ite_eq_left ha]; rfl
    · have hz : F (xy a b) = 0 :=
        (h.left b).vanish a.1 a.2 ha
      rw [ite_eq_right ha,hz]
      change _ = ⟪F (xy a b),G b⟫_ℂ
      rw [hz,inner_zero_left,inner_zero_left]
  rw [he,ht,inner_zero_left]

lemma orth_sq {R : Type} [Fintype R] {X Y : Vec R} (h : ⟪X,Y⟫_ℂ = 0) :
    ‖X+Y‖^2 = ‖X‖^2 + ‖Y‖^2 := by
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero X Y h

lemma inflate_bound (R : Type) [CommRing R] [Fintype R] (hm : Mix S q)
    (h : Regular G) (hA : A G = G) (ht : total G = 0) :
    (q:ℝ)^2 * ‖N (inflate R G)‖^2 ≤ ‖inflate R G‖^2 := by
  rw [N_inflate,norm_inflate,norm_inflate,mul_left_comm,← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (hm _ h ht hA) 2) (by positivity)

lemma prod_bound (hr : Mix R q) (hs : Mix S q) (h : Regular F) (hA : A F = F)
    (ht : collapse F = 0) (hg : Regular G) (ha : A G = G) (hu : total G = 0) :
    (q:ℝ)^2 * ‖N (F+inflate R G)‖^2 ≤ ‖F+inflate R G‖^2 := by
  have ho : ⟪N F, N (inflate R G)⟫_ℂ = 0 := by
    rw [N_inflate]
    apply orth_inflate h.W.A
    rw [← N_def,collapse_N,ht,map_zero]
  rw [map_add,orth_sq ho,orth_sq (orth_inflate h ht G),mul_add]
  exact add_le_add (kernel_bound hr h hA ht) (inflate_bound R hs hg ha hu)

theorem mix_prod (hr : Mix R q) (hs : Mix S q) : Mix (R × S) q := by
  intro F h ht hA
  let g := (primCount R:ℂ)⁻¹ • collapse F
  have hg : Regular g := h.collapse.smul _
  have ha : A g = g := by unfold g; rw [map_smul,A_collapse hA]
  have hu : total g = 0 := by unfold g; rw [map_smul,total_collapse,ht,smul_zero]
  have hx := h.sub (hg.inflate R)
  have hy : A (F-inflate R g) = F-inflate R g := by
    rw [map_sub,hA,A_inflate,ha]
  have hz : collapse (F-inflate R g) = 0 := by
    rw [map_sub,collapse_inflate]
    unfold g
    rw [smul_inv_smul₀ (by exact_mod_cast (primCount_pos R).ne'),sub_self]
  have hh := prod_bound hr hs hx hy hz hg ha hu
  rw [sub_add_cancel,← mul_pow,N_def] at hh
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hh

end DSWBlock.Plane

end

end zProdMix

section zEquivMix

/-! Invariance of the estimate under a change of finite ring coordinates. -/

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {R S : Type} [CommRing R] [CommRing S] (e : S ≃+* R)

def changeRing (F : Vec R) : Vec S := WithLp.toLp 2 fun z => F (e z.1,e z.2)

@[simp] lemma changeRing_eval (F : Vec R) (x y : S) :
    changeRing e F (x,y) = F (e x,e y) := rfl

lemma Regular.changeRing {F : Vec R} (h : Regular F) : Regular (changeRing e F) where
  scale := by
    intro u x y
    rw [changeRing_eval,changeRing_eval,map_mul,map_mul,h.scale.scaled (u.isUnit.map e)]
  vanish := by
    intro x y hn
    apply h.vanish
    intro hh
    have hp := hh.map e.symm.toRingHom
    apply hn
    simpa using hp

lemma W_changeRing (F : Vec R) : W (changeRing e F) = changeRing e (W F) :=
  PiLp.ext fun ⟨x,y⟩ => by simp

variable [Fintype R] [Fintype S]

lemma A_changeRing (F : Vec R) : A (changeRing e F) = changeRing e (A F) := by
  refine PiLp.ext fun ⟨x,y⟩ => ?_
  rw [changeRing_eval,A_eval,A_eval,Fintype.card_congr e.toEquiv]
  exact congrArg _ (Fintype.sum_equiv e.toEquiv _ _ fun a => by simp)

lemma total_changeRing (F : Vec R) : total (changeRing e F) = total F :=
  Equiv.sum_comp (Equiv.prodCongr e.toEquiv e.toEquiv) F.ofLp

lemma norm_changeRing (F : Vec R) : ‖changeRing e F‖ = ‖F‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  exact Equiv.sum_comp (Equiv.prodCongr e.toEquiv e.toEquiv) (fun a => ‖F a‖^2)

include e in
theorem mix_equiv {q : ℕ} (h : Mix S q) : Mix R q := by
  intro F hF ht hA
  have he := h (changeRing e F) (hF.changeRing e) (by rw [total_changeRing,ht])
    (by rw [A_changeRing,hA])
  rwa [W_changeRing,A_changeRing,norm_changeRing,norm_changeRing] at he

end DSWBlock.Plane

end

end zEquivMix

section zFiniteMix

/-! Splitting off coprime zero divisors proves the estimate on any finite K-algebra. -/

noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Plane
variable {R : Type} [CommRing R] [Fintype R] [Nontrivial R]
variable {K : Type} [Field K] [Fintype K]

omit [Nontrivial R] in
lemma repeat_pow (a : R) : ∃ m n : ℕ, m < n ∧ a^m = a^n := by
  obtain ⟨m,n,hn,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun m : ℕ => a^m)
  rcases lt_or_gt_of_ne hn with h|h
  · exact ⟨m,n,h,he⟩
  exact ⟨n,m,h,he.symm⟩

lemma split_nonlocal (hl : ¬IsLocalRing R) :
    ∃ x y : R, ¬IsUnit x ∧ ¬IsUnit y ∧ x*y = 0 ∧ IsCoprime x y := by
  have hn : ¬∀ a b : R, a+b = 1 → IsUnit a ∨ IsUnit b :=
    fun h => hl (IsLocalRing.of_is_unit_or_is_unit_of_add_one (fun {a b} => h a b))
  push Not at hn
  obtain ⟨a,b,hab,ha,hb⟩ := hn
  have hne : ¬IsNilpotent a := by
    intro h
    apply hb
    rw [show b = 1-a by linear_combination hab]
    exact h.isUnit_one_sub
  obtain ⟨m,n,hmn,he⟩ := repeat_pow a
  let d := n-m
  have hd : d ≠ 0 := by unfold d; omega
  have hx : a^(m+1) ≠ 0 := fun h => hne ⟨m+1,h⟩
  have hp : a^(m+1)*(1-a^d) = 0 := by
    rw [mul_sub,mul_one,← pow_add,show m+1+d = n+1 by unfold d; omega,pow_succ a n,
      ← he,← pow_succ,sub_self]
  have hy : ¬ IsUnit (1-a^d) := fun h => hx
    (h.mul_right_cancel (hp.trans (zero_mul _).symm))
  have hc : IsCoprime (a^d) (1-a^d) := ⟨1,1,by ring⟩
  have hd' : d = d-1+1 := by omega
  have hc' : IsCoprime a (1-a^d) := by
    have h1 : IsCoprime (a^(d-1)*a) (1-a^d) := by rw [← pow_succ,← hd']; exact hc
    exact h1.of_mul_left_right
  exact ⟨a^(m+1),1-a^d,mt (isUnit_pow_iff (by omega : m+1 ≠ 0)).mp ha,
    hy,hp,hc'.pow_left⟩

omit [Fintype R] [Nontrivial R] in
def splitRing {x y : R} (hp : x*y = 0) (hc : IsCoprime x y) :
    R ≃+* (R ⧸ Ideal.span {x}) × (R ⧸ Ideal.span {y}) :=
  (RingEquiv.quotientBot R).symm.trans
    ((Ideal.quotEquivOfEq (by
      rw [Ideal.span_singleton_mul_span_singleton,hp,Ideal.span_singleton_eq_bot.mpr rfl])).trans
      (Ideal.quotientMulEquivQuotientProd _ _ ((Ideal.isCoprime_span_singleton_iff x y).mpr hc)))

theorem mix_finite (ι : K →+* R) : Mix R (Fintype.card K) := by
  suffices h : ∀ n : ℕ, ∀ (T : Type) [CommRing T] [Fintype T] [Nontrivial T],
      Fintype.card T = n → (K →+* T) → Mix T (Fintype.card K) from h _ R rfl ι
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T _ _ _ he τ
    by_cases hl : IsLocalRing T
    · exact mix_local τ
    obtain ⟨x,y,hx,hy,hp,hc⟩ := split_nonlocal hl
    let R₁ := T ⧸ Ideal.span {x}
    let R₂ := T ⧸ Ideal.span {y}
    have h₁ : Nontrivial R₁ := Ideal.Quotient.nontrivial_iff.mpr
      (mt Ideal.span_singleton_eq_top.mp hx)
    have h₂ : Nontrivial R₂ := Ideal.Quotient.nontrivial_iff.mpr
      (mt Ideal.span_singleton_eq_top.mp hy)
    let := Fintype.ofSurjective (Ideal.Quotient.mk (Ideal.span {x})) Ideal.Quotient.mk_surjective
    let := Fintype.ofSurjective (Ideal.Quotient.mk (Ideal.span {y})) Ideal.Quotient.mk_surjective
    let e := splitRing hp hc
    have hm : n = Fintype.card R₁ * Fintype.card R₂ :=
      he.symm.trans ((Fintype.card_congr e.toEquiv).trans (Fintype.card_prod R₁ R₂))
    have hlt₁ : Fintype.card R₁ < n := by
      rw [hm]
      exact (lt_mul_iff_one_lt_right (Fintype.card_pos (α := R₁))).mpr Fintype.one_lt_card
    have hlt₂ : Fintype.card R₂ < n := by
      rw [hm,mul_comm]
      exact (lt_mul_iff_one_lt_right (Fintype.card_pos (α := R₂))).mpr Fintype.one_lt_card
    exact mix_equiv e.symm (mix_prod
      (ih _ hlt₁ R₁ rfl ((Ideal.Quotient.mk _).comp τ))
      (ih _ hlt₂ R₂ rfl ((Ideal.Quotient.mk _).comp τ)))

end DSWBlock.Plane

end

end zFiniteMix

section zCenteredPlane

/-! The mean-zero primitive subspace is preserved by the digit recurrence. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [CommRing R] {F G : Vec R}
variable (π : K[X] →+* R)

lemma Regular.D (h : Regular F) (u : Kˣ) : Regular (D π u F) where
  scale := h.scale.D π u
  vanish := fun _ _ hn => h.vanish _ _ fun hc => hn hc.of_mul_left_right

lemma total_D [Fintype R] (u : Kˣ) (F : Vec R) : total (D π u F) = total F := total_pull _ _

def invariant (F : Vec R) := ∀ u : Kˣ, D π (u*u) F = F

variable [Fintype K]

lemma Regular.P (h : Regular F) (s : ℕ) : Regular (P π s F) := by
  rw [P_def]
  exact (Regular.sum fun _ _ => h.T _).smul _

lemma Regular.B (h : Regular F) (s : ℕ) : Regular (B π s F) := by
  rw [B_def]
  exact Regular.sum fun _ _ => (((h.D π _).W.P π _).T _)

lemma Regular.U (h : Regular F) (n : ℕ) : Regular (U π n F) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rwa [U_zero]
    | succ n =>
      rw [U_rec π _ h.scale]
      exact Regular.sum fun t ht => (ih t (mem_range.mp ht)).B π _

lemma invariant.U (hi : invariant π F) (h : hom F) (n : ℕ) : invariant π (U π n F) :=
  fun u => by rw [DU π _ _ h,hi u]

lemma invariant.Z (hi : invariant π F) : Z π F = ((Fintype.card K:ℂ)-1) • F := by
  rw [Z_def,sum_congr rfl (fun u _ => hi u),sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℂ,
    card_unit]

variable [Fintype R]

@[simp] lemma total_P (s : ℕ) (F : Vec R) : total (P π s F) = total F := by
  simp only [P_def,map_smul,map_sum,total_T,sum_const,CuspWindow.count,
    ← Nat.cast_smul_eq_nsmul ℂ,Nat.cast_pow,inv_smul_smul₀ (pow_ne_zero _ (q_ne K))]

lemma total_B (s : ℕ) (ht : total F = 0) : total (B π s F) = 0 := by
  simp only [B_def,map_sum,total_T,total_P,total_W,total_D,ht,sum_const_zero]

lemma total_U (n : ℕ) (h : hom F) (ht : total F = 0) : total (U π n F) = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rwa [U_zero]
    | succ n =>
      rw [U_rec π _ h,map_sum]
      exact sum_eq_zero fun t he => total_B π _ (ih t (mem_range.mp he))

lemma AP (s : ℕ) (F : Vec R) : A (P π s F) = A F := by
  simp only [P_def,map_smul,map_sum,AT,sum_const,CuspWindow.count,
    ← Nat.cast_smul_eq_nsmul ℂ,Nat.cast_pow,inv_smul_smul₀ (pow_ne_zero _ (q_ne K))]

lemma PA (s : ℕ) (F : Vec R) : P π s (A F) = A F := P_fix π fun _ _ => TA _ _

def Flat (π : K[X] →+* R) := ∀ F : Vec R, P π 2 F = A F

lemma Flat.above (h : Flat π) {s : ℕ} (hs : 2 ≤ s) (F : Vec R) : P π s F = A F := by
  rw [← PP_le π hs,h,AP]

lemma diff_norm (s : ℕ) (F : Vec R) : ‖A F - P π s F‖ ≤ ‖F‖ := by
  have hh : ⟪A F,P π s F - A F⟫_ℂ = 0 := by
    rw [A_inner,map_sub,AP,AA,sub_self,inner_zero_right]
  have he := orth_sq hh
  rw [add_sub_cancel,← norm_sub_rev] at he
  apply le_trans _ (P_norm π s F)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖A F‖])

end DSWBlock.Plane

end

end zCenteredPlane

section zFlatStep

/-! At level degree at most two, all steps past the first one are complete. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable {π : K[X] →+* R} {F : Vec R}

lemma AB (s : ℕ) (hi : invariant π F) :
    A (B π s F) = ((Fintype.card K:ℂ)-1) • N F := by
  rw [B_invariant π s hi,map_sub,map_smul,AP,AP,N_def,sub_smul,one_smul]

lemma AU (n : ℕ) (h : hom F) (hi : invariant π F) :
    A (U π (n+1) F) =
      ∑ t ∈ range (n+1), ((Fintype.card K:ℂ)-1) • N (U π t F) := by
  rw [U_rec π _ h,map_sum]
  exact sum_congr rfl fun t _ => AB _ (hi.U π h t)

lemma AU_step (n : ℕ) (h : hom F) (hi : invariant π F) :
    A (U π (n+2) F) = A (U π (n+1) F) +
      ((Fintype.card K:ℂ)-1) • N (U π (n+1) F) := by
  rw [AU _ h hi,AU _ h hi,sum_range_succ]

lemma B_above (hπ : Flat π) {s : ℕ} (hs : 2 ≤ s) (hi : invariant π F) :
    B π s F = A (B π s F) := by
  rw [B_invariant π _ hi,hπ.above π hs,hπ.above π (hs.trans (Nat.le_succ _)),
    map_sub,map_smul,AA]

lemma U_remainder (hπ : Flat π) (n : ℕ) (h : hom F) (hi : invariant π F) :
    U π (n+1) F = A (U π (n+1) F) + (N (U π n F) - P π 1 (W (U π n F))) := by
  rw [U_rec π _ h,sum_range_succ,map_add,Nat.sub_self,zero_add]
  have he : (∑ t ∈ range n, B π (n-t+1) (U π t F)) =
      A (∑ t ∈ range n, B π (n-t+1) (U π t F)) := by
    rw [map_sum]
    exact sum_congr rfl fun t ht =>
      B_above hπ (by have := mem_range.mp ht; omega) (hi.U π h t)
  conv_lhs => lhs; rw [he]
  rw [AB _ (hi.U π h n),B_invariant π _ (hi.U π h n),hπ,N_def]
  module

lemma U_sub_bound (hπ : Flat π) (n : ℕ) (h : hom F) (hi : invariant π F) :
    ‖U π (n+1) F‖ ≤ ‖A (U π (n+1) F)‖ + ‖U π n F‖ := by
  conv_lhs => rw [U_remainder hπ n h hi]
  exact (norm_add_le _ _).trans (add_le_add le_rfl
    ((diff_norm π 1 (W (U π n F))).trans_eq (W_norm _)))

lemma bruhat_N (h : hom F) (hP : P π 1 F = F) (hi : invariant π F) :
    (Fintype.card K:ℂ) • N (P π 1 (W F)) = A F + ((Fintype.card K:ℂ)-1) • N F := by
  have hh := congrArg A (bruhat π h hP)
  rw [AP,hi.Z π,map_smul,map_smul,map_smul,map_add,map_smul,AP] at hh
  rw [N_def,N_def,hh,smul_inv_smul₀ (q_ne K)]

end DSWBlock.Plane

end

end zFlatStep

section zDefect

/-! A first difference of the projected recurrence evolves by a contraction. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable {π : K[X] →+* R} {F : Vec R}

def delta (π : K[X] →+* R) (n : ℕ) (F : Vec R) :=
  (Fintype.card K:ℂ) • A (U π (n+2) F) - A (U π (n+1) F)

lemma delta_step (hπ : Flat π) (n : ℕ) (h : hom F) (hi : invariant π F) :
    delta π (n+1) F = (Fintype.card K:ℂ) • N (delta π n F) := by
  let q := (Fintype.card K:ℂ)
  let x := U π (n+1) F
  let y := U π (n+2) F
  have hy : A y = A x + (q-1) • N x := AU_step n h hi
  have hb : q • N (P π 1 (W x)) = A y :=
    (bruhat_N (h.U π _) (PU π n h) (hi.U π h _)).trans hy.symm
  have hz : q • N y = q • N (A y) + q • N (N x) - A y := by
    have he : y = A y + (N x - P π 1 (W x)) := U_remainder hπ (n+1) h hi
    conv_lhs => rw [he,map_add,map_sub,smul_add,smul_sub,hb]
    abel
  have he : A (U π (n+3) F) = A y + (q-1) • N y := AU_step (n+1) h hi
  change q • A (U π (n+3) F) - A y = q • N (q • A y - A x)
  rw [he]
  calc
    _ = (q-1) • (A y + q • N y) := by module
    _ = _ := by
      rw [hz,hy]
      simp only [map_sub,map_smul,map_add]
      module

lemma A_delta (π : K[X] →+* R) (n : ℕ) (F : Vec R) : A (delta π n F) = delta π n F := by
  rw [delta,map_sub,map_smul,AA,AA]

lemma delta_regular (π : K[X] →+* R) (n : ℕ) (h : Regular F) : Regular (delta π n F) :=
  ((h.U π _).A.smul _).sub (h.U π _).A

lemma total_delta (π : K[X] →+* R) (n : ℕ) (h : hom F) (ht : total F = 0) :
    total (delta π n F) = 0 := by
  simp only [delta,map_sub,map_smul,total_A,total_U π _ h ht,smul_zero,sub_zero]

lemma delta_decreasing [Nontrivial R] (hπ : Flat π) (n : ℕ) (h : Regular F) (ht : total F = 0)
    (hi : invariant π F) : ‖delta π (n+1) F‖ ≤ ‖delta π n F‖ := by
  rw [delta_step hπ n h.scale hi,norm_smul,Complex.norm_natCast]
  exact mix_finite (π.comp C) _ (delta_regular π n h)
    (total_delta π n h.scale ht) (A_delta π n F)

lemma delta_le [Nontrivial R] (hπ : Flat π) (n : ℕ) (h : Regular F) (ht : total F = 0)
    (hi : invariant π F) : ‖delta π n F‖ ≤ ‖delta π 0 F‖ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (delta_decreasing hπ n h ht hi).trans ih

end DSWBlock.Plane

end

end zDefect
