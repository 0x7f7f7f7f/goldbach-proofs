import Mathlib

namespace U05Packet
noncomputable section
open Module

variable {G Q V : Type} [Group G] [CommGroup Q] [AddCommGroup V] [Module ℂ V]
abbrev M (V : Type) [AddCommGroup V] [Module ℂ V] := Module.End ℂ V
abbrev L (V : Type) [AddCommGroup V] [Module ℂ V] := Submodule ℂ V
abbrev X (Q : Type) [CommGroup Q] := Q →* ℂˣ
variable (p : G →* Q) (ρ : G →* (V ≃ₗ[ℂ] V))

def stable (H : Subgroup G) (W : L V) := ∀ g ∈ H, ∀ v ∈ W, ρ g v ∈ W
def irr := ∀ W, stable ρ ⊤ W → W = ⊥ ∨ W = ⊤
def schur := ∀ T : M V, (∀ g v, T (ρ g v) = ρ g (T v)) → ∃ c : ℂ, T = c • 1
def twist (χ : X Q) (T : M V) := ∀ g v, ρ g (T v) = (χ (p g) : ℂ) • T (ρ g v)
def pack := {χ : X Q | ∃ T : M V, T ≠ 0 ∧ twist p ρ χ T}
def E (T : M V) := ∀ g ∈ p.ker, ∀ v, T (ρ g v) = ρ g (T v)
def op (g : G) : M V := (ρ g).toLinearMap
def alg : L (M V) := ⨅ g : p.ker,
  LinearMap.ker (LinearMap.mulRight ℂ (op ρ g.val) - LinearMap.mulLeft ℂ (op ρ g.val))

lemma memAlg {T : M V} : T ∈ alg p ρ ↔ E p ρ T := by
  rw [alg,Submodule.mem_iInf]
  constructor
  · intro h g hg v
    exact DFunLike.congr_fun (sub_eq_zero.mp (LinearMap.mem_ker.mp (h ⟨g,hg⟩))) v
  · intro h g
    rw [LinearMap.mem_ker]
    exact sub_eq_zero.mpr (LinearMap.ext fun x => h g.val g.property x)

lemma op_mul (g h : G) : op ρ (g*h) = op ρ g * op ρ h := by rw [op,map_mul]; rfl
lemma op_one : op ρ 1 = 1 := by rw [op,map_one]; rfl
lemma act (g h : G) (v : V) : ρ (g*h) v = ρ g (ρ h v) := by rw [map_mul]; rfl
lemma undo (g : G) (v : V) : ρ g (ρ g⁻¹ v) = v := by rw [← act,mul_inv_cancel,map_one]; rfl
lemma undo' (g : G) (v : V) : ρ g⁻¹ (ρ g v) = v := by rw [← act,inv_mul_cancel,map_one]; rfl

def conjOp (g : G) : M (M V) :=
  (LinearMap.mulRight ℂ (op ρ g⁻¹)).comp (LinearMap.mulLeft ℂ (op ρ g))

lemma conjDef (g : G) (T : M V) : conjOp ρ g T = op ρ g * T * op ρ g⁻¹ := rfl
lemma conjApp (g : G) (T : M V) (v : V) : conjOp ρ g T v = ρ g (T (ρ g⁻¹ v)) := rfl
lemma conjAct (g h : G) (T : M V) : conjOp ρ (g*h) T = conjOp ρ g (conjOp ρ h T) := by
  simp only [conjDef,op_mul,mul_inv_rev,mul_assoc]
lemma conjOne (T : M V) : conjOp ρ 1 T = T := by simp [conjDef,op_one]
lemma conjSame {T : M V} (h : E p ρ T) {g a : G} (e : p g = p a) :
    conjOp ρ g T = conjOp ρ a T := by
  have he : a⁻¹*g ∈ p.ker := by simp [MonoidHom.mem_ker,e]
  have hc : conjOp ρ (a⁻¹*g) T = T := by
    apply LinearMap.ext
    intro v
    rw [conjApp, ← h _ he,undo]
  rw [← mul_inv_cancel_left a g,conjAct,hc]

variable {p ρ}
lemma E.mul {T R : M V} (a : E p ρ T) (b : E p ρ R) : E p ρ (T*R) := by
  intro g hg v
  rw [mul_apply_eq_comp,mul_apply_eq_comp,b _ hg,a _ hg]
lemma E.conj {T : M V} (a : E p ρ T) (g : G) : E p ρ (conjOp ρ g T) := by
  intro u hu v
  have hu' : g⁻¹*u*g ∈ p.ker := by simp [MonoidHom.mem_ker, MonoidHom.mem_ker.mp hu]
  have e := a _ hu' (ρ g⁻¹ v)
  simp only [act,undo] at e
  rw [conjApp,conjApp,e,undo]
lemma twist.mem {T : M V} {χ : X Q} (ht : twist p ρ χ T) : E p ρ T := by
  intro g hg v
  simpa only [MonoidHom.mem_ker.mp hg,map_one,Units.val_one,one_smul] using (ht g v).symm
lemma twist.mul {T R : M V} {χ ψ : X Q} (h : twist p ρ χ T) (a : twist p ρ ψ R) :
    twist p ρ (χ*ψ) (T*R) := by
  intro g v
  simp only [mul_apply_eq_comp,h g,a g,map_smul,smul_smul,MonoidHom.mul_apply,Units.val_mul]
lemma twist.pow {T : M V} {χ : X Q} (h : twist p ρ χ T) (n : ℕ) : twist p ρ (χ^n) (T^n) := by
  induction n with
  | zero => intro g v; simp
  | succ n ih => rw [pow_succ χ n,pow_succ T n]; exact ih.mul h

lemma twist.bij (hi : irr ρ) {T : M V} {χ : X Q} (h : twist p ρ χ T) (n : T ≠ 0) :
    Function.Bijective T := by
  have hk : stable ρ ⊤ (LinearMap.ker T) := by
    intro g _ v hv
    rw [LinearMap.mem_ker] at hv ⊢
    apply (smul_eq_zero.mp _).resolve_left (χ (p g)).ne_zero
    rw [← h,hv,map_zero]
  have hr : stable ρ ⊤ (LinearMap.range T) := by
    rintro g _ _ ⟨v,rfl⟩
    rw [h]
    exact Submodule.smul_mem _ _ ⟨_,rfl⟩
  exact ⟨LinearMap.ker_eq_bot.mp ((hi _ hk).resolve_right (mt LinearMap.ker_eq_top.mp n)),
    LinearMap.range_eq_top.mp ((hi _ hr).resolve_left (mt LinearMap.range_eq_bot.mp n))⟩

lemma twist.prop (hi : irr ρ) (hs : schur ρ) {T R : M V} {χ : X Q}
    (h : twist p ρ χ T) (n : T ≠ 0) (a : twist p ρ χ R) : ∃ c : ℂ, R = c • T := by
  let e := LinearEquiv.ofBijective T (h.bij hi n)
  obtain ⟨c,hc⟩ := hs (e.symm.toLinearMap * R) (by
    intro g v
    change e.symm (R (ρ g v)) = ρ g (e.symm (R v))
    apply e.injective
    rw [e.apply_symm_apply]
    apply (smul_right_inj (χ (p g)).ne_zero).mp
    rw [← a]
    change _ = (χ (p g) : ℂ) • T (ρ g (e.symm (R v)))
    rw [← h]
    exact congrArg (ρ g) (e.apply_symm_apply (R v)).symm)
  refine ⟨c,LinearMap.ext fun v => ?_⟩
  have hx : e.symm (R v) = c • v := DFunLike.congr_fun hc v
  exact (e.symm_apply_eq.mp hx).trans (map_smul e c v)

lemma packMul (hi : irr ρ) {χ ψ : X Q} (a : χ ∈ pack p ρ) (b : ψ ∈ pack p ρ) :
    χ * ψ ∈ pack p ρ := by
  obtain ⟨T,n,h⟩ := a
  obtain ⟨R,m,d⟩ := b
  refine ⟨T*R,?_,h.mul d⟩
  intro e
  apply m
  apply LinearMap.ext
  intro v
  apply (h.bij hi n).1
  rw [LinearMap.zero_apply,map_zero]
  exact DFunLike.congr_fun e v

section Fourier
variable [Fintype Q] (p ρ) (s : Q → G)

lemma sumTwist (χ : X Q) [Decidable (χ = 1)] :
    ∑ x : Q, (χ x : ℂ) = if χ = 1 then (Fintype.card Q : ℂ) else 0 := by
  split
  · next e => simp [e]
  next e =>
    obtain ⟨a,ha⟩ : ∃ a, (χ a : ℂ) ≠ 1 := by
      by_contra! h
      exact e (MonoidHom.ext fun x => Units.ext (h x))
    apply mul_left_cancel₀ (sub_ne_zero.mpr ha)
    rw [mul_zero,sub_mul,one_mul,sub_eq_zero,Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ ?_
    intro x
    rw [Equiv.coe_mulLeft,map_mul,Units.val_mul]

lemma dualSum [Fintype (X Q)] (x : Q) [Decidable (x = 1)] :
    ∑ χ : X Q, (χ x : ℂ)⁻¹ = if x = 1 then (Fintype.card Q : ℂ) else 0 := by
  split
  · next e =>
    have h : Fintype.card (X Q) = Fintype.card Q := by
      rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
      exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Q ℂ
    simp [e,h]
  next e =>
    obtain ⟨ψ,hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Q ℂ e
    have ne : (ψ x : ℂ)⁻¹ ≠ 1 := by
      rw [Ne,inv_eq_one]
      exact fun h => hψ (Units.ext h)
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    rw [mul_zero,sub_mul,one_mul,sub_eq_zero,Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft ψ) _ _ ?_
    intro χ
    simp [Equiv.coe_mulLeft,mul_comm]

def proj (χ : X Q) : M (M V) :=
  (Fintype.card Q : ℂ)⁻¹ • ∑ q, ((χ q : ℂ)⁻¹) • conjOp ρ (s q)

lemma projDef (χ : X Q) (T : M V) :
    proj ρ s χ T = (Fintype.card Q : ℂ)⁻¹ •
      ∑ q, ((χ q : ℂ)⁻¹) • conjOp ρ (s q) T := by
  simp only [proj,LinearMap.smul_apply,LinearMap.sum_apply]

variable {p ρ s}
lemma projTwist (hs : ∀ x, p (s x) = x) {T : M V} (h : E p ρ T) (χ : X Q) :
    twist p ρ χ (proj ρ s χ T) := by
  intro g v
  have e : conjOp ρ g (proj ρ s χ T) = (χ (p g) : ℂ) • proj ρ s χ T := by
    rw [projDef,map_smul,smul_comm (χ (p g) : ℂ),map_sum,Finset.smul_sum (r:=(χ (p g) : ℂ))]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft (p g)) _ _ ?_
    intro x
    have a : p (g*s x) = p (s (p g*x)) := by rw [map_mul,hs,hs]
    rw [map_smul,← conjAct,conjSame p ρ h a,Equiv.coe_mulLeft,smul_smul,map_mul,
      Units.val_mul,mul_inv,← mul_assoc,mul_inv_cancel₀ (χ (p g)).ne_zero,one_mul]
  simpa only [conjApp,undo',LinearMap.smul_apply] using DFunLike.congr_fun e (ρ g v)

lemma projOn (hs : ∀ x, p (s x) = x) {T : M V} {ψ : X Q} (h : twist p ρ ψ T) (χ : X Q)
    [Decidable (χ = ψ)] :
    proj ρ s χ T = if χ = ψ then T else 0 := by
  classical
  have e (x : Q) :
      (χ x : ℂ)⁻¹ • conjOp ρ (s x) T = (((χ⁻¹ * ψ) x) : ℂ) • T := by
    apply LinearMap.ext
    intro v
    rw [LinearMap.smul_apply,LinearMap.smul_apply,conjApp,h,hs,undo,smul_smul]
    simp [MonoidHom.mul_apply]
  rw [projDef]
  simp_rw [e]
  rw [← Finset.sum_smul, sumTwist]
  by_cases eq : χ = ψ
  · subst ψ
    rw [ite_eq_left (show χ⁻¹ * χ = (1 : X Q) from inv_mul_cancel χ),ite_eq_left rfl, inv_smul_smul₀
      (show (Fintype.card Q : ℂ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)]
  · have ne : χ⁻¹ * ψ ≠ (1 : X Q) := fun a => eq (inv_mul_eq_one.mp a)
    rw [ite_eq_right ne,ite_eq_right eq,zero_smul,smul_zero]

lemma projSum (hs : ∀ x, p (s x) = x) {T : M V} (h : E p ρ T) [Fintype (X Q)] :
    ∑ χ, proj ρ s χ T = T := by
  classical
  simp_rw [projDef]
  rw [← Finset.smul_sum,Finset.sum_comm]
  simp_rw [← Finset.sum_smul,dualSum]
  have he : conjOp ρ (s 1) T = T := by rw [conjSame p ρ h ((hs 1).trans (map_one p).symm),conjOne]
  simp [ite_smul,he,inv_smul_smul₀
    (show (Fintype.card Q : ℂ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)]

end Fourier

lemma frame {ι : Type} [Fintype ι] (W : L V) (R : ι → M V) (C : Set ι) (B : C → V)
    (hb : ∀ i, B i ∈ W) (nz : ∀ i, B i ≠ 0)
    (onb : ∀ i j : C, R i.val (B j) =
      @ite V (i = j) (Classical.propDecidable _) (B j) 0)
    (sum : ∀ v ∈ W, ∑ i, R i v = v)
    (active : ∀ v ∈ W, ∀ i, R i v ≠ 0 → i ∈ C)
    (prop : ∀ v ∈ W, ∀ i : C, ∃ c : ℂ, R i.val v = c • B i) :
    FiniteDimensional ℂ W ∧ Module.finrank ℂ W = Nat.card C := by
  classical
  let b : C → W := fun i => ⟨B i,hb i⟩
  have li : LinearIndependent ℂ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have he := congrArg (fun w : W => R i.val w.val) hc
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Submodule.coe_zero,b,
      map_sum,map_smul,onb, map_zero] at he
    simpa [smul_ite,nz] using he
  have hs : ⊤ ≤ Submodule.span ℂ (Set.range b) := by
    intro v _
    choose c hc using prop v.val v.property
    have e : ∑ i : C, c i • b i = v := by
      apply Subtype.ext
      simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,b,← hc]
      refine Eq.trans ?_ (sum v.val v.property)
      apply Finset.sum_of_injOn (fun i : C => i.val) Subtype.val_injective.injOn
        (fun _ _ => Finset.mem_univ _)
      · intro i _ hi
        by_contra hn
        exact hi ⟨⟨i,active v.val v.property i hn⟩,Finset.mem_univ _,rfl⟩
      · exact fun _ _ => rfl
    rw [← e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  let basis := Module.Basis.mk li hs
  exact ⟨Module.Finite.of_basis basis,(Module.finrank_eq_card_basis basis).trans Nat.card_eq_fintype_card.symm⟩

section Dual
variable [Fintype Q] {s : Q → G}

lemma algDim (hs : ∀ x, p (s x) = x) (hi : irr ρ) (hc : schur ρ) :
    FiniteDimensional ℂ (alg p ρ) ∧ Module.finrank ℂ (alg p ρ) = Nat.card (pack p ρ) := by
  classical
  let _ : Fintype (X Q) := Fintype.ofFinite _
  choose b nb hb using fun i : pack p ρ =>
    (show ∃ T, T ≠ 0 ∧ twist p ρ i.val T from i.property)
  refine frame (alg p ρ) (proj ρ s) (pack p ρ) b
    (fun i => (memAlg ..).mpr (hb i).mem) nb ?_
    (fun v h => projSum hs ((memAlg ..).mp h)) ?_ ?_
  · intro i j
    rw [projOn hs (hb j)]
    by_cases e : i = j
    · subst j
      simp
    · simp [e,show i.val ≠ j.val from fun he => e (Subtype.ext he)]
  · intro v h i hn
    exact ⟨_,hn,projTwist hs ((memAlg ..).mp h) i⟩
  · intro v h i
    exact (hb i).prop hi hc (nb i) (projTwist hs ((memAlg ..).mp h) _)

lemma cyclicAlg [Nontrivial V] (hs : ∀ x, p (s x) = x) (hi : irr ρ) (hc : schur ρ)
    (cy : IsCyclic Q) {T R : M V} (a : E p ρ T) (b : E p ρ R) : T * R = R * T := by
  classical
  let _ : Fintype (X Q) := Fintype.ofFinite _
  let _ : IsCyclic (X Q) := by
    let e := (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity Q ℂ).some
    exact isCyclic_of_injective e.toMonoidHom e.injective
  let S : Subgroup (X Q) := {
    carrier := pack p ρ
    one_mem' := ⟨1,one_ne_zero,fun g v => by simp⟩
    mul_mem' := packMul hi
    inv_mem' := by
      intro χ hχ
      have aux (n : ℕ) : χ^n ∈ pack p ρ := by
        induction n with
        | zero => rw [pow_zero χ]; exact ⟨1,one_ne_zero,fun _ _ => by simp⟩
        | succ n ih => rw [pow_succ χ n]; exact packMul hi ih hχ
      have eq : χ⁻¹ = χ^(orderOf χ-1) := by
        apply mul_right_cancel (b:=χ)
        rw [inv_mul_cancel χ,← pow_succ χ _,Nat.sub_add_cancel (orderOf_pos χ),pow_orderOf_eq_one χ]
      rw [eq]; exact aux _ }
  obtain ⟨χ,hχ⟩ := IsCyclic.exists_monoid_generator (α:=S)
  obtain ⟨B,nz,tw⟩ := (show χ.val ∈ pack p ρ from χ.property)
  have nb (n : ℕ) : B^n ≠ 0 := by
    induction n with
    | zero => rw [pow_zero]; exact one_ne_zero
    | succ n ih =>
      rw [pow_succ']
      intro e
      apply ih
      apply LinearMap.ext
      intro v
      apply (tw.bij hi nz).1
      rw [LinearMap.zero_apply,map_zero]
      exact DFunLike.congr_fun e v
  have line (ψ : X Q) (D : M V) (h : twist p ρ ψ D) : ∃ n : ℕ, ∃ c : ℂ, D = c • B^n := by
    by_cases e : D = 0
    · exact ⟨0,0,by simp [e]⟩
    let y : S := ⟨ψ,D,e,h⟩
    obtain ⟨n,hn⟩ := hχ y
    have hy : χ.val^n = ψ := congrArg Subtype.val hn
    exact ⟨n,(tw.pow n).prop hi hc (nb n) (by rw [hy]; exact h)⟩
  rw [← projSum hs a, ← projSum hs b,Finset.sum_mul,Finset.mul_sum (a:=∑ χ, proj ρ s χ R)]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  obtain ⟨n,c,hn⟩ := line x _ (projTwist hs a x)
  obtain ⟨m,d,hm⟩ := line y _ (projTwist hs b y)
  rw [hn,hm,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,
    ← pow_add, ← pow_add, Nat.add_comm n,smul_comm]

end Dual

section Restrict

def simple (p : G →* Q) (ρ : G →* (V ≃ₗ[ℂ] V)) (W : L V) :=
  W ≠ ⊥ ∧ stable ρ p.ker W ∧ ∀ U ≤ W, stable ρ p.ker U → U = ⊥ ∨ U = W

def move (ρ : G →* (V ≃ₗ[ℂ] V)) (g : G) (W : L V) := W.map (ρ g).toLinearMap

lemma move_mem {g : G} {W : L V} {v : V} : v ∈ move ρ g W ↔ ρ g⁻¹ v ∈ W := by
  constructor
  · rintro ⟨u,hu,huv⟩
    change ρ g u = v at huv
    rw [← huv,undo']
    exact hu
  exact fun h => ⟨_,h,undo _ _ _⟩

lemma move_mul (g a : G) (W : L V) : move ρ g (move ρ a W) = move ρ (g*a) W := by
  ext v
  rw [move_mem,move_mem,move_mem,mul_inv_rev,act]

lemma move_one (W : L V) : move ρ 1 W = W := by
  ext v
  rw [move_mem,inv_one,map_one]
  rfl

lemma move_mono (g : G) {W Z : L V} (a : W ≤ Z) : move ρ g W ≤ move ρ g Z :=
  Submodule.map_mono a

lemma stable.move {W : L V} (h : stable ρ p.ker W) (g : G) : stable ρ p.ker (move ρ g W) := by
  intro a ha v hv
  rw [move_mem] at hv ⊢
  have e : g⁻¹*a*g ∈ p.ker := by simp [MonoidHom.mem_ker, MonoidHom.mem_ker.mp ha]
  simpa only [act,undo] using h _ e _ hv

lemma simple.move {W : L V} (h : simple p ρ W) (g : G) : simple p ρ (move ρ g W) := by
  refine ⟨?_,h.2.1.move g,?_⟩
  · intro e
    have t := congrArg (U05Packet.move ρ g⁻¹) e
    rw [move_mul,inv_mul_cancel,move_one] at t
    exact h.1 (t.trans (Submodule.map_bot _))
  intro U hu hv
  have e := move_mono (ρ:=ρ) g⁻¹ hu
  rw [move_mul,inv_mul_cancel,move_one] at e
  rcases h.2.2 _ e (hv.move g⁻¹) with b|b
  · left
    have t := congrArg (U05Packet.move ρ g) b
    rw [move_mul,mul_inv_cancel,move_one] at t
    exact t.trans (Submodule.map_bot _)
  · right
    have t := congrArg (U05Packet.move ρ g) b
    rwa [move_mul,mul_inv_cancel,move_one] at t

lemma move_eq {W : L V} (h : stable ρ p.ker W) {g a : G} (e : p g = p a) :
    move ρ g W = move ρ a W := by
  have a1 (x y : G) (he : p x = p y) : move ρ x W ≤ move ρ y W := by
    rintro _ ⟨v,hv,rfl⟩
    rw [move_mem]
    have hu : y⁻¹*x ∈ p.ker := by simp [MonoidHom.mem_ker,he]
    exact (act ρ y⁻¹ x v) ▸ h _ hu v hv
  exact le_antisymm (a1 _ _ e) (a1 _ _ e.symm)

lemma stable.sup {W Z : L V} (h : stable ρ p.ker W) (a : stable ρ p.ker Z) :
    stable ρ p.ker (W ⊔ Z) := by
  intro g hg v hv
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,h g hg _ hx,_,a g hg _ hy,rfl⟩

variable {s : Q → G}

def cap (ρ : G →* (V ≃ₗ[ℂ] V)) (s : Q → G) (W : L V) (I : Set Q) : L V :=
  ⨅ i ∈ I, W.comap (ρ (s i)).toLinearMap

omit [CommGroup Q] in
lemma capMem {W : L V} {I : Set Q} {v : V} :
    v ∈ cap ρ s W I ↔ ∀ i ∈ I, ρ (s i) v ∈ W := by
  simp [cap, Submodule.mem_iInf]

lemma capStable {W : L V} (h : stable ρ p.ker W) (I : Set Q) :
    stable ρ p.ker (cap ρ s W I) := by
  intro g hg v hv
  rw [capMem] at hv ⊢
  intro i hi
  have hu : s i*g*(s i)⁻¹ ∈ p.ker := by simp [MonoidHom.mem_ker,MonoidHom.mem_ker.mp hg]
  simpa only [act,undo'] using h _ hu _ (hv i hi)

lemma capBot (hs : ∀ q, p (s q) = q) (hi : irr ρ) {W : L V}
    (h : stable ρ p.ker W) (ne : W ≠ ⊤) : cap ρ s W Set.univ = ⊥ := by
  have all {v} (hv : v ∈ cap ρ s W Set.univ) (g : G) : ρ g v ∈ W := by
    have hu : g*(s (p g))⁻¹ ∈ p.ker := by simp [MonoidHom.mem_ker,hs]
    simpa only [act,undo'] using h _ hu _ ((capMem.mp hv) _ (Set.mem_univ (p g)))
  have st : stable ρ ⊤ (cap ρ s W Set.univ) := by
    intro g _ v hv
    rw [capMem]
    intro i _
    rw [← act]
    exact all hv _
  refine (hi _ st).resolve_right fun e => ne (top_unique ?_)
  intro v _
  have hv : v ∈ cap ρ s W Set.univ := by rw [e]; trivial
  simpa using all hv 1

lemma getSimple [Nontrivial V] [Fintype Q] (hs : ∀ q, p (s q) = q) (hi : irr ρ) :
    ∃ W, simple p ρ W := by
  classical
  let candidates := {W : L V | stable ρ p.ker W ∧ W ≠ ⊤}
  let pattern := fun W : L V => {I : Set Q | cap ρ s W I ≠ ⊥}
  have h0 : candidates.Nonempty := by
    refine ⟨⊥,?_,bot_ne_top⟩
    intro g _ v h
    simp at h
    simp [h]
  obtain ⟨W,⟨st,ne⟩,mx⟩ := Set.Finite.exists_maximalFor' pattern candidates (Set.toFinite _) h0
  let bad := {I : Set Q | cap ρ s W I = ⊥}
  obtain ⟨I,hI,mi⟩ := (Set.toFinite bad).exists_minimal ⟨Set.univ,capBot hs hi st ne⟩
  change cap ρ s W I = ⊥ at hI
  obtain ⟨i,hi'⟩ : I.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h] at hI
    simp [cap] at hI
  let A := cap ρ s W (I \ {i})
  have na : A ≠ ⊥ := by
    intro e
    have e' : I ⊆ I \ {i} := mi (show I \ {i} ∈ bad from e) Set.sdiff_subset
    exact (e' hi').2 rfl
  have inter (v : V) (hv : v ∈ A) (hw : ρ (s i) v ∈ W) : v = 0 := by
    have he : v ∈ cap ρ s W I := by
      rw [capMem]
      intro j hj
      by_cases e : j = i
      · rwa [e]
      exact capMem.mp hv j ⟨hj,e⟩
    rwa [hI,Submodule.mem_bot] at he
  refine ⟨A,na,capStable st _,?_⟩
  intro U hu su
  by_cases eu : U = ⊥
  · exact .inl eu
  right
  let Z := W ⊔ move ρ (s i) U
  have eZ : Z = ⊤ := by
    by_contra nZ
    have stz : Z ∈ candidates := ⟨st.sup (su.move _),nZ⟩
    have inc : pattern W ⊆ pattern Z := by
      intro J hJ
      obtain ⟨v,hv,nv⟩ := (Submodule.ne_bot_iff _).mp hJ
      exact (Submodule.ne_bot_iff _).mpr ⟨v,capMem.mpr (fun j hj => (show W ≤ Z from le_sup_left) (capMem.mp hv j hj)),nv⟩
    have eq : pattern Z ⊆ pattern W := mx stz inc
    obtain ⟨v,hv,nv⟩ := (Submodule.ne_bot_iff U).mp eu
    have he : I ∈ pattern Z := by
      refine (Submodule.ne_bot_iff _).mpr ⟨v,capMem.mpr ?_,nv⟩
      intro j hj
      by_cases e : j = i
      · subst j
        exact (show move ρ (s i) U ≤ Z from le_sup_right) (show ρ (s i) v ∈ move ρ (s i) U from ⟨v,hv,rfl⟩)
      exact (show W ≤ Z from le_sup_left) (capMem.mp (hu hv) j ⟨hj,e⟩)
    exact (eq he) hI
  refine le_antisymm hu ?_
  intro v hv
  have hz : ρ (s i) v ∈ Z := by rw [eZ]; trivial
  obtain ⟨x,hx,y,⟨u,hu',rfl⟩,e⟩ := Submodule.mem_sup.mp hz
  have he : ρ (s i) (v-u) = x := by
    rw [map_sub,sub_eq_iff_eq_add]
    exact e.symm
  have h0 := inter _ (A.sub_mem hv (hu hu')) (he.symm ▸ hx)
  exact (sub_eq_zero.mp h0).symm ▸ hu'

def cover (ρ : G →* (V ≃ₗ[ℂ] V)) (s : Q → G) (W : L V) (I : Set Q) : L V :=
  ⨆ i ∈ I, move ρ (s i) W

omit [CommGroup Q] in
lemma coverLe {I : Set Q} {W : L V} {i : Q} (h : i ∈ I) :
    move ρ (s i) W ≤ cover ρ s W I := le_iSup₂_of_le i h le_rfl

lemma stable.cover {W : L V} (h : stable ρ p.ker W) (I : Set Q) :
    stable ρ p.ker (cover ρ s W I) := by
  intro g hg
  suffices he : U05Packet.cover ρ s W I ≤ (U05Packet.cover ρ s W I).comap (ρ g).toLinearMap from fun _ hv => he hv
  apply iSup₂_le
  intro i hi v hv
  exact coverLe hi ((h.move (s i)) g hg v hv)

lemma coverTop (hs : ∀ q, p (s q) = q) (hi : irr ρ) {W : L V} (h : simple p ρ W) :
    cover ρ s W Set.univ = ⊤ := by
  let T := cover ρ s W Set.univ
  have st : stable ρ ⊤ T := by
    intro g _
    suffices he : T ≤ T.comap (ρ g).toLinearMap from fun _ hv => he hv
    apply iSup₂_le
    intro i _
    rw [← Submodule.map_le_iff_le_comap]
    change move ρ g (move ρ (s i) W) ≤ T
    rw [move_mul,move_eq h.2.1 (hs (p (g*s i))).symm]
    exact coverLe (Set.mem_univ _)
  refine (hi T st).resolve_left fun e => (h.move (s 1)).1 (bot_unique ?_)
  exact (coverLe (Set.mem_univ _)).trans e.le

lemma coverSplit [Fintype Q] (hs : ∀ q, p (s q) = q) (hi : irr ρ) {W : L V} (h : simple p ρ W) :
    ∃ I : Set Q, cover ρ s W I = ⊤ ∧ ∀ i ∈ I,
      IsCompl (move ρ (s i) W) (cover ρ s W (I \ {i})) := by
  classical
  let good := {I : Set Q | cover ρ s W I = ⊤}
  obtain ⟨I,hI,mi⟩ := (Set.toFinite good).exists_minimal ⟨Set.univ,coverTop hs hi h⟩
  refine ⟨I,hI,?_⟩
  intro i hi'
  let A := move ρ (s i) W
  let B := cover ρ s W (I \ {i})
  have sa := h.move (s i)
  have sb : stable ρ p.ker B := h.2.1.cover _
  have st : stable ρ p.ker (A ⊓ B) := fun g hg v hv =>
    ⟨sa.2.1 g hg v hv.1, sb g hg v hv.2⟩
  have co : A ⊔ B = ⊤ := by
    apply top_unique
    change cover ρ s W I = ⊤ at hI
    rw [← hI]
    apply iSup₂_le
    intro j hj
    by_cases e : j = i
    · subst j; exact le_sup_left
    exact (coverLe (show j ∈ I \ {i} from ⟨hj,e⟩)).trans le_sup_right
  have dis : A ⊓ B = ⊥ := by
    refine (sa.2.2 (A ⊓ B) inf_le_left st).resolve_right ?_
    intro eq
    have ab : A ≤ B := inf_eq_left.mp eq
    rw [sup_eq_right.mpr ab] at co
    have a : I ⊆ I \ {i} := mi (show I \ {i} ∈ good from co) Set.sdiff_subset
    exact (a hi').2 rfl
  exact ⟨disjoint_iff.mpr dis,codisjoint_iff.mpr co⟩

lemma projE {W Z : L V} (hw : stable ρ p.ker W) (hz : stable ρ p.ker Z) (h : IsCompl W Z) :
    E p ρ (W.projection Z h) := by
  intro g hg v
  let P := W.projection Z h
  have a := hw g hg _ (Submodule.projection_apply_mem h v)
  have b := hz g hg _ (Submodule.sub_projection_mem h v)
  rw [map_sub] at b
  have e := Submodule.projection_apply_right h ⟨_,b⟩
  change P (ρ g v - ρ g (P v)) = 0 at e
  rw [map_sub,sub_eq_zero] at e
  exact e.trans (Submodule.projection_apply_left h ⟨_,a⟩)

end Restrict

variable {J : Type} [Fintype J] {W : J → L V} {P : J → M V}

def splitRep (p : G →* Q) (ρ : G →* (V ≃ₗ[ℂ] V)) (W : J → L V) (P : J → M V) :=
  (∀ i, simple p ρ (W i)) ∧ (∀ i, E p ρ (P i)) ∧ (∀ i v, P i v ∈ W i) ∧
  (∀ i v, v ∈ W i → P i v = v) ∧ (∀ i j, i ≠ j → ∀ v, v ∈ W j → P i v = 0) ∧
  (∑ i, P i) = 1 ∧ ∀ i j, ∃ g, move ρ g (W i) = W j

lemma obtainSplit [Nontrivial V] [Fintype Q] {s : Q → G}
    (hs : ∀ q, p (s q) = q) (hi : irr ρ) :
    ∃ (I : Set Q) (_ : Fintype I) (W : I → L V) (P : I → M V), splitRep p ρ W P := by
  classical
  obtain ⟨A,ha⟩ := getSimple hs hi
  obtain ⟨I,ht,hc⟩ := coverSplit hs hi ha
  let W := fun i : I => move ρ (s i.val) A
  let B := fun i : I => cover ρ s A (I \ {i.val})
  let P := fun i : I => (W i).projection (B i) (hc i.val i.property)
  have fix (i : I) (v : V) (hv : v ∈ W i) : P i v = v :=
    Submodule.projection_apply_left _ ⟨_,hv⟩
  have kill (i j : I) (he : i ≠ j) (v : V) (hv : v ∈ W j) : P i v = 0 := by
    have m : j.val ∈ I \ {i.val} := ⟨j.property,fun h => he (Subtype.ext (Eq.symm h))⟩
    exact Submodule.projection_apply_right _ ⟨_,coverLe m hv⟩
  refine ⟨I,inferInstance,W,P,fun i => ha.move _,fun i => projE (ha.2.1.move _) (ha.2.1.cover _) _,
    fun i v => Submodule.projection_apply_mem _ _,fix,kill,?_,?_⟩
  · have he : cover ρ s A I ≤ LinearMap.ker ((∑ i, P i) - 1) := by
      apply iSup₂_le
      intro i hi' v hv
      let a : I := ⟨i,hi'⟩
      rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero,LinearMap.sum_apply,
        Finset.sum_eq_single a]
      · exact fix a v hv
      · exact fun j _ hj => kill j a hj v hv
      · simp
    rw [ht,top_le_iff,LinearMap.ker_eq_top,sub_eq_zero] at he
    exact he
  intro i j
  refine ⟨s j.val * (s i.val)⁻¹,?_⟩
  unfold W
  rw [move_mul,inv_mul_cancel_right]

lemma splitRep.atom (h : splitRep p ρ W P) (i : J) : simple p ρ (W i) := h.1 _
lemma splitRep.mem (h : splitRep p ρ W P) (i : J) : E p ρ (P i) := h.2.1 _
lemma splitRep.img (h : splitRep p ρ W P) (i : J) (v : V) : P i v ∈ W i := h.2.2.1 _ _
lemma splitRep.fix (h : splitRep p ρ W P) (i : J) (v : V) (hv : v ∈ W i) : P i v = v :=
  h.2.2.2.1 i v hv
lemma splitRep.kill (h : splitRep p ρ W P) (i j : J) (ne : i ≠ j) (v : V) (hv : v ∈ W j) :
    P i v = 0 := h.2.2.2.2.1 i j ne v hv
lemma splitRep.sum (h : splitRep p ρ W P) : ∑ i, P i = 1 := h.2.2.2.2.2.1
lemma splitRep.transitive (h : splitRep p ρ W P) (i j : J) : ∃ g, move ρ g (W i) = W j :=
  h.2.2.2.2.2.2 _ _
lemma splitRep.nz (h : splitRep p ρ W P) (i : J) : P i ≠ 0 := by
  obtain ⟨x,hx,n⟩ := (Submodule.ne_bot_iff _).mp (h.atom i).1
  intro e
  exact n ((h.fix _ _ hx).symm.trans (DFunLike.congr_fun e x))

def col (p : G →* Q) (ρ : G →* (V ≃ₗ[ℂ] V)) (P : J → M V) (i : J) : L (M V) :=
  alg p ρ ⊓ LinearMap.ker (LinearMap.mulRight ℂ (P i) - LinearMap.id)
def link (p : G →* Q) (ρ : G →* (V ≃ₗ[ℂ] V)) (U Z : L V) :=
  ∃ T, E p ρ T ∧ U.map T = Z
def cls (p : G →* Q) (ρ : G →* (V ≃ₗ[ℂ] V)) (W : J → L V) (i : J) :=
  {j | link p ρ (W i) (W j)}
def corner (p : G →* Q) (ρ : G →* (V ≃ₗ[ℂ] V)) (W : J → L V) (P : J → M V)
    (i j : J) (T : M V) := T ∈ col p ρ P i ∧ ∀ v, T v ∈ W j

omit [Fintype J] in
lemma memCol (p : G →* Q) (ρ : G →* (V ≃ₗ[ℂ] V)) (P : J → M V) (i : J) {T : M V} :
    T ∈ col p ρ P i ↔ E p ρ T ∧ T * P i = T := by
  rw [col,Submodule.mem_inf,memAlg,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
  rfl

variable {i j k : J} {T R : M V}
lemma splitRep.sq (h : splitRep p ρ W P) (i : J) : P i * P i = P i :=
  LinearMap.ext fun v => h.fix i _ (h.img i v)
lemma splitRep.off (h : splitRep p ρ W P) (e : i ≠ j) : P i * P j = 0 :=
  LinearMap.ext fun v => h.kill i j e _ (h.img j v)
lemma splitRep.colOf (h : splitRep p ρ W P) (a : E p ρ T) (i : J) : T * P i ∈ col p ρ P i :=
  (memCol ..).mpr ⟨a.mul (h.mem i), by rw [mul_assoc,h.sq]⟩
lemma splitRep.diag (h : splitRep p ρ W P) (i : J) : P i ∈ col p ρ P i :=
  (memCol ..).mpr ⟨h.mem i,h.sq i⟩
omit [Fintype J] in
lemma colEq (a : T ∈ col p ρ P i) (v : V) : T (P i v) = T v :=
  DFunLike.congr_fun ((memCol ..).mp a).2 v

lemma link.refl (p : G →* Q) (ρ : G →* (V ≃ₗ[ℂ] V)) (U : L V) : link p ρ U U := by
  refine ⟨1,fun _ _ _ => rfl,?_⟩
  exact Submodule.map_id _
lemma link.trans {U Z Y : L V} (a : link p ρ U Z) (b : link p ρ Z Y) : link p ρ U Y := by
  obtain ⟨A,hA,rfl⟩ := a
  obtain ⟨B,hB,rfl⟩ := b
  refine ⟨B * A,hB.mul hA,?_⟩
  ext v
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,⟨_,hx,rfl⟩,rfl⟩
  rintro ⟨y,⟨x,hx,rfl⟩,rfl⟩
  exact ⟨_,hx,rfl⟩
lemma link.move {U Z : L V} (a : link p ρ U Z) (g : G) :
    link p ρ (move ρ g U) (move ρ g Z) := by
  obtain ⟨A,hA,rfl⟩ := a
  refine ⟨_,hA.conj g,?_⟩
  ext v
  rw [move_mem]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [conjApp,undo']
    exact ⟨_,move_mem.mp hx,rfl⟩
  rintro ⟨x,hx,he⟩
  refine ⟨ρ g x,⟨_,hx,rfl⟩,?_⟩
  rw [conjApp,undo',he,undo]

lemma splitRep.onto (h : splitRep p ρ W P) (a : corner p ρ W P i j T) (n : T ≠ 0) :
    (W i).map T = W j := by
  have st : stable ρ p.ker ((W i).map T) := by
    rintro g hg _ ⟨v,hv,rfl⟩
    exact ⟨_,(h.atom i).2.1 g hg _ hv,((memCol ..).mp a.1).1 g hg _⟩
  have le : (W i).map T ≤ W j := by rintro _ ⟨v,_,rfl⟩; exact a.2 v
  refine ((h.atom j).2.2 _ le st).resolve_left ?_
  intro e
  apply n
  apply LinearMap.ext
  intro v
  have t : T v ∈ (W i).map T := ⟨_,h.img _ _,colEq a.1 v⟩
  rw [e,Submodule.mem_bot] at t
  exact t

lemma splitRep.has (h : splitRep p ρ W P) (a : j ∈ cls p ρ W i) :
    ∃ T, corner p ρ W P i j T ∧ T ≠ 0 := by
  obtain ⟨R,hR,he⟩ := a
  refine ⟨R * P i,⟨h.colOf hR i,?_⟩,?_⟩
  · intro v
    rw [← he]
    exact ⟨_,h.img i v,rfl⟩
  intro hz
  obtain ⟨x,hx,n⟩ := (Submodule.ne_bot_iff _).mp (h.atom j).1
  rw [← he] at hx
  obtain ⟨v,hv,rfl⟩ := hx
  apply n
  have hv' : R (P i v) = 0 := DFunLike.congr_fun hz v
  rwa [h.fix i v hv] at hv'

section Columns

omit [Fintype J] in
lemma colFinite [FiniteDimensional ℂ (alg p ρ)] (P : J → M V) (i : J) :
    FiniteDimensional ℂ (col p ρ P i) :=
  Submodule.finiteDimensional_of_le (show col p ρ P i ≤ alg p ρ from inf_le_left)

variable [FiniteDimensional ℂ (alg p ρ)]

lemma splitRep.colLe (h : splitRep p ρ W P) (i j : J) :
    finrank ℂ (col p ρ P i) ≤ finrank ℂ (col p ρ P j) := by
  let _ := colFinite (p:=p) (ρ:=ρ) P j
  obtain ⟨g,hg⟩ := h.transitive i j
  let f : col p ρ P i →ₗ[ℂ] col p ρ P j :=
    ((LinearMap.mulRight ℂ (P j)).comp (conjOp ρ g)).restrict
      (fun _ hx => h.colOf (((memCol ..).mp hx).1.conj g) j)
  apply LinearMap.finrank_le_finrank_of_injective (f:=f)
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro T e
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  have m : ρ g (P i v) ∈ W j := by rw [← hg]; exact ⟨_,h.img i v,rfl⟩
  have a : ρ g (T.val (ρ g⁻¹ (P j (ρ g (P i v))))) = 0 :=
    DFunLike.congr_fun (congrArg Subtype.val e) (ρ g (P i v))
  rw [h.fix j _ m,undo',colEq T.property,map_eq_zero_iff _ (ρ g).injective] at a
  exact a

lemma splitRep.colSame (h : splitRep p ρ W P) (i j : J) :
    finrank ℂ (col p ρ P i) = finrank ℂ (col p ρ P j) :=
  le_antisymm (h.colLe i j) (h.colLe j i)

omit [FiniteDimensional ℂ (alg p ρ)] [Fintype J] in
def pre (a : corner p ρ W P i j T) : col p ρ P j →ₗ[ℂ] col p ρ P i :=
  (LinearMap.mulRight ℂ T).restrict fun v hv =>
    (memCol ..).mpr ⟨((memCol ..).mp hv).1.mul ((memCol ..).mp a.1).1,
      by rw [LinearMap.mulRight_apply,mul_assoc,((memCol ..).mp a.1).2]⟩

omit [FiniteDimensional ℂ (alg p ρ)] in
lemma splitRep.preInj (h : splitRep p ρ W P) (a : corner p ρ W P i j T) (n : T ≠ 0) :
    Function.Injective (pre a) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro R e
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  have m := h.img j v
  rw [← h.onto a n] at m
  obtain ⟨w,_,hw⟩ := m
  have b : R.val (T w) = 0 := DFunLike.congr_fun (congrArg Subtype.val e) w
  rw [hw,colEq R.property] at b
  exact b

lemma splitRep.cornerProp (h : splitRep p ρ W P) (a : corner p ρ W P i j T) (n : T ≠ 0)
    (b : corner p ρ W P i j R) : ∃ c : ℂ, R = c • T := by
  let _ := colFinite (p:=p) (ρ:=ρ) P i
  let _ := colFinite (p:=p) (ρ:=ρ) P j
  let _ : Nontrivial (col p ρ P j) :=
    ⟨⟨⟨_,h.diag j⟩,0,fun e => h.nz j (congrArg Subtype.val e)⟩⟩
  let e := LinearEquiv.ofBijective (pre a)
    ⟨h.preInj a n,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (h.colSame j i)).mp (h.preInj a n)⟩
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue (e.symm.toLinearMap.comp (pre b))
  obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
  have q : e.symm (pre b v) = c • v := hv.apply_eq_smul
  have eq : v.val * R = c • (v.val * T) := by
    have he := congrArg e q
    rw [e.apply_symm_apply,map_smul] at he
    exact congrArg Subtype.val he
  refine ⟨c,?_⟩
  have d : corner p ρ W P i j (R - c • T) :=
    ⟨(col p ρ P i).sub_mem b.1 ((col p ρ P i).smul_mem _ a.1),
      fun x => (W j).sub_mem (b.2 x) ((W j).smul_mem _ (a.2 x))⟩
  by_contra hn
  apply hv.2
  apply h.preInj d (sub_ne_zero.mpr hn)
  rw [map_zero]
  apply Subtype.ext
  change v.val * (R - c • T) = 0
  rw [mul_sub,mul_smul_comm,eq,sub_self]

omit [FiniteDimensional ℂ (alg p ρ)] in
lemma splitRep.cut (h : splitRep p ρ W P) (a : T ∈ col p ρ P i) (j : J) :
    corner p ρ W P i j (P j * T) :=
  ⟨(memCol ..).mpr ⟨(h.mem j).mul ((memCol ..).mp a).1,
    by rw [mul_assoc,((memCol ..).mp a).2]⟩,fun v => h.img j _⟩

lemma splitRep.colRank (h : splitRep p ρ W P) (i : J) :
    finrank ℂ (col p ρ P i) = Nat.card (cls p ρ W i) := by
  classical
  choose B hB nB using fun j : cls p ρ W i => h.has j.property
  refine (frame (col p ρ P i) (fun j => LinearMap.mulLeft ℂ (P j)) (cls p ρ W i) B
    (fun j => (hB j).1) nB ?_ ?_ ?_ ?_).2
  · intro u v
    split
    · subst v
      exact LinearMap.ext fun x => h.fix _ _ ((hB u).2 x)
    next he =>
      exact LinearMap.ext fun x => h.kill _ _ (fun a => he (Subtype.ext a)) _ ((hB v).2 x)
  · intro T _
    simp only [LinearMap.mulLeft_apply,← Finset.sum_mul,h.sum,one_mul]
  · intro T hT j n
    exact ⟨_,((memCol ..).mp (h.cut hT j).1).1,h.onto (h.cut hT j) n⟩
  exact fun _ hT j => h.cornerProp (hB j) (nB j) (h.cut hT j.val)

lemma splitRep.clsCard (h : splitRep p ρ W P) (i j : J) :
    Nat.card (cls p ρ W i) = Nat.card (cls p ρ W j) := by
  rw [← h.colRank,← h.colRank,h.colSame i j]

lemma splitRep.clsEq (h : splitRep p ρ W P) (i j : J) :
    cls p ρ W i = cls p ρ W j ↔ link p ρ (W i) (W j) := by
  classical
  constructor
  · intro e
    change j ∈ cls p ρ W i
    rw [e]
    exact link.refl p ρ _
  intro a
  apply Eq.symm
  apply Set.eq_of_subset_of_card_le (fun k b => a.trans b)
  simpa only [Nat.card_eq_fintype_card] using (h.clsCard i j).le

lemma splitRep.dim (h : splitRep p ρ W P) (i : J) :
    finrank ℂ (alg p ρ) = Fintype.card J * Nat.card (cls p ρ W i) := by
  classical
  let _ : ∀ j, FiniteDimensional ℂ (col p ρ P j) := colFinite P
  let a : alg p ρ →ₗ[ℂ] (∀ j, col p ρ P j) :=
    LinearMap.pi fun j => (LinearMap.mulRight ℂ (P j)).restrict
      fun _ ht => h.colOf ((memAlg ..).mp ht) j
  have inj : Function.Injective a := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro T e
    have he (j : J) : T.val * P j = 0 := congrArg Subtype.val (congrFun e j)
    apply Subtype.ext
    change T.val = 0
    calc
      T.val = T.val * ∑ j, P j := by rw [h.sum,mul_one]
      _ = 0 := by simp only [Finset.mul_sum,he,Finset.sum_const_zero]
  have sur : Function.Surjective a := by
    intro f
    have m : ∑ j, (f j).val ∈ alg p ρ := Submodule.sum_mem _ fun j _ =>
      (memAlg ..).mpr ((memCol ..).mp (f j).property).1
    refine ⟨⟨_,m⟩,?_⟩
    ext1 j
    apply Subtype.ext
    change (∑ k, (f k).val) * P j = (f j).val
    rw [Finset.sum_mul,Finset.sum_eq_single j]
    · exact ((memCol ..).mp (f j).property).2
    · intro k _ ne
      calc
        (f k).val * P j = (f k).val * P k * P j := by rw [((memCol ..).mp (f k).property).2]
        _ = 0 := by rw [mul_assoc,h.off ne,mul_zero]
    · simp
  rw [(LinearEquiv.ofBijective a ⟨inj,sur⟩).finrank_eq,Module.finrank_pi_fintype]
  have he (j : J) := (h.colSame j i).trans (h.colRank i)
  simp [he]

lemma splitRep.index (h : splitRep p ρ W P) (i₀ : J) :
    ∃ (r m : ℕ) (u : Fin r × Fin m ≃ J), 0 < r ∧ 0 < m ∧ m = Nat.card (cls p ρ W i₀) ∧
    (∀ i j k l, i = k ↔ link p ρ (W (u (i,j))) (W (u (k,l)))) := by
  classical
  let C := cls p ρ W
  let r := Nat.card (Set.range C)
  let m := Nat.card (C i₀)
  let b := Finite.equivFin (Set.range C)
  let a : J → Fin r := b ∘ Set.rangeFactorization C
  have hs : Function.Surjective a := b.surjective.comp Set.rangeFactorization_surjective
  have he (x y : J) : a x = a y ↔ link p ρ (W x) (W y) := by
    rw [← h.clsEq]
    exact b.injective.eq_iff.trans Subtype.ext_iff
  have card (i : Fin r) : Nat.card {j // a j = i} = m := by
    obtain ⟨x,rfl⟩ := hs i
    have t : {j | a j = a x} = C x := Set.ext fun j => eq_comm.trans (he x j)
    change Nat.card ↥{j | a j = a x} = m
    rw [t]
    exact h.clsCard x i₀
  let f (i : Fin r) : Fin m ≃ {j // a j = i} := (Finite.equivFinOfCardEq (card i)).symm
  let u : Fin r × Fin m → J := fun z => (f z.1 z.2).val
  have hu (i j) : a (u (i,j)) = i := (f i j).property
  have bij : Function.Bijective u := by
    constructor
    · rintro ⟨i,j⟩ ⟨k,l⟩ e
      have t : i = k := (hu i j).symm.trans ((congrArg a e).trans (hu k l))
      subst k
      have t' : j = l := (f i).injective (Subtype.ext e)
      rw [t']
    intro z
    let y : {w // a w = a z} := ⟨z,rfl⟩
    exact ⟨(a z,(f (a z)).symm y),congrArg Subtype.val ((f _).apply_symm_apply y)⟩
  have _ : Nonempty (Set.range C) := ⟨Set.rangeFactorization C i₀⟩
  have _ : Nonempty (C i₀) := ⟨⟨i₀,link.refl p ρ _⟩⟩
  refine ⟨r,m,Equiv.ofBijective u bij,Nat.card_pos,Nat.card_pos,rfl,?_⟩
  intro i j k l
  change i = k ↔ link p ρ (W (u (i,j))) (W (u (k,l)))
  rw [← he,hu,hu]

end Columns

lemma splitRep.multOne (h : splitRep p ρ W P) (i : J)
    (comm : ∀ A B, E p ρ A → E p ρ B → A*B=B*A) : Nat.card (cls p ρ W i) = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨i,link.refl p ρ _⟩,?_⟩
  intro j
  apply Subtype.ext
  change j.val = i
  by_contra e
  obtain ⟨A,a,n⟩ := h.has j.property
  obtain ⟨b,t⟩ := (memCol ..).mp a.1
  have u : P j.val * A = A := LinearMap.ext fun x => h.fix _ _ (a.2 x)
  apply n
  calc
    A = P j.val * A := u.symm
    _ = A * P j.val := comm _ _ (h.mem _) b
    _ = A * P i * P j.val := by rw [t]
    _ = 0 := by rw [mul_assoc,h.off (Ne.symm e),mul_zero]

lemma splitRep.nonempty [Nontrivial V] (h : splitRep p ρ W P) : Nonempty J := by
  by_contra! he
  exact one_ne_zero (α:=M V) (by rw [← h.sum]; simp)

variable {r m : ℕ}
lemma splitRep.decomp (h : splitRep p ρ W P) (u : Fin r × Fin m ≃ J) (v : V) :
    ∃! w : Fin r → Fin m → V,
      (∀ i j, w i j ∈ W (u (i,j))) ∧ v = ∑ i, ∑ j, w i j := by
  classical
  refine ⟨fun i j => P (u (i,j)) v,⟨fun i j => h.img _ _,?_⟩,?_⟩
  · have a := u.sum_comp (fun i => P i v)
    rw [Fintype.sum_prod_type,← LinearMap.sum_apply,h.sum] at a
    exact a.symm
  rintro w ⟨hw,he⟩
  funext i j
  rw [he,← Fintype.sum_prod_type' w,map_sum,Finset.sum_eq_single (i,j)]
  · exact (h.fix _ _ (hw i j)).symm
  · exact fun b _ hb => h.kill _ _ (u.injective.ne hb.symm) _ (hw b.1 b.2)
  · simp

lemma splitRep.connect (h : splitRep p ρ W P) (u : Fin r × Fin m ≃ J) (hm : 0 < m)
    (a : ∀ i j k l, i = k ↔ link p ρ (W (u (i,j))) (W (u (k,l)))) (i k : Fin r) :
    ∃ g, ∀ j, link p ρ (move ρ g (W (u (i,j)))) (W (u (k,j))) := by
  let z : Fin m := ⟨0,hm⟩
  obtain ⟨g,hg⟩ := h.transitive (u (i,z)) (u (k,z))
  refine ⟨g,fun j => ?_⟩
  have t := ((a i j i z).mp rfl).move g
  rw [hg] at t
  exact t.trans ((a k z k j).mp rfl)

end
end U05Packet

open U05Packet

theorem Conjectures.Liuxiv.PacketTwistOrthogonality : (∀ (G Q V : Type) [Group G] [CommGroup Q] [Fintype Q]
    [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (p : G →* Q) (s : Q → G) (ρ : G →* (V ≃ₗ[ℂ] V)),
    (∀ q, p (s q) = q) →
    let stable := fun (H : Subgroup G) (W : Submodule ℂ V) =>
      ∀ g ∈ H, ∀ v ∈ W, ρ g v ∈ W
    (∀ W, stable ⊤ W → W = ⊥ ∨ W = ⊤) →
    (∀ T : Module.End ℂ V, (∀ g v, T (ρ g v) = ρ g (T v)) → ∃ c : ℂ, T = c • 1) →
    let N := p.ker
    let X := Q →* ℂˣ
    let twist := fun (χ : X) (T : Module.End ℂ V) =>
      ∀ g v, ρ g (T v) = (χ (p g) : ℂ) • T (ρ g v)
    let S := {χ : X | ∃ T : Module.End ℂ V, T ≠ 0 ∧ twist χ T}
    let E := fun T : Module.End ℂ V => ∀ g ∈ N, ∀ v, T (ρ g v) = ρ g (T v)
    let proj := fun (χ : X) (T : Module.End ℂ V) =>
      (Fintype.card Q : ℂ)⁻¹ • ∑ q : Q, ((χ q : ℂ)⁻¹) •
        ((ρ (s q)).toLinearMap * T * (ρ (s q)⁻¹).toLinearMap)
    Finite X ∧
    (∀ T, E T → (∀ χ, twist χ (proj χ T)) ∧
      (∀ χ ψ, proj χ (proj ψ T) = @ite _ (χ = ψ) (Classical.propDecidable _) (proj ψ T) 0) ∧
      ∀ [Fintype X], ∑ χ : X, proj χ T = T) ∧
    ∃ (r m : ℕ) (W : Fin r → Fin m → Submodule ℂ V), 0 < r ∧ 0 < m ∧
      Nat.card S = r * m ^ 2 ∧ (IsCyclic Q → m = 1) ∧
      (∀ i j, W i j ≠ ⊥ ∧ stable N (W i j) ∧
        ∀ U ≤ W i j, stable N U → U = ⊥ ∨ U = W i j) ∧
      (∀ v : V, ∃! w : Fin r → Fin m → V,
        (∀ i j, w i j ∈ W i j) ∧ v = ∑ i, ∑ j, w i j) ∧
      (∀ i k, ∃ g : G, ∀ j, ∃ T : Module.End ℂ V, E T ∧
        ((W i j).map (ρ g).toLinearMap).map T = W k j) ∧
      ∀ i j k l, (i = k ↔
        ∃ T : Module.End ℂ V, E T ∧ (W i j).map T = W k l)) := by
  classical
  intro G Q V _ _ _ _ _ _ p s ρ hs stable hi hc N X twist S E proj
  have eq (χ : X) (T : M V) : proj χ T = U05Packet.proj ρ s χ T :=
    (projDef ρ s χ T).symm
  refine ⟨inferInstance,?_,?_⟩
  · intro T hT
    simp only [eq]
    refine ⟨projTwist hs hT,fun χ ψ => projOn hs (projTwist hs hT ψ) χ,?_⟩
    intro inst
    exact projSum hs hT
  obtain ⟨hf,hd⟩ := algDim (ρ:=ρ) hs hi hc
  obtain ⟨I,fi,W,P,h⟩ := obtainSplit (ρ:=ρ) hs hi
  obtain ⟨a⟩ := h.nonempty
  obtain ⟨r,m,u,hr,hm,he,rel⟩ := h.index a
  refine ⟨r,m,(fun i j => W (u (i,j))),hr,hm,?_,?_,fun i j => h.atom _,h.decomp u,
    h.connect u hm rel,rel⟩
  · have t : Fintype.card I = r * m := by
      rw [← Fintype.card_congr u,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    change Nat.card (pack p ρ) = r * m ^ 2
    rw [← hd,h.dim a,t,← he,mul_assoc,pow_two]
  intro cy
  exact he.trans (h.multOne a (fun _ _ b c => cyclicAlg hs hi hc cy b c))
