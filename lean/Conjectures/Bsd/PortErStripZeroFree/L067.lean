import Conjectures.Bsd.PortErStripZeroFree.L042
import Conjectures.Bsd.PortErStripZeroFree.L054
import Conjectures.Bsd.PortErStripZeroFree.L061

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- ChargedBits/ChargeProjections.lean
section
noncomputable section
namespace GaussianFoundations
open Equiv
namespace TestsBoundedBy
variable {β : Type} {I J : Set β} {γ δ : Perm (β → Bool)}

theorem isGate_mono (h : IsGate I γ) (l : I ⊆ J) : IsGate J γ := ⟨fun x b m => h.writes x b (mt (@l b) m), fun x y e b m => by
  by_cases i : b ∈ I; exacts [h.reads x y (fun b m => e b (l m)) b i, by rw [h.writes _ _ i, h.writes _ _ i, e b m]]⟩

theorem isGate_mul (h : IsGate I γ) (h' : IsGate I δ) : IsGate I (γ * δ) :=
  ⟨fun _ b m => (h.writes _ b m).trans (h'.writes _ b m), fun x y e => h.reads _ _ (h'.reads x y e)⟩

theorem mul_comm_of_isGate_of_disjoint (h : IsGate I γ) (h' : IsGate J δ) (d : Disjoint I J) : γ * δ = δ * γ := by
  have k {I J} {γ δ : Perm (β → Bool)} (h : IsGate I γ) (h' : IsGate J δ) (d : Disjoint I J) x b (m : b ∈ I) : γ (δ x) b = δ (γ x) b :=
    (h.reads _ x (fun b m => h'.writes _ _ (d.notMem_of_mem_left m)) b m).trans (h'.writes _ _ (d.notMem_of_mem_left m)).symm
  ext x b
  by_cases i : b ∈ I; exact k h h' d x b i
  by_cases j : b ∈ J; exact (k h' h d.symm x b j).symm
  simp [h.writes _ _ i, h'.writes _ _ j]

def bits : Perm β →* Perm (β → Bool) := .mk' (·.arrowCongr (.refl _)) fun _ _ => rfl

@[simp] theorem bits_apply (σ : Perm β) (x b) : bits σ x b = x (σ.symm b) := rfl

theorem isGate_bits {σ : Perm β} (h : ∀ s ∉ I, σ s = s) : IsGate I (bits σ) :=
  ⟨fun x b m => congrArg x (σ.symm_apply_eq.2 (h b m).symm), fun x y e b m => e _ (by_contra fun n => n (by rwa [← h _ n, apply_symm_apply]))⟩

theorem isGate_conj_bits (h : IsGate I γ) (σ : Perm β) : IsGate (σ '' I) (bits σ * γ * bits σ⁻¹) :=
  ⟨fun x b m => (h.writes _ _ (by simpa using m)).trans (congrArg x (σ.apply_symm_apply b)),
    fun x y e b m => h.reads _ _ (fun a m => e _ ⟨a, m, rfl⟩) _ (by simpa using m)⟩

end TestsBoundedBy

theorem TestsBoundedBy.exists_size {K : Type} [Field K] [NumberField K] (a : Large K) : ∃ D, SizeLe a.1 D :=
  a.2.imp fun _ h v _ l => .of_forall fun n i j => (h v n i j).trans (by gcongr)

namespace FirstWorld
open TestsBoundedBy Lin.Sub
variable {K : Type} [Field K] [NumberField K] {L : Lin} [Ranked L] [Complete L] [Degrees L] (W : FirstWorld K L) (ξ η : Site →₀ ℝ) (s t : ℝ)

theorem linear : Flag.Additive W.q ∧ ∀ c ≥ (0 : ℝ), ∀ ξ, W.q (c • ξ) = c • W.q ξ :=
  let ⟨c, _, h⟩ := W.pair_q
  Flag.linear_of_pair (c • Finsupp.linearCombination ℝ Finsupp.lapply) fun _ _ => by simp [h, Finsupp.linearCombination_apply]

theorem compl : IsCompl (W.q ξ t) ((W.q (-ξ)).above (-t)) := Flag.isCompl_above (W.linear.1.add_neg ξ) t

theorem exists_proj : ∃ e ∈ ends (Neutral : Class L), ∀ u v, e u = v ↔ (fun _ => v) ∈ W.q ξ t ∧ (fun _ => u - v) ∈ (W.q (-ξ)).above (-t) := by
  have c := W.compl ξ t
  have a : Neutral (W.q ξ t) := W.neutral_q ξ t
  have b : Neutral ((W.q (-ξ)).above (-t)) := Flag.In.above (P := fun X => Neutral X) (W.neutral_q _) (closed_neutral _) _
  generalize W.q ξ t = A, (W.q (-ξ)).above (-t) = B at *
  have ex (u : L.M) : ∃ v, (fun _ => v) ∈ A ∧ (fun _ => u - v) ∈ B :=
    let ⟨x, h⟩ := mem_sup_iff_sub.1 (c.sup_eq_top.ge (mem_top (x := fun _ => u))); ⟨x (), h⟩
  choose f h using ex
  have e u v : f u = v ↔ (fun _ => v) ∈ A ∧ (fun _ => u - v) ∈ B := ⟨(· ▸ h u), fun k =>
    sub_eq_zero.1 (congrFun (c.inf_eq_bot.le ⟨fun_sub_mem (h u).1 k.1, by simpa using fun_sub_mem k.2 (h u).2⟩) ())⟩
  exact ⟨AddMonoidHom.mk' f fun u v => (e ..).2 ⟨add_mem (h u).1 (h v).1, add_sub_add_comm u v _ _ ▸ add_mem (h u).2 (h v).2⟩,
    ⟨A.comap .snd ⊓ B.comap (.fst - .snd), fun x => Iff.trans (by simp [Pi.sub_def]) (e ..).symm, by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))⟩, e⟩

def proj : AddMonoid.End L.M := (W.exists_proj ξ t).choose

theorem proj_ends : W.proj ξ t ∈ ends Neutral := (W.exists_proj ξ t).choose_spec.1
theorem proj_eq {u v} : W.proj ξ t u = v ↔ (fun _ => v) ∈ W.q ξ t ∧ (fun _ => u - v) ∈ (W.q (-ξ)).above (-t) := (W.exists_proj ξ t).choose_spec.2 ..
theorem proj_mem (u) : (fun _ => W.proj ξ t u) ∈ W.q ξ t := ((W.proj_eq ξ t).1 rfl).1

theorem proj_mul {a : AddMonoid.End L.M} (h : ∀ u, (fun _ => a u) ∈ W.q ξ t) : W.proj ξ t * a = a :=
  AddMonoidHom.ext fun u => (W.proj_eq ξ t).2 ⟨h u, (sub_self (a u)).symm ▸ zero_mem _⟩

theorem proj_q : ∀ x ∈ W.q η s, (fun i => W.proj ξ t (x i)) ∈ W.q η s := fun x m => by
  obtain ⟨v, a, b⟩ := mem_sup_iff_sub.1 ((Flag.split_of_pair (W.linear.1.add_neg ξ)
    (by simp [Flag.pair_comm _ (W.q η), W.linear.1.pair_neg]) t s).le m)
  convert (mem_inf.1 a).1 using 2; exact (W.proj_eq ξ t).2 ⟨a.2, b.2⟩

variable {ξ η} in
theorem mul_proj {a G} (g : IsGraph G a) (h : ∀ t, ∀ x ∈ W.q ξ t, (fun i => a (x i)) ∈ W.q η t)
    (h' : ∀ t, ∀ x ∈ W.q (-ξ) t, (fun i => a (x i)) ∈ W.q (-η) t) : a * W.proj ξ t = W.proj η t * a := by
  have : Sends G ((W.q (-ξ)).above (-t)) ((W.q (-η)).above (-t)) := le_of_tendsto_of_tendsto'
    (tendsto_const_nhds.inf_nhds (tendsto_comapSub _ (Flag.tendsto_above ..))) (tendsto_comapSub _ (Flag.tendsto_above ..)) fun t => g.sends.2 (h' t)
  refine AddMonoidHom.ext fun u => ((W.proj_eq η t (u := a u) (v := a (W.proj ξ t u))).2 ⟨h t _ (W.proj_mem ξ t u), ?_⟩).symm
  simpa using g.sends.1 this _ ((W.proj_eq ξ t (u := u)).1 rfl).2

inductive Gen (I : Finset Site) : AddMonoid.End L.M → Prop
  | mat {s : Site} (a) : s ∈ I → Gen I (W.mat s a)
  | index {σ : Perm Site} : (∀ s ∉ I, σ s = s) → Gen I (W.index σ)
  | gate {γ} : IsGate ↑I γ → Gen I (W.gate γ)
  | proj {ξ : Site →₀ ℝ} (t : ℝ) : (∀ s ∉ I, ξ s = 0) → Gen I (W.proj ξ t)

variable {I J : Finset Site} {σ : Perm Site} {γ δ : Perm (Site → Bool)} {a b : AddMonoid.End L.M}

theorem gate_map_mul (h : IsGate ↑I γ) (h' : IsGate ↑J δ) : W.gate (γ * δ) = W.gate γ * W.gate δ :=
  W.gate_mul (I := I ∪ J) (isGate_mono h (by simp)) (isGate_mono h' (by simp))

theorem index_mul' {τ} : σ ∈ finitary → τ ∈ finitary → W.index (σ * τ) = W.index σ * W.index τ :=
  fun ⟨I, a⟩ ⟨J, b⟩ => W.index_mul (I := I ∪ J) (by grind) (by grind)

theorem commute_gate_index (h : IsGate ↑I γ) : σ ∈ finitary → Commute (W.gate γ) (W.index σ) :=
  fun ⟨J, a⟩ => W.commuteGateIndex (I := I ∪ J) (isGate_mono h (by simp)) (by grind)

theorem index_proj : σ ∈ finitary → Commute (W.index σ) (W.proj ξ t) :=
  fun ⟨_, h⟩ => W.mul_proj t (W.index_morphism h).choose_spec.1 (W.index_q _ · h) (W.index_q _ · h)

theorem gen_proj (d : Disjoint I J) (h : W.Gen I a) (z : ∀ s ∉ J, ξ s = 0) : Commute a (W.proj ξ t) := by
  have z s (m : s ∈ I) := z s (Finset.disjoint_left.1 d m)
  cases h with
  | mat a => exact let ⟨_, h⟩ := exists_size a; W.mul_proj t (W.mat_morphism _ h).choose_spec.1 (W.mat_q _ _ _) (W.mat_q _ _ _)
  | index h => exact W.index_proj ξ t ⟨_, h⟩
  | gate h => exact W.mul_proj t (W.isMorphismGate h).choose_spec.1 (W.gate_q · h (by simp +contextual [z])) (W.gate_q · h (by simp +contextual [z]))
  | proj => exact W.mul_proj t (W.proj_ends ..).choose_spec.1 (W.proj_q _ _ · _) (W.proj_q _ _ · _)

theorem gen_comm (d : Disjoint I J) (h : W.Gen I a) (h' : W.Gen J b) : Commute a b := by
  have l := Finset.disjoint_left.1 d; have r := Finset.disjoint_right.1 d
  exact match h, h' with
  | h, .proj t z => W.gen_proj _ t d h z
  | .proj t z, h => (W.gen_proj _ t d.symm h z).symm
  | .mat _ i, .mat _ j => W.mat_mat _ _ fun e => l i (e ▸ j)
  | .mat a i, .index h => ((W.index_mat _ a h).trans (by rw [h _ (l i)])).symm
  | .index h, .mat a j => (W.index_mat _ a h).trans (by rw [h _ (r j)])
  | .mat a _, .gate h => (W.commuteGateMatrix _ a h).symm
  | .gate h, .mat a _ => W.commuteGateMatrix _ a h
  | .index i, .gate h => (W.commute_gate_index h ⟨_, i⟩).symm
  | .gate h, .index j => W.commute_gate_index h ⟨_, j⟩
  | .gate i, .gate j => by rw [commute_iff_eq, ← W.gate_map_mul i j, mul_comm_of_isGate_of_disjoint i j (by simpa), W.gate_map_mul j i]
  | .index i, .index j => by
    rw [commute_iff_eq, ← W.index_mul' ⟨_, i⟩ ⟨_, j⟩, (Perm.Disjoint.commute fun s => by grind).eq, W.index_mul' ⟨_, j⟩ ⟨_, i⟩]

def θ : finitary →* ends (Neutral : Class L) where
  toFun σ := ⟨W.index σ * W.gate (bits σ.1), let ⟨_, h⟩ := σ.2
    mul_mem (mor_zero.1 (W.index_morphism h)) (mor_zero.1 (W.isMorphismGate (isGate_bits h)))⟩
  map_one' := Subtype.ext (by simp [W.index_one, W.gate_one])
  map_mul' σ τ := Subtype.ext <| by
    obtain ⟨⟨I, a⟩, J, b⟩ := And.intro σ.2 τ.2
    simp only [Subgroup.coe_mul, map_mul, W.index_mul' σ.2 τ.2, W.gate_map_mul (isGate_bits a) (isGate_bits b)]
    exact (W.commute_gate_index (isGate_bits a) τ.2).symm.mul_mul_mul_comm ..

def germ : Germ L where
  gen I := {a | W.Gen I a}
  mono _ _ l _
  | .mat a h => .mat a (l h)
  | .index h => .index fun s m => h s (mt (@l s) m)
  | .gate h => .gate (isGate_mono h l)
  | .proj t h => .proj t fun s m => h s (mt (@l s) m)
  comm := W.gen_comm
  mor
  | .mat a _ => let ⟨_, h⟩ := exists_size a; ⟨_, W.mat_morphism _ h⟩
  | .index h => ⟨_, W.index_morphism h⟩
  | .gate h => ⟨_, W.isMorphismGate h⟩
  | .proj .. => ⟨_, mor_zero.2 (W.proj_ends ..)⟩
  θ := W.θ.toHomUnits
  θ_mem h := mul_mem (Subring.subset_closure (Gen.index h)) (Subring.subset_closure (Gen.gate (isGate_bits h)))
  conj {I a} σ h := by
    obtain ⟨J, f⟩ := σ.2
    have g : IsGate ↑J (bits σ.1) := isGate_bits f
    have out {s} (m : s ∉ I.image σ.1) : σ.1.symm s ∉ I := fun h => m (Finset.mem_image.2 ⟨_, h, by simp⟩)
    show ∃ b, W.Gen _ b ∧ SemiconjBy (W.index σ * W.gate (bits σ.1)) a b
    cases h with
    | mat a h => exact ⟨_, .mat a (Finset.mem_image_of_mem _ h), .mul_left (W.index_mat _ a f) (W.commuteGateMatrix _ a g)⟩
    | @index τ h =>
      have k s (m : s ∉ I.image σ.1) : (σ.1 * τ * σ.1⁻¹) s = s := by simp [h _ (out m)]
      exact ⟨_, .index k, .mul_left (by rw [SemiconjBy, ← W.index_mul' σ.2 ⟨_, h⟩, ← W.index_mul' ⟨_, k⟩ σ.2]; simp) (W.commute_gate_index g ⟨_, h⟩)⟩
    | gate h =>
      have k := isGate_conj_bits h σ.1; rw [← Finset.coe_image] at k
      exact ⟨_, .gate k, .mul_left (W.commute_gate_index k σ.2).symm (by rw [SemiconjBy, ← W.gate_map_mul g h, ← W.gate_map_mul k g]; simp)⟩
    | @proj ξ t h =>
      exact ⟨_, .proj (ξ := ξ.equivMapDomain σ.1) t fun s m => h _ (out m), .mul_left (W.index_proj _ t σ.2) <|
        W.mul_proj t (W.isMorphismGate g).choose_spec.1 (W.move_q · σ⁻¹.2.choose_spec (fun _ => rfl) fun _ => rfl)
          (W.move_q · σ⁻¹.2.choose_spec (fun _ => rfl) fun _ => rfl)⟩

end FirstWorld
end GaussianFoundations
end
end

-- ChargedBits/OperatorRelations.lean
section
noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open Equiv Filter Finsupp
open scoped Nat
variable {K : Type} [Field K] [NumberField K] {Γ : Rules}

def Rules.Const (Γ : Rules) (I : Finset Site) (a : Γ.R) : Prop := Γ.on I a ∧ Γ.mor a 0

variable (K Γ) in
structure Operators where
  div : Spot K → Γ.𝒟.group
  div_nonneg (p) : 0 ≤ div p
  degree_div (p) : Γ.𝒟.degree (div p) = 1
  div_inf {p q} : p ≠ q → div p ⊓ div q = 0
  site : Site
  mat : Large K →+* Γ.R
  on_mat (a) : Γ.on {site} (mat a)
  mat_congr {a b : Large K} : (∀ᶠ n in atTop, a.1 n = b.1 n) → mat a = mat b
  mor_mat {a : Large K} {D} : SizeLe a.1 D → Γ.mor (mat a) (linearCombination ℝ div D)
  const_swap (s t) : Γ.Const {s, t} (Γ.swap s t)
  swap_swap (s t) : Γ.swap s t * Γ.swap s t = 1
  gate : Perm (Site → Bool) → Γ.R
  gate_one : gate 1 = 1
  gate_mul {I : Finset Site} {γ δ} : IsGate ↑I γ → IsGate ↑I δ → gate (γ * δ) = gate γ * gate δ
  const_gate {I : Finset Site} {γ} : IsGate ↑I γ → Γ.Const I (gate γ)
  e : (Site →₀ ℝ) → ℝ → Γ.R
  const_e (ξ t) : Γ.Const ξ.support (e ξ t)
  comm (ξ η s t) : e ξ s * e η t = e η t * e ξ s
  anti (ξ) {s t} : s ≤ t → e ξ s * e ξ t = e ξ t
  inf (ξ η s t) : e (ξ + η) (s + t) * (e ξ s * e η t) = e ξ s * e η t
  zero {t} : 0 < t → e 0 t = 0
  sup (ξ t) : e (-ξ) (-t) * (1 - e ξ t) = 1 - e ξ t
  smul (ξ t) {c : ℝ} : 0 < c → e (c • ξ) t * e ξ (t / c) = e ξ (t / c) ∧ e ξ (t / c) * e (c • ξ) t = e (c • ξ) t
  gateAbsorption {I : Finset Site} {γ} {ξ : Site →₀ ℝ} (t) : IsGate ↑I γ → (∀ a ∈ I, ∀ b ∈ I, ξ a = ξ b) → e ξ t * (gate γ * e ξ t) = gate γ * e ξ t
  move_e {σ : Perm Site} {ξ η : Site →₀ ℝ} (t) : σ ∈ finitary → (∀ s, η (σ s) = ξ s) → e η t * (gate (bits σ) * e ξ t) = gate (bits σ) * e ξ t
  swap_e (a b) (ξ : Site →₀ ℝ) (t) : e (ξ.equivMapDomain (swap a b)) t * (Γ.swap a b * e ξ t) = Γ.swap a b * e ξ t
  swapConjGate {I : Finset Site} {γ} (a b) : IsGate ↑I γ → Γ.swap a b * gate γ = gate (bits (swap a b) * γ * (bits (swap a b))⁻¹) * Γ.swap a b
  first : Γ.weight 0 = 1 ∧ ∃ a b, ∃ t > 0, Γ.test 0 = 1 - e (single a 1 + -single b 1) t
  later : ∃ c > 0, ∀ k : ℕ, Γ.weight (k + 1) = c ∧ Γ.test (k + 1) = 1 - e (single site 1) (-√√k) * e (-single site 1) (-√√k)

theorem Operators.hasUnits (O : Operators K Γ) : Γ.HasUnits := fun ι _ _ _ => by
  have ex (n : ℕ) : ∃ E : ι → ι → Matrix (Fin n !) (Fin n !) K, (∀ i j x y, E i j x y = 0 ∨ E i j x y = 1) ∧
      (Fintype.card ι ≤ n → ∑ i, E i i = 1 ∧ ∀ i j k l, E i j * E k l = if j = k then E i l else 0) := by
    by_cases l : Fintype.card ι ≤ n; swap; exact ⟨0, by simp [l]⟩
    obtain ⟨m, h⟩ := Nat.dvd_factorial Fintype.card_pos l
    have e : ι × Fin m ≃ Fin n ! := Fintype.equivOfCardEq (by simp [h])
    obtain ⟨f, h⟩ : ∃ f : Matrix ι ι K →+* Matrix (Fin n !) (Fin n !) K,
        ∀ a x y, f a x y = if (e.symm x).2 = (e.symm y).2 then a (e.symm x).1 (e.symm y).1 else 0 :=
      ⟨(Matrix.reindexAlgEquiv K K e).toRingHom.comp ((Matrix.blockDiagonalRingHom ι (Fin m) K).comp (Pi.constRingHom _ _)), fun _ _ _ => rfl⟩
    refine ⟨fun i j => f (.single i j 1), fun i j x y => by simp only [h, Matrix.single_apply]; split_ifs <;> simp,
      fun _ => ⟨by rw [← map_sum, Matrix.sum_single_one, map_one], fun i j k l => ?_⟩⟩
    rw [← map_mul]; split <;> simp [*]
  choose E z h using ex
  let F i j : Large K := ⟨(E · i j), .of_zero_one (z · i j)⟩
  refine ⟨fun i j => O.mat (F i j), fun i j => ?_, ?_, fun i j k l => ?_⟩
  · simpa using O.mor_mat (a := F i j) (D := 0) fun v c (l : 0 < c) => .of_forall fun n x y =>
      le_trans (by obtain h | h := z n i j x y <;> simp [F, h]) (Real.one_le_exp (by positivity))
  · rw [← map_sum, ← O.mat.map_one]; exact O.mat_congr ((eventually_ge_atTop _).mono fun n m => by simpa using (h n m).1)
  · rw [← map_mul, ← O.mat.map_zero, ← apply_ite]
    exact O.mat_congr ((eventually_ge_atTop _).mono fun n m => ((h n m).2 i j k l).trans (by split <;> rfl))

variable {L : Lin} [Ranked L] [Complete L] [Degrees L] (W : FirstWorld K L)

theorem exists_apart_charges : ∃ a b, ∃ t > 0, W.q (single a 1 + -single b 1) t ≠ ⊥ := by
  by_contra! h
  have le a b : W.q (single a 1 + -single b 1) ≤ 0 := Flag.le_def.2 fun t => by
    rw [Flag.zero_apply]; split_ifs with l; exacts [le_top, (h a b t (not_le.1 l)).le]
  obtain ⟨a, b, ne⟩ := exists_pair_ne Site
  have z := (le a b).antisymm (by grw [← W.linear.1.add_neg (single a 1 + -single b 1), neg_add_rev, neg_neg, le b a, add_zero])
  obtain ⟨c, p, e⟩ := W.pair_q
  specialize e (single a 1) (single a 1 + -single b 1)
  rw [z, Flag.pair_zero_right, sum_single_index (zero_mul _), Finsupp.add_apply, Finsupp.neg_apply] at e; simp [ne, p.ne] at e

include W in
theorem exists_operators : ∃ (Γ : Rules) (_ : Operators K Γ) (A : Approx Γ), A.Good ∧ Err A.L 0 ∧ ∑' k, A.fine k < 1 := by
  obtain ⟨a, b, t, p, ne⟩ := exists_apart_charges W
  obtain ⟨m, sum⟩ := (integrable_iff (W.linear.1.add_neg (single a 1))).1 (W.integrable_q a)
  obtain ⟨c, q, lt⟩ := exists_pos_mul_lt ((rk_nonneg _).lt_of_ne' (mt rk_eq_zero.1 ne)) m
  lift c to NNReal using q.le
  have gen (ξ : Site →₀ ℝ) t : W.proj ξ t ∈ W.germ.gen ξ.support := FirstWorld.Gen.proj t (by simp)
  let e ξ t : W.germ.ring := ⟨_, W.germ.gen_mem (gen ξ t)⟩
  obtain ⟨g, hg⟩ : ∃ g : _ → W.germ.ring, ∀ {I : Finset Site} {γ}, IsGate ↑I γ → (g γ).1 = W.gate γ := by
    classical
    exact ⟨fun γ => if h : W.gate γ ∈ W.germ.ring then ⟨_, h⟩ else 0, fun h => by simp [W.germ.gen_mem (FirstWorld.Gen.gate h)]⟩
  obtain ⟨A, err, mor, ker⟩ := W.germ.exists_approx
    (fun | 0 => 1 - e (single a 1 + -single b 1) t | k + 1 => 1 - e (single a 1) (-√√k) * e (-single a 1) (-√√k)) fun | 0 => 1 | _ + 1 => c
  have fix {ξ t x} (m : x ∈ W.q ξ t) : W.proj ξ t (x ()) = x () := (W.proj_eq ξ t).2 ⟨m, by simp⟩
  have l₀ : A.fine 0 ≤ 1 - rk (W.q (single a 1 + -single b 1) t) :=
    (one_mul _).trans_le (sub_le_sub_left (ker (1 - e _ t) _ fun x m => sub_eq_zero.2 (fix m).symm) 1)
  have l (k : ℕ) : A.fine (k + 1) ≤ c * (rk (⊤ : L.Sub Unit) - rk (W.q (single a 1) (-√√k) ⊓ W.q (-single a 1) (-√√k))) :=
    mul_le_mul_of_nonneg_left (sub_le_sub (by simp) (ker _ _ fun x m => sub_eq_zero.2 ((congrArg _ (fix m.2)).trans (fix m.1)).symm)) c.2
  have s := (sum.mul_left (c : ℝ)).summable.of_nonneg_of_le (fun _ => A.fine_nonneg _) l
  refine ⟨_, ?_, A, ⟨mor, (summable_nat_add_iff 1).1 s⟩, err, by rw [tsum_eq_zero_add' s]; linarith [hasSum_le l s.hasSum (sum.mul_left _)]⟩
  have one : IsGate ↑(∅ : Finset Site) (1 : Perm (Site → Bool)) := ⟨by simp, by simp⟩
  exact {
    div := W.div, div_nonneg := W.div_nonneg, degree_div := W.divisorDegree_div, div_inf := W.div_inf, site := a, gate := g, e
    mat := (W.mat a).codRestrict W.germ.ring fun x => W.germ.gen_mem (FirstWorld.Gen.mat x (Finset.mem_singleton_self a))
    on_mat x := Subring.subset_closure (FirstWorld.Gen.mat x (Finset.mem_singleton_self a))
    mat_congr h := Subtype.ext (W.mat_congr a h)
    mor_mat := W.mat_morphism a
    const_swap s t := ⟨W.germ.θ_mem (swap_fix s t), mor_zero.2 (W.germ.θ _).1.2⟩
    swap_swap s t := Subtype.ext (congrArg (·.1.1) (map_mul_eq_one W.germ.θ (a := ⟨swap s t, _, swap_fix s t⟩) (b := ⟨swap s t, _, swap_fix s t⟩)
      (Subtype.ext (swap_mul_self s t))))
    gate_one := Subtype.ext ((hg one).trans W.gate_one)
    gate_mul h h' := Subtype.ext ((hg (isGate_mul h h')).trans ((W.gate_mul h h').trans (let hCongr1 := hg h; let hCongr2 := hg h'; congr(($hCongr1) * ($hCongr2))).symm))
    const_gate h := ⟨Subring.subset_closure (hg h ▸ FirstWorld.Gen.gate h), show Mor _ _ from hg h ▸ W.isMorphismGate h⟩
    const_e ξ t := ⟨Subring.subset_closure (gen ξ t), mor_zero.2 (W.proj_ends ξ t)⟩
    comm ξ η s t := Subtype.ext (W.mul_proj t (W.proj_ends ξ s).choose_spec.1 (W.proj_q _ _ · _) (W.proj_q _ _ · _))
    anti ξ s t l := Subtype.ext (W.proj_mul _ _ fun u => (W.q ξ).antitone l (W.proj_mem ξ t u))
    inf ξ η s t := Subtype.ext (W.proj_mul _ _ fun u => W.linear.1 ξ η ▸ Flag.inf_le_add (W.q ξ) (W.q η) le_rfl
      ⟨W.proj_mem ξ s _, W.proj_q ξ η t s _ (W.proj_mem η t u)⟩)
    zero {t} p := Subtype.ext (AddMonoidHom.ext fun u => show W.proj 0 t u = 0 by
      simpa [W.linear.1.zero, Flag.zero_apply, p.not_ge, funext_iff] using W.proj_mem 0 t u)
    sup ξ t := Subtype.ext (W.proj_mul _ _ fun u => (W.q (-ξ)).above_le _ ((W.proj_eq ξ t (u := u)).1 rfl).2)
    smul ξ t c p := have k : W.q (c • ξ) t = W.q ξ (t / c) := by rw [W.linear.2 c p.le, Flag.smul_apply _ p]
      ⟨Subtype.ext (W.proj_mul _ _ fun u => k.ge (W.proj_mem _ _ u)), Subtype.ext (W.proj_mul _ _ fun u => k.le (W.proj_mem _ _ u))⟩
    gateAbsorption t h k := Subtype.ext (W.proj_mul _ _ fun u => by rw [Subring.coe_mul, hg h]; exact W.gate_q t h k _ (W.proj_mem _ t u))
    move_e {σ ξ η} t h k := Subtype.ext (W.proj_mul _ _ fun u => by
      rw [Subring.coe_mul, hg (isGate_bits h.choose_spec)]
      exact W.move_q t (inv_mem h).choose_spec (fun _ => rfl) (by simp [← k]) _ (W.proj_mem ξ t u))
    swap_e a b ξ t := Subtype.ext (W.proj_mul _ _ fun u => W.index_q _ t (swap_fix a b) _
      (W.move_q (γ := bits (swap a b)) t (swap_fix a b) (fun _ => rfl) (fun _ => rfl) _ (W.proj_mem ξ t u)))
    swapConjGate {I γ} a b h := Subtype.ext <| by
      have k := isGate_conj_bits h (swap a b); rw [← Finset.coe_image, map_inv] at k
      have s : IsGate ↑({a, b} : Finset Site) (bits (swap a b)) := isGate_bits (swap_fix a b)
      show SemiconjBy (W.index (swap a b) * W.gate (bits (swap a b))) (g γ).1 (g _).1
      rw [hg h, hg k]
      exact .mul_left (W.commute_gate_index k ⟨_, swap_fix a b⟩).symm (by rw [SemiconjBy, ← W.gate_map_mul s h, ← W.gate_map_mul k s]; simp)
    first := ⟨rfl, a, b, t, p, rfl⟩
    later := ⟨c, q, fun _ => ⟨rfl, rfl⟩⟩ }

end GaussianFoundations.TestsBoundedBy
end
end

-- ChargedBits/Main.lean
section
noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open Equiv Finsupp Lin.Sub
variable {K β ι : Type} [Field K] [NumberField K] [Finite ι] {Γ : Rules} {L : Lin} [World L]

theorem exists_wide {site : β → Site} (inj : site.Injective) : ∃ w : Perm (β → Bool) →* Perm (Site → Bool),
    (∀ γ x b, w γ x (site b) = γ (x ∘ site) b) ∧ ∀ γ x, ∀ s ∉ Set.range site, w γ x s = x s := by
  let w (γ : Perm (β → Bool)) (x : Site → Bool) := site.extend (γ (x ∘ site)) x
  refine ⟨MonoidHom.toHomPerm ⟨⟨w, (?_ : w 1 = id)⟩, fun γ δ => (?_ : w (γ * δ) = w γ ∘ w δ)⟩,
    fun _ _ => inj.extend_apply _ _, fun _ _ => Function.extend_apply' _ _⟩
  all_goals funext x s; obtain ⟨b, rfl⟩ | h := em (∃ b, site b = s) <;> simp [w, inj.extend_apply, *]

namespace Action
variable (ρ : Action Γ L) (O : Operators K Γ) {a b : Γ.R} {I : Finset Site} {γ : Perm (Site → Bool)}

def large : LargeMatrices K L where
  div p := ρ.div (O.div p)
  div_nonneg p := inf_eq_left.1 (by simpa [O.div_nonneg] using (ρ.div_inf 0 (O.div p)).symm)
  divisorDegree_div p := (ρ.divisorDegree_div _).trans (O.degree_div p)
  div_inf h := by rw [← ρ.div_inf, O.div_inf h, map_zero]
  site := O.site
  act := ρ.op.comp O.mat
  graph a := ρ.graph (O.mat a)
  mem_graph _ := ρ.isGraph _
  on_graph a := by simpa using ρ.on_graph (O.on_mat a)
  bdl_graph _ := ρ.bdl_graph _
  act_congr h := congrArg ρ.op (O.mat_congr h)
  deg_graph h := by simpa only [apply_linearCombination, Function.comp_def] using ρ.deg_graph (O.mor_mat h)

theorem neutral (h : Γ.Const I a) : Neutral (ρ.graph a) := ⟨ρ.bdl_graph a, by simpa using ρ.deg_graph h.2⟩

def auto (h : Γ.Const I a) (h' : Γ.Const I b) (e : a * b = 1) (e' : b * a = 1) : Auto L :=
  ⟨⟨ρ.op a, _, ρ.isGraph a, ρ.neutral h⟩, ⟨ρ.op b, _, ρ.isGraph b, ρ.neutral h'⟩, Subtype.ext (map_mul_eq_one ρ.op e), Subtype.ext (map_mul_eq_one ρ.op e')⟩

include ρ O in
theorem hasSwaps (P : Class L) (neutral : ∀ G : Graph L, Neutral G → P G) : P.HasSwaps := fun g R _ fix ι _ X ε p => by
  obtain ⟨Y, ⟨I, o⟩, d⟩ := ρ.dense.exists_dist_lt X (half_pos p)
  obtain ⟨h, ⟨u, m, e⟩, k⟩ := exists_swaps g (fun h => ∃ u : Auto L, u.1.1 ∈ ends (On Rᶜ) ∧ u.emb X = perm h X) ⟨1, one_mem _, by simp⟩
    (fun s t h a b ⟨u, m, e⟩ => ⟨ρ.auto (O.const_swap s t) (O.const_swap s t) (O.swap_swap s t) (O.swap_swap s t) * u,
      mul_mem ⟨_, ρ.isGraph _, On.mono (ρ.on_graph (O.const_swap s t).1) (by grind)⟩ m, by
        rw [Auto.emb_mul, e, perm_mul]; exact Auto.emb_eq _ ((ρ.isGraph _).sends.1 (ρ.swaps s t _)) (by simp)⟩) I
  obtain ⟨G, x, n⟩ := u.1.2
  refine ⟨u.equiv, G, u.emb X, neutral G n, x.of_ends m, fun _ => (x _).trans eq_comm, fun _ => u.mem_emb.symm, ?_⟩
  grw [e, dist_triangle_right _ _ (perm h Y), Emb.dist_eq, On.congr o fun s m => k s (.inl m), Emb.dist_eq]; linarith

def gate (h : IsGate ↑I γ) (h' : IsGate ↑I γ⁻¹) : Auto L :=
  ρ.auto (O.const_gate h) (O.const_gate h') (by simp [← O.gate_mul h h', O.gate_one]) (by simp [← O.gate_mul h' h, O.gate_one])

def fixed (a : Γ.R) : L.Sub Unit := (ρ.graph a).comap (.pull fun _ => ())

theorem mem_fixed {x} : x ∈ ρ.fixed a ↔ ρ.op a (x ()) = x () := by simp [fixed, ρ.isGraph a _]

theorem op_mem (h : b * a = a) (u) : (fun _ => ρ.op a u) ∈ ρ.fixed b := ρ.mem_fixed.2 (by simpa using congr(ρ.op $h u))
theorem fixed_le (h : b * a = a) : ρ.fixed a ≤ ρ.fixed b := fun x m => by simpa only [ρ.mem_fixed.1 m] using ρ.op_mem h (x ())

theorem maps_fixed {g} (h : b * (g * a) = g * a) : ∀ x ∈ ρ.fixed a, (fun i => ρ.op g (x i)) ∈ ρ.fixed b :=
  fun x m => by simpa [ρ.mem_fixed.1 m] using ρ.op_mem h (x ())

theorem op_sub (u) : ρ.op (1 - a) u = u - ρ.op a u := by rw [map_sub, ρ.op.map_one]; rfl

theorem ker_eq : (ρ.graph (1 - a)).comap .inl = ρ.fixed a := by
  apply GaussianFoundations.Lin.Sub.ext; intro x; rw [Lin.Sub.mem_comap, ρ.isGraph, op_sub, mem_fixed, eq_comm (b := x _)]; simp [sub_eq_zero]

theorem exists_steps {c} (sum : HasSum (fun k => Γ.weight k * (1 - rk ((ρ.graph (Γ.test k)).comap .inl))) c) (lt : c < 1) :
    ∃ S : Steps L, S.Y = fun ξ t => ρ.fixed (O.e ξ t) := by
  have same a b (c t : ℝ) : rk (ρ.fixed (O.e (single a c) t)) ≤ rk (ρ.fixed (O.e (single b c) t)) := by
    have g : IsGate ↑({a, b} : Finset Site) (bits (swap a b)) := isGate_bits (swap_fix a b)
    simpa using rk_mono ((ρ.gate O g g).emb_le.2 (ρ.maps_fixed (O.move_e (ξ := single a c) (η := single b c) t ⟨_, swap_fix a b⟩ (by grind))))
  refine ⟨{
    Y ξ t := ρ.fixed (O.e ξ t)
    neutral ξ t := Neutral.comap (ρ.neutral (O.const_e ξ t))
    on ξ t := Class.comap _ (ρ.on_graph (O.const_e ξ t).1)
    anti ξ _ _ l := ρ.fixed_le (O.anti ξ l)
    inf ξ η s t x m := ρ.fixed_le (O.inf ξ η s t) (ρ.mem_fixed.2 (by simp [ρ.mem_fixed.1 m.1, ρ.mem_fixed.1 m.2]))
    zero p := le_bot_iff.1 fun x m => funext fun _ => (ρ.mem_fixed.1 m).symm.trans (by rw [O.zero p, map_zero]; rfl)
    sup ξ t := top_le_iff.1 fun x _ => mem_sup_iff_sub.2 ⟨_, ρ.op_mem (O.anti ξ le_rfl) (x ()), by simpa only [op_sub] using ρ.op_mem (O.sup ξ t) (x ())⟩
    smul ξ t _ p := (ρ.fixed_le (O.smul ξ t p).2).antisymm (ρ.fixed_le (O.smul ξ t p).1)
    same a b c t := (same a b c t).antisymm (same b a c t)
    fourth := ⟨O.site, ?_⟩
    ne := ?_ }, rfl⟩
  · obtain ⟨w, p, h⟩ := O.later
    have s := (summable_nat_add_iff 1).2 sum.summable
    simp only [h, ker_eq, summable_mul_left_iff (NNReal.coe_ne_zero.2 p.ne')] at s
    exact s.of_nonneg_of_le (fun _ => sub_nonneg.2 (rk_le_one _)) fun k => sub_le_sub_left (rk_mono (le_inf
      (ρ.fixed_le (by rw [← mul_assoc, O.anti _ le_rfl])) (ρ.fixed_le (by rw [O.comm (single _ _), ← mul_assoc, O.anti _ le_rfl])))) 1
  · obtain ⟨w, a, b, t, p, e⟩ := O.first
    have := le_hasSum sum 0 fun _ _ => mul_nonneg (by simp) (sub_nonneg.2 (rk_le_one _))
    exact ⟨a, b, t, p, fun h => lt.not_ge (by simpa [w, e, ker_eq, h] using this)⟩

theorem exists_charges (S : Steps L) (hS : S.Y = fun ξ t => ρ.fixed (O.e ξ t)) :
    ∃ C, ∀ (β : Type) [Fintype β] (site : β → Site), site.Injective → Nonempty (Charges L site C) := by
  classical
  obtain ⟨C, kurt⟩ := S.exists_hasKurtosisBound
  obtain ⟨v, p, pair⟩ := S.exists_pair
  refine ⟨C, fun β _ site inj => ?_⟩
  obtain ⟨w, w₁, w₀⟩ := exists_wide inj
  obtain ⟨f, f₁, f₀⟩ : ∃ f : (β → ℝ) → Site →₀ ℝ, (∀ ξ b, f ξ (site b) = ξ b / √v) ∧ ∀ ξ, ∀ s ∉ Set.range site, f ξ s = 0 :=
    ⟨fun ξ => mapDomain site (equivFunOnFinite.symm (ξ · / √v)), fun _ => mapDomain_apply_of_injective inj _, fun _ => mapDomain_of_notMem_range _⟩
  have wide {I γ} (h : IsGate I γ) : IsGate ↑(site '' I).toFinset (w γ) := by
    rw [Set.coe_toFinset]
    refine ⟨fun x s m => ?_, fun x y e => Set.forall_mem_image.2 fun b m => by rw [w₁, w₁]; exact h.reads _ _ (fun a m => e _ ⟨a, m, rfl⟩) b m⟩
    obtain ⟨b, rfl⟩ | n := em (s ∈ Set.range site); exacts [(w₁ ..).trans (h.writes _ _ fun i => m ⟨b, i, rfl⟩), w₀ _ _ _ n]
  have all γ := wide (I := .univ) (γ := γ) ⟨by simp, fun x y e b _ => by rw [show x = y from funext (e · trivial)]⟩
  let u γ := ρ.gate O (all γ) (map_inv w γ ▸ all γ⁻¹)
  have dot ξ η : (S.flag (f ξ)).pair (S.flag (f η)) = ∑ b, ξ b * η b := by
    rw [pair, sum_of_support_subset _ (s := Finset.univ.image site) (fun s m => by simpa using not_imp_comm.1 (f₀ ξ s) (mem_support_iff.1 m)) _ (by simp),
      Finset.sum_image inj.injOn]
    simp [f₁, div_mul_div_comm, p.le, Finset.mul_sum, mul_div_cancel₀ _ p.ne']
  have move {γ : Perm (β → Bool)} (σ : Perm β) ξ t (h : ∀ x, γ x = x ∘ σ) : (u γ).emb (S.Y (f ξ) t) ≤ S.Y (f (ξ ∘ σ)) t := by
    obtain ⟨τ, a, b⟩ : ∃ τ : Perm Site, (∀ b, τ (site b) = site (σ b)) ∧ ∀ s ∉ Set.range site, τ s = s :=
      ⟨σ.viaEmbedding ⟨site, inj⟩, σ.viaEmbedding_apply ⟨site, inj⟩, σ.viaEmbedding_apply_of_notMem ⟨site, inj⟩⟩
    have e : bits τ⁻¹ = w γ := by
      ext x s; show x (τ s) = _; obtain ⟨b, rfl⟩ | n := em (s ∈ Set.range site); exacts [by simp [a, w₁, h], by simp [b s n, w₀ _ _ s n]]
    rw [hS]; refine (u γ).emb_le.2 (ρ.maps_fixed (e ▸ O.move_e t (inv_mem ⟨(Set.range site).toFinset, by simpa using b⟩) (τ.surjective.forall.2 fun s => ?_)))
    rw [show τ⁻¹ (τ s) = s from τ.symm_apply_apply s]
    obtain ⟨b, rfl⟩ | n := em (s ∈ Set.range site); exacts [by simp [a, f₁], by simp [b s n, f₀ _ s n]]
  exact ⟨{
    gate γ := (u γ).emb
    gate_one X := by rw [show u 1 = 1 from Units.ext (Subtype.ext (show ρ.op _ = 1 by simp [O.gate_one])), Auto.emb_one]
    gate_mul γ δ X := by
      rw [show u (γ * δ) = u γ * u δ from Units.ext (Subtype.ext (show ρ.op _ = ρ.op _ * ρ.op _ by simp [O.gate_mul (all γ) (all δ)])), Auto.emb_mul]
    isBundle_gate γ _ := (u γ).isBundle_emb
    height_gate γ _ h := by simpa using (u γ).deg_emb 0 h
    gate_fix h o := Auto.emb_eq _ ((ρ.isGraph _).sends.1 (ρ.keeps (O.const_gate (wide h)).1 (by rwa [Set.coe_toFinset]))) le_rfl
    on_gate h l := Auto.class_emb _ ⟨_, ρ.isGraph _, On.mono (ρ.on_graph (O.const_gate (wide h)).1) (by rwa [Set.coe_toFinset])⟩
    q ξ := S.flag (f ξ)
    on_q ξ t := On.mono (S.on_flag _ t) fun s m => by
      obtain ⟨b, rfl⟩ := not_imp_comm.1 (f₀ ξ s) (mem_support_iff.1 m); exact ⟨b, fun z => by simp [f₁, z] at m, rfl⟩
    isBundle_family _ t := (S.neutral_flag _ t).1
    ht_q _ t := (S.neutral_flag _ t).2
    mean_q _ := S.mean_flag _
    pair_q := dot
    integrable_q _ := (kurt _).1
    fourth_q ξ := (kurt _).2.trans_eq (by rw [← Flag.pair_self, dot]; simp only [sq])
    gate_q t h k := S.emb_flag _ (fun t => Auto.emb_eq _ (by
      rw [hS]; exact ρ.maps_fixed (O.gateAbsorption t (wide h) (by simp only [Set.mem_toFinset, Set.forall_mem_image, f₁]; grind))) le_rfl) t
    move_q {γ} σ ξ t h := S.emb_flag _ (fun t => eq_of_le_of_rk_le (move σ ξ t h) (by
      simpa [Function.comp_def] using rk_mono (move (γ := bits σ) σ⁻¹ (ξ ∘ σ) t fun _ => rfl))) t }⟩

end Action

instance [h : FirstChargedBitModelsExist] : ChargedBitModelsWithSwapsExist := ⟨fun K _ _ => by
  obtain ⟨_, _, _, _, ⟨W⟩⟩ := h.out K
  obtain ⟨Γ, O, A, good, err, lt⟩ := exists_operators W
  obtain ⟨L, _, ρ, c, sum, le⟩ := exists_tensorDegreeStructure_hasSum_le A good err O.hasUnits
  obtain ⟨S, e⟩ := ρ.exists_steps O sum (le.trans_lt lt)
  obtain ⟨C, h⟩ := ρ.exists_charges O S e
  exact ⟨L, ‹_›, ρ.large O, C, h, fun P n => ρ.hasSwaps O P fun G k => n G (neutral_iff.1 k)⟩⟩

instance [h : ChargedBitModelsWithSwapsExist] : ChargedBitModelsExist := ⟨fun K _ _ => let ⟨L, w, m, C, c, _⟩ := h.out K; ⟨L, w, m, C, c⟩⟩

end GaussianFoundations.TestsBoundedBy
end
end

-- Assembly/GatesAndCharges.lean
section
noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open Equiv Finsupp Lin.Sub Statement
variable {K : Type} [Field K] [NumberField K] {Γ : Rules} {L : Lin} [World L] {I : Finset Site} {γ δ : Perm (Site → Bool)}

theorem isGate_inv (h : IsGate ↑I γ) : IsGate ↑I γ⁻¹ := ⟨fun x b m => by simpa using (h.writes (γ⁻¹ x) b m).symm, fun x y e b m => by
  have : γ (I.piecewise (γ⁻¹ x) y) = y := funext fun b => by
    by_cases m : b ∈ I
    · simpa [← e b m] using h.reads (I.piecewise (γ⁻¹ x) y) (γ⁻¹ x) (by simp +contextual) b m
    · simp [h.writes _ b m, m]
  rw [← this]; simp [Finset.mem_coe.1 m]⟩

namespace Action
variable (ρ : Action Γ L) (O : Operators K Γ)

theorem perm_swap_le {ι : Type} [Finite ι] (O : Operators K Γ) {X Y : L.Sub ι} {a b} (h : ∀ x ∈ X, (fun i => ρ.op (Γ.swap a b) (x i)) ∈ Y) :
    perm (swap a b) X ≤ Y :=
  let u := ρ.auto (O.const_swap a b) (O.const_swap a b) (O.swap_swap a b) (O.swap_swap a b)
  u.emb_eq ((ρ.isGraph _).sends.1 (ρ.swaps a b X)) (by simp) ▸ u.emb_le.2 h

theorem perm_fixed (g : Perm Site) (ξ : Site →₀ ℝ) (t) : perm g (ρ.fixed (O.e ξ t)) = ρ.fixed (O.e (ξ.equivMapDomain g) t) := by
  have le (g : Perm Site) (ξ : Site →₀ ℝ) : perm g (ρ.fixed (O.e ξ t)) ≤ ρ.fixed (O.e (ξ.equivMapDomain g) t) := by
    obtain ⟨h, l, e⟩ := exists_swaps g (fun h => perm h (ρ.fixed (O.e ξ t)) ≤ ρ.fixed (O.e (ξ.equivMapDomain h) t))
      (by rw [perm_one, Perm.one_def, equivMapDomain_refl]) (fun a b h _ _ l => by
        rw [perm_mul, Perm.mul_def, equivMapDomain_trans]
        exact ((perm _).mono l).trans (ρ.perm_swap_le O (ρ.maps_fixed (O.swap_e ..)))) ξ.support
    rwa [On.congr (X := ρ.fixed _) (Class.comap _ (ρ.on_graph (O.const_e ξ t).1)) fun s m => e s (.inl m), equivMapDomain_eq_mapDomain,
      mapDomain_congr fun s m => e s (.inl m), ← equivMapDomain_eq_mapDomain] at l
  exact eq_of_le_of_rk_le (le g ξ) (by simpa [← equivMapDomain_trans] using rk_mono (le g.symm (ξ.equivMapDomain g)))

theorem perm_graph (g : Perm Site) (h : IsGate ↑I γ) (copy : ∀ x, δ x ∘ g = γ (x ∘ g)) : perm g (ρ.graph (O.gate γ)) = ρ.graph (O.gate δ) := by
  obtain ⟨k, l, e⟩ := exists_swaps g (fun k => perm k (ρ.graph (O.gate γ)) ≤ ρ.graph (O.gate (bits k * γ * (bits k)⁻¹))) (by simp) (fun a b k _ _ l => by
    rw [perm_mul]
    refine ((perm _).mono l).trans (ρ.perm_swap_le O fun x m => ?_)
    rw [ρ.isGraph] at m ⊢
    have := O.swapConjGate (I := I.image k) (γ := bits k * γ * (bits k)⁻¹) a b (by simpa using isGate_conj_bits h k)
    rw [← m, show bits (swap a b * k) * γ * (bits (swap a b * k))⁻¹ = bits (swap a b) * (bits k * γ * (bits k)⁻¹) * (bits (swap a b))⁻¹ from rfl]
    simpa using congr(ρ.op $this (x (.inl ()))).symm) I
  have e s (m : s ∈ I) := e s (.inl m)
  have : bits k * γ * (bits k)⁻¹ = δ := by
    ext x s
    obtain ⟨s, rfl⟩ := g.surjective s
    refine Eq.trans (?_ : γ (x ∘ k) (k.symm (g s)) = _) (congrFun (copy x) s).symm
    by_cases m : s ∈ I
    · rw [← e s m, symm_apply_apply]; exact h.reads _ _ (fun b m => congrArg x (e b m)) s m
    · rw [h.writes _ s m, h.writes _ _ fun i => m (by have := e _ i; simp at this; rwa [this])]; simp
  rw [this, On.congr (ρ.on_graph (O.const_gate h).1) e] at l
  exact eq_of_le_of_rk_le l (by simp [(ρ.isGraph _).rk_eq])

theorem exists_bits (S : Steps L) (hS : S.Y = fun ξ t => ρ.fixed (O.e ξ t)) : Nonempty (BitPermutationGraphs L) := by
  obtain ⟨v, p, pair⟩ := S.exists_pair
  have move (g : Perm Site) (ξ : Site →₀ ℝ) : (√v)⁻¹ • ξ.equivMapDomain g = ((√v)⁻¹ • ξ).equivMapDomain g := by ext; rfl
  have maps {I : Finset Site} {γ ξ η} (h : IsGate ↑I γ) (k : ∀ t, O.e η t * (O.gate γ * O.e ξ t) = O.gate γ * O.e ξ t)
      (r : ∀ t, rk (S.Y η t) ≤ rk (S.Y ξ t)) t : ∀ x ∈ S.flag ξ t, (fun i => ρ.op (O.gate γ) (x i)) ∈ S.flag η t :=
    (ρ.gate O h (isGate_inv h)).emb_le.1 (S.emb_flag _ (fun t => Auto.emb_eq _ (hS ▸ ρ.maps_fixed (k t)) (r t)) t).le
  exact ⟨{
    gate γ := ρ.op (O.gate γ)
    gate_one := by simp [O.gate_one]
    gate_mul h h' := by simp [O.gate_mul h h']
    graph γ := ρ.graph (O.gate γ)
    mem_graph _ := ρ.isGraph _
    const_graph h := ⟨ρ.on_graph (O.const_gate h).1, ρ.neutral (O.const_gate h)⟩
    gatePreservesOfSupportedCompl h o := (ρ.isGraph _).sends.1 (ρ.keeps (O.const_gate h).1 o)
    perm_graph := ρ.perm_graph O
    q ξ := S.flag ((√v)⁻¹ • ξ)
    const_q ξ t := ⟨On.mono (S.on_flag _ t) (Finset.coe_subset.2 support_smul), S.neutral_flag _ t⟩
    perm_q g ξ := S.emb_flag _ fun t => by rw [hS, move]; exact ρ.perm_fixed O ..
    q_add ξ η := by rw [smul_add, S.additive]
    mean_q _ := S.mean_flag _
    pair_q ξ η := by
      rw [pair, sum_smul_index (by simp), mul_sum]
      exact sum_congr fun s _ => by have := Real.sqrt_pos.2 p; simp only [Finsupp.smul_apply, smul_eq_mul]; field_simp; rw [Real.sq_sqrt p.le]
    gate_q t h k := maps h (O.gateAbsorption · h fun a i b j => by simp [k a i b j]) (fun _ => le_rfl) t
    move_q {I g γ} ξ t h k := by
      obtain rfl : bits g = γ := Equiv.ext fun x => (g.comp_symm_eq _ _).2 (k x).symm
      rw [move]
      exact maps (isGate_bits h) (O.move_e · ⟨I, h⟩ (by simp)) (fun t => by simp [hS, ← perm_fixed]) t }⟩

end Action

theorem chargedBitModelWithMatricesExists_of_initial [h : FirstChargedBitModelsExist] : BitModelWithMatricesExists := fun K _ _ => by
  obtain ⟨_, _, _, _, ⟨W⟩⟩ := h.out K
  obtain ⟨Γ, O, A, good, err, lt⟩ := exists_operators W
  obtain ⟨L, _, ρ, c, sum, le⟩ := exists_tensorDegreeStructure_hasSum_le A good err O.hasUnits
  obtain ⟨S, e⟩ := ρ.exists_steps O sum (le.trans_lt lt)
  exact ⟨L, ‹_›, ⟨ρ.large O⟩, ρ.exists_bits O S e⟩

end GaussianFoundations.TestsBoundedBy
end
end

-- Categories/FirstLimit/Distance.lean
section
noncomputable section
namespace GaussianFoundations.Cat
end GaussianFoundations.Cat
section
open GaussianFoundations GaussianFoundations.Cat
open CategoryTheory MonoidalCategory Function Statement Bridge
variable {C : Type} [SmallCategory C] [Abelian C] {A B Q W W' : C} {ι κ : Type} [Finite ι] [Finite κ] {X X' Y Y' : SumSubobject W ι}

theorem GaussianFoundations.Cat.exists_back (f : ι → (A ⟶ W)) (X : SumSubobject W ι) : ∃ K : Subobject A, ∀ a, a ∈ elems K ↔ ev f a ∈ X := by
  obtain ⟨B, g, -, rfl⟩ := exists_im X
  obtain ⟨K, k, -, h⟩ := exists_preimage f g
  exact ⟨_, fun a => mem_image.trans (h a).symm⟩

def GaussianFoundations.Cat.back (f : ι → (A ⟶ W)) (X : SumSubobject W ι) : Subobject A := (exists_back f X).choose

@[simp] theorem GaussianFoundations.Cat.mem_back {f : ι → (A ⟶ W)} {a} : a ∈ elems (back f X) ↔ ev f a ∈ X := (exists_back f X).choose_spec a

theorem GaussianFoundations.Cat.IsShortExact.isQuot {k : A ⟶ B} {q : B ⟶ Q} (h : IsShortExact k q) {f : ι → (B ⟶ W)} (i : Injective (ev f)) :
    IsQuot (im fun i => k ≫ f i) (im f) Q :=
  ⟨im_le_im k fun _ => rfl, B, f, q, i, rfl, h.2.epi_g, fun a => (elements_exact_of_exact h.2.exact a).trans (by simp [mem_im, i.eq_iff])⟩

theorem GaussianFoundations.Cat.IsShortExact.mono {k : A ⟶ B} {q : B ⟶ Q} (h : IsShortExact k q) : Mono k := h.2.mono_f

theorem GaussianFoundations.Cat.size_back (χ : C → ℝ) [Bridge.Adds χ] (f : ι → (A ⟶ W)) (X : SumSubobject W ι) : χ (back f X) = χ A + size χ X - size χ (im f ⊔ X) := by
  obtain ⟨Q, h⟩ := exists_quot (inf_le_left : im f ⊓ X ≤ _)
  obtain ⟨B, g, q, i, e, _, k⟩ := h.out
  obtain ⟨u, _, e⟩ := exists_epi ⟨i, e⟩
  have e a : ev g (el u a) = ev f a := by rw [funext e, ev_comp]
  linarith [h.size χ, size_modular χ (im f) X, adds χ (k := (back f X).arrow) (q := u ≫ q) fun a => .trans (by simp [k, e]) mem_back.symm]

variable [Numbers C]

def GaussianFoundations.Cat.excess (X Y : SumSubobject W ι) : ℝ := (Bridge.size Statement.Numbers.rank) (X ⊔ Y) - (Bridge.size Statement.Numbers.rank) Y

theorem GaussianFoundations.Cat.excess_of_le (h : X ≤ Y) : excess X Y = 0 := by simp [excess, h]
theorem GaussianFoundations.Cat.excess_of_ge (h : Y ≤ X) : excess X Y = (Bridge.size Statement.Numbers.rank) X - (Bridge.size Statement.Numbers.rank) Y := by simp [excess, h]
@[simp] theorem GaussianFoundations.Cat.excess_self : excess X X = 0 := excess_of_le le_rfl

variable [MonoidalCategory C] [SymmetricCategory C] [Statement.Rules C]

theorem GaussianFoundations.Cat.excess_eq (X Y : SumSubobject W ι) : excess X Y = (Bridge.size Statement.Numbers.rank) X - (Bridge.size Statement.Numbers.rank) (X ⊓ Y) := by rw [excess]; linarith [size_modular rank X Y]
theorem GaussianFoundations.Cat.excess_nonneg (X Y : SumSubobject W ι) : 0 ≤ excess X Y := sub_nonneg.2 (subobjectRank_mono le_sup_right)

theorem GaussianFoundations.Cat.excess_mono (h : X ≤ X') (k : Y' ≤ Y) : excess X Y ≤ excess X' Y' :=
  le_trans (b := excess X' Y) (by unfold excess; exact sub_le_sub (subobjectRank_mono (sup_le_sup h le_rfl)) le_rfl) (by rw [excess_eq, excess_eq]; exact sub_le_sub le_rfl (subobjectRank_mono (inf_le_inf le_rfl k)))

theorem GaussianFoundations.Cat.excess_triangle (X Y Z : SumSubobject W ι) : excess X Z ≤ excess X Y + excess Y Z := by
  grw [excess_mono (le_sup_left (a := X) (b := Y)) (le_refl Z), ← excess_mono (le_refl X) (le_sup_left (a := Y) (b := Z))]
  simp [excess, sup_assoc]

theorem GaussianFoundations.Cat.excess_sup (X Y Z : SumSubobject W ι) : excess (X ⊔ Y) Z ≤ excess X Z + excess Y Z := by
  grw [← excess_mono (le_refl X) (le_sup_right (a := Y) (b := Z))]; simp [excess, sup_assoc]

theorem GaussianFoundations.Cat.excess_inf (X Y Z : SumSubobject W ι) : excess X (Y ⊓ Z) ≤ excess X Y + excess X Z := by
  grw [← excess_mono (inf_le_left (a := X) (b := Y)) (le_refl Z)]; simp [excess_eq, inf_assoc]

instance : PseudoMetricSpace (SumSubobject W ι) where
  dist X Y := excess X Y + excess Y X
  dist_self := by simp
  dist_comm _ _ := add_comm ..
  dist_triangle X Y Z := by linarith [excess_triangle X Y Z, excess_triangle Z Y X]

theorem GaussianFoundations.Cat.dist_excess (X Y : SumSubobject W ι) : dist X Y = excess X Y + excess Y X := rfl
theorem GaussianFoundations.Cat.dist_eq_rank_sup_sub_rank_inf (X Y : SumSubobject W ι) : dist X Y = (Bridge.size Statement.Numbers.rank) (X ⊔ Y) - (Bridge.size Statement.Numbers.rank) (X ⊓ Y) := by rw [dist_excess, excess, excess_eq, inf_comm]; ring
theorem GaussianFoundations.Cat.dist_two (X Y : SumSubobject W ι) : dist X Y = 2 * excess X Y + (Bridge.size Statement.Numbers.rank) Y - (Bridge.size Statement.Numbers.rank) X := by rw [dist_excess, excess, excess, sup_comm]; ring
theorem GaussianFoundations.Cat.dist_eq_rank_sub_of_le (h : X ≤ Y) : dist X Y = (Bridge.size Statement.Numbers.rank) Y - (Bridge.size Statement.Numbers.rank) X := by simp [dist_eq_rank_sup_sub_rank_inf, h]
theorem GaussianFoundations.Cat.distance_dist (X Y : Subobject W) : distance X Y = dist (auxiliaryTransform X) (auxiliaryTransform Y) := by rw [distance_eq, dist_eq_rank_sup_sub_rank_inf]
theorem GaussianFoundations.Cat.excess_le_dist (X Y : SumSubobject W ι) : excess X Y ≤ dist X Y := le_add_of_nonneg_right (excess_nonneg ..)
theorem GaussianFoundations.Cat.rank_sub_le_dist (X Y : SumSubobject W ι) : (Bridge.size Statement.Numbers.rank) Y - (Bridge.size Statement.Numbers.rank) X ≤ dist X Y := by linarith [dist_two X Y, excess_nonneg X Y]
theorem GaussianFoundations.Cat.abs_rank_sub_le_dist (X Y : SumSubobject W ι) : |(Bridge.size Statement.Numbers.rank) X - (Bridge.size Statement.Numbers.rank) Y| ≤ dist X Y := abs_sub_le_iff.2 ⟨dist_comm X Y ▸ rank_sub_le_dist Y X, rank_sub_le_dist X Y⟩

theorem GaussianFoundations.Cat.dist_sup (X Y X' Y' : SumSubobject W ι) : dist (X ⊔ Y) (X' ⊔ Y') ≤ dist X X' + dist Y Y' := by
  simp only [dist_excess]; grw [excess_sup, excess_sup, add_add_add_comm]; gcongr <;> apply excess_mono le_rfl <;> simp

theorem GaussianFoundations.Cat.dist_excess_le (X Y X' Y' : SumSubobject W ι) : dist (excess X Y) (excess X' Y') ≤ dist X X' + dist Y Y' := by
  have k (X Y X' Y' : SumSubobject W ι) : excess X Y - excess X' Y' ≤ dist X X' + dist Y' Y := by
    linarith [excess_triangle X X' Y, excess_triangle X' Y' Y, excess_le_dist X X', excess_le_dist Y' Y]
  exact abs_sub_le_iff.2 ⟨dist_comm Y Y' ▸ k .., dist_comm X X' ▸ k ..⟩

theorem GaussianFoundations.Cat.excess_im (f : ι → (A ⟶ W)) (X : SumSubobject W ι) : excess (im f) X = rank A - (Bridge.size Statement.Numbers.rank) (auxiliaryTransform (back f X)) := by
  rw [size_ofSubobject, size_back rank, excess]; ring

theorem GaussianFoundations.Cat.excess_congr {f : ι → (A ⟶ W)} {g : κ → (A ⟶ W')} {Y} (h : ∀ a, ev f a ∈ X ↔ ev g a ∈ Y) : excess (im f) X = excess (im g) Y := by
  rw [excess_im, excess_im, show back f X = back g Y from ext_elems (by simpa)]

theorem GaussianFoundations.Cat.excess_im_le {f : ι → (A ⟶ W)} {g : κ → (A ⟶ W')} {Y} (h : ∀ a, ev f a ∈ X → ev g a ∈ Y) : excess (im g) Y ≤ excess (im f) X := by
  rw [excess_im, excess_im]; exact sub_le_sub_left (subobjectRank_mono (auxiliaryTransform.monotone (le_iff_elems.2 (by simpa)))) _

theorem GaussianFoundations.Cat.excess_map (m : Mat ι κ) (X Y : SumSubobject W ι) : excess (X.map m) (Y.map m) ≤ excess X Y := by
  obtain ⟨A, f, -, rfl⟩ := exists_im X
  rw [map_im]; exact excess_im_le fun a h => ⟨_, h, by simp⟩

theorem GaussianFoundations.Cat.excess_push (u : W ⟶ W') (X Y : SumSubobject W ι) : excess (push u X) (push u Y) ≤ excess X Y := by
  obtain ⟨A, f, -, rfl⟩ := exists_im X
  rw [push_im]; exact excess_im_le fun a h => ⟨_, h, by ext; simp⟩

theorem GaussianFoundations.Cat.excess_along (g : ι → (A ⟶ W)) (X Y : SumSubobject A Unit) : excess (along g X) (along g Y) ≤ excess X Y := by
  obtain ⟨A, f, rfl⟩ := exists_im_unit X
  rw [along_im]; exact excess_im_le fun a h => ⟨_, h, by ext; simp⟩

theorem GaussianFoundations.Cat.dist_map (m : Mat ι κ) (X Y : SumSubobject W ι) : dist (X.map m) (Y.map m) ≤ dist X Y := add_le_add (excess_map ..) (excess_map ..)
theorem GaussianFoundations.Cat.dist_push (u : W ⟶ W') (X Y : SumSubobject W ι) : dist (push u X) (push u Y) ≤ dist X Y := add_le_add (excess_push ..) (excess_push ..)
theorem GaussianFoundations.Cat.dist_along (g : ι → (A ⟶ W)) (X Y) : dist (along g X) (along g Y) ≤ dist X Y := add_le_add (excess_along ..) (excess_along ..)

@[simp] theorem GaussianFoundations.Cat.dist_push_iso (u : W ⟶ W') [IsIso u] (X Y : SumSubobject W ι) : dist (push u X) (push u Y) = dist X Y :=
  (dist_push ..).antisymm (by simpa using dist_push (inv u) (push u X) (push u Y))

theorem GaussianFoundations.Cat.excess_tensor (b : IsBundle W) (b' : IsBundle W') (X X' : SumSubobject W ι) (Y Y' : SumSubobject W' κ) :
    excess (Bridge.tensor X Y) (Bridge.tensor X' Y') ≤ excess X X' * (Bridge.size Statement.Numbers.rank) Y + (Bridge.size Statement.Numbers.rank) X * excess Y Y' := by
  have := mul_nonneg (excess_nonneg X X') (excess_nonneg Y Y')
  grw [excess_mono le_rfl (tensor_mono (inf_le_right (a := X)) (inf_le_right (a := Y))), excess_of_ge (tensor_mono inf_le_left inf_le_left)]
  simp only [excess_eq, subobjectRank_tensor b b'] at *; linarith

theorem GaussianFoundations.Bridge.Sat.le_of_excess (s : Sat Y ⊤) (h : excess X Y ≤ 0) : X ≤ Y :=
  s.le_of_null le_top (by rwa [excess, sup_comm, sub_nonpos] at h)

theorem GaussianFoundations.Bridge.Sat.eq_of_dist (s : Sat X ⊤) (t : Sat Y ⊤) (h : dist X Y = 0) : X = Y :=
  (t.le_of_excess (h ▸ excess_le_dist X Y)).antisymm (s.le_of_excess (h ▸ dist_comm X Y ▸ excess_le_dist Y X))

theorem GaussianFoundations.Cat.sat_of_excess (h : ∀ X, excess X Y ≤ 0 → X ≤ Y) : Sat Y ⊤ := by
  obtain ⟨Z, l, r, s⟩ := exists_sat (le_top (a := Y))
  rwa [l.antisymm (h Z (by rw [excess_of_ge l, r, sub_self]))]

theorem GaussianFoundations.Bridge.Sat.inf_top (s : Sat X ⊤) (t : Sat Y ⊤) : Sat (X ⊓ Y) ⊤ := sat_of_excess fun _ h =>
  le_inf (s.le_of_excess ((excess_mono le_rfl inf_le_left).trans h)) (t.le_of_excess ((excess_mono le_rfl inf_le_right).trans h))

theorem GaussianFoundations.Bridge.Sat.comap_top (s : Sat X ⊤) (m : Mat κ ι) : Sat (X.comap m) ⊤ := sat_of_excess fun _ h =>
  Lin.Sub.map_le_iff.1 (s.le_of_excess ((excess_mono le_rfl ((Lin.Sub.gc m).l_u_le X)).trans ((excess_map ..).trans h)))

theorem GaussianFoundations.Bridge.Sat.back (s : Sat X ⊤) (f : ι → (A ⟶ W)) : Sat (auxiliaryTransform (back f X)) ⊤ := sat_of_excess fun Z h => by
  obtain ⟨B, g, rfl⟩ := exists_im_unit Z
  simpa [im_le, mem_ofSubobject_iff] using s.le_of_excess ((excess_im_le (g := fun i => g ≫ f i) (by simp [mem_ofSubobject_iff])).trans h)

theorem GaussianFoundations.Cat.exists_saturation (X : SumSubobject W ι) : ∃ Y, Sat Y ⊤ ∧ X ≤ Y ∧ dist X Y = 0 ∧ (Bridge.size Statement.Numbers.degree) X ≤ (Bridge.size Statement.Numbers.degree) Y :=
  let ⟨Y, l, r, s⟩ := exists_sat (le_top (a := X)); ⟨Y, s, l, by rw [dist_eq_rank_sub_of_le l, r, sub_self], dgr_le_of_le_of_rnk_le l r.le⟩

theorem GaussianFoundations.Bridge.IsQuot.le_h₀ (h : IsQuot X' X Q) (b : IsBundle Q) (w) (l : X' ≤ Y) (l' : Y ≤ X) :
    (Bridge.size Statement.Numbers.degree) Y - (Bridge.size Statement.Numbers.degree) X' + w * ((Bridge.size Statement.Numbers.rank) Y - (Bridge.size Statement.Numbers.rank) X') ≤ h₀ Q w := by linarith [h.near_iff.1 ((h₀_le_iff (w := w) b).1 le_rfl) Y l l']

theorem GaussianFoundations.Bridge.IsQuot.exists_h₀ (h : IsQuot X' X Q) (b : IsBundle Q) (w) :
    ∃ Y, X' ≤ Y ∧ Y ≤ X ∧ h₀ Q w = (Bridge.size Statement.Numbers.degree) Y - (Bridge.size Statement.Numbers.degree) X' + w * ((Bridge.size Statement.Numbers.rank) Y - (Bridge.size Statement.Numbers.rank) X') := by
  obtain ⟨Z, e⟩ := (Rules.slopes_max w b).1
  obtain ⟨Y, l, k⟩ := h.exists_between Z
  exact ⟨Y, k.le, l, by rw [← k.size degree, ← k.size rank]; exact e.symm⟩

structure GaussianFoundations.Cat.Extends (A B Q : C) : Prop where
  rank : rank B = rank A + rank Q
  degree : degree B = degree A + degree Q
  h₀_le : IsBundle A → IsBundle Q → IsBundle B ∧ ∀ w, h₀ B w ≤ h₀ A w + h₀ Q w

theorem GaussianFoundations.Cat.Extends.of_quot (a : IsQuot X' Y A) (b : IsQuot X' X B) (q : IsQuot Y X Q) : Extends A B Q := by
  have e (χ : C → ℝ) [Bridge.Adds χ] : χ B = χ A + χ Q := by rw [a.size χ, b.size χ, q.size χ]; ring
  refine ⟨e _, e _, fun ha hq => ?_⟩
  have hb := b.bundle_iff.2 ((a.bundle_iff.1 ha).trans (q.bundle_iff.1 hq))
  refine ⟨hb, fun w => ?_⟩
  obtain ⟨Z, l, l', e⟩ := b.exists_h₀ hb w
  linear_combination e + a.le_h₀ ha w (le_inf l a.le) inf_le_right + q.le_h₀ hq w le_sup_right (sup_le l' q.le) -
    size_modular Numbers.degree Z Y - w * size_modular Numbers.rank Z Y

theorem GaussianFoundations.Cat.IsShortExact.extends {k : A ⟶ B} {q : B ⟶ Q} (h : IsShortExact k q) : Extends A B Q :=
  have := h.mono; .of_quot (isQuot_im (ev_unit_inj _)) (isQuot_im (ev_unit_inj _)) (h.isQuot (ev_unit_inj (𝟙 B)))

theorem GaussianFoundations.Bridge.IsQuot.h₀_eq (h : IsQuot X' X A) (k : IsQuot X' X B) (s : Sat X' X) (w) : h₀ A w = h₀ B w :=
  eq_of_forall_ge_iff fun m => by rw [h₀_le_iff (h.bundle_iff.2 s), h₀_le_iff (k.bundle_iff.2 s), h.near_iff, k.near_iff]

theorem GaussianFoundations.Bridge.IsQuot.h₁_eq (h : IsQuot X' X A) (k : IsQuot X' X B) (s : Sat X' X) (w) : h₁ A w = h₁ B w := by
  rw [Cat.h₁_eq (h.bundle_iff.2 s), Cat.h₁_eq (k.bundle_iff.2 s), h.h₀_eq k s, h.size rank, k.size rank, h.size degree, k.size degree]

theorem GaussianFoundations.Cat.h₀_mono (b : IsBundle A) : Monotone (h₀ A) := fun v w l => (h₀_le_iff b).2 fun Y => by
  nlinarith [(h₀_le_iff (w := w) b).1 le_rfl Y, Rules.rank_nonneg (Y : C)]

theorem GaussianFoundations.Cat.h₁_anti (b : IsBundle A) : Antitone (h₁ A) := fun v w l => by
  obtain ⟨Y, -, -, e⟩ := (isQuot_top A).exists_h₀ b w
  rw [h₁_eq b, h₁_eq b, (isQuot_top A).size rank]
  nlinarith [(isQuot_top A).le_h₀ (Y := Y) b v bot_le le_top, subobjectRank_mono (le_top (a := Y))]

def GaussianFoundations.Cat.flat (c : IsConstant W) : Class (lin W) where
  Mem X := (Bridge.size Statement.Numbers.degree) X = 0
  top := by simp [(constant_iff.1 c).2.1]
  inf {_ _ X Y} h k := by linarith [size_modular degree X Y, dgr_nonpos_of_isConstant c (X ⊔ Y), dgr_nonpos_of_isConstant c (X ⊓ Y)]
  map {_ _ _ _ m X} h := by linarith [size_exact degree m X, dgr_nonpos_of_isConstant c (X.map m), dgr_nonpos_of_isConstant c (X ⊓ .ker m)]
  comap {_ _ _ _ m X} h := (dgr_nonpos_of_isConstant c _).antisymm (by simp [size_comap, h, (constant_iff.1 c).2.1, dgr_nonpos_of_isConstant c])

theorem GaussianFoundations.Cat.sat_top_of_dgr_eq_zero (c : IsConstant W) (h : (Bridge.size Statement.Numbers.degree) X = 0) : Sat X ⊤ := ⟨le_top, fun Z _ _ _ => h ▸ dgr_nonpos_of_isConstant c Z⟩

theorem GaussianFoundations.Cat.dgr_im_eq_zero (a : IsConstant A) (c : IsConstant W) (f : ι → (A ⟶ W)) : (Bridge.size Statement.Numbers.degree) (im f) = 0 := (dgr_nonpos_of_isConstant c _).antisymm <| by
  obtain ⟨B, g, h⟩ := exists_im (im f)
  obtain ⟨u, _, -⟩ := exists_epi h
  obtain ⟨K, k, _, e⟩ := exists_ker u
  rw [← h.2, size_im _ h.1]
  linarith [adds degree e, (constant_iff.1 a).2.1, size_im degree (ev_unit_inj k), dgr_nonpos_of_isConstant a (im fun _ : Unit => k)]

theorem GaussianFoundations.Cat.dgr_shf_back_eq_zero (a : IsConstant A) (c : IsConstant W) (f : ι → (A ⟶ W)) (h : (Bridge.size Statement.Numbers.degree) X = 0) : (Bridge.size Statement.Numbers.degree) (auxiliaryTransform (back f X)) = 0 := by
  rw [size_ofSubobject, size_back degree, h, (constant_iff.1 a).2.1, (flat c).sup (dgr_im_eq_zero a c f) h]; simp

end
end
end

-- Categories/FirstLimit/DirectSums.lean
section
noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Limits MonoidalCategory Filter Topology Function Statement Bridge ZeroObject
variable {C : ℕ → Type} [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] {ξ : ℕ → ℝ} {κ ν : Type}

instance instPreadditiveForall : Preadditive (∀ n, C n) :=
  { homGroup E F := inferInstanceAs (AddCommGroup (∀ n, E n ⟶ F n)), add_comp _ _ _ _ _ _ := funext fun _ => Preadditive.add_comp ..
    comp_add _ _ _ _ _ _ := funext fun _ => Preadditive.comp_add .. }

section
variable {P P' : ObjectProperty (∀ n, C n)} {E F : P.FullSubcategory}

abbrev term (n : ℕ) : P.FullSubcategory ⥤ C n := { obj E := E.obj n, map f := f.hom n }

instance (n) : (term (P := P) n).Additive where
instance instAdditiveFullSubcategoryForallιOfLE (h : P ≤ P') : (ObjectProperty.ιOfLE h).Additive where

@[simp] theorem add_term (f g : E ⟶ F) (n) : (f + g).hom n = f.hom n + g.hom n := rfl
@[simp] theorem sub_term (f g : E ⟶ F) (n) : (f - g).hom n = f.hom n - g.hom n := rfl
@[simp] theorem neg_term (f : E ⟶ F) (n) : (-f).hom n = -f.hom n := rfl
@[simp] theorem zero_term (n) : (0 : E ⟶ F).hom n = 0 := rfl

theorem hasSums (zero : P fun _ => 0) (sum : ∀ {E F}, P E → P F → P fun n => E n ⊞ F n) : HasFiniteBiproducts P.FullSubcategory :=
  have : HasZeroObject P.FullSubcategory := ⟨⟨_, zero⟩, (IsZero.iff_id_eq_zero _).2 (by ext)⟩
  have : HasBinaryBiproducts P.FullSubcategory := ⟨fun E F => hasBinaryBiproduct_of_total
    ⟨⟨_, sum E.2 F.2⟩, ⟨fun _ => biprod.fst⟩, ⟨fun _ => biprod.snd⟩, ⟨fun _ => biprod.inl⟩, ⟨fun _ => biprod.inr⟩,
      by ext; exact biprod.inl_fst, by ext; exact biprod.inl_snd, by ext; exact biprod.inr_fst, by ext; exact biprod.inr_snd⟩
    (ObjectProperty.hom_ext _ (funext fun _ => biprod.total))⟩
  have : HasFiniteProducts P.FullSubcategory := hasFiniteProducts_of_has_binary_and_terminal
  .of_hasFiniteProducts

end

section
variable {S D : Type} [SmallCategory S] [Preadditive S] [SmallCategory D] [Abelian D] (Φ : S ⥤ D) [Φ.Additive] {E F G : S}

theorem map_app (m : Mat κ ν) (f : κ → (E ⟶ F)) (i) : Φ.map (m.app f i) = m.app (fun i => Φ.map (f i)) i := (m.app_natural Φ.mapAddHom f i).symm

variable [HasFiniteBiproducts S] [Finite κ]

theorem ev_map_sum (F : S) : Bijective (ev fun i => Φ.map (biproduct.π (fun _ : κ => F) i)) := by
  let e := (Φ.mapBiproduct fun _ : κ => F).hom
  convert (ev_biproduct (W := Φ.obj F) (ι := κ)).comp ⟨el_injective₂ e, elements_surjective_of_epi e⟩
  ext a i; exact (congrArg (el · a) (biproduct.lift_π (fun i => Φ.map (biproduct.π (fun _ : κ => F) i)) i).symm).trans (elementMap_comp₂ ..)

theorem sup_map [HasBinaryBiproducts S] (f : κ → (E ⟶ G)) (g : κ → (F ⟶ G)) :
    (im fun i => Φ.map (f i)) ⊔ (im fun i => Φ.map (g i)) = im fun i => Φ.map (biprod.desc (f i) (g i)) :=
  le_antisymm (sup_le (im_le_im (Φ.map biprod.inl) (by simp [← Φ.map_comp])) (im_le_im (Φ.map biprod.inr) (by simp [← Φ.map_comp])))
    (im_le_sup (Φ.map biprod.fst) (Φ.map biprod.snd) (by simp [biprod.desc_eq]))

end

theorem shortExact_sum {D : Type} [SmallCategory D] [Abelian D] (E F : D) : IsShortExact (biprod.inl : E ⟶ E ⊞ F) biprod.snd :=
  ⟨_, (ShortComplex.Splitting.ofHasBinaryBiproduct E F).shortExact⟩

variable [∀ n, MonoidalCategory (C n)] [∀ n, SymmetricCategory (C n)] [∀ n, Numbers (C n)] [∀ n, Statement.Rules (C n)]

section
variable {E F G : ∀ n, C n} (s : ∀ n, Extends (E n) (F n) (G n))
include s

theorem IsTame.extension (h : IsTame C ξ E) (k : IsTame C ξ G) : IsTame C ξ F := by
  obtain ⟨⟨b, ⟨r, hr⟩, h⟩, b', ⟨r', hr'⟩, k⟩ := And.intro h k
  choose B l using fun n => (s n).h₀_le (b n) (b' n)
  refine ⟨B, ⟨r + r', (hr.and hr').mono fun n l => (s n).rank.trans_le (add_le_add l.1 l.2)⟩, fun ε p => ?_⟩
  obtain ⟨⟨a, h⟩, a', k⟩ := And.intro (h _ (half_pos p)) (k _ (half_pos p))
  refine ⟨max a a', (h.and k).mono fun n ⟨h, k⟩ => ?_⟩
  have u : a * (ξ n).exp ≤ max a a' * (ξ n).exp := by gcongr; simp
  have v : a' * (ξ n).exp ≤ max a a' * (ξ n).exp := by gcongr; simp
  generalize max a a' * (ξ n).exp = w at *
  rw [h₁_eq (B n), (s n).rank, (s n).degree]
  linarith [l n w, l n (-w), h₁_eq (b n) w, h₁_eq (b' n) w, h₁_anti (b n) u, h₁_anti (b' n) v, h₀_mono (b n) (neg_le_neg u), h₀_mono (b' n) (neg_le_neg v)]

theorem AreConstants.extension (h : AreConstants C E) (k : AreConstants C G) : AreConstants C F := by
  have t := (areConstants_le C 0 _ h).extension s (areConstants_le C 0 _ k)
  refine ⟨fun n => ?_, t.2.1⟩
  obtain ⟨⟨b, d, l⟩, b', d', l'⟩ := And.intro (constant_iff.1 (h.1 n)) (constant_iff.1 (k.1 n))
  refine constant_iff.2 ⟨t.1 n, by simp [(s n).degree, d, d'], ?_⟩
  have e {E : C n} (b : IsBundle E) : Near E 0 0 ↔ h₀ E 0 ≤ 0 := by simp [h₀_le_iff b]
  exact (e (t.1 n)).2 ((((s n).h₀_le b b').2 0).trans (add_nonpos ((e b).1 l) ((e b').1 l')))

end

theorem areConstants_zero : AreConstants C fun _ => 0 :=
  have z n := element_eq_zero_of_isZero (isZero_zero (C n))
  ⟨fun n => constant_of_inj (Spectator.unit (C := C n)).const (ev_unit_inj 0) (adds_zero _ (z n)), 0, .of_forall fun n => (adds_zero _ (z n)).le⟩

instance : HasFiniteBiproducts (TameSeq C ξ) := hasSums (areConstants_le C ξ _ areConstants_zero) (IsTame.extension fun _ => (shortExact_sum ..).extends)
instance : HasFiniteBiproducts (ConstSeq C) := hasSums areConstants_zero (AreConstants.extension fun _ => (shortExact_sum ..).extends)
instance : HasBinaryBiproducts (TameSeq C ξ) := hasBinaryBiproducts_of_finite_biproducts _
instance : HasBinaryBiproducts (ConstSeq C) := hasBinaryBiproducts_of_finite_biproducts _

abbrev ConstSeq.tame (U : ConstSeq C) (ξ : ℕ → ℝ) : TameSeq C ξ := (ObjectProperty.ιOfLE (areConstants_le C ξ)).obj U

namespace LimitCategory
variable (Λ : LimitCategory C ξ)

instance : Λ.lim.Additive where
  map_add {E F f g} := elementMap_ext fun a => by
    have s (E F : TameSeq C ξ) := Λ.exact (biprod.inl : E ⟶ E ⊞ F) biprod.snd fun n =>
      ⟨_, ((ShortComplex.Splitting.ofHasBinaryBiproduct E F).map (term n)).shortExact⟩
    have z E F : Λ.lim.map (0 : E ⟶ F) = 0 := by simpa only [← Functor.map_comp, biprod.inl_snd] using (s E F).1
    have c {E F G} (f : E ⟶ F) (g : F ⟶ G) a : el (Λ.lim.map g) (el (Λ.lim.map f) a) = el (Λ.lim.map (f ≫ g)) a := by simp
    obtain ⟨b, e⟩ := (elements_exact_of_exact (s E E).2.exact (el (Λ.lim.map (biprod.lift (𝟙 E) (𝟙 E))) a - el (Λ.lim.map biprod.inr) a)).1
      (by simp [c, -Functor.map_comp])
    obtain rfl : b = a := by simpa [c, z, -Functor.map_comp] using congrArg (el (Λ.lim.map biprod.fst)) e
    symm; simpa [c, -Functor.map_comp, eq_sub_iff_add_eq] using congrArg (el (Λ.lim.map (biprod.desc f g))) e

instance : Λ.strict.Additive := inferInstance

variable (E : TameSeq C ξ)

theorem tendsto_rank_obj : Tendsto (fun n => rank (E.obj n)) (hyperfilter ℕ) (𝓝 (rank (Λ.lim.obj E))) := by
  have := Λ.tendsto_rank (𝟙 E)
  simp only [← size_ofSubobject rank] at this
  simpa [-size_ofSubobject] using this

theorem tendsto_degree : Tendsto (fun n => degree (E.obj n) / (ξ n).exp) (hyperfilter ℕ) (𝓝 (degree (Λ.lim.obj E))) := by
  refine Metric.tendsto_nhds.2 fun ε p => ?_
  obtain ⟨a, h⟩ := E.2.2.2 _ (half_pos p)
  obtain ⟨w, ⟨-, k⟩, l⟩ := ((eventually_near (Λ.bundle E) (half_pos p)).and (eventually_ge_atTop a)).exists
  rw [← h₀_le_iff (Λ.bundle E)] at k
  filter_upwards [h, Metric.tendsto_nhds.1 ((Λ.tendsto_h₀ E w).sub ((Λ.tendsto_rank_obj E).const_mul w)) _ (half_pos p)] with n h d
  have q := (ξ n).exp_pos
  have u : h₁ (E.obj n) (w * (ξ n).exp) / (ξ n).exp ≤ ε / 2 := by
    rw [div_le_iff₀ q]; linarith [h₁_anti (E.2.1 n) (mul_le_mul_of_nonneg_right l q.le), h₀_nonneg (E.obj n) (-(a * (ξ n).exp))]
  have v := div_nonneg (h₁_nonneg (E.obj n) (w * (ξ n).exp)) q.le
  rw [h₁_eq (E.2.1 n), sub_div, sub_div, mul_right_comm, mul_div_cancel_right₀ _ q.ne'] at u v
  rw [Real.dist_eq, abs_lt] at d ⊢
  constructor <;> linarith [h₁_eq (Λ.bundle E) w, h₁_nonneg (Λ.lim.obj E) w]

theorem tendsto_h₁ (w) : Tendsto (fun n => h₁ (E.obj n) (w * (ξ n).exp) / (ξ n).exp) (hyperfilter ℕ) (𝓝 (h₁ (Λ.lim.obj E) w)) := by
  rw [h₁_eq (Λ.bundle E)]
  exact (((Λ.tendsto_h₀ E w).sub ((Λ.tendsto_rank_obj E).const_mul w)).sub (Λ.tendsto_degree E)).congr fun n => by rw [h₁_eq (E.2.1 n)]; field_simp

theorem constant (U : ConstSeq C) : IsConstant (Λ.strict.obj U) := by
  choose b d l using fun n => constant_iff.1 (U.2.1 n)
  refine constant_iff.2 ⟨Λ.bundle _, tendsto_nhds_unique (Λ.tendsto_degree (U.tame ξ)) (by simp [d]), ?_⟩
  simpa using (h₀_le_iff (Λ.bundle _)).1 (le_of_tendsto' (Λ.tendsto_h₀ (U.tame ξ) 0) fun n =>
    div_nonpos_of_nonpos_of_nonneg ((h₀_le_iff (b n)).2 (by simpa using l n)) (Real.exp_nonneg _))

theorem rank_strict {U : ConstSeq C} {r} (h : ∀ n, rank (U.obj n) = r) : rank (Λ.strict.obj U) = r :=
  tendsto_nhds_unique (Λ.tendsto_rank_obj (U.tame ξ)) (by simp [h])

theorem exists_strict {r : ℝ} (h : 0 ≤ r) : ∃ U : ConstSeq C, rank (Λ.strict.obj U) = r ∧ ∀ n, rank (U.obj n) = r := by
  choose U c e using fun n => Rules.exists_constant (C := C n) h
  exact ⟨⟨U, c, r, .of_forall fun n => (e n).le⟩, Λ.rank_strict e, e⟩

end LimitCategory
end GaussianFoundations.Cat
end
end

-- Categories/FirstLimit/LimitOperations.lean
section
noncomputable section
namespace GaussianFoundations.Cat.LimitCategory
end GaussianFoundations.Cat.LimitCategory
section
open GaussianFoundations GaussianFoundations.Cat GaussianFoundations.Cat.LimitCategory
open CategoryTheory Limits MonoidalCategory Filter Topology Function Statement Bridge
variable {C : ℕ → Type} [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] [∀ n, MonoidalCategory (C n)] [∀ n, SymmetricCategory (C n)]
  [∀ n, Numbers (C n)] [∀ n, Statement.Rules (C n)] {ξ : ℕ → ℝ} (Λ : LimitCategory C ξ) {E F F' : TameSeq C ξ} {κ ν : Type} [Finite κ] [Finite ν]

theorem GaussianFoundations.Cat.LimitCategory.tendsto_rank_im_hyperfilter (f : κ → (E ⟶ F)) :
    Tendsto (fun n => (Bridge.size Statement.Numbers.rank) (im fun i => (f i).hom n)) (hyperfilter ℕ) (𝓝 ((Bridge.size Statement.Numbers.rank) (im fun i => Λ.lim.map (f i)))) := by
  have key {D : Type} [SmallCategory D] [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Statement.Rules D]
      (Φ : TameSeq C ξ ⥤ D) [Φ.Additive] : rank (subobjectImage (Φ.map (biproduct.lift f)) ⊤ : D) = (Bridge.size Statement.Numbers.rank) (im fun i => Φ.map (f i)) := by
    rw [((isQuot_coe _).along (ev_map_sum (κ := κ) Φ F).1).size rank, img_top, ofSubobject_imageSubobject, ← im_zero (A := Φ.obj F), along_im, along_im]
    simp [← Φ.map_comp]
  exact key Λ.lim ▸ (Λ.tendsto_rank (biproduct.lift f)).congr fun n => key (term n)

theorem GaussianFoundations.Cat.LimitCategory.ev_injective {f : κ → (E ⟶ F)} (h : ∀ n, Injective (ev fun i => (f i).hom n)) : Injective (ev fun i => Λ.lim.map (f i)) := by
  have r := tendsto_nhds_unique ((Λ.tendsto_rank_im_hyperfilter f).congr fun n => size_im _ (h n)) (Λ.tendsto_rank_obj E)
  exact (injective_iff_map_eq_zero _).2 fun a e => mem_bot.1 <|
    Λ.bundle E (back (fun i => Λ.lim.map (f i)) ⊥) (by simp [size_back rank, r]) ▸ mem_back.2 e

theorem GaussianFoundations.Cat.LimitCategory.exists_fraction (φ : Λ.lim.obj E ⟶ Λ.lim.obj F) : ∃ (G : _) (p : G ⟶ E) (q : G ⟶ F), IsIso (Λ.lim.map p) ∧ Λ.lim.map p ≫ φ = Λ.lim.map q := by
  obtain ⟨G, _, f, g, s, e⟩ := Λ.recover (subbundle_iff.2 ((sat_bot (Λ.bundle F) ⊤).back fun _ : Unit => Λ.lim.map biprod.fst ≫ φ + Λ.lim.map (-biprod.snd)))
  have := (Λ.exact f g s).mono
  have n {A B : Λ.D} (u : A ⟶ B) a : el (-u) a = -el u a := eq_neg_of_add_eq_zero_left (by rw [← elementMap_add]; simp)
  have m a : (∃ b, el (Λ.lim.map f) b = a) ↔ el φ (el (Λ.lim.map biprod.fst) a) = el (Λ.lim.map biprod.snd) a := by
    simpa [funext_iff, n, add_neg_eq_zero] using Iff.of_eq (congrArg (a ∈ elems ·) e)
  have c {E F G} (f : E ⟶ F) (g : F ⟶ G) a : el (Λ.lim.map g) (el (Λ.lim.map f) a) = el (Λ.lim.map (f ≫ g)) a := by simp
  have : Mono (Λ.lim.map (f ≫ biprod.fst)) := mono_iff.2 <| (injective_iff_map_eq_zero _).2 fun a h => by
    rw [← c] at h
    simpa [h, ← (m _).1 ⟨a, rfl⟩, -biprod.total] using congrArg (fun u => el (Λ.lim.map u) (el (Λ.lim.map f) a)) biprod.total.symm
  have : Epi (Λ.lim.map (f ≫ biprod.fst)) := epi_iff.2 fun a =>
    ((m (el (Λ.lim.map biprod.inl) a + el (Λ.lim.map biprod.inr) (el φ a))).2 (by simp [c, -Functor.map_comp])).imp fun b h => by
      rw [← c, h]; simp [c, -Functor.map_comp]
  exact ⟨G, f ≫ biprod.fst, f ≫ biprod.snd, isIso_of_mono_of_epi _, elementMap_ext fun a => by simpa using (m _).1 ⟨a, rfl⟩⟩

theorem GaussianFoundations.Cat.LimitCategory.exists_maps (Y : SumSubobject (Λ.lim.obj F) κ) : ∃ (E : _) (f : κ → (E ⟶ F)), Injective (ev fun i => Λ.lim.map (f i)) ∧ (im fun i => Λ.lim.map (f i)) = Y := by
  obtain ⟨M, φ, i, rfl⟩ := exists_im Y
  obtain ⟨E, ⟨e⟩⟩ := Λ.exists_iso (bundle_of_inj (Λ.bundle F) i)
  obtain ⟨u, hu⟩ := exists_lift (g := φ) (ev_map_sum Λ.lim F).1 fun x _ => (ev_map_sum Λ.lim F).2 x
  obtain ⟨G, p, q, _, h⟩ := Λ.exists_fraction (e.hom ≫ u)
  have k i : Λ.lim.map (q ≫ biproduct.π _ i) = (Λ.lim.map p ≫ e.hom) ≫ φ i := by simp [← h, ← hu]
  exact ⟨G, _, funext k ▸ ev_comp_inj _ i, im_eq_im _ k⟩

theorem GaussianFoundations.Cat.LimitCategory.exists_map (Y : Subobject (Λ.lim.obj F)) : ∃ (E : _) (f : E ⟶ F), Mono (Λ.lim.map f) ∧ subobjectImage (Λ.lim.map f) ⊤ = Y :=
  let ⟨E, f, i, e⟩ := Λ.exists_maps (auxiliaryTransform Y)
  ⟨E, f (), mono_iff.2 fun _ _ h => i (funext fun _ => h), auxiliaryTransform.injective (by rwa [img_top, ofSubobject_imageSubobject])⟩

def GaussianFoundations.Cat.LimitCategory.SumTo (X : ∀ n, SumSubobject (F.obj n) κ) (Y : SumSubobject (Λ.lim.obj F) κ) : Prop := ∃ (E : _) (f : κ → (E ⟶ F)),
  (im fun i => Λ.lim.map (f i)) = Y ∧ Tendsto (fun n => dist (im fun i => (f i).hom n) (X n)) (hyperfilter ℕ) (𝓝 0)

theorem GaussianFoundations.Cat.LimitCategory.sumTo_im (f : κ → (E ⟶ F)) : Λ.SumTo (fun n => im fun i => (f i).hom n) (im fun i => Λ.lim.map (f i)) := ⟨E, f, rfl, by simp⟩

theorem GaussianFoundations.Cat.LimitCategory.exists_sumTo (Y : SumSubobject (Λ.lim.obj F) κ) : ∃ X, Λ.SumTo X Y := let ⟨_, f, _, e⟩ := Λ.exists_maps Y; ⟨_, e ▸ Λ.sumTo_im f⟩

theorem GaussianFoundations.Cat.LimitCategory.sumTo_bot : Λ.SumTo (F := F) (κ := κ) (fun _ => ⊥) ⊥ := by simpa using Λ.sumTo_im fun _ : κ => (0 : F ⟶ F)

theorem GaussianFoundations.Cat.im_sum {D : Type} [SmallCategory D] [Abelian D] (Φ : TameSeq C ξ ⥤ D) [Φ.Additive] :
    (im fun i => Φ.map (biproduct.π (fun _ : κ => F) i)) = ⊤ := top_le_iff.1 fun x _ => (ev_map_sum Φ F).2 x

theorem GaussianFoundations.Cat.LimitCategory.sumTo_top : Λ.SumTo (F := F) (κ := κ) (fun _ => ⊤) ⊤ :=
  ⟨_, _, im_sum Λ.lim, tendsto_const_nhds.congr fun n => (dist_self ⊤).symm.trans (congrArg (dist · _) (im_sum (term n)).symm)⟩

variable {Λ}

theorem GaussianFoundations.Cat.LimitCategory.to_iff {X : ∀ n, Subobject (F.obj n)} {Y} : Λ.HasSubobjectLimit X Y ↔ Λ.SumTo (fun n => auxiliaryTransform (X n)) (auxiliaryTransform Y) := by
  simp only [HasSubobjectLimit, ← auxiliaryTransform.injective.eq_iff (b := Y), distance_dist, img_top, ofSubobject_imageSubobject]
  exact exists_congr fun E => ⟨fun ⟨f, h⟩ => ⟨fun _ => f, h⟩, fun ⟨f, h⟩ => ⟨f (), h⟩⟩

namespace GaussianFoundations.Cat.LimitCategory.SumTo
end GaussianFoundations.Cat.LimitCategory.SumTo
section
open GaussianFoundations GaussianFoundations.Cat GaussianFoundations.Cat.LimitCategory GaussianFoundations.Cat.LimitCategory.SumTo
variable {X X' : ∀ n, SumSubobject (F.obj n) κ} {Y Y' : SumSubobject (Λ.lim.obj F) κ}

theorem GaussianFoundations.Cat.LimitCategory.SumTo.congr_dist (h : Λ.SumTo X Y) (d : Tendsto (fun n => dist (X n) (X' n)) (hyperfilter ℕ) (𝓝 0)) : Λ.SumTo X' Y :=
  let ⟨E, f, e, t⟩ := h; ⟨E, f, e, squeeze_zero (fun _ => dist_nonneg) (fun n => dist_triangle _ (X n) _) (by simpa using t.add d)⟩

theorem GaussianFoundations.Cat.LimitCategory.SumTo.congr (h : Λ.SumTo X Y) (e : ∀ᶠ n in hyperfilter ℕ, X n = X' n) : Λ.SumTo X' Y :=
  h.congr_dist (tendsto_const_nhds.congr' (e.mono fun n e => by simp [e]))

theorem GaussianFoundations.Cat.LimitCategory.SumTo.tendsto_rank_of_sumTo (h : Λ.SumTo X Y) : Tendsto (fun n => (Bridge.size Statement.Numbers.rank) (X n)) (hyperfilter ℕ) (𝓝 ((Bridge.size Statement.Numbers.rank) Y)) := by
  obtain ⟨E, f, rfl, t⟩ := h
  exact (Λ.tendsto_rank_im_hyperfilter f).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun _ => abs_rank_sub_le_dist ..) t)

theorem GaussianFoundations.Cat.LimitCategory.SumTo.tendsto_excess (h : Λ.SumTo X Y) (k : Λ.SumTo X' Y') : Tendsto (fun n => excess (X n) (X' n)) (hyperfilter ℕ) (𝓝 (excess Y Y')) := by
  obtain ⟨⟨E, f, rfl, s⟩, G, g, rfl, t⟩ := And.intro h k
  refine .congr_dist ?_ (squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_excess_le ..) (add_zero (0 : ℝ) ▸ s.add t :))
  rw [excess, sup_map]
  exact ((Λ.tendsto_rank_im_hyperfilter _).sub (Λ.tendsto_rank_im_hyperfilter g)).congr fun n => congrArg ((Bridge.size Statement.Numbers.rank) · - _) (sup_map (term n) f g).symm

theorem GaussianFoundations.Cat.LimitCategory.SumTo.tendsto_dist (h : Λ.SumTo X Y) (k : Λ.SumTo X' Y') : Tendsto (fun n => dist (X n) (X' n)) (hyperfilter ℕ) (𝓝 (dist Y Y')) :=
  (h.tendsto_excess k).add (k.tendsto_excess h)

theorem GaussianFoundations.Cat.LimitCategory.SumTo.of_dist (h : Λ.SumTo X Y) (d : dist Y Y' = 0) : Λ.SumTo X Y' :=
  let ⟨_, k⟩ := Λ.exists_sumTo Y'; k.congr_dist (d ▸ dist_comm Y Y' ▸ k.tendsto_dist h)

theorem GaussianFoundations.Cat.LimitCategory.SumTo.dist_eq (h : Λ.SumTo X Y) (k : Λ.SumTo X Y') : dist Y Y' = 0 := tendsto_nhds_unique (h.tendsto_dist k) (by simp)

theorem GaussianFoundations.Cat.LimitCategory.SumTo.unique (h : Λ.SumTo X Y) (k : Λ.SumTo X Y') (s : Sat Y ⊤) (t : Sat Y' ⊤) : Y = Y' := s.eq_of_dist t (h.dist_eq k)

theorem GaussianFoundations.Cat.LimitCategory.SumTo.le (h : Λ.SumTo X Y) (k : Λ.SumTo X' Y') (s : Sat Y' ⊤) (l : ∀ᶠ n in hyperfilter ℕ, X n ≤ X' n) : Y ≤ Y' :=
  s.le_of_excess (le_of_tendsto (h.tendsto_excess k) (l.mono fun _ l => (excess_of_le l).le))

theorem GaussianFoundations.Cat.LimitCategory.SumTo.sumTo_of_tendsto_excess_rank (h : Λ.SumTo X Y) (e : Tendsto (fun n => excess (X n) (X' n)) (hyperfilter ℕ) (𝓝 0))
    (r : Tendsto (fun n => (Bridge.size Statement.Numbers.rank) (X' n)) (hyperfilter ℕ) (𝓝 ((Bridge.size Statement.Numbers.rank) Y))) : Λ.SumTo X' Y :=
  h.congr_dist (by simpa [dist_two] using ((e.const_mul 2).add r).sub h.tendsto_rank_of_sumTo)

theorem GaussianFoundations.Cat.LimitCategory.SumTo.of_excess (h : ∀ E (f : κ → (E ⟶ F)), Tendsto (fun n => excess (im fun i => (f i).hom n) (X n)) (hyperfilter ℕ)
    (𝓝 (excess (im fun i => Λ.lim.map (f i)) Y))) : Λ.SumTo X Y := by
  obtain ⟨E, f, -, rfl⟩ := Λ.exists_maps Y
  refine (Λ.sumTo_im f).sumTo_of_tendsto_excess_rank (by simpa using h E f) ?_
  have e n : (im fun i => (biproduct.π (fun _ : κ => F) i).hom n) = ⊤ := im_sum (term n)
  simpa only [e, im_sum, excess_of_ge le_top, sub_sub_cancel] using (Λ.sumTo_top (F := F) (κ := κ)).tendsto_rank_of_sumTo.sub (h _ (biproduct.π fun _ => F))

theorem GaussianFoundations.Cat.LimitCategory.SumTo.sup (h : Λ.SumTo X Y) (k : Λ.SumTo X' Y') : Λ.SumTo (fun n => X n ⊔ X' n) (Y ⊔ Y') := by
  obtain ⟨⟨E, f, rfl, s⟩, G, g, rfl, t⟩ := And.intro h k
  exact ⟨_, _, (sup_map Λ.lim f g).symm, squeeze_zero (fun _ => dist_nonneg)
    (fun n => (congrArg (dist · _) (sup_map (term n) f g)).ge.trans (dist_sup ..)) (add_zero (0 : ℝ) ▸ s.add t :)⟩

theorem GaussianFoundations.Cat.LimitCategory.SumTo.inf (h : Λ.SumTo X Y) (k : Λ.SumTo X' Y') : Λ.SumTo (fun n => X n ⊓ X' n) (Y ⊓ Y') := by
  obtain ⟨Z, z⟩ := Λ.exists_sumTo (Y ⊓ Y')
  refine z.sumTo_of_tendsto_excess_rank (squeeze_zero (fun _ => excess_nonneg ..) (fun _ => excess_inf ..) ?_) ?_
  · simpa [excess_of_le] using (z.tendsto_excess h).add (z.tendsto_excess k)
  · simpa [excess_eq] using h.tendsto_rank_of_sumTo.sub (h.tendsto_excess k)

theorem GaussianFoundations.Cat.LimitCategory.SumTo.map (h : Λ.SumTo X Y) (m : Mat κ ν) : Λ.SumTo (fun n => (X n).map m) (Y.map m) := by
  obtain ⟨E, f, rfl, t⟩ := h
  refine ⟨E, m.app f, by simp [map_im, map_app], squeeze_zero (fun _ => dist_nonneg) (fun n => .trans (le_of_eq ?_) (dist_map m ..)) t⟩
  rw [map_im]; congr 2; exact funext (map_app (term n) m f)

theorem GaussianFoundations.Cat.LimitCategory.SumTo.comap (h : Λ.SumTo X Y) (m : Mat ν κ) : Λ.SumTo (fun n => (X n).comap m) (Y.comap m) := .of_excess fun E f => by
  have e n i : (m.app f i).hom n = m.app (fun i => (f i).hom n) i := map_app (term n) m f i
  convert (Λ.sumTo_im (m.app f)).tendsto_excess h using 2 <;> exact excess_congr (by simp [map_app, e])

theorem GaussianFoundations.Cat.LimitCategory.SumTo.reindex (h : Λ.SumTo X Y) (e : κ ≃ ν) : Λ.SumTo (fun n => (X n).reindex e) (Y.reindex e) := h.comap _

theorem GaussianFoundations.Cat.LimitCategory.SumTo.prod {X' : ∀ n, SumSubobject (F.obj n) ν} {Y'} (h : Λ.SumTo X Y) (k : Λ.SumTo X' Y') : Λ.SumTo (fun n => (X n).prod (X' n)) (Y.prod Y') :=
  (h.comap _).inf (k.comap _)

theorem GaussianFoundations.Cat.LimitCategory.SumTo.push (h : Λ.SumTo X Y) (u : F ⟶ F') : Λ.SumTo (fun n => push (u.hom n) (X n)) (push (Λ.lim.map u) Y) := by
  obtain ⟨E, f, rfl, t⟩ := h
  exact ⟨E, fun i => f i ≫ u, by simp, squeeze_zero (fun _ => dist_nonneg) (fun n => .trans (by simp) (dist_push (u.hom n) ..)) t⟩

theorem GaussianFoundations.Cat.LimitCategory.SumTo.along {X : ∀ n, SumSubobject (F.obj n) Unit} {Y} (h : Λ.SumTo X Y) (u : κ → (F ⟶ F')) :
    Λ.SumTo (fun n => along (fun i => (u i).hom n) (X n)) (along (fun i => Λ.lim.map (u i)) Y) := by
  obtain ⟨E, f, rfl, t⟩ := h
  obtain ⟨f, rfl⟩ : ∃ g, (fun _ => g) = f := ⟨f (), rfl⟩
  exact ⟨E, fun i => f ≫ u i, by simp [along_im],
    squeeze_zero (fun _ => dist_nonneg) (fun n => .trans (by simp [along_im]) (dist_along (fun i => (u i).hom n) ..)) t⟩

theorem GaussianFoundations.Cat.LimitCategory.SumTo.back (h : Λ.SumTo X Y) (u : κ → (F' ⟶ F)) : Λ.HasSubobjectLimit (fun n => back (fun i => (u i).hom n) (X n)) (back (fun i => Λ.lim.map (u i)) Y) :=
  to_iff.2 <| .of_excess fun E f => by
    convert (Λ.sumTo_im fun i => f () ≫ u i).tendsto_excess h using 2 <;> exact excess_congr (by simp [mem_ofSubobject_iff])

theorem GaussianFoundations.Cat.LimitCategory.SumTo.tensor {X' : ∀ n, SumSubobject (F'.obj n) ν} {Y'} (h : Λ.SumTo X Y) (k : Λ.SumTo X' Y') :
    Λ.SumTo (F := F ⊗ F') (fun n => Bridge.tensor (X n) (X' n)) (Bridge.push (Functor.LaxMonoidal.μ Λ.lim F F') (Bridge.tensor Y Y')) := by
  obtain ⟨⟨E, f, -, rfl⟩, G, g, -, rfl⟩ := And.intro (Λ.exists_maps Y) (Λ.exists_maps Y')
  have t : Λ.SumTo (F := F ⊗ F') (fun n => Bridge.tensor (im fun i => (f i).hom n) (im fun i => (g i).hom n))
      (Bridge.push (Functor.LaxMonoidal.μ Λ.lim F F') (Bridge.tensor (im fun i => Λ.lim.map (f i)) (im fun i => Λ.lim.map (g i)))) := by
    simp only [im_tensor, push_im]
    rw [im_eq_im (Functor.LaxMonoidal.μ Λ.lim E G) fun _ => Functor.LaxMonoidal.μ_natural ..]; exact Λ.sumTo_im fun p : κ × ν => f p.1 ⊗ₘ g p.2
  refine t.sumTo_of_tendsto_excess_rank (squeeze_zero (fun _ => excess_nonneg ..) (fun n => excess_tensor (F.2.1 n) (F'.2.1 n) ..) ?_) ?_
  · simpa using (((Λ.sumTo_im f).tendsto_excess h).mul (Λ.tendsto_rank_im_hyperfilter g)).add ((Λ.tendsto_rank_im_hyperfilter f).mul ((Λ.sumTo_im g).tendsto_excess k))
  · rw [size_push, subobjectRank_tensor (Λ.bundle _) (Λ.bundle _)]
    exact (h.tendsto_rank_of_sumTo.mul k.tendsto_rank_of_sumTo).congr fun n => (subobjectRank_tensor (F.2.1 n) (F'.2.1 n)).symm

end

namespace GaussianFoundations.Cat.LimitCategory.HasSubobjectLimit
end GaussianFoundations.Cat.LimitCategory.HasSubobjectLimit
section
open GaussianFoundations GaussianFoundations.Cat GaussianFoundations.Cat.LimitCategory GaussianFoundations.Cat.LimitCategory.HasSubobjectLimit
variable {X X' : ∀ n, Subobject (F.obj n)} {Y Y' : Subobject (Λ.lim.obj F)}

theorem GaussianFoundations.Cat.LimitCategory.HasSubobjectLimit.sum (h : Λ.HasSubobjectLimit X Y) : Λ.SumTo (fun n => auxiliaryTransform (X n)) (auxiliaryTransform Y) := to_iff.1 h

theorem GaussianFoundations.Cat.LimitCategory.HasSubobjectLimit.tendsto_rank (h : Λ.HasSubobjectLimit X Y) : Tendsto (fun n => rank (X n : C n)) (hyperfilter ℕ) (𝓝 (rank (Y : Λ.D))) := by
  simpa using h.sum.tendsto_rank_of_sumTo

theorem GaussianFoundations.Cat.LimitCategory.HasSubobjectLimit.tendsto_distance (h : Λ.HasSubobjectLimit X Y) (k : Λ.HasSubobjectLimit X' Y') : Tendsto (fun n => distance (X n) (X' n)) (hyperfilter ℕ) (𝓝 (distance Y Y')) := by
  simpa only [distance_dist] using h.sum.tendsto_dist k.sum

theorem GaussianFoundations.Cat.LimitCategory.HasSubobjectLimit.inf (h : Λ.HasSubobjectLimit X Y) (k : Λ.HasSubobjectLimit X' Y') : Λ.HasSubobjectLimit (fun n => X n ⊓ X' n) (Y ⊓ Y') := to_iff.2 (by simpa using h.sum.inf k.sum)
theorem GaussianFoundations.Cat.LimitCategory.HasSubobjectLimit.sup (h : Λ.HasSubobjectLimit X Y) (k : Λ.HasSubobjectLimit X' Y') : Λ.HasSubobjectLimit (fun n => X n ⊔ X' n) (Y ⊔ Y') := to_iff.2 (by simpa using h.sum.sup k.sum)

theorem GaussianFoundations.Cat.LimitCategory.HasSubobjectLimit.img (h : Λ.HasSubobjectLimit X Y) (u : F ⟶ F') : Λ.HasSubobjectLimit (fun n => subobjectImage (u.hom n) (X n)) (subobjectImage (Λ.lim.map u) Y) :=
  to_iff.2 (by simpa only [ofSubobject_img] using h.sum.push u)

theorem GaussianFoundations.Cat.LimitCategory.HasSubobjectLimit.preimg (h : Λ.HasSubobjectLimit X Y) (u : F' ⟶ F) : Λ.HasSubobjectLimit (fun n => preimg (u.hom n) (X n)) (preimg (Λ.lim.map u) Y) := by
  convert h.sum.back fun _ => u <;> exact ext_elems (by simp [mem_ofSubobject_iff])

end
end
end
end

-- Categories/RescaledCodes/Lengths.lean
section
noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Limits MonoidalCategory Function Statement Bridge
variable {C P ι : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] [Finite ι]
  {W : C} {I J : UnitSubobject C} {ε : ℝ}

section
variable {X B : SumSubobject W ι}

theorem gap_mul (h : I ⊔ J = ⊤) (X Y : SumSubobject W ι) : gap (act (I * J) ⊤) X Y = gap (act I ⊤) X Y + gap (act J ⊤) X Y := by
  have split (Y : SumSubobject W ι) : act I Y ⊔ act J Y = Y := by rw [← sup_act, h, top_act]
  have le (I J) (X : SumSubobject W ι) : act I (X ⊔ act J ⊤) ≤ X ⊔ act (I * J) ⊤ := by
    rw [mul_act, act, times_sup, push_sup]; exact sup_le_sup_right (act_le ..) _
  have key (X : SumSubobject W ι) : (Bridge.size Statement.Numbers.degree) (X ⊔ act (I * J) ⊤) = (Bridge.size Statement.Numbers.degree) (X ⊔ act I ⊤) + (Bridge.size Statement.Numbers.degree) (X ⊔ act J ⊤) - (Bridge.size Statement.Numbers.degree) (⊤ : SumSubobject W ι) := by
    rw [← size_modular, ← sup_sup_distrib_left, split, sup_top_eq, add_sub_cancel_left]
    refine congrArg _ (le_antisymm (le_inf (sup_le_sup_left ?_ _) (sup_le_sup_left ?_ _)) ((split _).ge.trans (sup_le
      ((act_mono le_rfl inf_le_right).trans (le ..)) ((act_mono le_rfl inf_le_left).trans (mul_comm I J ▸ le ..))))) <;> rw [mul_act]
    exacts [act_mono le_rfl le_top, act_le ..]
  simp only [gap_eq, key]; ring

variable (b : IsBundle W) (r : (Bridge.size Statement.Numbers.rank) I = 1)
include b r

theorem degree_sup_le_of_sat (s : Sat X ⊤) (l : act I ⊤ ≤ B) (Y : SumSubobject W ι) : (Bridge.size Statement.Numbers.degree) (Y ⊔ B) ≤ (Bridge.size Statement.Numbers.degree) (X ⊔ B) - (Bridge.size Statement.Numbers.degree) I * ((Bridge.size Statement.Numbers.rank) (X ⊔ Y) - (Bridge.size Statement.Numbers.rank) X) := by
  have full {Y : SumSubobject W ι} (l' : B ≤ Y) (Y' : SumSubobject W ι) : (Bridge.size Statement.Numbers.rank) Y' ≤ (Bridge.size Statement.Numbers.rank) Y :=
    (subobjectRank_mono le_top).trans (by simpa only [subobjectRank_act b, r, one_mul] using subobjectRank_mono (l.trans l'))
  have sub : act I (X ⊔ Y) ≤ (X ⊔ Y) ⊓ (X ⊔ B) := le_inf (act_le ..) (((act_mono le_rfl le_top).trans l).trans le_sup_right)
  have e : X ⊓ act I (X ⊔ Y) = act I X := le_antisymm (((s.mono le_sup_left le_top).act b I).le_of_null inf_le_right
    (by rw [subobjectRank_act b, r, one_mul]; exact subobjectRank_mono (sup_le (act_le ..) inf_le_left))) (le_inf (act_le ..) (act_mono le_rfl le_sup_left))
  have h := size_modular degree X (act I (X ⊔ Y))
  rw [e, degree_act₂ b, degree_act₂ b, r] at h
  linarith [size_modular degree (X ⊔ Y) (X ⊔ B), dgr_le_of_le_of_rnk_le (show Y ⊔ B ≤ (X ⊔ Y) ⊔ (X ⊔ B) by order) (full le_sup_right _),
    dgr_le_of_le_of_rnk_le (sup_le (le_inf le_sup_left le_sup_left) sub)
      ((subobjectRank_mono inf_le_left).trans (by simpa only [subobjectRank_act b, r, one_mul] using subobjectRank_mono (le_sup_right (a := X) (b := act I (X ⊔ Y)))))]

theorem dist_gap_le {X' Y Y' : SumSubobject W ι} (s : Sat X ⊤) (s' : Sat X' ⊤) (t : Sat Y ⊤) (t' : Sat Y' ⊤) :
    dist (gap (act I ⊤) X Y) (gap (act I ⊤) X' Y') ≤ -2 * (Bridge.size Statement.Numbers.degree) I * (dist X X' + dist Y Y') := by
  have one {X X' : SumSubobject W ι} (s : Sat X ⊤) (s' : Sat X' ⊤) Y : gap (act I ⊤) Y X' ≤ gap (act I ⊤) X Y - 2 * (Bridge.size Statement.Numbers.degree) I * dist X X' := by
    simp only [gap_eq, sup_comm Y X', sup_assoc, dist_excess, excess]
    nlinarith [degree_sup_le_of_sat b r s (le_sup_right (a := Y)) X', degree_sup_le_of_sat b r s' le_rfl X, dgr_nonpos_of_isConstant Spectator.unit.const I, subobjectRank_mono (le_sup_left (a := X') (b := X))]
  have := one s' s Y'; have := one t' t X
  rw [dist_comm] at *
  rw [Real.dist_eq, abs_le]; constructor <;> linarith [one s s' Y, one t t' X']

end

variable (τ : Twists C P) {X Y : Subobject W}

theorem gap_ideal_le {V : DivisorGroup P} (v : 0 ≤ V) (h : ∀ p, 0 < V.1 p → τ.distance p (V.1 p) X Y ≤ ε) :
    gap (act (ideal τ V) ⊤) (auxiliaryTransform X) (auxiliaryTransform Y) ≤ ε * dd V := by
  obtain ⟨s, e⟩ := Set.Finite.exists_finset_coe (s := support V.1) V.2
  rw [Bridge.ideal, finprod_eq_prod_of_mulSupport_subset _ (e ▸ support_power τ V), show dd V = _ from finsum_eq_sum_of_support_subset _ e.ge]
  clear e
  induction s using Finset.cons_induction with
  | empty => simp [gap, show (1 : UnitSubobject C) = ⊤ from rfl]
  | cons p s n k =>
    rw [Finset.prod_cons, Finset.sum_cons, gap_mul, mul_add]
    · refine add_le_add ?_ k
      obtain e | l := (show 0 ≤ V.1 p from v p).eq_or_lt
      · simp [← e, gap, show (1 : UnitSubobject C) = ⊤ from rfl]
      · simpa only [power, l, ite_true, distance_eq_gap, div_le_iff₀ l] using h p l
    rw [sup_comm, ← s.prod_coe_sort, ← finprod_eq_prod_of_fintype]
    refine coprime_finprod fun q => ?_
    unfold power; split_ifs with a b
    · rw [← (auxiliaryTransform (W := 𝟙_ C)).map_sup, τ.sup (ne_of_mem_of_not_mem q.2 n) a b, (auxiliaryTransform (W := 𝟙_ C)).map_top]
    exacts [sup_top_eq _, top_sup_eq _, top_sup_eq _]

end GaussianFoundations.Cat
end
end

-- Categories/RescaledCodes/BoundedColength.lean
section
noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Limits MonoidalCategory Filter Topology Function Statement Bridge
variable {C : ℕ → Type} [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] {ξ : ℕ → ℝ}

theorem exists_termwise_lift {P : ObjectProperty (∀ n, C n)} {E F G : P.FullSubcategory} {f : E ⟶ F} {g : G ⟶ F} (m : ∀ n, Mono (f.hom n))
    (l : ∀ n, (im fun _ : Unit => g.hom n) ≤ im fun _ => f.hom n) : ∃ u, u ≫ f = g := by
  choose u e using fun n => exists_lift (ev_unit_inj (f.hom n)) (l n)
  exact ⟨ObjectProperty.homMk u, ObjectProperty.hom_ext _ (funext fun n => congrFun (e n) ())⟩

variable [∀ n, MonoidalCategory (C n)] [∀ n, SymmetricCategory (C n)] [∀ n, Numbers (C n)] [∀ n, Statement.Rules (C n)]
  {I : ∀ n, UnitSubobject (C n)} {E F : TameSeq C ξ} {X : ∀ n, SumSubobject (F.obj n) Unit}

def Shallow (ξ : ℕ → ℝ) (I : ∀ n, UnitSubobject (C n)) : Prop := (∀ n, (Bridge.size Statement.Numbers.rank) (I n) = 1) ∧ ∃ c, ∀ᶠ n in hyperfilter ℕ, c ≤ (Bridge.size Statement.Numbers.degree) (I n) / (ξ n).exp

theorem Shallow.tame (h : Shallow ξ I) {X : ∀ n, Subobject (F.obj n)} (l : ∀ n, act (I n) ⊤ ≤ auxiliaryTransform (X n)) : IsTame C ξ fun n => X n := by
  obtain ⟨⟨r, c, hc⟩, b, ⟨s, hs⟩, tame⟩ := And.intro h F.2
  have b' n := (isQuot_coe (X n)).bundle_iff.2 (sat_bot (b n) _)
  have full n (Y : SumSubobject (F.obj n) Unit) : (Bridge.size Statement.Numbers.rank) Y ≤ (Bridge.size Statement.Numbers.rank) (auxiliaryTransform (X n)) := (subobjectRank_mono le_top).trans (by simpa only [subobjectRank_act (b n), r, one_mul] using subobjectRank_mono (l n))
  refine ⟨b', ⟨s, hs.mono fun n => le_trans (by simpa using subobjectRank_mono (le_top (a := auxiliaryTransform (X n))))⟩, fun ε e => ?_⟩
  obtain ⟨a, ha⟩ := tame ε e
  refine ⟨a - c, (ha.and hc).mono fun n ⟨ha, hc⟩ => le_trans (add_le_add ?_ ?_) ha⟩ <;> rw [le_div_iff₀ (ξ n).exp_pos] at hc
  · obtain ⟨Y, -, -, e⟩ := (isQuot_coe (X n)).exists_h₀ (b' n) (-(a * (ξ n).exp))
    exact (h₀_mono (b' n) (by linarith [dgr_nonpos_of_isConstant Spectator.unit.const (I n)])).trans (e.trans_le ((isQuot_top _).le_h₀ (b n) _ bot_le le_top))
  refine (h₁_anti (b' n) (a := a * (ξ n).exp - (Bridge.size Statement.Numbers.degree) (I n)) (by linarith)).trans ?_
  obtain ⟨Y, -, le, e⟩ := (isQuot_coe (X n)).exists_h₀ (b' n) (a * (ξ n).exp - (Bridge.size Statement.Numbers.degree) (I n))
  obtain ⟨Y', le', rk, sat⟩ := exists_sat (le_top (a := Y))
  have one := degree_sup_le_of_sat (b n) (r n) sat (l n) ⊤
  have two := (isQuot_top _).le_h₀ (Y := Y') (b n) (a * (ξ n).exp) bot_le le_top
  rw [h₁_eq (b' n), h₁_eq (b n), e, ← size_ofSubobject degree, ← size_ofSubobject rank, (subobjectRank_mono le_top).antisymm (full n ⊤), ← rk]
  simp only [top_sup_eq, sup_top_eq, size_top, size_bot, Nat.card_unique, Nat.cast_one] at one two ⊢
  linarith [size_modular degree Y' (auxiliaryTransform (X n)), dgr_le_of_le_of_rnk_le (le_inf le' le) (rk ▸ subobjectRank_mono inf_le_left)]

theorem Shallow.exists_mono (h : Shallow ξ I) (l : ∀ n, act (I n) ⊤ ≤ X n) :
    ∃ (E : _) (f : E ⟶ F), (∀ n, Mono (f.hom n)) ∧ ∀ n, (im fun _ => f.hom n) = X n :=
  ⟨⟨_, h.tame (X := fun n => auxiliaryTransform.symm (X n)) (by simpa)⟩, ObjectProperty.homMk fun n => (auxiliaryTransform.symm (X n)).arrow,
    fun _ => Subobject.arrow_mono _, fun _ => auxiliaryTransform.apply_symm_apply _⟩

namespace LimitCategory
variable (Λ : LimitCategory C ξ)

inductive Exactly : (∀ n, SumSubobject (F.obj n) Unit) → SumSubobject (Λ.lim.obj F) Unit → Prop
  | mk {E : TameSeq C ξ} (f : E ⟶ F) : (∀ n, Mono (f.hom n)) → Exactly (fun n => im fun _ => f.hom n) (im fun _ => Λ.lim.map f)

def IdealTo (I : ∀ n, UnitSubobject (C n)) (J : UnitSubobject Λ.D) : Prop := ∃ Y, Λ.Exactly (F := 𝟙_ _) I Y ∧ push (Functor.OplaxMonoidal.η Λ.lim) Y = J

variable {Λ} {Y Y' : SumSubobject (Λ.lim.obj F) Unit} {J J' : UnitSubobject Λ.D}

theorem Exactly.top : Λ.Exactly (F := F) (fun _ => ⊤) ⊤ := by
  have := Exactly.mk (Λ := Λ) (𝟙 F) fun n => inferInstanceAs (Mono (𝟙 _))
  rwa [funext fun n => show (im fun _ => (𝟙 F : F ⟶ F).hom n) = ⊤ from im_epi (𝟙 _), im_epi] at this

theorem Exactly.le {X'} (h : Λ.Exactly X Y) (k : Λ.Exactly X' Y') (l : X ≤ X') : Y ≤ Y' := by
  obtain ⟨⟨f, -⟩, ⟨g, m⟩⟩ := And.intro h k
  obtain ⟨u, rfl⟩ := exists_termwise_lift m l
  exact im_le_im _ fun _ => Λ.lim.map_comp ..

theorem Exactly.tendsto (h : Λ.Exactly X Y) :
    Tendsto (fun n => (Bridge.size Statement.Numbers.rank) (X n)) (hyperfilter ℕ) (𝓝 ((Bridge.size Statement.Numbers.rank) Y)) ∧ Tendsto (fun n => (Bridge.size Statement.Numbers.degree) (X n) / (ξ n).exp) (hyperfilter ℕ) (𝓝 ((Bridge.size Statement.Numbers.degree) Y)) := by
  obtain @⟨E, f, m⟩ := h
  have t := Λ.tendsto_rank f
  simp only [← size_ofSubobject rank, img_top, ofSubobject_imageSubobject, size_im _ (ev_unit_inj (f.hom _))] at t ⊢
  have k := excess_im (fun _ : Unit => Λ.lim.map f) ⊥
  rw [excess_of_ge bot_le, tendsto_nhds_unique t (Λ.tendsto_rank_obj E), size_bot, size_ofSubobject, sub_right_inj] at k
  rw [size_im degree ((injective_iff_map_eq_zero _).2 fun a e => mem_bot.1 (Λ.bundle E _ k.symm ▸ mem_back.2 (by simpa using e)))]
  exact ⟨t, Λ.tendsto_degree E⟩

theorem Exactly.sup (h : Λ.Exactly X Y) (s : Shallow ξ I) (l : ∀ n, act (I n) ⊤ ≤ X n) (g : E ⟶ F) :
    Λ.Exactly (fun n => (im fun _ => g.hom n) ⊔ X n) ((im fun _ => Λ.lim.map g) ⊔ Y) := by
  obtain @⟨G, f, m⟩ := h
  have c {E F G : TameSeq C ξ} (f : E ⟶ F) (g : F ⟶ G) n a : el (g.hom n) (el (f.hom n) a) = el ((f ≫ g).hom n) a := (elementMap_comp₂ ..).symm
  obtain ⟨T, t, mt, et⟩ := s.exists_mono fun n => (l n).trans (le_sup_right (a := im fun _ => g.hom n))
  obtain ⟨K, k, mk, ek⟩ := s.exists_mono (X := fun n => auxiliaryTransform (back (fun _ : Unit => g.hom n) (im fun _ => f.hom n))) fun n x h =>
    mem_ofSubobject_iff.2 (mem_back.2 (l n (act_mono le_rfl le_top ((push_act ..).le (mem_push.2 ⟨x, h, rfl⟩)))))
  obtain ⟨k', ek'⟩ := exists_termwise_lift (g := k ≫ g) m fun n => im_le.2 fun a =>
    (ev_comp (k.hom n) ..).symm ▸ mem_back.1 (mem_ofSubobject_iff.1 ((ek n).le (ev_mem _ a)))
  have et' n := (et n).trans (sup_map (term n) (fun _ => g) fun _ => f)
  obtain ⟨e, ee⟩ := exists_termwise_lift (g := biprod.desc g f) mt fun n => (et' n).ge
  have := (Λ.exact (biprod.lift k (-k')) e fun n => ?_).2.epi_g
  · rw [← funext et, sup_map, ← ee, im_eq_im (Λ.lim.map e) fun _ => Λ.lim.map_comp ..]; exact .mk t mt
  refine (shortComplex_exact_of_exact_el fun a => ?_).imp fun _ x => .mk' x (mono_of_mono_fac (h := k.hom n) (congrArg (·.hom n) (biprod.lift_fst k (-k'))))
    (epi_iff.2 fun a => (mem_im.1 ((et' n).le (ev_mem _ a))).imp fun b h => el_injective₂ (t.hom n) (by rw [c, ee]; exact congrFun h ()))
  rw [← el_eq_zero_iff (t.hom n), c, ee]
  refine ⟨fun h => ?_, by rintro ⟨a, rfl⟩; rw [c, biprod.lift_desc, Preadditive.neg_comp, ek', add_neg_cancel]; exact elementMap_zero a⟩
  rw [biprod.desc_eq, add_term, elementMap_add, ← c, ← c, add_eq_zero_iff_eq_neg, ← map_neg] at h
  obtain ⟨b, eb⟩ := mem_im.1 ((ek n).ge ((mem_ofSubobject_iff (x := fun _ => _)).2 (mem_back.2 (mem_im.2 ⟨_, funext fun _ => h.symm⟩))))
  have eb : el (k.hom n) b = _ := congrFun eb ()
  rw [← eb, c, ← ek', ← c, (el_injective₂ _).eq_iff] at h
  refine ⟨b, ?_⟩
  rw [biprod.lift_eq, Preadditive.neg_comp, ← Preadditive.comp_neg, add_term, elementMap_add, ← c, ← c, eb, h, map_neg, add_neg_eq_iff_eq_add, c, c]
  exact .trans (congrArg (fun f : E ⊞ G ⟶ E ⊞ G => el (f.hom n) a) (show _ = 𝟙 _ + biprod.snd ≫ (-biprod.inr) by simp [← biprod.total]))
    ((elementMap_add ..).trans (congrArg (· + _) (elementMap_id a)))

theorem IdealTo.act (i : Λ.IdealTo I J) (h : Λ.Exactly X Y) : Λ.Exactly (fun n => act (I n) (X n)) (act J Y) := by
  obtain ⟨⟨_, @⟨E, f, m⟩, rfl⟩, @⟨G, g, m'⟩⟩ := And.intro i h
  convert Exactly.mk (Λ := Λ) (f ▷ G ≫ (λ_ G).hom ≫ g) fun n => ?_ using 1
  · exact funext fun n => im_act ..
  · rw [push_im, im_act]
    exact (im_eq_im (Functor.OplaxMonoidal.δ Λ.lim E G) (by simp [Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_leftUnitor])).symm
  have := Rules.left_exact (G.2.1 n)
  have := preservesFiniteLimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight (G.obj n))
  exact mono_comp' ((tensorRight (G.obj n)).map_mono (f.hom n)) (mono_comp (λ_ (G.obj n)).hom (g.hom n))

theorem IdealTo.mul {I'} (i : Λ.IdealTo I J) : Λ.IdealTo I' J' → Λ.IdealTo (I * I') (J * J') :=
  fun ⟨_, h, e⟩ => ⟨_, i.act h, e ▸ push_act ..⟩

theorem IdealTo.unique : Λ.IdealTo I J → Λ.IdealTo I J' → J = J' := by
  rintro ⟨_, h, rfl⟩ ⟨_, k, rfl⟩; rw [(h.le k le_rfl).antisymm (k.le h le_rfl)]

theorem IdealTo.tendsto : Λ.IdealTo I J →
    Tendsto (fun n => (Bridge.size Statement.Numbers.rank) (I n)) (hyperfilter ℕ) (𝓝 ((Bridge.size Statement.Numbers.rank) J)) ∧ Tendsto (fun n => (Bridge.size Statement.Numbers.degree) (I n) / (ξ n).exp) (hyperfilter ℕ) (𝓝 ((Bridge.size Statement.Numbers.degree) J)) := by
  rintro ⟨_, h, rfl⟩; simpa only [size_push] using! h.tendsto

theorem IdealTo.sup {I'} (s : Shallow ξ I) : Λ.IdealTo I' J' → Λ.IdealTo I J → Λ.IdealTo (I' ⊔ I) (J' ⊔ J) := by
  rintro ⟨_, ⟨f, -⟩, rfl⟩ ⟨_, k, rfl⟩; exact ⟨_, k.sup s (fun n => (act_top (I n)).le) f, push_sup ..⟩

variable (Λ) in
theorem exists_idealTo (s : Shallow ξ I) : ∃ J, Λ.IdealTo I J :=
  have ⟨_, f, m, e⟩ := s.exists_mono (F := 𝟙_ _) fun n => (act_top (I n)).le
  ⟨_, im fun _ => Λ.lim.map f, by rw [← (funext e : _ = I)]; exact .mk f m, rfl⟩

end LimitCategory
end GaussianFoundations.Cat
end
end

-- Categories/StrictConstants/Realisation.lean
section
noncomputable section
namespace GaussianFoundations.Cat.Sorts
open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Function Statement Bridge
variable {D : Type} [SmallCategory D] [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Statement.Rules D]
  {A B E F : D} {κ ν : Type} [Finite κ] [Finite ν]

def rep (m : κ → (E ⟶ F)) (X : Subobject E) : SumSubobject F κ := along m (auxiliaryTransform X)

section
variable {m : κ → (E ⟶ F)} {X Y : Subobject E}

@[simp] theorem mem_rep {x} : x ∈ rep m X ↔ ∃ a ∈ elems X, ev m a = x := by rw [rep, shf_eq_im_arrow, along_im]; simp [mem_im, elems]

theorem rep_image (f : A ⟶ E) : rep m (imageSubobject f) = im fun i => f ≫ m i := by rw [rep, ofSubobject_imageSubobject, along_im]
theorem rep_top : rep m ⊤ = im m := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [mem_im]
@[simp] theorem rep_bot : rep m ⊥ = ⊥ := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [eq_comm]
theorem rep_img (f : A ⟶ E) (X) : rep m (subobjectImage f X) = rep (fun i => f ≫ m i) X := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
theorem rep_map (e : ν → κ) : (rep m X).map (.pull e) = rep (fun j => m (e j)) X := by apply GaussianFoundations.Lin.Sub.ext; intro; simp; rfl
theorem push_rep (u : F ⟶ B) : push u (rep m X) = rep (fun i => m i ≫ u) X := by simp [rep, shf_eq_im_arrow, along_im]
theorem rep_sup : rep m (X ⊔ Y) = rep m X ⊔ rep m Y := by rw [rep, ofSubobject_sup, along_sup]; rfl
theorem rep_le : rep m X ≤ im m := fun _ h => (mem_rep.1 h).elim fun a h => ⟨a, h.2⟩

variable (i : Injective (ev m))
include i

theorem rep_inf : rep m (X ⊓ Y) = rep m X ⊓ rep m Y := by rw [rep, ofSubobject_inf, along_inf i]; rfl

theorem rep_preimg {n : ν → (A ⟶ F)} {f : A ⟶ E} (e : κ → ν) (h : ∀ i, n (e i) = f ≫ m i) (X) :
    rep n (preimg f X) = im n ⊓ (rep m X).comap (.pull e) := by
  have key a : (Mat.pull e).app (ev n a) = ev m (el f a) := by ext; simp [h]
  apply GaussianFoundations.Lin.Sub.ext; intro x
  simp only [mem_rep, mem_preimg, Lin.Sub.mem_inf, Lin.Sub.mem_comap, mem_im]
  exact ⟨by rintro ⟨a, h, rfl⟩; exact ⟨⟨a, rfl⟩, _, h, (key a).symm⟩, by rintro ⟨⟨a, rfl⟩, b, h, e⟩; exact ⟨a, i (e.trans (key a)) ▸ h, rfl⟩⟩

theorem isQuot_rep (X : Subobject E) : IsQuot ⊥ (rep m X) X := by
  have h : IsQuot (auxiliaryTransform ⊥) (auxiliaryTransform X) X := by simpa using isQuot_coe X
  exact rep_bot (m := m) ▸ h.along i

theorem inj_comp (u : F ⟶ B) [Mono u] : Injective (ev fun j => m j ≫ u) :=
  fun _ _ h => i (funext fun j => el_injective₂ u (by simpa using congrFun h j))

theorem inj_elim (n : ν → (E ⟶ F)) : Injective (ev (Sum.elim m n)) := fun _ _ h => i (funext fun j => congrFun h (.inl j))

end

variable {S : Type} [SmallCategory S] [MonoidalCategory S] [SymmetricCategory S] (ι : S ⥤ D) [ι.Monoidal] {U U' V V' Q T : S}

theorem rank_rep_of_injective {m : κ → (E ⟶ F)} (i : Injective (ev m)) (X : Subobject E) : (Bridge.size Statement.Numbers.rank) (rep m X) = rank (X : D) := by simp [(isQuot_rep i X).size rank]

structure Realisation (U V : S) where
  κ : Type
  [finite : Finite κ]
  m : κ → (U ⟶ V)
  spec : Spectator (ι.obj V)
  injective : Injective (ev fun i => ι.map (m i))

instance fgx734_1 : FoundationFieldType (@Realisation.finite) := @Realisation.finite

class Sorted : Prop where
  const (U : S) : IsConstant (ι.obj U)
  pull {κ : Type} [Finite κ] {U V G : S} (m : κ → (U ⟶ V)) (g : κ → (G ⟶ V)) :
    ∃ X, IsStrict ι X ∧ ∀ a, a ∈ elems X ↔ ev (fun i => ι.map (m i)) a ∈ sim ι g
  enough (U : S) : ∃ Q V, Spectator (ι.obj Q) ∧ Nonempty (Realisation ι Q V) ∧ Nonempty (Realisation ι (U ⊗ Q) V)

variable {ι} [Sorted ι]

theorem bundle (U) : IsBundle (ι.obj U) := (Sorted.const U).1

theorem rank_tensor (U V) : rank (ι.obj (U ⊗ V)) = rank (ι.obj U) * rank (ι.obj V) := by
  rw [← adds_iso rank (μ ι U V), Rules.rank_tensor _ (bundle U)]

theorem spec_tensor (h : Spectator (ι.obj U)) (k : Spectator (ι.obj V)) : Spectator (ι.obj (U ⊗ V)) :=
  ⟨Sorted.const _, by rw [rank_tensor, h.rank, k.rank, one_mul]⟩

theorem whisker_comp (f : ι.obj U ⟶ ι.obj V) (g : ι.obj V ⟶ ι.obj Q) : whisker ι T (f ≫ g) = whisker ι T f ≫ whisker ι T g := by simp [whisker]

theorem inj_whisker {m : κ → (ι.obj U ⟶ ι.obj V)} (i : Injective (ev m)) (T) : Injective (ev fun j => whisker ι T (m j)) :=
  have := Rules.left_exact (bundle (ι := ι) T)
  ev_comp_inj _ (inj_comp (ev_map_inj (tensorLeft (ι.obj T)) i) (μ ι T V))

namespace Realisation
variable (ρ : Realisation ι U V) (ρ' : Realisation ι U' V')

abbrev n (i : ρ.κ) := ι.map (ρ.m i)

theorem inj : Injective (ev ρ.n) := ρ.injective

abbrev self (h : Spectator (ι.obj V)) : Realisation ι V V := { κ := Unit, m _ := 𝟙 V, spec := h, injective := ev_unit_inj _ }

def pull (e : U' ≅ U) : Realisation ι U' V :=
  { ρ with m i := e.hom ≫ ρ.m i, injective := by simpa only [ι.map_comp] using ev_comp_inj (ι.map e.hom) ρ.injective }

abbrev prod : Realisation ι (U ⊗ U') (V ⊗ V') where
  κ := ρ.κ × ρ'.κ
  m p := ρ.m p.1 ⊗ₘ ρ'.m p.2
  spec := spec_tensor ρ.spec ρ'.spec
  injective a b h := inj_whisker ρ'.inj U <| funext fun j => el_injective₂ (ι.map (β_ U V').hom) <| inj_whisker ρ.inj V' <| funext fun i => by
    have e : U ◁ ρ'.m j ≫ (β_ U V').hom ≫ V' ◁ ρ.m i = (ρ.m i ⊗ₘ ρ'.m j) ≫ (β_ V V').hom := by simp [tensorHom_def']
    simp only [ev_apply, whisker_map, ← elementMap_comp₂, ← ι.map_comp, Category.assoc, e]
    simp only [ι.map_comp, elementMap_comp₂]; exact congrArg _ (congrFun h (i, j))

end Realisation

theorem rep_tensor_cylinder (m : κ → (U ⟶ V)) (n : ν → (Q ⟶ V')) (X) :
    rep (fun p : κ × ν => ι.map (m p.1 ⊗ₘ n p.2)) (tensorSubobject ι X Q) = subobjectTensor ι (rep (fun i => ι.map (m i)) X) (sim ι n) := by
  obtain ⟨A, f, -, rfl⟩ := exists_eq_image X
  rw [cylinder_imageSubobject, rep_image, rep_image, subobjectTensor, sim, im_tensor, push_im]
  simp only [Category.assoc, ← μ_natural, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]

theorem rank_cylinder (X : Subobject (ι.obj U)) (Q) : rank (tensorSubobject ι X Q : D) = rank (ι.obj Q) * rank (X : D) := by
  have h : IsQuot (auxiliaryTransform ⊥) (auxiliaryTransform X) X := by simpa using isQuot_coe X
  simpa [Rules.rank_tensor _ (bundle Q)] using ((isQuot_cylinder (bundle Q) (bundle U) h).size rank).symm

theorem slopes_const_tensor (h : IsConstant A) (b : IsBundle E) : Statement.slopes (A ⊗ E) = ENNReal.ofReal (rank A) • Statement.slopes E := by
  have := slopes_finite b
  have e : Statement.slopes A = ENNReal.ofReal (rank A) • .dirac 0 := by
    rw [← Rules.slopes_mass h.1, ← MeasureTheory.Measure.map_const, ← MeasureTheory.Measure.map_congr (f := id) h.2, MeasureTheory.Measure.map_id]
  rw [Rules.slopes_tensor h.1 b, e, MeasureTheory.Measure.conv_smul_left, MeasureTheory.Measure.dirac_zero_conv]

variable {f : ι.obj U ⟶ ι.obj U'}

theorem strictMap (f : U ⟶ V) : IsStrictMap ι (ι.map f) := ⟨U, 𝟙 U, f, inferInstance, by simp⟩

theorem strict_whisker (T) : IsStrictMap ι f → IsStrictMap ι (whisker ι T f) := fun ⟨_, p, q, _, e⟩ =>
  ⟨_, T ◁ p, T ◁ q, by rw [← whisker_map, whisker]; infer_instance, by simp only [← whisker_map, ← whisker_comp, e]⟩

theorem strict_beside (Q) : IsStrictMap ι f → IsStrictMap ι (beside ι f Q) := fun ⟨_, p, q, _, e⟩ =>
  ⟨_, p ▷ Q, q ▷ Q, by rw [← beside_map, beside]; infer_instance, by
    simp only [← beside_map, ← e, beside, Category.assoc, Functor.Monoidal.μ_δ_assoc, comp_whiskerRight]⟩

theorem strict_img (f : U ⟶ V) {X} : IsStrict ι X → IsStrict ι (subobjectImage (ι.map f) X) := by rintro ⟨G, g, rfl⟩; exact ⟨G, g ≫ f, by simp [img_img]⟩

theorem isStrict_cylinder (Q) {X : Subobject (ι.obj U)} : IsStrict ι X → IsStrict ι (tensorSubobject ι X Q) := by rintro ⟨G, g, rfl⟩; exact ⟨_, g ▷ Q, by simp [cylinder_img]⟩

theorem strict_preimg {X} : IsStrictMap ι f → IsStrict ι X → IsStrict ι (preimg f X) := by
  rintro ⟨_, p, q, _, e⟩ ⟨G, g, rfl⟩
  obtain ⟨Y, s, h⟩ := Sorted.pull (ι := ι) (fun _ : Unit => q) fun _ => g
  convert strict_img p s
  refine ext_elems ((elements_surjective_of_epi (ι.map p)).forall.2 fun a => ?_)
  simp only [sim, mem_im, funext_iff, ev_apply, forall_const, ← e, elementMap_comp₂] at h
  simp only [mem_preimg, mem_img, mem_top, true_and, h]; exact ⟨fun h => ⟨a, h, rfl⟩, fun ⟨_, h, e⟩ => e ▸ h⟩

theorem strict_inf {X Y : Subobject (ι.obj U)} : IsStrict ι X → IsStrict ι Y → IsStrict ι (X ⊓ Y) := by
  rintro ⟨G, g, rfl⟩ h; rw [← subobjectImage_preimg]; exact strict_img g (strict_preimg (strictMap g) h)

abbrev graph (ρ : Realisation ι U V) (f : ι.obj U ⟶ ι.obj U') (ρ' : Realisation ι U' V) := Sum.elim ρ.n fun i => f ≫ ρ'.n i

theorem exists_graph (ρ : Realisation ι U V) (ρ' : Realisation ι U' V) : IsStrictMap ι f → ∃ (G : S) (g : _ → (G ⟶ V)),
    im (graph ρ f ρ') = sim ι g ∧ ∀ T, (im fun i => whisker ι T (graph ρ f ρ' i)) = sim ι fun i => T ◁ g i := by
  rintro ⟨G, p, q, _, e⟩
  have h i : ι.map (Sum.elim (p ≫ ρ.m ·) (q ≫ ρ'.m ·) i) = ι.map p ≫ graph ρ f ρ' i := by cases i <;> simp [← e]
  refine ⟨G, _, (im_eq_im _ h).symm, fun T => ?_⟩
  have : Epi (whisker ι T (ι.map p)) := by rw [whisker]; infer_instance
  exact (im_eq_im (whisker ι T (ι.map p)) fun i => by rw [← whisker_map, h, whisker_comp]).symm

end GaussianFoundations.Cat.Sorts
end
end

-- Categories/FirstLimit/Basic.lean
section
noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Limits MonoidalCategory Filter Topology Function Statement Bridge
variable {C : ℕ → Type} [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] [∀ n, MonoidalCategory (C n)] [∀ n, SymmetricCategory (C n)]
  [∀ n, Numbers (C n)] [∀ n, Statement.Rules (C n)] {ξ : ℕ → ℝ} (Λ : LimitCategory C ξ) {E F : TameSeq C ξ} {κ : Type} [Finite κ]
  {X X' : ∀ n, SumSubobject (F.obj n) κ} {c : ℝ}

def Reaches (X : ∀ n, SumSubobject (F.obj n) κ) (c : ℝ) : Prop := ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, ∃ Z, dist Z (X n) ≤ ε ∧ c - ε ≤ (Bridge.size Statement.Numbers.degree) Z / (ξ n).exp

theorem Reaches.of_tendsto {a : ℕ → ℝ} (t : Tendsto a (hyperfilter ℕ) (𝓝 c)) (h : ∀ᶠ n in hyperfilter ℕ, a n ≤ (Bridge.size Statement.Numbers.degree) (X n) / (ξ n).exp) : Reaches X c :=
  fun ε p => (h.and (t.eventually_const_le (sub_lt_self c p))).mono fun n h => ⟨X n, by simpa using p.le, h.2.trans h.1⟩

theorem tendsto_zero_of_le {I : Type} {l : Filter I} {f : I → ℝ} (p : ∀ n, 0 ≤ f n) (h : ∀ ε > 0, ∀ᶠ n in l, f n ≤ ε) : Tendsto f l (𝓝 0) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 (by simpa [abs_of_nonneg (p _)] using h)

theorem Reaches.exists_tame (h : Reaches X c) : ∃ (E : TameSeq C ξ) (f : κ → (E ⟶ F)), (∀ n, Injective (ev fun i => (f i).hom n)) ∧
    ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, dist (im fun i => (f i).hom n) (X n) ≤ ε ∧ c - ε ≤ degree (E.obj n) / (ξ n).exp := by
  obtain ⟨⟨S, b, ⟨r, hr⟩, t⟩, q⟩ : ∃ S : TameSeq C ξ, ∀ n, IsQuot ⊥ (⊤ : SumSubobject (F.obj n) κ) (S.obj n) :=
    ⟨_, fun n => im_sum (F := F) (κ := κ) (term n) ▸ isQuot_im (ev_map_sum (term n) F).1⟩
  obtain ⟨M, m⟩ : ∃ M, ∀ᶠ n in hyperfilter ℕ, ∀ Z : SumSubobject (F.obj n) κ, (Bridge.size Statement.Numbers.degree) Z / (ξ n).exp ≤ M := by
    obtain ⟨a, t⟩ := t 1 one_pos
    refine ⟨1 + |a| * r, (t.and hr).mono fun n ⟨t, hr⟩ Z => (div_le_iff₀ (ξ n).exp_pos).2 ?_⟩
    have k : a * (Bridge.size Statement.Numbers.rank) Z ≤ |a| * r := mul_le_mul (le_abs_self a) ((subobjectRank_mono le_top).trans (by simpa [(q n).size rank] using hr)) (subobjectRank_nonneg _) (abs_nonneg _)
    have := (q n).le_h₀ (Y := Z) (b n) (-(a * (ξ n).exp)) bot_le le_top
    simp only [size_bot] at this
    nlinarith [h₁_nonneg (S n) (a * (ξ n).exp), (ξ n).exp_pos]
  obtain ⟨s, lub⟩ := Real.exists_isLUB (s := {c | Reaches X c}) ⟨c, h⟩
    ⟨M + 1, fun c h => let ⟨n, ⟨Z, _, l⟩, m⟩ := ((h 1 one_pos).and m).exists; by linarith [m Z]⟩
  obtain ⟨Z, z⟩ := exists_diagonal_pos (l := hyperfilter ℕ) (p := fun ε n Z => dist Z (X n) ≤ ε ∧ s - ε ≤ (Bridge.size Statement.Numbers.degree) Z / (ξ n).exp) (fun ε p => by
    obtain ⟨c, h, l, -⟩ := lub.exists_between_sub_self (half_pos p)
    exact (h _ (half_pos p)).mono fun n ⟨Z, _, _⟩ => ⟨Z, by linarith, by linarith⟩) fun _ l h => ⟨h.1.trans l, by linarith [h.2]⟩
  choose A f i e using fun n => exists_im (Z n)
  have u n := e n ▸ isQuot_im (i n)
  have B n := bundle_of_inj (F.2.1 n) (i n)
  refine ⟨⟨A, B, ⟨r, hr.mono fun n => le_trans (by rw [(u n).size rank, (q n).size rank]; exact sub_le_sub (subobjectRank_mono le_top) le_rfl)⟩, fun ε p => ?_⟩, fun i => ⟨(f · i)⟩, i,
    fun ε p => (z ε p).mono fun n k => ⟨e n ▸ k.1, by dsimp only; grw [lub.1 h, (u n).size degree, k.2]; simp⟩⟩
  have no : ¬Reaches X (s + ε / 4) := fun h => by linarith [lub.1 h]
  simp only [Reaches, not_forall, ← Ultrafilter.eventually_not, not_exists, not_and, not_le] at no
  obtain ⟨⟨η, p', no⟩, a₀, t⟩ := And.intro no (t _ (half_pos p))
  obtain ⟨a, l₀, l₁, l₂⟩ := ((eventually_ge_atTop a₀).and <| (eventually_ge_atTop 0).and <|
    (tendsto_id.atTop_mul_const (half_pos p')).eventually_ge_atTop (M - s)).exists
  refine ⟨a, ?_⟩
  filter_upwards [t, m, no, z _ (half_pos p'), z (ε / 4) (by positivity)] with n t m no ⟨d, _⟩ ⟨_, g⟩
  have x := (ξ n).exp_pos
  obtain ⟨⟨Y, -, -, y⟩, Y', -, l, y'⟩ := And.intro ((u n).exists_h₀ (B n) (-(a * (ξ n).exp))) ((u n).exists_h₀ (B n) (a * (ξ n).exp))
  have k : (Bridge.size Statement.Numbers.degree) Y' / (ξ n).exp ≤ s + ε / 4 + a * dist Y' (Z n) := by
    obtain k | k := le_total (dist Y' (Z n)) (η / 2)
    · linarith [no Y' (by linarith [dist_triangle Y' (Z n) (X n)]), mul_nonneg l₁ (dist_nonneg (x := Y') (y := Z n))]
    · grw [m, ← k]; dsimp at l₂; linarith
  rw [div_le_iff₀ x, dist_eq_rank_sub_of_le l] at k; rw [le_div_iff₀ x] at g
  rw [h₁_eq (B n), y, y', (u n).size rank, (u n).size degree]
  linarith [(q n).le_h₀ (Y := Y) (b n) (-(a * (ξ n).exp)) bot_le le_top, h₀_mono (b n) (neg_le_neg (mul_le_mul_of_nonneg_right l₀ x.le)),
    h₁_nonneg (S n) (a₀ * (ξ n).exp)]

namespace LimitCategory

theorem exists_lim (h : Reaches X c) : ∃ Y, Sat Y ⊤ ∧ Λ.SumTo X Y ∧ c ≤ (Bridge.size Statement.Numbers.degree) Y := by
  obtain ⟨E, f, i, h⟩ := h.exists_tame
  obtain ⟨Y, s, -, d, l⟩ := exists_saturation (im fun i => Λ.lim.map (f i))
  refine ⟨Y, s, .of_dist ⟨E, f, rfl, tendsto_zero_of_le (fun _ => dist_nonneg) fun ε p => (h ε p).mono fun _ => And.left⟩ d, .trans ?_ l⟩
  rw [size_im _ (Λ.ev_injective i)]
  exact le_of_forall_sub_le fun ε p => ge_of_tendsto (Λ.tendsto_degree E) ((h ε p).mono fun _ => And.right)

theorem exists_to {X : ∀ n, Subobject (F.obj n)} {a : ℕ → ℝ} (t : Tendsto a (hyperfilter ℕ) (𝓝 c))
    (h : ∀ᶠ n in hyperfilter ℕ, Statement.height (X n) / (ξ n).exp ≤ a n) : ∃ Y, IsSubbundle Y ∧ Λ.HasSubobjectLimit X Y ∧ Statement.height Y ≤ c := by
  obtain ⟨Y, s, t, l⟩ := Λ.exists_lim (X := fun n => auxiliaryTransform (X n)) (.of_tendsto t.neg (by simpa [Statement.height, neg_div, neg_le] using h))
  obtain ⟨Y, rfl⟩ := auxiliaryTransform.surjective Y
  exact ⟨Y, subbundle_iff.2 s, to_iff.2 t, by simpa [Statement.height, neg_le] using l⟩

structure Best (X : ∀ n, SumSubobject (F.obj n) κ) (Y : SumSubobject (Λ.lim.obj F) κ) : Prop where
  lim : Λ.SumTo X Y
  tendsto_rescaled_degree : Tendsto (fun n => (Bridge.size Statement.Numbers.degree) (X n) / (ξ n).exp) (hyperfilter ℕ) (𝓝 ((Bridge.size Statement.Numbers.degree) Y))
  sub : ∃ (E : _) (f : κ → (E ⟶ F)), (im fun i => Λ.lim.map (f i)) = Y ∧ ∀ n, Injective (ev fun i => (f i).hom n) ∧ (im fun i => (f i).hom n) = X n
  quot : ∃ G : TameSeq C ξ, ∀ n, IsQuot (X n) ⊤ (G.obj n)

variable {Λ} {Y Y' : SumSubobject (Λ.lim.obj F) κ}

theorem SumTo.le_dgr_of_reaches (h : Λ.SumTo X Y) (s : Sat Y ⊤) (r : Reaches X c) : c ≤ (Bridge.size Statement.Numbers.degree) Y := let ⟨_, t, k, l⟩ := Λ.exists_lim r; k.unique h t s ▸ l

theorem HasSubobjectLimit.unique {X : ∀ n, Subobject (F.obj n)} {Y Y'} (h : Λ.HasSubobjectLimit X Y) (k : Λ.HasSubobjectLimit X Y') (s : IsSubbundle Y) (t : IsSubbundle Y') : Y = Y' :=
  auxiliaryTransform.injective (h.sum.unique k.sum (subbundle_iff.1 s) (subbundle_iff.1 t))

theorem HasSubobjectLimit.height_le {X : ∀ n, Subobject (F.obj n)} {Y} (h : Λ.HasSubobjectLimit X Y) (s : IsSubbundle Y) {a : ℕ → ℝ} (t : Tendsto a (hyperfilter ℕ) (𝓝 c))
    (e : ∀ᶠ n in hyperfilter ℕ, Statement.height (X n) / (ξ n).exp ≤ a n) : Statement.height Y ≤ c :=
  let ⟨_, t, k, l⟩ := Λ.exists_to t e; k.unique h t s ▸ l

theorem Best.sat (h : Λ.Best X Y) (n) : Sat (X n) ⊤ := let ⟨G, q⟩ := h.quot; (q n).bundle_iff.1 (G.2.1 n)

variable (Λ)

theorem best_im {f : κ → (E ⟶ F)} (i : ∀ n, Injective (ev fun i => (f i).hom n)) (G : TameSeq C ξ)
    (q : ∀ n, IsQuot (im fun i => (f i).hom n) ⊤ (G.obj n)) : Λ.Best (fun n => im fun i => (f i).hom n) (im fun i => Λ.lim.map (f i)) :=
  ⟨Λ.sumTo_im f, by simpa only [size_im _ (i _), size_im _ (Λ.ev_injective i)] using Λ.tendsto_degree E, ⟨E, f, rfl, fun n => ⟨i n, rfl⟩⟩, G, q⟩

theorem recover_in {f : κ → (E ⟶ F)} (i : ∀ n, Injective (ev fun i => (f i).hom n)) (s : Sat Y (im fun i => Λ.lim.map (f i))) :
    ∃ (E' G : TameSeq C ξ) (g : κ → (E' ⟶ F)), (im fun i => Λ.lim.map (g i)) = Y ∧ (∀ n, Injective (ev fun i => (g i).hom n)) ∧
      (∀ n, IsQuot (im fun i => (g i).hom n) (im fun i => (f i).hom n) (G.obj n)) ∧ IsQuot Y (im fun i => Λ.lim.map (f i)) (Λ.lim.obj G) := by
  have e : along (fun i => Λ.lim.map (f i)) (auxiliaryTransform (back (fun i => Λ.lim.map (f i)) Y)) = Y := le_antisymm
    (by rintro _ ⟨x, h, rfl⟩; exact mem_back.1 (mem_ofSubobject_iff.1 h)) fun x h => by obtain ⟨a, rfl⟩ := s.le h; exact ⟨fun _ => a, mem_ofSubobject_iff.2 (mem_back.2 h), rfl⟩
  have q := (isQuot_ofSubobject_cokernel (back (fun i => Λ.lim.map (f i)) Y)).along (Λ.ev_injective i)
  rw [e, ← im_epi (𝟙 _), along_im] at q
  obtain ⟨E', G, u, v, x, k⟩ := Λ.recover (q.bundle_iff.2 (by simpa using s))
  rw [← k, img_top, ofSubobject_imageSubobject, along_im] at e
  exact ⟨E', G, fun i => u ≫ f i, by simpa using e, fun n => have := (x n).mono; ev_comp_inj (u.hom n) (i n), fun n => (x n).isQuot (i n),
    e ▸ (Λ.exact u v x).isQuot (Λ.ev_injective i)⟩

theorem exists_best (s : Sat Y ⊤) : ∃ X, Λ.Best X Y := by
  obtain ⟨E, G, g, rfl, i, q, -⟩ := Λ.recover_in (Y := Y) (fun n => (ev_map_sum (term n) F).1) (by rwa [im_sum])
  exact ⟨_, Λ.best_im i G fun n => im_sum (F := F) (κ := κ) (term n) ▸ q n⟩

theorem exists_chain {Q} (s' : Sat Y' ⊤) (s : Sat Y ⊤) (q : IsQuot Y' Y Q) : ∃ (X' X : _) (G : TameSeq C ξ), Λ.Best X' Y' ∧ Λ.Best X Y ∧
    (∀ n, IsQuot (X' n) (X n) (G.obj n)) ∧ IsQuot Y' Y (Λ.lim.obj G) ∧
      ∀ w, Tendsto (fun n => h₀ (G.obj n) (w * (ξ n).exp) / (ξ n).exp) (hyperfilter ℕ) (𝓝 (h₀ Q w)) := by
  obtain ⟨X, b⟩ := Λ.exists_best s
  obtain ⟨⟨E, f, rfl, i⟩, T, t⟩ := And.intro b.sub b.quot
  obtain ⟨E', G, g, rfl, j, k, l⟩ := Λ.recover_in (i · |>.1) (s'.mono q.le le_top)
  simp only [(i _).2] at k
  choose R r using fun n => exists_quot (le_top (a := im fun i => (g i).hom n))
  exact ⟨_, X, G, Λ.best_im j ⟨R, .extension (fun n => .of_quot (k n) (r n) (t n)) G.2 T.2⟩ r, b, k, l,
    fun w => l.h₀_eq q (s'.mono q.le le_top) w ▸ Λ.tendsto_h₀ G w⟩

variable {Λ} in
theorem SumTo.reaches (h : Λ.SumTo X Y) (s : Sat Y ⊤) : Reaches X ((Bridge.size Statement.Numbers.degree) Y) := fun ε p => by
  obtain ⟨X', b⟩ := Λ.exists_best s
  exact (((b.lim.tendsto_dist h).eventually_le_const (by simpa)).and (b.tendsto_rescaled_degree.eventually_const_le (sub_lt_self _ p))).mono fun _ h => ⟨_, h⟩

variable {U V : ConstSeq C}

theorem sumTo_sim (m : κ → (U ⟶ V)) : Λ.SumTo (F := V.tame ξ) (fun n => im fun i => (m i).hom n) (sim Λ.strict m) :=
  Λ.sumTo_im fun i => (ObjectProperty.ιOfLE (areConstants_le C ξ)).map (m i)

theorem dgr_sim_strict_eq_zero (m : κ → (U ⟶ V)) : (Bridge.size Statement.Numbers.degree) (sim Λ.strict m) = 0 := dgr_im_eq_zero (Λ.constant U) (Λ.constant V) _
theorem sat_sim (m : κ → (U ⟶ V)) : Sat (sim Λ.strict m) ⊤ := sat_top_of_dgr_eq_zero (Λ.constant V) (Λ.dgr_sim_strict_eq_zero m)

theorem sim_iff {Y : SumSubobject (Λ.strict.obj V) κ} :
    (∃ (U : _) (m : κ → (U ⟶ V)), sim Λ.strict m = Y) ↔ Sat Y ⊤ ∧ ∃ X, Λ.SumTo (F := V.tame ξ) X Y ∧ ∀ n, (Bridge.size Statement.Numbers.degree) (X n) = 0 := by
  refine ⟨by rintro ⟨U, m, rfl⟩; exact ⟨Λ.sat_sim m, _, Λ.sumTo_sim m, fun n => dgr_im_eq_zero (U.2.1 n) (V.2.1 n) _⟩, fun ⟨s, X, t, d⟩ => ?_⟩
  choose A f i e using fun n => exists_im (X n)
  obtain rfl := funext e
  exact ⟨⟨A, fun n => constant_of_inj (V.2.1 n) (i n) (size_im degree (i n) ▸ d n), _,
    by simpa only [size_im _ (i _)] using t.tendsto_rank_of_sumTo.eventually_le_const (lt_add_one _)⟩, fun i => ⟨(f · i)⟩, (Λ.sumTo_sim _).unique t (Λ.sat_sim _) s⟩

def constants (V : ConstSeq C) : Class (lin (Λ.strict.obj V)) where
  Mem {κ} _ Y := ∃ (U : _) (m : κ → (U ⟶ V)), sim Λ.strict m = Y
  top := Λ.sim_iff.2 ⟨sat_of_excess (by simp), _, Λ.sumTo_top, fun n => (flat (V.2.1 n)).top⟩
  inf h k := let ⟨s, _, t, d⟩ := Λ.sim_iff.1 h; let ⟨s', _, t', d'⟩ := Λ.sim_iff.1 k
    Λ.sim_iff.2 ⟨s.inf_top s', _, t.inf t', fun n => (flat (V.2.1 n)).inf (d n) (d' n)⟩
  map {_ _ _ _ f _} := fun ⟨U, m, e⟩ => ⟨U, f.app m, by simp only [← e, sim, map_im, map_app]⟩
  comap h := let ⟨s, _, t, d⟩ := Λ.sim_iff.1 h; Λ.sim_iff.2 ⟨s.comap_top _, _, t.comap _, fun n => (flat (V.2.1 n)).comap (d n)⟩

theorem isStrict_iff {Y : Subobject (Λ.strict.obj V)} : IsStrict Λ.strict Y ↔ Λ.constants V (auxiliaryTransform Y) := by
  simp only [IsStrict, ← auxiliaryTransform.injective.eq_iff (b := Y), img_top, ofSubobject_imageSubobject]
  exact exists_congr fun E => ⟨fun ⟨f, h⟩ => ⟨fun _ => f, h⟩, fun ⟨f, h⟩ => ⟨f (), h⟩⟩

theorem isStrict_back (u : κ → (U ⟶ V)) {Y} (h : Λ.constants V Y) : IsStrict Λ.strict (back (fun i => Λ.strict.map (u i)) Y) :=
  let ⟨s, _, t, d⟩ := Λ.sim_iff.1 h
  Λ.isStrict_iff.2 <| Λ.sim_iff.2 ⟨s.back _, _, (t.back fun i => (ObjectProperty.ιOfLE (areConstants_le C ξ)).map (u i)).sum,
    fun n => dgr_shf_back_eq_zero (U.2.1 n) (V.2.1 n) _ (d n)⟩

end LimitCategory
end GaussianFoundations.Cat
end
end

-- Categories/StrictConstants/LimitRealisations.lean
section
namespace GaussianFoundations.Cat.Sorts
open CategoryTheory Limits MonoidalCategory Function Statement Bridge
variable {C : ℕ → Type} [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] [∀ n, MonoidalCategory (C n)] [∀ n, SymmetricCategory (C n)]
  [∀ n, Numbers (C n)] [∀ n, Statement.Rules (C n)] {ξ : ℕ → ℝ} (Λ : LimitCategory C ξ)

theorem rank_sum (U V : ConstSeq C) : rank (Λ.strict.obj (U ⊞ V)) = rank (Λ.strict.obj U) + rank (Λ.strict.obj V) :=
  Rules.rank_add ((ShortComplex.Splitting.ofHasBinaryBiproduct U V).map Λ.strict).shortExact

instance : Sorted Λ.strict where
  const := Λ.constant
  pull m g := ⟨_, Λ.isStrict_back m ⟨_, g, rfl⟩, fun _ => mem_back⟩
  enough U := by
    obtain ⟨k, l⟩ := exists_nat_gt (rank (Λ.strict.obj (U ⊞ 𝟙_ _)))
    have p := (Rules.rank_nonneg _).trans_lt l
    obtain ⟨R, r, -⟩ := Λ.exists_strict (inv_nonneg.2 p.le)
    obtain ⟨P, e, -⟩ := Λ.exists_strict (sub_nonneg.2 l.le)
    have b := ev_map_sum (κ := Fin k) Λ.strict R
    have key {X} (j : X ⟶ (U ⊞ 𝟙_ _) ⊞ P) (q) (h : j ≫ q = 𝟙 _) {Y} (i : Y ≅ X ⊗ ⨁ fun _ : Fin k => R) :
        Nonempty (Realisation Λ.strict Y (((U ⊞ 𝟙_ _) ⊞ P) ⊗ R)) := by
      have c := (Λ.constant ((U ⊞ 𝟙_ _) ⊞ P)).1
      refine ⟨Fin k, fun a => i.hom ≫ j ▷ _ ≫ _ ◁ biproduct.π _ a, ⟨Λ.constant _, ?_⟩, ?_⟩
      · rw [← adds_iso rank (Functor.LaxMonoidal.μ Λ.strict _ _), Rules.rank_tensor _ c, rank_sum, e, r, add_sub_cancel, mul_inv_cancel₀ p.ne']
      have := Rules.left_exact c
      have : IsSplitMono (j ▷ ⨁ fun _ : Fin k => R) := ⟨q ▷ _, by rw [← comp_whiskerRight, h, id_whiskerRight]⟩
      simpa only [Functor.map_comp, ← whisker_map, whisker, Category.assoc, curriedTensor_obj_map] using ev_comp_inj (Λ.strict.map i.hom) <|
        ev_comp_inj (Λ.strict.map (j ▷ _)) <| ev_comp_inj (Functor.OplaxMonoidal.δ Λ.strict _ _) <|
          inj_comp (ev_map_inj (tensorLeft (Λ.strict.obj ((U ⊞ 𝟙_ _) ⊞ P))) b.1) (Functor.LaxMonoidal.μ Λ.strict _ _)
    refine ⟨_, _, ⟨Λ.constant _, ?_⟩, key (biprod.inr ≫ biprod.inl) (biprod.fst ≫ biprod.snd) (by simp) (λ_ _).symm,
      key (biprod.inl ≫ biprod.inl) (biprod.fst ≫ biprod.fst) (by simp) (.refl _)⟩
    rw [← size_im rank b.1, (top_le_iff (a := im _)).1 fun x _ => mem_im.2 (b.2 x), size_top, r]; simp [p.ne']

end GaussianFoundations.Cat.Sorts
end

-- Motives/Readings/Splitting/Endomorphisms.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Split
open Filter Topology Lin.Sub Lin.Map

abbrev End (L : Lin) := L.Map Unit Unit

variable {L L' : Lin} {ι κ μ ν : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν]

abbrev Size [Ranked L] [Degrees L] (a : End L) (D : L.Div) : Prop := a.Mor (fun _ => 0) fun _ => D

theorem size_iff [Ranked L] [Degrees L] {a : End L} {D} : Size a D ↔ Bdl a.graph ∧ 0 ≤ deg (Sum.elim (fun _ => 0) fun _ => D) a.graph := by
  rw [Size, mor_iff, deg_top]; simp

theorem size_zero [Ranked L] [Degrees L] {a : End L} : Size a 0 ↔ Neutral.HasMap a := mor_zero_iff

section
variable [World L] [World L'] {a b : End L} {H : Type} [Group H] {D : L.Div}

theorem commute_of_indep (h : Indep a.graph b.graph) : Commute a b := Lin.Map.ext fun x => by
  obtain ⟨y, k, e⟩ := mem_map.1 ((map_tens h .fst).le (show (fun p => Sum.elim x (b x) p.2) ∈ _ from mem_tens.2 ⟨by simp, fun _ => mem_graph.2 rfl⟩))
  have e i : (fun u => y (.inl u, i)) = fun _ => Sum.elim x (b x) i := funext fun u => by simpa using congrFun e (u, i)
  have f i := mem_graph.1 ((mem_tens.1 k).1 i)
  simp only [e] at f
  exact (f (.inr ())).trans ((mem_graph.1 ((mem_tens.1 k).2 (.inr ()))).symm.trans (congrArg b (f (.inl ())).symm))

theorem on_move (e : Site ↪ Site) (X : L.Sub ι) : On (Set.range e) (TestsBoundedBy.move e X) := by
  obtain ⟨S, c, o⟩ := exists_on X
  obtain ⟨g, h⟩ := Site.exists_extend c e.injective.injOn
  exact TestsBoundedBy.move_eq o h ▸ On.mono (On.image o g) (Set.image_subset_iff.2 fun s m => ⟨s, (h s m).symm⟩)

theorem size_move (e) (h : Size a D) : Size ((TestsBoundedBy.move e).onEnd Unit a) D := by
  obtain ⟨g, k⟩ := TestsBoundedBy.exists_move_eq e a.graph
  rw [size_iff] at *; rwa [Hom.onEnd_apply, ← Hom.map_graph, k, subbundle_perm_iff, deg_perm _ _ h.1]

theorem size_ext (φ : Ext L L') (h : Size a D) : Size (φ.onEnd Unit a) (φ.div D) := by
  rw [size_iff] at *; rw [Hom.onEnd_apply, ← Hom.map_graph]
  refine ⟨φ.bdl_iff.2 h.1, h.2.trans_eq ((φ.deg_eq _ h.1).symm.trans ?_)⟩
  congr 1; funext i; cases i <;> simp

def toAut (g : H →* End L) (h : ∀ γ, Neutral.HasMap (g γ)) : H →* Aut L := g.toHomUnits.codRestrict _ fun γ => ⟨h γ, h γ⁻¹⟩

@[simp] theorem toAut_val (g : H →* End L) (h γ) : (toAut g h γ).1.1 = g γ := rfl

def ofAut : Aut L →* End L := (Units.coeHom _).comp (Aut L).subtype

@[simp] theorem ofAut_apply (τ : Aut L) : ofAut τ = τ.1.1 := rfl

theorem smul_le {τ : Aut L} {X Y : L.Sub Unit} : τ • X ≤ Y ↔ ∀ x ∈ X, τ.1.1 x ∈ Y := by
  rw [Aut.smul_def, image_le_iff, SetLike.le_def]; simp

theorem smul_eq {τ : Aut L} {X Y : L.Sub Unit} (h : τ • X ≤ Y) (k : τ⁻¹ • Y ≤ X) : τ • X = Y :=
  h.antisymm (by simpa using (Aut.smul_le_smul τ).2 k)

end

variable {J : Type} {𝒰 : Ultrafilter J} {L : J → Lin} {c : J → ℝ} [∀ n, Ranked (L n)] [∀ n, Degrees (L n)] [Ranked L'] [Degrees L']
  {Λ : Limit 𝒰 L c L'} {f f' : ∀ n, (L n).Map ι κ} {g g' : L'.Map ι κ}

variable (Λ) in
def ToMap (f : ∀ n, (L n).Map ι κ) (g : L'.Map ι κ) : Prop := Λ.To (fun n => (f n).graph) g.graph

theorem exists_toMap {G} (h : Λ.To (fun n => (f n).graph) G) : ∃ g, ToMap Λ f g :=
  ⟨ofGraph G ((h.map _).unique (by simpa using Λ.to_top)) ((h.comap _).unique (by simpa using Λ.to_bot)), by rwa [ToMap, graph_ofGraph]⟩

theorem neutral_of_to {X : ∀ n, (L n).Sub ι} {Y} (h : Λ.To X Y) (k : ∀ n, Neutral (X n)) : Neutral Y :=
  neutral_iff_le.2 (h.ht_le (.of_forall fun n => ⟨(k n).1, by simp [(k n).2]⟩))

namespace ToMap

theorem ofMat (m : Mat ι κ) : ToMap Λ (fun _ => ofMat m) (ofMat m) := by
  simp only [ToMap, graph_ofMat]; exact Λ.to_bot.comap _

theorem comp {f' : ∀ n, (L n).Map μ ι} {g'} (h : ToMap Λ f g) (k : ToMap Λ f' g') : ToMap Λ (fun n => (f n).comp (f' n)) (g.comp g') := by
  simp only [ToMap, graph_comp, relComp] at *
  repeat' first | assumption | apply Limit.To.comap | apply Limit.To.map | apply Limit.To.inf

theorem prod {f' : ∀ n, (L n).Map μ ν} {g'} (h : ToMap Λ f g) (k : ToMap Λ f' g') : ToMap Λ (fun n => (f n).prod (f' n)) (g.prod g') := by
  simp only [ToMap, graph_prod] at *; exact (h.comap _).inf (k.comap _)

theorem one : ToMap Λ (fun _ => 1) (1 : L'.Map ι ι) := by simpa using ofMat (Λ := Λ) (1 : Mat ι ι)

theorem sub (h : ToMap Λ f g) (k : ToMap Λ f' g') : ToMap Λ (fun n => f n - f' n) (g - g') := by
  have e {L : Lin} (f g : L.Map ι κ) : f - g = (Lin.Map.ofMat (.fst - .snd)).comp (f.pair g) := Lin.Map.ext (by simp)
  simp only [e]; exact (ofMat _).comp ((h.prod k).comp (ofMat _))

theorem image {X Y} (h : ToMap Λ f g) (k : Λ.To X Y) : Λ.To (fun n => (f n).image (X n)) (g.image Y) := ((k.comap _).inf h).map _

theorem eq (h : ToMap Λ f g) (k : ToMap Λ f' g') (e : ∀ᶠ n in 𝒰, f n = f' n) : g = g' :=
  graph_injective ((Limit.To.congr h (e.mono fun _ => congrArg graph)).unique k)

end ToMap
end GaussianFoundations.Motives.Split
end
end

