import Conjectures.Bsd.PortErStripZeroFree.L014
import Conjectures.Bsd.PortErStripZeroFree.L015
import Conjectures.Bsd.PortErStripZeroFree.L021

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Motives/Reductions/Automorphisms.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Aut
open Lin.Sub Lin.Map Sheaf Places Local
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site} (σ τ : Aut L)

theorem neutral : Neutral.HasMap τ.1.1 := τ.2.1

def emb : Emb L L := ⟨diagHom τ.1, fun {ι} _ X =>
  have h (u : (L.Map Unit Unit)ˣ) (X : L.Sub ι) : rk (diagHom u X) ≤ rk X := by rw [diagHom_eq]; apply rk_image_le
  (h _ X).antisymm (by simpa [← diagHom_mul] using h τ.1⁻¹ (diagHom τ.1 X))⟩

section
variable (X : L.Sub ι)

theorem emb_eq : emb τ X = (diagMap ι τ.1.1).image X := diagHom_eq ..
@[simp] theorem emb_unit (X : L.Sub Unit) : emb τ X = τ • X := by rw [emb_eq, diagMap_unit, smul_def]
@[simp] theorem emb_one : emb 1 X = X := diagHom_one X
theorem emb_mul : emb (σ * τ) X = emb σ (emb τ X) := diagHom_mul ..
@[simp] theorem emb_inv_emb : emb τ⁻¹ (emb τ X) = X := by simp [← emb_mul]
@[simp] theorem emb_emb_inv : emb τ (emb τ⁻¹ X) = X := by simp [← emb_mul]

variable {τ X} in
theorem mem_emb {P : Class L} (h : P (graph τ)) (x : P X) : P (emb τ X) := by rw [emb_eq]; exact (hasMap_diagMap h).image x

variable {X}
@[simp] theorem bundle_embedding_iff : Bdl (emb τ X) ↔ Bdl X := ⟨fun h => by simpa using mem_emb (neutral τ⁻¹).1 h, mem_emb (neutral τ).1⟩
@[simp] theorem neutral_emb : Neutral (emb τ X) ↔ Neutral X := ⟨fun h => by simpa using mem_emb (neutral τ⁻¹) h, mem_emb (neutral τ)⟩

theorem mor (D : ι → L.Div) : (diagMap ι τ.1.1).Mor D D :=
  have m : (τ.1.1.right ι).Mor (fun p => D p.1) fun p => D p.1 := .pi fun i => by simpa using (mor_zero_iff.2 (neutral τ)).add_const (D i)
  .comp (.ofMat (.pull fun _ => le_rfl)) (m.comp (.ofMat (.pull fun _ => le_rfl)))

theorem deg_emb (D) (h : Bdl X) : deg D (emb τ X) = deg D X := by
  rw [emb_eq]; exact (mor τ D).deg_image (mor τ⁻¹ D) h fun x _ => diagMap_inv_apply τ.1 x

theorem ht_emb (h : Bdl X) : ht (emb τ X) = ht X := by simpa [deg, vol_zero] using deg_emb τ (fun _ => 0) h

@[simp] theorem vol_emb (D) : ∀ X : L.Sub ι, vol D (emb τ X) = vol D X :=
  eq_of_eq_on_bundle₂ (fun X h => by simpa [deg, ht_emb τ h] using deg_emb τ D h) ((continuous_vol D).comp (emb τ).continuous) (continuous_vol D)

theorem slopesLe_emb {D a} {Y : L.Sub ι} (b : Bdl X) (h : SlopesLe D X Y a) : SlopesLe D (emb τ X) (emb τ Y) a := fun B k l l' => by
  simpa [deg_emb, b, k] using h (emb τ⁻¹ B) (by simpa) (by simpa using (emb τ⁻¹).mono l) (by simpa using (emb τ⁻¹).mono l')

end

section
variable {X Y : L.Sub Unit}

@[simp] theorem bundle_smul_iff₂ : Bdl (τ • X) ↔ Bdl X := by rw [← emb_unit, bundle_embedding_iff]
@[simp] theorem neutral_smul : Neutral (τ • X) ↔ Neutral X := by rw [← emb_unit, neutral_emb]
theorem ht_smul (h : Bdl X) : ht (τ • X) = ht X := by rw [← emb_unit, ht_emb τ h]
@[simp] theorem excess_smul₄ : exc (τ • X) (τ • Y) = exc X Y := by simp only [← emb_unit, Emb.excess_hom_eq]

instance : IsIsometricSMul (Aut L) (L.Sub Unit) := ⟨fun τ => by simpa using (emb τ).isometry (ι := Unit)⟩

end

def on (S : Set Site) : Subgroup (Aut L) where
  carrier := {τ | On S (graph τ)}
  one_mem' := Class.HasMap.one (P := On (L := L) S) (ι := Unit)
  mul_mem' {σ τ} h k := Class.HasMap.comp (P := On S) (g := σ.1.1) (f := τ.1.1) h k
  inv_mem' {τ} h := by
    have e : graph τ⁻¹ = (graph τ).comap (.pull Sum.swap) := by
      apply GaussianFoundations.Lin.Sub.ext; intro x; simp only [mem_graph, mem_comap, Mat.pull_app, Sum.swap_inl, Sum.swap_inr]
      constructor <;> intro h <;> rw [← h, ← Lin.Map.mul_apply] <;> simp
    change On S (graph τ⁻¹); rw [e]; exact (On S).comap h

variable {σ τ}

@[simp] theorem mem_on : τ ∈ on S ↔ On S (graph τ) := .rfl

theorem on_smul {X : L.Sub Unit} (h : On S (graph τ)) (x : On S X) : On S (τ • X) := Class.HasMap.image h x

theorem emb_eq_self {X : L.Sub ι} (h : Indep (graph τ) X) : emb τ X = X :=
  eq_of_le_of_rk_le (emb_eq τ X ▸ image_diagMap_le _ _ (GaussianFoundations.map_tens h _).le) (by simp)

theorem smul_eq_self {X : L.Sub Unit} (h : On S (graph τ)) (x : On Sᶜ X) : τ • X = X := by rw [← emb_unit, emb_eq_self ⟨S, h, x⟩]

theorem commute (h : On S (graph σ)) (k : On Sᶜ (graph τ)) : Commute σ τ := by
  refine Subtype.ext (Units.ext (Lin.Map.ext fun x => ?_))
  have m : diagMap _ σ.1.1 (Sum.elim x (τ.1.1 x)) ∈ emb σ (graph τ) := by
    rw [emb_eq]; exact mem_image.2 ⟨_, mem_graph.2 rfl, rfl⟩
  rw [emb_eq_self ⟨S, h, k⟩, mem_graph, diagMap_apply] at m
  exact m.symm

variable (σ τ)

def copy (g : Equiv.Perm Site) : Aut L →* Aut L :=
  have n (τ : Aut L) : Neutral.HasMap ((perm g).toHom.onMap τ.1.1) := by
    rw [Class.HasMap, ← Hom.map_graph]; exact (neutral_perm g).2 (neutral τ)
  ((Units.map ((perm g).toHom.onEnd Unit).toMonoidHom).comp (Aut L).subtype).codRestrict _ fun τ => ⟨n τ, n τ⁻¹⟩

theorem graph_copy (g) : graph (copy g τ) = perm g (graph τ) := (Hom.map_graph _).symm
theorem perm_smul (g) (X : L.Sub Unit) : perm g (τ • X) = copy g τ • perm g X := Hom.map_image _
theorem perm_emb (g) (X : L.Sub ι) : perm g (emb τ X) = emb (copy g τ) (perm g X) := by
  rw [emb_eq, emb_eq, Hom.map_image, onMap_diagMap]; rfl

section
variable (y z : L.SubspaceFlag)

theorem isEmb : (toMap τ).IsEmb := ⟨⟨rk_smul τ⟩, smul_inf τ⟩

@[simp] theorem law_smul : (τ • y).law = y.law := (isEmb τ).law y
@[simp] theorem mean_smul : (τ • y).mean = y.mean := (isEmb τ).mean y
@[simp] protected theorem norm_smul : ‖τ • y‖ = ‖y‖ := (isEmb τ).norm y
@[simp] theorem lawSupportedIn_smul_iff {s} : (τ • y).LawSupportedIn s ↔ y.LawSupportedIn s := by simp [Flag.LawSupportedIn]
@[simp] theorem joint_smul : Flag.joint (τ • y) (τ • z) = Flag.joint y z := (isEmb τ).joint y z
@[simp] theorem pair_smul : Flag.pair (τ • y) (τ • z) = Flag.pair y z := (isEmb τ).pair y z
@[simp] theorem d2_smul : Flag.d2 (τ • y) (τ • z) = Flag.d2 y z := (isEmb τ).d2 y z
theorem smul_shift (c) : τ • y.shift c = (τ • y).shift c := Flag.map_shift ..
theorem smul_comp {φ} (h : Flag.Score φ) : τ • y.comp φ h = (τ • y).comp φ h := Flag.map_comp ..
theorem smul_ind (X : L.Sub Unit) : τ • Flag.ind X = Flag.ind (τ • X) := Flag.map_ind ..
@[simp] protected theorem smul_zero : τ • (0 : L.SubspaceFlag) = 0 := Flag.map_zero _
protected theorem smul_add : τ • (y + z) = τ • y + τ • z := (isEmb τ).map_add y z

instance : IsIsometricSMul (Aut L) L.SubspaceFlag := ⟨fun τ => .of_dist_eq (isEmb τ).dist⟩
instance : SMulCommClass (Aut L) ℝ L.SubspaceFlag := ⟨fun _ _ _ => Flag.map_smul ..⟩

@[simp] theorem height_smul : (τ • y).height = y.height :=
  have h (τ : Aut L) (y : L.SubspaceFlag) : (τ • y).height ≤ y.height := Flag.height_map_le y fun _ b => ⟨(bundle_smul_iff₂ τ).2 b, (ht_smul τ b).le⟩
  (h τ y).antisymm (by simpa using h τ⁻¹ (τ • y))

variable {τ y} in
theorem smul_flag_eq_self (h : On S (graph τ)) (k : y.In fun X => On Sᶜ X) : τ • y = y := Flag.ext fun t => smul_eq_self h (k t)

end

variable [Sheaves L] (F G : L.Sheaf ι)

private def toSheaf : PHom (Neutral : Class L) (Core.lin L) :=
  ⟨sheaf, fun h k => sheaf_inf h.1 k.1, fun f _ => sheaf_map f, fun f _ h => sheaf_comap f h.1⟩

def sheafMap : Aut L →* (Core.lin L).Map Unit Unit :=
  ⟨⟨fun τ => toSheaf.onMap τ.1.1, toSheaf.onMap_one⟩, fun σ τ => toSheaf.onMap_comp (neutral σ) (neutral τ)⟩

theorem graph_sheafMap : (diagMap ι (sheafMap τ)).graph = sheaf (diagMap ι τ.1.1).graph := by
  have n := neutral τ
  refine .trans (congrArg _ ?_) (toSheaf.graph_onMap (hasMap_diagMap n))
  simp [diagMap, sheafMap, n, n.right, n.right.comp]

def onSheaf : Hom (Core.lin L) (Core.lin L) := diagHom (sheafMap.toHomUnits τ)

theorem onSheaf_eq : onSheaf τ F = (diagMap ι (sheafMap τ)).image F := diagHom_eq ..
theorem onSheaf_eq_map : onSheaf τ F = (F.comap .fst ⊓ sheaf (diagMap ι τ.1.1).graph).map .snd := by rw [onSheaf_eq, ← graph_sheafMap]; rfl

@[simp] theorem onSheaf_one : onSheaf (1 : Aut L) F = F := by simp [onSheaf]
theorem onSheaf_mul : onSheaf (σ * τ) F = onSheaf σ (onSheaf τ F) := by simp [onSheaf, diagHom_mul]
@[simp] theorem onSheaf_inv_onSheaf : onSheaf τ⁻¹ (onSheaf τ F) = F := by simp [← onSheaf_mul]
@[simp] theorem onSheaf_onSheaf_inv : onSheaf τ (onSheaf τ⁻¹ F) = F := by simp [← onSheaf_mul]

@[simp] theorem onSheaf_le {F G : L.Sheaf ι} : onSheaf τ F ≤ onSheaf τ G ↔ F ≤ G :=
  ⟨fun h => by simpa using (onSheaf τ⁻¹).mono h, (onSheaf τ).mono⟩

@[simp] theorem sat_onSheaf : sat (onSheaf τ F) = emb τ (sat F) := by
  rw [onSheaf_eq_map, emb_eq, Hom.map_map, Hom.map_inf, Hom.map_comap, sat_sheaf (hasMap_diagMap (neutral τ)).1]; rfl

@[simp] theorem height_onSheaf : height (onSheaf τ F) = height F := by
  have h (τ : Aut L) (F : L.Sheaf ι) : height (onSheaf τ F) ≤ height F := by
    grw [onSheaf_eq_map, height_map_le, height_inf_le, height_comap_le, height_neutral (hasMap_diagMap (neutral τ)), add_zero]
  exact (h τ F).antisymm (by simpa using h τ⁻¹ (onSheaf τ F))

@[simp] theorem onSheaf_sheaf (X : L.Sub ι) : onSheaf τ (sheaf X) = sheaf (emb τ X) := by
  by_cases b : Bdl X
  · exact eq_of_le (le_sheaf (by simpa) (by simp [b])) (by simp [b]) (by simp [b, ht_emb])
  · simp [sheaf_of_not_isBundle, b]

variable {τ F} in
theorem onSheaf_eq_self (h : On S (graph τ)) (k : Lies Sᶜ F) : onSheaf τ F = F := by
  have H {τ : Aut L} (h : τ ∈ on S) : onSheaf τ F ≤ F := by
    have a : Sheaf.Apart (sheaf (graph τ)) F := ⟨S, lies_sheaf h, k⟩
    have e : (sheafMap τ).graph = sheaf (graph τ) := by simpa using graph_sheafMap τ (ι := Unit)
    rw [onSheaf_eq]; apply image_diagMap_le
    rw [graph_total, e, ← sheaf_product a, ← map_product _ a, ← e, graph_total, top_product]; exact inf_le_right
  exact (H h).antisymm (by simpa using (onSheaf τ).mono (H (inv_mem (mem_on.2 h))))

@[simp] theorem onSheaf_ideal (V : L.Div) : onSheaf τ (ideal V) = ideal V := onSheaf_eq_self (on_univ _) (by simp)
@[simp] theorem onSheaf_ideals (V : ι → L.Div) : onSheaf τ (ideals V) = ideals V := onSheaf_eq_self (on_univ _) (by simp)
@[simp] theorem len_onSheaf : len (onSheaf τ F) (onSheaf τ G) = len F G := by simp only [len, ← Hom.map_sup, height_onSheaf]

theorem onSheaf_ideal_smul (V : L.Div) : onSheaf τ (ideal V • F) = ideal V • onSheaf τ F := by
  obtain ⟨p, rfl⟩ := exists_pres F
  have e : onSheaf τ (ideal V • ideals p.V) = _ := onSheaf_eq_self (on_univ _) (Lies.smul (by simp) (by simp))
  simp [Pres.val, smul_map, inf_comm (sheaf _), smul_inf_sheaf, e]

theorem onSheaf_surjective : Function.Surjective fun F : L.Sheaf ι => onSheaf τ F := fun F => ⟨onSheaf τ⁻¹ F, by simp⟩

@[simp] theorem above_onSheaf (a) : Above (onSheaf τ F) (onSheaf τ G) a ↔ Above F G a := by
  rw [Above, (onSheaf_surjective τ).forall]; simp [Above]

@[simp] theorem below_onSheaf (a) : Below (onSheaf τ F) (onSheaf τ G) a ↔ Below F G a := by
  rw [Below, (onSheaf_surjective τ).forall]; simp [Below]

@[simp] theorem H0_onSheaf (a) : H0 (onSheaf τ F) (onSheaf τ G) a = H0 F G a := by
  unfold H0; congr 1; ext x; rw [Set.mem_image, (onSheaf_surjective τ).exists]; simp

@[simp] theorem H1_onSheaf (a) : H1 (onSheaf τ F) (onSheaf τ G) a = H1 F G a := by simp [H1]

theorem step_onSheaf (a) : Step (onSheaf τ F) (onSheaf τ G) a = onSheaf τ (Step F G a) := by
  have e H : IsGreatest {H | onSheaf τ F ≤ H ∧ H ≤ onSheaf τ G ∧ Above (onSheaf τ F) H a} (onSheaf τ H) ↔
      IsGreatest {H | F ≤ H ∧ H ≤ G ∧ Above F H a} H := by
    rw [IsGreatest, mem_upperBounds, (onSheaf_surjective τ).forall]; simp [IsGreatest, mem_upperBounds]
  unfold Step; split_ifs with h k k
  · exact h.choose_spec.unique ((e _).2 k.choose_spec)
  · exact absurd (((onSheaf_surjective τ).exists.1 h).imp fun H => (e H).1) k
  · exact absurd ⟨_, (e _).2 k.choose_spec⟩ h
  · rfl

variable [Places L] (v : L.Place) (a : ℝ)
open Integers (locDist sumRk)

@[simp] theorem tail_onSheaf : tail (onSheaf τ F) = tail F := by
  ext v a
  have n := hasMap_diagMap (ι := ι) (neutral τ)
  have H (f : Mat (ι ⊕ ι) ι) (k : sheaf (diagMap ι τ.1.1).graph ⊓ ker f ≤ ⊥) :=
    tail_map_of_neutral (F := F.comap .fst ⊓ sheaf _) f n inf_le_right (k.trans bot_le) v a
  have e : (F.comap .fst ⊓ sheaf (diagMap ι τ.1.1).graph).map .fst = F := by simp [← graph_sheafMap, inf_comm (F.comap _), map_inf_comap]
  have k {x : ι ⊕ ι → _} (m : x ∈ sheaf (diagMap ι τ.1.1).graph) : (fun i => x (.inl i)) = 0 ↔ (fun i => x (.inr i)) = 0 := by
    rw [← graph_sheafMap, mem_graph] at m
    rw [← m, map_eq_zero_iff (diagMap ι (sheafMap τ)) (Function.LeftInverse.injective (diagMap_inv_apply (sheafMap.toHomUnits τ)))]
  have z {x : ι ⊕ ι → (Core.lin L).M} (l : (fun i => x (.inl i)) = 0) (r : (fun i => x (.inr i)) = 0) : x ∈ (⊥ : L.Sheaf _) :=
    mem_bot.2 (funext (Sum.rec (congrFun l) (congrFun r)))
  have h₁ := H .fst fun x m => have l := by simpa using (mem_inf.1 m).2
    z l ((k m.1).1 l)
  have h₂ := H .snd fun x m => have r := by simpa using (mem_inf.1 m).2
    z ((k m.1).2 r) r
  rw [e] at h₁; rw [← onSheaf_eq_map, ← h₁] at h₂
  simpa [sheafCorank] using h₂

@[simp] theorem law_onSheaf : law (onSheaf τ F) v = law F v := law_eq_of_tail rfl (by simp)
@[simp] theorem lenTo_onSheaf : lenTo (onSheaf τ F) = lenTo F := by ext; simp [lenTo]
@[simp] theorem locLen_onSheaf : locLen (onSheaf τ F) = locLen F := by ext; simp [locLen, sheafCorank]

@[simp] theorem tailOf_emb (f : Mat ι κ) : ∀ X : L.Sub ι, tailOf f (emb τ X) v a = tailOf f X v a :=
  eq_of_eq_on_bundle₂ (fun X b => by rw [tailOf_eq f b, tailOf_eq f ((bundle_embedding_iff τ).2 b), ← onSheaf_sheaf, ← Hom.map_map, tail_onSheaf])
    ((continuous_tailOf f v a).comp (emb τ).continuous) (continuous_tailOf f v a)

@[simp] theorem locDist_emb (X Y : L.Sub ι) : locDist v a (emb τ X) (emb τ Y) = locDist v a X Y := by
  simp only [locDist, ← Lax.map_prod, tailOf_emb, Emb.rk_eq]

@[simp] theorem locDist_smul (X Y : L.Sub Unit) : locDist v a (τ • X) (τ • Y) = locDist v a X Y := by simp only [← emb_unit, locDist_emb]
@[simp] theorem reductionLE_smul_iff {X Y : L.Sub Unit} : ReductionLE v a (τ • X) (τ • Y) ↔ ReductionLE v a X Y := by simp [ReductionLE]
@[simp] theorem flagDist_smul (y z : L.SubspaceFlag) : flagDist v a (τ • y) (τ • z) = flagDist v a y z := by simp [flagDist]

end GaussianFoundations.Motives.Aut
end
end

-- Motives/Readings/Basic.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Set Function MeasureTheory ProbabilityTheory GaussianFoundations.Flag
variable {L : Lin} [World L] {ℓ n n' : ℕ} {I α β : Type} {S T : Finset I} {k : (I → Fin ℓ) → α} {k' : (I → Fin ℓ) → β} {γ δ : Gate I (Fin ℓ)}

theorem ones_apply [DecidableEq I] (T : Finset I) (i) : ones T i = if i ∈ T then 1 else 0 := by simp [ones]
@[simp] theorem ones_of_mem {i} (m : i ∈ T) : ones T i = 1 := by classical simp [ones_apply, m]
@[simp] theorem ones_of_notMem {i} (m : i ∉ T) : ones T i = 0 := by classical simp [ones_apply, m]
@[simp] theorem ones_empty : ones (∅ : Finset I) = 0 := by ext; simp
@[simp] theorem support_ones (T : Finset I) : (ones T).support = T := by classical ext; simp [ones_apply]

theorem ones_union [DecidableEq I] (d : Disjoint S T) : ones (S ∪ T) = ones S + ones T := by
  ext i; simp only [Finsupp.add_apply, ones_apply]; grind [Finset.disjoint_left]

@[simp] theorem sum_ones (T : Finset I) (f : I → ℝ → ℝ) : (ones T).sum f = ∑ i ∈ T, f i 1 := by simp +contextual [Finsupp.sum]

theorem ones_level (T : Finset I) (τ : ℝ) : {i | τ ≤ ones T i} = if τ ≤ 0 then univ else if τ ≤ 1 then ↑T else ∅ := by
  classical
  simp only [ones_apply]; grind

namespace Charts
variable (R : Charts L ℓ I) (c c' : I →₀ ℝ)

theorem additive : Additive R.q := additive_of_pair fun _ _ _ => by simp [R.pair_q, mul_add]
theorem q_add : R.q (c + c') = R.q c + R.q c' := R.additive c c'
@[simp] theorem q_zero : R.q 0 = 0 := R.additive.zero
theorem q_add_neg : R.q c + R.q (-c) = 0 := R.additive.add_neg c
@[simp] theorem mean_q : (R.q c).mean = 0 := by simp [mean, R.law_q]
theorem norm_q_sq : ‖R.q c‖ ^ 2 = c.sum fun _ a => a ^ 2 := by rw [← pair_self, R.pair_q]; simp [Finsupp.sum, sq]
theorem d2_q : d2 (R.q c) (R.q c') = ‖R.q (c - c')‖ := by rw [← d2_add_self (R.q c'), ← q_add, add_sub_cancel]

theorem q_smul {t : ℝ} (p : 0 ≤ t) : R.q (t • c) = t • R.q c := by
  have e c' : pair (R.q c') (R.q (t • c)) = t * pair (R.q c') (R.q c) := by simp [R.pair_q, Finsupp.mul_sum, mul_left_comm]
  refine eq_of_le_pair ?_
  rw [← pair_self, ← pair_self, pair_smul_right _ _ p, pair_smul_right _ _ p, pair_smul_left _ _ p, e, Flag.pair_comm, e]; linarith

theorem pair_ones (T : Finset I) : pair (R.q (ones T)) (R.q c) = ∑ i ∈ T, c i := by simp [R.pair_q]
theorem law_ones (T : Finset I) : (R.q (ones T)).law = gaussianReal 0 T.card := by simp [R.law_q]
theorem norm_ones (T : Finset I) : ‖R.q (ones T)‖ = √T.card := by rw [← Real.sqrt_sq (Flag.norm_nonneg _), norm_q_sq]; simp

variable {c c'}

theorem gate_inv_smul_q_eq_of_eqOn_iff (e : ∀ τ x y, EqOn (γ.1 x) (γ.1 y) {i | τ ≤ c i} ↔ EqOn (δ.1 x) (δ.1 y) {i | τ ≤ c' i}) :
    R.gate γ⁻¹ • R.q c = R.gate δ⁻¹ • R.q c' := by
  rw [← R.gate_q (γ := δ * γ⁻¹) (c := c) (c' := c') fun τ x y => by simpa using e τ (γ⁻¹.1 x) (γ⁻¹.1 y), smul_smul]; simp

theorem gate_smul_q_of_const_on {T : Set I} (g : GateOn T γ.1) (e : ∀ i ∈ T, ∀ j ∈ T, c i = c j) : R.gate γ • R.q c = R.q c := R.gate_q fun τ x y => by
  by_cases h : ∃ i ∈ T, τ ≤ c i
  · exact (g.mono (by grind)).eqOn.symm
  · exact forall₂_congr fun i m => by rw [g.writes x i fun t => h ⟨i, t, m⟩, g.writes y i fun t => h ⟨i, t, m⟩]

theorem flag_eq (e : ∀ x y, k x = k y ↔ EqOn (γ.1 x) (γ.1 y) T) : R.flag k = R.gate γ⁻¹ • R.q (ones T) := by
  obtain ⟨δ, S, e', h⟩ := Classical.epsilon_spec (p := fun z => ∃ (γ : Gate I (Fin ℓ)) (T : Finset I),
    (∀ x y, k x = k y ↔ EqOn (γ.1 x) (γ.1 y) T) ∧ z = R.gate γ⁻¹ • R.q (ones T)) ⟨_, γ, T, e, rfl⟩
  refine h.trans (R.gate_inv_smul_q_eq_of_eqOn_iff fun τ x y => ?_)
  simp only [ones_level]; split_ifs <;> simp [← e, ← e']

theorem flag_of_digits (e : ∀ x y, k x = k y ↔ EqOn x y T) : R.flag k = R.q (ones T) := by simpa using R.flag_eq (γ := 1) e
@[simp] theorem flag_digits (T : Finset I) : R.flag T.restrict = R.q (ones T) := R.flag_of_digits fun _ _ => restrict_eq_iff_eqOn
theorem flag_congr (e : ∀ x y, k x = k y ↔ k' x = k' y) : R.flag k = R.flag k' := by simp only [flag, e]

theorem gate_smul_q_ones (e : ∀ x y, EqOn x y S ↔ EqOn (γ.1 x) (γ.1 y) T) : R.gate γ • R.q (ones S) = R.q (ones T) := by
  rw [← flag_digits, R.flag_eq fun x y => restrict_eq_iff_eqOn.trans (e x y)]; simp

variable [l : Fact (1 < ℓ)]

instance : Nontrivial (Fin ℓ) := Fin.nontrivial_iff_two_le.2 l.out

theorem exists_flag (h : Reads k n) : ∃ (γ : Gate I (Fin ℓ)) (T : Finset I), T.card = n ∧ R.flag k = R.gate γ • R.q (ones T) :=
  let ⟨_, T, _, _, c, e⟩ := h.exists_chart h.finitary.choose_spec; ⟨_, T, c, R.flag_eq e⟩

theorem gate_smul_flag_of_reads (h : Reads k n) (γ : Gate I (Fin ℓ)) : R.gate γ • R.flag k = R.flag fun x => k (γ⁻¹.1 x) := by
  obtain ⟨δ, T, -, -, -, e⟩ := h.exists_chart h.finitary.choose_spec
  rw [R.flag_eq e, R.flag_eq (k := fun x => k (γ⁻¹.1 x)) (γ := δ * γ⁻¹) fun _ _ => e .., smul_smul]; simp

theorem flag_comp_eq_gate_inv_smul (h : Reads k n) (γ : Gate I (Fin ℓ)) : (R.flag fun x => k (γ.1 x)) = R.gate γ⁻¹ • R.flag k := by rw [R.gate_smul_flag_of_reads h, inv_inv]

theorem law_flag (h : Reads k n) : (R.flag k).law = gaussianReal 0 n := by obtain ⟨_, _, c, e⟩ := R.exists_flag h; simp [e, law_ones, c]
theorem mean_flag (h : Reads k n) : (R.flag k).mean = 0 := by simp [mean, R.law_flag h]
theorem norm_flag (h : Reads k n) : ‖R.flag k‖ = √n := by obtain ⟨_, _, c, e⟩ := R.exists_flag h; simp [e, norm_ones, c]

theorem neutral_flag (h : Reads k n) : (R.flag k).In (Neutral ·) := by
  obtain ⟨_, _, c, e⟩ := R.exists_flag h; exact fun t => by simpa [e] using R.neutral_q _ t

theorem flag_indep (h : Reads k n) (h' : Reads k' n') (H : Reads (fun x => (k x, k' x)) (n + n')) :
    (R.flag fun x => (k x, k' x)) = R.flag k + R.flag k' ∧ pair (R.flag k) (R.flag k') = 0 := by
  classical
  obtain ⟨-, U, c, -⟩ := R.exists_flag H
  obtain ⟨S, s, rfl⟩ := U.exists_subset_card_eq (n := n) (by omega)
  obtain rfl : (U \ S).card = n' := by grind
  obtain ⟨γ, e⟩ := h.exists_chart₂ h' H Finset.disjoint_sdiff
  rw [R.flag_eq fun x y => (e x y).1, R.flag_eq fun x y => (e x y).2, R.flag_eq (γ := γ) (T := S ∪ U \ S)
    (by simp only [Prod.mk.injEq, e, Finset.coe_union, eqOn_union, implies_true]), ones_union Finset.disjoint_sdiff, q_add, Aut.pair_smul, pair_ones]
  exact ⟨Aut.smul_add .., Finset.sum_eq_zero (by simp +contextual)⟩

theorem pair_flag_of_factors (h : Reads k n) (h' : Reads k' n') (f : k.FactorsThrough k') : pair (R.flag k) (R.flag k') = n := by
  obtain ⟨γ, S, T, s, rfl, -, e⟩ := h.exists_nested h' f
  rw [R.flag_eq fun x y => (e x y).1, R.flag_eq fun x y => (e x y).2, Aut.pair_smul, pair_ones, Finset.sum_congr rfl fun _ m => ones_of_mem (s m)]; simp

theorem d2_flag_of_factors (h : Reads k n) (h' : Reads k' n') (f : k.FactorsThrough k') : d2 (R.flag k) (R.flag k') ^ 2 = n' - n := by
  simp [d2_sq, R.pair_flag_of_factors h h' f, R.norm_flag h, R.norm_flag h']; ring

theorem pair_flag_q (h : Reads k n) (d : DependsOn k T) {t : ℝ} (e : ∀ i ∈ T, c i = t) : pair (R.flag k) (R.q c) = n * t := by
  obtain ⟨γ, U, g, u, rfl, E⟩ := h.exists_chart d
  rw [R.flag_eq E, ← R.gate_smul_q_of_const_on (γ := γ⁻¹) (c := c) g.inv (by simp +contextual [e]), Aut.pair_smul, pair_ones,
    Finset.sum_congr rfl fun i m => e i (u m)]; simp

end Charts
end GaussianFoundations.Motives
end
end

-- Motives/Readings/Fano.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Set Function MeasureTheory Real
variable {I A α β B : Type} [Fintype A] [Nontrivial A] [MeasurableSpace A] [MeasurableSingletonClass A] {k : (I → A) → α} {ε : ℝ}

theorem Finitary.unif_pos (h : Finitary k) (x) : 0 < unif.real {y | k y = k x} := by
  obtain ⟨T, d⟩ := h
  exact lt_of_lt_of_le (by rw [(Reads.digits T).fibre x]; positivity) (measureReal_mono (s₁ := {y : I → A | T.restrict y = T.restrict x})
    fun _ e => d (restrict_eq_iff_eqOn.1 e))

theorem condEntropy_le [Fintype B] {a : (I → A) → B} (h : Finitary a) (h' : Finitary k) {w : B → ℝ} (p : ∀ b, 0 < w b) :
    condEntropy a k ≤ (∑ b, w b - 1 - ∫ x, log (w (a x)) ∂unif) / log (Fintype.card A) := by
  let r (v : B × α) := unif.real {y | k y = v.2} / unif.real {y | (a y, k y) = v}
  have f := h.pair h'
  have i (F : B × α → ℝ) := (f.map F).integrable
  have : ∫ x, w (a x) * r (a x, k x) ∂unif ≤ ∑ b, w b := by
    rw [f.integral_eq (s := .univ ×ˢ h'.finite_range.toFinset) (by simp) fun v => w v.1 * r v, Finset.sum_product]
    refine Finset.sum_le_sum fun b _ => .trans (Finset.sum_le_sum (g := fun c => w b * unif.real {y | k y = c}) fun c _ => ?_) ?_
    · rw [mul_left_comm, mul_div_left_comm]; exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by simp) (div_self_le_one _)) (p b).le
    · rw [← Finset.mul_sum, h'.sum_unif (by simp), mul_one]
  simp only [condEntropy, logb, integral_div]; gcongr
  refine (integral_mono (g := fun x => w (a x) * r (a x, k x) - 1 - log (w (a x))) (by simpa [r] using i (log ∘ r))
    (i fun v => w v.1 * r v - 1 - log (w v.1)) fun x => ?_).trans ?_
  · have q : 0 < r (a x, k x) := div_pos (h'.unif_pos x) (f.unif_pos x)
    have := log_le_sub_one_of_pos (mul_pos (p (a x)) q)
    rw [log_mul (p _).ne' q.ne'] at this; simp only [r, Prod.mk.injEq] at this ⊢; linarith
  · rw [integral_sub (i fun v => w v.1 * r v - 1) (i fun v => log (w v.1)), integral_sub (i fun v => w v.1 * r v) (by simp)]; simpa

theorem condEntropy_le_of_rare [Finite B] {a a' : (I → A) → B} {n : ℕ} (h : Finitary fun x => (k x, a x)) (h' : Finitary fun x => (k x, a' x))
    (c : Nat.card B ≤ Fintype.card A ^ n) (p : 0 < ε) (l : unif.real {x | a x ≠ a' x} ≤ ε) :
    √(condEntropy (fun x => (k x, a x)) fun x => (k x, a' x)) ≤ √(n + 6) * ε ^ (3⁻¹ : ℝ) := by
  classical
  wlog o : ε ≤ 1 generalizing ε
  · exact (this one_pos measureReal_le_one le_rfl).trans (by gcongr; linarith)
  have := Fintype.ofFinite B
  obtain ⟨t, q, rfl⟩ : ∃ t > 0, t ^ 3 = ε := ⟨ε ^ ((3 : ℕ)⁻¹ : ℝ), by positivity, rpow_inv_natCast_pow p.le three_ne_zero⟩
  rw [pow_le_one_iff_of_nonneg q.le three_ne_zero] at o
  set N := (Fintype.card A : ℝ)
  have two : 2 / 3 ≤ log N := le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos (Nat.ofNat_le_cast.2 Fintype.one_lt_card))
  have G := condEntropy_le ((h.pair h').map fun v => if v.1.2 = v.2.2 then none else some v.1.2) h'
    (w := fun b => b.elim 1 fun _ => t ^ 3 / N ^ n) (by rintro (_ | _) <;> simp only [Option.elim] <;> positivity)
  rw [integral_congr_ae (g := {x | a x ≠ a' x}.indicator fun _ => log (t ^ 3 / N ^ n)) (.of_forall fun x => by
    by_cases e : a x = a' x <;> simp [e]), integral_indicator_const _ ((h.pair h').map fun v => v.1.2 ≠ v.2.2).measurableSet] at G
  rw [show (t ^ 3) ^ (3⁻¹ : ℝ) = t from pow_rpow_inv_natCast q.le three_ne_zero, sqrt_le_left (by positivity), mul_pow, sq_sqrt (by positivity)]
  refine le_trans (le_of_eq ?_) (G.trans ?_)
  · simp only [condEntropy]; congr! 7; grind
  have s : Fintype.card B * (t ^ 3 / N ^ n) ≤ t ^ 3 := by
    rw [mul_div_left_comm]; exact mul_le_of_le_one_right p.le (div_le_one_of_le₀ (by rw [← Nat.card_eq_fintype_card]; simp only [N]; exact_mod_cast c) (by positivity))
  have u : t * -log t ≤ 1 - t := by simpa [mul_sub, q.ne'] using mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.2 q)) q.le
  have v : 0 ≤ n * log N := by positivity
  have := mul_le_mul_of_nonneg_right l (by linarith [log_nonpos q.le o] : 0 ≤ n * log N - 3 * log t)
  rw [div_le_iff₀ (by linarith), log_div p.ne' (by positivity)]; simp [-one_div] at this ⊢
  nlinarith [mul_le_mul_of_nonneg_left u (sq_nonneg t), mul_le_mul_of_nonneg_left two (sq_nonneg t), mul_le_mul_of_nonneg_left o (mul_nonneg v (sq_nonneg t))]

variable {L : Lin} [World L] {ℓ m m' n : ℕ} [Fact (1 < ℓ)] (R : Readings L ℓ I) [Finite B] {k : (I → Fin ℓ) → α} {a a' : (I → Fin ℓ) → B}

theorem Readings.d2_pair_le_of_rare (h : Reads (fun x => (k x, a x)) m) (h' : Reads (fun x => (k x, a' x)) m') (c : Nat.card B ≤ ℓ ^ n)
    (l : unif.real {x | a x ≠ a' x} ≤ ε) : (R.flag fun x => (k x, a x)).d2 (R.flag fun x => (k x, a' x)) ≤ 2 * √(n + 6) * ε ^ (3⁻¹ : ℝ) := by
  have C : Continuous fun ε : ℝ => 2 * √(n + 6) * ε ^ (3⁻¹ : ℝ) := by fun_prop (disch := simp)
  refine ge_of_tendsto (C.continuousWithinAt (s := Ioi ε)) (eventually_mem_nhdsWithin.mono fun δ (e : ε < δ) => ?_)
  have p := (measureReal_nonneg.trans l).trans_lt e
  grw [R.d2_flag_le h h', condEntropy_le_of_rare (n := n) h.finitary h'.finitary (by simpa) p (l.trans e.le),
    condEntropy_le_of_rare (n := n) h'.finitary h.finitary (by simpa) p (by simpa only [ne_comm] using l.trans e.le)]
  linarith

theorem Readings.d2_le_of_rare (h : Reads a m) (h' : Reads a' m') (c : Nat.card B ≤ ℓ ^ n) (l : unif.real {x | a x ≠ a' x} ≤ ε) :
    (R.flag a).d2 (R.flag a') ≤ 2 * √(n + 6) * ε ^ (3⁻¹ : ℝ) := by
  convert R.d2_pair_le_of_rare (k := fun _ => ()) (h.congr (by simp)) (h'.congr (by simp)) c l using 2 <;> exact R.flag_congr (by simp)

end GaussianFoundations.Motives
end
end

-- Motives/Readings/RegisterFlags.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Set Function GaussianFoundations.Flag
variable {L : Lin} [World L] {ℓ n : ℕ} {I α : Type} {S T : Set I} {k : (I → Fin ℓ) → α} {γ δ : Gate I (Fin ℓ)} {y z : L.SubspaceFlag} {σ τ : Aut L}
  {U : Set Site}

theorem GateOn.commute (g : GateOn S γ.1) (h : GateOn T δ.1) (d : Disjoint S T) : γ * δ = δ * γ := by
  have key {S T} {γ δ : Gate I (Fin ℓ)} (g : GateOn S γ.1) (h : GateOn T δ.1) (d : Disjoint S T) (x) {i} (m : i ∈ S) : γ.1 (δ.1 x) i = δ.1 (γ.1 x) i :=
    (g.reads (fun j s => h.writes x j (disjoint_left.1 d s)) m).trans (h.writes _ i (disjoint_left.1 d m)).symm
  refine Subtype.ext (Equiv.ext fun x => funext fun i => show γ.1 (δ.1 x) i = δ.1 (γ.1 x) i from ?_)
  by_cases s : i ∈ S; · exact key g h d x s
  by_cases t : i ∈ T; · exact (key h g d.symm x t).symm
  simp only [g.writes _ i s, h.writes _ i t]

def Kept (σ τ : Aut L) (U : Set Site) (X : L.Sub Unit) : Prop := σ • X = X ∧ On U (τ • X)

theorem in_kept : y.In (Kept σ τ U) ↔ σ • y = y ∧ (τ • y).In (On U ·) :=
  ⟨fun h => ⟨Flag.ext fun t => (h t).1, fun t => (h t).2⟩, fun h t => ⟨(let hCongr1 := h.1; congr(($hCongr1) t)), h.2 t⟩⟩

namespace Charts
variable (R : Charts L ℓ I)

def Made (S : Set I) (X : L.Sub Unit) : Prop := ∀ σ τ U, (∀ y ∈ R.flags S, y.In (Kept σ τ U)) → Kept σ τ U X

theorem isLat_made (S) : IsLat (R.Made S) where
  bot _ _ _ _ := by simp [Kept]
  top _ _ _ _ := by simp [Kept]
  sup h k σ τ U b := ⟨by simp [(h σ τ U b).1, (k σ τ U b).1], by rw [Aut.smul_sup]; exact (On U).sup (h σ τ U b).2 (k σ τ U b).2⟩
  inf h k σ τ U b := ⟨by simp [(h σ τ U b).1, (k σ τ U b).1], by rw [Aut.smul_inf]; exact (On U).inf (h σ τ U b).2 (k σ τ U b).2⟩

theorem closed_made (S) : IsClosed {X | R.Made S X} := by
  simp only [Made, ofPred_forall]
  exact isClosed_iInter fun σ => isClosed_iInter fun τ => isClosed_iInter fun U => isClosed_iInter fun _ =>
    (isClosed_eq (continuous_const_smul σ) continuous_id).inter ((On.closed U Unit).preimage (continuous_const_smul τ))

abbrev DependsOnlyOnDigits (S : Set I) (y : L.SubspaceFlag) : Prop := y.In (R.Made S)

variable {R}

theorem of_iff : R.DependsOnlyOnDigits S y ↔ ∀ σ τ U, (∀ y ∈ R.flags S, y.In (Kept σ τ U)) → y.In (Kept σ τ U) :=
  ⟨fun h σ τ U b t => h t σ τ U b, fun h t σ τ U b => h σ τ U b t⟩

theorem of_flags (h : y ∈ R.flags S) : R.DependsOnlyOnDigits S y := of_iff.2 fun _ _ _ b => b y h

theorem Made.mono {X} (h : R.Made S X) (l : S ⊆ T) : R.Made T X :=
  fun σ τ U b => h σ τ U fun y ⟨γ, c, g, s, e⟩ => b y ⟨γ, c, g.mono l, s.trans l, e⟩

theorem Made.on {X} (h : R.Made S X) (b : ∀ y ∈ R.flags S, (τ • y).In (On U ·)) : On U (τ • X) :=
  (h 1 τ U fun y m => in_kept.2 ⟨one_smul _ y, b y m⟩).2

theorem DependsOnlyOnDigits.mono (h : R.DependsOnlyOnDigits S y) (l : S ⊆ T) : R.DependsOnlyOnDigits T y := fun t => (h t).mono l
theorem DependsOnlyOnDigits.add (h : R.DependsOnlyOnDigits S y) (h' : R.DependsOnlyOnDigits S z) : R.DependsOnlyOnDigits S (y + z) := In.add h h' (R.isLat_made S) (R.closed_made S)

theorem DependsOnlyOnDigits.fix (h : R.DependsOnlyOnDigits S y) (g : GateOn T γ.1) (d : Disjoint T S) : R.gate γ • y = y := by
  refine (in_kept.1 (of_iff.1 h _ 1 univ fun z m => in_kept.2 ⟨?_, fun t => On.mono ((exists_sites _).choose_spec.2 t) (subset_univ _)⟩)).1
  obtain ⟨δ, c, k, s, rfl⟩ := m
  have zero {i} (m : i ∈ T) : c i = 0 := Finsupp.support_subset_iff.1 s i (disjoint_left.1 d m)
  rw [smul_smul, ← map_mul, g.commute k d, map_mul, mul_smul, R.gate_smul_q_of_const_on g (by simp +contextual [zero])]

variable (R)

theorem of_q {c : I →₀ ℝ} (h : ∀ i ∉ S, c i = 0) : R.DependsOnlyOnDigits S (R.q c) := of_flags ⟨1, c, .one, Finsupp.support_subset_iff.2 h, by simp⟩
theorem of_ones (T : Finset I) : R.DependsOnlyOnDigits T (R.q (ones T)) := R.of_q fun _ => ones_of_notMem
theorem of_neg_ones (T : Finset I) : R.DependsOnlyOnDigits T (R.q (-ones T)) := R.of_q (by simp +contextual)

theorem of_flag [Fact (1 < ℓ)] (h : Reads k n) (d : DependsOn k S) : R.DependsOnlyOnDigits S (R.flag k) := by
  obtain ⟨T, s, d⟩ := h.finitary.exists_subset d
  obtain ⟨γ, U, g, u, -, e⟩ := h.exists_chart d
  exact DependsOnlyOnDigits.mono (of_flags ⟨γ⁻¹, ones U, g.inv, by simpa, (R.flag_eq e).symm⟩) s

def IsMadeWithAuxDigits (S : Set I) (X : L.Sub Unit) : Prop := ∀ A, S ⊆ A → A.Infinite → R.Made A X

theorem isLat_isMadeWithAuxDigits (S) : IsLat (R.IsMadeWithAuxDigits S) where
  bot A _ _ := (R.isLat_made A).bot
  top A _ _ := (R.isLat_made A).top
  sup h k A l i := (R.isLat_made A).sup (h A l i) (k A l i)
  inf h k A l i := (R.isLat_made A).inf (h A l i) (k A l i)

theorem closed_isMadeWithAuxDigits (S) : IsClosed {X | R.IsMadeWithAuxDigits S X} := by
  simp only [IsMadeWithAuxDigits, ofPred_forall]; exact isClosed_iInter fun A => isClosed_iInter fun _ => isClosed_iInter fun _ => R.closed_made A

abbrev From (S : Set I) (y : L.SubspaceFlag) : Prop := y.In (R.IsMadeWithAuxDigits S)

variable {R}

theorem DependsOnlyOnDigits.from (h : R.DependsOnlyOnDigits S y) : R.From S y := fun t _ l _ => (h t).mono l
theorem From.mono (h : R.From S y) (l : S ⊆ T) : R.From T y := fun t A k => h t A (l.trans k)
theorem From.add (h : R.From S y) (h' : R.From S z) : R.From S (y + z) := In.add h h' (R.isLat_isMadeWithAuxDigits S) (R.closed_isMadeWithAuxDigits S)

theorem From.of [Infinite I] {T : Finset I} (h : R.From S y) (d : Disjoint ↑T S) : R.DependsOnlyOnDigits (↑T)ᶜ y :=
  fun t => h t _ d.subset_compl_left T.finite_toSet.infinite_compl

theorem From.fix [Infinite I] {T : Finset I} (h : R.From S y) (g : GateOn T γ.1) (d : Disjoint ↑T S) : R.gate γ • y = y :=
  (h.of d).fix g disjoint_compl_right

variable (R)

theorem from_q {c : I →₀ ℝ} (h : ∀ i ∉ S, c i = 0) : R.From S (R.q c) := (R.of_q h).from
theorem from_ones (T : Finset I) : R.From T (R.q (ones T)) := (R.of_ones T).from
theorem from_neg_ones (T : Finset I) : R.From T (R.q (-ones T)) := (R.of_neg_ones T).from
theorem from_flag [Fact (1 < ℓ)] (h : Reads k n) (d : DependsOn k S) : R.From S (R.flag k) := (R.of_flag h d).from

theorem From.on_site [Infinite I] {R : Readings L ℓ I} (h : R.From S y) : y.In (On (range R.site) ·) := fun t => by
  simpa using (h t univ (subset_univ _) infinite_univ).on (τ := 1) fun _ ⟨γ, c, _, _, e⟩ => by simpa [← e] using R.on_site γ c

end Charts

namespace Readings
variable (R : Readings L ℓ I)

theorem factors_made (d : Disjoint S T) : Factors (R.Made S) (R.Made T) :=
  have ⟨τ, U, a, b⟩ := R.split S
  ⟨R.isLat_made S, R.isLat_made T, R.closed_made S, R.closed_made T, fun x y => by
    simpa only [← Aut.smul_inf, Aut.rk_smul] using (factors_on disjoint_compl_right).rk_inf (x.on a) ((y.mono d.subset_compl_left).on b)⟩

variable [Infinite I] {S T : Finset I} (d : Disjoint (S : Set I) T)
include d

theorem exists_apart : ∃ (τ : Aut L) (U : Set Site), (∀ {X}, R.IsMadeWithAuxDigits S X → On U (τ • X)) ∧ ∀ {X}, R.IsMadeWithAuxDigits T X → On Uᶜ (τ • X) := by
  obtain ⟨A, B, e, a, b⟩ : ∃ A B : Set I, Disjoint A B ∧ A.Infinite ∧ B.Infinite :=
    let f := Equiv.natSumNatEquivNat.toEmbedding.trans (Infinite.natEmbedding I)
    ⟨_, _, disjoint_range_iff.2 fun _ _ e => Sum.inl_ne_inr (f.injective e), infinite_range_of_injective (f.injective.comp Sum.inl_injective),
      infinite_range_of_injective (f.injective.comp Sum.inr_injective)⟩
  obtain ⟨τ, U, h, k⟩ := R.split (S ∪ A \ T)
  exact ⟨τ, U, fun x => (x _ subset_union_left ((a.sdiff T.finite_toSet).mono subset_union_right)).on h,
    fun x => (x _ (by grind) ((b.sdiff S.finite_toSet).mono (by grind))).on k⟩

theorem factors : Factors (R.IsMadeWithAuxDigits S) (R.IsMadeWithAuxDigits T) :=
  have ⟨τ, U, a, b⟩ := R.exists_apart d
  ⟨R.isLat_isMadeWithAuxDigits S, R.isLat_isMadeWithAuxDigits T, R.closed_isMadeWithAuxDigits S, R.closed_isMadeWithAuxDigits T, fun x y => by
    simpa only [← Aut.smul_inf, Aut.rk_smul] using (factors_on disjoint_compl_right).rk_inf (a x) (b y)⟩

end Readings

theorem SitedCharts.on_flags (R : SitedCharts L ℓ I) : y ∈ R.flags S → y.In (On (R.site '' S) ·) :=
  fun ⟨_, c, g, s, e⟩ => e ▸ fun t => Aut.on_smul (R.on_gate g) (On.mono (R.on_q c t) (image_mono s))

theorem SitedCharts.on_of (R : SitedCharts L ℓ I) (h : R.DependsOnlyOnDigits S y) : y.In (On (R.site '' S) ·) := fun t => by
  simpa using (h t).on (τ := 1) fun _ m => by simpa using R.on_flags m

theorem HasReadings.out [h : HasReadings L] (ℓ : ℕ) [Fact (1 < ℓ)] (I : Type) [Countable I] [Infinite I] : Nonempty (Readings L ℓ I) :=
  have ⟨R, e⟩ := h.sited ℓ I
  ⟨R.toCharts, e, R.site, fun γ c => image_univ ▸ R.on_flags ⟨γ, c, γ.2.choose_spec.2.mono (subset_univ _), subset_univ _, rfl⟩,
    fun S => ⟨1, R.site '' S, fun _ m => by simpa using R.on_flags m, fun _ m t => by simpa using On.mono (R.on_flags m t) (image_compl_subset R.site.injective)⟩⟩

end GaussianFoundations.Motives
end
end

-- Motives/Digit/Defs.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Set MeasureTheory ProbabilityTheory GaussianFoundations.Flag
variable {L : Lin} [World L] {ℓ : ℕ} {I α : Type}

structure VariesOn (k : (I → Fin ℓ) → α) (x : (I → Fin ℓ) → UnitAddCircle) : Prop where
  finitary : Finitary x
  gate : ∃ γ : Gate I (Fin ℓ), ∀ ω, k (γ.1 ω) = k ω ∧ x (γ.1 ω) = x ω + ↑(ℓ : ℝ)⁻¹

abbrev IsVariable (x : (I → Fin ℓ) → UnitAddCircle) : Prop := VariesOn (fun _ => ()) x

structure Lead (R : Readings L ℓ I) where
  c : ((I → Fin ℓ) → UnitAddCircle) → L.SubspaceFlag
  neutral_c (x) : (c x).In (Neutral ·)
  mean_c (x) : (c x).mean = 0
  on_c {x S} : DependsOn x S → R.From S (c x)
  gate_c (γ x) : R.gate γ • c x = c (x ∘ γ⁻¹.1)
  moment_c (x) {φ} : IsYoung φ → ∫⁻ t, .ofReal (φ t) ∂(c x).law ≤ ∫⁻ t, .ofReal (φ t) ∂gaussianReal 0 1
  C : ℝ
  C_pos : 0 < C
  d2_c_le {x x'} {ε : ℝ} : IsVariable x → IsVariable x' → (∀ ω, dist (x ω) (x' ω) ≤ ε) → d2 (c x) (c x') ≤ C * ε ^ (3⁻¹ : ℝ)
  half_le_c {α : Type} {k : _ → α} {n x} : Reads k n → IsVariable x → x.FactorsThrough k → 2⁻¹ ≤ pair (c x) (R.flag k)
  pair_c_nonneg {α : Type} {k : _ → α} {n x} : Reads k n → VariesOn k x → 0 ≤ pair (c x) (R.flag k)
  carry_c {α : Type} {k : _ → α} {n x S} {γ : Gate I (Fin ℓ)} (f : α → UnitAddCircle) : Reads k n → IsVariable x →
    DependsOn x S → DependsOn k Sᶜ → (∀ ω, k (γ.1 ω) = k ω ∧ x (γ.1 ω) = x ω + f (k ω)) → R.gate γ • (c x + R.flag k) = c x + R.flag k

class HasLead : Prop where
  out {L : Lin} [World L] {ℓ : ℕ} [Fact (1 < ℓ)] {I : Type} [Infinite I] (R : Readings L ℓ I) : Nonempty (Lead R)

variable (ℓ I) in
structure Control where
  digits : Finset I
  u : (I → Fin ℓ) → ℕ
  u_lt (ω) : u ω < ℓ ^ digits.card
  u_eq (ω ω') : u ω = u ω' ↔ EqOn ω ω' digits

def Control.U (K : Control ℓ I) : ℝ := ℓ ^ K.digits.card

def Control.shift (K : Control ℓ I) (x : (I → Fin ℓ) → UnitAddCircle) (δ : ℝ) (ω : I → Fin ℓ) : UnitAddCircle := x ω + ↑(δ * K.u ω)

def Lead.mark {R : Readings L ℓ I} (M : Lead R) (K : Control ℓ I) (x : (I → Fin ℓ) → UnitAddCircle) : L.SubspaceFlag :=
  bary volume[|Icc 0 (K.U ^ 2)⁻¹] fun α => M.c (K.shift x α)

end GaussianFoundations.Motives
end
end

-- Motives/Digit/Variables.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Set Function MeasureTheory
open GaussianFoundations.Flag hiding round
variable {ℓ n : ℕ} [l : Fact (1 < ℓ)] {I α β : Type} {k : (I → Fin ℓ) → α} {k' : (I → Fin ℓ) → β} {x z f : (I → Fin ℓ) → UnitAddCircle} {ε : ℝ}

namespace Digit

def lead (ℓ : ℕ) : UnitAddCircle → ZMod ℓ := Periodic.lift (f := fun t : ℝ => (⌊ℓ * t⌋ : ZMod ℓ)) fun t => by simp [mul_add]

theorem lead_coe (ℓ) (t : ℝ) : lead ℓ t = ⌊ℓ * t⌋ := rfl

theorem lead_add (t) : lead ℓ (t + ↑(ℓ : ℝ)⁻¹) = lead ℓ t + 1 := by
  induction t using QuotientAddGroup.induction_on
  rw [← AddCircle.coe_add, lead_coe, lead_coe, mul_add, mul_inv_cancel₀ (NeZero.ne _)]; simp

theorem lead_eq (ℓ : ℕ) {s t : UnitAddCircle} (h : ℓ * dist t s < ‖ℓ • s‖) : lead ℓ s = lead ℓ t := by
  obtain ⟨d, rfl, e⟩ : ∃ d : ℝ, t = s + d ∧ dist t s = |d| := by
    obtain ⟨d, e⟩ := QuotientAddGroup.mk_surjective (t - s)
    exact ⟨d - round d, by simp [e, (AddCircle.coe_eq_zero_iff (1 : ℝ) (x := round d)).2 (by simp)], by rw [dist_eq_norm, ← e, UnitAddCircle.norm_eq]⟩
  induction s using QuotientAddGroup.induction_on with | _ s
  rw [e, ← AddCircle.coe_nsmul, UnitAddCircle.norm_eq, abs_sub_round_eq_min, lt_min_iff, nsmul_eq_mul, Int.fract] at h
  rw [← AddCircle.coe_add, lead_coe, lead_coe]; congr 1; symm; rw [Int.floor_eq_iff]
  constructor <;> nlinarith [le_abs_self d, neg_abs_le d, ℓ.cast_nonneg (α := ℝ)]

theorem exists_round (N : ℕ) [NeZero N] (t : UnitAddCircle) : ∃ j : ZMod N, dist (ZMod.toAddCircle j) t ≤ (N : ℝ)⁻¹ := by
  induction t using QuotientAddGroup.induction_on with | _ t
  have p : (0 : ℝ) < N := mod_cast NeZero.pos N
  refine ⟨round (t * N), ?_⟩
  grw [ZMod.toAddCircle_intCast, dist_comm, dist_eq_norm, ← AddCircle.coe_sub, QuotientAddGroup.norm_mk_le_norm, sub_div' p.ne', norm_div,
    Real.norm_eq_abs, abs_sub_round, one_half_lt_one]
  simp

end Digit
open Digit

theorem variesOn_iff (h : Finitary k) : VariesOn k x ↔
    Finitary x ∧ ∀ a, unif.real {ω | (k ω, x ω) = a} = unif.real {ω | (k ω, x ω + ↑(ℓ : ℝ)⁻¹) = a} := by
  refine ⟨fun ⟨f, γ, e⟩ => ⟨f, fun a => by simpa only [e] using (unif_real_comp_gate ((h.pair f).map (· = a)) γ).symm⟩, fun ⟨f, e⟩ => ⟨f, ?_⟩⟩
  obtain ⟨T, d⟩ := h.pair f
  exact (exists_gate_of_law_eq d (dependsOn_map d fun a => (a.1, a.2 + ↑(ℓ : ℝ)⁻¹)) e).imp fun _ h => by simpa using h.2

namespace VariesOn
variable (h : VariesOn k x)
include h

section
omit l

theorem of_factors (e : k'.FactorsThrough k) : VariesOn k' x := ⟨h.1, h.2.imp fun _ h ω => ⟨e (h ω).1, (h ω).2⟩⟩
theorem isVariable : IsVariable x := h.of_factors fun _ _ _ => rfl

theorem add (F : Finitary f) (e : f.FactorsThrough k) : VariesOn k (x + f) :=
  ⟨(h.1.pair F).map fun a => a.1 + a.2, h.2.imp fun _ h ω => ⟨(h ω).1, by simp [h, e (h ω).1, add_right_comm]⟩⟩

theorem comp (δ : Gate I (Fin ℓ)) : VariesOn (fun ω => k (δ.1 ω)) (x ∘ δ.1) := let ⟨γ, e⟩ := h.2; ⟨h.1.gate δ, δ⁻¹ * γ * δ, by simp [e]⟩

end

theorem apart (F : Finitary k) {S : Set I} (s : DependsOn k S) (d : DependsOn x S) (d' : DependsOn k' Sᶜ) : VariesOn (fun ω => (k' ω, k ω)) x := by
  obtain ⟨T, u, d⟩ := (F.pair h.1).exists_subset (dependsOn_pair s d)
  obtain ⟨γ, g, e⟩ := exists_gate_of_law_eq d (dependsOn_map d fun a => (a.1, a.2 + ↑(ℓ : ℝ)⁻¹)) ((variesOn_iff F).1 h).2
  exact ⟨h.1, γ, by simpa [g.fix d' (disjoint_compl_left.mono_right u)] using e⟩

theorem reads (r : Reads k n) : Reads (fun ω => (k ω, lead ℓ (x ω))) (n + 1) := by
  have F := r.finitary.pair (h.1.map (lead ℓ))
  refine ⟨F, fun o => ?_⟩
  obtain ⟨γ, e⟩ := h.2
  let P j := unif.real {ω | (k ω, lead ℓ (x ω)) = (k o, j)}
  have p : Periodic P 1 := fun j => by simpa [P, e, lead_add] using (unif_real_comp_gate (F.map (· = (k o, j + 1))) γ).symm
  have c j : P j = P 0 := by simpa using p.nat_mul_eq j.val
  have s : ∑ j, P j = unif.real {ω | k ω = k o} := by
    rw [← measureReal_iUnion_fintype (fun i j n => by simp +contextual [onFun, disjoint_left, n]) fun j => (F.map (· = (k o, j))).measurableSet]
    congr; ext; simp
  refine (c _).trans ?_
  rw [pow_succ, ← r.fibre o, ← s]; simp [c, field, NeZero.ne]

theorem reads_lead : Reads (fun ω => lead ℓ (x ω)) 1 := (h.isVariable.reads (n := 0) ⟨.const _, by simp⟩).congr (by simp)

theorem flag {L : Lin} [World L] (R : Charts L ℓ I) (r : Reads k n) :
    (R.flag fun ω => (k ω, lead ℓ (x ω))) = R.flag k + (R.flag fun ω => lead ℓ (x ω)) ∧ pair (R.flag k) (R.flag fun ω => lead ℓ (x ω)) = 0 :=
  R.flag_indep r h.reads_lead (h.reads r)

end VariesOn

namespace Control
variable (K : Control ℓ I)

omit l in
theorem exists_digits (T : Finset I) : ∃ K : Control ℓ I, K.digits = T := by
  have e : (T → Fin ℓ) ≃ Fin (ℓ ^ T.card) := Finite.equivFinOfCardEq (by simp [Nat.card_fun])
  exact ⟨⟨T, fun ω => e (T.restrict ω), by simp, by simp [Fin.val_inj, restrict_eq_iff_eqOn]⟩, rfl⟩

omit l in
theorem dependsOn_u : DependsOn K.u K.digits := fun _ _ => (K.u_eq ..).2

theorem reads_u : Reads K.u K.digits.card := .of_digits K.u_eq
theorem one_le_U : 1 ≤ K.U := one_le_pow₀ (mod_cast l.out.le)
theorem U_pos : 0 < K.U := one_pos.trans_le K.one_le_U

def offset (ω : I → Fin ℓ) : UnitAddCircle := ZMod.toAddCircle (K.u ω : ZMod (ℓ ^ K.digits.card))

omit l in
theorem cast_eq {ω ω'} : (K.u ω : ZMod (ℓ ^ K.digits.card)) = K.u ω' ↔ EqOn ω ω' K.digits := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (K.u_lt _), Nat.mod_eq_of_lt (K.u_lt _), K.u_eq]

theorem offset_eq {ω ω'} : K.offset ω = K.offset ω' ↔ EqOn ω ω' K.digits := ZMod.toAddCircle_inj.trans K.cast_eq
theorem dependsOn_offset : DependsOn K.offset K.digits := fun _ _ => K.offset_eq.2

theorem exists_add {h : (I → Fin ℓ) → ZMod (ℓ ^ K.digits.card)} {S : Finset I} (s : DependsOn h S) (d : Disjoint S K.digits) :
    ∃ δ : Gate I (Fin ℓ), GateOn (S ∪ K.digits) δ.1 ∧ (∀ ω, ∀ i ∉ K.digits, δ.1 ω i = ω i) ∧
      ∀ ω, K.offset (δ.1 ω) = K.offset ω + ZMod.toAddCircle (h ω) := by
  classical
  have (ω : I → Fin ℓ) (j : ZMod (ℓ ^ K.digits.card)) : ∃ ω', (∀ i ∉ K.digits, ω' i = ω i) ∧ K.u ω' = j := by
    have i : Injective fun z => (K.u (updateFinset ω K.digits z) : ZMod (ℓ ^ K.digits.card)) := by simp [Injective, cast_eq, ← restrict_eq_iff_eqOn]
    obtain ⟨z, e⟩ := (i.bijective_of_nat_card_le (by simp)).2 j
    exact ⟨_, fun _ m => dite_eq_right m, e⟩
  choose F w e using this
  have H ω j : h (F ω j) = h ω := s fun i m => w _ _ i (Finset.disjoint_left.1 d m)
  have I ω j : F (F ω j) (K.u ω) = ω := funext fun i => by by_cases m : i ∈ K.digits; exacts [K.cast_eq.1 (e ..) m, by simp [w, m]]
  let δ : Equiv.Perm _ := ⟨fun ω => F ω (K.u ω + h ω), fun ω => F ω (K.u ω - h ω), fun _ => by simp [H, e, I], fun _ => by simp [H, e, I]⟩
  have g : GateOn (S ∪ K.digits) δ := ⟨fun _ i m => w _ _ i (mt .inr m), fun E i m => by
    by_cases t : i ∈ K.digits
    · exact K.cast_eq.1 (by simpa [δ, e, s (eqOn_union.1 E).1, cast_eq] using (eqOn_union.1 E).2) t
    · simpa [δ, w, t] using E m⟩
  exact ⟨⟨δ, _, toFinite _, g⟩, g, fun _ => w _ _, fun ω => by simp [offset, δ, e]⟩

theorem unif_lead_ne (F : Finitary x) (d : DependsOn x (↑K.digits)ᶜ) (e : ∀ ω, dist (z ω) ((x + K.offset) ω) ≤ ε) :
    unif.real {ω | lead ℓ ((x + K.offset) ω) ≠ lead ℓ (z ω)} ≤ 2 * (ℓ * (2 * ε + K.U⁻¹)) := by
  have p : 0 ≤ ε := dist_nonneg.trans (e 0)
  have := K.U_pos
  have : (0 : ℝ) < ℓ := mod_cast NeZero.pos ℓ
  let m := ⌊2 * ε * K.U⌋₊ + 1
  let s := ℓ * (m / K.U)
  have lo : ℓ * (2 * ε) < s := by simp only [s]; gcongr; rw [lt_div_iff₀ K.U_pos]; exact Nat.lt_succ_floor _
  have hi : s ≤ ℓ * (2 * ε + K.U⁻¹) := by simp only [s, m, Nat.cast_succ]; grw [Nat.floor_le (by positivity)]; simp [field]
  have q : 0 < s := by positivity
  let E (j : ℕ) := {ω | ‖ℓ • (x ω + K.offset ω) + ↑(j * s)‖ ≤ ℓ * ε}
  have f (j : ℕ) := (F.pair ⟨_, K.dependsOn_offset⟩).map fun a => ‖ℓ • (a.1 + a.2) + ↑(j * s)‖ ≤ ℓ * ε
  have same j : unif.real (E j) = unif.real (E 0) := by
    obtain ⟨δ, -, w, e⟩ := K.exists_add (h := fun _ => (j * m : ℕ)) (S := ∅) (fun _ _ _ => rfl) (by simp)
    refine .trans ?_ (unif_real_comp_gate (f 0) δ)
    simp only [e, d (w _), ZMod.toAddCircle_natCast, E, smul_add, add_assoc, ← AddCircle.coe_nsmul, ← AddCircle.coe_add]
    congr! 8; simp [s, U]; ring
  have sum := measureReal_biUnion_finset (μ := unif) (s := .range ⌊s⁻¹⌋₊) (f := E) (fun i a j b n => disjoint_left.2 fun ω u v => by
    have h := (norm_sub_le _ _).trans (add_le_add u.out v.out)
    rw [add_sub_add_left_eq_sub, ← AddCircle.coe_sub, UnitAddCircle.norm_eq, abs_le] at h
    have B {i : ℕ} (a : i ∈ Finset.range ⌊s⁻¹⌋₊) : 0 ≤ i * s ∧ (i + 1) * s ≤ 1 :=
      ⟨by positivity, (le_div_iff₀ q).1 (by simpa using (Nat.le_floor_iff (by positivity)).1 (Finset.mem_range.1 a))⟩
    generalize round (i * s - j * s) = r at h
    obtain c | c : (i + 1 : ℝ) ≤ j ∨ (j + 1 : ℝ) ≤ i := by norm_cast; omega
    all_goals obtain o | o | o : (r : ℝ) + 1 ≤ 0 ∨ (r : ℝ) = 0 ∨ (1 : ℝ) ≤ r := by norm_cast; omega
    all_goals linarith [B a, B b, mul_le_mul_of_nonneg_right c q.le]) fun j _ => (f j).measurableSet
  replace sum := sum.ge.trans measureReal_le_one
  simp only [same, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at sum
  refine (measureReal_mono (s₂ := E 0) fun ω n => ?_).trans ?_
  · simpa [E] using (not_lt.1 (mt (lead_eq ℓ) n)).trans (mul_le_mul_of_nonneg_left (e ω) this.le)
  · grw [← hi, ← inv_mul_le_iff₀' q, Nat.lt_floor_add_one s⁻¹]; linarith [measureReal_le_one (μ := unif) (s := E 0)]

end Control
end GaussianFoundations.Motives
end
end

-- Motives/Digit/Flags.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Filter GaussianFoundations.Flag
variable {L : Lin} [World L] {ℓ n u : ℕ} [Fact (1 < ℓ)] {I J α : Type} (R : Readings L ℓ I)

namespace Digit

def midList : {n : ℕ} → ((Fin n → Bool) → L.SubspaceFlag) → L.SubspaceFlag
  | 0, f => f Fin.elim0
  | _ + 1, f => mid (midList fun i => f (Fin.cons true i)) (midList fun i => f (Fin.cons false i))

def held [Fintype J] (φ : J × Fin u ↪ I) : Finset I := .map φ .univ

def number (φ : J × Fin u ↪ I) (j : J) (ω : I → Fin ℓ) : ZMod (ℓ ^ u) := (finFunctionFinEquiv fun a => ω (φ (j, a)) : ℕ)

def offset (φ : J × Fin u ↪ I) (j : J) (ω : I → Fin ℓ) : UnitAddCircle := ZMod.toAddCircle (number φ j ω)

def seen (k : (I → Fin ℓ) → α) (z : (I → Fin ℓ) → UnitAddCircle) : L.SubspaceFlag := R.flag fun ω => (k ω, lead ℓ (z ω))

def listed (T : Finset I) (φ : (Fin n → Bool) × Fin u ↪ I) (x : (I → Fin ℓ) → UnitAddCircle) : L.SubspaceFlag :=
  midList fun i => seen R T.restrict (x + offset φ i)

def cut (φ : (Fin n → Bool) × Fin u ↪ I) (x : (I → Fin ℓ) → UnitAddCircle) : L.SubspaceFlag := listed R (held φ) φ x + R.q (-ones (held φ))

end Digit

variable {R} in
def Lead.IsPrinted (M : Lead R) : Prop := ∀ x (S : Finset I), IsVariable x → DependsOn x S → ∀ ε > 0, ∀ᶠ a : ℕ × ℕ in atTop,
  ∀ φ : (Fin a.1 → Bool) × Fin a.2 ↪ I, Disjoint S (Digit.held φ) → d2 (Digit.cut R φ x) (M.c x) ≤ ε

end GaussianFoundations.Motives
end
end

-- Motives/Digit/Mark.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Set Function Filter Topology MeasureTheory ProbabilityTheory GaussianFoundations.Flag
variable {L : Lin} [World L] {ℓ n : ℕ} {I α : Type} {R : Readings L ℓ I} (M : Lead R) {K : Control ℓ I} {S : Set I} {k : (I → Fin ℓ) → α}
  {x x' : (I → Fin ℓ) → UnitAddCircle} {ε : ℝ} {γ : Gate I (Fin ℓ)}

theorem VariesOn.shift (h : VariesOn K.u x) (δ : ℝ) : VariesOn K.u (K.shift x δ) :=
  h.add (f := fun ω => ↑(δ * K.u ω)) (.map ⟨_, K.dependsOn_u⟩ fun u : ℕ => ((δ * u : ℝ) : UnitAddCircle)) fun _ _ e => by simp only [e]

theorem Lead.norm_c_le (x) : ‖M.c x‖ ≤ 1 := by
  have h := M.moment_c x .sq
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_sq _) (.of_forall sq_nonneg), ← norm_sq,
    ← ofReal_integral_eq_lintegral_ofReal (by exact (memLp_id_gaussianReal 2).integrable_sq) (.of_forall sq_nonneg),
    show ∫ t, t ^ 2 ∂gaussianReal 0 1 = 1 by simpa using (variance_eq_integral (μ := gaussianReal 0 1) aemeasurable_id).symm] at h
  simpa [abs_of_nonneg] using (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 h

namespace Control
variable (K)

@[simp] theorem shift_zero (x) : K.shift x 0 = x := by ext; simp [shift]
@[simp] theorem shift_shift (x a b) : K.shift (K.shift x a) b = K.shift x (a + b) := by ext; simp [shift, add_mul, add_assoc]

theorem dependsOn_shift (d : DependsOn x S) (l : ↑K.digits ⊆ S) (δ) : DependsOn (K.shift x δ) S :=
  fun _ _ e => by rw [shift, shift, d e, K.dependsOn_u.mono l e]

theorem dist_shift (x a b ω) : dist (K.shift x a ω) (K.shift x b ω) ≤ |a - b| * K.U := by
  grw [shift, shift, dist_add_left, dist_eq_norm, ← AddCircle.coe_sub, QuotientAddGroup.norm_mk_le_norm, ← sub_mul, norm_mul, Real.norm_natCast, K.u_lt]
  simp [U]

instance [Fact (1 < ℓ)] : IsProbabilityMeasure (volume[|Icc 0 (K.U ^ 2)⁻¹]) := cond_isProbabilityMeasure_of_finite (by simp [K.U_pos.ne']) (by simp)

end Control

namespace Lead
variable [Fact (1 < ℓ)] (h : VariesOn K.u x)
include h

omit [Fact (1 < ℓ)] in
theorem converges (a) : Converges (fun a => M.c (K.shift x a)) (𝓝 a) (M.c (K.shift x a)) :=
  .of_le (Continuous.tendsto' (f := fun b => M.C * (|b - a| * K.U) ^ (3⁻¹ : ℝ)) (by fun_prop (disch := simp)) _ _ (by simp))
    (.of_forall fun b => M.d2_c_le (h.shift b).isVariable (h.shift a).isVariable (K.dist_shift x b a))

theorem random : Random volume[|Icc 0 (K.U ^ 2)⁻¹] fun a => M.c (K.shift x a) := .of_continuous (M.converges h) (.of_forall fun _ => M.norm_c_le _)

theorem neutral_mark : (M.mark K x).In (Neutral ·) := (M.random h).bary_in (isLat_class _) (closed_neutral _) (.of_forall fun _ => M.neutral_c _)
theorem mean_mark : (M.mark K x).mean = 0 := by simp [mark, (M.random h).mean_bary, M.mean_c]
theorem norm_mark_le : ‖M.mark K x‖ ≤ 1 := by simpa [mark] using (M.random h).d2_bary_le_const (b := 0) (C := 1) (by simp [M.norm_c_le])

theorem from_mark (d : DependsOn x S) (l : ↑K.digits ⊆ S) : R.From S (M.mark K x) :=
  (M.random h).bary_in (R.isLat_isMadeWithAuxDigits _) (R.closed_isMadeWithAuxDigits _) (.of_forall fun _ => M.on_c (K.dependsOn_shift d l _))

theorem mark_comp (e : ∀ ω, K.u (γ.1 ω) = K.u ω) : M.mark K (x ∘ γ.1) = R.gate γ⁻¹ • M.mark K x := by
  refine .trans (bary_congr (.of_forall fun a => ?_)) ((M.random h).bary_map (Aut.isEmb _))
  rw [← Aut.smul_flag, M.gate_c, inv_inv]; congr 1; ext; simp [Control.shift, e]

theorem digit_lemma1 (e : ∀ ω, K.u (γ.1 ω) = K.u ω) : R.gate γ • M.mark K x = M.mark K (x ∘ γ⁻¹.1) := by
  rw [M.mark_comp h fun ω => by simpa using (e (γ⁻¹.1 ω)).symm, inv_inv]

theorem moment_mark {φ} (Y : IsYoung φ) : ∫⁻ t, .ofReal (φ t) ∂(M.mark K x).law ≤ ∫⁻ t, .ofReal (φ t) ∂gaussianReal 0 1 :=
  ((M.random h).lintegral_bary_le Y).trans ((lintegral_mono fun _ => M.moment_c _ Y).trans (by simp))

theorem d2_mark_le (h' : VariesOn K.u x') (e : ∀ ω, dist (x ω) (x' ω) ≤ ε) : d2 (M.mark K x) (M.mark K x') ≤ M.C * ε ^ (3⁻¹ : ℝ) :=
  (M.random h).d2_bary_le_of_le (M.random h') (.of_forall fun a => M.d2_c_le (h.shift a).isVariable (h'.shift a).isVariable (by simpa [Control.shift]))

theorem half_le_mark (r : Reads k n) (f : x.FactorsThrough k) (u : K.u.FactorsThrough k) : 2⁻¹ ≤ pair (M.mark K x) (R.flag k) :=
  (M.random h).le_pair_bary_of_le (.of_forall fun a => M.half_le_c r (h.shift a).isVariable fun _ _ e => by simp only [Control.shift, f e, u e])

omit h in
theorem pair_mark_nonneg (r : Reads k n) (v : VariesOn (fun ω => (K.u ω, k ω)) x) : 0 ≤ pair (M.mark K x) (R.flag k) := by
  have h : VariesOn K.u x := v.of_factors fun _ _ => congrArg Prod.fst
  refine (M.random h).le_pair_bary_of_le (.of_forall fun a => M.pair_c_nonneg r ⟨(h.shift a).1, v.2.imp fun γ e => ?_⟩)
  simp only [Prod.mk.injEq] at e; simp [Control.shift, e, add_right_comm]

variable [Infinite I]

theorem carry_mark (f : α → UnitAddCircle) (r : Reads k n) (d : DependsOn x S) (l : ↑K.digits ⊆ S) (d' : DependsOn k Sᶜ)
    (u : ∀ ω, K.u (γ.1 ω) = K.u ω) (e : ∀ ω, k (γ.1 ω) = k ω ∧ x (γ.1 ω) = x ω + f (k ω)) :
    R.gate γ • (M.mark K x + R.flag k) = M.mark K x + R.flag k := by
  obtain ⟨A, a, s⟩ := (h.1.pair K.reads_u.1).exists_subset (dependsOn_pair d (K.dependsOn_u.mono l))
  obtain ⟨B, b, t⟩ := r.1.exists_subset d'
  have E := (R.factors (disjoint_compl_right.mono a b)).bary_add (M.random h) (.const _)
    (fun α => M.on_c (dependsOn_map s fun a => a.1 + ↑(α * a.2))) fun _ => R.from_flag r t
  rw [bary_const] at E; rw [mark, ← E, Aut.smul_flag, ← ((M.random h).add (.const _)).bary_map (Aut.isEmb _)]
  exact bary_congr (.of_forall fun a => M.carry_c f r (h.shift a).isVariable (K.dependsOn_shift d l _) d' (by simp [Control.shift, e, u, add_right_comm]))

theorem mark_add_flag (f : α → UnitAddCircle) (r : Reads k n) (d : DependsOn x S) (l : ↑K.digits ⊆ S) (d' : DependsOn k Sᶜ)
    (u : ∀ ω, K.u (γ.1 ω) = K.u ω) (e : ∀ ω, k (γ.1 ω) = k ω ∧ x (γ.1 ω) = x ω + f (k ω)) :
    M.mark K (fun ω => x ω + f (k ω)) + R.flag k = M.mark K x + R.flag k := by
  rw [eq_inv_smul_iff.2 (M.carry_mark h f r d l d' u e), ← map_inv, Aut.smul_add, ← M.mark_comp h u, ← R.flag_comp_eq_gate_inv_smul r]; simp only [comp_def, e]

theorem d2_mark_c : d2 (M.mark K x) (M.c x) ≤ M.C * K.U⁻¹ ^ (3⁻¹ : ℝ) :=
  (M.random h).d2_bary_le_const <| (ae_cond_mem measurableSet_Icc).mono fun a m => M.d2_c_le (h.shift a).isVariable h.isVariable fun ω => by
    have p := K.U_pos
    have := K.dist_shift x a 0 ω
    grw [K.shift_zero, sub_zero, abs_of_nonneg m.1] at this; grw [this, m.2]; simp [field]

theorem d2_mark_shift (δ : ℝ) : d2 (M.mark K (K.shift x δ)) (M.mark K x) ≤ 2 * K.U ^ 2 * |δ| := by
  have p := K.U_pos
  simpa [mark, add_comm δ, mul_right_comm] using d2_bary_interval (M.converges h) (fun _ => M.norm_c_le _) (a := (K.U ^ 2)⁻¹) (by positivity) δ

theorem d2_mark_shifts (a b : ℝ) : d2 (M.mark K (K.shift x a)) (M.mark K (K.shift x b)) ≤ 2 * K.U ^ 2 * |a - b| := by
  simpa using M.d2_mark_shift (h.shift b) (a - b)

end Lead
end GaussianFoundations.Motives
end
end

-- Motives/Readings/Charts.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Set Function MeasureTheory ProbabilityTheory GaussianFoundations.Flag
variable {L : Lin} [World L] {ℓ : ℕ} {I J J' β : Type} [Fintype J] [Fintype J'] {α : J → Type} {α' : J' → Type}
  {k : ∀ j, (I → Fin ℓ) → α j} {k' : ∀ j, (I → Fin ℓ) → α' j} {n : J → ℕ} {n' : J' → ℕ}

theorem exists_reads [p : Fact ℓ.Prime] {k : (I → Fin ℓ) → β} (h : Finitary k)
    (e : ∀ x x', unif.real {y | k y = k x} = unif.real {y | k y = k x'}) : ∃ n, Reads k n := by
  classical
  have s := h.sum_unif (s := h.finite_range.toFinset) (by simp)
  rw [Finset.sum_eq_card_nsmul (b := unif.real {y | k y = k 0}) (by simpa using (e · 0)), nsmul_eq_mul] at s
  generalize h.finite_range.toFinset.card = N at s
  have ⟨T, d⟩ := h
  obtain ⟨n, -, rfl⟩ := (Nat.dvd_prime_pow p.out).1 <| show N ∣ ℓ ^ T.card by
    rw [unif_eq_card (dependsOn_map d (· = k 0)) 0, ← mul_assoc, inv_pow, mul_inv_eq_one₀ (by positivity), Fintype.card_fin] at s
    norm_cast at s; exact ⟨_, s.symm⟩
  exact ⟨n, h, fun x => by simpa [e x 0] using eq_inv_of_mul_eq_one_right s⟩

structure IsChart (T : Finset I) (k : ∀ j, (I → Fin ℓ) → α j) (n : J → ℕ) : Prop where
  each (j) : Reads (k j) (n j)
  all (x y) : (∀ j, k j x = k j y) ↔ EqOn x y T
  sum : ∑ j, n j = T.card

variable {T : Finset I} [Fact (1 < ℓ)]

namespace IsChart
variable (h : IsChart T k n) (R : Charts L ℓ I)
include h

theorem exists_gate_of_chart : ∃ (γ : Gate I (Fin ℓ)) (e : (Σ j, Fin (n j)) ↪ I), GateOn T γ.1 ∧ range e = T ∧
    ∀ j x y, k j x = k j y ↔ ∀ a, γ.1 x (e ⟨j, a⟩) = γ.1 y (e ⟨j, a⟩) := by
  classical
  have e : (Σ j, Fin (n j)) ≃ T := Fintype.equivOfCardEq (by simpa using h.sum)
  have f j : range (k j) ≃ (Fin (n j) → Fin ℓ) :=
    have := (h.each j).finitary.finite_range.to_subtype; (Finite.card_eq.1 ((h.each j).card_range.trans (by simp))).some
  have F j x y : (∀ a, f j ⟨_, x, rfl⟩ a = f j ⟨_, y, rfl⟩ a) ↔ k j x = k j y := funext_iff.symm.trans ((f j).injective.eq_iff.trans Subtype.ext_iff)
  have a x y : (fun a : Σ j, Fin (n j) => f a.1 ⟨_, x, rfl⟩ a.2) = (fun a => f a.1 ⟨_, y, rfl⟩ a.2) ↔ EqOn x y T := by
    simp only [funext_iff, Sigma.forall, F, h.all]
  have b (x y : I → Fin ℓ) : (fun a => x (e a)) = (fun a => y (e a)) ↔ EqOn x y T :=
    funext_iff.trans ((e.forall_congr_right (q := fun i : T => x i = y i)).trans Subtype.forall)
  obtain ⟨γ, g, E⟩ := Motives.exists_gate_of_law_eq (fun x y => (b x y).2) (fun x y => (a x y).2) fun z =>
    ((Reads.of_digits b).law (by simp [h.sum]) z).trans ((Reads.of_digits a).law (by simp [h.sum]) z).symm
  simp only [funext_iff] at E
  exact ⟨γ, e.toEmbedding.trans (.subtype _), g, (e.surjective.range_comp Subtype.val).trans (by simp), by simp [E, F]⟩

def flag (c : J → ℝ) : L.SubspaceFlag :=
  R.gate h.exists_gate_of_chart.choose⁻¹ • R.q (.embDomain h.exists_gate_of_chart.choose_spec.choose (Finsupp.equivFunOnFinite.symm fun a => c a.1))

theorem pair_flag (c c') : pair (h.flag R c) (h.flag R c') = ∑ j, n j * (c j * c' j) := by
  rw [flag, flag, Aut.pair_smul, R.pair_q, Finsupp.sum_embDomain]; simp [Finsupp.sum_fintype, Fintype.sum_sigma]

theorem law_flag (c) : (h.flag R c).law = gaussianReal 0 (∑ j, n j * c j ^ 2).toNNReal := by
  rw [flag, Aut.law_smul, R.law_q, Finsupp.sum_embDomain]; simp [Finsupp.sum_fintype, Fintype.sum_sigma]

theorem flag_add : Additive (h.flag R) := additive_of_pair (by simp [pair_flag, mul_add, Finset.sum_add_distrib])

theorem level (c : J → ℝ) (τ x y) : EqOn (h.exists_gate_of_chart.choose.1 x) (h.exists_gate_of_chart.choose.1 y)
    {i | τ ≤ (Finsupp.equivFunOnFinite.symm fun a : Σ j, Fin (n j) => c a.1).embDomain h.exists_gate_of_chart.choose_spec.choose i} ↔
      (∀ j, τ ≤ c j → k j x = k j y) ∧ ∀ i ∉ T, τ ≤ 0 → x i = y i := by
  obtain ⟨g, r, E⟩ := h.exists_gate_of_chart.choose_spec.choose_spec
  generalize h.exists_gate_of_chart.choose_spec.choose = e at *
  generalize h.exists_gate_of_chart.choose = γ at *
  have z (f : _ →₀ ℝ) {i} (m : i ∉ T) := f.embDomain_of_notMem_range e i (r ▸ m)
  refine ⟨fun H => ⟨fun j l => (E ..).2 fun a => H (by simpa), fun i m l => by simpa [g.writes _ i m] using @H i (by simpa only [mem_ofPred, z _ m])⟩, fun H i l => ?_⟩
  by_cases m : i ∈ T
  · obtain ⟨⟨j, a⟩, rfl⟩ := r.ge m; exact (E ..).1 (H.1 j (by simpa using l)) a
  · simpa [g.writes _ i m] using H.2 i m (l.out.trans_eq (z _ m))

theorem gate_smul_chart_flag (h' : IsChart T k' n') {c : J → ℝ} {c' : J' → ℝ} {γ : Gate I (Fin ℓ)} (g : GateOn T γ.1)
    (e : ∀ τ x y, (∀ j, τ ≤ c j → k j x = k j y) ↔ ∀ j, τ ≤ c' j → k' j (γ.1 x) = k' j (γ.1 y)) : R.gate γ • h.flag R c = h'.flag R c' := by
  rw [← eq_inv_smul_iff, flag, flag, smul_smul, ← map_inv, ← map_mul, ← mul_inv_rev]
  refine R.gate_inv_smul_q_eq_of_eqOn_iff fun τ x y => (h.level ..).trans (.trans ?_ (h'.level c' τ (γ.1 x) (γ.1 y)).symm)
  simp +contextual only [e, g.writes, Finset.mem_coe, not_false_eq_true]

end IsChart
end GaussianFoundations.Motives
end
end

-- Statement/Coherence.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter MeasureTheory ProbabilityTheory Set
open Integers (PrimePlace placesOver Cover)
variable {L : Lin} [World L] {ℓ s : ℕ}

abbrev Digit := (ℕ × ℕ × ℕ) ⊕ ℕ

abbrev State (ℓ : ℕ) := Digit → Fin ℓ

abbrev Controls (ℓ : ℕ) := ℕ → Fin ℓ

variable (L ℓ) in
structure Digits extends SitedCharts L ℓ Digit where
  entropic : toCharts.Entropic

structure VariesOn {α : Type} (N : ℕ) (k : State ℓ → α) (x : State ℓ → UnitAddCircle) : Prop where
  pos : 0 < N
  finitary : Finitary x
  gate : ∃ γ : Gate Digit (Fin ℓ), ∀ ω, k (γ.1 ω) = k ω ∧ x (γ.1 ω) = x ω + ↑((ℓ : ℝ) ^ N)⁻¹

abbrev IsVariable (N : ℕ) (x : State ℓ → UnitAddCircle) : Prop := VariesOn N (fun _ => ()) x

structure Lead (R : Digits L ℓ) where
  flag : ℕ → (State ℓ → UnitAddCircle) → L.SubspaceFlag
  neutral (N x) : (flag N x).In (Neutral ·)
  mean_eq (N x) : (flag N x).mean = 0
  on (N) {x S} : DependsOn x S → (flag N x).In (On (R.site '' S) ·)
  gate (N γ x) : R.gate γ • flag N x = flag N (x ∘ γ⁻¹.1)
  C : ℝ
  C_pos : 0 < C
  near {N x} : IsVariable N x → d2 (flag N x) ((√N)⁻¹ • R.flag fun ω => Motives.Digit.lead (ℓ ^ N) (x ω)) ≤ C / √N
  moment (N x) {φ} : IsYoung φ → ∫⁻ t, .ofReal (φ t) ∂(flag N x).law ≤ ∫⁻ t, .ofReal (φ t) ∂gaussianReal 0 1
  d2_le {N x x'} {ε : ℝ} : IsVariable N x → IsVariable N x' → (∀ ω, dist (x ω) (x' ω) ≤ ε / ℓ ^ N) →
    d2 (flag N x) (flag N x') ≤ C * ε ^ (3⁻¹ : ℝ)
  pair_nonneg {α : Type} {k : _ → α} {N n x} : Reads k n → VariesOn N k x → 0 ≤ pair (flag N x) (R.flag k)
  carry {α : Type} {k : _ → α} {N n x S} {γ : Gate Digit (Fin ℓ)} (f : α → UnitAddCircle) {t : ℝ} : Reads k n → IsVariable N x →
    DependsOn x S → DependsOn k Sᶜ → (∀ ω, k (γ.1 ω) = k ω ∧ x (γ.1 ω) = x ω + f (k ω)) → (√N)⁻¹ ≤ t →
      R.gate γ • (flag N x + t • R.flag k) = flag N x + t • R.flag k

variable [Fact ℓ.Prime] {R : Digits L ℓ}

def coordinate (r n i : ℕ) (x : State ℓ) : ℚ_[ℓ] := ∑ a ∈ .range n, ((x (.inl (r, i, a)) : ℕ) : ℚ_[ℓ]) / ℓ ^ (a + 1)

def coefficient (r n : ℕ) (b : Fin s → ℤ_[ℓ]) (x : State ℓ) : UnitAddCircle := frac (∑ i : Fin s, coordinate r n i x * (b i : ℚ_[ℓ]))

def Lead.mark (c : Lead R) (N n : ℕ) (b : Fin s → ℤ_[ℓ]) (δ : Controls ℓ → UnitAddCircle) : L.SubspaceFlag :=
  c.flag N fun x => coefficient 0 n b x + δ (x ∘ .inr)

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}

variable (D Z) in
structure Frobenius where
  θ : PrimePlace L → Z
  measurable_θ : Measurable θ
  pos_θ (ω) : Z.pos (θ ω) = Real.log ω.1
  galois : Z →ₜ* GalQ
  surjective : Function.Surjective galois
  isFrobenius (p : Nat.Primes) : ∀ᵐ v ∂placesOver D p, ∃ σ, IsFrobenius p σ ∧ σ⁻¹ * galois (θ (p, v)) ∈ inertia p

open Classical in
def markedLoads (m : PrimePlace L → L.SubspaceFlag) : Nat.Primes →₀ ℝ :=
  if h : {p | ∃ v, m (p, v) ≠ 0}.Finite then .indicator h.toFinset fun p _ => Real.log p / p else 0

variable (D) in
def weighted (s : ℝ) (m : PrimePlace L → L.SubspaceFlag) : L.SubspaceFlag := average D (markedLoads m) s m

def Frobenius.avg (T : Frobenius D Z) (m : Z → L.SubspaceFlag) (t : ℝ) (z : Z) : L.SubspaceFlag :=
  weighted D (Real.exp (Z.pos z - t)) fun ω => m (T.θ ω * z⁻¹)

variable (Z) in
def unitBand (ξ : ℝ) : Set Z := Z.pos ⁻¹' Ico ξ (ξ + 1)

structure IsNarrow (κ : Z → ℝ) (δ : Z → Controls ℓ → UnitAddCircle) : Prop where
  measurable_strength : Measurable κ
  nonneg (ζ) : 0 ≤ κ ζ
  bounded : ∃ B, ∀ ζ, κ ζ ≤ B ∧ (κ ζ ≠ 0 → |Z.pos ζ| ≤ B)
  measurable_shift (x) : Measurable (δ · x)
  finitary : ∃ K : Finset ℕ, ∀ ζ, DependsOn (δ ζ) K

def IsLocallyBounded {E : Type*} [Norm E] (φ : Z → E) : Prop := ∀ B, ∃ C, ∀ ζ, |Z.pos ζ| ≤ B → ‖φ ζ‖ ≤ C

namespace Frobenius
variable (T : Frobenius D Z) (c : Lead R) (b : Z → Fin s → ℤ_[ℓ])

def energy (N : ℕ) (κ : Z → ℝ) (δ : Z → Controls ℓ → UnitAddCircle) (n : ℕ) (z : Z) : ℝ :=
  ‖T.avg (fun ζ => κ ζ • c.mark N n (b ζ) (δ ζ)) 0 z‖ ^ 2

def coherence (N : ℕ) (κ : Z → ℝ) (δ : Z → Controls ℓ → UnitAddCircle) : ℝ :=
  limUnder atTop fun n => limUnder atTop fun ξ => ∫ z in unitBand Z ξ, T.energy c b N κ δ n z

structure Slides (φ : Z → ℝ) : Prop where
  measurable : Measurable φ
  bounded : IsLocallyBounded φ
  coherence_eq {N κ δ} {u : Controls ℓ → ℝ} : 0 < N → IsNarrow κ δ → Finitary u →
    T.coherence c b N κ (fun ζ x => δ ζ x + ↑(u x * φ ζ)) = T.coherence c b N κ δ

end GaussianFoundations.SlidingFunctions.Frobenius
end
end

-- Motives/ClassicalTheorems/IntervalWeights.lean
section
namespace GaussianFoundations.Motives.PrimeWeights
open Filter Topology Set Integers MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] (D : PrimeDivisors L Nat.Primes)

theorem window_univ (ℓ P : ℝ) : window D ℓ P univ = .ofReal (∑ p ∈ primesIn ℓ P, Real.log p / p) := by
  simp [window_apply, ENNReal.ofReal_sum_of_nonneg fun p _ => (weight_pos p).le]

variable [PrimeWeights]

theorem sum_primesIn : ∃ C > 0, ∀ ℓ ≥ 0, ∀ P, |∑ p ∈ primesIn ℓ P, Real.log p / p - ℓ| ≤ C * Real.exp (-P / 4) :=
  have ⟨C, c, h⟩ := out
  ⟨C, c, fun ℓ l P => by
    simpa using h P (P + ℓ) (primesIn ℓ P) (by linarith) (fun p m => mem_primesIn.2 (Ioo_subset_Ico_self m))
      fun p m => Ico_subset_Icc_self (mem_primesIn.1 m)⟩

theorem window_real : ∃ C > 0, ∀ ℓ ≥ 0, ∀ P, |(window D ℓ P).real univ - ℓ| ≤ C * Real.exp (-P / 4) := by
  simpa only [Measure.real, window_univ, ENNReal.toReal_ofReal (Finset.sum_nonneg fun p _ => (weight_pos p).le)] using sum_primesIn

theorem tendsto_sum {ℓ : ℝ} (l : 0 ≤ ℓ) : Tendsto (fun P => ∑ p ∈ primesIn ℓ P, Real.log p / p) atTop (𝓝 ℓ) := by
  obtain ⟨C, -, h⟩ := sum_primesIn
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (h ℓ l) ?_)
  simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const four_pos)).const_mul C

theorem tendsto_window {ℓ : ℝ} (l : 0 ≤ ℓ) : Tendsto (fun P => window D ℓ P univ) atTop (𝓝 (.ofReal ℓ)) := by
  simpa only [window_univ] using ENNReal.tendsto_ofReal (tendsto_sum l)

theorem neBot_most : (most D).NeBot := ⟨fun e => by
  have := most_iff.2 (eventually_false_iff_eq_bot.2 e) 1
  simpa using tendsto_nhds_unique (tendsto_window D zero_le_one) (b := 0) (by simpa using this)⟩

end GaussianFoundations.Motives.PrimeWeights
end

-- Motives/ClassicalTheorems/Exactness.lean
section
namespace GaussianFoundations.Motives.Classic
open Finset Filter Topology MeasureTheory Integers

theorem tendsto_mean {w : ℂ} (h : ‖w‖ = 1) :
    Tendsto (fun M : ℕ => (∑ m ∈ range M, w ^ (m + 1)) / M) atTop (𝓝 (if w = 1 then 1 else 0)) := by
  split_ifs with e
  · exact tendsto_nhds_of_eventually_eq ((eventually_ne_atTop 0).mono fun M n => by simp [e, n])
  refine squeeze_zero_norm (fun M => ?_) (tendsto_const_div_atTop_nhds_zero_nat ((1 + 1) / ‖w - 1‖))
  simp only [pow_succ, ← sum_mul, geom_sum_eq e, norm_div, norm_mul, h, mul_one, Complex.norm_natCast]
  gcongr
  exact norm_sub_le_of_le (by simp [h]) (by simp)

theorem le_mean {ι : Type} {T : Finset ι} {c : ι → ℤ} {w : ι → ℂ} (h : ∀ i ∈ T, ‖w i‖ = 1) (ne : ∑ i ∈ T, c i * w i ≠ 0) :
    ∀ᶠ M : ℕ in atTop, M / 2 ≤ ∑ m ∈ range M, ‖∑ i ∈ T, c i * w i ^ (m + 1)‖ := by
  rw [← sum_fiberwise_of_maps_to fun _ => mem_image_of_mem w] at ne
  obtain ⟨z, m, ne⟩ := exists_ne_zero_of_sum_ne_zero ne
  have z₁ : ‖z‖ = 1 := by obtain ⟨i, k, rfl⟩ := mem_image.1 m; exact h i k
  rw [sum_congr rfl fun i m => by rw [(mem_filter.1 m).2], ← sum_mul, mul_ne_zero_iff] at ne
  have := (tendsto_finsetSum T fun i m => (tendsto_mean (w := w i / z) (by simp [h i m, z₁])).const_mul (c i : ℂ)).norm
  simp only [div_eq_one_iff_eq ne.2, mul_boole, ← sum_filter, ← Int.cast_sum, Complex.norm_intCast] at this
  filter_upwards [this.eventually_const_le (one_half_lt_one.trans_le (mod_cast Int.one_le_abs (mod_cast ne.1))), eventually_gt_atTop 0] with M l p
  simp only [← mul_div_assoc, Finset.mul_sum, ← sum_div] at l
  rw [norm_div, Complex.norm_natCast, le_div_iff₀ (mod_cast p), sum_comm, one_div_mul_eq_div] at l
  exact l.trans (norm_sum_le_of_le _ fun m _ => by simp [div_pow, ← mul_div_assoc, ← sum_div, z₁])

theorem exists_apart (N : ℕ) : ∃ c > 0, ∀ A B : Set ℂ, A ⊆ Metric.sphere 0 1 → B ⊆ Metric.sphere 0 1 → A.encard ≤ N → B.encard ≤ N → A ≠ B →
    ∀ᶠ M : ℕ in atTop, c * M ≤ ∑ m ∈ range M, {m : ℕ | ¬NearSets c ((· ^ (m + 1)) '' A) ((· ^ (m + 1)) '' B)}.indicator 1 m := by
  obtain ⟨c, c₀, ec⟩ : ∃ c > (0 : ℝ), 2 ^ N * c = 1 / 4 := ⟨1 / 4 / 2 ^ N, by positivity, by field_simp⟩
  have key {a : ℂ} {B : Set ℂ} {E : Set ℕ} (ha : a ∈ Metric.sphere 0 1) (hB : B ⊆ Metric.sphere 0 1) (le : B.encard ≤ N) (out : a ∉ B)
      (near : ∀ m ∉ E, ∃ b ∈ B, dist (a ^ (m + 1)) (b ^ (m + 1)) < c) : ∀ᶠ M : ℕ in atTop, c * M ≤ ∑ m ∈ range M, E.indicator 1 m := by
    lift B to Finset ℂ using Set.finite_of_encard_le_coe le
    simp only [Set.subset_def, mem_sphere_zero_iff_norm, mem_coe, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at ha hB le out near
    have e (m : ℕ) : ∑ t ∈ B.powerset, ((-1) ^ #t : ℤ) * ((∏ _b ∈ B \ t, a) * ∏ b ∈ t, b) ^ m = ∏ b ∈ B, (a ^ m - b ^ m) := by
      push_cast; simp only [prod_sub, mul_pow, prod_pow, mul_assoc]
    have bound (m : ℕ) {t} (s : t ⊆ B) : ‖∏ b ∈ t, (a ^ m - b ^ m)‖ ≤ 2 ^ N := by
      refine le_trans ?_ (pow_le_pow_right₀ one_le_two ((card_le_card s).trans le))
      rw [norm_prod, ← prod_const, ← one_add_one_eq_two]
      gcongr with b k
      exact norm_sub_le_of_le (by simp [ha]) (by simp [hB b (s k)])
    have ne := (e 1).trans_ne (prod_ne_zero_iff.2 fun b m => by simpa [sub_eq_zero] using (ne_of_mem_of_not_mem m out).symm)
    simp only [pow_one] at ne
    filter_upwards [le_mean (fun t m => by simpa [ha] using prod_eq_one fun b k => hB b (mem_powerset.1 m k)) ne] with M l
    replace l := l.trans (sum_le_sum (g := fun m => 2 ^ N * (c + E.indicator 1 m)) fun m _ => by
      rw [e]
      by_cases k : m ∈ E
      · exact (bound _ subset_rfl).trans (by simp [k, c₀.le])
      obtain ⟨b, mem, l⟩ := near m k
      rw [← prod_erase_mul _ _ mem]
      exact norm_mul_le_of_le (bound _ (erase_subset ..)) (by simpa [k, dist_eq_norm] using l.le))
    rw [← Finset.mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at l
    exact le_of_mul_le_mul_left (a := 2 ^ N) (by linear_combination l + 2 * M * ec) (by positivity)
  refine ⟨c, c₀, fun A B hA hB lA lB ne => ?_⟩
  obtain ⟨a, m, out⟩ | ⟨a, m, out⟩ := (not_and_or.1 (mt Set.Subset.antisymm_iff.2 ne)).imp Set.not_subset.1 Set.not_subset.1
  · exact key (hA m) hB lB out fun _ k => by simpa using (not_not.1 k).1 _ ⟨a, m, rfl⟩
  · exact key (hB m) hA lA out fun _ k => by simpa [dist_comm] using (not_not.1 k).2 _ ⟨a, m, rfl⟩

theorem exists_le_measure {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {E : ℕ → Set X} (meas : ∀ m, MeasurableSet (E m))
    {S : Set X} {c : ℝ} (c₀ : 0 < c) (h : ∀ x ∈ S, ∀ᶠ M : ℕ in atTop, c * M ≤ ∑ m ∈ range M, (E m).indicator 1 x) :
    ∃ m, μ S ≤ .ofReal (2 / c) * μ (E m) := by
  by_contra! lt
  replace lt (m) : μ.real (E m) < c * (μ.real S / 2) := by
    have := ENNReal.toReal_strict_mono (measure_ne_top _ _) (lt m)
    rw [ENNReal.toReal_ofReal_mul _ _ (by positivity)] at this
    unfold Measure.real; field_simp at this ⊢; linarith
  have int (m) : Integrable ((E m).indicator (1 : X → ℝ)) μ := (integrable_const 1).indicator (meas m)
  let G (K) := {x | ∀ M : ℕ, K ≤ M → c * M ≤ ∑ m ∈ range M, (E m).indicator 1 x}
  have : μ S ≤ .ofReal (μ.real S / 2) := by
    grw [show S ⊆ ⋃ K, G K from fun x m => Set.mem_iUnion.2 (eventually_atTop.1 (h x m)),
      Monotone.measure_iUnion (s := G) fun _ _ l _ k M b => k M (l.trans b)]
    refine iSup_le fun K => ?_
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left (a := c * ↑(K + 1)) ?_ (by positivity))
    have := mul_meas_ge_le_integral_of_nonneg (.of_forall fun x => sum_nonneg fun m _ => Set.indicator_nonneg (by simp) x)
      (integrable_finsetSum (range (K + 1)) fun m _ => int m) (c * ↑(K + 1))
    simp only [integral_finsetSum _ fun m _ => int m, integral_indicator_one (meas _)] at this
    refine le_trans ?_ (this.trans ((sum_le_sum fun m _ => (lt m).le).trans_eq (by simp; ring)))
    exact mul_le_mul_of_nonneg_left (measureReal_mono fun x k => k _ K.le_succ) (by positivity)
  have : μ.real S ≤ _ := ENNReal.toReal_le_of_le_ofReal (by positivity) this
  linarith [pos_of_mul_pos_right (measureReal_nonneg.trans_lt (lt 0)) c₀.le]

variable {n : ℕ}

open scoped Matrix.Norms.L2Operator in
theorem spectrum_subset (U : Matrix.unitaryGroup (Fin n) ℂ) : spectrum ℂ U.1 ⊆ Metric.sphere 0 1 := spectrum.subset_circle_of_unitary U.2

theorem encard_multiset (s : Multiset ℂ) : {z | z ∈ s}.encard ≤ s.card := by
  rw [show {z | z ∈ s} = s.toFinset by ext; simp, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast s.toFinset_card_le

theorem encard_spectrum (U : Matrix (Fin n) (Fin n) ℂ) : (spectrum ℂ U).encard ≤ n := by
  rw [show spectrum ℂ U = {z | z ∈ U.charpoly.roots} by
    ext z; simp [Matrix.mem_spectrum_iff_isRoot_charpoly, U.charpoly_monic.ne_zero]]
  simpa [IsAlgClosed.card_roots_eq_natDegree] using encard_multiset U.charpoly.roots

open scoped Matrix.Norms.L2Operator in
theorem measurable_near {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {U : X → Matrix (Fin n) (Fin n) ℂ}
    (k : Continuous U) (c : ℝ) {B : Set ℂ} (count : B.Countable) : MeasurableSet {x | NearSets c (spectrum ℂ (U x)) B} := by
  have sub {O : Set ℂ} (o : IsOpen O) : Measurable fun x => spectrum ℂ (U x) ⊆ O :=
    ((upperHemicontinuous_iff_isOpen_preimage_Iic.1 (upperHemicontinuous_spectrum ℂ _) O o).preimage k).measurableSet.mem
  have := count.to_subtype
  refine (Measurable.and ?_ ?_).setOf
  · simpa only [Set.subset_def, Metric.mem_thickening_iff] using sub (Metric.isOpen_thickening (δ := c) (E := B))
  convert Measurable.forall fun b : B => .exists fun q : {q : ℚ // q < c} => (sub (Metric.isClosed_closedBall (x := b.1) (ε := q.1)).isOpen_compl).not using 2
  simp only [Subtype.forall, Subtype.exists, Set.not_subset, Set.notMem_compl_iff, Metric.mem_closedBall]
  exact forall₂_congr fun b _ => ⟨fun ⟨a, m, l⟩ => (exists_rat_btwn l).imp fun q h => ⟨h.2, a, m, h.1.le⟩, fun ⟨q, l, a, m, h⟩ => ⟨a, m, h.trans_lt l⟩⟩

theorem most_eq {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {θ : PrimePlace L → Z} (meas : Measurable θ)
    (π : Z →ₜ* Matrix.unitaryGroup (Fin n) ℂ) {B : Nat.Primes → Set ℂ} {r : ℕ} (good : ∀ᶠ p in cofinite, B p ⊆ Metric.sphere 0 1 ∧ (B p).encard ≤ r)
    (near : ∀ ε > 0, ∀ m : Nat.Primes → ℕ, (∀ p, 1 ≤ m p) → HoldsForMostPlaces D fun x => NearSets ε (spectrum ℂ (π (θ x ^ m x.1)).1) ((· ^ m x.1) '' B x.1)) :
    HoldsForMostPlaces D fun x => spectrum ℂ (π (θ x)).1 = B x.1 := fun ℓ => by
  obtain ⟨c, c₀, apart⟩ := exists_apart (n + r)
  obtain ⟨m, le⟩ := Filter.skolem.1 (good.mono fun p ⟨u, l⟩ => exists_le_measure (placesOver D p) (S := {v | spectrum ℂ (π (θ (p, v))).1 ≠ B p})
    (fun m => (meas.comp (measurable_prodMk_left (x := p))) (measurable_near (U := fun z => (π (z ^ (m + 1))).1) (by fun_prop) c
      ((Set.finite_of_encard_le_coe l).countable.image (· ^ (m + 1)))).compl) c₀ fun v ne => by
        classical
        simpa [Set.indicator_apply, spectrum.map_pow_of_pos] using
          apart _ _ (spectrum_subset _) u ((encard_spectrum _).trans (by simp)) (l.trans (by simp)) ne)
  have := ENNReal.Tendsto.const_mul (near c c₀ (m · + 1) (by simp) ℓ) (.inr (ENNReal.ofReal_ne_top (r := 2 / c)))
  rw [mul_zero] at this
  refine tendsto_nhds_bot_mono this ((eventually_primesIn le ℓ).mono fun P h => ?_)
  simp only [window_apply, Finset.mul_sum, mul_left_comm (ENNReal.ofReal (2 / c))]
  exact sum_le_sum fun p k => mul_le_mul' le_rfl (h p k)

end GaussianFoundations.Motives.Classic
end

-- Statement/Sections.lean
section
noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Filter Topology Statement
open scoped NNReal
variable {S D : Type} [SmallCategory S] [MonoidalCategory S] [SymmetricCategory S] [SmallCategory D] [Abelian D] [MonoidalCategory D]
  [Numbers D] (ι : S ⥤ D) [ι.Monoidal] {W : S} {Z : Flow} (A : Z → Subobject (ι.obj W))

section
variable {U V : S}

def IsStrict (Y : Subobject (ι.obj U)) : Prop := ∃ (G : S) (g : G ⟶ U), subobjectImage (ι.map g) ⊤ = Y

def IsStrictMap (f : ι.obj U ⟶ ι.obj V) : Prop := ∃ (G : S) (p : G ⟶ U) (q : G ⟶ V), Epi (ι.map p) ∧ ι.map p ≫ f = ι.map q

def tensorSubobject (Y : Subobject (ι.obj U)) (V : S) : Subobject (ι.obj (U ⊗ V)) := imageSubobject (Y.arrow ▷ ι.obj V ≫ μ ι U V)

def whisker (T : S) (f : ι.obj U ⟶ ι.obj V) : ι.obj (T ⊗ U) ⟶ ι.obj (T ⊗ V) := δ ι T U ≫ ι.obj T ◁ f ≫ μ ι T V

end

structure IsStep {E : D} (Y' Y : Subobject E) (a : ℝ) (X : Subobject E) : Prop where
  subbundles : IsSubbundle Y' ∧ IsSubbundle X ∧ IsSubbundle Y
  between : Y' ≤ X ∧ X ≤ Y
  above : ∀ᵐ s ∂Statement.slopes (modulo X Y'), a ≤ s
  below : ∀ᵐ s ∂Statement.slopes (modulo Y X), s < a

inductive Regular : ∀ {U : S}, Subobject (ι.obj U) → Prop
  | code (z) : Regular (A z)
  | strict {U} {Y : Subobject (ι.obj U)} : IsStrict ι Y → Regular Y
  | inf {U} {X Y : Subobject (ι.obj U)} : Regular X → Regular Y → Regular (X ⊓ Y)
  | cyl {U} {Y : Subobject (ι.obj U)} (V) : Regular Y → Regular (tensorSubobject ι Y V)
  | img {U V Y} {f : ι.obj U ⟶ ι.obj V} : IsStrictMap ι f → Regular Y → Regular (subobjectImage f Y)
  | preimg {U V Y} {f : ι.obj U ⟶ ι.obj V} : IsStrictMap ι f → Regular Y → Regular (preimg f Y)
  | limit {U} {Y : Subobject (ι.obj U)} (Q : ℕ → S) (X : ∀ n, Subobject (ι.obj (U ⊗ Q n))) : (∀ n, rank (ι.obj (Q n)) = 1) →
    (∀ n, Regular (X n)) → Tendsto (fun n => distance (X n) (tensorSubobject ι Y (Q n))) atTop (𝓝 0) → Regular Y
  | step {U a} {Y' Y X : Subobject (ι.obj U)} : Regular Y' → Regular Y → IsStep Y' Y a X → Regular X

def IsSheaf {V : S} (F : Subobject (ι.obj V)) : Prop :=
  ∃ (U : S) (f : ι.obj U ⟶ ι.obj V) (Y : _), IsStrictMap ι f ∧ Regular ι A Y ∧ IsSubbundle Y ∧ subobjectImage f Y = F

structure SectionSpaces where
  T : ℝ≥0 ⥤ S
  increasing {w w'} (h : w ⟶ w') : Mono (ι.map (T.map h))
  rank_T (w) : rank (ι.obj (T.obj w)) = w
  Γ (w : ℝ≥0) {U : S} (F : Subobject (ι.obj U)) (X : Subobject (ι.obj (T.obj w ⊗ U))) : Prop
  exists_Γ {U} {F : Subobject (ι.obj U)} : IsSheaf ι A F → ∃ Q, rank (ι.obj Q) = 1 ∧ ∀ w, ∃ X, Γ w (tensorSubobject ι F Q) X ∧
    let X₁ := subobjectImage (ι.map (α_ _ _ Q).hom) (tensorSubobject ι X Q)
    subobjectImage (ι.map (T.obj w ◁ ((α_ U Q Q).hom ≫ U ◁ (β_ Q Q).hom ≫ (α_ U Q Q).inv))) X₁ = X₁
  strict {w U F X} : Γ w (U := U) F X → IsStrict ι X
  mono {w U F G X Y} : Γ w (U := U) F X → Γ w G Y → F ≤ G → X ≤ Y
  inf {w U F G X Y} : Γ w (U := U) F X → Γ w G Y → Γ w (F ⊓ G) (X ⊓ Y)
  preimage {w U V F X} {f : ι.obj U ⟶ ι.obj V} : IsStrictMap ι f → Γ w F X → Γ w (preimg f F) (preimg (whisker ι _ f) X)
  product {w U F X} (V) : Γ w (U := U) F X → Γ w (tensorSubobject ι F V) (subobjectImage (ι.map (α_ _ U V).hom) (tensorSubobject ι X V))
  constant {U} {Y : Subobject (ι.obj U)} (w) : IsStrict ι Y → Γ w Y (subobjectImage (ι.map (β_ U _).hom) (tensorSubobject ι Y (T.obj w)))
  width {w w' U F X} (h : w ⟶ w') : Γ w' F X → Γ w F (preimg (ι.map (T.map h ▷ U)) X)
  riemann_roch {w U F X} : Γ w (U := U) F X → rank (X : D) = h₀ (F : D) w
  generation {w w' U V F X} {f : ι.obj U ⟶ ι.obj V} (h : w ⟶ w') : IsStrictMap ι f → Γ w' F X →
    ((w' : ℝ) - w) * rank (subobjectImage f F : D) - rank (modulo (subobjectImage (whisker ι _ f) X) (subobjectImage (ι.map (T.map h ▷ V)) ⊤)) ∈ Set.Icc 0 (h₁ (F : D) w)
  exactness {w U V F X Y} {f : ι.obj U ⟶ ι.obj V} : IsStrictMap ι f → Γ w F X → Γ w (subobjectImage f F) Y →
    rank (modulo Y (subobjectImage (whisker ι _ f) X)) ≤ h₁ ((F ⊓ preimg f ⊥ : Subobject _) : D) w

inductive Expression : ∀ {U : S}, (Z → Subobject (ι.obj U)) → Prop
  | code (z) : Expression fun u => A (z * u)
  | strict {U} {Y : Subobject (ι.obj U)} : IsStrict ι Y → Expression fun _ => Y
  | inf {U} {X Y : Z → Subobject (ι.obj U)} : Expression X → Expression Y → Expression fun u => X u ⊓ Y u
  | cyl {U} {Y : Z → Subobject (ι.obj U)} (V) : Expression Y → Expression fun u => tensorSubobject ι (Y u) V
  | img {U V Y} {f : ι.obj U ⟶ ι.obj V} : IsStrictMap ι f → Expression Y → Expression fun u => subobjectImage f (Y u)
  | preimg {U V Y} {f : ι.obj U ⟶ ι.obj V} : IsStrictMap ι f → Expression Y → Expression fun u => preimg f (Y u)

structure Kernels (T : ℝ≥0 ⥤ S) where
  K (ψ : Z → ℝ) (w : ℝ≥0) (n : ℕ) : Subobject (ι.obj (T.obj w))
  cauchy {ψ} (w) : IsProfile ψ → Tendsto (fun n : ℕ × ℕ => distance (K ψ w n.1) (K ψ w n.2)) atTop (𝓝 0)
  algebraic {ψ} (w) : IsProfile ψ → ∀ ε > 0, ∃ Q X, rank (ι.obj Q) = 1 ∧ Expression ι A X ∧
    ∀ u, ∀ᶠ n in atTop, distance (X u) (tensorSubobject ι (K (fun z => ψ (z * u⁻¹)) w n) Q) < ε
  rank_K {ψ} (w) : IsProfile ψ → Tendsto (fun n => rank (K ψ w n : D)) atTop (𝓝 (max (w - ∫ z, ψ z) 0))
  sup {ψ φ} (w) : IsProfile ψ → IsProfile φ → Tendsto (fun n => distance (K (ψ ⊔ φ) w n) (K ψ w n ⊓ K φ w n)) atTop (𝓝 0)
  width {ψ w w'} (h : w ⟶ w') : IsProfile ψ → Tendsto (fun n => distance (K ψ w n) (preimg (ι.map (T.map h)) (K ψ w' n))) atTop (𝓝 0)

variable {ι A} in
structure Kernels.IsBump {T} (κ : Kernels ι A T) (ψ : Z → ℝ) : Prop extends IsProfile ψ where
  continuous : Continuous ψ
  mass_pos : 0 < ∫ z, ψ z
  balanced : ∫ z, Z.exp z * ψ z = ∫ z, ψ z
  height_le : ∃ c, ∀ h > 0, ∀ u w, ∃ Y, IsSubbundle Y ∧ Tendsto (fun n => distance (κ.K (fun z => h * ψ (z * u⁻¹)) w n) Y) atTop (𝓝 0) ∧
    Statement.height Y ≤ h * Z.exp u * ((∫ z, ψ z) * w + c * h)

end GaussianFoundations.Cat
end
end

-- Statement/MainTheorems.lean
section
noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Filter Topology Statement
variable {Z : Flow}

structure Family (Z : Flow) where
  C : Type
  [category : SmallCategory C]
  [abelian : Abelian C]
  [monoidal : MonoidalCategory C]
  [symmetric : SymmetricCategory C]
  [numbers : Numbers C]
  [rules : Statement.Rules C]
  W : C
  constant : IsConstant W
  A : Z → Subobject W

namespace Family
instance fgx710_1 : FoundationFieldType (@category) := @category
instance fgx710_2 : FoundationFieldType (@abelian) := @abelian
instance fgx710_3 : FoundationFieldType (@monoidal) := @monoidal
instance fgx710_4 : FoundationFieldType (@symmetric) := @symmetric
instance fgx710_5 : FoundationFieldType (@numbers) := @numbers
instance fgx710_6 : FoundationFieldType (@rules) := @rules
variable (F : Family Z)

structure IsAnyCode (π : AnyPrimes Z) (τ : Twists F.C π.P) : Prop where
  rank_one : rank F.W = 1
  subbundle (z) : IsSubbundle (F.A z)
  rank_eq (z) : rank (F.A z : F.C) = rank (F.A 1 : F.C)
  continuous : ∀ ε > 0, ∃ δ > 0, ∀ z z', dist z z' < δ → distance (F.A z) (F.A z') < ε
  height_le : ∃ c, ∀ z, Statement.height (F.A z) ≤ c * Z.exp z
  congruent : ∀ ε > 0, ∃ h > 0, ∀ᶠ p in cofinite, ∀ z, τ.distance p (h * Z.exp z * Z.pos (π.cls p)) (F.A (z * π.cls p)) (F.A z) ≤ ε
  le_height : ∃ c > 0, ∀ z X, IsSubbundle X → distance X (F.A z) < c → c * Z.exp z ≤ Statement.height X

abbrev copies : ConstSeq fun _ => F.C := ⟨fun _ => F.W, fun _ => F.constant, _, .of_forall fun _ => le_rfl⟩

structure RescaledLimit where
  ξ : ℕ → ℝ
  Λ : LimitCategory (fun _ => F.C) ξ
  constant : IsConstant (Λ.strict.obj F.copies)
  A : Z → Subobject (Λ.strict.obj F.copies)
  subbundle (z) : IsSubbundle (A z)
  to_A (z) : Λ.HasSubobjectLimit (fun n => F.A (z * Z.real (ξ n))) (A z)

abbrev RescaledLimit.family {F : Family Z} (G : F.RescaledLimit) : Family Z := { C := G.Λ.D, W := _, constant := G.constant, A := G.A }

end Family

def LimitsExist : Prop := ∀ (C : ℕ → Type) [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] [∀ n, MonoidalCategory (C n)]
  [∀ n, SymmetricCategory (C n)] [∀ n, Numbers (C n)] [∀ n, Statement.Rules (C n)] (ξ : ℕ → ℝ), Nonempty (LimitCategory C ξ)

def LimitsAreCodes : Prop := ∀ (Z : Flow) (F : Family Z) (G : F.RescaledLimit),
  (∀ π τ, F.IsAnyCode π τ → ∃ τ', G.Λ.TwistsTo (fun _ => τ) τ' ∧ G.family.IsAnyCode π τ') ∧
    ∀ π τ, IsCode π τ F.A → ∃ τ', G.Λ.TwistsTo (fun _ => τ) τ' ∧ IsCode π τ' G.A ∧
      (IsLipschitz π τ F.A → IsLipschitz π τ' G.A) ∧ (IsFaithful F.A → IsFaithful G.A)

def CodeHasRescaledLimitWithSections : Prop := ∀ (Z : Flow) (π : AnyPrimes Z) (F : Family Z) (τ : Twists F.C π.P), F.IsAnyCode π τ →
  ∃ (G : F.RescaledLimit) (H : G.family.RescaledLimit), Nonempty (SectionSpaces H.Λ.strict H.A)

def TheoremB : Prop := ∀ (Z : Flow) [IsMulCommutative Z] (π : Primes Z) (F : Family Z) (τ : Twists F.C π.P),
  Z.Lie → π.Independent → IsCode π τ F.A → IsLipschitz π τ F.A → IsFaithful F.A →
    ∃ (G : F.RescaledLimit) (H : G.family.RescaledLimit) (σ : SectionSpaces H.Λ.strict H.A) (κ : Kernels H.Λ.strict H.A σ.T),
      (∀ V ∈ 𝓝 (1 : Z), ∃ ψ, κ.IsBump ψ ∧ tsupport ψ ⊆ V) ∧ ∀ ψ, κ.IsBump ψ → π.Weil ψ

end GaussianFoundations.Cat
end
end

-- SlidingFunctions/Digits/Variables.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag hiding round
open GaussianFoundations.Motives Set Function MeasureTheory ProbabilityTheory
export GaussianFoundations.Motives.Digit (lead)
variable {L : Lin} [World L] {ℓ N n m : ℕ} {I A α β : Type}

theorem nonempty_digits (L : Lin) [World L] [HasReadings L] (ℓ : ℕ) [Fact (1 < ℓ)] : Nonempty (Digits L ℓ) :=
  let ⟨R, e⟩ := HasReadings.sited (L := L) ℓ Digit; ⟨R, e⟩

def pull (γ : Gate I A) (x : I → A) : I → A := γ⁻¹.1 x

@[simp] theorem pull_one (x : I → A) : pull 1 x = x := rfl
@[simp] theorem pull_mul (γ δ : Gate I A) (x) : pull (γ * δ) x = pull δ (pull γ x) := rfl
theorem pull_inv (γ : Gate I A) (x) : pull γ⁻¹ x = γ.1 x := rfl
@[simp] theorem pull_inv_pull (γ : Gate I A) (x) : pull γ⁻¹ (pull γ x) = x := γ.1.apply_symm_apply x
@[simp] theorem pull_pull_inv (γ : Gate I A) (x) : pull γ (pull γ⁻¹ x) = x := γ.1.symm_apply_apply x
theorem gate_ext {γ δ : Gate I A} (h : ∀ x, pull γ x = pull δ x) : γ = δ := inv_injective (Subtype.ext (Equiv.ext h))

namespace Digits
variable (R : Digits L ℓ) {S T : Set Digit} {k : State ℓ → α} {γ : Gate Digit (Fin ℓ)} {y : L.SubspaceFlag}

def readings : Readings L ℓ Digit :=
  ⟨R.toCharts, R.entropic, R.site, fun γ c => image_univ ▸ R.on_flags ⟨γ, c, γ.2.choose_spec.2.mono (subset_univ _), subset_univ _, rfl⟩,
    fun S => ⟨1, R.site '' S, fun _ m => by simpa using R.on_flags m,
      fun _ m t => by simpa using On.mono (R.on_flags m t) (image_compl_subset R.site.injective)⟩⟩

@[simp] theorem readings_toCharts : R.readings.toCharts = R.toCharts := rfl

theorem disjoint_sites (d : Disjoint S T) : Disjoint (R.site '' S) (R.site '' T) := (disjoint_image_iff R.site.injective).2 d

theorem factors (d : Disjoint S T) : Factors (fun X : L.Sub Unit => On (R.site '' S) X) fun X => On (R.site '' T) X :=
  factors_on (R.disjoint_sites d)

theorem gate_eq_self (g : GateOn T γ.1) (h : y.In (On (R.site '' S) ·)) (d : Disjoint S T) : R.gate γ • y = y :=
  Aut.smul_flag_eq_self (R.on_gate g) fun t => On.mono (h t) (R.disjoint_sites d).subset_compl_right

variable [Fact (1 < ℓ)]

theorem on_flag (r : Reads k n) (d : DependsOn k S) : (R.flag k).In (On (R.site '' S) ·) := R.on_of (R.of_flag r d)

theorem digits_lemma1 (r : Reads k n) (γ) : R.gate γ • R.flag k = R.flag fun x => k (pull γ x) := R.gate_smul_flag_of_reads r γ

end Digits

theorem lead_add_toAddCircle {q : ℕ} [NeZero q] (t : UnitAddCircle) (j : ZMod q) : lead q (t + j.toAddCircle) = lead q t + j := by
  induction t using QuotientAddGroup.induction_on
  rw [ZMod.toAddCircle_apply, ← AddCircle.coe_add, Motives.Digit.lead_coe, Motives.Digit.lead_coe, mul_add, mul_div_cancel₀ _ (NeZero.ne _),
    Int.floor_add_natCast]
  simp

@[simp] theorem lead_zero (q : ℕ) : lead q 0 = 0 := by simpa using Motives.Digit.lead_coe q 0

@[simp] theorem lead_toAddCircle {q : ℕ} [NeZero q] (j : ZMod q) : lead q j.toAddCircle = j := by simpa using lead_add_toAddCircle 0 j

theorem exists_carry {q K : ℕ} {s t : UnitAddCircle} (h : q * dist s t ≤ K) : ∃ e : ℤ, |e| ≤ K ∧ lead q s = lead q t + e := by
  obtain ⟨d, rfl, e⟩ : ∃ d : ℝ, s = t + d ∧ dist s t = |d| := by
    obtain ⟨d, e⟩ := QuotientAddGroup.mk_surjective (s - t)
    exact ⟨d - round d, by simp [e, (AddCircle.coe_eq_zero_iff (1 : ℝ) (x := round d)).2 (by simp)],
      by rw [dist_eq_norm, ← e, UnitAddCircle.norm_eq]⟩
  induction t using QuotientAddGroup.induction_on with | _ t
  have b : |q * d| ≤ K := by rwa [abs_mul, Nat.abs_cast, ← e]
  refine ⟨⌊q * (t + d)⌋ - ⌊q * t⌋, ?_, by rw [← AddCircle.coe_add, Motives.Digit.lead_coe, Motives.Digit.lead_coe]; simp⟩
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add', ← Int.floor_add_natCast, ← Int.floor_add_natCast]
  constructor <;> apply Int.floor_mono <;> linarith [abs_le.1 b]

section
variable [Fact (1 < ℓ)]

theorem reads_const (a : α) : Reads (fun _ : I → Fin ℓ => a) 0 := ⟨.const _, by simp⟩

@[simp] theorem flag_const (R : Charts L ℓ I) (a : α) : R.flag (fun _ => a) = 0 := by simpa using R.norm_flag (reads_const a)

theorem reads_of_gates [AddCommGroup β] [Fintype β] {k : (I → Fin ℓ) → α} {a : (I → Fin ℓ) → β} (r : Reads k n) (f : Finitary a)
    (card : Fintype.card β = ℓ ^ m) (h : ∀ v, ∃ γ : Gate I (Fin ℓ), ∀ ω, k (γ.1 ω) = k ω ∧ a (γ.1 ω) = a ω + v) :
    Reads (fun ω => (k ω, a ω)) (n + m) := by
  have F := r.finitary.pair f
  refine ⟨F, fun o => ?_⟩
  let P j := unif.real {ω | (k ω, a ω) = (k o, j)}
  have c j : P j = P 0 := let ⟨γ, e⟩ := h j; by simpa [P, e] using (unif_real_comp_gate (F.map (· = (k o, j))) γ).symm
  have s : ∑ j, P j = unif.real {ω | k ω = k o} := by
    rw [← measureReal_iUnion_fintype (fun i j n => by simp +contextual [onFun, disjoint_left, n]) fun j => (F.map (· = (k o, j))).measurableSet]
    congr; ext; simp
  refine (c _).trans ?_
  rw [pow_add, ← r.fibre o, ← s]; simp [c, card, field, NeZero.ne]

end

variable {k : State ℓ → α} {k' : State ℓ → β} {x f : State ℓ → UnitAddCircle}

namespace VariesOn
variable (h : VariesOn N k x)
include h

theorem of_factors (e : k'.FactorsThrough k) : VariesOn N k' x := ⟨h.1, h.2, h.3.imp fun _ h ω => ⟨e (h ω).1, (h ω).2⟩⟩
theorem isVariable : IsVariable N x := h.of_factors fun _ _ _ => rfl

theorem add (F : Finitary f) (e : f.FactorsThrough k) : VariesOn N k fun ω => x ω + f ω :=
  ⟨h.1, (h.2.pair F).map fun a => a.1 + a.2, h.3.imp fun _ h ω => ⟨(h ω).1, by simp [h, e (h ω).1, add_right_comm]⟩⟩

theorem comp (δ : Gate Digit (Fin ℓ)) : VariesOn N (fun ω => k (δ.1 ω)) fun ω => x (δ.1 ω) :=
  let ⟨γ, e⟩ := h.3; ⟨h.1, h.2.gate δ, δ⁻¹ * γ * δ, by simp [e]⟩

theorem neg : VariesOn N k fun ω => -x ω := by
  obtain ⟨γ, e⟩ := h.3
  exact ⟨h.1, h.2.map _, γ⁻¹, γ.1.surjective.forall.2 (by simp [e])⟩

variable [Fact (1 < ℓ)]

theorem exists_gate (j : ZMod (ℓ ^ N)) : ∃ γ : Gate Digit (Fin ℓ), ∀ ω, k (γ.1 ω) = k ω ∧ x (γ.1 ω) = x ω + j.toAddCircle := by
  obtain ⟨j, rfl⟩ := ZMod.natCast_zmod_surjective j
  obtain ⟨γ, e⟩ := h.3
  simp only [ZMod.toAddCircle_natCast]
  induction j with
  | zero => exact ⟨1, by simp⟩
  | succ j ih => obtain ⟨δ, d⟩ := ih; exact ⟨γ * δ, by simp [e, d, add_div, add_assoc]⟩

theorem mono (p : 0 < m) (l : m ≤ N) : VariesOn m k x := by
  refine ⟨p, h.2, ?_⟩
  obtain ⟨a, rfl⟩ := exists_add_of_le l
  convert h.exists_gate (ℓ ^ a : ℕ)
  rw [ZMod.toAddCircle_natCast]; congr 1; simp [pow_add, field, NeZero.ne]

theorem reads (r : Reads k n) : Reads (fun ω => (k ω, lead (ℓ ^ N) (x ω))) (n + N) :=
  reads_of_gates r (h.2.map _) (by simp) fun j => (h.exists_gate j).imp fun _ e => by simp [e, lead_add_toAddCircle]

theorem reads_lead : Reads (fun ω => lead (ℓ ^ N) (x ω)) N := by simpa using (h.isVariable.reads (reads_const _)).congr (by simp)

theorem flag (R : Charts L ℓ Digit) (r : Reads k n) :
    (R.flag fun ω => (k ω, lead (ℓ ^ N) (x ω))) = R.flag k + (R.flag fun ω => lead (ℓ ^ N) (x ω)) ∧
      pair (R.flag k) (R.flag fun ω => lead (ℓ ^ N) (x ω)) = 0 :=
  R.flag_indep r h.reads_lead (h.reads r)

theorem apart (F : Finitary k) {S : Set Digit} (s : DependsOn k S) (d : DependsOn x S) (d' : DependsOn k' Sᶜ) :
    VariesOn N (fun ω => (k' ω, k ω)) x := by
  obtain ⟨T, u, d⟩ := (F.pair h.2).exists_subset (dependsOn_pair s d)
  obtain ⟨δ, e⟩ := h.3
  obtain ⟨γ, g, e⟩ := exists_gateOn_of_exists_gate (γ := δ) d (dependsOn_map d fun a => (a.1, a.2 + ↑((ℓ : ℝ) ^ N)⁻¹)) (by simp [e])
  exact ⟨h.1, h.2, γ, by simpa [g.fix d' (disjoint_compl_left.mono_right u)] using e⟩

end VariesOn

theorem variesOn_iff [Fact (1 < ℓ)] (h : Finitary k) : VariesOn N k x ↔
    0 < N ∧ Finitary x ∧ ∀ a, unif.real {ω | (k ω, x ω) = a} = unif.real {ω | (k ω, x ω + ↑((ℓ : ℝ) ^ N)⁻¹) = a} := by
  refine ⟨fun ⟨p, f, γ, e⟩ => ⟨p, f, fun a => by simpa only [e] using (unif_real_comp_gate ((h.pair f).map (· = a)) γ).symm⟩, fun ⟨p, f, e⟩ => ⟨p, f, ?_⟩⟩
  obtain ⟨T, d⟩ := h.pair f
  exact (exists_gate_of_law_eq d (dependsOn_map d fun a => (a.1, a.2 + ↑((ℓ : ℝ) ^ N)⁻¹)) e).imp fun _ h => by simpa using h.2

namespace Lead
variable {R : Digits L ℓ} (c : Lead R)

theorem digits_lemma1 (N γ x) : R.gate γ • c.flag N x = c.flag N fun ω => x (pull γ ω) := c.gate N γ x

theorem norm_le (N x) : ‖c.flag N x‖ ≤ 1 := by
  have h := c.moment N x .sq
  have v := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at v
  rw [← cost_differenceMean_zero _ (φ := (· ^ 2)) (by fun_prop), cost_diffMean_sq, ← ofReal_integral_eq_lintegral_ofReal (f := fun t : ℝ => t ^ 2)
    (memLp_id_gaussianReal 2).integrable_sq (.of_forall sq_nonneg)] at h
  simp only [id] at v
  rw [v, ENNReal.ofReal_le_ofReal_iff (by simp)] at h
  exact le_of_abs_le (by simpa using h)

end GaussianFoundations.SlidingFunctions.Lead
end
end

-- SlidingFunctions/Digits/Carries.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Set Function MeasureTheory Real
variable {L : Lin} [World L] {ℓ N n n' a : ℕ} [l : Fact (1 < ℓ)] {I α β : Type} {m ε : ℝ}

section
variable {k : (I → Fin ℓ) → α} {k' : (I → Fin ℓ) → β}

theorem condEntropy_swap (h : Reads k n) (h' : Reads k' n') : condEntropy k' k = condEntropy k k' + (n' - n) := by
  have f := h.1.pair h'.1
  have o : (1 : ℝ) < ℓ := mod_cast l.out
  have i := (f.map fun v => logb (Fintype.card (Fin ℓ)) (unif.real {y | k' y = v.2} / unif.real {y | k y = v.1 ∧ k' y = v.2})).integrable
  refine .trans (integral_congr_ae (.of_forall fun x => ?_)) ((integral_add i (integrable_const (n' - n : ℝ))).trans (by simp [condEntropy]))
  have p := f.unif_pos x
  simp only [Prod.mk.injEq] at p
  simp only [h.fibre, h'.fibre, and_comm (a := k' _ = _), Fintype.card_fin]
  rw [logb_div (by positivity) p.ne', logb_div (by positivity) p.ne']; simp [logb_pow, o]; ring

theorem condEntropy_le_of_list (h : Reads k n) (h' : Finitary k') (F : β → Finset α) (o : 1 ≤ m) (card : ∀ b, (F b).card ≤ m)
    (rare : unif.real {x | k x ∉ F (k' x)} ≤ ε) : condEntropy k k' ≤ logb ℓ m + 1 + ε * n := by
  classical
  have two : (2 : ℝ) ≤ ℓ := mod_cast l.out
  have := h.1.finite_range.fintype
  have e b : F b ↪ Fin ⌊m⌋₊ := (Embedding.nonempty_of_card_le (by simpa using Nat.le_floor (card b))).some
  let g (u : range k) (b : β) : Fin ⌊m⌋₊ ⊕ range k := if q : u.1 ∈ F b then .inl (e b ⟨_, q⟩) else .inr u
  have inj u v b : g u b = g v b ↔ u = v := by by_cases p : u.1 ∈ F b <;> by_cases q : v.1 ∈ F b <;> simp [g, p, q] <;> grind
  have f := h.1.pair h'
  have G := condEntropy_le (a := fun x => g ⟨k x, x, rfl⟩ (k' x)) (f.of_factors fun x y e => by simp_all) h'
    (w := Sum.elim (fun _ => (2 * m)⁻¹) fun _ => (2 * m * ℓ ^ n)⁻¹) (by rintro (_ | _) <;> dsimp <;> positivity)
  have M := (f.map fun v => v.1 ∉ F v.2).measurableSet
  rw [integral_congr_ae (g := fun x => -log (2 * m) - {x | k x ∉ F (k' x)}.indicator (fun _ => n * log ℓ) x) (.of_forall fun x => by
    by_cases q : k x ∈ F (k' x) <;> simp [-mul_inv_rev, g, q]
    rw [log_mul (by positivity) (by positivity), log_pow]; ring), integral_sub (by simp) ((integrable_const _).indicator M),
    integral_indicator_const _ M] at G
  refine le_trans (le_of_eq ?_) (G.trans ?_)
  · simp only [condEntropy]; congr! 7; exact and_congr_left fun e => by rw [e, inj, Subtype.ext_iff]
  have p : 0 < log ℓ := log_pos (by linarith)
  have c : Fintype.card (range k) = ℓ ^ n := by simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using h.card_range
  have u : ⌊m⌋₊ * (2 * m)⁻¹ ≤ 2⁻¹ := by grw [Nat.floor_le (by positivity)]; field_simp; rfl
  have v : ℓ ^ n * (2 * m * ℓ ^ n)⁻¹ ≤ 2⁻¹ := by field_simp; exact o
  rw [Fintype.card_fin, div_le_iff₀ p, add_mul, add_mul, logb, div_mul_cancel₀ _ p.ne', log_mul two_ne_zero (by positivity)]
  simp [-mul_inv_rev, -Fintype.card_ofFinset, c]
  linarith [log_le_log two_pos two, mul_le_mul_of_nonneg_right rare (by positivity : 0 ≤ n * log ℓ)]

end

namespace Digits
variable (R : Digits L ℓ) {k : State ℓ → α} {k' : State ℓ → β} {x x' : State ℓ → UnitAddCircle}

theorem d2_flag_le_of_list (h : Reads k n) (h' : Reads k' n') (F : β → Finset α) (o : 1 ≤ m) (card : ∀ b, (F b).card ≤ m)
    (rare : unif.real {x | k x ∉ F (k' x)} ≤ ε) : d2 (R.flag k) (R.flag k') ≤ 2 * √(logb ℓ m + 1 + ε * n + (n' - n : ℕ)) := by
  have b := condEntropy_le_of_list h h'.1 F o card rare
  have : (n' : ℝ) ≤ (n' - n : ℕ) + n := mod_cast le_tsub_add
  grw [R.entropic h h', condEntropy_swap h h', two_mul]
  gcongr √?_ + √?_ <;> linarith [(n' - n).cast_nonneg (α := ℝ)]

theorem d2_flag_le_of_carry {B : Type} {e : State ℓ → B} (h : Reads k n) (h' : Reads k' n) {E : Finset B} (mem : ∀ x, e x ∈ E)
    (f : ∀ x y, k' x = k' y → e x = e y → k x = k y) : d2 (R.flag k) (R.flag k') ≤ 2 * √(logb ℓ E.card + 1) := by
  classical
  have q x : ∃ a ∈ E, k (invFun (fun x => (k' x, e x)) (k' x, a)) = k x :=
    have := Prod.ext_iff.1 (invFun_eq (f := fun x => (k' x, e x)) ⟨x, rfl⟩); ⟨e x, mem x, f _ _ this.1 this.2⟩
  simpa using R.d2_flag_le_of_list (m := E.card) (ε := 0) h h' (fun b => E.image fun a => k (invFun (fun x => (k' x, e x)) (b, a)))
    (mod_cast Finset.card_pos.2 ⟨_, mem 0⟩) (fun _ => mod_cast Finset.card_image_le) (by simp only [Finset.mem_image, q]; simp)

theorem d2_lead_le (h : IsVariable N x) (h' : IsVariable N x') (rare : unif.real {ω | ℓ ^ a / ℓ ^ N < dist (x ω) (x' ω)} ≤ ε) :
    d2 (R.flag fun ω => lead (ℓ ^ N) (x ω)) (R.flag fun ω => lead (ℓ ^ N) (x' ω)) ≤ 2 * √(a + 3 + ε * N) := by
  have two : (2 : ℝ) ≤ ℓ := mod_cast l.out
  have o : (1 : ℝ) < ℓ := by linarith
  refine (R.d2_flag_le_of_list (m := ℓ ^ (a + 2)) (ε := ε) h.reads_lead h'.reads_lead
    (fun b => (Finset.Icc (-(ℓ ^ a : ℕ) : ℤ) (ℓ ^ a : ℕ)).image fun e : ℤ => b + e) (one_le_pow₀ o.le) (fun b => ?_)
    (le_trans (measureReal_mono fun ω => ?_) rare)).trans_eq (by simp [logb_pow, o]; ring_nf)
  · grw [Finset.card_image_le, Int.card_Icc, show (((ℓ ^ a : ℕ) : ℤ) + 1 - -(ℓ ^ a : ℕ)).toNat = 2 * ℓ ^ a + 1 by omega, pow_add]
    push_cast; nlinarith [one_le_pow₀ (n := a) o.le, pow_le_pow_left₀ two_pos.le two 2]
  · simp only [mem_ofPred_eq]; contrapose!; intro d
    obtain ⟨e, b, q⟩ := exists_carry (q := ℓ ^ N) (K := ℓ ^ a) (s := x ω) (t := x' ω) (by push_cast; rwa [← le_div_iff₀' (by positivity)])
    exact Finset.mem_image.2 ⟨e, Finset.mem_Icc.2 (abs_le.1 b), q.symm⟩

end Digits

namespace Lead
variable {R : Digits L ℓ} (c : Lead R) {x x' : State ℓ → UnitAddCircle}

omit l in
theorem d2_le_of_lead {y : L.SubspaceFlag} (h : IsVariable N x) (e : d2 (R.flag fun ω => lead (ℓ ^ N) (x ω)) y ≤ ε) :
    d2 (c.flag N x) ((√N)⁻¹ • y) ≤ (c.C + ε) / √N := by
  grw [d2_triangle _ ((√N)⁻¹ • R.flag fun ω => lead (ℓ ^ N) (x ω)), c.near h, d2_smul _ _ (by positivity), e, inv_mul_eq_div, add_div]

theorem d2_le_of_rare_carry (h : IsVariable N x) (h' : IsVariable N x') (rare : unif.real {ω | ℓ ^ a / ℓ ^ N < dist (x ω) (x' ω)} ≤ ε) :
    d2 (c.flag N x) (c.flag N x') ≤ 2 * √ε + 2 * (c.C + √(a + 3)) / √N := by
  have p : 0 ≤ ε := measureReal_nonneg.trans rare
  have := h.pos
  have s : √(a + 3 + ε * N) ≤ √(a + 3) + √ε * √N := by
    rw [sqrt_le_left (by positivity), add_sq', mul_pow, sq_sqrt (by positivity), sq_sqrt p, sq_sqrt (by positivity)]
    exact le_add_of_nonneg_right (by positivity)
  grw [d2_triangle _ ((√N)⁻¹ • R.flag fun ω => lead (ℓ ^ N) (x' ω)), c.d2_le_of_lead h (R.d2_lead_le h h' rare), d2_comm, c.near h', s]
  apply le_of_eq; field_simp; ring

theorem d2_le_of_carry (h : IsVariable N x) (h' : IsVariable N x') (e : ∀ ω, dist (x ω) (x' ω) ≤ ℓ ^ a / ℓ ^ N) :
    d2 (c.flag N x) (c.flag N x') ≤ 2 * (c.C + √(a + 3)) / √N := by
  simpa using c.d2_le_of_rare_carry (ε := 0) (a := a) h h' (by simp [(e _).not_gt])

theorem d2_le_of_rare (h : IsVariable N x) (h' : IsVariable N x') {E : Set (State ℓ)} (rare : unif.real E ≤ ε)
    (e : ∀ ω ∉ E, dist (x ω) (x' ω) ≤ ((ℓ : ℝ) ^ N)⁻¹) : d2 (c.flag N x) (c.flag N x') ≤ 2 * √ε + (2 * c.C + 4) / √N := by
  grw [c.d2_le_of_rare_carry (a := 0) h h' (le_trans (measureReal_mono fun ω => by simpa using mt (e ω)) rare),
    show √((0 : ℕ) + 3) ≤ 2 by rw [sqrt_le_left] <;> norm_num]
  apply le_of_eq; ring

theorem d2_add_known (h : VariesOn N x' x) (h' : IsVariable N x') :
    d2 (c.flag N (fun ω => x ω + x' ω) + c.flag N x') (c.flag N x + c.flag N x') ≤ (4 * c.C + 4) / √N := by
  let k ω := lead (ℓ ^ N) (x' ω)
  have u : VariesOn N k x := h.of_factors fun _ _ e => by simp [k, e]
  have v := u.add (f := fun ω => (k ω).toAddCircle) (h'.reads_lead.1.map _) fun _ _ e => by simp [e]
  have w := (h.add h'.2 .rfl).isVariable
  have e : R.flag (fun ω => lead (ℓ ^ N) (x ω + (k ω).toAddCircle)) + R.flag k = R.flag (fun ω => lead (ℓ ^ N) (x ω)) + R.flag k := by
    rw [add_comm, ← (v.flag _ h'.reads_lead).1, add_comm, ← (u.flag _ h'.reads_lead).1]
    exact R.flag_congr (by simp +contextual [lead_add_toAddCircle])
  have near (t : UnitAddCircle) : dist t (lead (ℓ ^ N) t).toAddCircle ≤ ((ℓ : ℝ) ^ N)⁻¹ := by
    induction t using QuotientAddGroup.induction_on with | _ t
    have p : (0 : ℝ) < ℓ ^ N := mod_cast NeZero.pos _
    grw [Motives.Digit.lead_coe, ZMod.toAddCircle_intCast, dist_eq_norm, ← AddCircle.coe_sub, QuotientAddGroup.norm_mk_le_norm, Nat.cast_pow,
      sub_div' p.ne', mul_comm, Int.self_sub_floor, norm_div, norm_eq_abs, Int.abs_fract, Int.fract_lt_one]
    simp
  have d := c.d2_le_of_lead w (R.d2_lead_le (a := 0) (ε := 0) w v.isVariable (by simp [k, (near _).not_gt]))
  grw [d2_triangle _ ((√N)⁻¹ • (R.flag (fun ω => lead (ℓ ^ N) (x ω)) + R.flag k)), d2_comm (_ • _)]
  nth_rw 1 [← e]
  grw [Flag.smul_add _ _ (by positivity), Flag.smul_add _ _ (by positivity), d2_add_add_le, d2_add_add_le, d, c.near h', c.near h.isVariable,
    show √((0 : ℕ) + 3 + 0 * N) ≤ 2 by rw [sqrt_le_left] <;> norm_num]
  apply le_of_eq; ring

end GaussianFoundations.SlidingFunctions.Lead
end
end

-- SlidingFunctions/Digits/LeadingDigits/Circle.lean
section
namespace GaussianFoundations.SlidingFunctions.Projection
open GaussianFoundations.Motives Set Function MeasureTheory
variable {ℓ n : ℕ} [Fact (1 < ℓ)] {I α : Type} {k : (I → Fin ℓ) → α} {x z : (I → Fin ℓ) → UnitAddCircle} {ε : ℝ}

theorem carry_mem (q : ℕ) (s t : UnitAddCircle) : lead q (s + t) - (lead q s + lead q t) ∈ ({0, 1} : Finset (ZMod q)) := by
  induction s using QuotientAddGroup.induction_on with | _ s
  induction t using QuotientAddGroup.induction_on with | _ t
  have := Int.le_floor_add (q * s) (q * t); have := Int.le_floor_add_floor (q * s) (q * t)
  simp only [← AddCircle.coe_add, Motives.Digit.lead_coe, mul_add]
  obtain e | e : ⌊q * s + q * t⌋ = ⌊q * s⌋ + ⌊q * t⌋ ∨ ⌊q * s + q * t⌋ = ⌊q * s⌋ + ⌊q * t⌋ + 1 := by omega
  all_goals simp [e]

theorem exists_torsion {γ : Gate I (Fin ℓ)} {f : α → UnitAddCircle} (r : Reads k n) (h : Finitary x)
    (e : ∀ ω, k (γ.1 ω) = k ω ∧ x (γ.1 ω) = x ω + f (k ω)) : ∃ m, ∀ u ≥ m, ∀ ω, ∃ j : ZMod (ℓ ^ u), j.toAddCircle = f (k ω) := by
  classical
  obtain ⟨T, d, g⟩ := (r.1.pair h).exists_dependsOn_and_gateOn γ
  obtain ⟨σ, rfl⟩ := g.exists_perm
  refine ⟨T.card, fun u l o => ?_⟩
  let s : Finset (T → Fin ℓ) := {z | k (updateFinset o T z) = k o}
  replace e z := e (updateFinset o T z)
  simp only [Gate.ofPerm_apply, restrict_update, update_update] at e
  have a : ∑ z ∈ s, (x (updateFinset o T z) + f (k o)) = ∑ z ∈ s, x (updateFinset o T z) :=
    Finset.sum_equiv σ (by simp [s, e]) (by simp +contextual [s, e])
  have c := (r.fibre o).symm.trans (unif_eq_card (dependsOn_map d (·.1 = k o)) o)
  obtain ⟨b, v⟩ : s.card ∣ ℓ ^ u := .trans ⟨ℓ ^ n, by simp [Fintype.card_subtype, field, NeZero.ne] at c; rw [mul_comm]; exact_mod_cast c⟩ (pow_dvd_pow _ l)
  rw [Finset.sum_add_distrib, add_eq_left, Finset.sum_const] at a
  obtain ⟨j, -, q⟩ := (AddCircle.nsmul_eq_zero_iff (u := f (k o)) (NeZero.pos (ℓ ^ u))).1 (by rw [v, mul_nsmul, a, smul_zero])
  exact ⟨j, by rw [ZMod.toAddCircle_natCast, ← q, mul_one]⟩

theorem unif_lead_ne (K : Control ℓ I) (Q : ℕ) [NeZero Q] (F : Finitary x) (d : DependsOn x (↑K.digits)ᶜ) (e : ∀ ω, dist (z ω) (x ω + K.offset ω) ≤ ε) :
    unif.real {ω | lead Q (x ω + K.offset ω) ≠ lead Q (z ω)} ≤ 2 * (Q * (2 * ε + K.U⁻¹)) := by
  have p : 0 ≤ ε := dist_nonneg.trans (e 0)
  have := K.U_pos
  have : (0 : ℝ) < Q := mod_cast NeZero.pos Q
  let m := ⌊2 * ε * K.U⌋₊ + 1
  let s := Q * (m / K.U)
  have lo : Q * (2 * ε) < s := by simp only [s]; gcongr; rw [lt_div_iff₀ K.U_pos]; exact Nat.lt_succ_floor _
  have hi : s ≤ Q * (2 * ε + K.U⁻¹) := by simp only [s, m, Nat.cast_succ]; grw [Nat.floor_le (by positivity)]; simp [field]
  have q : 0 < s := by positivity
  let E (j : ℕ) := {ω | ‖Q • (x ω + K.offset ω) + ↑(j * s)‖ ≤ Q * ε}
  have f (j : ℕ) := (F.pair ⟨_, K.dependsOn_offset⟩).map fun a => ‖Q • (a.1 + a.2) + ↑(j * s)‖ ≤ Q * ε
  have same j : unif.real (E j) = unif.real (E 0) := by
    obtain ⟨δ, -, w, e⟩ := K.exists_add (h := fun _ => (j * m : ℕ)) (S := ∅) (fun _ _ _ => rfl) (by simp)
    refine .trans ?_ (unif_real_comp_gate (f 0) δ)
    simp only [e, d (w _), ZMod.toAddCircle_natCast, E, smul_add, add_assoc, ← AddCircle.coe_nsmul, ← AddCircle.coe_add]
    congr! 8; simp [s, Control.U]; ring
  have sum := measureReal_biUnion_finset (μ := unif) (s := .range ⌊s⁻¹⌋₊) (f := E) (fun i a j b n => disjoint_left.2 fun ω u v => by
    have h := (norm_sub_le _ _).trans (add_le_add u.out v.out)
    rw [add_sub_add_left_eq_sub, ← AddCircle.coe_sub, UnitAddCircle.norm_eq, abs_le] at h
    have B {i : ℕ} (a : i ∈ Finset.range ⌊s⁻¹⌋₊) : 0 ≤ i * s ∧ (i + 1) * s ≤ 1 :=
      ⟨by positivity, (le_div_iff₀ q).1 (by simpa using (Nat.le_floor_iff (by positivity)).1 (Finset.mem_range.1 a))⟩
    generalize round (i * s - j * s) = r at h
    obtain c | c : (i + 1 : ℝ) ≤ j ∨ (j + 1 : ℝ) ≤ i := by norm_cast; omega
    all_goals obtain o | o | o : (r : ℝ) + 1 ≤ 0 ∨ (r : ℝ) = 0 ∨ (1 : ℝ) ≤ r := by norm_cast; omega
    all_goals linarith [B a, B b, mul_le_mul_of_nonneg_right c q.le]) fun j _ => (f j).measurableSet
  replace sum := sum.ge.trans measureReal_le_one
  simp only [same, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at sum
  refine (measureReal_mono (s₂ := E 0) fun ω n => ?_).trans ?_
  · simpa [E] using (not_lt.1 (mt (Motives.Digit.lead_eq Q) n)).trans (mul_le_mul_of_nonneg_left (e ω) this.le)
  · grw [← hi, ← inv_mul_le_iff₀' q, Nat.lt_floor_add_one s⁻¹]; linarith [measureReal_le_one (μ := unif) (s := E 0)]

end GaussianFoundations.SlidingFunctions.Projection
end

-- SlidingFunctions/FunctionSpace/DigitBlocks.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Space
open GaussianFoundations.Flag GaussianFoundations.Motives Finset
variable {q A a d : ℕ} [NeZero q]

def number (A : ℕ) (k : ℕ → ZMod q) : ℝ := ∑ a ∈ range A, (k a).val / (q : ℝ) ^ (a + 1)

theorem number_sub_mem (k : ℕ → ZMod q) (l : a ≤ A) : number A k - number a k ∈ Set.Icc 0 (1 / (q : ℝ) ^ a - 1 / q ^ A) := by
  have := NeZero.pos q
  induction A, l using Nat.le_induction with
  | base => simp
  | succ A _ h =>
    have p : 0 ≤ (k A).val / (q : ℝ) ^ (A + 1) := by positivity
    have : (k A).val / (q : ℝ) ^ (A + 1) + 1 / q ^ (A + 1) ≤ 1 / q ^ A := by
      rw [pow_succ]; field_simp; exact_mod_cast (k A).val_lt
    rw [number, sum_range_succ, ← number]
    constructor <;> linarith [h.1, h.2]

theorem abs_number_sub_le (k : ℕ → ZMod q) (l : a ≤ A) : |number A k - number a k| ≤ 1 / q ^ a := by
  grw [abs_of_nonneg (number_sub_mem k l).1, (number_sub_mem k l).2]; simp

theorem lead_eq_of_blocks {x y : UnitAddCircle} (h : ∀ a < A, lead q (q ^ a • x) = lead q (q ^ a • y)) : lead (q ^ A) x = lead (q ^ A) y := by
  obtain ⟨x, hx, rfl⟩ := AddCircle.eq_coe_Ico x
  obtain ⟨y, hy, rfl⟩ := AddCircle.eq_coe_Ico y
  simp only [← AddCircle.coe_nsmul, Motives.Digit.lead_coe, nsmul_eq_mul, ZMod.intCast_eq_intCast_iff', Nat.cast_pow] at h ⊢
  congr 1
  induction A with
  | zero => simp [Int.floor_eq_zero_iff.2, hx, hy]
  | succ A ih =>
    have e (t : ℝ) : ⌊q * t⌋ = q * ⌊t⌋ + ⌊q * t⌋ % q := by
      rw [← Int.natCast_mul_floor_div_cancel (NeZero.ne q) t, Int.mul_ediv_add_emod]
    rw [pow_succ', mul_assoc, mul_assoc, e, h A (by simp), ih fun a l => h a (by omega), ← e]

def head (f : Fin d → ℝ) (A : ℕ) (w : UnitAddCircle) (k : ℕ → Fin d → ZMod q) : UnitAddCircle := w + ↑(∑ j, number A (k · j) * f j)

theorem exists_block_carry {f : Fin d → ℝ} {i} (h : ∑ j, |f j - if i = j then 1 else 0| ≤ 1 / q) (l : a < A) (w) (k : ℕ → Fin d → ZMod q) :
    ∃ e : ℤ, |e| ≤ 2 ∧ lead q (q ^ a • head f A w k) = lead q (q ^ a • head f a w k) + k a i + e := by
  have := NeZero.pos q
  rw [← lead_add_toAddCircle]
  refine exists_carry (K := 2) ?_
  let r := ∑ j, (number A (k · j) - number a (k · j)) * (f j - if i = j then 1 else 0) + (number A (k · i) - number (a + 1) (k · i))
  have b : |r| ≤ 1 / q ^ a * (1 / q) + 1 / q ^ (a + 1) := by
    grw [abs_add_le, abs_number_sub_le _ l, abs_sum_le_sum_abs, ← h, mul_sum]
    gcongr with j
    grw [abs_mul, abs_number_sub_le _ l.le]
  have e : q ^ a • head f A w k - (q ^ a • head f a w k + (k a i).toAddCircle) = ↑(q ^ a * r) := by
    induction w using QuotientAddGroup.induction_on with | H w
    simp only [head, ZMod.toAddCircle_apply, ← AddCircle.coe_add, ← AddCircle.coe_nsmul, ← AddCircle.coe_sub]
    congr 1
    have : number (a + 1) (k · i) = number a (k · i) + _ := sum_range_succ ..
    simp [r, this, mul_sub, sub_mul, -ZMod.natCast_val]
    field_simp; ring
  grw [dist_eq_norm, e, QuotientAddGroup.norm_mk_le_norm, Real.norm_eq_abs, abs_mul, b, abs_of_nonneg (by positivity)]
  apply le_of_eq; field_simp; ring

end GaussianFoundations.SlidingFunctions.Space
end
end

-- Motives/Reductions/FlagDistance.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Places MeasureTheory Set Integers
variable {L : Lin} [World L] [Sheaves L] [Places L] (v : L.Place) (a : ℝ) (x y z : L.SubspaceFlag) {α : Type*} [MeasurableSpace α]

theorem measurable_locDist_step {v : α → L.Place} {a t : α → ℝ} (hv : Measurable v) (ha : Measurable a) (ht : Measurable t) :
    Measurable fun ω => locDist (v ω) (a ω) (y (t ω)) (z (t ω)) := by
  let φ t := rk (y t) + rk (z t)
  have m : Antitone φ := fun s t l => add_le_add (rk_mono (y.antitone l)) (rk_mono (z.antitone l))
  have d (s t) : dist (y s) (y t) + dist (z s) (z t) ≤ dist (φ s) (φ t) := by
    wlog l : t ≤ s generalizing s t
    · simpa only [dist_comm] using this t s (by linarith)
    rw [dist_of_le (y.antitone l), dist_of_le (z.antitone l), Real.dist_eq]; simp only [φ]; grind
  have e (t) : dist (y (rangeSplitting φ (rangeFactorization φ t))) (y t) + dist (z (rangeSplitting φ (rangeFactorization φ t))) (z t) = 0 :=
    ((d _ _).trans (by simp [apply_rangeSplitting φ])).antisymm (by positivity)
  simp only [add_eq_zero_iff_of_nonneg dist_nonneg dist_nonneg, dist_eq_zero] at e
  have := (measurable_uncurry_of_continuous_of_measurable (u := fun r ω => locDist (v ω) (a ω) (y (rangeSplitting φ r)) (z (rangeSplitting φ r)))
    (fun ω => (LipschitzWith.of_le_add fun r r' => (locDist_le_add ..).trans (add_le_add_right ((d ..).trans_eq (by
      rw [apply_rangeSplitting φ, apply_rangeSplitting φ, Subtype.dist_eq])) _)).continuous) fun r => measurable_locDist _ _ hv ha).comp
    ((m.measurable.rangeFactorization.comp ht).prodMk measurable_id)
  simpa only [Function.comp_def, Function.uncurry, e, id] using this

theorem integrable_locDist_step : Integrable fun t => locDist v a (y t) (z t) :=
  (Flag.integrates_dist y z).1.mono' (measurable_locDist_step y z measurable_const measurable_const measurable_id).aestronglyMeasurable
    (.of_forall fun _ => (Real.norm_of_nonneg (locDist_nonneg ..)).trans_le (locDist_le ..))

theorem measurable_flagDist {v : α → L.Place} {a : α → ℝ} (hv : Measurable v) (ha : Measurable a) :
    Measurable fun ω => flagDist (v ω) (a ω) y z :=
  (measurable_locDist_step y z (hv.comp measurable_fst) (ha.comp measurable_fst) measurable_snd).stronglyMeasurable.integral_prod_right'.measurable

theorem flagDist_nonneg : 0 ≤ flagDist v a y z := integral_nonneg fun _ => locDist_nonneg ..
theorem flagDist_comm : flagDist v a y z = flagDist v a z y := integral_congr_ae (.of_forall fun _ => locDist_comm ..)

theorem flagDist_le_dist : flagDist v a y z ≤ dist y z :=
  (integral_mono (integrable_locDist_step ..) (Flag.integrates_dist y z).1 fun _ => locDist_le ..).trans_eq (Flag.integrates_dist y z).2

@[simp] theorem flagDist_self : flagDist v a y y = 0 := le_antisymm (by simpa using flagDist_le_dist v a y y) (flagDist_nonneg ..)

theorem monotone_flagDist : Monotone (flagDist v · y z) := fun _ _ l =>
  integral_mono (integrable_locDist_step ..) (integrable_locDist_step ..) fun _ => monotone_locDist _ _ _ l

theorem flagDist_triangle {a} (p : 0 < a) : flagDist v a x z ≤ flagDist v a x y + flagDist v a y z :=
  (integral_mono (integrable_locDist_step ..) ((integrable_locDist_step v a x y).add (integrable_locDist_step v a y z))
    fun _ => locDist_triangle _ _ _ _ p).trans_eq (integral_add (integrable_locDist_step ..) (integrable_locDist_step ..))

theorem flagDist_le_add {a} (p : 0 < a) (y' z' : L.SubspaceFlag) : flagDist v a y z ≤ flagDist v a y' z' + (dist y y' + dist z z') := by
  linarith [flagDist_triangle v y y' z p, flagDist_triangle v y' z' z p, flagDist_le_dist v a y y', flagDist_le_dist v a z' z, dist_comm z z']

theorem integrable_flagDist {μ : Measure α} [IsFiniteMeasure μ] {v : α → L.Place} {a : α → ℝ} (hv : Measurable v) (ha : Measurable a) :
    Integrable (fun ω => flagDist (v ω) (a ω) y z) μ :=
  .of_mem_Icc 0 (dist y z) (measurable_flagDist y z hv ha).aemeasurable (.of_forall fun _ => ⟨flagDist_nonneg .., flagDist_le_dist ..⟩)

end GaussianFoundations.Motives
end
end

-- Statement/Curves.lean
section
namespace GaussianFoundations.Statement
open Lin.Sub Sheaf RiemannRochFamily Topology
variable {Z : Flow} {L : Lin} [World L] [Sheaves L] {C : Constants L} {A : Z → L.Sub Unit}

structure RiemannRochSectionProperties (σ : Sections C A) : Prop where
  tens {ι κ : Type} [Finite ι] [Finite κ] (k) {F : L.Sheaf ι} {X : L.Sub κ} : σ.Dom F → C X → On σ.sitesᶜ X →
    σ.Γ k (F.tens (sheaf X)) = ((σ.Γ k F).tens X).reindex (.prodAssoc ..)
  generation {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {k : ℕ} {w w' : ℝ} {F : L.Sheaf ι} : σ.Dom F → 0 ≤ w → w ≤ w' → w' ≤ k →
    exc ((σ.Γ k F ⊓ (σ.T k w').left ι).map (f.right (Fin k))) ((σ.T k w).left κ) ≤ (w' - w) * rk ((sat F).map f)
  exact {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {k : ℕ} {w : ℝ} {F : L.Sheaf ι} : σ.Dom F → 0 ≤ w → w ≤ k →
    exc (σ.Γ k (F.map f) ⊓ (σ.T k w).left κ) ((σ.Γ k F ⊓ (σ.T k w).left ι).map (f.right (Fin k))) ≤ H1 ⊥ (F ⊓ ker f) w

def RiemannRochForLimitCode : Prop := ∀ (Z : Flow) (π : AnyPrimes Z) (L : Lin) [World L] (c : AnyCode L π),
  ∃ (G : Family.Solution ⟨L, c.A⟩) (c' : AnyCode G.L π) (_ : Sheaves G.L) (σ : Sections G.Λ.constants G.A), c'.A = G.A ∧ RiemannRochSectionProperties σ

structure HasGraphs (π : Primes Z) (σ : Sections C A) (K : ∀ k : ℕ, (Z → ℝ) → L.Sub (Fin k)) : Prop where
  algebraic {ψ} (k) : IsProfile ψ → C.algebraic A (K k ψ) ∧ On σ.sites (K k ψ)
  comap_widen {ψ j k} (h : j ≤ k) : IsProfile ψ → (K k ψ).comap (.widen h) = K j ψ
  rk_eq {ψ} {k : ℕ} {w : ℝ} : IsProfile ψ → 0 ≤ w → w ≤ k → rk (K k ψ ⊓ σ.T k w) = max (w - ∫ z, ψ z) 0
  sup {ψ ψ'} (k) : IsProfile ψ → IsProfile ψ' → K k (ψ ⊔ ψ') = K k ψ ⊓ K k ψ'
  translate (u : Z) : ∃ tr : PartialRankEmbedding (C.algebraic A) L, (∀ {ι : Type} [Finite ι] (X : L.Sub ι), C X → tr X = X) ∧
    (∀ g z, tr (perm g (A z)) = perm g (A (z * u))) ∧ ∀ k ψ, IsProfile ψ → tr (K k ψ) = K k fun z => ψ (z * u⁻¹)
  bumps : ∀ V ∈ 𝓝 (1 : Z), ∃ ψ, IsProfile ψ ∧ Continuous ψ ∧ tsupport ψ ⊆ V ∧ 0 < ∫ z, ψ z ∧ ∫ z, Z.exp z * ψ z = ∫ z, ψ z ∧
    (∃ c, ∀ h > 0, ∀ (u : Z) (k : ℕ), ∀ w ∈ Set.Icc (0 : ℝ) k, let Y := K k (fun z => h * ψ (z * u⁻¹)) ⊓ σ.T k w
      Bdl Y ∧ ht Y ≤ h * Z.exp u * ((∫ z, ψ z) * w + c * h)) ∧ π.Weil ψ

open MeasureTheory Places Filter

structure AreGraphs [Places L] (X : Curve L Z) (K : ∀ k : ℕ, (Z → ℝ) → L.Sub (Fin k)) (unit : X.Point → L.Place → ℝ) : Prop where
  generic : X.generic.NeBot
  unit_nonneg (y v) : 0 ≤ unit y v
  normal : ∀ᶠ y in X.generic, (∀ᵐ v, 0 < unit y v ↔ ∃ σ, y.Pure v σ) ∧
    MeasurePreserving y.offset (volume.withDensity fun v => .ofReal (unit y v)) volume
  orders : ∀ᶠ y in X.generic, ∀ v v' u, 0 < unit y v → 0 < unit y v' → y.offset v = u * y.offset v' →
    ∀ (ι : Type) [Finite ι] (f : Mat ι Unit) (Y : L.Sub ι), X.Expr Y → ∀ a,
      tail ((sheaf (X.tr u Y)).map f) v' (unit y v' * (Z.exp u * a)) = tail ((sheaf Y).map f) v (unit y v * a)
  sections {ψ} : IsProfile ψ → ∃ I : ℕ → X.Point → L.Sheaf Unit, (∀ n, X.Moving (I n)) ∧ ∀ᶠ y in X.generic,
    (∀ n, X.σ.Dom (I n y)) ∧ TendsTo (I · y) (fun v => unit y v * ψ (y.offset v)) ∧
      ∀ k, y.Dom (K k ψ) ∧ Tendsto (fun n => X.σ.Γ k (I n y)) atTop (𝓝 ((y (K k ψ)).left Unit))

structure GoodBump (π : Primes Z) (σ : Sections C A) (K : ∀ k : ℕ, (Z → ℝ) → L.Sub (Fin k)) (C₀ : ℝ) (ψ : Z → ℝ) : Prop extends IsProfile ψ where
  continuous : Continuous ψ
  pos : 0 < ψ 1
  symm (z) : ψ z⁻¹ = Z.exp z * ψ z
  ht_le : ∀ h > 0, ∀ (u : Z) (k : ℕ), ∀ w ∈ Set.Icc (0 : ℝ) k, let Y := K k (fun z => h * ψ (z * u⁻¹)) ⊓ σ.T k w
    Bdl Y ∧ ht Y ≤ h * Z.exp u * ((∫ z, ψ z) * w + 450 * C₀ ^ 2 * h)
  weil : π.Weil ψ

def HasBumps [Places L] (π : Primes Z) (X : Curve L Z) (K : ∀ k : ℕ, (Z → ℝ) → L.Sub (Fin k)) (unit : X.Point → L.Place → ℝ) : Prop :=
  ∃ (B : L.Sub Unit) (C₀ t₁ : ℝ) (s : Z → ℝ → ℝ), X.Expr B ∧ (∀ z, ht (X.tr z B) ≤ C₀ * Z.exp z) ∧
    (∀ᶠ y : X.Point in X.generic, ∀ v, 0 < unit y v → ∀ h, tail (sheaf B ⊔ sheaf (y B)) v (unit y v * h) = s (y.offset v) h) ∧
    let bump (t : ℝ) (σ : Z) := ∫ h in Set.Ioi 0, max (s σ h - t) 0
    (∀ t ∈ Set.Ioo t₁ (1 - rk B), GoodBump π X.σ K C₀ (bump t)) ∧ ∀ V ∈ 𝓝 1, ∃ t ∈ Set.Ioo t₁ (1 - rk B), tsupport (bump t) ⊆ V

def TheoremB : Prop := ∀ (Z : Flow) [IsMulCommutative Z] (π : Primes Z) (L : Lin) [World L] (c : Code L π),
  Z.Lie → π.Independent → c.Lipschitz → c.Faithful →
    ∃ (G : Family.Solution ⟨L, c.A⟩) (c' : Code G.L π) (_ : Sheaves G.L) (_ : Places G.L) (X : Curve G.L Z),
      c'.A = G.A ∧ c'.Lipschitz ∧ c'.Faithful ∧ X.A = G.A ∧ X.C = G.Λ.constants ∧ RiemannRochSectionProperties X.σ ∧
        ∃ K unit, HasGraphs π X.σ K ∧ AreGraphs X K unit ∧ HasBumps π X K unit

end GaussianFoundations.Statement
end

