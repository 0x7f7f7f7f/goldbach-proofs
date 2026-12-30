import Conjectures.Bsd.PortErStripZeroFree.L006
import Conjectures.Bsd.PortErStripZeroFree.L008
import Conjectures.Bsd.PortErStripZeroFree.L009

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Ultralimits/Completeness.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub Filter Topology
variable {I ι κ : Type} [Finite ι] [Finite κ] {𝒰 : Ultrafilter I} {L L' : I → Lin} [∀ i, Ranked (L i)] [∀ i, Ranked (L' i)]
  {K K' : Lin} [Ranked K] [Ranked K'] {P Q : Families L} {P' : Families L'}

theorem Ultra.exists (𝒰 : Ultrafilter I) (L : I → Lin) [∀ i, Ranked (L i)] : ∃ (K : Lin) (_ : Ranked K), Nonempty (Ultra 𝒰 L K) := by
  have (ι : Type) [Finite ι] (X : (Lin.product L).Sub ι) : ∃ a, Tendsto (fun i => rk (term i X)) 𝒰 (𝓝 a) :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := Nat.card ι)).ultrafilter_le_nhds' (𝒰.map fun i => rk (term i X))
      (univ_mem' (f := 𝒰.toFilter) fun i => ⟨rk_nonneg _, rk_le_card _⟩)).imp fun _ h => h.2
  choose r t using this
  obtain ⟨K, _, φ, s, e⟩ := Prerank.exists_quotient (L := .product L) ⟨r _, tendsto_nhds_unique (t ..) (by simp),
    fun f X => tendsto_nhds_unique ((t ..).add (t ..)) (by simpa [rk_exact] using t _ X),
    fun h => le_of_tendsto_of_tendsto' (t ..) (t ..) fun i => rk_mono ((term i).mono h)⟩
  exact ⟨K, ‹_›, fun X => φ (family X), fun Y => let ⟨X, h⟩ := s Y; ⟨fun i => term i X, by simpa⟩, by simp [← inf_family],
    by simp [← map_family], by simp [← comap_family], fun {_ _ X} _ => by simpa [e] using t _ (family X)⟩

def Ultraproduct (𝒰 : Ultrafilter I) (L : I → Lin) [∀ i, Ranked (L i)] : Lin := (Ultra.exists 𝒰 L).choose

instance : Ranked (Ultraproduct 𝒰 L) := (Ultra.exists 𝒰 L).choose_spec.choose

def ultra (𝒰 : Ultrafilter I) (L : I → Lin) [∀ i, Ranked (L i)] : Ultra 𝒰 L (Ultraproduct 𝒰 L) :=
  (Ultra.exists 𝒰 L).choose_spec.choose_spec.some

def Families.Closed (P : Families L) (𝒰 : Ultrafilter I) : Prop :=
  ∀ {ι : Type} [Finite ι] (X : ℕ → ∀ i, (L i).Sub ι) (k : I → ℕ), (∀ n, P (X n)) →
    (∀ ε > 0, ∃ n, ∀ᶠ i in 𝒰, dist (X (k i) i) (X n i) ≤ ε) → P fun i => X (k i) i

theorem Families.closed_top : (⊤ : Families L).Closed 𝒰 := fun _ _ _ _ => trivial

theorem Families.Closed.inf (h : P.Closed 𝒰) (h' : Q.Closed 𝒰) : (P ⊓ Q).Closed 𝒰 := fun X k m a =>
  ⟨h X k (fun n => (m n).1) a, h' X k (fun n => (m n).2) a⟩

theorem Families.closed_of_approx
    (h : ∀ {ι : Type} [Finite ι] (X : ∀ i, (L i).Sub ι), (∀ ε > 0, ∃ Y, P Y ∧ ∀ᶠ i in 𝒰, dist (X i) (Y i) ≤ ε) → P X) : P.Closed 𝒰 :=
  fun X _ m a => h _ fun ε p => let ⟨n, h⟩ := a ε p; ⟨X n, m n, h⟩

namespace UltraOn
variable (Λ : UltraOn 𝒰 P K) {X : ∀ i, (L i).Sub ι}

include Λ in
theorem complete [Unbounded (𝒰 : Filter I)] (c : P.Closed 𝒰) : Complete K := by
  refine ⟨Metric.complete_of_convergent_controlled_sequences (fun n => 1 / (n + 1)) (fun _ => by positivity) fun Y h => ?_⟩
  choose X m e using fun n => Λ.surjective (Y n)
  obtain ⟨k, t, hk⟩ := exists_slow (l := 𝒰) (p := fun k i => ∀ n ≤ k, dist (X k i) (X n i) ≤ 1 / (n + 1)) fun k =>
    (Set.finite_Iic k).eventually_all.2 fun n l => (Λ.tendsto_dist (m k) (m n)).eventually_le_const (by rw [e, e]; exact h n k n l le_rfl)
  have near (n : ℕ) : ∀ᶠ i in 𝒰, dist (X (k i) i) (X n i) ≤ 1 / (n + 1) := by
    filter_upwards [hk, t.eventually_ge_atTop n] with i h l using h _ le_rfl n l
  have m' := c X k m fun ε p => (exists_nat_one_div_lt p).imp fun n l => (near n).mono fun _ h => h.trans l.le
  exact ⟨Λ.lim fun i => X (k i) i, tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg)
    (fun n => by rw [dist_comm, ← e]; exact le_of_tendsto (Λ.tendsto_dist m' (m n)) (near n)) tendsto_one_div_add_atTop_nhds_zero_nat⟩

def image (Q : Families L) : Class K where
  Mem Y := ∃ X, P X ∧ Q X ∧ Λ.lim X = Y
  top := ⟨_, P.top, Q.top, Λ.lim_top⟩
  inf := by rintro _ _ _ _ ⟨X, p, q, rfl⟩ ⟨Y, p', q', rfl⟩; exact ⟨_, P.inf p p', Q.inf q q', Λ.lim_inf p p'⟩
  map := by rintro _ _ _ _ f _ ⟨X, p, q, rfl⟩; exact ⟨_, P.map p, Q.map q, Λ.lim_map f p⟩
  comap := by rintro _ _ _ _ f _ ⟨X, p, q, rfl⟩; exact ⟨_, P.comap p, Q.comap q, Λ.lim_comap f p⟩

theorem exists_restrict (h : ∀ {ι : Type} [Finite ι] (X : ∀ i, (L i).Sub ι), Q X → P X) : ∃ Λ' : UltraOn 𝒰 Q (Λ.image Q).lin,
    ∀ {ι : Type} [Finite ι] (X : ∀ i, (L i).Sub ι), Q X → (Λ.image Q).incl (Λ'.lim X) = Λ.lim X := by
  have (ι : Type) [Finite ι] (X : ∀ i, (L i).Sub ι) : ∃ Y, Q X → (Λ.image Q).incl Y = Λ.lim X := by
    by_cases q : Q X
    exacts [⟨(Λ.image Q).toLin _ ⟨X, h X q, q, rfl⟩, fun _ => rfl⟩, ⟨⊤, (absurd · q)⟩]
  choose F e using this
  refine ⟨⟨F _, fun Y => ?_, fun q q' => ?_, fun f X q => ?_, fun f X q => ?_, fun q => ?_⟩, e _⟩
  · obtain ⟨X, -, q, l⟩ := (Λ.image Q).incl_mem Y
    exact ⟨X, q, by rw [← Class.incl_eq_iff, e _ _ q, l]⟩
  · rw [← Class.incl_eq_iff, e _ _ (Q.inf q q')]; simp [e, h, q, q']
  · rw [← Class.incl_eq_iff, e _ _ (Q.map q)]; simp [e, h, q]
  · rw [← Class.incl_eq_iff, e _ _ (Q.comap q)]; simp [e, h, q]
  · rw [← Class.rk_incl, e _ _ q]; exact Λ.tendsto_rk (h _ q)

protected theorem existsModel (𝒰 : Ultrafilter I) (P : Families L) : ∃ (K : Lin) (_ : Ranked K), Nonempty (UltraOn 𝒰 P K) :=
  ⟨_, _, ((ultra 𝒰 L).exists_restrict (Q := P) fun _ _ => trivial).nonempty⟩

def limSpec {J : Lin} [Ranked J] (φ : ∀ i, Spec J (L i)) (h : ∀ {ι : Type} [Finite ι] (X : J.Sub ι), P fun i => φ i X) : Spec J K where
  toFun X := Λ.lim fun i => φ i X
  map_top := by simp
  map_bot := by simp
  le_comap {_ _ _ _ f X Y} l := Λ.lim_comap f (h Y) ▸ Λ.lim_mono (h X) (P.comap (h Y)) (.of_forall fun i => (φ i).le_comap l)
  rk_eq X := tendsto_nhds_unique (Λ.tendsto_rk (h X)) (by simp)

@[simp] theorem limSpec_apply {J : Lin} [Ranked J] (φ : ∀ i, Spec J (L i)) (h) (X : J.Sub ι) : Λ.limSpec φ @h X = Λ.lim fun i => φ i X := rfl

theorem exists_spec (Λ' : UltraOn 𝒰 P' K') (φ : ∀ i, Spec (L i) (L' i))
    (h : ∀ {ι : Type} [Finite ι] {X : ∀ i, (L i).Sub ι}, P X → P' fun i => φ i (X i)) :
    ∃ ψ : Spec K K', ∀ {ι : Type} [Finite ι] {X : ∀ i, (L i).Sub ι}, P X → ψ (Λ.lim X) = Λ'.lim fun i => φ i (X i) := by
  have (ι : Type) [Finite ι] (Y : K.Sub ι) : ∃ Z, ∀ X, P X → Λ.lim X = Y → Z = Λ'.lim fun i => φ i (X i) := by
    obtain ⟨Y, q, rfl⟩ := Λ.surjective Y
    exact ⟨_, fun X p e => (Λ'.lim_eq_iff (h q) (h p)).2 <|
      squeeze_zero (fun _ => dist_nonneg) (fun i => (φ i).dist_le ..) ((Λ.lim_eq_iff q p).1 e.symm)⟩
  choose F e using this
  replace e {ι : Type} [Finite ι] {X} (p : P X) := e ι _ X p rfl
  refine ⟨⟨⟨F _, fun {ι} _ => by simpa using e (ι := ι) P.top, fun {ι} _ => by simpa using e (ι := ι) P.bot, ?_⟩, fun X => ?_⟩, e⟩
  · intro ι κ _ _ f X Y l
    obtain ⟨X, p, rfl⟩ := Λ.surjective X; obtain ⟨Y, q, rfl⟩ := Λ.surjective Y
    have r := P.inf p (P.comap (f := f) q)
    rw [← inf_eq_left.2 l, ← Λ.lim_comap f q, ← Λ.lim_inf p (P.comap q), e r, e q, ← Λ'.lim_comap f (h q)]
    exact Λ'.lim_mono (h r) (P'.comap (h q)) (.of_forall fun i => (φ i).le_comap inf_le_right)
  · obtain ⟨X, p, rfl⟩ := Λ.surjective X
    exact tendsto_nhds_unique (by simpa [e p] using Λ'.tendsto_rk (h p)) (Λ.tendsto_rk p)

theorem exists_emb (Λ' : UltraOn 𝒰 P' K') (φ : ∀ i, Emb (L i) (L' i))
    (h : ∀ {ι : Type} [Finite ι] {X : ∀ i, (L i).Sub ι}, P X → P' fun i => φ i (X i)) :
    ∃ ψ : Emb K K', ∀ {ι : Type} [Finite ι] {X : ∀ i, (L i).Sub ι}, P X → ψ (Λ.lim X) = Λ'.lim fun i => φ i (X i) := by
  obtain ⟨ψ, e⟩ := Λ.exists_spec Λ' (fun i => (φ i).toSpec) h
  refine ⟨⟨⟨ψ.toLax, fun f X => ?_, fun f X => ?_⟩, ψ.rk_eq⟩, e⟩ <;> obtain ⟨X, p, rfl⟩ := Λ.surjective X
  · rw [← Λ.lim_map f p, e p, e (P.map p)]; simp [h p]
  · rw [← Λ.lim_comap f p, e p, e (P.comap p)]; simp [h p]

end UltraOn

theorem Ultra.complete [Unbounded (𝒰 : Filter I)] (Λ : Ultra 𝒰 L K) : Complete K := UltraOn.complete Λ Families.closed_top

instance [Unbounded (𝒰 : Filter I)] : Complete (Ultraproduct 𝒰 L) := (ultra 𝒰 L).complete

def Ultra.iterate {J : Type} {𝒱 : I → Ultrafilter J} {M : I × J → Lin} [∀ p, Ranked (M p)] (Λ : Ultra 𝒰 L K)
    (Γ : ∀ i, Ultra (𝒱 i) (fun j => M (i, j)) (L i)) : Ultra (𝒰.bind fun i => (𝒱 i).map (i, ·)) M K where
  lim X := Λ.lim fun i => (Γ i).lim fun j => X (i, j)
  surjective Z := by
    obtain ⟨Y, rfl⟩ := Λ.surjective Z
    choose X e using fun i => (Γ i).surjective (Y i)
    exact ⟨fun p => X p.1 p.2, by simp [e]⟩
  lim_inf := by simp
  lim_map := by simp
  lim_comap := by simp
  tendsto_rk {_ _ X} _ := tendsto_nhds.2 fun _ o m =>
    ((Λ.tendsto_rk _).eventually_mem (o.mem_nhds m)).mono fun i m => (Γ i).tendsto_rk (fun j => X (i, j)) (o.mem_nhds m)

end GaussianFoundations
end
end

-- Ultralimits/Sites.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub Filter Topology Equiv
variable {I ι κ : Type} [Finite ι] [Finite κ] {𝒰 : Ultrafilter I} {L : I → Lin} {K : Lin} {P : Families L} {S : Set Site}

section
variable [∀ i, Sited (L i)] {X : ∀ i, (L i).Sub ι} {Y : ∀ i, (L i).Sub κ}

namespace Families

variable (L) in
def supported : Families L where
  Mem X := ∃ S : Set Site, S.Countable ∧ ∀ i, On S (X i)
  top := ⟨∅, by simp⟩
  inf := fun ⟨_, c, h⟩ ⟨_, c', h'⟩ => ⟨_, c.union c', fun i => (On _).inf (On.inl (h i)) (On.inr (h' i))⟩
  map := fun ⟨S, c, h⟩ => ⟨S, c, fun i => (On S).map (h i)⟩
  comap := fun ⟨S, c, h⟩ => ⟨S, c, fun i => (On S).comap (h i)⟩

@[simp] theorem supported_of_countable [Countable I] : supported L X := by
  choose S c h using fun i => exists_on (X i)
  exact ⟨_, Set.countable_iUnion c, fun i => On.mono (h i) (Set.subset_iUnion S i)⟩

@[simp] theorem supported_const {L : Lin} [Sited L] (X : L.Sub ι) : supported (fun _ : I => L) fun _ => X :=
  (exists_on X).imp fun _ h => ⟨h.1, fun _ => h.2⟩

theorem closed_supported : (supported L).Closed 𝒰 := fun X k m _ => by
  choose S c h using m
  exact ⟨_, Set.countable_iUnion c, fun i => On.mono (h _ i) (Set.subset_iUnion S _)⟩

class HasSites (P : Families L) : Prop where
  perm_mem {ι : Type} [Finite ι] (g) {X : ∀ i, (L i).Sub ι} : P X → P fun i => perm g (X i)
  exists_support {ι : Type} [Finite ι] {X : ∀ i, (L i).Sub ι} : P X → ∃ S : Set Site, S.Countable ∧ ∀ i, On S (X i)

theorem perm_mem (P : Families L) [P.HasSites] (g) (h : P X) : P fun i => perm g (X i) := HasSites.perm_mem g h
theorem exists_support (P : Families L) [P.HasSites] (h : P X) : ∃ S : Set Site, S.Countable ∧ ∀ i, On S (X i) := HasSites.exists_support h

instance : (supported L).HasSites := ⟨fun g _ ⟨_, c, h⟩ => ⟨_, c.image g, fun i => On.image (h i) g⟩, id⟩
instance [Countable I] : (⊤ : Families L).HasSites := ⟨fun _ _ => id, fun _ => supported_of_countable⟩

theorem hasSites_inf (h : ∀ {ι : Type} [Finite ι] (g) {X : ∀ i, (L i).Sub ι}, P X → P fun i => perm g (X i)) : (P ⊓ supported L).HasSites :=
  ⟨fun g _ => And.imp (h g) ((supported L).perm_mem g), And.right⟩

end Families

namespace UltraOn

class Termwise [Sited K] (Λ : UltraOn 𝒰 P K) : Prop where
  out {ι : Type} [Finite ι] (g) {X : ∀ i, (L i).Sub ι} : P X → perm g (Λ.lim X) = Λ.lim fun i => perm g (X i)

section
variable [Ranked K] [P.HasSites] (Λ : UltraOn 𝒰 P K)

def permEmb (g : Perm Site) : Emb K K := (Λ.exists_emb Λ (fun _ => perm g) (P.perm_mem g)).choose

theorem permEmb_lim (g) (h : P X) : Λ.permEmb g (Λ.lim X) = Λ.lim fun i => perm g (X i) :=
  (Λ.exists_emb Λ (fun _ => perm g) (P.perm_mem g)).choose_spec h

abbrev sited : Sited K where
  perm := Λ.permEmb
  perm_one X := by obtain ⟨X, p, rfl⟩ := Λ.surjective X; simp [permEmb_lim, p]
  perm_mul g h X := by obtain ⟨X, p, rfl⟩ := Λ.surjective X; simp [permEmb_lim, p, P.perm_mem, perm_mul]
  exists_fixed X := by
    obtain ⟨X, p, rfl⟩ := Λ.surjective X
    exact (P.exists_support p).imp fun S h => ⟨h.1, fun g f => by simp [permEmb_lim, p, On.fixed (h.2 _) f]⟩

theorem termwise : letI := Λ.sited; Λ.Termwise := letI := Λ.sited; ⟨fun g _ => Λ.permEmb_lim g⟩

end

variable [Sited K] (Λ : UltraOn 𝒰 P K) [Λ.Termwise]

@[simp] theorem lim_perm (g) (h : P X) : Λ.lim (fun i => perm g (X i)) = perm g (Λ.lim X) := (Termwise.out g h).symm

variable [P.HasSites]

theorem on_lim (p : P X) (h : ∀ᶠ i in 𝒰, On S (X i)) : On S (Λ.lim X) := by
  obtain ⟨T, c, m⟩ := P.exists_support p
  refine ⟨S ∩ T, Set.inter_subset_left, c.mono Set.inter_subset_right, fun g f => ?_⟩
  rw [← Λ.lim_perm g p]; exact Λ.lim_congr (P.perm_mem g p) p (h.mono fun i h => On.fixed (On.inter h (m i)) f)

theorem exists_apart (p : P X) (q : P Y) (x : On S (Λ.lim X)) (y : On Sᶜ (Λ.lim Y)) : ∃ (g h : Perm Site) (T : Set Site),
    Λ.lim (fun i => perm g (X i)) = Λ.lim X ∧ Λ.lim (fun i => perm h (Y i)) = Λ.lim Y ∧ ∀ i, On T (perm g (X i)) ∧ On Tᶜ (perm h (Y i)) := by
  obtain ⟨T, s, c, e⟩ := x; obtain ⟨T', s', c', e'⟩ := y
  obtain ⟨A, a, x⟩ := P.exists_support p; obtain ⟨B, b, y⟩ := P.exists_support q
  obtain ⟨g, h, f, f', d⟩ := Site.exists_move_apart c c' a b (disjoint_compl_right.mono s s')
  exact ⟨g, h, _, by rw [Λ.lim_perm g p, e g f], by rw [Λ.lim_perm h q, e' h f'], fun i => ⟨On.image (x i) g, On.compl (On.image (y i) h) d⟩⟩

theorem exists_sited (𝒰 : Ultrafilter I) (P : Families L) [P.HasSites] : ∃ (K : Lin) (_ : Sited K) (Λ : UltraOn 𝒰 P K), Λ.Termwise :=
  let ⟨K, _, ⟨Λ⟩⟩ := UltraOn.existsModel 𝒰 P; ⟨K, Λ.sited, Λ, Λ.termwise⟩

end UltraOn

theorem Ultra.exists_sited [Countable I] (𝒰 : Ultrafilter I) (L : I → Lin) [∀ i, Sited (L i)] :
    ∃ (K : Lin) (_ : Sited K) (Λ : Ultra 𝒰 L K), Λ.Termwise := UltraOn.exists_sited 𝒰 ⊤

@[simp] theorem Ultra.diag_perm {L : Lin} [Sited L] [Sited K] (Λ : Ultra 𝒰 (fun _ => L) K) [Λ.Termwise] (g) (X : L.Sub ι) :
    Λ.diag (perm g X) = perm g (Λ.diag X) := Λ.lim_perm g trivial

end

variable [∀ i, Tensor (L i)]

abbrev UltraOn.tensor [Sited K] [P.HasSites] (Λ : UltraOn 𝒰 P K) [Λ.Termwise] : Tensor K where
  rk_tens {_ _ _ _ S X Y} x y := by
    obtain ⟨X, p, rfl⟩ := Λ.surjective X; obtain ⟨Y, q, rfl⟩ := Λ.surjective Y
    obtain ⟨g, h, T, e, e', o⟩ := Λ.exists_apart p q x y
    replace p := P.perm_mem g p; replace q := P.perm_mem h q
    rw [← e, ← e', ← Λ.lim_tens p q]
    exact tendsto_nhds_unique ((Λ.tendsto_rk (P.tens p q)).congr fun i => Tensor.rk_tens (o i).1 (o i).2) ((Λ.tendsto_rk p).mul (Λ.tendsto_rk q))

theorem UltraOn.exists_tensor (𝒰 : Ultrafilter I) (P : Families L) [P.HasSites] : ∃ (K : Lin) (_ : Tensor K) (Λ : UltraOn 𝒰 P K), Λ.Termwise :=
  let ⟨K, _, Λ, t⟩ := exists_sited 𝒰 P; ⟨K, Λ.tensor, Λ, t⟩

theorem Ultra.exists_tensor [Countable I] (𝒰 : Ultrafilter I) (L : I → Lin) [∀ i, Tensor (L i)] :
    ∃ (K : Lin) (_ : Tensor K) (Λ : Ultra 𝒰 L K), Λ.Termwise := UltraOn.exists_tensor 𝒰 ⊤

end GaussianFoundations
end
end

-- Sheaves/Reduction/Main.lean
section
noncomputable section
namespace GaussianFoundations.Reduction
open Lin.Sub Sheaf
variable {L K : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {V : L.Div} {X : L.Sub ι} {Y : L.Sub κ} {S T : Set Site}

theorem on_induction {p : L.Sub ι → Prop} (c : T.Countable) (h : On Tᶜ X) (cl : IsClosed {X | p X}) (H : ∀ X, Bdl X → On Tᶜ X → p X) : p X := by
  refine cl.closure_subset (Metric.mem_closure_iff.2 fun ε pos => ?_)
  obtain ⟨Y, b, d⟩ := Metric.mem_closure_iff.1 (Degrees.dense X) ε pos
  obtain ⟨S, s, cS, hS⟩ := On.exists_countable h
  obtain ⟨A, cA, dis, hA⟩ := exists_on_union S Y
  obtain ⟨g, fix, new⟩ := exists_copy cS cA c dis
  refine ⟨perm g Y, H _ ((subbundle_perm_iff g).2 b) (On.mono (On.copy hA fix) (Set.union_subset s new.subset_compl_left)), ?_⟩
  rwa [← On.fixed hS fix, Emb.dist_eq]

variable [Sheaves L] [Ranked K]

structure Images (V : L.Div) (K : Lin) [Ranked K] where
  pos : PosDiv V
  im : Lax (Core.lin L) K
  im_map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (F : L.Sheaf ι) : im (F.map f) = (im F).map f
  rk_im {ι : Type} [Finite ι] (F : L.Sheaf ι) : rk (im F) = len F ((ideal V).pow ι) / ddeg V

theorem len_inf_comap {I : L.Sheaf Unit} (f : Mat ι κ) (F : L.Sheaf ι) {G : L.Sheaf κ} (l : I.pow κ ≤ G) :
    len (F ⊓ G.comap f) (I.pow ι) = len F (I.pow ι) - len (F.map f) G := by
  have := len_inf_eq F (G.comap f) (I.pow ι)
  rw [inf_eq_right.2 ((pow_le_comap I f).trans (comap_mono f l))] at this
  rw [len_map]; linarith

theorem exists_images (p : PosDiv V) : ∃ (K : Lin) (_ : Ranked K), Complete K ∧ Nonempty (Images V K) := by
  let Q : Subquot (Core.lin L) Unit := ⟨ideal V, ⊤, lt_top_iff_ne_top.2 fun e => p.pos.ne' (by rw [← height_ideal p.nonneg, e, height_top])⟩
  obtain ⟨r, hr⟩ : ∃ _ : Ranked Q.lin, ∀ {ι : Type} [Finite ι] (Y : Q.lin.Sub ι), rk Y = len (Q.raise Y) (Q.bot.pow ι) / ddeg V := by
    refine ⟨.of (fun {ι} _ Y => len (Q.raise Y) (Q.bot.pow ι) / ddeg V) ?_ ?_ ?_, fun Y => Ranked.rk_of ..⟩
    · simp [Q, height_ideal p.nonneg, p.pos.ne']
    · intro ι κ _ _ f Y
      rw [Q.raise_inf, Q.raise_comap, Q.raise_bot, Q.raise_map, len_sup_self, show Q.top = ⊤ from rfl, pow_top, inf_top_eq,
        len_inf_comap f _ le_rfl]; ring
    · intro ι _ Y Z h
      simp only [div_lt_div_iff_of_pos_right p.pos, len_of_ge (Q.le_raise _), sub_lt_sub_iff_left]
      exact height_lt (by simpa only [lt_iff_le_not_ge, Q.raise_le_iff] using h) (le_trans (by simp [Q]) (sat.mono (Q.le_raise Y)))
  have e {ι} [Finite ι] (F : L.Sheaf ι) : Q.raise (Q.lax F) = F ⊔ Q.bot.pow ι := by rw [Q.raise_lax]; simp [Q]
  let d := Ultra.diag (ultra (Filter.hyperfilter ℕ) fun _ => Q.lin)
  refine ⟨_, _, ?_, ⟨p, d.toLax.comp Q.lax, fun f F => ?_, fun F => ?_⟩⟩
  · infer_instance
  · rw [Lax.comp_apply, Lax.comp_apply, ← d.map_map, d.eq_iff, ← Q.raise_inj, Q.raise_map, e, e, Lin.Sub.map_sup, sup_assoc,
      sup_eq_right.2 (map_le_iff.2 (pow_le_comap _ f))]
  · rw [Lax.comp_apply, d.rk_eq, hr, e, len_sup_self]

namespace Images
variable (ψ : Images V K) (f : Mat ι κ) (F F' : L.Sheaf ι) {G : L.Sheaf κ}

theorem im_sup : ψ.im (F ⊔ F') = ψ.im F ⊔ ψ.im F' := by simp [Lin.Sub.sup_eq_map, ψ.im_map]

theorem im_sup_ideal : ψ.im (F ⊔ (ideal V).pow ι) = ψ.im F := by
  rw [im_sup, rk_eq_zero.1 (show rk (ψ.im ((ideal V).pow ι)) = 0 by rw [ψ.rk_im]; simp), sup_bot_eq]

theorem im_inf_comap (l : (ideal V).pow κ ≤ G) : ψ.im (F ⊓ G.comap f) = ψ.im F ⊓ (ψ.im G).comap f := by
  refine eq_of_le_of_rk_le (le_inf (ψ.im.mono inf_le_left) (ψ.im.le_comap inf_le_right)) (le_of_eq ?_)
  rw [rk_inf_comap, exc, ← ψ.im_map, ← im_sup]
  simp only [ψ.rk_im, len_inf_comap f F l, len_sup_eq, sup_eq_left.2 l]; ring

theorem im_inf {F'} (l : (ideal V).pow ι ≤ F') : ψ.im (F ⊓ F') = ψ.im F ⊓ ψ.im F' := by simpa using ψ.im_inf_comap 1 F l

theorem rk_sheaf (h : Bdl X) : rk (ψ.im (sheaf X)) = rk X := by
  rw [ψ.rk_im, len_reduction ψ.pos.nonneg h, mul_div_cancel_left₀ _ ψ.pos.pos.ne']

theorem exists_spec [Complete K] : ∃ φ : Spec L K, ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Bdl X → φ X = ψ.im (sheaf X) := by
  have H (ι : Type) [Finite ι] : ∃ g : L.Sub ι → K.Sub ι, Continuous g ∧ ∀ X, Bdl X → g X = ψ.im (sheaf X) := by
    have e {X Y : L.Sub ι} (h : Bdl X) (h' : Bdl Y) : exc (ψ.im (sheaf X)) (ψ.im (sheaf Y)) ≤ exc X Y := by
      have b := Bdl.sup h h'
      rw [exc, exc, ψ.rk_sheaf h', ← ψ.rk_sheaf b, ← im_sup]
      exact sub_le_sub (rk_mono (ψ.im.mono (sup_le (sheaf_mono b le_sup_left) (sheaf_mono b le_sup_right)))) le_rfl
    have u := (LipschitzWith.mk_one (f := fun X : {X : L.Sub ι | Bdl X} => ψ.im (sheaf X.1))
      fun X Y => add_le_add (e X.2 Y.2) (e Y.2 X.2)).uniformContinuous
    exact ⟨_, (Degrees.dense.uniformContinuous_extend u).continuous, fun X h => Degrees.dense.extend_of_ind u ⟨X, h⟩⟩
  choose g c e using H
  refine ⟨⟨⟨g _, by simp [e], by simp [e], @fun ι κ _ _ f X Y l => ?_⟩, @fun ι _ => ?_⟩, e _ _⟩
  · suffices ∀ X Y, (g ι X).map f ≤ g κ (X.map f ⊔ Y) from map_le_iff.1 (by simpa only [sup_eq_right.2 (map_le_iff.2 l)] using this X Y)
    have := c ι; have := c κ
    refine fun X => isBundle_induction (isClosed_le (by fun_prop) (by fun_prop)) fun Y hY => ?_
    revert X
    refine isBundle_induction (isClosed_le ((Lin.Sub.continuous_map f).comp (c ι)) ((c κ).comp ((Lin.Sub.continuous_map f).sup continuous_const))) fun X hX => ?_
    rw [e _ _ hX, e _ _ (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), ← ψ.im_map]
    exact ψ.im.mono (le_sheaf (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by simp [hX]))
  · exact eq_of_eq_on_bundle₂ (fun X h => by simp only [e _ _ h, ψ.rk_sheaf h]) (continuous_rk.comp (c ι)) continuous_rk

def lying (S : Set Site) : Class K where
  Mem {ι} _ Z := ∃ F, Lies S F ∧ (ideal V).pow ι ≤ F ∧ ψ.im F = Z
  top := ⟨⊤, by simp⟩
  inf := by rintro _ _ _ _ ⟨F, h, l, rfl⟩ ⟨G, h', l', rfl⟩; exact ⟨_, (Lies S).inf h h', le_inf l l', ψ.im_inf F l'⟩
  map := by
    rintro _ _ _ _ f _ ⟨F, h, l, rfl⟩
    have : Lies S (ideal V) := ⟨∅, by simp⟩
    exact ⟨F.map f ⊔ (ideal V).pow _, by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), le_sup_right, by rw [im_sup_ideal, im_map]⟩
  comap := by
    rintro _ _ _ _ f _ ⟨F, h, l, rfl⟩
    exact ⟨F.comap f, by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), (pow_le_comap _ f).trans (comap_mono f l), by simpa using ψ.im_inf_comap f ⊤ l⟩

theorem rk_tens_sheaf {Z : K.Sub ι} (h : ψ.lying Tᶜ Z) (b : Bdl Y) (o : On T Y) : rk (Z.tens (ψ.im (sheaf Y))) = rk Z * rk Y := by
  obtain ⟨F, h, l, rfl⟩ := h
  have i : Lies Tᶜ (ideal V) := ⟨∅, by simp⟩
  have o : Lies T (sheaf Y) := let ⟨A, s, c, e⟩ := o; ⟨A, s, c, fun g hg => by simp [e g hg]⟩
  have H {F : L.Sheaf ι} (h : Lies Tᶜ F) (l : (ideal V).pow ι ≤ F) : height ((sheaf Y).tens F) = Nat.card ι * ht Y + rk Y * height F := by
    rw [← sheaf_product ⟨T, o, h⟩, height_product ⟨T, o, h⟩, show sat F = ⊤ by simpa using sat.mono l]; simp [b]
  have l' := pow_right (ι := κ) (κ := ι) (ideal V) ▸ right_mono (κ := κ) l
  rw [← tens_comm, rk_reindex, tens, ← Lax.map_left, ← Lax.map_right, ← ψ.im_inf _ l', ψ.rk_im, ψ.rk_im, len_of_ge l, len_eq, inf_assoc,
    inf_eq_right.2 l', ← pow_right, ← tens, ← tens, H h l, H (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) le_rfl]; ring

variable {φ : Spec L K} (e : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Bdl X → φ X = ψ.im (sheaf X))
include e

theorem rk_map : ∀ X : L.Sub ι, rk ((φ X).map f) = lenAt V f X / ddeg V :=
  eq_of_eq_on_bundle₂ (fun X h => by rw [e h, ← ψ.im_map, ψ.rk_im, lenAt_eq_len ψ.pos.nonneg f h])
    (continuous_rk.comp ((Lin.Sub.continuous_map f).comp φ.continuous)) ((continuous_lenAt f V).div_const _)

theorem closure_lying (c : T.Countable) (h : On Tᶜ X) : (ψ.lying Tᶜ).closure (φ X) :=
  on_induction (p := fun X => (ψ.lying Tᶜ).closure (φ X)) c h ((Class.closed_closure _ ι).preimage φ.continuous) fun X b ⟨A, s, c, fix⟩ =>
    Class.le_closure _ ⟨sheaf X ⊔ (ideal V).pow ι, ⟨A, s, c, fun g hg => by simp [fix g hg]⟩, le_sup_right, by rw [im_sup_ideal, e b]⟩

theorem rk_tens {Z : K.Sub ι} (h : spanned φ.toLax (On S) Z) (o : On Sᶜ Y) : rk (Z.tens (φ Y)) = rk Z * rk Y := by
  let P : Class K := ⟨fun Z => ∃ A ⊆ S, A.Countable ∧ ∀ T : Set Site, T.Countable → A ⊆ Tᶜ → (ψ.lying Tᶜ).closure Z, ⟨∅, by simp⟩,
    fun ⟨A, s, c, h⟩ ⟨B, s', c', h'⟩ => ⟨A ∪ B, Set.union_subset s s', c.union c', fun T c l =>
      Class.inf _ (h T c (Set.union_subset_iff.1 l).1) (h' T c (Set.union_subset_iff.1 l).2)⟩,
    fun ⟨A, s, c, h⟩ => ⟨A, s, c, fun T c l => Class.map _ (h T c l)⟩, fun ⟨A, s, c, h⟩ => ⟨A, s, c, fun T c l => Class.comap _ (h T c l)⟩⟩
  have h := h P.closure ⟨P.closed_closure, fun _ _ X h => P.le_closure <|
    let ⟨A, s, c, h⟩ := On.exists_countable h; ⟨A, s, c, fun T c l => ψ.closure_lying e c (On.mono h l)⟩⟩
  have cl (Y : L.Sub κ) : IsClosed {Z : K.Sub ι | rk (Z.tens (φ Y)) = rk Z * rk Y} := isClosed_eq (continuous_rk.comp (Lin.Sub.continuous_tens continuous_id continuous_const)) (continuous_rk.mul continuous_const)
  refine Class.closure_induction h (cl Y) fun Z ⟨A, s, c, h⟩ => ?_
  refine on_induction (p := fun Y => rk (Z.tens (φ Y)) = rk Z * rk Y) c (On.mono o (Set.compl_subset_compl.2 s))
    (isClosed_eq (continuous_rk.comp (Lin.Sub.continuous_tens continuous_const φ.continuous)) (continuous_const.mul continuous_rk)) fun Y b o => ?_
  obtain ⟨T, l, c, o⟩ := On.exists_countable o
  exact Class.closure_induction (h T c (Set.subset_compl_comm.1 l)) (cl Y) fun Z h => e b ▸ ψ.rk_tens_sheaf h b o

end Images

theorem exists_reduction (V : L.Div) : ∃ (K : Lin) (_ : Ranked K) (φ : Spec L K), Complete K ∧
    (∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι),
      (PosDiv V → rk ((φ X).map f) = lenAt V f X / ddeg V) ∧ (¬PosDiv V → rk ((φ X).map f) = rk (X.map f))) ∧
    ∀ {ι κ : Type} [Finite ι] [Finite κ] {S} {Z : K.Sub ι} {Y : L.Sub κ}, spanned φ.toLax (On S) Z → On Sᶜ Y → rk (Z.tens (φ Y)) = rk Z * rk Y := by
  by_cases p : PosDiv V
  · obtain ⟨K, _, c, ⟨ψ⟩⟩ := exists_images p
    obtain ⟨φ, e⟩ := ψ.exists_spec
    exact ⟨K, _, φ, c, fun f X => ⟨fun _ => ψ.rk_map f e X, absurd p⟩, ψ.rk_tens e⟩
  · exact ⟨L, inferInstance, (Emb.id L).toSpec, inferInstance, fun f X => ⟨fun h => absurd h p, fun _ => rfl⟩,
      fun h => Tensor.rk_tens (h _ ⟨On.closed _, fun _ _ _ h => h⟩)⟩

instance : Reductions L := Classical.choice <| by
  choose K r φ c m t using exists_reduction (L := L)
  exact ⟨⟨K, c, φ, fun h f X => (m _ f X).1 h, fun h f X => (m _ f X).2 h, t _⟩⟩

end GaussianFoundations.Reduction
end
end

-- Sheaves/Slopes/Product.lean
section
noncomputable section
namespace GaussianFoundations.Sheaf
open Lin.Sub MeasureTheory
variable {L : Lin} [World L] {ι κ : Type} {β : Type*} [Finite ι] [Finite κ] {a b : ℝ}

private abbrev both (p : Pres L ι) (q : Pres L κ) : Pres L (ι × κ) :=
  ⟨p.κ × q.κ, fun k => p.V k.1 + q.V k.2, p.X.tens q.X, p.f.tens q.f, fun _ => add_nonneg (p.nonneg _) (q.nonneg _), Bdl.tens p.bdl q.bdl⟩

variable [Sheaves L] {S : Set Site} {F' F : L.Sheaf ι} {G' G : L.Sheaf κ} {I' I J : L.Sheaf Unit}

private theorem push_both (p : Pres L ι) (q : Pres L κ) {X Y} (hX : Bdl X) (hY : Bdl Y) (i : Indep X Y) :
    Sheaves.product (p.push X) (q.push Y) = (both p q).push (X.tens Y) := by
  have := apart_sheaf i
  have h : Apart (sheaf X ⊓ ideals p.V) (sheaf Y ⊓ ideals q.V) := (this.inf_right .ideals_right).inf_left .ideals_left
  have t := Bdl.tens hX hY
  refine (map_product_map _ _ h).trans (congrArg _ (eq_of_le (le_inf (le_sheaf t (by simp [sat_product h, hX, hY])) ?_) ?_ ?_))
  · refine fun x hx => mem_ideals.2 fun k => ?_
    have m {μ : Type} [Finite μ] (H : L.Sheaf μ) (V : μ → L.Div) j : (H ⊓ ideals V).map (.pull fun _ => j) ≤ ideal (V j) :=
      map_le_iff.2 fun y hy => by simpa using mem_ideals.1 (mem_inf.1 hy).2 j
    have l := product_mono .ideal_left .ideal_left (m (sheaf X) p.V k.1) (m (sheaf Y) q.V k.2)
    rw [map_product_map _ _ h, ideal_product (p.nonneg _) (q.nonneg _), map_le_iff] at l
    simpa using l hx
  · simp [sat_product h, hX, hY, t]
  · rw [height_product h, height_inf_ideals p.nonneg hX, height_inf_ideals q.nonneg hY, height_inf_ideals (both p q).nonneg t]
    simp only [neg_add]
    rw [GaussianFoundations.deg_tens (fun k => -p.V k) (fun k => -q.V k) hX hY i]; simp [hX, hY]

section
variable (hF' : Lies S F') (hF : Lies S F) (hG' : Lies Sᶜ G') (hG : Lies Sᶜ G)
include hF' hF hG' hG

omit hF' hG' in
theorem quotProduct_le (l : F' ≤ F) (l' : G' ≤ G) : Sheaves.product F' G ⊔ Sheaves.product F G' ≤ Sheaves.product F G :=
  sup_le (product_mono_left ⟨S, hF, hG⟩ l) (product_mono_right ⟨S, hF, hG⟩ l')

theorem sat_quotProduct : sat (Sheaves.product F' G ⊔ Sheaves.product F G') = (sat F').tens (sat G) ⊔ (sat F).tens (sat G') := by
  rw [Hom.map_sup, sat_product ⟨S, hF', hG⟩, sat_product ⟨S, hF, hG'⟩]

theorem rk_quotProduct (l : F' ≤ F) (l' : G' ≤ G) :
    rk (sat (Sheaves.product F G)) - rk (sat (Sheaves.product F' G ⊔ Sheaves.product F G')) = (rk (sat F) - rk (sat F')) * (rk (sat G) - rk (sat G')) := by
  have e : sat (Sheaves.product F' G) ⊓ sat (Sheaves.product F G') = sat (Sheaves.product F' G') := by
    rw [sat_product ⟨S, hF', hG⟩, sat_product ⟨S, hF, hG'⟩, sat_product ⟨S, hF', hG'⟩]; apply GaussianFoundations.Lin.Sub.ext; intro; simp only [mem_inf, mem_tens]
    exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, fun _ => sat.mono l' (h.2 _)⟩, fun _ => sat.mono l (h.1 _), h.2⟩⟩
  have r := rk_sup_add_inf (sat (Sheaves.product F' G)) (sat (Sheaves.product F G'))
  rw [e, rk_product ⟨S, hF', hG⟩, rk_product ⟨S, hF, hG'⟩, rk_product ⟨S, hF', hG'⟩] at r
  rw [Hom.map_sup, rk_product ⟨S, hF, hG⟩]; linarith

variable (s : F ⊓ sheaf (sat F') = F') (t : G ⊓ sheaf (sat G') = G')
include s t

theorem saturated_quotProduct : Sheaves.product F G ⊓ sheaf (sat (Sheaves.product F' G ⊔ Sheaves.product F G')) = Sheaves.product F' G ⊔ Sheaves.product F G' := by
  have e := product_inf_sheaf_sup ⟨S, hF, hG⟩ ⟨S, hF, lies_sheaf (Lies.on_sat hG')⟩ ⟨S, lies_sheaf (Lies.on_sat hF'), hG⟩ (Apart.indep ⟨S, hF', hG'⟩)
    (isBundle_sat F') (isBundle_sat G')
  rw [s, t] at e
  have b := Bdl.sup (Bdl.left (κ := κ) (isBundle_sat F')) (Bdl.right (isBundle_sat G'))
  exact le_antisymm ((inf_le_inf_left _ (sheaf_mono b ((le_sheaf_iff b).1 (e.ge.trans inf_le_right)))).trans e.le)
    (le_inf (e.ge.trans inf_le_left) (le_sheaf_sat _))

theorem height_quotProduct : height (Sheaves.product F' G ⊔ Sheaves.product F G') - height (Sheaves.product F G) =
    (rk (sat G) - rk (sat G')) * (height F' - height F) + (rk (sat F) - rk (sat F')) * (height G' - height G) := by
  have e := height_product_sup ⟨S, hF, hG⟩ ⟨S, hF', hG⟩ ⟨S, hF, lies_sheaf (Lies.on_sat hG')⟩ ⟨S, hF', lies_sheaf (Lies.on_sat hG')⟩ (le_of_saturated s)
  rw [t] at e
  rw [e, height_product ⟨S, hF, hG⟩, height_product ⟨S, hF', hG⟩, height_product ⟨S, hF, hG'⟩, height_product ⟨S, hF', hG'⟩]; ring

private theorem adds : Law (Sheaves.product F' G ⊔ Sheaves.product F G') (Sheaves.product F G) = Law F' F ∗ Law G' G ∧ ∀ v w, H0 (Sheaves.product F' G ⊔ Sheaves.product F G') (Sheaves.product F G) (v + w) ≤
    (rk (sat G) - rk (sat G')) * H0 F' F v + (rk (sat F) - rk (sat F')) * H0 G' G w := by
  obtain ⟨p, q, rfl, rfl, i, i₀, i₁, i₂⟩ : ∃ (p : Pres L ι) (q : Pres L κ), p.val = F ∧ q.val = G ∧
      Indep ((p.lift F').prod p.X) ((q.lift G').prod q.X) ∧ Indep p.X q.X ∧ Indep (p.lift F') q.X ∧ Indep p.X (q.lift G') := by
    obtain ⟨p, q, e, e', i⟩ := Apart.exists_pres ⟨S, Class.prod _ hF' hF, Class.prod _ hG' hG⟩
    have parts {ι : Type} [Finite ι] {p : Pres L (ι ⊕ ι)} {F' F : L.Sheaf ι} (e : p.val = F'.prod F) :
        sat F' = (p.X.map p.f).map .fst ∧ (p.map .snd).val = F := by
      rw [← p.sat_val, ← Hom.map_map, p.val_map, e, map_fst_prod, map_snd_prod]; simp
    refine ⟨p.map .snd, q.map .snd, (parts e).2, (parts e').2, ?_⟩
    simp only [Pres.lift, (parts e).1, (parts e').1]
    refine ⟨?_, i, ?_, ?_⟩ <;> (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))
  have e : (both p q).val = Sheaves.product p.val q.val := (push_both p q p.bdl q.bdl i₀).symm
  have A := twisted_slopes_add_of_indep (fun k => -p.V k) (fun k => -q.V k) (p.alike s).source (q.alike t).source i
  rw [show (fun k : p.κ × q.κ => -p.V k.1 + -q.V k.2) = fun k => -(both p q).V k from funext fun _ => (neg_add ..).symm] at A
  have k := (both p q).alike (e ▸ saturated_quotProduct hF' hF hG' hG s t : (both p q).val ⊓ sheaf (sat (Sheaves.product F' q.val ⊔ Sheaves.product p.val G')) = _)
  rw [e] at k
  have rp := (p.alike s).rank_eq; have rq := (q.alike t).rank_eq
  rw [one_mul] at rp rq
  have z : (p.lift F').tens q.X ⊔ p.X.tens (q.lift G') = (both p q).lift (Sheaves.product F' q.val ⊔ Sheaves.product p.val G') := by
    refine eq_of_le_of_rk_le (le_inf A.pair.le (map_le_iff.1 ?_)) ?_
    · have e₁ := congrArg (fun H => sat H) (push_both p q (p.bundle_lift F') q.bdl i₁)
      have e₂ := congrArg (fun H => sat H) (push_both p q p.bdl (q.bundle_lift G') i₂)
      rw [p.push_lift, s, (both p q).sat_push (Bdl.tens (p.bundle_lift F') q.bdl)] at e₁
      rw [q.push_lift, t, (both p q).sat_push (Bdl.tens p.bdl (q.bundle_lift G'))] at e₂
      rw [Lin.Sub.map_sup, Hom.map_sup]; exact sup_le_sup e₁.ge e₂.ge
    · have r := rk_quotProduct hF' hF hG' hG (le_of_saturated s) (le_of_saturated t)
      rw [rp, rq, ← A.rk_eq, k.rank_eq] at r; linarith
  rw [← z] at k
  refine ⟨?_, fun v w => ?_⟩
  · simp only [Law, k.law_eq, (p.alike s).law_eq, (q.alike t).law_eq, ENNReal.ofReal_one, one_smul]; exact A.law_eq
  · have := A.h0_le_add (-v) (v + w)
    simp only [H0_eq, k.h0_eq, (p.alike s).h0_eq, (q.alike t).h0_eq, rp, rq, neg_neg, neg_add_cancel_left] at this ⊢; linarith

theorem Law_quotProduct : Law (Sheaves.product F' G ⊔ Sheaves.product F G') (Sheaves.product F G) = Law F' F ∗ Law G' G := (adds hF' hF hG' hG s t).1

theorem H0_quotProduct_le (v w : ℝ) : H0 (Sheaves.product F' G ⊔ Sheaves.product F G') (Sheaves.product F G) (v + w) ≤
    (rk (sat G) - rk (sat G')) * H0 F' F v + (rk (sat F) - rk (sat F')) * H0 G' G w := (adds hF' hF hG' hG s t).2 v w

omit s t

theorem H1_quotProduct_le (l : F' ≤ F) (l' : G' ≤ G) (v w : ℝ) : H1 (Sheaves.product F' G ⊔ Sheaves.product F G') (Sheaves.product F G) (v + w) ≤
    (rk (sat G) - rk (sat G')) * H1 F' F v + (rk (sat F) - rk (sat F')) * H1 G' G w := by
  have closure {ι : Type} [Finite ι] {S} {F' F : L.Sheaf ι} (h' : Lies S F') (h : Lies S F) (l : F' ≤ F) :
      ∃ K, Lies S K ∧ F' ≤ K ∧ sat K = sat F' ∧ F ⊓ sheaf (sat K) = K := by
    have e : sat (F ⊓ sheaf (sat F')) = sat F' := by simpa using sat.mono l
    exact ⟨_, Class.inf _ h (lies_sheaf (Lies.on_sat h')), le_inf l (le_sheaf_sat _), e, by rw [e]⟩
  obtain ⟨K, hK, m, e, s⟩ := closure hF' hF l
  obtain ⟨M, hM, m', e', t⟩ := closure hG' hG l'
  have u := le_of_saturated s; have u' := le_of_saturated t
  rw [← H1_quot_torsion m u e.le, ← H1_quot_torsion m' u' e'.le, ← e, ← e',
    ← H1_quot_torsion (sup_le_sup (product_mono_left ⟨S, hK, hG⟩ m) (product_mono_right ⟨S, hF, hM⟩ m')) (quotProduct_le hF hG u u')
      (by rw [sat_quotProduct hK hF hM hG, sat_quotProduct hF' hF hG' hG, e, e'])]
  simp only [H1, rk_quotProduct hK hF hM hG u u', height_quotProduct hK hF hM hG s t]
  linarith [H0_quotProduct_le hK hF hM hG s t v w]

theorem Below.quotProduct (l : F' ≤ F) (l' : G' ≤ G) (H : Below F' F a) (H' : Below G' G b) : Below (Sheaves.product F' G ⊔ Sheaves.product F G') (Sheaves.product F G) (a + b) := by
  rw [below_iff (quotProduct_le hF hG l l'), neg_add]
  simpa [H.H0_eq l, H'.H0_eq l'] using H0_quotProduct_le hF' hF hG' hG (H.saturated l) (H'.saturated l') (-a) (-b)

theorem Above.quotProduct (l : F' ≤ F) (l' : G' ≤ G) (H : Above F' F a) (H' : Above G' G b) : Above (Sheaves.product F' G ⊔ Sheaves.product F G') (Sheaves.product F G) (a + b) := by
  rw [above_iff (quotProduct_le hF hG l l'), neg_add]
  simpa [H.H1_eq l, H'.H1_eq l'] using H1_quotProduct_le hF' hF hG' hG l l' (-a) (-b)

end

theorem Law_product : Apart F G → Law ⊥ (Sheaves.product F G) = Law ⊥ F ∗ Law ⊥ G := fun ⟨_, h, h'⟩ => by
  simpa using Law_quotProduct (Class.bot _) h (Class.bot _) h' (by simp) (by simp)

theorem H0_product_le (F : L.Sheaf ι) (G : L.Sheaf κ) (v w : ℝ) : H0 ⊥ (Sheaves.product F G) (v + w) ≤ rk (sat G) * H0 ⊥ F v + rk (sat F) * H0 ⊥ G w := by
  by_cases h : Apart F G
  · obtain ⟨S, h, h'⟩ := h; simpa [rk_bot] using H0_quotProduct_le (Class.bot _) h (Class.bot _) h' (by simp) (by simp) v w
  · rw [product_of_not_apart h, H0_self]; apply add_nonneg <;> exact mul_nonneg (rk_nonneg _) (H0_nonneg bot_le _)

theorem H1_product_le (F : L.Sheaf ι) (G : L.Sheaf κ) (v w : ℝ) : H1 ⊥ (Sheaves.product F G) (v + w) ≤ rk (sat G) * H1 ⊥ F v + rk (sat F) * H1 ⊥ G w := by
  by_cases h : Apart F G
  · obtain ⟨S, h, h'⟩ := h; simpa [rk_bot] using H1_quotProduct_le (Class.bot _) h (Class.bot _) h' bot_le bot_le v w
  · rw [product_of_not_apart h, H1_self]; apply add_nonneg <;> exact mul_nonneg (rk_nonneg _) (H1_nonneg bot_le _)

theorem le_H0_product (h : Apart F G) (m : height G ≤ -a * rk (sat G)) (w : ℝ) : rk (sat G) * H0 ⊥ F (w + a) ≤ H0 ⊥ (Sheaves.product F G) w := by
  have k : Apart (Step ⊥ F (-(w + a))) G := h.imp fun _ h => ⟨Lies.Step (Class.bot _) h.1 _, h.2⟩
  refine le_trans ?_ (le_H0 bot_le (product_mono_left h (Step_le bot_le (-(w + a)))) w)
  have e := H0_Step (bot_le (a := F)) (-(w + a))
  rw [neg_neg] at e
  simp only [e, height_product k, rk_product k, height_bot, Lax.map_bot, rk_bot]
  linarith [mul_le_mul_of_nonneg_left m (rk_nonneg (sat (Step ⊥ F (-(w + a)))))]

theorem Below.product (H : Below ⊥ F a) (H' : Below ⊥ G b) : Below ⊥ (Sheaves.product F G) (a + b) := by
  rw [below_iff bot_le, neg_add]; simpa [H.H0_eq bot_le, H'.H0_eq bot_le] using H0_product_le F G (-a) (-b)

theorem Above.product (H : Above ⊥ F a) (H' : Above ⊥ G b) : Above ⊥ (Sheaves.product F G) (a + b) := by
  rw [above_iff bot_le, neg_add]; simpa [H.H1_eq bot_le, H'.H1_eq bot_le] using H1_product_le F G (-a) (-b)

theorem H0_smul (I : L.Sheaf Unit) (F : L.Sheaf ι) (w : ℝ) : H0 ⊥ (I • F) w = H0 ⊥ (Sheaves.product I F) w := by
  rw [← H0_reindex (.punitProd ι) (bot_le (a := Sheaves.product I F)), reindex_eq_map _ ⊥, Lin.Sub.map_bot, smul_def]

theorem H1_smul (I : L.Sheaf Unit) (F : L.Sheaf ι) (w : ℝ) : H1 ⊥ (I • F) w = H1 ⊥ (Sheaves.product I F) w := by
  rw [← H1_reindex (.punitProd ι) (bot_le (a := Sheaves.product I F)), reindex_eq_map _ ⊥, Lin.Sub.map_bot, smul_def]

theorem H0_quotSmul (h : Apart I F) (l : I' ≤ I) (l' : F' ≤ F) (w : ℝ) : H0 (I' • F ⊔ I • F') (I • F) w = H0 (Sheaves.product I' F ⊔ Sheaves.product I F') (Sheaves.product I F) w := by
  simp only [← H0_reindex (.punitProd ι) (sup_le (product_mono_left h l) (product_mono_right h l')), smul_def, reindex_eq_map, Lin.Sub.map_sup]

theorem H1_quotSmul (h : Apart I F) (l : I' ≤ I) (l' : F' ≤ F) (w : ℝ) : H1 (I' • F ⊔ I • F') (I • F) w = H1 (Sheaves.product I' F ⊔ Sheaves.product I F') (Sheaves.product I F) w := by
  simp only [← H1_reindex (.punitProd ι) (sup_le (product_mono_left h l) (product_mono_right h l')), smul_def, reindex_eq_map, Lin.Sub.map_sup]

theorem Below.smul (H : Below ⊥ I a) (H' : Below ⊥ F b) : Below ⊥ (I • F) (a + b) := by
  rw [below_iff bot_le, H0_smul, ← below_iff bot_le]; exact H.product H'

theorem Above.smul (H : Above ⊥ I a) (H' : Above ⊥ F b) : Above ⊥ (I • F) (a + b) := by
  rw [above_iff bot_le, H1_smul, ← above_iff bot_le]; exact H.product H'

theorem Below.finsetProd {s : Finset β} {I : β → L.Sheaf Unit} {a : β → ℝ} (H : ∀ k ∈ s, Below ⊥ (I k) (a k)) :
    Below ⊥ (∏ k ∈ s, I k) (∑ k ∈ s, a k) := by
  induction s using Finset.cons_induction with
  | empty => exact below_bot _
  | cons k s _ ih => rw [Finset.forall_mem_cons] at H; rw [Finset.prod_cons, Finset.sum_cons]; exact H.1.smul (ih H.2)

theorem Above.finsetProd {s : Finset β} {I : β → L.Sheaf Unit} {a : β → ℝ} (H : ∀ k ∈ s, Above ⊥ (I k) (a k)) :
    Above ⊥ (∏ k ∈ s, I k) (∑ k ∈ s, a k) := by
  induction s using Finset.cons_induction with
  | empty => exact above_top _
  | cons k s _ ih => rw [Finset.forall_mem_cons] at H; rw [Finset.prod_cons, Finset.sum_cons]; exact H.1.smul (ih H.2)

variable {V : L.Div} (hV : 0 ≤ V)
include hV

theorem below_ideal : Below ⊥ (ideal V) (-ddeg V) := fun G _ l => by
  have := height_anti (le_inf (le_sheaf_sat G) (fun x h => mem_pow.2 fun _ => l h : G ≤ (ideal V).pow Unit)) (by simp)
  rw [height_inf_ideal hV (isBundle_sat G)] at this
  simp only [height_bot, Lax.map_bot, rk_bot]; linarith [ht_nonneg (isBundle_sat G)]

theorem H0_ideal_smul (F : L.Sheaf ι) (w : ℝ) : H0 ⊥ (ideal V • F) w = H0 ⊥ F (w - ddeg V) := by
  rw [smul_eq_reindex, ← Lin.Sub.map_bot (.pull (Equiv.prodPUnit ι).symm), ← reindex_eq_map, H0_reindex _ bot_le]
  exact le_antisymm (by simpa [(below_ideal hV).H0_eq bot_le] using H0_product_le F (ideal V) (w - ddeg V) (ddeg V))
    (by simpa [sub_eq_add_neg] using le_H0_product (F := F) (a := -ddeg V) (.ideal_right (V := V)) (by simp [height_ideal hV]) w)

theorem H1_ideal_smul (F : L.Sheaf ι) (w : ℝ) : H1 ⊥ (ideal V • F) w = H1 ⊥ F (w - ddeg V) := by
  simp only [H1, H0_ideal_smul hV, height_ideal_smul hV, sat_ideal_smul, Lax.map_bot, rk_bot]; ring

end GaussianFoundations.Sheaf
end
end

-- Sheaves/Slopes/Defs.lean
section
namespace GaussianFoundations.Sheaf

class Slopes (L : Lin) [World L] [Sheaves L] : Prop

instance (L : Lin) [World L] [Sheaves L] : Slopes L := ⟨⟩

end GaussianFoundations.Sheaf
end

-- RiemannRoch/Defs.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf
variable {L : Lin} [World L] {I : Type*}

structure Constants (L : Lin) [World L] extends Class L where
  ample : toClass.Ample
  neutral {ι : Type} [Finite ι] {X : L.Sub ι} : toClass X → Neutral X

instance : CoeFun (Constants L) fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → Prop := ⟨fun C => @Class.Mem _ C.toClass⟩

def Class.HasSteps (P : Class L) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃Y' Y : L.Sub ι⦄, IsSubbundlePair Y' Y → P Y' → P Y → ∀ a, P (step Y' Y a)

def Class.stepClosure (P : Class L) : Class L := sInf {Q | P ≤ Q ∧ Q.Closed ∧ Q.HasSteps}

namespace Constants
variable (C : Constants L) (A : I → L.Sub Unit)

def expr : Class L := C.adjoin fun p : Equiv.Perm Site × I => perm p.1 (A p.2)

def algebraic : Class L := (C.expr A).closure

def regular : Class L := (C.algebraic A).stepClosure

def sheaves [Core L] : Class (Core.lin L) := images (C.regular A)

def sheavesOff [Moves L] (S : Set Site) : Class (Core.lin L) := C.sheaves A ⊓ Lies Sᶜ

end Constants

def Mat.widen {j k : ℕ} (h : j ≤ k) : Mat (Fin j) (Fin k) := .extend (Fin.castLE h)

structure Sections [Sheaves L] (C : Constants L) (A : I → L.Sub Unit) where
  sites : Set Site
  countable : sites.Countable
  T (k : ℕ) (w : ℝ) : L.Sub (Fin k)
  Γ {ι : Type} [Finite ι] (k : ℕ) (F : L.Sheaf ι) : L.Sub (Fin k × ι)
  const_T (k w) : C (T k w)
  on_T (k w) : On sites (T k w)
  T_mono (k) : Monotone (T k)
  rk_T {k : ℕ} {w : ℝ} : 0 ≤ w → w ≤ k → rk (T k w) = w
  map_T {j k : ℕ} (h : j ≤ k) {w : ℝ} : w ≤ j → (T j w).map (.widen h) = T k w
  const_Γ {ι : Type} [Finite ι] (k) (F : L.Sheaf ι) : C (Γ k F)
  Γ_move {ι : Type} [Finite ι] (k) {g : Equiv.Perm Site} (F : L.Sheaf ι) : (∀ s ∈ sites, g s = s) → Γ k (move g F) = perm g (Γ k F)
  Γ_inf {ι : Type} [Finite ι] (k) {F G : L.Sheaf ι} : C.sheavesOff A sites F → C.sheavesOff A sites G → Γ k (F ⊓ G) = Γ k F ⊓ Γ k G
  Γ_comap {ι κ : Type} [Finite ι] [Finite κ] (k) (f : Mat κ ι) {F : L.Sheaf ι} :
    C.sheavesOff A sites F → Γ k (F.comap f) = (Γ k F).comap (f.right (Fin k))
  Γ_const {ι : Type} [Finite ι] (k) {X : L.Sub ι} : C X → On sitesᶜ X → Γ k (sheaf X) = X.right (Fin k)
  comap_widen {ι : Type} [Finite ι] {j k : ℕ} (h : j ≤ k) (F : L.Sheaf ι) : (Γ k F).comap ((Mat.widen h).left ι) = Γ j F
  rk_inf_T {ι : Type} [Finite ι] {k : ℕ} {w : ℝ} {F : L.Sheaf ι} :
    C.sheavesOff A sites F → 0 ≤ w → w ≤ k → rk (Γ k F ⊓ (T k w).left ι) = H0 ⊥ F w
  generation {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {k : ℕ} {w w' : ℝ} {F : L.Sheaf ι} :
    C.sheavesOff A sites F → 0 ≤ w → w ≤ w' → w' ≤ k →
    (w' - w) * rk ((sat F).map f) - H1 ⊥ F w ≤ exc ((Γ k F ⊓ (T k w').left ι).map (f.right (Fin k))) ((T k w).left κ)

abbrev Sections.Dom [Sheaves L] {C : Constants L} {A : I → L.Sub Unit} (σ : Sections C A) : Class (Core.lin L) := C.sheavesOff A σ.sites

end GaussianFoundations
end
end

-- RiemannRoch/Regular.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf Equiv
variable {L : Lin} [World L] {I J : Type*} {ι κ : Type} [Finite ι] [Finite κ] {X Y Y' : L.Sub ι} {S S' : Set Site} {P Q : Class L}

namespace Class

theorem le_stepClosure (P : Class L) : P ≤ P.stepClosure := le_sInf fun _ h => h.1
theorem stepClosure_le (l : P ≤ Q) (c : Q.Closed) (s : Q.HasSteps) : P.stepClosure ≤ Q := sInf_le ⟨l, c, s⟩

theorem closed_stepClosure (P : Class L) : P.stepClosure.Closed := by
  rw [stepClosure, sInf_eq_iInf]; exact closed_iInf fun _ => closed_iInf fun h => h.2.1

theorem hasSteps_stepClosure (P : Class L) : P.stepClosure.HasSteps := fun _ _ _ _ s h h' a Q m => m.2.2 s (h Q m) (h' Q m) a

theorem HasSteps.perm (h : P.HasSteps) (g : Perm Site) : (P.preimage (perm g).toHom).HasSteps := fun _ _ Y' Y s m m' a => by
  rw [preimage_apply]
  exact step_perm g s a ▸ h ⟨by simpa using s.1, by simpa using s.2, by simpa using s.3⟩ m m' a

end Class

namespace Constants
variable {C : Constants L} {A : I → L.Sub Unit} {B : J → L.Sub Unit}

theorem closed (C : Constants L) : C.Closed := C.ample.closed
protected theorem perm (C : Constants L) (g : Perm Site) (h : C X) : C (perm g X) := C.ample.perm g h
@[simp] theorem perm_iff {g : Perm Site} : C (perm g X) ↔ C X := ⟨fun h => by simpa using C.perm g⁻¹ h, C.perm g⟩
theorem bundle_of_constant (C : Constants L) (h : C X) : Bdl X := (C.neutral h).1
theorem ht_eq (C : Constants L) (h : C X) : ht X = 0 := (C.neutral h).2

theorem expr_le : C.expr A ≤ P ↔ C.toClass ≤ P ∧ ∀ g i, P (perm g (A i)) := by rw [expr, Class.adjoin_le, Prod.forall]
theorem algebraic_le (c : P.Closed) : C.algebraic A ≤ P ↔ C.toClass ≤ P ∧ ∀ g i, P (perm g (A i)) := c.closure_le.trans expr_le

theorem regular_le (c : P.Closed) (s : P.HasSteps) (l : C.toClass ≤ P) (h : ∀ g i, P (perm g (A i))) : C.regular A ≤ P :=
  Class.stepClosure_le ((algebraic_le c).2 ⟨l, h⟩) c s

theorem expr_const (h : C X) : C.expr A X := (expr_le.1 le_rfl).1 h
@[simp] theorem expr_copy (g i) : C.expr A (perm g (A i)) := (expr_le.1 le_rfl).2 g i
@[simp] theorem expr_self (i) : C.expr A (A i) := by simpa using expr_copy (C := C) (A := A) 1 i
theorem algebraic_of_expr (h : C.expr A X) : C.algebraic A X := Class.le_closure _ h
theorem regular_of_algebraic (h : C.algebraic A X) : C.regular A X := Class.le_stepClosure _ h
theorem regular_of_expr (h : C.expr A X) : C.regular A X := regular_of_algebraic (algebraic_of_expr h)
theorem algebraic_const (h : C X) : C.algebraic A X := algebraic_of_expr (expr_const h)
theorem regular_const (h : C X) : C.regular A X := regular_of_expr (expr_const h)
@[simp] theorem algebraic_copy (g i) : C.algebraic A (perm g (A i)) := algebraic_of_expr (expr_copy g i)
@[simp] theorem regular_copy (g i) : C.regular A (perm g (A i)) := regular_of_expr (expr_copy g i)
@[simp] theorem algebraic_self (i) : C.algebraic A (A i) := algebraic_of_expr (expr_self i)
@[simp] theorem regular_self (i) : C.regular A (A i) := regular_of_expr (expr_self i)
theorem closed_algebraic : (C.algebraic A).Closed := Class.closed_closure _
theorem closed_regular : (C.regular A).Closed := Class.closed_stepClosure _

theorem regular_step (s : IsSubbundlePair Y' Y) (h' : C.regular A Y') (h : C.regular A Y) (a) : C.regular A (step Y' Y a) :=
  Class.hasSteps_stepClosure _ s h' h a

theorem isBundle_of_expr (b : ∀ i, Bdl (A i)) (h : C.expr A X) : Bdl X := expr_le.2 ⟨fun _ _ _ => C.bundle_of_constant, by simpa using b⟩ h

theorem expr_perm (g) (h : C.expr A X) : C.expr A (perm g X) :=
  (expr_le (P := (C.expr A).preimage (perm g).toHom)).2 ⟨fun _ _ _ h => expr_const (C.perm g h), fun g' i => by
    simpa only [perm_mul, Class.preimage_apply] using expr_copy (C := C) (A := A) (g * g') i⟩ h

theorem algebraic_perm (g) (h : C.algebraic A X) : C.algebraic A (perm g X) :=
  (closed_algebraic.preimage (perm g)).closure_le.2 (fun _ _ _ h => algebraic_of_expr (expr_perm g h)) h

theorem regular_perm (g) (h : C.regular A X) : C.regular A (perm g X) :=
  Class.stepClosure_le (Q := (C.regular A).preimage (perm g).toHom) (fun _ _ _ h => regular_of_algebraic (algebraic_perm g h))
    (closed_regular.preimage (perm g)) ((Class.hasSteps_stepClosure _).perm g) h

theorem ample_algebraic : (C.algebraic A).Ample :=
  ⟨⟨closed_algebraic, fun g _ => algebraic_perm g⟩, fun ι _ _ => (C.ample.packing ι).imp fun _ h => ⟨h.1, algebraic_const h.2⟩⟩

theorem ample_regular : (C.regular A).Ample :=
  ⟨⟨closed_regular, fun g _ => regular_perm g⟩, fun ι _ _ => (C.ample.packing ι).imp fun _ h => ⟨h.1, regular_const h.2⟩⟩

theorem algebraic_mono (h : ∀ j, C.algebraic A (B j)) : C.algebraic B ≤ C.algebraic A :=
  (algebraic_le closed_algebraic).2 ⟨fun _ _ _ => algebraic_const, fun g j => algebraic_perm g (h j)⟩

theorem regular_mono (h : ∀ j, C.regular A (B j)) : C.regular B ≤ C.regular A :=
  regular_le closed_regular (Class.hasSteps_stepClosure _) (fun _ _ _ => regular_const) fun g j => regular_perm g (h j)

theorem regular_dense : C.regular A ≤ (C.regular A ⊓ Bdl).closure ↔ ∀ g i, (C.regular A ⊓ Bdl).closure (perm g (A i)) := by
  refine ⟨fun h g i => h (regular_copy g i), regular_le (Class.closed_closure _) (fun _ _ _ _ s h' h a => ?_) fun _ _ _ h => ?_⟩
  · have l := (closed_regular (C := C) (A := A)).closure_le.2 (inf_le_left (b := Bdl))
    exact Class.le_closure _ ⟨regular_step s (l h') (l h) a, bundle_step s a⟩
  · exact Class.le_closure _ ⟨regular_const h, C.bundle_of_constant h⟩

theorem exists_regular_subbundle_near (b : ∀ i, Bdl (A i)) (h : C.regular A X) {ε : ℝ} (p : 0 < ε) : ∃ Y, (C.regular A Y ∧ Bdl Y) ∧ dist X Y < ε :=
  Class.closure_iff.1 (regular_dense.2 (fun g i => Class.le_closure _ ⟨regular_copy g i, by simpa using b i⟩) h) ε p

variable [Sheaves L] {F : L.Sheaf ι} {G : L.Sheaf κ}

theorem sheaves_sheaf (h : C.regular A X) : C.sheaves A (sheaf X) := images_sheaf h
theorem sheaves_const (h : C X) : C.sheaves A (sheaf X) := images_sheaf (regular_const h)
theorem regular_sat (h : C.sheaves A F) : C.regular A (sat F) := sat_of_images h
theorem sheaves_move (g) (h : C.sheaves A F) : C.sheaves A (move g F) := images_move (fun _ => regular_perm g) h
@[simp] theorem sheaves_move_iff {g} : C.sheaves A (move g F) ↔ C.sheaves A F := ⟨fun h => by simpa using sheaves_move g⁻¹ h, sheaves_move g⟩
theorem sheaves_product (h : C.sheaves A F) (h' : C.sheaves A G) : C.sheaves A (Sheaves.product F G) := images_product (fun g _ => regular_perm g) h h'
theorem sheaves_smul {G : L.Sheaf Unit} (h : C.sheaves A G) (h' : C.sheaves A F) : C.sheaves A (G • F) := images_smul (fun g _ => regular_perm g) h h'
theorem sheaves_mul {F G : L.Sheaf Unit} (h : C.sheaves A F) (h' : C.sheaves A G) : C.sheaves A (F * G) := sheaves_smul h h'
theorem sheaves_mono (h : ∀ j, C.regular A (B j)) : C.sheaves B ≤ C.sheaves A := images_mono (regular_mono h)

theorem sheavesOff_iff : C.sheavesOff A S F ↔ C.sheaves A F ∧ Lies Sᶜ F := .rfl
theorem sheavesOff_sheaf (h : C.regular A X) (o : On Sᶜ X) : C.sheavesOff A S (sheaf X) := ⟨sheaves_sheaf h, lies_sheaf o⟩
theorem sheavesOff_anti (l : S' ⊆ S) (h : C.sheavesOff A S F) : C.sheavesOff A S' F := ⟨h.1, Lies.mono h.2 (Set.compl_subset_compl.2 l)⟩

theorem sheavesOff_move (g : Perm Site) (h : C.sheavesOff A S F) : C.sheavesOff A (g '' S) (move g F) :=
  ⟨sheaves_move g h.1, Set.image_compl_eq g.bijective ▸ Lies.image h.2 g⟩

theorem sheavesOff_eq (c : S.Countable) : C.sheavesOff A S = images (C.regular A ⊓ On Sᶜ) := by
  refine le_antisymm ?_ ?_
  · rintro ι _ F ⟨⟨κ, _, X, f, r, b, e⟩, l⟩
    obtain ⟨T, t, o⟩ := exists_on X
    obtain ⟨g, m, d⟩ := Lies.exists_move l c disjoint_compl_left t
    exact ⟨κ, ‹_›, perm g X, f, ⟨regular_perm g r, On.compl (On.image o g) d⟩, by simpa, by rw [← m, ← e]; simp⟩
  · rintro ι _ F ⟨κ, _, X, f, r, b, rfl⟩
    exact Class.map _ (sheavesOff_sheaf r.1 r.2)

end Constants
end GaussianFoundations
end
end

-- RiemannRoch/Basic.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf Equiv Filter Topology
variable {L : Lin} {I J β : Type*} {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {i j k : ℕ} {v w w' : ℝ}

namespace Mat
variable {M : Type} [AddCommGroup M]

@[simp] theorem widen_app (h : j ≤ k) (x : Fin j → M) : (widen h).app x = fun a : Fin k => if l : a.1 < j then x ⟨a, l⟩ else 0 := by
  ext a; rw [widen, extend_app]; split
  · exact (Fin.castLE_injective h).extend_apply x 0 ⟨a, ‹_›⟩
  · exact Function.extend_apply' _ _ _ (by rintro ⟨b, rfl⟩; simp at *)

@[simp] theorem widen_self : widen (le_refl k) = 1 := by apply GaussianFoundations.Mat.ext; intro _ _; simp
theorem widen_comp (h : i ≤ j) (h' : j ≤ k) : (widen h').comp (widen h) = widen (h.trans h') := by
  apply GaussianFoundations.Mat.ext; intro _ _; simp only [comp_app, widen_app]; grind

omit [Finite ι] in
theorem widen_left_injective (h : j ≤ k) : Function.Injective (((widen h).left ι).app (M := M)) := fun x y e =>
  funext fun p => by simpa using congrFun e (p.1.castLE h, p.2)

end Mat

theorem Lin.Sub.comap_map_widen (h : j ≤ k) (X : L.Sub (Fin j × ι)) : (X.map ((Mat.widen h).left ι)).comap ((Mat.widen h).left ι) = X := by
  apply GaussianFoundations.Lin.Sub.ext; intro; simp only [mem_comap, mem_map, (Mat.widen_left_injective h).eq_iff, exists_eq_right]

@[simp] theorem rk_map_widen [Ranked L] (h : j ≤ k) (X : L.Sub (Fin j × ι)) : rk (X.map ((Mat.widen h).left ι)) = rk X :=
  rk_map_eq fun _ _ e => Mat.widen_left_injective h (e.trans (map_zero _).symm)

namespace Sections
variable [World L] [Sheaves L] {C : Constants L} {A : I → L.Sub Unit} (σ : Sections C A) {F G : L.Sheaf ι} {X : L.Sub ι} {S : Set Site}
  {g : Perm Site}
@[simp] alias fgx250_1 := const_T
@[simp] alias fgx250_2 := const_Γ
@[simp] alias fgx250_3 := on_T

theorem dom_sheaf (h : C.regular A X) (o : On σ.sitesᶜ X) : σ.Dom (sheaf X) := C.sheavesOff_sheaf h o
theorem dom_const (h : C X) (o : On σ.sitesᶜ X) : σ.Dom (sheaf X) := σ.dom_sheaf (C.regular_const h) o
theorem dom_of_lies (h : C.sheaves A F) (l : Lies S F) (d : Disjoint σ.sites S) : σ.Dom F := ⟨h, Lies.compl l d⟩
theorem dom_move (h : σ.Dom F) (e : ∀ s ∈ σ.sites, g s = s) : σ.Dom (move g F) := by
  simpa only [Site.image_of_fix e] using C.sheavesOff_move g h

theorem T_eq_top (h : k ≤ w) : σ.T k w = ⊤ :=
  top_unique ((rk_eq_card.1 (by simp [σ.rk_T])).ge.trans (σ.T_mono k h))
theorem T_eq_bot (h : w ≤ 0) : σ.T k w = ⊥ := bot_unique ((σ.T_mono k h).trans (rk_eq_zero.1 (σ.rk_T le_rfl (by simp))).le)
@[simp] theorem T_self : σ.T k k = ⊤ := σ.T_eq_top le_rfl
@[simp] theorem T_zero : σ.T k 0 = ⊥ := σ.T_eq_bot le_rfl
theorem T_nat (h : j ≤ k) : σ.T k j = Lin.Sub.map (.widen h) ⊤ := by rw [← σ.map_T h le_rfl, T_self]

@[simp] theorem Γ_top : σ.Γ k (⊤ : L.Sheaf ι) = ⊤ := by simpa using σ.Γ_const k (X := (⊤ : L.Sub ι)) C.top (by simp)
@[simp] theorem Γ_bot : σ.Γ k (⊥ : L.Sheaf ι) = ⊥ := by simpa using σ.Γ_const k (X := (⊥ : L.Sub ι)) C.bot (by simp)
theorem Γ_mono (hF : σ.Dom F) (hG : σ.Dom G) (l : F ≤ G) : σ.Γ k F ≤ σ.Γ k G := by rw [← inf_eq_left, ← σ.Γ_inf k hF hG, inf_eq_left.2 l]
@[simp] theorem Γ_ker (f : Mat ι κ) : σ.Γ k (ker f) = ker (f.right (Fin k)) := by rw [σ.Γ_comap k f (Class.bot _), Γ_bot]

theorem Γ_inf_const (hF : σ.Dom F) (h : C X) (o : On σ.sitesᶜ X) : σ.Γ k (F ⊓ sheaf X) = σ.Γ k F ⊓ X.right (Fin k) := by
  rw [σ.Γ_inf k hF (σ.dom_const h o), σ.Γ_const k h o]

theorem Γ_inf_ker (f : Mat ι κ) (hF : σ.Dom F) : σ.Γ k (F ⊓ ker f) = σ.Γ k F ⊓ ker (f.right (Fin k)) := by
  rw [σ.Γ_inf k hF (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), Γ_ker]

theorem map_Γ_le (f : Mat ι κ) (hF : σ.Dom F) : (σ.Γ k F).map (f.right (Fin k)) ≤ σ.Γ k (F.map f) := by
  rw [map_le_iff, ← σ.Γ_comap k f (Class.map _ hF)]; exact σ.Γ_mono hF (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (map_le_iff.1 le_rfl)

theorem sup_Γ_le (hF : σ.Dom F) (hG : σ.Dom G) : σ.Γ k F ⊔ σ.Γ k G ≤ σ.Γ k (F ⊔ G) :=
  sup_le (σ.Γ_mono hF (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) le_sup_left) (σ.Γ_mono hG (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) le_sup_right)

theorem Γ_finsetInf {s : Finset β} {F : β → L.Sheaf ι} (h : ∀ a ∈ s, σ.Dom (F a)) : σ.Γ k (s.inf F) = s.inf fun a => σ.Γ k (F a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.inf_cons, Finset.inf_cons, σ.Γ_inf k h.1 (Class.finsetInf _ h.2), ih h.2]

theorem Γ_inter_comap {κ : α → Type} [∀ a, Finite (κ a)] (f : ∀ a, Mat ι (κ a)) {F : ∀ a, L.Sheaf (κ a)} (h : ∀ a, σ.Dom (F a)) :
    σ.Γ k (inter fun a => (F a).comap (f a)) = inter fun a => (σ.Γ k (F a)).comap ((f a).right (Fin k)) :=
  (σ.Γ_finsetInf fun a _ => Class.comap _ (h a)).trans (by simp only [σ.Γ_comap k _ (h _)]; rfl)

theorem Γ_inter {F : α → L.Sheaf ι} (h : ∀ a, σ.Dom (F a)) : σ.Γ k (inter F) = inter fun a => σ.Γ k (F a) := σ.Γ_finsetInf fun a _ => h a

theorem Γ_reindex (e : ι ≃ κ) (hF : σ.Dom F) : σ.Γ k (F.reindex e) = (σ.Γ k F).reindex (.prodCongr (.refl _) e) := by
  rw [reindex, σ.Γ_comap k _ hF]; apply GaussianFoundations.Lin.Sub.ext; intro; simp [Prod.map]

theorem Γ_prod {G : L.Sheaf κ} (hF : σ.Dom F) (hG : σ.Dom G) :
    σ.Γ k (F.prod G) = ((σ.Γ k F).prod (σ.Γ k G)).reindex (prodSumDistrib ..).symm := by
  rw [Lin.Sub.prod, σ.Γ_inf k (Class.comap _ hF) (Class.comap _ hG), σ.Γ_comap k _ hF, σ.Γ_comap k _ hG]; apply GaussianFoundations.Lin.Sub.ext; intro; simp

theorem Γ_left (hF : σ.Dom F) : σ.Γ k (F.left κ) = ((σ.Γ k F).left κ).reindex (prodAssoc ..) := by
  rw [Lin.Sub.left, σ.Γ_inter_comap _ fun _ => hF]; apply GaussianFoundations.Lin.Sub.ext; intro; simp

theorem mem_Γ_pi {F : α → L.Sheaf ι} (h : ∀ a, σ.Dom (F a)) {x} : x ∈ σ.Γ k (pi F) ↔ ∀ a, (fun p => x (p.1, a, p.2)) ∈ σ.Γ k (F a) := by
  rw [Lin.Sub.pi, σ.Γ_inter_comap _ h]; simp

theorem mem_Γ_right (hF : σ.Dom F) {x} : x ∈ σ.Γ k (F.right κ) ↔ ∀ a, (fun p => x (p.1, a, p.2)) ∈ σ.Γ k F := σ.mem_Γ_pi fun _ => hF

theorem mem_Γ_pow {F : L.Sheaf Unit} (hF : σ.Dom F) {x} : x ∈ σ.Γ k (F.pow κ) ↔ ∀ a, (fun p => x (p.1, a)) ∈ σ.Γ k F := by
  rw [Lin.Sub.pow, σ.Γ_inter_comap _ fun _ => hF]; simp

theorem Γ_tens {X : L.Sub κ} (hF : σ.Dom F) (h : C X) (o : On σ.sitesᶜ X) :
    σ.Γ k (F.tens (sheaf X)) = ((σ.Γ k F).tens X).reindex (prodAssoc ..) := by
  rw [tens, ← sheaf_right (C.bundle_of_constant h), σ.Γ_inf_const (Class.left _ hF) (C.right h) (Class.right _ o), σ.Γ_left hF]; apply GaussianFoundations.Lin.Sub.ext; intro; simp

theorem on_Γ (h : Lies S F) : On (σ.sites ∪ S) (σ.Γ k F) := by
  obtain ⟨T, l, c, e⟩ := h
  refine ⟨σ.sites ∪ T, by gcongr, σ.countable.union c, fun g h => ?_⟩
  rw [← σ.Γ_move k F fun s m => h s (.inl m), e g fun s m => h s (.inr m)]

def Γw (k : ℕ) (w : ℝ) (F : L.Sheaf ι) : L.Sub (Fin k × ι) := σ.Γ k F ⊓ (σ.T k w).left ι

@[simp] theorem Γw_self : σ.Γw k k F = σ.Γ k F := by simp [Γw]
@[simp] theorem const_Γw : C (σ.Γw k w F) := C.inf (σ.const_Γ ..) (C.left (σ.const_T ..))
theorem on_Γw (h : Lies S F) : On (σ.sites ∪ S) (σ.Γw k w F) := Class.inf _ (σ.on_Γ h) (Class.left _ (On.inl (σ.on_T k w)))
theorem Γw_le : σ.Γw k w F ≤ σ.Γ k F := inf_le_left
theorem Γw_mono (hF : σ.Dom F) (hG : σ.Dom G) (l : F ≤ G) (h : w ≤ w') : σ.Γw k w F ≤ σ.Γw k w' G :=
  inf_le_inf (σ.Γ_mono hF hG l) (left_mono (σ.T_mono k h))
theorem Γw_inf_T (h : w ≤ w') : σ.Γw k w' F ⊓ (σ.T k w).left ι = σ.Γw k w F := by
  rw [Γw, inf_assoc, inf_of_le_right (left_mono (κ := ι) (σ.T_mono k h)), Γw]
theorem Γw_inf (hF : σ.Dom F) (hG : σ.Dom G) : σ.Γw k w (F ⊓ G) = σ.Γw k w F ⊓ σ.Γw k w G := by
  simp only [Γw, σ.Γ_inf k hF hG]; order
theorem Γw_const (h : C X) (o : On σ.sitesᶜ X) : σ.Γw k w (sheaf X) = (σ.T k w).tens X := by rw [Γw, σ.Γ_const k h o, inf_comm, tens]

theorem map_Γw_le (f : Mat ι κ) (hF : σ.Dom F) : (σ.Γw k w F).map (f.right (Fin k)) ≤ σ.Γw k w (F.map f) :=
  le_inf ((Lin.Sub.map_mono _ inf_le_left).trans (σ.map_Γ_le f hF)) (map_le_iff.2 (inf_le_right.trans (left_le_comap _ f)))

theorem map_widen_Γw (h : j ≤ k) (l : w ≤ j) : (σ.Γw j w F).map ((Mat.widen h).left ι) = σ.Γw k w F := by
  rw [Γw, ← σ.comap_widen h, inf_comm, map_inf_comap, ← left_map, σ.map_T h l, inf_comm, Γw]

theorem map_widen (h : j ≤ k) : (σ.Γ j F).map ((Mat.widen h).left ι) = σ.Γw k j F := by simpa using σ.map_widen_Γw (F := F) h le_rfl

theorem rk_Γw (hF : σ.Dom F) (p : 0 ≤ w) (l : w ≤ k) : rk (σ.Γw k w F) = H0 ⊥ F w := σ.rk_inf_T hF p l
theorem rk_Γ (hF : σ.Dom F) : rk (σ.Γ k F) = H0 ⊥ F k := by simpa using σ.rk_Γw hF k.cast_nonneg le_rfl
theorem rk_Γw_eq (hF : σ.Dom F) (p : 0 ≤ w) (l : w ≤ k) : rk (σ.Γw k w F) = w * rk (sat F) - height F + H1 ⊥ F w := by
  simp [σ.rk_Γw hF p l, H1]; ring
theorem rk_Γ_eq (hF : σ.Dom F) : rk (σ.Γ k F) = k * rk (sat F) - height F + H1 ⊥ F k := by simpa using σ.rk_Γw_eq hF k.cast_nonneg le_rfl

theorem exc_sections_T_eq_H0_sub (hF : σ.Dom F) (p : 0 ≤ w) (l : w ≤ w') (l' : w' ≤ k) : exc (σ.Γw k w' F) ((σ.T k w).left ι) = H0 ⊥ F w' - H0 ⊥ F w := by
  rw [excess_eq_rank_sub_rank_inf₂, σ.Γw_inf_T l, σ.rk_Γw hF (p.trans l) l', σ.rk_Γw hF p (l.trans l')]

theorem rk_map_Γw (f : Mat ι κ) (hF : σ.Dom F) (p : 0 ≤ w) (l : w ≤ k) :
    rk ((σ.Γw k w F).map (f.right (Fin k))) = H0 ⊥ F w - H0 ⊥ (F ⊓ ker f) w := by
  rw [← σ.rk_Γw hF p l, ← σ.rk_Γw (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) p l, ← rk_exact (f.right (Fin k)) (σ.Γw k w F), Γw, Γw, σ.Γ_inf_ker f hF, inf_right_comm]
  ring

theorem rk_map_Γ (f : Mat ι κ) (hF : σ.Dom F) : rk ((σ.Γ k F).map (f.right (Fin k))) = H0 ⊥ F k - H0 ⊥ (F ⊓ ker f) k := by
  simpa using σ.rk_map_Γw f hF k.cast_nonneg le_rfl

theorem generation_mod (f : Mat ι κ) {X : L.Sub κ} (h : C X) (o : On σ.sitesᶜ X) (hF : σ.Dom F) (p : 0 ≤ w) (l : w ≤ w') (l' : w' ≤ k) :
    (w' - w) * exc ((sat F).map f) X - H1 ⊥ F w ≤ exc ((σ.Γw k w' F).map (f.right (Fin k))) ((σ.T k w).left κ ⊔ X.right (Fin k)) := by
  have d := σ.dom_const h o
  have b := C.bundle_of_constant h
  have rX (v : ℝ) (p : 0 ≤ v) (l : v ≤ k) : rk ((σ.T k v).tens X) = v * rk X := by rw [Tensor.rk_tens (σ.on_T k v) o, σ.rk_T p l]
  have eP v : σ.Γw k v (F.prod (sheaf X)) = ((σ.Γw k v F).prod (σ.Γw k v (sheaf X))).reindex (prodSumDistrib ..).symm := by
    rw [Γw, σ.Γ_prod hF d]; apply GaussianFoundations.Lin.Sub.ext; intro; simp [Γw]; tauto
  have e1 : H1 ⊥ (F.prod (sheaf X)) w = H1 ⊥ F w := by
    have := σ.rk_Γw_eq (Class.prod _ hF d) p (l.trans l')
    rw [eP, rk_reindex, rk_prod, σ.rk_Γw_eq hF p (l.trans l'), σ.Γw_const h o, rX w p (l.trans l')] at this
    simp [b, C.ht_eq h] at this; linarith
  have g := σ.generation (f.copair 1) (Class.prod _ hF d) p l l'
  rw [e1, Lax.map_prod, map_copair_prod, sat_sheaf b, Lin.Sub.map_one, ← Γw, eP, map_reindex_eq,
    show Mat.comp _ _ = (f.right (Fin k)).copair 1 by apply GaussianFoundations.Mat.ext; intro _ _; simp, map_copair_prod, Lin.Sub.map_one, σ.Γw_const h o] at g
  have lU : (σ.Γw k w' F).map (f.right (Fin k)) ≤ (σ.T k w').left κ := (σ.map_Γw_le f hF).trans inf_le_right
  have lT : (σ.T k w).left κ ≤ (σ.T k w').left κ := left_mono (σ.T_mono k l)
  have r := rX w p (l.trans l')
  have r' := rX w' (p.trans l) l'
  unfold tens at g r r'
  generalize (σ.Γw k w' F).map (f.right (Fin k)) = U, (σ.T k w).left κ = T, (σ.T k w').left κ = T', X.right (Fin k) = R at *
  have a := rk_sup_add_inf (U ⊔ T) (T' ⊓ R)
  rw [show (U ⊔ T) ⊓ (T' ⊓ R) = (U ⊔ T) ⊓ R by rw [← inf_assoc, inf_eq_left.2 (sup_le lU lT)], sup_right_comm] at a
  have a' := rk_sup_add_inf (U ⊔ T) R
  rw [sup_assoc] at a'
  unfold exc at *; linarith [rk_sup_add_inf T R]

theorem le_rk_map_Γ (f : Mat ι κ) (hF : σ.Dom F) (p : 0 ≤ w) (l : w ≤ k) :
    (k - w) * rk ((sat F).map f) - H1 ⊥ F w ≤ rk ((σ.Γ k F).map (f.right (Fin k))) := by
  simpa using (σ.generation f hF p l le_rfl).trans (excess_le_rk₂ ..)

def copy (g : Perm Site) : Sections C A :=
  have d {ι : Type} [Finite ι] {F : L.Sheaf ι} (h : C.sheavesOff A (g '' σ.sites) F) : σ.Dom (move g⁻¹ F) := by
    simpa [Set.image_image] using C.sheavesOff_move g⁻¹ h
  have e0 {ι : Type} [Finite ι] (F : L.Sheaf ι) w : H0 ⊥ (move g⁻¹ F) w = H0 ⊥ F w := by
    unfold H0; congr 1; ext; constructor <;> rintro ⟨G, h, rfl⟩
    · exact ⟨move g G, ⟨bot_le, by simpa using (move_le_move (g := g)).2 h.2⟩, by simp⟩
    · exact ⟨move g⁻¹ G, ⟨bot_le, by simpa using h.2⟩, by simp⟩
  { sites := g '' σ.sites
    countable := σ.countable.image g
    T k w := perm g (σ.T k w)
    Γ k F := perm g (σ.Γ k (move g⁻¹ F))
    const_T := by simp
    on_T := by simp
    T_mono k _ _ h := by simpa using σ.T_mono k h
    rk_T p l := by simp [σ.rk_T p l]
    map_T h _ l := by rw [← σ.map_T h l, Hom.map_map]
    const_Γ := by simp
    Γ_move k h F e := by
      have := σ.Γ_move k (g := g⁻¹ * h * g) (move g⁻¹ F) fun s m => by simp [e _ ⟨s, m, rfl⟩]
      simpa [move_mul, perm_mul] using congrArg (perm g ·) this
    Γ_inf k _ _ h h' := by simp [σ.Γ_inf k (d h) (d h')]
    Γ_comap k f _ h := by simp [σ.Γ_comap k f (d h)]
    Γ_const k X h o := by
      rw [move_sheaf, σ.Γ_const k (C.perm _ h) ((on_image_perm (g := g)).1 (by simpa [Set.image_compl_eq g.bijective] using o))]; simp
    comap_widen h F := by rw [← Hom.map_comap, σ.comap_widen]
    rk_inf_T h p l := by rw [← Lax.map_left, ← Hom.map_inf, Emb.rk_eq, σ.rk_inf_T (d h) p l, e0]
    generation f _ _ _ F h p l l' := by
      simp only [← Lax.map_left, ← Hom.map_inf, ← Hom.map_map, Emb.excess_hom_eq]
      convert σ.generation f (d h) p l l' using 2
      · rw [← Hom.map_map, ← Hom.map_map, sat_move, Emb.rk_eq]
      · simp [H1, e0] }

@[simp] theorem copy_sites : (σ.copy g).sites = g '' σ.sites := rfl
@[simp] theorem copy_T : (σ.copy g).T k w = perm g (σ.T k w) := rfl
theorem copy_Γ : (σ.copy g).Γ k F = perm g (σ.Γ k (move g⁻¹ F)) := rfl
@[simp] theorem copy_Γ_move : (σ.copy g).Γ k (move g F) = perm g (σ.Γ k F) := by simp [copy_Γ]
theorem copy_Γ_of_fixed (h : Lies S F) (e : ∀ s ∈ S, g s = s) : (σ.copy g).Γ k F = perm g (σ.Γ k F) := by rw [← copy_Γ_move, Lies.fixed h e]
theorem copy_dom (h : σ.Dom F) : (σ.copy g).Dom (move g F) := C.sheavesOff_move g h

theorem exists_copy (c : S.Countable) : ∃ g, Disjoint (σ.copy g).sites S := (Site.exists_disjoint σ.countable c).imp fun _ h => h.symm

def restrict {B : J → L.Sub Unit} (h : ∀ j, C.regular A (B j)) : Sections C B :=
  have d {ι : Type} [Finite ι] {F : L.Sheaf ι} (m : C.sheavesOff B σ.sites F) : σ.Dom F := ⟨C.sheaves_mono h m.1, m.2⟩
  { σ with
    Γ_inf k _ _ h h' := σ.Γ_inf k (d h) (d h')
    Γ_comap k f _ h := σ.Γ_comap k f (d h)
    rk_inf_T h := σ.rk_inf_T (d h)
    generation f _ _ _ _ h := σ.generation f (d h) }

@[simp] theorem restrict_sites {B : J → L.Sub Unit} (h : ∀ j, C.regular A (B j)) : (σ.restrict h).sites = σ.sites := rfl
@[simp] theorem restrict_T {B : J → L.Sub Unit} (h : ∀ j, C.regular A (B j)) : (σ.restrict h).T = σ.T := rfl
@[simp] theorem restrict_Γ {B : J → L.Sub Unit} (h : ∀ j, C.regular A (B j)) : (σ.restrict h).Γ k F = σ.Γ k F := rfl

theorem le_rk_Γ (hF : σ.Dom F) : k * rk (sat F) - height F ≤ rk (σ.Γ k F) := by simpa [σ.rk_Γ_eq hF] using H1_nonneg (bot_le (a := F)) k

theorem exc_sections_T_le_mul_rk (hF : σ.Dom F) (p : 0 ≤ w) (l : w ≤ w') (l' : w' ≤ k) : exc (σ.Γw k w' F) ((σ.T k w).left ι) ≤ (w' - w) * rk (sat F) := by
  have := H1_anti (bot_le (a := F)) l
  rw [σ.exc_sections_T_eq_H0_sub hF p l l']; simp [H1] at this; linarith

theorem rk_Γw_le (hF : σ.Dom F) (p : 0 ≤ w) (l : w ≤ k) : rk (σ.Γw k w F) ≤ w * rk (sat F) := by simpa using σ.exc_sections_T_le_mul_rk hF le_rfl p l
theorem rk_Γ_le (hF : σ.Dom F) : rk (σ.Γ k F) ≤ k * rk (sat F) := by simpa using σ.rk_Γw_le hF k.cast_nonneg le_rfl

theorem generation_le (f : Mat ι κ) (hF : σ.Dom F) (p : 0 ≤ w) (l : w ≤ w') (l' : w' ≤ k) :
    exc ((σ.Γw k w' F).map (f.right (Fin k))) ((σ.T k w).left κ) ≤ (w' - w) * rk ((sat F).map f) :=
  (excess_mono₃ (σ.map_Γw_le f hF) le_rfl).trans (by simpa using σ.exc_sections_T_le_mul_rk (Class.map _ (f := f) hF) p l l')

theorem exc_weightedSections_map_le_H1 (f : Mat ι κ) (hF : σ.Dom F) (p : 0 ≤ w) (l : w ≤ k) :
    exc (σ.Γw k w (F.map f)) ((σ.Γw k w F).map (f.right (Fin k))) ≤ H1 ⊥ (F ⊓ ker f) w := by
  have := H1_quot_le (bot_le (a := F ⊓ ker f)) inf_le_left w
  rw [← H1_map] at this
  rw [excess_of_ge₂ (σ.map_Γw_le f hF), σ.rk_map_Γw f hF p l, σ.rk_Γw (Class.map _ hF) p l]
  simp only [H1, ← height_exact f F, ← rk_exact f (sat F), Hom.map_map, Hom.map_inf, Hom.map_comap, Lax.map_bot, height_bot, rk_bot] at *
  linarith

theorem exc_sections_map_le_H1 (f : Mat ι κ) (hF : σ.Dom F) : exc (σ.Γ k (F.map f)) ((σ.Γ k F).map (f.right (Fin k))) ≤ H1 ⊥ (F ⊓ ker f) k := by
  simpa using σ.exc_weightedSections_map_le_H1 f hF k.cast_nonneg le_rfl

theorem tendsto_excess_sections_map (f : Mat ι κ) (hF : σ.Dom F) :
    Tendsto (fun k => exc (σ.Γ k (F.map f)) ((σ.Γ k F).map (f.right (Fin k)))) atTop (𝓝 0) :=
  squeeze_zero (by simp) (fun _ => σ.exc_sections_map_le_H1 f hF) ((tendsto_H1 bot_le).comp tendsto_natCast_atTop_atTop)

theorem Γ_map (f : Mat ι κ) (hF : σ.Dom F) (h : H1 ⊥ (F ⊓ ker f) k ≤ 0) : σ.Γ k (F.map f) = (σ.Γ k F).map (f.right (Fin k)) :=
  (excess_eq_zero₂.1 (((σ.exc_sections_map_le_H1 f hF).trans h).antisymm (by simp))).antisymm (σ.map_Γ_le f hF)

theorem Γ_map_of_height (f : Mat ι κ) (hF : σ.Dom F) (h : height (F ⊓ ker f) = 0) : σ.Γ k (F.map f) = (σ.Γ k F).map (f.right (Fin k)) := by
  have d : σ.Dom (F ⊓ ker f) := by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))
  exact σ.Γ_map f hF (by linarith [σ.rk_Γ_le (k := k) d, σ.rk_Γ_eq (k := k) d])

theorem Γ_map_of_injective (f : Mat ι κ) (hF : σ.Dom F) (h : F ⊓ ker f = ⊥) : σ.Γ k (F.map f) = (σ.Γ k F).map (f.right (Fin k)) :=
  σ.Γ_map_of_height f hF (by simp [h])

theorem exc_sections_sup_le_H1 (hF : σ.Dom F) (hG : σ.Dom G) (p : 0 ≤ w) (l : w ≤ k) : exc (σ.Γw k w (F ⊔ G)) (σ.Γw k w F ⊔ σ.Γw k w G) ≤ H1 ⊥ (F ⊓ G) w := by
  have d : σ.Dom (F ⊔ G) := by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))
  have a := H1_subadd (bot_le (a := G)) (le_sup_right (a := F)) w
  have r := rk_sup_add_inf (σ.Γw k w F) (σ.Γw k w G)
  rw [← σ.Γw_inf hF hG, σ.rk_Γw_eq hF p l, σ.rk_Γw_eq hG p l, σ.rk_Γw_eq (Class.inf _ hF hG) p l, Hom.map_inf] at r
  rw [excess_of_ge₂ (sup_le (σ.Γw_mono hF d le_sup_left le_rfl) (σ.Γw_mono hG d le_sup_right le_rfl)), σ.rk_Γw_eq d p l, Hom.map_sup]
  rw [H1_sup] at a
  linarith [H1_quot_le (bot_le (a := F ⊓ G)) inf_le_left w, height_sup_add_inf F G, congrArg (w * ·) (rk_sup_add_inf (sat F) (sat G))]

theorem excess_sections_sup_le (hF : σ.Dom F) (hG : σ.Dom G) : exc (σ.Γ k (F ⊔ G)) (σ.Γ k F ⊔ σ.Γ k G) ≤ H1 ⊥ (F ⊓ G) k := by
  simpa using σ.exc_sections_sup_le_H1 hF hG k.cast_nonneg le_rfl

end Sections
end GaussianFoundations
end
end

-- RiemannRoch/Lemmas.lean
section
noncomputable section
namespace GaussianFoundations.RiemannRochFamily
open Lin.Sub Filter Topology Equiv
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {X Y : L.Sub ι} {Q Q' : L.Sub Unit} {S : Set Site}

theorem excess_comap_eq (f : Mat ι κ) (X : L.Sub ι) (Y : L.Sub κ) : exc X (Y.comap f) = exc (X.map f) Y := by
  rw [excess_eq_rank_sub_rank_inf₂, exc]; linarith [rk_fibre f X Y]

theorem excess_inf_self (X Y : L.Sub ι) : exc X (X ⊓ Y) = exc X Y := by simp [excess_eq_rank_sub_rank_inf₂]
theorem excess_inf_of_le₃ {Z : L.Sub ι} (l : X ≤ Z) : exc X (Y ⊓ Z) = exc X Y := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; congr 2; order

theorem sup_pow_inf (i : Indep X Q) (i' : Indep X Q') : X ⊔ (Q ⊓ Q').pow ι = (X ⊔ Q.pow ι) ⊓ (X ⊔ Q'.pow ι) := by
  refine eq_of_le_of_rk_le (by rw [pow_inf]; order) ?_
  have := rk_sup_add_inf (X ⊔ Q.pow ι) (X ⊔ Q'.pow ι)
  rw [← sup_sup_distrib_left, ← pow_sup, rk_sup_pow i, rk_sup_pow i', rk_sup_pow (i.sup_right i')] at this
  rw [rk_sup_pow (i.inf_right i')]
  linarith [congrArg ((Nat.card ι - rk X) * ·) (rk_sup_add_inf Q Q')]

theorem sup_pow_finsetInf {d : Finset ℕ} {Q : ℕ → L.Sub Unit} (i : ∀ j, Indep X (Q j)) : X ⊔ (d.inf Q).pow ι = d.inf fun j => X ⊔ (Q j).pow ι := by
  induction d using Finset.cons_induction with
  | empty => simp
  | cons j d _ h => rw [Finset.inf_cons, Finset.inf_cons, sup_pow_inf (i j) (Indep.symm ((Apart X).finsetInf fun j _ => (i j).symm)), h]

theorem finsetInf_sup_pow {d : Finset ℕ} {X : ℕ → L.Sub ι} (i : ∀ j, Indep (X j) Q) : d.inf X ⊔ Q.pow ι = d.inf fun j => X j ⊔ Q.pow ι := by
  induction d using Finset.cons_induction with
  | empty => simp
  | cons j d _ h => rw [Finset.inf_cons, Finset.inf_cons, inf_sup_pow (i j) ((Apart Q).finsetInf fun j _ => i j), h]

def Rising (s : Set (L.Sub ι)) : Prop := s.Nonempty ∧ DirectedOn (· ≤ ·) s

def lub (s : Set (L.Sub ι)) : L.Sub ι := Classical.epsilon fun X => X ∈ closure s ∧ ∀ Y ∈ s, Y ≤ X

namespace Rising
variable {s : Set (L.Sub ι)} (h : Rising s)
include h

theorem spec : lub s ∈ closure s ∧ ∀ Y ∈ s, Y ≤ lub s := by
  refine Classical.epsilon_spec (p := fun X => X ∈ closure s ∧ ∀ Y ∈ s, Y ≤ X) ?_
  have b : BddAbove (rk '' s) := ⟨_, Set.forall_mem_image.2 fun X _ => rk_le_card X⟩
  obtain ⟨r, mono, t, m⟩ := exists_seq_tendsto_sSup (h.1.image rk) b
  choose X m e using m
  have key Y (hY : Y ∈ s) n : exc Y (X n) ≤ sSup (rk '' s) - r n := by
    obtain ⟨Z, z, l, l'⟩ := h.2 Y hY _ (m n)
    rw [exc, e]; linarith [rk_mono (sup_le l l'), le_csSup b ⟨Z, z, rfl⟩]
  have t := t.const_sub (sSup (rk '' s))
  rw [sub_self] at t
  obtain ⟨Z, z⟩ := cauchySeq_tendsto_of_complete <| cauchySeq_of_le_tendsto_0' (s := X) _
    (fun n k l => add_le_add ((key _ (m n) k).trans (sub_le_sub_left (mono l) _)) (key _ (m k) n)) (by simpa using t.add t)
  exact ⟨Z, mem_closure_of_tendsto z (.of_forall m), fun Y hY => excess_eq_zero₂.1 <| le_antisymm
    (le_of_tendsto_of_tendsto' (((continuous_excess₃ continuous_const continuous_id).tendsto Z).comp z) t (key Y hY)) (by simp)⟩

theorem le (m : Y ∈ s) : Y ≤ lub s := h.spec.2 Y m
theorem induction {p : L.Sub ι → Prop} (c : IsClosed {X | p X}) (m : ∀ X ∈ s, p X) : p (lub s) := c.closure_subset_iff.2 m h.spec.1
theorem lub_le (m : ∀ X ∈ s, X ≤ Y) : lub s ≤ Y := h.induction isClosed_Iic m

end Rising

theorem diag {T : ℕ → Type} {q : ∀ n, T n → Prop} {p : ℕ → ∀ n, T n → Prop} (x₀ : ∀ n, ∃ x, q n x) (h : ∀ k, ∀ᶠ n in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), ∃ x, q n x ∧ p k n x) :
    ∃ (x : ∀ n, T n) (k : ℕ → ℕ), (∀ n, q n (x n)) ∧ Tendsto k ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) atTop ∧ ∀ᶠ n in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), p (k n) n (x n) := by
  obtain ⟨k, t, e⟩ := exists_slow h
  have : ∀ n, ∃ x, q n x ∧ ((∃ x, q n x ∧ p (k n) n x) → p (k n) n x) := fun n => by have := x₀ n; grind
  choose x a b using this
  exact ⟨x, k, a, t, e.mono fun n h => b n (h _ le_rfl)⟩

theorem exists_worst (f : ℕ → ℕ → ℝ) (d : ℕ → Finset ℕ) : ∃ i : ℕ → ℕ, ∀ n, ∑ j ∈ d n, f n j ≤ (d n).card * f n (i n) := by
  refine Classical.skolem (p := fun n i => ∑ j ∈ d n, f n j ≤ (d n).card * f n i).1 fun n => ?_
  obtain e | e := (d n).eq_empty_or_nonempty
  · simp [e]
  obtain ⟨i, -, h⟩ := (d n).exists_max_image (f n) e
  exact ⟨i, by simpa using Finset.sum_le_card_nsmul _ _ _ h⟩

theorem regular_off {I : Type*} {C : Constants L} {A : I → L.Sub Unit} (s : S.Countable) (P : Class L) (closed : P.Closed) (steps : P.HasSteps)
    (copy : ∀ {ι : Type} [Finite ι] (g : Perm Site) (X : L.Sub ι), (∀ s ∈ S, g s = s) → P X → P (perm g X))
    (const : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), C X → On Sᶜ X → P X) (gen : ∀ i, ∃ g, On Sᶜ (perm g (A i)) ∧ P (perm g (A i)))
    (h : C.regular A X) (o : On Sᶜ X) : P X := by
  have key {ι : Type} [Finite ι] {X : L.Sub ι} g (o : On Sᶜ (perm g X)) (p : P (perm g X)) g' (o' : On Sᶜ (perm g' X)) : P (perm g' X) := by
    have e : perm g' X = perm (g' * g⁻¹) (perm g X) := by simp [perm_mul]
    rw [e] at o' ⊢
    obtain ⟨T, l, t, o⟩ := On.exists_countable (On.inter o (on_perm.1 o'))
    obtain ⟨k, a, b⟩ := Site.exists_glue₂ s t 1 (g' * g⁻¹) (Set.disjoint_right.2 fun _ m => (l m).1)
      (Set.disjoint_right.2 (by rintro _ ⟨x, m, rfl⟩; simpa using (l m).2))
    exact On.congr o b ▸ copy k _ a p
  have two {ι κ : Type} [Finite ι] [Finite κ] (X : L.Sub ι) (Y : L.Sub κ) : ∃ g, On Sᶜ (perm g X) ∧ On Sᶜ (perm g Y) :=
    (exists_on_compl s (X.prod Y)).imp fun g h => ⟨by simpa using Class.map _ (f := .fst) h, by simpa using Class.map _ (f := .snd) h⟩
  let Q : Class L :=
    { Mem X := ∀ g, On Sᶜ (perm g X) → P (perm g X)
      top := by simp
      inf {_ _ X Y} h h' := by
        obtain ⟨g, o, o'⟩ := two X Y
        apply key g <;> rw [Hom.map_inf]
        exacts [Class.inf _ o o', P.inf (h g o) (h' g o')]
      map {_ _ _ _ f X} h := by
        obtain ⟨g, o⟩ := exists_on_compl s X
        apply key g <;> rw [Hom.map_map]
        exacts [Class.map _ o, P.map (h g o)]
      comap {_ _ _ _ f X} h := by
        obtain ⟨g, o⟩ := exists_on_compl s X
        apply key g <;> rw [Hom.map_comap]
        exacts [Class.comap _ o, P.comap (h g o)] }
  suffices C.regular A ≤ Q by simpa using this h 1 (by simpa using o)
  refine C.regular_le (fun ι _ => IsSeqClosed.isClosed fun X Y m t => ?_) (fun ι _ X Y q h h' a => ?_)
    (fun ι _ X h g => const _ (C.perm g h)) fun g i g' => ?_
  · obtain ⟨T, c, o⟩ := exists_on_family X
    obtain ⟨g, d⟩ := Site.exists_disjoint c s
    have o n := On.compl (On.image (o n) g) d
    have t := ((perm g).continuous.tendsto _).comp t
    exact key g (On.of_tendsto t (.of_forall o)) (closed.of_tendsto t (.of_forall fun n => m n g (o n)))
  · obtain ⟨g, o, o'⟩ := two X Y
    apply key g <;> rw [← step_perm g q]
    exacts [on_step (q.perm g) o o' a, steps (q.perm g) (h g o) (h' g o') a]
  · obtain ⟨k, o, p⟩ := gen i
    rw [← perm_mul]; exact key k o p _

end GaussianFoundations.RiemannRochFamily
end
end

-- RiemannRoch/Statement.lean
section
noncomputable section
namespace GaussianFoundations
open Filter
variable {Z : Flow}

def ModelUltralimit.constants {𝒰 L c L'} [∀ n, World (L n)] [World L'] (Λ : ModelUltralimit 𝒰 L c L') : Constants L' :=
  ⟨Λ.Strict, Λ.ample_strict, fun h => Λ.strict_le h⟩

namespace RiemannRochFamily

structure Family (Z : Flow) where
  L : Lin
  [world : World L]
  A : Z → L.Sub Unit

instance fgx247_1 : FoundationFieldType (@Family.world) := @Family.world

structure Family.Linear (F : Family Z) : Prop where
  bdl (z) : Bdl (F.A z)
  rk_eq (z) : rk (F.A z) = rk (F.A 1)
  uniformContinuous : UniformContinuous F.A
  ht_le : ∃ C, ∀ z, ht (F.A z) ≤ C * Z.exp z
  le_ht : ∃ a > 0, ∀ z X, Bdl X → dist X (F.A z) < a → a * Z.exp z ≤ ht X
  growth : ∃ S : Set Site, S.Countable ∧ (∀ z, On S (F.A z)) ∧ ∀ δ > (0 : ℝ), ∃ C : ℝ,
    ∀ {κ : Type} (s : Finset κ) (g : κ → Equiv.Perm Site) (z : κ → Z) (ξ R : ℝ), Pairwise (fun k l => Disjoint (g k '' S) (g l '' S)) →
      0 < ξ → 1 ≤ R → (∀ k ∈ s, ξ ≤ Z.exp (z k) ∧ Z.exp (z k) ≤ R * ξ) → ∃ K : F.L.Sub Unit, Neutral K ∧
        1 - rk K ≤ C * R * Real.exp (δ * s.card) * (1 - rk (F.A 1)) ^ s.card ∧
        exc K (s.sup fun k => perm (g k) (F.A (z k))) ≤ Real.exp (-(s.card / δ)) * (1 - rk (F.A 1)) ^ s.card

inductive Family.Derived (F : Family Z) : Family Z → Prop
  | refl : Derived F F
  | limit {𝒰 : Ultrafilter ℕ} (G : ℕ → Family Z) (H : Family Z) (ξ : ℕ → ℝ) (Λ : ModelUltralimit 𝒰 (fun n => (G n).L) (fun n => (ξ n).exp) H.L) :
    (∀ n, Derived F (G n)) → (∀ z, Λ.To (fun n => (G n).A (z * Z.real (ξ n))) (H.A z)) → Derived F H
  | extension (G H : Family Z) (φ : Ext G.L H.L) : Derived F G → φ.Conservative → (∀ z, φ (G.A z) = H.A z) → Derived F H

structure Family.Solution (F : Family Z) extends Family Z where
  term : ℕ → Family Z
  ξ : ℕ → ℝ
  Λ : ModelUltralimit (hyperfilter ℕ) (fun n => (term n).L) (fun n => (ξ n).exp) L
  derived_term (n) : F.Derived (term n)
  to_A (z) : Λ.To (fun n => (term n).A (z * Z.real (ξ n))) (A z)
  swaps : (Neutral : Class F.L).HasSwaps → Λ.Strict.ExactSwaps
  sections [Sheaves L] : Nonempty (Sections Λ.constants A)

theorem Family.Solution.derived {F : Family Z} (G : F.Solution) : F.Derived G.toFamily := .limit _ _ _ G.Λ G.derived_term G.to_A

end RiemannRochFamily

class RiemannRoch : Prop where
  out {Z : Flow} (F : RiemannRochFamily.Family Z) : F.Linear → Nonempty F.Solution

end GaussianFoundations
end
end

-- RiemannRoch/Stage/RobustPositions.lean
section
noncomputable section
namespace GaussianFoundations.RiemannRochFamily
open Filter Topology
variable {Z : Flow}

structure Bounds where
  (r C a : ℝ)
  (ω Γ : ℝ → ℝ)
  S : Set Site
  a_pos : 0 < a
  ω_pos : ∀ ε > 0, 0 < ω ε
  countable : S.Countable

structure Family.Obeys (F : Family Z) (B : Bounds) : Prop where
  bdl (z) : Bdl (F.A z)
  rk_eq (z) : rk (F.A z) = B.r
  dist_le : ∀ ε > 0, ∀ z z', dist z z' < B.ω ε → dist (F.A z) (F.A z') ≤ ε
  ht_le (z) : ht (F.A z) ≤ B.C * Z.exp z
  le_ht (z X) : Bdl X → dist X (F.A z) < B.a → B.a * Z.exp z ≤ ht X
  on_A (z) : On B.S (F.A z)
  growth : ∀ δ > (0 : ℝ), ∀ {κ : Type} (s : Finset κ) (g : κ → Equiv.Perm Site) (z : κ → Z) (ξ R : ℝ),
    Pairwise (fun k l => Disjoint (g k '' B.S) (g l '' B.S)) → 0 < ξ → 1 ≤ R → (∀ k ∈ s, ξ ≤ Z.exp (z k) ∧ Z.exp (z k) ≤ R * ξ) →
      ∃ K : F.L.Sub Unit, Neutral K ∧ 1 - rk K ≤ B.Γ δ * R * Real.exp (δ * s.card) * (1 - B.r) ^ s.card ∧
        exc K (s.sup fun k => perm (g k) (F.A (z k))) ≤ Real.exp (-(s.card / δ)) * (1 - B.r) ^ s.card

variable {F : Family Z} {B : Bounds}

theorem Family.Linear.obeys (h : F.Linear) : ∃ B, F.Obeys B := by
  obtain ⟨b, r, u, ⟨C, hC⟩, ⟨a, a0, ha⟩, S, hS, o, g⟩ := h
  choose! Γ hΓ using g
  choose! ω ω0 hω using Metric.uniformContinuous_iff.1 u
  exact ⟨⟨_, C, a, ω, Γ, S, a0, ω0, hS⟩, b, r, fun ε e _ _ d => (hω ε e d).le, hC, ha, o, hΓ⟩

namespace Family.Obeys

theorem linear (h : F.Obeys B) : F.Linear where
  bdl := h.bdl
  rk_eq := by simp [h.rk_eq]
  uniformContinuous := Metric.uniformContinuous_iff.2 fun _ e =>
    ⟨_, B.ω_pos _ (half_pos e), fun _ _ d => (h.dist_le _ (half_pos e) _ _ d).trans_lt (half_lt_self e)⟩
  ht_le := ⟨_, h.ht_le⟩
  le_ht := ⟨_, B.a_pos, h.le_ht⟩
  growth := ⟨_, B.countable, h.on_A, fun δ p => ⟨_, by rw [h.rk_eq]; exact h.growth δ p⟩⟩

theorem le_ht_self (h : F.Obeys B) (z) : B.a * Z.exp z ≤ ht (F.A z) := h.le_ht z _ (h.bdl z) (by simpa using B.a_pos)

theorem ht_pos (h : F.Obeys B) (z) : 0 < ht (F.A z) := (mul_pos B.a_pos (Z.exp_pos z)).trans_le (h.le_ht_self z)

theorem C_pos (h : F.Obeys B) : 0 < B.C := by simpa using (h.ht_pos 1).trans_le (h.ht_le 1)

theorem r_pos (h : F.Obeys B) : 0 < B.r :=
  h.rk_eq 1 ▸ (rk_nonneg _).lt_of_ne' fun e => by simpa [rk_eq_zero.1 e] using h.ht_pos 1

theorem corank_pos (h : F.Obeys B) : 0 < 1 - B.r := by
  simpa [h.rk_eq] using rk_strictMono (Ne.lt_top fun e : F.A 1 = ⊤ => by simpa [e] using h.ht_pos 1)

end Family.Obeys

variable [HasLimits]

theorem exists_rescaled_limit {G : ℕ → Family Z} (h : ∀ n, (G n).Obeys B) (ξ : ℕ → ℝ) : ∃ (H : Family Z)
    (Λ : ModelUltralimit (hyperfilter ℕ) (fun n => (G n).L) (fun n => (ξ n).exp) H.L),
      (∀ z, Λ.To (fun n => (G n).A (z * Z.real (ξ n))) (H.A z)) ∧ H.Obeys B := by
  obtain ⟨L, _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun n => (G n).L) (fun n => (ξ n).exp) Nat.hyperfilter_le_atTop fun _ => Real.exp_pos _
  have b z : ∀ᶠ n in hyperfilter ℕ, Bdl ((G n).A (z * Z.real (ξ n))) ∧ ht ((G n).A (z * Z.real (ξ n))) / (ξ n).exp ≤ B.C * Z.exp z :=
    .of_forall fun n => ⟨(h n).bdl _, (div_le_iff₀ (Real.exp_pos _)).2 (((h n).ht_le _).trans_eq (by simp [mul_assoc]))⟩
  choose A t using fun z => Λ.exists_lim (.of_ht_le (b z))
  refine ⟨⟨L, A⟩, Λ, t, fun z => ((t z).ht_le (b z)).1, fun z => ?_, fun ε e z z' d => ?_, fun z => ((t z).ht_le (b z)).2, fun z X x d => ?_,
    fun z => ?_, fun δ p κ s g z x R d x0 R1 l => ?_⟩
  · exact tendsto_nhds_unique (t z).tendsto_rk (by simp [(h _).rk_eq])
  · exact le_of_tendsto' ((t z).tendsto_dist (t z')) fun n => (h n).dist_le ε e _ _ (by simpa)
  · obtain ⟨X', hX⟩ := Λ.exists_to X
    obtain ⟨c, d, d'⟩ := exists_between d
    refine le_of_forall_pos_le_add fun ε e => ?_
    obtain ⟨n, ⟨Y, y, near, low⟩, l⟩ := (((Λ.ht_le_iff hX).1 ⟨x, le_rfl⟩ _ (lt_min e (sub_pos.2 d'))).and
      ((hX.tendsto_dist (t z)).eventually_lt_const d)).exists
    have := (h n).le_ht (z * Z.real (ξ n)) Y y ((dist_triangle _ (X' n) _).trans_lt (by linarith [min_le_right ε (B.a - c)]))
    rw [Z.exp_mul, Z.exp_real, ← mul_assoc, ← le_div_iff₀ (Real.exp_pos _)] at this
    exact this.trans (low.trans (by simp))
  · exact (on_iff B.countable).2 fun g f => ((Λ.to_perm g (t z)).congr (.of_forall fun n => On.fixed ((h n).on_A _) f)).unique (t z)
  · choose K n r e using fun n => (h n).growth δ p s g (fun k => z k * Z.real (ξ n)) (x * (ξ n).exp) R d (by positivity) R1
      (by simpa [← mul_assoc, Real.exp_pos] using l)
    have b : ∀ᶠ i in hyperfilter ℕ, Bdl (K i) ∧ ht (K i) / (ξ i).exp ≤ 0 := .of_forall fun i => ⟨(n i).1, by simp [(n i).2]⟩
    obtain ⟨K', k⟩ := Λ.exists_lim (.of_ht_le b)
    exact ⟨K', neutral_iff_le.2 (k.ht_le b), le_of_tendsto' (k.tendsto_rk.const_sub 1) r,
      le_of_tendsto' (k.tendsto_excess₂ (.finsetSup fun i _ => Λ.to_perm (g i) (t (z i)))) e⟩

def Family.HasRobustPositions (F : Family Z) : Prop := ∀ γ > (0 : ℝ), ∃ n : ℕ, ∀ ξ : ℝ, ∃ x, |x - ξ| ≤ n ∧
  ∀ X, Bdl X → dist X (F.A (Z.real x)) ≤ 1 / (n + 1) → (1 - γ) * ht (F.A (Z.real x)) ≤ ht X

theorem exists_derived_robust (h : F.Obeys B) :
    ∃ G, F.Derived G ∧ ((Neutral : Class F.L).HasSwaps → (Neutral : Class G.L).HasSwaps) ∧ G.Obeys B ∧ G.HasRobustPositions := by
  let P := {μ | ∃ G, F.Derived G ∧ ((Neutral : Class F.L).HasSwaps → (Neutral : Class G.L).HasSwaps) ∧ G.Obeys B ∧
    ∀ x, ht (G.A (Z.real x)) ≤ μ * x.exp}
  have ne : P.Nonempty := ⟨B.C, F, .refl, id, h, fun x => by simpa using h.ht_le (Z.real x)⟩
  have low : B.a ∈ lowerBounds P := fun μ ⟨G, _, _, o, l⟩ => by simpa using (o.le_ht_self _).trans (l 0)
  have pos : 0 < sInf P := B.a_pos.trans_le (le_csInf ne low)
  have closed : IsClosed P := IsSeqClosed.isClosed fun μ _ m lim => by
    choose G d s o l using m
    obtain ⟨H, Λ, t, o'⟩ := exists_rescaled_limit o fun _ => 0
    exact ⟨H, .limit _ _ _ Λ d t, fun h => Λ.hasSwaps_neutral (s · h), o', fun x =>
      ((t _).ht_le_of_tendsto (.of_forall fun n => ⟨(o n).bdl _, by simpa using l n x⟩) ((lim.mul_const x.exp).mono_left Λ.le_atTop)).2⟩
  obtain ⟨G, d, s, o, l⟩ := closed.csInf_mem ne ⟨_, low⟩
  refine ⟨G, d, s, o, fun γ p => ?_⟩
  by_contra! bad
  choose! ξ X b near less using bad
  have γ1 : 0 < 1 - γ := pos_of_mul_pos_left ((ht_nonneg (b 0 (ξ 0) (by simp))).trans_lt (less 0 _ (by simp))) (o.ht_pos _).le
  obtain ⟨H, Λ, t, o'⟩ := exists_rescaled_limit (fun _ => o) ξ
  suffices (1 - γ) * sInf P ∈ P by nlinarith [csInf_le ⟨_, low⟩ this]
  refine ⟨H, .limit (fun _ => G) _ _ Λ (fun _ => d) t, fun h => Λ.hasSwaps_neutral fun _ => s h, o', fun x => ?_⟩
  have e : ∀ᶠ n : ℕ in hyperfilter ℕ, |x + ξ n - ξ n| ≤ n := by
    simpa using (tendsto_natCast_atTop_atTop.eventually_ge_atTop |x|).filter_mono Λ.le_atTop
  refine (((t (Z.real x)).congr_dist (X' := fun n => X n (x + ξ n)) ?_).ht_le (e.mono fun n m => ⟨b _ _ m, ?_⟩)).2
  · exact squeeze_zero' (.of_forall fun _ => dist_nonneg) (e.mono fun n m => by simpa only [Z.real_add] using near _ _ m)
      (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Λ.le_atTop)
  · grw [div_le_iff₀ (Real.exp_pos _), less _ _ m, l, Real.exp_add]
    linarith

end GaussianFoundations.RiemannRochFamily
end
end

-- Motives/Reductions/Stalks/LaxMaps.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Local.Build
open Lin.Sub Sheaf Filter Topology
variable {Λ K K' : Lin} [Ranked K] [Ranked K'] {ι κ : Type} [Finite ι] [Finite κ]

structure IsCut (A : Λ.Sub Unit) (φ : Lax Λ K) : Prop where
  surjective : φ.Surjective
  inf_top {ι : Type} [Finite ι] (F : Λ.Sub ι) : φ (F ⊓ A.pow ι) = φ F
  map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {F : Λ.Sub ι} : F ≤ A.pow ι → φ (F.map f) = (φ F).map f

namespace IsCut
variable {A : Λ.Sub Unit} {φ : Lax Λ K} (c : IsCut A φ)
include c

omit [Ranked K] in
theorem exists_le (Z : K.Sub ι) : ∃ F ≤ A.pow ι, φ F = Z := let ⟨F, e⟩ := c.surjective Z; ⟨_, inf_le_right, (c.inf_top F).trans e⟩

omit [Ranked K] in
theorem sup {F G : Λ.Sub ι} (h : F ≤ A.pow ι) (k : G ≤ A.pow ι) : φ (F ⊔ G) = φ F ⊔ φ G := by
  rw [Lin.Sub.sup_eq_map, c.map, Lax.map_prod, ← Lin.Sub.sup_eq_map]
  exact fun x m => mem_pow.2 (Sum.rec (mem_pow.1 (h (mem_prod.1 m).1)) (mem_pow.1 (k (mem_prod.1 m).2)))

omit [Ranked K] in
theorem exists_lax (ψ : Lax Λ K') (h : ∀ {ι : Type} [Finite ι] {F G : Λ.Sub ι}, φ F = φ G → rk (ψ F) = rk (ψ G)) :
    ∃ χ : Lax K K', ∀ {ι : Type} [Finite ι] (F : Λ.Sub ι), χ (φ F) = ψ F := by
  have mono {ι : Type} [Finite ι] {F G : Λ.Sub ι} (l : φ F ≤ φ G) : ψ F ≤ ψ G := calc
    _ = ψ (F ⊓ A.pow ι) := (eq_of_le_of_rk_le (ψ.mono inf_le_left) (h (c.inf_top F)).ge).symm
    _ ≤ ψ (F ⊓ A.pow ι ⊔ G ⊓ A.pow ι) := ψ.mono le_sup_left
    _ = ψ (G ⊓ A.pow ι) := (eq_of_le_of_rk_le (ψ.mono le_sup_right) (h (by simpa [c.sup, c.inf_top])).le).symm
    _ ≤ _ := ψ.mono inf_le_left
  obtain ⟨χ, e⟩ : ∃ χ : ∀ {ι : Type} [Finite ι], K.Sub ι → K'.Sub ι, ∀ {ι : Type} [Finite ι] (F : Λ.Sub ι), χ (φ F) = ψ F :=
    ⟨fun Z => ψ (c.surjective Z).choose, fun F => have e := (c.surjective (φ F)).choose_spec; (mono e.le).antisymm (mono e.ge)⟩
  refine ⟨⟨χ, @fun ι _ => by simpa using e (ι := ι) ⊤, @fun ι _ => by simpa using e (ι := ι) ⊥, @fun ι κ _ _ f X Y l => ?_⟩, e⟩
  obtain ⟨F, t, rfl⟩ := c.exists_le X; obtain ⟨G, rfl⟩ := c.surjective Y
  rw [e, e, ← map_le_iff]; exact (ψ.map_le F f).trans (mono (by rwa [c.map f t, map_le_iff]))

end IsCut

def toEmb (φ : Spec K K') (h : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : K.Sub ι), φ (X.map f) = (φ X).map f) : Emb K K' where
  toLax := φ.toLax
  map_map := h
  rk_eq := φ.rk_eq
  map_comap f X := eq_of_le_of_rk_le (φ.comap_le X f) <| by
    have : map f ⊤ ⊔ φ X = φ (map f ⊤ ⊔ X) := by simp [Lin.Sub.sup_eq_map, h]
    rw [φ.rk_eq, rk_comap, rk_comap, exc, this, φ.rk_eq, φ.rk_eq, exc]

theorem exists_lax_lim {U U' : Lin} [Ranked U] [Ranked U'] {𝒰 : Ultrafilter ℕ} (Γ : Ultra 𝒰 (fun _ => K) U) (Γ' : Ultra 𝒰 (fun _ => K') U')
    (φ : Lax K K') (C : ℝ) (h : ∀ {ι : Type} [Finite ι] (X Y : K.Sub ι), exc (φ X) (φ Y) ≤ C * exc X Y) :
    ∃ χ : Lax U U', ∀ {ι : Type} [Finite ι] (X : ℕ → K.Sub ι), χ (Γ.lim X) = Γ'.lim fun n => φ (X n) := by
  have mono {ι : Type} [Finite ι] {X Y : ℕ → K.Sub ι} (l : Γ.lim X ≤ Γ.lim Y) : Γ'.lim (fun n => φ (X n)) ≤ Γ'.lim fun n => φ (Y n) :=
    (Ultra.lim_le_iff Γ').2 <| squeeze_zero (by simp) (fun _ => h ..) (by simpa using ((Ultra.lim_le_iff Γ).1 l).const_mul C)
  obtain ⟨χ, e⟩ : ∃ χ : ∀ {ι : Type} [Finite ι], U.Sub ι → U'.Sub ι, ∀ {ι : Type} [Finite ι] (X : ℕ → K.Sub ι), χ (Γ.lim X) = Γ'.lim fun n => φ (X n) :=
    ⟨fun Z => Γ'.lim fun n => φ ((Ultra.surjective Γ Z).choose n), fun X =>
      have e := (Ultra.surjective Γ (Γ.lim X)).choose_spec; (mono e.le).antisymm (mono e.ge)⟩
  refine ⟨⟨χ, @fun ι _ => by simpa using e (ι := ι) fun _ => ⊤, @fun ι _ => by simpa using e (ι := ι) fun _ => ⊥, @fun ι κ _ _ f X Y l => ?_⟩, e⟩
  obtain ⟨X, rfl⟩ := Ultra.surjective Γ X; obtain ⟨Y, rfl⟩ := Ultra.surjective Γ Y
  rw [e, e, ← Γ'.lim_comap f trivial]; rw [← Γ.lim_comap f trivial] at l
  exact (mono l).trans (Ultra.lim_mono Γ' (.of_forall fun _ => φ.comap_le ..))

theorem exists_spec {L : Lin} [World L] [Sheaves L] [Complete K] (ψ : Lax (Core.lin L) K)
    (r : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Bdl X → rk (ψ (sheaf X)) = rk X) :
    ∃ φ : Spec L K, ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Bdl X → φ X = ψ (sheaf X) := by
  have H (ι : Type) [Finite ι] : ∃ g : L.Sub ι → K.Sub ι, Continuous g ∧ ∀ X, Bdl X → g X = ψ (sheaf X) := by
    have e {X Y : L.Sub ι} (h : Bdl X) (h' : Bdl Y) : exc (ψ (sheaf X)) (ψ (sheaf Y)) ≤ exc X Y := by
      rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, r h, ← r (Bdl.inf h h'), sheaf_inf h h']; exact sub_le_sub le_rfl (rk_mono (ψ.inf_le ..))
    have u := (LipschitzWith.mk_one (f := fun X : {X : L.Sub ι | Bdl X} => ψ (sheaf X.1))
      fun X Y => add_le_add (e X.2 Y.2) (e Y.2 X.2)).uniformContinuous
    exact ⟨_, (Degrees.dense.uniformContinuous_extend u).continuous, fun X h => Degrees.dense.extend_of_ind u ⟨X, h⟩⟩
  choose g c e using H
  refine ⟨⟨⟨g _, by simp [e], by simp [e], @fun ι κ _ _ f X Y l => ?_⟩, @fun ι _ => ?_⟩, e _ _⟩
  · suffices ∀ X Y, (g ι X).map f ≤ g κ (X.map f ⊔ Y) from map_le_iff.1 (by simpa only [sup_eq_right.2 (map_le_iff.2 l)] using this X Y)
    have := c ι; have := c κ
    refine fun X => isBundle_induction (isClosed_le (by fun_prop) (by fun_prop)) fun Y hY => ?_
    revert X
    refine isBundle_induction (isClosed_le ((Lin.Sub.continuous_map f).comp (c ι)) ((c κ).comp ((Lin.Sub.continuous_map f).sup continuous_const))) fun X hX => ?_
    rw [e _ _ hX, e _ _ (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))]
    exact (ψ.map_le ..).trans (ψ.mono (le_sheaf (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by simp [hX])))
  · exact eq_of_eq_on_bundle₂ (fun X h => by simp only [e _ _ h, r h]) (continuous_rk.comp (c ι)) continuous_rk

end GaussianFoundations.Motives.Local.Build
end
end

-- Motives/FlagGeometry/NonpositiveCurvature.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Curved
open MeasureTheory Set Filter Topology ENNReal

class Nonpos (X : Type*) [PseudoMetricSpace X] where
  mid : X → X → X
  dist_mid (x y z : X) : dist x (mid y z) ^ 2 ≤ dist x y ^ 2 / 2 + dist x z ^ 2 / 2 - dist y z ^ 2 / 4

open Nonpos
variable {X Y Ω : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [MeasurableSpace Ω] {μ : Measure Ω}

theorem dist_prod_sq (p q : WithLp 2 (X × Y)) : dist p q ^ 2 = dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2 := by
  rw [WithLp.prod_dist_eq_add (by simp)]
  simp only [toReal_ofNat, Real.rpow_ofNat, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (by positivity)

structure IsBary (μ : Measure Ω) (y : Ω → X) (b : X) : Prop where
  integrable (z) : Integrable (fun ω => dist (y ω) z ^ 2) μ
  le (z) : ∫ ω, dist (y ω) b ^ 2 ∂μ + dist b z ^ 2 ≤ ∫ ω, dist (y ω) z ^ 2 ∂μ

theorem IsBary.prod {y : Ω → X} {z : Ω → Y} {a b} (h : IsBary μ y a) (k : IsBary μ z b) :
    IsBary μ (fun ω => WithLp.toLp 2 (y ω, z ω)) (.toLp 2 (a, b)) := by
  constructor <;> intro p <;> simp only [dist_prod_sq, WithLp.toLp_fst, WithLp.toLp_snd]
  · exact (h.1 _).add (k.1 _)
  · rw [integral_add (h.1 _) (k.1 _), integral_add (h.1 _) (k.1 _)]; linarith [h.le p.fst, k.le p.snd]

variable [Nonpos X] [Nonpos Y]

instance : Nonpos ℝ := ⟨fun y z => (y + z) / 2, fun x y z => by simp only [Real.dist_eq, sq_abs]; linarith⟩

instance : Nonpos (WithLp 2 (X × Y)) := ⟨fun y z => .toLp 2 (mid y.fst z.fst, mid y.snd z.snd), fun x y z => by
  simp only [dist_prod_sq, WithLp.toLp_fst, WithLp.toLp_snd]; linarith [dist_mid x.fst y.fst z.fst, dist_mid x.snd y.snd z.snd]⟩

def IsConvex (C : Set X) : Prop := ∀ x ∈ C, ∀ y ∈ C, mid x y ∈ C

def Strong (F : X → ℝ) : Prop := ∀ x y, F (mid x y) ≤ F x / 2 + F y / 2 - dist x y ^ 2 / 4

theorem dist_mid_left (x y : X) : dist x (mid x y) = dist x y / 2 := by
  have a : dist x (mid x y) ≤ dist x y / 2 := le_of_sq_le_sq (by have := dist_mid x x y; rw [dist_self] at this; linarith) (by positivity)
  have b : dist y (mid x y) ≤ dist x y / 2 :=
    le_of_sq_le_sq (by have := dist_mid y x y; rw [dist_self, dist_comm y x] at this; linarith) (by positivity)
  linarith [dist_triangle_right x y (mid x y)]

variable {F : X → ℝ} {C : Set X} {b z : X}

theorem Strong.growth (h : Strong F) (c : IsConvex C) (m : b ∈ C) (min : ∀ z ∈ C, F b ≤ F z) (hz : z ∈ C) : F b + dist b z ^ 2 ≤ F z := by
  have k (n : ℕ) : F b + (1 - 2⁻¹ ^ n) * dist b z ^ 2 ≤ F z := by
    induction n generalizing z with
    | zero => simpa using min z hz
    | succ n ih => have := ih (c b m z hz); rw [dist_mid_left] at this; rw [pow_succ _ n]; linarith [h b z]
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by simp) (by norm_num)
  simpa using le_of_tendsto' (((t.const_sub 1).mul_const _).const_add _) k

variable [CompleteSpace X] [CompleteSpace Y]

theorem Strong.exists_min (h : Strong F) (cont : Continuous F) (pos : ∀ x, 0 ≤ F x) (c : IsConvex C) (cl : IsClosed C) (ne : C.Nonempty) :
    ∃ b ∈ C, ∀ z ∈ C, F b + dist b z ^ 2 ≤ F z := by
  have bdd : BddBelow (F '' C) := ⟨0, forall_mem_image.2 fun x _ => pos x⟩
  obtain ⟨u, anti, t, m⟩ := exists_seq_tendsto_sInf (ne.image F) bdd
  choose x m e using m
  have low z (m : z ∈ C) : sInf (F '' C) ≤ F z := csInf_le bdd ⟨z, m, rfl⟩
  obtain ⟨b, l⟩ := cauchySeq_tendsto_of_complete <| cauchySeq_of_le_tendsto_0' (s := x) (fun n => √(4 * (u n - sInf (F '' C))))
    (fun n k l => Real.le_sqrt_of_sq_le (by linarith [h (x n) (x k), low _ (c _ (m n) _ (m k)), e n, e k, anti l]))
    (by simpa using ((t.sub_const (sInf (F '' C))).const_mul 4).sqrt)
  have hb := cl.mem_of_tendsto l (.of_forall m)
  exact ⟨b, hb, fun z => h.growth c hb (tendsto_nhds_unique (((cont.tendsto b).comp l).congr e) t ▸ low)⟩

variable [IsProbabilityMeasure μ] {y : Ω → X}

omit [CompleteSpace X] in
theorem strong_integral (i : ∀ z, Integrable (fun ω => dist (y ω) z ^ 2) μ) : Strong fun z => ∫ ω, dist (y ω) z ^ 2 ∂μ := fun a b => by
  have j := ((i a).div_const 2).fun_add ((i b).div_const 2)
  refine (integral_mono (i _) (j.sub' (integrable_const _)) fun ω => dist_mid (y ω) a b).trans ?_
  rw [integral_sub j (integrable_const _), integral_add ((i a).div_const 2) ((i b).div_const 2)]; simp [integral_div]

theorem exists_isBary (h : ∀ z, MemLp (fun ω => dist (y ω) z) 2 μ) : ∃ b, IsBary μ y b := by
  have i z := (h z).integrable_sq
  have c : Continuous fun z => ∫ ω, dist (y ω) z ^ 2 ∂μ := continuous_iff_continuousAt.2 fun a => by
    refine continuousAt_of_dominated (.of_forall fun z => (i z).1) ?_ ((h a).add (memLp_const 1)).integrable_sq (.of_forall fun ω => by fun_prop)
    filter_upwards [Metric.ball_mem_nhds a one_pos] with z (m : dist z a < 1); filter_upwards with ω
    rw [norm_pow, Real.norm_of_nonneg dist_nonneg, Pi.add_apply]; gcongr; linarith [dist_triangle_right (y ω) z a]
  obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure μ
  obtain ⟨b, -, k⟩ := (strong_integral i).exists_min (C := univ) c (fun _ => by positivity) (fun _ _ _ h => h) isClosed_univ ⟨y ω, trivial⟩
  exact ⟨b, i, fun z => k z trivial⟩

theorem IsBary.mem_integral (h : IsBary μ y b) {C : Set (X × ℝ)} (c : ∀ p ∈ C, ∀ q ∈ C, (mid p.1 q.1, (p.2 + q.2) / 2) ∈ C) (cl : IsClosed C)
    {f : Ω → ℝ} (i : Integrable f μ) (m : ∀ᵐ ω ∂μ, (y ω, f ω) ∈ C) : (b, ∫ ω, f ω ∂μ) ∈ C := by
  generalize e : ∫ ω, f ω ∂μ = I
  obtain ⟨⟨p, r⟩, hp, k⟩ := Strong.exists_min (F := (dist (WithLp.toLp 2 (b, I)) · ^ 2)) (C := WithLp.ofLp ⁻¹' C) (dist_mid _) (by fun_prop)
    (fun _ => by positivity) (fun _ p _ q => c _ p _ q) (cl.preimage (WithLp.prod_continuous_ofLp ..)) ⟨.toLp 2 _, m.exists.choose_spec⟩
  have := integral_mono_ae ((h.1 p).fun_add (integrable_const (dist b p ^ 2 + 2 * r * (r - I)))) ((h.1 b).fun_add (i.const_mul (2 * (r - I)))) <|
    m.mono fun ω m => by
      have := k (.toLp 2 _) m; simp only [dist_prod_sq, WithLp.toLp_fst, WithLp.toLp_snd, Real.dist_eq, sq_abs, dist_comm (y ω)] at this ⊢; linarith
  rw [integral_add (h.1 p) (integrable_const _), integral_add (h.1 b) (i.const_mul _), integral_const_mul, e, integral_const, probReal_univ, one_smul] at this
  have d : dist b p = 0 := by nlinarith [h.le p, sq_nonneg (r - I)]
  obtain rfl : r = I := by nlinarith [h.le p]
  exact (((Metric.inseparable_iff.2 d).prod .rfl).mem_closed_iff cl).2 hp

theorem IsBary.mem (h : IsBary μ y b) (c : IsConvex C) (cl : IsClosed C) (m : ∀ᵐ ω ∂μ, y ω ∈ C) : b ∈ C :=
  h.mem_integral (C := Prod.fst ⁻¹' C) (fun _ p _ q => c _ p _ q) (cl.preimage continuous_fst) (integrable_const 0) m

theorem IsBary.jensen (h : IsBary μ y b) (m : AEStronglyMeasurable y μ) {φ : X → ℝ≥0∞} (lsc : LowerSemicontinuous φ)
    (c : ∀ x z, 2 * φ (mid x z) ≤ φ x + φ z) : φ b ≤ ∫⁻ ω, φ (y ω) ∂μ := by
  obtain e | fin := eq_or_ne (∫⁻ ω, φ (y ω) ∂μ) ∞
  · simp [e]
  borelize X
  have m : AEMeasurable (fun ω => φ (y ω)) μ := lsc.measurable.comp_aemeasurable m.aemeasurable
  rw [← ofReal_toReal fin, ← integral_toReal m (ae_lt_top' m fin)]
  refine (h.mem_integral (C := {p | 0 ≤ p.2 ∧ φ p.1 ≤ .ofReal p.2}) (fun p ⟨a, l⟩ q ⟨b, k⟩ => ⟨by positivity, ?_⟩)
    ((isClosed_le continuous_const continuous_snd).inter (lsc.isClosed_epigraph.preimage (continuous_id.prodMap continuous_ofReal)))
    (integrable_toReal_of_lintegral_ne_top m fin) ((ae_lt_top' m fin).mono fun _ l => by simp [l.ne])).2
  rw [ofReal_div_of_pos two_pos, ofReal_ofNat, ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm, ofReal_add a b]
  exact (c ..).trans (add_le_add l k)

end GaussianFoundations.Motives.Curved
end
end

-- Sheaves/Construction/EulerDegree.lean
section
noncomputable section
namespace GaussianFoundations.Sheaf.Build
open Lin.Sub
variable {L : Lin} {ι κ μ ν : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν]

theorem map_fibre (X : L.Sub μ) (Y : L.Sub ν) (f : Mat μ ι) (f' : Mat ν κ) (g : Mat ι κ) :
    (X.prod Y ⊓ ker (f'.comp .snd - (g.comp f).comp .fst)).map (f.comp .fst) = X.map f ⊓ (Y.map f').comap g := by
  apply GaussianFoundations.Lin.Sub.ext; intro x; simp only [mem_map, mem_inf, mem_prod, mem_comap, mem_bot, Mat.sub_app, Mat.comp_app, Mat.pull_app, sub_eq_zero]
  exact ⟨fun ⟨z, h, e⟩ => ⟨⟨_, h.1.1, e⟩, _, h.1.2, e ▸ h.2⟩, fun ⟨⟨y, h, e⟩, z, h', e'⟩ => ⟨Sum.elim y z, by simp [*]⟩⟩

theorem prod_inf_ker (f : Mat ι κ) (X : L.Sub ι) (Y : L.Sub κ) :
    X.prod Y ⊓ ker (f.copair 1) = (X ⊓ Y.comap f).map (.pair 1 (-f)) := by
  refine le_antisymm (fun x h => ?_) (map_le_iff.2 fun x h => by simp_all [funext_iff])
  have e : f.app (fun i => x (.inl i)) = -fun k => x (.inr k) := by simp_all [eq_neg_iff_add_eq_zero]
  exact ⟨fun i => x (.inl i), by simpa [e] using mem_prod.1 h.1, by simp [e, funext_iff]⟩

theorem exists_null {K : Type} [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K] (r : ∀ {ι : Type} [Finite ι], L.Sub ι → K)
    (exact : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι), r (X ⊓ ker f) + r (X.map f) = r X)
    (mono : ∀ {ι : Type} [Finite ι] {X Y : L.Sub ι}, X ≤ Y → r X ≤ r Y) :
    ∃ N : Null L, ∀ {ι : Type} [Finite ι] (X Y : L.Sub ι), N.le X Y ↔ r (X ⊓ Y) = r X := by
  have bot {ι : Type} [Finite ι] : r (⊥ : L.Sub ι) = 0 := by simpa using exact (1 : Mat ι ι) ⊥
  have inj {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X : L.Sub ι} (h : ∀ x : ι → L.M, f.app x = 0 → x = 0) : r (X.map f) = r X := by
    simpa [show X ⊓ ker f = ⊥ from le_bot_iff.1 fun x hx => h x hx.2, bot] using exact f X
  have fibre {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι) Y : r (X ⊓ comap f Y) + r (X.map f ⊔ Y) = r Y + r X := by
    have := (exact (f.copair 1) (X.prod Y)).trans (exact .fst _).symm
    rwa [prod_inf_ker, inj fun x h => by simp_all [funext_iff], map_copair_prod, Lin.Sub.map_one, map_fst_prod, ker, comap_fst, ← prod_inf,
      inf_bot_eq, inf_top_eq, ← map_inr, inj fun x h => by simpa [funext_iff] using h] at this
  have key {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι) Y : r X ≤ r (X ⊓ comap f Y) ↔ r (X.map f ⊔ Y) ≤ r Y := by
    have := fibre f X Y; grind only
  have dual {ι : Type} [Finite ι] (X Y : L.Sub ι) : r X ≤ r (X ⊓ Y) ↔ r (X ⊔ Y) ≤ r Y := by simpa using key 1 X Y
  have weak {ι : Type} [Finite ι] {X X' Y Y' : L.Sub ι} (l : X' ≤ X) (l' : Y ≤ Y') (h : r X ≤ r (X ⊓ Y)) : r X' ≤ r (X' ⊓ Y') :=
    (dual ..).2 ((mono (by order)).trans ((dual X Y').1 (h.trans (mono (by order)))))
  have meet {ι : Type} [Finite ι] {X Y Z T : L.Sub ι} (h : r X ≤ r (X ⊓ Y)) (l : X ⊓ Y ≤ T) (h' : r T ≤ r (T ⊓ Z)) : r X ≤ r (X ⊓ (Y ⊓ Z)) :=
    inf_assoc X Y Z ▸ h.trans (weak l le_rfl h')
  exact ⟨{
    le X Y := r X ≤ r (X ⊓ Y)
    of_le h := by simp [h]
    trans h h' := weak le_rfl inf_le_right (meet h inf_le_right h')
    le_inf h h' := meet h inf_le_left h'
    map f X Y h := (dual ..).2 ((key ..).1 (weak le_rfl ((gc f).le_u_l Y) h))
    comap f X Y h := (key ..).2 ((dual ..).1 (weak ((gc f).l_u_le X) le_rfl h)) }, fun X Y => (mono inf_le_left).ge_iff_eq⟩

variable [World L] {X : L.Sub ι} {Y : L.Sub κ} {D : ι → L.Div} {E : κ → L.Div}

theorem deg_bot (D : ι → L.Div) : deg D (⊥ : L.Sub ι) = 0 := by
  have h (Y : L.Sub Unit) o b := World.deg_tens D (fun _ => 0) (S := ∅) (Y := Y) (On _).bot o Bdl.bot b
  have a := h ⊥ (by simp) (by simp)
  have b := h ⊤ (by simp) (by simp)
  first | (simp; done) | (simp at a b; linarith)

theorem deg_prod (h : Bdl X) (h' : Bdl Y) : deg (Sum.elim D E) (X.prod Y) = deg D X + deg E Y := by
  simp only [deg, Degrees.vol_prod, Degrees.ht_prod h h']; ring

theorem deg_exact {f : Mat ι κ} (i : f.Integral D E) (h : Bdl X) : deg D X ≤ deg D (X ⊓ ker f) + deg E (X.map f) := Degrees.exact i h

end Build
open Lin.Sub
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ]

namespace Pres

abbrev of (X : L.Sub ι) (b : Bdl X) (V : ι → L.Div := fun _ => 0) (n : ∀ i, 0 ≤ V i := by simp) : Pres L ι := ⟨ι, V, X, 1, n, b⟩

abbrev fibre (p : Pres L ι) (g : Mat ι κ) (q : Pres L κ) : Pres L ι :=
  ⟨p.κ ⊕ q.κ, Sum.elim p.V q.V, p.X.prod q.X ⊓ ker (q.f.comp .snd - (g.comp p.f).comp .fst), p.f.comp .fst, Sum.rec p.nonneg q.nonneg,
    Bdl.inf (Bdl.prod p.bdl q.bdl) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))⟩

def euler (p : Pres L ι) : ℝ := deg (fun k => -p.V k) p.K - deg (fun k => -p.V k) p.X

def Factors (p q : Pres L ι) : Prop :=
  ∃ g : Mat p.κ q.κ, (g.Integral (fun k => -p.V k) fun k => -q.V k) ∧ ∀ x ∈ p.X, g.app x ∈ q.X ∧ q.f.app (g.app x) = p.f.app x

theorem Factors.map_le {p q : Pres L ι} : p.Factors q → p.X.map p.f ≤ q.X.map q.f := fun ⟨_, _, h⟩ => map_le_iff.2 fun x m => ⟨_, h x m⟩

theorem Factors.euler_le {p q : Pres L ι} (h : p.Factors q) (s : q.X.map q.f ≤ p.X.map p.f) : q.euler ≤ p.euler := by
  obtain ⟨g, i, h⟩ := h
  have a := Build.deg_exact (f := g.copair 1) ((i.comp .fst).add ((Mat.Integral.refl _).comp .snd)) (Bdl.prod p.bdl q.bundle_presentation_subspace)
  have onto : p.X.map g ⊔ q.K = q.X := le_antisymm (sup_le (map_le_iff.2 fun x m => (h x m).1) inf_le_left) fun y m => by
    obtain ⟨x, hx, e⟩ := s ⟨y, m, rfl⟩
    exact mem_sup.2 ⟨g.app x, ⟨x, hx, rfl⟩, y - g.app x, mem_inf.2 ⟨sub_mem m (h x hx).1, by simp [(h x hx).2, e]⟩, by simp⟩
  have k : p.X ⊓ q.K.comap g = p.K := by apply GaussianFoundations.Lin.Sub.ext; intro x; simp +contextual [h x]
  rw [Build.deg_prod p.bdl q.bundle_presentation_subspace, map_copair_prod, Lin.Sub.map_one, onto, Build.prod_inf_ker, k] at a
  have b := Build.deg_exact (D := Sum.elim (fun k => -p.V k) fun k => -q.V k) .fst (Bdl.map (f := .pair 1 (-g)) p.bundle_presentation_subspace)
  rw [show p.K.map (.pair 1 (-g)) ⊓ ker .fst = ⊥ from le_bot_iff.1 (by rintro _ ⟨⟨x, -, rfl⟩, e⟩; obtain rfl : x = 0 := (by simpa using e); exact map_zero _),
    Build.deg_bot, show (p.K.map (.pair 1 (-g))).map .fst = p.K by apply GaussianFoundations.Lin.Sub.ext; intro; simp [-mem_inf]] at b
  unfold euler; linarith

end Pres
end GaussianFoundations.Sheaf
end
end

-- Statement/Codes.lean
section
noncomputable section
namespace GaussianFoundations.Integers
open Lin.Sub Filter Topology MeasureTheory Galois Places
variable {L : Lin} [World L] {ι : Type} [Finite ι] {Z : Flow}

def constants (L : Lin) [World L] : SubField L := ⟨Neutral, closed_neutral, fun g _ => (neutral_perm g).2⟩

def fieldOf {I : Type} (A : I → L.Sub ι) : SubField L := constants L ⊔ ⨆ z, .single (A z)

structure Acts (Z : Flow) (F : SubField L) where
  toFun : Z → PartialFieldEmb F L
  constants_le : constants L ≤ F
  mem {ι : Type} [Finite ι] (u) {X : L.Sub ι} : F X → F (toFun u X)
  one_apply {ι : Type} [Finite ι] {X : L.Sub ι} : F X → toFun 1 X = X
  mul_apply {ι : Type} [Finite ι] (u u') {X : L.Sub ι} : F X → toFun (u * u') X = toFun u' (toFun u X)
  continuous {ι : Type} [Finite ι] {X : L.Sub ι} : F X → Continuous fun u => toFun u X
  const {ι : Type} [Finite ι] (u) {X : L.Sub ι} : Neutral X → toFun u X = X

instance {F : SubField L} : CoeFun (Acts Z F) fun _ => Z → PartialFieldEmb F L := ⟨Acts.toFun⟩

def symmetries (A : Z → L.Sub ι) : Set Z :=
  {u | ∃ τ : PartialFieldEmb (fieldOf A) L, (∀ (κ : Type) [Finite κ] (X : L.Sub κ), Neutral X → τ X = X) ∧ ∀ z, τ (A z) = A (z * u)}

def FiniteHeight (A : Z → L.Sub ι) : Prop := ∃ C, ∀ z, Bdl (A z) ∧ ht (A z) ≤ C * Z.exp z

def SubspaceFamilyCondition (A : Z → L.Sub ι) : Prop := ∀ ε > 0, ∃ C, ∀ z, ∃ X, Bdl X ∧ dist X (A z) ≤ ε ∧ ht X ≤ C * Z.exp z

structure Theta (L : Lin) [World L] where
  primes : PrimeDivisors L Nat.Primes
  A : ℝ → L.Sub Unit
  uniformContinuous : UniformContinuous A
  ht_le : ∃ C, ∀ t, Bdl (A t) ∧ ht (A t) ≤ C * Real.exp t
  congruent : ∃ C, ∀ h > 0, ∀ᶠ p : Nat.Primes in cofinite, ∀ t, ∀ j ≥ (1 : ℕ),
    distAt ((h * Real.exp t * Real.log p) • primes.div p) (A (t + j * Real.log p)) (A t) ≤ C * h
  exists_ne : ∃ s t, A s ≠ A t

def Theta.field (Θ : Theta L) : SubField L := fieldOf Θ.A

structure Above (Θ : Theta L) (Z : Flow) where
  field : SubField L
  act : Acts Z field
  le : Θ.field ≤ field
  act_theta (u t) : act u (Θ.A t) = Θ.A (t + Z.pos u)

structure Cover (Θ : Theta L) (Z : Flow) extends Above Θ Z where
  faithful (g) : Z.pos g = 0 → (∀ (ι : Type) [Finite ι] (X : L.Sub ι), field X → act g X = X) → g = 1
  fixed {ι : Type} [Finite ι] {X : L.Sub ι} : field X → (∀ g, Z.pos g = 0 → act g X = X) → Θ.field X

variable [Sheaves L] [Places L]

instance instMeasurableSpacePrimes : MeasurableSpace Nat.Primes := ⊤

abbrev PrimePlace (L : Lin) [World L] [Sheaves L] [Places L] := Nat.Primes × L.Place

def placesOver (D : PrimeDivisors L Nat.Primes) (p : Nat.Primes) : Measure L.Place :=
  volume.withDensity fun v => .ofReal (order (D.div p) v)

def window (D : PrimeDivisors L Nat.Primes) (ℓ P : ℝ) : Measure (PrimePlace L) :=
  .sum fun p : {p : Nat.Primes // Real.log p ∈ Set.Ico P (P + ℓ)} => ENNReal.ofReal (Real.log p.1 / p.1) • (placesOver D p).map (Prod.mk p.1)

def locDist (v : L.Place) (a : ℝ) (X Y : L.Sub ι) : ℝ :=
  ∫ t in (0 : ℝ)..1, (2 * (Nat.card ι - tailOf (.fst + .snd) (X.prod Y) v (t * a)) - rk X - rk Y)

def thickDist (D : PrimeDivisors L Nat.Primes) (x : PrimePlace L) (h : ℝ) (X Y : L.Sub ι) : ℝ :=
  locDist x.2 (h * (Real.log x.1 / x.1 * order (D.div x.1) x.2)) X Y

structure Classes (D : PrimeDivisors L Nat.Primes) (Z : Flow) where
  givenSet : Set (PrimePlace L)
  cls : PrimePlace L → Z
  measurableSet : MeasurableSet givenSet
  measurable : Measurable cls
  pos_cls (x) : Z.pos (cls x) = Real.log x.1
  length : ℝ
  heavy : ∃ c > 0, ∀ᶠ P in atTop, c ≤ window D length P givenSet

def HoldsForMostPlaces (D : PrimeDivisors L Nat.Primes) (Q : PrimePlace L → Prop) : Prop := ∀ ℓ, Tendsto (fun P => window D ℓ P {x | ¬Q x}) atTop (𝓝 0)

namespace Classes
variable {D : PrimeDivisors L Nat.Primes} (θ : Classes D Z)

def Crosses (A : Z → L.Sub ι) : Prop := ∀ ε > 0, ∃ h > 0, ∀ z, ∀ᶠ P in atTop,
  window D θ.length P {x ∈ θ.givenSet | ε < thickDist D x (h * Z.exp z) (A z) (A (z * (θ.cls x)⁻¹))} ≤ .ofReal ε

structure IsCode (A : Z → L.Sub ι) : Prop where
  uniformContinuous : UniformContinuous A
  cheap : SubspaceFamilyCondition A
  crosses : θ.Crosses A

def Full : Prop := HoldsForMostPlaces D (· ∈ θ.givenSet)

end Classes

def Faithful (A : Z → L.Sub ι) : Prop := ∀ g, Z.pos g = 0 → (∀ z, A (z * g) = A z) → g = 1

def Acts.periods {F : SubField L} (ρ : Acts Z F) (v : L.Place) : Set Z :=
  {u | ∀ (ι : Type) [Finite ι] (B : L.Sub ι), F B → val v (ρ u B) = val v B}

end GaussianFoundations.Integers
end
end

-- Statement/HeckeRiemannHypothesis.lean
section
namespace GaussianFoundations.Statement
open NumberField Complex Filter

structure Hecke (K : Type) [Field K] [NumberField K] where
  χ : Ideal (𝓞 K) →*₀ ℂ
  𝔪 : Ideal (𝓞 K)
  ne_bot : 𝔪 ≠ ⊥
  norm_eq (𝔞) : 𝔞 ≠ ⊥ → IsCoprime 𝔞 𝔪 → ‖χ 𝔞‖ = 1
  eq_zero (𝔞) : ¬IsCoprime 𝔞 𝔪 → χ 𝔞 = 0
  t : InfinitePlace K → ℝ
  n : InfinitePlace K → ℤ
  principal (a : 𝓞 K) : a ≠ 0 → a - 1 ∈ 𝔪 →
    χ (.span {a}) = ∏ v : InfinitePlace K, (v (a : K) : ℂ) ^ (t v * I) * (v.embedding a / v (a : K)) ^ n v

variable {K : Type} [Field K] [NumberField K]

def Hecke.Radial (ψ : Hecke K) : Prop := ∀ v : InfinitePlace K, v.IsComplex → ψ.n v = 0

def Hecke.IsPower (ψ : Hecke K) (s : ℂ) : Prop := ∀ 𝔞 ≠ ⊥, IsCoprime 𝔞 ψ.𝔪 → ψ.χ 𝔞 = (𝔞.absNorm : ℂ) ^ s

structure Hecke.IsHeckeLFunction (ψ : Hecke K) (L : ℂ → ℂ) : Prop where
  hasSum (s : ℂ) : 1 < s.re → HasSum (fun 𝔞 : Ideal (𝓞 K) => ψ.χ 𝔞 / (𝔞.absNorm : ℂ) ^ s) (L s)
  meromorphic : MeromorphicOn L Set.univ
  analytic (s : ℂ) : ¬ψ.IsPower (s - 1) → AnalyticAt ℂ L s

def RiemannHypothesis : Prop := ∀ (K : Type) [Field K] [NumberField K] (ψ : Hecke K),
  ∃ L, ψ.IsHeckeLFunction L ∧ ∀ s : ℂ, 1 / 2 < s.re → ¬ψ.IsPower (s - 1) → L s ≠ 0

def PrimeSums : Prop := ∀ (K : Type) [Field K] [NumberField K] (ψ : Hecke K), (∀ s, ¬ψ.IsPower s) → ∀ ε > (0 : ℝ),
  (fun x : ℝ => ∑ᶠ (𝔭 : Ideal (𝓞 K)) (_ : 𝔭.IsMaximal ∧ 𝔭.absNorm ≤ x), ψ.χ 𝔭) =O[atTop] fun x => x ^ (1 / 2 + ε)

open IsDedekindDomain IdeleClassGroup

def IdelicRiemannHypothesis : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (χ : IdeleClassGroup (𝓞 K) K →ₜ* Circle)
    (ϖ : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ), (∀ v, Valued.v (ϖ v).val = WithZero.exp (-1 : ℤ)) →
    ∃ (E : ℂ → ℂ) (m : ℕ) (τ : ℝ), Differentiable ℂ E ∧ m ≤ 1 ∧ (∀ s : ℂ, 1 / 2 < s.re → E s ≠ 0) ∧ ∀ s : ℂ, 1 < s.re →
      HasProd (fun v : {v | ∀ u, Valued.v u.val = 1 → χ (ofAdicCompletion (𝓞 K) K v u) = 1} =>
        (1 - χ (ofAdicCompletion (𝓞 K) K v (ϖ v)) / (v.val.asIdeal.absNorm : ℂ) ^ s)⁻¹) (E s / (s - τ * I - 1) ^ m)

def SameCharacters : Prop := ∀ (K : Type) [Field K] [NumberField K],
  let Same (χ : IdeleClassGroup (𝓞 K) K →ₜ* Circle) (ψ : Hecke K) := ∀ v ϖ, IsCoprime v.asIdeal ψ.𝔪 →
    Valued.v ϖ.val = WithZero.exp (-1 : ℤ) → χ (ofAdicCompletion (𝓞 K) K v ϖ) = ψ.χ v.asIdeal
  (∀ χ, ∃ ψ, Same χ ψ ∧ ∀ v, (∀ u, Valued.v u.val = 1 → χ (ofAdicCompletion (𝓞 K) K v u) = 1) → IsCoprime v.asIdeal ψ.𝔪) ∧
    (∀ ψ, ∃! χ, Same χ ψ) ∧
    ∀ χ ψ, Same χ ψ → (ψ.Radial ↔ ∀ w u, w.IsComplex → ‖u.val‖ = 1 → χ (ofCompletion (𝓞 K) K w u) = 1)

end GaussianFoundations.Statement
end

-- ArtinReciprocity/Defs.lean
section
namespace GaussianFoundations.Artin
open NumberField Statement

class Reciprocity : Prop where
  exists_hecke (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [IsGalois F K]
    [IsCyclic Gal(K/F)] (χ : Gal(K/F) →* ℂ) :
    ∃ ψ : Hecke F, ψ.t = 0 ∧ ψ.Radial ∧ ∀ (P : Ideal (𝓞 K)) (g : Gal(K/F)), P.IsMaximal →
      IsCoprime (P.under (𝓞 F)) ψ.𝔪 → IsArithFrobAt (𝓞 F) g P → ψ.χ (P.under (𝓞 F)) = χ g

end GaussianFoundations.Artin
end

