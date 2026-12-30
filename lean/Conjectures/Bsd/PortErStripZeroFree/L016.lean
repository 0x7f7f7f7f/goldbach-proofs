import Conjectures.Bsd.PortErStripZeroFree.L010

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Limit/TiltedDegreeBounds.lean
section
namespace GaussianFoundations.Limit
open Filter Topology Lin.Sub
variable {L : Lin} [Ranked L] [Degrees L] {ι : Type} [Finite ι] {R' R : L.Sub ι} {D : ι → L.Div} {w a m C ε : ℝ}

theorem eventually_le_ht (h : ¬(Bdl R ∧ ht R ≤ C)) : ∀ᶠ a in atTop, ∀ X, Bdl X → C ≤ ht X + a * dist X R := by
  obtain ⟨δ, d, h⟩ := Metric.isOpen_iff.1 (Degrees.closed (L := L) (ι := ι) C).isOpen_compl R h
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (C / δ)] with a a0 a1 X b
  obtain l | l := lt_or_ge (dist X R) δ
  · linarith [not_le.1 fun e => h l ⟨b, e⟩, mul_nonneg a0 (dist_nonneg (x := X) (y := R))]
  · linarith [(div_le_iff₀ d).1 a1, mul_le_mul_of_nonneg_left l a0, ht_nonneg b]

theorem eventually_deg_le (D : ι → L.Div) (w : ℝ) (R : L.Sub ι) (e : 0 < ε) :
    ∀ᶠ a in atTop, ∀ X, Bdl X → deg D X + w * rk X ≤ deg D R + w * rk R + ε + a * dist X R := by
  obtain ⟨a, h⟩ := (eventually_le_ht (R := R) (C := ht R - ε) fun h => by linarith [h.2]).exists
  obtain ⟨V, -, v⟩ := exists_abs_le D
  filter_upwards [eventually_ge_atTop (a + ddeg V + |w|)] with b l X x
  have := (le_abs_self _).trans ((abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (abs_rk_sub_le X R) (abs_nonneg w)))
  unfold deg; linarith [h X x, le_of_abs_le (abs_vol_sub_le v X R), mul_le_mul_of_nonneg_right l (dist_nonneg (x := X) (y := R))]

theorem exists_bound (b' : Bdl R') (b : Bdl R) (l : R' ≤ R) (h : ∀ X, Bdl X → R' ≤ X → X ≤ R → deg D X + w * rk X ≤ m) (e : 0 < ε) :
    ∃ a ≥ 0, Bound D w a R' R (m + ε) := by
  obtain ⟨a, p, s', s⟩ := ((eventually_ge_atTop 0).and <| (eventually_deg_le D w R' (half_pos e)).and (eventually_deg_le D w R (half_pos e))).exists
  refine ⟨a, p, fun X x => ?_⟩
  have y := Bdl.inf x b
  replace s' := s' _ (Bdl.inf x b'); replace s := s _ (Bdl.sup x b)
  rw [dist_of_le inf_le_right] at s'; rw [dist_comm, dist_of_le le_sup_right] at s
  have d := deg_sup_add_inf D y b'; have r := rk_sup_add_inf (X ⊓ R) R'
  rw [inf_assoc, inf_eq_right.2 l] at d r
  rw [exc, excess_eq_rank_sub_rank_inf₂, inf_comm]
  linear_combination s + s' + d + deg_sup_add_inf D x b + h _ (Bdl.sup y b') le_sup_right (sup_le inf_le_right l) - w * (r + rk_sup_add_inf X R)

theorem exists_bound_neutral [Complete L] (p : 0 ≤ a) (h : ∀ X, Neutral X → rk X - a * exc X R ≤ m) (e : 0 < ε) :
    ∃ t > 0, ∀ X, Bdl X → rk X - a * exc X R - t * ht X ≤ m + ε := by
  by_contra! n
  let F (k : ℕ) (X : L.Sub ι) := rk X - a * exc X R - (k + 1) * ht X
  have max k : ∃ X, Bdl X ∧ m + ε ≤ F k X ∧ ∀ Z, Bdl Z → F k Z ≤ F k X + ε / 4 / 2 ^ k := by
    obtain ⟨X, x, l⟩ := n (k + 1) (by positivity)
    have b : BddAbove (F k '' {X | Bdl X}) := ⟨Nat.card ι, Set.forall_mem_image.2 fun X x => by
      dsimp only [F]; linarith [rk_le_card X, mul_nonneg p (exc_nonneg X R), mul_nonneg k.cast_add_one_pos.le (ht_nonneg x)]⟩
    obtain ⟨_, ⟨Y, y, rfl⟩, l⟩ := exists_lt_of_lt_csSup ⟨_, Set.mem_image_of_mem (F k) (a := {X | Bdl X}) x⟩
      (max_lt (l.trans_le (le_csSup b ⟨X, x, rfl⟩)) (sub_lt_self _ (show 0 < ε / 4 / 2 ^ k by positivity)))
    rw [max_lt_iff] at l
    exact ⟨Y, y, l.1.le, fun Z z => by linarith [le_csSup b ⟨Z, z, rfl⟩, l.2]⟩
  choose X b l u using max
  obtain ⟨U, z, s⟩ : ∃ U : ℕ → ℕ → L.Sub ι, U 0 = X ∧ ∀ n k, U (n + 1) k = X k ⊔ U n (k + 1) :=
    ⟨Nat.rec X fun _ U k => X k ⊔ U (k + 1), rfl, fun _ _ => rfl⟩
  have good n k : Bdl (U n k) ∧ m + ε - ε / 2 / 2 ^ k ≤ F k (U n k) := by
    induction n generalizing k with
    | zero => rw [z]; exact ⟨b k, (sub_le_self _ (by positivity)).trans (l k)⟩
    | succ n ih =>
      obtain ⟨y, ih⟩ := ih (k + 1)
      rw [s]; generalize U n (k + 1) = Y at y ih
      have r : exc (X k ⊔ Y) R + exc (X k ⊓ Y) R ≤ exc (X k) R + exc Y R := by
        have := rk_sup_add_inf (X k ⊔ R) (Y ⊔ R)
        rw [← sup_sup_distrib_right] at this
        unfold exc; linarith [rk_mono (show X k ⊓ Y ⊔ R ≤ (X k ⊔ R) ⊓ (Y ⊔ R) by order)]
      have := u k _ (Bdl.inf (b k) y)
      simp only [F, Nat.cast_succ] at this ih ⊢
      exact ⟨Bdl.sup (b k) y, by linear_combination this + ih + ht_nonneg y + a * r + (k + 1) * ht_sup_add_inf (b k) y - rk_sup_add_inf (X k) Y⟩
  have mono n k : U n k ≤ U (n + 1) k := by
    induction n generalizing k with
    | zero => simp [s, z]
    | succ n ih => rw [s, s (n + 1)]; exact sup_le_sup_left (ih _) _
  choose V v using fun k => Flag.exists_tendsto (.inl (monotone_nat_of_le_succ (mono · k)))
  obtain ⟨Y, y⟩ := Flag.exists_tendsto (Y := V) <| .inr <| antitone_nat_of_succ_le fun k =>
    le_of_tendsto_of_tendsto' (v (k + 1)) ((v k).comp (tendsto_add_atTop_nat 1)) (by simp [s])
  let g (X : L.Sub ι) := rk X - a * exc X R - m - ε / 2
  have c : Continuous g := by (have mathRule0 := @GaussianFoundations.continuous_rk.{0}; (have mathRule0 := @GaussianFoundations.continuous_excess₃.{0,0}; fun_prop))
  have hV (k : ℕ) := bdl_and_height_le_of_tendsto (v k) (((c.tendsto _).comp (v k)).div_const (k + 1)) <| .of_forall fun n => ⟨(good n k).1, by
    rw [le_div_iff₀ k.cast_add_one_pos]
    have := (good n k).2
    dsimp [F, g] at this ⊢; linarith [div_le_self (half_pos e).le (one_le_pow₀ (n := k) one_le_two)]⟩
  have t := (c.tendsto _).comp y
  have := h Y (neutral_iff_le.2 (bdl_and_height_le_of_tendsto y (t.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)) (.of_forall hV)))
  have : 0 ≤ g Y := ge_of_tendsto' t fun k => by simpa using (le_div_iff₀ k.cast_add_one_pos).1 ((ht_nonneg (hV k).1).trans (hV k).2)
  dsimp only [g] at this; linarith

end GaussianFoundations.Limit
end

-- Limit/Extensions.lean
section
noncomputable section
namespace GaussianFoundations
open Filter Topology Lin.Sub Limit
variable {L L' L'' : Lin} [Sited L] [Degrees L] [Sited L'] [Degrees L'] [Sited L''] [Degrees L''] {ι κ : Type} [Finite ι] [Finite κ]
  {X Y Y' : L.Sub ι}

namespace Ext
variable (φ : Ext L L') {U V : L.Div}

variable (L) in
protected def id : Ext L L := ⟨.id L, .rfl, fun _ => rfl, .id, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

def comp (ψ : Ext L' L'') (φ : Ext L L') : Ext L L'' where
  toEmb := ψ.toEmb.comp φ.toEmb
  bdl_iff := ψ.bdl_iff.trans φ.bdl_iff
  ht_eq h := (ψ.ht_eq (φ.bdl_iff.2 h)).trans (φ.ht_eq h)
  div := ψ.div ∘ₗ φ.div
  div_sup := by simp [div_sup]
  divisorDegree_div := by simp [divisorDegree_div]
  vol_eq := by simp [vol_eq]
  map_perm := by simp [map_perm]

@[simp] theorem id_apply : Ext.id L X = X := rfl
@[simp] theorem id_div : (Ext.id L).div V = V := rfl
@[simp] theorem comp_apply (ψ : Ext L' L'') : ψ.comp φ X = ψ (φ X) := rfl
@[simp] theorem comp_div (ψ : Ext L' L'') : (ψ.comp φ).div V = ψ.div (φ.div V) := rfl

@[simp] theorem neutral_iff : Neutral (φ X) ↔ Neutral X := by simp +contextual [GaussianFoundations.neutral_iff, bdl_iff, ht_eq]
@[simp] theorem on_iff {S : Set Site} : On S (φ X) ↔ On S X := by simp [On, ← map_perm]
theorem div_inf (U V : L.Div) : φ.div (U ⊓ V) = φ.div U ⊓ φ.div V := by rw [← neg_inj, ← map_neg, neg_inf, neg_inf, div_sup, map_neg, map_neg]
theorem div_mono (h : U ≤ V) : φ.div U ≤ φ.div V := by rw [← sup_eq_right, ← div_sup, sup_eq_right.2 h]
protected theorem div_nonneg (h : 0 ≤ V) : 0 ≤ φ.div V := by simpa using φ.div_mono h
theorem deg_eq (D : ι → L.Div) (h : Bdl X) : deg (fun i => φ.div (D i)) (φ X) = deg D X := by simp [deg, vol_eq, φ.ht_eq h]

theorem lenAt_eq (V : L.Div) (f : Mat ι κ) (X : L.Sub ι) : lenAt (φ.div V) f (φ X) = lenAt V f X := by
  rw [lenAt, lenAt, ← φ.vol_eq, φ.map_map]; congr 2; ext1 (_ | _) <;> simp

theorem distAt_eq (V : L.Div) (X Y : L.Sub ι) : distAt (φ.div V) (φ X) (φ Y) = distAt V X Y := by
  simp [distAt, ← φ.lenAt_eq, divisorDegree_div]

variable {φ} {ψ : Ext L' L''}

theorem Keeps.comp (k : ψ.Keeps) (h : φ.Keeps) : (ψ.comp φ).Keeps := fun _ _ _ _ _ _ _ _ p b => k p (h p b)

theorem Natural.comp (k : ψ.Natural) (h : φ.Natural) : (ψ.comp φ).Natural := fun K _ θ c =>
  let ⟨K, _, χ, θ, p, s, c, e⟩ := h K θ c
  let ⟨K, _, χ', θ, p', s', c, e'⟩ := k K θ c
  ⟨K, _, χ'.comp χ, θ, p'.comp p, fun h => s' (s h), c, by simp [e, e']⟩

theorem Keeps.conservative [Complete L] (k : φ.Keeps) (n : φ.Natural) : φ.Conservative where
  keeps := k
  natural := n
  slopes b' b l h X x l' l'' := le_of_forall_pos_le_add fun ε e => by
    obtain ⟨a, p, h⟩ := exists_bound b' b l h e
    simpa [excess_eq_zero₂.2 l', excess_eq_zero₂.2 l''] using k p h X x
  hull {ι _ R a m} p h X x := le_of_forall_pos_le_add fun ε e => by
    obtain ⟨t, q, h⟩ := exists_bound_neutral p h e
    have := @k ι _ 0 (1 / t) (a / t) ((m + ε) / t) ⊥ R (by positivity) (fun X x => by
      rw [deg_zero, excess_eq_zero₂.2 bot_le]; field_simp; linarith [h X x]) X x.1
    simp [excess_eq_zero₂.2 bot_le, x.2] at this; field_simp at this; linarith

theorem Conservative.comp (k : ψ.Conservative) (h : φ.Conservative) : (ψ.comp φ).Conservative :=
  ⟨fun b' b l s => k.slopes (φ.bdl_iff.2 b') (φ.bdl_iff.2 b) (φ.mono l) (h.slopes b' b l s), fun p s => k.hull p (h.hull p s),
    k.keeps.comp h.keeps, k.natural.comp h.natural⟩

variable (φ) in
theorem isSubbundlePair_map (h : IsSubbundlePair Y' Y) : IsSubbundlePair (φ Y') (φ Y) := ⟨φ.bdl_iff.2 h.1, φ.bdl_iff.2 h.2, φ.mono h.3⟩

theorem Conservative.harderNarasimhan_h0_div (k : φ.Conservative) (D : ι → L.Div) (h : IsSubbundlePair Y' Y) (w : ℝ) :
    (hn fun i => φ.div (D i)).h0 (φ Y') (φ Y) w = (hn D).h0 Y' Y w := by
  refine le_antisymm (HarderNarasimhanLattice.h0_le _ (φ.isSubbundlePair_map h) fun X x l l' => ?_) (HarderNarasimhanLattice.h0_le _ h fun X x l l' => ?_)
  · have := k.slopes (D := D) (w := w) (m := (hn D).h0 Y' Y w + deg D Y' + w * rk Y') h.1 h.2 h.3
      (fun X x l l' => by linarith [(hn D).le_h0 h x l l' w]) X x l l'
    rw [φ.deg_eq D h.1, φ.rk_eq]; linarith
  · simpa [φ.deg_eq D h.1, φ.deg_eq D x] using (hn fun i => φ.div (D i)).le_h0 (φ.isSubbundlePair_map h) (φ.bdl_iff.2 x) (φ.mono l) (φ.mono l') w

theorem Conservative.h0_eq (k : φ.Conservative) (h : IsSubbundlePair Y' Y) (w : ℝ) : h0 (φ Y') (φ Y) w = h0 Y' Y w := by
  simpa only [h0, HarderNarasimhanLattice.h0, Pi.zero_def, map_zero] using k.harderNarasimhan_h0_div 0 h w

theorem Conservative.slopesLe_iff (k : φ.Conservative) (h : IsSubbundlePair Y' Y) {a : ℝ} : SlopesLe 0 (φ Y') (φ Y) a ↔ SlopesLe 0 Y' Y a := by
  rw [← hn_le, ← hn_le, HarderNarasimhanLattice.le_iff _ h, HarderNarasimhanLattice.le_iff _ (φ.isSubbundlePair_map h), hn_zero_h0_eq_h0, hn_zero_h0_eq_h0, k.h0_eq h]

end Ext

theorem EquivariantLimit.exists_ext {I : Type} {𝒰 : Ultrafilter I} (Λ : EquivariantLimit 𝒰 (fun _ => L) (fun _ => 1) L') [Λ.Diagonal] :
    ∃ φ : Ext L L', φ.Keeps ∧ (∀ n V, Λ.term n (φ.div V) = V) ∧ ∀ {ι : Type} [Finite ι] (X : L.Sub ι), Λ.To (fun _ => X) (φ X) := by
  have ex (ι : Type) [Finite ι] (X : L.Sub ι) : ∃ Y, Λ.To (fun _ => X) Y := by
    obtain ⟨S, s, o⟩ := exists_on X
    refine Λ.exists_lim_of_on s (fun _ => o) fun ε e => ?_
    obtain ⟨Z, b, d⟩ := (Degrees.dense (L := L)).exists_dist_lt X e
    exact ⟨_, .of_forall fun _ => ⟨Z, b, dist_comm X Z ▸ d.le, le_rfl⟩⟩
  choose φ t using ex
  choose d e using fun V => Λ.exists_div (fun _ => V) (.of_forall fun _ => le_rfl)
  have key {ι : Type} [Finite ι] {X : L.Sub ι} {C} : Bdl (φ _ X) ∧ ht (φ _ X) ≤ C ↔ Bdl X ∧ ht X ≤ C :=
    ⟨fun h => bdl_and_height_le_of_approximation (by simpa using (Λ.ht_le_iff (t _ X)).1 h), fun h => (t _ X).ht_le (by simp [h])⟩
  let ψ : Ext L L' :=
    { toHom := .mk' (φ _) (fun X Y => (t ..).unique ((t _ X).inf (t _ Y))) (fun f X => (t ..).unique ((t _ X).map f))
        fun f X => (t ..).unique ((t _ X).comap f)
      rk_eq X := tendsto_nhds_unique (t _ X).tendsto_rk tendsto_const_nhds
      bdl_iff := ⟨fun h => (key.1 ⟨h, le_rfl⟩).1, fun h => (key.2 ⟨h, le_rfl⟩).1⟩
      ht_eq h := have k := key.2 ⟨h, le_rfl⟩; k.2.antisymm (key.1 ⟨k.1, le_rfl⟩).2
      div := ⟨⟨d, fun _ _ => Λ.div_ext (by simp [e])⟩, fun _ _ => Λ.div_ext (by simp [e])⟩
      div_sup _ _ := Λ.div_ext (by simp [e])
      divisorDegree_div V := tendsto_nhds_unique (Λ.tendsto_divisorDegree _) (by simp [e])
      vol_eq D X := tendsto_nhds_unique ((t _ X).tendsto_vol _) (by simp [e])
      map_perm g X := (t ..).unique (Λ.to_perm g (t _ X)) }
  refine ⟨ψ, fun ι _ D w a m R' R _ h Y b => ?_, fun n V => e V n, t _⟩
  obtain ⟨X, x⟩ := Λ.exists_best b
  exact le_of_tendsto_of_tendsto' ((x.tendsto_deg fun i => d (D i)).add (x.lim.tendsto_rk.const_mul w))
    ((((x.lim.tendsto_excess₂ (t _ R)).add ((t _ R').tendsto_excess₂ x.lim)).const_mul a).const_add m) fun n => by simpa [e] using h _ (x.bdl n)

end GaussianFoundations
end
end

-- Limit/Sorting.lean
section
namespace GaussianFoundations.Limit
open Filter Topology Lin.Sub
variable {L : Lin} [Tensor L] [Degrees L] [Invariant L] {ι : Type} [Finite ι] {X R' R : L.Sub ι} {B T : L.Sub Unit} {S : Set Site}
  {D : ι → L.Div} {w a m : ℝ}

theorem le_of_sorting {f : L.Sub ι → ℝ} {K : ℝ} (s : S.Countable) (k : 0 ≤ K) (sup : ∀ X Y, Bdl X → Bdl Y → f X + f Y ≤ f (X ⊔ Y) + f (X ⊓ Y))
    (inv : ∀ (g : Equiv.Perm Site) X, (∀ s ∈ S, g s = s) → Bdl X → f (perm g X) = f X) (le : ∀ X, Bdl X → f X ≤ m)
    (lip : ∀ X Y, Bdl X → Neutral Y → f X ≤ f Y + K * dist X Y) (b : On Sᶜ B) (t : On Sᶜ T) (l : B ≤ T) (x : Bdl X) (u : B.pow ι ≤ X)
    (v : X ≤ T.pow ι) : f X ≤ rk B * f ⊤ + (1 - rk T) * f ⊥ + (rk T - rk B) * m := by
  have key {δ : ℝ} (d : 0 ≤ 1 - 2 * δ) (n : ℕ) : f X ≤ rk B * f ⊤ + (1 - rk T) * f ⊥ + (rk T - rk B) * m +
      K * Nat.card ι * (δ + (1 - 2 * δ) ^ n * (rk B * (1 - rk B) + rk T * (1 - rk T) - δ)) := by
    induction n generalizing B T X with
    | zero =>
      have p := lip X ⊤ x (by simp); have q := lip X ⊥ x (by simp)
      rw [dist_of_le le_top, rk_top] at p; rw [dist_bot] at q
      replace u := rk_mono u; replace v := rk_mono v; rw [rk_pow] at u v
      have := rk_nonneg B; have := sub_nonneg.2 (rk_le_one T); have := sub_nonneg.2 (rk_mono l)
      linear_combination rk B * (p + K * u) + (1 - rk T) * (q + K * v) + (rk T - rk B) * le X x
    | succ n ih =>
      obtain ⟨A, a, p, q⟩ := Site.exists_large ((eventually_on B).and (eventually_on T))
      obtain ⟨g, e, o⟩ := exists_copy (T := Sᶜ ∩ A) s (a.mono (by simp)) (s.union a) (by grind)
      have b' := On.compl (On.image (On.inter b p) g) o; have t' := On.compl (On.image (On.inter t q) g) o
      have i := On.indep_compl (On.inr p) b'; have j := On.indep_compl (On.inr q) t'
      replace b' : On Sᶜ _ := On.mono b' (by simp); replace t' : On Sᶜ _ := On.mono t' (by simp)
      have x' := Invariant.bdl_perm g x
      have u' := (perm g).mono u; have v' := (perm g).mono v; rw [Lax.map_pow] at u' v'
      have p := ih ((On _).sup b b') ((On _).sup t t') (sup_le_sup l ((perm g).mono l)) (Bdl.sup x x')
        (by rw [Lin.Sub.pow_sup]; exact sup_le_sup u u') (by rw [Lin.Sub.pow_sup]; exact sup_le_sup v v')
      have q := ih ((On _).inf b b') ((On _).inf t t') (inf_le_inf l ((perm g).mono l)) (Bdl.inf x x')
        (by rw [Lin.Sub.pow_inf]; exact inf_le_inf u u') (by rw [Lin.Sub.pow_inf]; exact inf_le_inf v v')
      simp only [i.rk_sup, j.rk_sup, i.rk_inf, j.rk_inf, Emb.rk_eq] at p q
      have : 0 ≤ K * Nat.card ι * (1 - 2 * δ) ^ n * ((rk B * (1 - rk B) - δ) ^ 2 + (rk T * (1 - rk T) - δ) ^ 2) := by positivity
      rw [pow_succ]; generalize (1 - 2 * δ) ^ n = r at *
      linear_combination (p + q + sup _ _ x x' - inv g X e x) / 2 + this
  refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun δ => rk B * f ⊤ + (1 - rk T) * f ⊥ + (rk T - rk B) * m + K * Nat.card ι * δ)
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsGT one_half_pos] with δ ⟨_, _⟩
  have d : 0 ≤ 1 - 2 * δ := by linarith
  simpa using ge_of_tendsto' (((((tendsto_pow_atTop_nhds_zero_of_lt_one d (by linarith)).mul_const _).const_add _).const_mul _).const_add _) (key d)

theorem Bound.layer (h : Bound D w a R' R m) (p : 0 ≤ a) (r' : On S R') (r : On S R) (b : On Sᶜ B) (t : On Sᶜ T) (l : B ≤ T) (x : Bdl X)
    (u : B.pow ι ≤ X) (v : X ≤ T.pow ι) : deg D X + w * rk X ≤
      rk B * (deg D ⊤ + w * Nat.card ι) + (rk T - rk B) * m + a * (exc X (R ⊔ B.pow ι) + exc (R' ⊓ T.pow ι) X) := by
  obtain ⟨A, c, o', o⟩ := Site.exists_large ((eventually_on R').and (eventually_on R))
  obtain ⟨V, V0, hV⟩ := exists_abs_le D
  have := divisor_degree_nonneg V0
  have sub (R X Y : L.Sub ι) : rk (X ⊔ Y ⊔ R) + rk (X ⊓ Y ⊔ R) ≤ rk (X ⊔ R) + rk (Y ⊔ R) := by
    rw [← rk_sup_add_inf (X ⊔ R) (Y ⊔ R)]; exact add_le_add (rk_mono (by order)) (rk_mono (by order))
  have key := le_of_sorting (S := S ∩ A) (f := fun X => deg D X + w * rk X - a * (exc X R + exc R' X)) (m := m) (K := ddeg V + |w| + a)
    (c.mono (by simp)) (by positivity) (fun X Y x y => by
      simp only [exc, sup_comm R']
      linear_combination deg_sup_add_inf D x y + a * (sub R X Y + sub R' X Y) - (w + a) * rk_sup_add_inf X Y)
    (fun g X e x => by
      conv_lhs => rw [← On.fixed (On.inter r o) e, ← On.fixed (On.inter r' o') e]
      simp [deg_perm, x])
    (fun X x => by linarith [h X x]) (fun X Y x y => by
      have := (le_abs_self _).trans ((abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (abs_rk_sub_le X Y) (abs_nonneg w)))
      unfold deg
      linear_combination this + le_of_abs_le (abs_vol_sub_le hV X Y) + ht_nonneg x + y.2 + a * (excess_triangle₄ Y X R + excess_triangle₄ R' X Y - dist_eq_excess_add_excess X Y))
    (On.mono b (by simp)) (On.mono t (by simp)) l x u v
  simp only [excess_eq_zero₂.2 le_top, excess_eq_zero₂.2 bot_le, excess_bot₂, deg_bot, rk_bot, excess_of_ge₂ le_top, rk_top] at key
  have e := excess_triangle₄ X (R ⊔ B.pow ι) R; have e' := excess_triangle₄ R' (R' ⊓ T.pow ι) X
  rw [excess_of_ge₂ le_sup_left, rk_sup_pow (On.indep_compl r b)] at e
  rw [excess_of_ge₂ inf_le_left, rk_inf_pow (On.indep_compl r' t)] at e'
  linear_combination key + a * (e + e')

end GaussianFoundations.Limit
end

-- Limit/Conditioning.lean
section
namespace GaussianFoundations.Limit
open Filter Topology Lin.Sub
variable {L K : Lin} [World L] [Ranked K] {ι κ : Type} [Finite ι] [Finite κ] {X R' R : L.Sub ι} {Y : L.Sub κ} {B T B' T' B₂ T₂ : L.Sub Unit}
  {A : Set Site} {w a m : ℝ}

theorem exists_perm_on (u : ¬A.Countable) (x : On A X) (Y : L.Sub κ) : ∃ g, perm g X = X ∧ On A (perm g Y) := by
  obtain ⟨S, l, s, x⟩ := On.exists_countable x
  obtain ⟨T, t, y⟩ := exists_on Y
  obtain ⟨g, f, m⟩ := exists_into (F := A) s t fun h => u ((h.countable.union s).mono (by simp))
  exact ⟨g, On.fixed x f, On.mono (On.image y g) (m.trans (by grind))⟩

theorem mem_closure_on (u : ¬A.Countable) (x : On A X) : X ∈ closure {Z | Bdl Z ∧ On A Z} := Metric.mem_closure_iff.2 fun ε e => by
  obtain ⟨Z, b, d⟩ := (Degrees.dense (L := L)).exists_dist_lt X e
  obtain ⟨g, f, o⟩ := exists_perm_on u x Z
  exact ⟨_, ⟨Invariant.bdl_perm g b, o⟩, by rwa [← f, Emb.dist_eq]⟩

theorem rk_ind (l : B ≤ T) (X : L.Sub ι) : rk (X ⊓ T.pow ι) - rk (X ⊓ B.pow ι) = rk (ind B T X) - rk (B.pow ι) := by
  rw [ind, sup_comm, ← exc, excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 (pow_mono (κ := ι) l)]

theorem deg_pow_neutral (D : ι → L.Div) (n : Neutral B) : deg D (B.pow ι) = rk B * deg D ⊤ := by
  have := Fintype.ofFinite ι
  simp [deg, vol_pow, vol_top, (Neutral.pow n).2]

structure Times (A : Set Site) (B T B' T' B₂ T₂ : L.Sub Unit) : Prop where
  b : On A B
  t : On A T
  b' : On Aᶜ B'
  t' : On Aᶜ T'
  nb : Neutral B
  nt : Neutral T
  nb' : Neutral B'
  nt' : Neutral T'
  le : B ≤ T
  le' : B' ≤ T'
  bot : B₂ = T ⊓ B' ⊔ B ⊓ T'
  top : T₂ = T ⊓ T'

namespace Times
variable (h : Times A B T B' T' B₂ T₂)
include h

theorem rk_bot : rk B₂ = rk T * rk B' + rk B * (rk T' - rk B') :=
  h.bot ▸ isProduct_inf.rk_sup (On.indep_compl h.b h.t') (On.indep_compl h.b h.b') (On.indep_compl h.t h.b') h.le h.le'

theorem size : rk T₂ - rk B₂ = (rk T - rk B) * (rk T' - rk B') := by rw [h.rk_bot, h.top, (On.indep_compl h.t h.t').rk_inf]; ring

theorem ind_eq (x : On A X) : ind B₂ T₂ X = ind B T X ⊓ T'.pow ι ⊔ T.pow ι ⊓ B'.pow ι := by
  obtain ⟨b, t, -, t', -, -, -, -, -, -, rfl, rfl⟩ := h
  rw [ind, ind, sup_inf_pow (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left]))))))))]; simp only [Lin.Sub.pow_sup, Lin.Sub.pow_inf]; ac_rfl

theorem rk_ind (x : On A X) : rk (ind B₂ T₂ X) - rk (B₂.pow ι) = (rk T' - rk B') * (rk (ind B T X) - rk (B.pow ι)) := by
  have i := mem_ind h.b h.t x
  rw [h.ind_eq x, sup_comm, isProduct_inf_pow.rk_sup (On.indep_compl i h.t') (On.indep_compl i h.b') (On.indep_compl ((On A).pow h.t) h.b')
    (ind_le h.le) h.le']
  simp only [rk_pow, h.rk_bot]; ring

theorem deg_ind (D : ι → L.Div) (x : On A X) (b : Bdl X) :
    deg D (ind B₂ T₂ X) - deg D (B₂.pow ι) = (rk T' - rk B') * (deg D (ind B T X) - deg D (B.pow ι)) := by
  have key {X : L.Sub ι} (x : On A X) (b : Bdl X) := (twisted_slopes_add_pow_of_indep D ⟨mem_ind h.nb.1 h.nt.1 b, Bdl.pow h.nt.1, ind_le h.le⟩ ⟨h.nb'.1, h.nt'.1, h.le'⟩
    (On.indep_compl ((On A).prod (mem_ind h.b h.t x) ((On A).pow h.t)) ((On _).prod h.b' h.t'))).degree_eq
  have p := key x b; have q := key (On A).bot Bdl.bot
  rw [← h.ind_eq x] at p; rw [← h.ind_eq (On A).bot] at q
  simp only [deg_zero, h.nb'.2, h.nt'.2] at p q
  simp only [ind, bot_inf_eq, sup_bot_eq] at q; linarith

theorem ht_ind (x : On A X) (b : Bdl X) : ht (ind B₂ T₂ X) = (rk T' - rk B') * ht (ind B T X) := by
  have n : Neutral B₂ := h.bot ▸ Neutral.sup (Neutral.inf h.nt h.nb') (Neutral.inf h.nb h.nt')
  simpa [(Neutral.pow n).2, (Neutral.pow h.nb).2] using h.deg_ind 0 x b

theorem vol_ind (u : ¬A.Countable) (D : ι → L.Div) (x : On A X) :
    vol D (ind B₂ T₂ X) - vol D (B₂.pow ι) = (rk T' - rk B') * (vol D (ind B T X) - vol D (B.pow ι)) := by
  have := continuous_vol D
  refine Set.EqOn.closure (f := fun X => vol D (ind B₂ T₂ X) - _) (g := fun X => _ * (vol D (ind B T X) - _)) (fun X x => ?_)
    (by (have mathRule0 := @GaussianFoundations.Limit.continuous_ind; fun_prop)) (by (have mathRule0 := @GaussianFoundations.Limit.continuous_ind; fun_prop)) (mem_closure_on u x)
  have := h.deg_ind D x.2 x.1
  have p := h.ht_ind (X := (⊥ : L.Sub ι)) (On A).bot Bdl.bot
  simp only [ind, bot_inf_eq, sup_bot_eq] at p
  simp only [deg] at this ⊢; linarith [h.ht_ind x.2 x.1]

theorem induces {P : Class L} {π : ∀ {ι : Type} [Finite ι], L.Sub ι → K.Sub ι} (i : Induces P B₂ T₂ π) (l : On A ≤ P) : Induces (On A) B T π := by
  have p := mul_ne_zero_iff.1 (h.size ▸ i.pos.ne')
  refine ⟨h.b, h.t, h.le.lt_of_ne fun e => p.1 (by simp [e]), fun x y => i.le_comap (l x) (l y), fun {ι _ X} x => mul_left_cancel₀ p.2 ?_, fun f X x t => ?_⟩
  · rw [Limit.rk_ind h.le, ← h.rk_ind x, ← Limit.rk_ind i.lt.le, ← i.rk_eq (l x), h.size]; ring
  rw [← i.inf_top (l x), ← i.map f (P.inf (l x) (P.pow i.top)) inf_le_right, ← i.inf_top (P.map (l x)), h.top]
  simp only [Lin.Sub.pow_inf, ← inf_assoc, inf_eq_left.2 t, inf_eq_left.2 (map_le_iff.2 (t.trans (pow_le_comap _ f))), map_inf_pow (On.indep_compl x h.t')]

theorem bound {D} (k : Bound D w a R' R (m + deg D (B.pow ι) + w * rk (B.pow ι))) (p : 0 ≤ a) (r' : On A R') (r : On A R)
    (l' : R' ≤ T.pow ι) (l : B.pow ι ≤ R) (x : Bdl X) (u : B₂.pow ι ≤ X) (v : X ≤ T₂.pow ι) :
    deg D X - deg D (B₂.pow ι) + w * (rk X - rk (B₂.pow ι)) ≤ (rk T' - rk B') * m + a * (exc X (ind B₂ T₂ R) + exc (ind B₂ T₂ R') X) := by
  have r₂ := h.rk_bot
  obtain ⟨b, t, b', t', nb, nt, nb', nt', le, le', e, rfl⟩ := h
  have e' : B₂.pow ι = T.pow ι ⊓ B'.pow ι ⊔ B.pow ι ⊓ T'.pow ι := by simp only [e, Lin.Sub.pow_sup, Lin.Sub.pow_inf]
  have le₂ := pow_mono (κ := ι) le'
  simp only [ind, Lin.Sub.pow_inf] at v ⊢
  rw [deg_pow_neutral D nb, rk_pow] at k
  have key := k.layer p r' r b' t' le' (Bdl.sup x (Bdl.pow nb'.1)) le_sup_right (by order)
  have d := deg_sup_add_inf D x (Bdl.pow nb'.1); have s := rk_sup_add_inf X (B'.pow ι)
  rw [show X ⊓ B'.pow ι = (T ⊓ B').pow ι by rw [Lin.Sub.pow_inf]; order] at d s
  rw [deg_pow_neutral D nb', deg_pow_neutral D (Neutral.inf nt nb')] at d
  rw [deg_pow_neutral D (B := B₂) (by rw [e]; (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))]
  simp only [rk_pow, (On.indep_compl t b').rk_inf, r₂] at d s ⊢
  have e₁ : exc (X ⊔ B'.pow ι) (R ⊔ B'.pow ι) ≤ exc X (B₂.pow ι ⊔ R ⊓ (T.pow ι ⊓ T'.pow ι)) :=
    (excess_sup_le₂ ..).trans (by rw [excess_eq_zero₂.2 le_sup_right, add_zero]; exact excess_mono₃ le_rfl (by order))
  have e₂ : exc (R' ⊓ T'.pow ι) (X ⊔ B'.pow ι) ≤ exc (B₂.pow ι ⊔ R' ⊓ (T.pow ι ⊓ T'.pow ι)) X := excess_mono₃ (by order) le_sup_left
  linear_combination key + d - w * s + a * (e₁ + e₂)

omit h in
theorem pow_tens (B T : L.Sub Unit) : (B.pow ι).tens (T.pow κ) = (B ⊓ T).pow (ι × κ) := by simp [tens, Lin.Sub.pow_inf]

theorem bot_pow : B₂.pow (ι × κ) = (B.pow ι).tens (T'.pow κ) ⊔ (T.pow ι).tens (B'.pow κ) := by
  rw [pow_tens, pow_tens, h.bot, Lin.Sub.pow_sup, sup_comm]

variable (u : B.pow ι ≤ X) (v : X ≤ T.pow ι) (u' : B'.pow κ ≤ Y) (v' : Y ≤ T'.pow κ)
include u v u' v'

theorem bot_inf_tens : B₂.pow (ι × κ) ⊓ X.tens Y = (B.pow ι).tens Y ⊔ X.tens (B'.pow κ) := by
  rw [show X.tens Y = X.tens (T'.pow κ) ⊓ (T.pow ι).tens Y by simp [← tens_inf, v, v'], h.bot_pow, ← inf_assoc,
    sup_inf_assoc_of_le _ (tens_mono u le_rfl), sup_comm, sup_inf_assoc_of_le _ (inf_le_left.trans (tens_mono le_rfl u')), sup_comm]
  simp [← tens_inf, v, v', u.trans v, u'.trans v']

theorem bot_sup_tens : B₂.pow (ι × κ) ⊔ X.tens Y = (B₂.pow _ ⊔ X.tens (T'.pow κ)) ⊓ (B₂.pow _ ⊔ (T.pow ι).tens Y) := by
  rw [sup_inf_assoc_of_le _ le_sup_left, h.bot_pow, sup_assoc _ _ ((T.pow ι).tens Y), sup_eq_right.2 (tens_mono (le_refl (T.pow ι)) u'), inf_comm,
    sup_inf_assoc_of_le _ (tens_mono u le_rfl), ← tens_inf, inf_eq_right.2 v, inf_eq_left.2 v']
  order

theorem deg_bot_sup (D : ι → L.Div) (E : κ → L.Div) (x : On A X) (y : On Aᶜ Y) (a : Bdl X) (b : Bdl Y) {Z : L.Sub (ι × κ)} (z : Bdl Z)
    (l : B₂.pow (ι × κ) ⊓ X.tens Y ≤ Z) (l' : Z ≤ X.tens Y) : letI d := deg fun p : ι × κ => D p.1 + E p.2
    d (B₂.pow _ ⊔ Z) - d (B₂.pow _) = d Z - d (B₂.pow _ ⊓ X.tens Y) := by
  have e := h.bot_pow (ι := ι) (κ := κ); have i := h.bot_inf_tens u v u' v'; have j := h.bot_inf_tens u v (u'.trans v') le_rfl
  obtain ⟨_, _, _, _, ⟨_, -⟩, ⟨_, -⟩, ⟨_, -⟩, ⟨t', -⟩, -, -, -, -⟩ := h
  have n : Bdl (B₂.pow (ι × κ)) := by rw [e]; (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))
  have s {X' X : L.Sub ι} {Y' Y : L.Sub κ} (l : X' ≤ X) (k : Y' ≤ Y) (x' : On A X') x y' y a' a b' b := (World.slopes_tens D E x' x y' y a' a b' b l k).1
  have m {X Y : L.Sub (ι × κ)} := deg_sup_add_inf (X := X) (Y := Y) fun p => D p.1 + E p.2
  have p := m n z; have q := m (Bdl.sup n z) (Bdl.tens a b); have r := m (Bdl.sup n (Bdl.tens a b)) (Bdl.tens a (Bdl.pow t'))
  have := tens_mono u (le_refl (T'.pow κ)); have := tens_mono (le_refl X) u'; have k := tens_mono (le_refl X) v'
  rw [show B₂.pow _ ⊓ Z = B₂.pow _ ⊓ X.tens Y by order] at p
  rw [sup_assoc, sup_eq_right.2 l', show (B₂.pow _ ⊔ Z) ⊓ X.tens Y = Z by rw [sup_comm, sup_inf_assoc_of_le _ l', sup_eq_left.2 l]] at q
  rw [show B₂.pow _ ⊔ X.tens Y ⊔ X.tens (T'.pow κ) = X.tens (T'.pow κ) ⊔ (T.pow ι).tens (B'.pow κ) by order,
    show (B₂.pow _ ⊔ X.tens Y) ⊓ X.tens (T'.pow κ) = (B.pow ι).tens (T'.pow κ) ⊔ X.tens Y by rw [sup_comm, sup_inf_assoc_of_le _ k, j]; order,
    s v (u'.trans v'), s u v'] at r
  have e := congrArg (deg fun p : ι × κ => D p.1 + E p.2) e; have i := congrArg (deg fun p : ι × κ => D p.1 + E p.2) i
  rw [s (u.trans v) (u'.trans v')] at e; rw [s u u'] at i
  linarith
  all_goals (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))

end Times
end GaussianFoundations.Limit
end

-- Limit/Blocks.lean
section
noncomputable section
namespace GaussianFoundations.Limit
open Lin.Sub Equiv
variable {L : Lin} [World L] {ι : Type} [Finite ι] {X : L.Sub ι} {A : Set Site} {g : Perm Site} {u v : Site ↪ Site} {F G : Finset Site}

private theorem exists_along (L : Lin) [World L] (u : Site ↪ Site) : ∃ φ : Emb L L, ∀ {ι : Type} [Finite ι] {X : L.Sub ι} {A} {g : Perm Site},
    On A X → (∀ s ∈ A, g s = u s) → φ X = perm g X := by
  have ex {ι : Type} [Finite ι] (X Y : L.Sub ι) : ∃ (A : Set Site) (g : Perm Site), On A X ∧ On A Y ∧ ∀ s ∈ A, g s = u s := by
    obtain ⟨A, a, x, y⟩ := Site.exists_large ((eventually_on X).and (eventually_on Y))
    exact ⟨A, (Site.exists_extend a u.injective.injOn).imp fun _ e => ⟨x, y, e⟩⟩
  have key (ι : Type) [Finite ι] (X : L.Sub ι) : ∃ Y, ∀ {A} {g : Perm Site}, On A X → (∀ s ∈ A, g s = u s) → Y = perm g X := by
    obtain ⟨_, g, x, -, e⟩ := ex X X
    exact ⟨perm g X, fun y f => On.congr (On.inter x y) (by grind)⟩
  choose φ e using key
  refine ⟨⟨.mk' (φ _) (fun X Y => ?_) (fun f X => ?_) fun f X => ?_, fun X => ?_⟩, e _ _⟩
  · obtain ⟨A, g, x, y, k⟩ := ex X Y; rw [e _ _ x k, e _ _ y k, e _ _ ((On A).inf x y) k, Hom.map_inf]
  all_goals obtain ⟨A, g, x, -, k⟩ := ex X X
  · rw [e _ _ x k, e _ _ ((On A).map x) k, Hom.map_map]
  · rw [e _ _ x k, e _ _ ((On A).comap x) k, Hom.map_comap]
  · exact (congrArg rk (e _ _ x k)).trans (Emb.rk_eq ..)

def along (u : Site ↪ Site) : Emb L L := (exists_along L u).choose

theorem along_eq (x : On A X) (e : ∀ s ∈ A, g s = u s) : along u X = perm g X := (exists_along L u).choose_spec x e
theorem perm_eq_along (g : Perm Site) (X : L.Sub ι) : perm g X = along g.toEmbedding X := (along_eq (on_univ X) fun _ _ => rfl).symm

theorem along_self (x : On A X) (e : ∀ s ∈ A, s = u s) : along u X = X := (along_eq (g := 1) x e).trans (perm_one X)

theorem exists_perm_eq (u : Site ↪ Site) (X : L.Sub ι) : ∃ g, along u X = perm g X :=
  let ⟨_, a, x⟩ := exists_on X; (Site.exists_extend a u.injective.injOn).imp fun _ => along_eq x

theorem on_along {S} (x : On S X) (m : ∀ s ∈ S, u s ∈ A) : On A (along u X) := by
  obtain ⟨T, l, t, x⟩ := On.exists_countable x
  obtain ⟨g, e⟩ := Site.exists_extend t u.injective.injOn
  exact along_eq x e ▸ On.mono (On.image x g) (by grind)

theorem along_along {w : Site ↪ Site} (x : On A X) (e : ∀ s ∈ A, u (v s) = w s) : along u (along v X) = along w X := by
  obtain ⟨T, l, t, x⟩ := On.exists_countable x
  obtain ⟨g, p⟩ := Site.exists_extend t v.injective.injOn
  obtain ⟨h, q⟩ := Site.exists_extend (t.image g) u.injective.injOn
  rw [along_eq x p, along_eq (On.image x g) q, ← perm_mul, along_eq x (g := h * g) fun s m => by rw [Perm.mul_apply, q _ ⟨s, m, rfl⟩, p s m, e s (l m)]]

@[simp] theorem bundle_along : Bdl (along u X) ↔ Bdl X := by obtain ⟨g, e⟩ := exists_perm_eq u X; simp [e]
@[simp] theorem neutral_along : Neutral (along u X) ↔ Neutral X := by obtain ⟨g, e⟩ := exists_perm_eq u X; simp [e]
theorem ht_along (b : Bdl X) : ht (along u X) = ht X := by obtain ⟨g, e⟩ := exists_perm_eq u X; rw [e, ht_perm g b]
@[simp] theorem vol_along (D) : vol D (along u X) = vol D X := by obtain ⟨g, e⟩ := exists_perm_eq u X; rw [e, vol_perm]

def cell : Site × Option Site ≃ Site := (Cardinal.eq.1 (by simp)).some

def owner (x : Site) : Site := (cell.symm x).1
def plain : Site ↪ Site := ⟨fun s => cell (s, none), fun _ _ => by simp⟩
def block (s : Site) : Site ↪ Site := ⟨fun t => cell (s, some t), fun _ _ => by simp⟩

def dom (F : Finset Site) : Set Site := {x | (cell.symm x).2 = none ∨ owner x ∈ F}

@[simp] theorem block_index_cell (p) : owner (cell p) = p.1 := by simp [owner]
@[simp] theorem cell_mem_dom {p} : cell p ∈ dom F ↔ p.2 = none ∨ p.1 ∈ F := by simp [dom]
theorem on_dom (x : On (dom F) X) (l : F ⊆ G) : On (dom G) X := On.mono x fun _ => .imp_right (@l _)
theorem uncountable_dom (F) : ¬(dom F).Countable := fun h => Set.not_countable_univ ((h.preimage plain.injective).mono fun s _ => by change cell (s, none) ∈ dom F; simp)

variable (L) in
structure Constant extends Subquot L Unit where
  neutral_bot : Neutral bot
  neutral_top : Neutral top

namespace Constant
variable (E : Constant L)

def hi (F : Finset Site) : L.Sub Unit := F.inf fun s => along (block s) E.top
def lo (F : Finset Site) : L.Sub Unit := F.sup fun s => along (block s) E.bot ⊓ E.hi F
def mass (F : Finset Site) : ℝ := rk (E.hi F) - rk (E.lo F)

theorem on_hi (m : ∀ s ∈ F, ∀ t, cell (s, some t) ∈ A) : On A (E.hi F) := (On A).finsetInf fun s h => on_along (on_univ _) fun t _ => m s h t
theorem on_lo (m : ∀ s ∈ F, ∀ t, cell (s, some t) ∈ A) : On A (E.lo F) :=
  (On A).finsetSup fun s h => (On A).inf (on_along (on_univ _) fun t _ => m s h t) (E.on_hi m)
theorem neutral_hi (F) : Neutral (E.hi F) := Neutral.finsetInf fun _ _ => neutral_along.2 E.neutral_top
theorem neutral_lo (F) : Neutral (E.lo F) := Neutral.finsetSup fun _ _ => Neutral.inf (neutral_along.2 E.neutral_bot) (E.neutral_hi F)
theorem lo_le (F) : E.lo F ≤ E.hi F := Finset.sup_le fun _ _ => inf_le_right
@[simp] theorem hi_empty : E.hi ∅ = ⊤ := rfl
@[simp] theorem lo_empty : E.lo ∅ = ⊥ := rfl
@[simp] theorem mass_empty : E.mass ∅ = 1 := by simp [mass]
@[simp] theorem hi_singleton (s) : E.hi {s} = along (block s) E.top := by simp [hi]
@[simp] theorem lo_singleton (s) : E.lo {s} = along (block s) E.bot := by simp [lo, E.lt.le]

theorem times (f : ∀ s ∈ F, ∀ t, cell (s, some t) ∈ A) (g : ∀ s ∈ G, ∀ t, cell (s, some t) ∈ Aᶜ) :
    Times A (E.lo F) (E.hi F) (E.lo G) (E.hi G) (E.lo (F ∪ G)) (E.hi (F ∪ G)) := by
  have key {F G A} (f : ∀ s ∈ F, ∀ t, cell (s, some t) ∈ A) (g : ∀ s ∈ G, ∀ t, cell (s, some t) ∈ (Aᶜ : Set Site)) :
      E.lo F ⊓ E.hi G = F.sup fun s => along (block s) E.bot ⊓ E.hi (F ∪ G) := by
    rw [lo, isProduct_inf.finsetSup fun s h => On.indep_compl ((On A).inf (on_along (on_univ _) fun t _ => f s h t) (E.on_hi f)) (E.on_hi g)]
    simp only [hi, Finset.inf_union, inf_assoc]
  refine ⟨E.on_lo f, E.on_hi f, E.on_lo g, E.on_hi g, E.neutral_lo _, E.neutral_hi _, E.neutral_lo _, E.neutral_hi _, E.lo_le _, E.lo_le _, ?_, Finset.inf_union⟩
  rw [key f g, inf_comm, key g (by simpa using f), Finset.union_comm G, sup_comm]; exact Finset.sup_union

theorem times_sdiff (l : F ⊆ G) : Times (dom F) (E.lo F) (E.hi F) (E.lo (G \ F)) (E.hi (G \ F)) (E.lo G) (E.hi G) := by
  simpa only [Finset.union_sdiff_of_subset l] using E.times (F := F) (G := G \ F) (A := dom F) (by simp) (by simp)

theorem mass_sdiff (l : F ⊆ G) : E.mass G = E.mass F * E.mass (G \ F) := (E.times_sdiff l).size

theorem mass_insert {s} (h : s ∉ F) : E.mass (insert s F) = E.mass F * E.size := by
  simpa [mass, Subquot.size] using (E.times (F := F) (G := {s}) (A := dom F) (by simp) (by simpa)).size

theorem mass_pos (F) : 0 < E.mass F := by
  induction F using Finset.induction with
  | empty => simp
  | insert s F h ih => exact E.mass_insert h ▸ mul_pos ih E.size_pos

def stage (F : Finset Site) : Subquot L Unit := ⟨E.lo F, E.hi F, (E.lo_le F).lt_of_ne fun e => (E.mass_pos F).ne' (by simp [mass, e])⟩

variable {σ : Site → Site} (h : ∀ s t, u (cell (s, some t)) = cell (σ s, some t))
include h

private theorem along_block (s) (X : L.Sub ι) : along u (along (block s) X) = along (block (σ s)) X := along_along (on_univ X) fun t _ => h s t
theorem along_hi (F) : along u (E.hi F) = E.hi (F.image σ) := by simp [hi, along_block h, Function.comp_def]
theorem along_lo (F) : along u (E.lo F) = E.lo (F.image σ) := by simp [lo, along_block h, E.along_hi h, Function.comp_def]
theorem mass_image (F : Finset Site) : E.mass (F.image σ) = E.mass F := by simp [mass, ← E.along_hi h, ← E.along_lo h]

end Constant
end GaussianFoundations.Limit
end
end

-- LargeExtensions/TransferFromExtension.lean
section
noncomputable section
namespace GaussianFoundations
open Filter Topology Lin.Sub
variable {L L' : Lin} [World L] [World L'] {ι κ : Type} [Finite ι] [Finite κ]

instance : CoeFun (Copy L' L) fun _ => ∀ {ι : Type} [Finite ι], L'.Sub ι → L.Sub ι := ⟨fun c => @PHom.toFun _ _ _ c.emb.toPHom⟩

theorem Copy.neutral (c : Copy L' L) {Y : L'.Sub ι} (d : c.dom Y) (h : Neutral Y) : Neutral (c Y) :=
  neutral_iff_le.2 (h.2 ▸ c.ht_le d h.1)

theorem Ext.Keeps.slopes {L L' : Lin} [Sited L] [Degrees L] [Sited L'] [Degrees L'] {φ : Ext L L'} (k : φ.Keeps) : φ.KeepsSlopes :=
    fun _ _ _ _ _ _ _ b' b l h X x l' l'' => le_of_forall_pos_le_add fun ε e => by
  obtain ⟨a, p, h⟩ := Limit.exists_bound b' b l h e
  simpa [excess_eq_zero₂.2 l', excess_eq_zero₂.2 l''] using k p h X x

instance [Integers.Large L] : HasCopies L := by
  refine ⟨Integers.Large.swaps, fun {L'} _ φ k s σ _ X V Y => ?_⟩
  obtain ⟨P, _, i, j, -, -, -, h⟩ := Integers.Large.copy φ k.slopes s X V Y
  choose y x U u v using h
  choose F e using fun (ι : Type) [Finite ι] => (i.isometry (ι := ι)).injective.hasLeftInverse
  simp only [Function.LeftInverse] at e
  refine ⟨⟨.image i.toHom ⊤, Class.closed_top.image i.toEmb, fun g _ ⟨Z, _, e⟩ => ⟨_, trivial, e ▸ i.map_perm g Z⟩,
    ⟨⟨fun Y => j (F _ Y), ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩, fun n => ?_, ?_⟩
  · rintro ι _ _ _ ⟨X, -, rfl⟩ ⟨Y, -, rfl⟩; simp only [← Hom.map_inf, e]
  · rintro ι κ _ _ f _ ⟨X, -, rfl⟩; simp only [← Hom.map_map, e]
  · rintro ι κ _ _ f _ ⟨X, -, rfl⟩; simp only [← Hom.map_comap, e]
  · rintro ι _ _ ⟨X, -, rfl⟩; simp [e]
  · rintro ι _ g _ ⟨X, -, rfl⟩; simp only [← Ext.map_perm, e]
  · rintro ι _ _ ⟨X, -, rfl⟩; simp +contextual [e, Ext.bdl_iff, Ext.ht_eq]
  · obtain ⟨Z, a, b⟩ := x n
    exact ⟨by simpa using y n, ⟨Z, trivial, a⟩, by simp only [← a, e, b]⟩
  · rintro ι _ n _ ⟨X, -, rfl⟩; simp only [← u, i.vol_eq]; simp only [← v, e, j.vol_eq]

namespace Ext
variable (φ : Ext L L')

private structure TransferCondition (L L' : Lin) [World L] where
  ι : Type
  [finite : Finite ι]
  X : L.Sub ι
  D : ι → L.Div
  Y : L'.Sub ι

local instance fgx822_1 : FoundationFieldType (@TransferCondition.finite) := @TransferCondition.finite

private def meets (r : TransferCondition L L') : Set (Copy L' L) :=
  {c | c.dom r.Y ∧ c (φ r.X) = r.X ∧ ∀ Z, c.dom Z → vol r.D (c Z) = vol (fun i => φ.div (r.D i)) Z}

def copies : Filter (Copy L' L) := countableGenerate (Set.range φ.meets)

instance : CountableInterFilter φ.copies := inferInstanceAs (CountableInterFilter (countableGenerate _))

private theorem meets_mem (r : TransferCondition L L') : ∀ᶠ c in φ.copies, c ∈ φ.meets r := CountableGenerateSets.basic ⟨r, rfl⟩

theorem neBot_copies [HasCopies L] (k : φ.Keeps) (s : (Neutral : Class L').HasSwaps) : φ.copies.NeBot := by
  refine forall_mem_nonempty_iff_neBot.1 fun t ht => ?_
  obtain ⟨S, sub, c, le⟩ := mem_countableGenerate_iff.1 ht
  obtain ⟨f, hf⟩ := (c.insert (φ.meets ⟨Unit, ⊥, 0, ⊥⟩)).exists_eq_range (Set.insert_nonempty ..)
  have ex n : ∃ r, φ.meets r = f n := Set.insert_subset (Set.mem_range_self _) sub (hf ▸ Set.mem_range_self n)
  choose r hr using ex
  obtain ⟨V, hV⟩ := Set.countable_iff_exists_subset_range.1 (Set.countable_range fun p : Σ n, (r n).ι => (r p.1).D p.2)
  choose e he using fun n i => hV ⟨⟨n, i⟩, rfl⟩
  obtain ⟨c, h, v⟩ := HasCopies.copy φ k s (fun n => (r n).X) V fun n => (r n).Y
  refine ⟨c, le fun u hu => ?_⟩
  obtain ⟨n, rfl⟩ : u ∈ Set.range f := hf ▸ Set.mem_insert_of_mem _ hu
  exact hr n ▸ ⟨(h n).1, (h n).2.2, fun Z hZ => by simpa only [he] using v (e n) hZ⟩

theorem eventually_dom (Y : L'.Sub ι) : ∀ᶠ c in φ.copies, c.dom Y := (φ.meets_mem ⟨ι, ⊥, 0, Y⟩).mono fun _ h => h.1
theorem eventually_fix (X : L.Sub ι) : ∀ᶠ c : Copy L' L in φ.copies, c (φ X) = X := (φ.meets_mem ⟨ι, X, 0, ⊥⟩).mono fun _ h => h.2.1

theorem eventually_vol (D : ι → L.Div) : ∀ᶠ c : Copy L' L in φ.copies, ∀ Z, c.dom Z → vol D (c Z) = vol (fun i => φ.div (D i)) Z :=
  (φ.meets_mem ⟨ι, ⊥, D, ⊥⟩).mono fun _ h => h.2.2

variable {T : Type*} [TopologicalSpace T] [TopologicalSpace.SeparableSpace T]

theorem eventually_forall_dom {Y : T → L'.Sub ι} (h : Continuous Y) : ∀ᶠ c in φ.copies, ∀ t, c.dom (Y t) := by
  obtain ⟨s, c, d⟩ := TopologicalSpace.exists_countable_dense T
  filter_upwards [(eventually_countable_ball c).2 fun t _ => φ.eventually_dom (Y t)] with c hc
  exact d.induction hc ((c.closed ι).preimage h)

theorem eventually_forall_fix {X : T → L.Sub ι} (h : Continuous X) : ∀ᶠ c : Copy L' L in φ.copies, ∀ t, c (φ (X t)) = X t := by
  obtain ⟨s, c, d⟩ := TopologicalSpace.exists_countable_dense T
  have k := φ.continuous.comp h
  filter_upwards [(eventually_countable_ball c).2 fun t _ => φ.eventually_fix (X t), φ.eventually_forall_dom k] with c hc dom
  exact d.induction hc (isClosed_eq (c.emb.continuous dom k) h)

def above (F : Class L) : Class L' where
  Mem Y := ∀ᶠ c : Copy L' L in φ.copies, F (c Y)
  top := by simp
  inf {_ _ X Y} h h' := by
    filter_upwards [h, h', φ.eventually_dom X, φ.eventually_dom Y] with c h h' d d' using c.emb.map_inf d d' ▸ F.inf h h'
  map {_ _ _ _ f X} h := by filter_upwards [h, φ.eventually_dom X] with c h d using c.emb.map_map f d ▸ F.map h
  comap {_ _ _ _ f X} h := by filter_upwards [h, φ.eventually_dom X] with c h d using c.emb.map_comap f d ▸ F.comap h

variable {F : Class L}

theorem above_iff {Y : L'.Sub ι} : φ.above F Y ↔ ∀ᶠ c : Copy L' L in φ.copies, F (c Y) := .rfl

theorem closed_above (h : F.Closed) : (φ.above F).Closed := fun ι _ => IsSeqClosed.isClosed fun X Y m l => by
  filter_upwards [eventually_countable_forall.2 m, eventually_countable_forall.2 fun n => φ.eventually_dom (X n), φ.eventually_dom Y] with c m d d'
  exact h.of_tendsto ((c.emb.tendsto_iff (.of_forall d) d').2 l) (.of_forall m)

theorem above_self {X : L.Sub ι} (h : F X) : φ.above F (φ X) := (φ.eventually_fix X).mono fun _ e => e.symm ▸ h

theorem neutral_le_above (h : Neutral ≤ F) : Neutral ≤ φ.above F := fun _ _ Y n => (φ.eventually_dom Y).mono fun c d => h (c.neutral d n)

theorem exists_near [HasCopies L] (k : φ.Keeps) (s : (Neutral : Class L').HasSwaps) {Y : L'.Sub ι} (h : φ.above F Y) (X : L.Sub ι) :
    ∃ U, F U ∧ rk U = rk Y ∧ exc X U = exc (φ X) Y ∧ dist X U = dist (φ X) Y := by
  have := φ.neBot_copies k s
  obtain ⟨c, m, e, d, d'⟩ := (Filter.Eventually.and h ((φ.eventually_fix X).and ((φ.eventually_dom (φ X)).and (φ.eventually_dom Y)))).exists
  exact ⟨_, m, c.emb.rk_eq d', by rw [← c.emb.exc_apply_apply d d', e], by rw [← c.emb.dist_eq d d', e]⟩

theorem mem_of_above [HasCopies L] (k : φ.Keeps) (s : (Neutral : Class L').HasSwaps) {X : L.Sub ι} (h : φ.above F (φ X)) : F X := by
  obtain ⟨U, m, -, -, e⟩ := φ.exists_near k s h X
  rwa [show X = U by simpa using e]

theorem exists_ht_le [HasCopies L] (k : φ.Keeps) (s : (Neutral : Class L').HasSwaps) {Y : L'.Sub ι} (h : Bdl Y) (X : L.Sub ι) :
    ∃ U, Bdl U ∧ ht U ≤ ht Y ∧ dist X U = dist (φ X) Y := by
  have := φ.neBot_copies k s
  obtain ⟨c, e, d, d'⟩ := ((φ.eventually_fix X).and ((φ.eventually_dom (φ X)).and (φ.eventually_dom Y))).exists
  exact ⟨_, (c.ht_le d' h).1, (c.ht_le d' h).2, by rw [← c.emb.dist_eq d d', e]⟩

end Ext
end GaussianFoundations
end
end

-- Limit/DirectLimit.lean
section
noncomputable section
namespace GaussianFoundations.Limit.Constant
open Filter Topology Lin.Sub
variable {L K : Lin} [World L] [Ranked K] {ι κ : Type} [Finite ι] [Finite κ] {X X' : L.Sub ι} {F G : Finset Site} (E : Constant L)

theorem exists_direct : ∃ (K : Lin) (_ : Ranked K) (π : ∀ {ι : Type} [Finite ι], L.Sub ι → K.Sub ι),
    (∀ F, Induces (On (dom F)) (E.lo F) (E.hi F) π) ∧ ∀ {ι : Type} [Finite ι] (Y : K.Sub ι), ∃ F X, On (dom F) X ∧ π X = Y := by
  have i {F G} (l : F ⊆ G) := (E.times_sdiff l).induces (induces_lax (E.stage G) (on_univ _) (on_univ _)) fun _ _ _ _ => on_univ _
  let P : Families fun F => (E.stage F).lin :=
    { Mem {ι} _ Y := ∀ᶠ F in atTop, ∃ X, On (dom F) X ∧ (E.lo F).pow ι ≤ X ∧ X ≤ (E.hi F).pow ι ∧ ∀ G, F ⊆ G → (E.stage G).lax X = Y G
      top := .of_forall fun F => ⟨_, (On _).pow (i le_rfl).top, (i le_rfl).pow_le, le_rfl, fun G l => (i l).eq_top ((On _).pow (i l).top) le_rfl⟩
      inf h k := by
        filter_upwards [h, k] with F ⟨X, x, b, t, e⟩ ⟨Y, y, b', _, e'⟩
        exact ⟨_, (On _).inf x y, le_inf b b', inf_le_left.trans t, fun G l => by rw [(i l).inf x y b, e G l, e' G l]⟩
      map {_ _ _ _ f _} h := h.mono fun F ⟨X, x, _, t, e⟩ => ⟨_, (i le_rfl).mem ((On _).map (f := f) x), le_ind, ind_le (E.lo_le F),
        fun G l => by rw [(i l).induced ((On _).map x), (i l).map f x t, e G l]⟩
      comap {_ _ _ _ f _} h := h.mono fun F ⟨X, x, b, _, e⟩ => ⟨_, (i le_rfl).mem ((On _).comap (f := f) x), le_ind, ind_le (E.lo_le F),
        fun G l => by rw [(i l).induced ((On _).comap x), (i l).comap f x b, e G l]⟩ }
  have p {ι : Type} [Finite ι] {F} {X : L.Sub ι} (x : On (dom F) X) : P fun G => (E.stage G).lax X := (eventually_ge_atTop F).mono fun G l =>
    ⟨_, (i le_rfl).mem (on_dom x l), le_ind, ind_le (E.lo_le G), fun _ k => (i k).induced (on_dom x l)⟩
  obtain ⟨𝒰, u⟩ := exists_ultrafilter_le (atTop : Filter (Finset Site))
  have ev F : ∀ᶠ G in (𝒰 : Filter (Finset Site)), F ⊆ G := u (eventually_ge_atTop F)
  obtain ⟨K, _, ⟨Λ⟩⟩ := UltraOn.existsModel 𝒰 P
  refine ⟨K, _, fun X => Λ.lim fun G => (E.stage G).lax X, fun F => ⟨(i le_rfl).bot, (i le_rfl).top, (i le_rfl).lt, fun x y l => ?_,
    fun x => tendsto_nhds_unique (((Λ.tendsto_rk (p x)).const_mul _).congr' ((ev F).mono fun G l => (i l).rk_eq x)) tendsto_const_nhds,
    fun f X x t => ?_⟩, fun Y => ?_⟩
  · rw [← Λ.lim_comap _ (p y)]; exact Λ.lim_mono (p x) (P.comap (p y)) (.of_forall fun G => Lax.le_comap _ l)
  · rw [← Λ.lim_map _ (p x)]; exact Λ.lim_congr (p ((On _).map x)) (P.map (p x)) ((ev F).mono fun G l => (i l).map f x t)
  obtain ⟨Y, y, rfl⟩ := Λ.surjective Y
  obtain ⟨F, X, x, -, -, e⟩ := Eventually.exists y
  exact ⟨F, X, x, Λ.lim_congr (p x) y ((ev F).mono e)⟩

def Direct : Lin := E.exists_direct.choose
instance : Ranked E.Direct := E.exists_direct.choose_spec.choose

def π : ∀ {ι : Type} [Finite ι], L.Sub ι → E.Direct.Sub ι := E.exists_direct.choose_spec.choose_spec.choose

theorem induces (F) : Induces (On (dom F)) (E.lo F) (E.hi F) E.π := E.exists_direct.choose_spec.choose_spec.choose_spec.1 F
theorem exists_π (Y : E.Direct.Sub ι) : ∃ F X, On (dom F) X ∧ E.π X = Y := E.exists_direct.choose_spec.choose_spec.choose_spec.2 Y

structure At (F : Finset Site) (X : L.Sub ι) (Y : E.Direct.Sub ι) : Prop where
  mem : On (dom F) X
  ge : (E.lo F).pow ι ≤ X
  le : X ≤ (E.hi F).pow ι
  eq : E.π X = Y

theorem at_ind (x : On (dom F) X) : E.At F (ind (E.lo F) (E.hi F) X) (E.π X) :=
  ⟨(E.induces F).mem x, le_ind, ind_le (E.lo_le F), (E.induces F).induced x⟩

theorem at_empty (x : On (dom ∅) X) : E.At ∅ X (E.π X) := ⟨x, by simp, by simp, rfl⟩
@[simp] theorem π_top : E.π (⊤ : L.Sub ι) = ⊤ := (E.induces ∅).eq_top (On _).top le_top
@[simp] theorem π_bot : E.π (⊥ : L.Sub ι) = ⊥ := (E.induces ∅).eq_bot (On _).bot bot_le
theorem at_bot (F) : E.At F ((E.lo F).pow ι) ⊥ := by simpa [ind] using E.at_ind (ι := ι) (On (dom F)).bot

namespace At
variable {E} {Y Y' : E.Direct.Sub ι} (h : E.At F X Y) (k : E.At F X' Y')
include h

theorem up (l : F ⊆ G) : E.At G (ind (E.lo G) (E.hi G) X) Y := h.eq ▸ E.at_ind (on_dom h.mem l)
theorem ind_eq : ind (E.lo F) (E.hi F) X = X := Limit.ind_eq h.ge h.le
theorem rk_eq : E.mass F * rk Y = rk X - rk ((E.lo F).pow ι) := h.eq ▸ (E.induces F).rk_of_le h.mem h.ge h.le

theorem map (f : Mat ι κ) : E.At F (X.map f ⊔ (E.lo F).pow κ) (Y.map f) := by
  simpa only [ind, (E.induces F).map f h.mem h.le, h.eq, inf_eq_left.2 (map_le_iff.2 (h.le.trans (pow_le_comap _ f))), sup_comm]
    using E.at_ind ((On _).map (f := f) h.mem)

theorem fibre (f : Mat ι κ) {X' Y'} (k : E.At F X' Y') : E.At F (X ⊓ X'.comap f) (Y ⊓ Y'.comap f) :=
  ⟨(On _).inf h.mem ((On _).comap k.mem), le_inf h.ge ((pow_le_comap _ f).trans (Lin.Sub.comap_mono f k.ge)), inf_le_left.trans h.le,
    by rw [(E.induces F).fibre f h.mem k.mem k.ge, h.eq, k.eq]⟩

theorem prod {X' : L.Sub κ} {Y'} (k : E.At F X' Y') : E.At F (X.prod X') (Y.prod Y') := by
  have := ((E.at_ind (On (dom F)).top).fibre .fst h).fibre .snd k
  rwa [π_top, inf_assoc, inf_assoc, top_inf_eq, inf_eq_right.2] at this
  exact (Lin.Sub.prod_mono h.le k.le).trans (by rw [← Lin.Sub.pow_sum]; simp [ind])

include k

theorem sup : E.At F (X ⊔ X') (Y ⊔ Y') :=
  ⟨(On _).sup h.mem k.mem, h.ge.trans le_sup_left, sup_le h.le k.le, by rw [(E.induces F).sup h.mem k.mem h.le, h.eq, k.eq]⟩
theorem inf : E.At F (X ⊓ X') (Y ⊓ Y') := by simpa using h.fibre 1 k
theorem exc_eq_mass_mul : exc X X' = E.mass F * exc Y Y' := by rw [← h.eq, ← k.eq, mass, (E.induces F).rk_sub_mul_exc_eq_exc_ind h.mem k.mem, h.ind_eq, k.ind_eq]
theorem dist_eq : dist X X' = E.mass F * dist Y Y' := by simp [dist_eq_excess_add_excess, h.exc_eq_mass_mul k, k.exc_eq_mass_mul h, mul_add]
theorem le_iff : X ≤ X' ↔ Y ≤ Y' := by rw [← excess_eq_zero₂, h.exc_eq_mass_mul k]; simp [(E.mass_pos F).ne']
theorem eq_iff : X = X' ↔ Y = Y' := by simp only [le_antisymm_iff, h.le_iff k, k.le_iff h]

end At

theorem eventually_at (Y : E.Direct.Sub ι) : ∀ᶠ F in atTop, ∃ X, E.At F X Y := by
  obtain ⟨F, X, x, rfl⟩ := E.exists_π Y
  exact (eventually_ge_atTop F).mono fun G l => ⟨_, E.at_ind (on_dom x l)⟩

theorem exists_at (Y : E.Direct.Sub ι) : ∃ F X, E.At F X Y := (E.eventually_at Y).exists

theorem exists_at₂ (Y : E.Direct.Sub ι) (Y' : E.Direct.Sub κ) : ∃ F X X', E.At F X Y ∧ E.At F X' Y' := by
  simpa using ((E.eventually_at Y).and (E.eventually_at Y')).exists

theorem exists_emb {ρ : ∀ {ι : Type} [Finite ι], L.Sub ι → K.Sub ι} (i : ∀ F, Induces (On (dom F)) (E.lo F) (E.hi F) ρ) :
    ∃ θ : Emb E.Direct K, ∀ {ι : Type} [Finite ι] {F} {X : L.Sub ι}, On (dom F) X → θ (E.π X) = ρ X := by
  have key (ι : Type) [Finite ι] (Y : E.Direct.Sub ι) : ∃ Z, ∀ {F X}, On (dom F) X → E.π X = Y → Z = ρ X := by
    obtain ⟨G, Y, y, rfl⟩ := E.exists_π Y
    refine ⟨ρ Y, fun {F X} x e => ?_⟩
    replace x := on_dom x (G := F ∪ G) (by simp); replace y := on_dom y (G := F ∪ G) (by simp)
    exact ((i _).eq_iff y x).2 (((E.induces _).eq_iff y x).1 e.symm)
  choose θ e using key
  have a {ι : Type} [Finite ι] {F} {X : L.Sub ι} {Y} (h : E.At F X Y) := e _ _ h.mem h.eq
  refine ⟨⟨.mk' (θ _) (fun Y Y' => ?_) (fun f Y => ?_) fun f Y => ?_, fun Y => ?_⟩, fun x => e _ _ x rfl⟩
  · obtain ⟨F, X, X', h, k⟩ := E.exists_at₂ Y Y'; rw [a h, a k, a (h.inf k), (i F).inf h.mem k.mem h.ge]
  all_goals obtain ⟨F, X, h⟩ := E.exists_at Y
  · rw [a h, ← (i F).map f h.mem h.le]; exact e _ _ ((On _).map h.mem) (h.eq ▸ (E.induces F).map f h.mem h.le)
  · rw [a h, ← (i F).comap f h.mem h.ge]; exact e _ _ ((On _).comap h.mem) (h.eq ▸ (E.induces F).comap f h.mem h.ge)
  · exact (congrArg rk (a h)).trans (mul_left_cancel₀ (E.mass_pos F).ne' (((i F).rk_of_le h.mem h.ge h.le).trans h.rk_eq.symm))

end GaussianFoundations.Limit.Constant
end
end

-- Limit/DirectLimitDegrees.lean
section
noncomputable section
namespace GaussianFoundations.Limit.Constant
open Filter Topology Lin.Sub
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {X X' : L.Sub ι} {F G : Finset Site} {E : Constant L}
  {Y Y' Z : E.Direct.Sub ι} {D : ι → L.Div} {w a m C : ℝ}

private theorem exists_value (Y : E.Direct.Sub ι) (p : L.Sub ι → Prop) (f : Finset Site → L.Sub ι → ℝ)
    (e : ∀ {F G X}, F ⊆ G → On (dom F) X → p X → f G (ind (E.lo G) (E.hi G) X) = E.mass (G \ F) * f F (ind (E.lo F) (E.hi F) X)) :
    ∃ v, ∀ {F X}, E.At F X Y → p X → E.mass F * v = f F X := by
  by_cases n : ∃ F X, E.At F X Y ∧ p X
  swap; exact ⟨0, fun h x => (n ⟨_, _, h, x⟩).elim⟩
  obtain ⟨G, Z, k, z⟩ := n
  have key {F G X} (l : F ⊆ G) (h : E.At F X Y) (x : p X) : f F X / E.mass F = f G (ind (E.lo G) (E.hi G) X) / E.mass G := by
    rw [e l h.mem x, h.ind_eq, E.mass_sdiff l, mul_comm, mul_div_mul_right _ _ (E.mass_pos _).ne']
  refine ⟨f G Z / E.mass G, fun {F X} h x => ?_⟩
  rw [key (G := F ∪ G) (by simp) k z, ((k.up (G := F ∪ G) (by simp)).eq_iff (h.up (by simp))).2 rfl, ← key (by simp) h x, mul_div_cancel₀ _ (E.mass_pos _).ne']

private theorem exists_height (Y : E.Direct.Sub ι) : ∃ v, ∀ {F X}, E.At F X Y → Bdl X → E.mass F * v = ht X :=
  exists_value Y _ (fun _ => ht) fun l => (E.times_sdiff l).ht_ind

private theorem exists_volume (D : ι → L.Div) (Y : E.Direct.Sub ι) :
    ∃ v, ∀ {F X}, E.At F X Y → True → E.mass F * v = vol D X - vol D ((E.lo F).pow ι) :=
  exists_value Y _ (fun F X => vol D X - vol D ((E.lo F).pow ι)) fun l x _ => (E.times_sdiff l).vol_ind (uncountable_dom _) D x

def height (Y : E.Direct.Sub ι) : ℝ := (exists_height Y).choose
def volume (D : ι → L.Div) (Y : E.Direct.Sub ι) : ℝ := (exists_volume D Y).choose

theorem At.height_eq (h : E.At F X Y) (b : Bdl X) : height Y = ht X / E.mass F := by
  rw [← (exists_height Y).choose_spec h b, mul_div_cancel_left₀ _ (E.mass_pos F).ne']; rfl

theorem At.volume_eq (h : E.At F X Y) (D : ι → L.Div) : volume D Y = (vol D X - vol D ((E.lo F).pow ι)) / E.mass F := by
  rw [← (exists_volume D Y).choose_spec h trivial, mul_div_cancel_left₀ _ (E.mass_pos F).ne']; rfl

variable (E)

theorem finiteHeight_ind (b : Bdl X) : Bdl (ind (E.lo F) (E.hi F) X) := mem_ind (E.neutral_lo F).1 (E.neutral_hi F).1 b
theorem ht_ind_le (b : Bdl X) : ht (ind (E.lo F) (E.hi F) X) ≤ ht X := by
  have n := Neutral.pow (κ := ι) (E.neutral_hi F)
  rw [ind, sup_comm]; exact (ht_sup_neutral (Bdl.inf b n.1) (Neutral.pow (E.neutral_lo _))).trans (ht_inf_neutral b n)
theorem finiteHeight_lo_pow : Bdl ((E.lo F).pow ι) := Bdl.pow (E.neutral_lo F).1
@[simp] theorem ht_lo : ht ((E.lo F).pow ι) = 0 := (Neutral.pow (E.neutral_lo F)).2

def bundles : Class E.Direct where
  Mem Y := ∀ᶠ F in atTop, ∃ X, E.At F X Y ∧ Bdl X
  top {ι} _ := .of_forall fun F => ⟨_, by simpa using E.at_ind (ι := ι) (On (dom F)).top, E.finiteHeight_ind (F := F) Bdl.top⟩
  inf h k := (h.and k).mono fun _ ⟨⟨_, h, a⟩, _, k, b⟩ => ⟨_, h.inf k, Bdl.inf a b⟩
  map h := h.mono fun _ ⟨_, h, b⟩ => ⟨_, h.map _, Bdl.sup (Bdl.map b) E.finiteHeight_lo_pow⟩
  comap {_ _ _ _ f _} h := h.mono fun F ⟨_, h, b⟩ =>
    ⟨_, by simpa using (E.at_ind (On (dom F)).top).fibre f h, Bdl.inf (E.finiteHeight_ind (F := F) Bdl.top) (Bdl.comap (f := f) b)⟩

variable {E}

theorem At.bundles (h : E.At F X Y) (b : Bdl X) : E.bundles Y := (eventually_ge_atTop F).mono fun _ l => ⟨_, h.up l, E.finiteHeight_ind b⟩

private theorem At.bound_aux (h' : E.At F X' Y') (h : E.At F X Y) (p : 0 ≤ a)
    (k : Bound D w a X' X (E.mass F * m + deg D ((E.lo F).pow ι) + w * rk ((E.lo F).pow ι))) (z : E.bundles Z) :
    volume D Z - height Z + w * rk Z ≤ m + a * (exc Z Y + exc Y' Z) := by
  obtain ⟨G, l, U, u, b⟩ := ((eventually_ge_atTop F).and z).exists
  have := (E.times_sdiff l).bound k p h'.mem h.mem h'.le h.ge b u.ge u.le
  rw [u.exc_eq_mass_mul (h.up l), (h'.up l).exc_eq_mass_mul u, ← u.rk_eq, ← mass, deg, deg, ht_lo] at this
  have := E.mass_pos G
  rw [u.volume_eq, u.height_eq b]; field_simp
  rename_i e; linear_combination e - m * E.mass_sdiff l

private theorem At.closed (h : E.At F X Y) (c : Y ∈ closure {Z | E.bundles Z ∧ height Z ≤ C}) : Bdl X ∧ ht X / E.mass F ≤ C := by
  suffices k : ∀ C' > C, Bdl X ∧ ht X ≤ E.mass F * C' from
    ⟨(k _ (lt_add_one C)).1, le_of_forall_gt_imp_ge_of_dense fun _ l => (div_le_iff₀' (E.mass_pos F)).2 (k _ l).2⟩
  intro C' l; by_contra n
  obtain ⟨a, p, k⟩ := ((eventually_ge_atTop 0).and (eventually_le_ht n)).exists
  have := closure_minimal (t := {Z | C' ≤ C + a * dist Z Y}) (fun Z z => ?_) (isClosed_le (by fun_prop) (by fun_prop)) c
  · exact l.not_ge (by simpa using this)
  obtain ⟨_, _, u⟩ := E.exists_at Z
  have := h.bound_aux (D := 0) (w := 0) (m := -C') h p (fun U b => by simp [← dist_eq_excess_add_excess]; linarith [k U b]) z.1
  simp [u.volume_eq, ← dist_eq_excess_add_excess] at this ⊢; linarith [z.2]

instance : Degrees E.Direct where
  divisors := Degrees.divisors L
  Bdl := E.bundles
  ht := height
  vol := volume
  dense := Metric.dense_iff.2 fun Y ε e => by
    obtain ⟨F, X, h⟩ := E.exists_at Y
    obtain ⟨_, ⟨Z, z, rfl⟩, d⟩ := Metric.mem_closure_iff.1 (mem_closure_image (continuous_ind (B := E.lo F) (T := E.hi F)).continuousAt
      (mem_closure_on (uncountable_dom F) h.mem)) _ (mul_pos (E.mass_pos F) e)
    rw [h.ind_eq, h.dist_eq (E.at_ind z.2), dist_comm] at d
    exact ⟨_, lt_of_mul_lt_mul_left d (E.mass_pos F).le, (E.at_ind z.2).bundles (E.finiteHeight_ind z.1)⟩
  closed C := isClosed_of_closure_subset fun Y c => let ⟨_, _, h⟩ := E.exists_at Y
    ⟨h.bundles (h.closed c).1, (h.height_eq (h.closed c).1).trans_le (h.closed c).2⟩
  ht_nonneg b := let ⟨F, _, h, b⟩ := Eventually.exists b; h.height_eq b ▸ div_nonneg (ht_nonneg b) (E.mass_pos F).le
  ht_top {ι} _ := by simpa using (E.at_empty (ι := ι) (On _).top).height_eq Bdl.top
  ht_prod a b := by
    obtain ⟨F, ⟨X, h, a⟩, X', k, b⟩ := (Eventually.and a b).exists
    rw [(h.prod k).height_eq (Bdl.prod a b), h.height_eq a, k.height_eq b, ht_prod a b, add_div]
  continuous_vol D := by
    obtain ⟨V, -, v⟩ := exists_abs_le D
    refine (LipschitzWith.of_le_add_mul' (ddeg V) fun Y Y' => ?_).continuous
    obtain ⟨F, X, X', h, k⟩ := E.exists_at₂ Y Y'
    have := E.mass_pos F
    rw [h.volume_eq, k.volume_eq]; field_simp; linear_combination le_of_abs_le (abs_vol_sub_le v X X') + ddeg V * h.dist_eq k
  vol_zero Y := by obtain ⟨_, _, h⟩ := E.exists_at Y; simp [h.volume_eq]
  vol_bot D := by simp [(E.at_bot ∅).volume_eq]
  vol_add D V Y := by
    obtain ⟨F, _, h⟩ := E.exists_at Y
    have := E.mass_pos F
    simp only [h.volume_eq, vol_add]; field_simp; linear_combination -(Degrees.divisors L).degree V * h.rk_eq
  vol_prod D V Y Y' := by
    obtain ⟨F, X, X', h, k⟩ := E.exists_at₂ Y Y'
    rw [(h.prod k).volume_eq, h.volume_eq, k.volume_eq, Lin.Sub.pow_sum, vol_prod, vol_prod]; ring
  vol_diagonal D V := by
    simpa [Degrees.vol_diagonal, vol_bot] using
      ((E.at_empty (ι := Unit ⊕ Unit) (On _).top).fibre (.fst - .snd) (E.at_bot ∅)).volume_eq (Sum.elim (fun _ => D) fun _ => V)
  exact {ι κ _ _ f D V Y} i b := by
    obtain ⟨F, X, h, b⟩ := Eventually.exists b
    have k := h.fibre f (E.at_bot F)
    have := div_le_div_of_nonneg_right (deg_fibre i b (E.finiteHeight_lo_pow (F := F))) (E.mass_pos F).le
    rw [h.volume_eq, h.height_eq b, k.volume_eq, k.height_eq (Bdl.inf b (Bdl.comap E.finiteHeight_lo_pow)), (h.map f).volume_eq,
      (h.map f).height_eq (Bdl.sup (Bdl.map b) E.finiteHeight_lo_pow)]
    simp only [deg, ht_lo] at this; linear_combination this

namespace At
variable (h' : E.At F X' Y') (h : E.At F X Y)
include h

theorem bundle_iff_bundle : Bdl Y ↔ Bdl X := ⟨fun b => (h.closed (subset_closure ⟨b, le_rfl⟩)).1, h.bundles⟩
theorem ht_eq (b : Bdl X) : ht Y = ht X / E.mass F := h.height_eq b
theorem neutral (n : Neutral X) : Neutral Y := ⟨h.bundle_iff_bundle.2 n.1, by simp [h.ht_eq n.1, n.2]⟩

theorem deg_eq (D : ι → L.Div) (b : Bdl X) : E.mass F * deg (L := E.Direct) D Y = deg D X - deg D ((E.lo F).pow ι) := by
  have := E.mass_pos F
  change _ * (volume D Y - height Y) = _
  simp only [h.volume_eq, h.height_eq b, deg, ht_lo]; field_simp; ring

include h'

theorem bound (p : 0 ≤ a) (k : Bound D w a X' X (E.mass F * m + deg D ((E.lo F).pow ι) + w * rk ((E.lo F).pow ι))) :
    Bound (L := E.Direct) D w a Y' Y m := fun _ => h'.bound_aux h p k

theorem slopesNear_iff (q : IsSubbundlePair X' X) : SlopesNear (L := E.Direct) D Y' Y a m ↔ SlopesNear D X' X a (E.mass F * m) := by
  refine ⟨fun s Z z l l' => ?_, fun s Z z l l' => le_of_forall_pos_le_add fun ε e => ?_⟩
  · obtain ⟨g, f, o⟩ := exists_perm_on (uncountable_dom F) ((On _).prod h'.mem h.mem) Z
    rw [Lax.map_prod, Lin.Sub.prod_inj] at f
    replace l := f.1.ge.trans ((perm g).mono l); replace l' := ((perm g).mono l').trans f.2.le
    have k : E.At F _ _ := ⟨o, h'.ge.trans l, l'.trans h.le, rfl⟩
    have := mul_le_mul_of_nonneg_left (s _ (k.bundle_iff_bundle.2 (by simpa)) ((h'.le_iff k).1 l) ((k.le_iff h).1 l')) (E.mass_pos F).le
    linear_combination this - k.deg_eq D (by simpa) + h'.deg_eq D q.1 - deg_perm g D z + a * (k.rk_eq - h'.rk_eq + (perm g).rk_eq Z)
  obtain ⟨b, p, k⟩ := exists_bound (D := D) (w := -a) (m := E.mass F * m + deg D X' - a * rk X') q.1 q.2 q.3
    (fun Z z l l' => by linarith [s Z z l l']) (mul_pos (E.mass_pos F) e)
  have := h'.bound h (D := D) (w := -a) (m := m + ε + deg (L := E.Direct) D Y' - a * rk Y') p
    (by convert k using 1; linear_combination h'.deg_eq D q.1 - a * h'.rk_eq) Z z
  rw [excess_eq_zero₂.2 l, excess_eq_zero₂.2 l'] at this; linarith

end At
end GaussianFoundations.Limit.Constant
end
end

-- Integers/Basic.lean
section
noncomputable section
namespace GaussianFoundations
end GaussianFoundations
section
open GaussianFoundations
open Lin.Sub Filter Topology Galois

def GaussianFoundations.Flow.line : Flow where
  carrier := Multiplicative ℝ
  pos := Multiplicative.toAdd
  pos_mul _ _ := rfl
  abs_pos_sub_le _ _ := le_rfl
  isCompact_ker := isCompact_singleton (x := 1)
  real := .ofAdd
  real_add _ _ := rfl
  pos_real _ := rfl
  real_comm _ _ := mul_comm ..
  dist_real _ _ := rfl

namespace GaussianFoundations.Flow.line
end GaussianFoundations.Flow.line
section
open GaussianFoundations GaussianFoundations.Flow GaussianFoundations.Flow.line
instance : IsMulCommutative line := ⟨⟨mul_comm (G := Multiplicative ℝ)⟩⟩
@[simp] theorem GaussianFoundations.Flow.line.real_pos (z : line) : line.real (line.pos z) = z := rfl
theorem GaussianFoundations.Flow.line.ext {z z' : line} (h : line.pos z = line.pos z') : z = z' := h
theorem GaussianFoundations.Flow.line.dist_eq (z z' : line) : dist z z' = |line.pos z - line.pos z'| := rfl

theorem GaussianFoundations.Flow.line.lie : line.Lie := ⟨Metric.ball 1 1, Metric.ball_mem_nhds _ one_pos, fun S h => S.eq_bot_iff_forall.2 fun z m => by
  by_contra ne
  obtain ⟨n, l⟩ := exists_lt_nsmul (abs_pos.2 (mt (ext (z' := 1)) ne)) 1
  exact l.not_gt (by simpa [dist_eq] using h (S.pow_mem m n))⟩
end

def GaussianFoundations.Flow.toLine (Z : Flow) : Z.Hom .line := ⟨⟨Z.posHom, Z.continuous_pos⟩, fun t => ⟨_, Z.pos_real t⟩, fun _ => rfl, Z.pos_real⟩

def GaussianFoundations.Flow.ofLine (Z : Flow) : Flow.line →ₜ* Z := ⟨Z.realHom, Z.continuous_real⟩

theorem GaussianFoundations.Flow.toLine_apply {Z : Flow} (z : Z) : Z.toLine z = line.real (Z.pos z) := rfl
@[simp] theorem GaussianFoundations.Flow.ofLine_apply (Z : Flow) (t) : Z.ofLine t = Z.real (line.pos t) := rfl

namespace GaussianFoundations.Integers
end GaussianFoundations.Integers
section
open GaussianFoundations GaussianFoundations.Integers
variable {ι : Type} [Finite ι] {Z Z' : Flow} {I : Type}

section
variable {Ω Ω' : Lin} [Sited Ω] [Sited Ω'] {F N : SubField Ω} {X : Ω.Sub ι}

def GaussianFoundations.Integers.agree (σ : PartialFieldEmb F Ω') (τ : PartialFieldEmb N Ω') : SubField Ω where
  __ := σ.toPHom.equalizer τ.toPHom
  closed ι _ := ((F.closed ι).inter (N.closed ι)).isClosed_eq (σ.continuousOn.mono Set.inter_subset_left) (τ.continuousOn.mono Set.inter_subset_right)
  perm_mem g X h := ⟨⟨F.perm_mem g h.1.1, N.perm_mem g h.1.2⟩, (σ.map_perm g h.1.1).trans ((congrArg _ h.2).trans (τ.map_perm g h.1.2).symm)⟩

def GaussianFoundations.Integers.into (σ : PartialFieldEmb F Ω') (N : SubField Ω') : SubField Ω :=
  ⟨σ.toPHom.preimage N.toClass, σ.closed_preimage F.closed N.closed, fun g _ h => ⟨F.perm_mem g h.1, by simpa [σ.map_perm g h.1] using h.2⟩⟩

@[simp] theorem GaussianFoundations.Integers.agree_apply {σ : PartialFieldEmb F Ω'} {τ : PartialFieldEmb N Ω'} : agree σ τ X ↔ (F X ∧ N X) ∧ σ X = τ X := .rfl
@[simp] theorem GaussianFoundations.Integers.into_apply {σ : PartialFieldEmb F Ω'} {N : SubField Ω'} : into σ N X ↔ F X ∧ N (σ X) := .rfl
end

variable {L L' : Lin} [World L] {F N : SubField L} {X Y : L.Sub ι} {A : I → L.Sub ι}

def GaussianFoundations.Ext.toFieldEmbedding [World L'] (φ : Ext L L') : SitedFieldEmbedding L L' := ⟨φ.toEmb, φ.map_perm⟩
@[simp] theorem GaussianFoundations.Ext.femb_apply_eq_ext_apply [World L'] (φ : Ext L L') : φ.toFieldEmbedding X = φ X := rfl

@[simp] theorem GaussianFoundations.Integers.constants_apply : constants L X ↔ Neutral X := .rfl
theorem GaussianFoundations.Integers.constants_le_fieldOf (A : I → L.Sub ι) : constants L ≤ fieldOf A := le_sup_left
@[simp] theorem GaussianFoundations.Integers.fieldOf_self (A : I → L.Sub ι) (z) : fieldOf A (A z) := SubField.sup_right (SubField.mem_iSup z (by simp))
theorem GaussianFoundations.Integers.fieldOf_le : fieldOf A ≤ F ↔ constants L ≤ F ∧ ∀ z, F (A z) := by simp [fieldOf]

theorem GaussianFoundations.Integers.hasPackings (h : constants L ≤ F) : F.HasPackings := fun ι _ _ => (World.exists_packing (L := L) ι).imp fun _ k => ⟨k.1, h k.2⟩
theorem GaussianFoundations.Integers.ample (h : constants L ≤ F) : F.toClass.Ample := ⟨⟨F.closed, F.perm_mem⟩, hasPackings h⟩
theorem GaussianFoundations.Integers.rich [HasCopies L] (h : constants L ≤ F) : F.Rich := .of_hasSwaps (hasPackings le_rfl) HasCopies.swaps h

theorem GaussianFoundations.Integers.fieldOf_toClass (A : I → L.Sub ι) : (fieldOf A).toClass = Neutral.span fun p : Equiv.Perm Site × I => perm p.1 (A p.2) := by
  set P := Neutral.span fun p : Equiv.Perm Site × I => perm p.1 (A p.2)
  have gen g z : P (perm g (A z)) := Class.span_self _ (fun p : Equiv.Perm Site × I => perm p.1 (A p.2)) (g, z)
  have h g : P ≤ P.preimage (perm g).toHom := (Class.Closed.preimage (Class.closed_span _ _) (perm g)).span_le.2
    ⟨fun _ _ _ h => Class.le_span _ _ ((neutral_perm g).2 h), fun p => by simpa [perm_mul] using gen (g * p.1) p.2⟩
  exact le_antisymm (fieldOf_le (F := ⟨P, Class.closed_span _ _, fun g _ m => h g m⟩) |>.2 ⟨Class.le_span _ _, fun z => by simpa using gen 1 z⟩)
    ((fieldOf A).closed.span_le.2 ⟨constants_le_fieldOf A, by simp⟩)

theorem GaussianFoundations.Integers.fieldOf_ext [Sited L'] (σ : PartialFieldEmb F L') (τ : PartialFieldEmb N L') (hF : fieldOf A ≤ F) (hN : fieldOf A ≤ N)
    (const : ∀ {κ : Type} [Finite κ] {X : L.Sub κ}, Neutral X → σ X = τ X) (gen : ∀ z, σ (A z) = τ (A z))
    {κ : Type} [Finite κ] {X : L.Sub κ} (h : fieldOf A X) : σ X = τ X :=
  (fieldOf_le (F := agree σ τ) |>.2 ⟨fun _ _ _ n => ⟨⟨hF (constants_le_fieldOf A n), hN (constants_le_fieldOf A n)⟩, const n⟩,
    fun z => ⟨⟨hF (by simp), hN (by simp)⟩, gen z⟩⟩ h).2

namespace GaussianFoundations.Integers.Acts
end GaussianFoundations.Integers.Acts
section
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Integers.Acts
variable (ρ : Acts Z F) {u : Z}
@[simp] alias fgx823_1 := mem
@[simp] alias fgx823_2 := GaussianFoundations.Integers.Acts.one_apply
@[simp] alias fgx823_3 := const

@[simp] theorem GaussianFoundations.Integers.Acts.apply_apply (u u') (h : F X) : ρ u' (ρ u X) = ρ (u * u') X := (ρ.mul_apply u u' h).symm
theorem GaussianFoundations.Integers.Acts.on {S} (u) (h : F X) : On S X → On S (ρ u X) := fun ⟨T, s, c, e⟩ => ⟨T, s, c, fun g k => by rw [← (ρ u).map_perm g h, e g k]⟩

theorem GaussianFoundations.Integers.Acts.dist_mul (h : F X) (h' : F Y) (z z' u : Z) : dist (ρ (z * u) X) (ρ (z' * u) Y) = dist (ρ z X) (ρ z' Y) := by
  rw [ρ.mul_apply _ _ h, ρ.mul_apply _ _ h', (ρ u).dist_eq (ρ.mem _ h) (ρ.mem _ h')]

theorem GaussianFoundations.Integers.Acts.tendsto_one (h : F X) : Tendsto (fun u => ρ u X) (𝓝 1) (𝓝 X) := by simpa [h] using (ρ.continuous h).tendsto 1

theorem GaussianFoundations.Integers.Acts.uniformContinuous (h : F X) : UniformContinuous fun u => ρ u X := Metric.uniformContinuous_iff.2 fun ε e => by
  obtain ⟨δ, d, k⟩ := Metric.tendsto_nhds_nhds.1 (ρ.tendsto_one h) ε e
  refine ⟨δ, d, fun a b l => ?_⟩
  rw [← ρ.dist_mul h h a b b⁻¹, mul_inv_cancel, ρ.one_apply h]
  exact k (by rwa [← dist_mul_right _ _ b, inv_mul_cancel_right, one_mul])

def GaussianFoundations.Integers.Acts.comp (f : Z' →ₜ* Z) : Acts Z' F :=
  ⟨fun u => ρ (f u), ρ.constants_le, fun _ => ρ.mem _, by simp +contextual, by simp +contextual, fun h => (ρ.continuous h).comp f.continuous,
    fun _ => ρ.const _⟩

def GaussianFoundations.Integers.Acts.restrict (k : constants L ≤ N) (l : N ≤ F) (m : ∀ ⦃ι : Type⦄ [Finite ι] (u) ⦃X : L.Sub ι⦄, N X → N (ρ u X)) : Acts Z N :=
  ⟨fun u => (ρ u).restrict l, k, fun u _ h => m u h, fun h => ρ.one_apply (l h), fun _ _ _ h => ρ.mul_apply _ _ (l h), fun h => ρ.continuous (l h),
    fun _ => ρ.const _⟩

def GaussianFoundations.Integers.Acts.fixed : SubField L := ⨅ g : Z.ker, agree (ρ g) ((SitedFieldEmbedding.id L).toPartialFieldEmb ⊤)

@[simp] theorem GaussianFoundations.Integers.Acts.comp_apply (f : Z' →ₜ* Z) (u) : ρ.comp f u = ρ (f u) := rfl
@[simp] theorem GaussianFoundations.Integers.Acts.restrict_apply (k : constants L ≤ N) (l m) : ρ.restrict k l m u X = ρ u X := rfl

theorem GaussianFoundations.Integers.Acts.fixed_apply : ρ.fixed X ↔ F X ∧ ∀ g, Z.pos g = 0 → ρ g X = X := by
  simp only [fixed, SubField.iInf_apply, agree_apply, forall_and, forall_const]; simp

theorem GaussianFoundations.Integers.Acts.fixed_le : ρ.fixed ≤ F := fun _ _ _ h => (ρ.fixed_apply.1 h).1

def GaussianFoundations.Integers.Acts.flow : Acts .line ρ.fixed := (ρ.comp Z.ofLine).restrict (fun _ _ _ n => ρ.fixed_apply.2 ⟨ρ.constants_le n, fun g _ => ρ.const g n⟩)
  ρ.fixed_le fun _ _ u X h => by
    obtain ⟨m, e⟩ := ρ.fixed_apply.1 h
    exact ρ.fixed_apply.2 ⟨ρ.mem _ m, fun g p => by simp only [comp_apply, Z.ofLine_apply]; rw [ρ.apply_apply _ _ m, Z.real_comm, ρ.mul_apply _ _ m, e g p]⟩

theorem GaussianFoundations.Integers.Acts.flow_apply (t) : ρ.flow t X = ρ (Z.real (Flow.line.pos t)) X := rfl

theorem GaussianFoundations.Integers.Acts.apply_of_fixed (u) (h : ρ.fixed X) : ρ u X = ρ (Z.real (Z.pos u)) X := by
  obtain ⟨m, e⟩ := ρ.fixed_apply.1 h
  conv_lhs => rw [← Z.real_mul_phase u, Z.real_comm, ρ.mul_apply _ _ m, e _ (by simp)]

def GaussianFoundations.Integers.Acts.galExt (faithful : ∀ g, Z.pos g = 0 → (∀ (ι : Type) [Finite ι] (X : L.Sub ι), F X → ρ g X = X) → g = 1) (e : ρ.fixed = N) :
    GalExt N F Z.ker :=
  ⟨fun g => ρ g, fun _ => ρ.mem _, ρ.one_apply, fun _ _ => ρ.mul_apply _ _, fun h => (ρ.continuous h).comp continuous_subtype_val,
    fun g h => Subtype.ext (faithful g g.2 h), by simp [← e, fixed_apply]⟩

end

theorem GaussianFoundations.Integers.mem_symmetries {A : Z → L.Sub ι} {u : Z} (h : ∀ (n : ℕ) (g : Fin n → Equiv.Perm Site) (z : Fin n → Z) (K : L.Sub (Fin n × ι)), Neutral K →
    rk ((pi fun k => perm (g k) (A (z k * u))) ⊓ K) = rk ((pi fun k => perm (g k) (A (z k))) ⊓ K)) : u ∈ symmetries A := by
  have s : SameRanks (.id (Neutral : Class L)) (fun p : Equiv.Perm Site × Z => perm p.1 (A p.2)) fun p => perm p.1 (A (p.2 * u)) :=
    .of_pi fun n g => h n _ _
  have e := fieldOf_toClass A
  have gen g z : s.extend (perm g (A z)) = perm g (A (z * u)) := s.extend_gen (g, z)
  refine ⟨⟨s.extend.restrict e.le, fun g X m => ?_⟩, fun _ _ _ n => s.extend_const n, fun z => by simpa using gen 1 z⟩
  refine PartialRankEmbedding.ext_span (s.extend.comp ((perm g).toPartialRankEmbedding _) fun _ _ _ m => e.le ((fieldOf A).perm_mem g (e.ge m))) ((perm g).compPEmb s.extend)
    (fun X n => by simp [n]) (fun p => by simp [← perm_mul, gen]) (e.le m)

theorem GaussianFoundations.Integers.exists_acts {A : Z → L.Sub ι} (c : Continuous A) (i : Z' →ₜ* Z) (h : ∀ u, i u ∈ symmetries A) :
    ∃ ρ : Acts Z' (fieldOf A), ∀ u z, ρ u (A z) = A (z * i u) := by
  choose τ const gen using h
  have k := constants_le_fieldOf A
  have mem u ⦃κ : Type⦄ [Finite κ] ⦃X : L.Sub κ⦄ (m : fieldOf A X) : fieldOf A (τ u X) :=
    (fieldOf_le (F := into (τ u) (fieldOf A)) |>.2 ⟨fun _ _ X n => by simp [const u _ X n, k n], by simp [gen]⟩ m).2
  have e := fieldOf_toClass A
  refine ⟨⟨τ, k, fun u _ m => mem u m, fieldOf_ext _ ((SitedFieldEmbedding.id L).toPartialFieldEmb ⊤) le_rfl le_top (const _ _ _) (by simp [gen]),
    fun u u' _ => fieldOf_ext _ ((τ u').comp (τ u) (mem u)) le_rfl le_rfl (fun n => by simp [const _ _ _ n]) (by simp [gen, mul_assoc]),
    fun m => ?_, fun u => const u _ _⟩, gen⟩
  refine PartialRankEmbedding.continuous_span (fun u => (τ u).toPartialRankEmbedding.restrict e.ge) (fun X n => by simpa [const _ _ _ n] using continuous_const) (fun p => ?_) (e.le m)
  simp only [PartialRankEmbedding.restrict_apply, fun u => (τ u).map_perm p.1 (fieldOf_self A p.2), gen]; (have mathRule0 := @GaussianFoundations.Emb.continuous; fun_prop)

namespace GaussianFoundations.Integers.Theta
end GaussianFoundations.Integers.Theta
section
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Integers.Theta
variable (Θ : Theta L)
theorem GaussianFoundations.Integers.Theta.constants_le : constants L ≤ Θ.field := constants_le_fieldOf _
@[simp] theorem GaussianFoundations.Integers.Theta.mem (t) : Θ.field (Θ.A t) := fieldOf_self _ _
end

variable {Θ : Theta L}

theorem GaussianFoundations.Integers.Above.apply_eq (N : Above Θ Z) (N' : Above Θ Z') {u u'} (e : Z.pos u = Z'.pos u') (h : Θ.field X) : N.act u X = N'.act u' X :=
  fieldOf_ext _ _ N.le N'.le (fun n => by simp [n]) (by simp [Above.act_theta, e]) h

theorem GaussianFoundations.Integers.Above.apply_mem (N : Above Θ Z) (u) (h : Θ.field X) : Θ.field (N.act u X) :=
  (fieldOf_le (F := into (N.act u) Θ.field) |>.2 ⟨fun _ _ X n => by simp [N.act.constants_le n, N.act.const u n, Θ.constants_le n],
    fun t => ⟨N.le (Θ.mem t), by simp [N.act_theta]⟩⟩ h).2

theorem GaussianFoundations.Integers.Above.le_fixed (N : Above Θ Z) : Θ.field ≤ N.act.fixed := fun _ _ _ h =>
  N.act.fixed_apply.2 ⟨N.le h, fun _ p => (N.apply_eq N (p.trans Z.pos_one.symm) h).trans (N.act.one_apply (N.le h))⟩

theorem GaussianFoundations.Integers.Cover.fixed_eq (N : Cover Θ Z) : N.act.fixed = Θ.field := le_antisymm (by intro _ _ _ h; exact (N.act.fixed_apply.1 h).elim N.fixed) N.le_fixed

def GaussianFoundations.Integers.Cover.galExt (N : Cover Θ Z) : GalExt Θ.field N.field Z.ker := N.act.galExt N.faithful N.fixed_eq

@[simp] theorem GaussianFoundations.Integers.Cover.galExt_apply (N : Cover Θ Z) (g) : N.galExt g = N.act g := rfl

end
end
end
end

-- Integers/Defs.lean
section
noncomputable section
namespace GaussianFoundations.Integers
open Filter Topology Galois

class PrimeNumbers : Prop where
  out (f : ℝ → ℝ) : Continuous f → HasCompactSupport f →
    Tendsto (fun t => ∑' p : Nat.Primes, Real.log p / p * f (Real.log p - t)) atTop (𝓝 (∫ t, f t))

class CodeSymmetries : Prop where
  out {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (θ : Classes D Z) {ι : Type} [Finite ι]
    {A : Z → L.Sub ι} : θ.IsCode A → ∃ (Z' : Flow) (i : Z' →ₜ* Z) (ρ : Acts Z' (fieldOf A)) (θ' : Classes D Z'),
      Function.Injective i ∧ (∀ u, Z.pos (i u) = Z'.pos u) ∧ Set.range i = symmetries A ∧ (∀ u z, ρ u (A z) = A (z * i u)) ∧
      θ'.givenSet = θ.givenSet ∧ θ'.length = θ.length ∧ (∀ ε > 0, HoldsForMostPlaces D fun x => x ∈ θ.givenSet → dist (i (θ'.cls x)) (θ.cls x) ≤ ε) ∧
      ∀ (κ : Type) [Finite κ] (B : L.Sub κ), fieldOf A B → θ'.IsCode fun u => ρ u B

class LowTwists : Prop where
  closure {L : Lin} [World L] [HasCopies L] (Θ : Theta L) : Above Θ .line → ∃ N, IsClosure Θ.field N
  heights {L : Lin} [World L] [HasCopies L] {Θ : Theta L} {Z : Flow} (N : Cover Θ Z) {B : L.Sub Unit} {ε : ℝ} : N.field B → 0 < ε →
    ∃ A, N.field A ∧ dist B A < ε ∧ FiniteHeight fun u => N.act u A

class Rigidity : Prop where
  out {L : Lin} [World L] [HasCopies L] {Θ : Theta L} {Z : Flow} (N : Cover Θ Z) (τ : PartialFieldEmb Θ.field L) :
    (∀ (ι : Type) [Finite ι] (X : L.Sub ι), Neutral X → τ X = X) → (∀ t, N.field (τ (Θ.A t))) → ∃ s, ∀ t, τ (Θ.A t) = Θ.A (t + s)

class Interpolation : Prop where
  out {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {Θ : Theta L} (F : Above Θ .line) (θ : Classes Θ.primes .line) :
    (∀ (ι : Type) [Finite ι] (B : L.Sub ι), F.field B → θ.IsCode fun u => F.act u B) → FiniteDegreeCondition Θ.field F.field ∧ SeparabilityCondition Θ.field F.field

class RationalDivisors : Prop where
  out {L : Lin} [World L] [HasCopies L] {Θ : Theta L} {Z : Flow} [Finite Z.ker] (N : Cover Θ Z) {F : SubField L} : constants L < F → F ≤ N.field →
    (∀ (ι : Type) [Finite ι] (t) (X : L.Sub ι), F X → F (N.act (Z.real t) X)) → FiniteDegreeCondition F N.field ∧ SeparabilityCondition F N.field

end GaussianFoundations.Integers
end
end

-- Limit/OptimalDegree.lean
section
noncomputable section
namespace GaussianFoundations
open Filter Topology Lin.Sub
variable {I ι κ : Type} [Finite ι] [Finite κ] {𝒰 : Ultrafilter I} {L : I → Lin} [∀ n, Ranked (L n)] {c : I → ℝ}
  {K : Lin} [Ranked K] {P : Families L}

namespace UltraOn
variable (Λ : UltraOn 𝒰 P K) {J : Type} {l : Filter J} {u : J → I} {Z Z' : ∀ j, (L (u j)).Sub ι} {X : ∀ n, (L n).Sub ι} {Y Y' : K.Sub ι}

def Rep (l : Filter J) (u : J → I) (Z : ∀ j, (L (u j)).Sub ι) (Y : K.Sub ι) : Prop :=
  ∃ X, P X ∧ Λ.lim X = Y ∧ Tendsto (fun j => dist (Z j) (X (u j))) l (𝓝 0)

theorem rep_lim (h : P X) : Λ.Rep l u (fun j => X (u j)) (Λ.lim X) := ⟨X, h, rfl, by simpa using tendsto_const_nhds⟩

variable {Λ}

theorem Rep.congr (h : Λ.Rep l u Z Y) (e : Tendsto (fun j => dist (Z' j) (Z j)) l (𝓝 0)) : Λ.Rep l u Z' Y :=
  h.imp fun _ h => ⟨h.1, h.2.1, squeeze_zero (by simp) (fun j => dist_triangle _ (Z j) _) (by simpa using e.add h.2.2)⟩

theorem Rep.inf : Λ.Rep l u Z Y → Λ.Rep l u Z' Y' → Λ.Rep l u (fun j => Z j ⊓ Z' j) (Y ⊓ Y') := by
  rintro ⟨X, p, rfl, t⟩ ⟨X', p', rfl, t'⟩
  exact ⟨_, P.inf p p', Λ.lim_inf p p', squeeze_zero (by simp) (fun _ => dist_inf_inf ..) (by simpa using t.add t')⟩

theorem Rep.map (f : Mat ι κ) : Λ.Rep l u Z Y → Λ.Rep l u (fun j => (Z j).map f) (Y.map f) := by
  rintro ⟨X, p, rfl, t⟩; exact ⟨_, P.map p, Λ.lim_map f p, squeeze_zero (by simp) (fun _ => dist_map_le ..) t⟩

theorem Rep.comap (f : Mat κ ι) : Λ.Rep l u Z Y → Λ.Rep l u (fun j => (Z j).comap f) (Y.comap f) := by
  rintro ⟨X, p, rfl, t⟩; exact ⟨_, P.comap p, Λ.lim_comap f p, squeeze_zero (by simp) (fun _ => dist_comap_le ..) t⟩

theorem Rep.top : Λ.Rep (ι := ι) l u (fun _ => ⊤) ⊤ := by simpa using Λ.rep_lim (l := l) (u := u) (ι := ι) P.top
theorem Rep.bot : Λ.Rep (ι := ι) l u (fun _ => ⊥) ⊥ := by simpa using Λ.rep_lim (l := l) (u := u) (ι := ι) P.bot

theorem Rep.tendsto_dist : Λ.Rep l u Z Y → Λ.Rep 𝒰 (fun n => n) X Y' → Tendsto u l 𝒰 →
    Tendsto (fun j => dist (Z j) (X (u j))) l (𝓝 (dist Y Y')) := by
  rintro ⟨A, p, rfl, t⟩ ⟨B, p', rfl, t'⟩ hu
  exact ((Λ.tendsto_dist p p').comp hu).congr_dist <|
    squeeze_zero (by simp) (fun _ => (dist_comm ..).trans_le (dist_dist_dist_le ..)) (by simpa using t.add (t'.comp hu))

variable [∀ n, Degrees (L n)] (Λ) (c) {𝒱 : Ultrafilter (ℝ × I)} {C : ℝ}

variable (𝒱) in
def heights (Y : K.Sub ι) : Set ℝ :=
  {C | ∃ Z : ∀ j : ℝ × I, (L j.2).Sub ι, Λ.Rep 𝒱.toFilter Prod.snd Z Y ∧ (∀ j, Bdl (Z j)) ∧ Tendsto (fun j : ℝ × I => ht (Z j) / c j.2) 𝒱 (𝓝 C)}

variable {Λ c} (pos : ∀ n, 0 < c n)
include pos

theorem Rep.heights {Z} {a : ℝ × I → ℝ} (r : Λ.Rep 𝒱.toFilter Prod.snd Z Y) (b : ∀ j, Bdl (Z j)) (t : Tendsto a 𝒱 (𝓝 C))
    (e : ∀ᶠ j in 𝒱, ht (Z j) / c j.2 ≤ a j) : ∃ C' ∈ Λ.heights c 𝒱 Y, C' ≤ C ∧ Tendsto (fun j => ht (Z j) / c j.2) 𝒱 (𝓝 C') := by
  have := Limit.tendsto_of_bounded (𝒰 := 𝒱) (f := fun j => ht (Z j) / c j.2) (C := C + 1) <| by
    filter_upwards [e, t.eventually_le_const (lt_add_one C)] with j e t
    rw [abs_of_nonneg (div_nonneg (ht_nonneg (b j)) (pos _).le)]; exact e.trans t
  exact ⟨_, ⟨Z, r, b, this⟩, le_of_tendsto_of_tendsto this t e, this⟩

theorem Rep.heights_iff (h𝒱 : 𝒱 ≤ (𝓝[>] (0 : ℝ)).curry (𝒰 : Filter I)) (r : Λ.Rep 𝒰 (fun n => n) X Y) :
    (∃ C' ∈ Λ.heights c 𝒱 Y, C' ≤ C) ↔ ∀ ε > 0, ∀ᶠ n in 𝒰, ∃ Z, Bdl Z ∧ dist Z (X n) ≤ ε ∧ ht Z / c n ≤ C + ε := by
  have snd : Tendsto Prod.snd 𝒱.toFilter (𝒰 : Filter I) := tendsto_snd.mono_left (h𝒱.trans curry_le_prod)
  have fst : Tendsto Prod.fst 𝒱.toFilter (𝓝 (0 : ℝ)) := (tendsto_fst.mono_left (h𝒱.trans curry_le_prod)).mono_right nhdsWithin_le_nhds
  refine ⟨fun ⟨C', ⟨Z, z, b, t⟩, l⟩ ε e => Ultrafilter.frequently_iff_eventually.1 (snd.frequently (Eventually.frequently ?_)), fun h => ?_⟩
  · filter_upwards [t.eventually_le_const (lt_add_of_le_of_pos l e), (z.tendsto_dist r snd).eventually_le_const (u := ε) (by simpa)] with j t d
    exact ⟨_, b j, d, t⟩
  have key (j : ℝ × I) : ∃ Z : (L j.2).Sub ι, Bdl Z ∧ ((∃ Z, Bdl Z ∧ dist Z (X j.2) ≤ j.1 ∧ ht Z / c j.2 ≤ C + j.1) →
      dist Z (X j.2) ≤ j.1 ∧ ht Z / c j.2 ≤ C + j.1) := by
    by_cases e : ∃ Z, Bdl Z ∧ dist Z (X j.2) ≤ j.1 ∧ ht Z / c j.2 ≤ C + j.1
    exacts [e.imp fun _ e => ⟨e.1, fun _ => e.2⟩, ⟨_, Bdl.top, (e.elim ·)⟩]
  choose Z b k using key
  have e := Eventually.mono (f := 𝒱) (h𝒱 (by exact eventually_curry_iff.2 (eventually_nhdsWithin_of_forall h))) k
  obtain ⟨C', m, l, -⟩ := Rep.heights pos (Y := Y) (Λ := Λ) (.congr (Z := fun j : ℝ × I => X j.2) (r.imp fun _ r => ⟨r.1, r.2.1, r.2.2.comp snd⟩)
    (squeeze_zero' (by simp) (e.mono fun _ => And.left) fst)) b (fst.const_add C) (e.mono fun _ => And.right)
  exact ⟨C', m, by simpa using l⟩

variable (Λ) in
theorem exists_limit (dense : ∀ {ι : Type} [Finite ι] {X : ∀ n, (L n).Sub ι}, P X → ∀ ε > 0,
      ∃ Z C, P Z ∧ ∀ᶠ n in 𝒰, Bdl (Z n) ∧ dist (Z n) (X n) ≤ ε ∧ ht (Z n) / c n ≤ C) :
    ∃ (_ : Degrees K) (Γ : Limit 𝒰 L c K), ∀ {ι : Type} [Finite ι] {X : ∀ n, (L n).Sub ι}, P X → Γ.To X (Λ.lim X) := by
  obtain ⟨𝒟, t, tsup, tinf, ext, ex, td⟩ := Limit.exists_divisors 𝒰 L pos
  have mono n {D E} (h : D ≤ E) : t n D ≤ t n E := by rw [← sup_eq_right, ← tsup, sup_eq_right.2 h]
  have : ((𝓝[>] (0 : ℝ)).curry (𝒰 : Filter I)).NeBot := (frequently_true_iff_neBot _).1 ((frequently_curry_iff _).2 (.of_forall fun _ => .of_forall fun _ => trivial))
  obtain ⟨𝒱, h𝒱⟩ := exists_ultrafilter_le ((𝓝[>] (0 : ℝ)).curry (𝒰 : Filter I))
  have snd : Tendsto Prod.snd 𝒱.toFilter (𝒰 : Filter I) := tendsto_snd.mono_left (h𝒱.trans curry_le_prod)
  have rep {ι : Type} [Finite ι] (Y : K.Sub ι) : ∃ X, Λ.Rep 𝒰 (fun n => n) X Y := by
    obtain ⟨X, p, rfl⟩ := Λ.surjective Y; exact ⟨X, Λ.rep_lim p⟩
  have hv {ι : Type} [Finite ι] (D : ι → 𝒟.group) (Y : K.Sub ι) : ∃ v, ∀ {J} {l : Filter J} {u Z}, Tendsto u l 𝒰 → Λ.Rep l u Z Y →
      Tendsto (fun j => vol (fun i => t (u j) (D i)) (Z j) / c (u j)) l (𝓝 v) := by
    obtain ⟨V, hV⟩ := Finite.exists_le fun i => D i ⊔ -D i
    have lip n (A B : (L n).Sub ι) : |vol (fun i => t n (D i)) A / c n - vol (fun i => t n (D i)) B / c n| ≤ ddeg (t n V) / c n * dist A B := by
      rw [← sub_div, abs_div, abs_of_pos (pos n), div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (abs_vol_sub_le (fun i => by simpa only [tsup, map_neg, abs] using mono n (hV i)) ..) (pos n).le
    obtain ⟨X, r⟩ := rep Y
    have := Limit.tendsto_of_bounded <| (((td V).mul (r.tendsto_dist .bot tendsto_id)).eventually_le_const (lt_add_one _)).mono fun n => (lip ..).trans
    simp only [vol_bot, zero_div, sub_zero] at this
    exact ⟨_, fun hu z => (this.comp hu).congr_dist <| squeeze_zero (by simp) (fun j => (dist_comm ..).trans_le (lip ..))
      (by simpa using ((td V).comp hu).mul (z.tendsto_dist r hu))⟩
  choose v hv using @hv
  have low {ι : Type} [Finite ι] {Y : K.Sub ι} {C} : C ∈ Λ.heights c 𝒱 Y → 0 ≤ C :=
    fun ⟨_, _, b, t⟩ => ge_of_tendsto' t fun j => div_nonneg (ht_nonneg (b j)) (pos _).le
  have le {ι : Type} [Finite ι] {Y : K.Sub ι} {C} (h : C ∈ Λ.heights c 𝒱 Y) := csInf_le ⟨0, fun _ => low⟩ h
  have best {ι : Type} [Finite ι] {Y : K.Sub ι} (h : (Λ.heights c 𝒱 Y).Nonempty) : sInf (Λ.heights c 𝒱 Y) ∈ Λ.heights c 𝒱 Y := by
    obtain ⟨X, r⟩ := rep Y
    obtain ⟨C, m, l⟩ := (r.heights_iff pos h𝒱 (C := sInf (Λ.heights c 𝒱 Y))).2 fun ε e => by
      obtain ⟨C, m, l⟩ := Real.lt_sInf_add_pos h (half_pos e)
      filter_upwards [(r.heights_iff pos h𝒱).1 ⟨C, m, l.le⟩ _ (half_pos e)] with n ⟨Z, b, _, _⟩ using ⟨Z, b, by linarith, by linarith⟩
    rwa [← l.antisymm (le m)]
  have key {ι : Type} [Finite ι] {X} {Y : K.Sub ι} {C} (r : Λ.Rep 𝒰 (fun n => n) X Y) :=
    Iff.trans (a := (Λ.heights c 𝒱 Y).Nonempty ∧ sInf (Λ.heights c 𝒱 Y) ≤ C)
      ⟨fun h => ⟨_, best h.1, h.2⟩, fun ⟨_, m, l⟩ => ⟨⟨_, m⟩, (le m).trans l⟩⟩ (r.heights_iff pos h𝒱 (C := C))
  have dv n {a b : ℝ} (h : a ≤ b) := div_le_div_of_nonneg_right h (pos n).le
  have split {ι κ : Type} [Finite ι] [Finite κ] {Z Z'} {Y : K.Sub ι} {Y' : K.Sub κ} {a : ℝ × I → ℝ} {C} (r : Λ.Rep 𝒱.toFilter Prod.snd Z Y)
      (r' : Λ.Rep 𝒱.toFilter Prod.snd Z' Y') (t : Tendsto (fun j => a j / c j.2) 𝒱 (𝓝 C)) (h : ∀ j, Bdl (Z j) ∧ Bdl (Z' j) ∧ ht (Z j) + ht (Z' j) ≤ a j) :
      sInf (Λ.heights c 𝒱 Y) + sInf (Λ.heights c 𝒱 Y') ≤ C := by
    choose b b' e using h
    obtain ⟨A, m, -, s⟩ := r.heights pos b t (.of_forall fun j => dv _ (by linarith [e j, ht_nonneg (b' j)]))
    obtain ⟨B, m', -, s'⟩ := r'.heights pos b' t (.of_forall fun j => dv _ (by linarith [e j, ht_nonneg (b j)]))
    exact (add_le_add (le m) (le m')).trans (le_of_tendsto_of_tendsto' (s.add s') t fun j => (add_div ..).ge.trans (dv _ (e j)))
  let B : Class K :=
    { Mem Y := (Λ.heights c 𝒱 Y).Nonempty
      top := ⟨0, _, .top, by simp⟩
      inf := fun ⟨_, _, r, b, t⟩ ⟨_, _, r', b', t'⟩ => ((r.inf r').heights pos (fun j => Bdl.inf (b j) (b' j)) (t.add t')
        (.of_forall fun j => (dv _ (ht_inf_le (b j) (b' j))).trans (add_div ..).le)).imp fun _ => And.left
      map := fun ⟨_, _, r, b, t⟩ => ((r.map _).heights pos (fun j => Bdl.map (b j)) t (.of_forall fun j => dv _ (ht_map_le _ (b j)))).imp fun _ => And.left
      comap := fun ⟨_, _, r, b, t⟩ =>
        ((r.comap _).heights pos (fun j => Bdl.comap (b j)) t (.of_forall fun j => dv _ (ht_comap_le _ (b j)))).imp fun _ => And.left }
  have trk {ι : Type} [Finite ι] {X} {Y : K.Sub ι} (r : Λ.Rep 𝒰 (fun n => n) X Y) : Tendsto (fun n => rk (X n)) 𝒰 (𝓝 (rk Y)) := by
    simpa [dist_eq_rk] using r.tendsto_dist .bot tendsto_id
  have hv' {ι : Type} [Finite ι] D {X} {Y : K.Sub ι} (r : Λ.Rep 𝒰 (fun n => n) X Y) := hv D Y (u := fun n => n) tendsto_id r
  let deg : Degrees K :=
    { divisors := 𝒟, Bdl := B, ht Y := sInf (Λ.heights c 𝒱 Y), vol := v
      dense := Metric.dense_iff.2 fun Y ε e => by
        obtain ⟨X, p, rfl⟩ := Λ.surjective Y
        obtain ⟨Z, C, q, h⟩ := dense p _ (half_pos e)
        exact ⟨_, (le_of_tendsto (Λ.tendsto_dist q p) (h.mono fun _ h => h.2.1)).trans_lt (half_lt_self e),
          ((key (C := C) (Λ.rep_lim q)).2 fun ε e => h.mono fun n h => ⟨_, h.1, by simpa using e.le, by linarith [h.2.2]⟩).1⟩
      closed C := isClosed_of_closure_subset fun Y h => (rep Y).elim fun X r => (key r).2 fun ε e => by
        obtain ⟨Y', m, d⟩ := Metric.mem_closure_iff.1 h _ (half_pos e)
        obtain ⟨X', r'⟩ := rep Y'
        filter_upwards [(key r').1 m _ (half_pos e), (r.tendsto_dist r' tendsto_id).eventually_le_const d] with n ⟨Z, b, _, _⟩ _
        exact ⟨Z, b, by linarith [dist_triangle_right Z (X n) (X' n)], by linarith⟩
      ht_nonneg h := low (best h)
      ht_top := (le ⟨_, .top, by simp⟩).antisymm (low (best B.top))
      ht_prod {ι κ _ _ X Y} h h' := le_antisymm (by
        obtain ⟨Z, r, b, t⟩ := best h; obtain ⟨Z', r', b', t'⟩ := best h'
        exact le ⟨fun j => (Z j).prod (Z' j), (r.comap _).inf (r'.comap _), fun j => Bdl.prod (b j) (b' j),
          by simpa only [ht_prod (b _) (b' _), add_div] using t.add t'⟩) (by
        obtain ⟨Z, r, b, t⟩ := best (B.prod h h')
        have := split (r.map .fst) ((r.inf (Rep.bot.comap .fst)).map .snd) t fun j => by
          have k := Bdl.inf (b j) (Bdl.comap (f := .fst) Bdl.bot)
          exact ⟨Bdl.map (b j), Bdl.map k, by linarith [ht_exact .fst (b j), ht_map_le .snd k]⟩
        simpa [comap_fst, ← Lin.Sub.prod_inf] using this)
      continuous_vol {ι _} D := by
        obtain ⟨V, hV⟩ := Finite.exists_le fun i => D i ⊔ -D i
        refine (LipschitzWith.of_le_add_mul' (𝒟.degree V) fun Y Y' => ?_).continuous
        obtain ⟨X, r⟩ := rep Y; obtain ⟨X', r'⟩ := rep Y'
        refine le_of_tendsto_of_tendsto' (hv' D r) ((hv' D r').add ((td V).mul (r.tendsto_dist r' tendsto_id))) fun n => ?_
        linear_combination dv n <| le_of_abs_le <|
          abs_vol_sub_le (D := fun i => t n (D i)) (fun i => by simpa only [tsup, map_neg, abs] using mono n (hV i)) (X n) (X' n)
      vol_bot D := tendsto_nhds_unique (hv' D .bot) (by simp [vol_bot])
      vol_zero Y := (rep Y).elim fun X r => tendsto_nhds_unique (hv' _ r) (by simp)
      vol_add D E Y := (rep Y).elim fun X r => tendsto_nhds_unique (hv' _ r) <| by
        simpa only [map_add, vol_add_const, add_div, mul_div_assoc] using (hv' D r).add ((trk r).mul (td E))
      vol_prod D E Y Y' := by
        obtain ⟨X, r⟩ := rep Y; obtain ⟨X', r'⟩ := rep Y'
        refine tendsto_nhds_unique (hv' _ ((r.comap _).inf (r'.comap _))) (((hv' D r).add (hv' E r')).congr fun n => ?_)
        rw [← add_div, ← vol_prod]; congr 2; ext1 (_ | _) <;> rfl
      vol_diagonal D E := tendsto_nhds_unique (hv' _ (Rep.bot.comap _)) <| (td _).congr fun n => by
        rw [tinf]; refine congrArg (· / c n) ((Degrees.vol_diagonal ..).symm.trans ?_); congr 1; ext1 (_ | _) <;> rfl
      exact {ι κ _ _ f D E X} i h := by
        obtain ⟨Z, r, b, s⟩ := best h
        have k j := Bdl.inf (b j) (Bdl.comap (f := f) Bdl.bot)
        have r₁ := r.inf (Rep.bot.comap f)
        obtain ⟨A, m, -, s₁⟩ := r₁.heights pos k s (.of_forall fun j => dv _ (ht_inf_neutral (b j) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))))
        obtain ⟨B, m', -, s₂⟩ := (r.map f).heights pos (fun j => Bdl.map (b j)) s (.of_forall fun j => dv _ (ht_map_le _ (b j)))
        have := le_of_tendsto_of_tendsto' ((hv D _ snd r).sub s) (((hv D _ snd r₁).sub s₁).add ((hv E _ snd (r.map f)).sub s₂)) fun j => by
          linear_combination dv j.2 (Degrees.exact (f := f) (D := fun i => t j.2 (D i)) (E := fun i => t j.2 (E i))
            (fun k x h => i k x fun i l => h i (mono _ l)) (b j))
        linarith [le m, le m'] }
  exact ⟨deg, ⟨pos, Λ.Rep 𝒰 fun n => n, .top, .inf, (.map ·), (.comap ·), .congr, rep, trk, key, t, tsup, ext _ _, ex, td, hv'⟩, Λ.rep_lim⟩

end UltraOn

variable [∀ n, Degrees (L n)] (pos : ∀ n, 0 < c n)

variable (𝒰 L) in
def tameFamilies : Families L where
  Mem := Tame 𝒰 c
  top := .of_ht_le (C := 0) (by simp)
  inf h h' ε e := by
    obtain ⟨A, h⟩ := h _ (half_pos e); obtain ⟨B, h'⟩ := h' _ (half_pos e)
    refine ⟨A + B, ?_⟩
    filter_upwards [h, h'] with n ⟨Z, b, _, h⟩ ⟨Z', b', _, h'⟩
    exact ⟨_, Bdl.inf b b', (dist_inf_inf ..).trans (by linarith), by
      linear_combination div_le_div_of_nonneg_right (ht_inf_le b b') (pos n).le + h + h'⟩
  map h ε e := (h ε e).imp fun _ h => h.mono fun n ⟨_, b, d, h⟩ =>
    ⟨_, Bdl.map b, (dist_map_le ..).trans d, (div_le_div_of_nonneg_right (ht_map_le _ b) (pos n).le).trans h⟩
  comap h ε e := (h ε e).imp fun _ h => h.mono fun n ⟨_, b, d, h⟩ =>
    ⟨_, Bdl.comap b, (dist_comap_le ..).trans d, (div_le_div_of_nonneg_right (ht_comap_le _ b) (pos n).le).trans h⟩

theorem closed_tameFamilies : (tameFamilies 𝒰 L pos).Closed 𝒰 :=
  Families.closed_of_approx fun _ h => Tame.of_near (by simpa only [dist_comm, tameFamilies] using h)

variable (𝒰 L) in
include pos in
protected theorem Limit.exists : ∃ (K : Lin) (_ : Ranked K) (_ : Degrees K) (Λ : Limit 𝒰 L c K),
    (∀ {ι : Type} [Finite ι] {X : ∀ n, (L n).Sub ι}, Tame 𝒰 c X → ∃ Y, Λ.To X Y) ∧ (Unbounded (𝒰 : Filter I) → Complete K) := by
  obtain ⟨K, _, ⟨Λ⟩⟩ := UltraOn.existsModel 𝒰 (tameFamilies 𝒰 L pos)
  obtain ⟨_, Γ, h⟩ := Λ.exists_limit pos fun {ι _ X} h ε e => by
    obtain ⟨C, h⟩ := h ε e
    obtain ⟨Z, h⟩ := Filter.skolem.1 h
    exact ⟨Z, C, Tame.of_ht_le (h.mono fun _ h => ⟨h.1, h.2.2⟩), h⟩
  exact ⟨K, _, _, Γ, fun t => ⟨_, h t⟩, fun _ => Λ.complete (closed_tameFamilies pos)⟩

end GaussianFoundations
end
end

-- Limit/LimitModel.lean
section
noncomputable section
namespace GaussianFoundations.EquivariantLimit
end GaussianFoundations.EquivariantLimit
section
open GaussianFoundations GaussianFoundations.EquivariantLimit
open Filter Topology Lin.Sub Equiv
variable {I ι κ : Type} [Finite ι] [Finite κ] {𝒰 : Ultrafilter I} {L : I → Lin} {c : I → ℝ} {K : Lin} {S : Set Site}

variable (𝒰 L) in
protected theorem GaussianFoundations.EquivariantLimit.existsModel [∀ n, Sited (L n)] [∀ n, Degrees (L n)] [∀ n, Invariant (L n)] (pos : ∀ n, 0 < c n) :
    ∃ (K : Lin) (_ : Sited K) (_ : Degrees K), Nonempty (EquivariantLimit 𝒰 L c K) ∧ (Unbounded (𝒰 : Filter I) → Complete K) := by
  have := Families.hasSites_inf (P := tameFamilies 𝒰 L pos) fun g _ h => Tame.perm h fun _ => g
  obtain ⟨K, _, Λ, _⟩ := UltraOn.exists_sited 𝒰 (tameFamilies 𝒰 L pos ⊓ .supported L)
  obtain ⟨_, Γ, h⟩ := Λ.exists_limit pos fun {ι _ X} ⟨h, S, s, o⟩ ε e => by
    obtain ⟨C, h⟩ := h ε e
    obtain ⟨Z, h⟩ := Filter.skolem.1 h
    obtain ⟨g, A, f, a, -, z⟩ := Limit.exists_gather s fun n => on_univ (Z n)
    refine ⟨_, C, ⟨(Tame.of_ht_le (h.mono fun _ h => ⟨h.1, h.2.2⟩)).perm g, A, a, z⟩, h.mono fun n ⟨b, h⟩ => ?_⟩
    rw [← On.fixed (o n) (f n)]; simpa [ht_perm, b] using h
  refine ⟨K, _, _, ⟨Γ, fun g X Y t => ?_, fun Y => ?_, fun s o t => ⟨_, h ⟨t, _, s, o⟩⟩⟩,
    fun _ => Λ.complete (Families.Closed.inf (closed_tameFamilies pos) Families.closed_supported)⟩
  · obtain ⟨Z, p, rfl⟩ := Λ.surjective Y
    rw [← Λ.lim_perm g p]; exact (h (Families.perm_mem _ g p)).congr_dist (by simpa using t.dist_zero (h p))
  · obtain ⟨Z, p, rfl⟩ := Λ.surjective Y
    exact ⟨Z, p.2.imp fun _ => .intro (h p)⟩

variable [∀ n, Tensor (L n)] [∀ n, Degrees (L n)] [∀ n, Invariant (L n)]

theorem GaussianFoundations.Limit.exists_room [Sited K] {X' X : K.Sub ι} {Y' Y : K.Sub κ} (x' : On S X') (x : On S X) (y' : On Sᶜ Y') (y : On Sᶜ Y) :
    ∃ A B F : Set Site, On A X' ∧ On A X ∧ On B Y' ∧ On B Y ∧ A ⊆ F ∧ B ⊆ Fᶜ ∧ (F \ A).Infinite ∧ (Fᶜ \ B).Infinite := by
  obtain ⟨T, t, a', a, b', b⟩ := Site.exists_large ((eventually_on X').and <| (eventually_on X).and <| (eventually_on Y').and (eventually_on Y))
  obtain ⟨F, f, i, d⟩ := Limit.exists_infinite t
  obtain ⟨G, -, j, e⟩ := Limit.exists_infinite (t.union f)
  exact ⟨_, _, S ∩ T ∪ F, On.inter x' a', On.inter x a, On.inter y' b', On.inter y b, by grind, by grind, i.mono (by grind), j.mono (by grind)⟩

variable [∀ n, PreModel₂ (L n)]

abbrev GaussianFoundations.EquivariantLimit.world [Sited K] [Degrees K] [Complete K] (Λ : EquivariantLimit 𝒰 L c K) [Λ.Diagonal] : World K where
  toInvariant := Λ.invariant
  exists_packing ι _ _ := (Λ.strict_packing fun _ => PreModel₂.exists_packing ι).imp fun _ h => ⟨h.1, Λ.strict_le h.2⟩
  rk_tens {ι κ _ _ S A B} x y := by
    obtain ⟨_, _, F, -, x, -, y, l, l', i, j⟩ := Limit.exists_room x x y y
    obtain ⟨X, h⟩ := Λ.exists_to A; obtain ⟨Y, k⟩ := Λ.exists_to B
    obtain ⟨_, h, x⟩ := Λ.exists_move h x l i; obtain ⟨_, k, y⟩ := Λ.exists_move k y l' j
    exact tendsto_nhds_unique ((h.tens k).tendsto_rk.congr fun n => Tensor.rk_tens (x n) (y n)) (h.tendsto_rk.mul k.tendsto_rk)
  deg_tens {ι κ _ _} D E {S A B} x y a b := by
    obtain ⟨_, _, F, -, x, -, y, l, l', i, j⟩ := Limit.exists_room x x y y
    obtain ⟨X, h, x⟩ := Λ.exists_best_on a x l i; obtain ⟨Y, k, y⟩ := Λ.exists_best_on b y l' j
    have t := h.span h k k x x y y (by simp) (by simp)
    simp only [sup_idem] at t
    refine tendsto_nhds_unique (t.tendsto_deg _) ?_
    simpa only [map_add, fun n => PreModel₂.deg_tens (fun i => Λ.term n (D i)) (fun i => Λ.term n (E i)) (x n) (y n) (h.bdl n) (k.bdl n), add_div, mul_div_assoc] using (k.lim.tendsto_rk.mul (h.tendsto_deg D)).add (h.lim.tendsto_rk.mul (k.tendsto_deg E))
  slopes_tens {ι κ _ _} D E {S A' A B' B} x' x y' y a' a b' b lA lB := by
    intro F
    obtain ⟨_, _, T, x', x, y', y, l, l', i, j⟩ := Limit.exists_room x' x y' y
    obtain ⟨X', X, h', h, lX, x', x⟩ := Λ.exists_recovering a' a lA x' x l i
    obtain ⟨Y', Y, k', k, lY, y', y⟩ := Λ.exists_recovering b' b lB y' y l' j
    have t {X Y} {A : K.Sub ι} {B : K.Sub κ} (h : Λ.Best X A) (k : Λ.Best Y B) (x : ∀ n, On T (X n)) (y : ∀ n, On Tᶜ (Y n)) :
        Λ.Best (fun n => (X n).tens (Y n)) (A.tens B) := by simpa using h.span h k k x x y y (by simp) (by simp)
    have s := h'.span h k' k x' x y' y lX lY
    have key n := PreModel₂.slopes_tens (fun i => Λ.term n (D i)) (fun i => Λ.term n (E i)) (x' n) (x n) (y' n) (y n)
      (h'.bdl n) (h.bdl n) (k'.bdl n) (k.bdl n) (lX n) (lY n)
    simp only [← map_add] at key
    refine ⟨tendsto_nhds_unique (s.tendsto_deg F) (((((t h' k x' y).tendsto_deg F).add ((t h k' x y').tendsto_deg F)).sub
      ((t h' k' x' y').tendsto_deg F)).congr fun n => by linear_combination -(key n).1 / c n), fun a b p q Z z l l' => ?_⟩
    refine le_of_forall_pos_le_add fun ε e => ?_
    obtain ⟨δ, d, _⟩ := exists_pos_mul_lt e (rk B - rk B' + (rk A - rk A'))
    refine (s.slopesNear (t h k x y) (a := a + b) (fun n => sup_le (tens_mono (lX n) le_rfl) (tens_mono le_rfl (lY n)))
      (((k.lim.tendsto_rk.sub k'.lim.tendsto_rk).add (h.lim.tendsto_rk.sub h'.lim.tendsto_rk)).mul_const δ) ?_ Z z l l').trans (by linarith)
    filter_upwards [Λ.eventually_slopesNear h' h.lim (D := D) (a := a) (by simpa [SlopesNear, SlopesLe] using p) d,
      Λ.eventually_slopesNear k' k.lim (D := E) (a := b) (by simpa [SlopesNear, SlopesLe] using q) d] with n p q
    convert (key n).2 _ _ _ _ p q using 1 <;> ring

variable (𝒰 L) in
theorem GaussianFoundations.EquivariantLimit.exists_equivariantLimit [u : Unbounded (𝒰 : Filter I)] (pos : ∀ n, 0 < c n) : ∃ (K : Lin) (_ : World K), Nonempty (EquivariantLimit 𝒰 L c K) := by
  obtain ⟨K, _, _, ⟨Λ⟩, h⟩ := EquivariantLimit.existsModel 𝒰 L pos
  have := h u
  have : Λ.Diagonal := ⟨u⟩
  exact ⟨K, Λ.world, ⟨Λ⟩⟩

end
end
end

-- CodesAndCurves/EmbeddingLimits.lean
section
noncomputable section
namespace GaussianFoundations.Probe
open Filter Topology Lin.Sub
variable {𝒰 : Ultrafilter ℕ} {K : ℕ → Lin} [∀ n, World (K n)] {K' L' : Lin} [World K'] [World L'] (Λ' : ModelUltralimit 𝒰 K (fun _ => 1) K')

theorem exists_emb_limit {L : ℕ → Lin} [∀ n, World (L n)] {c : ℕ → ℝ} {k : ℝ} (Λ : ModelUltralimit 𝒰 L c L') (ψ : ∀ n, Emb (L n) (K n)) (k0 : 0 ≤ k)
    (h : ∀ n {ι : Type} [Finite ι] {X : (L n).Sub ι}, Bdl X → Bdl (ψ n X) ∧ ht (ψ n X) ≤ k * ht X) (lim : Tendsto (k * c ·) 𝒰 (𝓝 0)) :
    ∃ ψ' : Emb L' K', ∀ {ι : Type} [Finite ι] (Y : L'.Sub ι), Neutral (ψ' Y) ∧ ∀ {X}, Λ.To X Y → Λ'.To (fun n => ψ n (X n)) (ψ' Y) := by
  have ex (ι : Type) [Finite ι] (Y : L'.Sub ι) : ∃ Y', Neutral Y' ∧ ∀ {X}, Λ.To X Y → Λ'.To (fun n => ψ n (X n)) Y' := by
    obtain ⟨X, x⟩ := Λ.exists_to Y
    have low ε (e : ε > 0) : ∀ᶠ n in 𝒰, ∃ B, Bdl B ∧ dist B (ψ n (X n)) ≤ ε ∧ ht B / 1 ≤ 0 + ε := by
      obtain ⟨C, H⟩ := x.tame ε e
      filter_upwards [H, (lim.mul_const C).eventually_le_const (u := ε) (by simpa)] with n ⟨B, b, d, l⟩ small
      exact ⟨ψ n B, (h n b).1, by simpa, by linarith [(h n b).2, mul_le_mul_of_nonneg_left ((div_le_iff₀ (Λ.pos n)).1 l) k0]⟩
    obtain ⟨Y', y⟩ := Λ'.exists_lim fun ε e => ⟨_, low ε e⟩
    exact ⟨Y', neutral_iff_le.2 ((Λ'.ht_le_iff y).2 low), fun x' => y.congr_dist (by simpa using x'.dist_zero x)⟩
  choose f n t using ex
  have rep {ι : Type} [Finite ι] (Y : L'.Sub ι) := (Λ.exists_to Y).choose_spec
  refine ⟨⟨.mk' (f _) (fun X Y => ?_) (fun g X => ?_) fun g X => ?_, fun X => ?_⟩, fun Y => ⟨n _ Y, t _ Y⟩⟩
  · exact (t _ _ ((rep X).inf (rep Y))).unique (by simpa using (t _ _ (rep X)).inf (t _ _ (rep Y)))
  · exact (t _ _ ((rep X).map g)).unique (by simpa using (t _ _ (rep X)).map g)
  · exact (t _ _ ((rep X).comap g)).unique (by simpa using (t _ _ (rep X)).comap g)
  · exact tendsto_nhds_unique (t _ _ (rep X)).tendsto_rk (by simpa using (rep X).tendsto_rk)

theorem exists_ext_limit {L : Lin} [World L] (χ : ∀ n, Ext L (K n)) (keeps : ∀ n, (χ n).Keeps) :
    ∃ φ : Ext L K', φ.Keeps ∧ ∀ {ι : Type} [Finite ι] (X : L.Sub ι), Λ'.To (fun n => χ n X) (φ X) := by
  have ex (ι : Type) [Finite ι] (X : L.Sub ι) : ∃ Y, Λ'.To (fun n => χ n X) Y := Λ'.exists_lim fun ε e => by
    obtain ⟨B, b, d⟩ := (Degrees.dense (L := L)).exists_dist_lt X e
    exact ⟨ht B, .of_forall fun n => ⟨χ n B, (χ n).bdl_iff.2 b, by simpa [dist_comm] using d.le, by simp [(χ n).ht_eq b]⟩⟩
  choose φ t using ex
  choose d e using fun V => Λ'.exists_div (fun n => (χ n).div V) (C := ddeg |V|) (.of_forall fun n => by
    rw [abs, ← map_neg, ← Ext.div_sup, Ext.divisorDegree_div, div_one]; rfl)
  have bound {ι : Type} [Finite ι] {D w a m} {R' R : L.Sub ι} (a0 : 0 ≤ a) (h : Limit.Bound D w a R' R m) :
      Limit.Bound (fun i => d (D i)) w a (φ _ R') (φ _ R) m := fun Y b => by
    obtain ⟨X, x⟩ := Λ'.exists_best b
    exact le_of_tendsto_of_tendsto' ((x.tendsto_deg fun i => d (D i)).add (x.lim.tendsto_rk.const_mul w))
      ((((x.lim.tendsto_excess₂ (t _ R)).add ((t _ R').tendsto_excess₂ x.lim)).const_mul a).const_add m)
      fun n => by simpa [e] using keeps n a0 h _ (x.bdl n)
  have key {ι : Type} [Finite ι] {X : L.Sub ι} {C} : Bdl (φ _ X) ∧ ht (φ _ X) ≤ C ↔ Bdl X ∧ ht X ≤ C := by
    refine ⟨fun h => bdl_and_height_le_of_approximation fun ε e => ?_, fun h => (t _ X).ht_le (by simp [Ext.bdl_iff, Ext.ht_eq, h])⟩
    by_contra! n
    have := (ht_nonneg h.1).trans h.2
    have := bound (D := 0) (w := 0) (a := (C + ε) / ε) (m := -(C + ε)) (R' := X) (R := X) (by positivity) (fun Y b => by
      rw [← dist_eq_excess_add_excess, deg_zero]
      obtain l | l := le_total (dist Y X) ε
      · linarith [n Y b l, show 0 ≤ (C + ε) / ε * dist Y X by positivity]
      · linarith [ht_nonneg b, div_mul_cancel₀ (C + ε) e.ne', show (C + ε) / ε * ε ≤ (C + ε) / ε * dist Y X by gcongr]) _ h.1
    have z : d 0 = 0 := Λ'.div_ext (by simp [*])
    simp [z] at this; linarith [h.2]
  exact ⟨{
    toHom := .mk' (φ _) (fun X Y => (t ..).unique (by simpa using (t _ X).inf (t _ Y))) (fun f X => (t ..).unique (by simpa using (t _ X).map f))
      fun f X => (t ..).unique (by simpa using (t _ X).comap f)
    rk_eq X := tendsto_nhds_unique (t _ X).tendsto_rk (by simp)
    bdl_iff := ⟨fun h => (key.1 ⟨h, le_rfl⟩).1, fun h => (key.2 ⟨h, le_rfl⟩).1⟩
    ht_eq h := have k := key.2 ⟨h, le_rfl⟩; k.2.antisymm (key.1 ⟨k.1, le_rfl⟩).2
    div := ⟨⟨d, fun _ _ => Λ'.div_ext (by simp [e])⟩, fun _ _ => Λ'.div_ext (by simp [e])⟩
    div_sup _ _ := Λ'.div_ext (by simp [e, Ext.div_sup])
    divisorDegree_div V := tendsto_nhds_unique (Λ'.tendsto_divisorDegree _) (by simp [e, Ext.divisorDegree_div])
    vol_eq D X := tendsto_nhds_unique ((t _ X).tendsto_vol _) (by simp [e, Ext.vol_eq])
    map_perm g X := (t ..).unique (by simp only [Ext.map_perm]; exact Λ'.to_perm g (t _ X)) }, fun _ _ _ _ _ _ _ _ => bound, t _⟩

end GaussianFoundations.Probe
end
end

-- CodesAndCurves/PrimeEquidistribution.lean
section
noncomputable section
namespace GaussianFoundations.Primes
open Filter Topology Set
variable {Z : Flow} (π : Primes Z)

def weight (p : π.P) : ℝ := Z.pos (π.cls p) / Z.exp (π.cls p)

theorem weight_pos (p) : 0 < π.weight p := div_pos (π.pos_pos p) (Z.exp_pos _)

theorem finite_pos_le (a : ℝ) : {p | Z.pos (π.cls p) ≤ a}.Finite := by simpa using π.tendsto_pos.eventually_gt_atTop a

theorem eventually_large {Q : π.P → Prop} (h : ∀ᶠ p in cofinite, Q p) (r : ℝ) :
    ∀ᶠ z in comap Z.pos atTop, ∀ p, dist (π.cls p) z ≤ r → Q p := by
  have := (eventually_cofinite.1 h).eventually_all.2 fun p _ => eventually_gt_atTop (Z.pos (π.cls p) + r)
  filter_upwards [tendsto_comap.eventually this] with z hz p hp
  by_contra n
  linarith [hz p n, (abs_le.1 ((Z.abs_pos_sub_le _ _).trans hp)).1]

theorem exists_window {r : ℝ} (hr : 0 < r) : ∃ c > 0, ∀ᶠ z in comap Z.pos atTop,
    ∃ s : Finset π.P, (∀ p ∈ s, dist (π.cls p) z ≤ r) ∧ c ≤ ∑ p ∈ s, π.weight p := by
  let f (z : Z) := max 0 (r - dist z 1)
  have fc : Continuous f := by fun_prop
  have f0 z (h : r < dist z 1) : f z = 0 := max_eq_left (by linarith)
  have fs : HasCompactSupport f := .intro (isCompact_closedBall 1 r) fun z h => f0 z (by simpa using h)
  have fp : 0 < ∫ z, f z := fc.integral_pos_of_hasCompactSupport_nonneg_nonzero fs (fun _ => le_max_left ..) (x := 1) (by simpa [f])
  refine ⟨(∫ z, f z) / 2 / r, by positivity, ?_⟩
  filter_upwards [(π.equidistributed f fc fs).eventually_const_le (half_lt_self fp)] with z hz
  have fin : {p | dist (π.cls p) z ≤ r}.Finite := (π.finite_pos_le (Z.pos z + r)).subset fun p hp => by
    have := (abs_le.1 ((Z.abs_pos_sub_le _ _).trans hp)).2
    change Z.pos _ ≤ _; linarith
  refine ⟨fin.toFinset, by simp, ?_⟩
  rw [tsum_eq_sum (s := fin.toFinset) fun p hp => by rw [f0 _ (by rw [← dist_mul_right _ _ z]; simpa using hp), mul_zero]] at hz
  rw [div_le_iff₀ hr, Finset.sum_mul]
  exact hz.trans (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (by simp [f, hr.le]) (π.weight_pos p).le)

end GaussianFoundations.Primes
end
end

-- CodesAndCurves/Growth/Count.lean
section
noncomputable section
namespace GaussianFoundations.Probe.Growth
open Finset Lin.Sub
variable {L : Lin} [Tensor L] {α κ : Type*}

theorem excess_finsetSup_le_sum₄ (s : Finset α) (X : α → L.Sub Unit) (A : L.Sub Unit) : exc (s.sup X) A ≤ ∑ i ∈ s, exc (X i) A := by
  induction s using Finset.cons_induction with
  | empty => exact (excess_eq_zero₂.2 bot_le).le
  | cons i s n h => rw [sup_cons, sum_cons]; linarith [excess_sup_le₂ (X i) (s.sup X) A]

theorem excess_finsetInf_le_sum₇ (s : Finset α) (X : L.Sub Unit) (K : α → L.Sub Unit) : exc X (s.inf K) ≤ ∑ i ∈ s, exc X (K i) := by
  induction s using Finset.cons_induction with
  | empty => exact (excess_eq_zero₂.2 le_top).le
  | cons i s n h => rw [inf_cons, sum_cons]; linarith [excess_inf_le₂ X (K i) (s.inf K)]

theorem excess_inf_sup_eq_mul₄ {S : Set Site} {X A Y B : L.Sub Unit} (hX : On S X) (hA : On S A) (hY : On Sᶜ Y) (hB : On Sᶜ B) :
    exc (X ⊓ Y) (A ⊔ B) = exc X A * exc Y B := by
  have e : X ⊓ Y ⊔ (A ⊔ B) = B ⊔ X ⊓ (Y ⊔ B) ⊔ A := by rw [Indep.inf_sup (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left]))))))))]; order
  have h := isProduct_inf.excess_layer₂ (a := X) (a' := A) (b := Y ⊔ B) (b' := B) (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) le_sup_right
  rw [top_inf_eq, ← sup_inf_assoc_of_le A le_sup_right, excess_eq_rank_sub_rank_inf₂] at h
  rw [exc, e, show B ⊔ X ⊓ (Y ⊔ B) ⊔ A = B ⊔ X ⊓ (Y ⊔ B) ⊔ (B ⊔ A) by order, sup_comm A, ← exc, excess_eq_rank_sub_rank_inf₂, exc.eq_1 Y, ← h]
  congr 2; order

variable {S : κ → Set Site} (hS : Pairwise fun k l => Disjoint (S k) (S l)) {s : Finset κ} {X Y : κ → L.Sub Unit} {k : κ}
include hS

theorem on_others (hX : ∀ k, On (S k) (X k)) (n : k ∉ s) : ∀ l ∈ s, On (S k)ᶜ (X l) :=
  fun l m => On.compl (hX l) (hS (ne_of_mem_of_not_mem m n).symm)

theorem atLeast_cons (hX : ∀ k, On (S k) (X k)) (n : k ∉ s) (j : ℕ) :
    atLeast (cons k s n) X (j + 1) = (X k ⊔ atLeast s X (j + 1)) ⊓ atLeast s X j := by
  classical
  rw [cons_eq_insert, atLeast_insert_indep n fun l m => (On.indep_compl (hX k) (on_others hS hX n l m)).symm, sup_comm (X k),
    sup_inf_assoc_of_le _ (atLeast_antitone s X j.le_succ), inf_comm]

variable (hX : ∀ k, On (S k) (X k)) (hY : ∀ k, On (S k) (Y k)) (s : Finset κ)
include hX hY

theorem exc_finset_inf_sup_eq_prod : exc (s.inf X) (s.sup Y) = ∏ k ∈ s, exc (X k) (Y k) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons k s n h =>
    rw [inf_cons, sup_cons, prod_cons, ← h]
    exact excess_inf_sup_eq_mul₄ (hX k) (hY k) (Class.finsetInf _ (on_others hS hX n)) (Class.finsetSup _ (on_others hS hY n))

theorem exc_atLeast_sup_le_choose_mul_pow {η : ℝ} (h : ∀ k ∈ s, exc (X k) (Y k) ≤ η) (r : ℕ) :
    exc (atLeast s X r) (s.sup Y) ≤ (#s).choose r * η ^ r := by
  rw [← card_powersetCard, ← nsmul_eq_mul]
  refine (excess_finsetSup_le_sum₄ ..).trans (sum_le_card_nsmul _ _ _ fun t m => ?_)
  obtain ⟨l, rfl⟩ := mem_powersetCard.1 m
  refine (excess_mono₃ le_rfl (sup_mono l)).trans ?_
  rw [exc_finset_inf_sup_eq_prod hS hX hY, ← prod_const]
  gcongr with k m
  exacts [fun _ _ => exc_nonneg .., h k (l m)]

theorem pow_mul_exc_atLeast_le_prod {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (j : ℕ) :
    x ^ j * exc (s.inf X) (atLeast s Y j) ≤ x * ∏ k ∈ s, (exc (X k) (Y k) + x) := by
  have zero (s : Finset κ) : x ^ 0 * exc (s.inf X) (atLeast s Y 0) ≤ x * ∏ k ∈ s, (exc (X k) (Y k) + x) := by
    rw [atLeast_zero, excess_eq_zero₂.2 le_top, mul_zero]
    exact mul_nonneg h0 (prod_nonneg fun _ _ => add_nonneg (exc_nonneg ..) h0)
  induction s using Finset.cons_induction generalizing j with
  | empty =>
    obtain _ | j := j
    exacts [zero _, by simpa using pow_le_of_le_one h0 h1 j.succ_ne_zero]
  | cons k s n h =>
    obtain _ | j := j
    · exact zero _
    have e := (excess_inf_le₂ (X k ⊓ s.inf X) (Y k ⊔ atLeast s Y (j + 1)) (atLeast s Y j)).trans <| add_le_add
      (excess_inf_sup_eq_mul₄ (hX k) (hY k) (Class.finsetInf _ (on_others hS hX n)) (Class.atLeast _ (on_others hS hY n))).le
      (excess_mono₃ inf_le_right le_rfl)
    rw [inf_cons, prod_cons, atLeast_cons hS hY]
    linear_combination mul_le_mul_of_nonneg_left e (pow_nonneg h0 (j + 1)) + mul_le_mul_of_nonneg_left (h j) h0 +
      mul_le_mul_of_nonneg_left (h (j + 1)) (exc_nonneg (X k) (Y k))

theorem excess_atLeast_le {x γ θ : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) (hθ : 0 ≤ θ) (h : ∀ k ∈ s, exc (X k) (Y k) ≤ γ) :
    exc (s.inf X) (atLeast s Y ⌈θ * #s⌉₊) ≤ (x ^ (-θ) * (γ + x)) ^ #s := by
  have a : x ^ (θ * #s + 1) ≤ x ^ ⌈θ * #s⌉₊ := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge h0 h1 (Nat.ceil_lt_add_one (by positivity)).le
  have b : ∏ k ∈ s, (exc (X k) (Y k) + x) ≤ (γ + x) ^ #s := by
    rw [← prod_const]; gcongr with k m
    exacts [fun _ _ => add_nonneg (exc_nonneg ..) h0.le, h k m]
  have c := (mul_le_mul_of_nonneg_right a (exc_nonneg ..)).trans (pow_mul_exc_atLeast_le_prod hS hX hY s h0.le h1 _)
  rw [Real.rpow_add_one h0.ne', Real.rpow_mul_natCast h0.le, mul_comm _ x, mul_assoc] at c
  rw [mul_pow, Real.rpow_neg h0.le, inv_pow, le_inv_mul_iff₀ (by positivity)]
  exact (le_of_mul_le_mul_left c h0).trans b

end GaussianFoundations.Probe.Growth
end
end

