import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28P757Part1Reserve.V011

/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
-/
/- Explicit proof references from cadamcat/tate-shafarevich-finiteness-lean4
   at 7f684fc5d47bc2c0db67b59a84d9485c237994bf, adapted to the pinned declarations. -/

-- OAI.NumberTheory.EllipticRank.XTR.Tape
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR
open NSA Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog

abbrev Bit := fixed Bool

abbrev Packet (U : Obj.{0}) := (Arr U Bit)
abbrev Tape (U R : Obj.{0}) := Arr R (Packet U)

abbrev Lane (I : Obj.{0}) (n : (fixed Nat)) := Arr (HFin n) (ProdObj (Packet I) Bit)

abbrev Menu (U : Obj.{0}) := HFinset (HPerm (Packet U))

variable {U : Obj.{0}}


def sew (g : HPerm U) : HPerm (Packet U) :=
  Prog.read ((ρ : ((_ : PUnit.{1}) × (Type))) × (ρ.2 ≃ ρ.2)) (fun ρ => (ρ.1.2 → Bool) ≃ (ρ.1.2 → Bool)) (fun ρ => Equiv.arrowCongr ρ.2 (Equiv.refl Bool)) (push _ _ (HPerm U) (push _ _ (fixed (Type 0)) empty U) g) (HPerm (Packet U)) (by
    obtain ⟨j, aU, hU⟩ := exists_rep_hy U
    obtain ⟨r1, ag, hg⟩ := (rep_equiv hU hU).exists_rep g
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r1.stage)) (hU.reidx r1)) hg) (rep_equiv ((rep_arr (hU.reidx r1) (rep_std r1.stage Bool))) ((rep_arr (hU.reidx r1) (rep_std r1.stage Bool)))))

set_option maxHeartbeats 1500000 in
theorem rep_sew {j : Stage}
    {U : Obj.{0}} {aU : (i : Sample) → Type} (hU : Rep j U aU)
    {g : HPerm U} {ag : (i : Sample) → (aU i) ≃ (aU i)} (hg : Rep j g ag) :
    Rep j (sew g) (fun i => Equiv.arrowCongr (ag i) (Equiv.refl Bool)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hU) hg)

def align {R : Obj.{0}} (g : HPerm (Packet U)) : HPerm (Tape U R) :=
  Prog.read ((ρ : ((_ : ((_ : PUnit.{1}) × (Type))) × (Type))) × ((ρ.1.2 → Bool) ≃ (ρ.1.2 → Bool))) (fun ρ => (ρ.1.2 → ρ.1.1.2 → Bool) ≃ (ρ.1.2 → ρ.1.1.2 → Bool)) (fun ρ => Equiv.arrowCongr (Equiv.refl ρ.1.2) ρ.2) (push _ _ (HPerm (Packet U)) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) empty U) R) g) (HPerm (Tape U R)) (by
    obtain ⟨j, aU, hU⟩ := exists_rep_hy U
    obtain ⟨r1, aR, hR⟩ := (rep_std j (Type 0)).exists_rep R
    obtain ⟨r2, ag, hg⟩ := (rep_equiv (rep_arr (hU.reidx r1) (rep_std r1.stage Bool)) (rep_arr (hU.reidx r1) (rep_std r1.stage Bool))).exists_rep g
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r2.stage)) ((hU.reidx r1).reidx r2)) (hR.reidx r2)) hg) (rep_equiv (rep_arr (hR.reidx r2) (rep_arr ((hU.reidx r1).reidx r2) (rep_std r2.stage Bool))) (rep_arr (hR.reidx r2) (rep_arr ((hU.reidx r1).reidx r2) (rep_std r2.stage Bool)))))

set_option maxHeartbeats 1500000 in
theorem rep_align {j : Stage}
    {U : Obj.{0}} {aU : (i : Sample) → Type} (hU : Rep j U aU)
    {R : Obj.{0}} {aR : (i : Sample) → Type} (hR : Rep j R aR)
    {g : HPerm (Packet U)} {ag : (i : Sample) → ((aU i) → Bool) ≃ ((aU i) → Bool)} (hg : Rep j g ag) :
    Rep j (align (R := R) g) (fun i => Equiv.arrowCongr (Equiv.refl (aR i)) (ag i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hU) hR) hg)

def relay {n : Hy ℕ} (g : HPerm (Packet U)) : HPerm (Lane U n) :=
  Prog.read ((ρ : ((_ : ((_ : PUnit.{1}) × (Type))) × (ℕ))) × ((ρ.1.2 → Bool) ≃ (ρ.1.2 → Bool))) (fun ρ => (Fin ρ.1.2 → (ρ.1.1.2 → Bool) × Bool) ≃ (Fin ρ.1.2 → (ρ.1.1.2 → Bool) × Bool)) (fun ρ => Equiv.arrowCongr (Equiv.refl (Fin ρ.1.2)) (Equiv.prodCongr ρ.2 (Equiv.refl Bool))) (push _ _ (HPerm (Packet U)) (push _ _ (fixed ℕ) (push _ _ (fixed (Type 0)) empty U) n) g) (HPerm (Lane U n)) (by
    obtain ⟨j, aU, hU⟩ := exists_rep_hy U
    obtain ⟨r1, an, hn⟩ := (rep_std j ℕ).exists_rep n
    obtain ⟨r2, ag, hg⟩ := (rep_equiv (rep_arr (hU.reidx r1) (rep_std r1.stage Bool)) (rep_arr (hU.reidx r1) (rep_std r1.stage Bool))).exists_rep g
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r2.stage)) ((hU.reidx r1).reidx r2)) (hn.reidx r2)) hg) (rep_equiv (rep_arr (rep_hfin (hn.reidx r2)) (rep_prod (rep_arr ((hU.reidx r1).reidx r2) (rep_std r2.stage Bool)) (rep_std r2.stage Bool))) (rep_arr (rep_hfin (hn.reidx r2)) (rep_prod (rep_arr ((hU.reidx r1).reidx r2) (rep_std r2.stage Bool)) (rep_std r2.stage Bool)))))

set_option maxHeartbeats 1500000 in
theorem rep_relay {j : Stage}
    {U : Obj.{0}} {aU : (i : Sample) → Type} (hU : Rep j U aU)
    {n : Hy ℕ} {an : (i : Sample) → ℕ} (hn : Rep j n an)
    {g : HPerm (Packet U)} {ag : (i : Sample) → ((aU i) → Bool) ≃ ((aU i) → Bool)} (hg : Rep j g ag) :
    Rep j (relay (n := n) g) (fun i => Equiv.arrowCongr (Equiv.refl (Fin (an i))) (Equiv.prodCongr (ag i) (Equiv.refl Bool))) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hU) hn) hg)

def Preserves (g : HPerm (Packet U)) (s : HFinset U) : Prop :=
  ∀ x y, (∀ u ∈ s, g x u = g y u) ↔ (∀ u ∈ s, x u = y u)

def Pure (g : HPerm (Packet U)) (s : HFinset U) : Prop :=
  Preserves g s ∧
    ((∀ x u, u ∈ s → g x u = x u) ∨ (∀ x u, u ∉ s → g x u = x u))


def himage (g : HPerm U) (s : HFinset U) : HFinset U :=
  Prog.read ((ρ : ((ρ : ((_ : PUnit.{1}) × (Type))) × (ρ.2 ≃ ρ.2))) × (Finset ρ.1.2)) (fun ρ => Finset ρ.1.1.2) (fun ρ => ρ.2.map ρ.1.2.toEmbedding) (push _ _ (HFinset U) (push _ _ (HPerm U) (push _ _ (fixed (Type 0)) empty U) g) s) (HFinset U) (by
    obtain ⟨j, aU, hU⟩ := exists_rep_hy U
    obtain ⟨r1, ag, hg⟩ := (rep_equiv hU hU).exists_rep g
    obtain ⟨r2, as, hs⟩ := (rep_hFinset (hU.reidx r1)).exists_rep s
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r2.stage)) ((hU.reidx r1).reidx r2)) (hg.reidx r2)) hs) (rep_hFinset ((hU.reidx r1).reidx r2)))

set_option maxHeartbeats 1500000 in
theorem rep_himage {j : Stage}
    {U : Obj.{0}} {aU : (i : Sample) → Type} (hU : Rep j U aU)
    {g : HPerm U} {ag : (i : Sample) → (aU i) ≃ (aU i)} (hg : Rep j g ag)
    {s : HFinset U} {as : (i : Sample) → Finset (aU i)} (hs : Rep j s as) :
    Rep j (himage g s) (fun i => (as i).map (ag i).toEmbedding) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hU) hg) hs)

def oppCore (s : HFinset U) (h : IsHFinite U) : HFinset U :=
  Prog.read { ρ : ((ρ : ((_ : PUnit.{1}) × (Type))) × (Finset ρ.2)) // Finite ρ.1.2 } (fun ρ => Finset ρ.1.1.2) (fun ρ => letI : Finite ρ.1.1.2 := ρ.2; ((ρ.1.2 : Set ρ.1.1.2)ᶜ).toFinite.toFinset) (assumeProof ((ρ : ((_ : PUnit.{1}) × (Type))) × (Finset ρ.2)) (fun ρ => Finite ρ.1.2) (IsHFinite U) (push _ _ (HFinset U) (push _ _ (fixed (Type 0)) empty U) s) h) (HFinset U) (by
    obtain ⟨j, aU, hU⟩ := exists_rep_hy U
    obtain ⟨r1, as, hs⟩ := (rep_hFinset hU).exists_rep s
    obtain ⟨r2, _, ah⟩ := reindex_of_eventually ((rep_finite (hU.reidx r1)).mp h)
    exact fits _ _ _ _ _ _ (models_assumeProof ((ρ : ((_ : PUnit.{1}) × (Type))) × (Finset ρ.2)) (fun ρ => Finite ρ.1.2) (IsHFinite U) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r2.stage)) ((hU.reidx r1).reidx r2)) (hs.reidx r2))) (rep_hFinset ((hU.reidx r1).reidx r2)))

set_option maxHeartbeats 1500000 in
theorem rep_oppCore {j : Stage}
    {U : Obj.{0}} {aU : (i : Sample) → Type} (hU : Rep j U aU)
    {s : HFinset U} {as : (i : Sample) → Finset (aU i)} (hs : Rep j s as)
    (h : IsHFinite U) (ah : ∀ i, Finite (aU i)) :
    Rep j (oppCore s h) (fun i => letI : Finite (aU i) := (ah i); (((as i) : Set (aU i))ᶜ).toFinite.toFinset) :=
  rep_read _ _ _ _ _ _ _ (models_assumeProof ((ρ : ((_ : PUnit.{1}) × (Type))) × (Finset ρ.2)) (fun ρ => Finite ρ.1.2) (IsHFinite U) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hU) hs))

def oppSet [h : HFinite U] (s : HFinset U) : HFinset U := oppCore s h.out

instance packet_nonempty : Nonempty (Packet U) := ⟨iconst U (std true)⟩
instance tape_nonempty (R) : Nonempty (Tape U R) := ⟨iconst R (iconst U (std true))⟩
instance lane_nonempty (n) : Nonempty (Lane U n) :=
  ⟨iconst (HFin n) (ipair (iconst U (std true)) (std true))⟩

end OAI.NumberTheory.RankCircuits.XTR
end
end

-- OAI.NumberTheory.RankCircuits.Leaf.Normal
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Normal
open ProbabilityTheory MeasureTheory

def owe (σ a : ℝ) := ∫ x, max (σ*x+a) 0 ∂gaussianReal 0 1

def tail (σ a : ℝ) := Real.sqrt (∫ x, (max (σ*x+a) 0)^2 ∂gaussianReal 0 1)

variable (σ a τ b : ℝ)

theorem owe_nonneg : 0 ≤ owe σ a := integral_nonneg fun _ => le_max_right ..

theorem tail_nonneg : 0 ≤ tail σ a := Real.sqrt_nonneg _

theorem tail_sq : tail σ a ^ 2 = ∫ x, (max (σ*x+a) 0)^2 ∂(gaussianReal 0 1) :=
  Real.sq_sqrt <| integral_nonneg fun _ => sq_nonneg _

theorem owe_zero : owe 0 a = max a 0 := by simp [owe]

theorem tail_zero : tail 0 a = max a 0 := by
  simp [tail, Real.sqrt_sq (le_max_right a 0)]

private theorem x_mem : MemLp (fun x => x) 2 (gaussianReal 0 1) := by
  change MemLp id 2 (gaussianReal 0 1)
  simpa [id] using memLp_id_gaussianReal (μ:=0) (v:=1) 2

theorem hinge_mem : MemLp (fun x => max (σ*x+a) 0) 2 (gaussianReal 0 1) :=
  ((x_mem.const_mul σ).add (memLp_const a)).sup (memLp_const 0)

private theorem hinge_add (x : ℝ) :
    max ((σ+τ)*x+(a+b)) 0 ≤ max (σ*x+a) 0 + max (τ*x+b) 0 := by
  refine max_le ?_ (add_nonneg (le_max_right ..) (le_max_right ..))
  rw [add_mul, add_add_add_comm]
  exact add_le_add (le_max_left ..) (le_max_left ..)

private theorem cs :
    ∫ x, max (σ*x+a) 0 * max (τ*x+b) 0 ∂(gaussianReal 0 1) ≤ tail σ a * tail τ b := by
  have lp (s c : ℝ) : MemLp (fun x => max (s*x+c) 0) (ENNReal.ofReal 2) (gaussianReal 0 1) := by
    simpa using hinge_mem s c

  simpa [tail,Real.sqrt_eq_rpow] using
    integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall fun _ => le_max_right ..)
      (Filter.Eventually.of_forall fun _ => le_max_right ..) (lp σ a) (lp τ b)

theorem owe_le_tail : owe σ a ≤ tail σ a := by simpa [owe,tail_zero] using cs σ a 0 1

theorem hinge_integrable : Integrable (fun x => max (σ*x+a) 0) (gaussianReal 0 1) :=
  (hinge_mem σ a).integrable (by norm_num)

theorem owe_add : owe (σ+τ) (a+b) ≤ owe σ a + owe τ b := by
  unfold owe
  rw [← integral_add (hinge_integrable ..) (hinge_integrable ..)]
  exact integral_mono (hinge_integrable ..)
    ((hinge_integrable ..).add (hinge_integrable ..)) (hinge_add σ a τ b)

theorem tail_add : tail (σ+τ) (a+b) ≤ tail σ a + tail τ b := by
  let z x := max ((σ+τ)*x+(a+b)) 0
  rcases (tail_nonneg (σ+τ) (a+b)).eq_or_lt with e | p
  · rw [← e]; exact add_nonneg (tail_nonneg ..) (tail_nonneg ..)
  apply le_of_mul_le_mul_left _ p
  rw [← sq, tail_sq, mul_add]
  apply le_trans _ (add_le_add (cs ..) (cs ..))
  have i (s c : ℝ) : Integrable (fun x => z x * max (s*x+c) 0) (gaussianReal 0 1) :=
    (hinge_mem ..).integrable_mul (hinge_mem ..)
  rw [← integral_add (i ..) (i ..)]
  refine integral_mono (hinge_mem ..).integrable_sq ((i ..).add (i ..)) ?_
  intro x
  dsimp [z]
  rw [sq, ← mul_add]
  gcongr

  exact hinge_add ..

theorem tail_le : tail σ a ≤ |σ| + |a| := by
  have e : tail σ 0 ≤ |σ| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [tail_sq, sq_abs]
    have m : ∫ x, x^2 ∂(gaussianReal 0 1) = 1 := by
      have h := variance_fun_id_gaussianReal (μ:=0) (v:=1)
      rw [variance_eq_integral (by fun_prop), integral_id_gaussianReal] at h
      simpa using h
    conv_rhs => rw [← mul_one (σ^2), ← m, ← integral_const_mul]
    refine integral_mono (hinge_mem ..).integrable_sq (x_mem.integrable_sq.const_mul _) ?_
    intro x
    dsimp
    rw [add_zero, ← mul_pow]
    cases max_choice (σ*x) 0 <;> simp [*,sq_nonneg]
  apply le_trans _ (add_le_add e (max_le (le_abs_self _) (abs_nonneg _)))
  rw [← tail_zero]
  simpa using tail_add σ 0 0 a

theorem owe_le : owe σ a ≤ |σ| + |a| := (owe_le_tail ..).trans (tail_le ..)

theorem tail_lip : |tail σ a - tail τ b| ≤ |σ-τ| + |a-b| := by
  rw [abs_sub_le_iff]
  constructor
  · exact (sub_le_iff_le_add.mpr (by simpa using tail_add (σ-τ) (a-b) τ b)).trans (tail_le ..)
  · rw [abs_sub_comm σ, abs_sub_comm a]
    exact (sub_le_iff_le_add.mpr (by simpa using tail_add (τ-σ) (b-a) σ a)).trans (tail_le ..)

theorem tail_mono {a b : ℝ} (h : a ≤ b) : tail σ a ≤ tail σ b := by
  simpa [tail_zero,h] using tail_add 0 (a-b) σ b

theorem owe_lip : |owe σ a - owe τ b| ≤ |σ-τ| + |a-b| := by
  rw [abs_sub_le_iff]
  constructor
  · exact (sub_le_iff_le_add.mpr (by simpa using owe_add (σ-τ) (a-b) τ b)).trans (owe_le ..)
  · rw [abs_sub_comm σ, abs_sub_comm a]
    exact (sub_le_iff_le_add.mpr (by simpa using owe_add (τ-σ) (b-a) σ a)).trans (owe_le ..)

theorem owe_mono {a b : ℝ} (h : a ≤ b) : owe σ a ≤ owe σ b := by
  simpa [owe_zero,h] using owe_add 0 (a-b) σ b

private theorem scale {t : ℝ} (p : 0 ≤ t) (x : ℝ) :
    max (t*σ*x+t*a) 0 = t * max (σ*x+a) 0 := by
  rw [mul_max_of_nonneg _ _ p, mul_zero, mul_add, mul_assoc]

theorem owe_scale {t : ℝ} (p : 0 ≤ t) : owe (t*σ) (t*a) = t * owe σ a := by
  simp_rw [owe, scale _ _ p]
  exact integral_const_mul _ _

theorem tail_scale {t : ℝ} (p : 0 ≤ t) : tail (t*σ) (t*a) = t * tail σ a := by
  apply (sq_eq_sq₀ (tail_nonneg ..) (mul_nonneg p (tail_nonneg ..))).mp
  rw [tail_sq,mul_pow,tail_sq]
  simp_rw [scale _ _ p,mul_pow]
  exact integral_const_mul _ _

theorem tail_exp : tail σ a ≤ Real.exp (a + σ^2) := by
  apply le_of_sq_le_sq _ (Real.exp_nonneg _)
  rw [tail_sq]
  calc
    _ ≤ ∫ x, Real.exp (2*a) * Real.exp (2*σ*x) ∂(gaussianReal 0 1) := by
      apply integral_mono (hinge_mem ..).integrable_sq
        ((integrable_exp_mul_gaussianReal _).const_mul _)
      intro x
      dsimp
      rw [← Real.exp_add, show 2*a+2*σ*x=2*(σ*x+a) by ring,  two_mul (σ*x+a), Real.exp_add, ← sq]
      gcongr
      exact max_le (by linarith [Real.add_one_le_exp (σ*x+a)]) (Real.exp_nonneg _)
    _ = Real.exp (a + σ^2) ^ 2 := by
      rw [integral_const_mul]
      change Real.exp _ * mgf id (gaussianReal 0 1) _ = _
      rw [mgf_id_gaussianReal, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast; ring

end OAI.NumberTheory.RankCircuits.Normal
end
end

-- OAI.NumberTheory.RankCircuits.Leaf.NormalResidue
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Normal
open NSA Growth Scale Filter NSA.ShelfModel NSA.Lift

variable {g : Scale}

private theorem norm_rep {j : Stage} {x : Hy ℝ} {a : Sample → ℝ} (h : Rep j x a) :
    Rep j |x| (fun i => |a i|) := by
  simpa only [abs_eq_max_neg] using pmax h (pn h)

private theorem res_order {x y : Hy ℝ} (hx : g.Mod x) (hy : g.Mod y) (h : x ≤ y) :
    g.res x ≤ g.res y := (res_le_iff hx hy).mpr (AlmostLE.of_le h)


def howe (σ a : Hy ℝ) : Hy ℝ := Lift.map₂ owe σ a
section
variable (σ a τ b : Hy ℝ)
theorem howe_bounds :
    0 ≤ howe σ a ∧ howe σ a ≤ |σ| + |a| := by
  obtain ⟨j,x,y,u,v⟩ := pair_rep_hy σ a
  have e := rep_map₂ owe u v
  exact ⟨(ple (pz j) e).mpr (Eventually.of_forall fun _ => owe_nonneg ..),
    (ple e (pa (norm_rep u) (norm_rep v))).mpr (Eventually.of_forall fun _ => owe_le ..)⟩

theorem howe_lip :
    |howe σ a - howe τ b| ≤ |σ-τ| + |a-b| := by
  obtain ⟨j,x,y,u,v⟩ := pair_rep_hy σ a
  obtain ⟨r,c,hc⟩ := (rep_std j ℝ).exists_rep τ
  obtain ⟨s,d,hd⟩ := (rep_std r.stage ℝ).exists_rep b
  have f := (u.reidx r).reidx s
  have t := (v.reidx r).reidx s
  have z := hc.reidx s
  exact (ple (norm_rep (ps (rep_map₂ owe f t) (rep_map₂ owe z hd)))
    (pa (norm_rep (ps f z)) (norm_rep (ps t hd)))).mpr
    (Eventually.of_forall fun _ => owe_lip ..)

theorem howe_scale {t : Hy ℝ} (p : 0 ≤ t) :
    howe (t*σ) (t*a) = t * howe σ a := by
  obtain ⟨j,x,y,u,v⟩ := pair_rep_hy σ a
  obtain ⟨r,c,hc⟩ := (rep_std j ℝ).exists_rep t
  have f := u.reidx r
  have w := v.reidx r
  exact ((rep_map₂ owe (pm hc f) (pm hc w)).eq_iff (pm hc (rep_map₂ owe f w))).mpr
    (((ple (pz _) hc).mp p).mono fun _ hi => owe_scale _ _ hi)

theorem howe_zero : howe 0 a = max a 0 := by
  obtain ⟨j,x,u⟩ := exists_rep_hy a
  exact ((rep_map₂ owe (pz j) u).eq_iff (pmax u (pz j))).mpr (Eventually.of_forall fun _ => owe_zero _)
end

def rowe (σ a : g.R) : g.R := g.res (howe σ.val a.val)
section
variable (σ a τ b : g.R)

private theorem howe_mod {x y : Hy ℝ} (s : g.Mod x) (m : g.Mod y) :
    g.Mod (howe x y) :=
  Mod.of_between (s.abs.add m.abs) (howe_bounds x y).1 (howe_bounds x y).2

theorem val_rowe :
    g.Tiny ((rowe σ a).val - howe σ.val a.val) :=
  (res_approx (howe_mod σ.mod a.mod)).symm

theorem res_owe {σ a : Hy ℝ} (s : g.Mod σ) (m : g.Mod a) :
    g.res (howe σ a) = rowe (g.res σ) (g.res a) := by
  apply (res_eq_iff (howe_mod s m) (howe_mod (g.res σ).mod (g.res a).mod)).mpr
  have h : g.Tiny (σ - (g.res σ).val) := res_approx s
  have k : g.Tiny (a - (g.res a).val) := res_approx m
  apply Grow.trans_much _ (h.abs.add k.abs)
  exact Grow.of_abs_le ((howe_lip ..).trans (le_abs_self _))

theorem legal_rowe : Legal (rowe (g:=g)) :=
  legal_binary howe (legal_map₂ owe) fun _ _ s m => ⟨howe_mod s m,res_owe s m⟩

theorem rowe_nonneg : 0 ≤ rowe σ a := by
  unfold rowe
  have h := res_order g.mod_zero (howe_mod σ.mod a.mod) (howe_bounds ..).1
  rwa [res_zero] at h

theorem rowe_le : rowe σ a ≤ |σ| + |a| := by
  have h := res_order (howe_mod σ.mod a.mod) (σ.mod.abs.add a.mod.abs) (howe_bounds ..).2
  rwa [res_add σ.mod.abs a.mod.abs,res_abs σ.mod,res_abs a.mod,res_val,res_val] at h

theorem rowe_lip : |rowe σ a - rowe τ b| ≤ |σ-τ| + |a-b| := by
  have e := howe_mod σ.mod a.mod
  have f := howe_mod τ.mod b.mod
  have j := σ.mod.sub τ.mod
  have k := a.mod.sub b.mod
  have h := res_order (e.sub f).abs (j.abs.add k.abs) (howe_lip ..)
  rwa [res_abs (e.sub f),res_sub e f,res_add j.abs k.abs,res_abs j,res_abs k,
    res_sub σ.mod τ.mod,res_sub a.mod b.mod,res_val,res_val,res_val,res_val] at h

theorem rowe_scale {t : g.R} (p : 0 ≤ t) :
    rowe (t*σ) (t*a) = t * rowe σ a := by
  unfold rowe
  rw [Scale.R.val_mul,Scale.R.val_mul,howe_scale _ _ (t:=t.val) p,
    res_mul t.mod (howe_mod σ.mod a.mod),res_val]

theorem rowe_zero : rowe 0 a = max a 0 := by
  unfold rowe
  rw [Scale.R.val_zero,howe_zero,res_max a.mod g.mod_zero,res_val,res_zero]
end

def htail (σ a : Hy ℝ) : Hy ℝ := Lift.map₂ tail σ a
section
variable (σ a τ b : Hy ℝ)
theorem htail_bounds :
    0 ≤ htail σ a ∧ htail σ a ≤ |σ| + |a| := by
  obtain ⟨j,x,y,u,v⟩ := pair_rep_hy σ a
  have e := rep_map₂ tail u v
  exact ⟨(ple (pz j) e).mpr (Eventually.of_forall fun _ => tail_nonneg ..),
    (ple e (pa (norm_rep u) (norm_rep v))).mpr (Eventually.of_forall fun _ => tail_le ..)⟩

theorem htail_lip :
    |htail σ a - htail τ b| ≤ |σ-τ| + |a-b| := by
  obtain ⟨j,x,y,u,v⟩ := pair_rep_hy σ a
  obtain ⟨r,c,hc⟩ := (rep_std j ℝ).exists_rep τ
  obtain ⟨s,d,hd⟩ := (rep_std r.stage ℝ).exists_rep b
  have f := (u.reidx r).reidx s
  have t := (v.reidx r).reidx s
  have z := hc.reidx s
  exact (ple (norm_rep (ps (rep_map₂ tail f t) (rep_map₂ tail z hd)))
    (pa (norm_rep (ps f z)) (norm_rep (ps t hd)))).mpr
    (Eventually.of_forall fun _ => tail_lip ..)

theorem htail_scale {t : Hy ℝ} (p : 0 ≤ t) :
    htail (t*σ) (t*a) = t * htail σ a := by
  obtain ⟨j,x,y,u,v⟩ := pair_rep_hy σ a
  obtain ⟨r,c,hc⟩ := (rep_std j ℝ).exists_rep t
  have f := u.reidx r
  have w := v.reidx r
  exact ((rep_map₂ tail (pm hc f) (pm hc w)).eq_iff (pm hc (rep_map₂ tail f w))).mpr
    (((ple (pz _) hc).mp p).mono fun _ hi => tail_scale _ _ hi)

theorem htail_zero : htail 0 a = max a 0 := by
  obtain ⟨j,x,u⟩ := exists_rep_hy a
  exact ((rep_map₂ tail (pz j) u).eq_iff (pmax u (pz j))).mpr (Eventually.of_forall fun _ => tail_zero _)
end

def rtail (σ a : g.R) : g.R := g.res (htail σ.val a.val)
section
variable (σ a τ b : g.R)

private theorem htail_mod {x y : Hy ℝ} (s : g.Mod x) (m : g.Mod y) :
    g.Mod (htail x y) :=
  Mod.of_between (s.abs.add m.abs) (htail_bounds x y).1 (htail_bounds x y).2

theorem val_rtail :
    g.Tiny ((rtail σ a).val - htail σ.val a.val) :=
  (res_approx (htail_mod σ.mod a.mod)).symm

theorem res_tail {σ a : Hy ℝ} (s : g.Mod σ) (m : g.Mod a) :
    g.res (htail σ a) = rtail (g.res σ) (g.res a) := by
  apply (res_eq_iff (htail_mod s m) (htail_mod (g.res σ).mod (g.res a).mod)).mpr
  have h : g.Tiny (σ - (g.res σ).val) := res_approx s
  have k : g.Tiny (a - (g.res a).val) := res_approx m
  apply Grow.trans_much _ (h.abs.add k.abs)
  exact Grow.of_abs_le ((htail_lip ..).trans (le_abs_self _))

theorem legal_rtail : Legal (rtail (g:=g)) :=
  legal_binary htail (legal_map₂ tail) fun _ _ s m => ⟨htail_mod s m,res_tail s m⟩

theorem rtail_nonneg : 0 ≤ rtail σ a := by
  unfold rtail
  have h := res_order g.mod_zero (htail_mod σ.mod a.mod) (htail_bounds ..).1
  rwa [res_zero] at h

theorem rtail_le : rtail σ a ≤ |σ| + |a| := by
  have h := res_order (htail_mod σ.mod a.mod) (σ.mod.abs.add a.mod.abs) (htail_bounds ..).2
  rwa [res_add σ.mod.abs a.mod.abs,res_abs σ.mod,res_abs a.mod,res_val,res_val] at h

theorem rtail_lip : |rtail σ a - rtail τ b| ≤ |σ-τ| + |a-b| := by
  have e := htail_mod σ.mod a.mod
  have f := htail_mod τ.mod b.mod
  have j := σ.mod.sub τ.mod
  have k := a.mod.sub b.mod
  have h := res_order (e.sub f).abs (j.abs.add k.abs) (htail_lip ..)
  rwa [res_abs (e.sub f),res_sub e f,res_add j.abs k.abs,res_abs j,res_abs k,
    res_sub σ.mod τ.mod,res_sub a.mod b.mod,res_val,res_val,res_val,res_val] at h

theorem rtail_scale {t : g.R} (p : 0 ≤ t) :
    rtail (t*σ) (t*a) = t * rtail σ a := by
  unfold rtail
  rw [Scale.R.val_mul,Scale.R.val_mul,htail_scale _ _ (t:=t.val) p,
    res_mul t.mod (htail_mod σ.mod a.mod),res_val]

theorem rtail_zero : rtail 0 a = max a 0 := by
  unfold rtail
  rw [Scale.R.val_zero,htail_zero,res_max a.mod g.mod_zero,res_val,res_zero]
end

theorem howe_le_tail (σ a : Hy ℝ) : howe σ a ≤ htail σ a := by
  obtain ⟨j,x,y,u,v⟩ := pair_rep_hy σ a
  exact (ple (rep_map₂ owe u v) (rep_map₂ tail u v)).mpr (Eventually.of_forall fun _ => owe_le_tail ..)

theorem rowe_le_tail (σ a : g.R) : rowe σ a ≤ rtail σ a :=
  res_order (howe_mod σ.mod a.mod) (htail_mod σ.mod a.mod) (howe_le_tail ..)

theorem htail_exp (σ a : Hy ℝ) : htail σ a ≤ hexp (a + σ^2) := by
  obtain ⟨j,x,y,u,v⟩ := pair_rep_hy σ a
  exact (ple (rep_map₂ tail u v) (rep_map Real.exp (pa v (pnp 2 u)))).mpr
    (Eventually.of_forall fun _ => tail_exp ..)

private theorem hg_le {x y : Hy ℝ} (a : 0 ≤ x) (h : x ≤ y) : Grow 2 x y :=
  Grow.of_abs_le (by rw [abs_of_nonneg a, abs_of_nonneg (a.trans h)]; exact h)

private theorem exp_bound (x : Hy ℝ) : 0 < hexp x ∧ hexp x * (-x+1) ≤ 1 := by
  obtain ⟨j,a,u⟩ := exists_rep_hy x
  have v := rep_map Real.exp u
  refine ⟨(plt (pz j) v).mpr (Eventually.of_forall fun _ => Real.exp_pos _), ?_⟩
  apply (ple (pm v (pa (pn u) (po j))) (po j)).mpr
  apply Eventually.of_forall
  intro i
  calc
    _ ≤ Real.exp (a i) * Real.exp (-a i) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add]; simp

theorem htail_ui {b σ a : Hy ℝ} (p : 0 < b) (q : Grow 2 σ b) (pa : 0 ≤ a) (qa : Much 2 b a) :
    Much 2 (htail σ (-a)) b := by
  have s := htail_scale (σ/b) (-a/b) p.le
  rw [mul_div_cancel₀ _ p.ne',mul_div_cancel₀ _ p.ne'] at s
  let x := -a/b + (σ/b)^2
  have r : Grow 2 (σ/b) 1 := by
    have h := q.mul (Grow.refl b⁻¹)
    rwa [mul_inv_cancel₀ p.ne',← div_eq_mul_inv] at h
  have a0 := div_nonneg pa p.le
  have rr := r.pow 2
  rw [one_pow] at rr
  intro h
  rw [s] at h
  have m := (Grow.refl b⁻¹).mul h
  rw [inv_mul_cancel₀ p.ne',inv_mul_cancel_left₀ p.ne'] at m
  have z : Grow 2 1 (hexp x) :=
    m.trans (hg_le (htail_bounds ..).1 (htail_exp ..))
  have t : Grow 2 (a/b) 1 := by
    by_cases hx : 0 ≤ -x + 1
    · have k := z.mul (Grow.refl (-x+1))
      rw [one_mul] at k
      have l := k.trans (hg_le (mul_nonneg (exp_bound x).1.le hx) (exp_bound x).2)
      refine (hg_le a0 ?_).trans (l.add rr)
      unfold x; rw [neg_div]; linarith
    · refine (hg_le a0 ?_).trans rr
      unfold x at hx; rw [neg_div] at hx; linarith
  have u := t.mul (Grow.refl b)
  rw [div_mul_cancel₀ _ p.ne',one_mul] at u
  exact qa u

theorem rtail_ui {b : Hy ℝ} {σ a : g.R}
    (p : 0 < b) (q : Grow 2 σ.val b) (pa : 0 ≤ a) (qa : Much 2 b a.val) :
    Much 2 (rtail σ (-a)).val b := by
  have h : Much 2 (htail σ.val (-a).val) b := htail_ui p q pa qa
  have e : 0 ≤ (rtail σ (-a)).val := rtail_nonneg ..
  rcases e.eq_or_lt with j | j
  · rw [← j]
    exact Grow.trans_much (Grow.zero _) h
  have t := val_rtail σ (-a)
  have w : g.Mod ((rtail σ (-a)).val)⁻¹ := ((rtail σ (-a))⁻¹).mod
  have d := t.mul_mod w
  have b2 : g.Mod 2 := Grow.weaken (grow_std (2 : ℝ))
  have m := Much.abs_lt (d.mul_mod b2)
  apply Grow.trans_much _ h
  refine ⟨1,?_⟩
  rw [pow_one,abs_of_pos j,abs_of_nonneg (htail_bounds ..).1,abs_of_pos zero_lt_two,max_self]
  have u := (le_abs_self _).trans_lt m
  rw [abs_one,mul_comm _ (2 : Hy ℝ),← mul_assoc,← div_eq_mul_inv,div_lt_iff₀ j] at u
  linarith

end OAI.NumberTheory.RankCircuits.Normal
end
end

-- OAI.NumberTheory.RankCircuits.NSA.RAvg
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v
open Filter ShelfModel Transfer Transfer.Prog HMeasure

variable {g : Scale} {I : Obj.{u}} [HFinite I] [Nonempty I]

abbrev ravg (f : I → g.R) : g.R := rexpect (HDist.unif I) f


private theorem plot_avg_unif {W : Probe} {A : W → Obj.{u}}
    [∀ i, HFinite (A i)] [∀ i, Nonempty (A i)] (ha : Plot A) :
    Plot (fun i => HDist.unif (A i)) :=
  plot_read _ _ _ (plot_assumeProof _ _ (plot_push _ _ (plot_push _ _
    (legal_auto empty W) ha) (Scale.plot_univ ha)))

theorem legal_ravg :
    Legal (fun (I : Obj.{u}) [Testable I] => @ravg g I) := by
  refine legal_fun fun W A h =>
    plot_fun fun T r t _ => plot_fun fun Q q d _ =>
    plot_fun fun Z z n _ => plot_fun fun L l f hf => ?_
  let K := fun i => A (r (q (z (l i))))
  have hK : Plot K := (((h.reindex r).reindex q).reindex z).reindex l
  have : ∀ i, Testable (K i) := fun i => t (q (z (l i)))
  have : ∀ i, HFinite (K i) := fun i => d (z (l i))
  have : ∀ i, Nonempty (K i) := fun i => n (l i)
  have : ∀ i, SlimSupport (HDist.measure (HDist.unif (K i))) := fun _ => inferInstance
  exact plot_reval hK (plot_measure hK (plot_avg_unif hK)) hf

variable [Testable I] {f h : I → g.R}

@[simp] theorem ravg_const (a : g.R) : ravg (fun _ : I => a) = a :=
  rexpect_const ..

theorem ravg_add (lf : Legal f) (lh : Legal h) :
    ravg (fun i => f i + h i) = ravg f + ravg h :=
  reval_add _ lf lh

theorem ravg_sub (lf : Legal f) (lh : Legal h) :
    ravg (fun i => f i - h i) = ravg f - ravg h :=
  reval_sub _ lf lh

theorem ravg_mul (a : g.R) (lf : Legal f) :
    ravg (fun i => a * f i) = a * ravg f :=
  reval_mul _ _ lf

theorem ravg_mono (lf : Legal f) (lh : Legal h) (p : ∀ i, f i ≤ h i) :
    ravg f ≤ ravg h :=
  reval_mono _ lf lh p

theorem ravg_lt [g.Small I] (lf : Legal f) (lh : Legal h) (p : ∀ i, f i ≤ h i)
    (e : ∃ i, f i < h i) :
    ravg f < ravg h := by
  rw [ravg,ravg,rexpect_unif lf,rexpect_unif lh]
  exact div_lt_div_of_pos_right (Scale.sum_lt lf lh p e) (g.small_card_pos I)

variable {J : Obj.{v}} [HFinite J] [Nonempty J] [Testable J]

private theorem sameProb {ι : Type*} {p q : FProb ι} (h : ∀ f, p.eval f = q.eval f) : p = q := by
  cases p; cases q; congr; exact FMeasure.ext (funext h)


private def avgProb (A : Type u) [Finite A] [Nonempty A] : FProb A :=
  letI := Fintype.ofFinite A
  FProb.uniform Finset.univ Finset.univ_nonempty

private theorem unif_rep {j : Stage} {A : Sample → Type u}
    (hi : Rep j I A) (fi : ∀ i, Finite (A i)) (ne : ∀ i, Nonempty (A i)) :
    Rep j (HDist.unif I) (fun i => @avgProb (A i) (fi i) (ne i)) := by
  have e := HFinset.rep_allS hi (inferInstance : HFinite I).out fi
  exact HDist.rep_uniform hi e ⟨Classical.ofNonempty,HFinset.mem_univ _⟩
    (fun i => by
      letI := fi i
      letI := ne i
      letI := Fintype.ofFinite (A i)
      exact Finset.univ_nonempty)

private theorem avg_finite {j : Stage} {A : Sample → Type u} {B : Sample → Type v}
    (hi : Rep j I A) (hj : Rep j J B) :
    ∀ᶠ i in base j, (Finite (A i) ∧ Nonempty (A i)) ∧ (Finite (B i) ∧ Nonempty (B i)) :=
  (((rep_finite hi).mp (inferInstance : HFinite I).out).and
    ((tr_nonempty I _ hi).mp inferInstance)).and
    (((rep_finite hj).mp (inferInstance : HFinite J).out).and
      ((tr_nonempty J _ hj).mp inferInstance))

private theorem avg_bij {j : Stage} {A : Sample → Type u} {B : Sample → Type v}
    {k : Arr I J} {K : ∀ i, A i → B i} (hi : Rep j I A) (hj : Rep j J B)
    (hk : Rep j k K) (bij : Function.Bijective (fun i => k i)) :
    ∀ᶠ i in base j, Function.Bijective (K i) := by
  have a := (tr_all I _ (fun x => ∀ y, k x = k y → x = y)
      (fun i x => ∀ y, K i x = K i y → x = y) hi (by
    intro x r X hx
    refine tr_all I _ _ _ (hi.reidx r) ?_
    intro y s Y hy
    exact tr_arrow _ _ _ _ (((rep_ieval (hi.reidx r) (hj.reidx r) (hk.reidx r) hx).reidx s).eq_iff
      (rep_ieval ((hi.reidx r).reidx s) ((hj.reidx r).reidx s) ((hk.reidx r).reidx s) hy))
      ((hx.reidx s).eq_iff hy))).mp (fun _ _ h => bij.1 h)
  have b := (tr_all J _ (fun y => ∃ x, k x = y) (fun i y => ∃ x, K i x = y) hj (by
    intro y r Y hy
    refine tr_ex I _ _ _ (hi.reidx r) ?_
    intro x s X hx
    exact (rep_ieval ((hi.reidx r).reidx s) ((hj.reidx r).reidx s) ((hk.reidx r).reidx s) hx).eq_iff
      (hy.reidx s))).mp bij.2
  exact (a.and b).mono fun _ e => ⟨fun _ _ => e.1 _ _,e.2⟩


private theorem avg_map (A : Type u) (B : Type v) [Finite A] [Finite B] [Nonempty A] [Nonempty B]
    (k : A → B) (bij : Function.Bijective k) : (avgProb A).map k = avgProb B := by
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite B
  let e := Equiv.ofBijective k bij
  refine sameProb fun f => ?_
  simp only [avgProb,FProb.map,FMeasure.eval_map,FProb.eval_uniform,Finset.card_univ]
  rw [Fintype.card_congr e]
  congr 1
  exact e.sum_comp f

theorem ravg_reindex (k : I → J) (lk : Legal k) (bij : Function.Bijective k)
    {f : J → g.R} (lf : Legal f) :
    ravg (fun i => f (k i)) = ravg f := by
  unfold ravg
  rw [← rexpect_map _ lk lf]
  congr 1
  obtain ⟨k,rfl⟩ := lk.internal
  rw [HDist.map,opack_arr]
  obtain ⟨j,A,B,hi,hj⟩ := pair_rep_hy I J
  obtain ⟨r,K,hk⟩ := (rep_arr hi hj).exists_rep k
  have hi := hi.reidx r
  have hj := hj.reidx r
  obtain ⟨s,_,z⟩ := reindex_of_eventually (avg_finite hi hj)
  have u := unif_rep (hi.reidx s) (fun i => (z i).1.1) (fun i => (z i).1.2)
  have v := unif_rep (hj.reidx s) (fun i => (z i).2.1) (fun i => (z i).2.2)
  apply ((HDist.rep_mapArr (hi.reidx s) (hj.reidx s) u (hk.reidx s)).eq_iff v).mpr
  filter_upwards [avg_bij (hi.reidx s) (hj.reidx s) (hk.reidx s) bij] with i h
  exact @avg_map _ _ (z i).1.1 (z i).2.1 (z i).1.2 (z i).2.2 _ h

private theorem avg_pair (I : Type u) (J : Type v) [Finite I] [Finite J] [Nonempty I] [Nonempty J] :
    avgProb (I × J) = (avgProb I).prod (avgProb J) := by
  letI := Fintype.ofFinite I
  letI := Fintype.ofFinite J
  refine sameProb fun f => ?_
  simp only [avgProb,FProb.prod,FMeasure.eval_prod,FProb.eval_uniform]
  have p : Fintype.ofFinite (I × J) = (inferInstance : Fintype (I × J)) := Subsingleton.elim _ _
  rw [p]
  simp [Fintype.sum_prod_type, div_eq_mul_inv, ← Finset.sum_mul]
  ring

theorem ravg_prod [Nonempty ((ProdObj I J))] [Testable ((ProdObj I J))]
    {f : ((ProdObj I J)) → g.R} (lf : Legal f) :
    ravg f = ravg fun i => ravg fun j => f (ipair i j) := by
  unfold ravg
  rw [← rexpect_prod _ _ lf]
  congr 1
  obtain ⟨j,A,B,hi,hj⟩ := pair_rep_hy I J
  obtain ⟨s,_,z⟩ := reindex_of_eventually (avg_finite hi hj)
  have hi := hi.reidx s
  have hj := hj.reidx s
  have u := unif_rep hi (fun i => (z i).1.1) (fun i => (z i).1.2)
  have v := unif_rep hj (fun i => (z i).2.1) (fun i => (z i).2.2)
  have fi : ∀ i, Finite (A (s i) × B (s i)) := fun i => by
    have := (z i).1.1; have := (z i).2.1; infer_instance
  have ne : ∀ i, Nonempty (A (s i) × B (s i)) := fun i => by
    have := (z i).1.2; have := (z i).2.2; infer_instance
  apply ((unif_rep (rep_prod hi hj) fi ne).eq_iff (HDist.rep_distProd hi hj u v)).mpr
  exact Eventually.of_forall fun i =>
    @avg_pair _ _ (z i).1.1 (z i).2.1 (z i).1.2 (z i).2.2

end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.EllipticRank.Oracle.Spec
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth Filter ShelfModel Transfer Lift

namespace Oracle

structure Ticket where
  code : ShelfModel.Alphabet 32

abbrev World := Finset Ticket
abbrev Reader := World → ℝ
abbrev Form := Reader →ₗ[ℝ] ℝ

structure Supports (σ : Form) (P : World → Prop) : Prop where
  const (x : ℝ) : σ (fun _ => x) = x
  positive (f : Reader) (B : ℝ)
    (hb : ∀ w, |f w| ≤ B)
    (hp : ∀ w, P w → 0 ≤ f w) : 0 ≤ σ f

def width : (fixed Real) := hexp (hexp ((17/16) * hlog (hlog horizonH)))

def precision : (fixed Real) :=
  let l := hlog (hlog horizonH)
  max 2 (hexp (l / hlog (hlog l)))

def ceiling : (fixed Real) := hexp precision

def Low (G : Scale) := Much G.v 1 precision
def Thin (x : (fixed Real)) := Much x 1 ceiling

abbrev Worlds := fixed World
abbrev Read := (Arr Worlds (fixed Real))
abbrev Menu := IPred Read


def rcard {α : Type u} (s : Hy (Finset α)) : Hy ℝ :=
  Lift.map (fun t : Finset α => (t.card : ℝ)) s

def Fits {α : Type u} (s : Hy (Finset α)) := Grow horizonH (rcard s) 1

def inSet {α : Type u} (x : Hy α) (s : Hy (Finset α)) :=
  Truth (Lift.map₂ (fun a t => a ∈ t) x s)

def oneSet {α : Type u} (x : Hy α) : Hy (Finset α) := Lift.map (fun a => {a}) x
def unionSet {α : Type u} [DecidableEq α] (s t : Hy (Finset α)) :=
  Lift.map₂ (fun a b => a ∪ b) s t

theorem rep_read (j : Stage) : Rep j Read (fun _ => Reader) :=
  rep_arr (rep_std _ World) (rep_std _ ℝ)
theorem rep_menu (j : Stage) : Rep j Menu (fun _ => Reader → Prop) :=
  rep_arr (rep_read j) (rep_std _ Prop)

theorem read_type : Read = fixed Reader :=
  ((rep_read .first).eq_iff (rep_std _ Reader)).mpr (Eventually.of_forall fun _ => rfl)
theorem menu_type : Menu = fixed (Reader → Prop) :=
  ((rep_menu .first).eq_iff (rep_std _ (Reader → Prop))).mpr (Eventually.of_forall fun _ => rfl)

def asReader (f : Read) : Hy Reader := itransport _ _ read_type f
def asMenu (m : Menu) : Hy (Reader → Prop) := itransport _ _ menu_type m

theorem repr_reader {j : Stage} {f : Read} {F : Sample → Reader} (hf : Rep j f F) :
    Rep j (asReader f) F := rep_itransport (rep_read j) (rep_std _ Reader) read_type (fun _ => rfl) hf
theorem repr_menu {j : Stage} {m : Menu} {M : Sample → Reader → Prop} (hm : Rep j m M) :
    Rep j (asMenu m) M :=
  rep_itransport (rep_menu j) (rep_std _ (Reader → Prop)) menu_type (fun _ => rfl) hm

def asReaders {I : Obj} (f : Arr I Read) : Arr I (fixed Reader) :=
  itransport _ _ (congrArg (Arr I) read_type) f

theorem move_eval {I A B : Obj} (e : A = B) (f : Arr I A) (x : I) :
    ieval (itransport _ _ (congrArg (Arr I) e) f) x = itransport _ _ e (f x) := by
  subst e
  simp only [itransport_eq]

theorem asReaders_apply {I : Obj} (f : Arr I Read) (i : I) :
    asReaders f i = asReader (f i) := move_eval read_type f i

def coreApply (σ : Hy Form) (f : Read) : Hy ℝ :=
  Lift.map₂ (fun (s : Form) (r : Reader) => s r) σ (asReader f)
def coreNormal (σ : Hy Form) : Prop := Truth (Lift.map (fun s => Supports s (fun _ => True)) σ)
def coreHonors (σ : Hy Form) (t : Worlds) : Prop :=
  Truth (Lift.map₂ (fun s (z : ℝ × World) =>
    Supports s (fun w => (w.card : ℝ) ≤ z.1 ∧ z.2 ⊆ w)) σ (Lift.map₂ Prod.mk width t))

def Box (x : (fixed Real)) := 1 < precision - x ∧ precision - x < ceiling

def Wins (x y : (fixed Real)) :=
  precision - x ≤ (1 + 1/precision^2) * (precision - y)

structure Observer (full : Prop) where
  eval : Read → (fixed Real)
  realize (s : Hy (Finset Reader)) (t : Worlds) (hs : Fits s) (ht : Fits t) :
    ∃ σ : Hy Form,
      coreNormal σ ∧
      (full → coreHonors σ t) ∧
      ∀ f : Read, inSet (asReader f) s → eval f = coreApply σ f

variable {α : Type u} {I : Obj}

theorem Supports.mono {σ : Form} {P Q : World → Prop}
    (h : Supports σ P) (h₀ : ∀ w, P w → Q w) : Supports σ Q :=
  ⟨h.1,fun f B hb hp => h.2 f B hb (fun w hw => hp w (h₀ w hw))⟩


theorem set_rep {j : Stage} {x : Hy α} {X : Sample → α} {s : Hy (Finset α)}
    {S : Sample → Finset α} (hx : Rep j x X) (hs : Rep j s S) :
    Tr j (inSet x s) (fun i => X i ∈ S i) :=
  rep_truth (rep_map₂ (fun a t => a ∈ t) hx hs)

theorem card_rep {j : Stage} {s : Hy (Finset α)} {S : Sample → Finset α} (hs : Rep j s S) :
    Rep j (rcard s) (fun i => ((S i).card : ℝ)) := rep_map _ hs

theorem Fits.ofBound {s : Hy (Finset α)} {b : Hy ℝ} (hb : Grow horizonH b 1)
    (hs : rcard s ≤ b) : Fits s := by
  obtain ⟨j,S,h⟩ := exists_rep_hy s
  have e : 0 ≤ rcard s :=
    (ple (pz _) (card_rep h)).mpr (Eventually.of_forall fun _ => Nat.cast_nonneg _)
  exact Grow.trans (Grow.of_abs_le (by rw [abs_of_nonneg e,abs_of_nonneg (e.trans hs)]; exact hs)) hb

theorem fits_empty : Fits (std (∅ : Finset α)) := by
  apply Fits.ofBound (b:=0) (Grow.zero _)
  exact (ple (card_rep (rep_std .first (∅ : Finset α))) (pz _)).mpr (Eventually.of_forall fun _ => by simp)

theorem fits_singleton (x : Hy α) : Fits (oneSet x) := by
  apply Fits.ofBound (b:=1) (Grow.refl _)
  obtain ⟨j,X,h⟩ := exists_rep_hy x
  exact (ple (card_rep (rep_map (fun a => ({a} : Finset α)) h)) (po _)).mpr (Eventually.of_forall fun _ => by simp)

theorem in_one (x : Hy α) : inSet x (oneSet x) := by
  obtain ⟨j,X,h⟩ := exists_rep_hy x
  exact (set_rep h (rep_map (fun a => ({a} : Finset α)) h)).mpr
    (Eventually.of_forall fun _ => Finset.mem_singleton_self _)

theorem Fits.union [DecidableEq α] {s t : Hy (Finset α)}
    (hs : Fits s) (ht : Fits t) : Fits (unionSet s t) := by
  apply Fits.ofBound (b:=rcard s+rcard t) (Grow.add hs ht)
  obtain ⟨j,S,T,u,v⟩ := pair_rep_hy s t
  apply (ple (card_rep (rep_map₂ (· ∪ ·) u v)) (pa (card_rep u) (card_rep v))).mpr
  exact Eventually.of_forall fun i => by exact_mod_cast Finset.card_union_le (S i) (T i)

set_option maxHeartbeats 1200000 in
theorem in_union [DecidableEq α] {x : Hy α} {s t : Hy (Finset α)} :
    inSet x s ∨ inSet x t → inSet x (unionSet s t) := by
  obtain ⟨j,S,T,u,v⟩ := pair_rep_hy s t
  have e : Rep j (unionSet s t) (fun i => S i ∪ T i) := rep_map₂ (fun a b : Finset α => a ∪ b) u v
  obtain ⟨r,X,h⟩ := (rep_std j α).exists_rep x
  have h1 := set_rep (α:=α) (x:=x) h (u.reidx r)
  have h2 := set_rep (α:=α) (x:=x) h (v.reidx r)
  have h3 := set_rep (α:=α) (x:=x) h (e.reidx r)
  rintro (f|f)
  · exact h3.mpr ((h1.mp f).mono fun i hi => Finset.mem_union.mpr (Or.inl hi))
  · exact h3.mpr ((h2.mp f).mono fun i hi => Finset.mem_union.mpr (Or.inr hi))

theorem fits_range [Testable I] (f : Arr I (fixed α)) :
    ∃ s : Hy (Finset α), Fits s ∧ ∀ x : Hy α, inSet x s ↔ ∃ i, f i = x := by
  classical
  obtain ⟨j,A,h⟩ := exists_rep_hy I
  obtain ⟨r,F,hf⟩ := (rep_arr h (rep_std j α)).exists_rep f
  obtain ⟨u,_,t⟩ := reindex_of_eventually ((rep_finite (h.reidx r)).mp (Testable.finite (A:=I)).out)
  have hi := (h.reidx r).reidx u
  let S := fun i => (Set.finite_range (F (u i))).toFinset
  obtain ⟨s,hs⟩ := (rep_std u.stage (Finset α)).exists_represented S
  refine ⟨s,Fits.ofBound (testable_card I) ?_,fun x => ?_⟩
  · apply (ple (card_rep hs) (phnat (α := ℝ) (rep_hcard hi))).mpr
    apply Eventually.of_forall
    intro i
    have := t i
    letI := Fintype.ofFinite (A (r (u i)))
    have e : S i = Finset.univ.image (F (u i)) := by ext; simp [S]
    rw [e,Nat.cast_le,Nat.card_eq_fintype_card]
    simpa using Finset.card_image_le (f:=F (u i)) (s:=Finset.univ)
  · obtain ⟨v,X,hx⟩ := (rep_std u.stage α).exists_rep x
    have a := set_rep hx (hs.reidx v)
    have b := tr_ex I _ (fun i => f i = x)
        (fun i => fun a => F (u (v i)) a = X i) (hi.reidx v) (by
      intro y q Y hy
      exact (rep_ieval ((hi.reidx v).reidx q) (rep_std _ α)
        (((hf.reidx u).reidx v).reidx q) hy).eq_iff (hx.reidx q))
    unfold Tr at a b
    rw [a,b]
    simp [S,Set.mem_range]

open Filter

variable {full : Prop} {ω : Observer full}

def Observer.around (ω : Observer full) : Filter (Observer full) where
  sets := {p | ∃ s : Hy (Finset Reader), Fits s ∧
    ∀ t : Observer full, (∀ f : Read, inSet (asReader f) s → t.eval f = ω.eval f) → t ∈ p}
  univ_sets := ⟨_,fits_empty,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨s,hs,h⟩ ss
    exact ⟨s,hs,fun t g => ss (h t g)⟩
  inter_sets := by
    classical
    rintro _ _ ⟨s,hs,h⟩ ⟨s',hs',h'⟩
    refine ⟨_,hs.union hs',fun t g =>
      ⟨h t (fun f hf => g f ?_), h' t (fun f hf => g f ?_)⟩⟩
    · exact in_union (.inl hf)
    · exact in_union (.inr hf)

theorem Observer.of_around {p : Observer full → Prop} (h : ω.around.Eventually p) :
    p ω :=
  let ⟨_,_,g⟩ := h
  g _ (fun _ _ => rfl)

theorem Observer.agree (ω : Observer full) (f : Read) :
    ∀ᶠ t in ω.around, t.eval f = ω.eval f :=
  ⟨_,fits_singleton (asReader f), fun _ g => g f (in_one _)⟩

theorem Observer.agreeAll (ω : Observer full) [Testable I] (f : (Arr I Read)) :
    ∀ᶠ t in ω.around, ∀ i, t.eval (f i) = ω.eval (f i) := by
  obtain ⟨s,hs,h⟩ := fits_range (asReaders f)
  refine ⟨s,hs,fun _ g i => g _ ?_⟩
  exact (h _).mpr ⟨i,asReaders_apply f i⟩

structure Spec (ω : Observer full) : Prop where
  opt (s : Hy (Finset (Reader → Prop))) (hs : Fits s)
    (h : ∀ᶠ t in ω.around, ∀ m : Menu, inSet (asMenu m) s →
      (∃ f, f ∈ m) ∧ ∀ f ∈ m, Box (t.eval f)) :
    ∃ p : (Arr Menu Read), ∀ m : Menu, inSet (asMenu m) s →
      p m ∈ m ∧ ∀ f ∈ m, Wins (ω.eval (p m)) (ω.eval f)

def Ready := ∃ ω : Observer True, Spec ω

end Oracle
end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.EllipticRank.Oracle.Fallback
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth ShelfModel Filter Transfer Lift

namespace Oracle

theorem approx_exists {ι : Type u} (p : ι → Prop) (f : ι → ℝ)
    {ε : ℝ} (he : 0 < ε) (h : ∃ x, p x) (b : ∃ y, ∀ x, p x → f x ≤ y) :
    ∃ x, p x ∧ ∀ y, p y → f y ≤ f x + ε := by
  let s := {r | ∃ x, p x ∧ f x = r}
  have h₁ : s.Nonempty :=
    let ⟨x,hx⟩ := h
    ⟨f x, x,hx,rfl⟩
  have h₂ : BddAbove s := by
    obtain ⟨y,hy⟩ := b
    refine ⟨y,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact hy t ht
  obtain ⟨r,⟨x,hx,rfl⟩,hx'⟩ := exists_lt_of_lt_csSup h₁ (sub_lt_self (sSup s) he)
  exact ⟨x,hx,fun y hy => (le_csSup h₂ ⟨y,hy,rfl⟩).trans (sub_lt_iff_lt_add.mp hx').le⟩


def blank : Worlds := std (∅ : World)

private theorem best (ε : ℝ) (he : 0 < ε) :
    ∃ p : (Reader → Prop) → Reader, ∀ m : Reader → Prop,
      (∃ f, m f) → (∃ y, ∀ f, m f → f ∅ ≤ y) →
      m (p m) ∧ ∀ f, m f → f ∅ ≤ p m ∅ + ε := by
  classical
  have h (m : Reader → Prop) :
      ∃ g : Reader, (∃ f, m f) → (∃ y, ∀ f, m f → f ∅ ≤ y) →
        m g ∧ ∀ f, m f → f ∅ ≤ g ∅ + ε := by
    by_cases a : (∃ f, m f) ∧ (∃ y, ∀ f, m f → f ∅ ≤ y)
    · obtain ⟨x,h⟩ := approx_exists _ (fun f => f ∅) he a.1 a.2
      exact ⟨x,fun _ _ => h⟩
    exact ⟨0,fun h g => (a ⟨h,g⟩).elim⟩
  exact Classical.skolem.mp h


private theorem entry_mem {j : Stage} {m : Menu} {M : Sample → Reader → Prop}
    {f : Read} {F : Sample → Reader} (hm : Rep j m M) (hf : Rep j f F) :
    Tr j (f ∈ m) (fun i => M i (F i)) :=
  rep_truth (rep_ieval (rep_read j) (rep_std j Prop) hm hf)

private theorem blank_rep {j : Stage} {f : Read} {F : Sample → Reader} (hf : Rep j f F) :
    Rep j (f blank) (fun i => F i ∅) :=
  rep_ieval (rep_std j World) (rep_std j ℝ) hf (rep_std j (∅ : World))

private theorem bounded_blank {j : Stage} {m : Menu} {M : Sample → Reader → Prop}
    (hm : Rep j m M) (h : ∃ y, ∀ f ∈ m, f blank ≤ y) :
    ∀ᶠ i in base j, ∃ y, ∀ f, M i f → f ∅ ≤ y := by
  refine (tr_ex (fixed ℝ) _ _ (fun i y => ∀ f, M i f → f ∅ ≤ y) (rep_std j ℝ) ?_).mp h
  intro y r Y hy
  refine tr_all Read _ _ _ (rep_read _) ?_
  intro f u F hf
  exact tr_arrow _ _ _ _ (entry_mem ((hm.reidx r).reidx u) hf) (ple (blank_rep hf) (hy.reidx u))

set_option maxHeartbeats 1000000 in
theorem optimizeBlank (ε : Hy ℝ) (he : 0 < ε) :
    ∃ p : Arr Menu Read, ∀ m : Menu, (∃ f, f ∈ m) → (∃ y, ∀ f ∈ m, f blank ≤ y) →
      p m ∈ m ∧ ∀ f ∈ m, f blank ≤ p m blank + ε := by
  obtain ⟨j,E,h⟩ := exists_rep_hy ε
  obtain ⟨r,_,t⟩ := reindex_of_eventually ((plt (pz _) h).mp he)
  choose P w using fun i => best _ (t i)
  obtain ⟨p,hp⟩ := (rep_arr (rep_menu r.stage) (rep_read _)).exists_represented P
  refine ⟨p,?_⟩
  intro m ne bd
  obtain ⟨v,M,hm⟩ := (rep_menu r.stage).exists_rep m
  have hn := (tr_ex Read _ (fun f => f ∈ m) (fun i f => M i f) (rep_read v.stage)
    (fun _ q _ hf => entry_mem (hm.reidx q) hf)).mp ne
  have u := rep_ieval (rep_menu _) (rep_read _) (hp.reidx v) hm
  have z := (hn.and (bounded_blank hm bd)).mono fun i e => w (v i) (M i) e.1 e.2
  refine ⟨(entry_mem hm u).mpr (z.mono fun _ g => g.1),?_⟩
  refine (tr_all Read _ (fun f => f ∈ m → f blank ≤ p m blank + ε)
    (fun i f => M i f → f ∅ ≤ P (v i) (M i) ∅ + E (r (v i))) (rep_read _) ?_).mpr
      (z.mono fun _ g => g.2)
  intro f q F hf
  exact tr_arrow _ _ _ _ (entry_mem (hm.reidx q) hf)
    (ple (blank_rep hf) (pa (blank_rep (u.reidx q)) (((h.reidx r).reidx v).reidx q)))

private def fallback (n : ¬Ready) : Observer Ready where
  eval f := f blank
  realize s _ _ _ := by
    let σ : Form := LinearMap.proj (∅ : World)
    refine ⟨std σ, ?_, fun h => (n h).elim, fun f _ => ?_⟩
    · apply (rep_truth (rep_map (fun a : Form => Supports a (fun _ => True)) (rep_std .first σ))).mpr
      exact Eventually.of_forall fun _ => ⟨fun _ => rfl, fun _ _ _ h => h _ trivial⟩
    · obtain ⟨j,F,hf⟩ := (rep_read .first).exists_rep f
      exact ((blank_rep hf).eq_iff
        (rep_map₂ (fun (a : Form) (r : Reader) => a r) (rep_std _ σ) (repr_reader hf))).mpr
          (Eventually.of_forall fun _ => rfl)

private theorem fallback_spec (n : ¬Ready) : Spec (fallback n) where
  opt s _ h := by
    have hp : 0 < precision := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
    have he : 0 < 1/precision^2 := one_div_pos.mpr (pow_pos hp _)
    obtain ⟨p,hp⟩ := optimizeBlank _ he
    refine ⟨p, fun m hm => ?_⟩
    have hh := Observer.of_around h m hm
    change (∃ f, f ∈ m) ∧ ∀ f ∈ m, Box (f blank) at hh
    have u := hp m hh.1 ⟨precision, fun f hf => by linarith [(hh.2 f hf).1]⟩

    refine ⟨u.1, fun f hf => ?_⟩
    change Wins (p m blank) (f blank)
    unfold Wins
    linarith [u.2 f hf, mul_le_mul_of_nonneg_left (hh.2 f hf).1.le he.le]

theorem has : ∃ ω : Observer Ready, Spec ω := by
  by_cases h : Ready
  · rw [eq_true h]; exact h
  · exact ⟨_,fallback_spec h⟩

end Oracle
end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.EllipticRank.Oracle.Defs
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth

namespace Oracle

abbrev Eye := Observer Ready

def master : Eye := has.choose

theorem spec : Spec master := has.choose_spec

structure Site where
  contains : Eye → Prop
  often : master.around.Eventually contains

instance : Membership Eye Site := ⟨Site.contains⟩

def Site.all : Site := ⟨fun _ => True, Filter.Eventually.of_forall (fun _ => trivial)⟩

def Site.inter (S T : Site) : Site :=
  ⟨fun t => t ∈ S ∧ t ∈ T, S.often.and T.often⟩

def Guarded (x : (fixed Real)) :=
  Thin x ∧ Much (max x 0) 1 precision

structure Safe (S : Site) (G : Scale) (f : Read) : Prop where
  guard : Low G → ∀ t ∈ S, Guarded (t.eval f)
  const : (¬Low G) → ∀ w, master.eval f = f w

structure Offers (S : Site) {G : Scale} (m : Menu) (x : G.R) : Prop where
  safe : ∀ f ∈ m, Safe S G f
  le : ∀ f ∈ m, AlmostLE G.v (master.eval f) x.val
  attain : ∃ f ∈ m, AlmostEq G.v (master.eval f) x.val

variable {S T : Site} {G : Scale} {m : Menu} {x : G.R}

theorem Offers.shrink (o : Offers S m x) (ss : ∀ t ∈ T, t ∈ S) : Offers T m x where
  safe f h :=
    let g := o.safe f h
    ⟨fun l t ht => g.guard l t (ss t ht),g.const⟩
  le := o.le
  attain := o.attain

theorem Offers.left (o : Offers S m x) (T : Site) : Offers (S.inter T) m x :=
  o.shrink fun _ h => h.1

theorem Offers.right (o : Offers T m x) (S : Site) : Offers (S.inter T) m x :=
  o.shrink fun _ h => h.2

end Oracle

def Reward {I : Obj} {G : Scale} (f : I → G.R) :=
  ∃ S : Oracle.Site, ∃ m : (Arr I Oracle.Menu), ∀ i, Oracle.Offers S (m i) (f i)

def Global {I : Obj} {G : Scale} (f : I → G.R) :=
  ∃ r : (Arr I (fixed Real)), ∀ i, AlmostEq G.v (r i) (f i).val

end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.EllipticRank.Oracle.Realize
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth Lift ShelfModel Transfer Filter

namespace Oracle


def applyForm (σ : Hy Form) (f : Read) : Hy ℝ := coreApply σ f
def Normal (σ : Hy Form) := coreNormal σ
def Honors (σ : Hy Form) (t : Worlds) := coreHonors σ t
def subSet {α : Type u} (s t : Hy (Finset α)) := Truth (Lift.map₂ (· ⊆ ·) s t)

theorem subSet_rep {α : Type u} {j : Stage} {s t : Hy (Finset α)} {S T : Sample → Finset α}
    (hs : Rep j s S) (ht : Rep j t T) :
    Tr j (subSet s t) (fun i => S i ⊆ T i) :=
  rep_truth (rep_map₂ (fun a b : Finset α => a ⊆ b) hs ht)

theorem subSet.mem {α : Type u} {s t : Hy (Finset α)} {x : Hy α}
    (e : subSet s t) (h : inSet x s) : inSet x t := by
  obtain ⟨j,S,T,a,b⟩ := pair_rep_hy s t
  obtain ⟨r,X,f⟩ := (rep_std j α).exists_rep x
  have k := ((subSet_rep (a.reidx r) (b.reidx r)).mp e).and ((set_rep f (a.reidx r)).mp h)
  exact (set_rep f (b.reidx r)).mpr (k.mono fun _ q => q.1 q.2)

theorem subSet_union {α : Type u} [DecidableEq α] (s t : Hy (Finset α)) :
    subSet s (unionSet s t) ∧ subSet t (unionSet s t) := by
  obtain ⟨j,S,T,a,b⟩ := pair_rep_hy s t
  have h : Rep j (unionSet s t) (fun i => S i ∪ T i) := rep_map₂ (fun x y : Finset α => x ∪ y) a b
  exact ⟨(subSet_rep a h).mpr (Eventually.of_forall fun _ => Finset.subset_union_left),
    (subSet_rep b h).mpr (Eventually.of_forall fun _ => Finset.subset_union_right)⟩

theorem honors_rep {j : Stage} {σ : Hy Form} {t : Worlds} {S : Sample → Form}
    {T : Sample → World} {W : Sample → ℝ} (hs : Rep j σ S) (ht : Rep j t T) (hw : Rep j width W) :
    Tr j (Honors σ t) (fun i => Supports (S i) (fun w => (w.card : ℝ) ≤ W i ∧ T i ⊆ w)) :=
  rep_truth (rep_map₂ (fun s (z : ℝ × World) =>
    Supports s (fun w => (w.card : ℝ) ≤ z.1 ∧ z.2 ⊆ w)) hs (rep_map₂ Prod.mk hw ht))

theorem Honors.mono {σ : Hy Form} {t t' : Worlds}
    (h : Honors σ t') (ss : subSet t t') : Honors σ t := by
  obtain ⟨j,T,U,a,b⟩ := pair_rep_hy t t'
  obtain ⟨r,S,f⟩ := (rep_std j Form).exists_rep σ
  obtain ⟨q,W,g⟩ := (rep_std r.stage ℝ).exists_rep width
  have l := (a.reidx r).reidx q
  have k := (b.reidx r).reidx q
  have m := (honors_rep (f.reidx q) k g).mp h
  exact (honors_rep (f.reidx q) l g).mpr ((m.and ((subSet_rep l k).mp ss)).mono
    fun i e => e.1.mono (fun _ p => ⟨p.1,Finset.Subset.trans e.2 p.2⟩))

namespace Observer
variable {full : Prop} (ω : Observer full) {I : Obj}

def Realizes (σ : Hy Form) (s : Hy (Finset Reader)) (t : Worlds) :=
  Normal σ ∧ (full → Honors σ t) ∧
  ∀ f : Read, inSet (asReader f) s → ω.eval f = applyForm σ f

theorem Realizes.mono {σ : Hy Form} {s s' : Hy (Finset Reader)} {t t' : Worlds}
    (h : ω.Realizes σ s' t') (ss : subSet s s') (st : subSet t t') : ω.Realizes σ s t := by
  refine ⟨h.1,fun g => (h.2.1 g).mono st,fun f hf => h.2.2 f ?_⟩
  exact ss.mem hf

def realizations : Filter (Hy Form) where
  sets := {p | ∃ s t, Fits s ∧ Fits t ∧ ∀ σ, ω.Realizes σ s t → σ ∈ p}
  univ_sets := ⟨_,_,fits_empty,fits_empty,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨s,t,hs,ht,h⟩ ss
    exact ⟨s,t,hs,ht,fun σ r => ss (h σ r)⟩
  inter_sets := by
    classical
    rintro _ _ ⟨s,t,hs,ht,h⟩ ⟨s',t',hs',ht',h'⟩
    refine ⟨_,_,hs.union hs', ht.union ht', fun σ r =>
      ⟨h σ (r.mono ω ?_ ?_), h' σ (r.mono ω ?_ ?_)⟩⟩
    · exact (subSet_union _ _).1
    · exact (subSet_union _ _).1
    · exact (subSet_union _ _).2
    · exact (subSet_union _ _).2

instance : ω.realizations.NeBot := by
  constructor
  intro g
  have : (∅ : Set _) ∈ ω.realizations := by rw [g]; simp
  obtain ⟨s,t,hs,ht,h⟩ := this
  obtain ⟨σ,r⟩ := ω.realize s t hs ht
  exact h σ r

open Filter

theorem normal : ∀ᶠ σ in ω.realizations, Normal σ :=
  ⟨_,_,fits_empty,fits_empty,fun _ r => r.1⟩

theorem honors (h : full) {t : Worlds} (ht : Fits t) : ∀ᶠ σ in ω.realizations, Honors σ t :=
  ⟨_,t,fits_empty,ht,fun _ r => r.2.1 h⟩

theorem see (f : Read) : ∀ᶠ σ in ω.realizations, ω.eval f = applyForm σ f :=
  ⟨_,_,fits_singleton (asReader f),fits_empty,fun _ r => r.2.2 f (in_one _)⟩

theorem seeAll [Testable I] (f : (Arr I Read)) :
    ∀ᶠ σ in ω.realizations, ∀ i, ω.eval (f i) = applyForm σ (f i) := by
  obtain ⟨s,hs,h⟩ := fits_range (asReaders f)
  refine ⟨s,_,hs,fits_empty,fun _ r i => r.2.2 _ ?_⟩
  exact (h _).mpr ⟨i,asReaders_apply f i⟩


theorem legal_eval : Legal ω.eval := by
  apply legal_fun
  intro I f hf
  obtain ⟨f,rfl⟩ := hf.internal
  obtain ⟨σ,hσ⟩ := (ω.seeAll f).exists
  rw [funext hσ]
  have k : Plot (fun i => asReader (f i)) := by
    simp_rw [← asReaders_apply]
    exact (legal_ieval_const (asReaders f)).map (plot_id I)
  exact Lift.plot_map₂ (fun (a : Form) (r : Reader) => a r) (legal_auto σ I) k

end Observer
end Oracle
end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.Grid.Index
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w

open Filter ShelfModel Transfer Transfer.Prog

def FintObj (I : Obj.{u}) : Obj.{u} :=
  readType ((_ : PUnit.{1}) × (Type u)) (fun ρ => Fintype ρ.2) (push _ _ (fixed (Type u)) empty I)

set_option maxHeartbeats 1500000 in
theorem rep_FintObj {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI) :
    Rep j (FintObj I) (fun i => Fintype (aI i)) :=
  rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI)

def DecEqObj (I : Obj.{u}) : Obj.{u} :=
  readType ((_ : PUnit.{1}) × (Type u)) (fun ρ => DecidableEq ρ.2) (push _ _ (fixed (Type u)) empty I)

set_option maxHeartbeats 1500000 in
theorem rep_DecEqObj {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI) :
    Rep j (DecEqObj I) (fun i => DecidableEq (aI i)) :=
  rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI)

class HIdx (I : Obj) where
  idxFin : FintObj I
  idxDec : DecEqObj I

export HIdx (idxFin idxDec)


def FintObjFin (d : Hy ℕ) : FintObj (HFin d) :=
  Prog.read ((_ : PUnit.{1}) × (ℕ)) (fun ρ => Fintype (Fin ρ.2)) (fun ρ => inferInstance) (push _ _ (fixed ℕ) empty d) (FintObj (HFin d)) (by
    obtain ⟨j, ad, hd⟩ := exists_rep_hy d
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hd) (rep_FintObj (rep_hfin hd)))


def DecEqObjFin (d : Hy ℕ) : DecEqObj (HFin d) :=
  Prog.read ((_ : PUnit.{1}) × (ℕ)) (fun ρ => DecidableEq (Fin ρ.2)) (fun ρ => inferInstance) (push _ _ (fixed ℕ) empty d) (DecEqObj (HFin d)) (by
    obtain ⟨j, ad, hd⟩ := exists_rep_hy d
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hd) (rep_DecEqObj (rep_hfin hd)))


instance (d : Hy ℕ) : HIdx (HFin d) := ⟨FintObjFin d, DecEqObjFin d⟩

instance (priority := 50) (I : Obj) [HIdx I] : HFinite I := by
  obtain ⟨j,A,h⟩ := exists_rep_hy I
  obtain ⟨r,F,t⟩ := (rep_FintObj h).exists_rep (idxFin (I:=I))
  exact ⟨(rep_finite (h.reidx r)).mpr (Eventually.of_forall fun i => @Finite.of_fintype _ (F i))⟩

def HIdx.classical (I : Obj) [i : HFinite I] : HIdx I := by
  apply Classical.choice
  obtain ⟨j,A,h⟩ := exists_rep_hy I
  obtain ⟨r,_,e⟩ := reindex_of_eventually ((rep_finite h).mp i.out)
  exact ⟨⟨((rep_FintObj (h.reidx r)).exists_represented
      (fun a => @Fintype.ofFinite _ (e a))).choose,
    ((rep_DecEqObj (h.reidx r)).exists_represented
      (fun a => Classical.typeDecidableEq _)).choose⟩⟩

instance (α : Type*) [Fintype α] [DecidableEq α] : HIdx (fixed α) :=
  ⟨((rep_FintObj (rep_std .first α)).exists_represented (fun _ => inferInstance)).choose,
    ((rep_DecEqObj (rep_std .first α)).exists_represented (fun _ => inferInstance)).choose⟩

instance {I : Obj.{u}} {J : Obj.{v}} [HIdx I] [HIdx J] : HIdx (ProdObj I J) :=
  HIdx.classical _

private theorem repr_unique {I : Obj.{u}} {j : Stage} {A : Sample → Type u} (hi : Rep j I A)
    (s : ∀ i, Subsingleton (A i)) (x y : I) : x = y := by
  obtain ⟨r,X,hx⟩ := hi.exists_rep x
  obtain ⟨q,Y,hy⟩ := (hi.reidx r).exists_rep y
  exact ((hx.reidx q).eq_iff hy).mpr (Eventually.of_forall fun i => (s _).elim ..)

instance (I : Obj) : Subsingleton (HIdx I) := by
  constructor
  rintro ⟨f,d⟩ ⟨f',d'⟩
  obtain ⟨j,A,h⟩ := exists_rep_hy I
  rw [repr_unique (rep_FintObj h) (fun _ => inferInstance) f f',
      repr_unique (rep_DecEqObj h) (fun _ => inferInstance) d d']

instance (I : Obj.{u}) :
    Law (HIdx I) ((internalSpace Dyn.{u}).prod (internalSpace Dyn.{u})) :=
  Law.pull fun i => (@idxFin I i, @idxDec I i)

instance (I : Obj) : AllLegal (HIdx I) :=
  ⟨fun i => legal_all (@idxFin I i, @idxDec I i)⟩

theorem legal_idxFin : Legal (@idxFin) :=
  legal_fun fun _ _ _ => plot_fun fun _ _ _ h => h.1
theorem legal_idxDec : Legal (@idxDec) :=
  legal_fun fun _ _ _ => plot_fun fun _ _ _ h => h.2
theorem legal_idxMk : Legal (@HIdx.mk) :=
  legal_fun fun _ _ _ => plot_fun fun _ _ _ h => plot_fun fun _ r _ k => ⟨h.reindex r,k⟩

example : Legal (fun n => idxFin (I := HFin n)) :=
  legal_fun fun W _ h => plot_read _ _ _ (plot_push _ _ (legal_auto empty W) h)

end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.Grid.Array
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w

variable {I : Obj} {R : Type*}


open Filter Lift ShelfModel

private theorem arr_lift_exists {A : Type u} {B : Type v} {C : Type w} (op : A → B → C)
    (a : Arr I (fixed A)) (b : Arr I (fixed B)) :
    ∃ f : Arr I (fixed C), ∀ i, f i = Lift.map₂ op (a i) (b i) := by
  obtain ⟨j,K,h⟩ := exists_rep_hy I
  obtain ⟨r,F,u⟩ := (rep_arr h (rep_std j A)).exists_rep a
  obtain ⟨q,G,v⟩ := (rep_arr (h.reidx r) (rep_std _ B)).exists_rep b
  have t := (h.reidx r).reidx q
  obtain ⟨f,w⟩ := (rep_arr t (rep_std _ C)).exists_represented (fun i k => op (F (q i) k) (G i k))
  refine ⟨f,?_⟩
  intro i
  obtain ⟨s,X,e⟩ := t.exists_rep i
  have t := t.reidx s
  exact ((rep_ieval t (rep_std _ C) (w.reidx s) e).eq_iff (rep_map₂ op
    (rep_ieval t (rep_std _ A) ((u.reidx q).reidx s) e)
    (rep_ieval t (rep_std _ B) (v.reidx s) e))).mpr (Eventually.of_forall fun _ => rfl)

def arrLift {A : Type u} {B : Type v} {C : Type w} (op : A → B → C)
    (a : Arr I (fixed A)) (b : Arr I (fixed B)) : Arr I (fixed C) :=
  (arr_lift_exists op a b).choose

theorem arrLift_apply {A : Type u} {B : Type v} {C : Type w} (op : A → B → C)
    (a : Arr I (fixed A)) (b : Arr I (fixed B)) (i : I) :
    arrLift op a b i = Lift.map₂ op (a i) (b i) := (arr_lift_exists op a b).choose_spec _

instance [Zero R] : Zero (Arr I (fixed R)) := ⟨iconst I 0⟩
instance [One R] : One (Arr I (fixed R)) := ⟨iconst I 1⟩
instance [Add R] : Add (Arr I (fixed R)) := ⟨arrLift (· + ·)⟩
instance [Mul R] : Mul (Arr I (fixed R)) := ⟨arrLift (· * ·)⟩
instance [Sub R] : Sub (Arr I (fixed R)) := ⟨arrLift (· - ·)⟩
instance [Neg R] : Neg (Arr I (fixed R)) := ⟨fun a => arrLift (fun x _ => -x) a a⟩

namespace Arr
@[simp] theorem zero_apply [Zero R] (i : I) : (0 : Arr I (fixed R)) i = 0 := iconst_apply _ _
@[simp] theorem one_apply [One R] (i : I) : (1 : Arr I (fixed R)) i = 1 := iconst_apply _ _
@[simp] theorem add_apply [Add R] (x y : Arr I (fixed R)) (i : I) :
    (x+y) i = x i + y i := arrLift_apply (· + ·) x y i
@[simp] theorem mul_apply [Mul R] (x y : Arr I (fixed R)) (i : I) :
    (x*y) i = x i * y i := arrLift_apply (· * ·) x y i
@[simp] theorem sub_apply [Sub R] (x y : Arr I (fixed R)) (i : I) :
    (x-y) i = x i - y i := arrLift_apply (· - ·) x y i
@[simp] theorem neg_apply [Neg R] (x : Arr I (fixed R)) (i : I) :
    (-x) i = -x i := by
  rw [show -x = arrLift (fun a _ => -a) x x from rfl,arrLift_apply]
  obtain ⟨j,X,h⟩ := exists_rep_hy (x i)
  exact ((rep_map₂ (fun a _ => -a) h h).eq_iff (pn h)).mpr (Eventually.of_forall fun _ => rfl)
end Arr

instance [AddCommMonoid R] : AddCommMonoid (Arr I (fixed R)) :=
  { add_assoc := by intros; apply arr_ext; intro i; simp only [Arr.add_apply,add_assoc]
  , add_comm := by intros; apply arr_ext; intro i; simp only [Arr.add_apply,add_comm]
  , add_zero := by intros; apply arr_ext; intro i; simp
  , zero_add := by intros; apply arr_ext; intro i; simp
  , nsmul := nsmulRec }

instance [AddCommGroup R] : AddCommGroup (Arr I (fixed R)) where
  neg_add_cancel := by intros; apply arr_ext; intro i; simp
  sub := (· - ·)
  sub_eq_add_neg := by intros; apply arr_ext; intro i; simp only [Arr.sub_apply, Arr.add_apply, Arr.neg_apply,sub_eq_add_neg]
  zsmul := zsmulRec

instance [Semiring R] : Semiring (Arr I (fixed R)) where
  mul_assoc := by intros; apply arr_ext; intro i; simp only [Arr.mul_apply,mul_assoc]
  one_mul := by intros; apply arr_ext; intro i; simp
  mul_one := by intros; apply arr_ext; intro i; simp
  left_distrib := by intros; apply arr_ext; intro i; simp only [Arr.mul_apply,Arr.add_apply,mul_add]
  right_distrib := by intros; apply arr_ext; intro i; simp only [Arr.mul_apply,Arr.add_apply,add_mul]
  zero_mul := by intros; apply arr_ext; intro i; simp
  mul_zero := by intros; apply arr_ext; intro i; simp
  natCast n := iconst I (n : Hy R)
  natCast_zero := by apply arr_ext; intro i; simp
  natCast_succ k := by apply arr_ext; intro i; simp
  npow := npowRec

instance [Ring R] : Ring (Arr I (fixed R)) where
  intCast k := iconst I (k : Hy R)
  intCast_ofNat k := by apply arr_ext; intro i; simp; exact (iconst_apply (k : Hy R) i).symm
  intCast_negSucc k := by apply arr_ext; intro i; simp; exact (iconst_apply (k : Hy R) i).symm

instance [CommSemiring R] : CommSemiring (Arr I (fixed R)) where
  mul_comm := by intros; apply arr_ext; intro i; simp only [Arr.mul_apply,mul_comm]
instance [CommRing R] : CommRing (Arr I (fixed R)) where
  mul_comm := by intros; apply arr_ext; intro i; simp only [Arr.mul_apply,mul_comm]

variable {A : Type*}

instance [SMul A R] : SMul (Hy A) (Arr I (fixed R)) :=
  ⟨fun a x => arrLift (· • ·) (iconst I a) x⟩

theorem grid_smul [SMul A R] (a : Hy A) (x : Arr I (fixed R)) (i : I) :
    (a • x) i = Lift.map₂ (· • ·) a (x i) := by
  rw [show a • x = arrLift (· • ·) (iconst I a) x from rfl,arrLift_apply,iconst_apply]

theorem Arr.smul_apply [Semiring R] (a : Hy R) (x : Arr I (fixed R)) (i : I) :
    (a • x) i = a * x i := grid_smul a x i


theorem rep_arrLift {B : Type v} {C : Type w} {j : Stage} {K : Sample → Type u}
    {I : Obj.{u}} (hi : Rep j I K) (op : A → B → C)
    {a : Arr I (fixed A)} {b : Arr I (fixed B)}
    {F : ∀ i, K i → A} {G : ∀ i, K i → B} (ha : Rep j a F) (hb : Rep j b G) :
    Rep j (arrLift op a b) (fun i k => op (F i k) (G i k)) := by
  obtain ⟨f,hf⟩ := (rep_arr hi (rep_std _ C)).exists_represented (fun i k => op (F i k) (G i k))
  have e : arrLift op a b = f := by
    apply arr_ext
    intro k
    obtain ⟨r,X,h⟩ := hi.exists_rep k
    rw [arrLift_apply]
    have t := hi.reidx r
    exact ((rep_map₂ op (rep_ieval t (rep_std _ A) (ha.reidx r) h)
      (rep_ieval t (rep_std _ B) (hb.reidx r) h)).eq_iff
      (rep_ieval t (rep_std _ C) (hf.reidx r) h)).mpr (Eventually.of_forall fun _ => rfl)
  rw [e]; exact hf

private theorem paction [SMul A R] {j : Stage} {a : Hy A} {x : Hy R}
    {F : Sample → A} {X : Sample → R} (ha : Rep j a F) (hx : Rep j x X) :
    Rep j (Lift.map₂ (· • ·) a x) (fun i => F i • X i) :=
  rep_map₂ (fun s : A => fun t : R => s • t) ha hx

instance [Semiring A] [AddCommMonoid R] [Module A R] :
    Module (Hy A) (Arr I (fixed R)) :=
  { one_smul := by
      intro a
      apply arr_ext; intro i; rw [grid_smul]
      obtain ⟨j,X,h⟩ := exists_rep_hy (a i)
      exact ((paction (po (α:=A) j) h).eq_iff h).mpr (Eventually.of_forall fun _ => one_smul _ _)
  , mul_smul := by
      intro a b x
      apply arr_ext; intro i; rw [grid_smul,grid_smul,grid_smul]
      obtain ⟨j,F,G,f,g⟩ := pair_rep_hy a b
      obtain ⟨r,X,h⟩ := (rep_std j R).exists_rep (x i)
      have u := f.reidx r
      have v := g.reidx r
      exact ((paction (pm u v) h).eq_iff (paction u (paction v h))).mpr
        (Eventually.of_forall fun _ => mul_smul ..)
  , smul_zero := by
      intro a
      apply arr_ext; intro i; rw [grid_smul,Arr.zero_apply]
      obtain ⟨j,F,f⟩ := exists_rep_hy a
      exact ((paction f (pz (α:=R) j)).eq_iff (pz _)).mpr (Eventually.of_forall fun _ => smul_zero _)
  , smul_add := by
      intro a x y
      apply arr_ext; intro i; simp only [grid_smul,Arr.add_apply]
      obtain ⟨j,X,Y,u,v⟩ := pair_rep_hy (x i) (y i)
      obtain ⟨r,F,f⟩ := (rep_std j A).exists_rep a
      exact ((paction f (pa (u.reidx r) (v.reidx r))).eq_iff
        (pa (paction f (u.reidx r)) (paction f (v.reidx r)))).mpr
        (Eventually.of_forall fun _ => smul_add ..)
  , zero_smul := by
      intro x
      apply arr_ext; intro i; rw [grid_smul,Arr.zero_apply]
      obtain ⟨j,X,h⟩ := exists_rep_hy (x i)
      exact ((paction (pz (α:=A) j) h).eq_iff (pz _)).mpr (Eventually.of_forall fun _ => zero_smul _ _)
  , add_smul := by
      intro a b x
      apply arr_ext; intro i; simp only [grid_smul,Arr.add_apply]
      obtain ⟨j,F,G,f,g⟩ := pair_rep_hy a b
      obtain ⟨r,X,h⟩ := (rep_std j R).exists_rep (x i)
      exact ((paction (pa (f.reidx r) (g.reidx r)) h).eq_iff
        (pa (paction (f.reidx r) h) (paction (g.reidx r) h))).mpr
        (Eventually.of_forall fun _ => add_smul ..) }

end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.EllipticRank.Oracle.Eval
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth ShelfModel Transfer Filter Lift

namespace Oracle
variable {full : Prop} (ω : Observer full)


theorem apply_rep {j : Stage} {σ : Hy Form} {S : Sample → Form}
    {f : Read} {F : Sample → Reader} (hs : Rep j σ S) (hf : Rep j f F) :
    Rep j (applyForm σ f) (fun i => S i (F i)) :=
  rep_map₂ (fun (a : Form) (r : Reader) => a r) hs (repr_reader hf)

theorem normal_rep {j : Stage} {σ : Hy Form} {S : Sample → Form} (hs : Rep j σ S) :
    Tr j (Normal σ) (fun i => Supports (S i) (fun _ => True)) :=
  rep_truth (rep_map (fun a : Form => Supports a (fun _ => True)) hs)

@[simp] theorem Observer.eval_const (x : Hy ℝ) : ω.eval (iconst _ x) = x := by
  obtain ⟨σ,h,e⟩ := (ω.normal.and (ω.see (iconst _ x))).exists
  rw [e]
  obtain ⟨j,S,X,s,u⟩ := pair_rep_hy σ x
  have f := rep_iconst (rep_std j World) (rep_std j ℝ) u
  exact ((apply_rep s f).eq_iff u).mpr (((normal_rep s).mp h).mono fun _ w => w.const _)

@[simp] theorem Observer.eval_add (f g : Read) : ω.eval (f + g) = ω.eval f + ω.eval g := by
  obtain ⟨σ,h,a,b⟩ := ((ω.see (f+g)).and ((ω.see f).and (ω.see g))).exists
  rw [h,a,b]
  obtain ⟨j,S,s⟩ := exists_rep_hy σ
  obtain ⟨r,F,u⟩ := (rep_read j).exists_rep f
  obtain ⟨q,G,v⟩ := (rep_read r.stage).exists_rep g
  have s := (s.reidx r).reidx q
  have u := u.reidx q
  have t : Rep q.stage (f+g) (fun i => F (q i) + G i) :=
    rep_arrLift (rep_std _ World) (fun a b : ℝ => a+b) u v
  exact ((apply_rep s t).eq_iff (pa (apply_rep s u) (apply_rep s v))).mpr
    (Eventually.of_forall fun _ => map_add _ _ _)

@[simp] theorem Observer.eval_smul (x : Hy ℝ) (f : Read) : ω.eval (x • f) = x * ω.eval f := by
  obtain ⟨σ,h,e⟩ := ((ω.see (x • f)).and (ω.see f)).exists
  rw [h,e]
  obtain ⟨j,S,X,s,u⟩ := pair_rep_hy σ x
  obtain ⟨r,F,v⟩ := (rep_read j).exists_rep f
  have s := s.reidx r
  have u := u.reidx r
  have t : Rep r.stage (x • f) (fun i => X (r i) • F i) :=
    rep_arrLift (rep_std _ World) (fun a b : ℝ => a*b)
      (rep_iconst (rep_std _ World) (rep_std _ ℝ) u) v
  exact ((apply_rep s t).eq_iff (pm u (apply_rep s v))).mpr
    (Eventually.of_forall fun i => (S (r i)).map_smul _ _)

def Observer.functional : Read →ₗ[(fixed Real)] (fixed Real) where
  toFun := ω.eval
  map_add' := ω.eval_add
  map_smul' := ω.eval_smul

@[simp] theorem Observer.functional_apply (f : Read) : ω.functional f = ω.eval f := rfl

@[simp] theorem Observer.eval_zero : ω.eval 0 = 0 := ω.functional.map_zero
@[simp] theorem Observer.eval_neg (f : Read) : ω.eval (-f) = -ω.eval f := map_neg ω.functional f
@[simp] theorem Observer.eval_sub (f g : Read) : ω.eval (f-g) = ω.eval f - ω.eval g := map_sub ω.functional f g

def Bounded (f : Read) := ∃ b, ∀ w, |f w| ≤ b

theorem bounded_const (x : (fixed Real)) : Bounded (iconst _ x) :=
  ⟨|x|, fun _ => by simp⟩

variable {f g : Read}

theorem Bounded.neg (hf : Bounded f) : Bounded (-f) :=
  hf.imp fun _ h w => by rw [Arr.neg_apply,abs_neg]; exact h w

theorem Bounded.add (hf : Bounded f) (hg : Bounded g) : Bounded (f+g) :=
  let ⟨a,ha⟩ := hf
  let ⟨b,hb⟩ := hg
  ⟨a+b,fun w => by
    rw [Arr.add_apply]
    exact (abs_add_le ..).trans (add_le_add (ha w) (hb w))⟩

theorem Bounded.sub (hf : Bounded f) (hg : Bounded g) : Bounded (f-g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem Bounded.smul (hf : Bounded f) (x : (fixed Real)) : Bounded (x • f) :=
  let ⟨a,ha⟩ := hf
  ⟨|x| * a,fun w => by
    rw [Arr.smul_apply,abs_mul]
    exact mul_le_mul_of_nonneg_left (ha w) (abs_nonneg _)⟩


private theorem bounded_rep {j : Stage} {F : Sample → Reader} {b : Hy ℝ} {B : Sample → ℝ}
    (u : Rep j f F) (v : Rep j b B) (h : ∀ w, |f w| ≤ b) :
    ∀ᶠ i in base j, ∀ w, |F i w| ≤ B i := by
  refine (tr_all Worlds _ (fun w => |f w| ≤ b) (fun i w => |F i w| ≤ B i)
    (rep_std j World) ?_).mp h
  intro w r W e
  have t := rep_ieval (rep_std _ World) (rep_std _ ℝ) (u.reidx r) e
  simpa only [abs_eq_max_neg] using ple (pmax t (pn t)) (v.reidx r)

theorem Observer.eval_nonneg (hf : Bounded f) (h : ∀ w, 0 ≤ f w) : 0 ≤ ω.eval f := by
  obtain ⟨σ,n,e⟩ := (ω.normal.and (ω.see f)).exists
  rw [e]
  obtain ⟨b,hb⟩ := hf
  obtain ⟨j,S,B,s,u⟩ := pair_rep_hy σ b
  obtain ⟨r,F,v⟩ := (rep_read j).exists_rep f
  have s := s.reidx r
  have a := bounded_rep v (u.reidx r) hb
  have t := (tr_all Worlds _ (fun w => 0 ≤ f w) (fun i w => 0 ≤ F i w) (rep_std r.stage World)
    (fun _ q _ hw => ple (pz _) (rep_ieval (rep_std _ World) (rep_std _ ℝ) (v.reidx q) hw))).mp h
  apply (ple (pz _) (apply_rep s v)).mpr
  filter_upwards [(normal_rep s).mp n,a,t] with i hi ai ti
  exact hi.positive _ _ ai (fun w _ => ti w)

theorem Observer.eval_mono (hf : Bounded f) (hg : Bounded g)
    (h : ∀ w, f w ≤ g w) : ω.eval f ≤ ω.eval g :=
  sub_nonneg.mp ((ω.eval_sub ..) ▸ ω.eval_nonneg (hg.sub hf)
    (fun w => by rw [Arr.sub_apply,sub_nonneg]; exact h w))

theorem Observer.abs_eval_le {b : (fixed Real)} (h : ∀ w, |f w| ≤ b) : |ω.eval f| ≤ b := by
  have hf : Bounded f := ⟨b,h⟩
  rw [abs_le]
  exact ⟨(ω.eval_const (-b)).symm.le.trans (ω.eval_mono (bounded_const _) hf
      (fun w => by rw [iconst_apply]; exact (abs_le.mp (h w)).1)),
    (ω.eval_mono hf (bounded_const b)
      (fun w => by rw [iconst_apply]; exact (abs_le.mp (h w)).2)).trans (ω.eval_const b).le⟩

def Good (t w : Worlds) := rcard w ≤ width ∧ subSet t w

variable {t : Worlds}

theorem Observer.eval_nonneg_on (ready : full) (ht : Fits t) (hf : Bounded f)
    (h : ∀ w, Good t w → 0 ≤ f w) : 0 ≤ ω.eval f := by
  obtain ⟨σ,n,e⟩ := ((ω.honors ready ht).and (ω.see f)).exists
  rw [e]

  obtain ⟨b,hb⟩ := hf
  obtain ⟨j,S,B,s,u⟩ := pair_rep_hy σ b
  obtain ⟨r,F,v⟩ := (rep_read j).exists_rep f
  obtain ⟨q,T,d⟩ := (rep_std r.stage World).exists_rep t
  obtain ⟨z,W,l⟩ := (rep_std q.stage ℝ).exists_rep width
  have s := ((s.reidx r).reidx q).reidx z
  have d := d.reidx z
  have v := (v.reidx q).reidx z
  have a := bounded_rep v (((u.reidx r).reidx q).reidx z) hb
  have p := (tr_all Worlds _ (fun w => Good t w → 0 ≤ f w)
    (fun i w => ((w.card : ℝ) ≤ W i ∧ T (z i) ⊆ w) → 0 ≤ F (q (z i)) w)
    (rep_std z.stage World) (by
      intro w k Y hw
      exact tr_arrow _ _ _ _ (tr_and _ _ _ _ (ple (card_rep hw) (l.reidx k))
        (subSet_rep (d.reidx k) hw)) (ple (pz _)
          (rep_ieval (rep_std _ World) (rep_std _ ℝ) (v.reidx k) hw)))).mp h
  apply (ple (pz _) (apply_rep s v)).mpr
  filter_upwards [(honors_rep s d l).mp n,a,p] with i hi ai pi
  exact hi.positive _ _ ai pi

theorem Observer.eval_mono_on (ready : full) (ht : Fits t) (hf : Bounded f) (hg : Bounded g)
    (h : ∀ w, Good t w → f w ≤ g w) : ω.eval f ≤ ω.eval g := by
  rw [← sub_nonneg,← ω.eval_sub]
  apply ω.eval_nonneg_on ready ht (hg.sub hf)
  intro w hw
  rw [Arr.sub_apply,sub_nonneg]; exact h w hw

end Oracle
end OAI.NumberTheory.RankCircuits.NSA
end
end
-- OAI.NumberTheory.EllipticRank.Oracle.Global
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth

variable {G : Scale} {I J : Obj}
variable {f g : I → G.R}

theorem Legal.global [Testable I] (hf : Legal f) : Global f :=
  hf.approxRes

namespace Global

theorem congr (hf : Global f) (h : ∀ i, f i = g i) : Global g :=
  funext h ▸ hf

theorem of_approx (r : I → (fixed Real))
    (h : ∀ i, AlmostEq G.v (r i) (f i).val)
    (hr : IsInternal r := by assumption) : Global f :=
  let ⟨r,e⟩ := hr
  ⟨r,e ▸ h⟩

theorem res {r : I → (fixed Real)} (hm : ∀ i, G.Mod (r i))
    (hr : IsInternal r := by assumption) :
    Global (fun i => G.res (r i)) :=
  of_approx r (fun i => Scale.res_approx (hm i)) hr


theorem legal (hf : Global f) : Legal f :=
  let ⟨r,hr⟩ := hf
  legal_of_approx _ (legal_ieval_const r) hr

theorem const (x : G.R) : Global (fun _ : I => x) :=
  ⟨iconst I x.val, fun i => by rw [iconst_apply]; exact AlmostEq.refl _⟩

theorem pull (hf : Global f) (u : J → I) (hu : IsInternal u := by assumption) :
    Global (fun j => f (u j)) := by
  obtain ⟨u,rfl⟩ := hu
  obtain ⟨r,h⟩ := hf
  exact ⟨icomp r u,fun j => by rw [icomp_apply]; exact h _⟩

theorem add (hf : Global f) (hg : Global g) : Global (fun i => f i + g i) := by
  obtain ⟨r,hr⟩ := hf
  obtain ⟨s,hs⟩ := hg
  refine ⟨arrLift (fun a b : ℝ => (· + ·) a b) r s, fun i => ?_⟩
  rw [arrLift_apply,Scale.R.val_add]
  exact (hr i).add (hs i)

theorem sub (hf : Global f) (hg : Global g) : Global (fun i => f i - g i) := by
  obtain ⟨r,hr⟩ := hf
  obtain ⟨s,hs⟩ := hg
  refine ⟨arrLift (fun a b : ℝ => (· - ·) a b) r s, fun i => ?_⟩
  rw [arrLift_apply,Scale.R.val_sub]
  exact (hr i).sub (hs i)

theorem max (hf : Global f) (hg : Global g) : Global (fun i => max (f i) (g i)) := by
  obtain ⟨r,hr⟩ := hf
  obtain ⟨s,hs⟩ := hg
  refine ⟨arrLift (fun a b : ℝ => Max.max a b) r s, fun i => ?_⟩
  rw [arrLift_apply,Scale.R.val_max]
  exact (hr i).max (hs i)

theorem min (hf : Global f) (hg : Global g) : Global (fun i => min (f i) (g i)) := by
  obtain ⟨r,hr⟩ := hf
  obtain ⟨s,hs⟩ := hg
  refine ⟨arrLift (fun a b : ℝ => Min.min a b) r s, fun i => ?_⟩
  rw [arrLift_apply,Scale.R.val_min]
  exact (hr i).min (hs i)

theorem mul (hf : Global f) (hg : Global g) : Global (fun i => f i * g i) := by
  obtain ⟨r,hr⟩ := hf
  obtain ⟨s,hs⟩ := hg
  refine ⟨arrLift (fun a b : ℝ => (· * ·) a b) r s, fun i => ?_⟩
  rw [arrLift_apply,Scale.R.val_mul]
  exact (hr i).mul (hs i) ((hr i).bounded (f i).mod) ((hs i).bounded (g i).mod)

theorem neg (hf : Global f) : Global (fun i => -f i) :=
  ((const 0).sub hf).congr fun _ => zero_sub _

theorem abs (hf : Global f) : Global (fun i => |f i|) :=
  hf.max hf.neg

theorem pow (hf : Global f) (n : ℕ) : Global (fun i => f i ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const _
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem div_const (hf : Global f) (x : G.R) : Global (fun i => f i / x) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (const _)

theorem lift (hf : Global f) :
    ∃ r : (Arr I (fixed Real)), (∀ i, G.Mod (r i)) ∧ f = fun i => G.res (r i) :=
  let ⟨r,h⟩ := hf
  ⟨r,(fun i => (h i).bounded (f i).mod),funext fun i => (Scale.res_eq (h i)).symm⟩

private theorem mod_sqrt_global {x : Hy ℝ} (hx : G.Mod x) : G.Mod (hsqrt x) := by
  have y := (trop_hsqrt x).1
  have z := (trop_hsqrt x).2
  have h : G.Mod (hsqrt x ^ 2) := z.symm ▸ hx.max G.mod_zero
  rcases le_total (hsqrt x) 1 with e|e
  · exact Grow.of_abs_le (by rw [abs_of_nonneg y,abs_one]; exact e)
  · exact Grow.trans (Grow.of_abs_le (by
      rw [abs_of_nonneg y,abs_of_nonneg (sq_nonneg _),pow_two]
      exact le_mul_of_one_le_right y e)) h


private theorem unary (a : Arr I (fixed ℝ)) (op : ℝ → ℝ) :
    IsInternal (fun i => Lift.map op (a i)) := by
  refine ⟨arrLift (fun x _ => op x) a a, funext fun i => ?_⟩
  rw [arrLift_apply]
  obtain ⟨j,X,h⟩ := exists_rep_hy (a i)
  exact (Lift.rep_map op h).unique (Lift.rep_map₂ (fun x _ => op x) h h)

theorem sqrt (hf : Global f) : Global (fun i => (f i).sqrt) := by
  obtain ⟨r,h,rfl⟩ := hf.lift
  have m (i : I) : G.Mod (hsqrt (r i)) := mod_sqrt_global (h i)
  have p : IsInternal (fun i => hsqrt (r i)) := by
    have k := unary r Real.sqrt
    simp_rw [Lift.map_eq] at k
    exact k
  exact (res m p).congr fun i => Scale.res_sqrt (h i)

theorem inv (hf : Global f) (hne : ∀ i, f i ≠ 0) : Global (fun i => (f i)⁻¹) := by
  obtain ⟨r,h,rfl⟩ := hf.lift
  have n (i : I) : ¬ G.Tiny (r i) := by
    intro t
    apply hne i
    apply Scale.res_eq
    rw [Scale.R.val_zero,AlmostEq,sub_zero]
    exact t
  have m (i : I) : G.Mod (r i)⁻¹ := Scale.mod_inv_of_nontiny (n i)
  exact (res m (unary r (·⁻¹))).congr fun i => Scale.res_inv (h i) (n i)

theorem div (hf : Global f) (hg : Global g) (hne : ∀ i, g i ≠ 0) :
    Global (fun i => f i / g i) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hne)

theorem lift_nonneg (hf : Global f) (nn : ∀ i, 0 ≤ f i) :
    ∃ r : (Arr I (fixed Real)), (∀ i, 0 ≤ r i) ∧ (∀ i, AlmostEq G.v (r i) (f i).val) := by
  obtain ⟨s,h⟩ := hf
  refine ⟨arrLift (fun a b : ℝ => Max.max a b) (iconst I 0) s,?_,?_⟩
  · intro i
    rw [arrLift_apply,iconst_apply]
    exact le_max_left (0 : Hy ℝ) (s i)
  intro i
  rw [arrLift_apply,iconst_apply]
  have m : (0 : Hy ℝ) ≤ (f i).val := nn i
  have t := (AlmostEq.refl (g:=G.v) 0).max (h i)
  rw [max_eq_right m] at t
  exact t

theorem ite {p : I → Prop} [DecidablePred p] (hf : Global f) (hg : Global g)
    (hp : IsPredicate p := by assumption) :
    Global (fun i => if p i then f i else g i) := by
  classical
  obtain ⟨r,hr⟩ := hf
  obtain ⟨s,hs⟩ := hg
  obtain ⟨q,hq⟩ := hp
  obtain ⟨w,a,b⟩ := switch_exists q r s
  refine ⟨w,?_⟩
  intro i
  by_cases e : p i
  · simp only [if_pos e,a i ((hq i).mp e)]
    exact hr i
  · simp only [if_neg e,b i (mt (hq i).mpr e)]
    exact hs i

end Global
end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.EllipticRank.Oracle.Select
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth Scale Filter ShelfModel Lift

namespace Oracle

variable {S : Site} {G : Scale}

theorem precision_ge : 2 ≤ precision :=
  le_max_left ..


theorem precision_pos : 0 < precision := zero_lt_two.trans_le precision_ge

theorem ceiling_ge : 2 * precision ≤ ceiling := by
  obtain ⟨j,X,u⟩ := exists_rep_hy precision
  apply (ple (pm (rep_std j (2 : ℝ)) u) (rep_map Real.exp u)).mpr
  filter_upwards [(ple (pz j) u).mp precision_pos.le] with i hx
  calc
    2*X i ≤ (X i/2 + 1)^2 := by nlinarith [sq_nonneg (X i/2 - 1)]
    _ ≤ (Real.exp (X i/2))^2 := pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp _) _
    _ = _ := by rw [sq,← Real.exp_add,add_halves]

private theorem transport_inj {A B : Obj} (e : A = B) : Function.Injective (itransport A B e) := by
  subst e
  intro x y h
  simpa only [itransport_eq] using h

private theorem tiny_of_gap {x : Hy ℝ} (hx : 0 < x) (h : Much G.v 1 x) : G.Tiny x⁻¹ := by
  intro e
  have t := e.mul (Grow.refl x)
  rw [one_mul,inv_mul_cancel₀ hx.ne'] at t
  exact h t

private theorem gap_bound {g x y : Hy ℝ} (hy : 0 < y) (h : Much g x y) : |x| < y :=
  (Much.abs_lt h).trans_eq (abs_of_pos hy)

private theorem almost_of_tiny {x y t : Hy ℝ} (d : y - x ≤ t) (e : G.Tiny t) :
    AlmostLE G.v y x := by
  refine Grow.trans_much (Grow.of_abs_le ?_) (e.max G.tiny_zero)
  rw [abs_of_nonneg (le_max_right ..),abs_of_nonneg (le_max_right ..)]
  exact max_le_max d le_rfl

theorem Low.thin {x : Hy ℝ} (h : Low G) (m : G.Mod x) : Thin x := by
  have e : precision ≤ ceiling := by linarith only [precision_pos,ceiling_ge]
  have u : Grow G.v precision ceiling := Grow.of_abs_le (by
    rw [abs_of_pos precision_pos,abs_of_pos (precision_pos.trans_le e)]; exact e)
  exact fun a => h (u.trans (Grow.change a m))

theorem Wins.res {x y : Hy ℝ} (w : Wins x y) (h : Low G) (m : G.Mod y) :
    AlmostLE G.v y x := by
  have d : y - x ≤ 1/precision^2 * (precision - y) := by unfold Wins at w; linarith
  have t := tiny_of_gap precision_pos h
  apply almost_of_tiny d
  have e : 1/precision^2 * (precision - y) = precision⁻¹ - (precision⁻¹ * precision⁻¹) * y := by
    have p := precision_pos.ne'
    field_simp
    <;> ring
  rw [e]
  exact t.sub ((t.mul_mod t.mod).mul_mod m)

private theorem pos_mod {x y : Hy ℝ} (h : AlmostLE G.v x y) (m : G.Mod y) :
    G.Mod (max x 0) := by
  have d : G.Tiny (max (x-y) 0) := h
  apply Mod.of_between (d.mod.add m.abs) (le_max_right ..)
  exact max_le (by linarith only [le_max_left (x-y) 0,le_abs_self y])
    (add_nonneg (le_max_right ..) (abs_nonneg _))

private theorem bounded_between {x y : Hy ℝ} (h : AlmostLE G.v x y) (m : G.Mod x)
    (u : G.Mod (max y 0)) : G.Mod y := by
  have d : G.Tiny (max (x-y) 0) := h
  have t : G.Mod (max (-y) 0) := by
    apply Mod.of_between (d.mod.add m.abs) (le_max_right ..)
    exact max_le (by linarith only [le_max_left (x-y) 0,neg_le_abs x])
      (add_nonneg (le_max_right ..) (abs_nonneg _))
  have e : y = max y 0 - max (-y) 0 := by
    rcases le_total y 0 with a|a
    · rw [max_eq_right a,max_eq_left (neg_nonneg.mpr a),zero_sub,neg_neg]
    · rw [max_eq_left a,max_eq_right (neg_nonpos.mpr a),sub_zero]
  exact e.symm ▸ u.sub t

structure Viable (S : Site) (G : Scale) (m : Menu) : Prop where
  safe : ∀ f ∈ m, Safe S G f
  upper : ∀ f ∈ m, G.Mod (max (master.eval f) 0)
  has : ∃ f ∈ m, G.Mod (master.eval f)

structure Winner (G : Scale) (m : Menu) (f : Read) : Prop where
  mem : f ∈ m
  mod : G.Mod (master.eval f)
  beats : ∀ g ∈ m, AlmostLE G.v (master.eval g) (master.eval f)

variable {m : Menu} {x : G.R} {f : Read}

theorem Offers.viable (o : Offers S m x) : Viable S G m where
  safe := o.safe
  upper g hg := pos_mod (o.le g hg) x.mod
  has :=
    let ⟨g,hg,e⟩ := o.attain
    ⟨g,hg,e.bounded x.mod⟩

theorem Winner.attains (w : Winner G m f) (o : Offers S m x) :
    AlmostEq G.v (master.eval f) x.val := by
  obtain ⟨g,hg,e⟩ := o.attain
  exact (o.le _ w.mem).antisymm (e.symm.le.trans (w.beats g hg))

theorem Viable.winner (v : Viable S G m) (mem : f ∈ m)
    (b : ∀ g ∈ m, G.Mod (master.eval g) → AlmostLE G.v (master.eval g) (master.eval f)) :
    Winner G m f := by
  have mf : G.Mod (master.eval f) := by
    obtain ⟨g,hg,mg⟩ := v.has
    exact bounded_between (b g hg mg) mg (v.upper _ mem)
  refine ⟨mem,mf,fun g hg => ?_⟩
  by_cases mg : G.Mod (master.eval g)
  · exact b g hg mg
  exact AlmostLE.of_le (le_of_not_ge fun e => mg (bounded_between (AlmostLE.of_le e) mf (v.upper g hg)))


theorem Low.guarded {z : Hy ℝ} (h : Low G) (mz : G.Mod z) : Guarded z :=
  ⟨h.thin mz, fun k => h (Grow.change k (mz.max G.mod_zero))⟩

theorem Guarded.box {z : Hy ℝ} (h : Guarded z) : Box z := by
  have m : Grow (max z 0) (max z 0) 1 := Grow.base_of_le le_rfl
  have e := gap_bound precision_pos (Grow.trans_much (m.add (Grow.refl 1)) h.2)
  have p := precision_pos
  have c := ceiling_ge
  constructor
  · linarith only [le_max_left z 0,(le_abs_self _).trans_lt e]
  · have a : Grow z (2*z) 1 := by
      have k : Grow z 2 1 := Grow.weaken (grow_std (2 : ℝ))
      simpa only [mul_one] using k.mul (Grow.base_of_le (x:=z) le_rfl)
    have t := gap_bound (show 0 < ceiling from by linarith) (Grow.trans_much a h.1)
    linarith only [c,(abs_lt.mp t).1]

theorem Viable.nonempty (v : Viable S G m) : ∃ f, f ∈ m :=
  let ⟨g,hg,_⟩ := v.has
  ⟨g,hg⟩

theorem select_blank :
    ∃ p : (Arr Menu Read), ∀ (G : Scale) (m : Menu) {S : Site},
      Viable S G m → (∀ g ∈ m, master.eval g = g blank) → Winner G m (p m) := by
  obtain ⟨p,hp⟩ := optimizeBlank (1 / horizonH) (one_div_pos.mpr horizon_inf.1)
  refine ⟨p,fun G m _ v e => ?_⟩
  have b (g) (hg : g ∈ m) : g blank ≤ horizonH := by
    rw [← e _ hg]
    exact (le_max_left _ _).trans ((le_abs_self _).trans (gap_bound horizon_inf.1 (Grow.trans_much (v.upper g hg) G.below)).le)
  obtain ⟨mem,win⟩ := hp m v.nonempty ⟨_,b⟩
  refine v.winner mem (fun g hg _ => ?_)
  rw [e g hg,e _ mem]
  exact almost_of_tiny (sub_le_iff_le_add'.mpr (win g hg)) (by rw [one_div]; exact tiny_of_gap horizon_inf.1 G.below)

variable {I : Obj}

theorem select [Testable I] (m : (Arr I Menu)) (v : ∀ i, Viable S G (m i)) :
    ∃ p : (Arr Menu Read), ∀ i, Winner G (m i) (p (m i)) := by
  by_cases l : Low G
  swap
  · obtain ⟨p,hp⟩ := select_blank
    exact ⟨p,fun i => hp G _ (v i) (fun g hg => ((v i).safe g hg).const l _)⟩

  let a := itransport _ _ (congrArg (Arr I) menu_type) m
  obtain ⟨s,hs,h⟩ := fits_range a
  have h' (m' : Menu) : inSet (asMenu m') s ↔ ∃ i, m i = m' := by
    rw [h]
    apply exists_congr
    intro i
    rw [show a i = asMenu (m i) from move_eval menu_type m i]
    exact (transport_inj menu_type).eq_iff

  obtain ⟨p,hp⟩ := spec.opt s hs (S.often.mono (fun t ht m' hm => by
    obtain ⟨i,rfl⟩ := (h' m').mp hm
    exact ⟨(v i).nonempty,fun r hr => (((v i).safe r hr).guard l t ht).box⟩))
  refine ⟨p,fun i => ?_⟩
  obtain ⟨mem,win⟩ := hp _ ((h' _).mpr ⟨i,rfl⟩)
  exact (v i).winner mem (fun g hg mg => (win g hg).res l mg)

theorem attain [Testable I] {m : (Arr I Menu)} {x : I → G.R}
    (o : ∀ i, Offers S (m i) (x i)) :
    ∃ p : (Arr I Read), ∀ i, p i ∈ m i ∧ AlmostEq G.v (master.eval (p i)) (x i).val := by
  obtain ⟨p,hp⟩ := select m (fun i => (o i).viable)
  exact ⟨icomp p m,fun i => by rw [icomp_apply]; exact ⟨(hp i).mem, (hp i).attains (o i)⟩⟩

end Oracle
end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.EllipticRank.Oracle.Base
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth

open Oracle Filter Transfer ShelfModel Lift

variable {S : Site} {G : Scale} {I J : Obj} {f g : I → G.R}


theorem fixed_internal {A : Obj.{u}} {B : Obj.{v}} {X : Type u} {Y : Type v}
    (a : ∀ j, Rep j A (fun _ => X)) (b : ∀ j, Rep j B (fun _ => Y))
    (f : A → B) (F : X → Y)
    (p : ∀ {j : Stage} {x : A} {Z : Sample → X}, Rep j x Z → Rep j (f x) (fun i => F (Z i))) :
    IsInternal f := by
  obtain ⟨g,hg⟩ := (rep_arr (a .first) (b .first)).exists_represented (fun _ => F)
  refine ⟨g,funext fun x => ?_⟩
  obtain ⟨r,W,h⟩ := (a .first).exists_rep x
  exact (p h).unique (rep_ieval (a _) (b _) (hg.reidx r) h)

private theorem blank_internal : IsInternal (fun f : Read => f blank) :=
  fixed_internal rep_read (fun j => rep_std j ℝ) _ (fun f => f ∅)
    (fun h => rep_ieval (rep_std _ Oracle.World) (rep_std _ ℝ) h (rep_std _ (∅ : Oracle.World)))

private theorem const_internal : IsInternal (fun a : Hy ℝ => iconst Worlds a) :=
  fixed_internal (fun j => rep_std j ℝ) rep_read _ (fun a _ => a)
    (fun h => rep_iconst (rep_std _ Oracle.World) (rep_std _ ℝ) h)

namespace Reward

theorem congr (hf : Reward f) (h : ∀ i, f i = g i) : Reward g :=
  funext h ▸ hf

theorem of_menus (S : Site) (m : I → Menu)
    (o : ∀ i, Offers S (m i) (f i))
    (hm : IsInternal m := by assumption) : Reward f :=
  let ⟨m,e⟩ := hm
  ⟨S,m,e ▸ o⟩

theorem pull (hf : Reward f) (u : J → I) (hu : IsInternal u := by assumption) :
    Reward (fun j => f (u j)) := by
  obtain ⟨u,rfl⟩ := hu
  obtain ⟨S,m,o⟩ := hf
  exact ⟨S,icomp m u,fun j => by rw [icomp_apply]; exact o _⟩

theorem ite {p : I → Prop} [DecidablePred p] (hf : Reward f) (hg : Reward g)
    (hp : IsPredicate p := by assumption) :
    Reward (fun i => if p i then f i else g i) := by
  classical
  obtain ⟨S,m,om⟩ := hf
  obtain ⟨T,n,on⟩ := hg
  obtain ⟨q,hq⟩ := hp
  obtain ⟨w,a,b⟩ := switch_exists q m n
  refine ⟨S.inter T,w,?_⟩
  intro i
  by_cases e : p i
  · simp only [if_pos e,a i ((hq i).mp e)]
    exact (om i).left T
  · simp only [if_neg e,b i (mt (hq i).mpr e)]
    exact (on i).right S

theorem global [Testable I] (hf : Reward f) : Global f := by
  obtain ⟨S,m,o⟩ := hf
  obtain ⟨p,hp⟩ := attain o
  exact Global.of_approx (fun i => master.eval (p i)) (fun i => (hp i).2)
    (Legal.internal (legal_fun fun _ _ h => master.legal_eval.map ((legal_ieval_const p).map h)))

theorem legal (hf : Reward f) : Legal f := by
  apply legal_fun
  intro J x hx
  exact plot_iff_legal.mpr ((hf.pull x hx.internal).global.legal)

theorem global_of_blank {m : (Arr I Menu)} (o : ∀ i, Offers S (m i) (f i))
    (e : ∀ i, ∀ g ∈ m i, master.eval g = g blank) : Global f := by
  obtain ⟨p,hp⟩ := select_blank
  refine Global.of_approx (fun i => p (m i) blank) (fun i => ?_)
    (blank_internal.comp ((isInternal_arr p).comp (isInternal_arr m)))
  have w := hp G _ (o i).viable (e i)
  rw [← e i _ w.mem]
  exact w.attains (o i)

theorem global_of_high (hf : Reward f) (h : ¬Low G) : Global f :=
  let ⟨_,_,o⟩ := hf
  global_of_blank o (fun i g hg => ((o i).safe g hg).const h _)

end Reward

namespace Oracle


def single (r : Read) : Menu :=
  itransport _ _ menu_type.symm (Lift.map (fun y x : Reader => x = y) (asReader r))

theorem single_rep {j : Stage} {r : Read} {R : Sample → Reader} (hr : Rep j r R) :
    Rep j (single r) (fun i x => x = R i) :=
  rep_itransport (rep_std _ (Reader → Prop)) (rep_menu j) menu_type.symm (fun _ => rfl)
    (rep_map (fun y x : Reader => x = y) (repr_reader hr))

theorem single_internal : IsInternal single :=
  fixed_internal rep_read rep_menu _ (fun y x => x = y) (fun h => single_rep h)

@[simp] theorem mem_single {r g : Read} : g ∈ single r ↔ g = r := by
  obtain ⟨u,R,hr⟩ := (rep_read .first).exists_rep r
  obtain ⟨v,G,hg⟩ := (rep_read u.stage).exists_rep g
  have h := hr.reidx v
  exact (rep_truth (rep_ieval (rep_read _) (rep_std _ Prop) (single_rep h) hg)).trans
    (hg.eq_iff h).symm

theorem offers_single {r : Read} {x : G.R}
    (e : AlmostEq G.v (master.eval r) x.val)
    (h : Safe S G r) :
    Offers S (single r) x where
  safe g hg := by
    obtain rfl := mem_single.mp hg
    exact h
  le g hg := by obtain rfl := mem_single.mp hg; exact e.le
  attain := ⟨r,mem_single.mpr rfl,e⟩

end Oracle

theorem Reward.of_eval (low : Low G) (r : I → Read)
    (e : ∀ i, AlmostEq G.v (master.eval (r i)) (f i).val)
    (safe : ∀ᶠ ω in master.around, ∀ i, Guarded (ω.eval (r i)))
    (hr : IsInternal r := by assumption) :
    Reward f := by
  obtain ⟨r,rfl⟩ := hr
  exact of_menus ⟨_,safe⟩ (fun i => single (r i))
    (fun i => offers_single (e i) ⟨(fun _ _ g => g i), fun n => (n low).elim⟩)
    (single_internal.comp (isInternal_arr r))

theorem Reward.res_eval (low : Low G) {r : I → Read}
    (m : ∀ i, G.Mod (master.eval (r i)))
    (safe : ∀ᶠ ω in master.around, ∀ i, Guarded (ω.eval (r i)))
    (hr : IsInternal r := by assumption) :
    Reward (fun i => G.res (master.eval (r i))) :=
  .of_eval low r (fun i => Scale.res_approx (m i)) safe hr

theorem Global.reward (hf : Global f) : Reward f := by
  obtain ⟨r,h⟩ := hf
  refine Reward.of_menus Site.all (fun i => single (iconst _ (r i)))
    (fun i => offers_single (by simpa using h i) ⟨?_,by simp⟩)
    (single_internal.comp (const_internal.comp (isInternal_arr r)))
  intro l ω _
  rw [Observer.eval_const]
  exact l.guarded ((h i).bounded (f i).mod)

theorem Reward.const (x : G.R) : Reward (fun _ : I => x) :=
  (Global.const x).reward

theorem Legal.reward [Testable I] (hf : Legal f) : Reward f :=
  hf.global.reward

end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.EllipticRank.Oracle.Maximize
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth Filter ShelfModel Transfer Transfer.Prog Lift

variable {G : Scale} {I J : Obj} {f : I → G.R}


theorem curry_pred {p : J → I → Prop}
    (hp : IsPredicate (fun z : ProdObj J I => p (ifst z) (isnd z))) :
    ∃ q : Arr J (IPred I), p = fun j i => i ∈ q j := by
  obtain ⟨r,hr⟩ := hp
  obtain ⟨k,A,B,a,b⟩ := pair_rep_hy J I
  obtain ⟨v,R,h⟩ := (rep_arr (rep_prod a b) (rep_std _ Prop)).exists_rep r
  have a := a.reidx v
  have b := b.reidx v
  obtain ⟨q,t⟩ := (rep_arr a (rep_arr b (rep_std _ Prop))).exists_represented
    (fun n x y => R n (x,y))
  refine ⟨q,funext fun j => funext fun i => propext ?_⟩
  have e := hr (ipair j i)
  simp only [ifst_ipair,isnd_ipair] at e
  rw [e]
  obtain ⟨u,X,hx⟩ := a.exists_rep j
  obtain ⟨w,Y,hy⟩ := (b.reidx u).exists_rep i
  have a := (a.reidx u).reidx w
  have b := (b.reidx u).reidx w
  have m := rep_ieval (rep_prod a b) (rep_std _ Prop) ((h.reidx u).reidx w)
    (rep_ipair a b (hx.reidx w) hy)
  have z := rep_ieval a (rep_arr b (rep_std _ Prop)) ((t.reidx u).reidx w) (hx.reidx w)
  exact (rep_truth m).trans (rep_truth (rep_ieval b (rep_std _ Prop) z hy)).symm

private theorem choose_arr {j : Stage} {A : Sample → Type u} {B : Sample → Type v}
    {I : Obj.{u}} {J : Obj.{v}} (a : Rep j I A) (b : Rep j J B)
    (P : J → I → Prop) (R : ∀ n, B n → A n → Prop)
    (e : ∀ (x : J) (y : I) (r : Reidx j) (X : ∀ i, B (r i)) (Y : ∀ i, A (r i)),
      Rep r.stage x X → Rep r.stage y Y → Tr r.stage (P x y) (fun i => R (r i) (X i) (Y i)))
    (h : ∀ x, ∃ y, P x y) : ∃ g : Arr J I, ∀ x, P x (g x) := by
  have f := (tr_all J _ (fun x => ∃ y, P x y) (fun n x => ∃ y, R n x y) b (by
    intro x r X hx
    refine tr_ex I _ _ _ (a.reidx r) ?_
    intro y q Y hy
    exact e x y (r.comp q) _ _ (hx.reidx q) hy)).mp h
  obtain ⟨u,_,s⟩ := reindex_of_eventually f
  choose F hf using s
  obtain ⟨g,t⟩ := (rep_arr (b.reidx u) (a.reidx u)).exists_represented F
  refine ⟨g,?_⟩
  intro x
  obtain ⟨r,X,hx⟩ := (b.reidx u).exists_rep x
  have hg := rep_ieval ((b.reidx u).reidx r) ((a.reidx u).reidx r) (t.reidx r) hx
  exact (e x (g x) (u.comp r) _ _ hx hg).mpr (Eventually.of_forall fun i => hf _ _)

private theorem memP {j : Stage} {A : Sample → Type u} {I : Obj.{u}} (a : Rep j I A)
    {q : IPred I} {Q : ∀ i, A i → Prop} {y : I} {Y : ∀ i, A i}
    (hq : Rep j q Q) (hy : Rep j y Y) : Tr j (y ∈ q) (fun i => Q i (Y i)) :=
  rep_truth (rep_ieval a (rep_std _ Prop) hq hy)

namespace Oracle
variable {S : Site}


def poolFn {I : Obj.{u}} (m : Arr I Menu) : Arr (IPred I) Menu :=
  Prog.read ((ρ : ((_ : PUnit.{1}) × (Type u))) × (ρ.2 → Reader → Prop)) (fun ρ => (ρ.1.2 → Prop) → Reader → Prop) (fun ρ => fun (q : ρ.1.2 → Prop) (r : Reader) => ∃ k, q k ∧ ρ.2 k r) (push _ _ (Arr I Menu) (push _ _ (fixed (Type u)) empty I) m) (Arr (IPred I) Menu) (by
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, am, hm⟩ := (rep_arr hI (rep_menu j)).exists_rep m
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r1.stage)) (hI.reidx r1)) hm) (rep_arr (rep_arr (hI.reidx r1) (rep_std r1.stage Prop)) (rep_menu r1.stage)))

set_option maxHeartbeats 1500000 in
theorem rep_poolFn {j : Stage}
    {I : Obj.{u}} {aI : (i : Sample) → Type u} (hI : Rep j I aI)
    {m : Arr I Menu} {am : (i : Sample) → (aI i) → Reader → Prop} (hm : Rep j m am) :
    Rep j (poolFn m) (fun i => fun (q : (aI i) → Prop) (r : Reader) => ∃ k, q k ∧ (am i) k r) :=
  Transfer.Prog.rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hI) hm)

def pool (m : Arr I Menu) (q : IPred I) : Menu := poolFn m q

theorem mem_pool {m : Arr I Menu} {q : IPred I} {r : Read} :
    r ∈ pool m q ↔ ∃ i ∈ q, r ∈ m i := by
  obtain ⟨j,A,a⟩ := exists_rep_hy I
  obtain ⟨u,M,h⟩ := (rep_arr a (rep_menu j)).exists_rep m
  obtain ⟨v,Q,g⟩ := (rep_arr (a.reidx u) (rep_std _ Prop)).exists_rep q
  obtain ⟨w,R,t⟩ := (rep_read v.stage).exists_rep r
  have a := ((a.reidx u).reidx v).reidx w
  have h := (h.reidx v).reidx w
  have g := g.reidx w
  have e := rep_ieval (rep_arr a (rep_std _ Prop)) (rep_menu _) (rep_poolFn a h) g
  refine (memP (rep_read _) e t).trans (Iff.symm ?_)
  refine tr_ex I _ _ _ a ?_
  intro i z X hx
  have d := rep_ieval (a.reidx z) (rep_menu _) (h.reidx z) hx
  exact tr_and _ _ _ _ (memP (a.reidx z) (g.reidx z) hx)
    (memP (rep_read _) d (t.reidx z))

variable {m : (Arr I Menu)} {q : IPred I}

theorem viable_pool (o : ∀ i, Offers S (m i) (f i))
    (ne : ∃ i, i ∈ q) : Viable S G (pool m q) where
  safe r h :=
    let ⟨i,_,hi⟩ := mem_pool.mp h
    (o i).safe r hi
  upper r h :=
    let ⟨i,_,hi⟩ := mem_pool.mp h
    (o i).viable.upper r hi
  has :=
    let ⟨i,hi⟩ := ne
    let ⟨r,hr,b⟩ := (o i).viable.has
    ⟨r,mem_pool.mpr ⟨i,hi,hr⟩,b⟩

theorem offers_pool (o : ∀ i, Offers S (m i) (f i))
    {x : G.R} (le : ∀ i ∈ q, f i ≤ x) (eq : ∃ i ∈ q, f i = x) :
    Offers S (pool m q) x where
  safe r h :=
    let ⟨i,_,hi⟩ := mem_pool.mp h
    (o i).safe r hi
  le r h :=
    let ⟨i,g,hi⟩ := mem_pool.mp h
    ((o i).le r hi).trans (.of_le (le i g))
  attain := by
    obtain ⟨i,g,rfl⟩ := eq
    obtain ⟨r,h,e⟩ := (o i).attain
    exact ⟨r, mem_pool.mpr ⟨i,g,h⟩, e⟩

end Oracle

open Oracle


private theorem family_select (q : Arr J (IPred I)) (m : Arr I Menu) (w : Arr J Read)
    (h : ∀ j, ∃ i ∈ q j, w j ∈ m i) :
    ∃ g : Arr J I, ∀ j, g j ∈ q j ∧ w j ∈ m (g j) := by
  obtain ⟨k,A,B,a,b⟩ := pair_rep_hy I J
  obtain ⟨r,Q,hq⟩ := (rep_arr b (rep_arr a (rep_std k Prop))).exists_rep q
  obtain ⟨u,M,hm⟩ := (rep_arr (a.reidx r) (rep_menu _)).exists_rep m
  obtain ⟨v,W,hw⟩ := (rep_arr ((b.reidx r).reidx u) (Oracle.rep_read _)).exists_rep w
  have a := ((a.reidx r).reidx u).reidx v
  have b := ((b.reidx r).reidx u).reidx v
  have hq := (hq.reidx u).reidx v
  have hm := hm.reidx v
  refine choose_arr a b (fun j i => i ∈ q j ∧ w j ∈ m i)
    (fun n j i => Q (u (v n)) j i ∧ M (v n) i (W n j)) ?_ h
  intro x y z X Y hx hy
  have l := rep_ieval (b.reidx z) (rep_arr (a.reidx z) (rep_std _ Prop)) (hq.reidx z) hx
  have n := rep_ieval (b.reidx z) (Oracle.rep_read _) (hw.reidx z) hx
  have t := rep_ieval (a.reidx z) (rep_menu _) (hm.reidx z) hy
  exact tr_and _ _ _ _ (memP (a.reidx z) l hy) (memP (Oracle.rep_read _) t n)

private theorem lift_pred (q : IPred I) :
    IsPredicate (fun z : ProdObj J I => isnd z ∈ q) := by
  obtain ⟨j,A,B,a,b⟩ := pair_rep_hy J I
  obtain ⟨r,Q,h⟩ := (rep_arr b (rep_std j Prop)).exists_rep q
  have a := a.reidx r
  have b := b.reidx r
  obtain ⟨p,hp⟩ := (rep_arr (rep_prod a b) (rep_std _ Prop)).exists_represented
    (fun n z => Q n z.2)
  refine ⟨p,fun z => ?_⟩
  obtain ⟨u,Z,t⟩ := (rep_prod a b).exists_rep z
  exact (memP (b.reidx u) (h.reidx u) (rep_isnd (a.reidx u) (b.reidx u) t)).trans
    (memP ((rep_prod a b).reidx u) (hp.reidx u) t).symm

theorem Reward.maximize [Testable J] (hf : Reward f) (p : J → I → Prop)
    (ne : ∀ j, ∃ i, p j i)
    (hp : IsPredicate (fun z : (ProdObj J I) => p (ifst z) (isnd z)) := by assumption) :
    ∃ g : (Arr J I), ∀ j, p j (g j) ∧ ∀ i, p j i → f i ≤ f (g j) := by
  obtain ⟨q,rfl⟩ := curry_pred hp
  obtain ⟨S,m,o⟩ := hf
  obtain ⟨n,en⟩ : IsInternal (fun j => pool m (q j)) :=
    (isInternal_arr (poolFn m)).comp (isInternal_arr q)
  obtain ⟨s,hs⟩ := select n (fun j => by
    rw [← en]
    exact viable_pool o (ne j))
  rw [← en] at hs
  have h (j) := mem_pool.mp (hs j).mem
  obtain ⟨g,hg⟩ : ∃ g : (Arr J I), ∀ j,
      g j ∈ q j ∧ s (pool m (q j)) ∈ m (g j) := by
    have e : ∀ j, ∃ i ∈ q j, (icomp s (icomp (poolFn m) q)) j ∈ m i := by
      intro j
      rw [icomp_apply,icomp_apply]
      exact h j
    simpa only [icomp_apply,pool] using family_select q m _ e
  refine ⟨g,fun j => ⟨(hg j).1,fun i hi => Scale.R.le_iff.mpr ?_⟩⟩
  obtain ⟨r,hr,e⟩ := (o i).attain
  exact (e.symm.le.trans ((hs j).beats r (mem_pool.mpr ⟨i,hi,hr⟩))).trans
    ((o _).le _ (hg j).2)

theorem Reward.exists_maxOn (hf : Reward f) (p : I → Prop)
    (ne : ∃ i, p i)
    (hp : IsPredicate p := by assumption) :
    ∃ i, p i ∧ ∀ k, p k → f k ≤ f i := by
  obtain ⟨q,hq⟩ := hp
  have : p = fun i => i ∈ q := funext fun i => propext (hq i)
  subst p
  obtain ⟨g,hg⟩ := hf.maximize (fun (_ : fixed Unit) i => i ∈ q) (fun _ => ne) (lift_pred q)
  exact ⟨_,hg (std ())⟩

theorem Reward.exists_max [Nonempty I] (hf : Reward f) : ∃ i, ∀ k, f k ≤ f i := by
  obtain ⟨i,_,h⟩ := hf.exists_maxOn (fun _ => True) (by simp)
    ⟨IPred.fullP,fun _ => iff_of_true trivial (IPred.mem_fullP _)⟩
  exact ⟨i,fun k => h k trivial⟩


private theorem approx_internal (q : Arr J (IPred I)) (r : Arr I (fixed ℝ))
    (ne : ∀ j, ∃ i, i ∈ q j) (bound : ∀ i, r i ≤ horizonH) :
    ∃ g : Arr J I, ∀ j, g j ∈ q j ∧ ∀ i ∈ q j, r i ≤ r (g j) + 1/horizonH := by
  obtain ⟨k,A,B,a,b⟩ := pair_rep_hy I J
  obtain ⟨u,Q,hq⟩ := (rep_arr b (rep_arr a (rep_std k Prop))).exists_rep q
  obtain ⟨v,R,hr⟩ := (rep_arr (a.reidx u) (rep_std _ ℝ)).exists_rep r
  obtain ⟨w,H,hh⟩ := (rep_std v.stage ℝ).exists_rep horizonH
  have a := ((a.reidx u).reidx v).reidx w
  have b := ((b.reidx u).reidx v).reidx w
  have hq := (hq.reidx v).reidx w
  have hr := hr.reidx w
  have e := (tr_all J _ (fun j => ∃ i, i ∈ q j)
    (fun n j => ∃ i, Q (v (w n)) j i) b (by
      intro j z X hx
      have t := rep_ieval (b.reidx z) (rep_arr (a.reidx z) (rep_std _ Prop)) (hq.reidx z) hx
      refine tr_ex I _ _ _ (a.reidx z) ?_
      intro i d Y hy
      exact memP ((a.reidx z).reidx d) (t.reidx d) hy)).mp ne
  have f := (tr_all I _ (fun i => r i ≤ horizonH) (fun n i => R (w n) i ≤ H n) a
    (fun i z Y hy => ple (rep_ieval (a.reidx z) (rep_std _ ℝ) (hr.reidx z) hy) (hh.reidx z))).mp bound
  have p := (plt (pz _) hh).mp horizon_inf.1
  obtain ⟨d,_,t⟩ := reindex_of_eventually (e.and (f.and p))
  have best := fun n x => approx_exists _ (R (w (d n))) (one_div_pos.mpr (t n).2.2)
    ((t n).1 x) ⟨_,fun i _ => (t n).2.1 i⟩
  choose F hf using best
  obtain ⟨g,hg⟩ := (rep_arr (b.reidx d) (a.reidx d)).exists_represented F
  refine ⟨g,?_⟩
  intro j
  obtain ⟨z,X,hx⟩ := (b.reidx d).exists_rep j
  have b := (b.reidx d).reidx z
  have a := (a.reidx d).reidx z
  have g1 := rep_ieval b a (hg.reidx z) hx
  have q1 := rep_ieval b (rep_arr a (rep_std _ Prop)) ((hq.reidx d).reidx z) hx
  have r1 := (hr.reidx d).reidx z
  have g2 := rep_ieval a (rep_std _ ℝ) r1 g1
  have bnd := pa g2 (pd (po _) ((hh.reidx d).reidx z))
  refine ⟨(memP a q1 g1).mpr (Eventually.of_forall fun n => (hf _ _).1),?_⟩
  intro i hi
  obtain ⟨c,Y,hy⟩ := a.exists_rep i
  have l := (memP (a.reidx c) (q1.reidx c) hy).mp hi
  exact (ple (rep_ieval (a.reidx c) (rep_std _ ℝ) (r1.reidx c) hy) (bnd.reidx c)).mpr
    (l.mono fun n e => (hf _ _).2 _ e)

theorem Global.maximize (hf : Global f) (p : J → I → Prop)
    (ne : ∀ j, ∃ i, p j i)
    (hp : IsPredicate (fun z : (ProdObj J I) => p (ifst z) (isnd z)) := by assumption) :
    ∃ g : (Arr J I), ∀ j, p j (g j) ∧ ∀ i, p j i → f i ≤ f (g j) := by
  obtain ⟨q,rfl⟩ := curry_pred hp
  obtain ⟨r,hr⟩ := hf
  have b (i : I) : r i ≤ horizonH := by
    have m := (hr i).bounded (f i).mod
    exact (le_abs_self _).trans ((Much.abs_lt (Grow.trans_much m G.below)).le.trans_eq
      (abs_of_pos horizon_inf.1))
  obtain ⟨g,hg⟩ := approx_internal q r ne b
  refine ⟨g,fun j => ⟨(hg j).1,fun i hi => Scale.R.le_iff.mpr ?_⟩⟩
  refine (hr i).symm.le.trans (AlmostLE.trans ?_ (hr (g j)).le)
  have d := (hg j).2 i hi
  have t : G.Tiny (1/horizonH) := by
    rw [one_div]
    intro e
    have k := e.mul (Grow.refl horizonH)
    rw [one_mul,inv_mul_cancel₀ horizon_inf.1.ne'] at k
    exact G.below k
  apply Grow.trans_much _ (t.max G.tiny_zero)
  apply Grow.of_abs_le
  rw [abs_of_nonneg (le_max_right ..),abs_of_nonneg (le_max_right ..)]
  exact max_le_max (by linarith only [d]) le_rfl

variable {g : J → G.R}

theorem Reward.of_max (hf : Reward f) (p : J → I → Prop)
    (le : ∀ j i, p j i → f i ≤ g j)
    (eq : ∀ j, ∃ i, p j i ∧ f i = g j)
    (hp : IsPredicate (fun z : (ProdObj J I) => p (ifst z) (isnd z)) := by assumption) :
    Reward g := by
  obtain ⟨q,rfl⟩ := curry_pred hp
  obtain ⟨S,m,o⟩ := hf
  exact of_menus S (fun j => pool m (q j)) (fun j => offers_pool o (le j) (eq j))
    ((isInternal_arr (poolFn m)).comp (isInternal_arr q))

theorem Global.of_max (hf : Global f) (p : J → I → Prop)
    (le : ∀ j i, p j i → f i ≤ g j)
    (eq : ∀ j, ∃ i, p j i ∧ f i = g j)
    (hp : IsPredicate (fun z : (ProdObj J I) => p (ifst z) (isnd z)) := by assumption) :
    Global g := by
  obtain ⟨s,h⟩ := hf.maximize p (fun j => (eq j).imp (fun _ => And.left)) hp
  refine (hf.pull s (isInternal_arr s)).congr fun j => le_antisymm (le j _ (h j).1) ?_
  obtain ⟨i,hi,e⟩ := eq j
  exact e ▸ (h j).2 i hi

end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.EllipticRank.Oracle.Context
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open ShelfModel Filter Transfer

def Boxed {I : Obj} {D : I → Obj} (x : ∀ i, D i) :=
  IsInternal (fun i => ibox (x i))

variable {I : Obj.{u}} {D : I → Obj.{v}}

theorem IsInternal.opack_apply {J : Obj} {f : I → J} (h : IsInternal f) (i : I) :
    opack f i = f i := ipack_apply_of_internal h i

def IsInternal.sec (h : IsInternal D) (x : ISections D) (i : I) : D i :=
  itransport _ _ (h.opack_apply i) (deval (B := opack D) x i)

theorem IsInternal.sec_ext (h : IsInternal D) {x y : ISections D}
    (e : ∀ i, h.sec x i = h.sec y i) : x = y := by
  refine darr_ext (B := opack D) fun i => ibox_inj ?_
  simpa [sec] using congrArg ibox (e i)

variable {x : ∀ i, D i}


theorem Boxed.family (hx : Boxed x) : IsInternal D := by
  have b : IsInternal (@Dyn.type.{v}) :=
    fixed_internal (fun j => rep_std j GermKit.D.{v}) (fun j => rep_std j (Type v))
      _ GermKit.D.type (fun h => rep_dyn h)
  have k : IsInternal (fun i => Dyn.type (ibox (x i))) := IsInternal.comp b hx
  simpa only [Dyn.type_ibox] using k

def Boxed.code (hx : Boxed x) : ISections D :=
  Dyn.unpack (opack D) (opack fun i => ibox (x i)) fun i => by
    rw [IsInternal.opack_apply hx, hx.family.opack_apply, Dyn.type_ibox]

@[simp] theorem IsInternal.sec_code (h : IsInternal D) (hx : Boxed x) (i : I) :
    h.sec hx.code i = x i := by
  apply ibox_inj
  unfold sec Boxed.code
  rw [ibox_itransport, Dyn.unpack_apply, IsInternal.opack_apply hx]

theorem Boxed.sections (hx : Boxed x) :
    ∃ y : ISections D, ∃ h : IsInternal D, x = h.sec y :=
  ⟨hx.code, hx.family, funext fun _ => (IsInternal.sec_code ..).symm⟩


theorem IsInternal.boxed {J : Obj} {f : I → J} (h : IsInternal f) : Boxed f := by
  unfold Boxed
  simp_rw [ibox_apply]
  exact (isInternal_arr (iboxFn J)).comp h

theorem Boxed.internal {J : Obj} {f : I → J} (h : Boxed f) : IsInternal f := by
  obtain ⟨g,e⟩ := h
  obtain ⟨w,z⟩ := unbox_arr (B:=J) g (fun i => ⟨f i,congrFun e i⟩)
  exact ⟨w,funext fun i => ibox_inj ((congrFun e i).trans (z i).symm)⟩

theorem Boxed.pull (hx : Boxed x) {J : Obj} {u : J → I} (hu : IsInternal u) :
    Boxed (fun j => x (u j)) :=
  IsInternal.comp hx hu

theorem Legal.isBoxed [Testable I] (hx : Legal x) : Boxed x :=
  hx.boxed.internal


theorem Boxed.legal (hx : Boxed x) : Legal x :=
  legal_fun fun _ _ h => IsInternal.comp hx h.internal

def Extend (D : I → Obj.{v}) : Obj := ISigma (opack D)

def Extend.index (p : Extend D) : I := ISigma.fst (A := opack D) p

namespace IsInternal

open Extend

def slot (h : IsInternal D) (p : Extend D) : D (index p) :=
  itransport _ _ (h.opack_apply (index p)) (ISigma.snd p)

def pair (h : IsInternal D) (i : I) (k : D i) : Extend D :=
  ISigma.mk i (itransport _ _ (h.opack_apply i).symm k)

@[simp] theorem index_pair (h : IsInternal D) (i : I) (k : D i) : index (h.pair i k) = i := by
  exact ISigma.fst_mk .. 

@[simp] theorem boxed_slot_pair (h : IsInternal D) (i : I) (k : D i) :
    ibox (h.slot (h.pair i k)) = ibox k := by
  unfold slot pair
  refine Eq.trans (ibox_itransport _ _ _ _) ?_
  exact (ISigma.apply_mk (A:=opack D) (fun _ x => ibox x) i
    (itransport _ _ (h.opack_apply i).symm k)).trans (ibox_itransport ..)

theorem slot_pair (h : IsInternal D) (i : I) (k : D i) :
    (⟨index (h.pair i k), h.slot (h.pair i k)⟩ : Σ j, D j) = ⟨i,k⟩ := by
  let aux {i j : I} {x : D i} {y : D j} (h : i = j) (e : ibox x = ibox y) :
      (⟨i,x⟩ : Σ j, D j) = ⟨j,y⟩ := by subst j; rw [ibox_inj e]
  apply aux (index_pair ..) (boxed_slot_pair ..)

theorem apply_pair (h : IsInternal D) {β : Sort w} (f : ∀ i, D i → β)
    (i : I) (k : D i) :
    f (index (h.pair i k)) (h.slot (h.pair i k)) = f i k :=
  congrArg (fun p : Σ j, D j => f p.1 p.2) (slot_pair ..)

@[simp] theorem pair_slot (h : IsInternal D) (p : Extend D) :
    h.pair (index p) (h.slot p) = p := by
  unfold pair slot
  let t := ISigma.snd (A := opack D) p
  have e : itransport _ _ (h.opack_apply (index p)).symm
      (itransport _ _ (h.opack_apply (index p)) t) = t :=
    ibox_inj ((ibox_itransport ..).trans (ibox_itransport ..))
  exact (congrArg (ISigma.mk (A := opack D) (index p)) e).trans (ISigma.eta p)

private theorem sigma_fields (A : Arr I (fixed (Type v))) :
    IsInternal (fun p : ISigma A => ISigma.fst p) ∧
    IsInternal (fun p : ISigma A => ibox (ISigma.snd p)) := by
  obtain ⟨j,X,u⟩ := exists_rep_hy I
  obtain ⟨r,F,h⟩ := (rep_arr u (rep_std _ (Type v))).exists_rep A
  have a := u.reidx r
  have b := rep_sigma a h
  obtain ⟨g,m⟩ := (rep_arr b a).exists_represented (fun _ t => t.1)
  obtain ⟨k,d⟩ := (rep_arr b (rep_std _ GermKit.D.{v})).exists_represented
    (fun n t => GermKit.D.mk (F n t.1) t.2)
  refine ⟨⟨g,funext fun p => ?_⟩,⟨k,funext fun p => ?_⟩⟩
  · obtain ⟨q,Y,hp⟩ := b.exists_rep p
    exact (rep_sfst (a.reidx q) (h.reidx q) hp).unique
      (rep_ieval (b.reidx q) (a.reidx q) (m.reidx q) hp)
  · obtain ⟨q,Y,hp⟩ := b.exists_rep p
    have v := rep_sfst (a.reidx q) (h.reidx q) hp
    have w := rep_ieval (a.reidx q) (rep_std _ (Type v)) (h.reidx q) v
    exact (rep_ibox w (rep_ssnd (a.reidx q) (h.reidx q) hp)).unique
      (rep_ieval (b.reidx q) (rep_std _ GermKit.D.{v}) (d.reidx q) hp)

theorem boxed_slot (h : IsInternal D) : Boxed h.slot := by
  have e : (fun p => ibox (h.slot p)) =
      (fun p : ISigma (opack D) => ibox (ISigma.snd p)) := funext fun _ => ibox_itransport ..
  unfold Boxed
  rw [e]
  exact (sigma_fields (opack D)).2

theorem index_internal (h : IsInternal D) : IsInternal (index (D := D)) :=
  (sigma_fields (opack D)).1

private theorem sigma_pair {J : Obj} (A : Arr I (fixed (Type v))) (f : Arr J I)
    (k : ∀ j, A (f j)) (h : Boxed k) :
    IsInternal (fun j => ISigma.mk (A := A) (f j) (k j)) := by
  obtain ⟨g,e⟩ := h
  have l : ∀ j, ∃ y : icomp A f j, ibox y = g j := fun j =>
    ⟨itransport _ _ (icomp_apply A f j).symm (k j), (ibox_itransport ..).trans (congrFun e j)⟩
  obtain ⟨d,hd⟩ := unbox_dep (B:=icomp A f) g l
  obtain ⟨j,X,Y,a,b⟩ := pair_rep_hy I J
  obtain ⟨r,F,hf⟩ := (rep_arr b a).exists_rep f
  obtain ⟨u,T,ht⟩ := (rep_arr (a.reidx r) (rep_std _ (Type v))).exists_rep A
  have a := (a.reidx r).reidx u
  have b := (b.reidx r).reidx u
  have hf := hf.reidx u
  have c := rep_icomp b a (rep_std _ (Type v)) ht hf
  obtain ⟨w,Z,hz⟩ := (rep_darr b c).exists_rep d
  have a := a.reidx w
  have b := b.reidx w
  have hf := hf.reidx w
  have ht := ht.reidx w
  obtain ⟨p,hp⟩ := (rep_arr b (rep_sigma a ht)).exists_represented
    (fun n y => ⟨F (u (w n)) y,Z n y⟩)
  refine ⟨p,funext fun i => ?_⟩
  have ek : k i = itransport _ _ (icomp_apply A f i) (d i) :=
    ibox_inj ((congrFun e i).trans ((ibox_itransport ..).trans (hd i)).symm)
  obtain ⟨q,L,hi⟩ := b.exists_rep i
  have t := rep_ieval (b.reidx q) (a.reidx q) (hf.reidx q) hi
  have o := rep_deval (b.reidx q) ((c.reidx w).reidx q) (hz.reidx q) hi
  have z := rep_itransport (rep_ieval (b.reidx q) (rep_std _ (Type v)) ((c.reidx w).reidx q) hi)
    (rep_ieval (a.reidx q) (rep_std _ (Type v)) (ht.reidx q) t) (icomp_apply A f i) (fun _ => rfl) o
  change ISigma.mk (A:=A) (f i) (k i) = p i
  rw [ek]
  exact (rep_smk (a.reidx q) (ht.reidx q) t z).unique
    (rep_ieval (b.reidx q) ((rep_sigma a ht).reidx q) (hp.reidx q) hi)

theorem pair_internal (h : IsInternal D) {J : Obj} {f : J → I} (hf : IsInternal f)
    {k : ∀ j, D (f j)} (hk : Boxed k) :
    IsInternal (fun j => h.pair (f j) (k j)) := by
  obtain ⟨f,rfl⟩ := hf
  apply sigma_pair (opack D) f (fun i => itransport _ _ (h.opack_apply _).symm (k i))
  unfold Boxed
  simp_rw [ibox_itransport]
  exact hk

variable (h : IsInternal D) {E : ∀ i, D i → Sort w}

def curry (f : ∀ p : Extend D, E (index p) (h.slot p)) (i : I) (k : D i) : E i k :=
  cast (h.apply_pair E i k) (f (h.pair i k))

@[simp] theorem curry_slot (f : ∀ p : Extend D, E (index p) (h.slot p)) (p : Extend D) :
    h.curry f (index p) (h.slot p) = f p := by
  apply eq_of_heq
  unfold curry
  apply (cast_heq _ _).trans
  rw [pair_slot]

theorem forall_slot (R : ∀ i, D i → Prop) :
    (∀ i k, R i k) ↔ (∀ p : Extend D, R (index p) (h.slot p)) :=
  ⟨fun g _ => g _ _, fun g i k => (h.apply_pair R i k).mp (g _)⟩

theorem internal_slot_pull {J N : Obj} {F : ∀ i, D i → N}
    (hF : IsInternal (fun p : Extend D => F (index p) (h.slot p)))
    {u : J → I} (hu : IsInternal u) {k : ∀ j, D (u j)} (hk : Boxed k) :
    IsInternal (fun j => F (u j) (k j)) := by
  simpa only [Function.comp_def, h.apply_pair F] using
    IsInternal.comp hF (h.pair_internal hu hk)

theorem boxed_slot_pull {J : Obj} {F : ∀ i, D i → Obj.{w}} {y : ∀ i k, F i k}
    (hF : Boxed (fun p : Extend D => y (index p) (h.slot p)))
    {u : J → I} (hu : IsInternal u) {k : ∀ j, D (u j)} (hk : Boxed k) :
    Boxed (fun j => y (u j) (k j)) :=
  h.internal_slot_pull (F := fun i k => ibox (y i k)) hF hu hk

include h in
theorem testable_extend [Testable I] [hD : ∀ i, Testable (D i)] : Testable (Extend D) := by
  have : ∀ i, Testable (ieval (opack D) i) := fun i => by rw [h.opack_apply]; exact hD i
  exact testable_sigma _ _

end IsInternal

end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.Rich.Petit
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
open Filter ShelfModel Transfer

def OnKernel {I : Obj} (R : I → I → Prop) :=
  ∃ P : Probe, ∃ r : (Arr I P), ∀ i j, r i = r j → R i j

structure Petit {I : Obj} {α : I → Type u} {S : Space} [∀ i, Law (α i) S]
    (x : ∀ i, α i) : Prop where
  legal : Legal x
  small : OnKernel (fun i j => HEq (x i) (x j))

variable {I : Obj} {R W : I → I → Prop}

theorem OnKernel.mp (h : OnKernel R) (f : ∀ i j, R i j → W i j) : OnKernel W :=
  let ⟨_,_,h⟩ := h
  ⟨_,_,fun _ _ e => f _ _ (h _ _ e)⟩

theorem OnKernel.pull (h : OnKernel R) {J : Obj} {f : J → I} (hf : IsInternal f) :
    OnKernel (fun i j => R (f i) (f j)) := by
  obtain ⟨f,rfl⟩ := hf
  obtain ⟨_,r,h⟩ := h
  exact ⟨_,icomp r f,fun _ _ e => h _ _ (by simpa using e)⟩

theorem OnKernel.test {J : Obj} [Testable J] {f : I → J} (hf : IsInternal f) :
    OnKernel (fun i j => f i = f j) := by
  obtain ⟨f,rfl⟩ := hf
  obtain ⟨P,r,s,e⟩ := Testable.exists_retract (A := J)
  exact ⟨P,icomp s f,fun _ _ h => by simpa only [icomp_apply,e] using congrArg r h⟩

theorem OnKernel.all (h : ∀ i j, R i j) : OnKernel R :=
  ⟨.solo, iconst I (std .unit),fun _ _ _ => h _ _⟩


theorem pair_internal {A : Obj.{v}} {B : Obj.{w}} (r : Arr I A) (s : Arr I B) :
    IsInternal (fun i => ipair (r i) (s i)) := by
  obtain ⟨k,X,Y,a,b⟩ := pair_rep_hy A B
  obtain ⟨v,Z,d⟩ := (rep_std k (Type _)).exists_rep I
  obtain ⟨p,F,f⟩ := (rep_arr d (a.reidx v)).exists_rep r
  obtain ⟨q,G,g⟩ := (rep_arr (d.reidx p) ((b.reidx v).reidx p)).exists_rep s
  have a := ((a.reidx v).reidx p).reidx q
  have b := ((b.reidx v).reidx p).reidx q
  have d := (d.reidx p).reidx q
  obtain ⟨t,h⟩ := (rep_arr d (rep_prod a b)).exists_represented (fun n x => (F (q n) x,G n x))
  refine ⟨t,funext fun i => ?_⟩
  obtain ⟨z,W,w⟩ := d.exists_rep i
  have h1 := rep_ieval (d.reidx z) (a.reidx z) ((f.reidx q).reidx z) w
  have h2 := rep_ieval (d.reidx z) (b.reidx z) (g.reidx z) w
  exact (rep_ipair (a.reidx z) (b.reidx z) h1 h2).unique
    (rep_ieval (d.reidx z) ((rep_prod a b).reidx z) (h.reidx z) w)

theorem OnKernel.and (h : OnKernel R) (g : OnKernel W) :
    OnKernel (fun i j => R i j ∧ W i j) := by
  obtain ⟨_,r,h⟩ := h
  obtain ⟨_,s,g⟩ := g
  apply (test (f := fun i => ipair (r i) (s i)) (pair_internal r s)).mp
  intro i j e
  exact ⟨h i j (by simpa using congrArg ifst e),g i j (by simpa using congrArg isnd e)⟩

theorem OnKernel.factor (h : OnKernel R) :
    ∃ P : Probe, ∃ u : (Arr P I), ∃ r : (Arr I P), ∀ i, R (u (r i)) i := by
  obtain ⟨P,r,h⟩ := h
  obtain ⟨j,A,B,a,b⟩ := pair_rep_hy I P.obj
  obtain ⟨z,F,hf⟩ := (rep_arr a b).exists_rep r
  have a := a.reidx z
  have b := b.reidx z
  obtain ⟨t,ht⟩ := (rep_arr b (rep_std _ Prop)).exists_represented
    (fun n y => ∃ x, F n x = y)
  have l := rep_isubtype b ht
  obtain ⟨u,g⟩ := (rep_arr l a).exists_represented (fun _ y => y.property.choose)
  obtain ⟨v,k⟩ := (rep_arr a l).exists_represented (fun n x => ⟨F n x,x,rfl⟩)
  refine ⟨⟨ISub t,inferInstance⟩,u,v,fun i => h _ _ ?_⟩
  obtain ⟨q,X,hx⟩ := a.exists_rep i
  have a := a.reidx q
  have b := b.reidx q
  have l := l.reidx q
  have m := rep_ieval a l (k.reidx q) hx
  have d := rep_ieval l a (g.reidx q) m
  exact ((rep_ieval a b (hf.reidx q) d).eq_iff (rep_ieval a b (hf.reidx q) hx)).mpr
    (Eventually.of_forall fun n =>
      (show ∃ y, F (q n) y = F (q n) (X n) from ⟨X n,rfl⟩).choose_spec)

variable {α : I → Type u} {S : Space} [∀ i, Law (α i) S] {x : ∀ i, α i}

theorem Legal.petit [Testable I] (h : Legal x) : Petit x :=
  ⟨h,(OnKernel.test (f := fun i : I => i) ⟨iid I,funext fun _ => (iid_apply _).symm⟩).mp (by rintro i _ rfl; rfl)⟩

theorem Petit.pull (h : Petit x) {J : Obj} (f : J → I) (hf : IsInternal f := by assumption) :
    Petit (fun j => x (f j)) :=
  ⟨legal_fun fun _ _ w => h.legal.map (hf.legal.map w),h.small.pull hf⟩

theorem Petit.factor {α : Type u} {S : Space} [Law α S] {x : I → α} (h : Petit x) :
    ∃ P : Probe, ∃ r : (Arr I P), ∃ y : P → α, Legal y ∧ x = fun i => y (r i) :=
  let ⟨_,u,r,e⟩ := h.small.factor
  ⟨_,r,_,(h.pull u (isInternal_arr u)).legal,funext fun _ => (eq_of_heq (e _)).symm⟩

theorem Petit.internal {J : Obj} {x : I → J} (h : Petit x) : IsInternal x := by
  obtain ⟨_,r,_,l,rfl⟩ := h.factor
  exact l.internal.comp (isInternal_arr r)

end OAI.NumberTheory.RankCircuits.NSA
end
end
