import Conjectures.Bsd.W28P709RoomTask.RoomLift.Tangent

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
   RADCOM C09, fan integration, jumps, mixed potential and the local slope theorem. -/

noncomputable section
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.LowerWaveFV1 (Packet Wave)
open scoped Quaternion

open Conjectures.Bsd.SeedC03 (HMat QMat QCol)
open Filter
open scoped Topology Quaternion Classical

namespace Conjectures.Bsd.SpineP677.C09

lemma col_mul_row_apply {ι κ : Type} (x : QCol ι) (y : QMat Unit κ) (i : ι) (j : κ) :
    (x * y) i j = x i () * y () j := by
  simp [QMat.mul_apply, finsum_eq_sum_of_fintype]

end Conjectures.Bsd.SpineP677.C09

/- C09/Center/Fan -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Sky.Tangent

open Filter MeasureTheory
open scoped Quaternion Classical Topology

variable {G : QGroup} {a : ℕ} {ι : Type}

section
variable {M : Type} [AddCommMonoid M] [StarAddMonoid M]

def fan (i : ι) (q : ι → M) : Edges ι M where
  toFun j k :=
    if j = i then if k = i then 0 else q k
    else if k = i then star (q j)
    else 0
  diag j := by by_cases h : j = i <;> simp [h]
  flip j k := by
    by_cases hj : j = i <;> by_cases hk : k = i <;> simp [hj,hk]

@[simp] lemma fan_left {i : ι} (q : ι → M) {j : ι} (hj : j ≠ i) :
    fan i q i j = q j := by simp [fan,hj]

@[simp] lemma fan_right {i : ι} (q : ι → M) {j : ι} (hj : j ≠ i) :
    fan i q j i = star (q j) := by simp [fan,hj]

@[simp] lemma fan_away {i : ι} (q : ι → M) {j k : ι} (hj : j ≠ i) (hk : k ≠ i) :
    fan i q j k = 0 := by simp [fan,hj,hk]

lemma erase_fan (i : ι) (q : ι → M) :
    (fan i q).erase i = 0 :=
  Edges.ext fun j k => fan_away q j.2 k.2

end

/-- Moment tuple `(μ,ν,q,b)`. -/
abbrev Four := ℝ × ℝ × ℍ × ℝ

def pointM (z : Z G) : Four := (1,z.R,z.s,‖z.s‖)
def profileM (P : Profile G) : Four := (P.mass,P.comass,P.q,P.amp)
def packetM (p : Packet) : Four := (p.mass,p.comass,p.q,p.b)

lemma profileM_add (P Q : Profile G) : profileM (P+Q) = profileM P + profileM Q := by
  ext <;> simp [profileM]

lemma profileM_profile (p : Packet) (h : G.Full) :
    profileM (p.profile G) = packetM p := by
  rw [profileM, Packet.mass_profile, Packet.comass_profile, Packet.q_profile,
    Packet.amp_profile]
  · rfl
  all_goals exact h

lemma pointM_integral (P : Profile G) :
    Integrable (fun z => P z • pointM z) (kappa G) ∧
    (∫ z, P z • pointM z ∂kappa G) = profileM P := by
  simp only [pointM, Prod.smul_mk, smul_eq_mul, mul_one]
  simp_rw [mul_comm _ (Z.R _)]
  have hq := P.integrable_q.prodMk P.integrable_amp
  have hc := P.integrable_R.prodMk hq
  refine ⟨P.integrable.prodMk hc, ?_⟩
  rw [integral_pair P.integrable hc, integral_pair P.integrable_R hq,
    integral_pair P.integrable_q P.integrable_amp]
  rfl

lemma transfer (P : Profile G) (L : Four →L[ℝ] ℝ) (U : Set (Z G)) (hne : U.Nonempty)
    (hs : P.support ⊆ U) {α : Type} {l : Filter α} {f : α → ℝ} {c : ℝ}
    (h : ∀ z ∈ U, ALE l f (fun _ => P.mass * L (pointM z) + c)) :
    ALE l f (fun _ => L (profileM P) + c) := by
  obtain ⟨hi,hM⟩ := pointM_integral P
  rcases P.mass_nonneg.eq_or_lt with he|hp
  · have hm : profileM P = 0 := by
      rw [← hM]
      refine (integral_congr_ae ?_).trans (integral_zero ..)
      filter_upwards [P.mass_eq_zero_iff.mp he.symm] with z hz
      rw [show P z = 0 from hz, zero_smul]
    obtain ⟨z,hz⟩ := hne
    rw [hm,map_zero]
    simpa [← he] using h z hz
  apply ALE.of_eps
  intro ε hε
  obtain ⟨z,hz,hz'⟩ : ∃ z ∈ U, P.mass * L (pointM z) ≤ L (profileM P) + ε := by
    by_contra! hl
    let b := (L (profileM P) + ε) / P.mass
    have hb : P.mass * b ≤ L (profileM P) := by
      rw [← hM, ← L.integral_comp_comm hi, Profile.mass, ← integral_mul_const]
      refine integral_mono (P.integrable.mul_const b) (L.integrable_comp hi)
        (fun z => ?_)
      dsimp
      rw [map_smul, smul_eq_mul]
      by_cases hz : z ∈ P.support
      · exact mul_le_mul_of_nonneg_left
          ((div_le_iff₀' hp).mpr (hl z (hs hz)).le) (P.nonneg z)
      · simp [P.eq_zero_of_notMem_support hz]
    unfold b at hb
    rw [mul_div_cancel₀ _ hp.ne'] at hb
    linarith
  exact (h z hz).trans (ALE.const (by linarith))

variable (i : ι) (p : ι → Packet) (b : ι → ℝ)

def spokes (z : Z G) := fan i (fun j => (star (p j)).rt z)

variable [Fintype ι]

/-- Integrated mixed terms on fan. -/
def fanQ (m : Four) : HMat ι where
  mat := .ofMatrix (.of (fun j k => fan i (fun h => star (p h).q * m.2.2.1) k j))
  adj_mat := by apply QMat.ext; intro j k; simp [QMat.ofMatrix_apply, Edges.flip]

lemma fanQ_apply (m : Four) (j k : ι) :
    fanQ i p m j k = fan i (fun h => star (p h).q * m.2.2.1) k j := rfl

lemma fanQ_add (m n : Four) :
    fanQ i p (m+n) = fanQ i p m + fanQ i p n := by
  apply HMat.ext_apply; intro j k
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [fanQ_apply,hj,hk,mul_add]

lemma fanQ_smul (m : Four) (c : ℝ) :
    fanQ i p (c • m) = c • fanQ i p m := by
  apply HMat.ext_apply; intro j k
  by_cases hj : j = i <;> by_cases hk : k = i <;>
    simp [fanQ_apply,hj,hk]

open Finset

def fanWidth (m : Four) (j : ι) : ℝ :=
  b j * m.1 -
    if j = i then m.2.1 * ∑ k ∈ univ.erase i, (p k).mass
    else m.1 * (p j).comass

lemma fanWidth_add (m n : Four) :
    fanWidth i p b (m+n) = fanWidth i p b m + fanWidth i p b n := by
  funext j; by_cases h : j = i <;> simp [fanWidth,h] <;> ring

lemma fanWidth_smul (m : Four) (c : ℝ) :
    fanWidth i p b (c • m) = c • fanWidth i p b m := by
  funext j; by_cases h : j = i <;> simp [fanWidth,h] <;> ring

variable (a) in
def fanMat (m : Four) := fanQ i p m + wdiag a (fanWidth i p b m)

lemma fanWidth_point (z : Z G) :
    fanWidth i p b (pointM z) = b - (spokes i p z).fee := by
  funext j
  simp only [fanWidth,pointM,mul_one,one_mul,Pi.sub_apply,Edges.fee_eq_comass]
  by_cases hj : j = i
  · subst j
    rw [ite_eq_left rfl, ← add_sum_erase _ _ (mem_univ i), Edges.diag,
      Packet.comass_zero, zero_add, Finset.mul_sum]
    congr 1
    exact sum_congr rfl fun k hk => by simp [spokes,(mem_erase.mp hk).1]
  · rw [ite_eq_right hj, sum_eq_single i]
    · simp [spokes,hj]
    · intro k _ hk; simp [spokes,hj,hk]
    · simp

lemma fanMat_point (z : Z G) :
    fanMat a i p b (pointM z) = (spokes i p z).coeff a (b - (spokes i p z).fee) := by
  rw [fanMat, fanWidth_point, add_comm]
  apply HMat.ext_apply; intro j k
  by_cases hj : j = i <;> by_cases hk : k = i <;>
    simp [Edges.coeff_apply,fanQ_apply,spokes,pointM,hj,hk,sub_div]

def fanErr (r : ι → ℕ) (m : Four) : ℝ :=
  ∑ j ∈ univ.erase i,
    (m.2.2.2 * (p j).δ +
      if r i < r j then m.2.1 * (p j).mass else m.1 * (p j).comass)

lemma fanErr_add (r : ι → ℕ) (m n : Four) :
    fanErr i p r (m+n) = fanErr i p r m + fanErr i p r n := by
  unfold fanErr
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : r i < r j <;> simp [h] <;> ring

lemma fanErr_smul (r : ι → ℕ) (m : Four) (c : ℝ) :
    fanErr i p r (c • m) = c * fanErr i p r m := by
  unfold fanErr
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : r i < r j <;> simp [h] <;> ring

lemma sum_incident (f : ι → ι → ℝ) (hi : f i i = 0)
    (hoff : ∀ j k, j ≠ i → k ≠ i → f j k = 0) :
    ∑ j, ∑ k, f j k = ∑ j ∈ univ.erase i, (f i j + f j i) := by
  rw [← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase _ (f i) (mem_univ i), hi, zero_add, sum_add_distrib]
  congr 1
  exact sum_congr rfl fun j hj =>
    sum_eq_single_of_mem i (mem_univ _) fun k _ hk => hoff _ _ (mem_erase.mp hj).1 hk

lemma fanErr_point {r : ι → ℕ} (hr : r.Injective) (z : Z G) :
    fanErr i p r (pointM z) = (spokes i p z).err r := by
  rw [Edges.err_eq, sum_incident i]
  · unfold fanErr
    refine sum_congr rfl fun j hj => ?_
    have hj' := (mem_erase.mp hj).1
    rcases lt_or_gt_of_ne (hr.ne (Ne.symm hj')) with h|h
    · simp [h,h.le,h.not_ge,spokes,hj',pointM,Z.norm_s]
    · simp [h.not_gt,h.le,h.not_ge,spokes,hj',pointM,Z.norm_s]
  · simp
  · intro j k hj hk; simp [spokes,hj,hk]

lemma lim_fanQ (m : Four) :
    Tendsto (fun n => fanQ i (fun j => (p j).shrink n) m) atTop (𝓝 (fanQ i p m)) := by
  refine tendsto_entries.mpr fun j k => ?_
  simp only [fanQ_apply]
  by_cases hj : j = i <;> by_cases hk : k = i
  · subst j; subst k; simp
  · subst j; simp only [fan_right _ hk]
    exact ((p k).tendsto_q_shrink.star.mul_const _).star
  · subst k; simp only [fan_left _ hj]
    exact (p j).tendsto_q_shrink.star.mul_const _
  · simp only [fan_away _ hk hj]; exact tendsto_const_nhds

lemma lim_fanMat (m : Four) :
    Tendsto (fun n => fanMat a i (fun j => (p j).shrink n) b m)
      atTop (𝓝 (fanMat a i p b m)) := by
  unfold fanMat
  refine (lim_fanQ ..).add (((continuous_wdiag a).tendsto _).comp
    (tendsto_pi_nhds.mpr fun j => ?_))
  unfold fanWidth
  refine tendsto_const_nhds.sub ?_
  by_cases hj : j = i
  · simp only [ite_eq_left hj]
    exact (tendsto_finsetSum _ (fun k _ => (p k).tendsto_mass_shrink)).const_mul _
  · simp only [ite_eq_right hj]
    exact (p j).tendsto_comass_shrink.const_mul _

lemma lim_fanErr (r : ι → ℕ) (m : Four) :
    Tendsto (fun n => fanErr i (fun j => (p j).shrink n) r m)
      atTop (𝓝 (fanErr i p r m)) := by
  unfold fanErr
  refine tendsto_finsetSum _ fun j _ => ((p j).tendsto_δ_shrink.const_mul _).add ?_
  by_cases h : r i < r j
  · simp only [ite_eq_left h]; exact (p j).tendsto_mass_shrink.const_mul _
  · simp only [ite_eq_right h]; exact (p j).tendsto_comass_shrink.const_mul _

variable {S : Sky G a} {B : Edges ι Packet} {r : ι → ℕ} (T : Tangent S B r)

def fanRate : Four →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
  { toFun := fun m => T.lin (fanMat a i p b m) + T.N * fanErr i p r m
    map_add' := by
      intro m n
      simp [fanMat,fanQ_add,fanWidth_add,fanErr_add]; ring
    map_smul' := by
      intro c m
      simp [fanMat,fanQ_smul,fanWidth_smul,fanErr_smul]; ring }

lemma fanRate_eq (m : Four) :
    T.fanRate i p b m = T.lin (fanMat a i p b m) + T.N * fanErr i p r m := rfl

lemma fanRate_point (hr : r.Injective) (z : Z G) :
    T.fanRate i p b (pointM z) = T.bound (spokes i p z) (b-(spokes i p z).fee) := by
  rw [fanRate_eq,fanMat_point,fanErr_point _ _ hr]
  rfl

lemma lim_fanRate (m : Four) :
    Tendsto (fun n => T.fanRate i (fun j => (p j).shrink n) b m)
      atTop (𝓝 (T.fanRate i p b m)) :=
  ((T.lin.continuous.tendsto _).comp (lim_fanMat i p b m)).add
    ((lim_fanErr i p r m).const_mul _)

end Conjectures.Bsd.SpineP677.C09.Raw.Sky.Tangent

/- C09/Center/Jump -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Sky.Tangent

open Filter
open scoped Classical Topology

variable {G : QGroup} {a : ℕ} {ι : Type} [Fintype ι]
variable {S : Sky G a} [S.BaseLaw] {B : Edges ι Packet} {r : ι → ℕ}
variable (T : Tangent S B r)

lemma chain {R : Profile G → Profile G → Prop}
    (hrefl : ∀ P, R P P) (ht : ∀ P Q U, R P Q → R Q U → R P U)
    {W δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ P Q, S.regular P → S.regular Q → P ≤ Q → Q.mass < W →
      ∀ z, (Q-P).ThinAt z δ → R P Q)
    {P Q} (hp : S.regular P) (hq : S.regular Q) (hle : P ≤ Q) (hw : Q.mass < W) :
    R P Q := by
  obtain ⟨n,g,rfl,rfl,h⟩ := Basic.chain hp hq hle hδ
  have hg (j) (hj : j ≤ n) : S.regular (g j) ∧ R (g j) (g n) ∧ g j ≤ g n := by
    induction hj using Nat.decreasingInduction with
    | self => exact ⟨hq,hrefl _,le_rfl⟩
    | @of_succ j hj ih =>
      obtain ⟨hj',hr,z,hz⟩ := h j hj
      exact ⟨hr, ht _ _ _ (hs _ _ hr ih.1 hj'
        (lt_of_le_of_lt (Profile.mass_mono ih.2.2) hw) z hz) ih.2.1, hj'.trans ih.2.2⟩
  exact (hg 0 (Nat.zero_le n)).2.1

lemma rect (G : QGroup) (p : Packet) (m : ℕ) :
    ∃ δ > 0, ∀ z : Z G, ∀ F : Profile G, F.ThinAt z δ →
      (p.profile G).Rect (((star (p.shrink m)).rt z).profile G) F := by
  obtain ⟨δ,hδ,h⟩ := ((star p).shrink_compactlyBelow G m).thin_rect (Packet.lsc_profile G _)
  exact ⟨δ,hδ,fun _ _ hf => by simpa [Packet.star_shrink] using (h hf).rev⟩

def cut (p : ι → Packet) (m : ℕ) := fun j => (p j).shrink m

lemma rect_all (G : QGroup) (p : ι → Packet) (m : ℕ) :
    ∃ δ > 0, ∀ z : Z G, ∀ F : Profile G, F.ThinAt z δ → ∀ j,
      ((p j).profile G).Rect (((star (cut p m j)).rt z).profile G) F := by
  choose d hd hr using fun j => rect G (p j) m
  have hu : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ j, δ < d j :=
    eventually_all.mpr fun j => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hd j))
  obtain ⟨δ,hδ,h⟩ := (eventually_mem_nhdsWithin.and hu).exists
  exact ⟨δ,hδ,fun _ _ hf j => hr j _ _ (hf.mono (h j).le)⟩

def profiles (G : QGroup) (p : ι → Packet) := fun j => (p j).profile G

variable (i : ι) (p : ι → Packet) (b : ι → ℝ) {W : ℝ}

def row (P : Profile G) := Function.update (profiles G p) i P

lemma jump_shrink (hr : r.Injective)
    {P Q} (hp : S.regular P) (hq : S.regular Q) (hle : P ≤ Q) (hw : Q.mass < W)
    (m : ℕ) :
    ALE atTop (fun n => T.phi W b (row i p Q) n - T.phi W b (row i p P) n) (fun _ => T.fanRate i (cut p m) b (profileM Q - profileM P) +
        (S.price W Q - S.price W P) * T.diagFee i) := by
  obtain ⟨δ,hδ,hrect⟩ := rect_all G p m
  let L := T.fanRate i (cut p m) b
  let f U := T.phi W b (row i p U)
  let R P Q := ALE atTop (fun n => f Q n - f P n) (fun _ => L (profileM Q - profileM P) +
        (S.price W Q - S.price W P) * T.diagFee i)
  refine chain (R := R) ?_ ?_ (half_pos hδ) ?_ hp hq hle hw
  · intro P; simp only [R,sub_self,map_zero,zero_mul,add_zero]; exact ALE.rfl
  · intro P Q U h h'
    unfold R at *
    refine (h'.add h).mono_sub' (fun n => ?_)
    simp only [map_sub]
    exact le_of_eq (by ring)
  · intro P Q hp hq hle hw z hz
    unfold R
    rw [show profileM Q - profileM P = profileM (Q-P) from by
      rw [sub_eq_iff_eq_add, ← profileM_add, tsub_add_cancel_of_le hle]]
    refine transfer _ _ {y | (Q-P).ThinAt y δ} ⟨z,hz.mono (by linarith)⟩ ?_ ?_
    · intro y hy
      have hy' : 0 < (Q-P) y := lt_of_le_of_ne' ((Q-P).nonneg y) hy
      exact ⟨fun x => (hz.le x).trans (by linarith),
        fun {x} hx => (dist_triangle_right x y z).trans
          (by linarith [hz.dist_le hx,hz.dist_le hy'])⟩
    · intro y hy
      have hrow : ∀ j, S.regular (row i p P j) := by
        intro j; by_cases hj : j = i
        · simpa [row,hj]
        · simpa [row,hj,profiles] using Basic.regular_profile (S := S) (p j)
      have hinc : ∀ j, j ≠ i →
          (row i p P j).Rect ((spokes i (cut p m) y i j).profile G)
            (row i p Q i - row i p P i) := by
        intro j hj; simpa [row,hj,profiles,spokes] using hrect y _ hy j
      unfold L
      rw [T.fanRate_point _ _ _ hr, Profile.mass_sub hle]
      simpa [row,f] using T.layer (spokes i (cut p m) y) i (erase_fan ..) b
        (row i p P) (row i p Q) hrow (by simpa [row])
        (by intro j hj; simp [row,hj]) (by simpa [row]) hinc
        (W := W) (by simpa [row])

def phiP (W : ℝ) (b : ι → ℝ) (p : ι → Packet) :=
  T.phi W b (profiles G p)

def pr (S : Sky G a) (W : ℝ) (p : Packet) := S.price W (p.profile G)

/-- Effect of adding one packet. -/
lemma jump (hr : r.Injective)
    (q : ι → Packet) (u : Packet) (hi : q i = p i + u) (hj : ∀ j, j ≠ i → q j = p j)
    (hw : (q i).mass < W) :
    ALE atTop (fun n => T.phiP W b q n - T.phiP W b p n) (fun _ => T.fanRate i p b (packetM u) + (pr S W (q i) - pr S W (p i)) * T.diagFee i) := by
  have hle : (p i).profile G ≤ (q i).profile G := by
    rw [hi, Packet.profile_add]; exact le_self_add
  have hf := Basic.full' (S := S)
  have hw' : ((q i).profile G).mass < W := by
    rwa [Packet.mass_profile _ hf]
  have hp : row i p ((p i).profile G) = profiles G p := by
    funext j; by_cases h : j = i <;> simp [row,h,profiles]
  have hq : row i p ((q i).profile G) = profiles G q := by
    funext j; by_cases h : j = i
    · simp [row,h,profiles]
    · simp [row,h,profiles,hj j h]
  have hm : profileM ((q i).profile G) - profileM ((p i).profile G) = packetM u := by
    rw [hi, Packet.profile_add, profileM_add, add_sub_cancel_left, profileM_profile _ hf]
  apply ALE.of_eps
  intro ε hε
  obtain ⟨m, hm'⟩ :=
    ((T.lim_fanRate i p b (packetM u)).eventually_lt_const (lt_add_of_pos_right _ hε)).exists
  have hs := T.jump_shrink i p b hr (Basic.regular_profile _) (Basic.regular_profile _) hle hw' m
  rw [hp,hq,hm] at hs
  refine hs.trans (ALE.const ?_)
  rw [add_right_comm _ _ ε]
  exact add_le_add_left hm'.le _

end Conjectures.Bsd.SpineP677.C09.Raw.Sky.Tangent

/- C09/Center/Potential -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Sky.Tangent

open Filter Finset
open scoped Quaternion Classical Topology

variable {G : QGroup} {a : ℕ} {ι : Type} [Fintype ι]
variable (S : Sky G a) (W : ℝ) (b : ι → ℝ) (p q : ι → Packet)

/-- Effective probe width (before scaling). -/
def remW := W - ∑ j, (p j).mass

def adjust (j : ι) := b j - (p j).comass

/-- Mixed-degree potential, diagonal before dividing by a.
This is the energy at effective width W - mass. -/
def selfE (P : Packet) := pr S W P - (W-P.mass)*P.comass

def energyMat : HMat ι where
  mat := .ofMatrix (Matrix.of (fun j k =>
    if j = k then ((selfE S W (p j) / a : ℝ) : ℍ)
    else star (p j).q * (p k).q))
  adj_mat := by
    apply QMat.ext; intro j k
    by_cases hj : j = k
    · subst k; simp [QMat.ofMatrix_apply, -Quaternion.coe_div]
    · simp [QMat.ofMatrix_apply, hj,Ne.symm hj]

lemma energyMat_apply (j k : ι) :
    energyMat S W p j k = if j = k then ((selfE S W (p j) / a : ℝ) : ℍ)
      else star (p j).q * (p k).q := rfl

def potential := energyMat S W p - wdiag a (remW W p • adjust b p)

lemma potential_diag (j : ι) :
    potential S W b p j j =
      (((selfE S W (p j) - remW W p * adjust b p j) / a : ℝ) : ℍ) := by
  unfold potential
  change energyMat S W p j j - wdiag _ _ j j = _
  rw [energyMat_apply, ite_eq_left rfl, wdiag_diag, ← Quaternion.coe_sub,
      sub_div]
  rfl

lemma mass_lt_pos (h : 0 < remW W p) (i : ι) : (p i).mass < W :=
  lt_of_le_of_lt (single_le_sum (fun j _ => (p j).mass_nonneg) (mem_univ i))
    (sub_pos.mp h)

lemma remW_add : remW W (p+q) ≤ remW W p := by
  unfold remW
  apply sub_le_sub_left
  refine sum_le_sum fun j _ => ?_
  rw [Pi.add_apply,Packet.mass_add]
  exact le_add_of_nonneg_right (Packet.mass_nonneg _)

def pairCost (r : ι → ℕ) (j k : ι) :=
  if j = k then 0 else
    (p j).b * (p k).δ + if r j < r k then (p j).comass * (p k).mass else 0

def reserve (r : ι → ℕ) := ∑ j, ∑ k, pairCost p r j k

section
variable (i : ι) (u : Packet) (hi : q i = p i + u)
    (hj : ∀ j, j ≠ i → q j = p j)
include hi hj

lemma remW_jump : remW W q = remW W p - u.mass := by
  unfold remW
  rw [← add_sum_erase _ (fun j => (p j).mass) (mem_univ i),
    ← add_sum_erase _ (fun j => (q j).mass) (mem_univ i), hi, Packet.mass_add,
    show (∑ j ∈ univ.erase i, (q j).mass) = ∑ j ∈ univ.erase i, (p j).mass from
      sum_congr rfl fun j hj' => by rw [hj j (mem_erase.mp hj').1]]
  ring

lemma diag_jump (j : ι) :
    (selfE S W (q j) - remW W q * adjust b q j)
      - (selfE S W (p j) - remW W p * adjust b p j) =
      fanWidth i p b (packetM u) j + atOne i (pr S W (q i) - pr S W (p i)) j := by
  rw [remW_jump W p q i u hi hj]
  by_cases h : j = i
  · subst j
    have hr : remW W p = W - ((p i).mass + ∑ j ∈ univ.erase i, (p j).mass) := by
      unfold remW; rw [add_sum_erase _ (fun j => (p j).mass) (mem_univ i)]
    simp [selfE,adjust,fanWidth,packetM,hi,hr]; ring
  · simp [adjust,fanWidth,packetM,h,hj _ h]; ring

lemma potential_jump :
    potential S W b q - potential S W b p =
      fanMat a i p b (packetM u) + wdiag a (atOne i (pr S W (q i) - pr S W (p i))) := by
  unfold fanMat
  rw [add_assoc, ← wdiag_add]
  apply HMat.ext_apply; intro j k
  change potential S W b q j k - potential S W b p j k =
    fanQ i p _ j k + wdiag a _ j k
  rw [fanQ_apply]
  by_cases hjk : j = k
  · subst k
    rw [potential_diag,potential_diag,← Quaternion.coe_sub, ← sub_div, wdiag_diag,
      Edges.diag, zero_add, diag_jump S W b p q i u hi hj]; rfl
  by_cases h : j = i
  · subst j
    simp [potential,energyMat_apply,hjk,Ne.symm hjk,hi,hj _ (Ne.symm hjk),packetM,add_mul]
  by_cases hk : k = i
  · subst k
    simp [potential,energyMat_apply,h,hi,hj _ h,packetM,mul_add]
  simp [potential,energyMat_apply,h,hk,hjk,hj _ h,hj _ hk]

lemma reserve_jump {r : ι → ℕ} (hr : r.Injective) :
    fanErr i p r (packetM u) ≤ reserve q r - reserve p r := by
  have he : reserve q r - reserve p r =
      ∑ j, ∑ k, (pairCost q r j k - pairCost p r j k) := by
    simp [sum_sub_distrib,reserve]
  rw [he,sum_incident i]
  · refine sum_le_sum fun j hj' => ?_
    have h := (mem_erase.mp hj').1
    have hpos := mul_nonneg (p j).b_nonneg u.δ_nonneg
    rcases lt_or_gt_of_ne (hr.ne h) with h'|h' <;>
      simp [packetM,pairCost,h,Ne.symm h,h',h'.not_gt,hi,hj j h] <;> linarith only [hpos]
  · simp [pairCost]
  · intro j k h h'; simp [pairCost,hj _ h,hj _ h']

end

section
variable {S} [S.BaseLaw] {B : Edges ι Packet} {r : ι → ℕ}
    (T : Tangent S B r) (hr : r.Injective)

def net (n : ℕ) :=
  T.phiP W b p n - T.lin (potential S W b p) - T.N * reserve p r

include hr in
lemma net_jump (i : ι) (u : Packet) (hi : q i = p i + u)
    (hj : ∀ j, j ≠ i → q j = p j) (hw : 0 < remW W q) :
    ALE atTop (T.net W b q) (T.net W b p) := by
  refine (T.jump i p b hr q u hi hj (mass_lt_pos W q hw i)).mono_sub' fun n => ?_
  have h := congrArg T.lin (potential_jump S W b p q i u hi hj)
  have he (t : ℝ) : atOne i t = t • atOne i 1 := by
    funext j; by_cases h : j = i <;> simp [h]
  rw [map_sub,map_add,he,wdiag_smul,map_smul,smul_eq_mul] at h
  rw [fanRate_eq]
  unfold net diagFee
  linarith only [h, mul_le_mul_of_nonneg_left (reserve_jump p q i u hi hj hr) T.nonneg]

include hr in
lemma net_add (hw : 0 < remW W (p+q)) :
    ALE atTop (T.net W b (p+q)) (T.net W b p) := by
  suffices ∀ J : Finset ι, 0 < remW W (p + ∑ i ∈ J, atOne i (q i)) →
      ALE atTop (T.net W b (p + ∑ i ∈ J, atOne i (q i))) (T.net W b p) by
    specialize this univ; rw [sum_atOne] at this; exact this hw
  intro J
  induction J using Finset.induction with
  | empty =>
    simp only [sum_empty,add_zero]
    exact fun _ => ALE.rfl
  | @insert i J hi ih =>
    rw [sum_insert hi, add_comm (atOne _ _), ← add_assoc]
    intro hw
    refine ALE.trans (T.net_jump W b _ _ hr i (q i) ?_ ?_ hw)
      (ih (lt_of_lt_of_le hw (remW_add ..)))
    · simp
    · intro j hj; simp [hj]

def offsetK (n : ℕ) := T.k n + T.step n • adjust b p
def offsetW (n : ℕ) := remW W p / T.step n

def shrinkProbe (n : ℕ) (j : ι) := (p j).biscale (T.loge n) (-T.loge n)

def tildeLoss (n : ℕ) :=
  S.probeLoss (T.bg n) (T.offsetK b p n) (T.shrinkProbe p n) (T.offsetW W p n)

lemma scale_probe (n : ℕ) :
    T.weight n / T.step n * T.probeV W b (profiles G p) n =
      S.v ((T.bg n).aug (T.shrinkProbe p n))
        (vaug (T.offsetK b p n) (T.offsetW W p n)) := by
  have hk : (T.step n)⁻¹ • T.k n + adjust b p + (T.big n).fee + (fun i => (p i).comass)
      = T.actual b n := by funext j; simp [adjust,actual]; ring
  have hw : remW W p + ∑ i, (p i).mass = W := sub_add_cancel ..
  have hV := S.v_aug_eq_raw (T.big n) p ((T.step n)⁻¹ • T.k n + adjust b p) (remW W p)
  rw [hk,hw] at hV
  unfold probeV profiles
  let d := vaug (fun _ : ι => T.loge n) (-T.loge n)
  have he : T.weight n / T.step n = Real.exp (∑ i, d i) := by
    simp [d,weight,Fintype.sum_sum_type,Real.exp_add,Real.exp_neg,T.exp_loge,div_eq_mul_inv]
  rw [← hV, he, ← S.v_scale]
  unfold d shrinkProbe
  rw [Edges.rescale_aug, T.recover_big]
  congr 1
  funext j
  rcases j with j|j
  · simp [offsetK,T.exp_loge,mul_add,(T.step_pos n).ne']
  · simp [offsetW,Real.exp_neg,T.exp_loge,div_eq_inv_mul]

lemma endpoint (n : ℕ) :
    T.tildeLoss W b p n = T.net W b p n +
      T.lin (energyMat S W p) + T.N * reserve p r +
      remW W p * (T.slope 0 (adjust b p) n - T.bound 0 (adjust b p)) := by
  have hm : (∑ j, (profiles G p j).mass) = ∑ j, (p j).mass :=
    sum_congr rfl fun j _ => Packet.mass_profile (p j) S.full
  unfold tildeLoss probeLoss net phiP phi
  rw [← T.scale_probe, hm]
  unfold potential offsetK offsetW slope baseV bound
  rw [Edges.rescale_zero,add_zero,Edges.coeff_zero,Edges.err_zero,
    wdiag_smul,map_sub,map_smul,smul_eq_mul]
  unfold remW
  ring

lemma tilde_nonneg (hw : 0 < remW W p) (n : ℕ) :
    0 ≤ T.tildeLoss W b p n :=
  S.probeLoss_nonneg _ _ _ (div_nonneg hw.le (T.step_pos n).le)

lemma tilde_empty (hw : 0 < remW W (0 : ι → Packet)) (n : ℕ) :
    T.tildeLoss W b 0 n = 0 := by
  unfold tildeLoss
  have h : T.shrinkProbe 0 n = 0 := by funext; simp [shrinkProbe]
  rw [h]
  exact S.probeLoss_empty _ _ (div_nonneg hw.le (T.step_pos n).le)

include hr in
/-- Endpoint comparison (5). Require that `b` matches comasses on
starting packets, so `adjust` is zero there. -/
lemma loss_jump (hb : b = fun i => (p i).comass) (hw : 0 < remW W (p+q)) :
    ALE atTop (fun n => T.tildeLoss W b (p+q) n - T.tildeLoss W b p n) (fun _ => T.lin (energyMat S W (p+q) - energyMat S W p) +
        T.N * (reserve (p+q) r - reserve p r)) := by
  refine ((T.net_add W b p q hr hw).add
    ((T.slope_le 0 (adjust b (p+q))).const_mul hw.le)).mono_sub' fun n => ?_
  rw [T.endpoint, T.endpoint]
  have hadj : adjust b p = 0 := by funext; simp [adjust,hb]
  have h₁ : T.slope 0 0 n = 0 := by simp [slope,baseV,vol]
  have h₂ : T.bound 0 0 = 0 := by simp [bound]
  rw [hadj,h₁,h₂,map_sub]
  apply le_of_eq; ring

end
end Conjectures.Bsd.SpineP677.C09.Raw.Sky.Tangent

/- C09/Center/Secant -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Sky

open Set Filter
open scoped Topology

variable {G : QGroup} {a : ℕ}

/-- The local signed slope estimate. -/
def LocalSlope (S : Sky G a) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] (B : Edges ι Packet) (D : HMat ι)
    (x : QCol ι) (σ c : ℝ), S.Signed B D x σ c →
    ALE (𝓝[≠] (0:ℝ)) (fun _ => c) fun t =>
      (S.center B (D + t • (σ • x.cov)) - S.center B D) / t


end Conjectures.Bsd.SpineP677.C09.Raw.Sky

/- C09/Center/Finish -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Sky
namespace Tangent

open Filter
open scoped Topology

variable {G : QGroup} {a : ℕ} {ι : Type}

structure Series (r : ι → ℕ) (p : ℕ → ι → Packet) (x : QCol ι) : Prop where
  q (n : ℕ) (i : ι) : star (p n i).q = x i ()
  error (i : ι) : Tendsto (fun n => (p n i).δ) atTop (𝓝 0)
  charge (i j : ι) : Tendsto (fun n => (p n i).b * (p n j).δ) atTop (𝓝 0)
  cross (i j : ι) (h : r i < r j) :
    Tendsto (fun n => (p n i).comass * (p n j).mass) atTop (𝓝 0)

lemma series_exists (G : QGroup) (r : ι → ℕ) (x : QCol ι) :
    ∃ p, Series r p x := by
  let s (n : ℕ) := (n:ℝ) + 2
  have hs n : 1 < s n := by unfold s; linarith [(n.cast_nonneg (α := ℝ))]
  have ht : Tendsto s atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  let u n (i : ι) := (r i:ℝ) * s n
  let v n i := u n i + s n
  choose p hq hb he hm hc _ using fun n i =>
    packetWindow G (x i ()) (u n i) (v n i) (hs n) (by unfold v; ring)
  have hd i : Tendsto (fun n => (p n i).δ) atTop (𝓝 0) := by
    simp_rw [he]
    exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp ht)
  refine ⟨p,hq,hd,fun i j => ?_,fun i j h => ?_⟩
  · simp_rw [hb]
    simpa using (hd j).const_mul (8 * ‖x i ()‖)
  · have hlim : Tendsto (fun n =>
        (16/s n * ‖x i ()‖) * (16/s n * ‖x j ()‖)) atTop (𝓝 0) := by
      have hh := (tendsto_const_nhds (x := (16:ℝ))).div_atTop ht
      simpa using (hh.mul_const (‖x i ()‖)).mul (hh.mul_const (‖x j ()‖))
    refine squeeze_zero (fun _ => mul_nonneg (Packet.comass_nonneg _) (Packet.mass_nonneg _))
      (fun n => ?_) hlim
    have hs' : 0 < s n := zero_lt_one.trans (hs n)
    have hgap : v n i ≤ u n j := by
      have h' : (r i : ℝ) + 1 ≤ r j := by exact_mod_cast h
      unfold v u
      simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right h' hs'.le
    calc
      _ ≤ _ := mul_le_mul (hc n i) (hm n j) (Packet.mass_nonneg _) (by positivity)
      _ = Real.exp (v n i/2 + -u n j/2) *
          ((16/s n * ‖x i ()‖) * (16/s n * ‖x j ()‖)) := by rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr (by linarith))

def opposite (p : ι → Packet) (i : ι) := (p i).oppo

variable {r : ι → ℕ} {p : ℕ → ι → Packet} {x : QCol ι}

lemma Series.empty (r : ι → ℕ) : Series r (fun _ => 0) 0 := by
  constructor <;> simp

lemma Series.cancel (hp : Series r p x) :
    Series r (fun n => p n + opposite (p n)) 0 := by
  constructor
  · simp [opposite]
  · intro i
    simpa [opposite] using (hp.error i).add (hp.error i)
  · intro i j
    let h := hp.charge i j
    simpa [opposite,add_mul,mul_add] using (h.add h).add (h.add h)
  · intro i j hij
    let h := hp.cross i j hij
    simpa [opposite,add_mul,mul_add] using (h.add h).add (h.add h)

variable [Fintype ι]

lemma Series.tendsto_reserve (hp : Series r p x) :
    Tendsto (fun n => reserve (p n) r) atTop (𝓝 0) := by
  have hpair (i j : ι) : Tendsto (fun n => pairCost (p n) r i j) atTop (𝓝 0) := by
    by_cases h : i = j
    · simp [pairCost,h]
    by_cases hr : r i < r j
    · simpa [pairCost,h,hr] using (hp.charge i j).add (hp.cross i j hr)
    · simpa [pairCost,h,hr] using hp.charge i j
  unfold reserve
  simpa using tendsto_finsetSum Finset.univ
    (fun i _ => tendsto_finsetSum Finset.univ (fun j _ => hpair i j))

lemma Series.tendsto_energyMat (hp : Series r p x) (S : Sky G a) [S.BaseLaw]
    (W : ℕ → ℝ) (hw : ∀ n, 0 < remW (W n) (p n)) :
    Tendsto (fun n => energyMat S (W n) (p n)) atTop (𝓝 x.cov) := by
  have hq n i : (p n i).q = star (x i ()) := by rw [← hp.q n i,star_star]
  refine tendsto_entries.mpr fun i j => ?_
  by_cases hij : i = j
  case neg =>
    simp [energyMat_apply,hij,hq,col_mul_row_apply]
  subst j
  have he (n : ℕ) : selfE S (W n) (p n i) - a * ‖x i ()‖ ^ 2 ∈
      Set.Icc 0 (S.C * (p n i).δ ^ 2) := by
    simpa [energy, selfE, pr,hq] using S.energy_est (p n i)
      (sub_pos.mpr (mass_lt_pos _ _ (hw n) i))
  have ht : Tendsto (fun n => selfE S (W n) (p n i)) atTop (𝓝 (a * ‖x i ()‖ ^ 2)) := by
    rw [← tendsto_sub_nhds_zero_iff]
    exact squeeze_zero (fun n => (he n).1) (fun n => (he n).2)
      (by simpa using ((hp.error i).pow 2).const_mul S.C)
  have hd := ht.div_const a
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast S.pos.ne')] at hd
  simpa [energyMat_apply,col_mul_row_apply,Function.comp_def, Quaternion.self_mul_star,
    Quaternion.normSq_eq_norm_mul_self, sq] using
    (Quaternion.continuous_coe.tendsto _).comp hd

variable {S : Sky G a} {B : Edges ι Packet}
    (T : Tangent S B r)

lemma shrink_q (p : ι → Packet) (n : ℕ) (i : ι) :
    (T.shrinkProbe p n i).q = (p i).q := by simp [shrinkProbe]

lemma shrink_δ (p : ι → Packet) (n : ℕ) (i : ι) :
    (T.shrinkProbe p n i).δ = (p i).δ := by simp [shrinkProbe]

lemma shrink_comass (p : ι → Packet) (i : ι) :
    Tendsto (fun n => (T.shrinkProbe p n i).comass) atTop (𝓝 0) := by
  simpa [shrinkProbe,T.exp_loge] using T.step_lim.mul_const (p i).comass

lemma offsetW_lim (W : ℝ) (p : ι → Packet) (hw : 0 < remW W p) :
    Tendsto (T.offsetW W p) atTop atTop :=
  by
    unfold offsetW
    simp only [div_eq_mul_inv]
    exact (tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨T.step_lim, .of_forall T.step_pos⟩)).const_mul_atTop hw

lemma coeff_offsetK (b : ι → ℝ) (p : ι → Packet) :
    Tendsto (fun n => (T.x n).1.coeff a (T.offsetK b p n)) atTop (𝓝 T.point) := by
  simpa [offsetK,k,Edges.coeff_shift] using
    T.coeff_lim.add (T.step_lim.smul (tendsto_const_nhds (x := wdiag a (adjust b p))))

lemma series_floor {D : HMat ι} {σ c α : ℝ} (hα : 0 < α) (hp : Series r p x)
    (hf : S.FloorAt B r D x σ c α) (hd : dist T.point D < α) (he : T.err < α) :
    ∀ᶠ m in atTop, ∀ W b, 0 < remW W (p m) →
      ∀ᶠ n in atTop, c ≤ σ * T.tildeLoss W b (p m) n := by
  filter_upwards [eventually_all.mpr (fun i => (hp.error i).eventually_lt_const hα)]
    with m hm W b hw
  filter_upwards [
    ((T.coeff_offsetK b (p m)).dist tendsto_const_nhds).eventually_lt_const hd,
    T.err_lim.eventually_lt_const he,
    eventually_all.mpr (fun i => (T.shrink_comass (p m) i).eventually_lt_const hα),
    (T.offsetW_lim W (p m) hw).eventually (eventually_gt_atTop α⁻¹)] with n hdn hen hcn hwn
  exact hf _ _ _ _ hdn hen
    (fun i => by rw [T.shrink_q]; exact hp.q m i)
    (fun i => by rw [T.shrink_δ]; exact hm i) hcn hwn

variable [S.BaseLaw]

lemma lin_bound (hr : r.Injective) {q : ℕ → ι → Packet} {y : QCol ι} {c : ℝ}
    (hp : Series r p x) (hq : Series r (fun m => p m + q m) y)
    (h : ∀ᶠ m in atTop, ∀ W b, 0 < remW W (p m + q m) →
      ∀ᶠ n in atTop,
        c ≤ T.tildeLoss W b (p m + q m) n - T.tildeLoss W b (p m) n) :
    c ≤ T.lin (y.cov - x.cov) := by
  let W m := (∑ i, ((p m + q m) i).mass) + 1
  have hw m : 0 < remW (W m) (p m + q m) := by unfold remW W; linarith
  have hw' m := lt_of_lt_of_le (hw m) (remW_add ..)
  have hm := ((T.lin.continuous.tendsto _).comp
    ((hq.tendsto_energyMat S W hw).sub (hp.tendsto_energyMat S W hw'))).add
      ((hq.tendsto_reserve.sub hp.tendsto_reserve).const_mul T.N)
  rw [sub_zero,mul_zero,add_zero] at hm
  apply ge_of_tendsto hm
  filter_upwards [h] with m hm
  let b i := (p m i).comass
  exact ((ALE.of_eventually (hm _ b (hw m))).trans
    (T.loss_jump (W m) b (p m) (q m) hr rfl (hw m))).le_const

lemma endpoint_bound (hr : r.Injective) {σ c α : ℝ} {D : HMat ι}
    (hσ : σ = 1 ∨ σ = -1)
    (hα : 0 < α) (hf : S.FloorAt B r D x σ c α)
    (hd : dist T.point D < α) (he : T.err < α) :
    c ≤ T.lin (σ • x.cov) := by
  obtain ⟨p,hp⟩ := series_exists G r x
  have hu := T.series_floor hα hp hf hd he
  have hz : (0 : QCol ι).cov = 0 := by apply HMat.ext; simp
  rcases hσ with rfl|rfl
  · suffices c ≤ T.lin (x.cov - (0 : QCol ι).cov) by simpa [hz] using this
    refine T.lin_bound hr (q := p) (Series.empty r) (by simpa) ?_
    filter_upwards [hu] with m hm W b hw
    have hw' := lt_of_lt_of_le hw (remW_add ..)
    rw [zero_add] at hw
    filter_upwards [hm W b hw] with n hn
    rw [zero_add,T.tilde_empty W b hw',sub_zero]
    rwa [one_mul] at hn
  · suffices c ≤ T.lin ((0 : QCol ι).cov - x.cov) by simpa [hz] using this
    refine T.lin_bound hr hp hp.cancel ?_
    filter_upwards [hu] with m hm W b hw
    filter_upwards [hm W b (lt_of_lt_of_le hw (remW_add ..))] with n hn
    linarith only [hn,T.tilde_nonneg W b _ hw n]

end Tangent

lemma localSlope {G : QGroup} {a : ℕ} (S : Sky G a) [S.LossLaw] : S.LocalSlope := by
  intro ι _ B D x σ c hs
  let := Fintype.ofFinite ι
  obtain ⟨r, hr⟩ := exists_injective_rank ι
  apply (S.centered B hr).ale_secant
  intro b hb
  obtain ⟨b', hbb, hb'⟩ := exists_between hb
  obtain ⟨α,hα,hf⟩ := hs.floorAt r hb'
  have hσ : σ = 1 ∨ σ = -1 := hs.imp And.left And.left
  refine ⟨α,hα,fun t hd he => ?_⟩
  exact lt_of_lt_of_le hbb ((show Tangent S B r from ⟨t⟩).endpoint_bound hr hσ hα hf hd he)


/-- From raw laws alone the forward and backward probe estimates and the finite
    wave windows supply every signed local variation of the actual center. -/
theorem localSlope_of_laws {G : QGroup} {a : ℕ} (S : Sky G a) [S.Laws] :
    S.LocalSlope := by
  letI := S.base
  letI := middleServiceProof.proveMiddle S
  letI := S.solveLoss
  exact S.localSlope

end Conjectures.Bsd.SpineP677.C09.Raw.Sky

end
