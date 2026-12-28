import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.Entropy
-- SPDX-License-Identifier: Apache-2.0

section
/-! Entropy cost when a reading can be reconstructed except on a small subset. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings
open scoped Classical Topology BigOperators
noncomputable section

open Real Finset

variable {α : Type} [Fintype α] [FinAlphabet α] [Nonempty α]

def Keeps (p o : Obs α) (B : Finset α) :=
  ∀ x ∉ B, ∀ y ∉ B, p x y → o x y

def mass (B : Finset α) := (B.card : ℝ) / Nat.card α

variable {o p : Obs α} {B : Finset α}

omit [FinAlphabet α] [Nonempty α] in
lemma Keeps.cell (h : Keeps p o B) (x : α) (y : α) (hy : y ∈ p.cell p x) (hb : y ∉ B) :
    p.cell p x \ B ⊆ o.cell p y := by
  rw [p.cell_eq p hy]
  intro z hz
  obtain ⟨hz,hb'⟩ := mem_sdiff.mp hz
  exact (o.mem_cell ..).mpr ⟨h y hb z hb' ((p.mem_cell ..).mp hz).1,((p.mem_cell ..).mp hz).1⟩

omit [Nonempty α] in
lemma Keeps.surprise (h : Keeps p o B) (x : α) :
    (𝔼 y ∈ p.cell p x, if y ∈ B then 0 else exp (o.info p y - p.entropy)) ≤ 1 := by
  rw [expect_eq_sum_div_card,div_le_iff₀ (p.count_pos ..),one_mul]
  have he (y : α) (x : ℝ) : (if y ∈ B then 0 else x) = (if y ∉ B then x else 0) := by simp
  simp_rw [he]
  rw [← Finset.sum_filter,← sdiff_eq_filter]
  let F := p.cell p x \ B
  rcases eq_empty_or_nonempty F with hx | hx
  · change p.cell p x \ B = ∅ at hx; simp [hx]
  have hf : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hx
  calc
    _ ≤ ∑ _y ∈ F, ((p.cell p x).card : ℝ) / F.card := by
      refine sum_le_sum fun y hy => ?_
      obtain ⟨hy₁,hy₂⟩ := mem_sdiff.mp hy
      rw [← p.info_self x,info,info,sub_sub_sub_cancel_left,exp_sub,
        exp_log (p.count_pos ..),exp_log (o.count_pos ..)]
      exact div_le_div_of_nonneg_left (by positivity) hf (Nat.cast_le.mpr (card_le_card
        (h.cell x y hy₁ hy₂)))
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hf.ne']

omit [Nonempty α] in
lemma info_cap (o p : Obs α) (x : α) :
    o.info p x - p.entropy ≤ Real.log (Nat.card α) := by
  have ht : 1 ≤ ((o.cell p x).card : ℝ) := by
    exact_mod_cast card_pos.mpr (o.cell_ne p x)
  unfold info
  linarith only [p.entropy_nonneg,Real.log_nonneg ht]

lemma Keeps.entropy (h : Keeps p o B) :
    o.joint p - p.entropy ≤ mass B * (Real.log (Nat.card α)+1) := by
  have hs : (𝔼 y, if y ∈ B then 0 else exp (o.info p y - p.entropy)) ≤ 1 := by
    rw [← resample p p]
    exact Finset.expect_le Finset.univ_nonempty fun x _ => h.surprise x
  have hm : (𝔼 x : α, if x ∈ B then (1:ℝ) else 0) = mass B := by
    simp [Fintype.expect_eq_sum_div_card,mass,Nat.card_eq_fintype_card]
  have hq : (𝔼 y, ((o.info p y - p.entropy) + 1)) ≤
      𝔼 y, ((if y ∈ B then 0 else exp (o.info p y - p.entropy)) +
        (if y ∈ B then (1:ℝ) else 0) * (Real.log (Nat.card α) + 1)) := by
    refine expect_le_expect fun y _ => ?_
    split
    · simpa using info_cap o p y
    simpa using Real.add_one_le_exp (o.info p y - p.entropy)
  rw [expect_add_distrib,expect_sub_distrib,Fintype.expect_const,Fintype.expect_const,
    expect_add_distrib,← expect_mul,hm] at hq
  unfold joint
  linarith only [hs,hq]

omit [Fintype α] [FinAlphabet α] [Nonempty α] in
lemma Keeps.lift {β : Type} [Fintype β] (h : Keeps p o B) :
    Keeps (p.fst (β := β)) o.fst (B ×ˢ Finset.univ) := by
  intro x hx y hy he
  exact h x.1 (by simpa using hx) y.1 (by simpa using hy) he

omit [Fintype α] [Nonempty α] [FinAlphabet α] in
lemma mass_nonneg {γ : Type} (s : Finset γ) : 0 ≤ mass s := by unfold mass;positivity

omit [Fintype α] [Nonempty α] [FinAlphabet α] in
lemma mass_lift {β : Type} [Fintype β] [Nonempty β] (B : Finset α) :
    mass (B ×ˢ (Finset.univ : Finset β)) = mass B := by
  rw [mass,mass,card_product,Nat.card_prod,card_univ,← Nat.card_eq_fintype_card]
  push_cast
  exact mul_div_mul_right _ _ (by exact_mod_cast (Nat.card_pos (α := β)).ne')

end
end HeckeResearch.Readings
end

section
/-! A quantitative comparison with a small exceptional subset, using the arithmetic digit object. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings
open scoped Classical Topology BigOperators
noncomputable section

open H Real

variable {A : Arith} (D : BitDeck A)
  {α : Type} [Fintype α] [FinAlphabet α] [Nonempty α]
  {o p : Obs α} {B : Finset α} {V c ε : ℝ}

omit [Fintype α] [Nonempty α] [FinAlphabet α] in
lemma entropy_unit (hv : c^2 * (Real.log (Nat.card α) + 1) ≤ V+1)
    (h : mass B * (V+1) ≤ ε) :
    c^2 * (mass B * (Real.log (Nat.card α)+1)) ≤ ε := by
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hv (mass_nonneg _)).trans h

lemma scaled_keep (hr : Obs.Radix α) (hc : 0 ≤ c)
    (hv : c^2 * Real.log (Nat.card α) ≤ V) (hc' : c^2 ≤ 1)
    (ho : Keeps p o B) (h : mass B * (V+1) ≤ ε) :
    |((D.read o).scale c).inner ((D.read p).scale c) - c^2 * o.entropy| ≤ loss V ε := by
  obtain ⟨q,l,i,j,hq,he,hd,hp⟩ := hr.digits o p
  have ha : 0 ≤ o.joint p - o.entropy :=
    sub_nonneg.mpr ((p.le_joint o).trans (joint_comm ..).le)
  have hb := sub_nonneg.mpr (o.le_joint p)
  have hε := (mul_le_mul_of_nonneg_left ho.entropy (sq_nonneg c)).trans
    (entropy_unit (by rw [mul_add,mul_one];exact add_le_add hv hc') h)
  have hε' : 0 ≤ ε := (mul_nonneg (sq_nonneg _) hb).trans hε
  have ht : c^2 * (o.joint p-o.entropy) ≤ V := by
    exact (mul_le_mul_of_nonneg_left ((sub_le_iff_le_add'.mpr (joint_le o p)).trans
      p.entropy_le) (sq_nonneg _)).trans hv
  have hu : (D.read o).inner (D.read p) ≤ o.entropy := D.pairing_upper hq he hd hp
  have w := pow_le_pow_left₀ (Score.d₂_nonneg ..) (D.entropy_distance hq hd hp) 2
  rw [Score.d₂_sq_inner (D.read_l2 _) (D.read_l2 _),D.inner_read_self,D.inner_read_self,
    (add_sq),sq_sqrt ha,sq_sqrt hb] at w
  rw [Score.inner_scale _ _ hc,Score.inner_comm,Score.inner_scale _ _ hc,Score.inner_comm,
    ← mul_assoc,← sq,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _),
    abs_of_nonpos (sub_nonpos.mpr hu)]
  have hs : -((D.read o).inner (D.read p)-o.entropy) ≤ (o.joint p-p.entropy) +
      √(o.joint p-p.entropy) * √(o.joint p-o.entropy) := by
    linarith only [w]
  refine (mul_le_mul_of_nonneg_left hs (sq_nonneg c)).trans ?_
  unfold loss
  rw [mul_add,show c^2*(√(o.joint p-p.entropy) * √(o.joint p-o.entropy)) =
    √(c^2*(o.joint p-p.entropy)) * √(c^2*(o.joint p-o.entropy)) by
      rw [sqrt_mul (sq_nonneg _),sqrt_mul (sq_nonneg _),sqrt_sq hc];ring]
  exact add_le_add hε (mul_le_mul (sqrt_le_sqrt hε)
    (sqrt_le_sqrt (ht.trans (le_add_of_nonneg_right hε'))) (sqrt_nonneg _) (sqrt_nonneg _))

lemma scaled_close (hr : Obs.Radix α) (hc : 0 ≤ c)
    (hv : c^2 * Real.log (Nat.card α) ≤ V) (hc' : c^2 ≤ 1)
    (ho : Keeps p o B) (hp : Keeps o p B) (h : mass B * (V+1) ≤ ε) :
    ((D.read o).scale c).d₂ ((D.read p).scale c) ≤ 2*√ε := by
  obtain ⟨q,l,i,j,hq,_,hd,hp'⟩ := hr.digits o p
  have ht : c^2 * (mass B * (Real.log (Nat.card α)+1)) ≤ ε :=
    entropy_unit (by rw [mul_add,mul_one];exact add_le_add hv hc') h
  rw [Score.d₂_scale (D.read_l2 _) (D.read_l2 _) hc]
  refine (mul_le_mul_of_nonneg_left (D.entropy_distance hq hd hp') hc).trans ?_
  rw [mul_add,two_mul]
  have he {a : ℝ} (ha : a ≤ mass B * (Real.log (Nat.card α)+1)) : c*√a ≤ √ε := by
    have hy := sqrt_le_sqrt ((mul_le_mul_of_nonneg_left ha (sq_nonneg _)).trans ht)
    rwa [sqrt_mul (sq_nonneg _),sqrt_sq hc] at hy
  exact add_le_add (he (by rw [joint_comm];exact hp.entropy)) (he ho.entropy)

end
end HeckeResearch.Readings
end

section
/-!
The arithmetic score session with an exceptional-set estimate, adapted from
the finite session construction of Ogp01AnglesFixed.RangeIsolation and
OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15.
-/
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory

namespace HeckeResearch.Readings
open scoped Classical Topology BigOperators
noncomputable section

structure Robust {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
    {α β : Type} {q : ℕ} {n V : ℝ} (R : Session X α β q n V) : Prop where
  one {o p : Obs α} {B : Finset α} {ε : ℝ} :
    Keeps p o B → mass B * (V+1) ≤ ε →
      |(R.digit o.fst).inner (R.digit p.fst) - R.variance o.fst| ≤ loss V ε
  two {o p : Obs α} {B : Finset α} {ε : ℝ} :
    Keeps p o B → Keeps o p B → mass B * (V+1) ≤ ε →
      (R.digit o.fst).d₂ (R.digit p.fst) ≤ 2*√ε

open H CategoryTheory MonoidalCategory

variable {A : Arith} (D : BitDeck A)
variable {X : A.G} {n V : ℝ} {q : ℕ}
variable {α β : Type} [FinAlphabet α] [FinAlphabet β]

include D in
open Real in
theorem robust_session (hx : size (⊤ : Subobject X) = 1)
    (hn : 0 < n) (hsize : 1 ≤ Real.log q * n) (hq : 2 ≤ q) (hr : Obs.Radix (α × β))
    (hv : log (Nat.card (α × β)) / (log q * n) ≤ V) :
    ∃ R : Session (Subobject X) α β q n V, Robust R := by
  have : NeZero q := ⟨by omega⟩
  have hlog : 0 < log q := log_pos (by exact_mod_cast hq)
  let c := √((log q * n)⁻¹)
  have hc : 0 ≤ c := sqrt_nonneg _
  have P (z) : c ^ 2 * z = z / (log q * n) := by
    rw [sq_sqrt (by positivity : 0 ≤ (log q * n)⁻¹)]
    ring
  have Q (k) : c ^ 2 * (k * log q) = k / n := by rw [P]; field_simp
  have Q1 : c ^ 2 * log q = 1 / n := by simpa using Q 1
  have rt (z) : √(c ^ 2 * z) = c * √z := by rw [sqrt_mul (sq_nonneg _), sqrt_sq hc]
  have var_le (o : Obs (α × β)) : c ^ 2 * o.entropy ≤ V := by
    rw [P]; exact (div_le_div_of_nonneg_right o.entropy_le (by positivity)).trans hv
  have hy := D.len_obj (α × β)
  let perm (e : Equiv.Perm (α × β)) := A.η.mapIso (D.move e.symm)
  refine ⟨{
    toPlane := tensorPlane hx hy
    mosaic := tensorMosaic hx hy
    q_min := hq
    n_pos := hn
    digit := fun o => (D.read o).scale c
    variance := fun o => c ^ 2 * o.entropy
    var_pos := fun o => mul_nonneg (sq_nonneg _) o.entropy_nonneg
    var_le := var_le
    var_digits := fun h => by rw [h.entropy, Q]
    law := fun o => by
      rw [Score.law_scale _ hc, D.read_law]
      exact Gaussian.scale _
    flat := fun e => (flat D hc Q1 e).choose
    flat_part := fun e => (flat D hc Q1 e).choose_spec
    permY := fun e => Subobject.pushOrderIso (perm e).hom
    permZ := fun e => Subobject.pushOrderIso (X ◁ (perm e).hom)
    perm_level := ?_
    perm_size := fun e z => size_push_of_mono (X ◁ (perm e).hom) z
    perm_block := fun e => perm_block hx hy (perm e)
    mutual_list := ?_
    list_pair := ?_
  },?_⟩
  · intro o p d h
    rw [Score.inner_scale _ _ hc, Score.inner_comm, Score.inner_scale _ _ hc, Score.inner_comm,
      ← mul_assoc, ← sq, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
    apply (mul_le_mul_of_nonneg_left (D.pairing_list hr h) (sq_nonneg c)).trans
    have hp : c ^ 2 * p.entropy ≤ V + charge q n d :=
      (var_le p).trans (le_add_of_nonneg_right (charge_nonneg hn))
    calc
      _ = charge q n d + √(charge q n d) * √(c ^ 2 * p.entropy) := by
        rw [Energy.charge, ← P, rt, rt]; ring
      _ ≤ _ := by unfold loss; gcongr
  · intro o p d h k
    rw [Score.d₂_scale (D.read_l2 _) (D.read_l2 _) hc, Energy.charge, ← P, rt, mul_left_comm 2 c]
    exact mul_le_mul_of_nonneg_left (D.mutual_list hr h k) hc
  · intro e o a
    change (Score.slideIso (D.move e.symm) ((D.read o).scale c)).level a = _
    rw [Score.slideIso_scale, D.move_read, Equiv.symm_symm]

  · let : Nonempty α := FinAlphabet.nonempty α
    let : Nonempty β := FinAlphabet.nonempty β
    let : Fintype α := @Fintype.ofFinite α (FinAlphabet.finite)
    let : Fintype β := @Fintype.ofFinite β (FinAlphabet.finite)
    have hw : c^2 * log (Nat.card (α × β)) ≤ V := by rw [P];exact hv
    have hc' : c^2 ≤ 1 := by
      unfold c
      rw [Real.sq_sqrt (by positivity)]
      exact inv_le_one_of_one_le₀ hsize
    constructor
    · intro o p B ε h he
      exact scaled_keep D hr hc hw hc' (h.lift (β := β)) (by rw [mass_lift];exact he)
    · intro o p B ε h g he
      exact scaled_close D hr hc hw hc' (h.lift (β := β)) g.lift (by rw [mass_lift];exact he)

end
end HeckeResearch.Readings
end

section
/-!
Pairings with the auxiliary readings, with a small exceptional set.
Adapted from the community CurveBSD development and OpenAI math,
commit 0364b3e06d1c3b91010358658966a9ae79491f15.
-/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings
open scoped Classical Topology BigOperators
noncomputable section

open Session

def Often {α : Type} (V ε : ℝ) (p o : Obs α) : Prop :=
  ∃ B, Keeps p o B ∧ mass B * (V+1) ≤ ε

variable {X:Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  {α β:Type} {q:ℕ} {n V h δ ε:ℝ}
variable (R : Session X α β q n V) (H : Robust R) (hε : 0 ≤ ε)

section
variable {I:Type} [Fintype I]
def Applies (ε:ℝ) (v:ℝ) (o p:Obs α):=
 (Often V ε p o∧R.variance o.fst=v) ∨
  (Often V ε o p∧R.variance p.fst=v)
include H
lemma oneWay_pair {v} {o p} (hw:Applies R ε v o p):
  |(R.digit o.fst).inner (R.digit p.fst)-v| ≤ loss V ε:=by
 rcases hw with ⟨hw,rfl⟩ | ⟨hw,rfl⟩
 · obtain ⟨B,ho,he⟩ := hw; exact H.one ho he
 · rw [Score.inner_comm]
   obtain ⟨B,ho,he⟩ := hw; exact H.one ho he
lemma output_pair (hh:0<h) (K:I → X) (o p:I → Obs α)
  {v} (hw : ∀ i,K i≠⊤ → Applies R ε v (o i) (p i)):
  |(R.read h K (fun i => (o i).fst)).inner (R.read h K (fun i => (p i).fst)) -
   (∑ i,codim (K i))*v| ≤
   3*h^2*deficit K+(∑ i,codim (K i))*(loss V ε+tail V h):=by
 refine (abs_sub_le ..).trans (add_le_add (R.mosaic.inner hh.le K
  (fun _ => clip_box _ hh.le) (fun _ => clip_box _ hh.le)) ?_)
 rw [Finset.sum_mul,Finset.sum_mul, ← Finset.sum_sub_distrib]
 apply (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
 rw [← mul_sub,abs_mul,abs_of_nonneg (codim_nonneg _)]
 by_cases e:K i=⊤
 · simp [e,codim_top]
 apply mul_le_mul_of_nonneg_left _ (codim_nonneg _)
 rw [add_comm]
 exact (abs_sub_le ..).trans (add_le_add (R.clip_pair hh _ _) (oneWay_pair R H (hw i e)))
include hε
lemma compare_pair (hh:0<h) (hδ:δ<1/2) (K:I → X) (s t:I → Obs α)
  (thin:Thin δ K)
  {f g:Score R.Z} (hf:Box h f) (hg:Box h g)
  (hs:f.d₁ (R.read h K (fun x => (s x).fst))≤4*h*δ)
  (ht:g.d₁ (R.read h K (fun x => (t x).fst))≤6*h*δ)
  {v} (list : ∀ x,K x≠⊤ → Applies R ε v (s x) (t x)):
  |f.inner g-v| ≤ pairError V δ h ε:=by
 let m := ∑ x,codim (K x)
 have hd:=thin.error R.topX
 have ub:m≤1+δ:=thin.2
 have lb:=thin.1
 have ml : 1 - 2 * δ ≤ m := by
  have : codim (Finset.univ.inf K) ≤ m := codim_finset_inf_le _ _
  linarith
 have mv : |m-1| ≤ 2*δ:=abs_le.mpr (by constructor <;> linarith)
 have hv : |v| ≤ V:=by
  obtain ⟨x,hx⟩ : ∃ x,K x≠⊤:=by
   by_contra! he
   have:m=0:=by simp [m,he,codim_top]
   linarith
  rcases list x hx with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
   rw [abs_of_nonneg (R.var_pos _)] <;> exact R.var_le _
 rw [pairError,show 25*h^2*δ=h*(4*h*δ+6*h*δ)+3*h^2*(5*δ) by ring]
 refine (abs_sub_le _ (m*v) _).trans (add_le_add ?_ ?_)
 · rw [add_assoc]
   refine (abs_sub_le ..).trans (add_le_add ?_ ((output_pair R H hh K s t list).trans ?_))
   · apply (inner_gap hf hg (R.box hh.le K _) (R.box hh.le K _)).trans
     exact mul_le_mul_of_nonneg_left (add_le_add hs ht) hh.le
   · exact add_le_add (mul_le_mul_of_nonneg_left hd (by positivity))
      (mul_le_mul_of_nonneg_right (show m≤2 by linarith)
       (add_nonneg (loss_nonneg _ (hε)) (tail_nonneg _ hh.le)))
 · rw [← sub_one_mul,abs_mul]
   exact mul_le_mul mv hv (abs_nonneg _) ((abs_nonneg _).trans mv)
end
variable {I J A B:Type} [Fintype A] [Fintype B] {g:Bip I J A B δ} (D:Diagram g X)
variable (i:I) (j:J)
include H hε
lemma pair (hh:0<h) (hδ:δ<1/2) (o:I×A → Obs α) (p:B → Obs α)
  {v} (hw : ∀ a b,0<g.f (i,a) (j,b) → Applies R ε v (o (i,a)) (p b)):
  |((R.source D hh o).f i).inner (R.target D h j p)-v| ≤
   pairError V δ h ε:=by
 refine compare_pair R H hε hh hδ (D.edges i j) _ _ (thin_edges D i j) ((R.source D hh o).box i)
  (R.target_box D hh j p) (R.copy_source D i j hh o) (R.copy_target D i j hh p) ?_
 exact fun x hx => hw _ _ (by_contradiction fun hn => hx (D.E_eq_top _ _ hn))
lemma pair_solo (hh:0<h) (hδ:δ<1/2) (o:I×A → Obs α) (p:Obs α)
  {v} (hw : ∀ a,Applies R ε v (o (i,a)) p):
  |((R.source D hh o).f i).inner (R.solo h p)-v| ≤
   pairError V δ h ε:=by
 have:0≤δ:=by linarith [D.sum_S_le i,D.ge_one_sum_S i]
 refine compare_pair R H hε hh hδ (fun a => D.S (i,a)) (fun a => o (i,a)) (fun _ => p) ?_
  ((R.source D hh o).box i) (R.solo_box hh p) ?_ ?_ (fun a _ => hw a)
 · exact Thin.of_bot R.topX this (D.inf_S i) (D.sum_S_le i)
 · rw [show (R.source D hh o).f i=R.read _ _ _ from rfl,Score.d₁_self]
   positivity
 · rw [R.solo_exact hh,Session.read,R.mosaic.play_const (D.inf_S i) (clip_box _ hh.le),Score.d₁_self]
   positivity

end
end HeckeResearch.Readings
end

section
/-! A weighted family of tests for the initial endpoint. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings
open scoped Classical Topology BigOperators
noncomputable section

namespace Trial

variable (r : ℕ)

abbrev Side := Option (Fin r)
abbrev Index := Fin r ⊕ Side r

instance : Nonempty (Index r) := ⟨.inr none⟩

def choose : Index r → Option (Side r) :=
  Sum.elim (fun _ => none) some

def fac := (2*r+1:ℝ) / (r+1)

lemma fpos : 0 < fac r := by unfold fac; positivity

lemma fle : fac r ≤ 2 := by
  rw [fac,div_le_iff₀ (by positivity)]
  linarith

lemma mix (v : Option (Side r) → ℝ) :
    fac r * (𝔼 i, v (choose r i)) = (r * v none + ∑ j, v (some j)) / (r+1) := by
  rw [Finset.expect_eq_sum_div_card,Fintype.sum_sum_type]
  simp only [Index,Side,Fintype.card_sum,Fintype.card_option,Fintype.card_fin,
    choose,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  push_cast
  unfold fac
  rw [show (r:ℝ)+(r+1)=2*r+1 by ring]
  field_simp

variable {r} {ι : Type} [DecidableEq ι]
  (u : Finset ι) (s : Side r → Finset ι) (T B F : ℕ) (n : ℝ)

def mask : Option (Side r) → Finset ι
  | none => u
  | some j => s j

def count (s : Side r → Finset ι) (T B : ℕ) : Option (Side r) → ℝ
  | none => (T:ℝ) - B
  | some j => (s j).card

def lower (r T B F : ℕ) (n : ℝ) :=
  ((T:ℝ) - 2*B + 2*B/(r+1) - F/(r+1:ℝ)^2) / n

def cross (r T B F : ℕ) (n : ℝ) :=
  (((r:ℝ) * ((T:ℝ)-B) + (T:ℝ) - F) / (r+1)) / n

def upper (r T F : ℕ) (n : ℝ) :=
  (((r:ℝ)^2 * T + (2*r+1) * ((T:ℝ)-F)) / (r+1)^2) / n

lemma diff (r T B F : ℕ) (n : ℝ) :
    2 * Trial.cross r T B F n - upper r T F n = lower r T B F n := by
  unfold Trial.cross upper lower
  rw [← mul_div_assoc,← sub_div]
  congr 1
  field_simp
  ring

variable (length : u.card = T) (sub : ∀ i, s i ⊆ u)
  (dis : Pairwise fun i j => Disjoint (s i) (s j))
  (budget : (∑ i, ((s i).card : ℝ)) = T - (F:ℝ))

include budget in
omit [DecidableEq ι] in
lemma mean_count :
    fac r * (𝔼 i, count s T B (choose r i) / n) = Trial.cross r T B F n := by
  rw [← Finset.expect_div,← mul_div_assoc,mix,Trial.cross]
  simp only [count,budget]
  ring

include budget length sub dis in
lemma mean_match :
    (fac r)^2 * (𝔼 i, 𝔼 j,
      ((mask u s (choose r i) ∩ mask u s (choose r j)).card : ℝ) / n) =
    upper r T F n := by
  let m (i j) : ℝ := (mask u s i ∩ mask u s j).card
  have row (j) : (∑ k, m (some j) (some k)) = (s j).card := by
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp [m,mask]
    intro k _ hk
    simp [m,mask,Finset.disjoint_iff_inter_eq_empty.mp (dis hk.symm)]
  have col (j) : m (some j) none = (s j).card := by
    simp [m,mask,Finset.inter_eq_left.mpr (sub j)]
  have tot : ∑ j, m none (some j) = T - (F:ℝ) := by
    rw [← budget]
    exact Finset.sum_congr rfl fun j _ => by simp [m,mask,Finset.inter_eq_right.mpr (sub j)]
  have all : m none none = T := by simp [m,mask,length]
  change (fac r)^2 * (𝔼 i, 𝔼 j, m (choose r i) (choose r j) / n) = _
  simp_rw [← Finset.expect_div]
  rw [← mul_div_assoc,upper]
  congr 1
  rw [sq,mul_assoc,Finset.mul_expect]
  simp_rw [mix r (m _)]
  rw [mix r (fun i => (r * m i none + ∑ j, m i (some j)) / (r+1))]
  simp only [all,tot,col,row,← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,budget]
  field_simp
  ring

end Trial

end
end HeckeResearch.Readings
end

section
/-! Comparison tests for the initial endpoint with rare reconstruction errors. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings
open scoped Classical Topology BigOperators
noncomputable section

namespace Trial

variable {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  {α β I Y Z : Type} [Fintype Y] [Fintype Z] {q r T B F : ℕ}
  {V δ ε n h : ℝ} {g : Bip I (Fin r) Y Z δ} {o : I × Y → Obs α}

structure Start (q T B F : ℕ) (V ε : ℝ) (g : Bip I (Fin r) Y Z δ) (o : I × Y → Obs α) where
  ι : Type
  [fin : Fintype ι]
  base : DigitCode α ι q
  time : ι → ℕ
  u : Finset ι
  s : Side r → Finset ι
  main : Obs α
  aux : Obs α
  row : Fin r × Z → Obs α
  length : u.card = T
  sub : ∀ i, s i ⊆ u
  dis : Pairwise fun i j => Disjoint (s i) (s j)
  budget : (∑ i, ((s i).card : ℝ)) = T - (F:ℝ)
  size : B ≤ T
  digits : ∀ y, (o y).Digits q (T-B)
  mainCode : DigitEncoded base time main u
  auxCode : DigitEncoded base time aux (s none)
  rowCode : ∀ z, DigitEncoded base time (row z) (s (some z.1))
  mainKeep : ∀ y, Often V ε main (o y)
  auxKeep : ∀ y, Often V ε (o y) aux
  rowKeep : ∀ y z, 0 < g.f y z → Often V ε (o y) (row z)

namespace Start
variable (C : Start q T B F V ε g o) (R : Session X α β q n V) (D : Diagram g X)

instance : Fintype C.ι := C.fin

def test (h : ℝ) : Option (Side r) → Score R.Z
  | none => R.solo h C.main
  | some none => R.solo h C.aux
  | some (some j) => R.target D h j fun b => C.row (j,b)

def law (hh : 0 < h) : Ensemble R.Z (Index r) h where
  f i := C.test R D h (choose r i)
  box i := by
    rcases choose r i with _ | (_ | j)
    · exact R.solo_box hh _
    · exact R.solo_box hh _
    · exact R.target_box D hh j _
  nonneg := hh.le

lemma emits (hδ : 0 ≤ δ) (j) :
    R.Emits C.base C.time (5*δ) h (mask C.u C.s j) (C.test R D h j) := by
  have hh : 0 ≤ 5*δ := by positivity
  rcases j with _ | (_ | j)
  · exact R.solo_emits C.base C.time hh C.mainCode
  · exact R.solo_emits C.base C.time hh C.auxCode
  exact R.target_emits D C.base C.time hδ j _ fun b => C.rowCode (j,b)

lemma pairing (hr : Robust R) (hε : 0 ≤ ε) (hh : 0 < h) (hδ : δ < 1/2) (i : I) (j) :
    |((R.source D hh o).f i).inner (C.test R D h j) - count C.s T B j/n| ≤
      pairError V δ h ε := by
  rcases j with _ | (_ | j)
  · refine pair_solo R hr hε D i hh hδ _ _ fun y => Or.inl ⟨C.mainKeep _,?_⟩
    rw [count,R.var_digits (C.digits _).fst,Nat.cast_sub C.size]
  · refine pair_solo R hr hε D i hh hδ _ _ fun y => Or.inr ⟨C.auxKeep _,?_⟩
    exact R.var_digits C.auxCode.digits.fst
  exact pair R hr hε D i j hh hδ _ _ fun y b he =>
    Or.inr ⟨C.rowKeep _ _ he,R.var_digits (C.rowCode _).digits.fst⟩

include C in
theorem lower_energy [Fintype I] [Nonempty I] (hr : Robust R) (hε : 0 ≤ ε) (hh : 0 < h)
    (hδ : 0 ≤ δ) (hd : δ < 1/2) :
    lower r T B F n - ((fac r)^2 * prefixError V (5*δ) h + 2*(fac r * pairError V δ h ε)) ≤
      (R.source D hh o).energy := by
  have hu : (fac r)^2 * (C.law R D hh).energy ≤
      upper r T F n + (fac r)^2 * prefixError V (5*δ) h := by
    have he := R.prefix_bound hh (C.law R D hh) (fun i => mask C.u C.s (choose r i))
      (fun _ => C.emits R D hδ _)
    apply (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq
    rw [mul_add,mean_match C.u C.s T F n C.length C.sub C.dis C.budget]
  have hp : Trial.cross r T B F n - fac r * pairError V δ h ε ≤
      fac r * 𝔼 j, (R.source D hh o).cross ((C.law R D hh).f j) := by
    rw [← mean_count C.s T B F n C.budget,← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (fpos r).le
    have comm {x y z : ℝ} : x-y ≤ z ↔ x-z ≤ y := by constructor <;> intro <;> linarith
    rw [comm,← Finset.expect_sub_distrib]
    refine Finset.expect_le Finset.univ_nonempty fun j _ => comm.mp ?_
    refine Finset.le_expect Finset.univ_nonempty fun i _ => comm.mp ?_
    exact (abs_sub_le_iff.mp (C.pairing R D hr hε hh hd i (choose r j))).2
  have hd' := via_test (R.source D hh o) (C.law R D hh)
    (D := Trial.cross r T B F n) (e := upper r T F n + (fac r)^2 * prefixError V (5*δ) h -
      Trial.cross r T B F n) (fpos r).le (by linarith only [hu]) hp
  linarith only [hd',diff r T B F n]

end Start
end Trial

end
end HeckeResearch.Readings
end

section
/-! Omitting one out of several disjoint blocks, then observing an arbitrary remaining block. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings
open scoped Classical Topology BigOperators
noncomputable section

namespace Trial

variable {α β Y ι : Type} {q r T b : ℕ} {o : Fin (r+1) × Y → Obs α}

def lastBound (r T b : ℕ) (n : ℝ) :=
  ((T:ℝ) - 2*b + b/(r+1:ℝ)) / n

lemma omitted (c : Finset ι) (t : Fin (r+1) → Finset ι) (n : ℝ)
    (sub : ∀ i, t i ⊆ c) (sz : ∀ i, (t i).card = b)
    (dis : Pairwise fun i j => Disjoint (t i) (t j)) :
    overlap n (fun i => c \ t i) = lastBound r c.card b n := by
  have e (i j) : (((c \ t i) ∩ (c \ t j)).card : ℝ) =
      (c.card : ℝ) - 2*b + if i=j then (b:ℝ) else 0 := by
    rw [show (c \ t i) ∩ (c \ t j) = c \ (t i ∪ t j) by ext; simp;tauto]
    have hs := Finset.union_subset (sub i) (sub j)
    rw [Finset.card_sdiff_of_subset hs,Nat.cast_sub (Finset.card_le_card hs)]
    by_cases h : i=j
    · subst j
      rw [Finset.union_idempotent,sz,ite_eq_left rfl]
      ring
    rw [Finset.card_union_of_disjoint (dis h),sz,sz,ite_eq_right h,Nat.cast_add]
    ring
  have av (i) : (𝔼 j, (((c \ t i) ∩ (c \ t j)).card:ℝ) / n) =
      lastBound r c.card b n := by
    rw [← Finset.expect_div]
    simp_rw [e]
    rw [Finset.expect_add_distrib,Fintype.expect_const,Finset.expect_eq_sum_div_card]
    simp [lastBound]
  simp only [overlap,av,Fintype.expect_const]

structure Finish (q T b : ℕ) (o : Fin (r+1) × Y → Obs α) where
  ι : Type
  [fin : Fintype ι]
  base : DigitCode α ι q
  time : ι → ℕ
  c : Finset ι
  t : Fin (r+1) → Finset ι
  extra : Finset ι
  code : Fin (r+1) × Y → DigitCode α ι q
  sub : ∀ i, t i ⊆ c
  sz : ∀ i, (t i).card = b
  dis : Pairwise fun i j => Disjoint (t i) (t j)
  separate : Disjoint extra c
  length : c.card + extra.card = T
  same : ∀ y, Same base (code y) time
  groups : ∀ i, Whole time (c \ t i)
  output : ∀ y, o y = ofCode (code y) ((c \ t y.1) ∪ extra)

namespace Finish
variable (C : Finish q T b o)
  {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  {V δ n h : ℝ} (R : Session X α β q n V)

instance : Fintype C.ι := C.fin

lemma residue (i) : Residue (fun j => C.c \ C.t j) i ((C.c \ C.t i) ∪ C.extra) C.extra.card := by
  have hd (j) : Disjoint C.extra (C.c \ C.t j) := C.separate.mono_right Finset.sdiff_subset
  refine ⟨Finset.card_union_of_disjoint (hd i).symm,?_⟩
  intro j
  rw [Finset.union_inter_distrib_right,Finset.disjoint_iff_inter_eq_empty.mp (hd j),
    Finset.union_empty]

lemma formula :
    chargeSq n V h (fun i => C.c \ C.t i) C.extra.card =
      lastBound r T b n + 9*tail V h := by
  rw [chargeSq,omitted C.c C.t n C.sub C.sz C.dis,lastBound,lastBound,← congrArg (fun j : ℕ => (j:ℝ)) C.length,Nat.cast_add]
  ring

variable {J Z : Type} [Fintype Y] [Fintype Z] {g : Bip (Fin (r+1)) J Y Z δ} (D : Diagram g X)

include C in
theorem upper_energy (hh : 0 < h) (j : J) :
    (R.refined D hh j o).energy ≤
      (1+5*δ) * (lastBound r T b n + 9*tail V h) + 75*h^2*(5*δ) := by
  rw [← C.formula]
  refine residual_bound R (base := C.base) hh _ C.groups fun i => ⟨{
    J := Y × Z
    K := D.edges i j
    code := fun x => C.code (i,x.1)
    mask := fun _ => (C.c \ C.t i) ∪ C.extra
    close := (Session.thin_edges D i j).error R.topX
    same := fun _ => C.same _
    extra := fun _ => C.residue i
    reading := ?_
  }⟩
  unfold Session.refined
  simp only [C.output]

end Finish
end Trial

end
end HeckeResearch.Readings
end

section
/-!
How rare discrepancies affect the activation cost.
Adapted from the community CurveBSD development and OpenAI math,
commit 0364b3e06d1c3b91010358658966a9ae79491f15.
-/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings
open scoped Classical Topology BigOperators
noncomputable section

open Transport Finset intervalIntegral

variable {X:Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  {α β:Type} {q:ℕ} {n V h δ ε:ℝ}
  {I J Y Z:Type} [Fintype I]
  (R:Session X α β q n V) (H:Robust R)

def NearEq (V ε:ℝ) (o p:Obs α) : Prop :=
  ∃ B, Keeps p o B ∧ Keeps o p B ∧ mass B * (V+1) ≤ ε

lemma NearEq.symm {o p : Obs α} (h:NearEq V ε o p) : NearEq V ε p o := by
  obtain ⟨B,g,k,w⟩ := h
  exact ⟨B,k,g,w⟩

include H in
lemma clip_near {o p:Obs α} (ho:NearEq V ε o p) (hh:0≤h) :
    (∫ t in -h..h, dist (R.arena.level h o.fst t) (R.arena.level h p.fst t)) ≤
      2 * √ε := by
  obtain ⟨B,g,k,w⟩ := ho
  rw [intervalIntegral.integral_of_le (by linarith)]
  apply (setIntegral_le_integral
    (Score.integrable_gap (R.clip_l2 h o.fst).l1 (R.clip_l2 h p.fst).l1)
    (Filter.Eventually.of_forall fun _ => dist_nonneg)).trans
  refine le_trans ?_ (H.two g k w)
  have hn := (R.digit_l2 o.fst).l1
  have hp := (R.digit_l2 p.fst).l1
  apply (Score.d₁_sup (hn.inf (Score.L1.const h)) (hp.inf (Score.L1.const h))
    (Score.L1.const _)).trans
  apply (Score.d₁_inf hn hp (Score.L1.const h)).trans
  apply le_of_sq_le_sq _ (Score.d₂_nonneg ..)
  simpa [R.topY] using Score.d₁_sq_le (R.digit_l2 o.fst) (R.digit_l2 p.fst)

variable (c:Cut)
section
variable {Ω:Type} (A:Arena X Ω n)
lemma atom_value (i:I) (x x':X) (o o':Obs Ω):
  c.gap (atom c A i x o) (atom c A i x' o') =
   rate I (∫ s in -c.h..c.h,
    dirDist (A.block x (A.level c.h o s)) (A.block x' (A.level c.h o' s))):=by
 rw [Cut.gap,expect_eq_sum_div_card,card_univ,sum_eq_single i]
 · simp [read_atom,rate]
 · intro j _ h
   simp [read_atom,h,dirDist]
 · exact fun h => (h (mem_univ _)).elim
end

include H
lemma atom_gap (i:I) (x:X) (o p:Obs α)
    (close : x ≠ ⊤ → NearEq V ε o p) :
    c.gap (atom c R.arena i x o.fst) (atom c R.arena i x p.fst) ≤
      rate I (2*√ε) * codim x := by
  by_cases hx:x=⊤
  · rw [hx,atom_top,atom_top,c.gap_eq_zero le_rfl,codim_top,mul_zero]
  rw [atom_value,rate,rate,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hanti (u:Obs α):Antitone fun s => R.block x (R.arena.level c.h u.fst s) :=
    fun _ _ k => R.toPlane.block_mono le_rfl (R.arena.level_antitone _ _ k)
  apply (integral_mono c.lo (dirInt (hanti o) (hanti p) ..)
    (distInt (hanti o) (hanti p) ..) (fun _ => dirDist_le_dist ..)).trans
  simp only [R.toPlane.block_dist_right]
  rw [intervalIntegral.integral_const_mul, ← R.topX, ← codim,mul_comm (2*√ε)]
  exact mul_le_mul_of_nonneg_left (clip_near R H (close hx) c.nonneg) (codim_nonneg x)

lemma pay_diff (S:I×Y → X) (o:I×Y → Obs α) (U:Finset (I×Y)) (p:I×Y → Obs α)
    (h : ∀ y,S y≠⊤ → NearEq V ε (o y) (p y)) :
    |pay c R.arena S (fun y => (o y).fst) U - pay c R.arena S (fun y => (p y).fst) U| ≤
      rate I (2*√ε) * ∑ y∈U,codim (S y) := by
  rw [abs_sub_le_iff,mul_sum]
  constructor
  · exact (c.value_compare ..).trans ((c.gap_finset_inf ..).trans (sum_le_sum
      (fun y _ => atom_gap R H c _ _ _ _ (fun hy => (h y hy).symm))))
  · exact (c.value_compare ..).trans ((c.gap_finset_inf ..).trans (sum_le_sum
      (fun y _ => atom_gap R H c _ _ _ _ (h y))))

variable [Nonempty I] [Fintype Y] [Fintype Z] {g : Bip I J Y Z δ} (D : Diagram g X)

omit H R c in
lemma incident_sum (hδ:δ≤1) (j:J) {a:ℝ} (ha:0≤a):
    ∑ z, rate I a * ∑ y, codim (D.incident (j,z) y) ≤ 2*a := by
  rw [← mul_sum,sum_comm,mul_comm 2]
  exact rate_mul_sum_le ha (fun i => (D.sum_E_le i j).trans (by linarith))

def Shear {g : Bip I J Y Z δ} (V ε : ℝ) (j : J) (o p : I×Y → Obs α) :=
  ∀ z : Z, ∃ e : Equiv.Perm α, ∀ y, 0 < g.f y (j,z) →
    NearEq V ε ((o y).comap e) (p y)

lemma local_pay (hδ : δ ≤ 1) (j : J) (o p : I×Y → Obs α)
    (hs : Shear (g := g) V ε j o p) :
    |D.localSum c R.arena j (fun y => (o y).fst) -
     D.localSum c R.arena j (fun y => (p y).fst)| ≤ 2*(2*√ε) := by
  rw [Diagram.localSum,Diagram.localSum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  refine le_trans (sum_le_sum ?_) (incident_sum D hδ j (by positivity : 0 ≤ 2*√ε))
  intro z _
  obtain ⟨e,he⟩ := hs z
  rw [pay_equiv c R.arena _ _ (fun y => ((o y).comap e).fst)
    (e.prodCongr (Equiv.refl β)) (fun _ _ => rfl)]
  exact pay_diff R H c _ _ _ _ (fun y hy =>
    he y (of_not_not (mt (D.E_eq_top y (j,z)) hy)))

lemma refined_price (hδ : δ ∈ Set.Icc (0:ℝ) 1) (j : J) (o p : I×Y → Obs α)
    (hs : Shear (g := g) V ε j o p) (hh : 0 < h) (t : ℝ) (ht : |t| ≤ h) :
    |(R.refined D hh j o).price t - (R.refined D hh j p).price t| ≤
      2*h*δ + 4*√ε := by
  let u : Cut := ⟨h,t,ht⟩
  have ho := D.edge_local u R.arena hδ.1 j (fun y => (o y).fst)
  have hp := D.edge_local u R.arena hδ.1 j (fun y => (p y).fst)
  have hc := abs_le.mp (local_pay R H u D hδ.2 j o p hs)
  rw [Session.refined_price,Session.refined_price]
  change |_ - _| ≤ 2*u.h*δ + 4*√ε
  rw [abs_le]
  dsimp only [u] at *
  constructor <;> linarith only [ho,hp,hc]

lemma final_cost (hδ : δ ∈ Set.Icc (0:ℝ) 1) (j : J) (o p : I×Y → Obs α)
    (hs : Shear (g := g) V ε j o p) (hh : 0 < h) :
    (R.source D hh o).energy ≤
      (R.refined D hh j p).energy + 24*h^2*δ + 32*h*√ε := by
  have ha := (abs_le.mp (R.refine_energy D j hh o)).2
  have hb := (R.refined D hh j o).compare (R.refined D hh j p)
    (refined_price R H D hδ j o p hs hh)
  linarith only [ha,hb]

end
end HeckeResearch.Readings
end

section
/-! Integrating activation costs before smoothing preserves submodularity and marginal bounds. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings
open scoped Classical Topology BigOperators
noncomputable section

namespace Integrated
open Transport Finset
variable {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  {α β I Y : Type} [Fintype I] {q : ℕ} {n V h : ℝ}

def threshold (hh : 0 < h) (t : ℝ) : Cut where
  h := h
  t := max (-h) (min h t)
  abs_le := abs_le.mpr ⟨le_max_left ..,max_le (neg_le_self hh.le) (min_le_left ..)⟩

variable (R : Session X α β q n V) (hh : 0 < h) (S : I×Y → X)
  (o : I×Y → Obs α)

def levelAct (t : ℝ) (U : Finset (I×Y)) : ℝ :=
  pay (threshold hh t) R.arena S (fun y => (o y).fst) U

lemma integrable (U) : IntervalIntegrable (fun t => levelAct R hh S o t U) volume (-h) h := by
  apply Antitone.intervalIntegrable
  intro t u htu
  apply (threshold hh t).le_value
  intro L
  refine ((threshold hh u).value_le _ L).trans (add_le_add ?_ le_rfl)
  rw [Cut.fee_def,Cut.fee_def]
  exact mul_le_mul_of_nonneg_right
    (sub_le_sub_left (max_le_max le_rfl (min_le_min le_rfl htu)) _) (codim_nonneg _)

def whole (U) := ∫ t in -h..h, levelAct R hh S o t U

lemma inc_integrable (U y) :
    IntervalIntegrable (fun t => increment (levelAct R hh S o t) U y) volume (-h) h :=
  (integrable R hh S o _).sub (integrable R hh S o _)

lemma inc_whole (U y) :
    increment (whole R hh S o) U y = ∫ t in -h..h, increment (levelAct R hh S o t) U y :=
  (intervalIntegral.integral_sub (integrable R hh S o _) (integrable R hh S o _)).symm

lemma sub (t) : Subcost (levelAct R hh S o t) := subcost_pay ..

lemma full_sub : Subcost (whole R hh S o) where
  empty := by simp only [whole, (sub R hh S o _).empty,intervalIntegral.integral_zero]
  mono := fun U W hUW => intervalIntegral.integral_mono (neg_le_self hh.le)
    (integrable R hh S o U) (integrable R hh S o W) (fun t => (sub R hh S o t).mono hUW)
  diminishing := by
    intro U W hUW y
    rw [inc_whole,inc_whole]
    exact intervalIntegral.integral_mono (neg_le_self hh.le)
      (inc_integrable R hh S o W y) (inc_integrable R hh S o U y)
      (fun t => (sub R hh S o t).diminishing hUW y)

def action : Activation (I×Y) (Obs α) where
  C := whole R hh S
  sub := full_sub R hh S
  congr := by
    intro U o p e
    unfold whole
    refine intervalIntegral.integral_congr fun t _ => ?_
    exact (act (threshold hh t) R.arena S).congr U
      (o := fun y => (o y).fst) (o' := fun y => (p y).fst) fun y hy => by rw [e y hy]
  cap y := 2*h * (rate I h * codim (S y))
  cap_nonneg y := mul_nonneg (by positivity) (mul_nonneg (rate_nonneg hh.le) (codim_nonneg _))
  cap_bound := by
    intro o U y
    rw [inc_whole]
    have he : (∫ _t in -h..h, (rate I h * codim (S y))) = 2*h * (rate I h * codim (S y)) := by
      rw [intervalIntegral.integral_const,smul_eq_mul];ring
    rw [← he]
    refine intervalIntegral.integral_mono (neg_le_self hh.le)
      (inc_integrable R hh S o U y) intervalIntegrable_const fun t => ?_
    exact increment_pay_le (threshold hh t) R.arena S (fun y => (o y).fst) U y

variable [Fintype Y]

lemma budget :
    (action R hh S).budget = 2*h * (rate I h * ∑ y, codim (S y)) := by
  simp only [Activation.budget,action,mul_sum]

variable {κ : Type*} [LinearOrder κ] (k : I×Y ↪ κ)

lemma marginal_eq (y) :
    marginal k ((action R hh S).C o) y =
      ∫ t in -h..h, marginal k (levelAct R hh S o t) y :=
  inc_whole R hh S o _ _

lemma marginal_int (y) :
    IntervalIntegrable (fun t => marginal k (levelAct R hh S o t) y) volume (-h) h :=
  inc_integrable R hh S o _ _

end Integrated

end
end HeckeResearch.Readings
end
