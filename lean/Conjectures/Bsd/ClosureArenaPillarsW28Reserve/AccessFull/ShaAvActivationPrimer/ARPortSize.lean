import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAccessExact.A01ParamAndBounds
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaWearFixed.Ramp
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.FsRebuild.FRCoarse01
import Conjectures.Bsd.ShaAvJetsComplete.M14bBridgeComplete

/-! A port for all stations and the probe, based on openai/math
ShaAV/SF/Jets/Pool and ShaFiniteness/Op/Space, Apache-2.0,
revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
The cardinal estimates are made on the finite representatives. -/

noncomputable section

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaWearFixed
open Conjectures.Bsd.ShaAvArenaV2.Jets
open Conjectures.Bsd.ShaAvArenaV2.NSA

namespace Conjectures.Bsd.ShaAvActivationPrimer

variable {u : ParamV} {d : ActDataV u}

open Filter ShaAvArenaV2.Pas NSA.GermKit ShaAvArenaV2.ShelfModel
open FsRebuildFixed.OpExt
namespace Supply

def Dyad (n : ℕ) : Prop := ∃ k : ℕ, n = 2 ^ k

lemma Dyad.mul {a b : ℕ} (ha : Dyad a) (hb : Dyad b) : Dyad (a*b) := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  exact ⟨i+j,(pow_add ..).symm⟩

lemma Dyad.pow {a : ℕ} (ha : Dyad a) (k : ℕ) : Dyad (a^k) := by
  obtain ⟨i,rfl⟩ := ha
  exact ⟨i*k,(pow_mul ..).symm⟩

def FitsSize (f : ℕ → ℕ) : Prop :=
  (∀ n, Dyad (f n)) ∧ ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, f n ≤ n ^ k

lemma FitsSize.mul {f g : ℕ → ℕ} (hf : FitsSize f) (hg : FitsSize g) :
    FitsSize (fun n => f n * g n) := by
  obtain ⟨a,i,h⟩ := hf
  obtain ⟨b,j,r⟩ := hg
  refine ⟨fun n => (a n).mul (b n), i+j, ?_⟩
  filter_upwards [h,r] with n hn rn
  rw [pow_add]
  exact Nat.mul_le_mul hn rn

lemma FitsSize.pow {f : ℕ → ℕ} (hf : FitsSize f) (k : ℕ) :
    FitsSize (fun n => f n ^ k) := by
  obtain ⟨a,i,h⟩ := hf
  refine ⟨fun n => (a n).pow k, i*k, ?_⟩
  filter_upwards [h] with n hn
  rw [pow_mul]
  exact Nat.pow_le_pow_left hn _

lemma sizes_prod {ι : Type} (t : Finset ι) (f : ι → ℕ → ℕ) (hf : ∀ i, FitsSize (f i)) :
    FitsSize (fun n => ∏ i ∈ t, f i n) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨fun _ => ⟨0,rfl⟩, 0, Eventually.of_forall fun _ => by simp⟩
  | insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i).mul ih

lemma sizes_up (x : ℝ) : FitsSize (fun n => upDy (n * x)) := by
  refine ⟨fun _ => (upDySpec _).property.1, 2, ?_⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (2*x)
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop 2] with n hn h2
  have h : 2*x ≤ (n : ℝ) := hm.le.trans (Nat.cast_le.mpr hn)
  have ha : (2 : ℝ) ≤ n := by exact_mod_cast h2
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_pow]
  refine (upDySpec _).property.2.2.trans ?_
  rw [mul_max_of_nonneg _ _ zero_le_two]
  exact max_le (by nlinarith) (by nlinarith)

lemma grid_size (u : ParamV) (i : pIndex u) :
    FitsSize (fun _ => Fintype.card (pGrid u (pLvl u i))) := by
  refine ⟨fun n => ?_, 1, ?_⟩
  · rw [← Fintype.card_congr (GridV.ofCoord (dim := u.dim) (n := pLvl u i)).toEquiv,
      Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact Dyad.pow (ShaAvJetsComplete.ArchExt.pLvl_dyadic u i) _
  · simp only [pow_one]
    exact eventually_ge_atTop _

abbrev Cells (u : ParamV) (s : ℝ) (n : ℕ) := PoolStdV u n s × Fin (kStdV u n s)

lemma cells_size (u : ParamV) (s : ℝ) :
    FitsSize (fun n => Nat.card (Cells u s n)) := by
  classical
  simp only [Cells, PoolStdV, RelayV, CoordV, PadV, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_pi, Fintype.card_fin]
  refine FitsSize.mul (sizes_prod _ (fun i n => Fintype.card (pGrid u (pLvl u i)) *
    (jStdV u n s i ^ (u.dim + 1) * jStdV u n s i)) ?_) (sizes_up (s * u.L ^ 2))
  intro i
  have hi := sizes_up (pJScale u s i)
  exact (grid_size u i).mul ((hi.pow _).mul hi)

lemma finite_port {S A : Type} (hs : Dyad (Nat.card S)) (ha : Dyad (Nat.card A))
    (h : Nat.card A ≤ Nat.card S) : Nonempty (Port S A) := by
  classical
  obtain ⟨a,ea⟩ := ha
  obtain ⟨b,eb⟩ := hs
  have := (Nat.card_pos_iff.mp (show 0 < Nat.card S by rw [eb]; positivity)).2
  have := (Nat.card_pos_iff.mp (show 0 < Nat.card A by rw [ea]; positivity)).2
  rw [ea,eb] at h
  have hab := (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp h
  have eq : Nat.card S = Nat.card (A × Fin (2 ^ (b-a))) := by
    rw [Nat.card_prod, Nat.card_fin, ea, eb, ← pow_add, Nat.add_sub_of_le hab]
  let e := Classical.choice (Finite.card_eq.mp eq)
  exact ⟨(Port.full e).sub Port.fst⟩

lemma port (d : ActDataV u) (s : ℝ) :
    Nonempty (HP d.S (ProdObj (PoolV u d.n s) (ProbeV u d.n s))) := by
  classical
  obtain ⟨e,he⟩ := d.room.dyadic
  let j := (support d.S.token).joint ((support (germEquiv ℕ d.n)).joint (support (germEquiv ℕ e)))
  obtain ⟨α,hα⟩ := support_le (d := d.S.token) (j := j) (Stage.le_joint_left ..)
  obtain ⟨n,hn⟩ := support_le (d := germEquiv ℕ d.n) (j := j)
    (le_trans (Stage.le_joint_left ..) (Stage.le_joint_right ..))
  obtain ⟨p,hp⟩ := support_le (d := germEquiv ℕ e) (j := j)
    (le_trans (Stage.le_joint_right ..) (Stage.le_joint_right ..))
  have en : d.n = germ j n := (germEquiv ℕ).injective (by simpa [germ] using hn.symm)
  have ep : e = germ j p := (germEquiv ℕ).injective (by simpa [germ] using hp.symm)
  have ec : hcard d.S = germ j (fun i => Nat.card (α i)) := by rw [hcard, ← hα]; rfl
  rw [ec, ep, hyMap_germ] at he
  obtain ⟨dy,k,bound⟩ := cells_size u s
  have hlarge := d.room.large k
  rw [ec, en, hyMap_germ] at hlarge
  obtain ⟨m,hm⟩ := eventually_atTop.1 bound
  have hm' := std_le_of_much_one d.fits.large (m : ℝ)
  rw [en, hnatToReal, hyMap_germ, ← germ_const j (m : ℝ)] at hm'
  have h : ∀ᶠ i in base j, Nonempty (Port (α i) (Cells u s (n i))) := by
    filter_upwards [germ_eq.mp he, (hyPred₂_iff (· ≤ ·)).mp hlarge,
      (hyPred₂_iff (· ≤ ·)).mp hm'] with i hi hl hr
    exact finite_port ⟨p i,hi⟩ (dy _) ((hm _ (Nat.cast_le.mp hr)).trans hl)
  obtain ⟨r,_,hr⟩ := reindex_of_eventually h
  let v := fun i => Classical.choice (hr i)
  have eq : (HP d.S (ProdObj (PoolV u d.n s) (ProbeV u d.n s))).token =
      g j (fun i => Port (α i) (Cells u s (n i))) := by
    rw [HP, obj₂, Obj.token_ofToken, ProdObj, obj₂, Obj.token_ofToken,
      PoolV, Obj.token_ofToken, ProbeV, HFin, Obj.token_ofToken, pK, dyLen,
      hyMap, Equiv.apply_symm_apply, ← hn, ← hα]
    rfl
  exact ⟨fromPayload _ (pay r.stage v) ((tok_pay ..).trans
    ((g_reidx r (fun i => Port (α i) (Cells u s (n i)))).trans eq.symm))⟩


open ShaAvJetsComplete ShaAvJetsComplete.ArchExt ShaAvJetsComplete.JetsW3

private lemma coord_tok {j : Hy ℕ} (u:ParamV) (d:ℕ) {st:ShelfModel.Stage} {jv:Sample → ℕ} (hj:j=germ st jv):
    (HCoordV u d j).token=GermKit.g st (fun k => CoordV u d (jv k)) := by
  have hjg: GermKit.g st jv=germEquiv ℕ j := by
    rw [hj]; exact ((germEquiv ℕ).apply_symm_apply _).symm
  rw [HCoordV,HPadV,ProdObj,ProdObj,obj₂,obj₂,NSA.Obj.token_ofToken,NSA.Obj.token_ofToken,
    HFin,HFin,NSA.Obj.token_ofToken,NSA.Obj.token_ofToken,fixed_tok_g' (pGrid u d) st]
  have hpow:= germEquiv_hyMap_g' (fun m:ℕ => m ^ (u.dim+1)) hjg
  change G.map₂ Prod _ (G.map₂ Prod
    (G.map Fin (germEquiv ℕ (hyMap (fun m => m ^ (u.dim+1)) j)))
    (G.map Fin (germEquiv ℕ j)))=_
  rw [hpow,← hjg]; rfl


/-- A dyadic family of polynomial size is small on any sufficiently large index. -/
lemma small_of_size (d : ActDataV u) (A : NSA.Obj.{0}) (f : ℕ → ℕ) (hf : FitsSize f)
    (card : ∀ (j : ShelfModel.Stage) (n : Sample → ℕ), d.n = germ j n →
      hcard A = germ j (fun i => f (n i))) : SmallPort A d.n := by
  obtain ⟨dy,k,bound⟩ := hf
  obtain ⟨j,n,hn⟩ := hy_single_germ d.n
  have en := hn.symm
  have hc := card j n en
  constructor
  · choose e he using dy
    refine ⟨germ j (fun i => e (n i)), ?_⟩
    rw [hc, hyMap_germ]
    exact germ_eq.mpr (Eventually.of_forall fun i => he (n i))
  · refine ⟨k, ?_⟩
    obtain ⟨m,hm⟩ := eventually_atTop.1 bound
    have hm' := std_le_of_much_one d.fits.large (m : ℝ)
    rw [en, hnatToReal, hyMap_germ, ← germ_const j (m : ℝ)] at hm'
    rw [hc, en, hyMap_germ]
    exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp hm').mono
      fun i hi => hm _ (Nat.cast_le.mp hi))

theorem workshop_small (d : ActDataV u) (s : ℝ) :
    SmallPort (ProdObj (PoolV u d.n s) (ProbeV u d.n s)) d.n := by
  apply small_of_size d _ _ (cells_size u s)
  intro j n en
  have hn : GermKit.g j n = germEquiv ℕ d.n := by
    rw [en]; exact ((germEquiv ℕ).apply_symm_apply _).symm
  have eq : (ProdObj (PoolV u d.n s) (ProbeV u d.n s)).token =
      GermKit.g j (fun i => Cells u s (n i)) := by
    rw [ProdObj, obj₂, Obj.token_ofToken, PoolV, Obj.token_ofToken, ProbeV, HFin,
      Obj.token_ofToken, pK, dyLen, hyMap, Equiv.apply_symm_apply, ← hn]
    rfl
  rw [hcard, eq]
  rfl

lemma coord_size (u : ParamV) (x : ℝ) :
    FitsSize (fun n : ℕ => Nat.card (CoordV u (seedGridV u) (upDy (n*x)))) := by
  classical
  letI : NeZero (seedGridV u) := by
    obtain ⟨k,h⟩ := seedGrid_dyadicV u
    exact ⟨by rw [h]; exact (Nat.two_pow_pos _).ne'⟩
  have hgrid : FitsSize (fun _ : ℕ => Fintype.card (pGrid u (seedGridV u))) := by
    refine ⟨fun _ => ?_, 1, ?_⟩
    · rw [← Fintype.card_congr (GridV.ofCoord (dim := u.dim) (n := seedGridV u)).toEquiv,
        Fintype.card_fun, Fintype.card_fin, ZMod.card]
      exact Dyad.pow (seedGrid_dyadicV u) _
    · simp only [pow_one]
      exact eventually_ge_atTop _
  simp only [CoordV, PadV, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
  exact hgrid.mul (((sizes_up x).pow _).mul (sizes_up x))

theorem seed_small (d : ActDataV u) (s : ℝ) :
    SmallPort (HCoordV u (seedGridV u) (dyLen d.n (seedScaleV u s))) d.n := by
  apply small_of_size d _ _ (coord_size u (seedScaleV u s))
  intro j n en
  have e : dyLen d.n (seedScaleV u s) =
      germ j (fun i => upDy (n i * seedScaleV u s)) := by
    rw [en, dyLen, hyMap_germ]
  rw [hcard, coord_tok _ _ e]
  rfl

end Supply
end Conjectures.Bsd.ShaAvActivationPrimer
