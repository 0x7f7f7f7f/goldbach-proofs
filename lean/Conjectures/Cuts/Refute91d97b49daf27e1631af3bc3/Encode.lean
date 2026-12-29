import Conjectures.Cuts.Refute91d97b49daf27e1631af3bc3.Layers

/-
SPDX-License-Identifier: Apache-2.0

The extra compact parameter gives continuous binary tests, from which
one can recover convergence of every real coordinate.
-/

noncomputable section
namespace SplitGraph
open Set Topology Filter TopologicalSpace

def bit (a b : ℝ) : Bool := decide (a < b)

theorem bit_cont {T : Type} [TopologicalSpace T] {a b : T → ℝ}
    (ca : Continuous a) (cb : Continuous b) (h : ∀ t, a t ≠ b t) :
    Continuous (fun t => bit (a t) (b t)) := by
  rw [continuous_bool_rng true]
  have eq : (fun t => bit (a t) (b t)) ⁻¹' {true} = {t | a t < b t} := by
    ext t
    simp [bit]
  rw [eq]
  refine ⟨?_,isOpen_lt ca cb⟩
  convert isClosed_le ca cb using 1
  ext t
  change a t < b t ↔ a t ≤ b t
  exact ⟨fun l => le_of_lt l, fun l => lt_of_le_of_ne l (h t)⟩

def digits (x : X) (n : ℕ) : Bits :=
  ⟨fun p => bit (read (proj x) p) (cut n (key x)),
    bit_cont (proj x).property.1 continuous_const
      (fun p => (proj x).property.2 p n _ x.property)⟩

def encode (x : X) (n : ℕ) : Z := ((pos (proj x), key x), digits x n)

theorem encode_cont : Continuous encode := by
  apply continuous_pi
  intro n
  have hd : Continuous (fun x : X => digits x n) :=
    (continuous_pi fun p =>
      bit_cont ((read_cont p).comp proj_cont) ((cut_cont n).comp key_cont)
        (fun x => (proj x).property.2 p n _ x.property)).subtype_mk _
  exact ((pos_cont.comp proj_cont).prodMk key_cont).prodMk hd

theorem recover {l : Filter X} {x : X} (h : Tendsto encode l (𝓝 (encode x))) (p : K) :
    Tendsto (fun y => read (proj y) p) l (𝓝 (read (proj x) p)) := by
  have hkey : Tendsto key l (𝓝 (key x)) := (tendsto_pi_nhds.mp h 0).fst_nhds.snd_nhds
  have hcut (n : ℕ) : Tendsto (fun y => cut n (key y)) l (𝓝 (cut n (key x))) :=
    ((cut_cont n).tendsto _).comp hkey
  have hb (n : ℕ) : ∀ᶠ y in l, bit (read (proj y) p) (cut n (key y)) =
      bit (read (proj x) p) (cut n (key x)) := by
    have e := tendsto_pi_nhds.mp
      (tendsto_subtype_rng.mp (tendsto_pi_nhds.mp h n).snd_nhds) p
    exact e ((isOpen_discrete ({(digits x n).val p} : Set Bool)).mem_nhds rfl)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨n,h1,h2⟩ := cut_between (key x) ha
    have e : ∀ᶠ y in l, a < cut n (key y) := hcut n (Ioi_mem_nhds h1)
    filter_upwards [e,hb n] with y hy e
    have v : ¬read (proj y) p < cut n (key y) := by simpa [bit,h2.not_gt] using e
    exact lt_of_lt_of_le hy (le_of_not_gt v)
  · intro b hb'
    obtain ⟨n,h1,h2⟩ := cut_between (key x) hb'
    have e : ∀ᶠ y in l, cut n (key y) < b := hcut n (Iio_mem_nhds h2)
    filter_upwards [e,hb n] with y hy e
    have v : read (proj y) p < cut n (key y) := by simpa [bit,h1] using e
    exact lt_trans v hy

theorem encode_embed : IsEmbedding encode := by
  apply IsInducing.isEmbedding
  apply isInducing_iff_nhds.mpr
  intro x
  refine le_antisymm (tendsto_iff_comap.mp (encode_cont.tendsto x)) ?_
  let l := comap encode (𝓝 (encode x))
  have h : Tendsto encode l (𝓝 (encode x)) := tendsto_comap
  have a : Tendsto (fun y => pos (proj y)) l (𝓝 (pos (proj x))) :=
    (tendsto_pi_nhds.mp h 0).fst_nhds.fst_nhds
  have b : Tendsto (fun y => read (proj y)) l (𝓝 (read (proj x))) :=
    tendsto_pi_nhds.mpr (recover h)
  have c : Tendsto proj l (𝓝 (proj x)) := tendsto_subtype_rng.mpr (a.prodMk_nhds b)
  have d : Tendsto key l (𝓝 (key x)) := (tendsto_pi_nhds.mp h 0).fst_nhds.snd_nhds
  have e : Tendsto id l (𝓝 x) := tendsto_subtype_rng.mpr (c.prodMk_nhds d)
  simpa [Tendsto] using e

theorem source_mu : Mu X :=
  ⟨fun _ => Z, fun _ => inferInstance, fun _ => Z_layered, encode, encode_embed⟩

end SplitGraph
