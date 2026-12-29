import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Common
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.PieceLower
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Lowest
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.RootOrder

noncomputable section
open scoped Classical
open EIC
namespace ACG

theorem rv_zero_of_not_rt (K : Type) [Field K] {a : L} (ha : ¬ Rt a) : rv K a = 0 := by
  refine Prod.ext rfl (funext fun b => ?_)
  exact ite_eq_right (fun h : b.val = a => ha (h ▸ b.property))

private theorem orient_add (d : Bool) (a b : L) :
    oriented d (a+b) = oriented d a + oriented d b := by
  cases d
  · exact neg_add a b
  · rfl

private theorem orient_simple (d : Bool) (i : I) : Rt (oriented d (e i)) := by
  cases d
  · exact rt_neg (rt_e i)
  · exact rt_e i

private theorem orient_ne {a : L} (ha : Positive a) (d : Bool) (i : I) :
    oriented d a ≠ -oriented d (e i) := by
  have hn : a ≠ -e i := fun h => (pos_simple i).not_neg (h ▸ ha)
  cases d
  · intro h
    exact hn (neg_injective h)
  · exact hn

private theorem root_add_image (K : Type) [Field K] {a b : L} (ha : Rt a) (hn : b ≠ -a) :
    ∃ t : K, rootOp K a (rv K b) = t • rv K (a+b) := by
  by_cases hb : Rt b
  · rw [rootOp_rv K ha hb, ite_eq_right hn]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨0, (zero_smul K _).symm⟩
  · exact ⟨0, by rw [rv_zero_of_not_rt K hb, map_zero, zero_smul]⟩

variable {K : Type} [Field K] {f : V8 K →ₗ[K] Space K}

private theorem sx_image (hf : Model K f) (d : Bool) (i : I) :
    f (SX K d i) = (eps d : K) • rv K (oriented d (e i)) := by
  cases d <;> simp [SX, eps, oriented, hf.1, hf.2.1]

private theorem cartan_faithful (hf : Model K f) (i : I) (t : K)
    (hz : f (t • sh K i) = 0) : t = 0 := by
  rw [map_smul, hf.2.2.1] at hz
  have h := congrArg (fun v : Space K => v.1 i) hz
  simpa [cor, cart, e] using h

theorem piece_image (hf : Model K f) {d : Bool} {a : L} {v : V8 K}
    (hv : Piece K d a v) : ∃ t : K, f v = t • rv K (oriented d a) := by
  induction hv with
  | zero a => exact ⟨0, by rw [map_zero, zero_smul]⟩
  | add _ _ ih ih' =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := ih'
    exact ⟨s + t, by rw [map_add, hs, ht, add_smul]⟩
  | smul s _ ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨s * t, by rw [map_smul, ht, smul_smul]⟩
  | one i => exact ⟨_, sx_image hf d i⟩
  | @grow i a v hv ih =>
    by_cases hz : v = 0
    · exact ⟨0, by rw [hz, lie_zero, map_zero, zero_smul]⟩
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := root_add_image K (orient_simple d i) (orient_ne (hv.positive hz) d i)
    refine ⟨(eps d : K) * (s*t), ?_⟩
    rw [hf.2.2.2, sx_image hf, hs, ad_smul, ad_rv K (orient_simple d i), LinearMap.smul_apply,
      map_smul, ht, orient_add, smul_smul, smul_smul]
    rw [mul_assoc]

theorem piece_inj {K : Type} [Field K] [CharZero K] {f : V8 K →ₗ[K] Space K}
    (hf : Model K f) {d : Bool} {a : L} {v : V8 K}
    (hv : Piece K d a v) (hz : f v = 0) : v = 0 := by
  suffices ∀ n : ℕ, ∀ {b : L} {w : V8 K}, (ht b).toNat < n →
      Piece K d b w → f w = 0 → w = 0 from
    this _ (Nat.lt_succ_self _) hv hz
  intro n
  induction n with
  | zero => intro b w h; omega
  | succ n ih =>
    intro b w h hw hfw
    by_cases hz' : w = 0
    · exact hz'
    have hp := hw.positive hz'
    obtain ⟨i, hi⟩ := positive_ip hp
    apply lowest_zero d i (ip (e i) b) hi w (hw.cartan i)
    have hl : f ⁅SX K (!d) i, w⁆ = 0 := by rw [hf.2.2.2, hfw, map_zero]
    by_cases hb : b = e i
    · obtain ⟨t, he⟩ := hw.lower_one i hb
      rw [he] at hl
      rw [he, cartan_faithful hf i t hl, zero_smul]
    · refine ih ?_ (hw.lower i hb) hl
      have hh := hp.ht_pos
      rw [ht_sub_simple]
      omega

end ACG
