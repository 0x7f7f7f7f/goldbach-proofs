import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Common
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Piece
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Serre
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.PieceLower
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.PieceInj
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.PiecePreimage

noncomputable section
open scoped Classical
open EIC
namespace ACG

variable {K : Type} [Field K] {f : V8 K →ₗ[K] Space K}

private def reassemble (p : Root → V8 K) : Space K →ₗ[K] V8 K where
  toFun y := (∑ i : I, y.1 i • sh K i) + ∑ b : Root, y.2 b • p b
  map_add' y z := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' c y := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      smul_add, Finset.smul_sum, smul_smul]

private theorem reassemble_cor (p : Root → V8 K) (i : I) :
    reassemble p (cor K (e i)) = sh K i := by
  simp [reassemble, cor, cart, e, ite_smul]

private theorem reassemble_rv (p : Root → V8 K) (b : Root) :
    reassemble p (rv K b.val) = p b := by
  change (∑ i : I, (0 : K) • sh K i) +
    ∑ c : Root, (if c.val = b.val then (1 : K) else 0) • p c = p b
  rw [Finset.sum_eq_single b]
  · simp
  · intro c _ hc
    rw [ite_eq_right (fun h => hc (Subtype.ext h)), zero_smul]
  · simp

private theorem reassemble_right (hf : Model K f) (p : Root → V8 K)
    (hp : ∀ b, f (p b) = rv K b.val) : Function.RightInverse (reassemble p) f := by
  intro y
  have hcart : ∑ i : I, y.1 i • cor K (e i) = cart y.1 := by
    apply Prod.ext
    · funext j
      simp [Prod.fst_sum, Finset.sum_apply, cor, cart, e]
    · simp [Prod.snd_sum, cor, cart]
  change f ((∑ i : I, y.1 i • sh K i) + ∑ b : Root, y.2 b • p b) = y
  simp only [map_add, map_sum, map_smul, hf.2.2.1, hp, hcart]
  exact (space_decomp y).symm

theorem piece_span (M : Submodule K (V8 K)) (hh : ∀ i, sh K i ∈ M)
    (hp : ∀ d a v, Piece K d a v → v ∈ M) (v : V8 K) : v ∈ M := by
  let P (x : V8 K) := ∀ N : Submodule K (V8 K), (∀ i, sh K i ∈ N) →
    (∀ d a v, Piece K d a v → v ∈ N) → x ∈ N
  suffices P v from this M hh hp
  refine serre_induction K P (fun N _ _ => N.zero_mem)
    (fun x y hx hy N h₁ h₂ => N.add_mem (hx N h₁ h₂) (hy N h₁ h₂))
    (fun c x hx N h₁ h₂ => N.smul_mem c (hx N h₁ h₂))
    (fun i _ h₁ _ => h₁ i) (fun d i _ _ h₂ => h₂ d _ _ (Piece.one i)) ?_ ?_ v
  · intro i x hx N h₁ h₂
    refine hx (N.comap (LieAlgebra.ad K _ (sh K i))) ?_ ?_
    · intro j
      rw [Submodule.mem_comap, LieAlgebra.ad_apply, sh_sh]
      exact N.zero_mem
    · intro d a y hy
      rw [Submodule.mem_comap, LieAlgebra.ad_apply, Piece.cartan hy i]
      exact N.smul_mem _ (h₂ d a y hy)
  · intro d i x hx N h₁ h₂
    refine hx (N.comap (LieAlgebra.ad K _ (SX K d i))) ?_ ?_
    · intro j
      rw [Submodule.mem_comap, LieAlgebra.ad_apply, ← lie_skew, sh_sx]
      exact N.neg_mem (N.smul_mem _ (h₂ d _ _ (Piece.one i)))
    · intro d' a y hy
      rw [Submodule.mem_comap, LieAlgebra.ad_apply]
      by_cases hd : d = d'
      · subst d
        exact h₂ d' _ _ (Piece.grow i hy)
      rw [Bool.eq_not_of_ne hd]
      by_cases ha : a = e i
      · obtain ⟨t, ht⟩ := Piece.lower_one hy i ha
        rw [ht]
        exact N.smul_mem t (h₁ i)
      · exact h₂ d' _ _ (Piece.lower hy i ha)

variable [CharZero K]

private theorem compatible_lift (hf : Model K f) (b : Root) :
    ∃ v : V8 K, f v = rv K b.val ∧
      ∀ (d : Bool) (a : L), Positive a → oriented d a = b.val → Piece K d a v := by
  rcases root_sign b.property with h | h
  · obtain ⟨v, hv, he⟩ := piece_preimage hf true b.property h
    refine ⟨v, he, ?_⟩
    rintro (_ | _) a ha heq
    · change -a = b.val at heq
      exact (Positive.not_neg ha (heq.symm ▸ h)).elim
    · change a = b.val at heq
      rw [heq]
      exact hv
  · obtain ⟨v, hv, he⟩ := piece_preimage hf false (rt_neg b.property) h
    change f v = rv K (- -b.val) at he
    rw [neg_neg] at he
    refine ⟨v, he, ?_⟩
    rintro (_ | _) a ha heq
    · change -a = b.val at heq
      rw [neg_eq_iff_eq_neg.mp heq]
      exact hv
    · change a = b.val at heq
      subst a
      exact (Positive.not_neg ha h).elim

private theorem reassemble_piece (hf : Model K f) (p : Root → V8 K)
    (hp : ∀ b d a, Positive a → oriented d a = b.val → Piece K d a (p b))
    (hr : Function.RightInverse (reassemble p) f) {d : Bool} {a : L} {v : V8 K}
    (hv : Piece K d a v) : reassemble p (f v) = v := by
  by_cases hz : v = 0
  · simp [hz]
  obtain ⟨t, ht⟩ := piece_image hf hv
  by_cases ha : Rt (oriented d a)
  · have hl : Piece K d a (reassemble p (f v)) := by
      rw [ht, map_smul, reassemble_rv p ⟨_, ha⟩]
      exact Piece.smul t (hp _ d a (Piece.positive hv hz) rfl)
    have hd : Piece K d a (reassemble p (f v) - v) := by
      rw [sub_eq_add_neg]
      exact Piece.add hl (by simpa only [neg_one_smul] using Piece.smul (-1 : K) hv)
    exact sub_eq_zero.mp (piece_inj hf hd (by rw [map_sub, hr (f v), sub_self]))
  · rw [rv_zero_of_not_rt K ha, smul_zero] at ht
    exact (hz (piece_inj hf hv ht)).elim

theorem model_bijective {K : Type} [Field K] [CharZero K] {f : V8 K →ₗ[K] Space K}
    (hf : Model K f) : Function.Bijective f := by
  choose p hp using compatible_lift hf
  have hr := reassemble_right hf p (fun b => (hp b).1)
  have hl : Function.LeftInverse (reassemble p) f := by
    intro v
    let M := ((reassemble p).comp f).eqLocus LinearMap.id
    refine piece_span M ?_ ?_ v
    · intro i
      change reassemble p (f (sh K i)) = sh K i
      rw [hf.2.2.1, reassemble_cor]
    · intro d a x hx
      exact reassemble_piece hf p (fun b => (hp b).2) hr hx
  exact ⟨hl.injective, hr.surjective⟩

end ACG
