import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Common
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Generators

noncomputable section
open scoped Classical
open EIC CartanMatrix
namespace ACG

theorem num_ip (i j : I) : CartanMatrix.E 8 (num i) (num j) = ip (e i) (e j) := by
  revert i j
  decide +kernel

variable (K : Type) [Field K]

private def serreQ : FreeLieAlgebra K (Generators I) →ₗ⁅K⁆ V8 K :=
  (Relations.toIdeal K (CartanMatrix.E 8)).mkQ

private theorem rel_zero {r : FreeLieAlgebra K (Generators I)}
    (h : r ∈ Relations.toSet K (CartanMatrix.E 8)) : serreQ K r = 0 :=
  ((Relations.toIdeal K (CartanMatrix.E 8)).mkQ_eq_zero).mpr
    (LieSubmodule.subset_lieSpan h)

theorem sh_sh (i j : I) : ⁅sh K i, sh K j⁆ = 0 := by
  have h := rel_zero K (r := Relations.HH K (num i, num j))
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨(num i, num j), rfl⟩)))))
  dsimp only [Relations.HH, Function.uncurry, Function.comp_apply] at h
  rw [LieHom.map_lie] at h
  exact h

theorem sh_sx (d : Bool) (i j : I) :
    ⁅sh K i, SX K d j⁆ = ((eps d * ip (e i) (e j) : ℤ) : K) • SX K d j := by
  cases d
  · have h := rel_zero K (r := Relations.HF K (CartanMatrix.E 8) (num i, num j))
      (Or.inl (Or.inl (Or.inr ⟨(num i, num j), rfl⟩)))
    dsimp only [Relations.HF, Function.uncurry, Function.comp_apply] at h
    rw [map_add, LieHom.map_lie, map_zsmul, num_ip] at h
    rw [show eps false = -1 from rfl, neg_one_mul, Int.cast_smul_eq_zsmul, neg_smul]
    exact eq_neg_of_add_eq_zero_left h
  · have h := rel_zero K (r := Relations.HE K (CartanMatrix.E 8) (num i, num j))
      (Or.inl (Or.inl (Or.inl (Or.inr ⟨(num i, num j), rfl⟩))))
    dsimp only [Relations.HE, Function.uncurry, Function.comp_apply] at h
    rw [map_sub, LieHom.map_lie, map_zsmul, num_ip] at h
    rw [show eps true = 1 from rfl, one_mul, Int.cast_smul_eq_zsmul]
    exact sub_eq_zero.mp h

private theorem se_sf (i j : I) :
    ⁅se K i, sf K j⁆ = if i = j then sh K i else 0 := by
  have h := rel_zero K (r := Relations.EF K (num i, num j))
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(num i, num j), rfl⟩)))))
  dsimp only [Relations.EF, Function.uncurry, Function.comp_apply] at h
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, map_sub, LieHom.map_lie] at h
    rw [ite_eq_left rfl]
    exact sub_eq_zero.mp h
  · rw [ite_eq_right (num.injective.ne hij), LieHom.map_lie] at h
    rw [ite_eq_right hij]
    exact h

theorem sx_opp (d : Bool) (i j : I) :
    ⁅SX K d i, SX K (!d) j⁆ = if i = j then (eps d : K) • sh K i else 0 := by
  cases d
  · change ⁅sf K i, se K j⁆ = _
    rw [← lie_skew, se_sf]
    by_cases h : i = j
    · simp [h, eps]
    · simp [h, Ne.symm h]
  · simpa [SX, eps] using se_sf K i j

private def preSX (d : Bool) (i : I) : FreeLieAlgebra K (Generators I) :=
  if d then FreeLieAlgebra.of K (.E (num i)) else FreeLieAlgebra.of K (.F (num i))

private theorem serreQ_preSX (d : Bool) (i : I) : serreQ K (preSX K d i) = SX K d i := by
  cases d <;> rfl

private theorem sx_rel (d : Bool) (i j : I) :
    serreQ K (((LieAlgebra.ad K _ (preSX K d i)) ^ (-ip (e i) (e j)).toNat)
      ⁅preSX K d i, preSX K d j⁆) = 0 := by
  rw [← num_ip]
  cases d
  · exact rel_zero K (r := Relations.adF K (CartanMatrix.E 8) (num i, num j))
      (Or.inr ⟨(num i, num j), rfl⟩)
  · exact rel_zero K (r := Relations.adE K (CartanMatrix.E 8) (num i, num j))
      (Or.inl (Or.inr ⟨(num i, num j), rfl⟩))

private theorem sx_rel_zero (d : Bool) (i j : I) (h : (-ip (e i) (e j)).toNat = 0) :
    ⁅SX K d i, SX K d j⁆ = 0 := by
  have hr := sx_rel K d i j
  rw [h, pow_zero, one_apply_eq_self, LieHom.map_lie, serreQ_preSX, serreQ_preSX] at hr
  exact hr

theorem sx_same_zero (d : Bool) (i j : I) (h : ip (e i) (e j) = 0) :
    ⁅SX K d i, SX K d j⁆ = 0 :=
  sx_rel_zero K d i j (by rw [h]; rfl)

theorem sx_serre (d : Bool) (i j : I) : ⁅SX K d i, ⁅SX K d i, SX K d j⁆⁆ = 0 := by
  have hp : (-ip (e i) (e j)).toNat = 0 ∨ (-ip (e i) (e j)).toNat = 1 := by
    rw [← num_ip, CartanMatrix.E, Matrix.of_apply]
    split_ifs <;> decide
  rcases hp with h | h
  · rw [sx_rel_zero K d i j h, lie_zero]
  · have hr := sx_rel K d i j
    rw [h, pow_one, LieAlgebra.ad_apply, LieHom.map_lie, LieHom.map_lie,
      serreQ_preSX, serreQ_preSX] at hr
    exact hr

private theorem generated (M : LieSubalgebra K (V8 K))
    (h : ∀ g, serreGen K g ∈ M) (x : V8 K) : x ∈ M := by
  let f : Generators I → M := fun g => ⟨serreGen K g, h g⟩
  let F := FreeLieAlgebra.lift K f
  have he : M.incl.comp F = serreQ K := by
    apply FreeLieAlgebra.hom_ext
    intro g
    rw [LieHom.comp_apply, show F (FreeLieAlgebra.of K g) = f g from
      FreeLieAlgebra.lift_of_apply f g]
    rfl
  obtain ⟨v, hv⟩ := (Relations.toIdeal K (CartanMatrix.E 8)).surjective_mkQ x
  change serreQ K v = x at hv
  rw [← hv, ← he]
  exact (F v).property

theorem serre_induction (P : V8 K → Prop) (hz : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (t : K) x, P x → P (t • x))
    (hh : ∀ i, P (sh K i)) (hx : ∀ d i, P (SX K d i))
    (hhb : ∀ i x, P x → P ⁅sh K i, x⁆)
    (hxb : ∀ d i x, P x → P ⁅SX K d i, x⁆)
    (x : V8 K) : P x := by
  let Q := {z : V8 K | P z ∧ ∀ y, P y → P ⁅z, y⁆}
  have hzero : (0 : V8 K) ∈ Q := ⟨hz, fun y _ => by rw [zero_lie]; exact hz⟩
  have ha : ∀ {u v : V8 K}, u ∈ Q → v ∈ Q → u + v ∈ Q := by
    intro u v hu hv
    refine ⟨hadd u v hu.1 hv.1, ?_⟩
    intro y hy
    rw [add_lie]
    exact hadd _ _ (hu.2 y hy) (hv.2 y hy)
  have hs : ∀ (t : K) {u : V8 K}, u ∈ Q → t • u ∈ Q := by
    intro t u hu
    refine ⟨hsmul t u hu.1, ?_⟩
    intro y hy
    rw [smul_lie]
    exact hsmul t _ (hu.2 y hy)
  have hl : ∀ {u v : V8 K}, u ∈ Q → v ∈ Q → ⁅u, v⁆ ∈ Q := by
    intro u v hu hv
    refine ⟨hu.2 v hv.1, ?_⟩
    intro y hy
    rw [lie_lie, sub_eq_add_neg, ← neg_one_smul K]
    exact hadd _ _ (hu.2 _ (hv.2 y hy)) (hsmul _ _ (hv.2 _ (hu.2 y hy)))
  let M : LieSubalgebra K (V8 K) := ⟨⟨⟨⟨Q, ha⟩, hzero⟩, hs⟩, hl⟩
  have hgen (g : Generators I) : serreGen K g ∈ M := by
    cases g with
    | H i =>
      obtain ⟨j, rfl⟩ := num.surjective i
      exact ⟨hh j, hhb j⟩
    | E i =>
      obtain ⟨j, rfl⟩ := num.surjective i
      exact ⟨hx true j, hxb true j⟩
    | F i =>
      obtain ⟨j, rfl⟩ := num.surjective i
      exact ⟨hx false j, hxb false j⟩
  exact (generated K M hgen x).1

end ACG
