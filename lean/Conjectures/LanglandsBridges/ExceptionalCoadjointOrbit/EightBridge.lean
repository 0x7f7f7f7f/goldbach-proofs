import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.EightStep
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.EicRootAction

noncomputable section
open scoped Classical Matrix
namespace ECO

variable {a : Fin 120 → Vec 8} {S : Type} [CommRing S]

private theorem root_slot_exists (ha : Good 5 a) {b : Vec 8} (hb : EIC.Rt b) :
    ∃ t : Bool × Fin 120, root a (.inr t) = b := by
  rcases (isRoot_eight ha b).mpr hb with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact ⟨(true, i), hi⟩
  · exact ⟨(false, i), by rw [root_neg, hi, neg_neg]⟩

private theorem root_slot_eq (ha : Good 5 a) (t u : Bool × Fin 120) :
    root a (.inr t) = root a (.inr u) ↔ t = u := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  exact Sum.inr.inj (root_unique ha h (EIC.rt_ne_zero (root_eight ha u)))

private def eightIndex (ha : Good 5 a) (b : EIC.Root) : Bool × Fin 120 :=
  (root_slot_exists ha b.property).choose

private theorem eightIndex_root (ha : Good 5 a) (t : Bool × Fin 120) :
    eightIndex ha ⟨root a (.inr t), root_eight ha t⟩ = t :=
  (root_slot_eq ha _ _).mp (root_slot_exists ha (root_eight ha t)).choose_spec

/-- Reindex a Cartan block and its signed root slots as Cartan and root coordinates. -/
def eightBridge (ha : Good 5 a) (S : Type) [CommRing S] :
    (Slot 8 120 → S) →ₗ[S] EIC.Space S where
  toFun v := (fun q => v (.inl q), fun b => v (.inr (eightIndex ha b)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem eightBridge_coord (ha : Good 5 a) (v : Slot 8 120 → S) (t : Bool × Fin 120) :
    EIC.coord (eightBridge ha S v) (root a (.inr t)) = v (.inr t) := by
  rw [EIC.coord_rt _ (root_eight ha t)]
  change v (.inr (eightIndex ha _)) = _
  rw [eightIndex_root]

theorem eightBridge_injective (ha : Good 5 a) (S : Type) [CommRing S] :
    Function.Injective (eightBridge ha S) := by
  intro v w h
  funext j
  cases j with
  | inl q => exact congrArg (fun y : EIC.Space S => y.1 q) h
  | inr t => rw [← eightBridge_coord ha v, ← eightBridge_coord ha w, h]

private theorem bridge_ext (ha : Good 5 a) {v : Slot 8 120 → S} {w : EIC.Space S}
    (hc : ∀ q, v (.inl q) = w.1 q)
    (hr : ∀ t, v (.inr t) = EIC.coord w (root a (.inr t))) :
    eightBridge ha S v = w := by
  refine EIC.space_ext hc ?_
  intro b hb
  obtain ⟨t, rfl⟩ := root_slot_exists ha hb
  rw [eightBridge_coord, hr]

theorem eightBridge_cart (ha : Good 5 a) (S : Type) [CommRing S] (q : Fin 8) :
    eightBridge ha S (Pi.single (.inl q) 1) = EIC.cor S (EIC.e q) := by
  apply bridge_ext
  · intro b
    simp [Pi.single_apply, EIC.cor, EIC.cart, EIC.e, eq_comm]
  · intro t
    simp [EIC.cor]

theorem eightBridge_root (ha : Good 5 a) (S : Type) [CommRing S] (t : Bool × Fin 120) :
    eightBridge ha S (Pi.single (.inr t) 1) = EIC.rv S (root a (.inr t)) := by
  apply bridge_ext
  · intro b
    simp [EIC.rv]
  · intro u
    rw [Pi.single_apply, EIC.coord_rv S _ (root_eight ha u)]
    simp only [root_slot_eq ha, Sum.inr.injEq]

theorem eightBridge_quad (ha : Good 5 a) (i : Fin 120) (v : Slot 8 120 → S) :
    eightBridge ha S ((quad_eight S i).mulVec v) = EIC.quad S (a i) (eightBridge ha S v) := by
  rw [quad_eight, Matrix.single_mulVec, one_mul]
  change eightBridge ha S (Pi.single (.inr (true, i)) (v (.inr (false, i)))) =
    EIC.coord (eightBridge ha S v) (root a (.inr (false, i))) • EIC.rv S (a i)
  have he (z : S) : Pi.single (.inr (true, i) : Slot 8 120) z =
      z • Pi.single (.inr (true, i)) (1 : S) := by
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  rw [he, map_smul, eightBridge_root, root_pos, eightBridge_coord]

private theorem bridge_cart_column (ha : Good 5 a) (S : Type) [CommRing S]
    (i : Fin 120) (q : Fin 8) :
    eightBridge ha S ((gen a S 5 i).col (.inl q)) =
      EIC.rootOp S (a i) (eightBridge ha S (Pi.single (.inl q) 1)) := by
  rw [eightBridge_cart, EIC.rootOp_cor]
  apply bridge_ext
  · intro b
    change gen a S 5 i (.inl b) (.inl q) = _
    simp [gen, root_cart, (pos_ne ha i).symm, EIC.rv]
  · intro t
    change gen a S 5 i (.inr t) (.inl q) = _
    rw [EIC.coord_smul, EIC.coord_rv S _ (root_eight ha t)]
    simp only [gen, Matrix.of_apply, B_eight, len_eight, e_eight, Int.ediv_one, EIC.ip]
    split <;> simp

private theorem bridge_root_column (ha : Good 5 a) (S : Type) [CommRing S]
    (i : Fin 120) (t : Bool × Fin 120) :
    eightBridge ha S ((gen a S 5 i).col (.inr t)) =
      EIC.rootOp S (a i) (eightBridge ha S (Pi.single (.inr t) 1)) := by
  rw [eightBridge_root, EIC.rootOp_rv S (rt_eight ha i) (root_eight ha t)]
  by_cases ht : root a (.inr t) = -a i
  · rw [ite_eq_left ht]
    apply bridge_ext
    · intro q
      change gen a S 5 i (.inl q) (.inr t) = _
      have hD : EIC.D (a i) (a i) = 1 := rt_eight ha i
      simp [gen, ht, len_eight, B_eight, hD, EIC.cor, EIC.cart]
    · intro u
      change gen a S 5 i (.inr u) (.inr t) = _
      simp [gen, ht, EIC.cor]
  · rw [ite_eq_right ht]
    apply bridge_ext
    · intro q
      change gen a S 5 i (.inl q) (.inr t) = _
      have hn : (0 : Vec 8) ≠ root a (.inr t) + a i := fun h =>
        ht (eq_neg_of_add_eq_zero_left h.symm)
      rw [gen_inr_eight S ha i _ t ht, root_cart, ite_eq_right hn]
      split <;> simp [EIC.rv]
    · intro u
      change gen a S 5 i (.inr u) (.inr t) = _
      rw [gen_inr_eight S ha i _ t ht, add_comm (root a (.inr t))]
      by_cases hs : EIC.Rt (a i + root a (.inr t))
      · rw [ite_eq_left hs, EIC.coord_smul, EIC.coord_rv S _ (root_eight ha u)]
        split <;> simp
      · have hn : root a (.inr u) ≠ a i + root a (.inr t) :=
          fun he => hs (he ▸ root_eight ha u)
        rw [ite_eq_right hs, ite_eq_right hn, EIC.coord_zero]

theorem eightBridge_gen (ha : Good 5 a) (i : Fin 120) (v : Slot 8 120 → S) :
    eightBridge ha S ((gen a S 5 i).mulVec v) =
      EIC.rootOp S (a i) (eightBridge ha S v) := by
  have he : (eightBridge ha S).comp (gen a S 5 i).mulVecLin =
      (EIC.rootOp S (a i)).comp (eightBridge ha S) := by
    apply (Pi.basisFun S (Slot 8 120)).ext
    intro j
    rw [Pi.basisFun_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_single_one, LinearMap.comp_apply]
    cases j with
    | inl q => exact bridge_cart_column ha S i q
    | inr t => exact bridge_root_column ha S i t
  exact LinearMap.congr_fun he v

theorem eightBridge_step (ha : Good 5 a) (i : Fin 120) (t : S) (v : Slot 8 120 → S) :
    eightBridge ha S ((step a 5 i t).mulVec v) =
      EIC.x (a i) t (eightBridge ha S v) := by
  rw [step_eq_eight ha, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, map_add, map_add, map_smul, map_smul,
    eightBridge_gen, eightBridge_quad]
  rfl

end ECO
