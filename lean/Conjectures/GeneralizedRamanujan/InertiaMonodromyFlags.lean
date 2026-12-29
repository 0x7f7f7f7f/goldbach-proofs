import Mathlib
import Conjectures.GeneralizedRamanujan.FullMatchCriterion
import Conjectures.GeneralizedRamanujan.KummerInertiaNonzero
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field Conjectures.GeneralizedRamanujan
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ} {s : GlobalLabel F ℓ ι B} {p : PlaceLift v}
  {t : TameSystem p ℓ} {Q : LocalWD p.frame (localDual B p)}

theorem inertial_order (h : WDRestriction s p t Q) (a : p.frame.degree.ker) :
    IsOfFinOrder (s.inertiaRep p a) ↔ tameValue t ι a = 0 ∨ Q.N = 0 := by
  let R := Q.r.comp p.frame.degree.ker.subtype
  let y := R.rangeRestrict a
  have : Finite R.range := Q.inertiaFinite
  have ho : 0 < orderOf y := orderOf_pos _
  have he : (R a) ^ orderOf y = 1 := congrArg Subtype.val (pow_orderOf_eq_one y)
  constructor
  · intro hx
    by_cases ha : tameValue t ι a = 0
    · exact Or.inl ha
    obtain ⟨m,hm,hx'⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
    refine Or.inr (inertia_detects_monodromy s p t Q h _ (tame_pow_nonzero p t a ha
      (m * orderOf y) (Nat.mul_pos hm ho).ne') ?_)
    change s.inertiaRep p (a ^ (m * orderOf y)) = R (a ^ (m * orderOf y))
    rw [map_pow,map_pow,pow_mul,hx',one_pow,mul_comm m,pow_mul,he,one_pow]
    rfl
  · intro hc
    have eq : s.inertiaRep p a = R a := by
      rcases hc with ha | hn
      · exact inertia_read_zero_time s p t Q h a ha
      exact DFunLike.congr_fun (inertia_read_zero_monodromy s p t Q h hn) a
    rw [eq]
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨_,ho,he⟩

theorem inertia_finite_exact (h : WDRestriction s p t Q) :
    Finite (s.inertiaRep p).range ↔ Q.N = 0 :=
  finite_inertia_monodromy s p t Q h (KummerInertiaNonzero F v p ℓ t ι)

theorem inertial_order_intrinsic (h : WDRestriction s p t Q) (a : p.frame.degree.ker) :
    s.inertiaRep p a = Q.r a.val ↔ IsOfFinOrder (s.inertiaRep p a) := by
  rw [inertial_order h]
  constructor
  · intro he
    by_cases ha : tameValue t ι a = 0
    · exact Or.inl ha
    exact Or.inr (inertia_detects_monodromy s p t Q h a ha he)
  · rintro (ha|hn)
    · exact inertia_read_zero_time s p t Q h a ha
    exact DFunLike.congr_fun (inertia_read_zero_monodromy s p t Q h hn) a

theorem inertia_kernel_independent (h : WDRestriction s p t Q)
    (hn : Q.N ≠ 0) {t' : TameSystem p ℓ} {Q' : LocalWD p.frame (localDual B p)}
    (h' : WDRestriction s p t' Q') : t.tame.ker = t'.tame.ker := by
  have hn' : Q'.N ≠ 0 := fun hz => hn ((inertia_finite_exact h).mp ((inertia_finite_exact h').mpr hz))
  ext a
  have e := (inertial_order h a).symm.trans (inertial_order h' a)
  simpa [hn,hn',tameValue,MonoidHom.mem_ker] using e
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration Field Conjectures.GeneralizedRamanujan
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ} {s : GlobalLabel F ℓ ι B} {p : PlaceLift v}
  {t : TameSystem p ℓ} {Q : LocalWD p.frame (localDual B p)}


theorem exp_unit_factor (X : Module.End ℂ V) (h : IsNilpotent X)
    (z : ℂ) (hz : z ≠ 0) (n : ℕ) (hn : 2 ≤ n) :
    ∃ U : Module.End ℂ V, IsUnit U ∧ Commute X U ∧ truncated n X z - 1 = X * U := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m + 2 := ⟨n-2,by omega⟩
  induction m with
  | zero =>
    refine ⟨z • 1,?_,(Commute.one_right _).smul_right _,?_⟩
    · simpa only [Algebra.algebraMap_eq_smul_one] using
        (isUnit_iff_ne_zero.mpr hz).map (algebraMap ℂ (Module.End ℂ V))
    · simp [truncated,Finset.sum_range_succ]
  | succ m ih =>
    obtain ⟨U,hu,hc,he⟩ := ih (by omega)
    let a := z^(m+2) / ((m+2).factorial : ℂ)
    have hp : IsNilpotent (X^(m+1)) := by
      obtain ⟨k,hk⟩ := h
      exact ⟨k,by rw [← pow_mul,mul_comm,pow_mul,hk,zero_pow (by omega)]⟩
    refine ⟨a • X^(m+1) + U,(hp.smul a).isUnit_add_right_of_commute hu
      ((hc.pow_left _).smul_left _),((Commute.refl X).pow_right _ |>.smul_right _).add_right hc,?_⟩
    change truncated (m+2+1) X z - 1 = _
    rw [mul_add,mul_smul_comm,← pow_succ',← he]
    unfold truncated
    rw [Finset.sum_range_succ]
    unfold a
    abel
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration Field Conjectures.GeneralizedRamanujan
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ} {s : GlobalLabel F ℓ ι B} {p : PlaceLift v}
  {t : TameSystem p ℓ} {Q : LocalWD p.frame (localDual B p)}


theorem exp_flags (X : Module.End ℂ V) (h : IsNilpotent X)
    (z : ℂ) (hz : z ≠ 0) (n : ℕ) (hn : 2 ≤ n) (j : ℕ) :
    LinearMap.ker ((truncated n X z - 1)^j) = LinearMap.ker (X^j) ∧
    LinearMap.range ((truncated n X z - 1)^j) = LinearMap.range (X^j) := by
  obtain ⟨U,hu,hc,he⟩ := exp_unit_factor X h z hz n hn
  have hb := (Module.End.isUnit_iff _).mp (hu.pow j)
  rw [he]
  constructor
  · rw [hc.eq,hc.symm.mul_pow]
    exact LinearMap.ker_comp_of_ker_eq_bot (X^j) (LinearMap.ker_eq_bot.mpr hb.1)
  · rw [hc.mul_pow]
    exact LinearMap.range_comp_of_range_eq_top (X^j) (LinearMap.range_eq_top.mpr hb.2)

def sameFlags (X Y : Module.End ℂ V) : Prop :=
  ∀ j : ℕ, LinearMap.ker (X^j) = LinearMap.ker (Y^j) ∧
    LinearMap.range (X^j) = LinearMap.range (Y^j)

theorem inertia_flags (h : WDRestriction s p t Q) (a : p.frame.degree.ker)
    (ha : tameValue t ι a ≠ 0) (he : Q.r a.val = 1) :
    sameFlags ((s.inertiaRep p a).val.val - 1) Q.N := by
  obtain ⟨_,n,hn,_,hr⟩ := h
  have e := hr a
  rw [he] at e
  change (s.inertiaRep p a).val.val = 1 * _ at e
  rw [one_mul] at e
  rw [e]
  exact exp_flags _ Q.nilpotent _ ha n hn

theorem power_flags (h : WDRestriction s p t Q) (a : p.frame.degree.ker)
    (ha : tameValue t ι a ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ ∀ m : ℕ, 0 < m →
      sameFlags (((s.inertiaRep p a)^(k*m)).val.val - 1) Q.N := by
  let R := Q.r.comp p.frame.degree.ker.subtype
  let y := R.rangeRestrict a
  have : Finite R.range := Q.inertiaFinite
  have ho : 0 < orderOf y := orderOf_pos _
  have he : (R a) ^ orderOf y = 1 := congrArg Subtype.val (pow_orderOf_eq_one y)
  refine ⟨orderOf y,ho,fun m hm => ?_⟩
  rw [← map_pow]
  apply inertia_flags h _ (tame_pow_nonzero p t a ha _ (Nat.mul_pos ho hm).ne')
  change R (a ^ (orderOf y * m)) = 1
  rw [map_pow,pow_mul,he,one_pow]
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration Field Conjectures.GeneralizedRamanujan
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ} {s : GlobalLabel F ℓ ι B} {p : PlaceLift v}
  {t : TameSystem p ℓ} {Q : LocalWD p.frame (localDual B p)}


theorem monodromy_flags_unique (h : WDRestriction s p t Q)
    {u : TameSystem p ℓ} {R : LocalWD p.frame (localDual B p)} (h' : WDRestriction s p u R) :
    sameFlags Q.N R.N := by
  by_cases hz : Q.N = 0
  · have hr := (inertia_finite_exact h').mp ((inertia_finite_exact h).mpr hz)
    rw [hz,hr]
    exact fun _ => ⟨rfl,rfl⟩
  obtain ⟨a,ha⟩ := KummerInertiaNonzero F v p ℓ t ι
  have ha' : tameValue u ι a ≠ 0 := by
    intro he
    exact ((inertial_order h a).mp ((inertial_order h' a).mpr (Or.inl he))).elim ha hz
  obtain ⟨k,hk,ek⟩ := power_flags h a ha
  obtain ⟨l,hl,el⟩ := power_flags h' a ha'
  have e := el k hk
  rw [mul_comm l] at e
  intro j
  exact ⟨((ek l hl j).1.symm.trans (e j).1),((ek l hl j).2.symm.trans (e j).2)⟩

theorem monodromy_dimensions (h : WDRestriction s p t Q)
    {u : TameSystem p ℓ} {R : LocalWD p.frame (localDual B p)} (h' : WDRestriction s p u R)
    (i j : ℕ) : Module.finrank ℂ (LinearMap.ker (Q.N^i) ⊓ LinearMap.range (Q.N^j) : Submodule ℂ V) =
      Module.finrank ℂ (LinearMap.ker (R.N^i) ⊓ LinearMap.range (R.N^j) : Submodule ℂ V) := by
  rw [(monodromy_flags_unique h h' i).1,(monodromy_flags_unique h h' j).2]
end
end ResearchSupport.Defs.Ramanujan.C3

open ResearchSupport.Defs.Ramanujan.C3
theorem Conjectures.GeneralizedRamanujan.InertiaMonodromyFlags : (by
  classical
  exact ∀ (F V : Type) [Field F] [AddCommGroup V] [Module ℂ V]
    (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ)
    (B : ResearchSupport.Defs.Ramanujan.C3.DualFrame (Field.absoluteGaloisGroup F) V) (s : ResearchSupport.Defs.Ramanujan.C3.GlobalLabel F ℓ ι B)
    (v : ResearchSupport.Defs.Ramanujan.C3.Place F) (p : ResearchSupport.Defs.Ramanujan.C3.PlaceLift v) (t : ResearchSupport.Defs.Ramanujan.C3.TameSystem p ℓ)
    (Q : ResearchSupport.Defs.Ramanujan.C3.LocalWD p.frame (ResearchSupport.Defs.Ramanujan.C3.localDual B p)), ResearchSupport.Defs.Ramanujan.C3.WDRestriction s p t Q →
    let flags := fun X Y : Module.End ℂ V => ∀ j : ℕ,
      LinearMap.ker (X^j) = LinearMap.ker (Y^j) ∧ LinearMap.range (X^j) = LinearMap.range (Y^j)
    (∀ a : p.frame.degree.ker, IsOfFinOrder (s.inertiaRep p a) ↔
      ResearchSupport.Defs.Ramanujan.C3.tameValue t ι a = 0 ∨ Q.N = 0) ∧
    (∀ a : p.frame.degree.ker, ResearchSupport.Defs.Ramanujan.C3.tameValue t ι a ≠ 0 →
      ∃ k : ℕ, 0 < k ∧ ∀ m : ℕ, 0 < m → flags (((s.inertiaRep p a)^(k*m)).val.val - 1) Q.N) ∧
    ∀ (u : ResearchSupport.Defs.Ramanujan.C3.TameSystem p ℓ) (R : ResearchSupport.Defs.Ramanujan.C3.LocalWD p.frame (ResearchSupport.Defs.Ramanujan.C3.localDual B p)),
      ResearchSupport.Defs.Ramanujan.C3.WDRestriction s p u R → flags Q.N R.N ∧ (Q.N ≠ 0 → t.tame.ker = u.tame.ker)) := by
  intro F V _ _ _ ℓ _ ι B s v p t Q h flags
  exact ⟨inertial_order h,power_flags h,fun u R hr =>
    ⟨monodromy_flags_unique h hr,fun hn => inertia_kernel_independent h hn hr⟩⟩
