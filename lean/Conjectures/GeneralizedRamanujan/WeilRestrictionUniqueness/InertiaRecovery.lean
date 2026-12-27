import Conjectures.GeneralizedRamanujan.WeilRestrictionUniqueness.WDRestriction
namespace ResearchSupport.Defs.Ramanujan.C3
open ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

theorem frobeniusUnique {s t x : Module.End ℂ V}
    (hs : FrobeniusPart s x) (ht : FrobeniusPart t x) : s = t := by
  obtain ⟨hs,u,hn,hu,hx⟩ := hs
  obtain ⟨ht,v,hm,hv,hy⟩ := ht
  have a := hu.sub_right (Commute.one_right s)
  have b := hv.sub_right (Commute.one_right t)
  exact (Module.End.isNilpotent_isSemisimple_unique
    (a.isNilpotent_mul_left hn) hs (b.isNilpotent_mul_left hm) ht
    ((Commute.refl s).mul_right a).symm ((Commute.refl t).mul_right b).symm
    (by simpa [mul_sub] using hx.symm.trans hy)).2

variable {I : Type} [Group I]
theorem inertiaUnique (r s : I →* (Module.End ℂ V)ˣ)
    [Finite r.range] [Finite s.range]
    (t : I →* Multiplicative ℂ) (ht : ∃ a, (t a).toAdd ≠ 0)
    (N M : Module.End ℂ V) (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (eq : ∀ a, (r a).val * truncated n N (t a).toAdd =
      (s a).val * truncated m M (t a).toAdd) : N = M ∧ r = s := by
  obtain ⟨b,hb⟩ := ht
  let R := r.rangeRestrict
  let S := s.rangeRestrict
  let k := orderOf (R b) * orderOf (S b)
  have hk : k ≠ 0 := mul_ne_zero (orderOf_pos _).ne' (orderOf_pos _).ne'
  let d := b^k
  have hr : r d = 1 := by
    have hh : R d = 1 := by
      rw [show d = b^k from rfl,map_pow,show k = orderOf (R b) * orderOf (S b) from rfl,pow_mul,pow_orderOf_eq_one,one_pow]
    exact congrArg Subtype.val hh
  have hs : s d = 1 := by
    have hh : S d = 1 := by
      unfold d k
      rw [map_pow,mul_comm,pow_mul,pow_orderOf_eq_one,one_pow]
    exact congrArg Subtype.val hh
  have hd : (t d).toAdd ≠ 0 := by
    simp [d, nsmul_eq_mul,hk,hb]
  have poly (a : I) (l : Module.End ℂ V →ₗ[ℂ] ℂ) (z : ℂ) :
      l ((r a).val * truncated n N z) = l ((s a).val * truncated m M z) := by
    obtain ⟨p,hp⟩ := (Conjectures.GeneralizedRamanujan.TruncatedRootCoordinates
      _ N n hn (l.comp (LinearMap.mulLeft ℂ (r a).val))).1
    obtain ⟨q,hq⟩ := (Conjectures.GeneralizedRamanujan.TruncatedRootCoordinates
      _ M m hm (l.comp (LinearMap.mulLeft ℂ (s a).val))).1
    change ∀ z, l ((r a).val * truncated n N z) = p.eval z at hp
    change ∀ z, l ((s a).val * truncated m M z) = q.eval z at hq
    rw [hp,hq]
    suffices p = q by rw [this]
    apply Polynomial.eq_of_infinite_eval_eq
    have inj : Function.Injective (fun i : ℕ => (t (a*d^i)).toAdd) := by
      intro i j h
      simp [nsmul_eq_mul] at h
      exact h.resolve_right (fun he => hd (by rw [he]; rfl))
    apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨i,rfl⟩
    change p.eval _ = q.eval _
    rw [← hp,← hq]
    have h := eq (a*d^i)
    rw [map_mul r,map_mul s,map_pow r,map_pow s,hr,hs,one_pow,mul_one,mul_one] at h
    exact congrArg l h
  have full (a : I) (z : ℂ) :
      (r a).val * truncated n N z = (s a).val * truncated m M z := by
    let B := Module.finBasis ℂ (Module.End ℂ V)
    apply B.repr.injective
    ext i
    exact poly a (B.coord i) z
  have hcurve : truncated n N = truncated m M := by
    funext z
    simpa using full 1 z
  have vel (X : Module.End ℂ V) (k : ℕ) (h : 2 ≤ k) : Velocity (truncated k X) X :=
    fun l => (Conjectures.GeneralizedRamanujan.TruncatedRootCoordinates _ X k h l).2
  refine ⟨(vel N n hn).unique (hcurve.symm ▸ vel M m hm),?_⟩
  have zero (X : Module.End ℂ V) (k : ℕ) (h : 2 ≤ k) : truncated k X 0 = 1 := by
    unfold truncated
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
    · simp
    · intro i _ hi
      simp [zero_pow hi]
  apply MonoidHom.ext
  intro a
  apply Units.ext
  simpa only [zero N n hn,zero M m hm,mul_one] using full a 0

end
end ResearchSupport.Defs.Ramanujan.C3
