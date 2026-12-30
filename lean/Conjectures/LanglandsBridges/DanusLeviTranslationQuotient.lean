import Mathlib
open Finset
set_option maxHeartbeats 1600000 in

theorem Conjectures.LanglandsBridges.DanusLeviTranslationQuotient : (by
  classical
  exact
    ∀ (R V : Type) [CommRing R] [AddCommGroup V] [Module R V]
      (L : Module.End R V) (D : Submodule R V) (x : V),
      x ∈ D → D.map L = D ⊓ LinearMap.range L →
      let K := LinearMap.ker L
      let W := D.comap L
      (∀ y, (x + L y ∈ D ↔ y ∈ W)) ∧
      ∃ e : (K ⧸ D.comap K.subtype) ≃ₗ[R] (W ⧸ D.comap W.subtype),
        ∀ a : K, ∀ b : W, (e ((D.comap K.subtype).mkQ a) =
          (D.comap W.subtype).mkQ b ↔ b.val - a.val ∈ D)) := by
  intro R V _ _ _ L D x hx hm K W
  constructor
  · intro y
    exact ⟨fun h => show L y ∈ D by simpa using D.sub_mem h hx, fun h => D.add_mem hx h⟩
  let f : K →ₗ[R] W := K.subtype.codRestrict W (by
    intro a
    change L a.val ∈ D
    rw [show L a.val = 0 from a.property]
    exact D.zero_mem)
  let P := D.comap K.subtype
  let Q := D.comap W.subtype
  let e := P.liftQ (Q.mkQ.comp f) (by
    intro a ha
    rw [LinearMap.mem_ker, LinearMap.comp_apply]
    exact (Submodule.Quotient.mk_eq_zero Q).mpr ha)
  have eq (a : K) (b : W) : e (P.mkQ a) = Q.mkQ b ↔ b.val - a.val ∈ D := by
    rw [eq_comm]
    exact Submodule.Quotient.eq Q (x:=b) (y:=f a)
  have bij : Function.Bijective e := by
    constructor
    · intro u v he
      obtain ⟨a,rfl⟩ := P.mkQ_surjective u
      obtain ⟨b,rfl⟩ := P.mkQ_surjective v
      exact (Submodule.Quotient.eq P).mpr ((eq b (f a)).mp he.symm)
    · intro z
      obtain ⟨b,rfl⟩ := Q.mkQ_surjective z
      have hb : L b.val ∈ D.map L := by
        rw [hm]; exact ⟨b.property,⟨b.val,rfl⟩⟩
      obtain ⟨d,hd,ed⟩ := hb
      let a : K := ⟨b.val-d,by change L (b.val-d) = 0;rw [map_sub,ed,sub_self]⟩
      refine ⟨P.mkQ a,(eq a b).mpr ?_⟩
      simpa [a] using hd
  exact ⟨LinearEquiv.ofBijective e bij,eq⟩
