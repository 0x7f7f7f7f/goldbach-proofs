import Mathlib
open Finset
set_option maxHeartbeats 1600000 in

theorem Conjectures.LanglandsBridges.DanusCommonFrobeniusPower : (by
  classical
  exact
    ∀ (W H D : Type) [Group W] [Group H] [Group D] [Finite D]
      (d : W →* Multiplicative ℤ) (φ : W) (B : W →* H) (a : W →* D)
      (Z : Subgroup H),
      d φ = Multiplicative.ofAdd 1 →
      Set.Finite (B '' (d.ker : Set W)) →
      (∃ n : ℕ, 0 < n ∧ B φ ^ n ∈ Z) →
      ∃ m : ℕ, 0 < m ∧ B φ ^ m ∈ Z ∧ a (φ ^ m) = 1 ∧
        ∀ w, Commute (B φ ^ m) (B w)) := by
  classical
  intro W H D _ _ _ _ d φ B a Z hd hf hn
  obtain ⟨n,hn,hz⟩ := hn
  let S := B '' (d.ker : Set W)
  have : Finite S := hf
  have st (k : ℕ) (x : S) : MulAut.conj (B φ ^ k) x.val ∈ S := by
    obtain ⟨x,hx⟩ := x
    obtain ⟨u,hu,rfl⟩ := hx
    refine ⟨φ^k*u*(φ^k)⁻¹,?_,by rw [MulAut.conj_apply,map_mul,map_mul,map_inv,map_pow]⟩
    exact Subgroup.Normal.conj_mem u hu _
  let F (k : ℕ) (x : S) : S := ⟨_,st k x⟩
  obtain ⟨i,j,hij,eq⟩ := Finite.exists_ne_map_eq_of_infinite F
  obtain ⟨i,j,lt,eq⟩ : ∃ i j, i < j ∧ F i = F j := by
    rcases lt_or_gt_of_ne hij with h|h
    · exact ⟨i,j,h,eq⟩
    · exact ⟨j,i,h,eq.symm⟩
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le lt.le
  have cm (x) (hx : x ∈ S) : Commute (B φ ^ l) x := by
    have e : MulAut.conj (B φ^i) x = MulAut.conj (B φ^(i+l)) x :=
      congrArg Subtype.val (congrFun eq ⟨x,hx⟩)
    rw [pow_add,map_mul,MulAut.mul_apply] at e
    have he := (MulAut.conj (B φ^i)).injective e
    rw [MulAut.conj_apply] at he
    exact (mul_inv_eq_iff_eq_mul.mp he.symm)
  refine ⟨n*(orderOf (a φ)*l),Nat.mul_pos hn (Nat.mul_pos (orderOf_pos _) (by omega)),by rw [pow_mul]; exact Z.pow_mem hz _,?_,?_⟩
  · rw [map_pow,← mul_assoc,mul_comm n,pow_mul,pow_mul,pow_orderOf_eq_one,one_pow,one_pow]
  intro w
  let k := (d w).toAdd
  have z : B (w * (φ^k)⁻¹) ∈ S := by
    refine ⟨_,MonoidHom.mem_ker.mpr ?_,rfl⟩
    rw [map_mul,map_inv,map_zpow,hd]
    apply Multiplicative.toAdd.injective
    simp [k]
  have c := (cm _ z).mul_right (((Commute.refl (B φ)).pow_left l).zpow_right k)
  rw [map_mul,map_inv,map_zpow,inv_mul_cancel_right] at c
  rw [← mul_assoc,mul_comm _ l,pow_mul]
  exact c.pow_left _
