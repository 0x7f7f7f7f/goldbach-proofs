import Mathlib

theorem Conjectures.LanglandsBridges.DanusPrincipalSquareFibre : (by
  classical
  exact
    ∀ (k I J : Type) [Field k] [CharP k 2] [PerfectRing k 2] [Fintype I]
      (A : Matrix J I k) (B : (I → k) ≃ₗ[k] (I → k))
      (ι : (J → k) →ₗ[k] (I → k)) (z : I → k),
      let sq := fun {L : Type} (x : L → k) i => (x i)^2
      let F := {w : I → k // ι (A.mulVec w) + B (sq w) = z}
      let S := {u : J → k // sq u = (A.map (fun a => a^2)).mulVec (B.symm (z + ι u))}
      ∃ e : F ≃ S, ∀ w, (e w).val = A.mulVec w.val) := by
  classical
  intro k I J _ _ _ _ A B ι z sq F S
  let φ := frobeniusEquiv k 2
  have inj {L : Type} : Function.Injective (fun v : L → k => sq v) := by
    intro x y h
    funext i
    exact φ.injective (congrFun h i)
  have hm (w : I → k) :
      sq (A.mulVec w) = (A.map (fun x => x^2)).mulVec (sq w) := by
    funext i
    change φ (∑ j, A i j * w j) = ∑ j, φ (A i j) * φ (w j)
    rw [map_sum]
    simp only [map_mul]
  have can (x y : I → k) : x + (y+x) = y := by
    funext i
    simp only [Pi.add_apply]
    rw [add_comm (y i), CharTwo.add_cancel_left]
  have hf (w : F) : sq w.val = B.symm (z + ι (A.mulVec w.val)) := by
    rw [B.eq_symm_apply]
    have H := congrArg (fun t => t + ι (A.mulVec w.val)) w.property
    change ι _ + B (sq w.val) + ι _ = z + ι _ at H
    rw [add_comm (ι _) (B _), add_comm (B _ + _) _, can] at H
    exact H
  let f : F → S := fun w => ⟨A.mulVec w.val, by rw [hm, hf w]⟩
  have hin : Function.Injective f := by
    intro w v h
    have he : A.mulVec w.val = A.mulVec v.val := congrArg Subtype.val h
    apply Subtype.ext
    apply inj
    change sq w.val = sq v.val
    rw [hf w, hf v, he]
  have hsur : Function.Surjective f := by
    intro u
    let w := fun i => φ.symm (B.symm (z + ι u.val) i)
    have hw : sq w = B.symm (z + ι u.val) := by funext i; exact φ.apply_symm_apply _
    have hu : A.mulVec w = u.val := by
      apply inj
      change sq (A.mulVec w) = sq u.val
      rw [hm, hw, u.property]
    have hv : ι (A.mulVec w) + B (sq w) = z := by
      rw [hu,hw,B.apply_symm_apply,can]
    exact ⟨⟨w,hv⟩, Subtype.ext hu⟩
  exact ⟨Equiv.ofBijective f ⟨hin,hsur⟩,fun _ => rfl⟩
