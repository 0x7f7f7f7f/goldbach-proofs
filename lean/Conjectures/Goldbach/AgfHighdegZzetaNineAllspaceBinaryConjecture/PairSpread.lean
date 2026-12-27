import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.PullCM

/- Two transverse real sublattices supply a product number of distinct shifts. -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace NineCM.Beam
open Edge Fejer

lemma phase_extend {X Y : Type} {s : Finset X} {g : X → Y} (h : Set.InjOn g ↑s)
    {u : X → ℂ} (hu : ∀ x, ‖u x‖ = 1) :
    ∃ β : Y → ℂ, (∀ y, ‖β y‖ = 1) ∧ ∀ x ∈ s, β (g x) = u x := by
  let β (y : Y) := if a : ∃ x ∈ s, g x = y then u a.choose else 1
  refine ⟨β,fun y => ?_,fun x hx => ?_⟩
  · unfold β
    split
    · exact hu _
    · simp
  have a : ∃ w ∈ s, g w = g x := ⟨x,hx,rfl⟩
  rw [show β (g x) = u a.choose from dite_eq_left a]
  exact congrArg u (h a.choose_spec.1 hx a.choose_spec.2)

variable {N M : ℕ} [NeZero N] {z : Triple} {i j : Fin 3} {A A' R C B B' : ℝ}

lemma paired_circle {s t : Finset (Cubic81.Edge.Grid N)}
    {u v : Cubic81.Edge.Grid N → ℂ}
    (hi : Set.InjOn (pairAxis (N:=N) z i j) ↑(s ×ˢ t))
    (hu : ∀ x, ‖u x‖ = 1) (hv : ∀ x, ‖v x‖ = 1) :
    ∃ β : Grid N → ℂ, (∀ y, ‖β y‖ = 1) ∧
      (project (orient z i) (circle s id u)) * (project (orient z j) (circle t id v)) =
       circle ((s ×ˢ t).image (pairAxis z i j)) id β := by
  obtain ⟨β,hβ,he⟩ := phase_extend hi (u:=fun p => u p.1 * v p.2)
    (fun x => by rw [norm_mul,hu,hv,one_mul])
  refine ⟨β,hβ,?_⟩
  funext ξ
  rw [Pi.mul_apply,project_apply,project_apply,circle,circle,circle,
    expect_image hi,expect_product,expect_mul]
  refine expect_congr rfl fun x hx => ?_
  rw [mul_expect]
  refine expect_congr rfl fun y hy => ?_
  rw [he (x,y) (mem_product.mpr ⟨hx,hy⟩)]
  change u x * ξ (axis N (orient z i) x) * (v y * ξ (axis N (orient z j) y)) =
    u x * v y * ξ (axis N (orient z i) x + axis N (orient z j) y)
  rw [AddChar.map_add_eq_mul]
  ring

lemma paired_atom (hz : z ≠ 0) (hij : i ≠ j)
    (h : ∀ k v, ‖point (orient z k) v‖ ≤ C * ‖v‖) (hc : 0 ≤ C)
    (hN : 4*(C*R) < (N:ℝ)) (_ha : 0 ≤ A) (ha' : 0 ≤ A')
    {P Q : Cubic81.Edge.Freq N → ℂ}
    (hP : Cubic81.Fejer.SpreadAtom M R A B P) (hQ : Cubic81.Fejer.SpreadAtom M R A' B' Q) :
    SpreadAtom M (C*R+C*R) (A*A') (B*B')
      (project (orient z i) P * project (orient z j) Q) := by
  obtain ⟨s,u,F,hA,hs,hu,hF,rfl⟩ := hP
  obtain ⟨t,v,G,hA',ht,hv,hG,rfl⟩ := hQ
  have hi := pairAxis_inj hz hij h hc hN hs ht
  obtain ⟨β,hβ,he⟩ := paired_circle hi hu hv
  refine ⟨(s ×ˢ t).image (pairAxis z i j),β,project (orient z i) F * project (orient z j) G,?_,?_,hβ,
    (tame_view (h i) hc hF).mul (tame_view (h j) hc hG),?_⟩
  · rw [card_image_of_injOn hi,card_product,Nat.cast_mul]
    exact mul_le_mul hA hA' ha' (by positivity)
  · intro x hx
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp hx
    exact (tiny_view (h i) hc (hs a (mem_product.mp hp).1)).add
      (tiny_view (h j) hc (ht b (mem_product.mp hp).2))
  rw [← he]
  exact mul_mul_mul_comm _ _ _ _

lemma paired_spread (hz : z ≠ 0) (hij : i ≠ j)
    (h : ∀ k v, ‖point (orient z k) v‖ ≤ C * ‖v‖) (hc : 0 ≤ C)
    (hN : 4*(C*R) < (N:ℝ)) (ha : 0 ≤ A) (ha' : 0 ≤ A')
    {P Q : Cubic81.Edge.Freq N → ℂ}
    (hP : Cubic81.Fejer.Spread M R A B P) (hQ : Cubic81.Fejer.Spread M R A' B' Q) :
    Spread M (C*R+C*R) (A*A') (B*B')
      (project (orient z i) P * project (orient z j) Q) := by
  refine Cubic81.Fejer.Envelope.map hP
    ((LinearMap.mulRight ℂ (project (orient z j) Q)).comp (project (orient z i)))
      (Cubic81.Fejer.Spread.nonneg hQ) ?_
  intro b F hF
  change Spread _ _ _ (b*B') (project (orient z i) F * project (orient z j) Q)
  have hb := Cubic81.Fejer.Spread.nonneg (show Cubic81.Fejer.Spread M R A b F from .atom hF)
  rw [mul_comm b]
  refine Cubic81.Fejer.Envelope.map hQ
    ((LinearMap.mulLeft ℂ (project (orient z i) F)).comp (project (orient z j))) hb ?_
  intro b' G hG
  rw [mul_comm b']
  exact .atom (paired_atom hz hij h hc hN ha ha' hF hG)

end NineCM.Beam
end
