import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.TameCM
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.Rays

/- Physical space transport for the three real directions. -/
noncomputable section
open Finset Filter
open scoped Classical BigOperators
namespace NineCM.Beam
open Edge Fejer

variable {N M : ℕ} [NeZero N] {R D C B : ℝ} {z : Triple}

lemma tiny_view (h : ∀ v, ‖point z v‖ ≤ C*‖v‖) (hc : 0 ≤ C)
    {i : Cubic81.Edge.Grid N} (hi : Cubic81.Fejer.tiny M R i) :
    tiny M (C*R) (axis N z i) := by
  obtain ⟨v,rfl,hr,hm⟩ := hi
  exact ⟨point z v,(axis_reduce _ _).symm,(h v).trans
    (mul_le_mul_of_nonneg_left hr hc),point_mod _ hm⟩

lemma tiny_character {x : Grid N} (hx : tiny M R x) :
    Tame M R 1 (fun ξ : Freq N => ξ x) := by
  have h := Tame.average (u:=fun _ : Unit => x) (β:=fun _ => 1)
    (singleton_nonempty ()) (fun _ _ => hx) (fun _ _ => by simp)
  have he : circle {()} (fun _ => x) (fun _ => 1) = (fun ξ : Freq N => ξ x) := by
    funext ξ
    simp [circle]
  rwa [he] at h

def project (z : Triple) : (Cubic81.Edge.Freq N → ℂ) →ₗ[ℂ] (Freq N → ℂ) where
  toFun P ξ := P (view z ξ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma project_apply (z : Triple) (P : Cubic81.Edge.Freq N → ℂ) (ξ : Freq N) :
    project z P ξ = P (view z ξ) := rfl

lemma tame_view (h : ∀ v, ‖point z v‖ ≤ C * ‖v‖) (hc : 0 ≤ C)
    {P : Cubic81.Edge.Freq N → ℂ} (hP : Cubic81.Fejer.Tame M R B P) :
    Tame M (C*R) B (project z P) := by
  let f := fun x : Cubic81.Edge.Grid N => fun ξ : Freq N => synth P x * ξ (axis N z x)
  have ha (x : Cubic81.Edge.Grid N) : Tame M (C*R) ‖synth P x‖ (f x) := by
    by_cases hx : synth P x = 0
    · have he : f x = 0 := by ext ξ; simp [f,hx]
      rw [he,hx,norm_zero]
      exact .zero
    have ht := (tiny_character (tiny_view h hc (hP.loc _ hx))).scale (synth P x)
    rw [mul_one] at ht
    exact ht
  have he : project z P = ∑ x, f x := by
    funext ξ
    rw [project_apply,← wave_synth P (view z ξ),Finset.sum_apply]
    rfl
  rw [he]
  exact (Tame.sum univ (fun x _ => ha x)).mono le_rfl hP.mass

def pairAxis (z : Triple) (i j : Fin 3) (p : Cubic81.Edge.Grid N × Cubic81.Edge.Grid N) :=
  axis N (orient z i) p.1 + axis N (orient z j) p.2

lemma pairAxis_inj (hz : z ≠ 0) {i j : Fin 3} (hij : i ≠ j)
    (h : ∀ k v, ‖point (orient z k) v‖ ≤ C * ‖v‖) (hc : 0 ≤ C)
    (hN : 4*(C*R) < (N:ℝ))
    {s t : Finset (Cubic81.Edge.Grid N)} (hs : ∀ x ∈ s, Cubic81.Fejer.tiny M R x)
    (ht : ∀ x ∈ t, Cubic81.Fejer.tiny M R x) :
    Set.InjOn (pairAxis (N:=N) z i j) ↑(s ×ˢ t) := by
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  obtain ⟨hd,hf⟩ := mem_product.mp hcd
  obtain ⟨x,rfl,hx,_⟩ := hs a ha
  obtain ⟨y,rfl,hy,_⟩ := ht b hb
  obtain ⟨v,rfl,hv,_⟩ := hs c hd
  obtain ⟨w,rfl,hw,_⟩ := ht d hf
  simp only [pairAxis,axis_reduce,← map_add] at he
  have bound (u : Cubic81.Triple) (hu : ‖u‖ ≤ R) (k : Fin 3) :
      ‖point (orient z k) u‖ ≤ C*R := (h _ _).trans (mul_le_mul_of_nonneg_left hu hc)
  have lim (u v : Cubic81.Triple) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
      ‖point (orient z i) u + point (orient z j) v‖ ≤ C*R+C*R :=
    (norm_add_le _ _).trans (add_le_add (bound _ hu _) (bound _ hv _))
  have e : (x,y) = (v,w) := paired_inj hz hij (sub_eq_zero.mp
    (small_eq_zero (N:=N) ((norm_sub_le _ _).trans_lt
      ((add_le_add (lim _ _ hx hy) (lim _ _ hv hw)).trans_lt (by linarith)))
      (by rw [map_sub,he,sub_self])))
  exact congrArg (fun p : Triple => (Cubic81.Edge.reduce N p.1, Cubic81.Edge.reduce N p.2)) e

end NineCM.Beam
end
