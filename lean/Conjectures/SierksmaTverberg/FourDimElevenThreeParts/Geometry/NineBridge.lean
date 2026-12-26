import Conjectures.SierksmaTverberg.FourDimElevenThreeParts.Geometry.Reduction
import Conjectures.SierksmaTverberg.FourDimElevenThreeParts.Base.Recovery

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Twin
open Anchor

variable {C : Type} [Fintype C]

theorem nearest_frame {v : C → Word} (hp : Profile v) (ha : Cycle v)
    (hc : Fintype.card C ≤ 15) {e : Pairing Nine.X X} (he : Nearest e v)
    (hb : boundedColors (e.column v)) (hn : (e.active v).card ≤ 9) :
    Recovery.NineFrame (e.coeff (fun _ => 1) v) (e.column v) := by
  refine ⟨e.units _ _ (fun _ => Or.inl rfl),hb,e.five hp.law,e.odd_contract _ _ ha.fourier,
    ⟨(e.five hp.law).min_size,?_⟩,?_⟩
  · rw [Fintype.card_coe]
    omega
  intro a b hab
  rw [Fintype.card_coe]
  exact (he.inherit_bound hab).trans (Nat.add_le_add_left hc _)

theorem nine_or_eight {v : C → Word} (hp : Profile v) (ha : Cycle v)
    (hb : boundedColors v) (hc : Fintype.card C ≤ 15) :
    ∃ (D : Type) (_ : Fintype D) (w : D → Word) (e : Pairing Nine.X X),
      Fintype.card D ≤ 15 ∧ Profile w ∧ Cycle w ∧ Nearest e w ∧
      Recovery.NineFrame (e.coeff (fun _ => 1) w) (e.column w) ∧
      ((e.active w).card = 8 ∨ ((e.active w).card = 9 ∧ boundedColors w)) := by
  rcases narrow_or_merge hp ha hb hc with ⟨e,he,hn⟩ | ⟨i,k,q,e,hw,hu,hc',he,hn,hb'⟩
  · exact ⟨C,_,v,e,hc,hp,ha,he,nearest_frame hp ha hc he (e.cap _ hb) (by omega),
      hn.imp_right (fun hr => ⟨hr,hb⟩)⟩
  exact ⟨_,_,joined v i k q,e,by omega,hw,hu,he,
    nearest_frame hw hu (by omega) he hb' (by omega),Or.inl hn⟩

theorem generic_nine_or_eight {P : Map11} (hp : Generic P)
    (hl : Tver.countT 3 P < 16) :
    ∃ (D : Type) (_ : Fintype D) (w : D → Word) (e : Pairing Nine.X X),
      Fintype.card D ≤ 15 ∧ Profile w ∧ Cycle w ∧ Nearest e w ∧
      Recovery.NineFrame (e.coeff (fun _ => 1) w) (e.column w) ∧
      ((e.active w).card = 8 ∨ ((e.active w).card = 9 ∧ boundedColors w)) := by
  have hr : (1:ℤ)=1 ∨ (1:ℤ)= -1 := Or.inl rfl
  apply nine_or_eight (rotate_profile hp hr 0) (geometry_cycle hp hr 0) (rotate_cap hp hr 0)
  rw [Fintype.card_coe]
  have := pool_bound P
  omega

end ElevenGeom.Twin
end
