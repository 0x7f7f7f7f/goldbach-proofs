import Conjectures.LanglandsBridges.E8IntegralHistoryDistance.Geometry

namespace Hist
open MX8 AffO

theorem history {k : Type} [Field k] [CharP k 2] (a : M (F k)) (ha : Initial a)
    (g : EndM (F k)) (n : ℕ) (hg : Integral a g) :
    Bound n g ↔ (∃ X : ℕ → EndM (F k), Origin (X 0) ∧ X n = g ∧
      (∀ i, i ≤ n → Integral a (X i)) ∧
      ∀ i, i < n → ∃ h, Bound 1 h ∧ X (i+1) = X i * h) := by
  constructor
  · intro hb
    obtain ⟨U,d,V,hu,hd,hv,rfl⟩ := refine_cost hb.cost
    obtain ⟨hdom,hint⟩ := transport ha hu hv hg
    have hs : Safe d 0 := by
      intro r _ _
      rw [b_zero_left];omega
    obtain ⟨p,h0,hn,hp,hnx⟩ := safe_chain hdom hs (by rwa [sub_zero] : Steps n (d-0))
    obtain ⟨W,hw,hvw,_⟩ := hv.inv
    refine ⟨fun i => U * Tor k (p i) * V,?_,?_,fun i _ => hint _ (hp i),?_⟩
    · dsimp only
      rw [h0,Tor_zero,mul_one]
      exact (origin_pos hu).mul hv
    · dsimp only
      rw [hn]
    · intro i hi
      refine ⟨_, bound_middle hw hv (hnx i hi),?_⟩
      dsimp only
      rw [← mul_assoc _ _ V,← mul_assoc _ W,mul_assoc _ V W,hvw,mul_one,
        mul_assoc U (Tor k (p i)) (Tor k (p (i+1)-p i)),← Tor_add,show p i + (p (i+1) - p i) = p (i+1) by abel]
  · rintro ⟨X,h0,hn,_,hs⟩
    have hc := path_cost X h0 n hs
    rw [hn] at hc
    obtain ⟨U,d,V,hu,hd,hv,rfl⟩ := refine_cost hc
    exact ⟨U,V,d,origin_pos hu,hv,(transport ha hu hv hg).1,hd.bound,rfl⟩

end Hist
