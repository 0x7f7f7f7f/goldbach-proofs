import Mathlib

set_option maxHeartbeats 12000000 in
theorem Conjectures.LanglandsBridges.V222Part6HeightCechSection : (by
  classical
  exact
    ∀ (G T X : Type) [Group G] [Group T] [CommGroup X]
      (A B : Subgroup G) (N : ℕ → Subgroup G) (r : ℕ)
      (π : G →* X) (s : X → G) (α : T →* MulAut G) (β : T →* MulAut X),
      A ≤ π.ker → B ≤ π.ker → (∀ x, π (s x) = x) →
      (∀ t x, α t (s x) = s (β t x)) →
      (∀ t g, g ∈ π.ker → α t g ∈ π.ker) →
      N 0 = π.ker → N r = ⊥ → Antitone N →
      (∀ i, i < r → ∀ g : G, ∀ h ∈ N i, g*h*g⁻¹*h⁻¹ ∈ N (i+1)) →
      (∀ i, i < r → ∀ h ∈ N i, ∃ a ∈ A ⊓ N i, ∃ b ∈ B ⊓ N i, h*(a*b⁻¹)⁻¹ ∈ N (i+1)) →
      ∃ x : G → X, (∀ g, ∃ a ∈ A, ∃ b ∈ B, g = a * s (x g) * b⁻¹) ∧
        (∀ t g, π (α t g) = β t (π g)) ∧
        ∀ g h, (x g = x h ↔ ∃ a ∈ A, ∃ b ∈ B, g = a*h*b⁻¹)) := by
  classical
  intro G T X _ _ _ A B N r π s α β ha hb hs ht hk h0 hr _ hc hd
  have decomp (g : G) (i : ℕ) (hi : i ≤ r) :
      ∃ a ∈ A, ∃ b ∈ B, g * (a * s (π g) * b⁻¹)⁻¹ ∈ N i := by
    induction i with
    | zero =>
      refine ⟨1,A.one_mem,1,B.one_mem,?_⟩
      rw [h0,MonoidHom.mem_ker]
      simp [hs]
    | succ i ih =>
      obtain ⟨x,hx,y,hy,he⟩ := ih (by omega)
      let w := x * s (π g) * y⁻¹
      let e := g * w⁻¹
      obtain ⟨a,ha',b,hb',hd'⟩ := hd i hi e he
      refine ⟨a*x,A.mul_mem ha'.1 hx,b*y,B.mul_mem hb'.1 hy,?_⟩
      have h1 := hc i hi g b hb'.2
      have h2 := hc i hi b e he
      have h3 := (N (i+1)).mul_mem h1 ((N (i+1)).mul_mem h2 hd')
      convert h3 using 1
      unfold e w
      group
  have all (g : G) : ∃ a ∈ A, ∃ b ∈ B, g = a * s (π g) * b⁻¹ := by
    obtain ⟨a,ha',b,hb',e⟩ := decomp g r le_rfl
    rw [hr,Subgroup.mem_bot,mul_inv_eq_one] at e
    exact ⟨a,ha',b,hb',e⟩
  refine ⟨π,all,?_,?_⟩
  · intro t g
    have hmem : g * (s (π g))⁻¹ ∈ π.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,hs,mul_inv_cancel]
    have e := MonoidHom.mem_ker.mp (hk t _ hmem)
    rw [map_mul,map_inv,ht,map_mul,map_inv,hs,mul_inv_eq_one] at e
    exact e
  intro g h
  constructor
  · intro e
    obtain ⟨a,ha',b,hb',eg⟩ := all g
    obtain ⟨u,hu,v,hv,eh⟩ := all h
    refine ⟨a*u⁻¹,A.mul_mem ha' (A.inv_mem hu),b*v⁻¹,B.mul_mem hb' (B.inv_mem hv),?_⟩
    rw [e] at eg
    rw [eh]
    exact eg.trans (by group)
  · rintro ⟨a,ha',b,hb',rfl⟩
    change π (a * h * b⁻¹) = π h
    rw [map_mul,map_mul,map_inv,MonoidHom.mem_ker.mp (ha ha'),MonoidHom.mem_ker.mp (hb hb')]
    simp
