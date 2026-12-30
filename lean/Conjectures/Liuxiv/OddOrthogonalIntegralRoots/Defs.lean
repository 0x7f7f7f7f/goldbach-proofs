import Mathlib
namespace RootO
variable {R U : Type} [CommRing R] [AddCommGroup U] [Module R U]
abbrev Sp (R U : Type) := R × U × R
def H (B : LinearMap.BilinForm R U) (x y : Sp R U) := x.1*y.2.2 + B x.2.1 y.2.1 + x.2.2*y.1
def X (h : R) (B : LinearMap.BilinForm R U) (t : U) (x : Sp R U) :=
    (x.1 - B t x.2.1 - h * B t t * x.2.2, x.2.1 + x.2.2 • t, x.2.2)
def Y (h : R) (B : LinearMap.BilinForm R U) (t : U) (x : Sp R U) :=
    (x.1, x.2.1 + x.1 • t, x.2.2 - B t x.2.1 - h * B t t * x.1)
end RootO
