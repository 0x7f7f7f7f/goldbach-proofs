import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace TorExt

theorem prodSmooth (F M N:Type) [Field F] [AddCommGroup M] [AddCommGroup N]
    (hm:Algebra.Smooth F (AddMonoidAlgebra F M)) (hn:Algebra.Smooth F (AddMonoidAlgebra F N)) :
    Algebra.Smooth F (AddMonoidAlgebra F (M × N)) := by
  have : Algebra.Smooth (AddMonoidAlgebra F N) (AddMonoidAlgebra (AddMonoidAlgebra F N) M) :=
    Algebra.Smooth.of_equiv (AddMonoidAlgebra.scalarTensorEquiv F (AddMonoidAlgebra F N))
  have : Algebra.Smooth F (AddMonoidAlgebra (AddMonoidAlgebra F N) M) :=
    Algebra.Smooth.comp F (AddMonoidAlgebra F N) _
  exact Algebra.Smooth.of_equiv (AddMonoidAlgebra.curryAlgEquiv F).symm

theorem transport (F M N:Type) [Field F] [AddCommGroup M] [AddCommGroup N] (f:M ≃+ N)
    (hn:Algebra.Smooth F (AddMonoidAlgebra F N)) :
    Algebra.Smooth F (AddMonoidAlgebra F M) :=
  Algebra.Smooth.of_equiv (AddMonoidAlgebra.domCongr F F f.symm)

end TorExt
end
