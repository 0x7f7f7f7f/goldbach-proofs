import Mathlib
import Conjectures.LanglandsBridges.ESevenContactIntegralSplitting.Part001

section
namespace Seven67

def liftT : J → H → Txt := ![
  ![[(1,[])],[],[],[],[],[],[],[],[],[],[],[(-1,[.inr 20])],[(1,[.inr 20])],[(-1,[.inr 20])],[(-1,[.inl 5,.inr 20])],[(-1,[.inl 1,.inr 20])],[(1,[.inl 1,.inr 20])],[(-1,[.inr 26]),(-1,[.inl 5,.inl 5,.inr 20])],[(1,[.inl 1,.inl 5,.inr 20])],[(1,[.inl 5,.inr 26]),(1,[.inr 6,.inr 20]),(1,[.inl 5,.inl 5,.inl 5,.inr 20])],[(-1,[.inl 5,.inr 26]),(-1,[.inr 6,.inr 20]),(-1,[.inl 5,.inl 5,.inl 5,.inr 20])],[(-1,[.inl 5,.inr 26]),(-1,[.inr 6,.inr 20]),(1,[.inl 1,.inl 5,.inl 5,.inr 20]),(-1,[.inl 5,.inl 5,.inl 5,.inr 20])],[(-1,[.inr 29]),(1,[.inl 1,.inl 5,.inr 26]),(-1,[.inr 11,.inr 20]),(2,[.inl 1,.inr 6,.inr 20]),(1,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 20])],[(-1,[.inr 29]),(1,[.inl 1,.inl 5,.inr 26]),(-2,[.inr 11,.inr 20]),(2,[.inl 1,.inr 6,.inr 20]),(1,[.inl 5,.inl 5,.inr 26]),(1,[.inl 5,.inr 6,.inr 20]),(1,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 20]),(1,[.inl 5,.inl 5,.inl 5,.inl 5,.inr 20])],[(-1,[.inr 29]),(1,[.inl 1,.inl 5,.inr 26]),(-2,[.inr 11,.inr 20]),(2,[.inl 1,.inr 6,.inr 20]),(2,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 20])],[(1,[.inl 1,.inr 29]),(-1,[.inl 1,.inl 1,.inl 5,.inr 26]),(2,[.inl 1,.inr 11,.inr 20]),(1,[.inl 5,.inr 1,.inr 26]),(-2,[.inl 1,.inl 1,.inr 6,.inr 20]),(-1,[.inl 1,.inl 5,.inl 5,.inr 26]),(1,[.inr 1,.inr 6,.inr 20]),(-1,[.inl 1,.inl 1,.inl 5,.inl 5,.inl 5,.inr 20]),(1,[.inl 5,.inl 5,.inl 5,.inr 1,.inr 20]),(-1,[.inl 1,.inl 5,.inl 5,.inl 5,.inl 5,.inr 20])],[(1,[.inl 1,.inr 29]),(1,[.inl 5,.inr 29]),(-1,[.inr 16,.inr 20]),(-1,[.inl 1,.inl 1,.inl 5,.inr 26]),(2,[.inl 1,.inr 11,.inr 20]),(1,[.inl 5,.inr 1,.inr 26]),(-2,[.inl 1,.inl 1,.inr 6,.inr 20]),(-2,[.inl 1,.inl 5,.inl 5,.inr 26]),(1,[.inl 5,.inr 11,.inr 20]),(1,[.inr 4,.inr 6,.inr 20]),(-2,[.inl 1,.inl 5,.inr 6,.inr 20]),(-1,[.inl 5,.inl 5,.inl 5,.inr 26]),(-1,[.inl 5,.inl 5,.inr 6,.inr 20]),(-1,[.inl 1,.inl 1,.inl 5,.inl 5,.inl 5,.inr 20]),(1,[.inl 5,.inl 5,.inl 5,.inr 1,.inr 20]),(-2,[.inl 1,.inl 5,.inl 5,.inl 5,.inl 5,.inr 20]),(-1,[.inl 5,.inl 5,.inl 5,.inl 5,.inl 5,.inr 20])],[(-1,[.inr 1,.inr 29]),(1,[.inr 4,.inr 29]),(1,[.inr 14,.inr 26]),(1,[.inr 20,.inr 20]),(-1,[.inr 20,.inr 21]),(-1,[.inl 1,.inr 16,.inr 20]),(1,[.inl 5,.inr 6,.inr 26]),(1,[.inl 1,.inl 5,.inr 1,.inr 26]),(-1,[.inl 5,.inr 10,.inr 26]),(-1,[.inl 5,.inr 16,.inr 20]),(-1,[.inr 1,.inr 11,.inr 20]),(-1,[.inl 1,.inl 5,.inr 4,.inr 26]),(1,[.inr 6,.inr 6,.inr 20]),(1,[.inr 4,.inr 11,.inr 20]),(2,[.inl 1,.inr 1,.inr 6,.inr 20]),(-2,[.inl 1,.inr 4,.inr 6,.inr 20]),(2,[.inl 5,.inl 5,.inr 1,.inr 26]),(-2,[.inl 5,.inl 5,.inr 4,.inr 26]),(1,[.inl 5,.inr 1,.inr 6,.inr 20]),(-1,[.inl 5,.inl 5,.inr 11,.inr 20]),(1,[.inl 5,.inl 5,.inr 14,.inr 20]),(-1,[.inl 5,.inr 4,.inr 6,.inr 20]),(1,[.inl 5,.inl 5,.inl 5,.inr 6,.inr 20]),(1,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 1,.inr 20]),(-1,[.inl 5,.inl 5,.inl 5,.inr 10,.inr 20]),(-1,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 4,.inr 20]),(2,[.inl 5,.inl 5,.inl 5,.inl 5,.inr 1,.inr 20]),(-2,[.inl 5,.inl 5,.inl 5,.inl 5,.inr 4,.inr 20])],[(-1,[.inl 1,.inl 1,.inr 29]),(1,[.inr 4,.inr 29]),(-1,[.inl 1,.inl 5,.inr 29]),(1,[.inr 14,.inr 26]),(-1,[.inr 20,.inr 21]),(1,[.inl 1,.inl 1,.inl 1,.inl 5,.inr 26]),(-2,[.inl 1,.inl 1,.inr 11,.inr 20]),(-1,[.inl 1,.inl 5,.inr 1,.inr 26]),(-1,[.inl 5,.inr 10,.inr 26]),(-1,[.inl 5,.inr 16,.inr 20]),(2,[.inl 1,.inl 1,.inl 1,.inr 6,.inr 20]),(1,[.inr 1,.inr 11,.inr 20]),(-1,[.inl 1,.inl 5,.inr 4,.inr 26]),(1,[.inr 4,.inr 11,.inr 20]),(2,[.inl 1,.inl 1,.inl 5,.inl 5,.inr 26]),(-1,[.inl 1,.inl 5,.inr 11,.inr 20]),(-3,[.inl 1,.inr 4,.inr 6,.inr 20]),(1,[.inl 5,.inl 5,.inr 1,.inr 26]),(2,[.inl 1,.inl 1,.inl 5,.inr 6,.inr 20]),(-2,[.inl 5,.inl 5,.inr 4,.inr 26]),(1,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 26]),(-1,[.inl 5,.inl 5,.inr 11,.inr 20]),(1,[.inl 5,.inl 5,.inr 14,.inr 20]),(-1,[.inl 5,.inr 4,.inr 6,.inr 20]),(2,[.inl 1,.inl 5,.inl 5,.inr 6,.inr 20]),(1,[.inl 1,.inl 1,.inl 1,.inl 5,.inl 5,.inl 5,.inr 20]),(-1,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 1,.inr 20]),(-1,[.inl 5,.inl 5,.inl 5,.inr 10,.inr 20]),(-1,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 4,.inr 20]),(2,[.inl 1,.inl 1,.inl 5,.inl 5,.inl 5,.inl 5,.inr 20]),(1,[.inl 5,.inl 5,.inl 5,.inl 5,.inr 1,.inr 20]),(-2,[.inl 5,.inl 5,.inl 5,.inl 5,.inr 4,.inr 20]),(1,[.inl 1,.inl 5,.inl 5,.inl 5,.inl 5,.inl 5,.inr 20])],[(1,[.inl 1,.inr 1,.inr 29]),(-1,[.inl 1,.inr 4,.inr 29]),(-1,[.inl 1,.inr 14,.inr 26]),(1,[.inl 1,.inr 20,.inr 21]),(1,[.inl 1,.inl 1,.inr 16,.inr 20]),(1,[.inl 5,.inr 11,.inr 26]),(-1,[.inl 1,.inl 5,.inr 6,.inr 26]),(1,[.inr 6,.inr 11,.inr 20]),(-1,[.inl 1,.inl 1,.inl 5,.inr 1,.inr 26]),(1,[.inl 1,.inl 5,.inr 10,.inr 26]),(2,[.inl 1,.inl 5,.inr 16,.inr 20]),(1,[.inl 1,.inr 1,.inr 11,.inr 20]),(1,[.inl 1,.inl 1,.inl 5,.inr 4,.inr 26]),(-1,[.inl 1,.inr 6,.inr 6,.inr 20]),(-1,[.inl 1,.inr 4,.inr 11,.inr 20]),(-2,[.inl 1,.inl 1,.inr 1,.inr 6,.inr 20]),(2,[.inl 1,.inl 1,.inr 4,.inr 6,.inr 20]),(-2,[.inl 1,.inl 5,.inl 5,.inr 1,.inr 26]),(2,[.inl 1,.inl 5,.inl 5,.inr 4,.inr 26]),(1,[.inl 1,.inl 5,.inl 5,.inr 11,.inr 20]),(-1,[.inl 1,.inl 5,.inl 5,.inr 14,.inr 20]),(1,[.inl 5,.inl 5,.inl 5,.inr 11,.inr 20]),(-1,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 6,.inr 20]),(-1,[.inl 1,.inl 1,.inl 5,.inl 5,.inl 5,.inr 1,.inr 20]),(1,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 10,.inr 20]),(1,[.inl 1,.inl 1,.inl 5,.inl 5,.inl 5,.inr 4,.inr 20]),(-2,[.inl 1,.inl 5,.inl 5,.inl 5,.inl 5,.inr 1,.inr 20]),(2,[.inl 1,.inl 5,.inl 5,.inl 5,.inl 5,.inr 4,.inr 20])],[(-1,[.inr 11,.inr 29]),(-1,[.inr 14,.inr 29]),(1,[.inr 1,.inr 4,.inr 29]),(-1,[.inl 1,.inl 5,.inr 1,.inr 29]),(-1,[.inr 4,.inr 4,.inr 29]),(1,[.inl 1,.inl 5,.inr 4,.inr 29]),(-1,[.inr 4,.inr 14,.inr 26]),(1,[.inl 1,.inl 5,.inr 11,.inr 26]),(-1,[.inr 4,.inr 20,.inr 20]),(1,[.inr 4,.inr 20,.inr 21]),(-2,[.inr 11,.inr 11,.inr 20]),(2,[.inl 1,.inl 5,.inr 14,.inr 26]),(1,[.inl 1,.inl 5,.inr 20,.inr 20]),(-1,[.inr 11,.inr 14,.inr 20]),(-1,[.inl 5,.inl 5,.inr 1,.inr 29]),(2,[.inl 1,.inr 6,.inr 11,.inr 20]),(1,[.inl 5,.inl 5,.inr 4,.inr 29]),(1,[.inl 1,.inr 4,.inr 16,.inr 20]),(2,[.inl 1,.inr 6,.inr 14,.inr 20]),(1,[.inl 5,.inl 5,.inr 14,.inr 26]),(1,[.inl 5,.inl 5,.inr 20,.inr 20]),(-1,[.inl 5,.inl 5,.inr 20,.inr 21]),(-1,[.inl 5,.inr 4,.inr 6,.inr 26]),(1,[.inl 1,.inl 5,.inl 5,.inr 6,.inr 26]),(-1,[.inl 1,.inl 5,.inr 1,.inr 4,.inr 26]),(1,[.inl 5,.inr 4,.inr 10,.inr 26]),(1,[.inl 5,.inr 4,.inr 16,.inr 20]),(1,[.inr 1,.inr 4,.inr 11,.inr 20]),(1,[.inl 1,.inl 1,.inl 5,.inl 5,.inr 1,.inr 26]),(-1,[.inl 1,.inl 5,.inl 5,.inr 10,.inr 26]),(-2,[.inl 1,.inl 5,.inl 5,.inr 16,.inr 20]),(-2,[.inl 1,.inl 5,.inr 1,.inr 11,.inr 20]),(1,[.inl 1,.inl 5,.inr 4,.inr 4,.inr 26]),(-1,[.inr 4,.inr 6,.inr 6,.inr 20]),(-1,[.inr 4,.inr 4,.inr 11,.inr 20]),(-1,[.inl 1,.inl 1,.inl 5,.inl 5,.inr 4,.inr 26]),(1,[.inl 1,.inl 5,.inr 6,.inr 6,.inr 20]),(-2,[.inl 1,.inr 1,.inr 4,.inr 6,.inr 20]),(2,[.inl 1,.inl 5,.inr 4,.inr 11,.inr 20]),(2,[.inl 1,.inl 1,.inl 5,.inr 1,.inr 6,.inr 20]),(-1,[.inl 1,.inl 5,.inr 6,.inr 10,.inr 20]),(2,[.inl 1,.inr 4,.inr 4,.inr 6,.inr 20]),(1,[.inl 5,.inl 5,.inl 5,.inr 6,.inr 26]),(-2,[.inl 5,.inl 5,.inr 1,.inr 4,.inr 26]),(-2,[.inl 1,.inl 1,.inl 5,.inr 4,.inr 6,.inr 20]),(3,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 1,.inr 26]),(-1,[.inl 5,.inl 5,.inl 5,.inr 10,.inr 26]),(-1,[.inl 5,.inl 5,.inl 5,.inr 16,.inr 20]),(-1,[.inl 5,.inl 5,.inr 1,.inr 11,.inr 20]),(2,[.inl 5,.inl 5,.inr 4,.inr 4,.inr 26]),(-3,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 4,.inr 26]),(1,[.inl 5,.inl 5,.inr 6,.inr 6,.inr 20]),(-1,[.inl 5,.inr 1,.inr 4,.inr 6,.inr 20]),(2,[.inl 5,.inl 5,.inr 4,.inr 11,.inr 20]),(-1,[.inl 5,.inl 5,.inr 4,.inr 14,.inr 20]),(3,[.inl 1,.inl 5,.inl 5,.inr 1,.inr 6,.inr 20]),(1,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 11,.inr 20]),(2,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 14,.inr 20]),(1,[.inl 5,.inr 4,.inr 4,.inr 6,.inr 20]),(-3,[.inl 1,.inl 5,.inl 5,.inr 4,.inr 6,.inr 20]),(2,[.inl 5,.inl 5,.inl 5,.inl 5,.inr 1,.inr 26]),(-2,[.inl 5,.inl 5,.inl 5,.inl 5,.inr 4,.inr 26]),(1,[.inl 5,.inl 5,.inl 5,.inr 1,.inr 6,.inr 20]),(-1,[.inl 5,.inl 5,.inl 5,.inl 5,.inr 11,.inr 20]),(1,[.inl 5,.inl 5,.inl 5,.inl 5,.inr 14,.inr 20]),(-2,[.inl 5,.inl 5,.inl 5,.inr 4,.inr 6,.inr 20]),(1,[.inl 1,.inl 5,.inl 5,.inl 5,.inl 5,.inr 6,.inr 20]),(-1,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 1,.inr 4,.inr 20]),(1,[.inl 5,.inl 5,.inl 5,.inr 4,.inr 10,.inr 20]),(1,[.inl 1,.inl 1,.inl 5,.inl 5,.inl 5,.inl 5,.inr 1,.inr 20]),(-1,[.inl 1,.inl 5,.inl 5,.inl 5,.inl 5,.inr 10,.inr 20]),(1,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 4,.inr 4,.inr 20]),(-1,[.inl 1,.inl 1,.inl 5,.inl 5,.inl 5,.inl 5,.inr 4,.inr 20]),(1,[.inl 5,.inl 5,.inl 5,.inl 5,.inl 5,.inr 6,.inr 20]),(-2,[.inl 5,.inl 5,.inl 5,.inl 5,.inr 1,.inr 4,.inr 20]),(3,[.inl 1,.inl 5,.inl 5,.inl 5,.inl 5,.inl 5,.inr 1,.inr 20]),(-1,[.inl 5,.inl 5,.inl 5,.inl 5,.inl 5,.inr 10,.inr 20]),(2,[.inl 5,.inl 5,.inl 5,.inl 5,.inr 4,.inr 4,.inr 20]),(-3,[.inl 1,.inl 5,.inl 5,.inl 5,.inl 5,.inl 5,.inr 4,.inr 20]),(2,[.inl 5,.inl 5,.inl 5,.inl 5,.inl 5,.inl 5,.inr 1,.inr 20]),(-2,[.inl 5,.inl 5,.inl 5,.inl 5,.inl 5,.inl 5,.inr 4,.inr 20])],[(-1,[.inr 16,.inr 29]),(1,[.inl 1,.inr 14,.inr 29]),(-1,[.inl 1,.inr 20,.inr 26]),(-1,[.inr 1,.inr 6,.inr 29]),(-1,[.inl 5,.inr 11,.inr 29]),(1,[.inr 1,.inr 10,.inr 29]),(-1,[.inl 5,.inr 21,.inr 26]),(1,[.inr 4,.inr 6,.inr 29]),(-1,[.inr 4,.inr 10,.inr 29]),(-1,[.inr 6,.inr 20,.inr 21]),(-2,[.inr 11,.inr 16,.inr 20]),(-1,[.inr 10,.inr 14,.inr 26]),(-1,[.inr 10,.inr 20,.inr 20]),(1,[.inr 10,.inr 20,.inr 21]),(1,[.inl 1,.inr 6,.inr 16,.inr 20]),(1,[.inl 5,.inr 1,.inr 4,.inr 29]),(-1,[.inl 1,.inl 1,.inl 5,.inr 14,.inr 26]),(2,[.inl 1,.inr 11,.inr 14,.inr 20]),(1,[.inl 1,.inr 10,.inr 16,.inr 20]),(-1,[.inl 5,.inr 4,.inr 4,.inr 29]),(1,[.inl 5,.inr 1,.inr 11,.inr 26]),(1,[.inl 5,.inr 1,.inr 14,.inr 26]),(-2,[.inl 1,.inl 1,.inr 6,.inr 14,.inr 20]),(-1,[.inl 5,.inr 4,.inr 11,.inr 26]),(-1,[.inl 5,.inr 4,.inr 14,.inr 26]),(1,[.inl 1,.inl 5,.inr 1,.inr 6,.inr 26]),(1,[.inl 1,.inl 5,.inl 5,.inr 11,.inr 26]),(-1,[.inl 5,.inr 4,.inr 20,.inr 20]),(1,[.inl 5,.inr 4,.inr 20,.inr 21]),(-1,[.inr 1,.inr 6,.inr 11,.inr 20]),(-2,[.inl 5,.inr 11,.inr 11,.inr 20]),(-1,[.inl 1,.inl 5,.inl 5,.inr 14,.inr 26]),(1,[.inl 1,.inl 5,.inl 5,.inr 20,.inr 21]),(1,[.inr 1,.inr 6,.inr 14,.inr 20]),(-1,[.inl 1,.inl 5,.inr 1,.inr 10,.inr 26]),(1,[.inl 5,.inr 10,.inr 10,.inr 26]),(1,[.inl 5,.inr 10,.inr 16,.inr 20]),(-1,[.inl 1,.inl 5,.inr 4,.inr 6,.inr 26]),(1,[.inr 1,.inr 10,.inr 11,.inr 20]),(1,[.inr 4,.inr 6,.inr 11,.inr 20]),(1,[.inl 1,.inl 5,.inr 4,.inr 10,.inr 26]),(2,[.inl 1,.inr 1,.inr 6,.inr 6,.inr 20]),(2,[.inl 1,.inl 5,.inr 6,.inr 11,.inr 20]),(1,[.inl 1,.inl 5,.inr 4,.inr 16,.inr 20]),(-1,[.inr 4,.inr 10,.inr 11,.inr 20]),(1,[.inl 1,.inl 1,.inl 5,.inl 5,.inr 16,.inr 20]),(-2,[.inl 1,.inr 1,.inr 6,.inr 10,.inr 20]),(-2,[.inl 1,.inr 4,.inr 6,.inr 6,.inr 20]),(2,[.inl 1,.inr 4,.inr 6,.inr 10,.inr 20]),(-1,[.inl 5,.inl 5,.inl 5,.inr 20,.inr 21]),(-2,[.inl 5,.inl 5,.inr 1,.inr 10,.inr 26]),(-1,[.inl 5,.inl 5,.inr 4,.inr 6,.inr 26]),(-1,[.inl 1,.inl 5,.inl 5,.inr 1,.inr 4,.inr 26]),(3,[.inl 5,.inl 5,.inr 4,.inr 10,.inr 26]),(1,[.inl 5,.inl 5,.inr 4,.inr 16,.inr 20]),(1,[.inl 5,.inr 1,.inr 4,.inr 11,.inr 20]),(1,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 16,.inr 20]),(-1,[.inl 1,.inl 5,.inl 5,.inr 1,.inr 11,.inr 20]),(-1,[.inl 5,.inr 1,.inr 6,.inr 10,.inr 20]),(1,[.inl 5,.inl 5,.inr 10,.inr 11,.inr 20]),(1,[.inl 1,.inl 5,.inl 5,.inr 4,.inr 4,.inr 26]),(-1,[.inl 5,.inr 4,.inr 6,.inr 6,.inr 20]),(-1,[.inl 5,.inl 5,.inr 10,.inr 14,.inr 20]),(-1,[.inl 5,.inr 4,.inr 4,.inr 11,.inr 20]),(-2,[.inl 1,.inl 5,.inr 1,.inr 4,.inr 6,.inr 20]),(1,[.inl 1,.inl 5,.inl 5,.inr 4,.inr 11,.inr 20]),(1,[.inl 5,.inr 4,.inr 6,.inr 10,.inr 20]),(-1,[.inl 1,.inl 5,.inl 5,.inr 6,.inr 10,.inr 20]),(-1,[.inl 1,.inl 1,.inl 5,.inl 5,.inl 5,.inr 14,.inr 20]),(2,[.inl 1,.inl 5,.inr 4,.inr 4,.inr 6,.inr 20]),(-2,[.inl 5,.inl 5,.inl 5,.inr 1,.inr 4,.inr 26]),(1,[.inl 5,.inl 5,.inl 5,.inr 1,.inr 11,.inr 20]),(2,[.inl 5,.inl 5,.inl 5,.inr 4,.inr 4,.inr 26]),(1,[.inl 5,.inl 5,.inl 5,.inr 1,.inr 14,.inr 20]),(-1,[.inl 5,.inl 5,.inr 1,.inr 4,.inr 6,.inr 20]),(-1,[.inl 5,.inl 5,.inl 5,.inr 4,.inr 14,.inr 20]),(2,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 1,.inr 6,.inr 20]),(2,[.inl 1,.inl 5,.inl 5,.inl 5,.inl 5,.inr 11,.inr 20]),(-1,[.inl 1,.inl 5,.inl 5,.inl 5,.inl 5,.inr 14,.inr 20]),(1,[.inl 5,.inl 5,.inr 4,.inr 4,.inr 6,.inr 20]),(-1,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 1,.inr 10,.inr 20]),(1,[.inl 5,.inl 5,.inl 5,.inr 10,.inr 10,.inr 20]),(-2,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 4,.inr 6,.inr 20]),(1,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 4,.inr 10,.inr 20]),(-2,[.inl 5,.inl 5,.inl 5,.inl 5,.inr 1,.inr 10,.inr 20]),(-1,[.inl 5,.inl 5,.inl 5,.inl 5,.inr 4,.inr 6,.inr 20]),(-1,[.inl 1,.inl 5,.inl 5,.inl 5,.inl 5,.inr 1,.inr 4,.inr 20]),(3,[.inl 5,.inl 5,.inl 5,.inl 5,.inr 4,.inr 10,.inr 20]),(1,[.inl 1,.inl 5,.inl 5,.inl 5,.inl 5,.inr 4,.inr 4,.inr 20]),(-2,[.inl 5,.inl 5,.inl 5,.inl 5,.inl 5,.inr 1,.inr 4,.inr 20]),(2,[.inl 5,.inl 5,.inl 5,.inl 5,.inl 5,.inr 4,.inr 4,.inr 20])]],
  ![[],[(1,[])],[],[],[],[],[(-1,[])],[(-1,[.inl 1])],[(1,[.inl 1])],[(-1,[.inl 1,.inl 1]),(1,[.inr 1])],[(-1,[.inr 1]),(1,[.inr 4]),(-1,[.inl 1,.inl 5]),(-1,[.inl 5,.inl 5])],[(1,[.inr 6])],[(-1,[.inr 6]),(1,[.inl 1,.inr 1]),(-1,[.inl 1,.inr 4]),(1,[.inl 1,.inl 1,.inl 5]),(-1,[.inl 5,.inr 1]),(1,[.inl 1,.inl 5,.inl 5])],[(1,[.inr 6]),(-1,[.inr 10]),(1,[.inl 5,.inr 1]),(-1,[.inl 5,.inr 4])],[(-1,[.inr 11]),(1,[.inl 1,.inr 6]),(1,[.inl 5,.inr 6])],[(1,[.inr 11]),(-1,[.inr 1,.inr 1]),(1,[.inr 1,.inr 4])],[(-1,[.inl 1,.inr 6]),(1,[.inl 1,.inr 10]),(-1,[.inl 1,.inl 5,.inr 1]),(1,[.inl 1,.inl 5,.inr 4])],[(1,[.inr 16])],[(1,[.inl 1,.inr 14]),(-1,[.inl 5,.inr 11]),(1,[.inl 5,.inr 1,.inr 1]),(-1,[.inl 5,.inr 1,.inr 4])],[(-1,[.inr 20]),(1,[.inr 21]),(-1,[.inl 5,.inr 16]),(-1,[.inr 6,.inr 6]),(-1,[.inl 1,.inr 1,.inr 6]),(1,[.inl 1,.inr 4,.inr 6]),(-1,[.inl 5,.inr 1,.inr 6]),(1,[.inl 5,.inl 5,.inr 11]),(1,[.inl 5,.inr 4,.inr 6])],[(1,[.inr 20]),(1,[.inl 5,.inr 16]),(1,[.inr 6,.inr 6]),(-1,[.inr 6,.inr 10]),(1,[.inl 5,.inr 1,.inr 6]),(-1,[.inl 5,.inr 4,.inr 6])],[(1,[.inr 20]),(1,[.inl 5,.inr 16]),(1,[.inr 6,.inr 6]),(-1,[.inr 6,.inr 10]),(1,[.inl 1,.inl 5,.inr 14]),(1,[.inl 5,.inr 1,.inr 6]),(-1,[.inl 5,.inl 5,.inr 11]),(-1,[.inl 5,.inr 4,.inr 6]),(1,[.inl 5,.inl 5,.inr 1,.inr 1]),(-1,[.inl 5,.inl 5,.inr 1,.inr 4])],[(-1,[.inl 1,.inr 20]),(-1,[.inr 1,.inr 16]),(-1,[.inl 1,.inl 5,.inr 16]),(-1,[.inl 1,.inr 6,.inr 6]),(1,[.inl 1,.inr 6,.inr 10]),(-1,[.inl 1,.inl 5,.inr 1,.inr 6]),(1,[.inl 1,.inl 5,.inr 4,.inr 6])],[(-1,[.inl 5,.inr 20]),(-1,[.inr 1,.inr 16]),(1,[.inr 6,.inr 11]),(-1,[.inl 1,.inl 5,.inr 16]),(-1,[.inr 10,.inr 11]),(-1,[.inl 1,.inr 6,.inr 6]),(1,[.inl 1,.inr 6,.inr 10]),(-1,[.inl 5,.inl 5,.inr 16]),(1,[.inl 5,.inr 1,.inr 11]),(-1,[.inl 5,.inr 6,.inr 6]),(-1,[.inl 5,.inr 4,.inr 11]),(-1,[.inl 1,.inl 5,.inr 1,.inr 6]),(1,[.inl 5,.inr 6,.inr 10]),(1,[.inl 1,.inl 5,.inr 4,.inr 6]),(-1,[.inl 5,.inl 5,.inr 1,.inr 6]),(1,[.inl 5,.inl 5,.inr 4,.inr 6])],[(-1,[.inr 1,.inr 16]),(1,[.inr 6,.inr 11]),(-1,[.inl 1,.inl 5,.inr 16]),(-1,[.inr 10,.inr 11]),(-1,[.inl 1,.inr 6,.inr 6]),(1,[.inl 1,.inr 6,.inr 10]),(1,[.inl 5,.inr 1,.inr 11]),(-1,[.inl 5,.inr 4,.inr 11]),(-1,[.inl 1,.inl 5,.inr 1,.inr 6]),(1,[.inl 1,.inl 5,.inl 5,.inr 14]),(1,[.inl 1,.inl 5,.inr 4,.inr 6]),(-1,[.inl 5,.inl 5,.inl 5,.inr 11]),(1,[.inl 5,.inl 5,.inl 5,.inr 1,.inr 1]),(-1,[.inl 5,.inl 5,.inl 5,.inr 1,.inr 4])],[(1,[.inl 1,.inl 5,.inr 20]),(1,[.inl 1,.inr 1,.inr 16]),(-1,[.inl 1,.inr 6,.inr 11]),(1,[.inl 1,.inr 6,.inr 14]),(1,[.inl 1,.inl 1,.inl 5,.inr 16]),(1,[.inl 1,.inr 10,.inr 11]),(1,[.inl 1,.inl 1,.inr 6,.inr 6]),(-1,[.inl 5,.inr 1,.inr 16]),(-1,[.inl 1,.inl 1,.inr 6,.inr 10]),(-1,[.inr 1,.inr 6,.inr 6]),(-1,[.inl 5,.inr 6,.inr 11]),(1,[.inl 1,.inl 5,.inl 5,.inr 16]),(-1,[.inl 1,.inl 5,.inr 1,.inr 11]),(1,[.inr 1,.inr 6,.inr 10]),(1,[.inl 1,.inl 5,.inr 6,.inr 6]),(1,[.inl 1,.inl 5,.inr 4,.inr 11]),(1,[.inl 1,.inl 1,.inl 5,.inr 1,.inr 6]),(-1,[.inl 1,.inl 5,.inr 6,.inr 10]),(-1,[.inl 1,.inl 1,.inl 5,.inr 4,.inr 6]),(1,[.inl 1,.inl 5,.inl 5,.inr 1,.inr 6]),(-1,[.inl 1,.inl 5,.inl 5,.inr 4,.inr 6])],[(1,[.inr 26]),(1,[.inr 1,.inr 20]),(-1,[.inr 4,.inr 20]),(1,[.inr 6,.inr 16]),(2,[.inl 1,.inl 5,.inr 20]),(1,[.inl 1,.inr 1,.inr 16]),(-1,[.inr 10,.inr 16]),(-1,[.inl 1,.inr 6,.inr 11]),(1,[.inl 1,.inr 6,.inr 14]),(1,[.inl 1,.inl 1,.inl 5,.inr 16]),(1,[.inl 1,.inr 10,.inr 11]),(1,[.inl 1,.inl 1,.inr 6,.inr 6]),(2,[.inl 5,.inl 5,.inr 20]),(1,[.inl 5,.inr 1,.inr 16]),(-1,[.inl 1,.inl 1,.inr 6,.inr 10]),(-1,[.inl 5,.inr 6,.inr 11]),(-1,[.inl 5,.inr 4,.inr 16]),(2,[.inl 1,.inl 5,.inl 5,.inr 16]),(-1,[.inl 1,.inl 5,.inr 1,.inr 11]),(-1,[.inr 4,.inr 6,.inr 6]),(2,[.inl 1,.inl 5,.inr 6,.inr 6]),(1,[.inl 1,.inl 5,.inr 4,.inr 11]),(1,[.inr 4,.inr 6,.inr 10]),(1,[.inl 1,.inl 1,.inl 5,.inr 1,.inr 6]),(-2,[.inl 1,.inl 5,.inr 6,.inr 10]),(-1,[.inl 1,.inl 1,.inl 5,.inr 4,.inr 6]),(1,[.inl 5,.inl 5,.inl 5,.inr 16]),(1,[.inl 5,.inr 1,.inr 1,.inr 6]),(1,[.inl 5,.inl 5,.inr 6,.inr 6]),(-2,[.inl 5,.inr 1,.inr 4,.inr 6]),(2,[.inl 1,.inl 5,.inl 5,.inr 1,.inr 6]),(-1,[.inl 5,.inl 5,.inr 6,.inr 10]),(1,[.inl 5,.inr 4,.inr 4,.inr 6]),(-2,[.inl 1,.inl 5,.inl 5,.inr 4,.inr 6]),(1,[.inl 5,.inl 5,.inl 5,.inr 1,.inr 6]),(-1,[.inl 5,.inl 5,.inl 5,.inr 4,.inr 6])],[(1,[.inl 1,.inr 26]),(1,[.inl 5,.inr 26]),(-2,[.inr 6,.inr 20]),(1,[.inr 6,.inr 21]),(-1,[.inr 14,.inr 16]),(1,[.inr 10,.inr 20]),(-1,[.inr 10,.inr 21]),(1,[.inl 1,.inr 6,.inr 16]),(-1,[.inl 1,.inr 10,.inr 16]),(-1,[.inl 5,.inr 1,.inr 20]),(1,[.inl 5,.inr 1,.inr 21]),(-1,[.inr 1,.inr 1,.inr 16]),(1,[.inl 5,.inr 4,.inr 20]),(-1,[.inl 5,.inr 4,.inr 21]),(1,[.inr 1,.inr 4,.inr 16]),(1,[.inl 1,.inl 5,.inl 5,.inr 20]),(-1,[.inr 6,.inr 6,.inr 6]),(-1,[.inl 1,.inr 1,.inr 6,.inr 6]),(1,[.inr 6,.inr 6,.inr 10]),(1,[.inl 1,.inr 1,.inr 6,.inr 10]),(1,[.inl 1,.inr 4,.inr 6,.inr 6]),(-1,[.inl 1,.inr 4,.inr 6,.inr 10]),(1,[.inl 5,.inl 5,.inl 5,.inr 20]),(-1,[.inl 5,.inl 5,.inr 1,.inr 16]),(-2,[.inl 5,.inr 1,.inr 6,.inr 6]),(1,[.inl 5,.inl 5,.inr 6,.inr 11]),(1,[.inl 5,.inl 5,.inr 4,.inr 16]),(-1,[.inl 1,.inl 5,.inr 1,.inr 1,.inr 6]),(1,[.inl 5,.inr 1,.inr 6,.inr 10]),(-1,[.inl 5,.inl 5,.inr 10,.inr 11]),(2,[.inl 5,.inr 4,.inr 6,.inr 6]),(2,[.inl 1,.inl 5,.inr 1,.inr 4,.inr 6]),(-1,[.inl 5,.inr 4,.inr 6,.inr 10]),(-1,[.inl 1,.inl 5,.inr 4,.inr 4,.inr 6]),(-1,[.inl 5,.inl 5,.inr 1,.inr 1,.inr 6]),(1,[.inl 5,.inl 5,.inl 5,.inr 1,.inr 11]),(2,[.inl 5,.inl 5,.inr 1,.inr 4,.inr 6]),(-1,[.inl 5,.inl 5,.inl 5,.inr 4,.inr 11]),(-1,[.inl 5,.inl 5,.inr 4,.inr 4,.inr 6])],[(1,[.inl 5,.inr 26]),(1,[.inr 6,.inr 21]),(-1,[.inl 1,.inr 1,.inr 20]),(-1,[.inr 14,.inr 16]),(1,[.inr 10,.inr 20]),(-1,[.inr 10,.inr 21]),(1,[.inl 1,.inr 4,.inr 20]),(-2,[.inl 1,.inl 1,.inl 5,.inr 20]),(-1,[.inl 1,.inl 1,.inr 1,.inr 16]),(1,[.inl 1,.inl 1,.inr 6,.inr 11]),(1,[.inl 5,.inr 1,.inr 20]),(1,[.inl 5,.inr 1,.inr 21]),(-1,[.inl 1,.inl 1,.inr 6,.inr 14]),(-1,[.inl 1,.inl 1,.inl 1,.inl 5,.inr 16]),(-1,[.inl 1,.inl 1,.inr 10,.inr 11]),(1,[.inl 5,.inr 4,.inr 20]),(-1,[.inl 5,.inr 4,.inr 21]),(1,[.inl 5,.inr 6,.inr 16]),(-1,[.inl 1,.inl 1,.inl 1,.inr 6,.inr 6]),(-1,[.inr 1,.inr 6,.inr 11]),(1,[.inr 1,.inr 4,.inr 16]),(-1,[.inl 1,.inl 5,.inl 5,.inr 20]),(1,[.inl 1,.inl 1,.inl 1,.inr 6,.inr 10]),(1,[.inr 1,.inr 10,.inr 11]),(1,[.inl 1,.inl 5,.inr 6,.inr 11]),(1,[.inl 1,.inl 5,.inr 4,.inr 16]),(1,[.inl 1,.inl 5,.inr 6,.inr 14]),(-2,[.inl 1,.inl 1,.inl 5,.inl 5,.inr 16]),(1,[.inl 1,.inl 1,.inl 5,.inr 1,.inr 11]),(2,[.inl 1,.inr 4,.inr 6,.inr 6]),(-2,[.inl 1,.inl 1,.inl 5,.inr 6,.inr 6]),(-1,[.inl 1,.inl 1,.inl 5,.inr 4,.inr 11]),(-2,[.inl 1,.inr 4,.inr 6,.inr 10]),(1,[.inl 5,.inl 5,.inl 5,.inr 20]),(-1,[.inl 1,.inl 1,.inl 1,.inl 5,.inr 1,.inr 6]),(2,[.inl 1,.inl 1,.inl 5,.inr 6,.inr 10]),(-1,[.inl 5,.inr 1,.inr 1,.inr 11]),(1,[.inl 5,.inl 5,.inr 4,.inr 16]),(1,[.inl 1,.inl 1,.inl 1,.inl 5,.inr 4,.inr 6]),(1,[.inl 5,.inr 1,.inr 4,.inr 11]),(-1,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 16]),(-1,[.inl 1,.inl 5,.inr 1,.inr 1,.inr 6]),(-1,[.inl 5,.inl 5,.inr 10,.inr 11]),(1,[.inl 5,.inr 4,.inr 6,.inr 6]),(-1,[.inl 1,.inl 5,.inl 5,.inr 6,.inr 6]),(3,[.inl 1,.inl 5,.inr 1,.inr 4,.inr 6]),(-1,[.inl 5,.inr 4,.inr 6,.inr 10]),(-2,[.inl 1,.inl 1,.inl 5,.inl 5,.inr 1,.inr 6]),(1,[.inl 1,.inl 5,.inl 5,.inr 6,.inr 10]),(-2,[.inl 1,.inl 5,.inr 4,.inr 4,.inr 6]),(2,[.inl 1,.inl 1,.inl 5,.inl 5,.inr 4,.inr 6]),(1,[.inl 5,.inl 5,.inr 1,.inr 1,.inr 6]),(1,[.inl 5,.inl 5,.inl 5,.inr 1,.inr 11]),(-1,[.inl 5,.inl 5,.inl 5,.inr 4,.inr 11]),(-1,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 1,.inr 6]),(-1,[.inl 5,.inl 5,.inr 4,.inr 4,.inr 6]),(1,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 4,.inr 6])],[(-1,[.inr 29]),(-1,[.inl 1,.inl 1,.inr 26]),(-1,[.inl 1,.inl 5,.inr 26]),(-2,[.inr 11,.inr 20]),(2,[.inl 1,.inr 6,.inr 20]),(-1,[.inl 1,.inr 6,.inr 21]),(2,[.inl 1,.inr 14,.inr 16]),(-1,[.inl 1,.inr 10,.inr 20]),(1,[.inl 1,.inr 10,.inr 21]),(-1,[.inl 1,.inl 1,.inr 6,.inr 16]),(1,[.inr 1,.inr 1,.inr 20]),(1,[.inl 1,.inl 1,.inr 10,.inr 16]),(-1,[.inr 1,.inr 4,.inr 20]),(-2,[.inl 5,.inr 11,.inr 16]),(1,[.inl 1,.inl 5,.inr 1,.inr 20]),(-1,[.inl 1,.inl 5,.inr 1,.inr 21]),(1,[.inl 1,.inr 1,.inr 1,.inr 16]),(-1,[.inr 6,.inr 6,.inr 11]),(-1,[.inl 1,.inl 5,.inr 4,.inr 20]),(1,[.inl 1,.inl 5,.inr 4,.inr 21]),(-1,[.inl 1,.inr 1,.inr 4,.inr 16]),(1,[.inr 6,.inr 10,.inr 11]),(-1,[.inl 1,.inl 1,.inl 5,.inl 5,.inr 20]),(1,[.inl 1,.inr 1,.inr 6,.inr 14]),(1,[.inl 1,.inr 6,.inr 6,.inr 6]),(-1,[.inl 1,.inr 4,.inr 6,.inr 14]),(1,[.inl 1,.inl 1,.inr 1,.inr 6,.inr 6]),(-1,[.inl 1,.inr 6,.inr 6,.inr 10]),(1,[.inl 5,.inr 1,.inr 1,.inr 16]),(-1,[.inl 1,.inl 1,.inr 1,.inr 6,.inr 10]),(-1,[.inl 1,.inl 1,.inr 4,.inr 6,.inr 6]),(-2,[.inl 5,.inr 1,.inr 6,.inr 11]),(-1,[.inl 5,.inr 1,.inr 4,.inr 16]),(1,[.inl 1,.inl 1,.inr 4,.inr 6,.inr 10]),(-1,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 20]),(1,[.inl 1,.inl 5,.inl 5,.inr 1,.inr 16]),(2,[.inl 5,.inr 4,.inr 6,.inr 11]),(2,[.inl 1,.inl 5,.inr 1,.inr 6,.inr 6]),(-1,[.inl 1,.inl 5,.inl 5,.inr 6,.inr 11]),(-1,[.inl 1,.inl 5,.inl 5,.inr 4,.inr 16]),(1,[.inl 1,.inl 1,.inl 5,.inr 1,.inr 1,.inr 6]),(-1,[.inl 1,.inl 5,.inr 1,.inr 6,.inr 10]),(1,[.inl 1,.inl 5,.inl 5,.inr 10,.inr 11]),(-2,[.inl 1,.inl 5,.inr 4,.inr 6,.inr 6]),(-2,[.inl 1,.inl 1,.inl 5,.inr 1,.inr 4,.inr 6]),(1,[.inl 1,.inl 5,.inr 4,.inr 6,.inr 10]),(1,[.inl 5,.inr 1,.inr 1,.inr 1,.inr 6]),(1,[.inl 1,.inl 1,.inl 5,.inr 4,.inr 4,.inr 6]),(-2,[.inl 5,.inr 1,.inr 1,.inr 4,.inr 6]),(1,[.inl 1,.inl 5,.inl 5,.inr 1,.inr 1,.inr 6]),(-1,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 1,.inr 11]),(1,[.inl 5,.inr 1,.inr 4,.inr 4,.inr 6]),(-2,[.inl 1,.inl 5,.inl 5,.inr 1,.inr 4,.inr 6]),(1,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 4,.inr 11]),(1,[.inl 1,.inl 5,.inl 5,.inr 4,.inr 4,.inr 6])],[(-1,[.inl 1,.inr 29]),(-1,[.inl 1,.inr 4,.inr 26]),(1,[.inl 1,.inl 1,.inl 5,.inr 26]),(-1,[.inl 1,.inr 14,.inr 20]),(1,[.inl 1,.inr 14,.inr 21]),(1,[.inl 1,.inl 1,.inr 14,.inr 16]),(-1,[.inl 5,.inr 4,.inr 26]),(2,[.inl 1,.inl 5,.inl 5,.inr 26]),(-1,[.inl 5,.inr 11,.inr 21]),(-1,[.inr 1,.inr 11,.inr 16]),(-1,[.inr 1,.inr 14,.inr 16]),(2,[.inr 4,.inr 6,.inr 20]),(-1,[.inr 4,.inr 6,.inr 21]),(1,[.inr 6,.inr 11,.inr 11]),(-2,[.inl 1,.inl 5,.inr 6,.inr 20]),(1,[.inl 1,.inl 5,.inr 6,.inr 21]),(1,[.inr 4,.inr 14,.inr 16]),(-1,[.inr 4,.inr 10,.inr 20]),(1,[.inr 4,.inr 10,.inr 21]),(-2,[.inl 1,.inl 5,.inr 11,.inr 16]),(-1,[.inr 10,.inr 11,.inr 11]),(-2,[.inl 1,.inl 5,.inr 14,.inr 16]),(1,[.inl 1,.inl 5,.inr 10,.inr 20]),(-1,[.inl 1,.inl 5,.inr 10,.inr 21]),(-1,[.inl 1,.inr 1,.inr 11,.inr 14]),(1,[.inl 5,.inl 5,.inl 5,.inr 26]),(-1,[.inl 1,.inr 6,.inr 6,.inr 11]),(-1,[.inl 1,.inr 4,.inr 6,.inr 16]),(-1,[.inl 1,.inr 6,.inr 6,.inr 14]),(1,[.inl 1,.inl 1,.inl 5,.inr 6,.inr 16]),(1,[.inl 1,.inr 4,.inr 11,.inr 14]),(1,[.inl 1,.inr 6,.inr 10,.inr 11]),(1,[.inl 1,.inr 4,.inr 10,.inr 16]),(1,[.inl 5,.inr 1,.inr 1,.inr 21]),(-1,[.inl 1,.inl 1,.inl 5,.inr 10,.inr 16]),(-2,[.inl 5,.inl 5,.inr 6,.inr 20]),(1,[.inl 5,.inl 5,.inr 6,.inr 21]),(1,[.inl 5,.inr 1,.inr 4,.inr 20]),(-2,[.inl 5,.inr 1,.inr 4,.inr 21]),(2,[.inl 5,.inr 1,.inr 11,.inr 11]),(1,[.inr 1,.inr 1,.inr 4,.inr 16]),(-1,[.inl 1,.inl 5,.inl 5,.inr 1,.inr 20]),(-1,[.inl 5,.inl 5,.inr 14,.inr 16]),(1,[.inl 5,.inl 5,.inr 10,.inr 20]),(1,[.inl 1,.inl 5,.inl 5,.inr 1,.inr 21]),(-1,[.inl 5,.inl 5,.inr 10,.inr 21]),(-1,[.inl 5,.inr 4,.inr 4,.inr 20]),(1,[.inl 5,.inr 4,.inr 4,.inr 21]),(-2,[.inl 5,.inr 4,.inr 11,.inr 11]),(-1,[.inr 1,.inr 4,.inr 4,.inr 16]),(-1,[.inl 1,.inl 5,.inl 5,.inr 4,.inr 21]),(1,[.inl 1,.inl 5,.inl 5,.inr 6,.inr 16]),(-1,[.inl 1,.inl 5,.inr 1,.inr 6,.inr 11]),(1,[.inl 5,.inr 6,.inr 10,.inr 11]),(1,[.inl 1,.inl 1,.inl 5,.inl 5,.inl 5,.inr 20]),(1,[.inr 4,.inr 6,.inr 6,.inr 6]),(-1,[.inl 1,.inl 5,.inr 1,.inr 6,.inr 14]),(1,[.inl 1,.inl 5,.inl 5,.inr 11,.inr 14]),(-1,[.inl 1,.inl 5,.inl 5,.inr 10,.inr 16]),(-1,[.inl 1,.inl 5,.inr 6,.inr 6,.inr 6]),(1,[.inl 1,.inr 1,.inr 4,.inr 6,.inr 6]),(1,[.inl 1,.inl 5,.inr 4,.inr 6,.inr 11]),(-1,[.inr 4,.inr 6,.inr 6,.inr 10]),(1,[.inl 1,.inl 5,.inr 4,.inr 6,.inr 14]),(-1,[.inl 1,.inl 1,.inl 5,.inr 1,.inr 6,.inr 6]),(1,[.inl 1,.inl 5,.inr 6,.inr 6,.inr 10]),(-1,[.inl 1,.inr 1,.inr 4,.inr 6,.inr 10]),(-1,[.inl 5,.inl 5,.inl 5,.inr 1,.inr 20]),(1,[.inl 5,.inl 5,.inl 5,.inr 1,.inr 21]),(-1,[.inl 1,.inr 4,.inr 4,.inr 6,.inr 6]),(-1,[.inl 5,.inl 5,.inr 1,.inr 1,.inr 16]),(1,[.inl 1,.inl 1,.inl 5,.inr 1,.inr 6,.inr 10]),(-1,[.inl 5,.inr 1,.inr 1,.inr 1,.inr 11]),(1,[.inl 1,.inl 1,.inl 5,.inr 4,.inr 6,.inr 6]),(1,[.inl 1,.inr 4,.inr 4,.inr 6,.inr 10]),(-1,[.inl 5,.inl 5,.inl 5,.inr 4,.inr 21]),(-1,[.inl 5,.inl 5,.inl 5,.inr 11,.inr 11]),(2,[.inl 5,.inl 5,.inr 1,.inr 4,.inr 16]),(-1,[.inl 1,.inl 1,.inl 5,.inr 4,.inr 6,.inr 10]),(2,[.inl 1,.inl 5,.inl 5,.inl 5,.inl 5,.inr 20]),(2,[.inl 5,.inr 1,.inr 1,.inr 4,.inr 11]),(-1,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 1,.inr 16]),(-1,[.inl 5,.inr 1,.inr 1,.inr 6,.inr 10]),(-1,[.inl 5,.inl 5,.inr 6,.inr 6,.inr 6]),(2,[.inl 5,.inr 1,.inr 4,.inr 6,.inr 6]),(-1,[.inl 5,.inl 5,.inr 4,.inr 6,.inr 11]),(-1,[.inl 5,.inl 5,.inr 4,.inr 4,.inr 16]),(-1,[.inl 5,.inr 1,.inr 4,.inr 4,.inr 11]),(-3,[.inl 1,.inl 5,.inl 5,.inr 1,.inr 6,.inr 6]),(1,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 6,.inr 11]),(1,[.inl 5,.inl 5,.inr 6,.inr 6,.inr 10]),(1,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 4,.inr 16]),(1,[.inl 1,.inl 5,.inr 1,.inr 1,.inr 4,.inr 6]),(1,[.inl 5,.inl 5,.inr 4,.inr 10,.inr 11]),(-2,[.inl 5,.inr 4,.inr 4,.inr 6,.inr 6]),(-1,[.inl 1,.inl 1,.inl 5,.inl 5,.inr 1,.inr 1,.inr 6]),(2,[.inl 1,.inl 5,.inl 5,.inr 1,.inr 6,.inr 10]),(-1,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 10,.inr 11]),(3,[.inl 1,.inl 5,.inl 5,.inr 4,.inr 6,.inr 6]),(-2,[.inl 1,.inl 5,.inr 1,.inr 4,.inr 4,.inr 6]),(1,[.inl 5,.inr 4,.inr 4,.inr 6,.inr 10]),(2,[.inl 1,.inl 1,.inl 5,.inl 5,.inr 1,.inr 4,.inr 6]),(-2,[.inl 1,.inl 5,.inl 5,.inr 4,.inr 6,.inr 10]),(1,[.inl 5,.inl 5,.inl 5,.inl 5,.inl 5,.inr 20]),(-1,[.inl 5,.inl 5,.inl 5,.inl 5,.inr 1,.inr 16]),(1,[.inl 1,.inl 5,.inr 4,.inr 4,.inr 4,.inr 6]),(1,[.inl 5,.inl 5,.inl 5,.inr 1,.inr 1,.inr 11]),(-1,[.inl 1,.inl 1,.inl 5,.inl 5,.inr 4,.inr 4,.inr 6]),(-2,[.inl 5,.inl 5,.inl 5,.inr 1,.inr 6,.inr 6]),(1,[.inl 5,.inl 5,.inl 5,.inl 5,.inr 6,.inr 11]),(1,[.inl 5,.inl 5,.inl 5,.inl 5,.inr 4,.inr 16]),(1,[.inl 5,.inl 5,.inr 1,.inr 1,.inr 4,.inr 6]),(-2,[.inl 5,.inl 5,.inl 5,.inr 1,.inr 4,.inr 11]),(-2,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 1,.inr 1,.inr 6]),(1,[.inl 1,.inl 5,.inl 5,.inl 5,.inl 5,.inr 1,.inr 11]),(1,[.inl 5,.inl 5,.inl 5,.inr 1,.inr 6,.inr 10]),(-1,[.inl 5,.inl 5,.inl 5,.inl 5,.inr 10,.inr 11]),(2,[.inl 5,.inl 5,.inl 5,.inr 4,.inr 6,.inr 6]),(-2,[.inl 5,.inl 5,.inr 1,.inr 4,.inr 4,.inr 6]),(1,[.inl 5,.inl 5,.inl 5,.inr 4,.inr 4,.inr 11]),(4,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 1,.inr 4,.inr 6]),(-1,[.inl 1,.inl 5,.inl 5,.inl 5,.inl 5,.inr 4,.inr 11]),(-1,[.inl 5,.inl 5,.inl 5,.inr 4,.inr 6,.inr 10]),(1,[.inl 5,.inl 5,.inr 4,.inr 4,.inr 4,.inr 6]),(-2,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 4,.inr 4,.inr 6]),(-1,[.inl 5,.inl 5,.inl 5,.inl 5,.inr 1,.inr 1,.inr 6]),(1,[.inl 5,.inl 5,.inl 5,.inl 5,.inl 5,.inr 1,.inr 11]),(2,[.inl 5,.inl 5,.inl 5,.inl 5,.inr 1,.inr 4,.inr 6]),(-1,[.inl 5,.inl 5,.inl 5,.inl 5,.inl 5,.inr 4,.inr 11]),(-1,[.inl 5,.inl 5,.inl 5,.inl 5,.inr 4,.inr 4,.inr 6])],[(-1,[.inr 1,.inr 29]),(1,[.inr 4,.inr 29]),(-1,[.inl 1,.inl 5,.inr 29]),(1,[.inr 11,.inr 26]),(1,[.inr 20,.inr 21]),(-1,[.inl 1,.inr 10,.inr 26]),(-1,[.inl 5,.inl 5,.inr 29]),(1,[.inl 1,.inr 16,.inr 20]),(-1,[.inr 1,.inr 1,.inr 26]),(1,[.inr 1,.inr 4,.inr 26]),(-1,[.inl 5,.inr 10,.inr 26]),(1,[.inl 5,.inr 16,.inr 21]),(-1,[.inr 1,.inr 11,.inr 20]),(-1,[.inr 1,.inr 16,.inr 16]),(-1,[.inl 1,.inl 5,.inr 4,.inr 26]),(1,[.inr 6,.inr 6,.inr 21]),(1,[.inr 4,.inr 11,.inr 20]),(1,[.inr 6,.inr 11,.inr 16]),(1,[.inr 6,.inr 10,.inr 20]),(-2,[.inr 6,.inr 10,.inr 21]),(1,[.inl 1,.inl 5,.inr 14,.inr 20]),(-1,[.inr 10,.inr 11,.inr 16]),(1,[.inl 1,.inl 5,.inr 14,.inr 21]),(1,[.inl 1,.inr 1,.inr 14,.inr 16]),(1,[.inr 10,.inr 14,.inr 16]),(-1,[.inr 10,.inr 10,.inr 20]),(1,[.inr 10,.inr 10,.inr 21]),(-1,[.inl 1,.inr 6,.inr 11,.inr 14]),(-1,[.inl 1,.inr 6,.inr 10,.inr 16]),(1,[.inl 1,.inr 6,.inr 14,.inr 14]),(2,[.inl 1,.inl 1,.inl 5,.inr 14,.inr 16]),(-1,[.inl 5,.inl 5,.inr 4,.inr 26]),(1,[.inl 1,.inr 10,.inr 11,.inr 14]),(1,[.inl 1,.inr 10,.inr 10,.inr 16]),(1,[.inl 5,.inr 1,.inr 6,.inr 21]),(-1,[.inl 5,.inl 5,.inr 11,.inr 21]),(1,[.inl 1,.inl 1,.inr 6,.inr 6,.inr 14]),(-1,[.inr 1,.inr 1,.inr 6,.inr 16]),(-1,[.inl 5,.inr 1,.inr 11,.inr 16]),(-1,[.inl 5,.inr 1,.inr 14,.inr 16]),(1,[.inl 5,.inr 1,.inr 10,.inr 20]),(-1,[.inl 5,.inr 1,.inr 10,.inr 21]),(-1,[.inl 1,.inl 1,.inr 6,.inr 10,.inr 14]),(2,[.inl 5,.inr 4,.inr 6,.inr 20]),(1,[.inr 1,.inr 1,.inr 10,.inr 16]),(-2,[.inl 5,.inr 4,.inr 6,.inr 21]),(1,[.inl 5,.inr 6,.inr 11,.inr 11]),(1,[.inr 1,.inr 4,.inr 6,.inr 16]),(-1,[.inr 1,.inr 6,.inr 6,.inr 14]),(-1,[.inl 5,.inr 6,.inr 11,.inr 14]),(1,[.inl 5,.inr 4,.inr 14,.inr 16]),(-2,[.inl 5,.inr 4,.inr 10,.inr 20]),(-1,[.inl 1,.inl 5,.inr 1,.inr 6,.inr 16]),(2,[.inl 5,.inr 4,.inr 10,.inr 21]),(-2,[.inl 1,.inl 5,.inl 5,.inr 11,.inr 16]),(-1,[.inl 5,.inr 6,.inr 10,.inr 16]),(-1,[.inl 5,.inr 10,.inr 11,.inr 11]),(-1,[.inr 1,.inr 4,.inr 10,.inr 16]),(2,[.inl 1,.inl 5,.inl 5,.inr 14,.inr 16]),(-1,[.inl 1,.inl 5,.inl 5,.inr 10,.inr 20]),(-2,[.inl 1,.inl 5,.inr 1,.inr 11,.inr 14]),(1,[.inr 1,.inr 6,.inr 10,.inr 14]),(-1,[.inl 1,.inr 1,.inr 6,.inr 6,.inr 6]),(-1,[.inl 1,.inl 5,.inr 6,.inr 6,.inr 11]),(1,[.inl 1,.inl 5,.inr 6,.inr 6,.inr 14]),(2,[.inl 1,.inl 5,.inr 4,.inr 11,.inr 14]),(2,[.inl 1,.inr 1,.inr 6,.inr 6,.inr 10]),(1,[.inl 1,.inl 5,.inr 6,.inr 10,.inr 11]),(1,[.inl 1,.inl 5,.inr 4,.inr 10,.inr 16]),(1,[.inl 1,.inr 4,.inr 6,.inr 6,.inr 6]),(1,[.inl 5,.inl 5,.inr 1,.inr 1,.inr 21]),(1,[.inl 1,.inl 1,.inl 5,.inr 1,.inr 6,.inr 14]),(-2,[.inl 1,.inl 5,.inr 6,.inr 10,.inr 14]),(-1,[.inl 1,.inr 1,.inr 6,.inr 10,.inr 10]),(-2,[.inl 1,.inr 4,.inr 6,.inr 6,.inr 10]),(1,[.inl 5,.inl 5,.inr 1,.inr 4,.inr 20]),(-2,[.inl 5,.inl 5,.inr 1,.inr 4,.inr 21]),(-1,[.inl 1,.inl 1,.inl 5,.inr 4,.inr 6,.inr 14]),(-1,[.inl 5,.inl 5,.inl 5,.inr 11,.inr 16]),(2,[.inl 5,.inl 5,.inr 1,.inr 11,.inr 11]),(1,[.inl 5,.inr 1,.inr 1,.inr 4,.inr 16]),(1,[.inl 1,.inr 4,.inr 6,.inr 10,.inr 10]),(-1,[.inl 5,.inl 5,.inl 5,.inr 10,.inr 20]),(1,[.inl 1,.inl 5,.inl 5,.inr 1,.inr 1,.inr 16]),(1,[.inl 5,.inl 5,.inr 1,.inr 10,.inr 16]),(-1,[.inl 5,.inl 5,.inr 4,.inr 4,.inr 20]),(1,[.inl 5,.inl 5,.inr 4,.inr 4,.inr 21]),(-2,[.inl 5,.inl 5,.inr 4,.inr 11,.inr 11]),(-1,[.inl 5,.inr 1,.inr 4,.inr 4,.inr 16]),(-1,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 4,.inr 20]),(-1,[.inl 1,.inl 5,.inr 1,.inr 1,.inr 6,.inr 6]),(-1,[.inl 1,.inl 5,.inl 5,.inr 1,.inr 6,.inr 11]),(1,[.inl 5,.inr 1,.inr 6,.inr 6,.inr 10]),(-1,[.inl 1,.inl 5,.inl 5,.inr 1,.inr 4,.inr 16]),(-1,[.inl 5,.inl 5,.inr 4,.inr 10,.inr 16]),(1,[.inl 5,.inr 4,.inr 6,.inr 6,.inr 6]),(2,[.inl 1,.inl 5,.inl 5,.inr 1,.inr 6,.inr 14]),(1,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 11,.inr 14]),(1,[.inl 1,.inl 5,.inr 1,.inr 1,.inr 6,.inr 10]),(-1,[.inl 5,.inr 1,.inr 6,.inr 10,.inr 10]),(1,[.inl 5,.inl 5,.inr 10,.inr 10,.inr 11]),(3,[.inl 1,.inl 5,.inr 1,.inr 4,.inr 6,.inr 6]),(1,[.inl 1,.inl 5,.inl 5,.inr 4,.inr 6,.inr 11]),(-2,[.inl 5,.inr 4,.inr 6,.inr 6,.inr 10]),(-2,[.inl 1,.inl 5,.inl 5,.inr 4,.inr 6,.inr 14]),(-3,[.inl 1,.inl 5,.inr 1,.inr 4,.inr 6,.inr 10]),(1,[.inl 5,.inr 4,.inr 6,.inr 10,.inr 10]),(-2,[.inl 1,.inl 5,.inr 4,.inr 4,.inr 6,.inr 6]),(1,[.inl 5,.inl 5,.inl 5,.inr 1,.inr 1,.inr 16]),(-1,[.inl 5,.inl 5,.inr 1,.inr 1,.inr 1,.inr 11]),(2,[.inl 1,.inl 5,.inr 4,.inr 4,.inr 6,.inr 10]),(-1,[.inl 5,.inl 5,.inl 5,.inl 5,.inr 4,.inr 20]),(-1,[.inl 5,.inl 5,.inl 5,.inr 1,.inr 6,.inr 11]),(-1,[.inl 5,.inl 5,.inl 5,.inl 5,.inr 11,.inr 11]),(2,[.inl 5,.inl 5,.inr 1,.inr 1,.inr 4,.inr 11]),(-1,[.inl 5,.inl 5,.inl 5,.inr 1,.inr 10,.inr 11]),(2,[.inl 5,.inl 5,.inr 1,.inr 4,.inr 6,.inr 6]),(-1,[.inl 5,.inl 5,.inl 5,.inr 4,.inr 4,.inr 16]),(-1,[.inl 5,.inl 5,.inr 1,.inr 4,.inr 4,.inr 11]),(1,[.inl 1,.inl 5,.inl 5,.inr 1,.inr 1,.inr 4,.inr 6]),(-2,[.inl 5,.inl 5,.inr 1,.inr 4,.inr 6,.inr 10]),(2,[.inl 5,.inl 5,.inl 5,.inr 4,.inr 10,.inr 11]),(-2,[.inl 5,.inl 5,.inr 4,.inr 4,.inr 6,.inr 6]),(-2,[.inl 1,.inl 5,.inl 5,.inr 1,.inr 4,.inr 4,.inr 6]),(2,[.inl 5,.inl 5,.inr 4,.inr 4,.inr 6,.inr 10]),(1,[.inl 5,.inl 5,.inl 5,.inr 1,.inr 1,.inr 1,.inr 6]),(1,[.inl 1,.inl 5,.inl 5,.inr 4,.inr 4,.inr 4,.inr 6]),(1,[.inl 5,.inl 5,.inl 5,.inl 5,.inr 1,.inr 1,.inr 11]),(-1,[.inl 5,.inl 5,.inl 5,.inr 1,.inr 1,.inr 4,.inr 6]),(-2,[.inl 5,.inl 5,.inl 5,.inl 5,.inr 1,.inr 4,.inr 11]),(-1,[.inl 5,.inl 5,.inl 5,.inr 1,.inr 4,.inr 4,.inr 6]),(1,[.inl 5,.inl 5,.inl 5,.inl 5,.inr 4,.inr 4,.inr 11]),(1,[.inl 5,.inl 5,.inl 5,.inr 4,.inr 4,.inr 4,.inr 6])]],
  ![[],[],[(1,[])],[],[],[],[],[],[],[(-1,[])],[(1,[])],[(1,[.inl 1]),(1,[.inl 5])],[(-1,[.inl 1])],[],[(1,[.inr 4])],[(1,[.inr 1]),(-1,[.inr 4])],[],[(1,[.inr 6]),(-1,[.inr 10])],[(-1,[.inl 5,.inr 1]),(1,[.inl 5,.inr 4])],[(-1,[.inr 11]),(-1,[.inr 14]),(-1,[.inl 5,.inr 6]),(1,[.inl 5,.inr 10])],[(1,[.inl 5,.inr 6]),(-1,[.inl 5,.inr 10])],[(1,[.inl 5,.inr 6]),(-1,[.inl 5,.inr 10]),(-1,[.inl 5,.inl 5,.inr 1]),(1,[.inl 5,.inl 5,.inr 4])],[(1,[.inr 16]),(-1,[.inl 1,.inr 14]),(1,[.inl 5,.inr 11]),(-1,[.inl 1,.inl 5,.inr 6]),(1,[.inl 1,.inl 5,.inr 10])],[(1,[.inr 16]),(-1,[.inl 1,.inr 14]),(1,[.inl 5,.inr 11]),(-1,[.inl 1,.inl 5,.inr 6]),(1,[.inl 1,.inl 5,.inr 10]),(-1,[.inl 5,.inl 5,.inr 6]),(1,[.inl 5,.inl 5,.inr 10])],[(1,[.inr 16]),(-1,[.inl 1,.inr 14]),(1,[.inl 5,.inr 11]),(-1,[.inl 1,.inl 5,.inr 6]),(1,[.inl 1,.inl 5,.inr 10]),(-1,[.inl 5,.inl 5,.inl 5,.inr 1]),(1,[.inl 5,.inl 5,.inl 5,.inr 4])],[(-1,[.inr 20]),(-1,[.inl 1,.inr 16]),(1,[.inl 1,.inl 1,.inr 14]),(-1,[.inl 1,.inl 5,.inr 11]),(1,[.inl 1,.inl 1,.inl 5,.inr 6]),(-1,[.inl 1,.inl 1,.inl 5,.inr 10]),(-2,[.inl 5,.inr 1,.inr 6]),(1,[.inl 5,.inr 1,.inr 10]),(1,[.inl 5,.inr 4,.inr 6]),(1,[.inl 1,.inl 5,.inl 5,.inr 6]),(-1,[.inl 1,.inl 5,.inl 5,.inr 10])],[(-2,[.inr 20]),(-1,[.inl 1,.inr 16]),(1,[.inl 1,.inl 1,.inr 14]),(-1,[.inl 5,.inr 16]),(-1,[.inl 1,.inl 5,.inr 11]),(1,[.inl 1,.inl 5,.inr 14]),(1,[.inl 1,.inl 1,.inl 5,.inr 6]),(-1,[.inl 1,.inl 1,.inl 5,.inr 10]),(-2,[.inl 5,.inr 1,.inr 6]),(-1,[.inl 5,.inl 5,.inr 11]),(1,[.inl 5,.inr 1,.inr 10]),(1,[.inl 5,.inr 4,.inr 6]),(2,[.inl 1,.inl 5,.inl 5,.inr 6]),(-2,[.inl 1,.inl 5,.inl 5,.inr 10]),(1,[.inl 5,.inl 5,.inl 5,.inr 6]),(-1,[.inl 5,.inl 5,.inl 5,.inr 10])],[(-2,[.inl 5,.inr 20]),(1,[.inr 1,.inr 16]),(-1,[.inr 4,.inr 16]),(-1,[.inr 6,.inr 14]),(-1,[.inl 1,.inr 1,.inr 14]),(1,[.inr 10,.inr 14]),(1,[.inl 1,.inr 4,.inr 14]),(1,[.inl 5,.inr 1,.inr 11]),(-1,[.inl 5,.inr 6,.inr 6]),(-1,[.inl 5,.inr 4,.inr 11]),(-1,[.inl 1,.inl 5,.inr 1,.inr 6]),(2,[.inl 5,.inr 6,.inr 10]),(1,[.inl 1,.inl 5,.inr 1,.inr 10]),(-1,[.inl 5,.inr 10,.inr 10]),(1,[.inl 1,.inl 5,.inr 4,.inr 6]),(-1,[.inl 1,.inl 5,.inr 4,.inr 10]),(-2,[.inl 5,.inl 5,.inr 1,.inr 6]),(2,[.inl 5,.inl 5,.inr 1,.inr 10]),(2,[.inl 5,.inl 5,.inr 4,.inr 6]),(-2,[.inl 5,.inl 5,.inr 4,.inr 10])],[(2,[.inl 1,.inr 20]),(1,[.inl 1,.inl 1,.inr 16]),(-2,[.inl 5,.inr 20]),(-1,[.inl 1,.inl 1,.inl 1,.inr 14]),(-1,[.inr 4,.inr 16]),(-1,[.inr 6,.inr 14]),(1,[.inl 1,.inl 5,.inr 16]),(1,[.inr 10,.inr 14]),(1,[.inl 1,.inr 4,.inr 14]),(1,[.inl 1,.inl 1,.inl 5,.inr 11]),(-1,[.inl 1,.inl 1,.inl 5,.inr 14]),(-1,[.inl 1,.inl 1,.inl 1,.inl 5,.inr 6]),(1,[.inl 1,.inl 1,.inl 1,.inl 5,.inr 10]),(-1,[.inl 5,.inr 4,.inr 11]),(2,[.inl 1,.inl 5,.inr 1,.inr 6]),(1,[.inl 1,.inl 5,.inl 5,.inr 11]),(1,[.inl 5,.inr 6,.inr 10]),(-1,[.inl 1,.inl 5,.inr 1,.inr 10]),(-1,[.inl 5,.inr 10,.inr 10]),(-2,[.inl 1,.inl 1,.inl 5,.inl 5,.inr 6]),(-1,[.inl 1,.inl 5,.inr 4,.inr 10]),(2,[.inl 1,.inl 1,.inl 5,.inl 5,.inr 10]),(-2,[.inl 5,.inl 5,.inr 1,.inr 6]),(1,[.inl 5,.inl 5,.inr 1,.inr 10]),(3,[.inl 5,.inl 5,.inr 4,.inr 6]),(-1,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 6]),(-2,[.inl 5,.inl 5,.inr 4,.inr 10]),(1,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 10])],[(-1,[.inr 1,.inr 20]),(1,[.inr 4,.inr 20]),(2,[.inl 1,.inl 5,.inr 20]),(-1,[.inl 1,.inr 1,.inr 16]),(1,[.inl 1,.inr 4,.inr 16]),(1,[.inl 1,.inr 6,.inr 14]),(1,[.inl 1,.inl 1,.inr 1,.inr 14]),(-1,[.inl 1,.inr 10,.inr 14]),(-1,[.inl 1,.inl 1,.inr 4,.inr 14]),(-1,[.inl 5,.inr 1,.inr 16]),(-1,[.inl 5,.inr 6,.inr 11]),(1,[.inl 5,.inr 4,.inr 16]),(-1,[.inl 1,.inl 5,.inr 1,.inr 11]),(1,[.inl 5,.inr 10,.inr 11]),(1,[.inl 1,.inl 5,.inr 6,.inr 6]),(1,[.inl 1,.inl 5,.inr 4,.inr 11]),(1,[.inl 1,.inl 1,.inl 5,.inr 1,.inr 6]),(-2,[.inl 1,.inl 5,.inr 6,.inr 10]),(-1,[.inl 1,.inl 1,.inl 5,.inr 1,.inr 10]),(1,[.inl 1,.inl 5,.inr 10,.inr 10]),(-1,[.inl 1,.inl 1,.inl 5,.inr 4,.inr 6]),(-1,[.inl 5,.inr 1,.inr 1,.inr 6]),(1,[.inl 1,.inl 1,.inl 5,.inr 4,.inr 10]),(2,[.inl 5,.inr 1,.inr 4,.inr 6]),(2,[.inl 1,.inl 5,.inl 5,.inr 1,.inr 6]),(-1,[.inl 5,.inr 4,.inr 4,.inr 6]),(-2,[.inl 1,.inl 5,.inl 5,.inr 1,.inr 10]),(-2,[.inl 1,.inl 5,.inl 5,.inr 4,.inr 6]),(2,[.inl 1,.inl 5,.inl 5,.inr 4,.inr 10])],[(1,[.inr 11,.inr 16]),(1,[.inr 14,.inr 16]),(-1,[.inl 1,.inr 11,.inr 14]),(-1,[.inl 1,.inr 14,.inr 14]),(-1,[.inl 5,.inr 1,.inr 21]),(2,[.inl 5,.inr 4,.inr 20]),(1,[.inl 5,.inr 4,.inr 21]),(1,[.inl 5,.inr 11,.inr 11]),(-1,[.inr 1,.inr 4,.inr 16]),(-2,[.inl 1,.inl 5,.inl 5,.inr 20]),(1,[.inl 5,.inr 11,.inr 14]),(1,[.inr 4,.inr 4,.inr 16]),(1,[.inr 4,.inr 6,.inr 14]),(-1,[.inl 1,.inl 5,.inr 6,.inr 11]),(-2,[.inl 1,.inl 5,.inr 6,.inr 14]),(1,[.inl 1,.inr 1,.inr 4,.inr 14]),(-1,[.inr 4,.inr 10,.inr 14]),(1,[.inl 1,.inl 5,.inr 10,.inr 11]),(-1,[.inl 1,.inl 1,.inl 5,.inr 1,.inr 14]),(2,[.inl 1,.inl 5,.inr 10,.inr 14]),(-1,[.inl 1,.inr 4,.inr 4,.inr 14]),(-2,[.inl 5,.inl 5,.inl 5,.inr 20]),(1,[.inl 1,.inl 1,.inl 5,.inr 4,.inr 14]),(1,[.inl 5,.inl 5,.inr 1,.inr 16]),(1,[.inl 5,.inr 1,.inr 1,.inr 11]),(-1,[.inl 5,.inl 5,.inr 4,.inr 16]),(-3,[.inl 5,.inr 1,.inr 4,.inr 11]),(-1,[.inl 5,.inl 5,.inr 6,.inr 14]),(1,[.inl 1,.inl 5,.inl 5,.inr 1,.inr 11]),(1,[.inl 5,.inr 1,.inr 6,.inr 10]),(1,[.inl 5,.inr 4,.inr 6,.inr 6]),(-1,[.inl 1,.inl 5,.inl 5,.inr 1,.inr 14]),(1,[.inl 5,.inl 5,.inr 10,.inr 14]),(2,[.inl 5,.inr 4,.inr 4,.inr 11]),(-1,[.inl 1,.inl 5,.inl 5,.inr 6,.inr 6]),(1,[.inl 1,.inl 5,.inr 1,.inr 4,.inr 6]),(-1,[.inl 1,.inl 5,.inl 5,.inr 4,.inr 11]),(-3,[.inl 5,.inr 4,.inr 6,.inr 10]),(1,[.inl 1,.inl 5,.inl 5,.inr 4,.inr 14]),(-1,[.inl 1,.inl 1,.inl 5,.inl 5,.inr 1,.inr 6]),(2,[.inl 1,.inl 5,.inl 5,.inr 6,.inr 10]),(-1,[.inl 1,.inl 5,.inr 1,.inr 4,.inr 10]),(1,[.inl 5,.inr 4,.inr 10,.inr 10]),(-1,[.inl 1,.inl 5,.inr 4,.inr 4,.inr 6]),(1,[.inl 1,.inl 1,.inl 5,.inl 5,.inr 1,.inr 10]),(-1,[.inl 1,.inl 5,.inl 5,.inr 10,.inr 10]),(1,[.inl 1,.inl 1,.inl 5,.inl 5,.inr 4,.inr 6]),(1,[.inl 1,.inl 5,.inr 4,.inr 4,.inr 10]),(-1,[.inl 1,.inl 1,.inl 5,.inl 5,.inr 4,.inr 10]),(-1,[.inl 5,.inl 5,.inl 5,.inr 6,.inr 6]),(2,[.inl 5,.inl 5,.inr 1,.inr 4,.inr 6]),(-3,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 1,.inr 6]),(2,[.inl 5,.inl 5,.inl 5,.inr 6,.inr 10]),(-2,[.inl 5,.inl 5,.inr 1,.inr 4,.inr 10]),(-2,[.inl 5,.inl 5,.inr 4,.inr 4,.inr 6]),(3,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 1,.inr 10]),(-1,[.inl 5,.inl 5,.inl 5,.inr 10,.inr 10]),(3,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 4,.inr 6]),(2,[.inl 5,.inl 5,.inr 4,.inr 4,.inr 10]),(-3,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 4,.inr 10]),(-2,[.inl 5,.inl 5,.inl 5,.inl 5,.inr 1,.inr 6]),(2,[.inl 5,.inl 5,.inl 5,.inl 5,.inr 1,.inr 10]),(2,[.inl 5,.inl 5,.inl 5,.inl 5,.inr 4,.inr 6]),(-2,[.inl 5,.inl 5,.inl 5,.inl 5,.inr 4,.inr 10])],[(1,[.inr 29]),(1,[.inr 1,.inr 26]),(-1,[.inr 4,.inr 26]),(1,[.inr 16,.inr 16]),(-1,[.inr 14,.inr 20]),(-2,[.inl 1,.inr 14,.inr 16]),(1,[.inl 1,.inl 1,.inr 14,.inr 14]),(1,[.inl 5,.inr 6,.inr 21]),(1,[.inr 1,.inr 6,.inr 16]),(2,[.inl 5,.inr 11,.inr 16]),(2,[.inl 5,.inr 10,.inr 20]),(-1,[.inl 5,.inr 10,.inr 21]),(-1,[.inr 1,.inr 10,.inr 16]),(-1,[.inr 4,.inr 6,.inr 16]),(1,[.inr 4,.inr 10,.inr 16]),(-1,[.inl 1,.inr 1,.inr 6,.inr 14]),(-2,[.inl 1,.inl 5,.inr 11,.inr 14]),(1,[.inr 6,.inr 10,.inr 14]),(1,[.inl 1,.inr 1,.inr 10,.inr 14]),(-1,[.inr 10,.inr 10,.inr 14]),(1,[.inl 1,.inr 4,.inr 6,.inr 14]),(-1,[.inl 5,.inl 5,.inr 1,.inr 21]),(1,[.inl 1,.inl 1,.inl 5,.inr 6,.inr 14]),(-1,[.inl 1,.inr 4,.inr 10,.inr 14]),(-1,[.inl 1,.inl 1,.inl 5,.inr 10,.inr 14]),(2,[.inl 5,.inl 5,.inr 4,.inr 20]),(1,[.inl 5,.inl 5,.inr 4,.inr 21]),(1,[.inl 5,.inl 5,.inr 11,.inr 11]),(-1,[.inl 5,.inr 1,.inr 4,.inr 16]),(-2,[.inl 5,.inr 1,.inr 6,.inr 14]),(-1,[.inl 1,.inl 5,.inl 5,.inr 1,.inr 16]),(1,[.inl 5,.inr 4,.inr 4,.inr 16]),(1,[.inl 5,.inr 1,.inr 10,.inr 14]),(2,[.inl 5,.inr 4,.inr 6,.inr 14]),(-1,[.inl 1,.inl 5,.inr 1,.inr 6,.inr 6]),(-1,[.inl 1,.inl 5,.inl 5,.inr 6,.inr 11]),(1,[.inl 1,.inl 5,.inl 5,.inr 4,.inr 16]),(1,[.inl 1,.inl 5,.inl 5,.inr 6,.inr 14]),(1,[.inl 1,.inl 5,.inr 1,.inr 4,.inr 14]),(-1,[.inl 5,.inr 4,.inr 10,.inr 14]),(2,[.inl 1,.inl 5,.inr 1,.inr 6,.inr 10]),(1,[.inl 1,.inl 5,.inl 5,.inr 10,.inr 11]),(-1,[.inl 5,.inr 6,.inr 10,.inr 10]),(1,[.inl 1,.inl 5,.inr 4,.inr 6,.inr 6]),(-1,[.inl 1,.inl 5,.inl 5,.inr 10,.inr 14]),(-1,[.inl 1,.inl 5,.inr 1,.inr 10,.inr 10]),(1,[.inl 5,.inr 10,.inr 10,.inr 10]),(-1,[.inl 1,.inl 5,.inr 4,.inr 4,.inr 14]),(-2,[.inl 1,.inl 5,.inr 4,.inr 6,.inr 10]),(-1,[.inl 5,.inl 5,.inl 5,.inr 1,.inr 16]),(1,[.inl 5,.inl 5,.inr 1,.inr 1,.inr 11]),(1,[.inl 1,.inl 5,.inr 4,.inr 10,.inr 10]),(1,[.inl 5,.inl 5,.inl 5,.inr 4,.inr 16]),(-3,[.inl 5,.inl 5,.inr 1,.inr 4,.inr 11]),(3,[.inl 5,.inl 5,.inr 1,.inr 6,.inr 10]),(1,[.inl 5,.inl 5,.inr 4,.inr 6,.inr 6]),(2,[.inl 5,.inl 5,.inr 4,.inr 4,.inr 11]),(-2,[.inl 5,.inl 5,.inr 1,.inr 10,.inr 10]),(1,[.inl 1,.inl 5,.inl 5,.inr 1,.inr 4,.inr 6]),(-5,[.inl 5,.inl 5,.inr 4,.inr 6,.inr 10]),(-1,[.inl 1,.inl 5,.inl 5,.inr 1,.inr 4,.inr 10]),(3,[.inl 5,.inl 5,.inr 4,.inr 10,.inr 10]),(-1,[.inl 1,.inl 5,.inl 5,.inr 4,.inr 4,.inr 6]),(1,[.inl 1,.inl 5,.inl 5,.inr 4,.inr 4,.inr 10]),(-1,[.inl 5,.inl 5,.inl 5,.inr 1,.inr 1,.inr 6]),(-1,[.inl 5,.inl 5,.inl 5,.inl 5,.inr 1,.inr 11]),(4,[.inl 5,.inl 5,.inl 5,.inr 1,.inr 4,.inr 6]),(1,[.inl 5,.inl 5,.inl 5,.inl 5,.inr 4,.inr 11]),(-2,[.inl 5,.inl 5,.inl 5,.inr 1,.inr 4,.inr 10]),(-3,[.inl 5,.inl 5,.inl 5,.inr 4,.inr 4,.inr 6]),(2,[.inl 5,.inl 5,.inl 5,.inr 4,.inr 4,.inr 10])]],
  ![[],[],[],[(1,[])],[],[],[],[],[],[],[],[],[],[],[],[],[],[(-1,[])],[(-1,[])],[(2,[.inl 5])],[(-1,[.inl 5])],[(-2,[.inl 5])],[(1,[.inr 1]),(1,[.inl 1,.inl 5])],[(1,[.inr 1]),(1,[.inl 1,.inl 5]),(1,[.inl 5,.inl 5])],[(1,[.inr 1]),(1,[.inl 1,.inl 5]),(-1,[.inl 5,.inl 5])],[(-1,[.inr 6]),(-1,[.inl 1,.inr 1]),(-1,[.inl 1,.inl 1,.inl 5]),(1,[.inl 5,.inr 1]),(-1,[.inl 1,.inl 5,.inl 5])],[(-1,[.inr 6]),(-1,[.inl 1,.inr 1]),(-1,[.inl 1,.inl 1,.inl 5]),(-2,[.inl 1,.inl 5,.inl 5]),(-1,[.inl 5,.inl 5,.inl 5])],[(1,[.inr 14]),(1,[.inr 1,.inr 1]),(1,[.inl 5,.inr 6]),(-1,[.inr 1,.inr 4]),(1,[.inl 1,.inl 5,.inr 1]),(-1,[.inl 5,.inr 10]),(-1,[.inl 1,.inl 5,.inr 4]),(2,[.inl 5,.inl 5,.inr 1]),(-2,[.inl 5,.inl 5,.inr 4])],[(1,[.inr 14]),(1,[.inl 1,.inr 6]),(1,[.inl 1,.inl 1,.inr 1]),(1,[.inl 1,.inl 1,.inl 1,.inl 5]),(-1,[.inl 5,.inr 6]),(-1,[.inr 1,.inr 4]),(-1,[.inl 5,.inr 10]),(-1,[.inl 1,.inl 5,.inr 4]),(2,[.inl 1,.inl 1,.inl 5,.inl 5]),(1,[.inl 5,.inl 5,.inr 1]),(-2,[.inl 5,.inl 5,.inr 4]),(1,[.inl 1,.inl 5,.inl 5,.inl 5])],[(-1,[.inr 16]),(-1,[.inl 1,.inr 14]),(-1,[.inr 1,.inr 6]),(1,[.inl 5,.inr 11]),(-1,[.inl 1,.inr 1,.inr 1]),(1,[.inr 4,.inr 6]),(-1,[.inl 1,.inl 5,.inr 6]),(1,[.inl 1,.inr 1,.inr 4]),(-1,[.inl 1,.inl 1,.inl 5,.inr 1]),(1,[.inl 1,.inl 5,.inr 10]),(1,[.inl 1,.inl 1,.inl 5,.inr 4]),(-2,[.inl 1,.inl 5,.inl 5,.inr 1]),(2,[.inl 1,.inl 5,.inl 5,.inr 4])],[(-1,[.inr 21]),(-1,[.inl 1,.inr 16]),(2,[.inr 1,.inr 11]),(1,[.inr 1,.inr 14]),(-1,[.inr 4,.inr 11]),(-1,[.inr 4,.inr 14]),(1,[.inl 1,.inl 5,.inr 11]),(1,[.inr 6,.inr 10]),(2,[.inl 1,.inl 5,.inr 14]),(-1,[.inl 5,.inl 5,.inr 11]),(-1,[.inr 1,.inr 1,.inr 4]),(1,[.inl 5,.inl 5,.inr 14]),(1,[.inl 1,.inl 5,.inr 1,.inr 1]),(-1,[.inl 5,.inr 4,.inr 6]),(1,[.inr 1,.inr 4,.inr 4]),(1,[.inl 1,.inl 5,.inl 5,.inr 6]),(-2,[.inl 1,.inl 5,.inr 1,.inr 4]),(1,[.inl 5,.inr 4,.inr 10]),(1,[.inl 1,.inl 1,.inl 5,.inl 5,.inr 1]),(-1,[.inl 1,.inl 5,.inl 5,.inr 10]),(1,[.inl 1,.inl 5,.inr 4,.inr 4]),(-1,[.inl 1,.inl 1,.inl 5,.inl 5,.inr 4]),(1,[.inl 5,.inl 5,.inr 1,.inr 1]),(1,[.inl 5,.inl 5,.inl 5,.inr 6]),(-3,[.inl 5,.inl 5,.inr 1,.inr 4]),(3,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 1]),(-1,[.inl 5,.inl 5,.inl 5,.inr 10]),(2,[.inl 5,.inl 5,.inr 4,.inr 4]),(-3,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 4]),(2,[.inl 5,.inl 5,.inl 5,.inl 5,.inr 1]),(-2,[.inl 5,.inl 5,.inl 5,.inl 5,.inr 4])],[(-2,[.inl 5,.inr 21]),(1,[.inr 1,.inr 16]),(-1,[.inr 6,.inr 14]),(-1,[.inl 1,.inl 5,.inr 16]),(-1,[.inl 1,.inr 1,.inr 14]),(-1,[.inr 10,.inr 14]),(-1,[.inl 1,.inl 1,.inl 5,.inr 14]),(-1,[.inl 5,.inl 5,.inr 16]),(1,[.inr 1,.inr 1,.inr 6]),(3,[.inl 5,.inr 1,.inr 11]),(1,[.inl 5,.inr 1,.inr 14]),(-1,[.inr 1,.inr 1,.inr 10]),(-1,[.inr 1,.inr 4,.inr 6]),(-2,[.inl 5,.inr 4,.inr 11]),(-1,[.inl 5,.inr 4,.inr 14]),(1,[.inl 1,.inl 5,.inr 1,.inr 6]),(1,[.inl 1,.inl 5,.inl 5,.inr 11]),(1,[.inl 5,.inr 6,.inr 10]),(1,[.inr 1,.inr 4,.inr 10]),(-1,[.inl 1,.inl 5,.inl 5,.inr 14]),(-1,[.inl 1,.inl 5,.inr 1,.inr 10]),(1,[.inl 5,.inr 10,.inr 10]),(-1,[.inl 1,.inl 5,.inr 4,.inr 6]),(1,[.inl 1,.inl 5,.inr 4,.inr 10]),(-1,[.inl 5,.inl 5,.inr 1,.inr 6]),(-1,[.inl 5,.inl 5,.inl 5,.inr 11]),(-1,[.inl 5,.inr 1,.inr 1,.inr 4]),(-2,[.inl 5,.inl 5,.inr 1,.inr 10]),(1,[.inl 5,.inr 1,.inr 4,.inr 4]),(-1,[.inl 1,.inl 5,.inl 5,.inr 1,.inr 4]),(3,[.inl 5,.inl 5,.inr 4,.inr 10]),(1,[.inl 1,.inl 5,.inl 5,.inr 4,.inr 4]),(-2,[.inl 5,.inl 5,.inl 5,.inr 1,.inr 4]),(2,[.inl 5,.inl 5,.inl 5,.inr 4,.inr 4])]]]

def remT : J → H → Txt := ![
  ![[(-2,[.inr 20,.inr 29]),(2,[.inl 1,.inl 5,.inr 20,.inr 26]),(-2,[.inr 11,.inr 20,.inr 20]),(2,[.inl 1,.inr 6,.inr 20,.inr 20]),(2,[.inl 1,.inl 5,.inl 5,.inl 5,.inr 20,.inr 20])],[(1,[.inr 6,.inr 29]),(-1,[.inr 10,.inr 29]),(1,[.inl 1,.inr 14,.inr 26]),(1,[.inl 5,.inr 1,.inr 29]),(-1,[.inl 5,.inr 4,.inr 29]),(-1,[.inl 5,.inr 11,.inr 26]),(-1,[.inr 1,.inr 16,.inr 20]),(1,[.inr 6,.inr 11,.inr 20]),(-1,[.inl 1,.inl 5,.inr 16,.inr 20]),(-1,[.inr 10,.inr 11,.inr 20]),(-1,[.inl 1,.inr 6,.inr 6,.inr 20]),(1,[.inl 5,.inr 1,.inr 1,.inr 26]),(1,[.inl 1,.inr 6,.inr 10,.inr 20]),(-1,[.inl 5,.inr 1,.inr 4,.inr 26]),(1,[.inl 5,.inr 1,.inr 11,.inr 20]),(-1,[.inl 5,.inr 4,.inr 11,.inr 20]),(-1,[.inl 1,.inl 5,.inr 1,.inr 6,.inr 20]),(1,[.inl 1,.inl 5,.inl 5,.inr 14,.inr 20]),(1,[.inl 1,.inl 5,.inr 4,.inr 6,.inr 20]),(-1,[.inl 5,.inl 5,.inl 5,.inr 11,.inr 20]),(1,[.inl 5,.inl 5,.inl 5,.inr 1,.inr 1,.inr 20]),(-1,[.inl 5,.inl 5,.inl 5,.inr 1,.inr 4,.inr 20])],[(1,[.inr 16,.inr 20]),(-1,[.inl 1,.inr 14,.inr 20]),(-1,[.inl 5,.inr 1,.inr 26]),(1,[.inl 5,.inr 4,.inr 26]),(1,[.inl 5,.inr 11,.inr 20]),(-1,[.inl 1,.inl 5,.inr 6,.inr 20]),(1,[.inl 1,.inl 5,.inr 10,.inr 20]),(-1,[.inl 5,.inl 5,.inl 5,.inr 1,.inr 20]),(1,[.inl 5,.inl 5,.inl 5,.inr 4,.inr 20])],[(-1,[.inr 26]),(1,[.inr 1,.inr 20]),(1,[.inl 1,.inl 5,.inr 20]),(-1,[.inl 5,.inl 5,.inr 20])],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  ![[(1,[.inr 6,.inr 29]),(-1,[.inr 10,.inr 29]),(1,[.inl 1,.inr 14,.inr 26]),(1,[.inl 5,.inr 1,.inr 29]),(-1,[.inl 5,.inr 4,.inr 29]),(-1,[.inl 5,.inr 11,.inr 26]),(-1,[.inr 1,.inr 16,.inr 20]),(1,[.inr 6,.inr 11,.inr 20]),(-1,[.inl 1,.inl 5,.inr 16,.inr 20]),(-1,[.inr 10,.inr 11,.inr 20]),(-1,[.inl 1,.inr 6,.inr 6,.inr 20]),(1,[.inl 5,.inr 1,.inr 1,.inr 26]),(1,[.inl 1,.inr 6,.inr 10,.inr 20]),(-1,[.inl 5,.inr 1,.inr 4,.inr 26]),(1,[.inl 5,.inr 1,.inr 11,.inr 20]),(-1,[.inl 5,.inr 4,.inr 11,.inr 20]),(-1,[.inl 1,.inl 5,.inr 1,.inr 6,.inr 20]),(1,[.inl 1,.inl 5,.inl 5,.inr 14,.inr 20]),(1,[.inl 1,.inl 5,.inr 4,.inr 6,.inr 20]),(-1,[.inl 5,.inl 5,.inl 5,.inr 11,.inr 20]),(1,[.inl 5,.inl 5,.inl 5,.inr 1,.inr 1,.inr 20]),(-1,[.inl 5,.inl 5,.inl 5,.inr 1,.inr 4,.inr 20])],[(2,[.inr 29]),(2,[.inr 1,.inr 26]),(2,[.inr 11,.inr 20]),(-2,[.inl 1,.inr 6,.inr 20]),(-2,[.inl 1,.inr 14,.inr 16]),(2,[.inr 1,.inr 6,.inr 16]),(2,[.inl 5,.inr 11,.inr 16]),(-2,[.inr 1,.inr 10,.inr 16]),(2,[.inl 5,.inl 5,.inr 1,.inr 20])],[(-1,[.inr 26]),(-1,[.inr 1,.inr 20]),(-1,[.inr 6,.inr 16]),(-1,[.inl 1,.inl 5,.inr 20]),(1,[.inr 10,.inr 16]),(-1,[.inl 5,.inl 5,.inr 20]),(1,[.inl 1,.inl 5,.inr 1,.inr 14]),(-1,[.inl 1,.inl 5,.inr 4,.inr 14]),(-1,[.inl 5,.inr 1,.inr 1,.inr 6]),(-1,[.inl 5,.inl 5,.inr 1,.inr 11]),(1,[.inl 5,.inr 1,.inr 1,.inr 10]),(1,[.inl 5,.inr 1,.inr 4,.inr 6]),(1,[.inl 5,.inl 5,.inr 4,.inr 11]),(-1,[.inl 5,.inr 1,.inr 4,.inr 10])],[(1,[.inr 16]),(1,[.inl 1,.inr 14]),(-1,[.inr 1,.inr 6]),(-1,[.inl 5,.inr 11]),(1,[.inr 1,.inr 10])],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  ![[(1,[.inr 16,.inr 20]),(-1,[.inl 1,.inr 14,.inr 20]),(-1,[.inl 5,.inr 1,.inr 26]),(1,[.inl 5,.inr 4,.inr 26]),(1,[.inl 5,.inr 11,.inr 20]),(-1,[.inl 1,.inl 5,.inr 6,.inr 20]),(1,[.inl 1,.inl 5,.inr 10,.inr 20]),(-1,[.inl 5,.inl 5,.inl 5,.inr 1,.inr 20]),(1,[.inl 5,.inl 5,.inl 5,.inr 4,.inr 20])],[(-1,[.inr 26]),(-1,[.inr 1,.inr 20]),(-1,[.inr 6,.inr 16]),(-1,[.inl 1,.inl 5,.inr 20]),(1,[.inr 10,.inr 16]),(-1,[.inl 5,.inl 5,.inr 20]),(1,[.inl 1,.inl 5,.inr 1,.inr 14]),(-1,[.inl 1,.inl 5,.inr 4,.inr 14]),(-1,[.inl 5,.inr 1,.inr 1,.inr 6]),(-1,[.inl 5,.inl 5,.inr 1,.inr 11]),(1,[.inl 5,.inr 1,.inr 1,.inr 10]),(1,[.inl 5,.inr 1,.inr 4,.inr 6]),(1,[.inl 5,.inl 5,.inr 4,.inr 11]),(-1,[.inl 5,.inr 1,.inr 4,.inr 10])],[(2,[.inr 20]),(2,[.inl 5,.inr 1,.inr 6]),(-2,[.inl 5,.inr 1,.inr 10]),(-2,[.inl 5,.inr 4,.inr 6]),(2,[.inl 5,.inr 4,.inr 10])],[(1,[.inr 6]),(-1,[.inr 10]),(-1,[.inl 5,.inr 1]),(1,[.inl 5,.inr 4])],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
  ![[(-1,[.inr 26]),(1,[.inr 1,.inr 20]),(1,[.inl 1,.inl 5,.inr 20]),(-1,[.inl 5,.inl 5,.inr 20])],[(1,[.inr 16]),(1,[.inl 1,.inr 14]),(-1,[.inr 1,.inr 6]),(-1,[.inl 5,.inr 11]),(1,[.inr 1,.inr 10])],[(1,[.inr 6]),(-1,[.inr 10]),(-1,[.inl 5,.inr 1]),(1,[.inl 5,.inr 4])],[(-2,[])],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]

def shearT : J → Txt := ![[(1,[])],[(-1,[.inr 6]),(1,[.inr 10])],[(-1,[.inr 16])],[(-1,[.inr 26]),(-1,[.inr 6,.inr 16]),(1,[.inr 10,.inr 16]),(-1,[.inl 5,.inl 5,.inr 20])]]

end Seven67
end

section
namespace Seven67

def rowTest (j : J) (i : H) : Sp :=
  Sp.sum fun k => Sp.mul (Txt.act (Txt.code ∘ sliceT) (table i k)) (Txt.code (liftT j k))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem row_check : ∀ (j : J) (i : H), rowTest j i = Txt.code (remT j i) := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem lift_hom_check : ∀ (j : J) (i : H),
    Txt.okay (htU (low j)) (htU i) (liftT j i) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem shear_hom_check : ∀ j : J,
    Txt.okay (htU (low 0)) (htU (low j)) (shearT j) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem coord_hom_check : ∀ i : I,
    Txt.okay 0 (wt i) (coordT i) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem slice_hom_check : ∀ i : I,
    Txt.okay 0 (wt i) (sliceT i) = true := by decide +kernel

theorem lift_low_check : ∀ j k : J,
    liftT j (low k) = if j = k then [(1,[])] else [] := by decide +kernel

theorem lift_rows {R : Type} [CommRing R] (z : I → R) (j : J) (i : H) :
    (∑ k, mat (readF sliceT z) i k * Txt.read z (liftT j k)) = Txt.read z (remT j i) := by
  have h := congrArg (Sp.eval (chars z)) (row_check j i)
  simpa only [rowTest,Sp.eval_sum,Sp.eval_mul,Txt.eval_act_code,Txt.eval,mat,Matrix.of_apply] using h

end Seven67
end

section
namespace Seven67

/-- Polar matrix of the desired four-variable form. -/
def target {R : Type} [Mul R] [Sub R] [OfNat R 2] (F : I → R) : J → J → R :=
  let e := F (Sum.inr 6)
  let f := F (Sum.inr 16)
  let g := F (Sum.inr 26)
  let h := F (Sum.inr 20)
  let i := F (Sum.inr 29)
  ![![2 * i * h, i * e, h * f, e * f - g], ![i * e, 2 * i, g, f],
    ![h * f, g, 2 * h, e], ![e * f - g, f, e, 2]]

def shT (j k : J) : Txt :=
  if j = 0 then shearT k else if j = k then [(1,[])] else []

section
local instance : Mul Sp := ⟨Sp.mul⟩
local instance : Sub Sp := ⟨fun p q => Sp.add p (Sp.neg q)⟩
local instance : OfNat Sp 2 := ⟨Sp.c 2⟩

private theorem target_eval {R : Type} [CommRing R] (z : I → R) (j k : J) :
    Sp.eval (chars z) (target (Txt.code ∘ coordT) j k) = target (readF coordT z) j k := by
  have hm (p q : Sp) : Sp.eval (chars z) (p*q) =
      Sp.eval (chars z) p * Sp.eval (chars z) q := Sp.eval_mul _ p q
  have hs (p q : Sp) : Sp.eval (chars z) (p-q) =
      Sp.eval (chars z) p - Sp.eval (chars z) q := by
    change Sp.eval _ (Sp.add _ (Sp.neg _)) = _
    rw [Sp.eval_add,Sp.eval_neg,sub_eq_add_neg]
  have h2 : Sp.eval (chars z) 2 = 2 := by
    change Sp.eval _ (Sp.c 2) = _
    rw [Sp.eval_c]
    norm_num
  fin_cases j <;> fin_cases k <;> simp [target,readF,hm,hs,h2,Txt.eval]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private theorem shear_check : ∀ j k : J,
    (Sp.sum fun a : J => Sp.mul (Txt.code (shT j a))
      (Sp.sum fun b : J => Sp.mul (Txt.code (shT k b)) (Txt.code (remT b (low a))))) =
    Sp.neg (target (Txt.code ∘ coordT) j k) := by decide +kernel

theorem shear_eq {R : Type} [CommRing R] (z : I → R) (j k : J) :
    (∑ a : J, Txt.read z (shT j a) *
      ∑ b : J, Txt.read z (shT k b) * Txt.read z (remT b (low a))) =
    -target (readF coordT z) j k := by
  have e := congrArg (Sp.eval (chars z)) (shear_check j k)
  simpa only [Sp.eval_sum,Sp.eval_mul,Sp.eval_neg,Txt.eval,target_eval] using e

end

theorem target_form {R : Type} [CommRing R] (F : I → R) (y : J → R) :
    ∑ j : J, ∑ k : J, y j * y k * target F j k = 2 * form F y := by
  simp [Fin.sum_univ_succ,target,form]
  ring

end Seven67
end

section
namespace Seven67
variable {R A : Type} [CommRing R] [CommRing A]

def liftVec (z : I → R) (j : J) (i : H) := Txt.read z (liftT j i)

def core (z : I → R) (j : J) : H → R := lin (liftVec z) (fun k => Txt.read z (shT j k))

theorem core_low (z : I → R) (j i : J) :
    core z j (low i) = Txt.read z (shT j i) := by
  have h (k : J) : liftVec z k (low i) = if k = i then 1 else 0 := by
    unfold liftVec
    rw [lift_low_check]
    split <;> simp [Txt.read]
  simp [core,lin,h,ite_mul]

theorem core_dot (z : I → R) (j : J) (i : H) :
    dot (mat (readF sliceT z)) i (core z j) =
      ∑ k : J, Txt.read z (shT j k) * Txt.read z (remT k i) := by
  rw [core,dot_lin]
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (_ * ·) (lift_rows z k i)

private theorem rem_high : ∀ (j : J) (i : H), 4 ≤ i.val → remT j i = [] := by decide +kernel

theorem core_ortho (z : I → R) (j : J) (i : H) (hi : 4 ≤ i.val) :
    dot (mat (readF sliceT z)) i (core z j) = 0 := by
  rw [core_dot]
  simp [rem_high _ i hi,Txt.read]

theorem core_bil (z : I → R) (j k : J) :
    bil (mat (readF sliceT z)) (core z j) (core z k) = -target (readF coordT z) j k := by
  unfold bil
  rw [sum_low _ (fun i hi => by rw [core_ortho z k i hi,mul_zero])]
  simp only [core_low,core_dot]
  exact shear_eq z j k

theorem core_split [IsDomain R] [CharZero R] (z : I → R) :
    Split (mat (readF sliceT z)) (core z) (readF coordT z) := by
  constructor
  · intro j
    rw [core_low,shT]
    by_cases hj : j = 0
    · subst j
      rw [ite_eq_left rfl,show shearT 0 = [(1,[])] by rfl]
      simp [Txt.read]
    · simp [hj,Txt.read]
  · intro i j hij
    rw [core_low,shT]
    have hj : j ≠ 0 := (lt_of_le_of_lt (Fin.zero_le _) hij).ne'
    simp [hj,hij.ne',Txt.read]
  · exact core_ortho z
  · intro y
    apply mul_left_cancel₀ (show (2:R) ≠ 0 by norm_num)
    rw [double_q _ (mat_symm _) (mat_diag _),bil_lin,mul_neg,← target_form]
    simp only [core_bil,mul_neg,Finset.sum_neg_distrib]

theorem core_good (z : I → Pol A) (hz : ∀ i, hom wt (z i) 0 (wt i)) : Good (core z) := by
  intro j i
  apply hom.sum
  intro k
  apply hom.mul_shift (Txt.read_hom z hz _ (lift_hom_check k i))
  change hom wt (Txt.read z (shT j k)) _ _
  unfold shT
  by_cases hj : j = 0
  · subst j
    rw [ite_eq_left rfl]
    exact Txt.read_hom z hz _ (shear_hom_check k)
  · rw [ite_eq_right hj]
    by_cases hjk : j = k
    · subst j
      simpa [Txt.read] using hom.one (A := A) (htU (low k))
    · rw [ite_eq_right hjk]
      exact hom.zero _ _

end Seven67
end

section
namespace Seven67

set_option maxHeartbeats 5000000 in
private theorem step_0 : ∀ i j, Cell 0 i j := by decide +kernel

set_option maxHeartbeats 5000000 in
private theorem step_1 : ∀ i j, Cell 1 i j := by decide +kernel

set_option maxHeartbeats 5000000 in
private theorem step_2 : ∀ i j, Cell 2 i j := by decide +kernel

set_option maxHeartbeats 5000000 in
private theorem step_3 : ∀ i j, Cell 3 i j := by decide +kernel

set_option maxHeartbeats 5000000 in
private theorem step_4 : ∀ i j, Cell 4 i j := by decide +kernel

set_option maxHeartbeats 5000000 in
private theorem step_5 : ∀ i j, Cell 5 i j := by decide +kernel

set_option maxHeartbeats 5000000 in
private theorem step_6 : ∀ i j, Cell 6 i j := by decide +kernel

set_option maxHeartbeats 5000000 in
private theorem step_7 : ∀ i j, Cell 7 i j := by decide +kernel

set_option maxHeartbeats 5000000 in
private theorem step_8 : ∀ i j, Cell 8 i j := by decide +kernel

set_option maxHeartbeats 5000000 in
private theorem step_9 : ∀ i j, Cell 9 i j := by decide +kernel

set_option maxHeartbeats 5000000 in
private theorem step_10 : ∀ i j, Cell 10 i j := by decide +kernel

set_option maxHeartbeats 5000000 in
private theorem step_11 : ∀ i j, Cell 11 i j := by decide +kernel

set_option maxHeartbeats 5000000 in
private theorem step_12 : ∀ i j, Cell 12 i j := by decide +kernel

set_option maxHeartbeats 5000000 in
private theorem step_13 : ∀ i j, Cell 13 i j := by decide +kernel

set_option maxHeartbeats 5000000 in
private theorem step_14 : ∀ i j, Cell 14 i j := by decide +kernel

set_option maxHeartbeats 5000000 in
private theorem step_15 : ∀ i j, Cell 15 i j := by decide +kernel

set_option maxHeartbeats 5000000 in
private theorem step_16 : ∀ i j, Cell 16 i j := by decide +kernel

set_option maxHeartbeats 5000000 in
private theorem step_17 : ∀ i j, Cell 17 i j := by decide +kernel

set_option maxHeartbeats 5000000 in
private theorem step_18 : ∀ i j, Cell 18 i j := by decide +kernel

set_option maxHeartbeats 5000000 in
private theorem step_19 : ∀ i j, Cell 19 i j := by decide +kernel

set_option maxHeartbeats 5000000 in
private theorem step_20 : ∀ i j, Cell 20 i j := by decide +kernel

set_option maxHeartbeats 5000000 in
private theorem step_21 : ∀ i j, Cell 21 i j := by decide +kernel

set_option maxHeartbeats 5000000 in
private theorem step_22 : ∀ i j, Cell 22 i j := by decide +kernel

theorem step_all (r : Step) : ∀ i j, Cell r i j := by
  fin_cases r
  · exact step_0
  · exact step_1
  · exact step_2
  · exact step_3
  · exact step_4
  · exact step_5
  · exact step_6
  · exact step_7
  · exact step_8
  · exact step_9
  · exact step_10
  · exact step_11
  · exact step_12
  · exact step_13
  · exact step_14
  · exact step_15
  · exact step_16
  · exact step_17
  · exact step_18
  · exact step_19
  · exact step_20
  · exact step_21
  · exact step_22

end Seven67
end

section
namespace Seven67

variable {R : Type} [CommRing R]

theorem step_dot (z : I → R) (r : Step) (p : R) (i : H) (v : H → R) :
    dot (mat (act r z p)) i v = dot (mat z) i (stepVec r p v) +
      p * sgn r i * dot (mat z) (dest r i) (stepVec r p v) := by
  have he (a : H) : dot (mat z) a (stepVec r p v) =
      ∑ j, v j * (mat z a j + p * sgn r j * mat z a (dest r j)) := by
    rw [← step_test]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [he i,he (dest r i),Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [cell_correct z p r i j (step_all _ _ _)]
  ring

theorem step_bil (z : I → R) (r : Step) (p : R) (v w : H → R) :
    bil (mat (act r z p)) v w = bil (mat z) (stepVec r p v) (stepVec r p w) := by
  unfold bil
  rw [step_test]
  simp only [step_dot]

theorem step_q [IsDomain R] [CharZero R] (z : I → R) (r : Step) (p : R) (v : H → R) :
    q (mat (act r z p)) v = q (mat z) (stepVec r p v) := by
  apply mul_left_cancel₀ (show (2:R) ≠ 0 by norm_num)
  rw [double_q _ (mat_symm _) (mat_diag _),double_q _ (mat_symm _) (mat_diag _),step_bil]

theorem step_split [IsDomain R] [CharZero R] {z : I → R} {C : J → H → R} {F : I → R}
    (h : Split (mat z) C F) (r : Step) (p : R) :
    Split (mat (act r z p)) (move r p C) F := by
  constructor
  · intro j
    exact (move_low h r p j j le_rfl).trans (h.diag j)
  · intro i j hij
    exact (move_low h r p i j hij.le).trans (h.tri i j hij)
  · intro j i hi
    change dot _ _ (stepVec r (-p) _) = _
    have hz (a : H) (ha : 4 ≤ a.val) : dot (mat z) a (C j) = 0 := h.ortho j a ha
    rw [step_dot,step_twice,hz i hi,hz (dest r i) ((edge_data r i).2.1 hi)]
    ring
  · intro y
    rw [step_q,step_lin,h.red]

end Seven67
end

section
namespace Seven67

variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A]

set_option maxHeartbeats 5000000 in
private theorem act_ok : ∀ (r : Step) (i : I),
    Txt.okay (wt (sel r)) (wt i) (part1 r i) = true ∧
    Txt.okay (wt (sel r) + wt (sel r)) (wt i) (part2 r i) = true := by decide +kernel

private theorem add_act {p u v z : Pol A} {a b : ℕ}
    (hz : hom wt z 0 b) (hu : hom wt u a b) (hv : hom wt v (a+a) b)
    (hp : hom wt p 0 a) : hom wt (z + p*u + p^2*v) 0 b := by
  rw [pow_two,mul_comm p u,mul_comm (p*p) v]
  have he := hom.mul (a:=0) (c:=0) (b:=a) (d:=a) hp hp
  simp only [zero_add] at he
  have h1 : hom wt (u*p) 0 b := hom.mul_shift hu hp
  have h2 : hom wt (v*(p*p)) 0 b := hom.mul_shift hv he
  exact hom.add (hom.add hz h1) h2

theorem act_hom (r : Step) (z : I → Pol A) (p : Pol A)
    (hz : ∀ i, hom wt (z i) 0 (wt i)) (hp : hom wt p 0 (wt (sel r))) (i : I) :
    hom wt (act r z p i) 0 (wt i) := by
  exact add_act (hz i) (Txt.read_hom z hz _ (act_ok r i).1)
    (Txt.read_hom z hz _ (act_ok r i).2) hp

theorem walk_step (x : I → R) (rs : List Step) (r : Step) :
    walk x (rs ++ [r]) = act r (walk x rs) (x (sel r)) := by simp [walk]

theorem walk_hom (x : I → Pol A) (hx : ∀ i, hom wt (x i) 0 (wt i)) (rs : List Step) :
    ∀ i, hom wt (walk x rs i) 0 (wt i) := by
  induction rs using List.reverseRecOn with
  | nil => exact readF_hom _ x hx slice_hom_check
  | append_singleton rs r ih =>
    rw [walk_step]
    exact act_hom _ _ _ ih (hx _)

theorem walk_map (f : R →+* S) (x : I → R) (rs : List Step) :
    f ∘ walk x rs = walk (f ∘ x) rs := by
  induction rs using List.reverseRecOn with
  | nil => exact readF_map f sliceT x
  | append_singleton rs r ih =>
    rw [walk_step,walk_step,← ih]
    funext i
    simp only [act,Function.comp_apply,map_add,map_mul,map_pow,Txt.read_map]

theorem walk_split [IsDomain A] [CharZero A] (x : I → Pol A)
    (hx : ∀ i, hom wt (x i) 0 (wt i)) (rs : List Step) :
    ∃ C, Good C ∧ Split (mat (walk x rs)) C (readF coordT x) := by
  induction rs using List.reverseRecOn with
  | nil => exact ⟨core x, core_good x hx, core_split x⟩
  | append_singleton rs r ih =>
    obtain ⟨C,hc,h⟩ := ih
    rw [walk_step]
    exact ⟨move r (x (sel r)) C, move_good r _ (hx _) C hc, step_split h r _⟩

end Seven67
end

section
namespace Seven67
open MvPolynomial

variable {A : Type} [CommRing A]

private theorem par_bind (x : I → Pol A) :
    (fun i => bind₁ x (param X i)) = param x := by
  have he := walk_map (bind₁ x).toRingHom X order67
  rw [show (bind₁ x).toRingHom ∘ X = x from funext (bind₁_X_right x)] at he
  exact he

private theorem co_bind (x : I → Pol A) :
    (fun i => bind₁ x (readF coordT X i)) = readF coordT x := by
  have he := readF_map (bind₁ x).toRingHom coordT X
  rw [show (bind₁ x).toRingHom ∘ X = x from funext (bind₁_X_right x)] at he
  exact he

private theorem bind_cancel (p q x y : I → Pol A)
    (hpx : ∀ i, bind₁ x (p i) = X i)
    (hqy : ∀ i, bind₁ q (y i) = X i) (j : I) :
    bind₁ (fun i => bind₁ x (q i)) (bind₁ y (p j)) = X j := by
  rw [← bind₁_bind₁,bind₁_bind₁ y q,funext hqy,bind₁_X_left]
  exact hpx j

private theorem coordinates :
    ∃ x g : I → Pol A, (∀ i, hom wt (x i) 0 (wt i)) ∧ param x = X ∧
      ∀ i, bind₁ (readF coordT x) (g i) = X i ∧ bind₁ g (readF coordT x i) = X i ∧
        hom wt (readF coordT x i) 0 (wt i) := by
  obtain ⟨x,hx⟩ := inverse (A := A) wt wt_pos (param X) (walk_hom X hom.var order67) jac_param
  obtain ⟨y,hy⟩ := inverse (A := A) wt wt_pos (readF coordT X)
    (readF_hom coordT X hom.var coord_hom_check) jac_coord
  have hz : ∀ i, hom wt (x i) 0 (wt i) := fun i => (hx i).2.2
  refine ⟨x,fun i => bind₁ y (param X i),hz,?_,fun i => ⟨?_,?_,?_⟩⟩
  · exact (par_bind x).symm.trans (funext fun i => (hx i).2.1)
  · rw [← co_bind x]
    exact bind_cancel _ _ _ _ (fun i => (hx i).2.1) (fun i => (hy i).1) i
  · rw [← co_bind x]
    exact bind_cancel _ _ _ _ (fun i => (hy i).2.1) (fun i => (hx i).1) i
  · exact readF_hom coordT x hz coord_hom_check i

theorem integral (A : Type) [CommRing A] [IsDomain A] [CharZero A] :
    ∃ (F G : I → Pol A) (P : Matrix H H (Pol A)),
      IsUnit P.det ∧
      (∀ j : I, bind₁ F (G j) = X j ∧ bind₁ G (F j) = X j ∧ hom wt (F j) 0 (wt j)) ∧
      (∀ j k : H, hom wt (P j k) (htU k) (htU j)) ∧
      ∀ v : H → Pol A, q (mat X) (P.mulVec v) =
        q (mat X) (tail v) - form F (v ∘ low) := by
  obtain ⟨x,g,hx,hp,hf⟩ := coordinates (A := A)
  obtain ⟨C,hc,hs⟩ := walk_split x hx order67
  change Split (mat (param x)) C (readF coordT x) at hs
  rw [hp] at hs
  obtain ⟨P,hu,hw,he⟩ := assemble _ _ _ (mat_symm _) (mat_diag _) hs hc
  exact ⟨_,g,P,hu,hf,hw,he⟩

end Seven67
end

section
namespace Seven67

theorem standard (A : Type) [CommRing A] [IsDomain A] [CharZero A] :
    let R := Pol A
    let X : I → R := MvPolynomial.X
    let M := raw X
    let hom := Seven67.hom (A := A) wt
    let Q := fun v : Fin 32 → R =>
      ∑ j : Fin 32, ∑ k : Fin 32, if j < k then M j k * v j * v k else 0
    let B : Matrix (Fin 28) (Fin 28) R :=
      Matrix.of fun j k => M j.succ.succ.succ.succ k.succ.succ.succ.succ
    IsUnit B.det ∧
    ∃ (F G : I → R) (P : Matrix (Fin 32) (Fin 32) R) (a c : A),
      IsUnit a ∧ IsUnit P.det ∧
      (∀ j : I, MvPolynomial.bind₁ F (G j) = X j ∧
        MvPolynomial.bind₁ G (F j) = X j ∧ hom (F j) 0 (wt j)) ∧
      (∀ j k : Fin 32, hom (P j k) (ht (u k)) (ht (u j))) ∧
      ∀ v : Fin 32 → R,
        let x := v 0
        let y := v 1
        let z := v 2
        let w := v 3
        let e := F (Sum.inr 6)
        let f := F (Sum.inr 16)
        let g := F (Sum.inr 26)
        let h := F (Sum.inr 20)
        let i := F (Sum.inr 29)
        let D := 4 * i * h - i * e ^ 2 - h * f ^ 2 - g ^ 2 + g * e * f
        MvPolynomial.C a * Q (Matrix.mulVec P v) =
          MvPolynomial.C a * Q (fun j => if j.val < 4 then 0 else v j) +
          (w ^ 2 + e * z * w + f * y * w + g * y * z + h * z ^ 2 + i * y ^ 2 +
            x * (i * e * y + h * f * z + (e * f - g) * w) +
            x ^ 2 * (i * h + MvPolynomial.C c * D)) := by
  intro R X M hw Q B
  have hM : M = fun i j => mat X i j := funext fun i => funext fun j => raw_eq X i j
  have hQ : Q = q (mat X) := by unfold Q; rw [hM]; rfl
  constructor
  · unfold B
    rw [hM]
    exact block_unit X
  · obtain ⟨F,G,P,hu,hf,hp,he⟩ := integral A
    refine ⟨F,G,P,-1,0,isUnit_one.neg,hu,hf,hp,?_⟩
    intro v
    dsimp only
    rw [hQ, he, map_neg,map_one,map_zero,zero_mul,add_zero]
    change -1 * (q (mat X) (tail v) - form F (v ∘ low)) =
      -1 * q (mat X) (tail v) + form F (v ∘ low)
    ring

end Seven67
end
