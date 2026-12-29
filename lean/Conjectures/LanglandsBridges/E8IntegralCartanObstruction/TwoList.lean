import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Common

noncomputable section
open scoped Classical
namespace EIC

def highA : L := ![5,2,4,2,4,3,2,1]
def highB : L := ![5,3,3,2,4,3,2,1]
def pivot : L := ![2,1,1,1,2,2,2,1]

def twos : List L :=
  [![4,2,3,2,3,2,1,0], ![4,2,3,2,3,2,1,1], ![4,2,3,2,3,2,2,1],
   ![4,2,3,2,3,3,2,1], ![4,2,3,2,4,3,2,1], ![5,2,3,2,4,3,2,1],
   ![5,2,4,2,4,3,2,1], ![5,3,3,2,4,3,2,1], ![5,3,4,2,4,3,2,1],
   ![6,3,4,2,4,3,2,1], ![6,3,4,2,5,3,2,1], ![6,3,4,2,5,4,2,1],
   ![6,3,4,2,5,4,3,1], ![6,3,4,2,5,4,3,2]]

end EIC
