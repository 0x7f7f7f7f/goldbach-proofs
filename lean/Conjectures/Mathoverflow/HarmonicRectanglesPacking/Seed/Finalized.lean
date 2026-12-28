import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Range0
import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Range1
import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Range2

namespace ReciprocalSeed.Bridge.InitialData
open StairVolumes
noncomputable section

theorem state0 : axis.gauge.Tracks dataWord Cubic.size Cubic.size Gauge.fresh :=
  axis.gauge.beginAt dataWord Cubic.size

theorem state1 : axis.gauge.Tracks dataWord Cubic.size 129024 meter1 :=
  Gauge.track (d:=11) (i:=129024) state0 block1

theorem state2 : axis.gauge.Tracks dataWord Cubic.size 126976 meter2 :=
  Gauge.track (d:=11) (i:=126976) state1 block2

theorem state3 : axis.gauge.Tracks dataWord Cubic.size 124928 meter3 :=
  Gauge.track (d:=11) (i:=124928) state2 block3

theorem state4 : axis.gauge.Tracks dataWord Cubic.size 122880 meter4 :=
  Gauge.track (d:=11) (i:=122880) state3 block4

theorem state5 : axis.gauge.Tracks dataWord Cubic.size 120832 meter5 :=
  Gauge.track (d:=11) (i:=120832) state4 block5

theorem state6 : axis.gauge.Tracks dataWord Cubic.size 118784 meter6 :=
  Gauge.track (d:=11) (i:=118784) state5 block6

theorem state7 : axis.gauge.Tracks dataWord Cubic.size 116736 meter7 :=
  Gauge.track (d:=11) (i:=116736) state6 block7

theorem state8 : axis.gauge.Tracks dataWord Cubic.size 114688 meter8 :=
  Gauge.track (d:=11) (i:=114688) state7 block8

theorem state9 : axis.gauge.Tracks dataWord Cubic.size 112640 meter9 :=
  Gauge.track (d:=11) (i:=112640) state8 block9

theorem state10 : axis.gauge.Tracks dataWord Cubic.size 110592 meter10 :=
  Gauge.track (d:=11) (i:=110592) state9 block10

theorem state11 : axis.gauge.Tracks dataWord Cubic.size 108544 meter11 :=
  Gauge.track (d:=11) (i:=108544) state10 block11

theorem state12 : axis.gauge.Tracks dataWord Cubic.size 106496 meter12 :=
  Gauge.track (d:=11) (i:=106496) state11 block12

theorem state13 : axis.gauge.Tracks dataWord Cubic.size 104448 meter13 :=
  Gauge.track (d:=11) (i:=104448) state12 block13

theorem state14 : axis.gauge.Tracks dataWord Cubic.size 102400 meter14 :=
  Gauge.track (d:=11) (i:=102400) state13 block14

theorem state15 : axis.gauge.Tracks dataWord Cubic.size 100352 meter15 :=
  Gauge.track (d:=11) (i:=100352) state14 block15

theorem state16 : axis.gauge.Tracks dataWord Cubic.size 98304 meter16 :=
  Gauge.track (d:=11) (i:=98304) state15 block16

theorem state17 : axis.gauge.Tracks dataWord Cubic.size 96256 meter17 :=
  Gauge.track (d:=11) (i:=96256) state16 block17

theorem state18 : axis.gauge.Tracks dataWord Cubic.size 94208 meter18 :=
  Gauge.track (d:=11) (i:=94208) state17 block18

theorem state19 : axis.gauge.Tracks dataWord Cubic.size 92160 meter19 :=
  Gauge.track (d:=11) (i:=92160) state18 block19

theorem state20 : axis.gauge.Tracks dataWord Cubic.size 90112 meter20 :=
  Gauge.track (d:=11) (i:=90112) state19 block20

theorem state21 : axis.gauge.Tracks dataWord Cubic.size 88064 meter21 :=
  Gauge.track (d:=11) (i:=88064) state20 block21

theorem state22 : axis.gauge.Tracks dataWord Cubic.size 86016 meter22 :=
  Gauge.track (d:=11) (i:=86016) state21 block22

theorem state23 : axis.gauge.Tracks dataWord Cubic.size 83968 meter23 :=
  Gauge.track (d:=11) (i:=83968) state22 block23

theorem state24 : axis.gauge.Tracks dataWord Cubic.size 81920 meter24 :=
  Gauge.track (d:=11) (i:=81920) state23 block24

theorem state25 : axis.gauge.Tracks dataWord Cubic.size 79872 meter25 :=
  Gauge.track (d:=11) (i:=79872) state24 block25

theorem state26 : axis.gauge.Tracks dataWord Cubic.size 77824 meter26 :=
  Gauge.track (d:=11) (i:=77824) state25 block26

theorem state27 : axis.gauge.Tracks dataWord Cubic.size 75776 meter27 :=
  Gauge.track (d:=11) (i:=75776) state26 block27

theorem state28 : axis.gauge.Tracks dataWord Cubic.size 73728 meter28 :=
  Gauge.track (d:=11) (i:=73728) state27 block28

theorem state29 : axis.gauge.Tracks dataWord Cubic.size 71680 meter29 :=
  Gauge.track (d:=11) (i:=71680) state28 block29

theorem state30 : axis.gauge.Tracks dataWord Cubic.size 69632 meter30 :=
  Gauge.track (d:=11) (i:=69632) state29 block30

theorem state31 : axis.gauge.Tracks dataWord Cubic.size 67584 meter31 :=
  Gauge.track (d:=11) (i:=67584) state30 block31

theorem state32 : axis.gauge.Tracks dataWord Cubic.size 65536 meter32 :=
  Gauge.track (d:=11) (i:=65536) state31 block32

theorem state33 : axis.gauge.Tracks dataWord Cubic.size 63488 meter33 :=
  Gauge.track (d:=11) (i:=63488) state32 block33

theorem state34 : axis.gauge.Tracks dataWord Cubic.size 61440 meter34 :=
  Gauge.track (d:=11) (i:=61440) state33 block34

theorem state35 : axis.gauge.Tracks dataWord Cubic.size 59392 meter35 :=
  Gauge.track (d:=11) (i:=59392) state34 block35

theorem state36 : axis.gauge.Tracks dataWord Cubic.size 57344 meter36 :=
  Gauge.track (d:=11) (i:=57344) state35 block36

theorem state37 : axis.gauge.Tracks dataWord Cubic.size 55296 meter37 :=
  Gauge.track (d:=11) (i:=55296) state36 block37

theorem state38 : axis.gauge.Tracks dataWord Cubic.size 53248 meter38 :=
  Gauge.track (d:=11) (i:=53248) state37 block38

theorem state39 : axis.gauge.Tracks dataWord Cubic.size 51200 meter39 :=
  Gauge.track (d:=11) (i:=51200) state38 block39

theorem state40 : axis.gauge.Tracks dataWord Cubic.size 49152 meter40 :=
  Gauge.track (d:=11) (i:=49152) state39 block40

theorem state41 : axis.gauge.Tracks dataWord Cubic.size 47104 meter41 :=
  Gauge.track (d:=11) (i:=47104) state40 block41

theorem state42 : axis.gauge.Tracks dataWord Cubic.size 45056 meter42 :=
  Gauge.track (d:=11) (i:=45056) state41 block42

theorem state43 : axis.gauge.Tracks dataWord Cubic.size 43008 meter43 :=
  Gauge.track (d:=11) (i:=43008) state42 block43

theorem state44 : axis.gauge.Tracks dataWord Cubic.size 40960 meter44 :=
  Gauge.track (d:=11) (i:=40960) state43 block44

theorem state45 : axis.gauge.Tracks dataWord Cubic.size 38912 meter45 :=
  Gauge.track (d:=11) (i:=38912) state44 block45

theorem state46 : axis.gauge.Tracks dataWord Cubic.size 36864 meter46 :=
  Gauge.track (d:=11) (i:=36864) state45 block46

theorem state47 : axis.gauge.Tracks dataWord Cubic.size 34816 meter47 :=
  Gauge.track (d:=11) (i:=34816) state46 block47

theorem state48 : axis.gauge.Tracks dataWord Cubic.size 32768 meter48 :=
  Gauge.track (d:=11) (i:=32768) state47 block48

theorem state49 : axis.gauge.Tracks dataWord Cubic.size 30720 meter49 :=
  Gauge.track (d:=11) (i:=30720) state48 block49

theorem state50 : axis.gauge.Tracks dataWord Cubic.size 28672 meter50 :=
  Gauge.track (d:=11) (i:=28672) state49 block50

theorem state51 : axis.gauge.Tracks dataWord Cubic.size 26624 meter51 :=
  Gauge.track (d:=11) (i:=26624) state50 block51

theorem state52 : axis.gauge.Tracks dataWord Cubic.size 24576 meter52 :=
  Gauge.track (d:=11) (i:=24576) state51 block52

theorem state53 : axis.gauge.Tracks dataWord Cubic.size 22528 meter53 :=
  Gauge.track (d:=11) (i:=22528) state52 block53

theorem state54 : axis.gauge.Tracks dataWord Cubic.size 20480 meter54 :=
  Gauge.track (d:=11) (i:=20480) state53 block54

theorem state55 : axis.gauge.Tracks dataWord Cubic.size 18432 meter55 :=
  Gauge.track (d:=11) (i:=18432) state54 block55

theorem state56 : axis.gauge.Tracks dataWord Cubic.size 16384 meter56 :=
  Gauge.track (d:=11) (i:=16384) state55 block56

theorem state57 : axis.gauge.Tracks dataWord Cubic.size 14336 meter57 :=
  Gauge.track (d:=11) (i:=14336) state56 block57

theorem state58 : axis.gauge.Tracks dataWord Cubic.size 12288 meter58 :=
  Gauge.track (d:=11) (i:=12288) state57 block58

theorem state59 : axis.gauge.Tracks dataWord Cubic.size 10240 meter59 :=
  Gauge.track (d:=11) (i:=10240) state58 block59

theorem state60 : axis.gauge.Tracks dataWord Cubic.size 8192 meter60 :=
  Gauge.track (d:=11) (i:=8192) state59 block60

theorem state61 : axis.gauge.Tracks dataWord Cubic.size 6144 meter61 :=
  Gauge.track (d:=11) (i:=6144) state60 block61

theorem state62 : axis.gauge.Tracks dataWord Cubic.size 4096 meter62 :=
  Gauge.track (d:=11) (i:=4096) state61 block62

theorem state63 : axis.gauge.Tracks dataWord Cubic.size 2048 meter63 :=
  Gauge.track (d:=11) (i:=2048) state62 block63

theorem state64 : axis.gauge.Tracks dataWord Cubic.size 0 meter64 :=
  Gauge.track (d:=11) (i:=0) state63 block64

theorem accepted : axis.Assessed certificate.value :=
  ⟨certified,safe,recovered,_,state64⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
theorem seedProof : ReadySeed :=
  Tape.Folder.result (start:=0) (gs:=marks) route certificate prepared capacity
    firstLabel lastLabel numbered reserve interior accepted

end
end ReciprocalSeed.Bridge.InitialData

namespace ReciprocalSeed.Bridge

theorem seed_ready : ReadySeed := InitialData.seedProof

end ReciprocalSeed.Bridge
