import Conjectures.TriangleLogSaving.Rt01.LocalTest

namespace RTTrace
set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma pass1 : exam 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma pass10 : exam 10 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma pass25 : exam 25 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma pass28 : exam 28 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma pass32 : exam 32 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma pass36 : exam 36 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma pass47 : exam 47 = true := by decide +kernel

end RTTrace
