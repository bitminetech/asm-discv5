import ImportedProofs.Secp256k1Sign.InitObserveRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary wrapperObservations scalarTrace scalar_observations)
open Discv5.Reseed.RISCV64 (fetchGranules)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxHeartbeats 6500000
set_option maxRecDepth 46000

def observations (l : LinkLayout) (j : Journey) (a : Config) :=
  (path (route a)).flatMap (observedBlock l j a)

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel}
    {s t : CPU} {a b : Config} {j k : Journey} {xs ys : ChildTrace}

theorem Recorded.observations_public (left : Recorded g label s a j xs)
    (right : Recorded g label t b k ys)
    (ha : Resources g label s a) (hb : Resources g label t b)
    (pub : Public a b) :
    observations p.link j a = observations p.link k b := by
  rw [observations,observations,route_public pub,List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro block member
  have ha' : block ∈ path (route a) := by rw [route_public pub];exact member
  exact (left.located ha ha').local_events (right.located hb member) pub

end Discv5.Init.RISCV64
