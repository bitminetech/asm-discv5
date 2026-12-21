import ImportedProofs.Secp256k1Sign.InitObserveX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_enter_execution move move_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (DataAccess)
open Discv5.RecordBuild.X86_64 (parent_append)

set_option maxRecDepth 42000
set_option maxHeartbeats 5000000

def observations (l : LinkLayout) (j : Journey) (a : Config) :=
  (path (route a)).flatMap (observedBlock l j)

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel}
    {s t : Cpu} {a b : Config} {j k : Journey} {xs ys : ChildTrace}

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
  exact (left.located ha ha').local_events (right.located hb member)

end Discv5.Init.X86_64
