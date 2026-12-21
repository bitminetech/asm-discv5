import ImportedProofs.Secp256k1Sign.InitObserveARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameEnterEvents frameReturnEvents
  save_code_events restore_code_events saveCode enteredState enter_code)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.P256.ModPow.ARM64 (address)
open Discv5.Baseline (Address)
open Discv5.RecordBuild.ARM64 (observation read_word)
open Discv5.RecordChange.ARM64 (linear event_cons)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)

set_option maxRecDepth 41000
set_option maxHeartbeats 3500000


def observations (l : LinkLayout) (j : Journey) (a : Config) :=
  (path (route a)).flatMap (observedBlock l j)

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel}
    {s t : State} {a b : Config} {j k : Journey} {xs ys : ChildTrace}

theorem Recorded.events_eq (run : Recorded g label s a j xs)
    (access : Resources g label s a) :
    observations p.link j a =
      (path (route a)).flatMap (events p.link f (s.readReg64 .lr) (keyStatus a) (code a)) := by
  rw [observations,List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro block member
  exact (run.located access member).local_events

theorem Recorded.observations_public (left : Recorded g label s a j xs)
    (right : Recorded g label t b k ys)
    (ha : Resources g label s a) (hb : Resources g label t b)
    (pub : Public a b) (back : s.readReg64 .lr = t.readReg64 .lr) :
    observations p.link j a = observations p.link k b := by
  rw [left.events_eq ha,right.events_eq hb,back,route_public pub,pub.codes.1,pub.codes.2]

end Discv5.Init.ARM64
