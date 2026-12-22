import ImportedProofs.Secp256k1Sign.DatagramWalk
import ImportedProofs.Secp256k1Sign.DatagramChecksARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Copy.ARM64 (Completed Entry)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Discv5.PacketDecode.ARM64 (stackBuffer)
open Crypto.Baseline (Region)

set_option maxHeartbeats 6200000
set_option maxRecDepth 54000
attribute [local irreducible] runDecoded Memory.read8 Memory.read64 dispatch normalized

variable {l : LinkLayout} {b : Buffers} {i : Input} {s t u : State}
  {xs ys : List Copy.ARM64.Observation}


variable {d : Decoder} {v : State}
  {a : Landing d l s.pc (s.sp-96) b i (toDecoder l u)}
  {env : a.entry.call.Environment} {tick : Nat} {events : List InstructionObservation}

variable {q : Ticket l d b i s}

def Through.blocks (a : Through q) :=
  beforeCall (familyWord a.t) (a.v.readReg64 .x0) (flag (checkResult l a.v)) (nextBlock i)

theorem Through.path (a : Through q) :
    a.blocks ++ afterCall (route i).destination = OnDatagram.path (route i) := by
  have front := a.front.copies.fields a.front.rights.live a.front.rights.read
  have next := a.decode.fields a.front.rights.next
  exact branch_path front.family next.code next.dest

theorem Through.cost (a : Through q) :
    (a.blocks.flatMap (block l)).length +
      ((afterCall (route i).destination).flatMap (block l)).length ≤ 61 := by
  rw [← List.length_append,← List.flatMap_append,a.path]
  exact path_bound l (route i)

theorem Through.count (a : Through q) :
    a.localEvents.length = (a.blocks.flatMap (block l)).length := by
  simp only [localEvents,entryTrace,frontEvents,dispatchTrace,routeEvents,lastEvents,blocks,beforeCall]
  by_cases family : familyWord a.t = 4#64 <;> by_cases ok : (a.v.readReg64 .x0) = 0 <;>
    by_cases first : (flag (checkResult l a.v)) = 0 <;>
    simp only [family,ok,first,↓reduceIte,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.length_append,List.length_nil,Crypto.HMACSHA256.ARM64.decodedEvents_length] <;> omega

theorem exit_count (l : LinkLayout) (h : Handler) (t : Arm64.State) :
    (exitTrace l h t).length = ((afterCall (some h)).flatMap (block l)).length := by
  cases h <;> simp only [exitTrace,tailEvents,afterCall,List.flatMap_cons,List.flatMap_nil,
    List.length_append,List.length_nil,Crypto.HMACSHA256.ARM64.decodedEvents_length] <;> omega

end Discv5.OnDatagram.ARM64
