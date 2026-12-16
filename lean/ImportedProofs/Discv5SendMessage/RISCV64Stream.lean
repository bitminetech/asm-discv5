import ImportedProofs.Discv5SendMessage.Schedule
import ImportedProofs.Discv5SendMessage.RISCV64Local
import ImportedProofs.Discv5SendMessage.RISCV64Resident

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine} {j : Nat} {code : Address → Prop}


open Discv5.Bucket.RISCV64 (Access)

open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.PacketEncode.RISCV64 (seqPlacement)

structure Binding where
  linked : Hash.RISCV64.LinkedImage
  copy : Copy.RISCV64.Placement
  encoder : PacketEncode.RISCV64.LinkedImage

structure Context (p : Placement) (l : Layout) (i : Input) (code : Address → Prop) where
  base : Address
  stop : Address
  bind : Binding
  peer : Nat → Option (Reseed.RISCV64.PeerWrite (PacketEncode.RISCV64.translation p
      (PacketEncode.packetScope (l.encoder (selected i) 0) l.frame (encoderLoan l code)).protected
      (PacketEncode.packetScope (l.encoder (selected i) 0) l.frame (encoderLoan l code)).exclusive) p.ordinary)
  tick : Nat

inductive Event where
  | body (trace : List Access)
  | random (count : Nat) (trace : List Crypto.RISCV64.Access)
  | copy (trace : List Copy.RISCV64.Access)
  | find (trace : List SessionFind.RISCV64.Access)
  | storeBE (trace : List StoreBE.RISCV64.Access)
  | encode (trace : PacketEncode.RISCV64.Observation)
  | send (trace : SendPacket.RISCV64.Transcript)

/-- Each block starts at the exact machine state left by its predecessor.
    Call entries are checked at these intermediate states. -/
inductive Step (c : Context p l i code) : Block → Machine → Event → Machine → Prop where
  | body {s t trace n} (run : BodyReplay c.base c.stop s trace t)
      (length : trace.length = n) : Step c (.body n) s (.body trace) t
  | random {s t trace cpu}
      (entry : Random.RISCV64.Boundary (drawView p l code c.bind.linked cpu) p.ordinary
        c.bind.copy c.bind.linked cpu s)
      (run : Random.RISCV64.ExactRun (drawView p l code c.bind.linked cpu) p.ordinary
        c.bind.copy c.bind.linked cpu s (List.replicate (Random.RISCV64.ticks c.bind.linked cpu) none) trace t)
      (path : Scheduled (drawView p l code c.bind.linked cpu) p.ordinary s
        (List.replicate (Random.RISCV64.ticks c.bind.linked cpu) none) t) :
      Step c .random s (.random (Random.RISCV64.ticks c.bind.linked cpu) trace) t
  | copy {s t trace}
      (entry : Copy.RISCV64.Entry (copyPlacement p) (childPC c.base .copy) s)
      (run : Copy.RISCV64.Call (childPC c.base .copy) s t trace) :
      Step c .copy s (.copy trace) t
  | find {s t trace}
      (entry : SessionFind.RISCV64.Entry p s (childPC c.base .find))
      (run : SessionFind.RISCV64.Completed (childPC c.base .find) s t trace) :
      Step c .find s (.find trace) t
  | storeBE {s t trace}
      (entry : StoreBE.RISCV64.Entry (seqPlacement p) (childPC c.base .storeBE) s)
      (run : StoreBE.RISCV64.Call (childPC c.base .storeBE) s t trace) :
      Step c .storeBE s (.storeBE trace) t
  | encode {s t trace}
      (entry : PacketEncode.RISCV64.Entry c.bind.encoder p (childPC c.base .encode)
        (l.encoder (selected i) 0) l.frame (packet i (material i)) (encoderLoan l code) s)
      (run : PacketEncode.RISCV64.Execution c.bind.encoder p (childPC c.base .encode)
        (l.encoder (selected i) 0) l.frame (packet i (material i)) (encoderLoan l code) c.peer c.tick s trace t) :
      Step c .encode s (.encode (trace.observe (PacketEncode.RISCV64.checkTrace
        c.bind.encoder p (childPC c.base .encode) (l.encoder (selected i) 0) s (packet i (material i))))) t
  | send {s t trace}
      (entry : SendPacket.RISCV64.Entry p i.capacity s (childPC c.base .send))
      (run : SendPacket.RISCV64.Completed (childPC c.base .send) s t trace) :
      Step c .send s (.send trace) t

abbrev Execution (c : Context p l i code) :=
  Chain (Step c) (schedule l.isa i)

end Discv5.SendMessage.RISCV64
