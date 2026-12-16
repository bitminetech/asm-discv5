import ImportedProofs.Discv5SendMessage.Schedule
import ImportedProofs.Discv5SendMessage.ARM64Local
import ImportedProofs.Discv5SendMessage.ARM64Resident

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}


open Discv5.Bucket.ARM64 (Access)

structure Binding where
  sha : Address
  copy : Address
  draw : Random.ARM64.BranchWords
  encoder : PacketEncode.ARM64.Children
  calls : PacketEncode.ARM64.CallWords

structure Context (l : Layout) (i : Input) (code : Address → Prop) where
  base : Address
  stop : Address
  bind : Binding
  peer : PacketEncode.ARM64.Peer (PacketEncode.packetScope (l.encoder (selected i) 0) l.frame (encoderLoan l code))
  tick : Nat

inductive Event where
  | body (trace : List Access)
  | random (trace : List Crypto.ARM64.Imported.InstructionObservation)
  | copy (trace : List Copy.ARM64.Observation)
  | find (trace : List SessionFind.ARM64.Access)
  | storeBE (trace : List StoreBE.ARM64.Observation)
  | encode (trace : PacketEncode.ARM64.Observation)
  | send (trace : SendPacket.ARM64.Transcript)

/-- Each block starts at the exact machine state left by its predecessor.
    Call entries are checked at these intermediate states. -/
inductive Step (c : Context l i code) : Block → State → Event → State → Prop where
  | body {s t trace n} (run : Replay c.base c.stop s trace t)
      (length : trace.length = n) : Step c (.body n) s (.body trace) t
  | random {s t trace}
      (entry : Random.ARM64.Entry (childPC c.base .random) c.bind.sha c.bind.copy c.bind.draw s)
      (run : Random.ARM64.Completed (childPC c.base .random) c.bind.sha c.bind.copy c.bind.draw s t trace) :
      Step c .random s (.random trace) t
  | copy {s t trace}
      (entry : Copy.ARM64.Entry s)
      (run : Copy.ARM64.Completed s t trace) :
      Step c .copy s (.copy trace) t
  | find {s t trace}
      (entry : SessionFind.ARM64.Entry s)
      (run : SessionFind.ARM64.Completed s t trace) :
      Step c .find s (.find trace) t
  | storeBE {s t trace}
      (entry : StoreBE.ARM64.Entry (childPC c.base .storeBE) s)
      (run : StoreBE.ARM64.Call (childPC c.base .storeBE) s t 23 trace) :
      Step c .storeBE s (.storeBE trace) t
  | encode {s t trace}
      (entry : PacketEncode.ARM64.Entry c.bind.encoder c.bind.calls
        (l.encoder (selected i) 0) l.frame (packet i (material i)) (encoderLoan l code) s)
      (run : PacketEncode.ARM64.Execution c.bind.encoder c.bind.calls
        (l.encoder (selected i) 0) l.frame (packet i (material i)) (encoderLoan l code) c.peer c.tick s trace t) :
      Step c .encode s (.encode (trace.observe (PacketEncode.ARM64.checkTrace
        c.bind.encoder (l.encoder (selected i) 0) s (packet i (material i))))) t
  | send {s t trace}
      (entry : SendPacket.ARM64.Entry i.capacity s)
      (run : SendPacket.ARM64.Completed s t trace) :
      Step c .send s (.send trace) t

abbrev Execution (c : Context l i code) :=
  Chain (Step c) (schedule l.isa i)

end Discv5.SendMessage.ARM64
