import ImportedProofs.Discv5SendMessage.Schedule
import ImportedProofs.Discv5SendMessage.X86_64Local
import ImportedProofs.Discv5SendMessage.X86_64Resident

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}


open Discv5.NodeAdd.X86_64 (Access)

structure Binding where
  sha : Address
  disp : UInt32
  auth : Crypto.Baseline.Authority
  copy : Copy.X86_64.Grants
  lookup : SessionFind.X86_64.Authority
  send : SendPacket.X86_64.Grants
  encoder : PacketEncode.X86_64.Children
  calls : PacketEncode.X86_64.CallWords

structure Context (l : Layout) (i : Input) (code : Address → Prop) where
  base : Address
  stop : Address
  bind : Binding
  peer : PacketEncode.X86_64.Peer (PacketEncode.packetScope (l.encoder (selected i) 0) l.frame (encoderLoan l code))
  tick : Nat

inductive Event where
  | body (trace : List Access)
  | random (trace : List Crypto.X86_64.Event)
  | copy (trace : List Copy.X86_64.Observation)
  | find (trace : List SessionFind.X86_64.Access)
  | storeBE (trace : List StoreBE.X86_64.Observation)
  | encode (trace : PacketEncode.X86_64.Observation)
  | send (trace : SendPacket.X86_64.Transcript)

/-- Each block starts at the exact machine state left by its predecessor.
    Call entries are checked at these intermediate states. -/
inductive Step (c : Context l i code) : Block → Cpu → Event → Cpu → Prop where
  | body {s t trace n} (run : Replay c.base c.stop s trace t)
      (length : trace.length = n) : Step c (.body n) s (.body trace) t
  | random {s t trace}
      (entry : Random.X86_64.Entry (childPC c.base .random) c.bind.sha c.bind.disp s c.bind.auth)
      (run : Random.X86_64.Completed (childPC c.base .random) c.bind.sha c.bind.disp c.bind.auth s t trace) :
      Step c .random s (.random trace) t
  | copy {s t trace}
      (entry : Copy.X86_64.Entry c.bind.copy s)
      (run : Copy.X86_64.Completed s t trace) :
      Step c .copy s (.copy trace) t
  | find {s t trace}
      (entry : SessionFind.X86_64.Entry c.bind.lookup s)
      (run : SessionFind.X86_64.Completed s t trace) :
      Step c .find s (.find trace) t
  | storeBE {s t trace}
      (entry : StoreBE.X86_64.Entry (childPC c.base .storeBE) s)
      (run : StoreBE.X86_64.Call (childPC c.base .storeBE) s t trace) :
      Step c .storeBE s (.storeBE trace) t
  | encode {s t trace}
      (entry : PacketEncode.X86_64.Entry c.bind.encoder c.bind.calls c.bind.copy c.bind.auth
        (l.encoder (selected i) 0) l.frame (packet i (material i)) (encoderLoan l code) s)
      (run : PacketEncode.X86_64.Execution c.bind.encoder c.bind.calls c.bind.copy c.bind.auth
        (l.encoder (selected i) 0) l.frame (packet i (material i)) (encoderLoan l code) c.peer c.tick s trace t) :
      Step c .encode s (.encode (trace.observe l.frame (PacketEncode.X86_64.checkTrace
        (l.encoder (selected i) 0) s (packet i (material i))))) t
  | send {s t trace}
      (entry : SendPacket.X86_64.Entry c.bind.send i.capacity s)
      (run : SendPacket.X86_64.Completed s t trace) :
      Step c .send s (.send trace) t

abbrev Execution (c : Context l i code) :=
  Chain (Step c) (schedule l.isa i)

end Discv5.SendMessage.X86_64
