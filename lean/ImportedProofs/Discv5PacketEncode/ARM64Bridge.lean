import ImportedProofs.Discv5PacketEncode.ARM64CipherFetch
import ImportedProofs.Discv5PacketEncode.ARM64RaceFree
import ImportedProofs.Discv5PacketEncode.ARM64Timing

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (stack slot)


section
open Crypto.AES128CTR.ARM64
open Crypto.Baseline (CallAccess)

def MaskContract : Prop :=
  ∀ {base : Address} {l : Layout} {i : Input} {a : Authdata} (call : WrapperInvocation base)
    (env : wrapperSpecification.Environment call)
    (_args : MaskArguments call i a) (_sizes : Buffers l i a),
    ∃ (out : Arm64.State) (events : List wrapperSpecification.Event), wrapperSpecification.scheduled call env events out ∧
      events.length ≤ wrapperSpecification.stepBound call ∧
      wrapperSpecification.result call out ∧
      (∀ event ∈ events, ∀ access ∈ wrapperSpecification.accesses event, CallAccess call.scope access) ∧
      out.readReg64 .x0 = 0#64 ∧ EncodedByteList out.mem (call.cpu.readReg64 .x3) (maskList i a)

def MaskTiming : Prop :=
  ∀ {base link : Address} {l : Layout} {f : Discv5.PacketEncode.Frame}
    {i j : Input} {a b : Authdata} {u v : WrapperInvocation base}
    (_left : MaskSite l f link u.cpu) (_right : MaskSite l f link v.cpu)
    (_one : MaskArguments u i a) (_two : MaskArguments v j b)
    (_extents : u.inputExtent = v.inputExtent ∧ u.outputExtent = v.outputExtent)
    (_sizes : Buffers l i a) (_other : Buffers l j b)
    (_header : (clear i a).size = (clear j b).size)
    (envU : wrapperSpecification.Environment u) (envV : wrapperSpecification.Environment v)
    (profile : wrapperSpecification.Profile base),
    ∃ outU outV events cost,
      wrapperSpecification.costed u envU profile events outU cost ∧
      wrapperSpecification.costed v envV profile events outV cost

end

section
open Crypto.AES128GCMAE.ARM64
open Crypto.Baseline (CallAccess)

def SealContract : Prop :=
  ∀ {base : Address} {l : Layout} {i : Input} {a : Authdata} (call : Invocation base)
    (env : specification.Environment call)
    (_args : SealArguments call l i a) (_sizes : Buffers l i a) (_payloadPresent : i.flag ≠ 1),
    ∃ (out : Arm64.State) (events : List specification.Event), specification.scheduled call env events out ∧
      events.length ≤ specification.stepBound call ∧
      specification.result call out ∧
      (∀ event ∈ events, ∀ access ∈ specification.accesses event, CallAccess call.scope access) ∧
      out.readReg64 .x0 = 0#64 ∧
      EncodedByteList out.mem (outputBuffer call.cpu call.outputExtent).base (cipherList i a)

def SealTiming : Prop :=
  ∀ {base link : Address} {l : Layout} {f : Discv5.PacketEncode.Frame}
    {i j : Input} {a b : Authdata} {u v : Invocation base}
    (_left : SealSite l f link u.cpu) (_right : SealSite l f link v.cpu)
    (_one : SealArguments u l i a) (_two : SealArguments v l j b)
    (_body : i.message.size = j.message.size)
    (_header : (clear i a).size = (clear j b).size)
    (envU : specification.Environment u) (envV : specification.Environment v)
    (profile : specification.Profile base),
    ∃ outU outV events cost,
      specification.costed u envU profile events outU cost ∧
      specification.costed v envV profile events outV cost

end

def MaskSetup : Prop :=
  ∀ base p calls (l : Layout) (f : Discv5.PacketEncode.Frame)
    (i i' : Input) (a a' : Authdata) (text : Address → Prop)
    (peer peer' : Peer (packetScope l f text)) (tick tick' : Nat)
    (s t u v : State) {events events'}
    (_left : MaskExecution base p calls l f i a text peer tick s events t)
    (_right : MaskExecution base p calls l f i' a' text peer' tick' u events' v),
    fetches (ctrTrace s ++ [(ctrArgs s,.bl (Transfer.ctr.disp base p))]) =
      fetches (ctrTrace u ++ [(ctrArgs u,.bl (Transfer.ctr.disp base p))])

def SealSetup : Prop :=
  ∀ base p calls (l : Layout) (f : Discv5.PacketEncode.Frame)
    (i i' : Input) (a a' : Authdata) (text : Address → Prop)
    (peer peer' : Peer (packetScope l f text)) (tick tick' : Nat)
    (s t u v : State) {events events'}
    (_left : SealExecution base p calls l f i a text peer tick s events t)
    (_right : SealExecution base p calls l f i' a' text peer' tick' u events' v),
    fetches (gcmTrace s ++ [(gcmArgs s,.bl (Transfer.gcm.disp base p))]) =
      fetches (gcmTrace u ++ [(gcmArgs u,.bl (Transfer.gcm.disp base p))])

end Discv5.PacketEncode.ARM64
