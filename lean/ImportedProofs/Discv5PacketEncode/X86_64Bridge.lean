import ImportedProofs.Discv5PacketEncode.X86_64CipherFetch
import ImportedProofs.Discv5PacketEncode.X86_64RaceFree
import ImportedProofs.Discv5PacketEncode.X86_64Timing

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 3400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Crypto.X86_64 (byteView)

variable {l : Layout} {i : Input} {g : Grants}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

open Discv5.NodeAdd.X86_64 (continuation Nonvolatile)
variable {auth : Crypto.Baseline.Authority}


section
open Crypto.AES128CTR.X86_64
open Crypto.Baseline (CallAccess)

def MaskContract : Prop :=
  ∀ {base : Address} {l : Layout} {i : Input} {a : Authdata} (call : WrapperInvocation base)
    (env : wrapperSpecification.Environment call)
    (_args : MaskArguments call i a) (_sizes : Buffers l i a),
    ∃ (out : X86.Cpu) (events : List wrapperSpecification.Event), wrapperSpecification.scheduled call env events out ∧
      events.length ≤ wrapperSpecification.stepBound call ∧
      wrapperSpecification.result call out ∧
      (∀ event ∈ events, ∀ access ∈ wrapperSpecification.accesses event, CallAccess call.scope access) ∧
      out.regs.get .rax = 0#64 ∧ EncodedByteList (Crypto.X86_64.byteView out.mem) (call.cpu.regs.get .rcx) (maskList i a)

def MaskTiming : Prop :=
  ∀ {base link : Address} {l : Layout} {f : Discv5.PacketEncode.Frame}
    {i j : Input} {a b : Authdata} {u v : WrapperInvocation base}
    (_left : MaskSite l f link u.cpu) (_right : MaskSite l f link v.cpu)
    (_one : MaskArguments u i a) (_two : MaskArguments v j b)
    (_sizes : Buffers l i a) (_other : Buffers l j b)
    (_header : (clear i a).size = (clear j b).size)
    (envU : wrapperSpecification.Environment u) (envV : wrapperSpecification.Environment v)
    (profile : wrapperSpecification.Profile base),
    ∃ outU outV events cost,
      wrapperSpecification.costed u envU profile events outU cost ∧
      wrapperSpecification.costed v envV profile events outV cost

end

section
open Crypto.AES128GCMAE.X86_64
open Crypto.Baseline (CallAccess)

def SealContract : Prop :=
  ∀ {base : Address} {l : Layout} {i : Input} {a : Authdata} (call : Invocation base)
    (env : specification.Environment call)
    (_args : SealArguments call l i a) (_sizes : Buffers l i a) (_payloadPresent : i.flag ≠ 1),
    ∃ (out : X86.Cpu) (events : List specification.Event), specification.scheduled call env events out ∧
      events.length ≤ specification.stepBound call ∧
      specification.result call out ∧
      (∀ event ∈ events, ∀ access ∈ specification.accesses event, CallAccess call.scope access) ∧
      out.regs.get .rax = 0#64 ∧
      EncodedByteList (Crypto.X86_64.byteView out.mem) (outputBuffer call.cpu call.outputExtent).base (cipherList i a)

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
  ∀ base p auth (l : Layout) (f : Discv5.PacketEncode.Frame)
    (i i' : Input) (a a' : Authdata) (text : Address → Prop)
    (peer peer' : Peer (packetScope l f text)) (tick tick' : Nat)
    (s t u v : Cpu) {events events'}
    (_left : MaskExecution base p auth l f i a text peer tick s events t)
    (_right : MaskExecution base p auth l f i' a' text peer' tick' u events' v),
    fetches (ctrTrace s ++ [(ctrArgs s,⟨.call (.rel (Transfer.ctr.disp base p)),5⟩)]) =
      fetches (ctrTrace u ++ [(ctrArgs u,⟨.call (.rel (Transfer.ctr.disp base p)),5⟩)])

def SealSetup : Prop :=
  ∀ base p auth (l : Layout) (f : Discv5.PacketEncode.Frame)
    (i i' : Input) (a a' : Authdata) (text : Address → Prop)
    (peer peer' : Peer (packetScope l f text)) (tick tick' : Nat)
    (s t u v : Cpu) {events events'}
    (_left : SealExecution base p auth l f i a text peer tick s events t)
    (_right : SealExecution base p auth l f i' a' text peer' tick' u events' v),
    fetches (gcmTrace s ++ [(gcmArgs s,⟨.call (.rel (Transfer.gcm.disp base p)),5⟩)]) =
      fetches (gcmTrace u ++ [(gcmArgs u,⟨.call (.rel (Transfer.gcm.disp base p)),5⟩)])

end Discv5.PacketEncode.X86_64
