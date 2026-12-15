import Proofs.Discv5ShellReceiveMacOSArm64EndpointGrant
import Proofs.Discv5ShellReceiveMacOSRawSender

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive (Datagram ReceiveRequest packetCapacity eventCapacity senderCapacity)
open Now (childState savedBase stackBase afterSaves)

open Discv5.ShellEndpoint (Sockaddr)
open Discv5.ShellReceive.MacOS.X86_64 (RawAddress SenderCopy)

def rawAddress (m : Memory) (p : Address) : RawAddress :=
  ⟨m.read8 (p+1), UInt8.ofBitVec (m.read8 (p+2)), UInt8.ofBitVec (m.read8 (p+3)),
    m.read32 (p+4),m.read64 (p+8),m.read64 (p+16)⟩

theorem raw_view (s : State) (memory : Memory) :
    nativeSender s memory = (rawAddress memory (s.readReg64 (.gpr 4))).view := by
  have tag : ∀ b : BitVec 8,
      (if b.zeroExtend 16 = 2#16 then 2#16 else if b.zeroExtend 16 = (30#12).zeroExtend 16 then 10 else 0) =
      (if b = 2#8 then 2#16 else if b = 30#8 then 10#16 else 0#16) := by decide +kernel
  let p := s.readReg64 (.gpr 4)
  exact congrArg (fun f => Sockaddr.mk f (UInt8.ofBitVec (memory.read8 (p+2)))
    (UInt8.ofBitVec (memory.read8 (p+3))) (memory.read32 (p+4))
    (memory.read64 (p+8)) (memory.read64 (p+16))) (tag (memory.read8 (p+1)))

variable {s t : State} {api : Address} {exports : String → Address}
    {process : ProcessView} {req : ReceiveRequest}

def senderResult (process : ProcessView) (t : State) (reply : NativeReceive req) :=
  rawAddress (receiveReturn process (datagramState t 8) reply).memory (t.sp + 64)

theorem ready_grants_for {allowed : Address → Prop} (e : WaitLoans s api exports process) (b : Buffers s process req)
    (layout : EndpointLayout s process) (f : ReadyFrameFor s t exports process allowed)
    (includes : ∀ a, mutableByte s process a → allowed a)
    (fixed : ∀ i < 8, ¬allowed (s.readReg64 .x0 + BitVec.ofNat 64 i))
    (stable : ∀ a, Within (LocalCall.endpoint.target s.pc) 136 a → ¬allowed a)
    (abi : ABICompletion) (reply : NativeReceive req)
    (copy : SenderCopy reply (senderResult process t reply)) :
    ReadyLoans s.pc (s.readReg64 .lr) exports t process abi reply := by
  refine ⟨datagram_grant e b f fixed, ⟨?_,?_,fun packet ok => (copy.transferred packet ok).2⟩,?_⟩
  · intro byte _
    rw [b.addressSize]; exact byte.1.isLt
  · intro packet h
    rw [raw_view]
    exact RawAddress.agree (copy.transferred packet h).1
  · intro packet h
    apply endpoint_grant layout b stable
    · exact transferred_changes f includes b reply h
    · exact f.stack
    · exact f.event

theorem ready_grants (e : WaitLoans s api exports process) (b : Buffers s process req)
    (layout : EndpointLayout s process) (f : ReadyFrame s t exports process)
    (abi : ABICompletion) (reply : NativeReceive req)
    (copy : SenderCopy reply (senderResult process t reply)) :
    ReadyLoans s.pc (s.readReg64 .lr) exports t process abi reply :=
  ready_grants_for e b layout f (fun _ h => h) b.context layout.stable abi reply copy

end Discv5.ShellReceive.MacOS.ARM64
