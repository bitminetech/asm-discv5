import Proofs.Discv5ShellReceiveMacOSArm64SenderEndpointStage

namespace Discv5.ShellReceive.MacOS.ARM64

variable {watch : BitVec 64 → Prop}

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

open Discv5.ShellNow.ARM64.System (sitePC)

namespace Timer

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation} {l : Loader}


open Discv5.ShellEndpoint.ARM64 (readEndpoint)
open Discv5.ShellReceive (packetCapacity eventCapacity)

theorem exit_fields (s : State) (edits : ByteEdits) :
    let v := changeBytes edits s
    v.pc = s.pc ∧ v.sp = s.sp ∧ v.status = s.status ∧
      ∀ r, v.readReg64 r = s.readReg64 r := by
  refine ByteEdits.preserve (P := fun v : State => v.pc = s.pc ∧ v.sp = s.sp ∧ v.status = s.status ∧
    ∀ r, v.readReg64 r = s.readReg64 r) ⟨rfl,rfl,rfl,fun _ => rfl⟩ ?_
  intro v same _ _
  exact ⟨same.1,same.2.1,same.2.2.1,fun r => same.2.2.2 r⟩

theorem LoadedAt.sender (h : LoadedAt c t l) (output : ReceiveArea watch c) :
    readEndpoint (changeBytes l.writes t).mem (c.event+16) = readEndpoint t.mem (c.event+16) := by
  have same (n : Nat) (small : n+8 ≤ 32) :
      (changeBytes l.writes t).mem.read64 (c.event+16+BitVec.ofNat 64 n) =
        t.mem.read64 (c.event+16+BitVec.ofNat 64 n) := by
    apply same_word
    intro i hi
    apply h.support.outside
    exact fun m => (((output.data.loader _ m).subspan 16 32 (by decide)).subspan n 8 small) i hi rfl
  have first := same 0 (by decide)
  rw [BitVec.add_zero] at first
  unfold readEndpoint
  rw [first,same 8 (by decide),same 16 (by decide),same 24 (by decide)]

theorem LoadedAt.payload {bs : List UInt8} (h : LoadedAt c t l) (output : ReceiveArea watch c)
    (fit : bs.length ≤ packetCapacity) (data : PayloadBytes t.mem c.event bs) :
    PayloadBytes (changeBytes l.writes t).mem c.event bs := by
  intro i
  have bound : 56+i.val < eventCapacity := by
    have := i.isLt;unfold packetCapacity at fit;unfold eventCapacity;omega
  have same := h.support.outside t (a := c.event + BitVec.ofNat 64 (56+i.val))
    (fun m => (output.data.loader _ m) _ bound rfl)
  unfold Memory.read8
  rw [same]
  exact data i

end Timer

end Discv5.ShellReceive.MacOS.ARM64
