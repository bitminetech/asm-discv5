import Proofs.Discv5ShellReceiveMacOSArm64DatagramStage

namespace Discv5.ShellReceive.MacOS.ARM64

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


def receiveSite : Service.Site 188 (.common .receive) :=
  ⟨receiveImport,List.getElem_mem (by decide : 18 < armImages.length),rfl,rfl,rfl,
    by rw [Linked.length];decide⟩

def receiveArg (c : Context) (req : ReceiveRequest) : Request :=
  .common (.datagram req.socket.descriptor.toUInt32 (c.event+56) req.capacity 128 (c.sp+64) (c.sp+192))

theorem receive_call {req : ReceiveRequest} (e : DatagramEntry c.base c.stop s c.exports c.process req)
    (stack : s.sp = c.sp) (event : s.readReg64 (.gpr 21) = c.event)
    (abi : ABICompletion) (reply : ServiceReturn) :
    let v := datagramState s 8
    let dest := atReceive c.base c.exports v
    Active c v ∧ dest.mem.read32 (c.sp+192) = BitVec.ofNat 32 req.addressCapacity ∧
      ∃ tr, Invocation c receiveSite v (receiveArg c req) abi reply
        tr (resume dest abi reply) := by
  obtain ⟨_,_,_,pc,live,sp,arg,loans,_,request⟩ := receive_setup e.loans e.live e.pc
  have active : Active c (datagramState s 8) :=
    ⟨by rw [← stack,← event,← sp,← arg];exact loans,live,sp.trans stack,arg.trans event,
      by rw [State.spAligned,sp];exact e.loans.aligned,e.slide⟩
  obtain ⟨trace,_,call,_⟩ := active.invoke (n := 188) pc receiveSite abi reply
  refine ⟨active,?_,trace,pc,call,?_,rfl⟩
  · rw [← stack,e.addressSize]
    exact read_errno_write s.mem (s.sp+192) 128
  · rw [e.fd,stack,event] at request
    unfold receiveArg
    rw [e.size]
    exact request

end Timer

end Discv5.ShellReceive.MacOS.ARM64
