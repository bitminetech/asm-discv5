import Proofs.Discv5ShellReceiveMacOSArm64SocketPhysical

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


theorem datagram_stage {req : ReceiveRequest} (e : DatagramEntry c.base c.stop s c.exports c.process req)
    (stack : s.sp = c.sp) (current : LoadedAt c s l) (area : LoadArea watch c) (socket : SocketArea watch c s) :
    Stage watch c s (datagramState s 8) l l 8 [] := by
  have after := e.loans.exit.word e.loans.size 128
  have block := datagram_block e.live e.pc e.loans.aligned e.loans.length
    e.loans.preserved.2 e.loans.exit.idle.image after.idle.image
  have finish : LoadedAt c (datagramState s 8) l := by
    apply current.frame area
    change Changes _ s.mem (s.mem.write32 (s.sp+192) 128)
    rw [stack]
    have frame : Changes.Allows (localWrite c) c.sp 272 := fun j hj => .inl ⟨j,hj,rfl⟩
    exact (Changes.refl _ _).word _ (frame.part 192 4 (by decide))
  refine Stage.block block e.loans.exit.idle.outside area current finish ?_
  intro a m i
  have frame : Apart a s.sp 272 := by rw [stack];exact (area.data _ m).1
  rcases i with ⟨n,hn⟩
  rcases datagramCases ⟨n,hn⟩ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact DataApart.quiet
  · exact DataApart.store (frame.subspan 192 4 (by decide))
  · have fd : Apart a (s.readReg64 (.gpr 19)+0#64) 8 := by rw [BitVec.add_zero];exact socket a m
    exact DataApart.load fd
  all_goals exact DataApart.quiet

end Timer

end Discv5.ShellReceive.MacOS.ARM64
