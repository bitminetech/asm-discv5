import Proofs.Discv5ShellReceiveMacOSX86Journey

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError Event received)
open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState Ownership Fresh reserve)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Timer.Exchange

variable {i : Input} {c : ClockReply} {due : Nat}

open Discv5.Bucket.X86_64 (continuation)
open Discv5.Action.X86_64 (Access)
variable {tr : Trace} {v : Cpu}

theorem response_journey (r : Response i c) (h : r.run tr v) :
    Journey i.s i.exports i.api c tr v := by
  cases r with
  | single =>
    obtain ⟨t,rfl,path⟩ := h
    exact path.journey
  | noQueue => exact AllocationFailure.journey h
  | registration => exact RegisterFailure.journey h
  | pair =>
    simp only [ResponseData.run,PairPath] at h
    split at h
    · exact h.journey
    · exact h.journey
  | noSet => exact NoBuffer.journey h
  | selected =>
    simp only [ResponseData.run,SelectPath] at h
    split at h
    · exact h.journey
    · exact h.journey

theorem pause_journey (r : Pause i c) (h : r.path tr v) :
    Journey i.s i.exports i.api c tr v := by
  cases r with
  | single =>
    obtain ⟨w,⟨x,y,start,now,dispatch,wait⟩,rfl⟩ := h
    exact ⟨x,y,start,now,dispatch,wait.walk⟩
  | singleSocket _ _ _ out _ abi =>
    obtain ⟨front,mid,tail,w,eq,⟨x,y,start,now,dispatch,wait⟩,branch,recv⟩ := h
    have symbol : (pollAt i.exports w).rip = i.exports Service.poll.symbol := by
      obtain ⟨_,_,entry,_⟩ := wait
      exact entry.poll
    refine ⟨x,y,start,now,dispatch,?_⟩
    rw [eq]
    exact ((wait.walk.finish .poll symbol abi
      (out.apply i.process w.regs.rsp (pollAt i.exports w))).append branch.walk).append recv.walk
  | registration =>
    obtain ⟨_,_,_,_,_,eq,start,_,body,_,call⟩ := h
    rw [List.append_assoc] at eq
    exact start.journey.append eq (body.walk.append call.walk)
  | pair => exact AtPair.journey h
  | pairSocket => exact PairSuspended.journey h
  | selected => exact AtSelect.journey h
  | selectedSocket => exact SelectedSuspended.journey h

theorem Enabling.walk {pc : Nat} {site : RestoreAt pc} {u : Cpu} {trace : List Access}
    (h : Enabling i site u trace v) : Walk i.s.rip (continuation i.s) i.exports u trace v := by
  obtain ⟨_,_,_,eq,body,call⟩ := h
  rw [eq]
  exact body.walk.append call.walk

theorem BeforeTimer.journey {q : OpenQueue i} {abi : SetupABI} (h : BeforeTimer q c abi tr v) :
    Journey i.s i.exports i.api c tr v := by
  obtain ⟨_,_,_,eq,start,call⟩ := h
  exact start.journey.append eq call.walk

theorem BeforeSelect.journey {r : Retry i c due} {a : Allocation i.s i.process r.q i.owners}
    (h : BeforeSelect r a tr v) : Journey i.s i.exports i.api c tr v := by
  obtain ⟨_,_,_,_,_,eq,start,setup,call⟩ := h
  rw [List.append_assoc] at eq
  exact start.journey.append eq (setup.walk.append call.walk)

theorem callback_ambient {u : Cpu} {q : Queue} {p : Val} {free : Cleanup.FreeABI}
    {abi : ReleaseABI} {trace : List Access}
    (run : CallbackRun i.s i.exports i.process u q p free abi trace v) : Ambient u v := by
  obtain ⟨_,_,body⟩ := run
  split at body <;> exact body.1.walk.ambient

end Timer.Exchange

end Discv5.ShellReceive.MacOS.X86_64
