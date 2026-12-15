import Proofs.Discv5ShellReceiveMacOSArm64NativeExchange

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSQueue (CancelState)

namespace Timer


open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns Event validError received)
open Discv5.ShellReceive.MacOSQueue (Queue Ownership Fresh reserve)
open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult pollCompletion)
open Now (savedBase ReturnedFrame)

namespace Exchange

variable {i : Input} {samples : ClockSamples} {due : Nat}


theorem verify_selected (g : Grants i) (mode : samples.wait i.s = .timer due)
    (r : Retry i samples due) (a : Allocation i r.queue)
    (selection : SelectCompletion due samples.origin) (out : SelectOutput selection)
    (udp : Datagram i.req) :
    Verified (i := i) (samples := samples) (.selected due mode r a selection out udp) := by
  have grants := g.select r a
  have lifetime : a.Restored := grants.lifetime i.old i.owners a.identity a.available
  have idle (sel : SelectCompletion due samples.origin) (res : SelectOutput sel) (event : Event)
      (done : SelectIdle sel event) :
      Verified (i := i) (samples := samples) (.selected due mode r a sel res udp) := by
    obtain ⟨tr,t,path,n,frame,image,reference,expiry,opened,retained,closed,owner⟩ :=
      timer_selected_idle grants mode (r.fallback a) sel res event done
    refine ⟨tr,t,event,?_,?_,⟨by omega,frame,image,reference,expiry,owner⟩,
      ⟨⟨opened,retained,closed,r.fresh.free⟩,lifetime⟩⟩
    · cases done <;> exact path
    · cases done <;> rfl
  cases selection with
  | allocationError | pending | canceled => cases out.low
  | error err ok => exact idle _ out _ (.error err ok)
  | queue tick ordered activated => exact idle _ out _ (.queue tick ordered activated)
  | socket timer =>
    obtain ⟨tr,t,path,n,frame,image,reference,expiry,opened,retained,closed,owner⟩ :=
      timer_selected_receive grants g.endpoint a.separate mode (r.fallback a) timer out
        udp.abi udp.reply udp.copy
    exact ⟨tr,t,received .macos i.req udp.reply.reply,path,rfl,
      ⟨n,frame,image,reference,expiry,owner⟩,⟨⟨opened,retained,closed,r.fresh.free⟩,lifetime⟩⟩

theorem verify_no_set (g : Grants i) (mode : samples.wait i.s = .timer due)
    (r : Retry i samples due) (err : UInt32) (ok : validError .macos err) :
    Verified (i := i) (samples := samples) (.noSet due mode r err ok) := by
  obtain ⟨tr,t,path,n,frame,image,reference,nonzero,opened,retained,closed,owner⟩ :=
    timer_no_set g.entry mode i.table r.layout g.frame g.buffers g.apart r.fresh g.socket i.old r.abi
      r.opened r.valid r.reg r.result r.receipt r.wait r.flags r.nonzero r.unreliable r.output
      r.choice err ok
  exact ⟨tr,t,nativeIdle err,path,rfl,
    ⟨by omega,frame,image,reference,fun eq => (nonzero eq).elim,owner⟩,
    ⟨opened,retained,closed,r.fresh.free⟩⟩

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
