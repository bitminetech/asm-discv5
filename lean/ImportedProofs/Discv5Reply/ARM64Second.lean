import ImportedProofs.Discv5Reply.ARM64Back

namespace Discv5.Reply.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}

open PacketEncode.ARM64 (fixedRegs)

structure Parameters (l : Layout) (dest ret : Address) (s : State) : Prop where
  pc : s.pc = dest
  link : continuation s = ret
  sp : s.sp = l.sp
  work : s.readReg64 .x0 = l.scratch.base
  peer : s.readReg64 .x1 = l.target.base
  ep : s.readReg64 .x2 = l.endpoint.base
  live : s.status = .Running

theorem second_fixed (base : Address) (t : State) :
    fixedRegs (sendCall base t) = fixedRegs t := rfl

theorem parameters (reply : l.origin = .reply) (h : Back l initial t) :
    Parameters l (childPC initial.pc .send) (sitePC initial.pc 13) (sendCall initial.pc t) := by
  have peer : l.target.base = l.scratch.base + 176 := by
    rw [Layout.target,reply]; rfl
  have ep : l.endpoint.base = l.scratch.base + 32 := by
    rw [Layout.endpoint,reply]; rfl
  exact ⟨rfl,rfl,h.sp,h.work,(congrArg (fun v => v + 176) h.work).trans peer.symm,
    (congrArg (fun v => v + 32) h.work).trans ep.symm,h.live⟩

theorem second_run (o : Start l i r code initial) (h : Back l initial t)
    (loaded : ImageLoaded initial.pc t.mem) :
    Replay initial.pc (continuation initial) t (sendEvents initial.pc) (sendCall initial.pc t) := by
  exact send_call o.entry ⟨h.pc,h.live,loaded⟩

theorem Start.retains {xs} (o : Start l i r code initial) (entry : MsgFinish.ARM64.Entry (first initial))
    (run : MsgFinish.ARM64.Completed (first initial) t xs) : Retained l code i initial.mem (pushed initial 6).mem (sendCall initial.pc t).mem := by
  have call := (Start.called_frame (code := code) (l := l) (initial := initial))
  have input := payload_kept o.space o.save call o.fields
  have data := encoded o.args o.space input entry run
  have frame := finish_effect o.args o.space entry run
  refine retained o.space o.save call frame ?_ data
  exact fun _ _ _ => rfl

end Discv5.Reply.ARM64
