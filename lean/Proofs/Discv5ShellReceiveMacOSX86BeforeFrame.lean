import Proofs.Discv5ShellReceiveMacOSX86LoadFirst

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellSend.X86_64.Linux (patchMemory patch_outside)
open Discv5.ShellReceive (ReceiveRequest)

theorem patch_here (m : Mem) (a : Val) (b : BitVec 8) :
    (patchMemory m a b).read a = b := by
  cases m with
  | mk cells =>
    induction cells with
    | nil => simp [patchMemory, Mem.read]
    | cons head cells ih =>
      obtain ⟨q, v⟩ := head
      by_cases h : q = a
      · subst q
        simp [patchMemory, Mem.read]
      · simpa [patchMemory, Mem.read, h] using ih

theorem changed_read (edits : ByteEdits) {a : Val} (h : s.mem.read a = t.mem.read a) :
    (changeBytes edits s).mem.read a = (changeBytes edits t).mem.read a := by
  refine ByteEdits.both (P := fun u v : Cpu => u.mem.read a = v.mem.read a) h ?_
  intro u v eq w _
  by_cases atByte : a = w.1
  · subst a
    exact (patch_here u.mem _ _).trans (patch_here v.mem _ _).symm
  exact (patch_outside _ _ _ _ atByte).trans (eq.trans (patch_outside _ _ _ _ atByte).symm)

namespace Timer

variable {tr : Trace} {p : ProcessView} {rights : Clock.Rights} {req : ReceiveRequest}

theorem BeforeImport.frame (h : BeforeImport s exports api c tr t)
    (e : Entry s exports p api rights req) (edits : ByteEdits) {a : Val} (d : UntilSlot s a) :
    (changeBytes edits t).mem.read a = (changeBytes edits s).mem.read a := by
  obtain ⟨x,now,run⟩ := h.1
  have pc : (prologue s).rip = pcAt s.rip LocalCall.now.slot := rfl
  obtain ⟨_,_,link,_⟩ := local_call .now s.rip (prologue s) pc e.start.entry.live e.start.entry.target
  change Discv5.ShellNow.X86_64.MacOS.continuation (clockChild s) = LocalCall.link s.rip .now at link
  rw [← link] at now
  have frame := (_root_.X86_64.MacOS.discv5_shell_now.equal.memorySafety _ _ _ _ _ _
    (Clock.clock_entry e.start.entry e.start.clock) now).2
  apply changed_read
  rw [run.frame (a := a) (fun o m => (first_safe d _ o m).2.2),
    frame _ d.clock.2.2.1, (clock_link e.start.entry).1]
  exact (d.link.read _ _).trans (spills_frame d.saves 6 (by decide))

end Timer

end Discv5.ShellReceive.MacOS.X86_64
