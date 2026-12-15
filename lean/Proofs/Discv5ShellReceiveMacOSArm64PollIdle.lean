import Proofs.Discv5ShellReceiveMacOSArm64PollReply
import Proofs.Discv5ShellReceiveMacOSArm64EventImage

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

def EventApart (s : State) : Prop :=
  ∀ j < 64, Apart (s.sp + BitVec.ofNat 64 j) (s.readReg64 (.gpr 21)) 24

theorem idle_reloaded {s t : State} {code : Address} (live : t.status = .Running)
    (stack : t.sp = s.sp) (safe : EventApart s)
    (memory : t.mem = idleBytes s.mem (s.readReg64 (.gpr 21)) code) :
    Reloaded s (returnState t) := by
  apply reloaded_of_spills live stack
  intro n within
  rw [memory]
  apply same_word
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact idle_outside _ _ (safe (n+j) (by omega))

theorem timeout_return {base stop : Address} {s : State}
    (h : IdleLoans base stop s.mem s.sp (s.readReg64 (.gpr 21)))
    (safe : EventApart s) (aligned : s.spAligned = true)
    (pc : s.pc = sitePC base 178) (live : s.status = .Running) :
    ∃ out trace, trace.length = 13 ∧ Segment base stop s trace out ∧ Reloaded s out ∧
      out.mem = idleBytes s.mem (s.readReg64 (.gpr 21)) 0 ∧
      EventImage out.mem (s.readReg64 (.gpr 21)) (.idle 0) := by
  let ins := Instr.moveWide .W64 .MOVZ (.gpr 9) 0 0
  let u := (linkedProgram base).evalInst ins s
  let v := (linkedProgram base).evalInst (.b 132) u
  have first := linked_step (stop := stop) h.image live (pc ▸ h.outside ⟨178,by decide⟩)
    ⟨178,by decide⟩ pc (instruction := ins) (by decide +kernel)
  have next : u.pc = sitePC base 179 := by
    change s.pc + 4#64 = _
    rw [pc]
    simp [sitePC, BitVec.add_assoc, BitVec.reduceAdd]
  have second := linked_step (base := base) (s := u) (stop := stop) h.image live
    (next ▸ h.outside ⟨179,by decide⟩) ⟨179,by decide⟩ next (instruction := .b 132)
    (by decide +kernel)
  have target : v.pc = sitePC base 212 := by
    change u.pc + 132#64 = _
    rw [next]
    simp [sitePC, BitVec.add_assoc, BitVec.reduceAdd]
  obtain ⟨tail,n,run,memory,_⟩ :=
    idle_return_segment (s := v) (base := base) (stop := stop) h.image live target
      (fun i => h.outside (idleSlot i)) (fun i => h.outside (returnSlot i))
      h.separate h.writable aligned h.saved
  have writes : (idleWritten v).mem = idleBytes s.mem (s.readReg64 (.gpr 21)) 0 := memory
  refine ⟨_,_,?_, (first.append second).append run, idle_reloaded live rfl safe writes, writes, ?_⟩
  · simp [n]
  · change EventImage (idleWritten v).mem _ _
    rw [writes]
    exact idle_image _ _ 0

end Discv5.ShellReceive.MacOS.ARM64
