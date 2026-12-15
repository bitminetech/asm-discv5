import Proofs.Discv5ShellReceiveMacOSX86SingleVisit
import Proofs.Discv5ShellReceiveMacOSX86SenderExitLoans

namespace Discv5.ShellReceive.MacOS.X86_64

variable {watch : BitVec 64 → Prop}

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

namespace Timer

variable {pc : Nat} {op : Service} {site : Site pc op} {arg : NativeRequest}
    {abi : NativeVolatile} {r : Return} {l : Loader} {p : ProcessView}

open Discv5.ShellReceive.MacOSQueue (Queue CancelState)


open Discv5.ShellReceive.MacOSWait (WaitPlan)
variable {mode : WaitPlan}

theorem patch_poll_zero (u : Cpu) (a : Val) (b : BitVec 8) (live : u.ms = none) :
    pollZero (patch u a b) = patch (pollZero u) a b := by
  unfold pollZero
  rw [show instruction 142 = ⟨.bin .xor .d (.reg .r13) (.reg .r13), 3⟩ by decide +kernel]
  simp [step,patch,Cpu.stopped,live,wellFormed2,Operand.isMem,Cpu.readOperand,
    Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Regs.get,Regs.set]
  exact ⟨rfl,rfl⟩

theorem poll_edited (h : At s exports u 724) (b : ReceiveSpace s p) (edits : ByteEdits) :
    pollBranch (changeBytes edits u) = changeBytes edits (pollBranch u) := by
  have join : (changeBytes edits u).ms = none ∧ (changeBytes edits u).rip = s.rip+724 ∧
      pollBranch (changeBytes edits u) = changeBytes edits (pollBranch u) := by
    refine ByteEdits.both (P := fun x y : Cpu =>
      x.ms = none ∧ x.rip = s.rip+724 ∧ pollBranch x = y) ⟨h.live,h.site,rfl⟩ ?_
    rintro x y ⟨live,pc,rfl⟩ w _
    refine ⟨live,pc,?_⟩
    obtain ⟨rip,_,_,active,_⟩ := poll_reset x live
    have error : canonical ((pollZero x).rip+139) = true := by
      rw [rip,pc,BitVec.add_assoc,BitVec.add_assoc];exact b.landing
    have idle : canonical ((pollZero x).rip+147) = true := by
      rw [rip,pc,BitVec.add_assoc,BitVec.add_assoc];exact b.idle
    unfold pollBranch
    rw [patch_poll_zero _ _ _ live,single_poll_dispatch _ active error idle,
      single_poll_dispatch (patch (pollZero x) w.1 w.2) active error idle]
    rfl
  exact join.2.2

theorem single_route_stage (h : At s exports u 724) (b : ReceiveSpace s p)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p) :
    Stage watch s exports u (pollBranch u) l l 4 [] := by
  obtain ⟨pc,_,live,_⟩ := exit_fields u l.writes
  have image : loaded (changeBytes l.writes u).mem s.rip linkedBody :=
    fun i hi => (current.support.outside u (fun m => area.code _ m i hi rfl)).trans (h.stable.image i hi)
  obtain ⟨xs,n,quiet,run,_,_,_,_,_⟩ := poll_branch_segment (s := s) (u := changeBytes l.writes u)
    (live.trans h.live) (pc.trans h.site) image b.outside b.landing b.idle
  rw [poll_edited h b] at run
  obtain ⟨_,_,_,_,_,_,mem,_,_⟩ := poll_branch_segment (s := s) (u := u)
    h.live h.site h.stable.image b.outside b.landing b.idle
  refine ⟨rfl,current.same mem,xs,[],n,.block run.block ?_⟩
  intro o m a ha
  obtain ⟨rd,wr⟩ := quiet o m
  exact ⟨run.fetch_apart (area.guardCode _ ha) o m,by simp [ReadOutside,rd],by simp [WriteOutside,wr]⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
