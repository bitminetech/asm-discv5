import Proofs.Discv5ShellReceiveMacOSX86GuardAccess

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

variable {i : Image UInt8}

theorem invocation_ready (member : i ∈ intelImages) (loans : ServiceLoans s u exports i) :
    Binding.Ready s.rip (exports i.symbol) i (beforeService i u) := by
  have mapped := loans.stable.imports
  have post : ResolvedImports s.rip exports (beforeService i u).mem := by
    rw [beforeService,import_execution s.rip i u loans.active loans.pc loans.target]
    split
    · exact mapped
    · apply imports_preserved mapped
      · exact fun item m n hn => Discv5.Bucket.X86_64.writeN_outside _ _ _ _ _ (loans.separate.1 item m n hn)
      · exact fun item m n hn => Discv5.Bucket.X86_64.writeN_outside _ _ _ _ _ (loans.separate.2 item m n hn)
  refine ⟨member,?_,post.callable i member,?_,post.trampoline i member,post.pointer i member⟩
  · rw [beforeService,import_execution s.rip i u loans.active loans.pc loans.target]
    split <;> exact loans.active
  · rw [beforeService,import_execution s.rip i u loans.active loans.pc loans.target]
    split <;> rfl

theorem invocation_trace (member : i ∈ intelImages) (loans : ServiceLoans s u exports i) :
    LinkedRun s.rip (continuation s) u [observe u (importedCall i),Binding.trampolineTrace s.rip i]
      (serviceState i exports u) := by
  have ready := invocation_ready member loans
  obtain ⟨front,_⟩ := invocation_transfer member loans.stable.image loans.stable.imports
    loans.target loans.separate loans.pc loans.active loans.away
  exact Retired.append front.block (ready.run.block member)

theorem invocation_access (i : Image UInt8) (s : Cpu) :
    observe s (importedCall i) =
      ⟨s.rip,5,none,if i.callOffset = 937 then none else some (s.regs.rsp - 8,8)⟩ := by
  unfold importedCall
  split <;> rfl

end Discv5.ShellReceive.MacOS.X86_64
