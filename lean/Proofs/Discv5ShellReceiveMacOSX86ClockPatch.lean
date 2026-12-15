import Proofs.Discv5ShellReceiveMacOSX86ClockCut

namespace Discv5.ShellReceive.MacOS.X86_64

open X86 Discv5.Baseline

namespace Clock
open Discv5.ShellNow.X86_64.MacOS
open Discv5.ENREndpoint.X86_64 (region_offset)
open Discv5.ShellSend.X86_64.Linux (patch_outside patch_readN)

variable {s : Cpu} {a api : Val} {g : Grants}

theorem patch_return (e : Entry g api s) (safe : Elsewhere s a) (b : BitVec 8) :
    continuation (patch s a b) = continuation s := by
  apply patch_readN
  intro j fit eq
  exact safe.2.2.2 (eq.symm ▸ region_offset _ e.returnValid j fit)

theorem patch_entry (e : Entry g api s) (safe : Elsewhere s a) (b : BitVec 8) :
    Entry g api (patch s a b) := by
  have returned := patch_return e safe b
  refine { e with loaded := ?_, slotValue := ?_, resume := ?_, apiOutside := ?_, returnOutside := ?_ }
  · intro i fit
    refine (patch_outside s.mem a _ b ?_).trans (e.loaded i fit)
    intro eq
    exact safe.1 (eq ▸ region_offset _ e.codeValid i fit)
  · refine (patch_readN s.mem a _ b 8 ?_).trans e.slotValue
    intro j fit eq
    exact safe.2.1 (eq.symm ▸ region_offset _ e.slotValid j fit)
  · rw [returned]; exact e.resume
  · rw [returned]; exact e.apiOutside
  · rw [returned]; exact e.returnOutside

end Clock

end Discv5.ShellReceive.MacOS.X86_64
