import Proofs.Discv5ShellReceiveMacOSX86BlockRun
import Proofs.Discv5ShellReceiveMacOSX86LinkedStep

namespace Discv5.ShellReceive.MacOS.X86_64


open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

theorem Block.accesses {s u : Cpu} {code : List Instr} {start : Nat}
    (h : Block s.rip u code start) (outside : ReturnOutside s)
    (P : Access → Prop)
    (ok : ∀ i : Fin code.length, P (observe (prefixState u code i.val) code[i.val]))
    (n : Nat) (bound : n ≤ code.length) :
    ∃ trace, trace.length = n ∧ Segment s.rip (continuation s) u trace (prefixState u code n) ∧ ∀ o ∈ trace, P o := by
  induction n with
  | zero => exact ⟨[], rfl, .done _,by simp⟩
  | succ n ih =>
    obtain ⟨front, len, before, safe⟩ := ih (by omega)
    let i : Fin code.length := ⟨n, bound⟩
    have one := actual_step (h.live i) ((h.pc i) ▸ outside _) (h.image i) _ (h.pc i)
    rw [h.encoded i] at one
    rw [prefix_step u code n bound]
    refine ⟨_, ?_, before.append one,?_⟩
    · rw [List.length_append, len]
      rfl
    · intro o mem
      rcases List.mem_append.mp mem with m | m
      · exact safe o m
      · rw [List.mem_singleton] at m
        rw [m]
        exact ok i

end Discv5.ShellReceive.MacOS.X86_64
