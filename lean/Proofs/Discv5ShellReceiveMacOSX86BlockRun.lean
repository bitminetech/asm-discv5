import Proofs.Discv5ShellReceiveMacOSX86ReturnRun

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def prefixState (u : Cpu) (code : List Instr) (n : Nat) :=
  (code.take n).foldl (fun t op => step op t) u

theorem prefix_step (u : Cpu) (code : List Instr) (n : Nat) (h : n < code.length) :
    prefixState u code (n + 1) = step code[n] (prefixState u code n) := by
  unfold prefixState
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.foldl_append]
  rfl

structure Block (base : Val) (u : Cpu) (code : List Instr) (start : Nat) : Prop where
  fit : start + code.length ≤ 197
  encoded : ∀ i : Fin code.length, instruction ⟨start + i.val, by have := i.isLt; omega⟩ = code[i.val]
  live : ∀ i : Fin code.length, (prefixState u code i.val).ms = none
  image : ∀ i : Fin code.length, loaded (prefixState u code i.val).mem base linkedBody
  pc : ∀ i : Fin code.length, (prefixState u code i.val).rip =
    pcAt base ⟨start + i.val, by have := i.isLt; omega⟩

theorem Block.prefix_run {s u : Cpu} {code : List Instr} {start : Nat}
    (h : Block s.rip u code start) (outside : ReturnOutside s)
    (n : Nat) (bound : n ≤ code.length) :
    ∃ trace, trace.length = n ∧ Segment s.rip (continuation s) u trace (prefixState u code n) := by
  induction n with
  | zero => exact ⟨[], rfl, .done _⟩
  | succ n ih =>
    obtain ⟨front, len, before⟩ := ih (by omega)
    let i : Fin code.length := ⟨n, bound⟩
    have one := actual_step (h.live i) ((h.pc i) ▸ outside _) (h.image i) _ (h.pc i)
    rw [h.encoded i] at one
    rw [prefix_step u code n bound]
    refine ⟨_, ?_, before.append one⟩
    rw [List.length_append, len]; rfl

theorem Block.run {s u : Cpu} {code : List Instr} {start : Nat}
    (h : Block s.rip u code start) (outside : ReturnOutside s) :
    ∃ trace, trace.length = code.length ∧ Segment s.rip (continuation s) u trace
      (code.foldl (fun t op => step op t) u) := by
  simpa only [prefixState, List.take_length] using h.prefix_run outside code.length (Nat.le_refl _)

end Discv5.ShellReceive.MacOS.X86_64
