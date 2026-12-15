import Proofs.Discv5ShellReceiveMacOSArm64Segment

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (observe Observation)

/-- A straight-line block, ending just before the next control transfer. -/
structure Block (base : Address) (start count : Nat) (states : Nat → State)
    (instructions : Fin count → Instr) : Prop where
  fits : start + count ≤ Linked.words.length
  entry : (states 0).pc = sitePC base start
  live : (states 0).status = .Running
  loaded : ∀ i : Fin count, Loaded Linked.words base (states i.val).mem
  encoded : ∀ i : Fin count, decode (Linked.words[start + i.val]'(by have := i.isLt; omega)) =
    some (instructions i)
  execute : ∀ i : Fin count, (linkedProgram base).evalInst (instructions i) (states i.val) =
    states (i.val + 1)
  advance : ∀ i : Fin count, (states (i.val + 1)).pc = (states i.val).pc + 4 ∧
    (states (i.val + 1)).status = (states i.val).status

theorem Block.run {base stop : Address} {start count : Nat} {states : Nat → State}
    {ins : Fin count → Instr} (h : Block base start count states ins)
    (outside : ∀ i : Slot, sitePC base i.val ≠ stop)
    (n : Nat) (within : n ≤ count) :
    ∃ trace, trace.length = n ∧ Segment base stop (states 0) trace (states n) ∧
      (states n).pc = sitePC base (start + n) ∧ (states n).status = .Running := by
  induction n with
  | zero => exact ⟨[], rfl, .done _, h.entry, h.live⟩
  | succ n ih =>
    obtain ⟨events, size, before, pc, running⟩ := ih (by omega)
    let i : Fin count := ⟨n, by omega⟩
    let j : Slot := ⟨start + n, by have := h.fits; omega⟩
    have last := linked_step (s := states n) (h.loaded i) running (pc ▸ outside j) j pc (h.encoded i)
    rw [h.execute i] at last
    obtain ⟨step, active⟩ := h.advance i
    refine ⟨_, ?_, before.append last, ?_, active.trans running⟩
    · rw [List.length_append, size]; rfl
    · change (states (i.val + 1)).pc = _
      rw [step, show (states i.val).pc = _ from pc]
      simp [sitePC, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

end Discv5.ShellReceive.MacOS.ARM64
