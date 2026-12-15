import Proofs.Discv5ShellReceiveMacOSArm64BlockRun
import Proofs.Discv5ShellReceiveMacOSArm64LinkedStep

namespace Discv5.ShellReceive.MacOS.ARM64


open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (observe Observation)

theorem Block.accesses {base stop : Address} {start count : Nat} {states : Nat → State}
    {ins : Fin count → Instr} (h : Block base start count states ins)
    (outside : ∀ i : Slot, sitePC base i.val ≠ stop)
    (P : Observation → Prop)
    (ok : ∀ i : Fin count, P (observe (ins i) (states i.val)))
    (n : Nat) (within : n ≤ count) :
    ∃ trace, trace.length = n ∧ Segment base stop (states 0) trace (states n) ∧
      (states n).pc = sitePC base (start + n) ∧ (states n).status = .Running ∧ ∀ o ∈ trace, P o := by
  induction n with
  | zero => exact ⟨[], rfl, .done _, h.entry, h.live,by simp⟩
  | succ n ih =>
    obtain ⟨events, size, before, pc, running, safe⟩ := ih (by omega)
    let i : Fin count := ⟨n, by omega⟩
    let j : Slot := ⟨start + n, by have := h.fits; omega⟩
    have last := linked_step (s := states n) (h.loaded i) running (pc ▸ outside j) j pc (h.encoded i)
    rw [h.execute i] at last
    obtain ⟨step, active⟩ := h.advance i
    refine ⟨_, ?_, before.append last, ?_, active.trans running, ?_⟩
    · rw [List.length_append, size]; rfl
    · change (states (i.val + 1)).pc = _
      rw [step, show (states i.val).pc = _ from pc]
      simp [sitePC, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

    · intro o mem
      rcases List.mem_append.mp mem with m | m
      · exact safe o m
      · rw [List.mem_singleton] at m
        rw [m]
        exact ok i

end Discv5.ShellReceive.MacOS.ARM64
