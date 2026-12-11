import ImportedProofs.Discv5SendWhoareyouARM64.PrefixSchedule

namespace Discv5.SendWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Poly1305.ARM64 (LinkedOperation localInstruction)
open Crypto.ChaCha20.ARM64 (execute)

private theorem queue_opcode_index (i : Discv5.SendPacket.ARM64.Site) :
    localInstruction (Discv5.SendPacket.ARM64.instructions[i.val]!) = true ∨
    Discv5.SendPacket.ARM64.instructions[i.val]! = .bl (-204) ∨
    Discv5.SendPacket.ARM64.instructions[i.val]! = .bl (-6596) ∨
    Discv5.SendPacket.ARM64.instructions[i.val]! = .bl (-6616) := by
  revert i
  decide +kernel

theorem queue_opcode (i : Discv5.SendPacket.ARM64.Site) :
    LinkedOperation (Discv5.SendPacket.ARM64.instructions[i.val]!) := by
  rcases queue_opcode_index i with h | h | h | h
  · exact .localStep h
  all_goals rw [h]; exact .call _

theorem queue_eval (base : Address) (i : Discv5.SendPacket.ARM64.Site) (s : State) :
    (Discv5.SendPacket.ARM64.program base).evalInst (Discv5.SendPacket.ARM64.instructions[i.val]!) s =
      execute (Discv5.SendPacket.ARM64.instructions[i.val]!) s := by
  fin_cases i <;> rfl

private theorem queue_data_span {s : State} (i : Discv5.SendPacket.ARM64.Site)
    {data : DataAccess} (seen : data ∈ dataAccesses Discv5.SendPacket.ARM64.instructions[i.val]! s)
    (j : Nat) (within : j < data.bytes) :
    ∃ address width offset, offset < width ∧
      (if data.write then (Discv5.SendPacket.ARM64.observe s Discv5.SendPacket.ARM64.instructions[i.val]!).write
       else (Discv5.SendPacket.ARM64.observe s Discv5.SendPacket.ARM64.instructions[i.val]!).read) = some (address, width) ∧
      data.address + BitVec.ofNat 64 j = address + BitVec.ofNat 64 offset := by
  fin_cases i <;>
    simp [Discv5.SendPacket.ARM64.instructions, dataAccesses] at seen
  all_goals
    first
    | subst data
      exact ⟨_, _, j, by change j < 8 at within; omega, rfl, rfl⟩
    | rcases seen with rfl | rfl
      · exact ⟨_, _, j, by change j < 8 at within; omega, rfl, rfl⟩
      · exact ⟨_, _, 8 + j, by change j < 8 at within; omega, rfl, by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; rfl⟩

theorem queue_access {scope : BorrowScope} {s : State} (i : Discv5.SendPacket.ARM64.Site)
    (code : ∀ j < 4, scope.protected (s.pc + BitVec.ofNat 64 j))
    (read : ∀ a w, (Discv5.SendPacket.ARM64.observe s Discv5.SendPacket.ARM64.instructions[i.val]!).read =
      some (a,w) → ∀ j < w, scope.protected (a + BitVec.ofNat 64 j))
    (write : ∀ a w, (Discv5.SendPacket.ARM64.observe s Discv5.SendPacket.ARM64.instructions[i.val]!).write =
      some (a,w) → ∀ j < w, scope.exclusive (a + BitVec.ofNat 64 j)) :
    CallAccess scope (observedAccessEvent (instructionObservation Discv5.SendPacket.ARM64.instructions[i.val]! s)) := by
  refine ⟨?_, ?_, fun _ h => h.elim, fun _ h => h.elim⟩
  · rintro p (⟨j, within, rfl⟩ | ⟨d, seen, reading, j, within, rfl⟩)
    · exact code j within
    · obtain ⟨address, width, offset, fit, event, eq⟩ := queue_data_span i seen j within
      rw [eq]
      exact read address width (by simpa only [reading, Bool.false_eq_true, ↓reduceIte] using event) offset fit
  · rintro p ⟨d, seen, writing, j, within, rfl⟩
    obtain ⟨address, width, offset, fit, event, eq⟩ := queue_data_span i seen j within
    rw [eq]
    exact write address width (by simpa only [writing, ↓reduceIte] using event) offset fit

end Discv5.SendWhoareyou.ARM64
