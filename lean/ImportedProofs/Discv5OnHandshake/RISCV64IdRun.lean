import ImportedProofs.Discv5OnHandshake.RISCV64IdEntry

namespace Discv5.OnHandshake.RISCV64
open SendMessage (Layout)
open ENRDecode (CheckedRecord)
open Discv5.Model.ByteEqual.RISCV64
open Discv5.Requirements.ByteEqual.RISCV64
open PacketEncode.RISCV64 (fixedRegs ramView)
open LogDistance.RISCV64 (Machine)
open Bucket.RISCV64 (Placement view)

set_option maxHeartbeats 2200000
set_option maxRecDepth 22000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {r : CheckedRecord} {s t : Machine} {p : Placement}

theorem id_run (v : l.Valid d) (arch : l.isa = .riscv64)
    (call : AtChild base l q .equal s) (work : q.work = l.scratch.base)
    (pair : IdPair l i r (ramView p s)) (host : IdHost p l s) :
    Entry (view p s) s ∧ ∃ t xs, Completed s t xs ∧ xs.length = 292 ∧
      Resume base l q .equal t ∧ fixedRegs t = fixedRegs s ∧ t.mem = s.mem ∧
      t.regs.get? .x10 = some (identityBit i r) := by
  have entry := id_entry v call work host
  have root := _root_.RISCV64.discv5_equal.equal
  obtain ⟨t,xs,run,budget⟩ := (root.termination _ _ entry).1
  have value := root.reference _ _ _ _ entry run
  rw [id_value call work pair] at value
  rw [retirementBudget,(id_args call work).2.2] at budget
  obtain ⟨ret,keep⟩ := root.abi _ _ _ _ entry run
  have back : Back s t := by
    refine ⟨?_,keep.registers .x2 rfl,keep.registers .x26 rfl,keep.registers .x19 rfl,
      keep.registers .x9 rfl,keep.registers .x18 rfl,keep.registers .x21 rfl,keep.registers .x20 rfl⟩
    rw [ret,← entry.returnRegister]
  refine ⟨entry,t,xs,run,budget,back.resume arch call,?_,keep.memory,value⟩
  exact Prod.ext (keep.registers .x3 rfl) (keep.registers .x4 rfl)

end Discv5.OnHandshake.RISCV64
