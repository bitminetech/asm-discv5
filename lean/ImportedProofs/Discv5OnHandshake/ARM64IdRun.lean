import ImportedProofs.Discv5OnHandshake.ARM64IdEntry

namespace Discv5.OnHandshake.ARM64
open SendMessage (Layout)
open ENRDecode (CheckedRecord)
open Discv5.Model.ByteEqual.ARM64
open Discv5.Requirements.ByteEqual.ARM64
open PacketEncode.ARM64 (fixedRegs)
open Arm64

set_option maxHeartbeats 2200000
set_option maxRecDepth 22000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {r : CheckedRecord} {s t : State}

theorem id_run (v : l.Valid d) (arch : l.isa = .arm64)
    (call : AtChild base l q .equal s) (work : q.work = l.scratch.base)
    (pair : IdPair l i r s.mem) (host : IdHost l s) :
    Entry s ∧ ∃ t xs, Completed s t xs ∧ xs.length = 229 ∧
      Resume base l q .equal t ∧ fixedRegs t = fixedRegs s ∧ t.mem = s.mem ∧
      t.readReg64 .x0 = identityBit i r := by
  have entry := id_entry v call work host
  have root := _root_.ARM64.discv5_equal.equal
  obtain ⟨t,xs,run,_,budget⟩ := (root.termination _ entry).1
  have value := root.reference _ _ _ entry run
  rw [id_value call work pair] at value
  rw [retirementBudget,(id_args call work).2.2] at budget
  obtain ⟨pc,keep,sp⟩ := root.abi _ _ _ entry run
  have reg (j : BitVec 5) (h : 6 ≤ j.toNat) :
      t.regs.read j = s.regs.read j :=
    keep.registers j (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega)
      (by bv_omega) (by bv_omega)
  have back : Back s t := ⟨pc,sp,(congrArg (a₁ := ambient t) (a₂ := ambient s) State.status keep.ambientEq).trans call.live,
    reg 28 (by decide),reg 21 (by decide),reg 19 (by decide),reg 20 (by decide),
    reg 23 (by decide),reg 22 (by decide)⟩
  refine ⟨entry,t,xs,run,budget,back.resume arch call,?_,congrArg (a₁ := ambient t) (a₂ := ambient s) State.mem keep.ambientEq,value⟩
  exact Prod.ext (congrArg (a₁ := ambient t) (a₂ := ambient s) State.vregs keep.ambientEq)
    (Prod.ext (congrArg (a₁ := ambient t) (a₂ := ambient s) State.fpsr keep.ambientEq)
      (Prod.ext (congrArg (a₁ := ambient t) (a₂ := ambient s) State.tpidrEl0 keep.ambientEq) (reg 18 (by decide))))

end Discv5.OnHandshake.ARM64
