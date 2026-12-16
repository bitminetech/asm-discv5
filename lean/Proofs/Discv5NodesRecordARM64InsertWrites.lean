import Proofs.Discv5NodesRecordARM64Reads
import Proofs.Discv5NodesRecordARM64InsertImage

namespace Discv5.NodesRecord.InsertARM64
open Arm64 Discv5.Baseline Discv5.CandidateInsert.ARM64
open Discv5.NodeAdd.ARM64 (supportedInstruction supportedKind)
open Discv5.Bucket.ARM64 (read32_agrees)

set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

private def PureInstruction : Instr → Prop
  | .nop | .logicalShift .. | .addSubImm .. | .addSubShift .. | .moveWide .. |
    .dataProc3 .. | .dataProc1 .. | .logicalImm .. | .tbz .. | .bCond .. | .b .. | .bl .. | .adr .. | .cbz .. |
    .condSelect .. | .bitfield .. | .dataProc2 .. | .ret .. => True
  | _ => False

/-- Register, branch and load instructions leave the memory object unchanged. -/
private theorem nonstore_memory (program : Program) (s : State) (i : Instr)
    (pure : PureInstruction i) :
    (program.evalInst i s).mem = s.mem := by
  cases i <;> simp only [PureInstruction] at pure <;> try contradiction
  all_goals simp only [Program.evalInst,execInstWithSvc]
  all_goals try simp only [execAddSubImm, execMoveWide, execBitfield, execLogicalShift,
    execAddSubShift, execCondSelect, execLogicalImm, execDataProc1, execDataProc2, execDataProc3]
  all_goals repeat' split <;> simp_all [State.readReg, State.readReg32,
    State.readReg64, State.writeReg, State.writeReg64, State.advancePC, State.setPC, State.setPState]
  all_goals try simp only [State.setPC,State.writeReg64,State.writeReg,State.advancePC]
  all_goals simp only [apply_ite, ite_self]
  all_goals try (repeat' split <;> rfl)

private theorem load_memory (program : Program) (s : State) (w : RegWidth) (sz : MemWidth)
    (signed : Bool) (rt : Reg) (mode : AddrMode) :
    (program.evalInst (.ldr w sz signed rt mode) s).mem = s.mem := by
  simp only [Program.evalInst,execInstWithSvc,execLdr]
  repeat' split <;> simp_all [State.setStatus,State.writeReg,State.writeReg64,State.advancePC]
  all_goals simp only [apply_ite]
  all_goals cases h : (evalAddrMode s mode).2 with
    | none => simp
    | some pair => cases pair with | mk r v => cases r <;> simp

private theorem pair_load_memory (program : Program) (s : State) (rt1 rt2 : Reg) (mode : AddrMode) :
    (program.evalInst (.ldp .W64 false rt1 rt2 mode) s).mem = s.mem := by
  simp only [Program.evalInst,execInstWithSvc,execLdp]
  repeat' split <;> simp_all [State.setStatus,State.writeReg,State.writeReg64,State.advancePC]
  all_goals simp only [apply_ite,ite_self]


private theorem scalar_store_frame (program : Program) (s : State) (sz : MemWidth) (rt : Reg) (mode : AddrMode)
    (p : Address) (size : sz = .B8 ∨ sz = .X64)
    (away : ∀ j < sz.bytes, (evalAddrMode s mode).1 + BitVec.ofNat 64 j ≠ p) :
    (program.evalInst (.str sz rt mode) s).mem.cells p = s.mem.cells p := by
  have outside : (s.mem.writeSized sz (evalAddrMode s mode).1 (s.readReg64 rt)).cells p = s.mem.cells p := by
    rcases size with rfl | rfl
    · have ne : p ≠ (evalAddrMode s mode).1 := by
        have h := away 0 (by decide)
        simpa using h.symm
      simp [Memory.writeSized,Memory.write8,ne]
    · apply Discv5.Bucket.ARM64.write64_outside
      rintro ⟨j,hj,eq⟩
      exact away j hj eq.symm
  simp only [Program.evalInst,execInstWithSvc,execStr]
  repeat' split <;> simp_all [State.setStatus,State.writeReg64,State.advancePC,State.setMem]
  all_goals try simp only [apply_ite,ite_self]
  all_goals cases h : (evalAddrMode s mode).2 with
    | none => simp [h,outside]
    | some pair => cases pair with | mk r v => cases r <;> simp [h,State.writeReg64,State.setPC,State.advancePC,outside]

private theorem pair_store_frame (program : Program) (s : State) (rt1 rt2 : Reg) (mode : AddrMode)
    (p : Address) (away : ∀ j < 16, (evalAddrMode s mode).1 + BitVec.ofNat 64 j ≠ p) :
    (program.evalInst (.stp .W64 rt1 rt2 mode) s).mem.cells p = s.mem.cells p := by
  let a := (evalAddrMode s mode).1
  have first : ¬Discv5.Zero.ARM64.Within a 8 p := by
    rintro ⟨j,hj,eq⟩; exact away j (by omega) eq.symm
  have second : ¬Discv5.Zero.ARM64.Within (a+8#64) 8 p := by
    rintro ⟨j,hj,eq⟩
    have eq' : a + BitVec.ofNat 64 (8+j) = p := by
      simpa [BitVec.ofNat_add,BitVec.add_assoc] using eq.symm
    exact away (8+j) (by omega) eq'
  have outside : ((s.mem.write64 a (s.readReg64 rt1)).write64 (a+8#64) (s.readReg64 rt2)).cells p = s.mem.cells p := by
    rw [Discv5.Bucket.ARM64.write64_outside _ _ _ _ second,Discv5.Bucket.ARM64.write64_outside _ _ _ _ first]
  simp only [Program.evalInst,execInstWithSvc,execStp]
  repeat' split <;> simp_all [State.setStatus,State.writeReg64,State.advancePC,State.setMem,Memory.writeSized]
  all_goals try simp only [apply_ite,ite_self]
  all_goals cases h : (evalAddrMode s mode).2 with
    | none => simp [outside,a]
    | some pair => cases pair with | mk r v => cases r <;> simp [outside,a]


theorem store_frame (s : State) (base : Address) (i : Instr) (a : Address)
    (safe : permitted (storeSite base s.pc) i = true)
    (away : ∀ addr n, (observe base s i).write = some (addr,n) →
      ∀ j < n, addr + BitVec.ofNat 64 j ≠ a) :
    ((program base).evalInst i s).mem.cells a = s.mem.cells a := by
  have kind := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp safe).1).1
  cases i <;> simp only [supportedKind] at kind <;> try contradiction
  all_goals try solve | rw [nonstore_memory _ s _ (by trivial)]
  case ldr w sz signed rt mode => rw [load_memory _ s w sz signed rt mode]
  case str sz rt mode =>
    cases sz <;> simp [permitted] at safe
    all_goals apply scalar_store_frame _ s _ rt mode a
    all_goals first | exact Or.inl rfl | exact Or.inr rfl |
      exact away _ _ (by simp only [observe,safe.2,if_true])
  case ldp w signed rt1 rt2 mode =>
    cases w <;> cases signed <;> try contradiction
    rw [pair_load_memory _ s rt1 rt2 mode]
  case stp w rt1 rt2 mode =>
    cases w <;> try contradiction
    exact pair_store_frame _ s rt1 rt2 mode a (away _ _ rfl)

open Discv5.NodesRecord.ARM64 (Reads)

private theorem scalar_reads (program : Program) (s : State) (sz : MemWidth) (rt : Reg) (mode : AddrMode)
    (size : sz = .B8 ∨ sz = .X64) :
    Reads s.mem (program.evalInst (.str sz rt mode) s).mem := by
  intro p width previous
  have outside : (s.mem.writeSized sz (evalAddrMode s mode).1 (s.readReg64 rt)).canRead p width = true := by
    rcases size with rfl | rfl
    · exact Reads.bytes s.mem (evalAddrMode s mode).1 [(s.readReg64 rt).truncate 8] p width previous
    · exact Reads.word s.mem (evalAddrMode s mode).1 (s.readReg64 rt) p width previous
  simp only [Program.evalInst,execInstWithSvc,execStr]
  repeat' split <;> simp_all [State.setStatus,State.writeReg64,State.advancePC,State.setMem]
  all_goals try simp only [apply_ite,ite_self]
  all_goals cases h : (evalAddrMode s mode).2 with
    | none => simp [h,outside]
    | some pair => cases pair with | mk r v => cases r <;> simp [h,State.writeReg64,State.setPC,State.advancePC,outside]

private theorem pair_reads (program : Program) (s : State) (rt1 rt2 : Reg) (mode : AddrMode) :
    Reads s.mem (program.evalInst (.stp .W64 rt1 rt2 mode) s).mem := by
  intro p width previous
  let a := (evalAddrMode s mode).1
  have outside : ((s.mem.write64 a (s.readReg64 rt1)).write64 (a+8#64) (s.readReg64 rt2)).canRead p width = true :=
    Reads.word _ _ _ p width (Reads.word _ _ _ p width previous)
  simp only [Program.evalInst,execInstWithSvc,execStp]
  repeat' split <;> simp_all [State.setStatus,State.writeReg64,State.advancePC,State.setMem,Memory.writeSized]
  all_goals try simp only [apply_ite,ite_self]
  all_goals cases h : (evalAddrMode s mode).2 with
    | none => simp [outside,a]
    | some pair => cases pair with | mk r v => cases r <;> simp [outside,a]


theorem step_reads (s : State) (base : Address) (i : Instr)
    (safe : permitted (storeSite base s.pc) i = true) :
    Reads s.mem ((program base).evalInst i s).mem := by
  have kind := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp safe).1).1
  cases i <;> simp only [supportedKind] at kind <;> try contradiction
  all_goals try solve | rw [nonstore_memory _ s _ (by trivial)]; exact Reads.refl _
  case ldr w sz signed rt mode =>
    rw [load_memory _ s w sz signed rt mode]
    exact Reads.refl _
  case str sz rt mode =>
    cases sz <;> simp [permitted] at safe
    all_goals apply scalar_reads _ s _ rt mode
    all_goals first | exact Or.inl rfl | exact Or.inr rfl
  case ldp w signed rt1 rt2 mode =>
    cases w <;> cases signed <;> try contradiction
    rw [pair_load_memory _ s rt1 rt2 mode]
    exact Reads.refl _
  case stp w rt1 rt2 mode =>
    cases w <;> try contradiction
    exact pair_reads _ s rt1 rt2 mode

end Discv5.NodesRecord.InsertARM64
