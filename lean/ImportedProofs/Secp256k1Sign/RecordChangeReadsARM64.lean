import ImportedProofs.Secp256k1Sign.RecordChangeRoundARM64

namespace Discv5.RecordChange.ARM64

open Arm64 Discv5.Baseline
open Crypto.ARM64.Imported (canRead_write64)
open Discv5.Bucket.ARM64 (write_bytes_preserves_read)

set_option maxHeartbeats 4000000
set_option maxRecDepth 36000

/-- The setters may touch any part of their own stack and the ENR table.
    Stores preserve readability even for spans crossing a modified byte. -/
def Reads (m n : Memory) := ∀ p w, m.canRead p w = true → n.canRead p w = true

theorem Reads.trans {m n k : Memory} (h : Reads m n) (g : Reads n k) : Reads m k :=
  fun p w ok => g p w (h p w ok)

def allowed : Instr → Bool
  | .ldr .. | .str .B8 .. | .str .X64 .. | .ldp .W64 false .. | .stp .W64 .. |
    .addSubImm .. | .addSubShift .. | .logicalShift .. | .moveWide .. | .dataProc3 .. |
    .condSelect .. | .b .. | .bl .. | .bCond .. | .cbz .. | .adr .. | .ret .. => true
  | _ => false

private theorem plain (p : Program) (s : State) (i : Instr)
    (safe : allowed i = true) (store : ∀ w r mode, i ≠ .str w r mode)
    (pair : ∀ w u v mode, i ≠ .stp w u v mode) :
    (p.evalInst i s).mem = s.mem := by
  cases i <;> simp only [allowed,Bool.false_eq_true] at safe
  case str => exact (store _ _ _ rfl).elim
  case stp => exact (pair _ _ _ _ rfl).elim
  all_goals
    simp only [Program.evalInst,execInstWithSvc,execLdr,execLdp,execAddSubImm,execAddSubShift,
      execLogicalShift,execMoveWide,execDataProc3,execCondSelect]
    repeat' first | rfl | split

private theorem scalar_reads (program : Program) (s : State) (sz : MemWidth) (rt : Reg) (mode : AddrMode)
    (size : sz = .B8 ∨ sz = .X64) :
    Reads s.mem (program.evalInst (.str sz rt mode) s).mem := by
  intro p width previous
  have outside : (s.mem.writeSized sz (evalAddrMode s mode).1 (s.readReg64 rt)).canRead p width = true := by
    rcases size with rfl | rfl
    · exact write_bytes_preserves_read s.mem (evalAddrMode s mode).1 p [(s.readReg64 rt).truncate 8] width previous
    · exact canRead_write64 s.mem (evalAddrMode s mode).1 (s.readReg64 rt) p width previous
  simp only [Program.evalInst,execInstWithSvc,execStr]
  repeat' split <;> simp_all [State.setStatus,State.writeReg64,State.advancePC,State.setMem]

private theorem pair_reads (program : Program) (s : State) (rt1 rt2 : Reg) (mode : AddrMode) :
    Reads s.mem (program.evalInst (.stp .W64 rt1 rt2 mode) s).mem := by
  intro p width previous
  let a := (evalAddrMode s mode).1
  have outside : ((s.mem.write64 a (s.readReg64 rt1)).write64 (a+8#64) (s.readReg64 rt2)).canRead p width = true :=
    canRead_write64 _ _ _ p width (canRead_write64 _ _ _ p width previous)
  simp only [Program.evalInst,execInstWithSvc,execStp]
  repeat' split <;> simp_all [State.setStatus,State.writeReg64,State.advancePC,State.setMem,Memory.writeSized]
  all_goals cases h : (evalAddrMode s mode).2 with
    | none => simp [outside,a]
    | some pair => cases pair with | mk r v => cases r <;> simp [outside,a]

theorem step_reads (p : Program) (s : State) (i : Instr) (ok : allowed i = true) :
    Reads s.mem (p.evalInst i s).mem := by
  by_cases str : ∃ w r mode, i = .str w r mode
  · obtain ⟨w,r,mode,rfl⟩ := str
    apply scalar_reads
    cases w <;> simp_all [allowed]
  by_cases stp : ∃ w u v mode, i = .stp w u v mode
  · obtain ⟨w,u,v,mode,rfl⟩ := stp
    cases w <;> simp only [allowed,Bool.false_eq_true] at ok
    exact pair_reads _ _ _ _ _
  push Not at str stp
  rw [plain p s i ok str stp]
  exact fun _ _ h => h

end Discv5.RecordChange.ARM64
