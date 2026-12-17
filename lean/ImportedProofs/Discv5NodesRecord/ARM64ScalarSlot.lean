import ImportedProofs.Discv5NodesRecord.ARM64Slot

namespace Discv5.ENRDecode.ARM64.Architectural
open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked

set_option maxRecDepth 20000
set_option maxHeartbeats 2600000

open Crypto.Poly1305.ARM64 (localInstruction)

private theorem cleanIf (p : Prop) [Decidable p] (a b : State) :
    clean (if p then a else b) = if p then clean a else clean b := by
  split <;> rfl

private theorem ordinary (op : Instr) (permitted : localInstruction op = true) (s : State) :
    replayExec op (clean s) = clean (replayExec op s) := by
  cases op <;> first | exact Bool.noConfusion permitted | skip
  all_goals clear permitted
  case ldp w signed a b addr =>
    obtain ⟨ea, wb, h⟩ : ∃ ea wb, evalAddrMode s addr = (ea, wb) :=
      ⟨_,_,rfl⟩
    cases wb <;> simp only [replayExec,execInstWithSvc,execLdp,address,alignment,h,mem,
      cleanIf,advance,write,write64,setStatus]
  all_goals as_aux_lemma =>
    all_goals simp only [replayExec,execInstWithSvc,execAddSubImm,execLogicalImm,
      execMoveWide,execBitfield,execLogicalShift,execAddSubShift,execAddSubExt,
      execDataProc1,execDataProc3,execAddSubCarry,execCondSelect,
      execLdr,execStr,execStp,read64,read32,read,pc,flags,mem,address,alignment]
    all_goals repeat' split
    all_goals simp_all only [write64,write,setMem,setPC,advance,setFlags,setStatus,
      Bool.false_eq_true,↓reduceIte]

private theorem shift (a b c : Reg) (s : State) :
    replayExec (.dataProc2 .W64 .LSRV a b c) (clean s) =
      clean (replayExec (.dataProc2 .W64 .LSRV a b c) s) := by
  simp only [replayExec,execInstWithSvc,execDataProc2,read,write,advance]

/-- Normalization commutes with every scalar instruction admitted by
    the linked decoder image, including its cryptographic callees. -/
theorem step (op : Instr) (ok : scalarOpcode op = true) (s : State) :
    replayExec op (clean s) = clean (replayExec op s) := by
  rcases Bool.or_eq_true_iff.mp ok with normal | special
  · exact ordinary op (Bool.and_eq_true_iff.mp normal).1 s
  iterate 6
    rcases Bool.or_eq_true_iff.mp special with special | h
    swap
    · cases of_decide_eq_true h; exact shift _ _ _ s
  cases op <;> first | exact Bool.noConfusion special | skip
  all_goals simp only [replayExec,execInstWithSvc,read64,pc]
  all_goals repeat' split
  all_goals simp_all only [write64,setPC,advance]

end Discv5.ENRDecode.ARM64.Architectural
