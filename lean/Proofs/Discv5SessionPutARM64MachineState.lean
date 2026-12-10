import Proofs.Discv5SessionPutARM64PeerJoin
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem supported_preserves_extended (base : Address) (s : State) (i : Instr)
    (supported : Discv5.SetEndpoint.ARM64.supportedInstruction i = true) :
    (((program base).evalInst i s).vregs, ((program base).evalInst i s).tpidrEl0,
     ((program base).evalInst i s).fpsr, ((program base).evalInst i s).brk,
     ((program base).evalInst i s).fs, ((program base).evalInst i s).oracleIdx,
     ((program base).evalInst i s).exclFails, ((program base).evalInst i s).trace) =
    (s.vregs,s.tpidrEl0,s.fpsr,s.brk,s.fs,s.oracleIdx,s.exclFails,s.trace) := by
  cases i <;> simp only [Discv5.SetEndpoint.ARM64.supportedInstruction] at supported <;> try contradiction
  all_goals simp only [Program.evalInst,execInstWithSvc]
  all_goals try simp only [execAddSubImm, execMoveWide, execBitfield, execLogicalShift,
    execAddSubShift, execCondSelect, execDataProc2, execDataProc3,execLdr,execStr,execLdp,execStp]
  all_goals repeat' split <;> simp_all [State.setMem, State.readReg, State.readReg32,
    State.readReg64, State.writeReg, State.writeReg64, State.advancePC, State.setPC, State.setPState,
    State.setStatus]
  all_goals try simp only [State.setPC,State.writeReg64,State.writeReg,State.advancePC]
  all_goals simp only [apply_ite, ite_self]
  all_goals try (repeat' split <;> rfl)
  all_goals simp


theorem PatchClassified.extended {base stop : Address} {s t : State} {events : List Access}
    (run : PatchClassified base stop s events t) :
    (t.vregs,t.tpidrEl0,t.fpsr,t.brk,t.fs,t.oracleIdx,t.exclFails,t.trace) =
    (s.vregs,s.tpidrEl0,s.fpsr,s.brk,s.fs,s.oracleIdx,s.exclFails,s.trace) := by
  induction run with
  | done => rfl
  | @next current final i trace live away fetch member supported agree rest ih =>
    exact ih.trans (supported_preserves_extended base current i supported)


def stable18Mode : AddrMode → Bool
  | .PreIndex r _ | .PostIndex r _ => r != .gpr 18
  | _ => true

def stable18 : Instr → Bool
  | .adr _ rd _ | .addSubImm _ _ rd _ _ _ | .moveWide _ _ rd _ _ |
    .bitfield _ _ rd _ _ _ | .logicalShift _ _ rd _ _ _ _ |
    .addSubShift _ _ rd _ _ _ _ | .condSelect _ _ rd _ _ _ |
    .dataProc2 _ _ rd _ _ | .dataProc3 _ _ rd _ _ _ => rd != .gpr 18
  | .ldr _ _ _ rt m => rt != .gpr 18 && stable18Mode m
  | .str _ _ m => stable18Mode m
  | .ldp _ _ a b m => a != .gpr 18 && b != .gpr 18 && stable18Mode m
  | .stp _ _ _ m => stable18Mode m
  | .b .. | .bl .. | .bCond .. | .cbz .. | .ret .. => true
  | _ => false

theorem linked_stable18 (i : Instr)
    (member : i ∈ instructions ∨ findLinkedInstruction i ∨ i ∈ Discv5.Copy.ARM64.instructions) : stable18 i = true := by
  have a : instructions.all stable18 = true := by decide +kernel
  have b : Discv5.SessionFind.ARM64.instructions.all stable18 = true := by decide +kernel
  have c : Discv5.Model.ByteEqual.ARM64.instructions.all stable18 = true := by decide +kernel
  have d : Discv5.Copy.ARM64.instructions.all stable18 = true := by decide +kernel
  rcases member with h | h | h
  · exact List.all_eq_true.mp a i h
  · rcases h with h | h
    · exact List.all_eq_true.mp b i h
    · exact List.all_eq_true.mp c i h
  · exact List.all_eq_true.mp d i h

end Discv5.SessionPut.ARM64
