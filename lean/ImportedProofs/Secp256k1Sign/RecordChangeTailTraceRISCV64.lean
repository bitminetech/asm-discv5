import ImportedProofs.Secp256k1Sign.RecordChangeSignTraceRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeFailureRISCV64

namespace Discv5.RecordChange.RISCV64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address)
open LeanRV64D Crypto.RISCV64
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (TranslatedMemory)

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {layout : TranslatedMemory} {p : Placement} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Discv5.Reseed.RISCV64 (VirtualState NativeEffects)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Crypto.RISCV64.SailPort
variable {s q t v : CPU} {sk : Vector UInt8 32}




def rollbackState (q : CPU) : Block → CPU
  | .call .restore => applyArgs restoreArgs q
  | _ => q

def checked (q : CPU) := (checkStatus true).step q

def emitState (q v : CPU) : Block → CPU
  | .emit => checked q
  | .call .emit => (⟨.add 10 0 26,2⟩ : Instruction).step (checked q)
  | _ => v

theorem Recovery.Failed.positions
    (bad : Recovery.Failed s q x req sk)
    (b : Block) (present : b ∈ rollbackBlocks) :
    Positioned (addresses s) (rollbackState q b) b := by
  simp [rollbackBlocks] at present
  rcases present with rfl | rfl
  · exact ⟨bad.ip,trivial⟩
  · obtain ⟨pc,_,stack,_⟩ := restore_args q
    refine ⟨?_,trivial⟩
    change (applyArgs restoreArgs q).pc = _
    rw [pc,bad.ip,BitVec.add_assoc];rfl

theorem decrement_position
    (pc : q.pc = s.pc + 118)
    (root : q.reg 18 = rootPtr s)
    (bad : q.reg 10#5 ≠ 0#64) :
    Positioned (addresses s) (checked q) .decrement := by
  rw [checked,status_effect q true s.pc pc,if_neg bad]
  exact ⟨rfl,root⟩

theorem publish_positions
    (pc : q.pc = s.pc + 118)
    (ok : q.reg 10#5 = 0#64)
    (back : v.pc = s.pc + 126)
    (b : Block) (present : b ∈ publishBlocks) :
    Positioned (addresses s) (emitState q v b) b := by
  have first : Positioned (addresses s) (checked q) .emit := by
    rw [checked,status_effect q true s.pc pc,if_pos ok]
    exact ⟨rfl,trivial⟩
  have call : Positioned (addresses s) ((⟨.add 10 0 26,2⟩ : Instruction).step (checked q)) (.call .emit) := by
    refine ⟨?_,trivial⟩
    change (checked q).pc + 2 = _
    rw [first.pc,BitVec.add_assoc];rfl
  simp [publishBlocks] at present
  rcases present with rfl | rfl | rfl
  · exact first
  · exact call
  · exact ⟨back,trivial⟩

theorem exit_position
    (pc : v.pc = s.pc + 152) (stack : v.reg 2 = frameSP s) :
    Positioned (addresses s) v .exit :=
  ⟨pc,stack⟩

end Discv5.RecordChange.RISCV64
