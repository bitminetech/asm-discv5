import ImportedProofs.Secp256k1Sign.RecordChangeSignTraceARM64
import ImportedProofs.Secp256k1Sign.RecordChangeFailureARM64

namespace Discv5.RecordChange.ARM64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {base : Address} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Crypto.Baseline (AccessEvent)
variable {s q t v : State} {sk : Vector UInt8 32}



open Crypto.X25519.Mul.ARM64 (mov)
open Discv5.IDVerify.ARM64 (move_effect)
def rollbackState (q : State) : Block → State
  | .call .restore => runDecoded restoreArgs q
  | _ => q

def checked (q : State) := runDecoded [checkStatus true] q

def emitState (q v : State) : Block → State
  | .emit => checked q
  | .call .emit => runDecoded [mov .x0 .x28] (checked q)
  | _ => v

theorem Recovery.Failed.positions
    (bad : Recovery.Failed s q x req sk)
    (b : Block) (present : b ∈ rollbackBlocks) :
    Positioned (addresses s) x req sk (rollbackState q b) b := by
  simp [rollbackBlocks] at present
  rcases present with rfl | rfl
  · exact ⟨bad.ip,bad.stack,trivial,trivial⟩
  · obtain ⟨pc,_,stack,_⟩ := restore_args q
    refine ⟨?_,stack.trans bad.stack,trivial,trivial⟩
    change (runDecoded restoreArgs q).pc = _
    rw [pc,bad.ip,BitVec.add_assoc];rfl

theorem decrement_position {x : Input} {req : Request} {sk : Vector UInt8 32}
    (pc : q.pc = s.pc + 140)
    (top : q.sp = s.sp - 96)
    (root : q.readReg64 .x20 = rootPtr s)
    (bad : q.readReg64 .x0 ≠ 0#64)
    (access : WritableSeq q.mem (rootPtr s)) :
    Positioned (addresses s) x req sk (checked q) .decrement := by
  rw [checked,status_effect q true s.pc pc,if_neg bad]
  refine ⟨rfl,top,?_,root⟩
  change WritableSeq q.mem (q.readReg64 .x20)
  rw [root];exact access

theorem publish_positions {x : Input} {req : Request} {sk : Vector UInt8 32}
    (pc : q.pc = s.pc + 140)
    (top : q.sp = s.sp - 96)
    (ok : q.readReg64 .x0 = 0#64)
    (back : v.pc = s.pc + 152)
    (stack : v.sp = s.sp - 96)
    (b : Block) (present : b ∈ publishBlocks) :
    Positioned (addresses s) x req sk (emitState q v b) b := by
  have first : Positioned (addresses s) x req sk (checked q) .emit := by
    rw [checked,status_effect q true s.pc pc,if_pos ok]
    exact ⟨rfl,top,trivial,trivial⟩
  have call : Positioned (addresses s) x req sk (runDecoded [mov .x0 .x28] (checked q)) (.call .emit) := by
    rw [show runDecoded [mov .x0 .x28] (checked q) =
      ((checked q).writeReg64 .x0 ((checked q).readReg64 .x28)).advancePC from move_effect _ 0 28]
    refine ⟨?_,first.stack,trivial,trivial⟩
    change (checked q).pc + 4 = _
    rw [first.pc,BitVec.add_assoc];rfl
  simp [publishBlocks] at present
  rcases present with rfl | rfl | rfl
  · exact first
  · exact call
  · exact ⟨back,stack,trivial,trivial⟩

theorem exit_position {x : Input} {req : Request} {sk : Vector UInt8 32}
    (pc : v.pc = s.pc + 184) (stack : v.sp = s.sp - 96)
    (saved : StackSaved s v) (access : BlockAccess v .exit) :
    Positioned (addresses s) x req sk v .exit :=
  ⟨pc,stack,access,frame_slots saved stack 1⟩

end Discv5.RecordChange.ARM64
