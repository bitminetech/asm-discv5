import ImportedProofs.Secp256k1Sign.RecordChangeInvariant
import ImportedProofs.Secp256k1Sign.RecordChangeRejoinARM64
import ImportedProofs.Secp256k1Sign.RecordChangeSuccessARM64
import ImportedProofs.Secp256k1Sign.RecordChangeUndoARM64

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
variable {parent : Address} {s : State}

theorem Rejoined.branch {a : NestedBuild l base (Change.next x req.writes)} {e : a.Environment}
    {tick v tr xs}
    (h : Rejoined (req := req) parent s a before saved capacity used e tick v tr xs)
    (ordered : Ordered x) (valid : req.Valid) (room : full x req.writes = false)
    (read : (runDecoded RecordBuild.ARM64.leave v).mem.canRead (s.readReg64 .x20 + 104) 8 = true)
    (write : (runDecoded RecordBuild.ARM64.leave v).mem.canWrite (s.readReg64 .x20 + 104) 8 = true) :
    let q := (runDecoded RecordBuild.ARM64.leave v)
    (route x req a.key = .published ∧
      let t := toEmit (runDecoded [checkStatus true] q)
      t.pc = parent - BitVec.ofNat 64 (distance .emit) ∧ t.readReg64 .lr = parent + 152 ∧
      t.readReg64 .x0 = q.readReg64 .x28 ∧ t.sp = q.sp ∧ t.status = q.status ∧ t.mem = q.mem ∧
      Resume before saved x req.writes a.key capacity used (stateAt t.mem (q.readReg64 .x20)) 0) ∨
    (route x req a.key = .failed ∧
      let t := unbuild q
      t.pc = parent + 168 ∧ t.sp = q.sp ∧ t.status = q.status ∧
      t.readReg64 .x20 = q.readReg64 .x20 ∧ t.readReg64 .x21 = q.readReg64 .x21 ∧
      Rejection x req a.key before saved (stateAt t.mem (t.readReg64 .x20))) := by
  rcases Resume.branch (req := req) h.resumed ordered valid room h.status with ⟨done,ok⟩ | ⟨failed,bad⟩
  · exact .inl ⟨done,successful_build (req := req) h.pc ok h.resumed⟩
  · exact .inr ⟨failed,failed_build (req := req) h.pc bad
      (by rw [h.root];exact read) (by rw [h.root];exact write) h.resumed⟩

end Discv5.RecordChange.ARM64
