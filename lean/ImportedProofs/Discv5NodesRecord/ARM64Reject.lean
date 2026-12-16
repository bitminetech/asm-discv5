import ImportedProofs.Discv5NodesRecord.ARM64DecoderRun
import Proofs.Discv5NodesRecordARM64Return
import Proofs.Discv5NodesRecordDecision

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.ARM64 (atBase)
open Arm64
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layout} {d : Descriptor l} {s u : State}

theorem DecodeResume.retained (resume : DecodeResume d s u) (v : l.Valid) :
    Retained l s u := by
  exact ⟨fun a out => resume.frame a (out.record v) (out.scratch v) (out.output v) out.decoder,resume.perm⟩

theorem DecodeResume.reject (resume : DecodeResume d s u) (v : l.Valid)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    (bad : (u.readReg64 .x0) ≠ 0#64) :
    (∀ i, reference decompressKey verifySignature i l.descriptor = ignored i) ∧
    ∃ t, Replay s.pc (continuation s) u (selectTrace s.pc ++ finishTrace s) t ∧
      t.pc = continuation s ∧ t.sp = s.sp ∧ t.status = .Running ∧
      t.mem = u.mem ∧ t.readReg64 .x0 = u.readReg64 .x0 ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18) ∧
      NodeFind.ARM64.keptMachine t = NodeFind.ARM64.keptMachine s := by
  have keep := resume.retained v
  have cursor : Cursor s 49 u := ⟨resume.pc,resume.live,keep.image h loan⟩
  obtain ⟨path,next⟩ := select_run h.save cursor
  rw [statusTarget,if_neg bad] at next
  have restore : Retained l s (selectedStatus s.pc u) := ⟨keep.cells,keep.perm⟩
  obtain ⟨t,tail,ret,sp,live,mem,value,saved,fixed,platform⟩ :=
    resume_exit v h loan restore next.pc next.live resume.sp
  exact ⟨fun _ => Descriptor.rejected (d := d) (resume.result.skip bad),
    t,path.append tail,ret,sp,live,mem,value,saved,fixed.trans resume.x18,platform.trans resume.platform⟩

end Discv5.NodesRecord.ARM64
