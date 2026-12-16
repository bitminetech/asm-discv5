import Proofs.Discv5NodesRecordARM64Port
import Proofs.Discv5NodesRecordResident
import Proofs.Discv5OnAddNodeARM64Snapshot
import ImportedProofs.Discv5NodesRecord.ARM64Gate
import Proofs.Discv5NodesRecordARM64Return
import Proofs.Discv5NodesRecordARM64Endpoint
import Proofs.Discv5OnAddNodeStable

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.ARM64 (atBase)
open Arm64
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layout} {d : Descriptor l} {s u : State}

open Discv5.OnAddNode (RecordAt Published selected)

open Discv5.OnAddNode.ARM64 (reader)

variable {r : ENRDecode.CheckedRecord}

def Restored (s t : State) : Prop :=
  t.pc = continuation s ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18) ∧
      NodeFind.ARM64.keptMachine t = NodeFind.ARM64.keptMachine s

theorem Checkpoint.leave (resume : Checkpoint d s u r 112)
    (v : l.Valid) (h : HeaderEntry l s) (loan : ReturnLoad l s) :
    ∃ t, Replay s.pc (continuation s) u (finishTrace s) t ∧ Restored s t ∧ t.mem = u.mem := by
  obtain ⟨t,tail,pc,sp,live,mem,_,regs,x18,platform⟩ :=
    resume_exit v h loan resume.retained resume.pc resume.live resume.sp
  exact ⟨t,tail,⟨pc,sp,live,regs,x18.trans resume.fixed,platform.trans resume.platform⟩,mem⟩

theorem EndpointResume.decide_port (v : l.Valid)  (resume : EndpointResume d s u r)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    (grant : u.mem.canRead (l.workspace.base+13240#64) 8 = true) :
    (∃ t, Replay s.pc (continuation s) u (gateTrace l s.pc r) t ∧
      Checkpoint d s t r 61 ∧ t.mem = u.mem ∧ (endpointOf r).1 ≠ 0#64 ∧
      1024 < (endpointOf r).2.port.toNat) ∨
    ((∀ i, reference decompressKey verifySignature i l.descriptor = ignored i) ∧
      ∃ t, Replay s.pc (continuation s) u (gateTrace l s.pc r ++ finishTrace s) t ∧
        Restored s t ∧ t.mem = u.mem) := by
  obtain ⟨a,run,next,same⟩ := resume.gate h loan grant
  rcases gate_site r with ⟨ok,present,high⟩ | ⟨exit,bad⟩
  · rw [ok] at next
    exact .inl ⟨a,run,next,same,present,high⟩
  · rw [exit] at next
    obtain ⟨t,tail,done,mem⟩ := next.leave v h loan
    exact .inr ⟨fun i => Descriptor.bypassed (d := d) resume.ok (bad i),
      t,run.append tail,done,mem.trans same⟩

end Discv5.NodesRecord.ARM64
