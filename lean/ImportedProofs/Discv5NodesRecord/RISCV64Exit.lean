import Proofs.Discv5NodesRecordRISCV64Port
import Proofs.Discv5NodesRecordResident
import Proofs.Discv5OnAddNodeRISCV64Snapshot
import ImportedProofs.Discv5NodesRecord.RISCV64Gate
import Proofs.Discv5NodesRecordRISCV64Return
import Proofs.Discv5NodesRecordRISCV64Endpoint
import Proofs.Discv5OnAddNodeStable

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.RISCV64 (atBase)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s u : Machine}

open Discv5.OnAddNode (RecordAt Published selected)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.NodeAdd.RISCV64 (endpointPlacement)

variable {r : ENRDecode.CheckedRecord}

def Restored (p : Placement) (s t : Machine) : Prop :=
  Live p s t ∧ t.regs.get? .PC = some (link s) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ i < 13, savedGpr t i = savedGpr s i)

theorem Checkpoint.leave (resume : Checkpoint d p base s u r 133)
    (h : HeaderEntry l p s base) (loan : ReturnLoad l p base s) :
    ∃ t, BodyReplay base (link s) u (exitTrace s base) t ∧ Restored p s t ∧ t.mem = u.mem := by
  obtain ⟨t,tail,live,mem,pc,_,sp,regs⟩ :=
    resume_exit h loan resume.retained resume.pc resume.live resume.sp
  exact ⟨t,tail,⟨live,pc,sp,regs⟩,mem⟩

theorem EndpointResume.decide_port  (resume : EndpointResume d p base s u r)
    (h : HeaderEntry l p s base) (loan : ReturnLoad l p base s)
    (grant : ∀ t, Kept u t → t.mem = u.mem → WordRead p t ((l.workspace.base+13240#64)+0#64)) :
    (∃ t, BodyReplay base (link s) u (gateTrace l base r) t ∧
      Checkpoint d p base s t r 75 ∧ t.mem = u.mem ∧ (endpointOf r).1 ≠ 0#64 ∧
      1024 < (endpointOf r).2.port.toNat) ∨
    ((∀ i, reference decompressKey verifySignature i l.descriptor = ignored i) ∧
      ∃ t, BodyReplay base (link s) u (gateTrace l base r ++ exitTrace s base) t ∧
        Restored p s t ∧ t.mem = u.mem) := by
  obtain ⟨a,run,next,same⟩ := resume.gate h loan grant
  rcases gate_site r with ⟨ok,present,high⟩ | ⟨exit,bad⟩
  · rw [ok] at next
    exact .inl ⟨a,run,next,same,present,high⟩
  · rw [exit] at next
    obtain ⟨t,tail,done,mem⟩ := next.leave h loan
    exact .inr ⟨fun i => Descriptor.bypassed (d := d) resume.ok (bad i),
      t,run.append tail,done,mem.trans same⟩

end Discv5.NodesRecord.RISCV64
