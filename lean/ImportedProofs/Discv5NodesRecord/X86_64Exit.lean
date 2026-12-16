import Proofs.Discv5NodesRecordX86_64Port
import Proofs.Discv5NodesRecordResident
import Proofs.Discv5OnAddNodeX86_64Snapshot
import ImportedProofs.Discv5NodesRecord.X86_64Gate
import Proofs.Discv5NodesRecordX86_64Return
import Proofs.Discv5NodesRecordX86_64Endpoint
import Proofs.Discv5OnAddNodeStable

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.X86_64 (atBase)
open X86
open Discv5.NodeAdd.X86_64 (continuation Nonvolatile)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layout} {d : Descriptor l} {s u : Cpu}

open Discv5.OnAddNode (RecordAt Published selected)
open Discv5.Bucket.X86_64 (offset_in writeN_outside read_write_word)

open Discv5.OnAddNode.X86_64 (reader)

variable {r : ENRDecode.CheckedRecord}

def Restored (s t : Cpu) : Prop :=
  t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧ t.ms = none ∧
      Nonvolatile s t ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s

theorem Checkpoint.leave (resume : Checkpoint d s u r 96)
    (v : l.Valid) (h : HeaderEntry l s) (loan : ReturnLoad l s) :
    ∃ t, Replay s.rip (continuation s) u (finishTrace s) t ∧ Restored s t ∧ t.mem = u.mem := by
  obtain ⟨t,tail,pc,sp,live,mem,_,regs,platform⟩ :=
    resume_exit v h loan resume.retained resume.pc resume.live resume.sp
  exact ⟨t,tail,⟨pc,sp,live,regs,(platform_of_node platform).trans resume.platform⟩,mem⟩

theorem EndpointResume.decide_port (v : l.Valid)  (resume : EndpointResume d s u r)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    (canonicalExit : canonical (sitePC s.rip 96) = true) :
    (∃ t, Replay s.rip (continuation s) u (gateTrace l s.rip r) t ∧
      Checkpoint d s t r 49 ∧ t.mem = u.mem ∧ (endpointOf r).1 ≠ 0#64 ∧
      1024 < (endpointOf r).2.port.toNat) ∨
    ((∀ i, reference decompressKey verifySignature i l.descriptor = ignored i) ∧
      ∃ t, Replay s.rip (continuation s) u (gateTrace l s.rip r ++ finishTrace s) t ∧
        Restored s t ∧ t.mem = u.mem) := by
  obtain ⟨a,run,next,same⟩ := resume.gate h loan canonicalExit
  rcases gate_site r with ⟨ok,present,high⟩ | ⟨exit,bad⟩
  · rw [ok] at next
    exact .inl ⟨a,run,next,same,present,high⟩
  · rw [exit] at next
    obtain ⟨t,tail,done,mem⟩ := next.leave v h loan
    exact .inr ⟨fun i => Descriptor.bypassed (d := d) resume.ok (bad i),
      t,run.append tail,done,mem.trans same⟩

end Discv5.NodesRecord.X86_64
