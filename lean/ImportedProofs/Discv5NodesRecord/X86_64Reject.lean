import ImportedProofs.Discv5NodesRecord.X86_64DecoderRun
import Proofs.Discv5NodesRecordX86_64Return
import Proofs.Discv5NodesRecordDecision

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.X86_64 (atBase)
open X86
open Discv5.NodeAdd.X86_64 (continuation Nonvolatile)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layout} {d : Descriptor l} {s u : Cpu}

theorem DecodeResume.retained (resume : DecodeResume d s u) (v : l.Valid) :
    Retained d s u := by
  exact ⟨fun a out => resume.frame a (out.record v) out.link (out.scratch v) (out.output v) out.decoder⟩

theorem DecodeResume.reject (resume : DecodeResume d s u) (v : l.Valid)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    (canonicalExit : canonical (sitePC s.rip 96) = true)
    (bad : u.regs.rax ≠ 0#64) :
    (∀ i, reference decompressKey verifySignature i l.descriptor = ignored i) ∧
    ∃ t, Replay s.rip (continuation s) u (selectTrace s.rip ++ finishTrace s) t ∧
      t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧ t.ms = none ∧
      t.mem = u.mem ∧ t.regs.rax = u.regs.rax ∧ Nonvolatile s t ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s := by
  have keep := resume.retained v
  have cursor : Cursor s 40 u := ⟨resume.pc,resume.live,keep.image h loan⟩
  obtain ⟨path,next⟩ := select_run h.save cursor canonicalExit
  rw [statusTarget,if_neg bad] at next
  have restore : Retained d s (selectedStatus s.rip u) := ⟨keep.cells⟩
  obtain ⟨t,tail,ret,sp,live,mem,value,saved,platform⟩ :=
    resume_exit v h loan restore next.pc next.live resume.sp
  exact ⟨fun _ => Descriptor.rejected (d := d) (resume.result.skip bad),
    t,path.append tail,ret,sp,live,mem,value,saved,(platform_of_node platform).trans resume.platform⟩

end Discv5.NodesRecord.X86_64
