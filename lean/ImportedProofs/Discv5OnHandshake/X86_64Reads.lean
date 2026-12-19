import ImportedProofs.Discv5OnHandshake.X86_64Peers
import ImportedProofs.Discv5OnHandshake.Selection

namespace Discv5.OnHandshake.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

variable {l : Layout} {d : SendMessage.Input} {q : Pointers} {v : Word} {initial s : Cpu}
open Crypto.X86_64 (byteView byteView_read64)

theorem Positioned.checkLength (h : Positioned initial l q 18 s)
    (entry : SaveEntry initial)
    (value : (byteView s.mem).read64 (q.work + 352) = v)
    (valid : canonical (sitePC initial.rip 36) = true) :
    let t := absentRecordState initial.rip v s
    Replay initial.rip (continuation initial) s
      (absentRecordTrace initial.rip (q.work + 352)) t ∧
    Positioned initial l q (absentRecordTarget v) t ∧ t.mem = s.mem := by
  rw [← byteView_read64,← h.ctx.work] at value
  obtain ⟨path,last⟩ := absentRecord_run entry h.cursor value valid
  rw [h.ctx.work] at path
  refine ⟨path,⟨last,h.sp,⟨⟨h.ctx.work,h.ctx.state,h.ctx.slot,h.ctx.key,h.ctx.flag⟩,h.ctx.sender⟩⟩,rfl⟩

theorem Positioned.checkVerdict (h : Positioned initial l q 50 s)
    (entry : SaveEntry initial)
    (value : (byteView s.mem).read64 (q.work + 11016) = v)
    (valid : canonical (sitePC initial.rip 90) = true) :
    let t := badSignatureState initial.rip v s
    Replay initial.rip (continuation initial) s
      (badSignatureTrace initial.rip (q.work + 11016)) t ∧
    Positioned initial l q (badSignatureTarget v) t ∧ t.mem = s.mem := by
  rw [← byteView_read64,← h.ctx.work] at value
  obtain ⟨path,last⟩ := badSignature_run entry h.cursor value valid
  rw [h.ctx.work] at path
  refine ⟨path,⟨last,h.sp,⟨⟨h.ctx.work,h.ctx.state,h.ctx.slot,h.ctx.key,h.ctx.flag⟩,h.ctx.sender⟩⟩,rfl⟩

end Discv5.OnHandshake.X86_64
