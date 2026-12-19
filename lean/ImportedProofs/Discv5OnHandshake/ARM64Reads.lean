import ImportedProofs.Discv5OnHandshake.ARM64Peers
import ImportedProofs.Discv5OnHandshake.Selection

namespace Discv5.OnHandshake.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

variable {l : Layout} {d : SendMessage.Input} {q : Pointers} {v : Word} {initial s : State}

theorem Positioned.checkLength (h : Positioned initial l q 17 s)
    (entry : SaveEntry initial)
    (value : s.mem.read64 (q.work + 352) = v)
    (grant : s.mem.canRead (q.work + 352) 8 = true) :
    let t := absentRecordState initial.pc v (readCountState initial.pc v s)
    Replay initial.pc (continuation initial) s
      (readCountTrace initial.pc (q.work + 352) ++ absentRecordTrace initial.pc) t ∧
    Positioned initial l q (absentRecordTarget v) t ∧ t.mem = s.mem := by
  obtain ⟨a,ca⟩ := readCount_run entry h.cursor (congrArg (· + 352) h.ctx.work) value grant
  obtain ⟨b,last⟩ := absentRecord_run (v := v) entry ca rfl
  refine ⟨a.append b,⟨last,h.sp,⟨⟨h.ctx.work,h.ctx.state,h.ctx.slot,h.ctx.key,h.ctx.flag⟩,h.ctx.sender⟩⟩,rfl⟩

theorem Positioned.checkVerdict (h : Positioned initial l q 51 s)
    (entry : SaveEntry initial)
    (value : s.mem.read64 (q.work + 11016) = v)
    (grant : s.mem.canRead (q.work + 11016) 8 = true) :
    let t := badSignatureState initial.pc v (readVerdictState initial.pc v (resultAddrState initial.pc s))
    Replay initial.pc (continuation initial) s
      (resultAddrTrace initial.pc ++ (readVerdictTrace initial.pc (q.work + 11016) ++ badSignatureTrace initial.pc)) t ∧
    Positioned initial l q (badSignatureTarget v) t ∧ t.mem = s.mem := by
  obtain ⟨a,ca⟩ := resultAddr_run entry h.cursor
  obtain ⟨b,cb⟩ := readVerdict_run (addr := q.work+11016) (word := v) entry ca
    (by rw [BitVec.add_zero]; exact congrArg (· + 11016) h.ctx.work) value grant
  obtain ⟨c,last⟩ := badSignature_run (v := v) entry cb rfl
  refine ⟨a.append (b.append c),⟨last,h.sp,⟨⟨h.ctx.work,h.ctx.state,h.ctx.slot,h.ctx.key,h.ctx.flag⟩,h.ctx.sender⟩⟩,rfl⟩

end Discv5.OnHandshake.ARM64
