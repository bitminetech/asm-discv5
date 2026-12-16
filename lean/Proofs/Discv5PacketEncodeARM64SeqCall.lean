import Proofs.Discv5PacketEncodeARM64SeqArgs

namespace Discv5.PacketEncode.ARM64
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

open Discv5.Baseline

def sequenceStart (base : Address) (p : Children) (s : State) :=
  dispatchTo s p.storeBE (sitePC base 92)

theorem sequence_resume (proof : Equal StoreBE.ARM64.requirements)
    (rel : Relocations base p calls) (start : Cursor base calls 91 s)
    (fit : Region.Valid ⟨base,624⟩) (width : s.readReg64 .x2 = 8#64)
    (entry : StoreBE.ARM64.Entry p.storeBE (sequenceStart base p s))
    (separate : Region.Disjoint ⟨base,624⟩ ⟨s.readReg64 .x0,8⟩) :
    let u := sequenceStart base p s
    Path base calls s [(s,.bl (Transfer.storeSequence.disp base p))] u ∧
    ∃ t trace, SequenceEffect p.storeBE u t trace ∧ Cursor base calls 92 t ∧
      t.mem.readBytes (s.readReg64 .x0) 8 = StoreBE.ethlibEncode (s.readReg64 .x1) 8 ∧
      t.sp = s.sp := by
  let u := sequenceStart base p s
  have shape : StoreBE.ARM64.output u = ⟨s.readReg64 .x0,8⟩ := by
    change (⟨s.readReg64 .x0,(s.readReg64 .x2).toNat⟩ : Region) = _
    rw [width]; rfl
  obtain ⟨t,tr,post⟩ := sequence_effect proof entry (by rw [shape])
  have code (a) (inside : Region.Contains ⟨base,624⟩ a) : t.mem.cells a = s.mem.cells a := by
    apply post.frame
    rw [shape]
    exact separate a inside
  exact ⟨transfer_path .storeSequence rel start,t,tr,post,
    ⟨post.live,post.run.returns,caller_preserved start.image fit post.perm code⟩,post.bytes,post.sp⟩

end Discv5.PacketEncode.ARM64
