import ImportedProofs.Discv5PacketEncode.SeqWindow
import ImportedProofs.Discv5PacketEncode.ARM64ClearSequence

namespace Discv5.PacketEncode.ARM64
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

open Discv5.Baseline

variable {l : Layout} {i : Input} {f : Discv5.PacketEncode.Frame}
    {text : Address → Prop}

open Discv5.Bucket.ARM64 (offset_in)
open Discv5.StoreBE.ARM64 (HasImage codeRegion output)

structure SequenceRights (base : Address) (p : Children) (s : State)
    (l : Layout) (text : Address → Prop) : Prop where
  code : Region.Valid ⟨base,624⟩
  parent : ∀ a, Region.Contains ⟨base,624⟩ a → text a
  image : HasImage p.storeBE s.mem
  fit : (codeRegion p.storeBE).Valid
  child : ∀ a, (codeRegion p.storeBE).Contains a → text a
  outside : ¬(codeRegion p.storeBE).Contains (sitePC base 92)
  write : ∀ a, l.header.Contains a → s.mem.canWrite a 1 = true

theorem sequence_entry (w : Workspace l f i text) (start : Cursor base calls 91 s)
    (rights : SequenceRights base p s l text)
    (dest : s.readReg64 .x0 = l.head + 607#64) (width : s.readReg64 .x2 = 8#64)
    (sp : s.sp = f.workingSP) :
    StoreBE.ARM64.Entry p.storeBE (sequenceStart base p s) ∧
    Region.Disjoint ⟨base,624⟩ ⟨s.readReg64 .x0,8⟩ := by
  let u := sequenceStart base p s
  have shape : output u = l.sequenceRegion := by
    change (⟨s.readReg64 .x0,(s.readReg64 .x2).toNat⟩ : Region) = _
    rw [width,dest]
    rfl
  obtain ⟨align,exec,_⟩ := start.image 92
  refine ⟨⟨rights.image,start.live,rfl,?_,rights.fit,?_,?_,?_,align,exec,rights.outside⟩,?_⟩
  · rw [shape]; exact le_rfl
  · rw [shape]; exact w.sequence_window.1
  · rw [shape]
    intro j hj
    have hit := w.sequence_byte j hj
    refine ⟨rights.write _ (w.sequence_window.2 _ hit),?_⟩
    intro k hk eq
    exact w.sequence_separate rights.child _ (offset_in rights.fit hk) (eq ▸ hit)
  · change s.sp.toNat % 16 = 0
    rw [sp]
    exact w.stack.call_alignment.2.1
  · rw [dest]
    exact w.sequence_separate rights.parent

end Discv5.PacketEncode.ARM64
