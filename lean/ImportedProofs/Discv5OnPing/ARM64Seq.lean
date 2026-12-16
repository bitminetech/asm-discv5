import ImportedProofs.Discv5OnPing.ARM64Result

namespace Discv5.OnPing.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}

open PacketEncode.ARM64 (fixedRegs)

theorem Writing.sequence (o : Start l i r code initial) (w : Writing l r code initial 17 r.idBytes s)
    (m : ScalarMapping (sequenceCall initial.pc l.state r.sequence s) code)
    (g0 : ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true)
    (g1 : s.mem.canRead (l.scratch.base+8#64) 8 = true)
    (g2 : s.mem.canRead (l.state+104#64) 8 = true) :
    Replay initial.pc (continuation initial) s (sequenceEvents initial.pc l.scratch.base l.state) (sequenceCall initial.pc l.state r.sequence s) ∧
    Prepared l r code initial 20 r.idBytes (sequenceCall initial.pc l.state r.sequence s) ∧
    ScalarArgs l r.idBytes r.sequence (sequenceCall initial.pc l.state r.sequence s) ∧
    RLPUInt.ARM64.Entry (sequenceCall initial.pc l.state r.sequence s) := by
  have d0 : s.mem.read64 (l.scratch.base+8#64) = l.state := by
    exact (w.input o).state
  have d1 : s.mem.read64 (l.state+104#64) = r.sequence := by
    exact (w.source o).sequence
  have path := sequence_call o.entry (w.cursor o g0) w.work g1 d0 g2 d1
  have arg : ScalarArgs l r.idBytes r.sequence (sequenceCall initial.pc l.state r.sequence s) := by
    exact ⟨⟨o.arch,w.sp,w.live⟩,w.ptr,rfl⟩
  exact ⟨path,⟨rfl,w.work,w.endpoint,w.fixed,w.frame,w.stored⟩,arg,
    scalar_entry o.space arg (slice o.space (space_seq r)) m⟩

end Discv5.OnPing.ARM64
