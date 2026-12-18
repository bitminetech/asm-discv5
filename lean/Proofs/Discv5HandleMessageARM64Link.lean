import Proofs.Discv5HandleMessageARM64Jumps
import Proofs.Discv5BucketARM64Execute

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation read32_agrees offset_in write64_bytes)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_allPerm)

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

/-- The loaded BRANCH26 instruction at offset 132 names the supplier
    entry. The other eight calls have fixed local displacements. -/
def DecoderLinked (base : Address) (m : Memory) (parser : Address) :=
  ∃ delta, decode (m.read32 (sitePC base 33)) = some (.bl delta) ∧
    sitePC base 33 + delta = parser

theorem decoder_jump {initial s : State} {parser : Address}
    (entry : SaveEntry initial) (cur : Cursor initial 33 s)
    (linked : DecoderLinked initial.pc s.mem parser) :
    Replay initial.pc (continuation initial) s [mark initial.pc 33]
      ((s.writeReg64 .lr (sitePC initial.pc 34)).setPC parser) := by
  obtain ⟨delta,decoded,dest⟩ := linked
  obtain ⟨aligned,exec,_⟩ := cur.image 33
  have fetch : (program initial.pc).fetchMem s.mem s.pc = some (.bl delta) := by
    rw [cur.pc]
    simpa only [Program.fetchMem,aligned,if_pos,exec] using decoded
  have away : s.pc ≠ continuation initial := by
    intro eq
    apply entry.continuationSeparate
    rw [← eq,cur.pc]
    exact offset_in entry.callerCodeValid (show 132 < 356 by decide)
  have ret : s.pc + 4#64 = sitePC initial.pc 34 := by
    rw [cur.pc]; exact site_edge _ 33 34 _ rfl
  have step := Replay.next cur.live away fetch (.done _)
  change Replay _ _ _ [⟨s.pc,none,none⟩] ((s.writeReg64 .lr (s.pc+4#64)).setPC (s.pc+delta)) at step
  rw [ret,cur.pc,dest] at step
  exact step

end Discv5.HandleMessage.ARM64
