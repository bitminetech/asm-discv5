import Proofs.Discv5PacketEncodeARM64Width

namespace Discv5.PacketEncode.ARM64
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

theorem skip_challenge (rel : Relocations base p calls) (start : Cursor base calls 85 s) :
    let t := s.setPC (sitePC base 92)
    Path base calls s [(s,.b 28)] t ∧ Cursor base calls 92 t := by
  have effect : (program base calls).evalInst (.b 28) s = s.setPC (sitePC base 92) := by
    change s.setPC (s.pc + 28#64) = _
    rw [start.pc,sitePC,BitVec.add_assoc]; rfl
  exact ⟨start.more rel rfl effect (.done _),start.live,rfl,start.image⟩

end Discv5.PacketEncode.ARM64
