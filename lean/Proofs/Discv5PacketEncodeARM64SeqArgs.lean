import Proofs.Discv5PacketEncodeARM64Jump
import Proofs.Discv5PacketEncodeARM64Sequence

namespace Discv5.PacketEncode.ARM64
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

def sequenceRead (s : State) (v : Addr) := (s.writeReg64 .x1 v).advancePC
def sequenceArgs (s : State) (v : Addr) := ((sequenceRead s v).writeReg64 .x2 8#64).advancePC

theorem sequence_path (rel : Relocations base p calls) (start : Cursor base calls 89 s)
    {head v : Addr} (header : s.readReg64 (.gpr 19) = head)
    (grant : s.mem.canRead (head+88#64) 8 = true) (value : s.mem.read64 (head+88#64) = v) :
    let t := sequenceArgs s v
    Path base calls s [(s,.ldr .W64 .X64 false .x1 (.Offset (.gpr 19) 88)),
      (sequenceRead s v,.moveWide .W64 .MOVZ .x2 8 0)] t ∧
    Cursor base calls 91 t ∧ t.readReg64 .x0 = s.readReg64 .x0 ∧
    t.readReg64 .x1 = v ∧ t.readReg64 .x2 = 8#64 ∧ t.sp = s.sp ∧ t.mem = s.mem := by
  let a := sequenceRead s v
  have c : Cursor base calls 90 a := by
    refine ⟨start.live,?_,start.image⟩
    change s.pc+4#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]; rfl
  have first := Discv5.Action.ARM64.load_gpr base s 1 19 88#64 (by rw [header,grant])
  rw [header,value] at first
  refine ⟨start.more rel rfl first (c.more rel rfl rfl (.done _)),⟨start.live,?_,start.image⟩,
    rfl,rfl,rfl,rfl,rfl⟩
  change a.pc+4#64 = _
  rw [c.pc,sitePC,BitVec.add_assoc]; rfl

end Discv5.PacketEncode.ARM64
