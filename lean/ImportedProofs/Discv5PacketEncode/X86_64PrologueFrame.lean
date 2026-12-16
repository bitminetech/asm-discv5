import ImportedProofs.Discv5PacketEncode.X86_64Operands
import ImportedProofs.Discv5PacketEncode.X86_64BodyHost
import ImportedProofs.Discv5PacketEncode.BeforeBody

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 3400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Crypto.X86_64 (byteView)

variable {l : Layout} {i : Input} {g : Grants}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

theorem checked_stack (w : Workspace l f i text)
    (arch : f.isa = .x86_64) (ptr : f.sp = s.regs.rsp)
    (entry : SaveEntry p calls s) :
    let t := checkedState l s i
    t.regs.rsp = f.workingSP ∧ StackChanges l f text (byteView s.mem) (byteView t.mem) := by
  let t := checkedState l s i
  have inside (q : Address) (hit : (stack s).Contains q) : f.stack.Contains q := by
    apply w.stack.local_range (size := 2424) (by rw [Frame.depth,arch]; decide)
    rw [ptr]
    exact hit
  have keep := checked_frame s l i
  constructor
  · rw [Frame.workingSP,Frame.privateSize,arch,ptr]
    exact keep.ptr.trans (setup_cursor s).2.1
  · intro q _ outside
    have dis : ¬(stack s).Contains q := fun hit => outside (inside q hit)
    change (checkedState l s i).mem.read q = s.mem.read q
    rw [keep.same q (by rw [(setup_cursor s).2.1]; exact outside_sizes entry dis),
      (setup_cursor s).2.2.1]
    exact spills_outside entry 6 (by decide) dis

end Discv5.PacketEncode.X86_64
