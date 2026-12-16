import ImportedProofs.Discv5PacketEncode.ParentFrame
import ImportedProofs.Discv5PacketEncode.ClearPrefix
import ImportedProofs.Discv5PacketEncode.X86_64ListFrame

namespace Discv5.PacketEncode.X86_64

open Crypto.Baseline (Address)
open X86
open Crypto.X86_64 (byteView byteView_read64)

set_option maxRecDepth 33000
set_option maxHeartbeats 2300000

variable {l : Layout} {f : Discv5.PacketEncode.Frame} {text : Address → Prop}

open EthLibPacket.Networking.Discv5
variable {i : Input} {a : Authdata}

theorem publish_clear (base : Address) (s : Cpu)
    (w : Workspace l f i text) (sizes : Buffers l i a)
    (head : s.regs.rbx = l.head)
    (header : s.mem.readSize .q (s.regs.rsp + 2344#64) = BitVec.ofNat 64 (clear i a).size)
    (prior : ClearPrefix (byteView s.mem) l i (i.iv.toList ++ headerBytes i a)) :
    let t := aadListState base s
    BodyFrame l f text (byteView s.mem) (byteView t.mem) ∧
    Staged (byteView t.mem) l i a := by
  have fit := Segment.slice (off := 528) (count := 24) w.valid.header.1 (by simp [Layout.header])
  have bound := sizes.shortBound
  have run := aadList_frame (l := l) (f := f) (text := text) base s
    (by rw [head]; exact fit.1)
  have words := aadList_descriptor base s
  rw [head] at run words
  rw [header] at words
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at words
  exact ⟨WriteFrame.clear_frame (off := 528) (count := 24) run w (by decide) (by decide),
    prior.finish w sizes run words⟩

end Discv5.PacketEncode.X86_64
