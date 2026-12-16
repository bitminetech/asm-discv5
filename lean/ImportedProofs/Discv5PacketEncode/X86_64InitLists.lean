import ImportedProofs.Discv5PacketEncode.X86_64AadBlock
import ImportedProofs.Discv5PacketEncode.X86_64PlainBlock
import ImportedProofs.Discv5PacketEncode.X86_64MaskBlock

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

/-- Publish the clear packet header and initialize the two local CTR
    descriptors. The first byte of input is copied only after these stores. -/
theorem init_lists (w : Workspace l f i text) (sizes : Buffers l i a)
    (rel : Relocations base p calls)
    (pc : Cursor base calls 94 s)
    (site : InlineSite base g l f text) (arch : f.isa = .x86_64)
    (regs : BodyRegisters s l i) (stack : s.regs.rsp = f.workingSP)
    (lengths : Lengths s i a)
    (bytes : ClearPrefix (byteView s.mem) l i (i.iv.toList ++ headerBytes i a)) :
    let t := aadListState base s
    let u := plainListState base t
    let v := maskListState base u
    Path base s
      (aadListTrace base s ++
       plainListTrace base t ++
       maskListTrace base u) v ∧
    Cursor base calls 106 v ∧
    Ambient s v ∧ BodyFrame l f text (byteView s.mem) (byteView v.mem) ∧
    BodyRegisters v l i ∧ v.regs.rsp = f.workingSP ∧
    Lengths v i a ∧
    PlainSlots (byteView v.mem) l f i a := by
  let t := aadListState base s
  let u := plainListState base t
  let v := maskListState base u
  obtain ⟨path1,pc1,a1,k1,sp1⟩ :=
    aad_block w rel pc site regs.head
  obtain ⟨path2,pc2,a2,k2,sp2⟩ :=
    plain_block w rel pc1 site arch (sp1.trans stack)
  obtain ⟨path3,pc3,a3,k3,sp3⟩ :=
    mask_block w rel pc2 site arch (sp2.trans (sp1.trans stack))
  obtain ⟨frame1,staged⟩ :=
    publish_clear base s w sizes regs.head lengths.1 bytes
  obtain ⟨frame2,slots⟩ :=
    prepare_mask base t w sizes arch (sp1.trans stack) lengths.1 staged
  have spEnd : v.regs.rsp = f.workingSP := sp3.trans (sp2.trans (sp1.trans stack))
  have frames := frame1.join frame2
  exact ⟨(path1.append path2).append path3,pc3,(a1.trans a2).trans a3,frames,
    regs.transport ((k1.trans k2).trans k3),spEnd,lengths.transport frames arch stack spEnd,slots⟩

end Discv5.PacketEncode.X86_64
