import ImportedProofs.Discv5PacketEncode.ARM64AadBlock
import ImportedProofs.Discv5PacketEncode.ARM64PlainBlock
import ImportedProofs.Discv5PacketEncode.ARM64MaskBlock

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

/-- Publish the clear packet header and initialize the two local CTR
    descriptors. The first byte of input is copied only after these stores. -/
theorem init_lists (w : Workspace l f i text) (sizes : Buffers l i a)
    (rel : Relocations base p calls)
    (pc : Cursor base calls 92 s)
    (site : InlineSite base l f text s) (arch : f.isa = .arm64)
    (regs : BodyRegisters s l i a) (stack : s.sp = f.workingSP)
    (bytes : ClearPrefix s.mem l i (i.iv.toList ++ headerBytes i a)) :
    let t := aadListState s
    let u := plainListState t
    let v := maskListState u
    Path base calls s
      (aadListTrace s ++
       plainListTrace t ++
       maskListTrace u) v ∧
    Cursor base calls 108 v ∧
    Ambient s v ∧ BodyFrame l f text s.mem v.mem ∧
    BodyRegisters v l i a ∧ v.sp = f.workingSP ∧
    PlainSlots v.mem l f i a := by
  let t := aadListState s
  let u := plainListState t
  let v := maskListState u
  obtain ⟨path1,pc1,a1,k1,sp1,site1⟩ :=
    aad_block w rel pc site regs.head stack
  obtain ⟨path2,pc2,a2,k2,sp2,site2⟩ :=
    plain_block w rel pc1 site1 arch (sp1.trans stack)
  obtain ⟨path3,pc3,a3,k3,sp3,_⟩ :=
    mask_block w rel pc2 site2 arch (sp2.trans (sp1.trans stack))
  obtain ⟨frame1,staged⟩ :=
    publish_clear s w sizes regs.head regs.header bytes
  obtain ⟨frame2,slots⟩ :=
    prepare_mask t w sizes arch (sp1.trans stack) (regs.transport k1).header staged
  have spEnd : v.sp = f.workingSP := sp3.trans (sp2.trans (sp1.trans stack))
  have frames := frame1.join frame2
  exact ⟨(path1.append path2).append path3,pc3,(a1.trans a2).trans a3,frames,
    regs.transport ((k1.trans k2).trans k3),spEnd,slots⟩

end Discv5.PacketEncode.ARM64
