import ImportedProofs.Discv5PacketEncode.RISCV64AadBlock
import ImportedProofs.Discv5PacketEncode.RISCV64PlainBlock
import ImportedProofs.Discv5PacketEncode.RISCV64MaskBlock
import ImportedProofs.Discv5PacketEncode.RISCV64WordMaps

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view advanceData)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.Copy.RISCV64 (pointer count sourcePointer)

set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

variable {linked : LinkedImage} {base stop : Address} {p : Placement} {s : Machine}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

/-- Publish the clear packet header and initialize the two local CTR
    descriptors. The first byte of input is copied only after these stores. -/
theorem init_lists (w : Workspace l f i text) (sizes : Buffers l i a)
    (pc : s.regs.get? .PC = some (sitePC linked base 99))
    (site : WordSite linked p base stop l f i text s) (arch : f.isa = .riscv64)
    (regs : BodyRegisters s l i a) (stack : s.regs.get? .x2 = some f.workingSP)
    (bytes : ClearPrefix (ramView p s) l i (i.iv.toList ++ headerBytes i a)) :
    let t := aadListState linked p s base l.head (BitVec.ofNat 64 (clear i a).size)
    let u := plainListState linked p t base f.workingSP (BitVec.ofNat 64 (clear i a).size)
    let v := maskListState linked p u base f.workingSP
    BodyReplay linked base stop s
      (aadListTrace linked p s base l.head (BitVec.ofNat 64 (clear i a).size) ++
       plainListTrace linked p t base f.workingSP (BitVec.ofNat 64 (clear i a).size) ++
       maskListTrace linked p u base f.workingSP) v ∧
    v.regs.get? .PC = some (sitePC linked base 117) ∧
    Ambient p s v ∧ BodyFrame l f text (ramView p s) (ramView p v) ∧
    BodyRegisters v l i a ∧ v.regs.get? .x2 = some f.workingSP ∧
    WordSite linked p base stop l f i text v ∧
    PlainSlots (ramView p v) l f i a := by
  let t := aadListState linked p s base l.head (BitVec.ofNat 64 (clear i a).size)
  let u := plainListState linked p t base f.workingSP (BitVec.ofNat 64 (clear i a).size)
  let v := maskListState linked p u base f.workingSP
  obtain ⟨path1,pc1,a1,k1,sp1,site1⟩ :=
    aad_block w pc site regs
  obtain ⟨path2,pc2,a2,k2,sp2,site2⟩ :=
    plain_block w pc1 site1 arch (regs.transport k1) (sp1.trans stack)
  obtain ⟨path3,pc3,a3,k3,sp3,site3⟩ :=
    mask_block w pc2 site2 arch (sp2.trans (sp1.trans stack))
  have unique := site.host.current.site.unique
  obtain ⟨plainMap,maskMap,_⟩ := site.buffer_mappings w arch
  obtain ⟨frame1,staged⟩ :=
    publish_clear linked p base s w sizes unique (site.aad_mapping w) bytes
  obtain ⟨frame2,slots⟩ :=
    prepare_mask linked p base t w sizes arch unique plainMap maskMap staged
  have spEnd : v.regs.get? .x2 = some f.workingSP := sp3.trans (sp2.trans (sp1.trans stack))
  have frames := frame1.join frame2
  exact ⟨(path1.append path2).append path3,pc3,(a1.trans a2).trans a3,frames,
    regs.transport ((k1.trans k2).trans k3),spEnd,site3,slots⟩

end Discv5.PacketEncode.RISCV64
