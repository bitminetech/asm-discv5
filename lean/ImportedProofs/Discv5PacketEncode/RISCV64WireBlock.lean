import ImportedProofs.Discv5PacketEncode.RISCV64WordSite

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

theorem wire_block (w : Workspace l f i text)
    (start : s.regs.get? .PC = some (sitePC linked base 126))
    (site : WordSite linked p base stop l f i text s)
    (sizes : Buffers l i a)
    (regs : BodyRegisters s l i a) :
    let t := wireListState linked p s base l.packet.base (BitVec.ofNat 64 (resultBytes i a).size)
    BodyReplay linked base stop s (wireListTrace linked p s base l.packet.base) t ∧
    t.regs.get? .PC = some (sitePC linked base 129) ∧
    Ambient p s t ∧ Preserved s t ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
    WordSite linked p base stop l f i text t := by
  obtain ⟨a0,site1,sp0,r0⟩ :=
    site.data (sitePC linked base 127) .x5 (24#64) (by decide)
  have word1 : OwnedWord l f (l.packet.base + 8#64) := by
    exact .packet (off := 8) w sizes (by decide) (by decide)
  obtain ⟨a1,site2,sp1,r1⟩ :=
    site1.store w 127 (24#64) word1
  have word2 : OwnedWord l f (l.packet.base + 16#64) := by
    exact .packet (off := 16) w sizes (by decide) (by decide)
  obtain ⟨a2,site3,sp2,r2⟩ :=
    site2.store w 128 ((BitVec.ofNat 64 (resultBytes i a).size)) word2
  obtain ⟨path,pc⟩ :=
    wireList_path start regs.out regs.total
      site.ready
      site1.ready
      (site1.grant _ word1)
      site2.ready
      (site2.grant _ word2)
  exact ⟨path,pc,
    ((a0.trans a1).trans a2),
    ((r0.trans r1).trans r2),
    ((sp2.trans sp1).trans sp0),site3⟩

end Discv5.PacketEncode.RISCV64
