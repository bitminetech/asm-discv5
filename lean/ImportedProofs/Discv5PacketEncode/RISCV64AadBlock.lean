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

theorem aad_block (w : Workspace l f i text)
    (start : s.regs.get? .PC = some (sitePC linked base 99))
    (site : WordSite linked p base stop l f i text s)
    (regs : BodyRegisters s l i a) :
    let t := aadListState linked p s base l.head (BitVec.ofNat 64 (clear i a).size)
    BodyReplay linked base stop s (aadListTrace linked p s base l.head (BitVec.ofNat 64 (clear i a).size)) t ∧
    t.regs.get? .PC = some (sitePC linked base 104) ∧
    Ambient p s t ∧ Preserved s t ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
    WordSite linked p base stop l f i text t := by
  have word0 : OwnedWord l f (l.head + 544#64) := by
    exact .header (off := 544) w (by decide) (by decide)
  obtain ⟨a0,site1,sp0,r0⟩ :=
    site.store w 99 ((BitVec.ofNat 64 (clear i a).size)) word0
  obtain ⟨a1,site2,sp1,r1⟩ :=
    site1.data (sitePC linked base 101) .x5 (536#64) (by decide)
  have word2 : OwnedWord l f (l.head + 528#64) := by
    exact .header (off := 528) w (by decide) (by decide)
  obtain ⟨a2,site3,sp2,r2⟩ :=
    site2.store w 101 (536#64) word2
  obtain ⟨a3,site4,sp3,r3⟩ :=
    site3.data (sitePC linked base 103) .x5 (24#64) (by decide)
  have word4 : OwnedWord l f (l.head + 536#64) := by
    exact .header (off := 536) w (by decide) (by decide)
  obtain ⟨a4,site5,sp4,r4⟩ :=
    site4.store w 103 (24#64) word4
  obtain ⟨path,pc⟩ :=
    aadList_path start regs.head regs.header
      site.ready
      (site.grant _ word0)
      site1.ready
      site2.ready
      (site2.grant _ word2)
      site3.ready
      site4.ready
      (site4.grant _ word4)
  exact ⟨path,pc,
    ((((a0.trans a1).trans a2).trans a3).trans a4),
    ((((r0.trans r1).trans r2).trans r3).trans r4),
    ((((sp4.trans sp3).trans sp2).trans sp1).trans sp0),site5⟩

end Discv5.PacketEncode.RISCV64
