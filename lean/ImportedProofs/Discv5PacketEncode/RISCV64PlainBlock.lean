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

theorem plain_block (w : Workspace l f i text)
    (start : s.regs.get? .PC = some (sitePC linked base 104))
    (site : WordSite linked p base stop l f i text s)
    (arch : f.isa = .riscv64)
    (regs : BodyRegisters s l i a)
    (sp : s.regs.get? .x2 = some f.workingSP) :
    let t := plainListState linked p s base f.workingSP (BitVec.ofNat 64 (clear i a).size)
    BodyReplay linked base stop s (plainListTrace linked p s base f.workingSP (BitVec.ofNat 64 (clear i a).size)) t ∧
    t.regs.get? .PC = some (sitePC linked base 111) ∧
    Ambient p s t ∧ Preserved s t ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
    WordSite linked p base stop l f i text t := by
  obtain ⟨a0,site1,sp0,r0⟩ :=
    site.data (sitePC linked base 105) .x5 ((BitVec.ofNat 64 (clear i a).size) - 16#64) (by decide)
  obtain ⟨a1,site2,sp1,r1⟩ :=
    site1.data (sitePC linked base 106) .x6 (f.workingSP + 112#64) (by decide)
  have word2 : OwnedWord l f (f.workingSP + 112#64 + 16#64) := by
    rw [BitVec.add_assoc]
    exact .stack (off := 128) w (by rw [Frame.privateSize,arch]; decide) (by decide)
  obtain ⟨a2,site3,sp2,r2⟩ :=
    site2.store w 106 ((BitVec.ofNat 64 (clear i a).size) - 16#64) word2
  obtain ⟨a3,site4,sp3,r3⟩ :=
    site3.data (sitePC linked base 108) .x17 (520#64) (by decide)
  have word4 : OwnedWord l f (f.workingSP + 112#64 + 0#64) := by
    rw [BitVec.add_assoc]
    exact .stack (off := 112) w (by rw [Frame.privateSize,arch]; decide) (by decide)
  obtain ⟨a4,site5,sp4,r4⟩ :=
    site4.store w 108 (520#64) word4
  obtain ⟨a5,site6,sp5,r5⟩ :=
    site5.data (sitePC linked base 110) .x17 (24#64) (by decide)
  have word6 : OwnedWord l f (f.workingSP + 112#64 + 8#64) := by
    rw [BitVec.add_assoc]
    exact .stack (off := 120) w (by rw [Frame.privateSize,arch]; decide) (by decide)
  obtain ⟨a6,site7,sp6,r6⟩ :=
    site6.store w 110 (24#64) word6
  obtain ⟨path,pc⟩ :=
    plainList_path start sp regs.header
      site.ready
      site1.ready
      site2.ready
      (site2.grant _ word2)
      site3.ready
      site4.ready
      (site4.grant _ word4)
      site5.ready
      site6.ready
      (site6.grant _ word6)
  exact ⟨path,pc,
    ((((((a0.trans a1).trans a2).trans a3).trans a4).trans a5).trans a6),
    ((((((r0.trans r1).trans r2).trans r3).trans r4).trans r5).trans r6),
    ((((((sp6.trans sp5).trans sp4).trans sp3).trans sp2).trans sp1).trans sp0),site7⟩

end Discv5.PacketEncode.RISCV64
