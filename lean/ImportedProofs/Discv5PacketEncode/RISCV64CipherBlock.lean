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

theorem cipher_block (w : Workspace l f i text)
    (start : s.regs.get? .PC = some (sitePC linked base 139))
    (site : WordSite linked p base stop l f i text s)
    (arch : f.isa = .riscv64)
    (sp : s.regs.get? .x2 = some f.workingSP) :
    let t := cipherListState linked p s base f.workingSP
    BodyReplay linked base stop s (cipherListTrace linked p s base f.workingSP) t ∧
    t.regs.get? .PC = some (sitePC linked base 145) ∧
    Ambient p s t ∧ Preserved s t ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
    WordSite linked p base stop l f i text t := by
  obtain ⟨a0,site1,sp0,r0⟩ :=
    site.data (sitePC linked base 140) .x6 (f.workingSP + 1152#64) (by decide)
  have word1 : OwnedWord l f (f.workingSP + 1152#64 + 16#64) := by
    rw [BitVec.add_assoc]
    exact .stack (off := 1168) w (by rw [Frame.privateSize,arch]; decide) (by decide)
  obtain ⟨a1,site2,sp1,r1⟩ :=
    site1.store w 140 (0#64) word1
  obtain ⟨a2,site3,sp2,r2⟩ :=
    site2.data (sitePC linked base 142) .x17 (1304#64) (by decide)
  have word3 : OwnedWord l f (f.workingSP + 1152#64 + 0#64) := by
    rw [BitVec.add_assoc]
    exact .stack (off := 1152) w (by rw [Frame.privateSize,arch]; decide) (by decide)
  obtain ⟨a3,site4,sp3,r3⟩ :=
    site3.store w 142 (1304#64) word3
  obtain ⟨a4,site5,sp4,r4⟩ :=
    site4.data (sitePC linked base 144) .x17 (24#64) (by decide)
  have word5 : OwnedWord l f (f.workingSP + 1152#64 + 8#64) := by
    rw [BitVec.add_assoc]
    exact .stack (off := 1160) w (by rw [Frame.privateSize,arch]; decide) (by decide)
  obtain ⟨a5,site6,sp5,r5⟩ :=
    site5.store w 144 (24#64) word5
  obtain ⟨path,pc⟩ :=
    cipherList_path start sp
      site.ready
      site1.ready
      (site1.grant _ word1)
      site2.ready
      site3.ready
      (site3.grant _ word3)
      site4.ready
      site5.ready
      (site5.grant _ word5)
  exact ⟨path,pc,
    (((((a0.trans a1).trans a2).trans a3).trans a4).trans a5),
    (((((r0.trans r1).trans r2).trans r3).trans r4).trans r5),
    (((((sp5.trans sp4).trans sp3).trans sp2).trans sp1).trans sp0),site6⟩

end Discv5.PacketEncode.RISCV64
