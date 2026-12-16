import ImportedProofs.Discv5PacketEncode.RISCV64Contract
import ImportedProofs.Discv5PacketEncode.RISCV64HeaderGuard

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

open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Reseed.RISCV64 (PeerWrite)
open Discv5.Bucket.RISCV64 (savedGpr)

open Discv5.PacketSeal.RISCV64 (maskBound sealBound)

open Discv5.Bucket.RISCV64 (stack)

def spillOperands (f : Discv5.PacketEncode.Frame) : List Touch :=
  [.data true (f.low + 1600#64) 8,
    .data true (f.low + 1608#64) 8,
    .data true (f.low + 1616#64) 8,
    .data true (f.low + 1624#64) 8,
    .data true (f.low + 1632#64) 8,
    .data true (f.low + 1640#64) 8,
    .data true (f.low + 1648#64) 8,
    .data true (f.low + 1656#64) 8,
    .data true (f.low + 1664#64) 8,
    .data true (f.low + 1672#64) 8,
    .data true (f.low + 1680#64) 8,
    .data true (f.low + 1688#64) 8,
    .data true (f.low + 1696#64) 8]

def returnOperands (f : Discv5.PacketEncode.Frame) : List Touch :=
  [.data false (f.low + 1600#64) 8,
    .data false (f.low + 1608#64) 8,
    .data false (f.low + 1616#64) 8,
    .data false (f.low + 1624#64) 8,
    .data false (f.low + 1632#64) 8,
    .data false (f.low + 1640#64) 8,
    .data false (f.low + 1648#64) 8,
    .data false (f.low + 1656#64) 8,
    .data false (f.low + 1664#64) 8,
    .data false (f.low + 1672#64) 8,
    .data false (f.low + 1680#64) 8,
    .data false (f.low + 1688#64) 8,
    .data false (f.low + 1696#64) 8]

theorem spill_data (entry : Entry linked p base l f i text s) :
    localData (allocationTrace linked s base ++ spillTrace linked p s base 13) = spillOperands f := by
  change [atBase true ((pushState p s base 0).regs.get? .x2) 0#64 8,
      atBase true ((pushState p s base 1).regs.get? .x2) 8#64 8,
      atBase true ((pushState p s base 2).regs.get? .x2) 16#64 8,
      atBase true ((pushState p s base 3).regs.get? .x2) 24#64 8,
      atBase true ((pushState p s base 4).regs.get? .x2) 32#64 8,
      atBase true ((pushState p s base 5).regs.get? .x2) 40#64 8,
      atBase true ((pushState p s base 6).regs.get? .x2) 48#64 8,
      atBase true ((pushState p s base 7).regs.get? .x2) 56#64 8,
      atBase true ((pushState p s base 8).regs.get? .x2) 64#64 8,
      atBase true ((pushState p s base 9).regs.get? .x2) 72#64 8,
      atBase true ((pushState p s base 10).regs.get? .x2) 80#64 8,
      atBase true ((pushState p s base 11).regs.get? .x2) 88#64 8,
      atBase true ((pushState p s base 12).regs.get? .x2) 96#64 8] = _
  simp only [push_sp,atBase,stack,spillOperands,Frame.low,Frame.depth,entry.arch,entry.ptr,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

theorem restore_data (linked : LinkedImage) (base : Address) (s t : Machine)
    (sp : t.regs.get? .x2 = some f.workingSP) (arch : f.isa = .riscv64) :
    localData (exitTrace linked s t base) = returnOperands f := by
  change [atBase false ((restored s t base 0).regs.get? .x2) 0#64 8,
      atBase false ((restored s t base 1).regs.get? .x2) 8#64 8,
      atBase false ((restored s t base 2).regs.get? .x2) 16#64 8,
      atBase false ((restored s t base 3).regs.get? .x2) 24#64 8,
      atBase false ((restored s t base 4).regs.get? .x2) 32#64 8,
      atBase false ((restored s t base 5).regs.get? .x2) 40#64 8,
      atBase false ((restored s t base 6).regs.get? .x2) 48#64 8,
      atBase false ((restored s t base 7).regs.get? .x2) 56#64 8,
      atBase false ((restored s t base 8).regs.get? .x2) 64#64 8,
      atBase false ((restored s t base 9).regs.get? .x2) 72#64 8,
      atBase false ((restored s t base 10).regs.get? .x2) 80#64 8,
      atBase false ((restored s t base 11).regs.get? .x2) 88#64 8,
      atBase false ((restored s t base 12).regs.get? .x2) 96#64 8] = _
  have kept (n : Nat) : (restored s t base n).regs.get? .x2 = some f.workingSP :=
    (restored_keep s t base n .x2 (.inl rfl)).trans sp
  simp only [kept,atBase,returnOperands,Frame.workingSP,Frame.low,Frame.depth,Frame.privateSize,
    arch,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

end Discv5.PacketEncode.RISCV64
