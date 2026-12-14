import ImportedProofs.Discv5ENRDecode.RISCV64.ZeroVirtual

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Discv5.StoreBE.RISCV64 (Placement pointer link virtualMemory)
open Discv5.Zero.RISCV64 (Entry Completed count output publicTrace Kept Backing LinuxBoundary)
open Discv5.SendWhoareyou.RISCV64 (zero_region_byte)

variable {layout : TranslatedMemory} {m out : RegisterMachine} {s initial : CPU}
  {linked : LinkedImage} {p : Placement} {ram : Addr → Prop}

def resultArea (s : CPU) : Discv5.Baseline.Region := ⟨s.reg 12, 3208⟩

theorem AtZero.area (call : AtZero linked initial s) :
    zeroRegion s = resultArea initial := by
  rw [zeroRegion, call.pointer, call.count]
  rfl

def ZeroLoaded (linked : LinkedImage) (mem : Memory) :=
  ∀ i, i < Discv5.Zero.RISCV64.image.length →
    mem.read8 (zeroAddress linked + BitVec.ofNat 64 i) = Discv5.Zero.RISCV64.image[i]!

structure ZeroLease (linked : LinkedImage) (initial : CPU) (p : Placement) : Prop where
  extent : (resultArea initial).Valid
  apart : (Discv5.Zero.RISCV64.code (zeroAddress linked)).Disjoint (resultArea initial)
  continuation : p.executable (linkedAddress linked + 60#64)
  stack : (frameBase initial).toNat % 16 = 0

theorem zero_linked (linked : LinkedImage) :
    (Discv5.Zero.RISCV64.code (zeroAddress linked)).Valid ∧
    (zeroAddress linked).toNat % 4 = 0 ∧
    Sail.BitVec.access (linkedAddress linked + 60#64) 0 = 0#1 ∧
    ¬(Discv5.Zero.RISCV64.code (zeroAddress linked)).Contains (linkedAddress linked + 60#64) := by
  unfold Discv5.Baseline.Region.Valid Discv5.Baseline.Region.Contains
  cases linked <;> decide +kernel

theorem zero_entry (call : AtZero linked initial s) (v : VirtualState layout m s)
    (lease : ZeroLease linked initial p) (geo : ZeroMap layout p (zeroAddress linked) s)
    (loaded : ZeroLoaded linked s.mem)
    (env : LinuxBoundary p ram m (zeroAddress linked)) : Entry p ram (zeroAddress linked) m := by
  obtain ⟨ptr, len, ra⟩ := zero_params v
  obtain ⟨valid, aligned, even, away⟩ := zero_linked linked
  have outputEq := (zero_output v).trans call.area
  have ret := ra.trans call.link
  refine ⟨env, ?_, valid, outputEq.symm ▸ lease.extent, ?_, aligned, v.regs.pc.trans (congrArg some call.pc),
    ?_, ?_, ⟨_, x2_of_view v.regs, call.sp.symm ▸ lease.stack⟩, ?_, ?_, ?_, ?_⟩
  · intro i bound
    have live : (Discv5.Zero.RISCV64.code (zeroAddress linked)).Contains
        (zeroAddress linked + BitVec.ofNat 64 i) :=
      zero_region_byte valid (Nat.lt_of_lt_of_le bound (by change 14 ≤ 16; decide))
    unfold virtualMemory
    rw [geo.address]
    exact (v.ram _ (geo.text _ live)).trans (loaded i bound)
  · rw [outputEq]; exact lease.apart
  · rw [ptr]; exact x10_of_view v.regs
  · rw [len]; exact x11_of_view v.regs
  · rw [ra]; exact x1_of_view v.regs
  · rw [ret]; exact even
  · rw [ret]; exact lease.continuation
  · rw [ret]; exact away

end Discv5.ENRDecode.RISCV64
