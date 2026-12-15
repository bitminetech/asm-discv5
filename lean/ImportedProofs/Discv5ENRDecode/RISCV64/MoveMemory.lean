import ImportedProofs.Discv5ENRDecode.RISCV64.MoveEntry
import ImportedProofs.Discv5ENRDecode.RISCV64.ParseInput

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Discv5.Baseline (Region)
open Discv5.Copy.RISCV64 (Entry Call output input codeRegion Kept pointer sourcePointer count link
  outputBacking LinuxBoundary virtualMemory imageBytes publicTrace)
open Crypto.ARM64.Imported (caller_region_contains_offset)

variable {layout : TranslatedMemory} {ram : Addr → Prop} {m start out : RegisterMachine}
  {s u v : CPU} {linked : LinkedImage} {site n : Nat} {p : CopyLayout}
  {src dst : Addr} {events : List Discv5.Copy.RISCV64.Access}
  {peers : List (Option (PeerWrite layout ram))}

open Crypto.ARM64.Imported (read8_of_cell canRead_write8 perm_write8)

def moved (mem : Memory) (src dst : Addr) (n : Nat) : Memory :=
  ⟨fun a => if dst.toNat ≤ a.toNat ∧ a.toNat < dst.toNat + n
    then (mem.write8 a (mem.read8 (src + BitVec.ofNat 64 (a.toNat - dst.toNat)))).cells a
    else mem.cells a⟩

variable {mem : Memory}

theorem moved_outside (a : Addr) (away : ¬(Region.mk dst n).Contains a) :
    (moved mem src dst n).cells a = mem.cells a := if_neg away

theorem moved_inside (a : Addr) (inside : (Region.mk dst n).Contains a) :
    (moved mem src dst n).cells a =
      (mem.write8 a (mem.read8 (src + BitVec.ofNat 64 (a.toNat - dst.toNat)))).cells a := if_pos inside

theorem moved_address {a : Addr} (inside : (Region.mk dst n).Contains a) :
    a.toNat - dst.toNat < n ∧ dst + BitVec.ofNat 64 (a.toNat - dst.toNat) = a := by
  change dst.toNat ≤ a.toNat ∧ a.toNat < dst.toNat + n at inside
  refine ⟨by omega, BitVec.eq_of_toNat_eq ?_⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem moved_byte (fit : (Region.mk dst n).Valid) (i : Nat) (hi : i < n) :
    (moved mem src dst n).read8 (dst + BitVec.ofNat 64 i) = mem.read8 (src + BitVec.ofNat 64 i) := by
  have live := Discv5.SendWhoareyou.RISCV64.zero_region_byte fit hi
  change dst.toNat + n ≤ 2^64 at fit
  have d : (dst + BitVec.ofNat 64 i).toNat - dst.toNat = i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [read8_of_cell _ (moved_inside _ live)]
  change (mem.write8 _ (mem.read8 (src + BitVec.ofNat 64 ((dst + BitVec.ofNat 64 i).toNat - dst.toNat)))).read8 _ = _
  rw [d]
  simp

theorem moved_perms (a : Addr) : (moved mem src dst n).perm a = mem.perm a := by
  unfold Arm64.Memory.perm
  by_cases hit : (Region.mk dst n).Contains a
  · rw [moved_inside _ hit]
    exact perm_write8 _ _ _ _
  · rw [moved_outside _ hit]

theorem moved_read (a : Addr) (h : mem.canRead a 1 = true) :
    (moved mem src dst n).canRead a 1 = true := by
  by_cases hit : (Region.mk dst n).Contains a
  · rw [(cells_permit _ _ (moved_inside _ hit)).1]
    exact canRead_write8 _ _ _ _ _ h
  · rw [(cells_permit _ _ (moved_outside _ hit)).1]
    exact h

end Discv5.ENRDecode.RISCV64
