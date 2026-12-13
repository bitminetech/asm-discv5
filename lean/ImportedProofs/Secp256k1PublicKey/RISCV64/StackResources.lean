import ImportedProofs.Secp256k1PublicKey.RISCV64.PrepareInputs
import ImportedProofs.Secp256k1PublicKey.RISCV64.RejectResources

set_option maxRecDepth 12000

set_option maxHeartbeats 6000000

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Memory Access)
open Crypto.Baseline (Region)
open Crypto.P256.ModPow.RISCV64 (Readable Writable)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X25519.Invert.RISCV64 (execute)
open Secp256k1PointDouble.RISCV64 (savedBase)

def fullStack (s : CPU) : Region := ⟨s.reg 2 - 1392#64, 1392⟩
def outputArea (s : CPU) : Region := ⟨s.reg 11, 33⟩
def xyRecord (base : Addr) : Region := ⟨base + 0x2df8#64, 64⟩
def zRecord (base : Addr) : Region := ⟨base + 0x2d50#64, 32⟩

structure StackResources (s : CPU) : Prop where
  size : 1392 ≤ (s.reg 2).toNat
  aligned : (s.reg 2).toNat % 16 = 0
  read : ∀ p, (fullStack s).Contains p → s.mem.canRead p 1 = true
  write : ∀ p, (fullStack s).Contains p → s.mem.canWrite p 1 = true

theorem StackResources.valid {s : CPU} (h : StackResources s) : (fullStack s).Valid :=
  stackRegion_valid _ _ h.size

theorem StackResources.alignedBase {s : CPU} (h : StackResources s) : (fullStack s).base.toNat % 8 = 0 := by
  have equal := h.aligned
  change (s.reg 2 - 1392#64).toNat % 8 = 0
  rw [BitVec.toNat_sub]
  change ((2 ^ 64 - 1392 + (s.reg 2).toNat) % 2 ^ 64) % 8 = 0
  omega

theorem StackResources.subRead {s : CPU} (h : StackResources s) {off n : Nat}
    (fit : off + n ≤ 1392) (aligned : off % 8 = 0) : Readable s.mem (regionSlice (fullStack s) off n) := by
  refine ⟨regionSlice_valid _ _ _ h.valid fit, ?_, fun p hit => h.read p (regionSlice_inside _ _ _ h.valid fit p hit)⟩
  have a := h.alignedBase
  change ((fullStack s).base + BitVec.ofNat 64 off).toNat % 8 = 0
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem StackResources.subWrite {s : CPU} (h : StackResources s) {off n : Nat}
    (fit : off + n ≤ 1392) (aligned : off % 8 = 0) : Writable s.mem (regionSlice (fullStack s) off n) := by
  refine ⟨regionSlice_valid _ _ _ h.valid fit, ?_, fun p hit => h.write p (regionSlice_inside _ _ _ h.valid fit p hit)⟩
  exact (h.subRead fit aligned).aligned

theorem saved_slice (s : CPU) : savedRegion s = regionSlice (fullStack s) 1280 104 := by
  unfold savedRegion savedBase regionSlice fullStack
  apply congrArg (fun a => Region.mk a 104)
  bv_omega

theorem preparation_slice {s u : CPU} (sp : u.reg 2 = s.reg 2 - 400#64) :
    preparedArea u = regionSlice (fullStack s) 992 128 := by
  unfold preparedArea regionSlice fullStack
  rw [sp]
  apply congrArg (fun a => Region.mk a 128)
  bv_omega

theorem frame_window {s : CPU} (i : Nat) :
    s.reg 2 - 400#64 + BitVec.ofNat 64 i = (fullStack s).base + BitVec.ofNat 64 (992 + i) := by
  rw [BitVec.ofNat_add]
  unfold fullStack
  bv_omega

theorem contains_sub {s : CPU} (h : StackResources s) {r : Region} {off n : Nat}
    (slice : r = regionSlice (fullStack s) off n) (fit : off + n ≤ 1392) :
    ∀ p, r.Contains p → (fullStack s).Contains p := by
  rw [slice]
  exact regionSlice_inside _ _ _ h.valid fit

structure EntryGrants (base : Addr) (s : CPU) : Prop where
  stack : StackResources s
  text : TextAdmission base s
  pc : s.pc = base
  scalarValid : (scalarRegion s).Valid
  scalarRead : ∀ p, (scalarRegion s).Contains p → s.mem.canRead p 1 = true
  scalarAway : (fullStack s).Disjoint (scalarRegion s)
  orderRead : Readable s.mem (orderRegion base)
  orderAway : (fullStack s).Disjoint (orderRegion base)
  orderValue : (Crypto.P256.ModAdd.RISCV64.readLimbs s.mem (orderRegion base).base).value = order

theorem EntryGrants.rejection {base : Addr} {s : CPU} (h : EntryGrants base s) :
    RejectionResources base s := by
  have savedExtent : (savedRegion s).Valid := by
    rw [saved_slice]
    exact regionSlice_valid _ _ _ h.stack.valid (by decide : 1280 + 104 ≤ 1392)
  have savedPart := contains_sub h.stack (saved_slice s) (by decide : 1280 + 104 ≤ 1392)
  have read := h.stack.subRead (by decide : 0 + 1392 ≤ 1392) (by decide : 0 % 8 = 0)
  have write := h.stack.subWrite (by decide : 0 + 1392 ≤ 1392) (by decide : 0 % 8 = 0)
  have spillIndex (i : Nat) : (992 + (288 + 8 * i)) % 8 = 0 := by omega
  refine ⟨⟨h.pc, savedExtent, h.scalarValid, h.orderRead.extent,
    fun p hit => h.scalarAway p ⟨savedPart _ hit.1,hit.2⟩,
    fun p hit => h.orderAway p ⟨savedPart _ hit.1,hit.2⟩, h.orderValue⟩, h.text,
    ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i fit
    have granted := h.scalarRead _ (caller_region_contains_offset _ h.scalarValid i fit)
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one, scalarRegion] using granted
  · intro i fit
    rw [frame_window]
    have granted := write.window (992 + (288 + 8 * i)) (spillIndex i)
      (by change _ ≤ 1392; omega)
    simpa [regionSlice] using granted
  · intro i fit
    exact h.orderRead.window (8 * i) (by omega) (by change _ ≤ 32; omega)
  · intro i fit
    rw [frame_window]
    have granted := read.window (992 + (288 + 8 * i)) (spillIndex i)
      (by change _ ≤ 1392; omega)
    simpa [regionSlice] using granted

end Discv5.Imported.Secp256k1PublicKey.RISCV64
