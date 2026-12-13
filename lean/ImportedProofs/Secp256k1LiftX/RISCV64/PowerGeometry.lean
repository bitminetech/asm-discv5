import ImportedProofs.Secp256k1LiftX.RISCV64.CallStage
import ImportedProofs.Secp256k1LiftX.RISCV64.UserFetchWindow
import Proofs.P256ModPow.RISCVInvocation

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion stackRegion_slice frame_base_end regionSlice regionSlice_valid
  regionSlice_inside regionSlices_disjoint)
open Crypto.P256.ModPow.RISCV64 (stack destination input configuration exponentInput)
open Crypto.Keccak256 (byteLength)

def stackAt (s : CPU) : Region := stackRegion (s.reg 2) 512
def outputAt (s : CPU) : Region := ⟨s.reg 10, 96⟩
def inputAt (s : CPU) : Region := ⟨s.reg 11, 33⟩
def imageAt (s : CPU) : Region := ⟨s.pc, 0x11f8⟩
def fieldRecord (s : CPU) : Region := regionSlice (imageAt s) 0x1068 72
def exponentRecord (s : CPU) : Region := regionSlice (imageAt s) 0x11d8 32

def scope (s : CPU) : BorrowScope where
  shared p := (imageAt s).Contains p ∨ (inputAt s).Contains p
  exclusive p := (stackAt s).Contains p ∨ (outputAt s).Contains p

structure PowerGeometry (initial entry : CPU) : Prop where
  work : stack entry = regionSlice (stackAt initial) 0 208
  result : destination entry = regionSlice (stackAt initial) 272 32
  radicand : input entry = regionSlice (stackAt initial) 240 32
  modulus : configuration entry = fieldRecord initial
  exponent : exponentInput entry = exponentRecord initial

theorem power_geometry {initial before : CPU}
    (site : before.pc = initial.pc + BitVec.ofNat 64 CallSite.candidate.startOffset)
    (stacked : before.reg 2 = initial.reg 2 - 304#64)
    (pool : before.reg 27 = initial.pc + 0x1068#64) :
    PowerGeometry initial (CallSite.candidate.entered before) := by
  have entry : EnteredChild .candidate initial.pc before (CallSite.candidate.entered before) :=
    CallSite.candidate.enters site
  constructor
  · unfold stack stackAt
    rw [stackRegion_slice _ _ _ _ (by decide)]
    unfold stackRegion
    rw [entry.stack, stacked, BitVec.sub_sub]
    rfl
  · unfold destination stackAt
    rw [entry.destination, CallSite.pointers, stacked, stackRegion_slice _ _ _ _ (by decide)]
    congr 1
    bv_omega
  · unfold input stackAt
    rw [entry.left, CallSite.pointers, stacked, stackRegion_slice _ _ _ _ (by decide)]
    congr 1
    bv_omega
  · unfold configuration fieldRecord
    rw [entry.modulus, pool]
    rfl
  · unfold exponentInput exponentRecord
    rw [entry.right, CallSite.pointers, site, BitVec.add_assoc]
    rfl

theorem power_room {initial entry : CPU}
    (aligned : (initial.reg 2).toNat % 16 = 0) (available : 512 ≤ (initial.reg 2).toNat)
    (sp : entry.reg 2 = initial.reg 2 - 304#64) :
    208 ≤ (entry.reg 2).toNat ∧ (entry.reg 2).toNat % 16 = 0 := by
  have reserve := frame_base_end (initial.reg 2) 304 (by omega)
  rw [sp]
  omega

theorem child_fetch_within (s : CPU) (r : Routine) :
    fetchRegion s.pc r = regionSlice (imageAt s) r.offset (byteLength (Routine.bytes r) + 2) := rfl

theorem child_fetch_fits (r : Routine) :
    r.offset + (byteLength (Routine.bytes r) + 2) ≤ 0x11f8 := by
  cases r <;> decide +kernel

theorem PowerGeometry.work_disjoint {initial entry : CPU} (g : PowerGeometry initial entry)
    (valid : (stackAt initial).Valid) :
    (stack entry).Disjoint (input entry) ∧ (stack entry).Disjoint (destination entry) := by
  rw [g.work, g.radicand, g.result]
  exact ⟨regionSlices_disjoint _ 0 208 240 32 valid (by decide) (by change _ ≤ 512; decide),
    regionSlices_disjoint _ 0 208 272 32 valid (by decide) (by change _ ≤ 512; decide)⟩

end Discv5.Imported.Secp256k1LiftX.RISCV64
