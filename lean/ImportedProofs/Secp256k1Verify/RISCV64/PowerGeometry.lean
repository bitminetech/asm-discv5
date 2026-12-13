import ImportedProofs.Secp256k1Verify.RISCV64.CallSiteReplay
import ImportedProofs.Secp256k1LiftX.RISCV64.PowerAdmission

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice regionSlice_inside regionSlice_valid
  regionSlices_disjoint disjoint_subsets frame_base_end)
open Crypto.P256.ModPow.RISCV64 (input destination configuration exponentInput)
open Crypto.P256.ModPow (encodeMont)

set_option maxRecDepth 18000
set_option maxHeartbeats 7500000

abbrev inverseSite := Site.inverse
def powerBase (s : CPU) : Addr := s.pc + 0x10b0#64

structure PowerRegions (s out : CPU) : Prop where
  work : Crypto.P256.ModPow.RISCV64.stack out = regionSlice (stack s) 784 208
  output : Crypto.P256.ModPow.RISCV64.destination out = regionSlice (stack s) 1632 32
  source : input out = regionSlice (stack s) 1728 32
  exponent : exponentInput out = regionSlice (linked s) 0x1948 32
  config : configuration out = regionSlice (linked s) 0x1820 72

theorem inverse_geometry {s u out : CPU}
    (startSP : u.reg 2 = s.reg 2 - 944#64) (orderPtr : u.reg 25 = s.pc + 0x1820#64)
    (called : CallOperands inverseSite s.pc u out) : PowerRegions s out := by
  have sp : out.reg 2 = s.reg 2 - 944#64 := called.stack.trans startSP
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Crypto.P256.ModPow.RISCV64.stack stack
    rw [sp, stackRegion_slice _ _ _ _ (by decide)]
    simp [Crypto.HMACSHA256.stackRegion, BitVec.sub_sub]
  · unfold Crypto.P256.ModPow.RISCV64.destination stack
    rw [called.destination, startSP, stackRegion_slice _ _ _ _ (by decide)]
    congr 1
    change (s.reg 2 - 944#64) + 640#64 = (s.reg 2 - 304#64)
    bv_omega
  · unfold input stack
    rw [called.first, startSP, stackRegion_slice _ _ _ _ (by decide)]
    congr 1
    change (s.reg 2 - 944#64) + 736#64 = (s.reg 2 - 208#64)
    bv_omega
  · unfold exponentInput linked regionSlice
    rw [called.second]
    rfl
  · unfold configuration linked regionSlice
    rw [called.modulus, orderPtr]
    rfl

theorem inverse_stack {s u out : CPU} (h : Entry s) (startSP : u.reg 2 = s.reg 2 - 944#64)
    (called : CallOperands inverseSite s.pc u out) :
    208 ≤ (out.reg 2).toNat ∧ (out.reg 2).toNat % 16 = 0 := by
  have room : 944 ≤ (s.reg 2).toNat := by have := h.room; omega
  have noWrap := frame_base_end (s.reg 2) 944 room
  have total := h.room
  have align := h.aligned
  rw [called.stack, startSP]
  omega

end Discv5.Imported.Secp256k1Verify.RISCV64
