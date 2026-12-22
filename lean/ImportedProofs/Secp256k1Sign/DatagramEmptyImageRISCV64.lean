import Requirements.Discv5OnDatagramRISCV64
import ImportedProofs.Secp256k1Sign.WhoUserBoundaryRISCV64

namespace Discv5.OnDatagram.RISCV64.Example

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM (total ordinary machine Board Backed machine_board machine_byte)
open Discv5.Reseed.RISCV64 (VirtualState PeerPlatform TranslatedMemory)
open Crypto.AES128CTR.RISCV64 (CtrRoutine literals)
open Crypto.Baseline (Region)

set_option maxRecDepth 55000
set_option maxHeartbeats 5800000

def table (n : Nat) : CtrRoutine :=
  if 4960 ≤ n then .mix else if 3648 ≤ n then .sbox else if 2496 ≤ n then .bitslice else
  if 2320 ≤ n then .encrypt else if 1824 ≤ n then .xor else if 1536 ≤ n then .expand else .wrapper

def length : CtrRoutine → Nat
  | .wrapper => 188
  | .expand => 288
  | .xor => 486
  | .encrypt => 174
  | .bitslice => 1140
  | .sbox => 1304
  | .mix => 574

theorem layout (r : CtrRoutine) :
    Crypto.Keccak256.byteLength r.bytes = length r ∧ r.offset + length r ≤ 6266 := by
  cases r <;> decide +kernel

theorem selected (r : CtrRoutine) (j : Nat) (hj : j < length r) :
    table (r.offset+j) = r := by
  cases r <;> simp [length,table,CtrRoutine.offset,Crypto.AES128CTR.RISCV64.ctrOffset,
    Crypto.AES128CTR.RISCV64.expandOffset,Crypto.AES128CTR.RISCV64.ctrXorOffset,
    Crypto.AES128CTR.RISCV64.encrypt4Offset,Crypto.AES128CTR.RISCV64.bitsliceOffset,
    Crypto.AES128CTR.RISCV64.sboxOffset,Crypto.AES128CTR.RISCV64.mixOffset] at * <;>
    (first | omega | split_ifs <;> first | rfl | omega)

end Discv5.OnDatagram.RISCV64.Example
