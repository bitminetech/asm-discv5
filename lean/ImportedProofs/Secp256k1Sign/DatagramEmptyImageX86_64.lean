import Requirements.Discv5OnDatagramX86_64

namespace Discv5.OnDatagram.X86_64.Example

open X86
open Discv5.Copy.X86_64 (Grants Completed Entry Observation)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory store64_outside)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.AES128CTR.X86_64 (CtrRoutine literals)
open Crypto.Baseline (Region Authority)
open Discv5.Baseline (Address)

set_option maxHeartbeats 6200000
set_option maxRecDepth 56000

/-- Linux node placement and little-endian call displacements. -/
def decoder : PacketDecode.X86_64.Program :=
  ⟨0x230e50,0x230410,0x236280,0x2304a0,
    ⟨0xfffff518,0x5370,0xfffff49d,0xfffff423,0xfffff40c,0xfffff3b7,
     0xfffff390,0xfffff412,0xfffff329,0xfffff316,0xfffff300,0xfffff2e4⟩⟩

theorem linked : PacketDecode.X86_64.Relocations decoder.wrapper decoder.copy decoder.ctr
    decoder.loadBE decoder.calls := by constructor <;> decide +kernel

def table (n : Nat) : CtrRoutine :=
  if 5728 ≤ n then .mix else if 3424 ≤ n then .sbox else if 2016 ≤ n then .bitslice else
  if 1872 ≤ n then .encrypt else if 1632 ≤ n then .xor else if 1248 ≤ n then .expand else .wrapper

def length : CtrRoutine → Nat
  | .wrapper => 129
  | .expand => 371
  | .xor => 232
  | .encrypt => 144
  | .bitslice => 1398
  | .sbox => 2289
  | .mix => 347

theorem layout (r : CtrRoutine) :
    Crypto.Keccak256.byteLength r.bytes = length r ∧ r.offset + length r ≤ 6328 := by
  cases r <;> decide +kernel

theorem selected (r : CtrRoutine) (j : Nat) (hj : j < length r) :
    table (r.offset+j) = r := by
  cases r <;> simp [length,table,CtrRoutine.offset,Crypto.AES128CTR.X86_64.ctrOffset,
    Crypto.AES128CTR.X86_64.expandOffset,Crypto.AES128CTR.X86_64.ctrXorOffset,
    Crypto.AES128CTR.X86_64.encrypt4Offset,Crypto.AES128CTR.X86_64.bitsliceOffset,
    Crypto.AES128CTR.X86_64.sboxOffset,Crypto.AES128CTR.X86_64.mixOffset] at * <;>
    (first | omega | split_ifs <;> first | rfl | omega)

end Discv5.OnDatagram.X86_64.Example
