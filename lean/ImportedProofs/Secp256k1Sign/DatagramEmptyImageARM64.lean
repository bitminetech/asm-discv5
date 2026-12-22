import Requirements.Discv5OnDatagramARM64

namespace Discv5.OnDatagram.ARM64.Example

open Arm64 Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (CtrRoutine literalProgram)
open Discv5.Baseline (Address)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)
open Discv5.Copy.ARM64 (Entry Completed)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_perm writeWords_outside)
open Crypto.Baseline (Region)

set_option maxRecDepth 54000
set_option maxHeartbeats 5400000

/-- The linked Linux node addresses and call encodings. -/
def decoder : Decoder :=
  ⟨0x23e100,0x244310,0x23e1d0,
    ⟨0x97fffd22,0x940015a1,0x97fffd08,0x97fffcf0,0x97fffced,0x97fffcdd,
     0x97fffcd4,0x97fffd05,0x97fffcbd,0x97fffcb9,0x97fffcb5,0x97fffcb1⟩⟩

theorem linked : PacketDecode.ARM64.Relocations 0x23ebe0 decoder.copy decoder.ctr decoder.loadBE
    decoder.calls := by constructor <;> decide +kernel

inductive Slot where
  | move | load | decode | parent | wrapper | expand | xor | encrypt | bitslice | sbox | mix | literal

def Slot.program : Slot → Program
  | .move => Discv5.Copy.ARM64.program 0x23e100
  | .load => Discv5.LoadBE.ARM64.program 0x23e1d0
  | .decode => PacketDecode.ARM64.program 0x23ebe0 decoder.calls
  | .parent => image .linuxNode 0x242510
  | .wrapper => CtrRoutine.program .wrapper 0x244310
  | .expand => CtrRoutine.program .expand 0x244310
  | .xor => CtrRoutine.program .xor 0x244310
  | .encrypt => CtrRoutine.program .encrypt 0x244310
  | .bitslice => CtrRoutine.program .bitslice 0x244310
  | .sbox => CtrRoutine.program .sbox 0x244310
  | .mix => CtrRoutine.program .mix 0x244310
  | .literal => literalProgram 0x244310

def Slot.start : Slot → Nat
  | .move => 0x23e100
  | .load => 0x23e1d0
  | .decode => 0x23ebe0
  | .parent => 0x242510
  | .wrapper => 0x244310
  | .expand => 0x244700
  | .xor => 0x244800
  | .encrypt => 0x244900
  | .bitslice => 0x2449b0
  | .sbox => 0x244cf0
  | .mix => 0x245310
  | .literal => 0x245548

def Slot.size : Slot → Nat
  | .move => 48
  | .load => 32
  | .decode => 644
  | .parent => 244
  | .wrapper => 168
  | .expand => 252
  | .xor => 248
  | .encrypt => 172
  | .bitslice => 832
  | .sbox => 1564
  | .mix => 344
  | .literal => 104

theorem Slot.layout (k : Slot) :
    k.program.base.toNat = k.start ∧ k.program.code.length = k.size ∧
    k.start % 4 = 0 ∧ 1048576 ≤ k.start ∧ k.start + k.size ≤ 3145728 := by
  cases k <;> decide +kernel

def selectSlot (n : Nat) : Slot :=
  if 0x245548 ≤ n then .literal else
  if 0x245310 ≤ n then .mix else
  if 0x244cf0 ≤ n then .sbox else
  if 0x2449b0 ≤ n then .bitslice else
  if 0x244900 ≤ n then .encrypt else
  if 0x244800 ≤ n then .xor else
  if 0x244700 ≤ n then .expand else
  if 0x244310 ≤ n then .wrapper else
  if 0x242510 ≤ n then .parent else
  if 0x23ebe0 ≤ n then .decode else
  if 0x23e1d0 ≤ n then .load else
  .move

theorem Slot.selected (k : Slot) (j : Nat) (hj : j < k.size) :
    selectSlot (k.start+j) = k ∧ ¬(0x23f1b0 ≤ k.start+j ∧ k.start+j < 0x23f1b6) := by
  cases k <;> simp only [start,size,selectSlot] at * <;> split_ifs <;> first | omega | exact ⟨rfl,by omega⟩

end Discv5.OnDatagram.ARM64.Example
