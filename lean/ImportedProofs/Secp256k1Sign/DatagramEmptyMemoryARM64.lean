import ImportedProofs.Secp256k1Sign.DatagramEmptyImageARM64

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

def contents (q : Address) : BitVec 8 :=
  let n := q.toNat
  if n < 1048576 then
    if n = 0x6000a then 1 else if n = 0x90018 then 6 else 0
  else if 0x23f1b0 ≤ n ∧ n < 0x23f1b6 then PacketDecode.ARM64.protocolBytes[n-0x23f1b0]!
  else
    let k := selectSlot n
    k.program.code[n-k.start]!

def ram : Memory :=
  ⟨fun q => some (some (if q.toNat < 1048576 then Perm.rw else Perm.rx),contents q)⟩

def buffers : Buffers := ⟨0x60000,0x10000,0x70000,0x90000⟩

def input : Input := ⟨Vector.replicate 32 0,⟨0,6,Vector.replicate 16 0⟩,ByteArray.empty⟩

def cpu : State :=
  (({pc := 0x242510,sp := 0xe0060,mem := ram} : State).writeReg64 .x0 0x60000).writeReg64 .x1 0x90000

theorem index {b j : Nat} (fit : b+j < 2^64) :
    (BitVec.ofNat 64 b + BitVec.ofNat 64 j).toNat = b+j := by
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]

theorem Slot.loaded (k : Slot) : k.program.CodeLoaded ram := by
  obtain ⟨base,len,align,lo,hi⟩ := k.layout
  rw [Program.CodeLoaded,base]
  refine ⟨align,by omega,?_⟩
  intro j hj
  have small := hj
  rw [len] at small
  have addr : (k.program.base + BitVec.ofNat 64 j).toNat = k.start + j := by
    rw [BitVec.toNat_add_of_lt (by rw [base,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; omega),
      base,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨atSlot,away⟩ := k.selected j small
  have low : ¬k.start + j < 1048576 := by omega
  change contents (k.program.base + BitVec.ofNat 64 j) = _ ∧ (some ((if (k.program.base + BitVec.ofNat 64 j).toNat < 1048576
    then Perm.rw else Perm.rx).rwx) = some Perm.rx) ∧ _
  refine ⟨?_,by rw [addr,if_neg low]; rfl,?_⟩
  · simp only [contents,addr,if_neg low,if_neg away,atSlot,Nat.add_sub_cancel_left]
    exact getElem!_pos k.program.code j hj
  · simp [ram,Memory.isLazyFree,addr,low,Perm.rx]

end Discv5.OnDatagram.ARM64.Example
