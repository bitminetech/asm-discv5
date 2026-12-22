import ImportedProofs.Secp256k1Sign.WhoEmptySpace
import ImportedProofs.Secp256k1Sign.WhoJourneyFetchARM64

namespace Discv5.OnWhoareyou.ARM64.Example

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_canWrite writeWords_outside writeWords_perm)
open Discv5.Baseline (Address)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)

set_option maxRecDepth 54000
set_option maxHeartbeats 5200000

def wordByte (words : List (BitVec 32)) (k : Nat) : BitVec 8 :=
  (words[k / 4]! >>> (8 * (k % 4))).truncate 8

def contents (q : Address) : BitVec 8 :=
  if 2097152 ≤ q.toNat then (bytes .linuxNode)[q.toNat - 2097152]!.toBitVec else
  if 2088448 ≤ q.toNat then wordByte RequestFind.Image.arm64 (q.toNat - 2088448) else
  if 2081072 ≤ q.toNat then wordByte Model.ByteEqual.Image.arm64Words (q.toNat - 2081072) else
  Empty.byte q

def ram : Memory :=
  ⟨fun q => some (some ⟨true,decide (q.toNat < 1048576),decide (1048576 ≤ q.toNat),false,true⟩,contents q)⟩

def cpu : State :=
  ({pc := 2097152,sp := 917600,mem := ram} : State).writeReg64 .x0 393216

theorem save : SaveAccess cpu := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  change ∀ i : Fin 12, ram.canWrite (917504 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  decide +kernel

theorem index {b j : Nat} (fit : b+j < 2^64) :
    (BitVec.ofNat 64 b + BitVec.ofNat 64 j).toNat = b+j := by
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]

theorem image : Installed .linuxNode cpu.pc cpu := by
  have size : (bytes .linuxNode).length = 584 := by decide +kernel
  refine ⟨by rw [size]; decide +kernel,by decide +kernel,?_,?_⟩
  · intro j hj
    rw [size] at hj
    change contents (2097152#64 + BitVec.ofNat 64 j) = _
    unfold contents
    have addr := index (b := 2097152) (j := j) (by omega)
    rw [addr,if_pos (by omega),Nat.add_sub_cancel_left]
  · apply (allPerm_true_iff _ (·.x) _ _).mpr
    intro j hj
    rw [size] at hj
    change decide (1048576 ≤ (2097152#64 + BitVec.ofNat 64 j).toNat) = true
    rw [index (b := 2097152) (by omega)]
    exact decide_eq_true (by omega)

def entered := toLookup .linuxNode cpu

theorem shape :
    entered.pc = 2088448 ∧ entered.readReg64 .lr = 2097192 ∧ entered.sp = 917504 ∧
    entered.readReg64 .x0 = 393216 ∧ entered.readReg64 .x1 = 393368 ∧
    entered.mem = frameMem cpu 96 ∧ entered.status = .Running := by
  obtain ⟨pc,lr,sp,_,a,b,m,s⟩ := entry_shape .linuxNode cpu save
  exact ⟨pc.trans (by decide +kernel),lr.trans (by decide +kernel),sp.trans (by decide +kernel),
    a.trans (by decide +kernel),b.trans (by decide +kernel),m,s⟩

theorem read (q : Address) (hq : 96 ≤ (q - 917504).toNat) :
    entered.mem.read8 q = contents q := by
  rw [shape.2.2.2.2.2.1]
  exact read8_of_cell _ (writeWords_outside _ _ _ 12 _ hq)

theorem perm (q : Address) : entered.mem.perm q = ram.perm q := by
  rw [shape.2.2.2.2.2.1]
  exact writeWords_perm _ _ _ 12 q

theorem readable (q : Address) : entered.mem.canRead q 1 = true := by
  rw [shape.2.2.2.2.2.1]
  apply writeWords_canRead _ _ _ 12
  rfl

end Discv5.OnWhoareyou.ARM64.Example
