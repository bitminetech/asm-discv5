import ImportedProofs.Secp256k1Sign.WhoEmptyMemoryRISCV64

namespace Discv5.OnWhoareyou.RISCV64.Example

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM
open Discv5.Reseed.RISCV64 (VirtualState)
open Discv5.Bucket.RISCV64 (view)

set_option maxRecDepth 50000
set_option maxHeartbeats 4600000

open Discv5.RequestFind.RISCV64
open Discv5.Bucket.RISCV64 (savedGpr)

structure AtLookup (m : RegisterMachine) : Prop where
  board : Board m
  ram : Resident m
  pc : m.regs.get? .PC = some 2089616
  stack : m.regs.get? .x2 = some 917504
  arg : m.regs.get? .x10 = some 393216
  nonce : m.regs.get? .x11 = some 393368
  ret : m.regs.get? .x1 = some 2097190
  saved : ∀ i < 13, ∃ value, savedGpr m i = some value
  kept : ∀ a : Addr, ordinary a → (a.toNat < 917504 ∨ 917608 ≤ a.toNat) →
    (view placement m).byteAt a = contents a

variable {m : RegisterMachine}

theorem AtLookup.caller (h : AtLookup m) : Loaded placement m 2089616 := by
  intro i hi
  have n : RequestFind.RISCV64.image.length = 120 := by decide +kernel
  rw [n] at hi
  have atPC : ((2089616 : Addr) + BitVec.ofNat 64 i).toNat = 2089616 + i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    change (2089616 + i % 2^64) % 2^64 = _
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [h.kept _ (by change _ < 4194304; rw [atPC];omega) (by rw [atPC];omega)]
  simp only [contents,atPC,if_neg (show ¬2097152 ≤ 2089616 + i by omega),
    if_pos (show 2089616 ≤ 2089616 + i by omega), Nat.add_sub_cancel_left]
  have within : i < RequestFind.RISCV64.image.length := by omega
  simp [List.getElem?_eq_getElem within, getElem!_pos RequestFind.RISCV64.image i within]

theorem AtLookup.child (h : AtLookup m) :
    Model.ByteEqual.RISCV64.ImageMapped (view placement m) 2083168 := by
  intro i hi
  have n : Model.ByteEqual.RISCV64.linkedBytes.length ≤ 36 := by decide +kernel
  have small : i < 36 := by omega
  have atPC : ((2083168 : Addr) + BitVec.ofNat 64 i).toNat = 2083168 + i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    change (2083168 + i % 2^64) % 2^64 = _
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [h.kept _ (by change _ < 4194304; rw [atPC];omega) (by rw [atPC];omega)]
  simp only [contents,atPC,if_neg (show ¬2097152 ≤ 2083168 + i by omega),
    if_neg (show ¬2089616 ≤ 2083168 + i by omega),
    if_pos (show 2083168 ≤ 2083168 + i by omega), Nat.add_sub_cancel_left]
  simp [List.getElem?_eq_getElem hi, getElem!_pos Model.ByteEqual.RISCV64.linkedBytes i hi]

end Discv5.OnWhoareyou.RISCV64.Example
