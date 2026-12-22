import ImportedProofs.Secp256k1Sign.WhoEmptyLookupRISCV64

namespace Discv5.OnWhoareyou.RISCV64.Example

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM
open Discv5.Reseed.RISCV64 (VirtualState)
open Discv5.Bucket.RISCV64 (view)

set_option maxRecDepth 50000
set_option maxHeartbeats 4600000

open Discv5.RequestFind.RISCV64
open Discv5.RISCV64.LinuxRAM (mappedBytes)
open Discv5.LogDistance.RISCV64 (link)

variable {m : RegisterMachine} (h : AtLookup m)
include h

theorem AtLookup.stackPointer : RequestFind.RISCV64.stackPointer m = 917504 := by
  unfold RequestFind.RISCV64.stackPointer
  rw [h.stack]
  rfl

theorem AtLookup.context : RequestFind.RISCV64.context m = 393224 := by
  unfold RequestFind.RISCV64.context scratch
  rw [h.arg]
  rfl

theorem AtLookup.needle : RequestFind.RISCV64.needle m = 393368 := by
  unfold RequestFind.RISCV64.needle
  rw [h.nonce]
  rfl

theorem AtLookup.contextValue : statePointer placement m = 65536 := by
  unfold statePointer
  rw [h.context]
  have mem (a : Addr) (lo : a.toNat < 917504) :
      (view placement m).byteAt a = contents a :=
    h.kept a (Nat.lt_trans lo (by decide : 917504 < total)) (.inl lo)
  simp (disch := decide +kernel) only [mappedBytes,mem]
  rfl

theorem AtLookup.stackRange (a : Addr) (hit : (RequestFind.RISCV64.stack m).Contains a) :
    917392 ≤ a.toNat ∧ a.toNat < 917504 := by
  unfold RequestFind.RISCV64.stack at hit
  rw [h.stackPointer] at hit
  exact hit

theorem AtLookup.dataRange (a : Addr) (read : InputData placement m a) :
    a.toNat < 459000 := by
  rcases read with ctx | table | nonce
  · unfold contextLoan at ctx
    rw [h.context] at ctx
    exact Nat.lt_trans ctx.2 (by decide)
  · unfold tableLoan RequestFind.RISCV64.table at table
    rw [h.contextValue] at table
    exact Nat.lt_trans table.2 (by decide)
  · unfold needleLoan at nonce
    rw [h.needle] at nonce
    exact Nat.lt_trans nonce.2 (by decide)

omit h in
theorem codeRange (a : Addr) (hit : InputCode 2089616 a) : executable a := by
  rcases hit with c | c
  all_goals exact ⟨Nat.le_trans (by decide) c.1,Nat.lt_trans c.2 (by decide)⟩

theorem AtLookup.apart (a : Addr) (hit : (RequestFind.RISCV64.stack m).Contains a) :
    ¬InputCode 2089616 a ∧ ¬InputData placement m a := by
  have range := h.stackRange a hit
  exact ⟨fun c => by have := (codeRange a c).1; omega,
    fun d => by have := h.dataRange a d; omega⟩

end Discv5.OnWhoareyou.RISCV64.Example
