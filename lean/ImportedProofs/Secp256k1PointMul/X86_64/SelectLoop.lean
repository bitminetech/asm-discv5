import ImportedProofs.Secp256k1PointMul.X86_64.Select
import ImportedProofs.Secp256k1PointDouble.X86_64.Entry

namespace Discv5.Imported.Secp256k1PointMul.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Mul.X86_64 (writes writes_byteView)
open Crypto.X86_64 (byteView_read64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.ARM64.Imported (address_delta)
open Secp256k1PointDouble.X86_64 (copied_frame copied_value)

def selectPrefix (s : Cpu) : Nat → Cpu
  | 0 => s
  | n + 1 => execute selectionCode (selectPrefix s n)

def selectedFieldWord (s : Cpu) (bit : Bool) (i : Nat) : Val :=
  s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 (8 * i) + if bit then 96#64 else 0#64)

structure SelectInput (base : Val) (s : Cpu) (bit : Bool) : Prop where
  live : s.ms = none
  pc : s.rip = base + 0x158#64
  index : s.regs.get .rcx = 0#64
  mask : s.regs.get .rax = if bit then -1#64 else 0#64
  canonical : canonical (base + 0x158#64) = true

structure SelectLoopView (base : Val) (s t : Cpu) (n : Nat) (bit : Bool) : Prop where
  pc : t.rip = base + (if n < 12 then 0x158#64 else 0x175#64)
  index : t.regs.get .rcx = BitVec.ofNat 64 n
  live : t.ms = none
  retained : ∀ r, r ≠ .rdx → r ≠ .rsi → r ≠ .rcx → t.regs.get r = s.regs.get r
  memory : t.mem = writes s.mem (s.regs.get .rsp) (selectedFieldWord s bit) n

private theorem freshWord (s : Cpu) (bit : Bool) {n : Nat} (bound : n < 12)
    (addend : Nat) (tail : addend ≤ 96) :
    (writes s.mem (s.regs.get .rsp) (selectedFieldWord s bit) n).readSize .q
        (s.regs.get .rsp + BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 addend) =
      s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 addend) := by
  rw [byteView_read64, byteView_read64, writes_byteView]
  apply read64_eq_of_cells
  intro j
  apply writeWords_outside
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
  omega

theorem selectPrefix_effect {base : Val} {s : Cpu} {bit : Bool} (entry : SelectInput base s bit)
    (n : Nat) (bound : n ≤ 12) : SelectLoopView base s (selectPrefix s n) n bit := by
  induction n with
  | zero => exact ⟨entry.pc, entry.index, entry.live, fun _ _ _ _ => rfl, rfl⟩
  | succ n ih =>
    let t := selectPrefix s n
    let i : Fin 12 := ⟨n, by omega⟩
    have before := ih (by omega)
    have currentPC : t.rip = base + 0x158#64 := by
      rw [show t.rip = _ from before.pc, if_pos (by omega : n < 12)]
    have mask : t.regs.get .rax = if bit then -1#64 else 0#64 :=
      (before.retained .rax (by decide) (by decide) (by decide)).trans entry.mask
    have active := before.retained .rsp (by decide) (by decide) (by decide)
    have result := select_effect i before.live currentPC before.index entry.canonical bit mask
    have dest : selectAddress t = s.regs.get .rsp + BitVec.ofNat 64 (8 * n) := by
      unfold selectAddress
      rw [active, before.index, ← BitVec.ofNat_mul, Nat.mul_comm]
    have chosen : (if bit then t.mem.readSize .q (selectAddress t + 96#64)
        else t.mem.readSize .q (selectAddress t)) = selectedFieldWord s bit n := by
      rw [dest, before.memory]
      cases bit
      · simpa only [selectedFieldWord, Bool.false_eq_true, if_false, BitVec.add_zero] using freshWord s false (by omega) 0 (by decide)
      · exact freshWord s true (by omega) 96 (by decide)
    change SelectLoopView base s (execute selectionCode t) (n+1) bit
    refine ⟨result.pc, result.index, result.live, ?_, ?_⟩
    · intro r dx si cx
      exact (result.retained r dx si cx).trans (before.retained r dx si cx)
    · rw [result.memory, chosen, dest, before.memory, writes, Nat.mul_comm n 8]

attribute [local irreducible] selectPrefix

theorem selection_frame {base : Val} {s : Cpu} {bit : Bool} (entry : SelectInput base s bit)
    {r : Crypto.Baseline.Region} (valid : r.Valid) (width : r.bytes = 96)
    (address : r.base = s.regs.get .rsp) (p : Val) (outside : ¬r.Contains p) :
    (selectPrefix s 12).mem.read p = s.mem.read p := by
  have view := selectPrefix_effect entry 12 (by decide)
  have m : (selectPrefix s 12).mem = writes s.mem r.base (selectedFieldWord s bit) 12 := by
    rw [view.memory, address]
  exact copied_frame valid width _ m p outside

theorem selection_value {base : Val} {s : Cpu} {bit : Bool} (entry : SelectInput base s bit)
    (coord : Fin 3) :
    ValueAt (selectPrefix s 12).mem (s.regs.get .rsp + BitVec.ofNat 64 (32 * coord.val)) =
      ValueAt s.mem (s.regs.get .rsp + BitVec.ofNat 64 (32 * coord.val) + if bit then 96#64 else 0#64) := by
  let offset : Nat := if bit then 96 else 0
  have view := selectPrefix_effect entry 12 (by decide)
  have m : (selectPrefix s 12).mem = writes s.mem (s.regs.get .rsp)
      (fun i => s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 (offset + 8 * i))) 12 := by
    have words : selectedFieldWord s bit =
        (fun i => s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 (offset + 8 * i))) := by
      funext i
      unfold selectedFieldWord offset
      cases bit <;> simp [BitVec.ofNat_add, BitVec.add_assoc, Nat.add_comm]
    rw [view.memory, words]
  have eq := copied_value m (4 * coord.val) (by have := coord.isLt; omega)
  have bytes : 8 * (4 * coord.val) = 32 * coord.val := by omega
  rw [bytes, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 offset), ← BitVec.add_assoc] at eq
  cases bit <;> simpa only [offset, Bool.false_eq_true, if_false, if_true, BitVec.add_zero] using eq

end Discv5.Imported.Secp256k1PointMul.X86_64
