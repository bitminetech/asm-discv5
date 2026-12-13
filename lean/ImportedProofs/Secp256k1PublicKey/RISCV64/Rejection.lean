import ImportedProofs.Secp256k1PublicKey.RISCV64.Frame
import ImportedProofs.Secp256k1PublicKey.RISCV64.Validation

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Invert.RISCV64 (scalar execute)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Secp256k1PointDouble.RISCV64 (savedMemory savedBase savedWords restores restore_memory restoreOne returnTail execute_cons)
open Crypto.Kzg.FrFromDigest (digestWords)
open Crypto.P256.PointLoad.RISCV64 (comparisonWords)
open Crypto.Keccak256 (byteLength)

def readOrderAddress : List Crypto.X25519.Invert.RISCV64.Op := [scalar (.auipc 30 0x3000) 4, scalar (.addi 30 30 (-0x3b8#64)) 4]

theorem order_decoding :
    ((instructions.drop 104).take 2).mapM decodeChunk = some (readOrderAddress.map Op.core) ∧
    byteLength (instructions.take 104) = 0x148 := by decide +kernel

set_option linter.unusedSimpArgs false in
theorem order_address (s : CPU) :
    let t := execute readOrderAddress s
    t.pc = s.pc + 8#64 ∧ t.reg 30 = s.pc + 0x2c48#64 ∧ t.mem = s.mem ∧
      t.reg 2 = s.reg 2 ∧ comparisonWords t = comparisonWords s := by
  simp (config := {decide := true}) [readOrderAddress, execute, scalar,
    Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg, comparisonWords,
    BitVec.sub_eq_add_neg, BitVec.add_assoc]

def atCompare (s : CPU) := execute readOrderAddress (runDecoded (readScalar 0) (execute openFrame s))
def dispatched (s : CPU) := Crypto.Poly1305.RISCV64.execute (compareCode ++ gateCode) (atCompare s)

structure Dispatched (base : Addr) (s t : CPU) : Prop where
  pc : t.pc = base + (if validScalar (digestWords s.mem (s.reg 10)).value then 0x1ae#64 else 0x338#64)
  stack : t.reg 2 = s.reg 2 - 400#64
  status : t.reg 10 = 4#64
  scalar : comparisonWords t = digestWords s.mem (s.reg 10)
  memory : t.mem = savedMemory s

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem dispatch_effect {base : Addr} {s : CPU} (pc : s.pc = base)
    (constants : (orderWordsAt (atCompare s)).value = order)
    (preserved : digestWords (savedMemory s) (s.reg 10) = digestWords s.mem (s.reg 10)) :
    Dispatched base s (dispatched s) := by
  let opened := execute openFrame s
  let key := runDecoded (readScalar 0) opened
  have entry := open_effect s
  have read := read_scalar 0 opened
  have address := order_address key
  obtain ⟨branch, mem, sp, words, status⟩ := validation_effect (atCompare s) constants
  have atPC : (atCompare s).pc = base + 0x150#64 := by
    rw [show (atCompare s).pc = _ from address.1, show key.pc = _ from read.pc,
      show opened.pc = _ from entry.pc, pc]
    simp [BitVec.add_assoc]
  have atSP : (atCompare s).reg 2 = s.reg 2 - 400#64 :=
    address.2.2.2.1.trans ((coordinate_keeps 0 opened 2 (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans entry.stack)
  have atKey : comparisonWords (atCompare s) = digestWords s.mem (s.reg 10) := by
    rw [show comparisonWords (atCompare s) = comparisonWords key from address.2.2.2.2]
    rw [show comparisonWords key = _ from read.limbs, show opened.mem = _ from entry.memory,
      show opened.reg 9#5 = _ from entry.scalar]
    simpa using preserved
  refine ⟨?_, sp.trans atSP, status, words.trans atKey,
      mem.trans (address.2.2.1.trans (read.memory.trans entry.memory))⟩
  rw [show (dispatched s).pc = _ from branch, atKey, atPC]
  split <;> simp [BitVec.add_assoc]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem return_keeps_status (s : CPU) :
    (execute closeFrame s).reg 10#5 = s.reg 10#5 := by
  have listKept (slots : List FrameSlot) (included : ∀ slot ∈ slots, slot ∈ frameSlots) (u : CPU) :
      (execute (slots.map restoreOne ++ returnTail) u).reg 10#5 = u.reg 10#5 := by
    induction slots generalizing u with
    | nil =>
      change ((u.advance 2).put 2 (u.reg 2 + 400#64)).reg 10#5 = _
      rw [Crypto.RISCV64.reg_put]
      split
      · contradiction
      · split
        · contradiction
        · rfl
    | cons item rest ih =>
      have avoids : ∀ item ∈ frameSlots, item.register ≠ 10#5 := by decide +kernel
      rw [List.map_cons, List.cons_append, execute_cons, ih (fun x hx => included x (List.mem_cons_of_mem _ hx))]
      change ((u.advance 2).put item.register _).reg 10#5 = _
      rw [Crypto.RISCV64.reg_put]
      split
      · contradiction
      · split
        · rename_i equal
          exact False.elim (avoids item (included item List.mem_cons_self) equal.symm)
        · rfl
  exact listKept frameSlots (fun _ h => h) s

structure Rejected (s t : CPU) : Prop where
  pc : t.pc = s.reg 1
  stack : t.reg 2 = s.reg 2
  status : t.reg 10 = 4#64
  memory : t.mem = savedMemory s
  registers : ∀ slot ∈ frameSlots, t.reg slot.register = s.reg slot.register

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem rejected_effect {base : Addr} {s : CPU} (dispatched : Dispatched base s t)
    (invalid : ¬ validScalar (digestWords s.mem (s.reg 10)).value)
    (link : (s.reg 1).toNat % 2 = 0) : t.pc = base + 0x338#64 ∧ Rejected s (execute closeFrame t) := by
  have assignment : ∀ slot ∈ frameSlots, slot.index < 13 ∧ frameSlot slot.index = slot := by decide +kernel
  have slots (slot : FrameSlot) (hit : slot ∈ frameSlots) :
      t.mem.read64 (t.reg 2 + BitVec.ofNat 64 (288 + 8 * slot.index)) = s.reg slot.register := by
    rw [dispatched.memory, dispatched.stack, BitVec.ofNat_add, ← BitVec.add_assoc]
    change (savedMemory s).read64 (savedBase s + BitVec.ofNat 64 (8 * slot.index)) = _
    unfold savedMemory
    rw [writeWords_word _ _ _ 13 slot.index (assignment slot hit).1 (by decide), savedWords, (assignment slot hit).2]
  obtain ⟨stack, pc, registers⟩ := restores t s.reg slots link
  have epilogue : t.pc = base + 0x338#64 := by rw [dispatched.pc, if_neg invalid]
  exact ⟨epilogue, pc, stack.trans (by rw [dispatched.stack, BitVec.sub_add_cancel]),
    (return_keeps_status t).trans dispatched.status, (restore_memory t).trans dispatched.memory, registers⟩

end Discv5.Imported.Secp256k1PublicKey.RISCV64
