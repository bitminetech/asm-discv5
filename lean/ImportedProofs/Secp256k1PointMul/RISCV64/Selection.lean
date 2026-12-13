import ImportedProofs.Secp256k1PointMul.RISCV64.Mask
import ImportedProofs.Secp256k1PointMul.RISCV64.ChildFront

namespace Discv5.Imported.Secp256k1PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access reg_put reg_advance)
open Crypto.X25519.Invert.RISCV64 (Op execute DataGrants observations)
open Crypto.RISCV64.Linked (Replay fragment_replay)

def selectionAddress (s : CPU) : Addr := s.reg 2 + s.reg 6
private def selectionWrite : List Op := selectionCode.take 7
private def selectionLatch : List Op := selectionCode.drop 7

private theorem advance_put (s : CPU) (r : Reg) (v : Addr) (n : Nat) :
    (s.put r v).advance n = (s.advance n).put r v := rfl

private theorem advance_sum (s : CPU) (m n : Nat) : (s.advance m).advance n = s.advance (m + n) := by
  simp [CPU.advance, BitVec.ofNat_add, BitVec.add_assoc]

private theorem put_same (s : CPU) (r : Reg) (a b : Addr) :
    (s.put r a).put r b = s.put r b := by simp [CPU.put]

private def writtenAt (s : CPU) : CPU :=
  let p := selectionAddress s
  let a := s.mem.read64 p
  let b := s.mem.read64 (p + 96#64)
  let mixed := (b ^^^ a) &&& s.reg 5
  let t := ((((s.advance 28).put 7 p).put 28 a).put 29 mixed).put 28 (a ^^^ mixed)
  { t with mem := s.mem.write64 p (a ^^^ mixed) }

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1200000 in
theorem selection_write (s : CPU) : execute selectionWrite s = writtenAt s := by
  simp (config := {decide := true}) [selectionWrite, selectionCode, execute, scalarOp,
    Crypto.X25519.Invert.RISCV64.scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, selectionAddress, writtenAt, advance_put, advance_sum,
    reg_put, reg_advance, put_same, Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store]
  rfl

private theorem selection_latch_effect {base : Addr} (s : CPU) (i : Fin 12)
    (pc : s.pc = base + 0xe4#64) (index : s.reg 6 = BitVec.ofNat 64 (8 * i.val)) :
    execute selectionLatch s =
      { (s.put 6 (BitVec.ofNat 64 (8 * (i.val + 1)))).put 30 96#64 with
        pc := base + (if i.val + 1 < 12 then 0xc8#64 else 0xee#64) } := by
  let next := ((s.advance 6).put 6 (BitVec.ofNat 64 (8 * (i.val + 1)))).put 30 96#64
  have indexEq : s.reg 6#5 + 8#64 = BitVec.ofNat 64 (8 * (i.val + 1)) := by
    rw [show s.reg 6#5 = _ from index, Nat.mul_add, BitVec.ofNat_add]
  have beforeJump : execute (selectionLatch.take 2) s = next := by
    change ((((s.advance 2).put 6 (s.reg 6#5 + 8#64)).advance 4).put 30 96#64) = next
    rw [indexEq, advance_put, advance_sum]
  have splitCode : selectionLatch =
      (selectionLatch.take 2) ++ [scalarOp (.branch .ltu 6 30 (-34#64)) 4] := rfl
  rw [show execute selectionLatch s = (scalarOp (.branch .ltu 6 30 (-34#64)) 4).step
      (execute (selectionLatch.take 2) s) by
    conv => lhs; rw [splitCode]; unfold execute; rw [List.foldl_append]
    rfl, beforeJump]
  have test : (next.reg 6#5).ult (next.reg 30#5) = decide (i.val + 1 < 12) := by
    have small := (by decide +kernel : ∀ j : Fin 12,
      (BitVec.ofNat 64 (8 * (j.val + 1))).ult 96#64 = decide (j.val + 1 < 12)) i
    simpa (config := {decide := true}) [next, reg_put] using small
  change (if (next.reg 6#5).ult (next.reg 30#5) then { next with pc := next.pc + (-34#64) }
    else next.advance 4) = _
  rw [test]
  by_cases more : i.val + 1 < 12 <;> simp only [more, decide_true, decide_false, Bool.false_eq_true, if_true, if_false]
  · change {((s.put 6 _).put 30 _ ) with pc := s.pc + 6#64 + (-34#64)} = _
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · change {((s.put 6 _).put 30 _ ) with pc := s.pc + 6#64 + 4#64} = _
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl

structure Selected (base : Addr) (i : Fin 12) (s t : CPU) (bit : Bool) : Prop where
  pc : t.pc = base + (if i.val + 1 < 12 then 0xc8#64 else 0xee#64)
  index : t.reg 6 = BitVec.ofNat 64 (8 * (i.val + 1))
  retained : ∀ r : Reg, r ≠ 6 → r ≠ 7 → r ≠ 28 → r ≠ 29 → r ≠ 30 → t.reg r = s.reg r
  memory : t.mem = s.mem.write64 (selectionAddress s)
    (if bit then s.mem.read64 (selectionAddress s + 96#64) else s.mem.read64 (selectionAddress s))

theorem select_effect {base : Addr} {s : CPU} (i : Fin 12)
    (pc : s.pc = base + 0xc8#64) (index : s.reg 6 = BitVec.ofNat 64 (8 * i.val))
    (bit : Bool) (mask : s.reg 5 = if bit then -1#64 else 0#64) :
    Selected base i s (execute selectionCode s) bit := by
  have afterPC : (execute selectionWrite s).pc = base + 0xe4#64 := by
    rw [selection_write]
    change s.pc + 28#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have afterIndex : (execute selectionWrite s).reg 6 = BitVec.ofNat 64 (8 * i.val) := by
    rw [selection_write]
    change (((((s.advance 28).put 7 _).put 28 _).put 29 _).put 28 _).reg 6 = _
    simpa (config := {decide := true}) only [reg_put, reg_advance, if_false] using index
  have splitCode : selectionCode = selectionWrite ++ selectionLatch := rfl
  have phases : execute selectionCode s = execute selectionLatch (execute selectionWrite s) := by
    rw [splitCode]
    exact List.foldl_append
  rw [phases, selection_latch_effect _ i afterPC afterIndex, selection_write]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change (((writtenAt s).put 6 _).put 30 96#64).reg 6 = _
    simp (config := {decide := true}) only [reg_put, if_false, if_true]
  · intro r d6 d7 d28 d29 d30
    change (((((((s.advance 28).put 7 _).put 28 _).put 29 _).put 28 _).put 6 _).put 30 96#64).reg r = _
    by_cases zero : r = 0
    · subst r
      rfl
    · simp (config := {decide := true}) only [reg_put, reg_advance, zero, if_false]
      rw [if_neg (show r ≠ 30 from d30), if_neg (show r ≠ 6 from d6), if_neg (show r ≠ 28 from d28), if_neg (show r ≠ 29 from d29),
        if_neg (show r ≠ 28 from d28), if_neg (show r ≠ 7 from d7)]
  · let p := selectionAddress s
    let a := s.mem.read64 p
    let b := s.mem.read64 (p + 96#64)
    change s.mem.write64 p (a ^^^ ((b ^^^ a) &&& s.reg 5)) = _
    rw [mask]
    have maskValue : (if bit then -1#64 else 0#64) = -(if bit then (1 : Addr) else 0) := by
      cases bit <;> rfl
    rw [maskValue]
    exact congrArg (s.mem.write64 p) (selectLimb_eq bit a b)

private theorem select_address_reg (s : CPU) :
    ((s.advance 4).put 7 (selectionAddress s)).reg 7#5 = selectionAddress s := by
  simp (config := {decide := true}) only [reg_put, if_true, if_false]

set_option maxHeartbeats 1600000 in
private theorem select_grants (s : CPU)
    (left : (Access.read (selectionAddress s) .double).permitted s.mem = true)
    (right : (Access.read (selectionAddress s + 96#64) .double).permitted s.mem = true)
    (write : (Access.write (selectionAddress s) .double).permitted s.mem = true) :
    DataGrants selectionCode s := by
  refine ⟨rfl, ?_, ?_, rfl, rfl, rfl, ?_, rfl, rfl, rfl, trivial⟩
  · change (Access.read (((s.advance 4).put 7 (selectionAddress s)).reg 7#5 + 0#64)
      .double).permitted s.mem && true = true
    simpa only [select_address_reg, BitVec.add_zero, decide_true, Bool.and_true] using left
  · change (Access.read (((((s.advance 4).put 7 (selectionAddress s)).advance 4).put 28 _).reg 7#5 + 96#64)
      .double).permitted s.mem && true = true
    simpa (config := {decide := true}) only [reg_put, reg_advance, if_false, if_true, select_address_reg, decide_true, Bool.and_true] using right
  · let beforeStore := execute (selectionCode.take 6) s
    change (Access.write (beforeStore.reg 7#5 + 0#64) .double).permitted beforeStore.mem && true = true
    have linked : beforeStore.reg 7#5 = selectionAddress s ∧ beforeStore.mem = s.mem := by
      unfold beforeStore
      simp (config := {decide := true}) only [selectionCode, List.take_succ_cons, List.take_zero,
        execute, List.foldl_cons, List.foldl_nil, scalarOp, Crypto.X25519.Invert.RISCV64.scalar,
        Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
        Crypto.ChaCha20.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
        reg_put, reg_advance, selectionAddress, if_true, if_false]
      exact ⟨trivial, rfl⟩
    simpa only [linked.1, linked.2, BitVec.add_zero, decide_true, Bool.and_true] using write

theorem select_replay {base : Addr} {inv : Invocation base} {s : CPU}
    (pc : s.pc = base + 0xc8#64) (memory : LiveMemory inv s)
    (left : (Access.read (selectionAddress s) .double).permitted s.mem = true)
    (right : (Access.read (selectionAddress s + 96#64) .double).permitted s.mem = true)
    (write : (Access.write (selectionAddress s) .double).permitted s.mem = true) :
    Replay (familyAt base) s (observations selectionCode s) (execute selectionCode s) :=
  fragment_replay selection_decodes pc memory.loaded (memory.code_grants .wrapper) (select_grants s left right write)

private def selectionEvents (pc p : Addr) : List (List Access) :=
  [[.fetch pc 4], [.fetch (pc + 4#64) 4, .read p .double],
   [.fetch (pc + 8#64) 4, .read (p + 96#64) .double],
   [.fetch (pc + 12#64) 4], [.fetch (pc + 16#64) 4], [.fetch (pc + 20#64) 4],
   [.fetch (pc + 24#64) 4, .write p .double], [.fetch (pc + 28#64) 2],
   [.fetch (pc + 30#64) 4], [.fetch (pc + 34#64) 4]]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1200000 in
theorem selection_trace (s : CPU) :
    observations selectionCode s = selectionEvents s.pc (selectionAddress s) := by
  simp (config := {decide := true}) [selectionCode, selectionEvents, observations, scalarOp,
    Crypto.X25519.Invert.RISCV64.scalar, Op.step, Op.accesses, Op.width, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.width,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.width,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.AES128CTR.RISCV64.Op.width,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.width,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.observations,
    selectionAddress, advance_put, advance_sum, reg_put, reg_advance, put_same, CPU.write]
  simp only [CPU.advance, BitVec.add_assoc]
  exact ⟨rfl, rfl⟩

theorem select_public {s t : CPU} (pc : s.pc = t.pc)
    (sp : s.reg 2 = t.reg 2) (index : s.reg 6 = t.reg 6) :
    observations selectionCode s = observations selectionCode t := by
  rw [selection_trace, selection_trace]
  exact congrArg₂ selectionEvents pc (congrArg₂ (· + ·) sp index)

end Discv5.Imported.Secp256k1PointMul.RISCV64
