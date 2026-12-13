import ImportedProofs.Secp256k1Verify.RISCV64.MulReplay
import ImportedProofs.Secp256k1Verify.RISCV64.PointGeometry
import ImportedProofs.Secp256k1Verify.RISCV64.Constants
import Proofs.P256ModPow.RISCVProductProgress

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.P256.ModAdd.RISCV64 (readLimbs wordAt)
open Crypto.P256.ModMul.RISCV64 (savedMemory saved_words savedStack)
open Crypto.P256.ModPow.RISCV64 (read_limbs_of_agreement read_word_of_agreement)
open Crypto.P256.PointLoad.RISCV64 (fieldRead fieldRun fieldCode)
open Crypto.P256.ModMul (Modulus)

set_option maxRecDepth 18000
set_option maxHeartbeats 13500000

def localWord (s u : CPU) (offset : Nat) : Nat := (readLimbs u.mem (pointSlot s offset 32).base).value

def orderRegion (s : CPU) : Region := regionSlice (linked s) 0x1820 72

structure ScalarState (s u : CPU) : Prop where
  stack : u.reg 2 = s.reg 2 - 944#64
  output : u.reg 20 = s.reg 13
  orderPtr : u.reg 25 = s.pc + 0x1820#64
  stable : ∀ p, (linked s).Contains p → u.mem.cells p = s.mem.cells p

structure LocalResult (s u t : CPU) (site : Site) : Prop where
  pc : t.pc = s.pc + BitVec.ofNat 64 (site.offset + 4)
  state : ScalarState s t
  value : localWord s t site.destination =
    Crypto.P256.ModMul.referenceValue order (localWord s u site.operand) (localWord s u site.other)
  frame : ∀ p, ¬ (regionSlice (stack s) 960 32).Contains p → ¬ (pointSlot s site.destination 32).Contains p →
    t.mem.cells p = u.mem.cells p

attribute [local irreducible] Site.calledState Site.mulAfter

private theorem mul_keeps (s : CPU) (r : Reg)
    (test : (fieldCode .mul).all (fun i => !(i.registerTarget == some r)) = true) :
    (fieldRun .mul s).reg r = s.reg r := by
  apply Crypto.AES128CTR.RISCV64.run_keeps_register
  intro i member touches
  have known := List.all_eq_true.mp test i member
  simp [touches] at known

private theorem written_limbs (m : Crypto.RISCV64.Memory) (p : Addr) (words : Crypto.P256.ModAdd.Words) :
    readLimbs (writeWords m p (wordAt words) 4) p = words := by
  have first := writeWords_word m p (wordAt words) 4 0 (by decide) (by decide)
  have second := writeWords_word m p (wordAt words) 4 1 (by decide) (by decide)
  have third := writeWords_word m p (wordAt words) 4 2 (by decide) (by decide)
  have fourth := writeWords_word m p (wordAt words) 4 3 (by decide) (by decide)
  change (writeWords m p (wordAt words) 4).read64 (p + 0#64) = words.low at first
  rw [BitVec.add_zero] at first
  unfold readLimbs
  rw [first, second, third, fourth]
  cases words
  rfl

theorem Entry.modular_local {s u : CPU} {pre : List (List Access)} (h : Entry s)
    (curve : CurveConstants s) (site : Site) (mul : site.child = .mul)
    (past : Replay (images s.pc) s pre u)
    (pc : u.pc = s.pc + BitVec.ofNat 64 site.argumentOffset) (state : ScalarState s u)
    (leftBound : localWord s u site.operand < order) (rightBound : localWord s u site.other < order) :
    Replay (images s.pc) u (site.mulTrace u) (site.mulAfter u) ∧
      LocalResult s u (site.mulAfter u) site := by
  let called := site.calledState u
  let out := site.mulAfter u
  have run : out = fieldRun .mul called := by unfold out Site.mulAfter; rfl
  obtain ⟨_, args⟩ := h.linked_child_entry site past pc
  have g := site.mul_regions mul state.stack state.orderPtr args
  have left : fieldRead called 11 = readLimbs u.mem (pointSlot s site.operand 32).base := by
    unfold fieldRead
    rw [show called.mem = u.mem from args.memory, show called.reg 11 = (pointSlot s site.operand 32).base from congrArg Region.base g.left]
  have right : fieldRead called 12 = readLimbs u.mem (pointSlot s site.other 32).base := by
    unfold fieldRead
    rw [show called.mem = u.mem from args.memory, show called.reg 12 = (pointSlot s site.other 32).base from congrArg Region.base g.right]
  have tableFit : 0x1820 + 72 ≤ (linked s).bytes := by change _ ≤ 0x1988; decide
  have tableValid : (orderRegion s).Valid := regionSlice_valid _ _ _ h.imageRead.extent tableFit
  have tableIn := regionSlice_inside (linked s) 0x1820 72 h.imageRead.extent tableFit
  have tablePtr : called.reg 13 = (orderRegion s).base := congrArg Region.base g.table
  have unchanged (p : Addr) (hit : (orderRegion s).Contains p) :
      called.mem.cells p = s.mem.cells p := by
    rw [show called.mem = u.mem from args.memory]
    exact state.stable p (tableIn p hit)
  have modulusEq : (fieldRead called 13).value = order := by
    unfold fieldRead
    rw [tablePtr, read_limbs_of_agreement _ _ _ tableValid (by decide : 32 ≤ 72) unchanged]
    exact curve.orderValue
  have inverseEq : (called.mem.read64 (called.reg 13 + 32#64)).toNat = montgomeryWord := by
    have agrees := read_word_of_agreement s.mem called.mem (orderRegion s) tableValid unchanged 32 (by change 32 + 8 ≤ 72; decide)
    have inverseAddress : (orderRegion s).base + 32#64 = s.pc + BitVec.ofNat 64 (orderRecordOffset + 32) := by
      change s.pc + 0x1820#64 + 32#64 = s.pc + 0x1840#64
      rw [BitVec.add_assoc]
      rfl
    rw [tablePtr, agrees, inverseAddress, curve.orderInverse]
    decide
  have table : Modulus (fieldRead called 13).value (called.mem.read64 (called.reg 13 + 32#64)).toNat := by
    rw [modulusEq, inverseEq]
    exact modulus_record
  have lhs : (fieldRead called 11).value < (fieldRead called 13).value := by
    rw [left, modulusEq]
    exact leftBound
  have rhs : (fieldRead called 12).value < (fieldRead called 13).value := by
    rw [right, modulusEq]
    exact rightBound
  obtain ⟨words, replay, effect, nextPC, nextSP⟩ :=
    h.multiply_child site mul past pc state.stack state.orderPtr table lhs rhs
  have outPtr : called.reg 10 = (pointSlot s site.destination 32).base := congrArg Region.base g.result
  have memory : out.mem = writeWords (savedMemory called) (pointSlot s site.destination 32).base (wordAt words) 4 := by
    rw [← outPtr]
    exact effect.memory
  have dstFit : 992 + site.destination + 32 ≤ (stack s).bytes := by change _ ≤ 1936; cases site <;> decide
  have workFit : 960 + 32 ≤ (stack s).bytes := by change _ ≤ 1936; decide
  have workValid := regionSlice_valid _ _ _ h.stackRead.extent workFit
  have dstValid := regionSlice_valid _ _ _ h.stackRead.extent dstFit
  have untouched (p : Addr) (awayWork : ¬ (regionSlice (stack s) 960 32).Contains p)
      (awayResult : ¬ (pointSlot s site.destination 32).Contains p) : out.mem.cells p = u.mem.cells p := by
    have dstGap : 32 ≤ (p - (pointSlot s site.destination 32).base).toNat :=
      caller_outside_delta _ dstValid p awayResult
    have scratchPtr : savedStack called = (regionSlice (stack s) 960 32).base := congrArg Region.base g.frame
    have workGap : 32 ≤ (p - savedStack called).toNat := by
      rw [scratchPtr]
      exact caller_outside_delta _ workValid p awayWork
    have keeps := writeWords_outside (savedMemory called) _ (wordAt words) 4 p dstGap
    rw [← memory, saved_words] at keeps
    rw [keeps, writeWords_outside _ _ _ 4 p workGap, args.memory]
  have keepOutput : out.reg 20 = called.reg 20 := (congrArg (fun t : CPU => t.reg 20) run).trans (mul_keeps called 20 (by decide +kernel))
  have keepOrder : out.reg 25 = called.reg 25 := (congrArg (fun t : CPU => t.reg 25) run).trans (mul_keeps called 25 (by decide +kernel))
  refine ⟨replay, ⟨nextPC, ⟨nextSP.trans state.stack, keepOutput.trans (args.output.trans state.output),
    keepOrder.trans (args.orderPtr.trans state.orderPtr), ?_⟩, ?_, untouched⟩⟩
  · intro p hit
    have workIn := regionSlice_inside (stack s) 960 32 h.stackRead.extent workFit
    have dstIn := regionSlice_inside (stack s) (992 + site.destination) 32 h.stackRead.extent dstFit
    exact (untouched p (fun w => h.stackImage p ⟨workIn p w,hit⟩)
      (fun w => h.stackImage p ⟨dstIn p w,hit⟩)).trans (state.stable p hit)
  · unfold localWord
    rw [memory, written_limbs]
    have known := effect.value
    change words.value = Crypto.P256.ModMul.referenceValue
      (fieldRead called 13).value (fieldRead called 11).value (fieldRead called 12).value at known
    rw [modulusEq, left, right] at known
    exact known

end Discv5.Imported.Secp256k1Verify.RISCV64
