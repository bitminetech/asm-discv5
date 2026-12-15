import Proofs.Discv5ShellReceiveMacOSX86SaveFrame
import Proofs.Discv5ShellReceiveMacOSX86BlockRun

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Discv5.Bucket.X86_64 (spill_one_less spills push_effect read_word_unchanged read_write_word)
open Discv5.ShellReceive.X86_64.Linux (afterPush pushInstruction)
open Discv5.ShellReceive.MacOS.Imports (intelImages)

theorem first_push_prefix (s : Cpu) (live : s.ms = none) (n : Nat) (fit : n ≤ 6) :
    prefixState s firstBlock n = afterPush s n := by
  induction n with
  | zero =>
    change s = afterPush s 0
    simp only [afterPush, spillAddress, Nat.mul_zero, BitVec.sub_zero, spills]
    change s = {s with regs := s.regs, rip := s.rip + 0#64}
    rw [BitVec.add_zero]
  | succ n ih =>
    have ix : n < firstBlock.length := by change n < 10; omega
    have known : ∀ i : Fin 6, firstBlock[i.val]'(Nat.lt_trans i.isLt (by decide : 6 < firstBlock.length)) =
        pushInstruction i.val ∧
        Discv5.ShellReceive.X86_64.Linux.offsets[i.val]! + (pushInstruction i.val).len =
        Discv5.ShellReceive.X86_64.Linux.offsets[i.val+1]! := by decide +kernel
    have read : (afterPush s n).regs.get (spillRegister n) = s.regs.get (spillRegister n) := by
      have opts : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
      rcases opts with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have ins : firstBlock[n] = pushInstruction n := (known ⟨n, fit⟩).1
    have pc : (afterPush s n).rip + BitVec.ofNat 64 (pushInstruction n).len =
        (afterPush s (n+1)).rip := by
      simp only [afterPush]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, (known ⟨n, fit⟩).2]
    rw [prefix_step s firstBlock n ix, ih (by omega), ins]
    change step ⟨.push .q (.reg (spillRegister n)), (pushInstruction n).len⟩ _ = _
    rw [push_effect _ _ _ (show (afterPush s n).ms = none from live), read, pc]
    change { (afterPush s n) with
      regs := {(afterPush s n).regs with rsp := spillAddress s n - 8#64},
      mem := (spills s n).writeSize .q (spillAddress s n - 8#64) (s.regs.get (spillRegister n)),
      rip := (afterPush s (n+1)).rip } = _
    rw [spill_one_less]
    rfl

def setupFrame : List Instr :=
  [⟨.bin .sub .q (.reg .rsp) (.imm 216), 7⟩,
   ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩,
   ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩,
   ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩]

theorem frame_setup (u : Cpu) (live : u.ms = none) (n : Nat) (fit : n < 4) :
    let t := prefixState u setupFrame n
    t.ms = none ∧ t.mem = u.mem ∧ t.rip = u.rip + BitVec.ofNat 64 ([0,7,10,13] : List Nat)[n]! := by
  have opts : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases opts with rfl | rfl | rfl | rfl <;>
    simp [prefixState, setupFrame, step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand,
      Cpu.getReg, Cpu.setReg, Cpu.setRip, Regs.set, Regs.get, Value.writeView,
      wellFormed2, Operand.isMem, Cpu.setFlags, BitVec.add_assoc, BitVec.reduceAdd]

theorem prologue_block {s : Cpu} {exports : String → Val}
    (image : InitialImage s exports) (live : s.ms = none) :
    Block s.rip s firstBlock 0 := by
  have props (i : Fin firstBlock.length) :
      let u := prefixState s firstBlock i.val
      u.ms = none ∧ loaded u.mem s.rip linkedBody ∧ u.rip =
        pcAt s.rip ⟨0+i.val, by have : i.val < 10 := i.isLt; omega⟩ := by
    dsimp only
    by_cases h : i.val < 6
    · rw [first_push_prefix s live _ (by omega)]
      have off : ∀ j : Fin 6, offset ⟨0+j.val, by rw [Nat.zero_add]; exact Nat.lt_trans j.isLt (by decide : 6 < 197)⟩ =
          Discv5.ShellReceive.X86_64.Linux.offsets[j.val]! := by decide +kernel
      refine ⟨live, image.after _ (by omega), ?_⟩
      rw [pcAt, show offset ⟨0+i.val, by omega⟩ = _ from off ⟨i.val, h⟩]; rfl
    · have bound : i.val < 10 := i.isLt
      let n := i.val - 6
      have size : n < 4 := by unfold n; omega
      have split : prefixState s firstBlock i.val = prefixState (afterPush s 6) setupFrame n := by
        rw [← first_push_prefix s live 6 (by decide)]
        unfold prefixState
        rw [← List.foldl_append]
        have take : firstBlock.take i.val = firstBlock.take 6 ++ setupFrame.take n := by
          have same : i.val = 6 + n := by unfold n; omega
          rw [same, List.take_add]; rfl
        rw [take]
      obtain ⟨active, mem, pc⟩ := frame_setup (afterPush s 6) live n size
      rw [split, mem, pc]
      refine ⟨active, image.after 6 (by decide), ?_⟩
      have possibilities : i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 := by omega
      obtain ⟨j, hj⟩ := i
      have addr : (afterPush s 6).rip = s.rip + 10#64 := rfl
      rw [addr, BitVec.add_assoc]
      rcases possibilities with rfl | rfl | rfl | rfl <;> rfl
  exact ⟨by decide, by decide +kernel, fun i => (props i).1,
    fun i => (props i).2.1, fun i => (props i).2.2⟩

end Discv5.ShellReceive.MacOS.X86_64
