import Proofs.Discv5OwnedKeyX86_64Data
import Proofs.Discv5OwnedKeyX86_64Loans

namespace Discv5.OwnedKey.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress spills spill_one_less)

set_option maxRecDepth 4096

def prepareTrace (s : Cpu) : List Access :=
  prologueTrace s 6 ++ [event s.rip 6, event s.rip 7, event s.rip 8, event s.rip 9, event s.rip 10]

structure LoopState (initial current : Cpu) (site : Site) (index remaining : Nat) : Prop where
  cursor : Cursor initial site current
  key : current.regs.rbx = X86_64.key initial
  length : current.regs.rbp = keyLength initial
  row : current.regs.r12 = rowAddress initial index
  count : current.regs.r13 = BitVec.ofNat 64 remaining
  stack : current.regs.rsp = spillAddress initial 7

theorem prepare {auth : Authority} {s : Cpu} (entry : Entry auth s) :
    ∃ t, Replay s.rip (continuation s) s (prepareTrace s) t ∧ LoopState s t 11 0 6 := by
  let t6 := afterPush s 6
  have c6 : Cursor s 6 t6 := ⟨rfl, entry.running, StackFrame.initial entry, rfl⟩
  obtain ⟨subtract, c7⟩ := c6.arithmeticAt (j := 7) entry .sub (Or.inr rfl) .rsp 8 4 rfl rfl
  obtain ⟨key, c8⟩ := c7.moveAt (j := 8) entry .rbx .rdi 3 rfl rfl
  obtain ⟨length, c9⟩ := c8.moveAt (j := 9) entry .rbp .rsi 3 rfl rfl
  obtain ⟨data, c10⟩ := c9.ripLeaAt (j := 10) entry .r12 74 rfl rfl
  obtain ⟨count, c11⟩ := c10.immAt (j := 11) entry .r13 6 6 rfl rfl
  have row : sitePC s.rip 10 + 74#64 = rowAddress s 0 := by
    change s.rip + 27#64 + 74#64 = s.rip + 101#64 + 0#64
    rw [BitVec.add_zero, BitVec.add_assoc]
    rfl
  refine ⟨_, (pushes entry 6 (by decide)).append (subtract.append (key.append (length.append
    (data.append count)))), c11, rfl, rfl, row, rfl, ?_⟩
  change spillAddress s 6 - 8#64 = spillAddress s 7
  exact spill_one_less s 6

end Discv5.OwnedKey.X86_64
