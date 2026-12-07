import Proofs.Discv5RequestFindX86_64Data
import Proofs.Discv5RequestFindX86_64Loans

namespace Discv5.RequestFind.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress spill_one_less spills)

set_option maxRecDepth 4096

def prepareTrace (s : Cpu) : List Access :=
  prologueTrace s 6 ++ [event s.rip 6, event s.rip 7, event s.rip 8,
    readEvent s.rip 9 (context s) 8, event s.rip 10, event s.rip 11]

structure LoopState (initial s : Cpu) (site : Site) (index count : Nat) : Prop where
  cursor : Cursor initial site s
  needle : s.regs.rbx = X86_64.needle initial
  slot : s.regs.r12 = slotAddress (table initial) index
  count : s.regs.r13 = BitVec.ofNat 64 count
  stack : s.regs.rsp = spillAddress initial 7

theorem prepare {a : Authority} {s : Cpu} (entry : Entry a s) :
    ∃ t, Replay s.rip (continuation s) s (prepareTrace s) t ∧ LoopState s t 12 0 slotCount := by
  have c6 : Cursor s 6 (afterPush s 6) :=
    ⟨rfl, entry.running, StackFrame.initial entry, rfl⟩
  obtain ⟨e6, c7⟩ := c6.arithmeticAt (j := 7) entry .sub (Or.inr rfl) .rsp 8 4 rfl rfl
  obtain ⟨e7, c8⟩ := c7.moveAt (j := 8) entry .r15 .rdi 3 rfl rfl
  obtain ⟨e8, c9⟩ := c8.moveAt (j := 9) entry .rbx .rsi 3 rfl rfl
  obtain ⟨e9, c10⟩ := c9.loadAt (j := 10) entry .r12 .r15 8 4 rfl rfl
  obtain ⟨e10, c11⟩ := c10.arithmeticAt (j := 11) entry .add (Or.inl rfl) .r12 0x38eb0 7 rfl rfl
  obtain ⟨e11, c12⟩ := c11.immAt (j := 12) entry .r13 32 6 rfl rfl
  refine ⟨_, (pushes entry 6 (by decide)).append
    (e6.append (e7.append (e8.append (e9.append (e10.append e11))))), c12, rfl, ?_, rfl, ?_⟩
  · change (spills s 6).readSize .q (context s) + 0x38eb0#64 = slotAddress (table s) 0
    rw [(StackFrame.initial entry).outside.context entry]
    change table s = table s + 0#64
    exact (BitVec.add_zero _).symm
  · change spillAddress s 6 - 8#64 = spillAddress s 7
    exact spill_one_less s 6

end Discv5.RequestFind.X86_64
