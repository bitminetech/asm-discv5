import Proofs.Discv5ChallengeFindX86_64Data
import Proofs.Discv5ChallengeFindX86_64Loans

namespace Discv5.ChallengeFind.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress spill_one_less spills read_write_word)

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def contextTrace (s : Cpu) : List Access :=
  [event s.rip 6, event s.rip 7, event s.rip 8, event s.rip 9]

def entryWordsTrace (s : Cpu) : List Access :=
  [writeEvent s.rip 10 (spillAddress s 9), readEvent s.rip 11 (clockAddress s) 8, event s.rip 12,
    writeEvent s.rip 13 (spillAddress s 8)]

def seedTrace (s : Cpu) : List Access :=
  [readEvent s.rip 14 (context s) 8, event s.rip 15, event s.rip 16, event s.rip 17]

def prepareTrace (s : Cpu) : List Access :=
  prologueTrace s 6 ++ contextTrace s ++ entryWordsTrace s ++ seedTrace s

structure LoopState (initial s : Cpu) (site : Site) (index count : Nat) : Prop where
  cursor : Cursor initial site s
  needle : s.regs.rbx = X86_64.needle initial
  endpoint : s.regs.rbp = X86_64.endpoint initial
  slot : s.regs.r12 = slotAddress (table initial) index
  count : s.regs.r13 = BitVec.ofNat 64 count
  stack : s.regs.rsp = spillAddress initial 9
  clock : s.mem.readSize .q (spillAddress initial 8) = X86_64.clock initial + 1#64
  fallback : s.mem.readSize .q (spillAddress initial 9) = any initial

private theorem argument_moves {a : Authority} {initial s : Cpu} (entry : Entry a initial) (ready : Cursor initial 6 s)
    (rsp : s.regs.rsp = spillAddress initial 6) (input : s.regs.rdi = initial.regs.rdi)
    (id : s.regs.rsi = needle initial) (ep : s.regs.rdx = endpoint initial) (flag : s.regs.rcx = any initial) :
    ∃ t, Replay initial.rip (continuation initial) s (contextTrace initial) t ∧ Cursor initial 10 t ∧
      t.regs.rsp = spillAddress initial 9 ∧ t.regs.r15 = initial.regs.rdi ∧
      t.regs.rbx = needle initial ∧ t.regs.rbp = endpoint initial ∧ t.regs.rcx = any initial ∧
      t.mem = s.mem := by
  obtain ⟨e6, c7⟩ := ready.arithmeticAt (j := 7) entry .sub (.inr rfl) .rsp 24 4 rfl rfl
  obtain ⟨e7, c8⟩ := c7.moveAt (j := 8) entry .r15 .rdi 3 rfl rfl
  obtain ⟨e8, c9⟩ := c8.moveAt (j := 9) entry .rbx .rsi 3 rfl rfl
  obtain ⟨e9, c10⟩ := c9.moveAt (j := 10) entry .rbp .rdx 3 rfl rfl
  refine ⟨_, e6.append (e7.append (e8.append e9)), c10, ?_, input, id, ep, flag, rfl⟩
  change s.regs.rsp - 24#64 = spillAddress initial 9
  rw [rsp, spillAddress, BitVec.sub_sub]
  rfl

private theorem entry_words {a : Authority} {initial s : Cpu} (entry : Entry a initial) (ready : Cursor initial 10 s)
    (rsp : s.regs.rsp = spillAddress initial 9) (scratch : s.regs.r15 = initial.regs.rdi)
    (flag : s.regs.rcx = any initial) :
    ∃ t, Replay initial.rip (continuation initial) s (entryWordsTrace initial) t ∧ Cursor initial 14 t ∧
      t.regs.rsp = s.regs.rsp ∧ t.regs.r15 = s.regs.r15 ∧
      t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
      t.mem = (s.mem.writeSize .q (spillAddress initial 9) (any initial)).writeSize .q
        (spillAddress initial 8) (clock initial + 1#64) := by
  have storeFlag : StackFrame initial (s.mem.writeSize .q (s.regs.get .rsp + 0#64) (s.regs.get .rcx)) := by
    change StackFrame initial (s.mem.writeSize .q (s.regs.rsp + 0#64) s.regs.rcx)
    rw [rsp, BitVec.add_zero, flag]
    exact ready.frame.store entry (by decide) (by decide) _
  obtain ⟨e10, c11⟩ := ready.storeAt (j := 11) entry .rsp .rcx 0 4 rfl rfl storeFlag
  let t11 := writeWord s (s.regs.rsp + 0#64) s.regs.rcx (sitePC initial.rip 11)
  obtain ⟨e11, c12⟩ := c11.loadAt (j := 12) entry .rax .r15 24 4 rfl rfl
  let t12 := movePC t11 .rax (t11.mem.readSize .q (s.regs.r15 + 24#64)) (sitePC initial.rip 12)
  obtain ⟨e12, c13⟩ := c12.incAt (j := 13) entry .rax rfl rfl
  let t13 := increment t12 .rax (sitePC initial.rip 13)
  have clockAddr : s.regs.r15 + 24#64 = clockAddress initial := by rw [scratch]; rfl
  have clockReg : t13.regs.rax = clock initial + 1#64 := by
    change t11.mem.readSize .q (s.regs.r15 + 24#64) + 1#64 = _
    rw [clockAddr]
    exact congrArg (· + 1#64) (c11.frame.outside.clock entry)
  have rsp8 : s.regs.rsp + 8#64 = spillAddress initial 8 := by
    rw [rsp, ← spill_one_less initial 8]
    exact BitVec.sub_add_cancel _ _
  have storedClock : StackFrame initial (t13.mem.writeSize .q (t13.regs.get .rsp + 8#64) (t13.regs.get .rax)) := by
    change StackFrame initial (t13.mem.writeSize .q (s.regs.rsp + 8#64) t13.regs.rax)
    rw [rsp8]
    exact c13.frame.store entry (by decide) (by decide) _
  obtain ⟨e13, c14⟩ := c13.storeAt (j := 14) entry .rsp .rax 8 5 rfl rfl storedClock
  refine ⟨_, ?_, c14, rfl, rfl, rfl, rfl, ?_⟩
  · have path := e10.append (e11.append (e12.append e13))
    change Replay initial.rip (continuation initial) s
      [writeEvent initial.rip 10 (s.regs.rsp + 0#64), readEvent initial.rip 11 (s.regs.r15 + 24#64) 8,
        event initial.rip 12, writeEvent initial.rip 13 (s.regs.rsp + 8#64)] _ at path
    rw [BitVec.add_zero, rsp8, clockAddr, rsp] at path
    exact path
  · change t11.mem.writeSize .q (s.regs.rsp + 8#64) t13.regs.rax = _
    rw [rsp8, clockReg]
    change (s.mem.writeSize .q (s.regs.rsp + 0#64) s.regs.rcx).writeSize .q _ _ = _
    rw [rsp, BitVec.add_zero, flag]

private theorem seed_registers {a : Authority} {initial s : Cpu} (entry : Entry a initial) (ready : Cursor initial 14 s)
    (scratch : s.regs.r15 = initial.regs.rdi) :
    ∃ t, Replay initial.rip (continuation initial) s (seedTrace initial) t ∧ Cursor initial 18 t ∧
      t.regs.rsp = s.regs.rsp ∧ t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
      t.regs.r12 = slotAddress (table initial) 0 ∧ t.regs.r13 = BitVec.ofNat 64 slotCount ∧
      t.regs.r14 = 0#64 ∧ t.mem = s.mem := by
  obtain ⟨e14, c15⟩ := ready.loadAt (j := 15) entry .r12 .r15 8 4 rfl rfl
  obtain ⟨e15, c16⟩ := c15.arithmeticAt (j := 16) entry .add (.inl rfl) .r12 0x37db0 7 rfl rfl
  obtain ⟨e16, c17⟩ := c16.zeroAt (j := 17) entry .r14 3 rfl rfl
  obtain ⟨e17, c18⟩ := c17.immAt (j := 18) entry .r13 32 6 rfl rfl
  let loaded := movePC s .r12 (s.mem.readSize .q (s.regs.r15 + 8#64)) (sitePC initial.rip 15)
  let tabled := arithmetic loaded .add .r12 0x37db0 (sitePC initial.rip 16)
  let cleared := zeroRegister tabled .r14 (sitePC initial.rip 17)
  let t := movePC cleared .r13 (Value.trunc .d 32) (sitePC initial.rip 18)
  refine ⟨t, ?_, c18, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have path := e14.append (e15.append (e16.append e17))
    change Replay initial.rip (continuation initial) s
      [readEvent initial.rip 14 (s.regs.r15 + 8#64) 8, event initial.rip 15, event initial.rip 16, event initial.rip 17] _ at path
    rw [scratch] at path
    exact path
  · simp [t, cleared, tabled, loaded, movePC, zeroRegister, arithmetic, Regs.set]
  · simp [t, cleared, tabled, loaded, movePC, zeroRegister, arithmetic, Regs.set]
  · simp [t, cleared, tabled, loaded, movePC, zeroRegister, arithmetic, Regs.set]
  · change s.mem.readSize .q (s.regs.r15 + 8#64) + 0x37db0#64 = _
    rw [scratch]
    change s.mem.readSize .q (context initial) + 0x37db0#64 = _
    rw [ready.frame.outside.context entry]
    change table initial = table initial + 0#64
    rw [BitVec.add_zero]
  · rfl
  · rfl
  · simp [t, cleared, tabled, loaded, movePC, zeroRegister, arithmetic]

theorem prepare {a : Authority} {s : Cpu} (entry : Entry a s) :
    ∃ t, Replay s.rip (continuation s) s (prepareTrace s) t ∧ LoopState s t 18 0 slotCount ∧
      t.regs.r14 = 0#64 ∧ ∀ i < slotCount, t.mem.readSize .q (sentAddress s i) = (slotData s i).sent := by
  have c6 : Cursor s 6 (afterPush s 6) := ⟨rfl, entry.running, StackFrame.initial entry, rfl⟩
  obtain ⟨u, moved, c10, rsp, context, id, endpoint, flag, before⟩ :=
    argument_moves entry c6 rfl rfl rfl rfl rfl
  obtain ⟨v, stored, c14, sp, ctx, id', ep', memory⟩ := entry_words entry c10 rsp context flag
  obtain ⟨t, ready, c18, sp', id'', ep'', slot, count, empty, finalMem⟩ :=
    seed_registers entry c14 (ctx.trans context)
  have stores : t.mem = ((afterPush s 6).mem.writeSize .q (spillAddress s 9) (any s)).writeSize .q
        (spillAddress s 8) (clock s + 1#64) := by rw [finalMem, memory, before]
  refine ⟨t, ?_, ⟨c18, id''.trans (id'.trans id), ep''.trans (ep'.trans endpoint), slot, count,
    sp'.trans (sp.trans rsp), ?_, ?_⟩, empty, ?_⟩
  · simpa only [prepareTrace, List.append_assoc] using (pushes entry 6 (by decide)).append
      (moved.append (stored.append ready))
  · rw [stores, read_write_word]
  · rw [stores, read_other_slot entry _ _ (by decide) (by decide) (by decide) (by decide) (by decide),
      read_write_word]
  · intro i listed
    rw [stores, stack_write_sent entry _ _ listed (by decide) (by decide),
      stack_write_sent entry _ _ listed (by decide) (by decide)]
    exact pushes_preserve_sent entry 6 (by decide) listed

end Discv5.ChallengeFind.X86_64
