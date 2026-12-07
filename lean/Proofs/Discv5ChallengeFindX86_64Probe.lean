import Proofs.Discv5ChallengeFindX86_64Prepare
import Proofs.Discv5ChallengeFindX86_64Call

namespace Discv5.ChallengeFind.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)

set_option maxRecDepth 5000
set_option maxHeartbeats 900000

def fieldResult (s : Cpu) (i : Nat) (ep : Bool) : Address :=
  Discv5.Reference.byteEqual (slotBytes s i ep) (inputBytes s ep) 32

def fieldMatches (s : Cpu) (i : Nat) (ep : Bool) : Bool := fieldResult s i ep == 1#64

def idTrace (s : Cpu) (p : Address) : List Access :=
  [event s.rip 26, event s.rip 27, event s.rip 28, ⟨sitePC s.rip 29, 5, none, some (spillAddress s 10, 8)⟩] ++
    compareEvents s.rip (p + 0#64) (needle s) (spillAddress s 10) ++ [event s.rip 30, event s.rip 31]

def endpointTrace (s : Cpu) (p : Address) : List Access :=
  [event s.rip 32, event s.rip 33, event s.rip 34, ⟨sitePC s.rip 35, 5, none, some (spillAddress s 10, 8)⟩] ++
    compareEvents s.rip (p + 32#64) (endpoint s) (spillAddress s 10) ++ [event s.rip 36, event s.rip 37]

private theorem zeroTest (s : Cpu) (i : Nat) (ep : Bool) :
    (fieldResult s i ep == 0#64) = !(fieldMatches s i ep) := by
  unfold fieldMatches fieldResult Discv5.Reference.byteEqual
  split <;> rfl

theorem compare_identifier {a : Authority} {initial s : Cpu} (callee : CheckedCompare) (entry : Entry a initial)
    {i n : Nat} (listed : i < slotCount)
    (ready : LoopState initial s 26 i n) :
    ∃ t, Replay initial.rip (continuation initial) s (idTrace initial (slotAddress (table initial) i)) t ∧
      LoopState initial t (if fieldMatches initial i false then 32 else 40) i n ∧
      t.regs.r14 = s.regs.r14 ∧
      ∀ k < slotCount, t.mem.readSize .q (sentAddress initial k) = s.mem.readSize .q (sentAddress initial k) := by
  obtain ⟨h26, c27⟩ := ready.cursor.moveAt (j := 27) entry .rdi .r12 3 rfl rfl
  obtain ⟨h27, c28⟩ := c27.moveAt (j := 28) entry .rsi .rbx 3 rfl rfl
  obtain ⟨h28, c29⟩ := c28.immAt (j := 29) entry .rdx 32 5 rfl rfl
  obtain ⟨u, called, c30, sp, value, rb, bp, sl, ct, r14, memory⟩ := invoke_compare callee entry false c29 i listed
    ready.stack (by change s.regs.r12 = slotAddress (table initial) i + 0#64; rw [BitVec.add_zero]; exact ready.slot)
    ready.needle rfl
  obtain ⟨h30, c31, zf⟩ := c30.testAt (j := 31) entry rfl rfl
  let tested := testRax u (sitePC initial.rip 31)
  have test : Cc.e.eval tested.flags = !(fieldMatches initial i false) := by
    change tested.flags.zf = _
    rw [zf, value]
    exact zeroTest initial i false
  have keepStack (j : Nat) (lo : 0 < j) (hi : j < 10) :
      u.mem.readSize .q (spillAddress initial j) = s.mem.readSize .q (spillAddress initial j) := by
    rw [memory]
    exact read_other_slot entry _ _ lo (by decide) (by omega) (by decide) (by omega)
  have keepSent (k : Nat) (valid : k < slotCount) :
      u.mem.readSize .q (sentAddress initial k) = s.mem.readSize .q (sentAddress initial k) := by
    rw [memory]
    exact stack_write_sent entry _ _ valid (by decide) (by decide)
  have first :=  h26.append (h27.append (h28.append (called.append h30)))
  cases equal : fieldMatches initial i false
  · obtain ⟨last, cursor⟩ := c31.branchAt (j := 40) entry .e 28 true rfl
      (test.trans (congrArg Bool.not equal)) rfl
    refine ⟨tested.setRip (sitePC initial.rip 40), ?_, ?_⟩
    · simpa [idTrace, compareSite, fieldOffset, peer, List.append_assoc] using first.append last
    · exact ⟨⟨cursor, rb.trans ready.needle, bp.trans ready.endpoint, sl.trans ready.slot, ct.trans ready.count, sp,
        (keepStack 8 (by decide) (by decide)).trans ready.clock,
        (keepStack 9 (by decide) (by decide)).trans ready.fallback⟩, r14, keepSent⟩
  · obtain ⟨last, cursor⟩ := c31.branchAt (j := 32) entry .e 28 false rfl
      (test.trans (congrArg Bool.not equal)) rfl
    refine ⟨tested.setRip (sitePC initial.rip 32), ?_, ?_⟩
    · simpa [idTrace, compareSite, fieldOffset, peer, List.append_assoc] using first.append last
    · exact ⟨⟨cursor, rb.trans ready.needle, bp.trans ready.endpoint, sl.trans ready.slot, ct.trans ready.count, sp,
        (keepStack 8 (by decide) (by decide)).trans ready.clock,
        (keepStack 9 (by decide) (by decide)).trans ready.fallback⟩, r14, keepSent⟩

theorem compare_endpoint {a : Authority} {initial s : Cpu} (callee : CheckedCompare) (entry : Entry a initial)
    {i n : Nat} (listed : i < slotCount) (ready : LoopState initial s 32 i n) :
    ∃ t, Replay initial.rip (continuation initial) s
      (endpointTrace initial (slotAddress (table initial) i) ++
        if fieldMatches initial i true then [event initial.rip 38, event initial.rip 39] else []) t ∧
      (if fieldMatches initial i true then Cursor initial 61 t ∧
          t.regs.rsp = spillAddress initial 9 ∧ t.regs.rax = slotAddress (table initial) i
        else LoopState initial t 40 i n) ∧ t.regs.r14 = s.regs.r14 ∧
      ∀ k < slotCount, t.mem.readSize .q (sentAddress initial k) = s.mem.readSize .q (sentAddress initial k) := by
  obtain ⟨h32, c33⟩ := ready.cursor.leaAt (j := 33) entry .rdi .r12 32 5 rfl rfl
  obtain ⟨h33, c34⟩ := c33.moveAt (j := 34) entry .rsi .rbp 3 rfl rfl
  obtain ⟨h34, c35⟩ := c34.immAt (j := 35) entry .rdx 32 5 rfl rfl
  obtain ⟨u, called, c36, sp, value, rb, bp, sl, ct, r14, memory⟩ := invoke_compare callee entry true c35 i listed
    ready.stack (congrArg (· + 32#64) ready.slot) ready.endpoint rfl
  obtain ⟨h36, c37, zf⟩ := c36.testAt (j := 37) entry rfl rfl
  let tested := testRax u (sitePC initial.rip 37)
  have test : Cc.e.eval tested.flags = !(fieldMatches initial i true) := by
    change tested.flags.zf = _
    rw [zf, value]
    exact zeroTest initial i true
  have keepStack (j : Nat) (lo : 0 < j) (hi : j < 10) :
      u.mem.readSize .q (spillAddress initial j) = s.mem.readSize .q (spillAddress initial j) := by
    rw [memory]
    exact read_other_slot entry _ _ lo (by decide) (by omega) (by decide) (by omega)
  have keepSent (k : Nat) (valid : k < slotCount) :
      u.mem.readSize .q (sentAddress initial k) = s.mem.readSize .q (sentAddress initial k) := by
    rw [memory]
    exact stack_write_sent entry _ _ valid (by decide) (by decide)
  have first :=  h32.append (h33.append (h34.append (called.append h36)))
  cases equal : fieldMatches initial i true
  · obtain ⟨last, cursor⟩ := c37.branchAt (j := 40) entry .e 5 true rfl
      (test.trans (congrArg Bool.not equal)) rfl
    refine ⟨tested.setRip (sitePC initial.rip 40), ?_, ?_⟩
    · simpa [endpointTrace, compareSite, fieldOffset, peer, List.append_assoc] using first.append last
    · exact ⟨⟨cursor, rb.trans ready.needle, bp.trans ready.endpoint, sl.trans ready.slot, ct.trans ready.count, sp,
        (keepStack 8 (by decide) (by decide)).trans ready.clock,
        (keepStack 9 (by decide) (by decide)).trans ready.fallback⟩, r14, keepSent⟩
  · obtain ⟨h37, c38⟩ := c37.branchAt (j := 38) entry .e 5 false rfl
      (test.trans (congrArg Bool.not equal)) rfl
    obtain ⟨h38, c39⟩ := c38.moveAt (j := 39) entry .rax .r12 3 rfl rfl
    obtain ⟨h39, c61⟩ := c39.jumpAt (j := 61) entry 69 rfl rfl
    let moved := movePC (tested.setRip (sitePC initial.rip 38)) .rax u.regs.r12 (sitePC initial.rip 39)
    refine ⟨moved.setRip (sitePC initial.rip 61), ?_, ?_⟩
    · simpa [endpointTrace, compareSite, fieldOffset, peer, List.append_assoc] using
        first.append (h37.append (h38.append h39))
    · exact ⟨⟨c61, sp, sl.trans ready.slot⟩, r14, keepSent⟩

end Discv5.ChallengeFind.X86_64
