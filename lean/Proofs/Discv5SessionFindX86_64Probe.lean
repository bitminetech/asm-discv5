import Proofs.Discv5SessionFindX86_64Prepare
import Proofs.Discv5SessionFindX86_64Call

namespace Discv5.SessionFind.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)

set_option maxRecDepth 5000
set_option maxHeartbeats 900000

def fieldResult (s : Cpu) (i : Nat) (ep : Bool) : Address :=
  Discv5.Reference.byteEqual (slotBytes s i ep) (inputBytes s ep) 32

def fieldMatches (s : Cpu) (i : Nat) (ep : Bool) : Bool := fieldResult s i ep == 1#64

theorem qualifies_eq (s : Cpu) (i : Nat) :
    qualifies (request s) (endpointBytes s) (slotData s i) =
      (occupied s.mem (slotAddress (table s) i) && fieldMatches s i false && fieldMatches s i true) := rfl

def idTrace (s : Cpu) (p : Address) : List Access :=
  [event s.rip 15, event s.rip 16, event s.rip 17, ⟨sitePC s.rip 18, 5, none, some (spillAddress s 8, 8)⟩] ++
    compareEvents s.rip (p + 0#64) (needle s) (spillAddress s 8) ++ [event s.rip 19, event s.rip 20]

def endpointTrace (s : Cpu) (p : Address) : List Access :=
  [event s.rip 21, event s.rip 22, event s.rip 23, ⟨sitePC s.rip 24, 5, none, some (spillAddress s 8, 8)⟩] ++
    compareEvents s.rip (p + 32#64) (endpoint s) (spillAddress s 8) ++ [event s.rip 25, event s.rip 26]

def probeTrace (s : Cpu) (i : Nat) : List Access :=
  let p := slotAddress (table s) i
  [readEvent s.rip 13 (p + 64#64) 8, event s.rip 14] ++
    if occupied s.mem p then idTrace s p ++
      (if fieldMatches s i false then endpointTrace s p else [])
    else []

private theorem zeroTest (s : Cpu) (i : Nat) (ep : Bool) :
    (fieldResult s i ep == 0#64) = !(fieldMatches s i ep) := by
  unfold fieldMatches fieldResult Discv5.Reference.byteEqual
  split <;> rfl

theorem compare_identifier {a : Authority} {initial s : Cpu} (callee : CheckedCompare) (entry : Entry a initial)
    {i n : Nat} (listed : i < slotCount)
    (ready : LoopState initial s 15 i n) :
    ∃ t, Replay initial.rip (continuation initial) s (idTrace initial (slotAddress (table initial) i)) t ∧
      LoopState initial t (if fieldMatches initial i false then 21 else 29) i n := by
  obtain ⟨h15, c16⟩ := ready.cursor.moveAt (j := 16) entry .rdi .r12 3 rfl rfl
  obtain ⟨h16, c17⟩ := c16.moveAt (j := 17) entry .rsi .rbx 3 rfl rfl
  obtain ⟨h17, c18⟩ := c17.immAt (j := 18) entry .rdx 32 5 rfl rfl
  obtain ⟨u, called, c19, sp, value, rb, bp, sl, ct⟩ := invoke_compare callee entry false c18 i listed
    ready.stack (by change s.regs.r12 = slotAddress (table initial) i + 0#64; rw [BitVec.add_zero]; exact ready.slot)
    ready.needle rfl
  obtain ⟨h19, c20, zf⟩ := c19.testAt (j := 20) entry rfl rfl
  let tested := testRax u (sitePC initial.rip 20)
  have test : Cc.e.eval tested.flags = !(fieldMatches initial i false) := by
    change tested.flags.zf = _
    rw [zf, value]
    exact zeroTest initial i false
  have first := h15.append (h16.append (h17.append (called.append h19)))
  cases equal : fieldMatches initial i false
  · obtain ⟨last, cursor⟩ := c20.branchAt (j := 29) entry .e 28 true rfl
      (test.trans (congrArg Bool.not equal)) rfl
    refine ⟨tested.setRip (sitePC initial.rip 29), ?_, ?_⟩
    · simpa [idTrace, compareSite, fieldOffset, peer, List.append_assoc] using first.append last
    · exact ⟨cursor, rb.trans ready.needle, bp.trans ready.endpoint, sl.trans ready.slot, ct.trans ready.count, sp⟩
  · obtain ⟨last, cursor⟩ := c20.branchAt (j := 21) entry .e 28 false rfl
      (test.trans (congrArg Bool.not equal)) rfl
    refine ⟨tested.setRip (sitePC initial.rip 21), ?_, ?_⟩
    · simpa [idTrace, compareSite, fieldOffset, peer, List.append_assoc] using first.append last
    · exact ⟨cursor, rb.trans ready.needle, bp.trans ready.endpoint, sl.trans ready.slot, ct.trans ready.count, sp⟩

theorem compare_endpoint {a : Authority} {initial s : Cpu} (callee : CheckedCompare) (entry : Entry a initial)
    {i n : Nat} (listed : i < slotCount) (ready : LoopState initial s 21 i n) :
    ∃ t, Replay initial.rip (continuation initial) s
      (endpointTrace initial (slotAddress (table initial) i) ++
        if fieldMatches initial i true then [event initial.rip 27, event initial.rip 28] else []) t ∧
      (if fieldMatches initial i true then Cursor initial 33 t ∧
          t.regs.rsp = spillAddress initial 7 ∧ t.regs.rax = slotAddress (table initial) i
        else LoopState initial t 29 i n) := by
  obtain ⟨h21, c22⟩ := ready.cursor.leaAt (j := 22) entry .rdi .r12 32 5 rfl rfl
  obtain ⟨h22, c23⟩ := c22.moveAt (j := 23) entry .rsi .rbp 3 rfl rfl
  obtain ⟨h23, c24⟩ := c23.immAt (j := 24) entry .rdx 32 5 rfl rfl
  obtain ⟨u, called, c25, sp, value, rb, bp, sl, ct⟩ := invoke_compare callee entry true c24 i listed
    ready.stack (congrArg (· + 32#64) ready.slot) ready.endpoint rfl
  obtain ⟨h25, c26, zf⟩ := c25.testAt (j := 26) entry rfl rfl
  let tested := testRax u (sitePC initial.rip 26)
  have test : Cc.e.eval tested.flags = !(fieldMatches initial i true) := by
    change tested.flags.zf = _
    rw [zf, value]
    exact zeroTest initial i true
  have first := h21.append (h22.append (h23.append (called.append h25)))
  cases equal : fieldMatches initial i true
  · obtain ⟨last, cursor⟩ := c26.branchAt (j := 29) entry .e 5 true rfl
      (test.trans (congrArg Bool.not equal)) rfl
    refine ⟨tested.setRip (sitePC initial.rip 29), ?_, ?_⟩
    · simpa [endpointTrace, compareSite, fieldOffset, peer, List.append_assoc] using first.append last
    · exact ⟨cursor, rb.trans ready.needle, bp.trans ready.endpoint, sl.trans ready.slot, ct.trans ready.count, sp⟩
  · obtain ⟨h26, c27⟩ := c26.branchAt (j := 27) entry .e 5 false rfl
      (test.trans (congrArg Bool.not equal)) rfl
    obtain ⟨h27, c28⟩ := c27.moveAt (j := 28) entry .rax .r12 3 rfl rfl
    obtain ⟨h28, c33⟩ := c28.jumpAt (j := 33) entry 11 rfl rfl
    let moved := movePC (tested.setRip (sitePC initial.rip 27)) .rax u.regs.r12 (sitePC initial.rip 28)
    refine ⟨moved.setRip (sitePC initial.rip 33), ?_, ?_⟩
    · simpa [endpointTrace, compareSite, fieldOffset, peer, List.append_assoc] using
        first.append (h26.append (h27.append h28))
    · exact ⟨c33, sp, sl.trans ready.slot⟩

theorem probe {a : Authority} {initial s : Cpu} (callee : CheckedCompare) (entry : Entry a initial)
    {i n : Nat} (listed : i < slotCount) (ready : LoopState initial s 13 i n) :
    ∃ t, Replay initial.rip (continuation initial) s
      (probeTrace initial i ++
        if qualifies (request initial) (endpointBytes initial) (slotData initial i) then
          [event initial.rip 27, event initial.rip 28] else []) t ∧
      (if qualifies (request initial) (endpointBytes initial) (slotData initial i) then
        Cursor initial 33 t ∧ t.regs.rsp = spillAddress initial 7 ∧ t.regs.rax = slotAddress (table initial) i
       else LoopState initial t 29 i n) := by
  let p := slotAddress (table initial) i
  let marker := (slotData initial i).marker
  obtain ⟨native, c14, zf⟩ := ready.cursor.cmpAt (j := 14) entry .r12 64 6 rfl rfl
  let tested := cmpWord s (s.regs.r12 + 64#64) (sitePC initial.rip 14)
  have addr : s.regs.r12 + 64#64 = p + 64#64 := by rw [ready.slot]
  have head : Replay initial.rip (continuation initial) s [readEvent initial.rip 13 (p + 64#64) 8] tested := by
    change Replay initial.rip (continuation initial) s [readEvent initial.rip 13 (s.regs.r12 + 64#64) 8] tested at native
    exact congrArg (fun q => [readEvent initial.rip 13 q 8]) addr ▸ native
  have compared : tested.flags.zf = (marker == 0#64) := by
    change tested.flags.zf = (s.mem.readSize .q (s.regs.r12 + 64#64) == 0#64) at zf
    rw [zf, addr, ready.cursor.frame.outside.marker entry listed]
  by_cases empty : marker = 0#64
  · have inactive : occupied initial.mem p = false := by
      change (marker != 0#64) = false
      simp [empty]
    have test : Cc.e.eval tested.flags = true := by change tested.flags.zf = true; rw [compared, empty]; rfl
    obtain ⟨h14, c29⟩ := c14.branchAt (j := 29) entry .e 49 true rfl test rfl
    refine ⟨tested.setRip (sitePC initial.rip 29), ?_, ?_⟩
    · simpa [probeTrace, qualifies_eq, p, inactive] using head.append h14
    · have no : qualifies (request initial) (endpointBytes initial) (slotData initial i) = false := by
        rw [qualifies_eq, inactive]; rfl
      rw [no]
      exact ⟨c29, ready.needle, ready.endpoint, ready.slot, ready.count, ready.stack⟩
  · have active : occupied initial.mem p = true := by
      change (marker != 0#64) = true
      simp [empty]
    have test : Cc.e.eval tested.flags = false := by
      change tested.flags.zf = false
      rw [compared]
      exact beq_eq_false_iff_ne.mpr empty
    obtain ⟨h14, c15⟩ := c14.branchAt (j := 15) entry .e 49 false rfl test rfl
    have start : LoopState initial (tested.setRip (sitePC initial.rip 15)) 15 i n :=
      ⟨c15, ready.needle, ready.endpoint, ready.slot, ready.count, ready.stack⟩
    obtain ⟨u, checked, position⟩ := compare_identifier callee entry listed start
    cases matched : fieldMatches initial i false
    · have no : qualifies (request initial) (endpointBytes initial) (slotData initial i) = false := by
        rw [qualifies_eq, matched]
        simp
      refine ⟨u, ?_, ?_⟩
      · simpa [probeTrace, p, active, matched, no, List.append_assoc] using (head.append h14).append checked
      · simpa [no, matched] using position
    · have yes : qualifies (request initial) (endpointBytes initial) (slotData initial i) =
          fieldMatches initial i true := by
        rw [qualifies_eq, matched, active]
        rfl
      have now : LoopState initial u 21 i n := by simpa [matched] using position
      obtain ⟨v, closed, result⟩ := compare_endpoint callee entry listed now
      refine ⟨v, ?_, ?_⟩
      · simpa [probeTrace, p, active, matched, yes, List.append_assoc] using
          (head.append h14).append (checked.append closed)
      · simpa [yes] using result

end Discv5.SessionFind.X86_64
