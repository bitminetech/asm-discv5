import Proofs.Discv5RequestMatchX86_64Prepare

namespace Discv5.RequestMatch.X86_64

open X86 Discv5.Baseline

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

def fieldEvent (s : Cpu) (site : Site) (index : Nat) (offset : Address) (bytes : Nat) : Access :=
  readEvent s.rip site (slotAddress (table s) index + offset) bytes

def active (s : Cpu) (index : Nat) : Bool := (slotData s index).marker != 0#8
def kindMatches (s : Cpu) (index : Nat) : Bool := (slotData s index).kind.zeroExtend 64 == (query s).kind
def idWordMatches (s : Cpu) (index : Nat) : Bool := (slotData s index).requestId == (query s).requestId

def eligible (s : Cpu) (index : Nat) : Bool :=
  active s index && kindMatches s index && idWordMatches s index

def guardTrace (s : Cpu) (index : Nat) : List Access :=
  [fieldEvent s 14 index 124 1, event s.rip 15] ++
  if active s index then
    [fieldEvent s 16 index 125 1, event s.rip 17, event s.rip 18] ++
    if kindMatches s index then [fieldEvent s 19 index 104 8, event s.rip 20] else []
  else []

private theorem request_guard {a : Authority} {initial s : Cpu} (entry : Entry a initial) {index count : Nat}
    (listed : index < slotCount) (ready : LoopState initial s 19 index count) :
    ∃ t, Replay initial.rip (continuation initial) s [fieldEvent initial 19 index 104 8, event initial.rip 20] t ∧
      LoopState initial t (if idWordMatches initial index then 21 else 35) index count := by
  let p := slotAddress (table initial) index + 104#64
  obtain ⟨h19, c20, zf⟩ := ready.cursor.cmpWord (j := 20) entry .rbp .r13 104 4 rfl rfl
  let tested := compareQ s s.regs.rbp (s.mem.readSize .q (s.regs.r13 + 104#64)) (sitePC initial.rip 20)
  have addr : s.regs.get .r13 + 104#64 = p := congrArg (· + 104#64) ready.slot
  have h19' : Replay initial.rip (continuation initial) s [fieldEvent initial 19 index 104 8] tested := by
    change Replay initial.rip (continuation initial) s [readEvent initial.rip 19 (s.regs.get .r13 + 104#64) 8] tested at h19
    exact congrArg (fun v => Replay initial.rip (continuation initial) s [readEvent initial.rip 19 v 8] tested) addr ▸ h19
  have word : s.mem.readSize .q (s.regs.get .r13 + 104#64) = (slotData initial index).requestId := by
    rw [addr]
    exact ready.cursor.frame.outside.tableWord entry listed (off := 104) (by decide)
  have testedZF : tested.flags.zf = idWordMatches initial index := by
    change tested.flags.zf = _
    change tested.flags.zf = (s.regs.rbp == s.mem.readSize .q (s.regs.get .r13 + 104#64)) at zf
    rw [zf, word, ready.requestId, BEq.comm]
    rfl
  cases same : idWordMatches initial index
  · have test : Cc.ne.eval tested.flags = true := congrArg Bool.not (testedZF.trans same)
    obtain ⟨h20, c35⟩ := c20.branchAt (j := 35) entry .ne 49 true rfl test rfl
    exact ⟨_, h19'.append h20, c35, ready.needle, ready.requestId, ready.kind, ready.scratch, ready.slot, ready.count, ready.stack⟩
  · have test : Cc.ne.eval tested.flags = false := congrArg Bool.not (testedZF.trans same)
    obtain ⟨h20, c21⟩ := c20.branchAt (j := 21) entry .ne 49 false rfl test rfl
    exact ⟨_, h19'.append h20, c21, ready.needle, ready.requestId, ready.kind, ready.scratch, ready.slot, ready.count, ready.stack⟩

private theorem kind_guard {a : Authority} {initial s : Cpu} (entry : Entry a initial) {index count : Nat}
    (listed : index < slotCount) (ready : LoopState initial s 16 index count) :
    ∃ t, Replay initial.rip (continuation initial) s
      ([fieldEvent initial 16 index 125 1, event initial.rip 17, event initial.rip 18] ++
      if kindMatches initial index then [fieldEvent initial 19 index 104 8, event initial.rip 20] else []) t ∧
      LoopState initial t (if kindMatches initial index && idWordMatches initial index then 21 else 35) index count := by
  let p := slotAddress (table initial) index + 125#64
  obtain ⟨h16, c17⟩ := ready.cursor.loadByteAt (j := 17) entry .rax .r13 125 5 rfl rfl
  let loaded := movePC s .rax ((s.mem.read (s.regs.r13 + 125#64)).zeroExtend 64) (sitePC initial.rip 17)
  have addr : s.regs.get .r13 + 125#64 = p := congrArg (· + 125#64) ready.slot
  have h16' : Replay initial.rip (continuation initial) s [fieldEvent initial 16 index 125 1] loaded := by
    change Replay initial.rip (continuation initial) s [readEvent initial.rip 16 (s.regs.get .r13 + 125#64) 1] loaded at h16
    exact congrArg (fun v => Replay initial.rip (continuation initial) s [readEvent initial.rip 16 v 1] loaded) addr ▸ h16
  have byte : loaded.regs.rax = (slotData initial index).kind.zeroExtend 64 := by
    change (s.mem.read (s.regs.get .r13 + 125#64)).zeroExtend 64 = _
    rw [addr]
    exact congrArg (BitVec.zeroExtend 64) (ready.cursor.frame.outside.tableByte entry listed (off := 125) (by decide))
  obtain ⟨h17, c18, zf⟩ := c17.cmpRegisters (j := 18) entry .rax .r12 3 rfl rfl
  let tested := compareQ loaded loaded.regs.rax loaded.regs.r12 (sitePC initial.rip 18)
  have testedZF : tested.flags.zf = kindMatches initial index := by
    change tested.flags.zf = (loaded.regs.rax == loaded.regs.r12) at zf
    have kind : loaded.regs.r12 = initial.regs.rcx := ready.kind
    rw [zf, byte, kind]
    rfl
  cases same : kindMatches initial index
  · have test : Cc.ne.eval tested.flags = true := congrArg Bool.not (testedZF.trans same)
    obtain ⟨h18, c35⟩ := c18.branchAt (j := 35) entry .ne 55 true rfl test rfl
    refine ⟨tested.setRip (sitePC initial.rip 35), ?_, c35, ready.needle, ready.requestId, ready.kind,
      ready.scratch, ready.slot, ready.count, ready.stack⟩
    simpa only [Bool.false_eq_true, if_false, List.append_nil] using h16'.append (h17.append h18)
  · have test : Cc.ne.eval tested.flags = false := congrArg Bool.not (testedZF.trans same)
    obtain ⟨h18, c19⟩ := c18.branchAt (j := 19) entry .ne 55 false rfl test rfl
    obtain ⟨t, rid, checked⟩ := request_guard entry listed
      ⟨c19, ready.needle, ready.requestId, ready.kind, ready.scratch, ready.slot, ready.count, ready.stack⟩
    exact ⟨t, h16'.append (h17.append (h18.append rid)), checked⟩

theorem guard_slots {a : Authority} {initial s : Cpu} (entry : Entry a initial) {index count : Nat}
    (listed : index < slotCount) (ready : LoopState initial s 14 index count) :
    ∃ t, Replay initial.rip (continuation initial) s (guardTrace initial index) t ∧
      LoopState initial t (if eligible initial index then 21 else 35) index count := by
  let p := slotAddress (table initial) index + 124#64
  let marker := (slotData initial index).marker
  obtain ⟨h14, c15, zf⟩ := ready.cursor.cmpAt (j := 15) entry .r13 124 5 rfl rfl
  let tested := cmpByte s (s.regs.r13 + 124#64) (sitePC initial.rip 15)
  have addr : s.regs.get .r13 + 124#64 = p := congrArg (· + 124#64) ready.slot
  have h14' : Replay initial.rip (continuation initial) s [fieldEvent initial 14 index 124 1] tested := by
    change Replay initial.rip (continuation initial) s [readEvent initial.rip 14 (s.regs.get .r13 + 124#64) 1] tested at h14
    exact congrArg (fun v => Replay initial.rip (continuation initial) s [readEvent initial.rip 14 v 1] tested) addr ▸ h14
  have bytes : s.mem.read (s.regs.get .r13 + 124#64) = marker := by
    rw [addr]
    exact ready.cursor.frame.outside.tableByte entry listed (off := 124) (by decide)
  have testedZF : tested.flags.zf = (marker == 0#8) := by
    change tested.flags.zf = (s.mem.read (s.regs.get .r13 + 124#64) == 0#8) at zf
    rw [zf, bytes]
  by_cases free : marker = 0#8
  · have inactive : active initial index = false := by
      change (marker != 0#8) = false
      rw [free]
      rfl
    have test : Cc.e.eval tested.flags = true := by
      change tested.flags.zf = true
      rw [testedZF, free]
      rfl
    obtain ⟨h15, c35⟩ := c15.branchAt (j := 35) entry .e 65 true rfl test rfl
    refine ⟨tested.setRip (sitePC initial.rip 35), ?_, ?_⟩
    · simpa only [guardTrace, inactive, Bool.false_eq_true, if_false, List.append_nil] using h14'.append h15
    · rw [eligible, inactive]
      exact ⟨c35, ready.needle, ready.requestId, ready.kind, ready.scratch, ready.slot, ready.count, ready.stack⟩
  · have occupied : active initial index = true := by
      change (marker != 0#8) = true
      simp [free]
    have test : Cc.e.eval tested.flags = false := by
      change tested.flags.zf = false
      rw [testedZF]
      exact beq_eq_false_iff_ne.mpr free
    obtain ⟨h15, c16⟩ := c15.branchAt (j := 16) entry .e 65 false rfl test rfl
    obtain ⟨t, rest, checks⟩ := kind_guard entry listed
      ⟨c16, ready.needle, ready.requestId, ready.kind, ready.scratch, ready.slot, ready.count, ready.stack⟩
    refine ⟨t, ?_, ?_⟩
    · simpa only [guardTrace, occupied, if_pos rfl, List.append_assoc] using h14'.append (h15.append rest)
    · simpa only [eligible, occupied, Bool.true_and] using checks

end Discv5.RequestMatch.X86_64
