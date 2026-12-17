import Proofs.Discv5TimersX86_64Sweep
namespace Discv5.Timers.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.ChallengeFind.X86_64 (relative)

def testR14 (s : Cpu) (pc : Address) : Cpu :=
  {s with
    flags := Flags.logic .q s.regs.r14 (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}
    rip := pc}

theorem Cursor.testR14At {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (op : instructionAt i = ⟨.bin .test .q (.reg .r14) (.reg .r14), 3⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + 3#64 = BitVec.ofNat 64 offsets[j.val]!) :
    let t := testR14 s (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧
    Cursor initial j t ∧ t.flags.zf = (s.regs.r14 == 0#64) := by
  have effect : step (instructionAt i) s = testR14 s (sitePC initial.rip j) := by
    rw [op, step_test_reg_reg .q .r14 .r14 start.live, start.pc, site_add _ i j 3#64 next]
    simp [testR14, Cpu.getReg, Regs.get]
  have obs : observe s (instructionAt i) = event initial.rip i := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, 3, none, none⟩ : Access)) start.pc
  exact ⟨start.instruction entry effect obs, ⟨rfl, start.live, start.image⟩,
    by simp [testR14, Flags.logic, Flags.fromResult, Value.isZero]⟩

def firstChoiceTarget (answer : Address) : Site := if (answer == 0#64) then 43 else 41
def firstChoiceTrace (base : Address) := [event base 39,event base 40]
def firstChoiceState (base answer : Address) (s : Cpu) :=
  testR14 s (sitePC base (firstChoiceTarget answer))

theorem firstChoice_run {initial s : Cpu} {answer : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 39 s) (arg : s.regs.r14 = answer)
    (valid : canonical (sitePC initial.rip 43) = true) :
    Replay initial.rip (continuation initial) s (firstChoiceTrace initial.rip) (firstChoiceState initial.rip answer s) ∧
      Cursor initial (firstChoiceTarget answer) (firstChoiceState initial.rip answer s) := by
  obtain ⟨a,ct,z⟩ := cur.testR14At (j := 40) entry rfl rfl
  rw [arg] at z
  have path := ct.selectAt (yes := 43) (no := 41) entry 2 .e 9 (answer == 0#64) rfl z rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

def noPeerTarget (answer : Address) : Site := if (answer == 0#64) then 60 else 49
def noPeerTrace (base : Address) := [event base 47,event base 48]
def noPeerState (base answer : Address) (s : Cpu) :=
  testR14 s (sitePC base (noPeerTarget answer))

theorem noPeer_run {initial s : Cpu} {answer : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 47 s) (arg : s.regs.r14 = answer)
    (valid : canonical (sitePC initial.rip 60) = true) :
    Replay initial.rip (continuation initial) s (noPeerTrace initial.rip) (noPeerState initial.rip answer s) ∧
      Cursor initial (noPeerTarget answer) (noPeerState initial.rip answer s) := by
  obtain ⟨a,ct,z⟩ := cur.testR14At (j := 48) entry rfl rfl
  rw [arg] at z
  have path := ct.selectAt (yes := 60) (no := 49) entry 2 .e 45 (answer == 0#64) rfl z rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

def disabledTarget (answer : Address) : Site := if (answer == 0#64) then 71 else 63
def disabledTrace (base : Address) := [event base 61,event base 62]
def disabledState (base answer : Address) (s : Cpu) :=
  testRax s (sitePC base (disabledTarget answer))

theorem disabled_run {initial s : Cpu} {answer : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 61 s) (arg : s.regs.rax = answer)
    (valid : canonical (sitePC initial.rip 71) = true) :
    Replay initial.rip (continuation initial) s (disabledTrace initial.rip) (disabledState initial.rip answer s) ∧
      Cursor initial (disabledTarget answer) (disabledState initial.rip answer s) := by
  obtain ⟨a,ct,z⟩ := cur.testAt (j := 62) entry rfl rfl
  rw [arg] at z
  have path := ct.selectAt (yes := 71) (no := 63) entry 2 .e 32 (answer == 0#64) rfl z rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

def notExpiredNext (pos endAt : Address) : Site :=
  if decide (pos.toNat < endAt.toNat) then 22 else 16

def notExpiredState (base pos endAt : Address) (s : Cpu) :=
  {s with flags := Flags.sub .q pos endAt s.flags, rip := sitePC base (notExpiredNext pos endAt)}

def notExpiredTrace (base q : Address) := [readEvent base 14 (q+128) 8,event base 15]

theorem notExpired_run {initial s : Cpu} {pos endAt q : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 14 s) (count : s.regs.r13 = pos) (ptr : s.regs.rbp = q)
    (word : s.mem.readSize .q (q+128) = endAt)
    (valid : canonical (sitePC initial.rip 22) = true) :
    Replay initial.rip (continuation initial) s (notExpiredTrace initial.rip q) (notExpiredState initial.rip pos endAt s) ∧
      Cursor initial (notExpiredNext pos endAt) (notExpiredState initial.rip pos endAt s) := by
  let t : Cpu := {s with flags := Flags.sub .q pos endAt s.flags, rip := sitePC initial.rip 15}
  have op : instructionAt 14 = ⟨.bin .cmp .q (.reg .r13) (.mem (relative .rbp 128)),7⟩ := rfl
  have addr : s.regs.get .rbp = q := ptr
  have effect : step (instructionAt 14) s = t := by
    rw [op]
    have lock : (Op.bin .cmp .q (.reg .r13) (.mem (relative .rbp 128))).lockIllegal = false := rfl
    simp only [step,Cpu.stopped,cur.live,lock,Option.isSome_none,Bool.false_eq_true,if_false,
      Cpu.readOperand,Cpu.getReg,Value.trunc_q]
    rw [relative_addr,addr,cur.pc,site_add _ 14 15 _ rfl]
    simp [wellFormed2,Operand.isMem,Cpu.readMem,Cpu.setFlags,Cpu.setRip,t,Regs.get,count]
    exact congrArg (fun x => Flags.sub .q pos x s.flags) word
  have obs : observe s (instructionAt 14) = readEvent initial.rip 14 (q+128) 8 := by
    unfold readEvent
    rw [op]
    simp only [observe,Discv5.NodeAdd.X86_64.observe,relative_addr,addr,cur.pc,Size.bytes]
  have ct : Cursor initial 15 t := ⟨rfl,cur.live,cur.image⟩
  have test : Cc.b.eval t.flags = decide (pos.toNat < endAt.toNat) := by
    change (Flags.sub .q pos endAt s.flags).cf = _
    simp [Flags.sub,Flags.subCF,Value.uval,Value.trunc_q]
  have path := ct.selectAt (yes := 22) (no := 16) entry 2 .b (23) _ rfl test rfl rfl valid
  exact ⟨(cur.instruction entry effect obs).append path.1,path.2⟩

def checkLaterNext (pos endAt : Address) : Site :=
  if decide (pos.toNat < endAt.toNat) then 60 else 27

def checkLaterState (base pos endAt : Address) (s : Cpu) :=
  {s with flags := Flags.sub .q pos endAt s.flags, rip := sitePC base (checkLaterNext pos endAt)}

def checkLaterTrace (base q : Address) := [readEvent base 25 (q+160) 8,event base 26]

theorem checkLater_run {initial s : Cpu} {pos endAt q : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 25 s) (count : s.regs.r13 = pos) (ptr : s.regs.rbx = q)
    (word : s.mem.readSize .q (q+160) = endAt)
    (valid : canonical (sitePC initial.rip 60) = true) :
    Replay initial.rip (continuation initial) s (checkLaterTrace initial.rip q) (checkLaterState initial.rip pos endAt s) ∧
      Cursor initial (checkLaterNext pos endAt) (checkLaterState initial.rip pos endAt s) := by
  let t : Cpu := {s with flags := Flags.sub .q pos endAt s.flags, rip := sitePC initial.rip 26}
  have op : instructionAt 25 = ⟨.bin .cmp .q (.reg .r13) (.mem (relative .rbx 160)),7⟩ := rfl
  have addr : s.regs.get .rbx = q := ptr
  have effect : step (instructionAt 25) s = t := by
    rw [op]
    have lock : (Op.bin .cmp .q (.reg .r13) (.mem (relative .rbx 160))).lockIllegal = false := rfl
    simp only [step,Cpu.stopped,cur.live,lock,Option.isSome_none,Bool.false_eq_true,if_false,
      Cpu.readOperand,Cpu.getReg,Value.trunc_q]
    rw [relative_addr,addr,cur.pc,site_add _ 25 26 _ rfl]
    simp [wellFormed2,Operand.isMem,Cpu.readMem,Cpu.setFlags,Cpu.setRip,t,Regs.get,count]
    exact congrArg (fun x => Flags.sub .q pos x s.flags) word
  have obs : observe s (instructionAt 25) = readEvent initial.rip 25 (q+160) 8 := by
    unfold readEvent
    rw [op]
    simp only [observe,Discv5.NodeAdd.X86_64.observe,relative_addr,addr,cur.pc,Size.bytes]
  have ct : Cursor initial 26 t := ⟨rfl,cur.live,cur.image⟩
  have test : Cc.b.eval t.flags = decide (pos.toNat < endAt.toNat) := by
    change (Flags.sub .q pos endAt s.flags).cf = _
    simp [Flags.sub,Flags.subCF,Value.uval,Value.trunc_q]
  have path := ct.selectAt (yes := 60) (no := 27) entry 6 .b (133) _ rfl test rfl rfl valid
  exact ⟨(cur.instruction entry effect obs).append path.1,path.2⟩

def notDueNext (pos endAt : Address) : Site :=
  if decide (endAt.toNat < pos.toNat) then 44 else 39

def notDueState (base pos endAt : Address) (s : Cpu) :=
  {s with flags := Flags.sub .q pos endAt s.flags, rip := sitePC base (notDueNext pos endAt)}

def notDueTrace (base : Address) := [event base 37,event base 38]

theorem notDue_run {initial s : Cpu} {pos endAt : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 37 s) (count : s.regs.rax = pos) (bound : s.regs.r13 = endAt)
    (valid : canonical (sitePC initial.rip 44) = true) :
    Replay initial.rip (continuation initial) s (notDueTrace initial.rip) (notDueState initial.rip pos endAt s) ∧
      Cursor initial (notDueNext pos endAt) (notDueState initial.rip pos endAt s) := by
  let t : Cpu := {s with flags := Flags.sub .q pos endAt s.flags, rip := sitePC initial.rip 38}
  have op : instructionAt 37 = ⟨.bin .cmp .q (.reg .rax) (.reg .r13),3⟩ := rfl
  have effect : step (instructionAt 37) s = t := by
    rw [op,step_cmp_reg_reg .q .rax .r13 cur.live,cur.pc,site_add _ 37 38 _ rfl]
    simp [t,Cpu.getReg,Regs.get,count,bound,Value.trunc_q]
  have obs : observe s (instructionAt 37) = event initial.rip 37 :=
    congrArg (fun p => (⟨p,3,none,none⟩ : Access)) cur.pc
  have ct : Cursor initial 38 t := ⟨rfl,cur.live,cur.image⟩
  have test : Cc.a.eval t.flags = decide (endAt.toNat < pos.toNat) := by
    change (!(Flags.sub .q pos endAt s.flags).cf && !(Flags.sub .q pos endAt s.flags).zf) = _
    have zero : (Flags.sub .q pos endAt s.flags).zf = (pos == endAt) := by
      simp only [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc_q]
      apply Bool.eq_iff_iff.mpr
      simp [beq_iff_eq, BitVec.sub_eq_iff_eq_add]
    rw [zero]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,beq_eq_false_iff_ne,
      Flags.sub,Flags.subCF,Value.uval,Value.trunc_q,decide_eq_false_iff_not]
    change (¬pos.toNat < endAt.toNat) ∧ pos ≠ endAt ↔ endAt.toNat < pos.toNat
    rw [Ne,← BitVec.toNat_inj]
    change (¬pos.toNat < endAt.toNat) ∧ ¬pos.toNat = endAt.toNat ↔ endAt.toNat < pos.toNat
    omega
  have path := ct.selectAt (yes := 44) (no := 39) entry 2 .a (17) _ rfl test rfl rfl valid
  exact ⟨(cur.instruction entry effect obs).append path.1,path.2⟩

def noEarlierNext (pos endAt : Address) : Site :=
  if decide (endAt.toNat ≤ pos.toNat) then 44 else 43

def noEarlierState (base pos endAt : Address) (s : Cpu) :=
  {s with flags := Flags.sub .q pos endAt s.flags, rip := sitePC base (noEarlierNext pos endAt)}

def noEarlierTrace (base q : Address) := [readEvent base 41 (q+128) 8,event base 42]

theorem noEarlier_run {initial s : Cpu} {pos endAt q : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 41 s) (count : s.regs.rax = pos) (ptr : s.regs.r14 = q)
    (word : s.mem.readSize .q (q+128) = endAt)
    (valid : canonical (sitePC initial.rip 44) = true) :
    Replay initial.rip (continuation initial) s (noEarlierTrace initial.rip q) (noEarlierState initial.rip pos endAt s) ∧
      Cursor initial (noEarlierNext pos endAt) (noEarlierState initial.rip pos endAt s) := by
  let t : Cpu := {s with flags := Flags.sub .q pos endAt s.flags, rip := sitePC initial.rip 42}
  have op : instructionAt 41 = ⟨.bin .cmp .q (.reg .rax) (.mem (relative .r14 128)),7⟩ := rfl
  have addr : s.regs.get .r14 = q := ptr
  have effect : step (instructionAt 41) s = t := by
    rw [op]
    have lock : (Op.bin .cmp .q (.reg .rax) (.mem (relative .r14 128))).lockIllegal = false := rfl
    simp only [step,Cpu.stopped,cur.live,lock,Option.isSome_none,Bool.false_eq_true,if_false,
      Cpu.readOperand,Cpu.getReg,Value.trunc_q]
    rw [relative_addr,addr,cur.pc,site_add _ 41 42 _ rfl]
    simp [wellFormed2,Operand.isMem,Cpu.readMem,Cpu.setFlags,Cpu.setRip,t,Regs.get,count]
    exact congrArg (fun x => Flags.sub .q pos x s.flags) word
  have obs : observe s (instructionAt 41) = readEvent initial.rip 41 (q+128) 8 := by
    unfold readEvent
    rw [op]
    simp only [observe,Discv5.NodeAdd.X86_64.observe,relative_addr,addr,cur.pc,Size.bytes]
  have ct : Cursor initial 42 t := ⟨rfl,cur.live,cur.image⟩
  have test : Cc.ae.eval t.flags = decide (endAt.toNat ≤ pos.toNat) := by
    change (!(Flags.sub .q pos endAt s.flags).cf) = _
    simp [Flags.sub,Flags.subCF,Value.uval,Value.trunc_q]
    by_cases h : pos.toNat < endAt.toNat
    · simp [h,Nat.not_le_of_gt h]
    · simp [h,Nat.le_of_not_gt h]
  have path := ct.selectAt (yes := 44) (no := 43) entry 2 .ae (3) _ rfl test rfl rfl valid
  exact ⟨(cur.instruction entry effect obs).append path.1,path.2⟩

def waitingNext (pos endAt : Address) : Site :=
  if decide (pos.toNat < endAt.toNat) then 71 else 65

def waitingState (base pos endAt : Address) (s : Cpu) :=
  {s with flags := Flags.sub .q pos endAt s.flags, rip := sitePC base (waitingNext pos endAt)}

def waitingTrace (base : Address) := [event base 63,event base 64]

theorem waiting_run {initial s : Cpu} {pos endAt : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 63 s) (count : s.regs.r13 = pos) (bound : s.regs.rax = endAt)
    (valid : canonical (sitePC initial.rip 71) = true) :
    Replay initial.rip (continuation initial) s (waitingTrace initial.rip) (waitingState initial.rip pos endAt s) ∧
      Cursor initial (waitingNext pos endAt) (waitingState initial.rip pos endAt s) := by
  let t : Cpu := {s with flags := Flags.sub .q pos endAt s.flags, rip := sitePC initial.rip 64}
  have op : instructionAt 63 = ⟨.bin .cmp .q (.reg .r13) (.reg .rax),3⟩ := rfl
  have effect : step (instructionAt 63) s = t := by
    rw [op,step_cmp_reg_reg .q .r13 .rax cur.live,cur.pc,site_add _ 63 64 _ rfl]
    simp [t,Cpu.getReg,Regs.get,count,bound,Value.trunc_q]
  have obs : observe s (instructionAt 63) = event initial.rip 63 :=
    congrArg (fun p => (⟨p,3,none,none⟩ : Access)) cur.pc
  have ct : Cursor initial 64 t := ⟨rfl,cur.live,cur.image⟩
  have test : Cc.b.eval t.flags = decide (pos.toNat < endAt.toNat) := by
    change (Flags.sub .q pos endAt s.flags).cf = _
    simp [Flags.sub,Flags.subCF,Value.uval,Value.trunc_q]
  have path := ct.selectAt (yes := 71) (no := 65) entry 2 .b (27) _ rfl test rfl rfl valid
  exact ⟨(cur.instruction entry effect obs).append path.1,path.2⟩

end Discv5.Timers.X86_64
