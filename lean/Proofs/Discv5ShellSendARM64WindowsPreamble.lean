import Proofs.Discv5ShellSendARM64WindowsPrologue
import Proofs.Discv5ShellSockaddrARM64Step

namespace Discv5.ShellSend.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (writeAt memoryAt compare)

set_option maxRecDepth 5000
set_option maxHeartbeats 3500000

def regAt (s : State) (site : Nat) (r : BitVec 5) (x : Address) (t : State) : State :=
  writeAt t r x (sitePC s.pc site)

def eventAt (s : State) (site off : Nat) (value : Address) (t : State) : State :=
  memoryAt t (t.mem.write64 ((eventStorage s).base + BitVec.ofNat 64 off) value) (sitePC s.pc site)

def p5 (s : State) := reserved s
def p6 (s : State) := regAt s 7 19 (context s).base (p5 s)
def p7 (s : State) := regAt s 8 20 (s.readReg64 .x1) (p6 s)
def p8 (s : State) := regAt s 9 21 (eventStorage s).base (p7 s)
def p9 (s : State) := regAt s 10 9 24 (p8 s)
def p10 (s : State) := eventAt s 11 0 24 (p9 s)
def p11 (s : State) := regAt s 12 9 7 (p10 s)
def p12 (s : State) := eventAt s 13 8 7 (p11 s)
def p13 (s : State) := eventAt s 14 16 0 (p12 s)
def p14 (s : State) := regAt s 15 23 10022 (p13 s)
def p15 (s : State) := regAt s 16 10 ((p14 s).mem.read64 (s.readReg64 .x1 + 8#64)) (p14 s)
def p16 (s : State) := compare (p15 s) ((p15 s).readReg64 (.gpr 10)) 1 (sitePC s.pc 17)
def pBranch (s : State) :=
  (p16 s).setPC (if (p15 s).readReg64 (.gpr 10) = 1#64 then sitePC s.pc 18 else sitePC s.pc 35)

theorem eventFrame {sendAPI errorAPI table socket act s t} (entry : Entry sendAPI errorAPI table socket act s)
    (stable : MemoryFrame s t) (site off : Nat) (value : Address) (fits : off + 8 ≤ 24) :
    MemoryFrame s (eventAt s site off value t) :=
  frame_write stable _ _ fun j hj => .inr
    (offset_span (entry.valid (eventStorage s) (by simp)) fits j hj)

theorem retireEvent {sendAPI errorAPI table socket act s t} (entry : Entry sendAPI errorAPI table socket act s)
    (env : Environment) (phase : ErrorState) (stable : MemoryFrame s t) (site : Site)
    (src : Reg) (off : Nat) (fits : off + 8 ≤ 24)
    (live : t.status = .Running) (pos : t.pc = sitePC s.pc site.val)
    (instruction : instructions[site.val]! = .str .X64 src (.Offset (.gpr 21) (BitVec.ofNat 64 off)))
    (destination : t.readReg64 (.gpr 21) = (eventStorage s).base) :
    Replay env s.pc (continuation s) sendAPI errorAPI phase t
      [.ordinary ⟨t.pc, none, some ((eventStorage s).base + BitVec.ofNat 64 off, 8)⟩] [] phase
      (eventAt s (site.val + 1) off (t.readReg64 src) t) := by
  have grant := write_permission stable (entry.write (eventStorage s) (by simp)) fits
  have step : (program s.pc).evalInst instructions[site.val]! t =
      eventAt s (site.val + 1) off (t.readReg64 src) t := by
    rw [instruction]
    change (if !(t.mem.canWrite (t.readReg64 (.gpr 21) + BitVec.ofNat 64 off) 8) then _ else _) = _
    rw [destination, grant]
    change memoryAt t (t.mem.write64 ((eventStorage s).base + BitVec.ofNat 64 off)
      (t.readReg64 src)) (t.pc + 4#64) = _
    unfold eventAt
    rw [pos]
    rw [show sitePC s.pc site.val + 4#64 = sitePC s.pc (site.val + 1) from by
      exact Discv5.ShellSockaddr.ARM64.site_advance _ _]
  have executed := retire entry env phase site stable live pos step
  rw [instruction] at executed
  change Replay env s.pc (continuation s) sendAPI errorAPI phase t
    [.ordinary ⟨t.pc, none, some (t.readReg64 (.gpr 21) + BitVec.ofNat 64 off, 8)⟩] [] phase _ at executed
  rw [destination] at executed
  exact executed

theorem eval_move (base : Address) (s : State) (dst src : Reg) :
    (program base).evalInst (.logicalShift .W64 .ORR dst .xzr src .LSL 0) s =
      (s.writeReg64 dst (s.readReg64 src)).advancePC := by
  change (s.writeReg64 dst (0#64 ||| (s.readReg64 src <<< (0 : Nat)))).advancePC = _
  rw [BitVec.shiftLeft_zero, BitVec.zero_or]

theorem reg_next (s t : State) (i : Nat) (r : BitVec 5) (x : Address)
    (pc : t.pc = sitePC s.pc i) :
    (t.writeReg64 (.gpr r) x).advancePC = regAt s (i + 1) r x t := by
  change (t.writeReg64 (.gpr r) x).setPC (t.pc + 4#64) =
    (t.writeReg64 (.gpr r) x).setPC (sitePC s.pc (i + 1))
  rw [pc, show sitePC s.pc i + 4#64 = sitePC s.pc (i + 1) from
    Discv5.ShellSockaddr.ARM64.site_advance _ _]

def preambleTrace (s : State) : List Observation :=
  [.ordinary ⟨sitePC s.pc 6, none, none⟩, .ordinary ⟨sitePC s.pc 7, none, none⟩,
   .ordinary ⟨sitePC s.pc 8, none, none⟩, .ordinary ⟨sitePC s.pc 9, none, none⟩,
   .ordinary ⟨sitePC s.pc 10, none, some ((eventStorage s).base + 0#64, 8)⟩,
   .ordinary ⟨sitePC s.pc 11, none, none⟩,
   .ordinary ⟨sitePC s.pc 12, none, some ((eventStorage s).base + 8, 8)⟩,
   .ordinary ⟨sitePC s.pc 13, none, some ((eventStorage s).base + 16, 8)⟩,
   .ordinary ⟨sitePC s.pc 14, none, none⟩,
   .ordinary ⟨sitePC s.pc 15, some (s.readReg64 .x1 + 8, 8), none⟩,
   .ordinary ⟨sitePC s.pc 16, none, none⟩, .ordinary ⟨sitePC s.pc 17, none, none⟩]

theorem preambleFrame {sendAPI errorAPI table socket act s} (entry : Entry sendAPI errorAPI table socket act s) :
    MemoryFrame s (pBranch s) := by
  have f : MemoryFrame s (p5 s) :=
    caller_frame_after_pushes entry (by rw [Discv5.Bucket.ARM64.saved_length]; decide) rfl
  have f10 : MemoryFrame s (p10 s) := eventFrame entry f 11 0 24 (by decide)
  have f12 : MemoryFrame s (p12 s) := eventFrame entry f10 13 8 7 (by decide)
  exact eventFrame entry f12 14 16 0 (by decide)

theorem actionByte {sendAPI errorAPI table socket act s t} (entry : Entry sendAPI errorAPI table socket act s)
    (stable : MemoryFrame s t) {p : Address} (within : (actionStorage s act).Contains p) :
    t.mem.cells p = s.mem.cells p := by
  apply stable.1
  rintro (stack | event)
  · exact (entry.writesApart (frame s) (by simp)).2.2.2 p within stack
  · exact (entry.writesApart (eventStorage s) (by simp)).2.2.2 p within event

theorem contextByte {sendAPI errorAPI table socket act s t} (entry : Entry sendAPI errorAPI table socket act s)
    (stable : MemoryFrame s t) {p : Address} (within : (context s).Contains p) :
    t.mem.cells p = s.mem.cells p := by
  apply stable.1
  rintro (stack | event)
  · exact (entry.writesApart (frame s) (by simp)).2.2.1 p within stack
  · exact (entry.writesApart (eventStorage s) (by simp)).2.2.1 p within event

theorem actionWord {sendAPI errorAPI table socket act s t} (entry : Entry sendAPI errorAPI table socket act s)
    (stable : MemoryFrame s t) (off : Nat) (fits : off + 8 ≤ (actionStorage s act).size) :
    t.mem.read64 ((actionStorage s act).base + BitVec.ofNat 64 off) =
      s.mem.read64 ((actionStorage s act).base + BitVec.ofNat 64 off) :=
  Discv5.ENREndpoint.ARM64.read64_same _ fun j hj =>
    actionByte entry stable (offset_span (entry.valid (actionStorage s act) (by simp)) fits j hj)

theorem contextWord {sendAPI errorAPI table socket act s t} (entry : Entry sendAPI errorAPI table socket act s)
    (stable : MemoryFrame s t) (off : Nat) (fits : off + 8 ≤ 64) :
    t.mem.read64 ((context s).base + BitVec.ofNat 64 off) =
      s.mem.read64 ((context s).base + BitVec.ofNat 64 off) :=
  Discv5.ENREndpoint.ARM64.read64_same _ fun j hj =>
    contextByte entry stable (offset_span (entry.valid (context s) (by simp)) fits j hj)

theorem kindRead {sendAPI errorAPI table socket act s} (entry : Entry sendAPI errorAPI table socket act s) :
    (p15 s).readReg64 (.gpr 10) = s.mem.read64 (s.readReg64 .x1 + 8#64) := by
  have fit : 8 + 8 ≤ (actionStorage s act).size := by cases act <;> simp [actionStorage] <;> omega
  have same := actionWord entry (t := pBranch s) (preambleFrame entry) 8 fit
  cases act <;> exact same

theorem preamble {sendAPI errorAPI table socket act s} (entry : Entry sendAPI errorAPI table socket act s) (env : Environment) :
    Replay env s.pc (continuation s) sendAPI errorAPI .idle (p5 s) (preambleTrace s) [] .idle (pBranch s) := by
  have f : MemoryFrame s (p5 s) :=
    caller_frame_after_pushes entry (by rw [Discv5.Bucket.ARM64.saved_length]; decide) rfl
  have f10 : MemoryFrame s (p10 s) := eventFrame entry f 11 0 24 (by decide)
  have f12 : MemoryFrame s (p12 s) := eventFrame entry f10 13 8 7 (by decide)
  have f13 : MemoryFrame s (p13 s) := eventFrame entry f12 14 16 0 (by decide)
  have step5 := retire entry env .idle (u := p5 s) ⟨6, by decide⟩ f entry.running rfl
    (show _ = p6 s from (eval_move s.pc (p5 s) (.gpr 19) .x0).trans
      (reg_next s (p5 s) 6 19 _ rfl))
  have step6 := retire entry env .idle (u := p6 s) ⟨7, by decide⟩ f entry.running rfl
    (show _ = p7 s from (eval_move s.pc (p6 s) (.gpr 20) .x1).trans
      (reg_next s (p6 s) 7 20 _ rfl))
  have step7 := retire entry env .idle (u := p7 s) ⟨8, by decide⟩ f entry.running rfl
    (show _ = p8 s from (eval_move s.pc (p7 s) (.gpr 21) .x2).trans
      (reg_next s (p7 s) 8 21 _ rfl))
  have step8 := retire entry env .idle (u := p8 s) ⟨9, by decide⟩ f entry.running rfl (show _ = p9 s from reg_next s (p8 s) 9 9 24 rfl)
  have step9 := retireEvent entry env .idle (t := p9 s) f ⟨10, by decide⟩ (.gpr 9) 0 (by decide) entry.running rfl rfl rfl
  have step10 := retire entry env .idle (u := p10 s) ⟨11, by decide⟩ f10 entry.running rfl (show _ = p11 s from reg_next s (p10 s) 11 9 7 rfl)
  have step11 := retireEvent entry env .idle (t := p11 s) f10 ⟨12, by decide⟩ (.gpr 9) 8 (by decide) entry.running rfl rfl rfl
  have step12 := retireEvent entry env .idle (t := p12 s) f12 ⟨13, by decide⟩ .xzr 16 (by decide) entry.running rfl rfl rfl
  have step13 := retire entry env .idle (u := p13 s) ⟨14, by decide⟩ f13 entry.running rfl (show _ = p14 s from reg_next s (p13 s) 14 23 10022 rfl)
  have load : (p14 s).mem.canRead (s.readReg64 .x1 + 8#64) 8 = true := by
    have fit : 8 + 8 ≤ (actionStorage s act).size := by cases act <;> simp [actionStorage] <;> omega
    have granted := read_permission (t := p14 s) f13 (entry.read (actionStorage s act) (by simp)) fit
    cases act <;> exact granted
  have eval14 : (program s.pc).evalInst instructions[15]! (p14 s) = p15 s := by
    exact (Discv5.ShellSockaddr.ARM64.eval_load64 .windows s.pc (p14 s) 10 20 8 load).trans
      (by
        change (_ : State) = regAt s 16 10 _ _
        unfold regAt
        rw [show (p14 s).pc + 4#64 = sitePC s.pc 16 from
          Discv5.ShellSockaddr.ARM64.site_advance _ 15]
        rfl)
  have step14 := retire entry env .idle (u := p14 s) ⟨15, by decide⟩ f13 entry.running rfl eval14
  have eval15 : (program s.pc).evalInst instructions[16]! (p15 s) = p16 s := by
    change compare (p15 s) ((p15 s).readReg64 (.gpr 10)) 1 ((p15 s).pc + 4#64) = _
    rw [show (p15 s).pc + 4#64 = sitePC s.pc 17 from
      Discv5.ShellSockaddr.ARM64.site_advance _ 16]
    rfl
  have step15 := retire entry env .idle (u := p15 s) ⟨16, by decide⟩ f13 entry.running rfl eval15
  have eval16 : (program s.pc).evalInst instructions[17]! (p16 s) = pBranch s := by
    refine (Discv5.ShellSockaddr.ARM64.eval_bne .windows s.pc (p15 s)
      ((p15 s).readReg64 (.gpr 10)) 1 (sitePC s.pc 17) 72).trans ?_
    rw [show sitePC s.pc 17 + 4#64 = sitePC s.pc 18 from Discv5.ShellSockaddr.ARM64.site_advance _ 17]
    have target : sitePC s.pc 17 + (72 : Address) = sitePC s.pc 35 := by
      unfold sitePC
      rw [BitVec.add_assoc]
      rfl
    unfold pBranch p16 Discv5.ShellSockaddr.ARM64.compare
    cases choice : decide ((p15 s).readReg64 (.gpr 10) = (1 : Address)) with
    | false =>
      have notSend := of_decide_eq_false choice
      rw [if_neg notSend, if_neg (show (p15 s).readReg64 (.gpr 10) ≠ 1#64 from notSend), target]
      rfl
    | true =>
      have isSend := of_decide_eq_true choice
      rw [if_pos isSend, if_pos (show (p15 s).readReg64 (.gpr 10) = 1#64 from isSend)]
      rfl
  have step16 := retire entry env .idle (u := p16 s) ⟨17, by decide⟩ f13 entry.running rfl eval16
  have full := step5.append (step6.append (step7.append (step8.append (step9.append (step10.append
    (step11.append (step12.append (step13.append (step14.append (step15.append step16))))))))))
  exact full
end Discv5.ShellSend.ARM64.Windows
