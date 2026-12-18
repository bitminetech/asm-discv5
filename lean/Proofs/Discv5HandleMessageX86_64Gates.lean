import Proofs.Discv5HandleMessageX86_64Cells

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.ChallengeFind.X86_64 (relative)

def shortBodyJump (v : Address) := decide (v.toNat < 2)
def shortBodyTarget (v : Address) : Site := if shortBodyJump v then 71 else 12
def shortBodyTrace (base : Address) := [event base 10, event base 11]

def shortBodyState (base : Address) (v : Address) (s : Cpu) :=
  {s with flags := Flags.sub .q v 2 s.flags, rip := sitePC base (shortBodyTarget v)}

theorem shortBody_run {initial s : Cpu} {v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 10 s) (arg : s.regs.rbp = v)
    (valid : canonical (sitePC initial.rip 71) = true) :
    Replay initial.rip (continuation initial) s (shortBodyTrace initial.rip)
      (shortBodyState initial.rip v s) ∧ Cursor initial (shortBodyTarget v) (shortBodyState initial.rip v s) := by
  let t : Cpu := {s with flags := Flags.sub .q v 2 s.flags, rip := sitePC initial.rip 11}
  have op : instructionAt 10 = ⟨.bin .cmp .q (.reg .rbp) (.imm 2),4⟩ := rfl
  have effect : step (instructionAt 10) s = t := by
    rw [op,step_cmp_reg_imm .q .rbp 2 cur.live,cur.pc,site_add _ 10 11 _ rfl]
    simp [t,Cpu.getReg,Regs.get,arg,Value.trunc_q]
  have obs : observe s (instructionAt 10) = event initial.rip 10 :=
    congrArg (fun p => (⟨p,4,none,none⟩ : Access)) cur.pc
  have a := cur.instruction entry effect obs
  have ct : Cursor initial 11 t := ⟨rfl,cur.live,cur.image⟩
  have test : Cc.b.eval t.flags = shortBodyJump v := by
    change (Flags.sub .q v 2 s.flags).cf = _
    simp [shortBodyJump,Flags.sub,Flags.subCF,Value.uval,Value.trunc_q,Flags.fromResult,Value.isZero,Flags.subResult]
  have path := ct.selectAt (yes := 71) (no := 12) entry 6 .b 247 _ rfl test rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

def decodeFailedJump (v : Address) := !(v == 0#64)
def decodeFailedTarget (v : Address) : Site := if decodeFailedJump v then 71 else 29
def decodeFailedTrace (base : Address) := [event base 27, event base 28]

def decodeFailedState (base : Address) (v : Address) (s : Cpu) :=
  testRax s (sitePC base (decodeFailedTarget v))

theorem decodeFailed_run {initial s : Cpu} {v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 27 s) (arg : s.regs.rax = v)
    (valid : canonical (sitePC initial.rip 71) = true) :
    Replay initial.rip (continuation initial) s (decodeFailedTrace initial.rip)
      (decodeFailedState initial.rip v s) ∧ Cursor initial (decodeFailedTarget v) (decodeFailedState initial.rip v s) := by
  obtain ⟨a,ct,hz⟩ := cur.testAt (j := 28) entry rfl rfl
  rw [arg] at hz
  have test : Cc.ne.eval (testRax s (sitePC initial.rip 28)).flags = decodeFailedJump v := congrArg Bool.not hz
  have path := ct.selectAt (yes := 71) (no := 29) entry 6 .ne 157 _ rfl test rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

private theorem diff_eq (a b : Address) : a - b = 0#64 ↔ a = b := by
  constructor
  · intro h
    have eq := congrArg (· + b) h
    change a - b + b = 0#64 + b at eq
    rwa [BitVec.sub_add_cancel,BitVec.zero_add] at eq
  · rintro rfl
    simp

def scalarRootJump (v : Address) := !(v == 2#64)
def scalarRootTarget (v : Address) : Site := if scalarRootJump v then 71 else 33
def scalarRootTrace (base addr : Address) := [readEvent base 31 addr 8, event base 32]

def scalarRootState (base : Address) (v : Address) (s : Cpu) :=
  {s with flags := Flags.sub .q v 2 s.flags, rip := sitePC base (scalarRootTarget v)}

theorem scalarRoot_run {initial s : Cpu} {addr : Address} {v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 31 s) (arg : s.regs.rax = addr) (word : s.mem.readSize .q addr = v)
    (valid : canonical (sitePC initial.rip 71) = true) :
    Replay initial.rip (continuation initial) s (scalarRootTrace initial.rip addr)
      (scalarRootState initial.rip v s) ∧ Cursor initial (scalarRootTarget v) (scalarRootState initial.rip v s) := by
  let t : Cpu := {s with flags := Flags.sub .q v 2 s.flags, rip := sitePC initial.rip 32}
  have op : instructionAt 31 = ⟨.bin .cmp .q (.mem (relative .rax 0)) (.imm 2),4⟩ := rfl
  have address : s.regs.get .rax + 0 = addr := (BitVec.add_zero _).trans arg
  have effect : step (instructionAt 31) s = t := by
    rw [op,step_cmp_mem_imm .q _ 2 cur.live rfl,relative_addr,address,word,cur.pc,site_add _ 31 32 _ rfl]
    rfl
  have obs : observe s (instructionAt 31) = readEvent initial.rip 31 addr 8 := by
    unfold readEvent
    rw [op]
    simp only [observe,Discv5.NodeAdd.X86_64.observe,relative_addr,address,cur.pc,Size.bytes]
  have a := cur.instruction entry effect obs
  have ct : Cursor initial 32 t := ⟨rfl,cur.live,cur.image⟩
  have test : Cc.ne.eval t.flags = scalarRootJump v := by
    change (!(Flags.sub .q v 2 s.flags).zf) = _
    simp [scalarRootJump,Flags.sub,Flags.subCF,Value.uval,Value.trunc_q,Flags.fromResult,Value.isZero,Flags.subResult]
    apply Bool.eq_iff_iff.mpr
    simp [diff_eq]
  have path := ct.selectAt (yes := 71) (no := 33) entry 6 .ne 136 _ rfl test rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

def missingIdJump (v : Address) := (v == 0#64)
def missingIdTarget (v : Address) : Site := if missingIdJump v then 71 else 38
def missingIdTrace (base : Address) := [event base 36, event base 37]

def missingIdState (base : Address) (v : Address) (s : Cpu) :=
  testRax s (sitePC base (missingIdTarget v))

theorem missingId_run {initial s : Cpu} {v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 36 s) (arg : s.regs.rax = v)
    (valid : canonical (sitePC initial.rip 71) = true) :
    Replay initial.rip (continuation initial) s (missingIdTrace initial.rip)
      (missingIdState initial.rip v s) ∧ Cursor initial (missingIdTarget v) (missingIdState initial.rip v s) := by
  obtain ⟨a,ct,hz⟩ := cur.testAt (j := 37) entry rfl rfl
  rw [arg] at hz
  have test : Cc.e.eval (testRax s (sitePC initial.rip 37)).flags = missingIdJump v := hz
  have path := ct.selectAt (yes := 71) (no := 38) entry 2 .e 121 _ rfl test rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

def nestedIdJump (v : Address) := !(v == 1#64)
def nestedIdTarget (v : Address) : Site := if nestedIdJump v then 71 else 41
def nestedIdTrace (base addr : Address) := [readEvent base 39 addr 8, event base 40]

def nestedIdState (base : Address) (v : Address) (s : Cpu) :=
  {s with flags := Flags.sub .q v 1 s.flags, rip := sitePC base (nestedIdTarget v)}

theorem nestedId_run {initial s : Cpu} {addr : Address} {v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 39 s) (arg : s.regs.r14 = addr) (word : s.mem.readSize .q addr = v)
    (valid : canonical (sitePC initial.rip 71) = true) :
    Replay initial.rip (continuation initial) s (nestedIdTrace initial.rip addr)
      (nestedIdState initial.rip v s) ∧ Cursor initial (nestedIdTarget v) (nestedIdState initial.rip v s) := by
  let t : Cpu := {s with flags := Flags.sub .q v 1 s.flags, rip := sitePC initial.rip 40}
  have op : instructionAt 39 = ⟨.bin .cmp .q (.mem (relative .r14 0)) (.imm 1),4⟩ := rfl
  have address : s.regs.get .r14 + 0 = addr := (BitVec.add_zero _).trans arg
  have effect : step (instructionAt 39) s = t := by
    rw [op,step_cmp_mem_imm .q _ 1 cur.live rfl,relative_addr,address,word,cur.pc,site_add _ 39 40 _ rfl]
    rfl
  have obs : observe s (instructionAt 39) = readEvent initial.rip 39 addr 8 := by
    unfold readEvent
    rw [op]
    simp only [observe,Discv5.NodeAdd.X86_64.observe,relative_addr,address,cur.pc,Size.bytes]
  have a := cur.instruction entry effect obs
  have ct : Cursor initial 40 t := ⟨rfl,cur.live,cur.image⟩
  have test : Cc.ne.eval t.flags = nestedIdJump v := by
    change (!(Flags.sub .q v 1 s.flags).zf) = _
    simp [nestedIdJump,Flags.sub,Flags.subCF,Value.uval,Value.trunc_q,Flags.fromResult,Value.isZero,Flags.subResult]
    apply Bool.eq_iff_iff.mpr
    simp [diff_eq]
  have path := ct.selectAt (yes := 71) (no := 41) entry 2 .ne 112 _ rfl test rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

def longIdJump (v : Address) := decide (8 < v.toNat)
def longIdTarget (v : Address) : Site := if longIdJump v then 71 else 44
def longIdTrace (base : Address) := [event base 42, event base 43]

def longIdState (base : Address) (v : Address) (s : Cpu) :=
  {s with flags := Flags.sub .q v 8 s.flags, rip := sitePC base (longIdTarget v)}

theorem longId_run {initial s : Cpu} {v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 42 s) (arg : s.regs.rbp = v)
    (valid : canonical (sitePC initial.rip 71) = true) :
    Replay initial.rip (continuation initial) s (longIdTrace initial.rip)
      (longIdState initial.rip v s) ∧ Cursor initial (longIdTarget v) (longIdState initial.rip v s) := by
  let t : Cpu := {s with flags := Flags.sub .q v 8 s.flags, rip := sitePC initial.rip 43}
  have op : instructionAt 42 = ⟨.bin .cmp .q (.reg .rbp) (.imm 8),4⟩ := rfl
  have effect : step (instructionAt 42) s = t := by
    rw [op,step_cmp_reg_imm .q .rbp 8 cur.live,cur.pc,site_add _ 42 43 _ rfl]
    simp [t,Cpu.getReg,Regs.get,arg,Value.trunc_q]
  have obs : observe s (instructionAt 42) = event initial.rip 42 :=
    congrArg (fun p => (⟨p,4,none,none⟩ : Access)) cur.pc
  have a := cur.instruction entry effect obs
  have ct : Cursor initial 43 t := ⟨rfl,cur.live,cur.image⟩
  have test : Cc.a.eval t.flags = longIdJump v := by
    change (!(Flags.sub .q v 8 s.flags).cf && !(Flags.sub .q v 8 s.flags).zf) = _
    simp [longIdJump,Flags.sub,Flags.subCF,Value.uval,Value.trunc_q,Flags.fromResult,Value.isZero,Flags.subResult]
    apply Bool.eq_iff_iff.mpr
    simp [diff_eq]
    have eq : v = 8#64 ↔ v.toNat = 8 := ⟨fun h => h ▸ rfl, fun h => BitVec.eq_of_toNat_eq h⟩
    rw [eq]
    omega
  have path := ct.selectAt (yes := 71) (no := 44) entry 2 .a 102 _ rfl test rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

private theorem tag_trunc : ∀ v : BitVec 8, Value.trunc .d (v.setWidth 64) = v.setWidth 64 := by
  decide +kernel

def skipPingJump (v : BitVec 8) := !(v == 1#8)
def skipPingTarget (v : BitVec 8) : Site := if skipPingJump v then 56 else 54
def skipPingTrace (base : Address) := [event base 52, event base 53]

private theorem skipPingTest : ∀ v : BitVec 8,
    (!((v.setWidth 64 - 1#64) &&& 4294967295#64 &&& 4294967295#64 == 0#64)) = skipPingJump v := by
  decide +kernel

def skipPingState (base : Address) (v : BitVec 8) (s : Cpu) :=
  {s with flags := Flags.sub .d (v.setWidth 64) 1 s.flags, rip := sitePC base (skipPingTarget v)}

theorem skipPing_run {initial s : Cpu} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 52 s) (arg : s.regs.r13 = v.zeroExtend 64)
    (valid : canonical (sitePC initial.rip 56) = true) :
    Replay initial.rip (continuation initial) s (skipPingTrace initial.rip)
      (skipPingState initial.rip v s) ∧ Cursor initial (skipPingTarget v) (skipPingState initial.rip v s) := by
  let t : Cpu := {s with flags := Flags.sub .d (v.setWidth 64) 1 s.flags, rip := sitePC initial.rip 53}
  have op : instructionAt 52 = ⟨.bin .cmp .d (.reg .r13) (.imm 1),4⟩ := rfl
  have effect : step (instructionAt 52) s = t := by
    rw [op,step_cmp_reg_imm .d .r13 1 cur.live,cur.pc,site_add _ 52 53 _ rfl]
    simp [t,Cpu.getReg,Regs.get,arg,tag_trunc]
    rfl
  have obs : observe s (instructionAt 52) = event initial.rip 52 :=
    congrArg (fun p => (⟨p,4,none,none⟩ : Access)) cur.pc
  have a := cur.instruction entry effect obs
  have ct : Cursor initial 53 t := ⟨rfl,cur.live,cur.image⟩
  have test : Cc.ne.eval t.flags = skipPingJump v := skipPingTest v
  have path := ct.selectAt (yes := 56) (no := 54) entry 2 .ne 7 _ rfl test rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

def skipPongJump (v : BitVec 8) := !(v == 2#8)
def skipPongTarget (v : BitVec 8) : Site := if skipPongJump v then 60 else 58
def skipPongTrace (base : Address) := [event base 56, event base 57]

private theorem skipPongTest : ∀ v : BitVec 8,
    (!((v.setWidth 64 - 2#64) &&& 4294967295#64 &&& 4294967295#64 == 0#64)) = skipPongJump v := by
  decide +kernel

def skipPongState (base : Address) (v : BitVec 8) (s : Cpu) :=
  {s with flags := Flags.sub .d (v.setWidth 64) 2 s.flags, rip := sitePC base (skipPongTarget v)}

theorem skipPong_run {initial s : Cpu} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 56 s) (arg : s.regs.r13 = v.zeroExtend 64)
    (valid : canonical (sitePC initial.rip 60) = true) :
    Replay initial.rip (continuation initial) s (skipPongTrace initial.rip)
      (skipPongState initial.rip v s) ∧ Cursor initial (skipPongTarget v) (skipPongState initial.rip v s) := by
  let t : Cpu := {s with flags := Flags.sub .d (v.setWidth 64) 2 s.flags, rip := sitePC initial.rip 57}
  have op : instructionAt 56 = ⟨.bin .cmp .d (.reg .r13) (.imm 2),4⟩ := rfl
  have effect : step (instructionAt 56) s = t := by
    rw [op,step_cmp_reg_imm .d .r13 2 cur.live,cur.pc,site_add _ 56 57 _ rfl]
    simp [t,Cpu.getReg,Regs.get,arg,tag_trunc]
    rfl
  have obs : observe s (instructionAt 56) = event initial.rip 56 :=
    congrArg (fun p => (⟨p,4,none,none⟩ : Access)) cur.pc
  have a := cur.instruction entry effect obs
  have ct : Cursor initial 57 t := ⟨rfl,cur.live,cur.image⟩
  have test : Cc.ne.eval t.flags = skipPongJump v := skipPongTest v
  have path := ct.selectAt (yes := 60) (no := 58) entry 2 .ne 7 _ rfl test rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

def skipFindNodeJump (v : BitVec 8) := !(v == 3#8)
def skipFindNodeTarget (v : BitVec 8) : Site := if skipFindNodeJump v then 64 else 62
def skipFindNodeTrace (base : Address) := [event base 60, event base 61]

private theorem skipFindNodeTest : ∀ v : BitVec 8,
    (!((v.setWidth 64 - 3#64) &&& 4294967295#64 &&& 4294967295#64 == 0#64)) = skipFindNodeJump v := by
  decide +kernel

def skipFindNodeState (base : Address) (v : BitVec 8) (s : Cpu) :=
  {s with flags := Flags.sub .d (v.setWidth 64) 3 s.flags, rip := sitePC base (skipFindNodeTarget v)}

theorem skipFindNode_run {initial s : Cpu} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 60 s) (arg : s.regs.r13 = v.zeroExtend 64)
    (valid : canonical (sitePC initial.rip 64) = true) :
    Replay initial.rip (continuation initial) s (skipFindNodeTrace initial.rip)
      (skipFindNodeState initial.rip v s) ∧ Cursor initial (skipFindNodeTarget v) (skipFindNodeState initial.rip v s) := by
  let t : Cpu := {s with flags := Flags.sub .d (v.setWidth 64) 3 s.flags, rip := sitePC initial.rip 61}
  have op : instructionAt 60 = ⟨.bin .cmp .d (.reg .r13) (.imm 3),4⟩ := rfl
  have effect : step (instructionAt 60) s = t := by
    rw [op,step_cmp_reg_imm .d .r13 3 cur.live,cur.pc,site_add _ 60 61 _ rfl]
    simp [t,Cpu.getReg,Regs.get,arg,tag_trunc]
    rfl
  have obs : observe s (instructionAt 60) = event initial.rip 60 :=
    congrArg (fun p => (⟨p,4,none,none⟩ : Access)) cur.pc
  have a := cur.instruction entry effect obs
  have ct : Cursor initial 61 t := ⟨rfl,cur.live,cur.image⟩
  have test : Cc.ne.eval t.flags = skipFindNodeJump v := skipFindNodeTest v
  have path := ct.selectAt (yes := 64) (no := 62) entry 2 .ne 7 _ rfl test rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

def skipNodesJump (v : BitVec 8) := !(v == 4#8)
def skipNodesTarget (v : BitVec 8) : Site := if skipNodesJump v then 68 else 66
def skipNodesTrace (base : Address) := [event base 64, event base 65]

private theorem skipNodesTest : ∀ v : BitVec 8,
    (!((v.setWidth 64 - 4#64) &&& 4294967295#64 &&& 4294967295#64 == 0#64)) = skipNodesJump v := by
  decide +kernel

def skipNodesState (base : Address) (v : BitVec 8) (s : Cpu) :=
  {s with flags := Flags.sub .d (v.setWidth 64) 4 s.flags, rip := sitePC base (skipNodesTarget v)}

theorem skipNodes_run {initial s : Cpu} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 64 s) (arg : s.regs.r13 = v.zeroExtend 64)
    (valid : canonical (sitePC initial.rip 68) = true) :
    Replay initial.rip (continuation initial) s (skipNodesTrace initial.rip)
      (skipNodesState initial.rip v s) ∧ Cursor initial (skipNodesTarget v) (skipNodesState initial.rip v s) := by
  let t : Cpu := {s with flags := Flags.sub .d (v.setWidth 64) 4 s.flags, rip := sitePC initial.rip 65}
  have op : instructionAt 64 = ⟨.bin .cmp .d (.reg .r13) (.imm 4),4⟩ := rfl
  have effect : step (instructionAt 64) s = t := by
    rw [op,step_cmp_reg_imm .d .r13 4 cur.live,cur.pc,site_add _ 64 65 _ rfl]
    simp [t,Cpu.getReg,Regs.get,arg,tag_trunc]
    rfl
  have obs : observe s (instructionAt 64) = event initial.rip 64 :=
    congrArg (fun p => (⟨p,4,none,none⟩ : Access)) cur.pc
  have a := cur.instruction entry effect obs
  have ct : Cursor initial 65 t := ⟨rfl,cur.live,cur.image⟩
  have test : Cc.ne.eval t.flags = skipNodesJump v := skipNodesTest v
  have path := ct.selectAt (yes := 68) (no := 66) entry 2 .ne 7 _ rfl test rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

def skipTalkReqJump (v : BitVec 8) := !(v == 5#8)
def skipTalkReqTarget (v : BitVec 8) : Site := if skipTalkReqJump v then 71 else 70
def skipTalkReqTrace (base : Address) := [event base 68, event base 69]

private theorem skipTalkReqTest : ∀ v : BitVec 8,
    (!((v.setWidth 64 - 5#64) &&& 4294967295#64 &&& 4294967295#64 == 0#64)) = skipTalkReqJump v := by
  decide +kernel

def skipTalkReqState (base : Address) (v : BitVec 8) (s : Cpu) :=
  {s with flags := Flags.sub .d (v.setWidth 64) 5 s.flags, rip := sitePC base (skipTalkReqTarget v)}

theorem skipTalkReq_run {initial s : Cpu} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 68 s) (arg : s.regs.r13 = v.zeroExtend 64)
    (valid : canonical (sitePC initial.rip 71) = true) :
    Replay initial.rip (continuation initial) s (skipTalkReqTrace initial.rip)
      (skipTalkReqState initial.rip v s) ∧ Cursor initial (skipTalkReqTarget v) (skipTalkReqState initial.rip v s) := by
  let t : Cpu := {s with flags := Flags.sub .d (v.setWidth 64) 5 s.flags, rip := sitePC initial.rip 69}
  have op : instructionAt 68 = ⟨.bin .cmp .d (.reg .r13) (.imm 5),4⟩ := rfl
  have effect : step (instructionAt 68) s = t := by
    rw [op,step_cmp_reg_imm .d .r13 5 cur.live,cur.pc,site_add _ 68 69 _ rfl]
    simp [t,Cpu.getReg,Regs.get,arg,tag_trunc]
    rfl
  have obs : observe s (instructionAt 68) = event initial.rip 68 :=
    congrArg (fun p => (⟨p,4,none,none⟩ : Access)) cur.pc
  have a := cur.instruction entry effect obs
  have ct : Cursor initial 69 t := ⟨rfl,cur.live,cur.image⟩
  have test : Cc.ne.eval t.flags = skipTalkReqJump v := skipTalkReqTest v
  have path := ct.selectAt (yes := 71) (no := 70) entry 2 .ne 5 _ rfl test rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

end Discv5.HandleMessage.X86_64
