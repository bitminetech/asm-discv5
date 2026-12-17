import Proofs.Discv5TimersX86_64Cells
namespace Discv5.Timers.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def requestsTrace (base : Address) : List Access := [event base 10,
  event base 11]

def requestsState (base : Address) (s : Cpu) :=
  let t11 := movePC s .rbp (s.regs.rbx + 233136) (sitePC base 11)
  let t12 := movePC t11 .r12 32 (sitePC base 12)
  t12

theorem requests_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 10 s) :
    Replay initial.rip (continuation initial) s (requestsTrace initial.rip) (requestsState initial.rip s) ∧
      Cursor initial 12 (requestsState initial.rip s) := by
  let t11 := movePC s .rbp (s.regs.rbx + 233136) (sitePC initial.rip 11)
  obtain ⟨r10,c11⟩ := cur.leaAt (j := 11) entry .rbp .rbx 233136 7 rfl rfl
  obtain ⟨r11,c12⟩ := c11.immAt (j := 12) entry .r12 32 6 rfl rfl
  exact ⟨r10.append (r11),c12⟩

def clearOkTrace (base : Address) : List Access := [event base 16]

def clearOkState (base : Address) (s : Cpu) :=
  let t17 := Discv5.ChallengeFind.X86_64.zeroRegister s .rdx (sitePC base 17)
  t17

theorem clearOk_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 16 s) :
    Replay initial.rip (continuation initial) s (clearOkTrace initial.rip) (clearOkState initial.rip s) ∧
      Cursor initial 17 (clearOkState initial.rip s) := by
  obtain ⟨r16,c17⟩ := cur.zeroAt (j := 17) entry .rdx 2 rfl rfl
  exact ⟨r16,c17⟩

def plusSecondTrace (base : Address) : List Access := [event base 27]

def plusSecondState (base : Address) (s : Cpu) :=
  let t28 := movePC s .rax (s.regs.r13 + 1000) (sitePC base 28)
  t28

theorem plusSecond_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 27 s) :
    Replay initial.rip (continuation initial) s (plusSecondTrace initial.rip) (plusSecondState initial.rip s) ∧
      Cursor initial 28 (plusSecondState initial.rip s) := by
  obtain ⟨r27,c28⟩ := cur.leaAt (j := 28) entry .rax .r13 1000 7 rfl rfl
  exact ⟨r27,c28⟩

def saveCheckTrace (base addr : Address) : List Access := [writeEvent base 28 addr]

def saveCheckState (base addr word : Address) (s : Cpu) :=
  let t29 := putWord s (sitePC base 29) addr word
  t29

theorem saveCheck_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 28 s)
    (location : s.regs.rbx + 160#64 = addr)
    (value : s.regs.rax = word)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.rip (continuation initial) s (saveCheckTrace initial.rip addr) (saveCheckState initial.rip addr word s) ∧
      Cursor initial 29 (saveCheckState initial.rip addr word s) := by
  obtain ⟨r28,c29⟩ := cur.store (j := 29) entry .rbx 160 addr word 7 location (Or.inr ⟨.rax,rfl,value⟩) rfl sep
  exact ⟨r28,c29⟩

def candidatesTrace (base : Address) : List Access := [event base 29,
  event base 30,
  event base 31]

def candidatesState (base : Address) (s : Cpu) :=
  let t30 := movePC s .rbp (s.regs.rbx + 2096) (sitePC base 30)
  let t31 := movePC t30 .r12 442 (sitePC base 31)
  let t32 := Discv5.ChallengeFind.X86_64.zeroRegister t31 .r14 (sitePC base 32)
  t32

theorem candidates_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 29 s) :
    Replay initial.rip (continuation initial) s (candidatesTrace initial.rip) (candidatesState initial.rip s) ∧
      Cursor initial 32 (candidatesState initial.rip s) := by
  let t30 := movePC s .rbp (s.regs.rbx + 2096) (sitePC initial.rip 30)
  let t31 := movePC t30 .r12 442 (sitePC initial.rip 31)
  obtain ⟨r29,c30⟩ := cur.leaAt (j := 30) entry .rbp .rbx 2096 7 rfl rfl
  obtain ⟨r30,c31⟩ := c30.immAt (j := 31) entry .r12 442 6 rfl rfl
  obtain ⟨r31,c32⟩ := c31.zeroAt (j := 32) entry .r14 3 rfl rfl
  exact ⟨r29.append (r30.append (r31)),c32⟩

def nodeTimeTrace (base addr : Address) : List Access := [readEvent base 36 addr 8]

def nodeTimeState (base word : Address) (s : Cpu) :=
  let t37 := movePC s .rax word (sitePC base 37)
  t37

theorem nodeTime_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 36 s)
    (location : s.regs.rbp + 128#64 = addr)
    (value : s.mem.readSize .q addr = word) :
    Replay initial.rip (continuation initial) s (nodeTimeTrace initial.rip addr) (nodeTimeState initial.rip word s) ∧
      Cursor initial 37 (nodeTimeState initial.rip word s) := by
  have found : s.regs.get .rbp + (128 : Address) = addr := location
  have wordAt : s.mem.readSize .q addr = word := value
  have path := cur.loadAt (j := 37) entry .rax .rbp 128 7 rfl rfl
  dsimp only at path
  rw [found,wordAt] at path
  obtain ⟨r36,c37⟩ := path
  exact ⟨r36,c37⟩

def rememberTrace (base : Address) : List Access := [event base 43]

def rememberState (base : Address) (s : Cpu) :=
  let t44 := movePC s .r14 (s.regs.rbp) (sitePC base 44)
  t44

theorem remember_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 43 s) :
    Replay initial.rip (continuation initial) s (rememberTrace initial.rip) (rememberState initial.rip s) ∧
      Cursor initial 44 (rememberState initial.rip s) := by
  obtain ⟨r43,c44⟩ := cur.moveAt (j := 44) entry .r14 .rbp 3 rfl rfl
  exact ⟨r43,c44⟩

def addDelayTrace (base : Address) : List Access := [event base 58]

def addDelayState (base : Address) (s : Cpu) :=
  let t59 := movePC s .rax (s.regs.r13 + 30000) (sitePC base 59)
  t59

theorem addDelay_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 58 s) :
    Replay initial.rip (continuation initial) s (addDelayTrace initial.rip) (addDelayState initial.rip s) ∧
      Cursor initial 59 (addDelayState initial.rip s) := by
  obtain ⟨r58,c59⟩ := cur.leaAt (j := 59) entry .rax .r13 30000 7 rfl rfl
  exact ⟨r58,c59⟩

def retryTrace (base addr : Address) : List Access := [writeEvent base 59 addr]

def retryState (base addr word : Address) (s : Cpu) :=
  let t60 := putWord s (sitePC base 60) addr word
  t60

theorem retry_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 59 s)
    (location : s.regs.r14 + 128#64 = addr)
    (value : s.regs.rax = word)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.rip (continuation initial) s (retryTrace initial.rip addr) (retryState initial.rip addr word s) ∧
      Cursor initial 60 (retryState initial.rip addr word s) := by
  obtain ⟨r59,c60⟩ := cur.store (j := 60) entry .r14 128 addr word 7 location (Or.inr ⟨.rax,rfl,value⟩) rfl sep
  exact ⟨r59,c60⟩

def refreshTimeTrace (base addr : Address) : List Access := [readEvent base 60 addr 8]

def refreshTimeState (base word : Address) (s : Cpu) :=
  let t61 := movePC s .rax word (sitePC base 61)
  t61

theorem refreshTime_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 60 s)
    (location : s.regs.rbx + 168#64 = addr)
    (value : s.mem.readSize .q addr = word) :
    Replay initial.rip (continuation initial) s (refreshTimeTrace initial.rip addr) (refreshTimeState initial.rip word s) ∧
      Cursor initial 61 (refreshTimeState initial.rip word s) := by
  have found : s.regs.get .rbx + (168 : Address) = addr := location
  have wordAt : s.mem.readSize .q addr = word := value
  have path := cur.loadAt (j := 61) entry .rax .rbx 168 7 rfl rfl
  dsimp only at path
  rw [found,wordAt] at path
  obtain ⟨r60,c61⟩ := path
  exact ⟨r60,c61⟩

def nextRefreshTrace (base : Address) : List Access := [event base 65,
  event base 66]

def nextRefreshState (base : Address) (s : Cpu) :=
  let t66 := movePC s .rax 1800000 (sitePC base 66)
  let t67 := addRegister t66 .rax (t66.regs.r13) (sitePC base 67)
  t67

theorem nextRefresh_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 65 s) :
    Replay initial.rip (continuation initial) s (nextRefreshTrace initial.rip) (nextRefreshState initial.rip s) ∧
      Cursor initial 67 (nextRefreshState initial.rip s) := by
  let t66 := movePC s .rax 1800000 (sitePC initial.rip 66)
  obtain ⟨r65,c66⟩ := cur.immAt (j := 66) entry .rax 1800000 5 rfl rfl
  obtain ⟨r66,c67⟩ := c66.addWord (j := 67) entry .rax .r13 3 rfl rfl
  exact ⟨r65.append (r66),c67⟩

def writeRefreshTrace (base addr : Address) : List Access := [writeEvent base 67 addr]

def writeRefreshState (base addr word : Address) (s : Cpu) :=
  let t68 := putWord s (sitePC base 68) addr word
  t68

theorem writeRefresh_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 67 s)
    (location : s.regs.rbx + 168#64 = addr)
    (value : s.regs.rax = word)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.rip (continuation initial) s (writeRefreshTrace initial.rip addr) (writeRefreshState initial.rip addr word s) ∧
      Cursor initial 68 (writeRefreshState initial.rip addr word s) := by
  obtain ⟨r67,c68⟩ := cur.store (j := 68) entry .rbx 168 addr word 7 location (Or.inr ⟨.rax,rfl,value⟩) rfl sep
  exact ⟨r67,c68⟩

def lookupsTrace (base : Address) : List Access := [event base 71,
  event base 72]

def lookupsState (base : Address) (s : Cpu) :=
  let t72 := movePC s .rbp (s.regs.rbx + 238000) (sitePC base 72)
  let t73 := movePC t72 .r12 4 (sitePC base 73)
  t73

theorem lookups_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 71 s) :
    Replay initial.rip (continuation initial) s (lookupsTrace initial.rip) (lookupsState initial.rip s) ∧
      Cursor initial 73 (lookupsState initial.rip s) := by
  let t72 := movePC s .rbp (s.regs.rbx + 238000) (sitePC initial.rip 72)
  obtain ⟨r71,c72⟩ := cur.leaAt (j := 72) entry .rbp .rbx 238000 7 rfl rfl
  obtain ⟨r72,c73⟩ := c72.immAt (j := 73) entry .r12 4 6 rfl rfl
  exact ⟨r71.append (r72),c73⟩

end Discv5.Timers.X86_64
