import Proofs.Discv5OnMessagePacketX86_64Gates

namespace Discv5.OnMessagePacket.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def sessionArgsTrace (base : Address) : List Access := [event base 7,
  event base 8,
  event base 9,
  event base 10,
  event base 11]

def sessionArgsState (base : Address) (s : Cpu) :=
  let t8 := movePC s .r15 s.regs.rdi (sitePC base 8)
  let t9 := movePC t8 .rbx (t8.regs.r15 + (176)) (sitePC base 9)
  let t10 := movePC t9 .rbp (t9.regs.r15 + (32)) (sitePC base 10)
  let t11 := movePC t10 .rsi t10.regs.rbx (sitePC base 11)
  let t12 := movePC t11 .rdx t11.regs.rbp (sitePC base 12)
  t12

theorem sessionArgs_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 7 s) :
    Replay initial.rip (continuation initial) s (sessionArgsTrace initial.rip) (sessionArgsState initial.rip s) ∧
      Cursor initial 12 (sessionArgsState initial.rip s) := by
  let t8 := movePC s .r15 s.regs.rdi (sitePC initial.rip 8)
  let t9 := movePC t8 .rbx (t8.regs.r15 + (176)) (sitePC initial.rip 9)
  let t10 := movePC t9 .rbp (t9.regs.r15 + (32)) (sitePC initial.rip 10)
  let t11 := movePC t10 .rsi t10.regs.rbx (sitePC initial.rip 11)
  obtain ⟨r7,c8⟩ := cur.moveAt (j := 8) entry .r15 .rdi 3 rfl rfl
  obtain ⟨r8,c9⟩ := c8.leaAt (j := 9) entry .rbx .r15 (176) 7 rfl rfl
  obtain ⟨r9,c10⟩ := c9.leaAt (j := 10) entry .rbp .r15 (32) 4 rfl rfl
  obtain ⟨r10,c11⟩ := c10.moveAt (j := 11) entry .rsi .rbx 3 rfl rfl
  obtain ⟨r11,c12⟩ := c11.moveAt (j := 12) entry .rdx .rbp 3 rfl rfl
  exact ⟨r7.append (r8.append (r9.append (r10.append (r11)))),c12⟩

def decryptArgsTrace (base : Address) : List Access := [event base 15,
  event base 16,
  event base 17,
  event base 18,
  event base 19]

def decryptArgsState (base : Address) (s : Cpu) :=
  let t16 := movePC s .r12 s.regs.rax (sitePC base 16)
  let t17 := movePC t16 .rdi (t16.regs.r15 + (136)) (sitePC base 17)
  let t18 := movePC t17 .rsi (t17.regs.r12 + (88)) (sitePC base 18)
  let t19 := movePC t18 .rdx (t18.regs.r15 + (8080)) (sitePC base 19)
  let t20 := movePC t19 .rcx (t19.regs.r15 + (5472)) (sitePC base 20)
  t20

theorem decryptArgs_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 15 s) :
    Replay initial.rip (continuation initial) s (decryptArgsTrace initial.rip) (decryptArgsState initial.rip s) ∧
      Cursor initial 20 (decryptArgsState initial.rip s) := by
  let t16 := movePC s .r12 s.regs.rax (sitePC initial.rip 16)
  let t17 := movePC t16 .rdi (t16.regs.r15 + (136)) (sitePC initial.rip 17)
  let t18 := movePC t17 .rsi (t17.regs.r12 + (88)) (sitePC initial.rip 18)
  let t19 := movePC t18 .rdx (t18.regs.r15 + (8080)) (sitePC initial.rip 19)
  obtain ⟨r15,c16⟩ := cur.moveAt (j := 16) entry .r12 .rax 3 rfl rfl
  obtain ⟨r16,c17⟩ := c16.leaAt (j := 17) entry .rdi .r15 (136) 7 rfl rfl
  obtain ⟨r17,c18⟩ := c17.leaAt (j := 18) entry .rsi .r12 (88) 5 rfl rfl
  obtain ⟨r18,c19⟩ := c18.leaAt (j := 19) entry .rdx .r15 (8080) 7 rfl rfl
  obtain ⟨r19,c20⟩ := c19.leaAt (j := 20) entry .rcx .r15 (5472) 7 rfl rfl
  exact ⟨r15.append (r16.append (r17.append (r18.append (r19)))),c20⟩

def loadNowTrace (base addr : Address) : List Access := [readEvent base 23 addr 8]

def loadNowState (base word : Address) (s : Cpu) :=
  let t24 := movePC s .rax word (sitePC base 24)
  t24

theorem loadNow_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 23 s)
    (location : s.regs.r15 + 24#64 = addr)
    (value : s.mem.readSize .q addr = word) :
    Replay initial.rip (continuation initial) s (loadNowTrace initial.rip addr) (loadNowState initial.rip word s) ∧
      Cursor initial 24 (loadNowState initial.rip word s) := by
  have run := cur.loadAt (j := 24) entry .rax .r15 24 4 rfl rfl
  have loc : s.regs.get .r15 + (24 : Address) = addr := location
  dsimp only at run
  rw [loc,value] at run
  obtain ⟨r23,c24⟩ := run
  exact ⟨r23,c24⟩

def tickTrace (base : Address) : List Access := [event base 24]

def tickState (base : Address) (s : Cpu) :=
  let t25 := Discv5.ChallengeFind.X86_64.increment s .rax (sitePC base 25)
  t25

theorem tick_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 24 s) :
    Replay initial.rip (continuation initial) s (tickTrace initial.rip) (tickState initial.rip s) ∧
      Cursor initial 25 (tickState initial.rip s) := by
  obtain ⟨r24,c25⟩ := cur.incAt (j := 25) entry .rax 3 rfl rfl
  exact ⟨r24,c25⟩

def refreshTrace (base addr : Address) : List Access := [writeEvent base 25 addr]

def refreshState (base addr : Address) (s : Cpu) :=
  let t26 := putWord s (sitePC base 26) addr s.regs.rax
  t26

theorem refresh_run {initial s : Cpu} {addr : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 25 s)
    (location : s.regs.r12 + 64#64 = addr)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.rip (continuation initial) s (refreshTrace initial.rip addr) (refreshState initial.rip addr s) ∧
      Cursor initial 26 (refreshState initial.rip addr s) := by
  obtain ⟨r25,c26⟩ := cur.store (j := 26) entry .r12 64 addr s.regs.rax 5 location
    (.inr ⟨.rax,rfl,rfl⟩) rfl sep
  exact ⟨r25,c26⟩

def dispatchArgsTrace (base : Address) : List Access := [event base 26]

def dispatchArgsState (base : Address) (s : Cpu) :=
  let t27 := movePC s .rdi s.regs.r15 (sitePC base 27)
  t27

theorem dispatchArgs_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 26 s) :
    Replay initial.rip (continuation initial) s (dispatchArgsTrace initial.rip) (dispatchArgsState initial.rip s) ∧
      Cursor initial 27 (dispatchArgsState initial.rip s) := by
  obtain ⟨r26,c27⟩ := cur.moveAt (j := 27) entry .rdi .r15 3 rfl rfl
  exact ⟨r26,c27⟩

def probeArgsTrace (base : Address) : List Access := [event base 29,
  event base 30,
  event base 31,
  event base 32]

def probeArgsState (base : Address) (s : Cpu) :=
  let t30 := movePC s .rdi s.regs.r15 (sitePC base 30)
  let t31 := movePC t30 .rsi t30.regs.rbx (sitePC base 31)
  let t32 := movePC t31 .rdx t31.regs.rbp (sitePC base 32)
  let t33 := Discv5.ChallengeFind.X86_64.zeroRegister t32 .rcx (sitePC base 33)
  t33

theorem probeArgs_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 29 s) :
    Replay initial.rip (continuation initial) s (probeArgsTrace initial.rip) (probeArgsState initial.rip s) ∧
      Cursor initial 33 (probeArgsState initial.rip s) := by
  let t30 := movePC s .rdi s.regs.r15 (sitePC initial.rip 30)
  let t31 := movePC t30 .rsi t30.regs.rbx (sitePC initial.rip 31)
  let t32 := movePC t31 .rdx t31.regs.rbp (sitePC initial.rip 32)
  obtain ⟨r29,c30⟩ := cur.moveAt (j := 30) entry .rdi .r15 3 rfl rfl
  obtain ⟨r30,c31⟩ := c30.moveAt (j := 31) entry .rsi .rbx 3 rfl rfl
  obtain ⟨r31,c32⟩ := c31.moveAt (j := 32) entry .rdx .rbp 3 rfl rfl
  obtain ⟨r32,c33⟩ := c32.zeroAt (j := 33) entry .rcx 2 rfl rfl
  exact ⟨r29.append (r30.append (r31.append (r32))),c33⟩

def keepSlotTrace (base : Address) : List Access := [event base 34]

def keepSlotState (base : Address) (s : Cpu) :=
  let t35 := movePC s .r12 s.regs.rax (sitePC base 35)
  t35

theorem keepSlot_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 34 s) :
    Replay initial.rip (continuation initial) s (keepSlotTrace initial.rip) (keepSlotState initial.rip s) ∧
      Cursor initial 35 (keepSlotState initial.rip s) := by
  obtain ⟨r34,c35⟩ := cur.moveAt (j := 35) entry .r12 .rax 3 rfl rfl
  exact ⟨r34,c35⟩

def allocateArgsTrace (base : Address) : List Access := [event base 37,
  event base 38,
  event base 39,
  event base 40]

def allocateArgsState (base : Address) (s : Cpu) :=
  let t38 := movePC s .rdi s.regs.r15 (sitePC base 38)
  let t39 := movePC t38 .rsi t38.regs.rbx (sitePC base 39)
  let t40 := movePC t39 .rdx t39.regs.rbp (sitePC base 40)
  let t41 := movePC t40 .rcx 1 (sitePC base 41)
  t41

theorem allocateArgs_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 37 s) :
    Replay initial.rip (continuation initial) s (allocateArgsTrace initial.rip) (allocateArgsState initial.rip s) ∧
      Cursor initial 41 (allocateArgsState initial.rip s) := by
  let t38 := movePC s .rdi s.regs.r15 (sitePC initial.rip 38)
  let t39 := movePC t38 .rsi t38.regs.rbx (sitePC initial.rip 39)
  let t40 := movePC t39 .rdx t39.regs.rbp (sitePC initial.rip 40)
  obtain ⟨r37,c38⟩ := cur.moveAt (j := 38) entry .rdi .r15 3 rfl rfl
  obtain ⟨r38,c39⟩ := c38.moveAt (j := 39) entry .rsi .rbx 3 rfl rfl
  obtain ⟨r39,c40⟩ := c39.moveAt (j := 40) entry .rdx .rbp 3 rfl rfl
  obtain ⟨r40,c41⟩ := c40.literal (j := 41) entry .rcx 1 rfl rfl
  exact ⟨r37.append (r38.append (r39.append (r40))),c41⟩

def createArgsTrace (base : Address) : List Access := [event base 42,
  event base 43,
  event base 44]

def createArgsState (base : Address) (s : Cpu) :=
  let t43 := movePC s .r12 s.regs.rax (sitePC base 43)
  let t44 := movePC t43 .rdi t43.regs.r15 (sitePC base 44)
  let t45 := movePC t44 .rsi t44.regs.r12 (sitePC base 45)
  t45

theorem createArgs_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 42 s) :
    Replay initial.rip (continuation initial) s (createArgsTrace initial.rip) (createArgsState initial.rip s) ∧
      Cursor initial 45 (createArgsState initial.rip s) := by
  let t43 := movePC s .r12 s.regs.rax (sitePC initial.rip 43)
  let t44 := movePC t43 .rdi t43.regs.r15 (sitePC initial.rip 44)
  obtain ⟨r42,c43⟩ := cur.moveAt (j := 43) entry .r12 .rax 3 rfl rfl
  obtain ⟨r43,c44⟩ := c43.moveAt (j := 44) entry .rdi .r15 3 rfl rfl
  obtain ⟨r44,c45⟩ := c44.moveAt (j := 45) entry .rsi .r12 3 rfl rfl
  exact ⟨r42.append (r43.append (r44)),c45⟩

def sendArgsTrace (base : Address) : List Access := [event base 46,
  event base 47]

def sendArgsState (base : Address) (s : Cpu) :=
  let t47 := movePC s .rdi s.regs.r15 (sitePC base 47)
  let t48 := movePC t47 .rsi t47.regs.r12 (sitePC base 48)
  t48

theorem sendArgs_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 46 s) :
    Replay initial.rip (continuation initial) s (sendArgsTrace initial.rip) (sendArgsState initial.rip s) ∧
      Cursor initial 48 (sendArgsState initial.rip s) := by
  let t47 := movePC s .rdi s.regs.r15 (sitePC initial.rip 47)
  obtain ⟨r46,c47⟩ := cur.moveAt (j := 47) entry .rdi .r15 3 rfl rfl
  obtain ⟨r47,c48⟩ := c47.moveAt (j := 48) entry .rsi .r12 3 rfl rfl
  exact ⟨r46.append (r47),c48⟩

end Discv5.OnMessagePacket.X86_64
