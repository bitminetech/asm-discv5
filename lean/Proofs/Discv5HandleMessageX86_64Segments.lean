import Proofs.Discv5HandleMessageX86_64Gates

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

private theorem indexed_source {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 48 s) :
    let t := movePC s .rsi (s.regs.r15 + s.regs.rsi + 9408) (sitePC initial.rip 49)
    Replay initial.rip (continuation initial) s [event initial.rip 48] t ∧ Cursor initial 49 t := by
  let ea : Ea := {base := some .r15, index := some .rsi, scale := .s1, disp := 9408}
  have op : instructionAt 48 = ⟨.lea .q .rsi ea,8⟩ := rfl
  refine ⟨cur.instruction entry ?_ ?_,rfl,cur.live,cur.image⟩
  · rw [op,step_lea .q .rsi _ cur.live rfl,cur.pc,site_add _ 48 49 _ rfl]
    simp [movePC,Value.writeView_q,Ea.offset,ea,Regs.get,Scale.toVal]
  · exact congrArg (fun p => (⟨p,8,none,none⟩ : Access)) cur.pc

def plainTrace (base : Address) : List Access := [event base 7,
  event base 8]

def plainState (base : Address) (s : Cpu) :=
  let t8 := movePC s .r15 s.regs.rdi (sitePC base 8)
  let t9 := movePC t8 .rbx (t8.regs.r15 + (5472)) (sitePC base 9)
  t9

theorem plain_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 7 s) :
    Replay initial.rip (continuation initial) s (plainTrace initial.rip) (plainState initial.rip s) ∧
      Cursor initial 9 (plainState initial.rip s) := by
  let t8 := movePC s .r15 s.regs.rdi (sitePC initial.rip 8)
  obtain ⟨r7,c8⟩ := cur.moveAt (j := 8) entry .r15 .rdi 3 rfl rfl
  obtain ⟨r8,c9⟩ := c8.leaAt (j := 9) entry .rbx .r15 (5472) 7 rfl rfl
  exact ⟨r7.append (r8),c9⟩

def countTrace (base addr : Address) : List Access := [readEvent base 9 addr 8]

def countState (base word : Address) (s : Cpu) :=
  let t10 := movePC s .rbp word (sitePC base 10)
  t10

theorem count_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 9 s)
    (location : s.regs.rbx + 16#64 = addr)
    (value : s.mem.readSize .q addr = word) :
    Replay initial.rip (continuation initial) s (countTrace initial.rip addr) (countState initial.rip word s) ∧
      Cursor initial 10 (countState initial.rip word s) := by
  have run := cur.loadAt (j := 10) entry .rbp .rbx 16 4 rfl rfl
  have loc : s.regs.get .rbx + (16 : Address) = addr := location
  dsimp only at run
  rw [loc,value] at run
  obtain ⟨r9,c10⟩ := run
  exact ⟨r9,c10⟩

def payloadBaseTrace (base addr : Address) : List Access := [readEvent base 12 addr 8]

def payloadBaseState (base word : Address) (s : Cpu) :=
  let t13 := addRegister s .rbx word (sitePC base 13)
  t13

theorem payloadBase_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 12 s)
    (location : s.regs.rbx + 8#64 = addr)
    (value : s.mem.readSize .q addr = word) :
    Replay initial.rip (continuation initial) s (payloadBaseTrace initial.rip addr) (payloadBaseState initial.rip word s) ∧
      Cursor initial 13 (payloadBaseState initial.rip word s) := by
  have run := cur.readWord (j := 13) entry .rbx .rbx 8 4 rfl rfl
  have loc : s.regs.get .rbx + (8 : Address) = addr := location
  dsimp only at run
  rw [loc,value] at run
  obtain ⟨r12,c13⟩ := run
  exact ⟨r12,c13⟩

def messageTagTrace (base addr : Address) : List Access := [readEvent base 13 addr 1]

def messageTagState (base : Address) (word : BitVec 8) (s : Cpu) :=
  let t14 := movePC s .r13 (word.zeroExtend 64) (sitePC base 14)
  t14

theorem messageTag_run {initial s : Cpu} {addr : Address} {word : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 13 s)
    (location : s.regs.rbx + 0#64 = addr)
    (value : s.mem.read addr = word) :
    Replay initial.rip (continuation initial) s (messageTagTrace initial.rip addr) (messageTagState initial.rip word s) ∧
      Cursor initial 14 (messageTagState initial.rip word s) := by
  have run := cur.load8 (j := 14) entry .r13 .rbx 0 4 rfl rfl
  have loc : s.regs.get .rbx + (0 : Address) = addr := location
  dsimp only at run
  rw [loc,value] at run
  obtain ⟨r13,c14⟩ := run
  exact ⟨r13,c14⟩

def bodyTrace (base : Address) : List Access := [event base 14,
  event base 15]

def bodyState (base : Address) (s : Cpu) :=
  let t15 := movePC s .r12 (s.regs.r15 + (9384)) (sitePC base 15)
  let t16 := movePC t15 .rax (t15.regs.rbp + (-1)) (sitePC base 16)
  t16

theorem body_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 14 s) :
    Replay initial.rip (continuation initial) s (bodyTrace initial.rip) (bodyState initial.rip s) ∧
      Cursor initial 16 (bodyState initial.rip s) := by
  let t15 := movePC s .r12 (s.regs.r15 + (9384)) (sitePC initial.rip 15)
  obtain ⟨r14,c15⟩ := cur.leaAt (j := 15) entry .r12 .r15 (9384) 7 rfl rfl
  obtain ⟨r15,c16⟩ := c15.leaAt (j := 16) entry .rax .rbp (-1) 4 rfl rfl
  exact ⟨r14.append (r15),c16⟩

def bodyLengthTrace (base addr : Address) : List Access := [writeEvent base 16 addr]

def bodyLengthState (base addr : Address) (s : Cpu) :=
  let t17 := putWord s (sitePC base 17) addr s.regs.rax
  t17

theorem bodyLength_run {initial s : Cpu} {addr : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 16 s)
    (location : s.regs.r12 + 16#64 = addr)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.rip (continuation initial) s (bodyLengthTrace initial.rip addr) (bodyLengthState initial.rip addr s) ∧
      Cursor initial 17 (bodyLengthState initial.rip addr s) := by
  obtain ⟨r16,c17⟩ := cur.store (j := 17) entry .r12 16 addr s.regs.rax 5 location
    (.inr ⟨.rax,rfl,rfl⟩) rfl sep
  exact ⟨r16,c17⟩

def bodyCapacityTrace (base addr : Address) : List Access := [writeEvent base 17 addr]

def bodyCapacityState (base addr : Address) (s : Cpu) :=
  let t18 := putWord s (sitePC base 18) addr 1304
  t18

theorem bodyCapacity_run {initial s : Cpu} {addr : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 17 s)
    (location : s.regs.r12 + 0#64 = addr)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.rip (continuation initial) s (bodyCapacityTrace initial.rip addr) (bodyCapacityState initial.rip addr s) ∧
      Cursor initial 18 (bodyCapacityState initial.rip addr s) := by
  obtain ⟨r17,c18⟩ := cur.store (j := 18) entry .r12 0 addr 1304 8 location
    (.inl rfl) rfl sep
  exact ⟨r17,c18⟩

def bodyOffsetTrace (base addr : Address) : List Access := [writeEvent base 18 addr]

def bodyOffsetState (base addr : Address) (s : Cpu) :=
  let t19 := putWord s (sitePC base 19) addr 24
  t19

theorem bodyOffset_run {initial s : Cpu} {addr : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 18 s)
    (location : s.regs.r12 + 8#64 = addr)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.rip (continuation initial) s (bodyOffsetTrace initial.rip addr) (bodyOffsetState initial.rip addr s) ∧
      Cursor initial 19 (bodyOffsetState initial.rip addr s) := by
  obtain ⟨r18,c19⟩ := cur.store (j := 19) entry .r12 8 addr 24 9 location
    (.inl rfl) rfl sep
  exact ⟨r18,c19⟩

def copyBodyArgsTrace (base : Address) : List Access := [event base 19,
  event base 20,
  event base 21]

def copyBodyArgsState (base : Address) (s : Cpu) :=
  let t20 := movePC s .rdi (s.regs.r12 + (24)) (sitePC base 20)
  let t21 := movePC t20 .rsi (t20.regs.rbx + (1)) (sitePC base 21)
  let t22 := movePC t21 .rdx (t21.regs.rbp + (-1)) (sitePC base 22)
  t22

theorem copyBodyArgs_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 19 s) :
    Replay initial.rip (continuation initial) s (copyBodyArgsTrace initial.rip) (copyBodyArgsState initial.rip s) ∧
      Cursor initial 22 (copyBodyArgsState initial.rip s) := by
  let t20 := movePC s .rdi (s.regs.r12 + (24)) (sitePC initial.rip 20)
  let t21 := movePC t20 .rsi (t20.regs.rbx + (1)) (sitePC initial.rip 21)
  obtain ⟨r19,c20⟩ := cur.leaAt (j := 20) entry .rdi .r12 (24) 5 rfl rfl
  obtain ⟨r20,c21⟩ := c20.leaAt (j := 21) entry .rsi .rbx (1) 4 rfl rfl
  obtain ⟨r21,c22⟩ := c21.leaAt (j := 22) entry .rdx .rbp (-1) 4 rfl rfl
  exact ⟨r19.append (r20.append (r21)),c22⟩

def itemsTrace (base : Address) : List Access := [event base 23]

def itemsState (base : Address) (s : Cpu) :=
  let t24 := movePC s .rsi (s.regs.r15 + (23776)) (sitePC base 24)
  t24

theorem items_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 23 s) :
    Replay initial.rip (continuation initial) s (itemsTrace initial.rip) (itemsState initial.rip s) ∧
      Cursor initial 24 (itemsState initial.rip s) := by
  obtain ⟨r23,c24⟩ := cur.leaAt (j := 24) entry .rsi .r15 (23776) 7 rfl rfl
  exact ⟨r23,c24⟩

def itemsCapacityTrace (base addr : Address) : List Access := [writeEvent base 24 addr]

def itemsCapacityState (base addr : Address) (s : Cpu) :=
  let t25 := putWord s (sitePC base 25) addr 40984
  t25

theorem itemsCapacity_run {initial s : Cpu} {addr : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 24 s)
    (location : s.regs.rsi + 0#64 = addr)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.rip (continuation initial) s (itemsCapacityTrace initial.rip addr) (itemsCapacityState initial.rip addr s) ∧
      Cursor initial 25 (itemsCapacityState initial.rip addr s) := by
  obtain ⟨r24,c25⟩ := cur.store (j := 25) entry .rsi 0 addr 40984 7 location
    (.inl rfl) rfl sep
  exact ⟨r24,c25⟩

def decodeArgsTrace (base : Address) : List Access := [event base 25]

def decodeArgsState (base : Address) (s : Cpu) :=
  let t26 := movePC s .rdi s.regs.r12 (sitePC base 26)
  t26

theorem decodeArgs_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 25 s) :
    Replay initial.rip (continuation initial) s (decodeArgsTrace initial.rip) (decodeArgsState initial.rip s) ∧
      Cursor initial 26 (decodeArgsState initial.rip s) := by
  obtain ⟨r25,c26⟩ := cur.moveAt (j := 26) entry .rdi .r12 3 rfl rfl
  exact ⟨r25,c26⟩

def tableBaseTrace (base : Address) : List Access := [event base 29]

def tableBaseState (base : Address) (s : Cpu) :=
  let t30 := movePC s .rax (s.regs.r15 + (23776)) (sitePC base 30)
  t30

theorem tableBase_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 29 s) :
    Replay initial.rip (continuation initial) s (tableBaseTrace initial.rip) (tableBaseState initial.rip s) ∧
      Cursor initial 30 (tableBaseState initial.rip s) := by
  obtain ⟨r29,c30⟩ := cur.leaAt (j := 30) entry .rax .r15 (23776) 7 rfl rfl
  exact ⟨r29,c30⟩

def rootBaseTrace (base addr : Address) : List Access := [readEvent base 30 addr 8]

def rootBaseState (base word : Address) (s : Cpu) :=
  let t31 := addRegister s .rax word (sitePC base 31)
  t31

theorem rootBase_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 30 s)
    (location : s.regs.rax + 8#64 = addr)
    (value : s.mem.readSize .q addr = word) :
    Replay initial.rip (continuation initial) s (rootBaseTrace initial.rip addr) (rootBaseState initial.rip word s) ∧
      Cursor initial 31 (rootBaseState initial.rip word s) := by
  have run := cur.readWord (j := 31) entry .rax .rax 8 4 rfl rfl
  have loc : s.regs.get .rax + (8 : Address) = addr := location
  dsimp only at run
  rw [loc,value] at run
  obtain ⟨r30,c31⟩ := run
  exact ⟨r30,c31⟩

def fieldArgsTrace (base : Address) : List Access := [event base 33,
  event base 34]

def fieldArgsState (base : Address) (s : Cpu) :=
  let t34 := movePC s .rdi s.regs.r15 (sitePC base 34)
  let t35 := Discv5.ChallengeFind.X86_64.zeroRegister t34 .rsi (sitePC base 35)
  t35

theorem fieldArgs_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 33 s) :
    Replay initial.rip (continuation initial) s (fieldArgsTrace initial.rip) (fieldArgsState initial.rip s) ∧
      Cursor initial 35 (fieldArgsState initial.rip s) := by
  let t34 := movePC s .rdi s.regs.r15 (sitePC initial.rip 34)
  obtain ⟨r33,c34⟩ := cur.moveAt (j := 34) entry .rdi .r15 3 rfl rfl
  obtain ⟨r34,c35⟩ := c34.zeroAt (j := 35) entry .rsi 2 rfl rfl
  exact ⟨r33.append (r34),c35⟩

def idBaseTrace (base : Address) : List Access := [event base 38]

def idBaseState (base : Address) (s : Cpu) :=
  let t39 := movePC s .r14 s.regs.rax (sitePC base 39)
  t39

theorem idBase_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 38 s) :
    Replay initial.rip (continuation initial) s (idBaseTrace initial.rip) (idBaseState initial.rip s) ∧
      Cursor initial 39 (idBaseState initial.rip s) := by
  obtain ⟨r38,c39⟩ := cur.moveAt (j := 39) entry .r14 .rax 3 rfl rfl
  exact ⟨r38,c39⟩

def idLengthTrace (base addr : Address) : List Access := [readEvent base 41 addr 8]

def idLengthState (base word : Address) (s : Cpu) :=
  let t42 := movePC s .rbp word (sitePC base 42)
  t42

theorem idLength_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 41 s)
    (location : s.regs.r14 + 16#64 = addr)
    (value : s.mem.readSize .q addr = word) :
    Replay initial.rip (continuation initial) s (idLengthTrace initial.rip addr) (idLengthState initial.rip word s) ∧
      Cursor initial 42 (idLengthState initial.rip word s) := by
  have run := cur.loadAt (j := 42) entry .rbp .r14 16 4 rfl rfl
  have loc : s.regs.get .r14 + (16 : Address) = addr := location
  dsimp only at run
  rw [loc,value] at run
  obtain ⟨r41,c42⟩ := run
  exact ⟨r41,c42⟩

def setLengthTrace (base addr : Address) : List Access := [writeEvent base 44 addr]

def setLengthState (base addr : Address) (s : Cpu) :=
  let t45 := putWord s (sitePC base 45) addr s.regs.rbp
  t45

theorem setLength_run {initial s : Cpu} {addr : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 44 s)
    (location : s.regs.r15 + 72#64 = addr)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.rip (continuation initial) s (setLengthTrace initial.rip addr) (setLengthState initial.rip addr s) ∧
      Cursor initial 45 (setLengthState initial.rip addr s) := by
  obtain ⟨r44,c45⟩ := cur.store (j := 45) entry .r15 72 addr s.regs.rbp 4 location
    (.inr ⟨.rbp,rfl,rfl⟩) rfl sep
  exact ⟨r44,c45⟩

def clearIdTrace (base addr : Address) : List Access := [writeEvent base 45 addr]

def clearIdState (base addr : Address) (s : Cpu) :=
  let t46 := putWord s (sitePC base 46) addr 0
  t46

theorem clearId_run {initial s : Cpu} {addr : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 45 s)
    (location : s.regs.r15 + 64#64 = addr)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.rip (continuation initial) s (clearIdTrace initial.rip addr) (clearIdState initial.rip addr s) ∧
      Cursor initial 46 (clearIdState initial.rip addr s) := by
  obtain ⟨r45,c46⟩ := cur.store (j := 46) entry .r15 64 addr 0 8 location
    (.inl rfl) rfl sep
  exact ⟨r45,c46⟩

def idDestTrace (base : Address) : List Access := [event base 46]

def idDestState (base : Address) (s : Cpu) :=
  let t47 := movePC s .rdi (s.regs.r15 + (64)) (sitePC base 47)
  t47

theorem idDest_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 46 s) :
    Replay initial.rip (continuation initial) s (idDestTrace initial.rip) (idDestState initial.rip s) ∧
      Cursor initial 47 (idDestState initial.rip s) := by
  obtain ⟨r46,c47⟩ := cur.leaAt (j := 47) entry .rdi .r15 (64) 4 rfl rfl
  exact ⟨r46,c47⟩

def idOffsetTrace (base addr : Address) : List Access := [readEvent base 47 addr 8]

def idOffsetState (base word : Address) (s : Cpu) :=
  let t48 := movePC s .rsi word (sitePC base 48)
  t48

theorem idOffset_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 47 s)
    (location : s.regs.r14 + 8#64 = addr)
    (value : s.mem.readSize .q addr = word) :
    Replay initial.rip (continuation initial) s (idOffsetTrace initial.rip addr) (idOffsetState initial.rip word s) ∧
      Cursor initial 48 (idOffsetState initial.rip word s) := by
  have run := cur.loadAt (j := 48) entry .rsi .r14 8 4 rfl rfl
  have loc : s.regs.get .r14 + (8 : Address) = addr := location
  dsimp only at run
  rw [loc,value] at run
  obtain ⟨r47,c48⟩ := run
  exact ⟨r47,c48⟩

def copyIdArgsTrace (base : Address) : List Access := [event base 48,
  event base 49]

def copyIdArgsState (base : Address) (s : Cpu) :=
  let t49 := movePC s .rsi (s.regs.r15 + s.regs.rsi + 9408) (sitePC base 49)
  let t50 := movePC t49 .rdx t49.regs.rbp (sitePC base 50)
  t50

theorem copyIdArgs_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 48 s) :
    Replay initial.rip (continuation initial) s (copyIdArgsTrace initial.rip) (copyIdArgsState initial.rip s) ∧
      Cursor initial 50 (copyIdArgsState initial.rip s) := by
  let t49 := movePC s .rsi (s.regs.r15 + s.regs.rsi + 9408) (sitePC initial.rip 49)
  obtain ⟨r48,c49⟩ := indexed_source entry cur
  obtain ⟨r49,c50⟩ := c49.moveAt (j := 50) entry .rdx .rbp 3 rfl rfl
  exact ⟨r48.append (r49),c50⟩

def handlerArgsTrace (base : Address) : List Access := [event base 51]

def handlerArgsState (base : Address) (s : Cpu) :=
  let t52 := movePC s .rdi s.regs.r15 (sitePC base 52)
  t52

theorem handlerArgs_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 51 s) :
    Replay initial.rip (continuation initial) s (handlerArgsTrace initial.rip) (handlerArgsState initial.rip s) ∧
      Cursor initial 52 (handlerArgsState initial.rip s) := by
  obtain ⟨r51,c52⟩ := cur.moveAt (j := 52) entry .rdi .r15 3 rfl rfl
  exact ⟨r51,c52⟩

end Discv5.HandleMessage.X86_64
