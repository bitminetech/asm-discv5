import Proofs.Discv5OnNodesX86_64Cells
namespace Discv5.OnNodes.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def selectRequestTrace (base : Address) : List Access := [event base 36,
  event base 37]

def selectRequestState (base : Address) (s : Cpu) :=
  let t37 := movePC s .rbx (s.regs.rax) (sitePC base 37)
  let t38 := Discv5.ChallengeFind.X86_64.zeroRegister t37 .r14 (sitePC base 38)
  t38

theorem selectRequest_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 36 s) :
    Replay initial.rip (continuation initial) s (selectRequestTrace initial.rip) (selectRequestState initial.rip s) ∧
      Cursor initial 38 (selectRequestState initial.rip s) := by
  let t37 := movePC s .rbx (s.regs.rax) (sitePC initial.rip 37)
  obtain ⟨r36,c37⟩ := cur.moveAt (j := 37) entry .rbx .rax 3 rfl rfl
  obtain ⟨r37,c38⟩ := c37.zeroAt (j := 38) entry .r14 3 rfl rfl
  exact ⟨r36.append (r37),c38⟩

def makeHeaderTrace (base : Address) : List Access := [event base 46]

def makeHeaderState (base : Address) (s : Cpu) :=
  let t47 := movePC s .r13 (s.regs.r15 + 23776) (sitePC base 47)
  t47

theorem makeHeader_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 46 s) :
    Replay initial.rip (continuation initial) s (makeHeaderTrace initial.rip) (makeHeaderState initial.rip s) ∧
      Cursor initial 47 (makeHeaderState initial.rip s) := by
  obtain ⟨r46,c47⟩ := cur.leaAt (j := 47) entry .r13 .r15 23776 7 rfl rfl
  exact ⟨r46,c47⟩

def readOffsetTrace (base addr : Address) : List Access := [readEvent base 47 addr 8]

def readOffsetState (base word : Address) (s : Cpu) :=
  let t48 := addRegister s .r13 word (sitePC base 48)
  t48

theorem readOffset_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 47 s)
    (location : s.regs.r13 + 8#64 = addr)
    (value : s.mem.readSize .q addr = word) :
    Replay initial.rip (continuation initial) s (readOffsetTrace initial.rip addr) (readOffsetState initial.rip word s) ∧
      Cursor initial 48 (readOffsetState initial.rip word s) := by
  have found : s.regs.get .r13 + (8 : Address) = addr := location
  have wordAt : s.mem.readSize .q addr = word := value
  have path := cur.readWord (j := 48) entry .r13 .r13 8 4 rfl rfl
  dsimp only at path
  rw [found,wordAt] at path
  obtain ⟨r47,c48⟩ := path
  exact ⟨r47,c48⟩

def originTrace (base : Address) : List Access := [event base 49,
  event base 50,
  event base 51]

def originState (base : Address) (s : Cpu) :=
  let t50 := movePC s .rbp (s.regs.rax) (sitePC base 50)
  let t51 := subtractRegister t50 .rbp (t50.regs.r13) (sitePC base 51)
  let t52 := shifted t51 .rbp .shr (t51.regs.rbp >>> 5) (sitePC base 52)
  t52

theorem origin_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 49 s) :
    Replay initial.rip (continuation initial) s (originTrace initial.rip) (originState initial.rip s) ∧
      Cursor initial 52 (originState initial.rip s) := by
  let t50 := movePC s .rbp (s.regs.rax) (sitePC initial.rip 50)
  let t51 := subtractRegister t50 .rbp (t50.regs.r13) (sitePC initial.rip 51)
  obtain ⟨r49,c50⟩ := cur.moveAt (j := 50) entry .rbp .rax 3 rfl rfl
  obtain ⟨r50,c51⟩ := c50.subWord (j := 51) entry .rbp .r13 3 rfl rfl
  obtain ⟨r51,c52⟩ := c51.shrWord (j := 52) entry .rbp 4 rfl rfl
  exact ⟨r49.append (r50.append (r51)),c52⟩

def listPointerTrace (base addr : Address) : List Access := [readEvent base 48 addr 8]

def listPointerState (base word : Address) (s : Cpu) :=
  let t49 := movePC s .rax word (sitePC base 49)
  t49

theorem listPointer_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 48 s)
    (location : s.regs.rsp + 8#64 = addr)
    (value : s.mem.readSize .q addr = word) :
    Replay initial.rip (continuation initial) s (listPointerTrace initial.rip addr) (listPointerState initial.rip word s) ∧
      Cursor initial 49 (listPointerState initial.rip word s) := by
  have found : s.regs.get .rsp + (8 : Address) = addr := location
  have wordAt : s.mem.readSize .q addr = word := value
  have path := cur.loadAt (j := 49) entry .rax .rsp 8 5 rfl rfl
  dsimp only at path
  rw [found,wordAt] at path
  obtain ⟨r48,c49⟩ := path
  exact ⟨r48,c49⟩

def readSpanTrace (base addr : Address) : List Access := [readEvent base 52 addr 8]

def readSpanState (base word : Address) (s : Cpu) :=
  let t53 := movePC s .r12 word (sitePC base 53)
  t53

theorem readSpan_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 52 s)
    (location : s.regs.rax + 24#64 = addr)
    (value : s.mem.readSize .q addr = word) :
    Replay initial.rip (continuation initial) s (readSpanTrace initial.rip addr) (readSpanState initial.rip word s) ∧
      Cursor initial 53 (readSpanState initial.rip word s) := by
  have found : s.regs.get .rax + (24 : Address) = addr := location
  have wordAt : s.mem.readSize .q addr = word := value
  have path := cur.loadAt (j := 53) entry .r12 .rax 24 4 rfl rfl
  dsimp only at path
  rw [found,wordAt] at path
  obtain ⟨r52,c53⟩ := path
  exact ⟨r52,c53⟩

def getLimitTrace (base : Address) : List Access := [event base 53,
  event base 54]

def getLimitState (base : Address) (s : Cpu) :=
  let t54 := addRegister s .r12 (s.regs.rbp) (sitePC base 54)
  let t55 := Discv5.ChallengeFind.X86_64.increment t54 .rbp (sitePC base 55)
  t55

theorem getLimit_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 53 s) :
    Replay initial.rip (continuation initial) s (getLimitTrace initial.rip) (getLimitState initial.rip s) ∧
      Cursor initial 55 (getLimitState initial.rip s) := by
  let t54 := addRegister s .r12 (s.regs.rbp) (sitePC initial.rip 54)
  obtain ⟨r53,c54⟩ := cur.addWord (j := 54) entry .r12 .rbp 3 rfl rfl
  obtain ⟨r54,c55⟩ := c54.incAt (j := 55) entry .rbp 3 rfl rfl
  exact ⟨r53.append (r54),c55⟩

def getChildTrace (base : Address) : List Access := [event base 57,
  event base 58,
  event base 59]

def getChildState (base : Address) (s : Cpu) :=
  let t58 := movePC s .rsi (s.regs.rbp) (sitePC base 58)
  let t59 := shifted t58 .rsi .shl (t58.regs.rsi <<< 5) (sitePC base 59)
  let t60 := addRegister t59 .rsi (t59.regs.r13) (sitePC base 60)
  t60

theorem getChild_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 57 s) :
    Replay initial.rip (continuation initial) s (getChildTrace initial.rip) (getChildState initial.rip s) ∧
      Cursor initial 60 (getChildState initial.rip s) := by
  let t58 := movePC s .rsi (s.regs.rbp) (sitePC initial.rip 58)
  let t59 := shifted t58 .rsi .shl (t58.regs.rsi <<< 5) (sitePC initial.rip 59)
  obtain ⟨r57,c58⟩ := cur.moveAt (j := 58) entry .rsi .rbp 3 rfl rfl
  obtain ⟨r58,c59⟩ := c58.shlWord (j := 59) entry .rsi 4 rfl rfl
  obtain ⟨r59,c60⟩ := c59.addWord (j := 60) entry .rsi .r13 3 rfl rfl
  exact ⟨r57.append (r58.append (r59)),c60⟩

def childSpanTrace (base addr : Address) : List Access := [readEvent base 60 addr 8]

def childSpanState (base word : Address) (s : Cpu) :=
  let t61 := addRegister s .rbp word (sitePC base 61)
  t61

theorem childSpan_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 60 s)
    (location : s.regs.rsi + 24#64 = addr)
    (value : s.mem.readSize .q addr = word) :
    Replay initial.rip (continuation initial) s (childSpanTrace initial.rip addr) (childSpanState initial.rip word s) ∧
      Cursor initial 61 (childSpanState initial.rip word s) := by
  have found : s.regs.get .rsi + (24 : Address) = addr := location
  have wordAt : s.mem.readSize .q addr = word := value
  have path := cur.readWord (j := 61) entry .rbp .rsi 24 4 rfl rfl
  dsimp only at path
  rw [found,wordAt] at path
  obtain ⟨r60,c61⟩ := path
  exact ⟨r60,c61⟩

def repeatChildTrace (base : Address) : List Access := [event base 65]

def repeatChildState (base : Address) (s : Cpu) :=
  let t66 := s.setRip (sitePC base 55)
  t66

theorem repeatChild_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 65 s)
    (valid : canonical (sitePC initial.rip 55) = true) :
    Replay initial.rip (continuation initial) s (repeatChildTrace initial.rip) (repeatChildState initial.rip s) ∧
      Cursor initial 55 (repeatChildState initial.rip s) := by
  obtain ⟨r65,c66⟩ := cur.jumpAt (j := 55) entry 2 (-35) rfl rfl valid
  exact ⟨r65,c66⟩

def takeTotalBackTrace (base addr : Address) : List Access := [readEvent base 69 addr 8]

def takeTotalBackState (base word : Address) (s : Cpu) :=
  let t70 := movePC s .rax word (sitePC base 70)
  t70

theorem takeTotalBack_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 69 s)
    (location : s.regs.rsp + 0#64 = addr)
    (value : s.mem.readSize .q addr = word) :
    Replay initial.rip (continuation initial) s (takeTotalBackTrace initial.rip addr) (takeTotalBackState initial.rip word s) ∧
      Cursor initial 70 (takeTotalBackState initial.rip word s) := by
  have found : s.regs.get .rsp + (0 : Address) = addr := location
  have wordAt : s.mem.readSize .q addr = word := value
  have path := cur.loadAt (j := 70) entry .rax .rsp 0 4 rfl rfl
  dsimp only at path
  rw [found,wordAt] at path
  obtain ⟨r69,c70⟩ := path
  exact ⟨r69,c70⟩

def fiveTrace (base : Address) : List Access := [event base 70]

def fiveState (base : Address) (s : Cpu) :=
  let t71 := movePC s .rcx 5 (sitePC base 71)
  t71

theorem five_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 70 s) :
    Replay initial.rip (continuation initial) s (fiveTrace initial.rip) (fiveState initial.rip s) ∧
      Cursor initial 71 (fiveState initial.rip s) := by
  obtain ⟨r70,c71⟩ := cur.immAt (j := 71) entry .rcx 5 5 rfl rfl
  exact ⟨r70,c71⟩

def oneTrace (base : Address) : List Access := [event base 73]

def oneState (base : Address) (s : Cpu) :=
  let t74 := movePC s .rcx 1 (sitePC base 74)
  t74

theorem one_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 73 s) :
    Replay initial.rip (continuation initial) s (oneTrace initial.rip) (oneState initial.rip s) ∧
      Cursor initial 74 (oneState initial.rip s) := by
  obtain ⟨r73,c74⟩ := cur.immAt (j := 74) entry .rcx 1 5 rfl rfl
  exact ⟨r73,c74⟩

def afterEndTrace (base : Address) : List Access := [event base 86]

def afterEndState (base : Address) (s : Cpu) :=
  let t87 := s.setRip (sitePC base 90)
  t87

theorem afterEnd_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 86 s)
    (valid : canonical (sitePC initial.rip 90) = true) :
    Replay initial.rip (continuation initial) s (afterEndTrace initial.rip) (afterEndState initial.rip s) ∧
      Cursor initial 90 (afterEndState initial.rip s) := by
  obtain ⟨r86,c87⟩ := cur.jumpAt (j := 90) entry 2 (17) rfl rfl valid
  exact ⟨r86,c87⟩

def readNowTrace (base addr : Address) : List Access := [readEvent base 87 addr 8]

def readNowState (base word : Address) (s : Cpu) :=
  let t88 := movePC s .rax word (sitePC base 88)
  t88

theorem readNow_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 87 s)
    (location : s.regs.r15 + 24#64 = addr)
    (value : s.mem.readSize .q addr = word) :
    Replay initial.rip (continuation initial) s (readNowTrace initial.rip addr) (readNowState initial.rip word s) ∧
      Cursor initial 88 (readNowState initial.rip word s) := by
  have found : s.regs.get .r15 + (24 : Address) = addr := location
  have wordAt : s.mem.readSize .q addr = word := value
  have path := cur.loadAt (j := 88) entry .rax .r15 24 4 rfl rfl
  dsimp only at path
  rw [found,wordAt] at path
  obtain ⟨r87,c88⟩ := path
  exact ⟨r87,c88⟩

def addSecondTrace (base : Address) : List Access := [event base 88]

def addSecondState (base : Address) (s : Cpu) :=
  let t89 := addRegister s .rax 1000 (sitePC base 89)
  t89

theorem addSecond_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 88 s) :
    Replay initial.rip (continuation initial) s (addSecondTrace initial.rip) (addSecondState initial.rip s) ∧
      Cursor initial 89 (addSecondState initial.rip s) := by
  obtain ⟨r88,c89⟩ := cur.addAt (j := 89) entry .rax 1000 6 rfl rfl
  exact ⟨r88,c89⟩

def extendDeadlineTrace (base addr : Address) : List Access := [writeEvent base 89 addr]

def extendDeadlineState (base addr word : Address) (s : Cpu) :=
  let t90 := putWord s (sitePC base 90) addr word
  t90

theorem extendDeadline_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 89 s)
    (location : s.regs.rbx + 128#64 = addr)
    (value : s.regs.rax = word)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.rip (continuation initial) s (extendDeadlineTrace initial.rip addr) (extendDeadlineState initial.rip addr word s) ∧
      Cursor initial 90 (extendDeadlineState initial.rip addr word s) := by
  obtain ⟨r89,c90⟩ := cur.store (j := 90) entry .rbx 128 addr word 7 location (Or.inr ⟨.rax,rfl,value⟩) rfl sep
  exact ⟨r89,c90⟩

end Discv5.OnNodes.X86_64
