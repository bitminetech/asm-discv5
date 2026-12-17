import Proofs.Discv5OnNodesARM64Cells
namespace Discv5.OnNodes.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def selectRequestTrace (base : Address) : List Access := [mark base 35,
  mark base 36]

def selectRequestState (base : Address) (s : State) :=
  let t36 := update s 19 (s.readReg64 (.gpr 0)) (sitePC base 36)
  let t37 := update t36 23 (0) (sitePC base 37)
  t37

theorem selectRequest_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 35 s) :
    Replay initial.pc (continuation initial) s (selectRequestTrace initial.pc) (selectRequestState initial.pc s) ∧
      Cursor initial 37 (selectRequestState initial.pc s) := by
  let t36 := update s 19 (s.readReg64 (.gpr 0)) (sitePC initial.pc 36)
  obtain ⟨r35,c36⟩ := cur.reg (j := 36) entry 19 (s.readReg64 (.gpr 0))
    (move_gpr initial.pc s (.gpr 19) (.gpr 0)) rfl rfl
  obtain ⟨r36,c37⟩ := c36.reg (j := 37) entry 23 (0)
    (rfl) rfl rfl
  exact ⟨r35.append (r36),c37⟩

def activeLookupTrace (base addr : Address) : List Access := [⟨sitePC base 50,some (addr,8),none⟩]

def activeLookupState (base word : Address) (s : State) :=
  let t51 := update s 9 word (sitePC base 51)
  t51

theorem activeLookup_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 50 s)
    (location : s.readReg64 (.gpr 23) + 32#64 = addr)
    (value : s.mem.read64 addr = word)
    (grant : s.mem.canRead addr 8 = true) :
    Replay initial.pc (continuation initial) s (activeLookupTrace initial.pc addr) (activeLookupState initial.pc word s) ∧
      Cursor initial 51 (activeLookupState initial.pc word s) := by
  obtain ⟨r50,c51⟩ := cur.load (j := 51) entry 9 23 32 addr word  (by decide) location value rfl rfl grant
  exact ⟨r50,c51⟩

def makeHeaderTrace (base : Address) : List Access := [mark base 53,
  mark base 54]

def makeHeaderState (base : Address) (s : State) :=
  let t54 := update s 22 (23776) (sitePC base 54)
  let t55 := update t54 22 (t54.readReg64 (.gpr 28) + t54.readReg64 (.gpr 22)) (sitePC base 55)
  t55

theorem makeHeader_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 53 s) :
    Replay initial.pc (continuation initial) s (makeHeaderTrace initial.pc) (makeHeaderState initial.pc s) ∧
      Cursor initial 55 (makeHeaderState initial.pc s) := by
  let t54 := update s 22 (23776) (sitePC initial.pc 54)
  obtain ⟨r53,c54⟩ := cur.reg (j := 54) entry 22 (23776)
    (rfl) rfl rfl
  obtain ⟨r54,c55⟩ := c54.reg (j := 55) entry 22 (t54.readReg64 (.gpr 28) + t54.readReg64 (.gpr 22))
    (Discv5.Action.ARM64.add_gpr initial.pc t54 (.gpr 22) (.gpr 28) (.gpr 22)) rfl rfl
  exact ⟨r53.append (r54),c55⟩

def readOffsetTrace (base addr : Address) : List Access := [⟨sitePC base 55,some (addr,8),none⟩]

def readOffsetState (base word : Address) (s : State) :=
  let t56 := update s 9 word (sitePC base 56)
  t56

theorem readOffset_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 55 s)
    (location : s.readReg64 (.gpr 22) + 8#64 = addr)
    (value : s.mem.read64 addr = word)
    (grant : s.mem.canRead addr 8 = true) :
    Replay initial.pc (continuation initial) s (readOffsetTrace initial.pc addr) (readOffsetState initial.pc word s) ∧
      Cursor initial 56 (readOffsetState initial.pc word s) := by
  obtain ⟨r55,c56⟩ := cur.load (j := 56) entry 9 22 8 addr word  (by decide) location value rfl rfl grant
  exact ⟨r55,c56⟩

def originTrace (base : Address) : List Access := [mark base 56,
  mark base 57]

def originState (base : Address) (s : State) :=
  let t57 := update s 22 (s.readReg64 (.gpr 22) + s.readReg64 (.gpr 9)) (sitePC base 57)
  let t58 := update t57 20 (t57.readReg64 (.gpr 24) - t57.readReg64 (.gpr 22)) (sitePC base 58)
  t58

theorem origin_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 56 s) :
    Replay initial.pc (continuation initial) s (originTrace initial.pc) (originState initial.pc s) ∧
      Cursor initial 58 (originState initial.pc s) := by
  let t57 := update s 22 (s.readReg64 (.gpr 22) + s.readReg64 (.gpr 9)) (sitePC initial.pc 57)
  obtain ⟨r56,c57⟩ := cur.reg (j := 57) entry 22 (s.readReg64 (.gpr 22) + s.readReg64 (.gpr 9))
    (Discv5.Action.ARM64.add_gpr initial.pc s (.gpr 22) (.gpr 22) (.gpr 9)) rfl rfl
  obtain ⟨r57,c58⟩ := c57.reg (j := 58) entry 20 (t57.readReg64 (.gpr 24) - t57.readReg64 (.gpr 22))
    (Discv5.Action.ARM64.sub_gpr initial.pc t57 (.gpr 20) (.gpr 24) (.gpr 22)) rfl rfl
  exact ⟨r56.append (r57),c58⟩

def readSpanTrace (base addr : Address) : List Access := [⟨sitePC base 59,some (addr,8),none⟩]

def readSpanState (base word : Address) (s : State) :=
  let t60 := update s 21 word (sitePC base 60)
  t60

theorem readSpan_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 59 s)
    (location : s.readReg64 (.gpr 24) + 24#64 = addr)
    (value : s.mem.read64 addr = word)
    (grant : s.mem.canRead addr 8 = true) :
    Replay initial.pc (continuation initial) s (readSpanTrace initial.pc addr) (readSpanState initial.pc word s) ∧
      Cursor initial 60 (readSpanState initial.pc word s) := by
  obtain ⟨r59,c60⟩ := cur.load (j := 60) entry 21 24 24 addr word  (by decide) location value rfl rfl grant
  exact ⟨r59,c60⟩

def getLimitTrace (base : Address) : List Access := [mark base 60,
  mark base 61]

def getLimitState (base : Address) (s : State) :=
  let t61 := update s 21 (s.readReg64 (.gpr 20) + s.readReg64 (.gpr 21)) (sitePC base 61)
  let t62 := update t61 20 (t61.readReg64 (.gpr 20) + 1) (sitePC base 62)
  t62

theorem getLimit_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 60 s) :
    Replay initial.pc (continuation initial) s (getLimitTrace initial.pc) (getLimitState initial.pc s) ∧
      Cursor initial 62 (getLimitState initial.pc s) := by
  let t61 := update s 21 (s.readReg64 (.gpr 20) + s.readReg64 (.gpr 21)) (sitePC initial.pc 61)
  obtain ⟨r60,c61⟩ := cur.reg (j := 61) entry 21 (s.readReg64 (.gpr 20) + s.readReg64 (.gpr 21))
    (Discv5.Action.ARM64.add_gpr initial.pc s (.gpr 21) (.gpr 20) (.gpr 21)) rfl rfl
  obtain ⟨r61,c62⟩ := c61.reg (j := 62) entry 20 (t61.readReg64 (.gpr 20) + 1)
    (add_imm initial.pc t61 (.gpr 20) (.gpr 20) 1) rfl rfl
  exact ⟨r60.append (r61),c62⟩

def childSpanTrace (base addr : Address) : List Access := [⟨sitePC base 65,some (addr,8),none⟩,
  mark base 66]

def childSpanState (base word : Address) (s : State) :=
  let t66 := update s 9 word (sitePC base 66)
  let t67 := update t66 20 (t66.readReg64 (.gpr 20) + t66.readReg64 (.gpr 9)) (sitePC base 67)
  t67

theorem childSpan_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 65 s)
    (location : s.readReg64 (.gpr 24) + 24#64 = addr)
    (value : s.mem.read64 addr = word)
    (grant : s.mem.canRead addr 8 = true) :
    Replay initial.pc (continuation initial) s (childSpanTrace initial.pc addr) (childSpanState initial.pc word s) ∧
      Cursor initial 67 (childSpanState initial.pc word s) := by
  let t66 := update s 9 word (sitePC initial.pc 66)
  obtain ⟨r65,c66⟩ := cur.load (j := 66) entry 9 24 24 addr word  (by decide) location value rfl rfl grant
  obtain ⟨r66,c67⟩ := c66.reg (j := 67) entry 20 (t66.readReg64 (.gpr 20) + t66.readReg64 (.gpr 9))
    (Discv5.Action.ARM64.add_gpr initial.pc t66 (.gpr 20) (.gpr 20) (.gpr 9)) rfl rfl
  exact ⟨r65.append (r66),c67⟩

def repeatChildTrace (base : Address) : List Access := [mark base 88]

def repeatChildState (base : Address) (s : State) :=
  let t73 := s.setPC (sitePC base 62)
  t73

theorem repeatChild_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 88 s) :
    Replay initial.pc (continuation initial) s (repeatChildTrace initial.pc) (repeatChildState initial.pc s) ∧
      Cursor initial 62 (repeatChildState initial.pc s) := by
  obtain ⟨r72,c73⟩ := cur.jumpAt (j := 62) entry (-104) rfl rfl
  exact ⟨r72,c73⟩

def fiveTrace (base : Address) : List Access := [mark base 91]

def fiveState (base : Address) (s : State) :=
  let t76 := update s 9 (5) (sitePC base 92)
  t76

theorem five_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 91 s) :
    Replay initial.pc (continuation initial) s (fiveTrace initial.pc) (fiveState initial.pc s) ∧
      Cursor initial 92 (fiveState initial.pc s) := by
  obtain ⟨r75,c76⟩ := cur.reg (j := 92) entry 9 (5)
    (rfl) rfl rfl
  exact ⟨r75,c76⟩

def oneTrace (base : Address) : List Access := [mark base 94]

def oneState (base : Address) (s : State) :=
  let t79 := update s 10 (1) (sitePC base 95)
  t79

theorem one_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 94 s) :
    Replay initial.pc (continuation initial) s (oneTrace initial.pc) (oneState initial.pc s) ∧
      Cursor initial 95 (oneState initial.pc s) := by
  obtain ⟨r78,c79⟩ := cur.reg (j := 95) entry 10 (1)
    (rfl) rfl rfl
  exact ⟨r78,c79⟩

def afterEndTrace (base : Address) : List Access := [mark base 107]

def afterEndState (base : Address) (s : State) :=
  let t92 := s.setPC (sitePC base 111)
  t92

theorem afterEnd_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 107 s) :
    Replay initial.pc (continuation initial) s (afterEndTrace initial.pc) (afterEndState initial.pc s) ∧
      Cursor initial 111 (afterEndState initial.pc s) := by
  obtain ⟨r91,c92⟩ := cur.jumpAt (j := 111) entry (16) rfl rfl
  exact ⟨r91,c92⟩

def readNowTrace (base addr : Address) : List Access := [⟨sitePC base 108,some (addr,8),none⟩]

def readNowState (base word : Address) (s : State) :=
  let t93 := update s 9 word (sitePC base 109)
  t93

theorem readNow_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 108 s)
    (location : s.readReg64 (.gpr 28) + 24#64 = addr)
    (value : s.mem.read64 addr = word)
    (grant : s.mem.canRead addr 8 = true) :
    Replay initial.pc (continuation initial) s (readNowTrace initial.pc addr) (readNowState initial.pc word s) ∧
      Cursor initial 109 (readNowState initial.pc word s) := by
  obtain ⟨r92,c93⟩ := cur.load (j := 109) entry 9 28 24 addr word  (by decide) location value rfl rfl grant
  exact ⟨r92,c93⟩

def addSecondTrace (base : Address) : List Access := [mark base 109]

def addSecondState (base : Address) (s : State) :=
  let t94 := update s 9 (s.readReg64 (.gpr 9) + 1000) (sitePC base 110)
  t94

theorem addSecond_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 109 s) :
    Replay initial.pc (continuation initial) s (addSecondTrace initial.pc) (addSecondState initial.pc s) ∧
      Cursor initial 110 (addSecondState initial.pc s) := by
  obtain ⟨r93,c94⟩ := cur.reg (j := 110) entry 9 (s.readReg64 (.gpr 9) + 1000)
    (add_imm initial.pc s (.gpr 9) (.gpr 9) 1000) rfl rfl
  exact ⟨r93,c94⟩

def extendDeadlineTrace (base addr : Address) : List Access := [⟨sitePC base 110,none,some (addr,8)⟩]

def extendDeadlineState (base addr word : Address) (s : State) :=
  let t95 := putWord s (sitePC base 111) addr word
  t95

theorem extendDeadline_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 110 s)
    (location : s.readReg64 (.gpr 19) + 128#64 = addr)
    (value : s.readReg64 (.gpr 9) = word)
    (grant : s.mem.canWrite addr 8 = true)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.pc (continuation initial) s (extendDeadlineTrace initial.pc addr) (extendDeadlineState initial.pc addr word s) ∧
      Cursor initial 111 (extendDeadlineState initial.pc addr word s) := by
  obtain ⟨r94,c95⟩ := cur.store (j := 111) entry 9 19 128 addr word location value rfl rfl grant sep
  exact ⟨r94,c95⟩

end Discv5.OnNodes.ARM64
