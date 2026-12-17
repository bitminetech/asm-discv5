import Proofs.Discv5OnPongARM64InputTests
namespace Discv5.OnPong.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def readSizeTrace (base addr : Address) : List Access := [⟨sitePC base 8,some (addr,8),none⟩]

def readSizeState (base word : Address) (s : State) :=
  let t9 := update s 9 word (sitePC base 9)
  t9

theorem readSize_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 8 s)
    (location : s.readReg64 (.gpr 28) + 72#64 = addr)
    (value : s.mem.read64 addr = word)
    (grant : s.mem.canRead addr 8 = true) :
    Replay initial.pc (continuation initial) s (readSizeTrace initial.pc addr) (readSizeState initial.pc word s) ∧
      Cursor initial 9 (readSizeState initial.pc word s) := by
  obtain ⟨r8,c9⟩ := cur.load (j := 9) entry 9 28 72 addr word  (by decide) location value rfl rfl grant
  exact ⟨r8,c9⟩

def takeSeqTrace (base : Address) : List Access := [mark base 17]

def takeSeqState (base : Address) (s : State) :=
  let t18 := update s 20 (s.readReg64 (.gpr 0)) (sitePC base 18)
  t18

theorem takeSeq_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 17 s) :
    Replay initial.pc (continuation initial) s (takeSeqTrace initial.pc) (takeSeqState initial.pc s) ∧
      Cursor initial 18 (takeSeqState initial.pc s) := by
  obtain ⟨r17,c18⟩ := cur.reg (j := 18) entry 20 (s.readReg64 (.gpr 0))
    (move_gpr initial.pc s (.gpr 20) (.gpr 0)) rfl rfl
  exact ⟨r17,c18⟩

def takeRequestTrace (base : Address) : List Access := [mark base 27]

def takeRequestState (base : Address) (s : State) :=
  let t28 := update s 19 (s.readReg64 (.gpr 0)) (sitePC base 28)
  t28

theorem takeRequest_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 27 s) :
    Replay initial.pc (continuation initial) s (takeRequestTrace initial.pc) (takeRequestState initial.pc s) ∧
      Cursor initial 28 (takeRequestState initial.pc s) := by
  obtain ⟨r27,c28⟩ := cur.reg (j := 28) entry 19 (s.readReg64 (.gpr 0))
    (move_gpr initial.pc s (.gpr 19) (.gpr 0)) rfl rfl
  exact ⟨r27,c28⟩

def readKindTrace (base addr : Address) : List Access := [mark base 32,
  ⟨sitePC base 33,some (addr,8),none⟩]

def readKindState (base word : Address) (s : State) :=
  let t33 := update s 23 (s.readReg64 (.gpr 0)) (sitePC base 33)
  let t34 := update t33 9 word (sitePC base 34)
  t34

theorem readKind_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 32 s)
    (location : s.readReg64 (.gpr 0) + 0#64 = addr)
    (value : s.mem.read64 addr = word)
    (grant : s.mem.canRead addr 8 = true) :
    Replay initial.pc (continuation initial) s (readKindTrace initial.pc addr) (readKindState initial.pc word s) ∧
      Cursor initial 34 (readKindState initial.pc word s) := by
  let t33 := update s 23 (s.readReg64 (.gpr 0)) (sitePC initial.pc 33)
  obtain ⟨r32,c33⟩ := cur.reg (j := 33) entry 23 (s.readReg64 (.gpr 0))
    (move_gpr initial.pc s (.gpr 23) (.gpr 0)) rfl rfl
  obtain ⟨r33,c34⟩ := c33.load (j := 34) entry 9 23 0 addr word  (by decide) location value rfl rfl grant
  exact ⟨r32.append (r33),c34⟩

def readSizeIPTrace (base addr : Address) : List Access := [⟨sitePC base 36,some (addr,8),none⟩]

def readSizeIPState (base word : Address) (s : State) :=
  let t37 := update s 24 word (sitePC base 37)
  t37

theorem readSizeIP_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 36 s)
    (location : s.readReg64 (.gpr 23) + 16#64 = addr)
    (value : s.mem.read64 addr = word)
    (grant : s.mem.canRead addr 8 = true) :
    Replay initial.pc (continuation initial) s (readSizeIPTrace initial.pc addr) (readSizeIPState initial.pc word s) ∧
      Cursor initial 37 (readSizeIPState initial.pc word s) := by
  obtain ⟨r36,c37⟩ := cur.load (j := 37) entry 24 23 16 addr word  (by decide) location value rfl rfl grant
  exact ⟨r36,c37⟩

def takePortTrace (base : Address) : List Access := [mark base 48]

def takePortState (base : Address) (s : State) :=
  let t49 := update s 25 (s.readReg64 (.gpr 0)) (sitePC base 49)
  t49

theorem takePort_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 48 s) :
    Replay initial.pc (continuation initial) s (takePortTrace initial.pc) (takePortState initial.pc s) ∧
      Cursor initial 49 (takePortState initial.pc s) := by
  obtain ⟨r48,c49⟩ := cur.reg (j := 49) entry 25 (s.readReg64 (.gpr 0))
    (move_gpr initial.pc s (.gpr 25) (.gpr 0)) rfl rfl
  exact ⟨r48,c49⟩

def takeActionTrace (base : Address) : List Access := [mark base 56]

def takeActionState (base : Address) (s : State) :=
  let t57 := update s 22 (s.readReg64 (.gpr 0)) (sitePC base 57)
  t57

theorem takeAction_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 56 s) :
    Replay initial.pc (continuation initial) s (takeActionTrace initial.pc) (takeActionState initial.pc s) ∧
      Cursor initial 57 (takeActionState initial.pc s) := by
  obtain ⟨r56,c57⟩ := cur.reg (j := 57) entry 22 (s.readReg64 (.gpr 0))
    (move_gpr initial.pc s (.gpr 22) (.gpr 0)) rfl rfl
  exact ⟨r56,c57⟩

def portWriteTrace (base addr : Address) : List Access := [⟨sitePC base 57,none,some (addr,8)⟩]

def portWriteState (base addr word : Address) (s : State) :=
  let t58 := putWord s (sitePC base 58) addr word
  t58

theorem portWrite_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 57 s)
    (location : s.readReg64 (.gpr 22) + 16#64 = addr)
    (value : s.readReg64 (.gpr 25) = word)
    (grant : s.mem.canWrite addr 8 = true)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.pc (continuation initial) s (portWriteTrace initial.pc addr) (portWriteState initial.pc addr word s) ∧
      Cursor initial 58 (portWriteState initial.pc addr word s) := by
  obtain ⟨r57,c58⟩ := cur.store (j := 58) entry 25 22 16 addr word location value rfl rfl grant sep
  exact ⟨r57,c58⟩

def versionsTrace (base : Address) : List Access := [mark base 58,
  mark base 59]

def versionsState (base : Address) (s : State) :=
  let t59 := update s 9 (4) (sitePC base 59)
  let t60 := update t59 10 (6) (sitePC base 60)
  t60

theorem versions_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 58 s) :
    Replay initial.pc (continuation initial) s (versionsTrace initial.pc) (versionsState initial.pc s) ∧
      Cursor initial 60 (versionsState initial.pc s) := by
  let t59 := update s 9 (4) (sitePC initial.pc 59)
  obtain ⟨r58,c59⟩ := cur.reg (j := 59) entry 9 (4)
    (rfl) rfl rfl
  obtain ⟨r59,c60⟩ := c59.reg (j := 60) entry 10 (6)
    (rfl) rfl rfl
  exact ⟨r58.append (r59),c60⟩

def versionWriteTrace (base addr : Address) : List Access := [⟨sitePC base 62,none,some (addr,8)⟩]

def versionWriteState (base addr word : Address) (s : State) :=
  let t63 := putWord s (sitePC base 63) addr word
  t63

theorem versionWrite_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 62 s)
    (location : s.readReg64 (.gpr 22) + 24#64 = addr)
    (value : s.readReg64 (.gpr 9) = word)
    (grant : s.mem.canWrite addr 8 = true)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.pc (continuation initial) s (versionWriteTrace initial.pc addr) (versionWriteState initial.pc addr word s) ∧
      Cursor initial 63 (versionWriteState initial.pc addr word s) := by
  obtain ⟨r62,c63⟩ := cur.store (j := 63) entry 9 22 24 addr word location value rfl rfl grant sep
  exact ⟨r62,c63⟩

def ipStartTrace (base : Address) : List Access := [mark base 63]

def ipStartState (base : Address) (s : State) :=
  let t64 := update s 0 (s.readReg64 (.gpr 22) + 32) (sitePC base 64)
  t64

theorem ipStart_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 63 s) :
    Replay initial.pc (continuation initial) s (ipStartTrace initial.pc) (ipStartState initial.pc s) ∧
      Cursor initial 64 (ipStartState initial.pc s) := by
  obtain ⟨r63,c64⟩ := cur.reg (j := 64) entry 0 (s.readReg64 (.gpr 22) + 32)
    (add_imm initial.pc s (.gpr 0) (.gpr 22) 32) rfl rfl
  exact ⟨r63,c64⟩

def readOffsetTrace (base addr : Address) : List Access := [⟨sitePC base 64,some (addr,8),none⟩]

def readOffsetState (base word : Address) (s : State) :=
  let t65 := update s 1 word (sitePC base 65)
  t65

theorem readOffset_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 64 s)
    (location : s.readReg64 (.gpr 23) + 8#64 = addr)
    (value : s.mem.read64 addr = word)
    (grant : s.mem.canRead addr 8 = true) :
    Replay initial.pc (continuation initial) s (readOffsetTrace initial.pc addr) (readOffsetState initial.pc word s) ∧
      Cursor initial 65 (readOffsetState initial.pc word s) := by
  obtain ⟨r64,c65⟩ := cur.load (j := 65) entry 1 23 8 addr word  (by decide) location value rfl rfl grant
  exact ⟨r64,c65⟩

def ipOriginTrace (base : Address) : List Access := [mark base 65,
  mark base 66,
  mark base 67]

def ipOriginState (base : Address) (s : State) :=
  let t66 := update s 17 (9408) (sitePC base 66)
  let t67 := update t66 1 (t66.readReg64 (.gpr 1) + t66.readReg64 (.gpr 17)) (sitePC base 67)
  let t68 := update t67 1 (t67.readReg64 (.gpr 1) + t67.readReg64 (.gpr 28)) (sitePC base 68)
  t68

theorem ipOrigin_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 65 s) :
    Replay initial.pc (continuation initial) s (ipOriginTrace initial.pc) (ipOriginState initial.pc s) ∧
      Cursor initial 68 (ipOriginState initial.pc s) := by
  let t66 := update s 17 (9408) (sitePC initial.pc 66)
  let t67 := update t66 1 (t66.readReg64 (.gpr 1) + t66.readReg64 (.gpr 17)) (sitePC initial.pc 67)
  obtain ⟨r65,c66⟩ := cur.reg (j := 66) entry 17 (9408)
    (rfl) rfl rfl
  obtain ⟨r66,c67⟩ := c66.reg (j := 67) entry 1 (t66.readReg64 (.gpr 1) + t66.readReg64 (.gpr 17))
    (Discv5.Action.ARM64.add_gpr initial.pc t66 (.gpr 1) (.gpr 1) (.gpr 17)) rfl rfl
  obtain ⟨r67,c68⟩ := c67.reg (j := 68) entry 1 (t67.readReg64 (.gpr 1) + t67.readReg64 (.gpr 28))
    (Discv5.Action.ARM64.add_gpr initial.pc t67 (.gpr 1) (.gpr 1) (.gpr 28)) rfl rfl
  exact ⟨r65.append (r66.append (r67)),c68⟩

def selectPeerTrace (base addr : Address) : List Access := [mark base 82,
  ⟨sitePC base 83,some (addr,8),none⟩]

def selectPeerState (base word : Address) (s : State) :=
  let t83 := update s 21 (s.readReg64 (.gpr 0)) (sitePC base 83)
  let t84 := update t83 9 word (sitePC base 84)
  t84

theorem selectPeer_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 82 s)
    (location : s.readReg64 (.gpr 0) + 112#64 = addr)
    (value : s.mem.read64 addr = word)
    (grant : s.mem.canRead addr 8 = true) :
    Replay initial.pc (continuation initial) s (selectPeerTrace initial.pc addr) (selectPeerState initial.pc word s) ∧
      Cursor initial 84 (selectPeerState initial.pc word s) := by
  let t83 := update s 21 (s.readReg64 (.gpr 0)) (sitePC initial.pc 83)
  obtain ⟨r82,c83⟩ := cur.reg (j := 83) entry 21 (s.readReg64 (.gpr 0))
    (move_gpr initial.pc s (.gpr 21) (.gpr 0)) rfl rfl
  obtain ⟨r83,c84⟩ := c83.load (j := 84) entry 9 21 112 addr word  (by decide) location value rfl rfl grant
  exact ⟨r82.append (r83),c84⟩

end Discv5.OnPong.ARM64
