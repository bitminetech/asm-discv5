import Proofs.Discv5OnPongX86_64InputTests
namespace Discv5.OnPong.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def takeSeqTrace (base : Address) : List Access := [event base 17]

def takeSeqState (base : Address) (s : Cpu) :=
  let t18 := movePC s .rbp (s.regs.rax) (sitePC base 18)
  t18

theorem takeSeq_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 17 s) :
    Replay initial.rip (continuation initial) s (takeSeqTrace initial.rip) (takeSeqState initial.rip s) ∧
      Cursor initial 18 (takeSeqState initial.rip s) := by
  obtain ⟨r17,c18⟩ := cur.moveAt (j := 18) entry .rbp .rax 3 rfl rfl
  exact ⟨r17,c18⟩

def takeRequestTrace (base : Address) : List Access := [event base 28]

def takeRequestState (base : Address) (s : Cpu) :=
  let t29 := movePC s .rbx (s.regs.rax) (sitePC base 29)
  t29

theorem takeRequest_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 28 s) :
    Replay initial.rip (continuation initial) s (takeRequestTrace initial.rip) (takeRequestState initial.rip s) ∧
      Cursor initial 29 (takeRequestState initial.rip s) := by
  obtain ⟨r28,c29⟩ := cur.moveAt (j := 29) entry .rbx .rax 3 rfl rfl
  exact ⟨r28,c29⟩

def readKindTrace (base : Address) : List Access := [event base 34]

def readKindState (base : Address) (s : Cpu) :=
  let t35 := movePC s .r13 (s.regs.rax) (sitePC base 35)
  t35

theorem readKind_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 34 s) :
    Replay initial.rip (continuation initial) s (readKindTrace initial.rip) (readKindState initial.rip s) ∧
      Cursor initial 35 (readKindState initial.rip s) := by
  obtain ⟨r34,c35⟩ := cur.moveAt (j := 35) entry .r13 .rax 3 rfl rfl
  exact ⟨r34,c35⟩

def readSizeIPTrace (base addr : Address) : List Access := [readEvent base 37 addr 8]

def readSizeIPState (base word : Address) (s : Cpu) :=
  let t38 := movePC s .r14 word (sitePC base 38)
  t38

theorem readSizeIP_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 37 s)
    (location : s.regs.r13 + 16#64 = addr)
    (value : s.mem.readSize .q addr = word) :
    Replay initial.rip (continuation initial) s (readSizeIPTrace initial.rip addr) (readSizeIPState initial.rip word s) ∧
      Cursor initial 38 (readSizeIPState initial.rip word s) := by
  have found : s.regs.get .r13 + (16 : Address) = addr := location
  have wordAt : s.mem.readSize .q addr = word := value
  have path := cur.loadAt (j := 38) entry .r14 .r13 16 4 rfl rfl
  dsimp only at path
  rw [found,wordAt] at path
  obtain ⟨r37,c38⟩ := path
  exact ⟨r37,c38⟩

def takePortTrace (base addr : Address) : List Access := [writeEvent base 52 addr]

def takePortState (base addr word : Address) (s : Cpu) :=
  let t53 := putWord s (sitePC base 53) addr word
  t53

theorem takePort_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 52 s)
    (location : s.regs.rsp + 0#64 = addr)
    (value : s.regs.rax = word)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.rip (continuation initial) s (takePortTrace initial.rip addr) (takePortState initial.rip addr word s) ∧
      Cursor initial 53 (takePortState initial.rip addr word s) := by
  obtain ⟨r52,c53⟩ := cur.store (j := 53) entry .rsp 0 addr word 4 location (Or.inr ⟨.rax,rfl,value⟩) rfl sep
  exact ⟨r52,c53⟩

def takeActionTrace (base addr : Address) : List Access := [event base 59,
  readEvent base 60 addr 8]

def takeActionState (base word : Address) (s : Cpu) :=
  let t60 := movePC s .r12 (s.regs.rax) (sitePC base 60)
  let t61 := movePC t60 .rax word (sitePC base 61)
  t61

theorem takeAction_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 59 s)
    (location : s.regs.rsp + 0#64 = addr)
    (value : s.mem.readSize .q addr = word) :
    Replay initial.rip (continuation initial) s (takeActionTrace initial.rip addr) (takeActionState initial.rip word s) ∧
      Cursor initial 61 (takeActionState initial.rip word s) := by
  let t60 := movePC s .r12 (s.regs.rax) (sitePC initial.rip 60)
  obtain ⟨r59,c60⟩ := cur.moveAt (j := 60) entry .r12 .rax 3 rfl rfl
  change Cursor initial 60 t60 at c60
  have found : t60.regs.get .rsp + (0 : Address) = addr := location
  have wordAt : t60.mem.readSize .q addr = word := value
  have path := c60.loadAt (j := 61) entry .rax .rsp 0 4 rfl rfl
  dsimp only at path
  rw [found,wordAt] at path
  obtain ⟨r60,c61⟩ := path
  exact ⟨r59.append (r60),c61⟩

def portWriteTrace (base addr : Address) : List Access := [writeEvent base 61 addr]

def portWriteState (base addr word : Address) (s : Cpu) :=
  let t62 := putWord s (sitePC base 62) addr word
  t62

theorem portWrite_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 61 s)
    (location : s.regs.r12 + 16#64 = addr)
    (value : s.regs.rax = word)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.rip (continuation initial) s (portWriteTrace initial.rip addr) (portWriteState initial.rip addr word s) ∧
      Cursor initial 62 (portWriteState initial.rip addr word s) := by
  obtain ⟨r61,c62⟩ := cur.store (j := 62) entry .r12 16 addr word 5 location (Or.inr ⟨.rax,rfl,value⟩) rfl sep
  exact ⟨r61,c62⟩

def versionsTrace (base : Address) : List Access := [event base 62,
  event base 63]

def versionsState (base : Address) (s : Cpu) :=
  let t63 := movePC s .rax 4 (sitePC base 63)
  let t64 := movePC t63 .rcx 6 (sitePC base 64)
  t64

theorem versions_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 62 s) :
    Replay initial.rip (continuation initial) s (versionsTrace initial.rip) (versionsState initial.rip s) ∧
      Cursor initial 64 (versionsState initial.rip s) := by
  let t63 := movePC s .rax 4 (sitePC initial.rip 63)
  obtain ⟨r62,c63⟩ := cur.immAt (j := 63) entry .rax 4 5 rfl rfl
  obtain ⟨r63,c64⟩ := c63.immAt (j := 64) entry .rcx 6 5 rfl rfl
  exact ⟨r62.append (r63),c64⟩

def versionWriteTrace (base addr : Address) : List Access := [writeEvent base 66 addr]

def versionWriteState (base addr word : Address) (s : Cpu) :=
  let t67 := putWord s (sitePC base 67) addr word
  t67

theorem versionWrite_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 66 s)
    (location : s.regs.r12 + 24#64 = addr)
    (value : s.regs.rax = word)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.rip (continuation initial) s (versionWriteTrace initial.rip addr) (versionWriteState initial.rip addr word s) ∧
      Cursor initial 67 (versionWriteState initial.rip addr word s) := by
  obtain ⟨r66,c67⟩ := cur.store (j := 67) entry .r12 24 addr word 5 location (Or.inr ⟨.rax,rfl,value⟩) rfl sep
  exact ⟨r66,c67⟩

def selectPeerTrace (base : Address) : List Access := [event base 85]

def selectPeerState (base : Address) (s : Cpu) :=
  let t86 := movePC s .r12 (s.regs.rax) (sitePC base 86)
  t86

theorem selectPeer_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 85 s) :
    Replay initial.rip (continuation initial) s (selectPeerTrace initial.rip) (selectPeerState initial.rip s) ∧
      Cursor initial 86 (selectPeerState initial.rip s) := by
  obtain ⟨r85,c86⟩ := cur.moveAt (j := 86) entry .r12 .rax 3 rfl rfl
  exact ⟨r85,c86⟩

end Discv5.OnPong.X86_64
