import Proofs.Discv5TimersX86_64ByteSteps
namespace Discv5.Timers.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.ChallengeFind.X86_64 (relative)

def vacantJump (v : BitVec 8) := (v == 0#8)
def vacantTarget (v : BitVec 8) : Site := if vacantJump v then 22 else 14

private theorem vacantTest : ∀ v : BitVec 8,
    ((v.setWidth 64 - 0#64) &&& 255#64 &&& 255#64 == 0#64) = (v == 0#8) := by
  decide +kernel

def vacantTrace (base slot : Address) := [readEvent base 12 (slot+124) 1,event base 13]

def vacantState (base : Address) (v : BitVec 8) (s : Cpu) :=
  {s with flags := Flags.sub .b (v.setWidth 64) 0 s.flags, rip := sitePC base (vacantTarget v)}

theorem vacant_run {initial s : Cpu} {slot : Address} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 12 s) (arg : s.regs.rbp = slot) (word : s.mem.read (slot+124) = v)
    (valid : canonical (sitePC initial.rip 22) = true) :
    Replay initial.rip (continuation initial) s (vacantTrace initial.rip slot) (vacantState initial.rip v s) ∧
      Cursor initial (vacantTarget v) (vacantState initial.rip v s) := by
  let t : Cpu := {s with flags := Flags.sub .b (v.setWidth 64) 0 s.flags, rip := sitePC initial.rip 13}
  have op : instructionAt 12 = ⟨.bin .cmp .b (.mem (relative .rbp 124)) (.imm 0),4⟩ := rfl
  have addr : s.regs.get .rbp = slot := arg
  have value : s.mem.readSize .b (slot+124) = v.setWidth 64 := by
    change ((0#64 <<< 8) ||| (s.mem.read (slot+124)).setWidth 64) = _
    rw [word]
    simp
  have effect : step (instructionAt 12) s = t := by
    rw [op, step_cmp_mem_imm .b _ 0 cur.live rfl, relative_addr,addr,value,cur.pc,site_add _ 12 13 _ rfl]
    rfl
  have obs : observe s (instructionAt 12) = readEvent initial.rip 12 (slot+124) 1 := by
    unfold readEvent
    rw [op]
    simp only [observe, Discv5.NodeAdd.X86_64.observe, relative_addr,addr,cur.pc,Size.bytes]
  have a := cur.instruction entry effect obs
  have ct : Cursor initial 13 t := ⟨rfl,cur.live,cur.image⟩
  have z : t.flags.zf = (v == 0#8) := vacantTest v
  have pick : Cc.e.eval t.flags = vacantJump v := z
  have path := ct.selectAt (yes := 22) (no := 14) entry 2 .e 32 (vacantJump v) rfl pick rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

def forPeerJump (v : BitVec 8) := !(v == 1#8)
def forPeerTarget (v : BitVec 8) : Site := if forPeerJump v then 44 else 34

private theorem forPeerTest : ∀ v : BitVec 8,
    ((v.setWidth 64 - 1#64) &&& 255#64 &&& 255#64 == 0#64) = (v == 1#8) := by
  decide +kernel

def forPeerTrace (base slot : Address) := [readEvent base 32 (slot+104) 1,event base 33]

def forPeerState (base : Address) (v : BitVec 8) (s : Cpu) :=
  {s with flags := Flags.sub .b (v.setWidth 64) 1 s.flags, rip := sitePC base (forPeerTarget v)}

theorem forPeer_run {initial s : Cpu} {slot : Address} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 32 s) (arg : s.regs.rbp = slot) (word : s.mem.read (slot+104) = v)
    (valid : canonical (sitePC initial.rip 44) = true) :
    Replay initial.rip (continuation initial) s (forPeerTrace initial.rip slot) (forPeerState initial.rip v s) ∧
      Cursor initial (forPeerTarget v) (forPeerState initial.rip v s) := by
  let t : Cpu := {s with flags := Flags.sub .b (v.setWidth 64) 1 s.flags, rip := sitePC initial.rip 33}
  have op : instructionAt 32 = ⟨.bin .cmp .b (.mem (relative .rbp 104)) (.imm 1),4⟩ := rfl
  have addr : s.regs.get .rbp = slot := arg
  have value : s.mem.readSize .b (slot+104) = v.setWidth 64 := by
    change ((0#64 <<< 8) ||| (s.mem.read (slot+104)).setWidth 64) = _
    rw [word]
    simp
  have effect : step (instructionAt 32) s = t := by
    rw [op, step_cmp_mem_imm .b _ 1 cur.live rfl, relative_addr,addr,value,cur.pc,site_add _ 32 33 _ rfl]
    rfl
  have obs : observe s (instructionAt 32) = readEvent initial.rip 32 (slot+104) 1 := by
    unfold readEvent
    rw [op]
    simp only [observe, Discv5.NodeAdd.X86_64.observe, relative_addr,addr,cur.pc,Size.bytes]
  have a := cur.instruction entry effect obs
  have ct : Cursor initial 33 t := ⟨rfl,cur.live,cur.image⟩
  have z : t.flags.zf = (v == 1#8) := forPeerTest v
  have pick : Cc.ne.eval t.flags = forPeerJump v := congrArg Bool.not z
  have path := ct.selectAt (yes := 44) (no := 34) entry 2 .ne 35 (forPeerJump v) rfl pick rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

def isPendingJump (v : BitVec 8) := !(v == 0#8)
def isPendingTarget (v : BitVec 8) : Site := if isPendingJump v then 44 else 36

private theorem isPendingTest : ∀ v : BitVec 8,
    ((v.setWidth 64 - 0#64) &&& 255#64 &&& 255#64 == 0#64) = (v == 0#8) := by
  decide +kernel

def isPendingTrace (base slot : Address) := [readEvent base 34 (slot+108) 1,event base 35]

def isPendingState (base : Address) (v : BitVec 8) (s : Cpu) :=
  {s with flags := Flags.sub .b (v.setWidth 64) 0 s.flags, rip := sitePC base (isPendingTarget v)}

theorem isPending_run {initial s : Cpu} {slot : Address} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 34 s) (arg : s.regs.rbp = slot) (word : s.mem.read (slot+108) = v)
    (valid : canonical (sitePC initial.rip 44) = true) :
    Replay initial.rip (continuation initial) s (isPendingTrace initial.rip slot) (isPendingState initial.rip v s) ∧
      Cursor initial (isPendingTarget v) (isPendingState initial.rip v s) := by
  let t : Cpu := {s with flags := Flags.sub .b (v.setWidth 64) 0 s.flags, rip := sitePC initial.rip 35}
  have op : instructionAt 34 = ⟨.bin .cmp .b (.mem (relative .rbp 108)) (.imm 0),4⟩ := rfl
  have addr : s.regs.get .rbp = slot := arg
  have value : s.mem.readSize .b (slot+108) = v.setWidth 64 := by
    change ((0#64 <<< 8) ||| (s.mem.read (slot+108)).setWidth 64) = _
    rw [word]
    simp
  have effect : step (instructionAt 34) s = t := by
    rw [op, step_cmp_mem_imm .b _ 0 cur.live rfl, relative_addr,addr,value,cur.pc,site_add _ 34 35 _ rfl]
    rfl
  have obs : observe s (instructionAt 34) = readEvent initial.rip 34 (slot+108) 1 := by
    unfold readEvent
    rw [op]
    simp only [observe, Discv5.NodeAdd.X86_64.observe, relative_addr,addr,cur.pc,Size.bytes]
  have a := cur.instruction entry effect obs
  have ct : Cursor initial 35 t := ⟨rfl,cur.live,cur.image⟩
  have z : t.flags.zf = (v == 0#8) := isPendingTest v
  have pick : Cc.ne.eval t.flags = isPendingJump v := congrArg Bool.not z
  have path := ct.selectAt (yes := 44) (no := 36) entry 2 .ne 29 (isPendingJump v) rfl pick rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

end Discv5.Timers.X86_64
