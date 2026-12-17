import Proofs.Discv5RequestEndX86_64Reads

namespace Discv5.RequestEnd.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def checkPeerJump (v : BitVec 8) := !(v == 2#8)
def checkPeerTarget (v : BitVec 8) : Site := if checkPeerJump v then 39 else 14
def checkPeerTrace (base : Address) : List Access := [event base 12,event base 13]

def checkPeerFlags (v : BitVec 8) (s : Cpu) :=
  Flags.sub .d (Value.trunc .d (v.zeroExtend 64)) (Value.trunc .d 2) s.flags

private theorem checkPeerTest : ∀ v : BitVec 8,
    (((v.setWidth 64 &&& 4294967295#64) - 2#64) &&& 4294967295#64 &&& 4294967295#64 == 0#64) =
      (v == 2#8) := by
  decide +kernel

def checkPeerState (base : Address) (v : BitVec 8) (s : Cpu) :=
  {s with flags := checkPeerFlags v s, rip := sitePC base (checkPeerTarget v)}

theorem checkPeer_run {initial s : Cpu} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 12 s) (arg : s.regs.r12 = v.zeroExtend 64)
    (valid : canonical (sitePC initial.rip 39) = true) :
    Replay initial.rip (continuation initial) s (checkPeerTrace initial.rip) (checkPeerState initial.rip v s) ∧
      Cursor initial (checkPeerTarget v) (checkPeerState initial.rip v s) := by
  let u : Cpu := {s with flags := checkPeerFlags v s, rip := sitePC initial.rip 13}
  have op : instructionAt 12 = ⟨.bin .cmp .d (.reg .r12) (.imm 2),4⟩ := rfl
  have cmp : step (instructionAt 12) s = u := by
    rw [op,step_cmp_reg_imm .d .r12 2 cur.live,cur.pc,site_add _ 12 13 _ rfl]
    simp [Cpu.getReg,Regs.get,arg,u,checkPeerFlags]
  have obs : observe s (instructionAt 12) = event initial.rip 12 := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p,4,none,none⟩ : Access)) cur.pc
  have ct : Cursor initial 13 u := ⟨rfl,cur.live,cur.image⟩
  have z : u.flags.zf = (v == 2#8) := checkPeerTest v
  have pick : Cc.ne.eval u.flags = checkPeerJump v := congrArg Bool.not z
  have path := ct.selectAt (yes := 39) (no := 14) entry 2 .ne 95 (checkPeerJump v) rfl pick rfl rfl valid
  exact ⟨(cur.instruction entry cmp obs).append path.1,path.2⟩

def lookupJump (v : BitVec 8) := !(v == 1#8)
def lookupTarget (v : BitVec 8) : Site := if lookupJump v then 60 else 41
def lookupTrace (base : Address) : List Access := [event base 39,event base 40]

def lookupFlags (v : BitVec 8) (s : Cpu) :=
  Flags.sub .d (Value.trunc .d (v.zeroExtend 64)) (Value.trunc .d 1) s.flags

private theorem lookupTest : ∀ v : BitVec 8,
    (((v.setWidth 64 &&& 4294967295#64) - 1#64) &&& 4294967295#64 &&& 4294967295#64 == 0#64) =
      (v == 1#8) := by
  decide +kernel

def lookupState (base : Address) (v : BitVec 8) (s : Cpu) :=
  {s with flags := lookupFlags v s, rip := sitePC base (lookupTarget v)}

theorem lookup_run {initial s : Cpu} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 39 s) (arg : s.regs.r12 = v.zeroExtend 64)
    (valid : canonical (sitePC initial.rip 60) = true) :
    Replay initial.rip (continuation initial) s (lookupTrace initial.rip) (lookupState initial.rip v s) ∧
      Cursor initial (lookupTarget v) (lookupState initial.rip v s) := by
  let u : Cpu := {s with flags := lookupFlags v s, rip := sitePC initial.rip 40}
  have op : instructionAt 39 = ⟨.bin .cmp .d (.reg .r12) (.imm 1),4⟩ := rfl
  have cmp : step (instructionAt 39) s = u := by
    rw [op,step_cmp_reg_imm .d .r12 1 cur.live,cur.pc,site_add _ 39 40 _ rfl]
    simp [Cpu.getReg,Regs.get,arg,u,lookupFlags]
  have obs : observe s (instructionAt 39) = event initial.rip 39 := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p,4,none,none⟩ : Access)) cur.pc
  have ct : Cursor initial 40 u := ⟨rfl,cur.live,cur.image⟩
  have z : u.flags.zf = (v == 1#8) := lookupTest v
  have pick : Cc.ne.eval u.flags = lookupJump v := congrArg Bool.not z
  have path := ct.selectAt (yes := 60) (no := 41) entry 2 .ne 78 (lookupJump v) rfl pick rfl rfl valid
  exact ⟨(cur.instruction entry cmp obs).append path.1,path.2⟩

end Discv5.RequestEnd.X86_64
