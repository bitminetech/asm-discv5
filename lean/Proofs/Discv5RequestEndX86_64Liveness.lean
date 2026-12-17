import Proofs.Discv5RequestEndX86_64Threshold

namespace Discv5.RequestEnd.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.ChallengeFind.X86_64 (relative)

def liveJump (v : BitVec 8) := v == 0#8
def liveTarget (v : BitVec 8) : Site := if liveJump v then 35 else 33

private theorem byteTest : ∀ v : BitVec 8,
    ((v.setWidth 64 - 0#64) &&& 255#64 &&& 255#64 == 0#64) = (v == 0#8) := by
  decide +kernel

def liveTrace (base slot : Address) := [readEvent base 31 (slot+106) 1,event base 32]

def liveState (base : Address) (v : BitVec 8) (s : Cpu) :=
  {s with flags := Flags.sub .b (v.setWidth 64) 0 s.flags, rip := sitePC base (liveTarget v)}

theorem live_run {initial s : Cpu} {slot : Address} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 31 s) (arg : s.regs.r13 = slot) (word : s.mem.read (slot+106) = v)
    (valid : canonical (sitePC initial.rip 35) = true) :
    Replay initial.rip (continuation initial) s (liveTrace initial.rip slot) (liveState initial.rip v s) ∧
      Cursor initial (liveTarget v) (liveState initial.rip v s) := by
  let t : Cpu := {s with flags := Flags.sub .b (v.setWidth 64) 0 s.flags, rip := sitePC initial.rip 32}
  have op : instructionAt 31 = ⟨.bin .cmp .b (.mem (relative .r13 106)) (.imm 0),5⟩ := rfl
  have addr : s.regs.get .r13 = slot := arg
  have value : s.mem.readSize .b (slot+106) = v.setWidth 64 := by
    change ((0#64 <<< 8) ||| (s.mem.read (slot+106)).setWidth 64) = _
    rw [word]
    simp
  have effect : step (instructionAt 31) s = t := by
    rw [op, step_cmp_mem_imm .b _ 0 cur.live rfl, relative_addr,addr,value,cur.pc,site_add _ 31 32 _ rfl]
    rfl
  have obs : observe s (instructionAt 31) = readEvent initial.rip 31 (slot+106) 1 := by
    unfold readEvent
    rw [op]
    simp only [observe, Discv5.NodeAdd.X86_64.observe, relative_addr,addr,cur.pc,Size.bytes]
  have a := cur.instruction entry effect obs
  have ct : Cursor initial 32 t := ⟨rfl,cur.live,cur.image⟩
  have z : t.flags.zf = (v == 0#8) := byteTest v
  have pick : Cc.e.eval t.flags = liveJump v := z
  have path := ct.selectAt (yes := 35) (no := 33) entry 2 .e 5 (liveJump v) rfl pick rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

end Discv5.RequestEnd.X86_64
