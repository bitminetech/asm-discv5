import Proofs.Discv5OnFindNodeX86_64Member

namespace Discv5.OnFindNode.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.ChallengeFind.X86_64 (relative)

def inactiveJump (v : BitVec 8) := (v == 0#8)
def inactiveTarget (v : BitVec 8) : Site := if inactiveJump v then 78 else 70

private theorem liveTest : ∀ v : BitVec 8,
    ((v.setWidth 64 - 0#64) &&& 255#64 &&& 255#64 == 0#64) = (v == 0#8) := by
  decide +kernel

def inactiveTrace (base slot : Address) := [readEvent base 68 (slot+106) 1,event base 69]

def checkedLive (base : Address) (v : BitVec 8) (s : Cpu) :=
  {s with flags := Flags.sub .b (v.setWidth 64) 0 s.flags, rip := sitePC base (inactiveTarget v)}

theorem inactive_run {initial s : Cpu} {slot : Address} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 68 s) (arg : s.regs.rbx = slot) (word : s.mem.read (slot+106) = v)
    (valid : canonical (sitePC initial.rip 78) = true) :
    Replay initial.rip (continuation initial) s (inactiveTrace initial.rip slot) (checkedLive initial.rip v s) ∧
      Cursor initial (inactiveTarget v) (checkedLive initial.rip v s) := by
  let t : Cpu := {s with flags := Flags.sub .b (v.setWidth 64) 0 s.flags, rip := sitePC initial.rip 69}
  have op : instructionAt 68 = ⟨.bin .cmp .b (.mem (relative .rbx 106)) (.imm 0),4⟩ := rfl
  have addr : s.regs.get .rbx = slot := arg
  have value : s.mem.readSize .b (slot+106) = v.setWidth 64 := by
    change ((0#64 <<< 8) ||| (s.mem.read (slot+106)).setWidth 64) = _
    rw [word]
    simp
  have effect : step (instructionAt 68) s = t := by
    rw [op, step_cmp_mem_imm .b _ 0 cur.live rfl, relative_addr,addr,value,cur.pc,site_add _ 68 69 _ rfl]
    rfl
  have obs : observe s (instructionAt 68) = readEvent initial.rip 68 (slot+106) 1 := by
    unfold readEvent
    rw [op]
    simp only [observe, Discv5.NodeAdd.X86_64.observe, relative_addr,addr,cur.pc,Size.bytes]
  have a := cur.instruction entry effect obs
  have ct : Cursor initial 69 t := ⟨rfl,cur.live,cur.image⟩
  have z : t.flags.zf = (v == 0#8) := liveTest v
  have pick : Cc.e.eval t.flags = inactiveJump v := z
  have path := ct.selectAt (yes := 78) (no := 70) entry 2 .e 33 (inactiveJump v) rfl pick rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

end Discv5.OnFindNode.X86_64
