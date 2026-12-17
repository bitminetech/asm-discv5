import Proofs.Discv5LookupStartX86_64Loops

namespace Discv5.LookupStart.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.ChallengeFind.X86_64 (relative)

def markerJump (v : BitVec 8) := !(v == 1#8)
def markerTarget (v : BitVec 8) : Site := if markerJump v then 39 else 35

private theorem byteTest : ∀ v : BitVec 8,
    ((v.setWidth 64 - 1#64) &&& 255#64 &&& 255#64 == 0#64) = (v == 1#8) := by
  decide +kernel

def markerTrace (base slot : Address) := [readEvent base 33 (slot+104) 1,event base 34]

def marked (base : Address) (v : BitVec 8) (s : Cpu) :=
  {s with flags := Flags.sub .b (v.setWidth 64) 1 s.flags, rip := sitePC base (markerTarget v)}

theorem marker_run {initial s : Cpu} {slot : Address} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 33 s) (arg : s.regs.r13 = slot) (word : s.mem.read (slot+104) = v)
    (valid : canonical (sitePC initial.rip 39) = true) :
    Replay initial.rip (continuation initial) s (markerTrace initial.rip slot) (marked initial.rip v s) ∧
      Cursor initial (markerTarget v) (marked initial.rip v s) := by
  let t : Cpu := {s with flags := Flags.sub .b (v.setWidth 64) 1 s.flags, rip := sitePC initial.rip 34}
  have op : instructionAt 33 = ⟨.bin .cmp .b (.mem (relative .r13 104)) (.imm 1),5⟩ := rfl
  have addr : s.regs.get .r13 = slot := arg
  have value : s.mem.readSize .b (slot+104) = v.setWidth 64 := by
    change ((0#64 <<< 8) ||| (s.mem.read (slot+104)).setWidth 64) = _
    rw [word]
    simp
  have effect : step (instructionAt 33) s = t := by
    rw [op, step_cmp_mem_imm .b _ 1 cur.live rfl, relative_addr,addr,value,cur.pc,site_add _ 33 34 _ rfl]
    rfl
  have obs : observe s (instructionAt 33) = readEvent initial.rip 33 (slot+104) 1 := by
    unfold readEvent
    rw [op]
    simp only [observe, Discv5.NodeAdd.X86_64.observe, relative_addr,addr,cur.pc,Size.bytes]
  have a := cur.instruction entry effect obs
  have ct : Cursor initial 34 t := ⟨rfl,cur.live,cur.image⟩
  have z : t.flags.zf = (v == 1#8) := byteTest v
  have pick : Cc.ne.eval t.flags = markerJump v := congrArg Bool.not z
  have path := ct.selectAt (yes := 39) (no := 35) entry 2 .ne 14 (markerJump v) rfl pick rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

end Discv5.LookupStart.X86_64
