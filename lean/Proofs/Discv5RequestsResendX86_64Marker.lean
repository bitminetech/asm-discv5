import Proofs.Discv5RequestsResendX86_64Advance

namespace Discv5.RequestsResend.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.ChallengeFind.X86_64 (relative)

theorem Cursor.selectAt {initial s : Cpu} {i yes no : Site} (entry : SaveEntry initial)
    (cur : Cursor initial i s) (cc : Cc) (disp : Address) (take : Bool)
    (op : instructionAt i = ⟨.jcc cc disp, 2⟩) (test : cc.eval s.flags = take)
    (dst : BitVec.ofNat 64 offsets[i.val]! + (2#64 + disp) = BitVec.ofNat 64 offsets[yes.val]!)
    (fall : BitVec.ofNat 64 offsets[i.val]! + 2#64 = BitVec.ofNat 64 offsets[no.val]!)
    (valid : canonical (sitePC initial.rip yes) = true) :
    let t := s.setRip (sitePC initial.rip (if take then yes else no))
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧
      Cursor initial (if take then yes else no) t := by
  refine ⟨cur.instruction entry ?_ ?_,rfl,cur.live,cur.image⟩
  · have allowed (_ : cc.eval s.flags = true) : canonical (s.rip + BitVec.ofNat 64 2 + disp) = true := by
      rw [cur.pc,BitVec.add_assoc,site_add _ i yes _ dst]
      exact valid
    rw [op,step_jcc cc disp cur.live allowed,test]
    cases take
    · change s.setRip (s.rip + 2#64) = _
      rw [cur.pc,site_add _ i no _ fall]
      rfl
    · change s.setRip (s.rip + 2#64 + disp) = _
      rw [cur.pc,BitVec.add_assoc,site_add _ i yes _ dst]
      rfl
  · unfold event
    rw [op]
    exact congrArg (fun pc => (⟨pc,2,none,none⟩ : Access)) cur.pc

def markerJump (v : BitVec 8) := !(v == 1#8)
def markerTarget (v : BitVec 8) : Site := if markerJump v then 42 else 16

private theorem byteTest : ∀ v : BitVec 8,
    ((v.setWidth 64 - 1#64) &&& 255#64 &&& 255#64 == 0#64) = (v == 1#8) := by
  decide +kernel

def markerTrace (base slot : Address) := [readEvent base 14 (slot+124) 1,event base 15]

def marked (base : Address) (v : BitVec 8) (s : Cpu) :=
  {s with flags := Flags.sub .b (v.setWidth 64) 1 s.flags, rip := sitePC base (markerTarget v)}

theorem marker_run {initial s : Cpu} {slot : Address} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 14 s) (arg : s.regs.rbp = slot) (word : s.mem.read (slot+124) = v)
    (valid : canonical (sitePC initial.rip 42) = true) :
    Replay initial.rip (continuation initial) s (markerTrace initial.rip slot) (marked initial.rip v s) ∧
      Cursor initial (markerTarget v) (marked initial.rip v s) := by
  let t : Cpu := {s with flags := Flags.sub .b (v.setWidth 64) 1 s.flags, rip := sitePC initial.rip 15}
  have op : instructionAt 14 = ⟨.bin .cmp .b (.mem (relative .rbp 124)) (.imm 1),4⟩ := rfl
  have addr : s.regs.get .rbp = slot := arg
  have value : s.mem.readSize .b (slot+124) = v.setWidth 64 := by
    change ((0#64 <<< 8) ||| (s.mem.read (slot+124)).setWidth 64) = _
    rw [word]
    simp
  have effect : step (instructionAt 14) s = t := by
    rw [op, step_cmp_mem_imm .b _ 1 cur.live rfl, relative_addr,addr,value,cur.pc,site_add _ 14 15 _ rfl]
    rfl
  have obs : observe s (instructionAt 14) = readEvent initial.rip 14 (slot+124) 1 := by
    unfold readEvent
    rw [op]
    simp only [observe, Discv5.NodeAdd.X86_64.observe, relative_addr,addr,cur.pc,Size.bytes]
  have a := cur.instruction entry effect obs
  have ct : Cursor initial 15 t := ⟨rfl,cur.live,cur.image⟩
  have z : t.flags.zf = (v == 1#8) := byteTest v
  have pick : Cc.ne.eval t.flags = markerJump v := congrArg Bool.not z
  have path := ct.selectAt (yes := 42) (no := 16) entry .ne 104 (markerJump v) rfl pick rfl rfl valid
  exact ⟨a.append path.1,path.2⟩

end Discv5.RequestsResend.X86_64
