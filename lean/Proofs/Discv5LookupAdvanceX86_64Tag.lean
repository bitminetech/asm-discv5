import Proofs.Discv5LookupAdvanceX86_64Finish

namespace Discv5.LookupAdvance.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000


def packedTag (slot : Address) : Address := (slot <<< 16) ||| 259

variable {initial s : Cpu} {i j : Site}

def shifted (s : Cpu) (n : Nat) (pc : Address) : Cpu :=
  let value := s.regs.rdx <<< n
  let flags := Flags.shiftFlags .shl .q s.regs.rdx value n
      (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor+1))
      (s.oracle.bits (s.oracle.cursor+2)) s.flags
  {movePC s .rdx value pc with flags := flags, oracle := {s.oracle with cursor := s.oracle.cursor+3}}

theorem Cursor.shl (entry : SaveEntry initial) (cur : Cursor initial i s) (count : BitVec 8)
    (op : instructionAt i = ⟨.shift .shl .q (.reg .rdx) (.imm8 count),4⟩)
    (nonzero : Flags.shiftCount .q count ≠ 0)
    (edge : BitVec.ofNat 64 offsets[i.val]! + 4#64 = BitVec.ofNat 64 offsets[j.val]!) :
    let t := shifted s (Flags.shiftCount .q count) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  have wide (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  refine ⟨cur.instruction entry ?_ ?_,rfl,cur.live,cur.image⟩
  · rw [op,step_shift_reg_nonzero _ _ _ _ cur.live nonzero,cur.pc,site_add _ i j _ edge]
    dsimp only
    have view : s.getReg .q .rdx = s.regs.get .rdx := wide _
    rw [view,Value.trunc_q,Value.writeView_q]
    rfl
  · unfold event
    rw [op]
    exact congrArg (fun p => (⟨p,4,none,none⟩ : Access)) cur.pc

def tagged (base slot : Address) (s : Cpu) :=
  let t := movePC s .rcx s.regs.rdx (sitePC base 44)
  let u := movePC t .r8 s.regs.rax (sitePC base 45)
  let v := movePC u .rdx slot (sitePC base 46)
  let w := shifted v 16 (sitePC base 47)
  combine w .rdx (packedTag slot) (sitePC base 48)

def tagTrace (base sp : Address) :=
  [event base 43,event base 44,readEvent base 45 sp 8,event base 46,event base 47]

theorem tag_run {slot : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 43 s) (tag : s.mem.readSize .q s.regs.rsp = slot) :
    Replay initial.rip (continuation initial) s (tagTrace initial.rip s.regs.rsp)
      (tagged initial.rip slot s) ∧ Cursor initial 48 (tagged initial.rip slot s) := by
  let t := movePC s .rcx s.regs.rdx (sitePC initial.rip 44)
  let u := movePC t .r8 s.regs.rax (sitePC initial.rip 45)
  let v := movePC u .rdx slot (sitePC initial.rip 46)
  let w := shifted v 16 (sitePC initial.rip 47)
  obtain ⟨a,ct⟩ := cur.moveAt (j := 44) entry .rcx .rdx 3 rfl rfl
  obtain ⟨b,cu⟩ := ct.moveAt (j := 45) entry .r8 .rax 3 rfl rfl
  have load := cu.loadAt (j := 46) entry .rdx .rsp 0 4 rfl rfl
  dsimp only at load
  change Replay _ _ u [readEvent initial.rip 45 (s.regs.rsp+0#64) 8]
    (movePC u .rdx (s.mem.readSize .q (s.regs.rsp+0#64)) (sitePC initial.rip 46)) ∧ Cursor initial 46
    (movePC u .rdx (s.mem.readSize .q (s.regs.rsp+0#64)) (sitePC initial.rip 46)) at load
  rw [BitVec.add_zero,tag] at load
  have cv : Cursor initial 46 v := load.2
  obtain ⟨d,cw0⟩ := cv.shl (j := 47) entry 16 rfl (by decide) rfl
  have cw : Cursor initial 47 w := cw0
  have op : instructionAt 47 = ⟨.bin .or .q (.reg .rdx) (.imm 259),7⟩ := rfl
  have effect : step (instructionAt 47) w = tagged initial.rip slot s := by
    rw [op,step_or_reg_op .q .rdx false (.imm 259) cw.live rfl,cw.pc,site_add _ 47 48 7#64 rfl]
    simp [Cpu.readOperand,Cpu.getReg,Value.trunc_q,Value.writeView_q,Regs.get,tagged,combine,
      packedTag,w,shifted,movePC,Regs.set,v,u,t]
  have e : Replay initial.rip (continuation initial) w [event initial.rip 47] (tagged initial.rip slot s) :=
    cw.instruction entry effect rfl
  exact ⟨a.append (b.append (load.1.append (d.append e))),rfl,cur.live,cur.image⟩

end Discv5.LookupAdvance.X86_64
