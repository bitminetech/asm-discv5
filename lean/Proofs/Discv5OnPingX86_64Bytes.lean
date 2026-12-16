import Proofs.Discv5OnPingX86_64Read

namespace Discv5.OnPing.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

theorem sub_zf (a b : Address) (flags : Flags) : (Flags.sub .q a b flags).zf = (a == b) := by
  change (Value.trunc .q (Value.trunc .q (a - b)) == 0#64) = (a == b)
  simp only [Value.trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    exact (by simpa [h] using (BitVec.sub_add_cancel a b).symm)
  · intro h
    rw [h,BitVec.sub_self]

def addressSize (family : Address) : Address := if family = 4#64 then 4 else 16

def bytesCall (base family : Address) (s : Cpu) :=
  let t := movePC s .rdi s.regs.rax (sitePC base 23)
  let u := movePC t .rsi (s.regs.rbx+16) (sitePC base 24)
  let v := movePC u .rdx 4 (sitePC base 25)
  let w := movePC v .rcx 16 (sitePC base 26)
  let z := {w with flags := Flags.sub .q family 4 s.flags, rip := sitePC base 27}
  let y := movePC z .rdx (addressSize family) (sitePC base 28)
  (y.push .q (sitePC base 29)).setRip (childPC base .bytes)

def bytesEvents (base endpoint sp : Address) : List Access :=
  [event base 22,event base 23,event base 24,event base 25,⟨sitePC base 26,5,some (endpoint+8,8),none⟩,
   event base 27,⟨sitePC base 28,5,none,some (sp-8,8)⟩]

theorem bytes_call {initial s : Cpu} {endpoint family : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 22 s) (arg : s.regs.rbx = endpoint)
    (word : s.mem.readSize .q (endpoint+8) = family)
    (valid : canonical (childPC initial.rip .bytes) = true) :
    Replay initial.rip (continuation initial) s (bytesEvents initial.rip endpoint s.regs.rsp)
      (bytesCall initial.rip family s) := by
  let t := movePC s .rdi s.regs.rax (sitePC initial.rip 23)
  let u := movePC t .rsi (s.regs.rbx+16) (sitePC initial.rip 24)
  let v := movePC u .rdx 4 (sitePC initial.rip 25)
  let w := movePC v .rcx 16 (sitePC initial.rip 26)
  let z := {w with flags := Flags.sub .q family 4 s.flags, rip := sitePC initial.rip 27}
  obtain ⟨r22,ct⟩ := cur.moveAt (j := 23) entry .rdi .rax 3 rfl rfl
  obtain ⟨r23,cu⟩ := ct.leaAt (j := 24) entry .rsi .rbx 16 4 rfl rfl
  obtain ⟨r24,cv⟩ := cu.literal (j := 25) entry .rdx 4 rfl rfl
  obtain ⟨r25,cw⟩ := cv.literal (j := 26) entry .rcx 16 rfl rfl
  change Cursor initial 26 w at cw
  let ea := relative .rbx 8
  have addr : ea.addr w (w.rip + BitVec.ofNat 64 5) = endpoint+8 := by
    simp [ea,relative,Ea.addr,Ea.offset,w,v,u,t,movePC,Regs.set,Regs.get,arg]
  have cmp : step (instructionAt 26) w = z := by
    change step ⟨.bin .cmp .q (.mem ea) (.imm 4),5⟩ w = _
    rw [step_cmp_mem_imm .q ea 4 cw.live rfl,addr,show w.mem.readSize .q (endpoint+8) = family from word,
      cw.pc,site_add _ 26 27 _ rfl]
    rfl
  have obs : observe w (instructionAt 26) = ⟨sitePC initial.rip 26,5,some (endpoint+8,8),none⟩ := by
    change (⟨w.rip,5,some (ea.addr w (w.rip + BitVec.ofNat 64 5),8),none⟩ : Access) = _
    rw [addr,cw.pc]
  have r26 := cw.instruction entry cmp obs
  have cz : Cursor initial 27 z := ⟨rfl,cur.live,cur.image⟩
  have pick : Cc.ne.eval z.flags = decide (family ≠ 4#64) := by
    change (!(Flags.sub .q family 4 s.flags).zf) = _
    rw [sub_zf]
    apply Bool.eq_iff_iff.mpr
    simp
  let y := movePC z .rdx (addressSize family) (sitePC initial.rip 28)
  have cmov : step (instructionAt 27) z = y := by
    change (if z.stopped then z else
      (z.setReg .q .rdx (if Cc.ne.eval z.flags then z.getReg .q .rcx else z.getReg .q .rdx)).setRip
        (z.rip+4#64)) = _
    rw [show z.stopped = false by simp [Cpu.stopped,cz.live],if_neg (by decide),pick,cz.pc,site_add _ 27 28 _ rfl]
    by_cases h : family = 4#64
    · rw [if_neg (by simp [h])]
      unfold y addressSize
      rw [if_pos h]
      simp only [Cpu.setReg,Cpu.getReg,Value.trunc_q,Value.writeView_q]
      rfl
    · rw [if_pos (by simp [h])]
      unfold y addressSize
      rw [if_neg h]
      simp only [Cpu.setReg,Cpu.getReg,Value.trunc_q,Value.writeView_q]
      rfl
  have r27 := cz.instruction entry cmov (show observe z (instructionAt 27) = event initial.rip 27 from rfl)
  have cy : Cursor initial 28 y := ⟨rfl,cur.live,cur.image⟩
  have jump := cy.call (j := 29) entry .bytes (-12486) rfl rfl rfl valid
  exact r22.append (r23.append (r24.append (r25.append (r26.append (r27.append jump)))))

end Discv5.OnPing.X86_64
