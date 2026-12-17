import Proofs.Discv5LookupAdvanceX86_64Table

namespace Discv5.LookupAdvance.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.ChallengeFind.X86_64 (zeroRegister)

def difference (s : Cpu) (pc : Address) : Cpu :=
  {s with
    regs := s.regs.set .rax (s.regs.rax - s.regs.rcx),
    flags := Flags.sub .q s.regs.rax s.regs.rcx s.flags, rip := pc}

def divisor (base : Address) (s : Cpu) :=
  let t := movePC s .rax s.regs.rbx (sitePC base 14)
  let u := difference t (sitePC base 15)
  let v := zeroRegister u .rdx (sitePC base 16)
  movePC v .rcx 1848 (sitePC base 17)

def divided (s : Cpu) := step ⟨.muldiv .div .q (.reg .rcx),3⟩ s

theorem quotient (k : Fin 4) :
    Value.divPairU .q 0#64 (BitVec.ofNat 64 (1848*k.val)) 1848#64 =
      some (BitVec.ofNat 64 k.val,0#64) := by
  exact (show ∀ j : Fin 4,
    Value.divPairU .q 0#64 (BitVec.ofNat 64 (1848*j.val)) 1848#64 =
      some (BitVec.ofNat 64 j.val,0#64) by decide +kernel) k

theorem divide {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 17 s) (k : Fin 4)
    (lo : s.regs.rax = BitVec.ofNat 64 (1848*k.val))
    (hi : s.regs.rdx = 0#64) (denom : s.regs.rcx = 1848#64) :
    Replay initial.rip (continuation initial) s [event initial.rip 17] (divided s) ∧
    Cursor initial 18 (divided s) ∧ (divided s).regs.rax = BitVec.ofNat 64 k.val ∧
    (divided s).regs.rsp = s.regs.rsp ∧ (divided s).regs.rbx = s.regs.rbx ∧
    (divided s).regs.r15 = s.regs.r15 ∧ (divided s).mem = s.mem := by
  have full (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  have obs : observe s (instructionAt 17) = event initial.rip 17 := by
    change (⟨s.rip,3,none,none⟩ : Access) = ⟨sitePC initial.rip 17,3,none,none⟩
    rw [cur.pc]
  refine ⟨cur.instruction entry rfl obs,?_⟩
  have pc := site_add initial.rip 17 18 3#64 (by decide)
  simp [divided,step,Cpu.stopped,cur.live,Cpu.readOperand,Cpu.getReg,Cpu.mdHi,Cpu.undefBit,
    Oracle.draw,Cpu.setFlags,Cpu.setMdPair,Cpu.setReg,Cpu.setRip,Regs.set,Regs.get,Value.trunc,
    Size.mask,full,lo,hi,denom,quotient,cur.pc,pc]
  exact ⟨rfl,rfl,cur.image⟩

def indexed (base : Address) (k : Fin 4) (s : Cpu) :=
  let t := divided (divisor base s)
  let u := putWord t (sitePC base 19) s.regs.rsp (BitVec.ofNat 64 k.val)
  let v := zeroRegister u .rbp (sitePC base 20)
  zeroRegister v .r12 (sitePC base 21)

def indexTrace (base sp : Address) :=
  [event base 13,event base 14,event base 15,event base 16,event base 17,
    writeEvent base 18 sp,event base 19,event base 20]

theorem index_run {initial s : Cpu} (entry : SaveEntry initial) (cur : Cursor initial 13 s)
    (k : Fin 4) (look : s.regs.rbx - s.regs.rcx = BitVec.ofNat 64 (1848*k.val))
    (free : ∀ z < 8, ¬(callerCode initial).Contains (s.regs.rsp + BitVec.ofNat 64 z)) :
    Replay initial.rip (continuation initial) s (indexTrace initial.rip s.regs.rsp)
      (indexed initial.rip k s) ∧ Cursor initial 21 (indexed initial.rip k s) := by
  let t := movePC s .rax s.regs.rbx (sitePC initial.rip 14)
  let u := difference t (sitePC initial.rip 15)
  obtain ⟨a,ct0⟩ := cur.moveAt (j := 14) entry .rax .rbx 3 rfl rfl
  have ct : Cursor initial 14 t := ct0
  have op : instructionAt 14 = ⟨.bin .sub .q (.reg .rax) (.reg .rcx),3⟩ := rfl
  have effect : step (instructionAt 14) t = u := by
    rw [op,step_sub_reg_reg .q .rax .rcx ct.live]
    simp [u,difference,Cpu.getReg,Flags.subResult,Value.writeView_q,Regs.get,ct.pc,
      site_add initial.rip 14 15 3#64 (by decide)]
  have b : Replay initial.rip (continuation initial) t [event initial.rip 14] u :=
    ct.instruction entry effect rfl
  have cu : Cursor initial 15 u := ⟨rfl,cur.live,cur.image⟩
  obtain ⟨c,cv⟩ := cu.zeroAt (j := 16) entry .rdx 2 rfl rfl
  obtain ⟨d,cw⟩ := cv.immAt (j := 17) entry .rcx 1848 5 rfl rfl
  have ready : Cursor initial 17 (divisor initial.rip s) := cw
  have reg : (divisor initial.rip s).regs.rax = BitVec.ofNat 64 (1848*k.val) := look
  obtain ⟨e,cx,value,sp,_,_,_⟩ := divide entry ready k reg rfl rfl
  have address : (divided (divisor initial.rip s)).regs.get .rsp + 0#64 = s.regs.rsp := by
    rw [BitVec.add_zero]
    exact sp
  obtain ⟨f,cy⟩ := cx.store (j := 19) entry .rsp 0 s.regs.rsp (BitVec.ofNat 64 k.val)
    4 address (.inr ⟨.rax,rfl,value⟩) rfl free
  obtain ⟨g,cz⟩ := cy.zeroAt (j := 20) entry .rbp 2 rfl rfl
  obtain ⟨h,last⟩ := cz.zeroAt (j := 21) entry .r12 3 rfl rfl
  exact ⟨a.append (b.append (c.append (d.append (e.append (f.append (g.append h)))))),last⟩

end Discv5.LookupAdvance.X86_64
