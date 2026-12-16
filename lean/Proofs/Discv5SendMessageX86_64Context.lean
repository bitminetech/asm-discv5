import Proofs.Discv5SendMessageX86_64Saved
import Proofs.Discv5ChallengeFindX86_64Expiry
import X86.Theorems

namespace Discv5.SendMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

def movePC (s : Cpu) (dst : GPR) (value pc : Address) : Cpu :=
  {s with regs := s.regs.set dst value, rip := pc}

def event (base : Address) (i : Site) : Access :=
  ⟨sitePC base i, (instructionAt i).len, none, none⟩

theorem Cursor.moveAt {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (dst src : GPR) (len : Nat)
    (op : instructionAt i = ⟨.mov .q (.reg dst) (.reg src), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let t := movePC s dst (s.regs.get src) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  let t := movePC s dst (s.regs.get src) (sitePC initial.rip j)
  have effect : step (instructionAt i) s = t := by
    rw [op, step_mov_reg_reg .q dst src start.live, start.pc, site_add _ i j _ next]
    simp [t, movePC, Value.writeView_q, Cpu.getReg]
  have observation : observe s (instructionAt i) = event initial.rip i := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, len, none, none⟩ : Access)) start.pc
  exact ⟨start.instruction entry effect observation,rfl,start.live,start.image⟩

theorem Cursor.loadAt {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (dst : GPR) (ea : Ea) (len : Nat)
    (op : instructionAt i = ⟨.mov .q (.reg dst) (.mem ea), len⟩) (unlocked : ea.lock = false)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let address := ea.addr s (s.rip + BitVec.ofNat 64 len)
    let t := movePC s dst (s.mem.readSize .q address) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip i, len, some (address, 8), none⟩] t ∧ Cursor initial j t := by
  have effect : step (instructionAt i) s = movePC s dst (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))) (sitePC initial.rip j) := by
    rw [op, step_mov_reg_mem .q dst ea start.live unlocked, start.pc, site_add _ i j _ next]
    simp [movePC, Value.writeView_q]
  have obs : observe s (instructionAt i) = ⟨sitePC initial.rip i, len, some (ea.addr s (s.rip + BitVec.ofNat 64 len), 8), none⟩ := by
    rw [op]
    change (⟨s.rip, len, some (ea.addr s (s.rip + BitVec.ofNat 64 len), 8), none⟩ : Access) = _
    rw [start.pc]
  exact ⟨start.instruction entry effect obs, ⟨rfl, start.live, start.image⟩⟩


def contextTrace (base work : Address) : List Access :=
  [event base 7,event base 8,event base 9,⟨sitePC base 10,4,some (work+8,8),none⟩]

def contextState (initial s : Cpu) (state : Address) :=
  let a := movePC s .r15 s.regs.rdi (sitePC initial.rip 8)
  let b := movePC a .rbx s.regs.rsi (sitePC initial.rip 9)
  let c := movePC b .rbp s.regs.rdx (sitePC initial.rip 10)
  movePC c .r14 state (sitePC initial.rip 11)

theorem context_run {initial s : Cpu} (entry : SaveEntry initial)
    (cursor : Cursor initial 7 s) {work state : Address}
    (arg0 : s.regs.rdi = work) (pointer : s.mem.readSize .q (work+8) = state) :
    Replay initial.rip (continuation initial) s (contextTrace initial.rip work) (contextState initial s state) ∧
    Cursor initial 11 (contextState initial s state) := by
  let a := movePC s .r15 s.regs.rdi (sitePC initial.rip 8)
  let b := movePC a .rbx s.regs.rsi (sitePC initial.rip 9)
  let c := movePC b .rbp s.regs.rdx (sitePC initial.rip 10)
  let ea : Ea := {base := some .r15, disp := 8}
  obtain ⟨r7,ca⟩ := cursor.moveAt (j := 8) entry .r15 .rdi 3 rfl (by decide)
  obtain ⟨r8,cb⟩ := ca.moveAt (j := 9) entry .rbx .rsi 3 rfl (by decide)
  obtain ⟨r9,cc⟩ := cb.moveAt (j := 10) entry .rbp .rdx 3 rfl (by decide)
  change Cursor initial 10 c at cc
  have addr : ea.addr c (c.rip + BitVec.ofNat 64 4) = work + 8 := by
    simp [ea,Ea.addr,Ea.offset,c,b,a,movePC,Regs.get,Regs.set,arg0]
  have load := cc.loadAt (j := 11) entry .r14 ea 4 rfl rfl (by decide)
  dsimp only at load
  have mem : c.mem = s.mem := rfl
  rw [addr,mem,pointer] at load
  exact ⟨r7.append (r8.append (r9.append load.1)),load.2⟩

end Discv5.SendMessage.X86_64
