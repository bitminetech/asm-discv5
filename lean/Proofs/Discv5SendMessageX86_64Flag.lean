import Proofs.Discv5SendMessageX86_64Prepare

namespace Discv5.SendMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 16000

theorem Cursor.countAt {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (n : Address)
    (op : instructionAt i = ⟨.mov .d (.reg .rdx) (.imm n),5⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + 5#64 = BitVec.ofNat 64 offsets[j.val]!)
    (small : Value.writeView .d s.regs.rdx (Value.trunc .d n) = n) :
    let t := movePC s .rdx n (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  intro t
  have eff : step (instructionAt i) s = t := by
    rw [op,step_mov_reg_imm .d .rdx n start.live,start.pc,site_add _ i j _ next]
    change movePC s .rdx (Value.writeView .d s.regs.rdx (Value.trunc .d n)) _ = _
    rw [small]
  have obs : observe s (instructionAt i) = event initial.rip i := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p,5,none,none⟩ : Access)) start.pc
  exact ⟨start.instruction entry eff obs,rfl,start.live,start.image⟩

def flagTrace (base work : Address) : List Access :=
  [event base 11,⟨sitePC base 12,8,none,some (work+1200+32,8)⟩]

def flagged (s : Cpu) (base work : Address) :=
  let t := movePC s .r13 (work+1200) (sitePC base 12)
  putWord t (sitePC base 13) (work+1200+32) 0

theorem flag_run {initial s : Cpu} (entry : SaveEntry initial)
    (start : Cursor initial 11 s) {work : Address}
    (arg : s.regs.r15 = work)
    (outside : ∀ z < 8, ¬(callerCode initial).Contains (work+1200+32+BitVec.ofNat 64 z)) :
    Replay initial.rip (continuation initial) s (flagTrace initial.rip work) (flagged s initial.rip work) ∧
    Cursor initial 13 (flagged s initial.rip work) := by
  have step := start.leaAt (j := 12) entry .r13 .r15 1200 7 rfl rfl
  simp only [Regs.get,arg] at step
  obtain ⟨r11,c12⟩ := step
  obtain ⟨r12,c13⟩ := c12.store (j := 13) entry .r13 32 (work+1200+32) 0 8
    rfl (.inl rfl) rfl outside
  exact ⟨r11.append r12,c13⟩

end Discv5.SendMessage.X86_64
