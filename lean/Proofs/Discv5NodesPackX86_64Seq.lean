import Proofs.Discv5NodesPackX86_64Read

namespace Discv5.NodesPack.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.ChallengeFind.X86_64 (zeroRegister increment)

theorem Cursor.zeroAt {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (r : GPR) (len : Nat)
    (op : instructionAt i = ⟨.bin .xor .d (.reg r) (.reg r), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let t := zeroRegister s r (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  dsimp only
  refine ⟨start.instruction entry ?_ ?_,rfl,start.live,start.image⟩
  · rw [op, step_xor_reg_reg .d r r start.live, start.pc, site_add _ i j _ next]
    simp [zeroRegister, Value.trunc, Value.writeView, Cpu.getReg]
  · unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, len, none, none⟩ : Access)) start.pc

theorem Cursor.incAt {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (r : GPR) (len : Nat) (op : instructionAt i = ⟨.un .inc .q (.reg r), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let t := increment s r (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  refine ⟨start.instruction entry ?_ ?_,rfl,start.live,start.image⟩
  · rw [op, step_inc_reg .q r start.live, start.pc, site_add _ i j _ next]
    simp [increment, Cpu.getReg, Flags.addResult, Value.writeView_q]
  · unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, len, none, none⟩ : Access)) start.pc

variable {initial s : Cpu}

def init (base : Address) (s : Cpu) :=
  let t := movePC s .r15 (s.regs.rdi) (sitePC base 8)
  let u := movePC t .rbx (t.regs.rsi) (sitePC base 9)
  let v := movePC u .rbp (u.regs.rdx) (sitePC base 10)
  let w := movePC v .r12 (v.regs.rcx) (sitePC base 11)
  let z := zeroRegister w .r13 (sitePC base 12)
  let v6 := zeroRegister z .r14 (sitePC base 13)
  v6

def initTrace (base : Address) : List Access := [event base 7,event base 8,event base 9,event base 10,event base 11,event base 12]

theorem init_run (entry : SaveEntry initial) (cur : Cursor initial 7 s) :
    Replay initial.rip (continuation initial) s (initTrace initial.rip) (init initial.rip s) ∧
      Cursor initial 13 (init initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 8) entry .r15 .rdi 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 9) entry .rbx .rsi 3 rfl rfl
  obtain ⟨r2,c3⟩ := c2.moveAt (j := 10) entry .rbp .rdx 3 rfl rfl
  obtain ⟨r3,c4⟩ := c3.moveAt (j := 11) entry .r12 .rcx 3 rfl rfl
  obtain ⟨r4,c5⟩ := c4.zeroAt (j := 12) entry .r13 3 rfl rfl
  obtain ⟨r5,c6⟩ := c5.zeroAt (j := 13) entry .r14 3 rfl rfl
  exact ⟨r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),c6⟩

def countGroup (base : Address) (s : Cpu) :=
  let t := increment s .r14 (sitePC base 27)
  t

def countGroupTrace (base : Address) : List Access := [event base 26]

theorem countGroup_run (entry : SaveEntry initial) (cur : Cursor initial 26 s) :
    Replay initial.rip (continuation initial) s (countGroupTrace initial.rip) (countGroup initial.rip s) ∧
      Cursor initial 27 (countGroup initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.incAt (j := 27) entry .r14 3 rfl rfl
  exact ⟨r0,c1⟩

def result (base : Address) (s : Cpu) :=
  let t := movePC s .rax (s.regs.r14) (sitePC base 38)
  t

def resultTrace (base : Address) : List Access := [event base 37]

theorem result_run (entry : SaveEntry initial) (cur : Cursor initial 37 s) :
    Replay initial.rip (continuation initial) s (resultTrace initial.rip) (result initial.rip s) ∧
      Cursor initial 38 (result initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 38) entry .rax .r14 3 rfl rfl
  exact ⟨r0,c1⟩

end Discv5.NodesPack.X86_64
