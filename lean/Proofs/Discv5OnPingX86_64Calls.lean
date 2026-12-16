import Proofs.Discv5OnPingX86_64Prepare

namespace Discv5.OnPing.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

theorem Cursor.literal {initial t : Cpu} {i j : Site} (entry : SaveEntry initial)
    (cur : Cursor initial i t) (dst : GPR) (v : Address)
    (op : instructionAt i = ⟨.mov .d (.reg dst) (.imm v),5⟩)
    (edge : BitVec.ofNat 64 offsets[i.val]! + 5#64 = BitVec.ofNat 64 offsets[j.val]!) :
    let u := movePC t dst (Value.writeView .d (t.regs.get dst) (Value.trunc .d v)) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) t [event initial.rip i] u ∧ Cursor initial j u := by
  refine ⟨cur.instruction entry ?_ ?_,rfl,cur.live,cur.image⟩
  · rw [op,step_mov_reg_imm .d dst v cur.live,cur.pc,site_add _ i j 5#64 edge]
    rfl
  · unfold event
    rw [op]
    exact congrArg (fun a => (⟨a,5,none,none⟩ : Access)) cur.pc

variable {initial s : Cpu}

def fieldCall (base : Address) (s : Cpu) :=
  let t := movePC s .r15 (s.regs.rdi) (sitePC base 8)
  let u := movePC t .rsi 1 (sitePC base 9)
  (u.push .q (sitePC base 10)).setRip (childPC base .field)

def fieldEvents (base sp : Address) : List Access :=
  [event base 7,event base 8,⟨sitePC base 9,5,none,some (sp-8,8)⟩]

theorem field_call (entry : SaveEntry initial) (cur : Cursor initial 7 s)
    (valid : canonical (childPC initial.rip .field) = true) :
    Replay initial.rip (continuation initial) s (fieldEvents initial.rip s.regs.rsp) (fieldCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 8) entry .r15 .rdi 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.literal (j := 9) entry .rsi 1 rfl rfl
  have jump := c2.call (j := 10) entry .field (-603) rfl rfl rfl valid
  exact r0.append (r1.append jump)

def uintCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r15) (sitePC base 11)
  let u := movePC t .rsi (t.regs.rax) (sitePC base 12)
  (u.push .q (sitePC base 13)).setRip (childPC base .uint)

def uintEvents (base sp : Address) : List Access :=
  [event base 10,event base 11,⟨sitePC base 12,5,none,some (sp-8,8)⟩]

theorem uint_call (entry : SaveEntry initial) (cur : Cursor initial 10 s)
    (valid : canonical (childPC initial.rip .uint) = true) :
    Replay initial.rip (continuation initial) s (uintEvents initial.rip s.regs.rsp) (uintCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 11) entry .rdi .r15 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 12) entry .rsi .rax 3 rfl rfl
  have jump := c2.call (j := 13) entry .uint (-550) rfl rfl rfl valid
  exact r0.append (r1.append jump)

def identifierCall (base : Address) (s : Cpu) :=
  let t := movePC s .rbx (s.regs.r15+32) (sitePC base 16)
  let u := movePC t .rdi (t.regs.r15) (sitePC base 17)
  (u.push .q (sitePC base 18)).setRip (childPC base .identifier)

def identifierEvents (base sp : Address) : List Access :=
  [event base 15,event base 16,⟨sitePC base 17,5,none,some (sp-8,8)⟩]

theorem identifier_call (entry : SaveEntry initial) (cur : Cursor initial 15 s)
    (valid : canonical (childPC initial.rip .identifier) = true) :
    Replay initial.rip (continuation initial) s (identifierEvents initial.rip s.regs.rsp) (identifierCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.leaAt (j := 16) entry .rbx .r15 32 4 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 17) entry .rdi .r15 3 rfl rfl
  have jump := c2.call (j := 18) entry .identifier (-119) rfl rfl rfl valid
  exact r0.append (r1.append jump)

def replyCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdx (s.regs.rax) (sitePC base 33)
  let u := movePC t .rdi (t.regs.r15) (sitePC base 34)
  let v := movePC u .rsi 2 (sitePC base 35)
  (v.push .q (sitePC base 36)).setRip (childPC base .reply)

def replyEvents (base sp : Address) : List Access :=
  [event base 32,event base 33,event base 34,⟨sitePC base 35,5,none,some (sp-8,8)⟩]

theorem reply_call (entry : SaveEntry initial) (cur : Cursor initial 32 s)
    (valid : canonical (childPC initial.rip .reply) = true) :
    Replay initial.rip (continuation initial) s (replyEvents initial.rip s.regs.rsp) (replyCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 33) entry .rdx .rax 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 34) entry .rdi .r15 3 rfl rfl
  obtain ⟨r2,c3⟩ := c2.literal (j := 35) entry .rsi 2 rfl rfl
  have jump := c3.call (j := 36) entry .reply (-257) rfl rfl rfl valid
  exact r0.append (r1.append (r2.append jump))

end Discv5.OnPing.X86_64
