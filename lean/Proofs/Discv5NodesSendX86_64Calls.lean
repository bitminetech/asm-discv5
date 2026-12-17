import Proofs.Discv5NodesSendX86_64Prepare

namespace Discv5.NodesSend.X86_64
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

def identifierCall (base : Address) (s : Cpu) :=
  let t := movePC s .r15 (s.regs.rdi) (sitePC base 8)
  let u := movePC t .rbx (t.regs.rsi) (sitePC base 9)
  let v := movePC u .rbp (u.regs.rdx) (sitePC base 10)
  let w := movePC v .r12 (v.regs.rcx) (sitePC base 11)
  let z := movePC w .r13 (w.regs.r8) (sitePC base 12)
  (z.push .q (sitePC base 13)).setRip (childPC base .identifier)

def identifierEvents (base sp : Address) : List Access :=
  [event base 7,event base 8,event base 9,event base 10,event base 11,⟨sitePC base 12,5,none,some (sp-8,8)⟩]

theorem identifier_call (entry : SaveEntry initial) (cur : Cursor initial 7 s)
    (valid : canonical (childPC initial.rip .identifier) = true) :
    Replay initial.rip (continuation initial) s (identifierEvents initial.rip s.regs.rsp) (identifierCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 8) entry .r15 .rdi 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 9) entry .rbx .rsi 3 rfl rfl
  obtain ⟨r2,c3⟩ := c2.moveAt (j := 10) entry .rbp .rdx 3 rfl rfl
  obtain ⟨r3,c4⟩ := c3.moveAt (j := 11) entry .r12 .rcx 3 rfl rfl
  obtain ⟨r4,c5⟩ := c4.moveAt (j := 12) entry .r13 .r8 3 rfl rfl
  have jump := c5.call (j := 13) entry .identifier (-754) rfl rfl rfl valid
  exact r0.append (r1.append (r2.append (r3.append (r4.append jump))))

def scalarCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.rax) (sitePC base 14)
  let u := movePC t .rsi (t.regs.r12) (sitePC base 15)
  (u.push .q (sitePC base 16)).setRip (childPC base .scalar)

def scalarEvents (base sp : Address) : List Access :=
  [event base 13,event base 14,⟨sitePC base 15,5,none,some (sp-8,8)⟩]

theorem scalar_call (entry : SaveEntry initial) (cur : Cursor initial 13 s)
    (valid : canonical (childPC initial.rip .scalar) = true) :
    Replay initial.rip (continuation initial) s (scalarEvents initial.rip s.regs.rsp) (scalarCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 14) entry .rdi .rax 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 15) entry .rsi .r12 3 rfl rfl
  have jump := c2.call (j := 16) entry .scalar (-12973) rfl rfl rfl valid
  exact r0.append (r1.append jump)

def headerCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.rax) (sitePC base 17)
  let u := movePC t .rsi (t.regs.r13) (sitePC base 18)
  let v := movePC u .rdx 192 (sitePC base 19)
  (v.push .q (sitePC base 20)).setRip (childPC base .header)

def headerEvents (base sp : Address) : List Access :=
  [event base 16,event base 17,event base 18,⟨sitePC base 19,5,none,some (sp-8,8)⟩]

theorem header_call (entry : SaveEntry initial) (cur : Cursor initial 16 s)
    (valid : canonical (childPC initial.rip .header) = true) :
    Replay initial.rip (continuation initial) s (headerEvents initial.rip s.regs.rsp) (headerCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 17) entry .rdi .rax 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 18) entry .rsi .r13 3 rfl rfl
  obtain ⟨r2,c3⟩ := c2.literal (j := 19) entry .rdx 192 rfl rfl
  have jump := c3.call (j := 20) entry .header (-13181) rfl rfl rfl valid
  exact r0.append (r1.append (r2.append jump))

def recordCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r15) (sitePC base 25)
  (t.push .q (sitePC base 26)).setRip (childPC base .record)

def recordEvents (base sp : Address) : List Access :=
  [event base 24,⟨sitePC base 25,5,none,some (sp-8,8)⟩]

theorem record_call (entry : SaveEntry initial) (cur : Cursor initial 24 s)
    (valid : canonical (childPC initial.rip .record) = true) :
    Replay initial.rip (continuation initial) s (recordEvents initial.rip s.regs.rsp) (recordCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 25) entry .rdi .r15 3 rfl rfl
  have jump := c1.call (j := 26) entry .record (-133) rfl rfl rfl valid
  exact r0.append jump

def copyCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r14) (sitePC base 27)
  let u := movePC t .rsi (t.regs.rax) (sitePC base 28)
  (u.push .q (sitePC base 29)).setRip (childPC base .copy)

def copyEvents (base sp : Address) : List Access :=
  [event base 26,event base 27,⟨sitePC base 28,5,none,some (sp-8,8)⟩]

theorem copy_call (entry : SaveEntry initial) (cur : Cursor initial 26 s)
    (valid : canonical (childPC initial.rip .copy) = true) :
    Replay initial.rip (continuation initial) s (copyEvents initial.rip s.regs.rsp) (copyCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 27) entry .rdi .r14 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 28) entry .rsi .rax 3 rfl rfl
  have jump := c2.call (j := 29) entry .copy (-13424) rfl rfl rfl valid
  exact r0.append (r1.append jump)

def replyCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r15) (sitePC base 33)
  let u := movePC t .rsi 4 (sitePC base 34)
  let v := movePC u .rdx (u.regs.r14) (sitePC base 35)
  (v.push .q (sitePC base 36)).setRip (childPC base .reply)

def replyEvents (base sp : Address) : List Access :=
  [event base 32,event base 33,event base 34,⟨sitePC base 35,5,none,some (sp-8,8)⟩]

theorem reply_call (entry : SaveEntry initial) (cur : Cursor initial 32 s)
    (valid : canonical (childPC initial.rip .reply) = true) :
    Replay initial.rip (continuation initial) s (replyEvents initial.rip s.regs.rsp) (replyCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 33) entry .rdi .r15 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.literal (j := 34) entry .rsi 4 rfl rfl
  obtain ⟨r2,c3⟩ := c2.moveAt (j := 35) entry .rdx .r14 3 rfl rfl
  have jump := c3.call (j := 36) entry .reply (-904) rfl rfl rfl valid
  exact r0.append (r1.append (r2.append jump))

end Discv5.NodesSend.X86_64
