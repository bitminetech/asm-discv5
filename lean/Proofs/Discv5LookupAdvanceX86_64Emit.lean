import Proofs.Discv5LookupAdvanceX86_64Changes

namespace Discv5.LookupAdvance.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000


variable {initial s : Cpu}

def emit_doneCall (base ticket : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r15) (sitePC base 64)
  let u := movePC t .rsi (t.regs.rbx) (sitePC base 65)
  let w := movePC u .rdx ticket (sitePC base 66)
  (w.push .q (sitePC base 67)).setRip (childPC base .emit_done)

def emit_doneEvents (base sp q : Address) : List Access :=
  [event base 63,event base 64,readEvent base 65 (q+40) 8,⟨sitePC base 66,5,none,some (sp-8,8)⟩]

theorem emit_done_call {q ticket : Address} (entry : SaveEntry initial) (cur : Cursor initial 63 s)
    (arg : s.regs.rbx = q) (word : s.mem.readSize .q (q+40) = ticket)
    (valid : canonical (childPC initial.rip .emit_done) = true) :
    Replay initial.rip (continuation initial) s (emit_doneEvents initial.rip s.regs.rsp q)
      (emit_doneCall initial.rip ticket s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 64) entry .rdi .r15 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 65) entry .rsi .rbx 3 rfl rfl
  subst q ticket
  obtain ⟨r2,c3⟩ := c2.loadAt (j := 66) entry .rdx .rbx 40 4 rfl rfl
  have jump := emit_done_jump entry c3 valid
  exact r0.append (r1.append (r2.append jump))

end Discv5.LookupAdvance.X86_64
