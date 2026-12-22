import ImportedProofs.Secp256k1Sign.StepSeedAccessX86_64
import ImportedProofs.Secp256k1Sign.StepSecondPassX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.Reseed.X86_64

theorem Reseeding.Return.preserved {sha word auth tr u}
    (r : Reseeding.Return (base + BitVec.ofInt 64 (targetOffset l .reseed)) sha word
      (seedEntry l base t) u auth i tr)
    (h : BeforeReseed base s t (now s))
    (apart : ∀ p, P p → ¬Within (s.regs.rbx+152) 8 p ∧ ¬Within s.regs.r13 32 p ∧
      ¬Within (s.regs.rsp-8) 8 p ∧ ¬(keyRegion (seedEntry l base t)).Contains p ∧
      ¬(privateStack (seedEntry l base t)).Contains p) :
    ScanFrame P s u := by
  obtain ⟨live,_,stack,bx,bp,ev,sc,ac,_⟩ := r.abi
  have direction := congrArg (fun a => a.2.2.2.2.2) r.platform
  change u.regs.rsp = t.regs.rsp-8#64 + 8#64 at stack
  rw [BitVec.sub_add_cancel] at stack
  refine ⟨stack.trans h.stack,bx.trans h.node,bp.trans h.tick,ev.trans h.events,sc.trans h.scratch,
    ac.trans h.actions,direction.trans h.direction,live,?_⟩
  intro p hp
  obtain ⟨old,off,push,key,stack⟩ := apart p hp
  refine (r.result.result.frame p key stack).trans ?_
  change (t.mem.writeSize .q (t.regs.rsp-8) (base+586)).read p = s.mem.read p
  rw [← byteView_read,← byteView_read,Crypto.X86_64.byteView_write64,h.memory,h.stack]
  apply Crypto.ARM64.Imported.read8_of_cell
  rw [Discv5.Bucket.ARM64.write64_outside _ _ _ _ push,clock_outside _ _ old off]

end Discv5.Step.X86_64
