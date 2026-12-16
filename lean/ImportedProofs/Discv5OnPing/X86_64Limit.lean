import ImportedProofs.Discv5OnPing.X86_64Pub

namespace Discv5.OnPing.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

variable {d : Table} {c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))}
theorem Front.shortProbe (f : Front auth l i r d code initial) :
    ∃ e t y, Probed initial e t y ∧ e.steps ≤ Discv5.Requirements.MsgField.X86_64.bound + 80 := by
  obtain ⟨s,xs,field,short⟩ := (links.field.termination (fieldAuthority auth) (first initial) d.shape f.field_entry).1
  have next := f.next field
  obtain ⟨t,ys,item,small,_⟩ := links.uint.termination (itemAuthority auth) (uintCall initial.rip s) next.2.2.2
  have check := f.test_run field item
  refine ⟨⟨(startTrace initial),xs,(uintEvents initial.rip (stack initial).base),ys,selectTrace initial.rip⟩,t,(tested initial.rip (Table.status (byteView initial.mem) l d) t),⟨(first initial),s,(uintCall initial.rip s),
    f.origin.run,rfl,field,next.1,rfl,item,check.1,rfl⟩,?_⟩
  change (startTrace initial).length + xs.length + (uintEvents initial.rip (stack initial).base).length + ys.length +
    (selectTrace initial.rip).length ≤ _
  rw [show (startTrace initial).length = 10 from rfl,show (uintEvents initial.rip (stack initial).base).length = 3 from rfl,
    show (selectTrace initial.rip).length = 2 from rfl]
  omega

def Budget (r : Request) (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) (initial : Cpu) (n : Nat) : Prop :=
  n ≤ Discv5.Requirements.MsgField.X86_64.bound + 88 ∨
  ∃ m w ws, Ported l r initial m ∧
    MsgFinish.X86_64.Completed (Reply.X86_64.first (replyCall initial.rip m)) w ws ∧
      n ≤ Discv5.Requirements.MsgField.X86_64.bound + 443 + (21 + 1400 + SendMessage.X86_64.instructionBound c (Reply.X86_64.sendCall (replyCall initial.rip m).rip w))

end Discv5.OnPing.X86_64
