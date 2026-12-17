import ImportedProofs.Discv5NodesPack.X86_64EmitRule

namespace Discv5.NodesPack.X86_64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}


open PacketEncode.X86_64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}

structure Entry (auth : MsgFinish.X86_64.Authority) (c : Driver l code R I) (initial : Cpu) (flag : Word) : Prop where
  origin : Start l I R flag code initial
  inspect : ∀ n r i k rec ok s, Reached c initial flag (.read (r.start+k) rec ok) s →
    Inv l code initial flag (.scan n r i k) s → Choice r k rec ok →
    ReadGrant auth l code initial r k rec s
  mapping : ∀ n r i s, Reached c initial flag (.emit n (packet r)) s →
    Inv l code initial flag (.send n r i) s → feed I R n = prepare i (packet r) →
    ∃ v : l.Valid (feed I R n), NodesSend.X86_64.PackHost auth v (packet r) (c n) (emitCall initial.rip s)

variable {auth : MsgFinish.X86_64.Authority}
variable {c : Driver l code R I}

theorem Entry.rules (h : Entry auth c initial flag) :
    Rules (Step c initial) (Audit auth c initial) flag R I initial (Inv l code initial flag) := by
  have o := h.origin
  intro fromPhase op toPhase edge s pre w
  cases edge with
  | enter =>
    change s = initial at w
    subst s
    exact boot o
  | beginGroup => exact begin_rule o w
  | accept fit =>
    have choice := accepted (show Group _ _ _ _ _ _ _ _ _ _ from w).here.mem.inputs.data.ready fit
    exact read_rule o w choice (h.inspect _ _ _ _ _ _ _ pre w choice)
  | reject eq =>
    have choice := rejected (show Group _ _ _ _ _ _ _ _ _ _ from w).here.mem.inputs.data.ready eq
    exact read_rule o w choice (h.inspect _ _ _ _ _ _ _ pre w choice)
  | atEnd eq => exact at_end o w eq
  | skip eq => exact skip_rule o w eq
  | count ne => exact count_rule o w ne
  | emit eq => exact emit_rule o w eq (h.mapping _ _ _ _ pre w eq)
  | again ne => exact again_rule o w ne
  | leave eq => exact leave_rule o w eq
  | finish => exact finish_rule o w

theorem Entry.complete (h : Entry auth c initial flag) :
    (∃ es t, Execution c initial flag es t) ∧
    ∀ es t, Execution c initial flag es t →
      Chain (Audit auth c initial) (script flag R) initial es t ∧ Result l code initial (reference R).length t :=
  h.rules.complete h.origin.data.data.ready rfl

end Discv5.NodesPack.X86_64
