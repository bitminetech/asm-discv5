import ImportedProofs.Discv5NodesPack.ARM64EmitRule

namespace Discv5.NodesPack.ARM64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}


open PacketEncode.ARM64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}

structure Entry (c : Driver l code R I) (initial : State) (flag : Word) : Prop where
  origin : Start l I R flag code initial
  guard : ∀ op s, Reached c initial flag op s → (∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true)
  exit : ∀ n r i s, Reached c initial flag (.localOps .finish) s →
    Inv l code initial flag (.leave n r i) s →
    ∀ q, (stack initial).Contains q → s.mem.canRead q 1 = true
  inspect : ∀ n r i k rec ok s, Reached c initial flag (.read (r.start+k) rec ok) s →
    Inv l code initial flag (.scan n r i k) s → Choice r k rec ok →
    ReadGrant l code initial r k rec s
  mapping : ∀ n r i s, Reached c initial flag (.emit n (packet r)) s →
    Inv l code initial flag (.send n r i) s → feed I R n = prepare i (packet r) →
    ∃ v : l.Valid (feed I R n), NodesSend.ARM64.PackHost v (packet r) (c n) (emitCall initial.pc s)

variable {c : Driver l code R I}

theorem Entry.rules (h : Entry c initial flag) :
    Rules (Step c initial) (Audit c initial) flag R I initial (Inv l code initial flag) := by
  have o := h.origin
  intro fromPhase op toPhase edge s pre w
  cases edge with
  | enter =>
    change s = initial at w
    subst s
    exact boot o
  | beginGroup => exact begin_rule o w (h.guard _ _ pre)
  | accept fit =>
    have choice := accepted (show Group _ _ _ _ _ _ _ _ _ _ from w).here.mem.inputs.data.ready fit
    exact read_rule o w choice (h.inspect _ _ _ _ _ _ _ pre w choice)
  | reject eq =>
    have choice := rejected (show Group _ _ _ _ _ _ _ _ _ _ from w).here.mem.inputs.data.ready eq
    exact read_rule o w choice (h.inspect _ _ _ _ _ _ _ pre w choice)
  | atEnd eq => exact at_end o w (h.guard _ _ pre) eq
  | skip eq => exact skip_rule o w (h.guard _ _ pre) eq
  | count ne => exact count_rule o w (h.guard _ _ pre) ne
  | emit eq => exact emit_rule o w eq (h.guard _ _ pre) (h.mapping _ _ _ _ pre w eq)
  | again ne => exact again_rule o w (h.guard _ _ pre) ne
  | leave eq => exact leave_rule o w (h.guard _ _ pre) eq
  | finish => exact finish_rule o w (h.guard _ _ pre) (h.exit _ _ _ _ pre w)

theorem Entry.complete (h : Entry c initial flag) :
    (∃ es t, Execution c initial flag es t) ∧
    ∀ es t, Execution c initial flag es t →
      Chain (Audit c initial) (script flag R) initial es t ∧ Result l code initial (reference R).length t :=
  h.rules.complete h.origin.data.data.ready rfl

end Discv5.NodesPack.ARM64
