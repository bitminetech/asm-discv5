import ImportedProofs.Discv5HandleMessage.X86_64DataAccess

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 260000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}



open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

private theorem row_access (v : l.Valid d) (k : Nat) (hk : k ≤ 1) :
    Operand l initial (some (row l k,8)) := by
  have h := scratch_zero (initial := initial) (row_inside v k hk) (show 8 ≤ 32 by decide)
  exact h

theorem header_allowed (entry : SaveEntry initial) (v : l.Valid d) :
    Every (Allowed l initial) (headTrace initial.rip l) := by
  refine .cons (authorize entry 7 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 8 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 9 rfl (by exact of_decide_eq_true rfl) (scratch_access (plain_inside v) 16 8 (by exact of_decide_eq_true rfl)) trivial) ?_
  refine .cons (authorize entry 10 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 11 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem body_allowed (entry : SaveEntry initial) (v : l.Valid d) (valid : (localStack initial).Valid)
    (room : offset+1 ≤ 1304) :
    Every (Allowed l initial) (toBody initial l offset) := by
  refine .cons (authorize entry 7 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 8 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 9 rfl (by exact of_decide_eq_true rfl) (scratch_access (plain_inside v) 16 8 (by exact of_decide_eq_true rfl)) trivial) ?_
  refine .cons (authorize entry 10 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 11 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 12 rfl (by exact of_decide_eq_true rfl) (scratch_access (plain_inside v) 8 8 (by exact of_decide_eq_true rfl)) trivial) ?_
  refine .cons (authorize entry 13 rfl (by exact of_decide_eq_true rfl) (scratch_access (plain_inside v) offset 1 room) trivial) ?_
  refine .cons (authorize entry 14 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 15 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 16 rfl (by exact of_decide_eq_true rfl) trivial (scratch_access (encoded_inside v) 16 8 (by exact of_decide_eq_true rfl))) ?_
  refine .cons (authorize entry 17 rfl (by exact of_decide_eq_true rfl) trivial (scratch_zero (encoded_inside v) (by exact of_decide_eq_true rfl))) ?_
  refine .cons (authorize entry 18 rfl (by exact of_decide_eq_true rfl) trivial (scratch_access (encoded_inside v) 8 8 (by exact of_decide_eq_true rfl))) ?_
  refine .cons (authorize entry 19 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 20 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 21 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 22 rfl (by exact of_decide_eq_true rfl) trivial (call_access valid)) ?_
  exact .nil

theorem decoder_allowed (entry : SaveEntry initial) (v : l.Valid d) (valid : (localStack initial).Valid) :
    Every (Allowed l initial) (toDecoder initial l) := by
  refine .cons (authorize entry 23 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 24 rfl (by exact of_decide_eq_true rfl) trivial (scratch_zero (items_inside v) (by exact of_decide_eq_true rfl))) ?_
  refine .cons (authorize entry 25 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 26 rfl (by exact of_decide_eq_true rfl) trivial (call_access valid)) ?_
  exact .nil

theorem malformed_allowed (entry : SaveEntry initial) :
    Every (Allowed l initial) (decodeFailedTrace initial.rip) := by
  refine .cons (authorize entry 27 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 28 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem root_allowed (entry : SaveEntry initial) (v : l.Valid d) :
    Every (Allowed l initial) (rootTrace initial.rip l) := by
  refine .cons (authorize entry 29 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 30 rfl (by exact of_decide_eq_true rfl) (scratch_access (items_inside v) 8 8 (by exact of_decide_eq_true rfl)) trivial) ?_
  refine .cons (authorize entry 31 rfl (by exact of_decide_eq_true rfl) (row_access v 0 (by decide)) trivial) ?_
  refine .cons (authorize entry 32 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem lookup_allowed (entry : SaveEntry initial) (valid : (localStack initial).Valid) :
    Every (Allowed l initial) (lookupTrace initial.rip (stack initial).base) := by
  refine .cons (authorize entry 33 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 34 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 35 rfl (by exact of_decide_eq_true rfl) trivial (call_access valid)) ?_
  exact .nil

theorem missing_allowed (entry : SaveEntry initial) :
    Every (Allowed l initial) (missingIdTrace initial.rip) := by
  refine .cons (authorize entry 36 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 37 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem kind_allowed (entry : SaveEntry initial) (v : l.Valid d) :
    Every (Allowed l initial) (kindTrace initial.rip (row l 1)) := by
  refine .cons (authorize entry 36 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 37 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 38 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 39 rfl (by exact of_decide_eq_true rfl) (row_access v 1 (by decide)) trivial) ?_
  refine .cons (authorize entry 40 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem field_allowed (entry : SaveEntry initial) (v : l.Valid d) :
    Every (Allowed l initial) (fieldTrace initial.rip (row l 1)) := by
  refine .cons (authorize entry 36 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 37 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 38 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 39 rfl (by exact of_decide_eq_true rfl) (row_access v 1 (by decide)) trivial) ?_
  refine .cons (authorize entry 40 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 41 rfl (by exact of_decide_eq_true rfl) (scratch_access (row_inside v 1 (by decide)) 16 8 (by exact of_decide_eq_true rfl)) trivial) ?_
  refine .cons (authorize entry 42 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 43 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem identifier_allowed (entry : SaveEntry initial) (v : l.Valid d) (valid : (localStack initial).Valid) :
    Every (Allowed l initial) (toIdentifier initial l) := by
  refine .cons (authorize entry 44 rfl (by exact of_decide_eq_true rfl) trivial (id_access v 72 (by decide))) ?_
  refine .cons (authorize entry 45 rfl (by exact of_decide_eq_true rfl) trivial (id_access v 64 (by decide))) ?_
  refine .cons (authorize entry 46 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 47 rfl (by exact of_decide_eq_true rfl) (scratch_access (row_inside v 1 (by decide)) 8 8 (by exact of_decide_eq_true rfl)) trivial) ?_
  refine .cons (authorize entry 48 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 49 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 50 rfl (by exact of_decide_eq_true rfl) trivial (call_access valid)) ?_
  exact .nil

end Discv5.HandleMessage.X86_64
