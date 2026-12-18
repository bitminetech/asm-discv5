import ImportedProofs.Discv5HandleMessage.ARM64DataAccess

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 260000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open Discv5.Bucket.ARM64 (stack)
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

private theorem row_access (v : l.Valid d) (k : Nat) (hk : k ≤ 1) :
    Operand l initial (some (row l k,8)) := by
  have h := scratch_zero (initial := initial) (row_inside v k hk) (show 8 ≤ 32 by decide)
  exact h

theorem header_allowed (entry : SaveEntry initial) (v : l.Valid d) :
    Every (Allowed l initial) (headTrace initial.pc l) := by
  refine .cons (authorize entry 7 rfl trivial trivial) ?_
  refine .cons (authorize entry 8 rfl trivial trivial) ?_
  refine .cons (authorize entry 9 rfl trivial trivial) ?_
  refine .cons (authorize entry 10 rfl (scratch_access (plain_inside v) 16 8 (by exact of_decide_eq_true rfl)) trivial) ?_
  refine .cons (authorize entry 11 rfl trivial trivial) ?_
  refine .cons (authorize entry 12 rfl trivial trivial) ?_
  exact .nil

theorem body_allowed (entry : SaveEntry initial) (v : l.Valid d)
    (room : offset+1 ≤ 1304) :
    Every (Allowed l initial) (toBody initial l offset) := by
  refine .cons (authorize entry 7 rfl trivial trivial) ?_
  refine .cons (authorize entry 8 rfl trivial trivial) ?_
  refine .cons (authorize entry 9 rfl trivial trivial) ?_
  refine .cons (authorize entry 10 rfl (scratch_access (plain_inside v) 16 8 (by exact of_decide_eq_true rfl)) trivial) ?_
  refine .cons (authorize entry 11 rfl trivial trivial) ?_
  refine .cons (authorize entry 12 rfl trivial trivial) ?_
  refine .cons (authorize entry 13 rfl (scratch_access (plain_inside v) 8 8 (by exact of_decide_eq_true rfl)) trivial) ?_
  refine .cons (authorize entry 14 rfl trivial trivial) ?_
  refine .cons (authorize entry 15 rfl (scratch_access (plain_inside v) offset 1 room) trivial) ?_
  refine .cons (authorize entry 16 rfl trivial trivial) ?_
  refine .cons (authorize entry 17 rfl trivial trivial) ?_
  refine .cons (authorize entry 18 rfl trivial trivial) ?_
  refine .cons (authorize entry 19 rfl trivial (scratch_access (encoded_inside v) 16 8 (by exact of_decide_eq_true rfl))) ?_
  refine .cons (authorize entry 20 rfl trivial trivial) ?_
  refine .cons (authorize entry 21 rfl trivial (scratch_zero (encoded_inside v) (by exact of_decide_eq_true rfl))) ?_
  refine .cons (authorize entry 22 rfl trivial trivial) ?_
  refine .cons (authorize entry 23 rfl trivial (scratch_access (encoded_inside v) 8 8 (by exact of_decide_eq_true rfl))) ?_
  refine .cons (authorize entry 24 rfl trivial trivial) ?_
  refine .cons (authorize entry 25 rfl trivial trivial) ?_
  refine .cons (authorize entry 26 rfl trivial trivial) ?_
  refine .cons (authorize entry 27 rfl trivial trivial) ?_
  exact .nil

theorem decoder_allowed (entry : SaveEntry initial) (v : l.Valid d) :
    Every (Allowed l initial) (toDecoder initial l) := by
  refine .cons (authorize entry 28 rfl trivial trivial) ?_
  refine .cons (authorize entry 29 rfl trivial trivial) ?_
  refine .cons (authorize entry 30 rfl trivial trivial) ?_
  refine .cons (authorize entry 31 rfl trivial (scratch_zero (items_inside v) (by exact of_decide_eq_true rfl))) ?_
  refine .cons (authorize entry 32 rfl trivial trivial) ?_
  refine .cons (authorize entry 33 rfl trivial trivial) ?_
  exact .nil

theorem malformed_allowed (entry : SaveEntry initial) :
    Every (Allowed l initial) (decodeFailedTrace initial.pc) := by
  refine .cons (authorize entry 34 rfl trivial trivial) ?_
  exact .nil

theorem root_allowed (entry : SaveEntry initial) (v : l.Valid d) :
    Every (Allowed l initial) (rootTrace initial.pc l) := by
  refine .cons (authorize entry 35 rfl trivial trivial) ?_
  refine .cons (authorize entry 36 rfl trivial trivial) ?_
  refine .cons (authorize entry 37 rfl (scratch_access (items_inside v) 8 8 (by exact of_decide_eq_true rfl)) trivial) ?_
  refine .cons (authorize entry 38 rfl trivial trivial) ?_
  refine .cons (authorize entry 39 rfl (row_access v 0 (by decide)) trivial) ?_
  refine .cons (authorize entry 40 rfl trivial trivial) ?_
  refine .cons (authorize entry 41 rfl trivial trivial) ?_
  exact .nil

theorem lookup_allowed (entry : SaveEntry initial) :
    Every (Allowed l initial) (lookupTrace initial.pc) := by
  refine .cons (authorize entry 42 rfl trivial trivial) ?_
  refine .cons (authorize entry 43 rfl trivial trivial) ?_
  refine .cons (authorize entry 44 rfl trivial trivial) ?_
  exact .nil

theorem missing_allowed (entry : SaveEntry initial) :
    Every (Allowed l initial) (missingIdTrace initial.pc) := by
  refine .cons (authorize entry 45 rfl trivial trivial) ?_
  exact .nil

theorem kind_allowed (entry : SaveEntry initial) (v : l.Valid d) :
    Every (Allowed l initial) (kindTrace initial.pc (row l 1)) := by
  refine .cons (authorize entry 45 rfl trivial trivial) ?_
  refine .cons (authorize entry 46 rfl trivial trivial) ?_
  refine .cons (authorize entry 47 rfl (row_access v 1 (by decide)) trivial) ?_
  refine .cons (authorize entry 48 rfl trivial trivial) ?_
  refine .cons (authorize entry 49 rfl trivial trivial) ?_
  exact .nil

theorem field_allowed (entry : SaveEntry initial) (v : l.Valid d) :
    Every (Allowed l initial) (fieldTrace initial.pc (row l 1)) := by
  refine .cons (authorize entry 45 rfl trivial trivial) ?_
  refine .cons (authorize entry 46 rfl trivial trivial) ?_
  refine .cons (authorize entry 47 rfl (row_access v 1 (by decide)) trivial) ?_
  refine .cons (authorize entry 48 rfl trivial trivial) ?_
  refine .cons (authorize entry 49 rfl trivial trivial) ?_
  refine .cons (authorize entry 50 rfl (scratch_access (row_inside v 1 (by decide)) 16 8 (by exact of_decide_eq_true rfl)) trivial) ?_
  refine .cons (authorize entry 51 rfl trivial trivial) ?_
  refine .cons (authorize entry 52 rfl trivial trivial) ?_
  exact .nil

theorem identifier_allowed (entry : SaveEntry initial) (v : l.Valid d) :
    Every (Allowed l initial) (toIdentifier initial l) := by
  refine .cons (authorize entry 53 rfl trivial (id_access v 72 (by decide))) ?_
  refine .cons (authorize entry 54 rfl trivial (id_access v 64 (by decide))) ?_
  refine .cons (authorize entry 55 rfl trivial trivial) ?_
  refine .cons (authorize entry 56 rfl (scratch_access (row_inside v 1 (by decide)) 8 8 (by exact of_decide_eq_true rfl)) trivial) ?_
  refine .cons (authorize entry 57 rfl trivial trivial) ?_
  refine .cons (authorize entry 58 rfl trivial trivial) ?_
  refine .cons (authorize entry 59 rfl trivial trivial) ?_
  refine .cons (authorize entry 60 rfl trivial trivial) ?_
  refine .cons (authorize entry 61 rfl trivial trivial) ?_
  exact .nil

end Discv5.HandleMessage.ARM64
