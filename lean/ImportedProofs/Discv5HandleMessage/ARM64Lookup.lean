import ImportedProofs.Discv5HandleMessage.ARM64Field

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}

variable {rs : Array Rlp.Reference.Record} {xs : List EthLib.Serialization.Rlp.Item}
  {d : SendMessage.Input}

def lookupState (base : Address) (s : State) :=
  let t := fieldArgsState base s
  (t.writeReg64 .lr (sitePC base 45)).setPC (childPC base .msg_field)

def lookupTrace (base : Address) :=
  fieldArgsTrace base ++ [mark base 44]

theorem lookup_run (entry : SaveEntry initial) (cur : Cursor initial 42 s) :
    Replay initial.pc (continuation initial) s (lookupTrace initial.pc) (lookupState initial.pc s) := by
  obtain ⟨a,t⟩ := fieldArgs_run entry cur
  exact a.append (msg_field_jump entry t)

theorem lookup_args (base : Address)
    (live : s.status = .Running) (aligned : s.sp.toNat % 16 = 0)
    (work : s.readReg64 (.gpr 28) = l.scratch.base)
    (h : Table l s.mem rs body) (root : Rlp.Reference.itemAt rs body 0 = .list xs) :
    FieldArgs l (table xs) 0 (lookupState base s) := by
  exact ⟨live,aligned,work,rfl,h.pong root⟩

end Discv5.HandleMessage.ARM64
