import ImportedProofs.Discv5HandleMessage.ARM64Clear

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}

def addressTrace (base q : Address) :=
  idDestTrace base ++ idOffsetTrace base (q+8#64) ++ copyIdArgsTrace base

def addressState (base off : Address) (s : State) :=
  let u := idDestState base s
  let v := idOffsetState base off u
  copyIdArgsState base v

theorem address_run {q off : Address}
    (entry : SaveEntry initial) (cur : Cursor initial 55 s)
    (ptr : s.readReg64 (.gpr 23) = q)
    (read : s.mem.canRead (q+8#64) 8 = true)
    (arg : s.mem.read64 (q+8#64) = off) :
    Replay initial.pc (continuation initial) s (addressTrace initial.pc q)
      (addressState initial.pc off s) ∧
    Cursor initial 61 (addressState initial.pc off s) := by
  obtain ⟨a,u⟩ := idDest_run entry cur
  obtain ⟨b,v⟩ := idOffset_run entry u (congrArg (· + 8#64) ptr) arg read
  obtain ⟨c,t⟩ := copyIdArgs_run entry v
  exact ⟨(a.append b).append c,t⟩

theorem address_args (base off : Address) (s : State) :
    let t := addressState base off s
    t.readReg64 (.gpr 0) = s.readReg64 (.gpr 28) + 64 ∧
    t.readReg64 (.gpr 1) = s.readReg64 (.gpr 28) + 9408 + off ∧
    t.readReg64 (.gpr 2) = s.readReg64 (.gpr 20) ∧ t.mem = s.mem := by
  refine ⟨rfl,?_,rfl,rfl⟩
  change off + 9408 + s.readReg64 (.gpr 28) = _
  ac_rfl

end Discv5.HandleMessage.ARM64
