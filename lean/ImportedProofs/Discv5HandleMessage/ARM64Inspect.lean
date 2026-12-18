import ImportedProofs.Discv5HandleMessage.ARM64Root

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}

def checkKindTrace (base q : Address) :=
  idBaseTrace base ++ idKindTrace base q ++ nestedIdTrace base

def checkKindState (base kind : Address) (s : State) :=
  let u := idBaseState base s
  let t := idKindState base kind u
  nestedIdState base kind t

theorem checkKind_run {q kind : Address} (entry : SaveEntry initial) (cur : Cursor initial 46 s)
    (arg : s.readReg64 (.gpr 0) = q)
    (word : s.mem.read64 q = kind)
    (read : s.mem.canRead q 8 = true) :
    Replay initial.pc (continuation initial) s (checkKindTrace initial.pc q)
      (checkKindState initial.pc kind s) ∧
    Cursor initial (nestedIdTarget kind) (checkKindState initial.pc kind s) := by
  obtain ⟨b,u⟩ := idBase_run entry cur
  obtain ⟨a,t⟩ := idKind_run entry u ((BitVec.add_zero _).trans arg) word read
  obtain ⟨c,v⟩ := nestedId_run (v := kind) entry t rfl
  exact ⟨(b.append a).append c,v⟩

def checkSizeTrace (base q : Address) :=
  idLengthTrace base (q + 16#64) ++ longIdTrace base

def checkSizeState (base length : Address) (s : State) :=
  let t := idLengthState base length s
  longIdState base length t

theorem checkSize_run {q length : Address} (entry : SaveEntry initial) (cur : Cursor initial 50 s)
    (arg : s.readReg64 (.gpr 23) = q)
    (word : s.mem.read64 (q + 16#64) = length)
    (read : s.mem.canRead (q + 16#64) 8 = true) :
    Replay initial.pc (continuation initial) s (checkSizeTrace initial.pc q)
      (checkSizeState initial.pc length s) ∧
    Cursor initial (longIdTarget length) (checkSizeState initial.pc length s) := by
  obtain ⟨a,t⟩ := idLength_run entry cur (congrArg (· + 16#64) arg) word read
  obtain ⟨c,v⟩ := longId_run (v := length) entry t rfl
  exact ⟨a.append c,v⟩

end Discv5.HandleMessage.ARM64
