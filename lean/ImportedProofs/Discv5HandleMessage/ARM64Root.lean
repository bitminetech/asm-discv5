import ImportedProofs.Discv5HandleMessage.ARM64Enter

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}

def rootTrace (base : Address) (l : Layout) :=
  tableBaseTrace base ++ rootOffsetTrace base (OnPong.header l + 8#64) ++
    rootBaseTrace base ++ rootKindTrace base (row l 0) ++ scalarRootTrace base

def rootState (base : Address) (kind : Address) (s : State) :=
  let t := tableBaseState base s
  let u := rootOffsetState base 24 t
  let v := rootBaseState base u
  let w := rootKindState base kind v
  scalarRootState base kind w

theorem root_run {kind : Address} (entry : SaveEntry initial) (cur : Cursor initial 35 s)
    (work : s.readReg64 (.gpr 28) = l.scratch.base)
    (off : s.mem.read64 (OnPong.header l + 8#64) = 24#64)
    (word : s.mem.read64 (row l 0) = kind)
    (read : s.mem.canRead (OnPong.header l + 8#64) 8 = true)
    (record : s.mem.canRead (row l 0) 8 = true) :
    Replay initial.pc (continuation initial) s (rootTrace initial.pc l)
      (rootState initial.pc kind s) ∧
    Cursor initial (scalarRootTarget kind) (rootState initial.pc kind s) := by
  have atRow : OnPong.header l + 24#64 = row l 0 := by
    simp [row,Reference.MsgField.recordAddress]
  obtain ⟨a,t⟩ := tableBase_run entry cur
  have ptr : s.readReg64 (.gpr 28) + 23776 = OnPong.header l := by rw [work]; rfl
  have loc := congrArg (· + 8#64) ptr
  have src := (congrArg (· + 24#64) ptr).trans atRow
  obtain ⟨b,u⟩ := rootOffset_run entry t loc off read
  obtain ⟨c,v⟩ := rootBase_run entry u
  obtain ⟨d,w⟩ := rootKind_run entry v ((BitVec.add_zero _).trans src) word record
  obtain ⟨f,y⟩ := scalarRoot_run (v := kind) entry w rfl
  exact ⟨(((a.append b).append c).append d).append f,y⟩

end Discv5.HandleMessage.ARM64
