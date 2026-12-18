import ImportedProofs.Discv5HandleMessage.X86_64Enter

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}

def rootTrace (base : Address) (l : Layout) :=
  tableBaseTrace base ++ rootBaseTrace base (OnPong.header l + 8#64) ++
    scalarRootTrace base (row l 0)

def rootState (base : Address) (kind : Address) (s : Cpu) :=
  let t := tableBaseState base s
  let w := rootBaseState base 24 t
  scalarRootState base kind w

theorem root_run {kind : Address} (entry : SaveEntry initial) (cur : Cursor initial 29 s)
    (work : s.regs.r15 = l.scratch.base)
    (off : (byteView s.mem).read64 (OnPong.header l + 8#64) = 24#64)
    (word : (byteView s.mem).read64 (row l 0) = kind)
    (valid : canonical (sitePC initial.rip 71) = true) :
    Replay initial.rip (continuation initial) s (rootTrace initial.rip l)
      (rootState initial.rip kind s) ∧
    Cursor initial (scalarRootTarget kind) (rootState initial.rip kind s) := by
  have atRow : OnPong.header l + 24#64 = row l 0 := by
    simp [row,Reference.MsgField.recordAddress]
  obtain ⟨a,t⟩ := tableBase_run entry cur
  have ptr : s.regs.r15 + 23776 = OnPong.header l := by rw [work]; rfl
  have loc := congrArg (· + 8#64) ptr
  have src := (congrArg (· + 24#64) ptr).trans atRow
  rw [← byteView_read64] at off word
  obtain ⟨b,u⟩ := rootBase_run entry t loc off
  obtain ⟨c,v⟩ := scalarRoot_run entry u src word valid
  exact ⟨(a.append b).append c,v⟩

end Discv5.HandleMessage.X86_64
