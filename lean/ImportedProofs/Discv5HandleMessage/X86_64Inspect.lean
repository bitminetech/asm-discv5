import ImportedProofs.Discv5HandleMessage.X86_64Root

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}

def checkKindTrace (base q : Address) :=
  idBaseTrace base ++ nestedIdTrace base q

def checkKindState (base kind : Address) (s : Cpu) :=
  let u := idBaseState base s
  nestedIdState base kind u

theorem checkKind_run {q kind : Address} (entry : SaveEntry initial) (cur : Cursor initial 38 s)
    (arg : s.regs.rax = q)
    (word : (byteView s.mem).read64 q = kind)
    (valid : canonical (sitePC initial.rip 71) = true) :
    Replay initial.rip (continuation initial) s (checkKindTrace initial.rip q)
      (checkKindState initial.rip kind s) ∧
    Cursor initial (nestedIdTarget kind) (checkKindState initial.rip kind s) := by
  rw [← byteView_read64] at word
  obtain ⟨b,u⟩ := idBase_run entry cur
  obtain ⟨c,t⟩ := nestedId_run entry u arg word valid
  exact ⟨b.append c,t⟩

def checkSizeTrace (base q : Address) :=
  idLengthTrace base (q + 16#64) ++ longIdTrace base

def checkSizeState (base length : Address) (s : Cpu) :=
  let t := idLengthState base length s
  longIdState base length t

theorem checkSize_run {q length : Address} (entry : SaveEntry initial) (cur : Cursor initial 41 s)
    (arg : s.regs.r14 = q)
    (word : (byteView s.mem).read64 (q + 16#64) = length)
    (valid : canonical (sitePC initial.rip 71) = true) :
    Replay initial.rip (continuation initial) s (checkSizeTrace initial.rip q)
      (checkSizeState initial.rip length s) ∧
    Cursor initial (longIdTarget length) (checkSizeState initial.rip length s) := by
  rw [← byteView_read64] at word
  obtain ⟨a,t⟩ := idLength_run entry cur (congrArg (· + 16#64) arg) word
  obtain ⟨c,v⟩ := longId_run (v := length) entry t rfl valid
  exact ⟨a.append c,v⟩

end Discv5.HandleMessage.X86_64
