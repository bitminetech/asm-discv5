import Proofs.Discv5RequestEndX86_64Increment

namespace Discv5.RequestEnd.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def clockTrace (base work : Address) : List Access := [⟨sitePC base 29,4,some ((work+24#64),8),none⟩]

def clockState (base now : Address) (s : Cpu) :=
  movePC s .rcx now (sitePC base 30)

theorem clock_run {initial s : Cpu} {work now : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 29 s) (arg : s.regs.r15 = work)
    (word : s.mem.readSize .q (work+24) = now) :
    Replay initial.rip (continuation initial) s (clockTrace initial.rip work) (clockState initial.rip now s) ∧
      Cursor initial 30 (clockState initial.rip now s) := by
  have path := cur.loadAt (j := 30) entry .rcx .r15 24 4 rfl rfl
  dsimp only at path
  rw [show s.regs.get .r15 = work from arg,word] at path
  exact path

def timestampTrace (base q : Address) : List Access := [⟨sitePC base 30,7,none,some ((q+128#64),8)⟩]

def timestampState (base q v : Address) (s : Cpu) :=
  putWord s (sitePC base 31) (q+128#64) v

theorem timestamp_run {initial s : Cpu} {q v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 30 s) (arg : s.regs.r13 = q) (value : s.regs.rcx = v)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains ((q+128#64) + BitVec.ofNat 64 z)) :
    Replay initial.rip (continuation initial) s (timestampTrace initial.rip q) (timestampState initial.rip q v s) ∧
      Cursor initial 31 (timestampState initial.rip q v s) := by
  exact cur.store (j := 31) entry .r13 128 (q+128#64) v 7
    (congrArg (fun a => a+128#64) arg) (.inr ⟨.rcx,rfl,value⟩) rfl sep

def answerTrace (base q : Address) : List Access := [⟨sitePC base 56,4,none,some ((q+104#64),8)⟩]

def answerState (base q v : Address) (s : Cpu) :=
  putWord s (sitePC base 57) (q+104#64) v

theorem answer_run {initial s : Cpu} {q v : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 56 s) (arg : s.regs.rax = q) (value : s.regs.rcx = v)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains ((q+104#64) + BitVec.ofNat 64 z)) :
    Replay initial.rip (continuation initial) s (answerTrace initial.rip q) (answerState initial.rip q v s) ∧
      Cursor initial 57 (answerState initial.rip q v s) := by
  exact cur.store (j := 57) entry .rax 104 (q+104#64) v 4
    (congrArg (fun a => a+104#64) arg) (.inr ⟨.rcx,rfl,value⟩) rfl sep

end Discv5.RequestEnd.X86_64
