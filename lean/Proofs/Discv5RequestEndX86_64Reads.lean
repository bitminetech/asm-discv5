import Proofs.Discv5RequestEndX86_64Fields

namespace Discv5.RequestEnd.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def purposeTrace (base q : Address) : List Access := [⟨sitePC base 11,5,some ((q+126),1),none⟩]

def purposeState (base : Address) (v : BitVec 8) (s : Cpu) :=
  movePC s .r12 (v.zeroExtend 64) (sitePC base 12)

theorem purpose_run {initial s : Cpu} {q : Address} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 11 s) (arg : s.regs.rbx = q)
    (word : s.mem.read (q+126) = v) :
    Replay initial.rip (continuation initial) s (purposeTrace initial.rip q) (purposeState initial.rip v s) ∧
      Cursor initial 12 (purposeState initial.rip v s) := by
  have path := cur.load8 (j := 12) entry .r12 .rbx 126 5 rfl rfl
  dsimp only at path
  rw [show s.regs.get .rbx = q from arg,word] at path
  exact path

def failureTrace (base q : Address) : List Access := [⟨sitePC base 26,5,some ((q+107),1),none⟩]

def failureState (base : Address) (v : BitVec 8) (s : Cpu) :=
  movePC s .rax (v.zeroExtend 64) (sitePC base 27)

theorem failure_run {initial s : Cpu} {q : Address} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 26 s) (arg : s.regs.r13 = q)
    (word : s.mem.read (q+107) = v) :
    Replay initial.rip (continuation initial) s (failureTrace initial.rip q) (failureState initial.rip v s) ∧
      Cursor initial 27 (failureState initial.rip v s) := by
  have path := cur.load8 (j := 27) entry .rax .r13 107 5 rfl rfl
  dsimp only at path
  rw [show s.regs.get .r13 = q from arg,word] at path
  exact path

def indexTrace (base q : Address) : List Access := [⟨sitePC base 41,4,some ((q+127),1),none⟩]

def indexState (base : Address) (v : BitVec 8) (s : Cpu) :=
  movePC s .rax (v.zeroExtend 64) (sitePC base 42)

theorem index_run {initial s : Cpu} {q : Address} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 41 s) (arg : s.regs.rbx = q)
    (word : s.mem.read (q+127) = v) :
    Replay initial.rip (continuation initial) s (indexTrace initial.rip q) (indexState initial.rip v s) ∧
      Cursor initial 42 (indexState initial.rip v s) := by
  have path := cur.load8 (j := 42) entry .rax .rbx 127 4 rfl rfl
  dsimp only at path
  rw [show s.regs.get .rbx = q from arg,word] at path
  exact path

end Discv5.RequestEnd.X86_64
