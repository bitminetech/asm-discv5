import Proofs.Discv5ShellReceiveMacOSX86AccessCut

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

def deadlineTrace (s : Cpu) : List Access :=
  [⟨s.rip+31,4,some (s.regs.rsi,8),none⟩,⟨s.rip+35,10,none,none⟩]

def horizonTrace (base : Val) : List Access :=
  [⟨base+45,3,none,none⟩,⟨base+48,6,none,none⟩]

def compareTrace (base : Val) : List Access :=
  [⟨base+54,3,none,none⟩,⟨base+57,6,none,none⟩]

theorem deadline_trace (post : ClockResult s exports c u)
    (run : Segment s.rip (continuation s) u xs v) (size : xs.length = 2) : xs = deadlineTrace s := by
  have pc : u.rip = s.rip + 31 := post.next
  have mid : (readDeadline u).rip = s.rip + 35 := by
    change u.rip + 4 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have next : (step (instruction 11) u).rip = pcAt s.rip 12 := by
    rw [(deadline_moves u post.live).1]
    exact mid
  have load : instruction 11 = ⟨.mov .q (.reg .rdx) (.mem {base := some .rbp}), 4⟩ := by decide +kernel
  have max : instruction 12 = ⟨.mov .q (.reg .rcx) (.imm maxMillisecond), 10⟩ := by decide +kernel
  rw [run.two 11 12 post.next next size, (deadline_moves u post.live).1, load, max]
  simp [deadlineTrace,observe,Ea.addr,Ea.offset,Regs.get,post.argument,pc,mid]

theorem horizon_trace (live : u.ms = none) (pc : u.rip = base + 45)
    (run : Segment base stop u xs v) (size : xs.length = 2) : xs = horizonTrace base := by
  have cmp : instruction 13 = ⟨.bin .cmp .q (.reg .rdx) (.reg .rcx), 3⟩ := by decide +kernel
  have branch : instruction 14 = ⟨.jcc .a 623, 6⟩ := by decide +kernel
  have next : (step (instruction 13) u).rip = pcAt base 14 := by
    rw [cmp,compare_deadline _ _ live]
    change u.rip + 3 = base + 48#64
    rw [pc,BitVec.add_assoc]
    rfl
  rw [run.two 13 14 pc next size,cmp,branch,compare_deadline _ _ live]
  change [Access.mk u.rip 3 none none,⟨u.rip + 3,6,none,none⟩] = _
  rw [pc,BitVec.add_assoc]
  rfl

theorem compare_trace (live : u.ms = none) (pc : u.rip = base + 54)
    (run : Segment base stop u xs v) (size : xs.length = 2) : xs = compareTrace base := by
  have cmp : instruction 15 = ⟨.bin .cmp .q (.reg .rdx) (.reg .rax), 3⟩ := by decide +kernel
  have branch : instruction 16 = ⟨.jcc .be 621, 6⟩ := by decide +kernel
  have next : (step (instruction 15) u).rip = pcAt base 16 := by
    rw [cmp,compare_deadline _ _ live]
    change u.rip + 3 = base + 57#64
    rw [pc,BitVec.add_assoc]
    rfl
  rw [run.two 15 16 pc next size,cmp,branch,compare_deadline _ _ live]
  change [Access.mk u.rip 3 none none,⟨u.rip + 3,6,none,none⟩] = _
  rw [pc,BitVec.add_assoc]
  rfl

end Discv5.ShellReceive.MacOS.X86_64
