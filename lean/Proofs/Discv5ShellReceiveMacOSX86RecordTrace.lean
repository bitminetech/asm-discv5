import Proofs.Discv5ShellReceiveMacOSX86TimeoutTrace

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

def recordTrace (s : Cpu) : List Access :=
  [⟨s.rip+686,2,some (s.regs.rdi,4),none⟩,
   ⟨s.rip+688,7,none,some (Timer.sp s+152,4)⟩,⟨s.rip+695,11,none,some (Timer.sp s+156,4)⟩,
   ⟨s.rip+706,8,none,none⟩,⟨s.rip+714,5,none,none⟩]

theorem record_trace (initial : Context s exports u) (pc : u.rip = s.rip + 686)
    (run : Segment s.rip (continuation s) u xs t) (k : xs.length = 5) :
    xs = recordTrace s := by
  let v := pollLoaded u
  let w := pollFD v
  let x := pollFlags w
  let y := pollPointer x
  have vpc : v.rip = pcAt s.rip 137 := by
    change u.rip + 2 = s.rip + 688#64
    rw [pc, BitVec.add_assoc]; rfl
  have wpc : w.rip = pcAt s.rip 138 := by
    change u.rip + 2 + 7 = s.rip + 695#64
    simp [pc, BitVec.add_assoc]
  have xpc : x.rip = pcAt s.rip 139 := by
    change u.rip + 2 + 7 + 11 = s.rip + 706#64
    simp [pc, BitVec.add_assoc]
  have ypc : y.rip = pcAt s.rip 140 := by
    change u.rip + 2 + 7 + 11 + 8 = s.rip + 714#64
    simp [pc, BitVec.add_assoc]
  obtain ⟨_,rfl,n,tail⟩ := run.uncons 136 pc (n := 4) k
  rw [(poll_setup_execution u initial.live).1] at tail
  obtain ⟨_,rfl,m,next⟩ := tail.uncons 137 vpc (n := 3) n
  rw [(poll_setup_execution v initial.live).2.1] at next
  obtain ⟨_,rfl,q,last⟩ := next.uncons 138 wpc (n := 2) m
  rw [(poll_setup_execution w initial.live).2.2.1] at last
  have mid : (step (instruction 139) x).rip = pcAt s.rip 140 := by
    rw [(poll_setup_execution x initial.live).2.2.2.1]; exact ypc
  rw [last.two 139 140 xpc mid q,(poll_setup_execution x initial.live).2.2.2.1]
  have decode : instruction 136 = ⟨.mov .d (.reg .rax) (.mem {base := some .rbx}), 2⟩ ∧
      instruction 137 = ⟨.mov .d (.mem (atStack 152)) (.reg .rax), 7⟩ ∧
      instruction 138 = ⟨.mov .d (.mem (atStack 156)) (.imm 1), 11⟩ ∧
      instruction 139 = ⟨.lea .q .rdi (atStack 152), 8⟩ ∧
      instruction 140 = ⟨.mov .d (.reg .rsi) (.imm 1), 5⟩ := by decide +kernel
  obtain ⟨a,b,c,d,e⟩ := decode
  rw [a,b,c,d,e]
  simp [observe,recordTrace,atStack,Ea.addr,Ea.offset,Regs.get,initial.socket,
    initial.stack,v,w,x,pollLoaded,pollFD,pollFlags,pollPointer,Regs.set,pc,BitVec.add_assoc,Timer.sp]

end Discv5.ShellReceive.MacOS.X86_64
