import Proofs.Discv5OnPingX86_64Read

namespace Discv5.OnPing.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

variable {initial s : Cpu} {work state seq endpoint port : Address}

def sequenceCall (base state seq : Address) (s : Cpu) :=
  let t := movePC s .rdi s.regs.rax (sitePC base 19)
  let u := movePC t .rax state (sitePC base 20)
  let v := movePC u .rsi seq (sitePC base 21)
  (v.push .q (sitePC base 22)).setRip (childPC base .scalar)

def sequenceEvents (base work state sp : Address) : List Access :=
  [event base 18,⟨sitePC base 19,4,some (work+8#64,8),none⟩,⟨sitePC base 20,4,some (state+104#64,8),none⟩,⟨sitePC base 21,5,none,some (sp-8,8)⟩]

theorem sequence_call (entry : SaveEntry initial) (cur : Cursor initial 18 s)
    (arg : s.regs.get .r15 = work)
    (word0 : s.mem.readSize .q (work+8#64) = state)
    (word1 : s.mem.readSize .q (state+104#64) = seq)
    (valid : canonical (childPC initial.rip .scalar) = true) :
    Replay initial.rip (continuation initial) s (sequenceEvents initial.rip work state s.regs.rsp)
      (sequenceCall initial.rip state seq s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 19) entry .rdi .rax 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.readAt (j := 20) entry .rax .r15 4 8 work state
    rfl rfl arg word0
  obtain ⟨r2,c3⟩ := c2.readAt (j := 21) entry .rsi .rax 4 104 state seq
    rfl rfl rfl word1
  have jump := c3.call (j := 22) entry .scalar (-12343) rfl rfl rfl valid
  exact r0.append (r1.append (r2.append jump))

def portCall (base port : Address) (s : Cpu) :=
  let t := movePC s .rdi s.regs.rax (sitePC base 30)
  let u := movePC t .rsi port (sitePC base 31)
  (u.push .q (sitePC base 32)).setRip (childPC base .scalar)

def portEvents (base endpoint sp : Address) : List Access :=
  [event base 29,⟨sitePC base 30,3,some (endpoint+0#64,8),none⟩,⟨sitePC base 31,5,none,some (sp-8,8)⟩]

theorem port_call (entry : SaveEntry initial) (cur : Cursor initial 29 s)
    (arg : s.regs.get .rbx = endpoint)
    (word0 : s.mem.readSize .q (endpoint+0#64) = port)
    (valid : canonical (childPC initial.rip .scalar) = true) :
    Replay initial.rip (continuation initial) s (portEvents initial.rip endpoint s.regs.rsp)
      (portCall initial.rip port s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 30) entry .rdi .rax 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.readAt (j := 31) entry .rsi .rbx 3 0 endpoint port
    rfl rfl arg word0
  have jump := c2.call (j := 32) entry .scalar (-12385) rfl rfl rfl valid
  exact r0.append (r1.append jump)

end Discv5.OnPing.X86_64
