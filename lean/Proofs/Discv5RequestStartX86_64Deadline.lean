import Proofs.Discv5RequestStartX86_64Word

namespace Discv5.RequestStart.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def deadlineTrace (base work slot : Address) : List Access :=
  [readEvent base 41 (work+24) 8,event base 42,writeEvent base 43 (slot+128)]

def refreshed (base slot now : Address) (s : Cpu) :=
  let t := movePC s .rax now (sitePC base 42)
  let u := addRegister t .rax 1000 (sitePC base 43)
  putWord u (sitePC base 44) (slot+128) (now+1000)

theorem deadline_run {initial s : Cpu} {work slot now : Address}
    (entry : SaveEntry initial) (cur : Cursor initial 41 s)
    (arg : s.regs.r15 = work) (dst : s.regs.r14 = slot)
    (time : s.mem.readSize .q (work+24) = now)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (slot+128 + BitVec.ofNat 64 z)) :
    Replay initial.rip (continuation initial) s (deadlineTrace initial.rip work slot) (refreshed initial.rip slot now s) ∧
      Cursor initial 44 (refreshed initial.rip slot now s) := by
  have load := cur.loadAt (j := 42) entry .rax .r15 24 4 rfl rfl
  dsimp only at load
  rw [show s.regs.get .r15 = work from arg,time] at load
  obtain ⟨b,cu⟩ := load.2.addAt (j := 43) entry .rax 1000 6 rfl rfl
  obtain ⟨d,cv⟩ := cu.store (j := 44) entry .r14 128 (slot+128) (now+1000) 7
    (congrArg (· + 128) dst) (.inr ⟨.rax,rfl,rfl⟩) rfl sep
  exact ⟨load.1.append (b.append d),cv⟩

end Discv5.RequestStart.X86_64
