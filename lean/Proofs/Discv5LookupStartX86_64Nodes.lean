import Proofs.Discv5LookupStartX86_64Activate

namespace Discv5.LookupStart.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def nodes (base root : Address) (s : Cpu) :=
  let t := movePC s .r13 root (sitePC base 31)
  let u := addRegister t .r13 2096 (sitePC base 32)
  movePC u .r14 442 (sitePC base 33)

def nodesTrace (base work : Address) : List Access :=
  [readEvent base 30 (work+8) 8,event base 31,event base 32]

theorem nodes_run {initial s : Cpu} {work root : Address}
    (entry : SaveEntry initial) (cur : Cursor initial 30 s)
    (arg : s.regs.r15 = work) (word : s.mem.readSize .q (work+8) = root) :
    Replay initial.rip (continuation initial) s (nodesTrace initial.rip work) (nodes initial.rip root s) ∧
      Cursor initial 33 (nodes initial.rip root s) := by
  have load := cur.loadAt (j := 31) entry .r13 .r15 8 4 rfl rfl
  dsimp only at load
  rw [show s.regs.get .r15 = work from arg,word] at load
  obtain ⟨b,cu⟩ := load.2.addAt (j := 32) entry .r13 2096 7 rfl rfl
  obtain ⟨d,cv⟩ := cu.immAt (j := 33) entry .r14 442 6 rfl rfl
  exact ⟨load.1.append (b.append d),cv⟩

end Discv5.LookupStart.X86_64
