import Proofs.Discv5LookupStartX86_64Active

namespace Discv5.LookupStart.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def table (base root : Address) (s : Cpu) :=
  let t := movePC s .rbp root (sitePC base 10)
  let u := addRegister t .rbp 238000 (sitePC base 11)
  movePC u .r12 4 (sitePC base 12)

def tableTrace (base work : Address) : List Access :=
  [readEvent base 9 (work+8) 8,event base 10,event base 11]

theorem table_run {initial s : Cpu} {work root : Address}
    (entry : SaveEntry initial) (cur : Cursor initial 9 s)
    (arg : s.regs.r15 = work) (word : s.mem.readSize .q (work+8) = root) :
    Replay initial.rip (continuation initial) s (tableTrace initial.rip work) (table initial.rip root s) ∧
      Cursor initial 12 (table initial.rip root s) := by
  have load := cur.loadAt (j := 10) entry .rbp .r15 8 4 rfl rfl
  dsimp only at load
  rw [show s.regs.get .r15 = work from arg,word] at load
  obtain ⟨b,cu⟩ := load.2.addAt (j := 11) entry .rbp 238000 7 rfl rfl
  obtain ⟨d,cv⟩ := cu.immAt (j := 12) entry .r12 4 6 rfl rfl
  exact ⟨load.1.append (b.append d),cv⟩

end Discv5.LookupStart.X86_64
