import Proofs.Discv5LookupAdvanceX86_64Active

namespace Discv5.LookupAdvance.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def table (base root : Address) (s : Cpu) :=
  let t := movePC s .rcx root (sitePC base 12)
  let u := addRegister t .rcx 238000 (sitePC base 13)
  u

def tableTrace (base work : Address) : List Access :=
  [readEvent base 11 (work+8) 8,event base 12]

theorem table_run {initial s : Cpu} {work root : Address}
    (entry : SaveEntry initial) (cur : Cursor initial 11 s)
    (arg : s.regs.r15 = work) (word : s.mem.readSize .q (work+8) = root) :
    Replay initial.rip (continuation initial) s (tableTrace initial.rip work) (table initial.rip root s) ∧
      Cursor initial 13 (table initial.rip root s) := by
  have load := cur.loadAt (j := 12) entry .rcx .r15 8 4 rfl rfl
  dsimp only at load
  rw [show s.regs.get .r15 = work from arg,word] at load
  obtain ⟨b,cu⟩ := load.2.addAt (j := 13) entry .rcx 238000 7 rfl rfl
  exact ⟨load.1.append b,cu⟩

end Discv5.LookupAdvance.X86_64
