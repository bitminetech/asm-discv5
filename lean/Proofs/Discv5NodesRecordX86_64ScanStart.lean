import Proofs.Discv5NodesRecordX86_64ShortRead

namespace Discv5.NodesRecord.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

def scanStartTrace (base req : Address) : List Access :=
  [⟨sitePC base 52,7,some (req+136#64,1),none⟩,event base 53]

def scanStart (s : Cpu) (base req : Address) :=
  let a := movePC s .rcx ((s.mem.read (req+136#64)).zeroExtend 64) (sitePC base 53)
  movePC a .rdx (req+140#64) (sitePC base 54)

theorem scan_start {initial s : Cpu} {req : Address} (entry : SaveEntry initial)
    (cursor : Cursor initial 52 s) (request : s.regs.rbp = req) :
    Replay initial.rip (continuation initial) s (scanStartTrace initial.rip req) (scanStart s initial.rip req) ∧
    Cursor initial 54 (scanStart s initial.rip req) := by
  have step := cursor.movxAt (j := 53) entry .b .rcx (relative .rbp 136) 7 (req+136#64)
    (.inl rfl) rfl rfl (by simp [relative,Ea.addr,Ea.offset,Regs.get,request]) rfl
  dsimp only at step
  rw [show s.regs.get .rcx = s.regs.rcx from rfl,load_count] at step
  obtain ⟨r52,c53⟩ := step
  have path := c53.leaAt (j := 54) entry .rdx .rbp 140 7 rfl rfl
  dsimp only at path
  rw [show (movePC s .rcx ((s.mem.read (req+136#64)).zeroExtend 64) (sitePC initial.rip 53)).regs.get .rbp = req
    from request] at path
  exact ⟨r52.append path.1,path.2⟩

end Discv5.NodesRecord.X86_64
