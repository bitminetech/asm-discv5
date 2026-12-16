import Proofs.Discv5NodesRecordARM64ShortRead

namespace Discv5.NodesRecord.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.Bucket.ARM64 (add_imm)
open Discv5.Model.Closer.ARM64 (compareFlags)

set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

def scanStartTrace (base req : Address) : List Access :=
  [⟨sitePC base 65,some (req+136#64,1),none⟩,mark base 66]

def scanStart (s : State) (base req : Address) :=
  let a := update s 10 ((s.mem.read8 (req+136#64)).zeroExtend 64) (sitePC base 66)
  update a 11 (req+140#64) (sitePC base 67)

theorem scan_start {initial s : State} {req : Address} (entry : SaveEntry initial)
    (cursor : Cursor initial 65 s) (request : s.readReg64 (.gpr 20) = req)
    (grant : s.mem.canRead (req+136#64) 1 = true) :
    Replay initial.pc (continuation initial) s (scanStartTrace initial.pc req) (scanStart s initial.pc req) ∧
    Cursor initial 67 (scanStart s initial.pc req) := by
  let a := update s 10 ((s.mem.read8 (req+136#64)).zeroExtend 64) (sitePC initial.pc 66)
  have load : (program initial.pc).evalInst instructions[65]! s = a := by
    rw [load_count _ _ (by rw [request]; exact grant),request,cursor.pc,site_edge _ 65 66 _ rfl]
  have obs : observe s instructions[65]! = ⟨sitePC initial.pc 65,some (req+136#64,1),none⟩ := by
    change (⟨s.pc,some (s.readReg64 (.gpr 20)+136#64,1),none⟩ : Access) = _
    rw [request,cursor.pc]
  have r65 := retire_at entry 65 cursor.image cursor.live cursor.pc load
  change Replay _ _ s [observe s instructions[65]!] a at r65
  rw [obs] at r65
  have c66 : Cursor initial 66 a := ⟨rfl,cursor.live,cursor.image⟩
  obtain ⟨r66,c67⟩ := c66.reg (j := 67) entry 11 (req+140#64)
    ((add_imm initial.pc a (.gpr 11) (.gpr 20) 140).trans
      (congrArg (fun x => (a.writeReg64 (.gpr 11) (x+140#64)).advancePC) request)) rfl rfl
  exact ⟨r65.append r66,c67⟩

end Discv5.NodesRecord.ARM64
