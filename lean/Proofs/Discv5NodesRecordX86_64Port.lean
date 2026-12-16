import Proofs.Discv5NodesRecordX86_64Gate

namespace Discv5.NodesRecord.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

def portTarget (port : Address) : Site := if 1024 < port.toNat then 49 else 96

def portTrace (base work : Address) : List Access :=
  [⟨sitePC base 47,11,some (work+13240#64,8),none⟩,event base 48]

def portState (s : Cpu) (base port : Address) :=
  {s with flags := Flags.sub .q port 1024 s.flags, rip := sitePC base (portTarget port)}

theorem port_run {initial s : Cpu} {work port : Address} (entry : SaveEntry initial)
    (cursor : Cursor initial 47 s) (workspace : s.regs.r15 = work)
    (data : s.mem.readSize .q (work+13240#64) = port)
    (canonicalExit : canonical (sitePC initial.rip 96) = true) :
    Replay initial.rip (continuation initial) s (portTrace initial.rip work) (portState s initial.rip port) ∧
    Cursor initial (portTarget port) (portState s initial.rip port) := by
  let t := {s with flags := Flags.sub .q port 1024 s.flags, rip := sitePC initial.rip 48}
  let ea : Ea := {base := some .r15,disp := 13240}
  have eff : step (instructionAt 47) s = t := by
    change step ⟨.bin .cmp .q (.mem ea) (.imm 1024),11⟩ s = _
    rw [step_cmp_mem_imm .q ea 1024 cursor.live rfl,cursor.pc,site_add _ 47 48 _ rfl]
    simp [t,ea,Ea.addr,Ea.offset,Regs.get,Value.trunc,Size.mask,workspace,data]
  have obs : observe s (instructionAt 47) = ⟨sitePC initial.rip 47,11,some (work+13240#64,8),none⟩ := by
    change (⟨s.rip,11,some (s.regs.r15+0#64+13240#64,8),none⟩ : Access) = _
    rw [cursor.pc,workspace,BitVec.add_zero]
  have r47 := cursor.instruction entry eff obs
  have c48 : Cursor initial 48 t := ⟨rfl,cursor.live,cursor.image⟩
  have high : Cc.a.eval t.flags = decide (1024 < port.toNat) :=
    ChallengeFind.X86_64.above port 1024 s.flags
  have low : Cc.be.eval t.flags = !decide (1024 < port.toNat) := by
    rw [← high]
    change (t.flags.cf || t.flags.zf) = !(!t.flags.cf && !t.flags.zf)
    cases t.flags.cf <;> cases t.flags.zf <;> rfl
  have jump : step (instructionAt 48) t = portState s initial.rip port := by
    have ok (_ : Cc.be.eval t.flags = true) : canonical (t.rip + BitVec.ofNat 64 6 + 204) = true := by
      rw [c48.pc,BitVec.add_assoc,site_add _ 48 96 _ rfl]
      exact canonicalExit
    change step ⟨.jcc .be 204,6⟩ t = t.setRip (sitePC initial.rip (portTarget port))
    rw [step_jcc .be 204 c48.live ok,low,portTarget]
    by_cases h : 1024 < port.toNat
    · rw [if_neg (by simp [h]),if_pos h,c48.pc,site_add _ 48 49 _ rfl]
      rfl
    · rw [if_pos (by simp [h]),if_neg h,c48.pc,BitVec.add_assoc,site_add _ 48 96 _ rfl]
      rfl
  have r48 := c48.instruction entry jump (show observe t (instructionAt 48) = event initial.rip 48 from rfl)
  exact ⟨r47.append r48,rfl,cursor.live,cursor.image⟩

end Discv5.NodesRecord.X86_64
