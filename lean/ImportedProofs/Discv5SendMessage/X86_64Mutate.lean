import ImportedProofs.Discv5SendMessage.X86_64Writes
import ImportedProofs.Discv5SendMessage.Stamp

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}

theorem session_updates {initial : Cpu}
    (v : l.Valid i) (found : selected i = some j)
    (entry : SaveEntry initial) (cursor : Cursor initial 28 s)
    (slotReg : s.regs.r12 = (l.slot j).base)
    (workReg : s.regs.r15 = l.scratch.base)
    (count : (byteView s.mem).read64 ((l.slot j).base+104) = (i.sessions j).counter)
    (now : (byteView s.mem).read64 (l.scratch.base+24) = i.now)
    (apart : ∀ addr, l.stateArea.Contains addr → ¬(callerCode initial).Contains addr) :
    let t := stampUpdate initial.rip (l.slot j).base i.now
      (sequenceUpdate initial.rip (l.slot j).base (i.sessions j).counter s)
    Replay initial.rip (continuation initial) s
      (sequenceTrace initial.rip (l.slot j).base ++ stampTrace initial.rip (l.slot j).base l.scratch.base) t ∧
    Cursor initial 34 t ∧
    t.regs.rsi = ((i.sessions j).counter+1) ∧
    Stamped l i j code (byteView s.mem) (byteView t.mem) := by
  have bound := selected_bound found
  let mid := sequenceUpdate initial.rip (l.slot j).base (i.sessions j).counter s
  have seq := sequence_effect (held := (scope l code).protected) (s := s)
    initial.rip (l.slot j).base (i.sessions j).counter
  have time := stamp_effect (held := (scope l code).protected) (s := mid)
    initial.rip (l.slot j).base i.now
  have current := now_after v bound now seq
  have effect := after_stamp v bound seq time
  obtain ⟨stamp,_,counter⟩ := Layout.field_state v bound
  have disjoint {r : Crypto.Baseline.Region} (area : Within r l.stateArea) (len : r.bytes = 8) :
      ∀ k < 8, ¬(callerCode initial).Contains (r.base + BitVec.ofNat 64 k) :=
    fun k hk => apart _ (area.2 _ (Crypto.ARM64.Imported.caller_region_contains_offset _
      area.1 k (by omega)))
  rw [← byteView_read64] at count current
  obtain ⟨ra,ca⟩ := sequence_run entry cursor slotReg count (disjoint counter rfl)
  obtain ⟨rb,cb⟩ := stamp_run entry ca slotReg workReg current (disjoint stamp rfl)
  exact ⟨ra.append rb,cb,rfl,effect⟩

end Discv5.SendMessage.X86_64
