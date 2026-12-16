import ImportedProofs.Discv5SendMessage.ARM64Writes
import ImportedProofs.Discv5SendMessage.Stamp

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open Discv5.Bucket.ARM64 (continuation write64_bytes)

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}

theorem session_updates {initial : State}
    (v : l.Valid i) (found : selected i = some j)
    (entry : SaveEntry initial) (cursor : Cursor initial 29 s)
    (slotReg : s.readReg64 (.gpr 21) = (l.slot j).base)
    (workReg : s.readReg64 (.gpr 28) = l.scratch.base)
    (count : s.mem.read64 ((l.slot j).base+104) = (i.sessions j).counter)
    (now : s.mem.read64 (l.scratch.base+24) = i.now)
    (read : s.mem.canRead ((l.slot j).base+104) 8 = true)
    (readNow : s.mem.canRead (l.scratch.base+24) 8 = true)
    (write : s.mem.canWrite ((l.slot j).base+104) 8 = true)
    (writeTime : s.mem.canWrite ((l.slot j).base+64) 8 = true)
    (apart : ∀ addr, l.stateArea.Contains addr → ¬(callerCode initial).Contains addr) :
    let t := stampUpdate initial.pc (l.slot j).base i.now
      (sequenceUpdate initial.pc (l.slot j).base (i.sessions j).counter s)
    Replay initial.pc (continuation initial) s
      (sequenceTrace initial.pc (l.slot j).base ++ stampTrace initial.pc (l.slot j).base l.scratch.base) t ∧
    Cursor initial 35 t ∧
    t.readReg64 (.gpr 9) = ((i.sessions j).counter+1) ∧
    Stamped l i j code s.mem t.mem := by
  have bound := selected_bound found
  let mid := sequenceUpdate initial.pc (l.slot j).base (i.sessions j).counter s
  have seq := sequence_effect (held := (scope l code).protected) (s := s)
    initial.pc (l.slot j).base (i.sessions j).counter
  have time := stamp_effect (held := (scope l code).protected) (s := mid)
    initial.pc (l.slot j).base i.now
  have current := now_after v bound now seq
  have effect := after_stamp v bound seq time
  obtain ⟨stamp,_,counter⟩ := Layout.field_state v bound
  have disjoint {r : Crypto.Baseline.Region} (area : Within r l.stateArea) (len : r.bytes = 8) :
      ∀ k < 8, ¬(callerCode initial).Contains (r.base + BitVec.ofNat 64 k) :=
    fun k hk => apart _ (area.2 _ (Crypto.ARM64.Imported.caller_region_contains_offset _
      area.1 k (by omega)))
  have canRead : mid.mem.canRead (l.scratch.base+24) 8 = true := by
    change (s.mem.write64 _ _).canRead _ _ = true
    rw [write64_bytes]
    exact Bucket.ARM64.write_bytes_preserves_read _ _ _ _ _ readNow
  have canWrite : mid.mem.canWrite ((l.slot j).base+64) 8 = true :=
    write_grant (a := (l.slot j).base+104) (x := (i.sessions j).counter+1) writeTime
  obtain ⟨ra,ca⟩ := sequence_run entry cursor slotReg read count write (disjoint counter rfl)
  obtain ⟨rb,cb⟩ := stamp_run entry ca slotReg workReg canRead current canWrite (disjoint stamp rfl)
  exact ⟨ra.append rb,cb,rfl,effect⟩

end Discv5.SendMessage.ARM64
