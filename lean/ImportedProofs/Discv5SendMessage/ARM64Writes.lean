import ImportedProofs.Discv5SendMessage.ARM64Children
import ImportedProofs.Discv5SendMessage.Write

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open Discv5.Bucket.ARM64 (read64_write64 write64_outside)

set_option maxRecDepth 30000
set_option maxHeartbeats 500000

variable {held : Address → Prop} {s : State}

theorem word_effect (m : Memory) (a x : Address) :
    WordEffect held m (m.write64 a x) a x := by
  constructor
  · exact read64_write64 _ _ _
  · intro q _ away
    unfold Memory.read8
    rw [write64_outside _ _ _ _ away]

private theorem update_mem (s : State) (r : BitVec 5) (x pc : Address) :
    (update s r x pc).mem = s.mem := by rfl

private theorem put_mem (s : State) (pc a x : Address) :
    (putWord s pc a x).mem = s.mem.write64 a x := rfl

theorem flag_effect (base work : Address) :
    WordEffect held s.mem (flagged s base work).mem (work+1200+32) (0) := by
  simp only [flagged,put_mem,update_mem]
  exact word_effect s.mem (work+1200+32) (0)

theorem sequence_effect (base slot n : Address) :
    WordEffect held s.mem (sequenceUpdate base slot n s).mem (slot+104) (n+1#64) := by
  simp only [sequenceUpdate,put_mem,update_mem]
  exact word_effect s.mem (slot+104) (n+1#64)

theorem stamp_effect (base slot n : Address) :
    WordEffect held s.mem (stampUpdate base slot n s).mem (slot+64) (n+1#64) := by
  simp only [stampUpdate,put_mem,update_mem]
  exact word_effect s.mem (slot+64) (n+1#64)

theorem probe_effect (base work : Address)
    (grant : ∀ q, HeaderAt (work+13096) q → held q) :
    HeaderEffect held s.mem (probeHeader base work s).mem (work+13096) 48 4 := by
  simp only [probeHeader,put_mem,update_mem]
  let b := work+13096
  let t := s.mem.write64 (b+16) 4
  let u := t.write64 (b+0) 48
  exact header_effect grant
    (word_effect s.mem (b+16) 4)
    (word_effect t (b+0) 48)
    (word_effect u (b+8) 24)

theorem output_effect (base work : Address)
    (grant : ∀ q, HeaderAt (work+6776) q → held q) :
    HeaderEffect held s.mem (outputHeader base work s).mem (work+6776) 1304 0 := by
  simp only [outputHeader,put_mem,update_mem]
  let b := work+6776
  let t := s.mem.write64 (b+16) 0
  let u := t.write64 (b+0) 1304
  exact header_effect grant
    (word_effect s.mem (b+16) 0)
    (word_effect t (b+0) 1304)
    (word_effect u (b+8) 24)

end Discv5.SendMessage.ARM64
