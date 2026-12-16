import ImportedProofs.Discv5SendMessage.X86_64Children
import ImportedProofs.Discv5SendMessage.Write

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside)

set_option maxRecDepth 30000
set_option maxHeartbeats 2700000

variable {held : Address → Prop} {s : Cpu}

theorem word_effect (m : Mem) (a x : Address) :
    WordEffect held (byteView m) (byteView (m.writeSize .q a x)) a x := by
  constructor
  · rw [← byteView_read64,read_write_word]
  · intro q _ away
    exact writeN_outside _ _ _ _ 8 (fun k hk eq => away ⟨k,hk,eq⟩)

theorem flag_effect (base work : Address) :
    WordEffect held (byteView s.mem) (byteView (flagged s base work).mem) (work+1200+32) (0) :=
  word_effect s.mem (work+1200+32) (0)

theorem sequence_effect (base slot n : Address) :
    WordEffect held (byteView s.mem) (byteView (sequenceUpdate base slot n s).mem) (slot+104) (n+1) :=
  word_effect s.mem (slot+104) (n+1)

theorem stamp_effect (base slot n : Address) :
    WordEffect held (byteView s.mem) (byteView (stampUpdate base slot n s).mem) (slot+64) (n+1) :=
  word_effect s.mem (slot+64) (n+1)

theorem probe_effect (base work : Address)
    (grant : ∀ q, HeaderAt (work+13096) q → held q) :
    HeaderEffect held (byteView s.mem) (byteView (probeHeader base work s).mem) (work+13096) 48 4 := by
  let b := work+13096
  let t := s.mem.writeSize .q (b+16) 4
  let u := t.writeSize .q (b+0) 48
  exact header_effect grant
    (word_effect s.mem (b+16) 4)
    (word_effect t (b+0) 48)
    (word_effect u (b+8) 24)

theorem output_effect (base work : Address)
    (grant : ∀ q, HeaderAt (work+6776) q → held q) :
    HeaderEffect held (byteView s.mem) (byteView (outputHeader base work s).mem) (work+6776) 1304 0 := by
  let b := work+6776
  let t := s.mem.writeSize .q (b+16) 0
  let u := t.writeSize .q (b+0) 1304
  exact header_effect grant
    (word_effect s.mem (b+16) 0)
    (word_effect t (b+0) 1304)
    (word_effect u (b+8) 24)

end Discv5.SendMessage.X86_64
