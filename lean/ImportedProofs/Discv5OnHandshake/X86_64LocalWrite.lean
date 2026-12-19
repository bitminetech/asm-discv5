import ImportedProofs.Discv5OnHandshake.Store
import ImportedProofs.Discv5OnHandshake.X86_64Data
import ImportedProofs.Discv5PacketEncode.X86_64Views

namespace Discv5.OnHandshake.X86_64
open Crypto.Baseline (Region Address)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open OnMessagePacket (Retained marker marker_inside)
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Bucket.X86_64 (read_write_word writeN_outside)

set_option maxRecDepth 30000
set_option maxHeartbeats 1800000

variable {l : Layout} {d : SendMessage.Input} {addr value pc : Address}
  {s : Cpu}

theorem local_write (valid : (Region.mk addr 8).Valid) :
    Store l (byteView s.mem) (byteView (putWord s pc addr value).mem) addr value := by
  refine ⟨?_,?_⟩
  · change (byteView (s.mem.writeSize .q addr value)).read64 addr = value
    rw [← byteView_read64,read_write_word]
  intro a _ away
  apply writeN_outside _ _ _ _ 8
  intro k hk eq
  exact away (eq.symm ▸ caller_region_contains_offset _ valid k hk)

theorem initialize_store (v : l.Valid d) :
    Store l (byteView s.mem) (byteView (putWord s pc (arena l).base 10240).mem)
      (arena l).base 10240 :=
  local_write (scratch_header v).1

theorem consume_store {j : Nat} (v : l.Valid d) (bound : j < 32) :
    Consumed l j (byteView s.mem) (byteView (putWord s pc (marker l j).base 0).mem) :=
  local_write (marker_inside v bound).1

end Discv5.OnHandshake.X86_64
