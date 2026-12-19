import ImportedProofs.Discv5OnHandshake.Store
import ImportedProofs.Discv5OnHandshake.ARM64Data
import ImportedProofs.Discv5PacketEncode.ARM64Views

namespace Discv5.OnHandshake.ARM64
open Crypto.Baseline (Region Address)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open OnMessagePacket (Retained marker marker_inside)
open SendMessage (Layout)
open Arm64
open Discv5.Bucket.ARM64 (read64_write64 write64_outside)

set_option maxRecDepth 30000
set_option maxHeartbeats 1800000

variable {l : Layout} {d : SendMessage.Input} {addr value pc : Address}
  {s : State}

theorem local_write (valid : (Region.mk addr 8).Valid) :
    Store l s.mem (putWord s pc addr value).mem addr value := by
  refine ⟨read64_write64 _ _ _,?_⟩
  intro a _ away
  change (s.mem.write64 addr value).read8 a = _
  unfold Memory.read8
  rw [write64_outside]
  rintro ⟨k,hk,eq⟩
  exact away (eq.symm ▸ caller_region_contains_offset _ valid k hk)

theorem initialize_store (v : l.Valid d) :
    Store l s.mem (putWord s pc (arena l).base 10240).mem
      (arena l).base 10240 :=
  local_write (scratch_header v).1

theorem consume_store {j : Nat} (v : l.Valid d) (bound : j < 32) :
    Consumed l j s.mem (putWord s pc (marker l j).base 0).mem :=
  local_write (marker_inside v bound).1

end Discv5.OnHandshake.ARM64
