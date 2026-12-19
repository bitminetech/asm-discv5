import ImportedProofs.Discv5OnHandshake.Store
import ImportedProofs.Discv5OnHandshake.RISCV64Data
import ImportedProofs.Discv5PacketEncode.RISCV64Views

namespace Discv5.OnHandshake.RISCV64
open Crypto.Baseline (Region Address)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open OnMessagePacket (Retained marker marker_inside)
open SendMessage (Layout)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement patchWord patch_word_outside)
open PacketEncode.RISCV64 (ramView read_word patch_word_byte)

set_option maxRecDepth 30000
set_option maxHeartbeats 1800000

variable {l : Layout} {d : SendMessage.Input} {addr value pc : Address}
  {p : Placement} {s : Machine} {idx : SiteIndex}

structure WordMapping (l : Layout) (p : Placement) (addr : Address) : Prop where
  contiguous : ∀ k < 8, p.physical (addr + BitVec.ofNat 64 k) = p.physical addr + BitVec.ofNat 64 k
  unique : ∀ a, Retained l a → ∀ k < 8, p.physical a = p.physical (addr + BitVec.ofNat 64 k) →
    a = addr + BitVec.ofNat 64 k

theorem local_write (mapping : WordMapping l p addr) (valid : (Region.mk addr 8).Valid) :
    Store l (ramView p s) (ramView p (storedWord p pc idx s addr value)) addr value := by
  refine ⟨read_word _ _ _ ?_,?_⟩
  · intro k hk
    change ((patchWord s (p.physical addr) value).mem[(p.physical
      (addr + BitVec.ofNat 64 k)).toNat]?).getD 0 = _
    rw [mapping.contiguous k hk,patch_word_byte _ _ _ _ hk]
    rfl
  · intro a keep away
    change ((patchWord s (p.physical addr) value).mem[(p.physical a).toNat]?).getD 0 =
      (s.mem[(p.physical a).toNat]?).getD 0
    rw [patch_word_outside]
    intro k hk eq
    rw [← mapping.contiguous k hk] at eq
    rw [mapping.unique a keep k hk eq] at away
    exact away (caller_region_contains_offset _ valid k hk)

theorem initialize_store (v : l.Valid d) (mapping : WordMapping l p (arena l).base) :
    Store l (ramView p s) (ramView p (storedWord p pc 31 s (arena l).base 10240))
      (arena l).base 10240 :=
  local_write mapping (scratch_header v).1

theorem consume_store {j : Nat} (v : l.Valid d) (bound : j < 32) (mapping : WordMapping l p (marker l j).base) :
    Consumed l j (ramView p s) (ramView p (storedWord p pc 112 s (marker l j).base 0)) :=
  local_write mapping (marker_inside v bound).1

end Discv5.OnHandshake.RISCV64
