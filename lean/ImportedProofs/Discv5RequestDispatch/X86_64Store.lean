import ImportedProofs.Discv5RequestDispatch.Store
import ImportedProofs.Discv5RequestDispatch.X86_64Sent

namespace Discv5.RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : Cpu} {l : Layout} {i : Input} {q : Word}
variable {auth : MsgFinish.X86_64.Authority}
variable {code : Address → Prop}

open Bucket.X86_64 (read_written_byte writeN_outside)

theorem stored (m : Mem) (a v w : Address) (n : Nat) (small : n ≤ 8)
    (agree : ∀ k < n, (w >>> (8*k)).setWidth 8 = v.extractLsb' (8*k) 8) :
    Store l code (byteView m) (byteView (m.writeN a w n)) a n v := by
  exact ⟨fun k hk => (read_written_byte m a w n k hk small).trans (agree k hk),
    fun q _ miss => writeN_outside m a q w n miss⟩

theorem store1 (m : Mem) (a v : Address) :
    Store l code (byteView m) (byteView (m.writeSize .b a (Value.trunc .b v))) a 1 v := by
  apply stored m a v (Value.trunc .b v) 1 (by decide)
  intro k hk
  change (Value.trunc .b v).extractLsb' (8*k) 8 = _
  have small : k = 0 := by omega
  rcases small with rfl
  exact mask_bits v Size.b.mask 0 (by decide)

theorem store2 (m : Mem) (a v : Address) :
    Store l code (byteView m) (byteView (m.writeSize .w a (Value.trunc .w v))) a 2 v := by
  apply stored m a v (Value.trunc .w v) 2 (by decide)
  intro k hk
  change (Value.trunc .w v).extractLsb' (8*k) 8 = _
  have small : k = 0 ∨ k = 1 := by omega
  rcases small with rfl|rfl <;> exact mask_bits v Size.w.mask _ (by decide)

theorem store4 (m : Mem) (a v : Address) :
    Store l code (byteView m) (byteView (m.writeSize .d a (Value.trunc .d v))) a 4 v := by
  apply stored m a v (Value.trunc .d v) 4 (by decide)
  intro k hk
  change (Value.trunc .d v).extractLsb' (8*k) 8 = _
  have small : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases small with rfl|rfl|rfl|rfl <;> exact mask_bits v Size.d.mask _ (by decide)

theorem store8 (m : Mem) (a v : Address) :
    Store l code (byteView m) (byteView (m.writeSize .q a v)) a 8 v := by
  apply stored m a v v 8 (by decide)
  intro k hk
  have small : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end Discv5.RequestDispatch.X86_64
