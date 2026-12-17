import ImportedProofs.Discv5RequestDispatch.Store
import ImportedProofs.Discv5RequestDispatch.ARM64Sent

namespace Discv5.RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : State} {l : Layout} {i : Input} {q : Word}
variable {code : Address → Prop}

open Copy.ARM64 (readBytes readBytes_length read_written writeBytes_outside)
open Bucket.ARM64 (wordBytes write64_bytes)

theorem written (m : Memory) (a v : Address) (bs : List (BitVec 8))
    (small : bs.length ≤ 8)
    (agree : ∀ k (hk : k < bs.length), bs[k] = v.extractLsb' (8*k) 8) :
    Store l code m (m.writeBytes a bs) a bs.length v := by
  constructor
  · intro k hk
    rw [← Reply.read_index _ _ _ _ hk]
    exact (List.getElem_of_eq (read_written m a bs (by omega)) (by rwa [readBytes_length])).trans (agree k hk)
  · intro q _ miss
    apply Crypto.ARM64.Imported.read8_of_cell
    exact writeBytes_outside m a q bs fun ⟨j,hj,eq⟩ => miss j hj eq

theorem store1 (m : Memory) (a v : Address) :
    Store l code m (m.write8 a (v.truncate 8)) a 1 v := by
  let bs := [v.extractLsb' 0 8]
  have eq : m.write8 a (v.truncate 8) = m.writeBytes a bs := by
    simp only [bs,Memory.writeBytes]
    rfl
  rw [eq]
  apply written m a v bs (by change 1 ≤ 8; decide)
  intro k hk
  change k < 1 at hk
  have small : k = 0 := by omega
  rcases small with rfl; rfl

theorem store2 (m : Memory) (a v : Address) :
    Store l code m (m.write16 a (v.truncate 16)) a 2 v := by
  let bs := [(v.truncate 16).extractLsb' 0 8, (v.truncate 16).extractLsb' 8 8]
  have eq : m.write16 a (v.truncate 16) = m.writeBytes a bs := by
    simp only [Memory.write16,bs,Memory.writeBytes,BitVec.add_zero]
  rw [eq]
  apply written m a v bs (by change 2 ≤ 8; decide)
  intro k hk
  change k < 2 at hk
  have small : k = 0 ∨ k = 1 := by omega
  rcases small with rfl|rfl <;> simp only [bs,List.getElem_cons_zero,List.getElem_cons_succ] <;> exact low_bits v _ _ (by decide)

theorem store4 (m : Memory) (a v : Address) :
    Store l code m (m.write32 a (v.truncate 32)) a 4 v := by
  let bs := [(v.truncate 32).extractLsb' 0 8, (v.truncate 32).extractLsb' 8 8, (v.truncate 32).extractLsb' 16 8, (v.truncate 32).extractLsb' 24 8]
  have eq : m.write32 a (v.truncate 32) = m.writeBytes a bs := by
    simp only [Memory.write32,bs,Memory.writeBytes,BitVec.add_zero]
    repeat rw [BitVec.add_assoc]
    rfl
  rw [eq]
  apply written m a v bs (by change 4 ≤ 8; decide)
  intro k hk
  change k < 4 at hk
  have small : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases small with rfl|rfl|rfl|rfl <;> simp only [bs,List.getElem_cons_zero,List.getElem_cons_succ] <;> exact low_bits v _ _ (by decide)

theorem store8 (m : Memory) (a v : Address) :
    Store l code m (m.write64 a v) a 8 v := by
  rw [write64_bytes]
  apply written m a v (wordBytes v) (by change 8 ≤ 8; decide)
  intro k hk
  change k < 8 at hk
  have small : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end Discv5.RequestDispatch.ARM64
