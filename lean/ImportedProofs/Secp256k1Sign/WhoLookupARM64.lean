import ImportedProofs.Secp256k1Sign.WhoFindARM64
import ImportedProofs.Secp256k1Sign.WhoOpenARM64

namespace Discv5.OnWhoareyou.ARM64.Lookup

open Arm64
open Discv5.Baseline (Address)
open Discv5.RequestFind (requestsOffset)
open RequestFind.ARM64

set_option maxRecDepth 42000
set_option maxHeartbeats 2500000

variable {p q : Unit} {i j : Input} {base sp back : Address}
  {s t u v : State} {xs ys : List RequestFind.ARM64.Access}

variable {k : Nat}

theorem Ran.slot (h : Ran p base sp back i s t xs) :
    slotAddress (table s) k = OnWhoareyou.request i k := by
  rw [h.loan.table]
  exact slot_offset i k

theorem Ran.marker (h : Ran p base sp back i s t xs) (matchSlot : find i = some k) :
    t.mem.read8 (pointer i + 124#64) = (slots i k).marker := by
  have hk : k < RequestFind.slotCount := (hits matchSlot).2.1
  rw [pointer_slot matchSlot,← h.slot,← h.loan.reads.marker k hk]
  have pos := table_byte h.loan.entry hk (off := 124) (by decide)
  have same := h.safe.2.1 _ (h.loan.entry.stackTable _ pos)
  change t.mem.read8 _ = s.mem.read8 _
  unfold Memory.read8
  erw [same]
  rfl

theorem Ran.readable (h : Ran p base sp back i s t xs) (matchSlot : find i = some k) :
    t.mem.canRead (pointer i + 124) 1 = true := by
  have hk : k < RequestFind.slotCount := (hits matchSlot).2.1
  rw [pointer_slot matchSlot,← h.slot]
  have read := h.loan.entry.markerRead k hk
  simp [Memory.canRead,Memory.allPerm,Memory.allNoLazyFree,Memory.isLazyFree,h.safe.2.2] at read ⊢
  erw [h.safe.2.1 _ (h.loan.entry.stackTable _ (table_byte h.loan.entry hk (off := 124) (by decide)))]
  exact read

theorem Ran.test (l : LinkLayout) (start : Address) (h : Ran p base sp (start + 40) i s t xs) :
    Crypto.ARM64.Imported.runDecoded (block l (.test .found)) t =
      t.setPC (start + if pointer i = 0#64 then 556 else 44) := by
  rw [found_check l t start (h.abi.1.trans h.loan.back),h.result]

end Discv5.OnWhoareyou.ARM64.Lookup
