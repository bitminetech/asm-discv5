import Proofs.Discv5NodesRecordCounter
import Proofs.Discv5NodesRecordRISCV64Found
import Proofs.Discv5OnAddNodeRISCV64Snapshot
import Proofs.Discv5NodesRecordRISCV64Large
import Proofs.Discv5OnAddNodeRISCV64Readback

namespace Discv5.NodesRecord.RISCV64
open Discv5.OnAddNode.RISCV64 (reader)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.Bucket.RISCV64 (patchWord patch_word_outside)
open Discv5.IPLAN.RISCV64 (mapped_octet)

theorem counted_effect {l : Layout} {idx : Nat} (v : l.Valid) (slot : l.lookupIndex = some idx)
    (p : Placement) (s : Machine) (base n : Address)
    (cont : Contiguous p l.found.base)
    (distinct : ∀ a b, (l.lookupSlot idx).Contains a → l.found.Contains b →
      p.physical a = p.physical b → a = b)
    (before : peerCount (reader p s) l.lookup ≤ 16)
    (data : (reader p s).word l.found.base = n) :
    let t := counted l p base n s
    lookupAt (reader p t) l.lookup =
      {lookupAt (reader p s) l.lookup with found := n+1#64} ∧
    ∀ physical, (∀ a, l.found.Contains a → physical ≠ p.physical a) →
      t.mem[physical.toNat]? = s.mem[physical.toNat]? := by
  intro t
  have frame : ∀ physical, (∀ a, l.found.Contains a → physical ≠ p.physical a) →
      t.mem[physical.toNat]? = s.mem[physical.toNat]? := by
    intro physical out
    apply patch_word_outside
    intro j hj
    rw [← cont j hj]
    exact out _ (Layout.found_byte v slot hj)
  refine ⟨?_,frame⟩
  have old : (lookupAt (reader p s) l.lookup).found = n := data
  rw [← old]
  apply counted_lookup v slot before
  · intro a hit outside
    exact congrArg (fun o : Option (BitVec 8) => o.getD 0)
      (frame (p.physical a) (fun b hb eq => outside ((distinct a b hit hb eq).symm ▸ hb)))
  · rw [data]
    exact patched_word p (put (raised base n s) .nextPC (fallPC base 120)) _ _ cont

end Discv5.NodesRecord.RISCV64
