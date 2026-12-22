import ImportedProofs.Secp256k1Sign.WhoEmptyLookupEntryRISCV64

namespace Discv5.OnWhoareyou.RISCV64.Example

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM
open Discv5.Reseed.RISCV64 (VirtualState)
open Discv5.Bucket.RISCV64 (view)

set_option maxRecDepth 50000
set_option maxHeartbeats 4600000

open Discv5.RequestFind.RISCV64 (slotAddress table slotData)
open Discv5.OnWhoareyou.Empty (input)

theorem AtLookup.search {m : RegisterMachine} (h : AtLookup m) : SearchView (input .riscv64) (slotData placement m) (RequestFind.RISCV64.request placement m) := by
  have data (q : Addr) (hq : q.toNat < 526336) :
      (view placement m).byteAt q = (input .riscv64).mem.read8 q := by
    rw [h.kept _ (by change _ < 4194304;omega) (.inl (by omega))]
    rw [← sameInput _ (by omega),cpu_byte _ (by change _ < 4194304;omega)]
  have addr (j : Nat) :
      slotAddress (table placement m) j = OnWhoareyou.request (input .riscv64) j := by
    rw [← slot_offset,slotAddress,table,h.contextValue]
    rfl
  have small (j k : Nat) (hj : j < 32) (hk : k < 152) :
      (OnWhoareyou.request (input .riscv64) j + BitVec.ofNat 64 k).toNat < 526336 := by
    change (65536#64 + BitVec.ofNat 64 (233136 + 152*j) + BitVec.ofNat 64 k).toNat < 526336
    rw [← BitVec.ofNat_add,← BitVec.ofNat_add,BitVec.toNat_ofNat]
    exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  constructor
  · intro j hj
    rw [slotData,addr]
    exact data _ (small j 124 hj (by decide))
  · intro j hj k hk
    rw [slotData,addr]
    change (view placement m).byteAt (_ + BitVec.ofNat 64 112 + BitVec.ofNat 64 k) = _
    apply data
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    change k < 12 at hk
    exact small j _ hj (by omega)
  · intro k hk
    rw [RequestFind.RISCV64.request,h.needle]
    change k < 12 at hk
    apply data
    change (393368#64 + BitVec.ofNat 64 k).toNat < 526336
    rw [← BitVec.ofNat_add,BitVec.toNat_ofNat]
    have := Nat.mod_le (393368+k) (2^64)
    omega

end Discv5.OnWhoareyou.RISCV64.Example
