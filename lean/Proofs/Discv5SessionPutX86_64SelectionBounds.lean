import Proofs.Discv5SessionPutX86_64CopyTransfer
import Requirements.Discv5SessionPutX86_64View
import Proofs.Discv5SessionPutReference
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
open Discv5.SessionPut.ExpectedX86_64
set_option maxRecDepth 8000

theorem selected_address_bounds (s : Cpu)
    (tableNonzero : 0 < (Discv5.SessionFind.X86_64.table s).toNat)
    (tableValid : (Discv5.SessionFind.X86_64.table s).toNat + 256 * 112 ≤ 2^64) :
    selectedAddress s ≠ 0#64 ∧ (outputSlot s).Valid := by
  let ix := Discv5.SessionPut.selected (Discv5.SessionFind.X86_64.slotData s)
    (Discv5.SessionFind.X86_64.request s) (Discv5.SessionFind.X86_64.endpointBytes s)
  have ixBound : ix < 256 := by
    simpa [ix, Discv5.SessionFind.slotCount] using
      Discv5.SessionPut.selected_bound (Discv5.SessionFind.X86_64.slotData s)
        (Discv5.SessionFind.X86_64.request s) (Discv5.SessionFind.X86_64.endpointBytes s)
  have selNat : (selectedAddress s).toNat =
      (Discv5.SessionFind.X86_64.table s).toNat + ix * 112 := by
    unfold selectedAddress Discv5.SessionFind.X86_64.slotAddress
    change ((Discv5.SessionFind.X86_64.table s) + BitVec.ofNat 64 (ix * 112)).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show ix * 112 < 2^64 by omega),
      Nat.mod_eq_of_lt (show (Discv5.SessionFind.X86_64.table s).toNat + ix * 112 < 2^64 by omega)]
  constructor
  · intro bad
    have h := congrArg BitVec.toNat bad
    simp only [BitVec.toNat_zero] at h
    rw [selNat] at h
    omega
  · change (selectedAddress s).toNat + 112 ≤ 2^64
    rw [selNat]
    omega

end Discv5.SessionPut.X86_64
