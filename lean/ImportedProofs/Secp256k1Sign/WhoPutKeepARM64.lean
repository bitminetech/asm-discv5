import ImportedProofs.Secp256k1Sign.WhoAtPutARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open SendMessage (Within)
open SessionPut.ExpectedARM64 (EntryPolicy Completed)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxHeartbeats 2900000
set_option maxRecDepth 42000

variable {s t u : State} {i : Input} {j : Nat} {l : LinkLayout}
    {pt : Vector UInt8 33} {k : SessionKeys} {sig : ByteArray}



theorem Intact.put {tr} (h : InstallEntry l s i j u)
    (old : Intact s i u) (offer : Offer i j pt k sig u.mem)
    (first : Within (⟨u.sp - 96,96⟩ : Region) i.layout.stack)
    (second : Within (⟨u.sp - 96 - 96,96⟩ : Region) i.layout.stack)
    (entry : EntryPolicy (target l s.pc .install) (s.pc + 276) u)
    (run : Completed (target l s.pc .install) (s.pc + 276) u t tr) : Intact s i t := by
  have valid := old.valid
  have slot := chosen_inside valid
  have frame := (_root_.ARM64.discv5_session_put.equal.memorySafety _ _ _ _ _ entry run).1
  refine ⟨valid,old.free,old.queue.trans ⟨valid.actions.1,?_⟩,?_⟩
  · intro q hit
    have off : ¬(chosenSlot i).Contains q := fun seen => valid.stateActions q ⟨slot.2 _ seen,hit⟩
    apply read8_of_cell
    apply frame.2
    · exact fun inside => outside_actions valid first hit (DeriveKeys.ARM64.ofWithin _ first.1 inside)
    · exact outside_actions valid second hit
    · rw [put_selected h.args offer.session]
      exact fun inside => off (DeriveKeys.ARM64.ofWithin _ slot.1 inside)
  · intro b hb
    let q := s.sp - 96 + BitVec.ofNat 64 b
    have off : ¬(chosenSlot i).Contains q := fun seen => old.free b hb (.inl (slot.2 _ seen))
    apply Eq.trans _ (old.saved b hb)
    apply frame.2
    · intro hit
      have a := DeriveKeys.ARM64.ofWithin _ first.1 hit
      rw [h.stack] at a
      exact below_saved (s.sp - 96) 96 b (by omega) a
    · rw [h.stack]
      change ¬(⟨s.sp - 96 - 96 - 96,96⟩ : Region).Contains (s.sp - 96 + BitVec.ofNat 64 b)
      have addr : s.sp - 96 + BitVec.ofNat 64 b = s.sp - 96 - 96 + BitVec.ofNat 64 (96+b) := by
        rw [BitVec.ofNat_add]
        bv_omega
      rw [addr]
      exact below_saved (s.sp - 96 - 96) 96 (96+b) (by omega)
    · rw [put_selected h.args offer.session]
      exact fun inside => off (DeriveKeys.ARM64.ofWithin _ slot.1 inside)

end Discv5.OnWhoareyou.ARM64
