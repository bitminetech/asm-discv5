import ImportedProofs.Secp256k1ECDH.RISCV64.LiftReturn
import ImportedProofs.Secp256k1ECDH.RISCV64.Exit

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Access Addr)
open Crypto.RISCV64.Linked (Replay)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots)
open Crypto.P256.ModPow.RISCV64 (Readable read_word_of_agreement run)
open Crypto.X25519.Invert.RISCV64 (DataGrants observations)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (Readable.slice Readable.replay)
open Secp256k1LiftX (liftX)
open Secp256k1LiftX.RISCV64 (fetchRegion stepBound)

theorem Entry.lift_return_outside {s t : CPU} (h : Entry s) (result : PeerReady s t)
    (p : Addr) (away : ¬ (stack s).Contains p) : t.mem.cells p = s.mem.cells p := by
  apply Eq.trans _ (h.lift_outside p away)
  apply result.frame p
  · rw [child_stack]
    exact fun hit => away (regionSlice_inside _ _ _ h.stackRead.extent (by change _ ≤ 1392; decide) p hit)
  · rw [child_output]
    exact fun hit => away (regionSlice_inside _ _ _ h.stackRead.extent (by change _ ≤ 1392; decide) p hit)

theorem Entry.lift_return_saved {s t : CPU} (h : Entry s) (result : PeerReady s t) (i : Fin 13) :
    t.mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) = s.reg (frameSlot i.val).register := by
  have read := Readable.slice h.stackRead 1280 104 (by decide) (by decide : 1280 + 104 ≤ 1392)
  have agrees (p : Addr) (hit : (saveArea s).Contains p) : t.mem.cells p = (entered s).mem.cells p := by
    rw [← (lift_entry s).memory]
    apply result.frame p
    · rw [child_stack]
      exact fun inside => regionSlices_disjoint _ _ _ _ _ h.stackRead.extent
        (by decide) (by change _ ≤ 1392; decide) p ⟨inside, hit⟩
    · rw [child_output]
      exact fun inside => regionSlices_disjoint _ _ _ _ _ h.stackRead.extent
        (by decide) (by change _ ≤ 1392; decide) p ⟨inside, hit⟩
  have word := read_word_of_agreement (entered s).mem t.mem (saveArea s) read.extent agrees
    (8 * i.val) (by change _ ≤ 104; have := i.isLt; omega)
  rw [save_base] at word
  exact word.trans ((enter_effect s).saved i)

theorem return_grants {s t : CPU} (read : Readable t.mem (stack s)) (sp : t.reg 2 = s.reg 2 - 400#64) :
    DataGrants leaveFrame t := by
  apply leave_data
  intro slot member
  have saved := Readable.slice read 1280 104 (by decide)
    (by decide : 1280 + 104 ≤ 1392)
  have indices : frameSlots.all (fun f => decide (f.index < 13)) = true := by decide +kernel
  have index := of_decide_eq_true (List.all_eq_true.mp indices slot member)
  have address : t.reg 2 + BitVec.ofNat 64 (288 + 8 * slot.index) =
      (saveArea s).base + BitVec.ofNat 64 (8 * slot.index) := by
    rw [sp, save_base, savedBase, BitVec.ofNat_add]
    bv_omega
  rw [address]
  exact saved.window _ (by omega) (by change _ ≤ 104; omega)

theorem ValidationTrace.peerFrame {s t : CPU} {events} (trace : ValidationTrace s t events) :
    ∃ u before, Replay (images s.pc) s before u ∧ PeerReady s u ∧ t.mem = u.mem := by
  cases trace with
  | invalidPeer _ ready _ path => exact ⟨_, _, path, ready, rfl⟩
  | scalar _ ready _ path _ _ memory => exact ⟨_, _, path, ready, memory⟩

end Discv5.Imported.Secp256k1ECDH.RISCV64
