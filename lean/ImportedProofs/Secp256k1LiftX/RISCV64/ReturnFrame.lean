import ImportedProofs.Secp256k1LiftX.RISCV64.WorkingState

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.P256.ModPow.RISCV64 (run read_word_of_agreement)
open Crypto.X25519.Invert.RISCV64 (observations)

theorem WorkingState.restore_words {s t : CPU} {events : List (List Access)} {published : Bool}
    (w : WorkingState s t events published) (c : EntryResources s) (i : Fin 13) :
    t.mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) = s.reg (frameSlot i.val).register := by
  have valid := regionSlice_valid (stackAt s) 400 104 c.stackRead.extent (by change 504 ≤ 512; decide)
  have keep := read_word_of_agreement (tagged s).mem t.mem (saveArea s) valid w.saved (8 * i.val)
    (by change 8 * i.val + 8 ≤ 104; omega)
  rw [saveArea_base] at keep
  rw [keep, (tag_effect s c.input_not_saved).memory]
  exact (enter_effect s).saved i

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3200000 in
theorem WorkingState.exit {s t : CPU} {events : List (List Access)} {published : Bool}
    (w : WorkingState s t events published) (c : EntryResources s)
    (site : t.pc = s.pc + BitVec.ofNat 64 0x2a8) :
    Replay (images s.pc) s (events ++ observations leaveCode t) (run leaveCode t) ∧
      Returned s t (run leaveCode t) := by
  have reads (slot) (member : slot ∈ frameSlots) :
      (Access.read (t.reg 2 + BitVec.ofNat 64 (192 + 8 * slot.index)) .double).permitted t.mem = true := by
    rw [w.stack]
    exact w.replay.keeps_access _ (c.frame.reads slot member)
  have ending := (c.ready.after w.replay).replay (frame_sites_checked s.pc).2.2 site (leave_grants t reads)
  have effect := leave_effect s t w.stack c.linkEven (fun i => w.restore_words c i)
  exact ⟨w.replay.append ending, effect⟩

end Discv5.Imported.Secp256k1LiftX.RISCV64
