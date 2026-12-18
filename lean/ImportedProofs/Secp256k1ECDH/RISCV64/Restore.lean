import ImportedProofs.Secp256k1ECDH.RISCV64.WriteOutput

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.P256.ModPow.RISCV64 (read_word_of_agreement)

theorem ReadyToPublish.restore {s u t : CPU} {i events} (ready : ReadyToPublish s u t i)
    (h : Entry s) (trace : AcceptedTrace s u t events) :
    ∀ j : Fin 13, (published t).mem.read64 (savedBase s + BitVec.ofNat 64 (8 * j.val)) =
      s.reg (frameSlot j.val).register := by
  obtain ⟨_, _, _, _, validation, _⟩ := trace
  obtain ⟨v, _, _, peer, same⟩ := validation.peerFrame
  have area : saveArea s = regionSlice (stack s) 1280 104 := rfl
  have valid := h.slotValid area (by decide)
  have keep p (hit : (saveArea s).Contains p) : (published t).mem.cells p = v.mem.cells p := by
    rw [published_frame h ready.dest p
      (fun out => h.stackOutput p ⟨h.substack area (by decide) p hit, out⟩), ready.saved p hit, same]
  intro j
  have reading := read_word_of_agreement v.mem (published t).mem (saveArea s) valid keep
    (8 * j.val) (by change _ ≤ 104; have := j.isLt; omega)
  rw [save_base] at reading
  exact reading.trans (h.lift_return_saved peer j)

end Discv5.Imported.Secp256k1ECDH.RISCV64
