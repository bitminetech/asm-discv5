import ImportedProofs.Secp256k1ECDH.X86_64.WriteOutput

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.P256.ModPow.X86_64 (read_word_of_agreement)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)
open Crypto.X86_64 (savedReg)
open Secp256k1LiftX.X86_64 (returnPC)

theorem ReadyToPublish.restore {s u t w : Cpu} {a : Authority} {i events} (ready : ReadyToPublish s u t i)
    (h : Entry s a) (trace : AcceptedTrace s u t a events) (done : Published t w) :
    w.mem.readSize .q (s.regs.get .rsp) = returnPC s ∧
    ∀ j : Fin 6, w.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset j)) =
      s.regs.get (savedReg j) := by
  obtain ⟨_, _, _, _, validation, _⟩ := trace
  obtain ⟨v, peer, same⟩ := validation.peerFrame
  have outside (p) (away : ¬ (output s).Contains p) : w.mem.read p = t.mem.read p := by
    rw [done.memory]
    exact published_outside h.outputWrite.extent ready.dest away
  constructor
  · have reading := read_word_of_agreement s.mem w.mem (link s) h.linkRead.extent
      (fun p hit => (outside p (fun out => h.outputLink p ⟨out, hit⟩)).trans
        (ready.frame p (fun scratch => h.stack_link p ⟨scratch, hit⟩))) 0 (by change 8 ≤ 8; decide)
    simpa only [link, returnPC, BitVec.add_zero] using reading
  · intro j
    have area : saveRegion s = regionSlice (stack s) 1216 48 := rfl
    have valid := h.slotValid area (by decide)
    have keep p (hit : (saveRegion s).Contains p) : w.mem.read p = v.mem.read p := by
      rw [outside p (fun out => h.stackOutput p ⟨h.substack area (by decide) p hit, out⟩),
        ready.saved p hit, same]
    have width : savedOffset j + 8 ≤ 48 := by
      unfold savedOffset
      have := j.isLt
      omega
    have reading := read_word_of_agreement v.mem w.mem (saveRegion s) valid keep (savedOffset j) width
    rw [save_base] at reading
    exact reading.trans (h.lift_return_saved peer j)

end Discv5.Imported.Secp256k1ECDH.X86_64
