import ImportedProofs.Secp256k1ECDH.X86_64.PublishArea

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.P256.ModPow.X86_64 (checked_access read_limbs_of_agreement)
open Secp256k1PublicKey.ARM64 (compressedAt)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem ReadyToPublish.write {s u t : Cpu} {a : Authority} {i events} (ready : ReadyToPublish s u t i)
    (h : Entry s a) (path : LinkedReplay (familyAt s.rip) a s events t) :
    LinkedReplay (familyAt s.rip) a t (publicEvents publish t) (execute publish t) ∧
      (publicEvents publish t).length = 21 ∧ Published t (execute publish t) ∧
      compressedAt (byteView (execute publish t).mem) (s.regs.get .rdx) = publicationBytes t := by
  have valid := h.slotValid ready.coordinatesAt (by decide)
  have same := read_limbs_of_agreement t.mem (taggedMemory t) (coordinates t) valid
    (by change 32 ≤ 64; decide)
    (fun p hit => tagged_outside h.outputWrite.extent ready.dest (fun mem => ready.separated h p ⟨hit, mem⟩))
  have grants := publish_grants (a := a) ready.live (by
    intro j _ fit
    rw [ready.sp]
    have addr : (stack s).base + BitVec.ofNat 64 (920 + j) =
        s.regs.get .rsp - 344#64 + BitVec.ofNat 64 j := by
      unfold stack Crypto.HMACSHA256.stackRegion
      simp only [BitVec.ofNat_add]
      bv_omega
    rw [← addr]
    exact checked_access false h.stackRead.extent h.stackRead.read _ 8 (by change 920 + j + 8 ≤ 1264; omega))
    (by
      rw [ready.dest]
      simpa [output] using checked_access true h.outputWrite.extent h.outputWrite.write 0 1 (by decide : 0 + 1 ≤ 33))
    (by
      intro j fit
      rw [ready.dest]
      exact checked_access true h.outputWrite.extent h.outputWrite.write j 8 fit)
  have effect := publish_effect t ready.live
  have code := h.executable .wrapper
  obtain ⟨run, ticks⟩ := wrapper_fragment_traced preparations_checked.2.2.2.1 ready.pc
    (path.keeps_code code (h.code .wrapper)) code grants effect.live
  refine ⟨run, ticks.trans preparations_checked.2.2.2.2, effect, ?_⟩
  rw [effect.memory, ← ready.dest]
  exact published_bytes t same

end Discv5.Imported.Secp256k1ECDH.X86_64
