import ImportedProofs.Secp256k1Sign.WhoPutPairARM64
import ImportedProofs.Secp256k1Sign.WhoFlowARM64
import ImportedProofs.Secp256k1Sign.WhoFlagFrame

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Random.ARM64 (callerOutputRegion callerStackRegion)

set_option maxRecDepth 42000
set_option maxHeartbeats 3200000

variable {s t u v : State} {i k : Input} {j : Nat} {l : LinkLayout}



open EthLibIdentity.Networking.Discv5 (SessionKeys)
variable {pt qt : Vector UInt8 33}
variable {keys keys' : SessionKeys} {sig sig' : ByteArray}
open Crypto.ARM64.Imported (read8_of_cell)

theorem Intact.local_write (h : Intact s i u)
    (keep : ∀ q, ¬held i q → v.mem.cells q = u.mem.cells q) : Intact s i v := by
  refine ⟨h.valid,h.free,h.queue.trans ⟨h.valid.actions.1,?_⟩,?_⟩
  · intro q hit
    exact read8_of_cell q (keep q (actions_free h.valid hit))
  · intro b hb
    exact (keep _ (h.free b hb)).trans (h.saved b hb)

theorem Intact.flag (h : Intact s i u)
    (eq : v.mem = flagged i u.mem) : Intact s i v := by
  apply h.local_write
  intro q off
  rw [eq]
  exact flagged_frame h.valid _ q off

theorem AfterPut.iv (h : AfterPut s i j keys u v)
    (input : i.Valid) (offer : Offer i j pt keys sig u.mem)
    (first : v.mem.canWrite ((chosenSlot i).base + 104) 8 = true)
    (second : (withCounter i v.mem).canWrite (i.layout.header.base + 32) 8 = true)
    (l : LinkLayout) :
    SampleCall l s i j .iv 312 (invokeSite l .drawIV v) ∧
    ReadyIV i pt keys sig (invokeSite l .drawIV v).mem ∧ Intact s i (invokeSite l .drawIV v) := by
  obtain ⟨call,data⟩ := h.active.start_iv h.pc h.selected h.kept.valid input offer h.stored first second l
  refine ⟨call,data,?_⟩
  exact h.kept.flag (h.active.iv h.pc h.selected first second l).2

end Discv5.OnWhoareyou.ARM64
