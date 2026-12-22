import ImportedProofs.Secp256k1Sign.WhoReplyRunARM64
import ImportedProofs.Secp256k1Sign.WhoWireCostARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

set_option maxHeartbeats 4200000
set_option maxRecDepth 46000
attribute [local irreducible] invokeSite PacketEncode.reference IDSign.reference publicKey

variable {l : LinkLayout} {s t u v : State} {i k : Input} {j : Fin 32}
    {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {code : Address → Prop} {actual : Nat} {bind : Fin 32 → SendMessage.ARM64.Binding}

open Discv5.PacketEncode.ARM64 (Peer)

variable {R : ReplyPlan} {w : ReplyStates}

noncomputable def ReplyStates.charge (w : ReplyStates) (l : LinkLayout) (R : ReplyPlan)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (extra : Nat) : Charge :=
  let b := w.rest.rest
  let c := b.rest
  let v := c.rest
  let f := v.message
  let iv := invokeSite l .drawIV w.rest.installed
  let tail := invokeSite l .drawTail c.stored
  let point : Charge := ⟨w.events.length,169⟩
  point + ⟨w.rest.events.length,123269⟩ +
    ⟨b.events.length,Random.ARM64.stepsRequired iv⟩ +
    ⟨b.copy.length,164⟩ + Charge.fixed 23 +
    ⟨c.events.length,Random.ARM64.stepsRequired tail⟩ +
    ⟨v.events.length,1504⟩ + ⟨f.events.length,6800⟩ +
    f.wire.charge l R.draw.wire i j pt keys sig (invokeSite l .encode f.returned) extra

theorem ReplyRun.bounded (h : ReplyRun l R s i j pt keys sig code t w) :
    ∃ extra, w.sequence.message.wire.allowance l i j keys code extra ∧
      (w.charge l R i j pt keys sig extra).Fits := by
  obtain ⟨extra,allow,bound⟩ := h.rest.rest.rest.rest.message.finish.bounded
  have b := h.rest.rest.path.draw
  have c := h.rest.rest.rest.path.draw
  refine ⟨extra,allow,?_⟩
  unfold ReplyStates.charge
  apply Charge.Fits.add
  · apply Charge.Fits.add
    · apply Charge.Fits.add
      · apply Charge.Fits.add
        · apply Charge.Fits.add
          · apply Charge.Fits.add
            · apply Charge.Fits.add
              · apply Charge.Fits.add
                · exact h.cost
                · exact h.rest.path.cost
              · exact ((Random.ARM64.Completed.result b.start.grant b.run.1).length b.start.grant).le
            · exact h.rest.rest.path.cost
          · exact Charge.fixed_fits _
        · exact ((Random.ARM64.Completed.result c.start.grant c.run.1).length c.start.grant).le
      · exact h.rest.rest.rest.rest.record.cost
    · exact h.rest.rest.rest.rest.message.cost
  · exact bound

end Discv5.OnWhoareyou.ARM64
