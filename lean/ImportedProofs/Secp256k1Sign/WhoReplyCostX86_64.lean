import ImportedProofs.Secp256k1Sign.WhoReplyRunX86_64
import ImportedProofs.Secp256k1Sign.WhoWireCostX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView)
open Discv5.Baseline (Address)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Crypto.P256.PointLoad.X86_64 (parentTrace)

set_option maxHeartbeats 4200000
set_option maxRecDepth 46000
attribute [local irreducible] invokeSite PacketEncode.reference IDSign.reference publicKey

variable {l : LinkLayout} {s t u v : Cpu} {i k : Input} {j : Fin 32}
    {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {code : Address → Prop} {actual : Nat} {bind : Fin 32 → SendMessage.X86_64.Binding}

open Discv5.PacketEncode.X86_64 (Peer)

variable {R : ReplyPlan} {w : ReplyStates}

noncomputable def ReplyStates.charge (w : ReplyStates) (l : LinkLayout) (R : ReplyPlan) (s : Cpu)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (extra : Nat) : Charge :=
  let b := w.rest.rest
  let c := b.rest
  let v := c.rest
  let f := v.message
  let iv := invokeSite l .drawIV w.rest.installed
  let tail := invokeSite l .drawTail c.stored
  let point : Charge := ⟨w.events.length,37⟩
  point + ⟨w.rest.events.length,157585⟩ +
    ⟨b.events.length,(Random.X86_64.publicTrace (target l s.rip .drawIV) R.draw.sha iv).length⟩ +
    ⟨b.copy.length,36⟩ + ⟨c.counter.length,36⟩ +
    ⟨c.events.length,(Random.X86_64.publicTrace (target l s.rip .drawTail) R.draw.sha tail).length⟩ +
    ⟨v.events.length,304⟩ + ⟨f.events.length,1750⟩ +
    f.wire.charge i j pt keys sig (invokeSite l .encode f.returned) extra

theorem ReplyRun.bounded (h : ReplyRun l R s i j pt keys sig code t w) :
    ∃ extra, w.sequence.message.wire.allowance l R.draw.wire i j keys code extra ∧
      (w.charge l R s i j pt keys sig extra).Fits := by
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
                · exact h.cost.le
                · exact h.rest.path.cost
              · exact (congrArg List.length b.run.1.1).le
            · exact h.rest.rest.path.cost.le
          · exact h.rest.rest.rest.path.store.length.le
        · exact (congrArg List.length c.run.1.1).le
      · exact h.rest.rest.rest.rest.record.cost
    · exact h.rest.rest.rest.rest.message.cost
  · exact bound

end Discv5.OnWhoareyou.X86_64
