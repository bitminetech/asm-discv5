import ImportedProofs.Secp256k1Sign.WhoReplyRunRISCV64
import ImportedProofs.Secp256k1Sign.WhoWireCostRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)
open Discv5.PacketEncode.RISCV64 (ramView)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxRecDepth 54000
set_option maxHeartbeats 5300000
attribute [local irreducible] PacketEncode.reference IDSign.reference publicKey

variable {layout other : TranslatedMemory} {ordinary memory : Addr → Prop}
    {r : Runtime layout ordinary} {d : Runtime other memory} {p : Placement}
    {m n m' n' : RegisterMachine} {s t : CPU} {i k : Input} {j : Fin 32}
    {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {code : Addr → Prop} {actual : Nat} {bind : Fin 32 → SendMessage.RISCV64.Binding}
    {a b c e : PartySpace}

open Discv5.PacketEncode.RISCV64 (translation)
open Discv5.Reseed.RISCV64 (PeerWrite)

variable {R : ReplyPlan} {w : ReplyStates}

noncomputable def ReplyStates.charge (w : ReplyStates) (r : Runtime layout ordinary) (R : ReplyPlan) (s : CPU)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (extra : Nat) : Charge :=
  let b := w.rest.rest
  let c := b.rest
  let v := c.rest
  let f := v.message
  let install := putEntry r.link r.initial (pointResult r R.draw.wire.place R.point s w.copied)
  let iv := sampleEntry r.link r.initial (projection layout w.rest.installed install) .iv
  let counter := counterEntry r.link r.initial
    (senderResult r R.draw.wire.place R.sender (projection layout b.drawn iv) b.copied)
  let tail := sampleEntry r.link r.initial (projection layout c.stored counter) .suffix
  let point : Charge := ⟨w.events.length,233⟩
  point + ⟨w.rest.events.length,155945⟩ +
    Charge.fixed (Random.RISCV64.ticks R.draw.image iv) +
    ⟨b.copy.length,226⟩ + ⟨c.counter.length,27⟩ +
    Charge.fixed (Random.RISCV64.ticks R.draw.image tail) +
    ⟨v.events.length,2102⟩ + ⟨f.events.length,9600⟩ +
    f.wire.charge r R.draw.wire i j pt keys sig f.encoder extra

theorem ReplyRun.bounded (h : ReplyRun r R i j pt keys sig code s m w) :
    ∃ extra, w.sequence.message.wire.allowance r R.draw.wire i j keys code extra ∧
      (w.charge r R s i j pt keys sig extra).Fits := by
  obtain ⟨extra,allow,bound⟩ := h.rest.rest.rest.rest.message.finish.bounded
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
              · exact Charge.fixed_fits _
            · exact h.rest.rest.path.cost.le
          · exact h.rest.rest.rest.path.store.length.le
        · exact Charge.fixed_fits _
      · exact h.rest.rest.rest.rest.record.cost
    · exact h.rest.rest.rest.rest.message.cost
  · exact bound

end Discv5.OnWhoareyou.RISCV64
