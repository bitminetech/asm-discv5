import ImportedProofs.Secp256k1Sign.WhoFinishedRISCV64
import ImportedProofs.Secp256k1Sign.WhoChildSafetyRISCV64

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

variable {K : HandshakePlan}

def Journey.children (z : Journey) (r : Runtime layout ordinary) (K : HandshakePlan) (i : Input) (code : Addr → Prop) : Prop :=
  match z with
  | .idle w => ∀ e ∈ w.trace, RequestFind.RISCV64.Granted K.auth.reply.draw.wire.place w.entry (target r.link r.initial.pc .findRequest) e
  | .answer j w none => w.safe r K i j
  | .answer j w (some (_,a,none)) => w.safe r K i j ∧ a.safe r K i
  | .answer j w (some (_,a,some (_,b,none))) =>
    w.safe r K i j ∧ a.safe r K i ∧ b.safe r K.auth (a.after r K (testedKey r.initial w.out.1)) a.tested
  | .answer j w (some (pt,a,some (keys,b,some (sig,v)))) =>
    w.safe r K i j ∧ a.safe r K i ∧ b.safe r K.auth (a.after r K (testedKey r.initial w.out.1)) a.tested ∧
    v.safe r K.auth.reply (b.afterCheck r (a.after r K (testedKey r.initial w.out.1))) i j pt keys sig code

theorem Performed.safe {z : Journey} (h : Performed r K i code z) :
    z.children r K i code := by
  cases z with
  | idle w =>
    have f := h.1.before.lookup.run
    exact (_root_.RISCV64.discv5_request_find.equal.memorySafety _ _ _ _ _ f.loan.entry f.completed).1
  | answer j w out =>
    change AnswerRun r K i j code w out at h
    have key := h.keySafe
    have body := h.outcome
    rcases out with _ | ⟨pt,a,_ | ⟨keys,b,_ | ⟨sig,v⟩⟩⟩
    · exact key
    · exact ⟨key,body.kdf.safe⟩
    · exact ⟨key,body.kdf.safe,body.rest.outcome.signed.safe⟩
    · exact ⟨key,body.kdf.safe,body.rest.outcome.signed.safe,body.rest.outcome.rest.outcome.safe⟩

end Discv5.OnWhoareyou.RISCV64
