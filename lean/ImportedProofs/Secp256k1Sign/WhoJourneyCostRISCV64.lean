import ImportedProofs.Secp256k1Sign.WhoFinishedRISCV64
import ImportedProofs.Secp256k1Sign.WhoChildCostRISCV64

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

noncomputable def Journey.charge (z : Journey) (r : Runtime layout ordinary) (K : HandshakePlan)
    (i : Input) (extra : Nat) : Charge :=
  let localCost : Charge := ⟨localSteps r.link (route i),173⟩
  localCost + match z with
    | .idle w => ⟨w.trace.length,3941⟩
    | .answer _ w none => w.charge
    | .answer _ w (some (_,a,none)) => w.charge + a.charge
    | .answer _ w (some (_,a,some (_,b,none))) =>
      w.charge + a.charge + b.charge K.auth
    | .answer j w (some (pt,a,some (keys,b,some (sig,v)))) =>
      w.charge + a.charge + b.charge K.auth +
        v.charge r K.auth.reply (b.afterCheck r (a.after r K (testedKey r.initial w.out.1)))
          i j pt keys sig extra

def Journey.allowance (z : Journey) (r : Runtime layout ordinary) (K : HandshakePlan)
    (i : Input) (code : Addr → Prop) (extra : Nat) : Prop :=
  match z with
  | .answer j _ (some (_,_,some (keys,_,some (_,v)))) =>
    v.sequence.message.wire.allowance r K.auth.reply.draw.wire i j keys code extra
  | _ => extra = 0

def Journey.budget (z : Journey) (r : Runtime layout ordinary) (K : HandshakePlan) (i : Input) (code : Addr → Prop) :=
  ∃ extra, z.allowance r K i code extra ∧ (z.charge r K i extra).Fits

theorem Performed.bounded {z : Journey} (h : Performed r K i code z) :
    z.budget r K i code := by
  have top : (⟨localSteps r.link (route i),173⟩ : Charge).Fits := path_bound _ _
  cases z with
  | idle w =>
    refine ⟨0,rfl,?_⟩
    simp only [Journey.charge]
    apply top.add
    exact h.2
  | answer j w out =>
    change AnswerRun r K i j code w out at h
    have key := h.keyBound
    have body := h.outcome
    rcases out with _ | ⟨pt,a,_ | ⟨keys,b,_ | ⟨sig,v⟩⟩⟩
    · exact ⟨0,rfl,top.add key⟩
    · exact ⟨0,rfl,top.add (key.add body.kdf.bounded)⟩
    · have before := (key.add body.kdf.bounded).add body.rest.outcome.signed.bounded
      exact ⟨0,rfl,top.add before⟩
    · have before := (key.add body.kdf.bounded).add body.rest.outcome.signed.bounded
      obtain ⟨extra,permit,bound⟩ := body.rest.outcome.rest.outcome.bounded
      exact ⟨extra,permit,top.add (before.add bound)⟩

end Discv5.OnWhoareyou.RISCV64
