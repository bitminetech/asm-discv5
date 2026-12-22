import ImportedProofs.Secp256k1Sign.WhoFinishedX86_64
import ImportedProofs.Secp256k1Sign.WhoChildCostX86_64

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

variable {K : HandshakePlan} {owner owner' : KeyOwner}

noncomputable def Journey.charge (z : Journey) (l : LinkLayout) (K : HandshakePlan) (s : Cpu)
    (i : Input) (extra : Nat) : Charge :=
  let localCost : Charge := ⟨localSteps l (route i),129⟩
  localCost + match z with
    | .idle w => ⟨w.trace.length,4053⟩
    | .answer _ w none => w.charge l K s i
    | .answer _ w (some (_,a,none)) => w.charge l K s i + a.charge
    | .answer _ w (some (_,a,some (_,b,none))) =>
      w.charge l K s i + a.charge + b.charge l K.auth (derivedState l a.out)
    | .answer j w (some (pt,a,some (keys,b,some (sig,v)))) =>
      w.charge l K s i + a.charge + b.charge l K.auth (derivedState l a.out) +
        v.charge l K.auth.reply s
          i j pt keys sig extra

def Journey.allowance (z : Journey) (l : LinkLayout) (K : HandshakePlan)
    (i : Input) (code : Address → Prop) (extra : Nat) : Prop :=
  match z with
  | .answer j _ (some (_,_,some (keys,_,some (_,v)))) =>
    v.sequence.message.wire.allowance l K.auth.reply.draw.wire i j keys code extra
  | _ => extra = 0

def Journey.budget (z : Journey) (l : LinkLayout) (K : HandshakePlan) (s : Cpu) (i : Input) (code : Address → Prop) :=
  ∃ extra, z.allowance l K i code extra ∧ (z.charge l K s i extra).Fits

theorem Performed.bounded {z : Journey} (h : Performed l K owner s i code z) :
    z.budget l K s i code := by
  have top : (⟨localSteps l (route i),129⟩ : Charge).Fits := path_bound _ _
  cases z with
  | idle w =>
    refine ⟨0,rfl,?_⟩
    simp only [Journey.charge]
    apply top.add
    exact h.2
  | answer j w out =>
    change AnswerRun l K owner s i j code w out at h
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

end Discv5.OnWhoareyou.X86_64
