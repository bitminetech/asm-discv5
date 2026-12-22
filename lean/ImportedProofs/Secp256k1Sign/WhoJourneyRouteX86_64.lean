import ImportedProofs.Secp256k1Sign.WhoJourneyCostX86_64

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

attribute [local irreducible] find slots

def Journey.taken (z : Journey) (i : Input) : Route :=
  match z with
  | .idle _ => if (find i).isSome then .duplicate else .miss
  | .answer _ _ none => .badKey
  | .answer _ _ (some (_,_,none)) => .badDerivation
  | .answer _ _ (some (_,_,some (_,_,none))) => .badSignature
  | .answer _ _ (some (_,_,some (_,_,some _))) => .packet (older i) true

def Journey.slot : Journey → Option Nat
  | .idle _ => none
  | .answer j _ _ => some j.val

theorem Performed.route_eq {z : Journey} (run : Performed l K owner s i code z) :
    waiting i = z.slot ∧ route i = z.taken i := by
  cases z with
  | idle w =>
    have skip := run.1.skip
    refine ⟨skip,?_⟩
    cases h : find i with
    | none => simpa only [Journey.taken,h,Option.isSome, Bool.false_eq_true,if_false] using
        (route_miss h).1
    | some j =>
      have done : (slots i j).marker ≠ 1 := by
        intro marker
        have active := waiting_iff.mpr ⟨h,marker⟩
        rw [skip] at active
        contradiction
      simpa only [Journey.taken,h,Option.isSome,if_true] using (route_duplicate h done).1
  | answer j w out =>
    change AnswerRun l K owner s i j code w out at run
    refine ⟨run.start.wait,?_⟩
    have key := run.outcome
    rcases out with _ | ⟨pt,a,_ | ⟨keys,b,_ | ⟨sig,v⟩⟩⟩
    · exact key.branch
    · exact key.rest.outcome.branch
    · exact key.rest.outcome.rest.outcome.branch
    · exact key.rest.outcome.rest.outcome.finished.branch

end Discv5.OnWhoareyou.X86_64
