import ImportedProofs.Secp256k1Sign.WhoJourneyCostRISCV64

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

theorem Performed.route_eq {z : Journey} (run : Performed r K i code z) :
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
    change AnswerRun r K i j code w out at run
    refine ⟨run.start.wait,?_⟩
    have key := run.outcome
    rcases out with _ | ⟨pt,a,_ | ⟨keys,b,_ | ⟨sig,v⟩⟩⟩
    · obtain ⟨_,bad⟩ := key
      exact bad.branch
    · obtain ⟨_,bad⟩ := key.rest.outcome
      exact bad.branch
    · obtain ⟨_,bad⟩ := key.rest.outcome.rest.outcome
      exact bad.branch
    · exact key.rest.outcome.rest.outcome.finished.1

end Discv5.OnWhoareyou.RISCV64
