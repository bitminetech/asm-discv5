import ImportedProofs.Secp256k1Sign.WhoJourneyPairARM64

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

variable {K : HandshakePlan}


noncomputable def Journey.returnSite (z : Journey) (l : LinkLayout) (i : Input) : State :=
  match z with
  | .idle w => dispatch l i w.found
  | .answer _ w none => testedKey l w.out
  | .answer _ _ (some (_,a,none)) =>
    derivedState l a.out
  | .answer _ _ (some (_,_,some (_,b,none))) =>
    signedState l b.out
  | .answer _ _ (some (_,_,some (_,_,some (_,v)))) => v.sequence.message.wire.delivery.scanned

def leaveSite (l : LinkLayout) (w : State) := runDecoded (block l .exit) w

noncomputable def Journey.out (z : Journey) (l : LinkLayout) (i : Input) :=
  leaveSite l (z.returnSite l i)

structure Finished (l : LinkLayout) (s : State) (i : Input) (code : Address → Prop) (w : State) : Prop where
  correct : Correct i (scanLoan i.layout code) (leaveSite l w).mem
  abi : RecordBuild.ARM64.Returned s (leaveSite l w)

theorem Performed.finished {z : Journey}
    (run : Performed l K s i code z) :
    Finished l s i code (z.returnSite l i) := by
  cases z with
  | idle w =>
    have endRun := run.1
    exact ⟨endRun.correct _,endRun.returned⟩
  | answer j w out =>
    change AnswerRun l K s i j code w out at run
    have key := run.outcome
    rcases out with _ | ⟨pt,a,_ | ⟨keys,b,_ | ⟨sig,v⟩⟩⟩
    · exact ⟨key.correct _,key.abi⟩
    · have bad := key.rest.outcome
      exact ⟨bad.correct _,bad.abi⟩
    · have bad := key.rest.outcome.rest.outcome
      exact ⟨bad.correct _,bad.abi⟩
    · have result := key.rest.outcome.rest.outcome.finished
      exact ⟨result.correct,result.abi⟩

end Discv5.OnWhoareyou.ARM64
