import ImportedProofs.Secp256k1Sign.WhoDeliveryScopeARM64
import ImportedProofs.Secp256k1Sign.WhoSignBoundsARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (covers)
open Discv5.RecordBuild.ARM64 (Covered covered_add covered_self Allowed observation EventsSafe)
open Discv5.RecordChange.ARM64 (Protected protect linear)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameEnterEvents frameReturnEvents)
open Crypto.Baseline (BorrowScope)

set_option maxRecDepth 49000
set_option maxHeartbeats 3700000

variable {s t u v : State} {i : Input} {l : LinkLayout} {scope : BorrowScope} {j : Nat}
    {xs : List RequestFind.ARM64.Access}

variable {K : HandshakePlan} {code : Address → Prop} {z : Journey}
attribute [local irreducible] invokeSite PacketEncode.reference IDSign.reference publicKey

def Journey.localEvents (z : Journey) (l : LinkLayout) (s : State) (i : Input) :=
  match z with
  | .idle w => idleEvents l i s w.found
  | .answer _ w out =>
    keyEvents l i s w.found w.drawn w.out ++
    match out with
    | none => [decodedEvents (block l .exit) (testedKey l w.out)]
    | some (_,a,result) =>
      a.localEvents l (testedKey l w.out) ++
      match result with
      | none => [decodedEvents (block l .exit) (derivedState l a.out)]
      | some (_,b,response) =>
        b.localEvents l (derivedState l a.out) ++
        match response with
        | none => [decodedEvents (block l .exit) (signedState l b.out)]
        | some (_,v) => v.localEvents l i (signedState l b.out)

theorem Performed.inside (run : Performed l K s i code z) (h : Resources l K s i code) :
    ARM64.bounded s i (z.localEvents l s i) := by
  cases z with
  | idle w => exact run.1.contained h.opening h.ret
  | answer j w out =>
    change AnswerRun l K s i j code w out at run
    have access := h.active j run.start.wait
    have key := run.outcome
    rw [Journey.localEvents.eq_def]
    dsimp only
    rw [bounded_append]
    refine ⟨run.checked.contained run.start,?_⟩
    rcases out with _ | ⟨pt,a,result⟩
    · simp only [key.trace,ARM64.bounded,List.mem_singleton,forall_eq]
      exact restore_contained _
    have granted := access.next (w := w) run.checked key.kdf.copies.accepted
    have derived := key.rest.outcome
    refine bounded_append.mpr ⟨key.kdf.inside,?_⟩
    rcases result with _ | ⟨keys,b,response⟩
    · simp only [derived.trace,ARM64.bounded,List.mem_singleton,forall_eq]
      exact restore_contained _
    have auth := (granted.next key.kdf).sign derived.signed.derived
    have signed := derived.rest.outcome
    refine bounded_append.mpr ⟨derived.signed.inside,?_⟩
    rcases response with _ | ⟨sig,v⟩
    · simp only [signed.trace,ARM64.bounded,List.mem_singleton,forall_eq]
      exact restore_contained _
    exact signed.inside ((auth.next derived.signed).send signed.input.signed)

theorem Performed.protected (run : Performed l K s i code z) (h : Resources l K s i code)
    (rights : FrameRights scope s i) :
    Protected scope ((z.localEvents l s i).flatten.map observedAccessEvent) :=
  rights.protected (run.inside h)

end Discv5.OnWhoareyou.ARM64
