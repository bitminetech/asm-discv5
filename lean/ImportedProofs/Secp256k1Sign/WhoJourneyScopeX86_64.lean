import ImportedProofs.Secp256k1Sign.WhoDeliveryScopeX86_64
import ImportedProofs.Secp256k1Sign.WhoSignBoundsX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (Event byteView)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_enter_execution move move_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace Image)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Discv5.IDSign.X86_64 (parent_events)
open Discv5.RecordChange.X86_64 (stack_view leave_view Protected protect)
open Discv5.RecordBuild.X86_64 (parent_append Covered covered_add covered_self reported EventsSafe)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)
open Discv5.RequestFind.X86_64 (Authority)
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (covers)
open Crypto.Baseline (BorrowScope)

set_option maxRecDepth 52000
set_option maxHeartbeats 5400000

variable {s t u v : Cpu} {i : Input} {l : LinkLayout} {scope : BorrowScope} {j : Nat}
    {xs : List RequestFind.X86_64.Access} {a : Authority}

variable {K : HandshakePlan} {owner : KeyOwner} {code : Address → Prop} {z : Journey}
attribute [local irreducible] invokeSite PacketEncode.reference IDSign.reference publicKey

def Journey.localEvents (z : Journey) (l : LinkLayout) (s : Cpu) (i : Input) :=
  match z with
  | .idle w => idleEvents l i s w.found
  | .answer _ w out =>
    keyEvents l i s w.found w.drawn w.out ++
    match out with
    | none => [parentTrace (block l .exit) (testedKey l w.out)]
    | some (_,a,result) =>
      a.localEvents l (testedKey l w.out) ++
      match result with
      | none => [parentTrace (block l .exit) (derivedState l a.out)]
      | some (_,b,response) =>
        b.localEvents l (derivedState l a.out) ++
        match response with
        | none => [parentTrace (block l .exit) (signedState l b.out)]
        | some (_,v) => v.localEvents l i (signedState l b.out)

theorem Performed.inside (run : Performed l K owner s i code z) (h : Resources l K owner s i code) :
    X86_64.bounded s i (z.localEvents l s i) := by
  cases z with
  | idle w => exact run.1.inside h.opening
  | answer j w out =>
    change AnswerRun l K owner s i j code w out at run
    have key := run.outcome
    rw [Journey.localEvents.eq_def]
    dsimp only
    rw [bounded_append]
    refine ⟨run.checked.inside run.start,?_⟩
    rcases out with _ | ⟨pt,a,result⟩
    · simp only [key.trace,X86_64.bounded,List.mem_singleton,forall_eq]
      exact restore_contained
    have derived := key.rest.outcome
    refine bounded_append.mpr ⟨key.kdf.inside,?_⟩
    rcases result with _ | ⟨keys,b,response⟩
    · simp only [derived.trace,X86_64.bounded,List.mem_singleton,forall_eq]
      exact restore_contained
    have signed := derived.rest.outcome
    refine bounded_append.mpr ⟨derived.signed.inside,?_⟩
    rcases response with _ | ⟨sig,v⟩
    · simp only [signed.trace,X86_64.bounded,List.mem_singleton,forall_eq]
      exact restore_contained
    exact signed.inside

theorem Performed.protected (run : Performed l K owner s i code z) (h : Resources l K owner s i code)
    (rights : FrameRights scope s i) :
    Protected scope ((z.localEvents l s i).flatten.map reported) :=
  rights.protected (run.inside h)

end Discv5.OnWhoareyou.X86_64
