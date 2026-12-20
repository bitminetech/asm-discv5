import ImportedProofs.Secp256k1Sign.RecordLeafLoansARM64

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.Hash.ARM64 (CallWords CallTrace)
open Discv5.Copy.ARM64 (Observation)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions decodedEvents)
open Discv5.IDSign.ARM64 (Nested Scheduled)
set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] reference signature wire


open Crypto.Baseline (AccessEvent CallAccess)
variable {scope : BorrowScope} {s t u : State} {l : LinkLayout} {base state work : Address}
    {x : Input} {sk : Vector UInt8 32}

def Allowed (scope : BorrowScope) (events : List AccessEvent) := ∀ e ∈ events, CallAccess scope e

theorem Allowed.append {xs ys} (left : Allowed scope xs) (right : Allowed scope ys) :
    Allowed scope (xs ++ ys) := by
  intro e hit
  exact (List.mem_append.mp hit).elim (left e) (right e)

theorem EventsSafe.allowed {α : Type} {observe : α → AccessEvent} {trace : List α}
    (h : EventsSafe scope observe trace) : Allowed scope (trace.map observe) := by
  intro e hit
  obtain ⟨event,member,rfl⟩ := List.mem_map.mp hit
  exact h event member

def RoundEvents.helpers (e : RoundEvents) := e.key.map fieldAccess ++ e.value.map fieldAccess

def TailEvents.helpers (e : TailEvents) :=
  e.header.map headerAccess ++ e.signatureBytes.map fieldAccess ++ e.body.map copyAccess ++ e.publish.map copyAccess

def tailHelpers : Option TailEvents → List AccessEvent
  | none => []
  | some e => e.helpers

def helpers (trace : List RLPUInt.ARM64.Access) (fields : List RoundEvents)
    (more : Option ContinuationEvents) :=
  trace.map uintAccess ++ fields.flatMap RoundEvents.helpers ++
    match more with
    | none => []
    | some (e,_,_,tail) => e.header.map headerAccess ++ e.body.map copyAccess ++ tailHelpers tail

theorem Rounds.helpers {j history}
    (h : Rounds l base state work x sk s j history t)
    (loan : LeafLoans l base state work scope) : Allowed scope (history.flatMap RoundEvents.helpers) := by
  induction h with
  | zero => simp [Allowed]
  | succ _ _ one ih =>
    cases one with
    | pair first second =>
      rw [List.flatMap_append,List.flatMap_singleton]
      exact ih.append ((first.access loan).allowed.append (second.access loan).allowed)

theorem PayloadRun.helpers {trace history}
    (h : PayloadRun l x sk s t trace history)
    (loan : LeafLoans l s.pc (statePtr s) (workPtr s) scope) : Allowed scope (trace.map uintAccess ++ history.flatMap RoundEvents.helpers) := by
  cases h with
  | build start _ run path _ _ _ _ =>
    exact (start.access run loan).allowed.append (path.helpers loan)

theorem RecordTail.helpers {m tail}
    (h : RecordTail l base state work x sk m s t tail)
    (loan : LeafLoans l base state work scope) : Allowed scope (tailHelpers tail) := by
  cases h with
  | failed => simp [Allowed,tailHelpers]
  | built _ run write pub =>
    have pc := run.header.pc
    rw [run.header.start,BitVec.add_assoc] at pc
    have head := (run.header.access loan).allowed
    have sig := (run.sealedRun.access pc loan).allowed
    have body := (run.copy.access run.candidate.fits loan).allowed
    have before := (head.append sig).append body
    cases pub with
    | reject => exact before.append (by simp [Allowed])
    | release fit copy => exact before.append (run.publish_access write fit copy loan).allowed

theorem Execution.helpers {link a fpcr tick trace history more}
    {env : BorrowEnvironment scope (fun _ => True)}
    (h : Execution l link a fpcr s x sk env tick t trace history more)
    (loan : LeafLoans l s.pc (statePtr s) (workPtr s) scope) :
    Allowed scope (RecordBuild.ARM64.helpers trace history more) := by
  cases h with
  | decline _ first _ => exact (first.helpers loan).append (by simp [Allowed])
  | signed front _ _ _ _ tail _ _ =>
    have head := (front.contentRun.header.access loan).allowed
    have body := (front.contentRun.body.access front.contentRun.small loan).allowed
    exact (front.payloadRun.helpers loan).append ((head.append body).append (tail.helpers loan))

end Discv5.RecordBuild.ARM64
