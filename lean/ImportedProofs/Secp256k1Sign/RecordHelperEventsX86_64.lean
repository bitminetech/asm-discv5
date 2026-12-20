import ImportedProofs.Secp256k1Sign.RecordLeafAccessX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Discv5.Baseline (Address Region)
open Crypto.X86_64 (byteView read64_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment Event)
open Discv5.IDSign.X86_64 (Nested Preserved Scheduled)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)
open Discv5.Copy.X86_64 (Observation)
open Discv5.Hash.X86_64 (allEvents)
open Discv5.IDSign.X86_64 (TextBounds)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
attribute [local irreducible] reference signature wire


open Crypto.Baseline (AccessEvent CallAccess)
variable {scope : BorrowScope} {s t u : Cpu} {l : LinkLayout} {base state work : Address}
    {x : Input} {sk : Vector UInt8 32}
variable {a : Authority}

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

def helpers (trace : List RLPUInt.X86_64.Access) (fields : List RoundEvents)
    (more : Option ContinuationEvents) :=
  trace.map uintAccess ++ fields.flatMap RoundEvents.helpers ++
    match more with
    | none => []
    | some (e,_,_,tail) => e.header.map headerAccess ++ e.body.map copyAccess ++ tailHelpers tail

theorem Rounds.helpers {j history}
    (h : Rounds (bytesAuth a) l base state work x sk s j history t)
    (loan : ScopedAuthority scope a) : Allowed scope (history.flatMap RoundEvents.helpers) := by
  induction h with
  | zero => simp [Allowed]
  | succ _ _ one ih =>
    cases one with
    | pair _ _ first second =>
      rw [List.flatMap_append,List.flatMap_singleton]
      exact ih.append ((first.done.access loan).allowed.append (second.done.access loan).allowed)

theorem PayloadRun.helpers {trace history}
    (h : PayloadRun (uintAuth a) (bytesAuth a) l x sk s t trace history)
    (loan : ScopedAuthority scope a) : Allowed scope (trace.map uintAccess ++ history.flatMap RoundEvents.helpers) := by
  cases h with
  | build start _ run path _ _ _ _ =>
    exact (run.access loan).allowed.append (path.helpers loan)

theorem RecordTail.helpers {m tail}
    (h : RecordTail (headerAuth a) (bytesAuth a) (copyAuth a) l base state work x sk m s t tail)
    (loan : ScopedAuthority scope a) : Allowed scope (tailHelpers tail) := by
  cases h with
  | failed => simp [Allowed,tailHelpers]
  | built _ run pub =>
    have head := (run.header.done.access loan).allowed
    have sig := (run.sealedRun.called.done.access loan).allowed
    have body := (run.copy.transfer.access loan).allowed
    have before := (head.append sig).append body
    cases pub with
    | reject => exact before.append (by simp [Allowed])
    | release fit copy => exact before.append (copy.access loan).allowed

theorem Execution.helpers {link tick trace history more}
    {env : Environment scope}
    (h : Execution l link a s x sk env tick t trace history more)
    (loan : ScopedAuthority scope a) :
    Allowed scope (RecordBuild.X86_64.helpers trace history more) := by
  cases h with
  | decline _ first _ => exact (first.helpers loan).append (by simp [Allowed])
  | signed front _ _ tail _ _ =>
    have head := (front.contentRun.header.done.access loan).allowed
    have body := (front.contentRun.body.transfer.access loan).allowed
    exact (front.payloadRun.helpers loan).append ((head.append body).append (tail.helpers loan))

end Discv5.RecordBuild.X86_64
