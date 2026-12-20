import ImportedProofs.Secp256k1Sign.RecordGuaranteesARM64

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
open Discv5.Baseline (Region)

def EventsSafe (scope : BorrowScope) {α : Type} (observe : α → AccessEvent) (trace : List α) :=
  ∀ e ∈ trace, CallAccess scope (observe e)

def uintAccess (event : RLPUInt.ARM64.Access) : AccessEvent where
  reads p := (∃ j < 4, p = event.pc + BitVec.ofNat 64 j)
  writes p := ∃ b, event.write = some (p,b)
  releases _ := False
  changesProtection _ := False

theorem EncodedSequence.access {trace}
    (h : EncodedSequence x s t trace)
    (text : ∀ q, (RLPUInt.ARM64.code s).Contains q → scope.protected q)
    (output : ∀ q, (RLPUInt.ARM64.output s).Contains q → scope.exclusive q) :
    EventsSafe scope uintAccess trace := by
  intro ev hit
  obtain ⟨fetch, _, write⟩ := h.safe ev hit
  refine ⟨?_,?_,fun _ no => no,fun _ no => no⟩
  · rintro _ ⟨j,bound,rfl⟩
    exact text _ (fetch j bound)
  · rintro q ⟨b,store⟩
    exact output _ (write q b store).1

def headerAccess (event : RLPHeader.ARM64.Access) : AccessEvent where
  reads p := (∃ j < 4, p = event.pc + BitVec.ofNat 64 j)
  writes p := ∃ b, event.write = some (p,b)
  releases _ := False
  changesProtection _ := False

theorem EncodedHeader.access {len trace}
    (h : EncodedHeader len s t trace)
    (text : ∀ q, (RLPHeader.ARM64.code s).Contains q → scope.protected q)
    (output : ∀ q, (RLPHeader.ARM64.output s).Contains q → scope.exclusive q) :
    EventsSafe scope headerAccess trace := by
  intro ev hit
  obtain ⟨fetch, _, write⟩ := h.safe ev hit
  refine ⟨?_,?_,fun _ no => no,fun _ no => no⟩
  · rintro _ ⟨j,bound,rfl⟩
    exact text _ (fetch j bound)
  · rintro q ⟨b,store⟩
    exact output _ (write q b store).1

def fieldAccess (event : RLPBytes.ARM64.Access) : AccessEvent where
  reads p := (∃ j < 4, p = event.pc + BitVec.ofNat 64 j) ∨
    event.read = some p
  writes p := ∃ b, event.write = some (p,b)
  releases _ := False
  changesProtection _ := False

theorem EncodedField.access {bs trace}
    (h : EncodedField bs s t trace)
    (text : ∀ q, (RLPBytes.ARM64.code s).Contains q → scope.protected q)
    (input : ∀ q, (RLPBytes.ARM64.input s).Contains q → scope.protected q)
    (output : ∀ q, (RLPBytes.ARM64.output s).Contains q → scope.exclusive q) :
    EventsSafe scope fieldAccess trace := by
  intro ev hit
  obtain ⟨fetch, _, read, write⟩ := h.safe ev hit
  refine ⟨?_,?_,fun _ no => no,fun _ no => no⟩
  · rintro _ (⟨j,bound,rfl⟩ | load)
    · exact text _ (fetch j bound)
    · exact input _ (read _ load).1
  · rintro q ⟨b,store⟩
    exact output _ (write q b store).1

def copyAccess (event : Copy.ARM64.Observation) : AccessEvent where
  reads p := (∃ j < 4, p = event.pc + BitVec.ofNat 64 j) ∨
    ∃ q n, event.read = some (q,n) ∧ ∃ j < n, p = q + BitVec.ofNat 64 j
  writes p := ∃ q n, event.write = some (q,n) ∧ ∃ j < n, p = q + BitVec.ofNat 64 j
  releases _ := False
  changesProtection _ := False

theorem Transfer.access {bs trace}
    (h : Transfer s t bs trace)
    (text : ∀ q, Copy.ARM64.Within s.pc 48 q → scope.protected q)
    (input : ∀ q, Copy.ARM64.Within (Copy.ARM64.source s) (Copy.ARM64.size s) q → scope.protected q)
    (output : ∀ q, Copy.ARM64.Within (Copy.ARM64.destination s) (Copy.ARM64.size s) q → scope.exclusive q) :
    EventsSafe scope copyAccess trace := by
  intro ev hit
  obtain ⟨_, fetch, read, write⟩ := h.safe ev hit
  refine ⟨?_,?_,fun _ no => no,fun _ no => no⟩
  · rintro _ (⟨j,bound,rfl⟩ | ⟨q,n,load,j,bound,rfl⟩)
    · exact text _ (fetch j bound).1
    · exact input _ (read q n load j bound).1
  · rintro _ ⟨q,n,store,j,bound,rfl⟩
    exact output _ (write q n store j bound).1

end Discv5.RecordBuild.ARM64
