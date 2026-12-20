import ImportedProofs.Secp256k1Sign.RecordGuaranteesX86_64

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

def EventsSafe (scope : BorrowScope) {α : Type} (observe : α → AccessEvent) (trace : List α) :=
  ∀ e ∈ trace, CallAccess scope (observe e)

def uintAccess (event : RLPUInt.X86_64.Access) : AccessEvent where
  reads p := (∃ j < event.width, p = event.ip + BitVec.ofNat 64 j) ∨
    ∃ q, event.read = some q ∧ ∃ j < 8, p = q + BitVec.ofNat 64 j
  writes p := ∃ b, event.write = some (p,b)
  releases _ := False
  changesProtection _ := False

theorem EncodedSequence.access {trace}
    (h : EncodedSequence (uintAuth a) x s t trace)
    (rights : ScopedAuthority scope a) :
    EventsSafe scope uintAccess trace := by
  intro ev hit
  obtain ⟨_, fetch, read, write⟩ := h.safe ev hit
  refine ⟨?_,?_,fun _ no => no,fun _ no => no⟩
  · rintro _ (⟨j,bound,rfl⟩ | ⟨q,load,j,bound,rfl⟩)
    · exact rights.exec _ (fetch j bound).2
    · exact rights.read _ ((read q load).2 j bound).2
  · rintro q ⟨b,store⟩
    exact rights.write _ (write q b store).2

def headerAccess (event : RLPHeader.X86_64.Access) : AccessEvent where
  reads p := (∃ j < event.width, p = event.ip + BitVec.ofNat 64 j) ∨
    ∃ q, event.read = some q ∧ ∃ j < 8, p = q + BitVec.ofNat 64 j
  writes p := ∃ b, event.write = some (p,b)
  releases _ := False
  changesProtection _ := False

theorem EncodedHeader.access {len trace}
    (h : EncodedHeader (headerAuth a) len s t trace)
    (rights : ScopedAuthority scope a) :
    EventsSafe scope headerAccess trace := by
  intro ev hit
  obtain ⟨_, fetch, read, write⟩ := h.safe ev hit
  refine ⟨?_,?_,fun _ no => no,fun _ no => no⟩
  · rintro _ (⟨j,bound,rfl⟩ | ⟨q,load,j,bound,rfl⟩)
    · exact rights.exec _ (fetch j bound).2
    · exact rights.read _ ((read q load).2 j bound).2
  · rintro q ⟨b,store⟩
    exact rights.write _ (write q b store).2

def fieldAccess (event : RLPBytes.X86_64.Access) : AccessEvent where
  reads p := (∃ j < event.width, p = event.ip + BitVec.ofNat 64 j) ∨
    ∃ q n, event.read = some (q,n) ∧ ∃ j < n, p = q + BitVec.ofNat 64 j
  writes p := ∃ b, event.write = some (p,b)
  releases _ := False
  changesProtection _ := False

theorem EncodedField.access {bs trace}
    (h : EncodedField (bytesAuth a) bs s t trace)
    (rights : ScopedAuthority scope a) :
    EventsSafe scope fieldAccess trace := by
  intro ev hit
  obtain ⟨_, fetch, read, write⟩ := h.safe ev hit
  refine ⟨?_,?_,fun _ no => no,fun _ no => no⟩
  · rintro _ (⟨j,bound,rfl⟩ | ⟨q,n,load,j,bound,rfl⟩)
    · exact rights.exec _ (fetch j bound).2
    · exact rights.read _ (read q n load j bound).2
  · rintro q ⟨b,store⟩
    exact rights.write _ (write q b store).2

def copyAccess (event : Copy.X86_64.Observation) : AccessEvent where
  reads p := (∃ j < event.width, p = event.fetch + BitVec.ofNat 64 j) ∨
    ∃ q n, event.read = some (q,n) ∧ ∃ j < n, p = q + BitVec.ofNat 64 j
  writes p := event.write = some p
  releases _ := False
  changesProtection _ := False

theorem Transfer.access {bs trace}
    (h : Transfer (copyAuth a) s t bs trace)
    (rights : ScopedAuthority scope a) :
    EventsSafe scope copyAccess trace := by
  intro ev hit
  obtain ⟨fetch, read, write⟩ := h.safe ev hit
  refine ⟨?_,?_,fun _ no => no,fun _ no => no⟩
  · rintro _ (⟨j,bound,rfl⟩ | ⟨q,n,load,j,bound,rfl⟩)
    · exact rights.exec _ (fetch j bound).2
    · exact rights.read _ (read q n load j bound).2
  · intro q store
    exact rights.write _ (write q store).2

end Discv5.RecordBuild.X86_64
