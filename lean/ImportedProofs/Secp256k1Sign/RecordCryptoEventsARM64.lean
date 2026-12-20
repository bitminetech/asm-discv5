import ImportedProofs.Secp256k1Sign.RecordHelperEventsARM64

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

open Discv5.Hash.ARM64 (wrapperRegion copyCode keccakImage digestRegion sourceRegion stackOwned
  wrapperScope count digestAddress)
open Crypto.HMACSHA256 (stackRegion)

def DigestText (l : LinkLayout) (base : Address) (link : HashLink) (scope : BorrowScope) :=
  ∀ q, (wrapperRegion (target l base .digest)).Contains q ∨ (copyCode link.copy).Contains q ∨
    (callerImage link.sha).Contains q ∨ (keccakImage link.keccak).Contains q → scope.protected q

theorem Front.digest_access {link a fpcr i v e c}
    (h : Front l link scope a fpcr i x sk s t u v e c)
    (text : DigestText l i.pc link scope) : Allowed scope e.digest.accesses := by
  have held := h.signer.held
  have room := h.signer.room
  have pos := (h.contentRun.digest_position h.payloadRun room).1
  let borrowed := wrapperScope (target l i.pc .digest) link.copy link.sha link.keccak (digestCall l u)
  have writable (q : Address) (hit : borrowed.exclusive q) : scope.exclusive q := by
    rcases hit with stack | output
    · exact held.lower q (pos.inside room q stack)
    · have dst : digestRegion (digestCall l u) = messageRegion (workPtr i) := by
        rw [digestRegion,digestAddress,pos.dst];rfl
      rw [dst] at output
      exact held.upper q (room.message_inside q output)
  have visible (q : Address) (hit : borrowed.protected q) : scope.protected q := by
    rcases hit with (code | copy | sha | keccak | src) | output
    · exact text q (.inl code)
    · exact text q (.inr (.inl copy))
    · exact text q (.inr (.inr (.inl sha)))
    · exact text q (.inr (.inr (.inr keccak)))
    · rw [sourceRegion,count,pos.size,pos.src] at src
      exact .inr (held.upper q ((room.content_slice (content_length pos.fits)).2 q src))
    · exact .inr (writable q output)
  intro event hit
  have safe := (_root_.ARM64.discv5_hash.equal.memorySafety _ _ _ _ _ _ _ _
    h.digestRun.entry h.digestRun.run).1 event hit
  exact ⟨fun q read => visible q (safe.1 q read),fun q write => writable q (safe.2.1 q write),safe.2.2⟩

def cryptoEvents : Option ContinuationEvents → List AccessEvent
  | none => []
  | some (e,sign,_,_) => e.digest.accesses ++ sign.map observedAccessEvent

theorem Execution.crypto {link a fpcr tick trace history more}
    {env : BorrowEnvironment scope (fun _ => True)}
    (h : Execution l link a fpcr s x sk env tick t trace history more)
    (text : DigestText l s.pc link scope) : Allowed scope (cryptoEvents more) := by
  cases h with
  | decline => simp [Allowed,cryptoEvents]
  | signed front _ _ sign _ _ _ _ =>
    exact (front.digest_access text).append (EventsSafe.allowed sign.2.2.2.2)

end Discv5.RecordBuild.ARM64
