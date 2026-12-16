import ImportedProofs.Discv5NodesRecord.Loan
import ImportedProofs.Discv5NodesRecord.ARM64Safe

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.ARM64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : State} {images : Binding} {u t : State} {r : ENRDecode.CheckedRecord} {q : Request}

open Discv5.OnAddNode (Covers)

structure Interface (_e : Entry l s images) : Prop where
  sizes : Headers l (reader s)
  rights : AccessRights l (fun a => s.mem.canRead a 1 = true) (fun a => s.mem.canWrite a 1 = true)
  text : ∀ a, (callerCode s).Contains a → ¬Owned l a

variable {e : Entry l s images} {history : History l}

structure Protected (_c : Interface e) (history : History l) : Prop where
  inside : Safe l s (history.wrapper s e.request)
  code : ∀ ev ∈ history.wrapper s e.request, s.mem.canExec ev.pc 4 = true
  reads : ∀ x ∈ (history.wrapper s e.request).filterMap Access.read, Covers (fun a => s.mem.canRead a 1 = true) x
  writes : ∀ x ∈ (history.wrapper s e.request).filterMap Access.write, Covers (fun a => s.mem.canWrite a 1 = true) x

theorem Run.protection (run : Run e history t) (c : Interface e) : Protected c history := by
  have safe := run.safe
  refine ⟨safe,?_,?_,?_⟩
  · exact fun ev h => (safe.fetch ev h).2
  · exact fun x h i hi => c.rights.readLoan _ ((safe.read x h).borrowed e.valid i hi)
  · exact fun x h i hi => c.rights.writeLoan _ ((safe.write x h).owned e.valid i hi)

def PeerFrame (l : Layout) (s t : State) :=
  ∀ a, ¬Owned l a → t.mem.cells a = s.mem.cells a

theorem Run.peer_frame (run : Run e history t) : PeerFrame l s t := by
  intro a away
  obtain ⟨outside,stack⟩ := not_owned e.valid away
  exact run.returned.frame a outside stack

def RaceFree (e : Entry l s images) (history : History l) : Prop :=
  ∀ peerRead peerWrite, Compatible l peerRead peerWrite →
    (∀ x ∈ (history.wrapper s e.request).filterMap Access.read, Covers (fun a => ¬peerWrite a) x) ∧
    (∀ x ∈ (history.wrapper s e.request).filterMap Access.write,
      Covers (fun a => ¬peerRead a ∧ ¬peerWrite a) x)

theorem Run.race_free (run : Run e history t) : RaceFree e history := by
  intro _ _ peer
  have safe := run.safe
  constructor
  · exact fun x h i hi other => peer.writes _ other ((safe.read x h).borrowed e.valid i hi)
  · intro x h i hi
    have own := (safe.write x h).owned e.valid i hi
    exact ⟨fun other => peer.reads _ other own,fun other => peer.writes _ other (.inl own)⟩

end Discv5.NodesRecord.ARM64
