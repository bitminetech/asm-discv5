import ImportedProofs.Discv5NodesRecord.Loan
import ImportedProofs.Discv5NodesRecord.X86_64Safe

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.X86_64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : Cpu} {mode : LinkLayout} {u t : Cpu} {r : ENRDecode.CheckedRecord} {q : Request}

open Discv5.OnAddNode (Covers)

structure Interface (_e : Entry l s mode) where
  sizes : Headers l (reader s)
  grants : Grants
  rights : AccessRights l (fun a => grants.read a ∧ canonical a = true)
    (fun a => grants.write a ∧ canonical a = true)
  code : Executable grants (callerCode s)
  text : ∀ a, (callerCode s).Contains a → ¬Owned l a
  link : ∀ a, l.returnSlot.Contains a → ¬Owned l a

variable {e : Entry l s mode} {history : History l}

structure Protected (c : Interface e) (history : History l) : Prop where
  inside : Safe l s (history.wrapper s e.request)
  code : ∀ ev ∈ history.wrapper s e.request, Covers (fun a => c.grants.exec a ∧ canonical a = true) (ev.pc,ev.length)
  reads : ∀ x ∈ (history.wrapper s e.request).filterMap Access.read, Covers (fun a => c.grants.read a ∧ canonical a = true) x
  writes : ∀ x ∈ (history.wrapper s e.request).filterMap Access.write, Covers (fun a => c.grants.write a ∧ canonical a = true) x

theorem Run.protection (run : Run e history t) (c : Interface e) : Protected c history := by
  have safe := run.safe
  refine ⟨safe,?_,?_,?_⟩
  · exact fun ev h i hi => c.code _ (safe.fetch ev h i hi)
  · exact fun x h i hi => c.rights.readLoan _ ((safe.read x h).borrowed e.valid i hi)
  · exact fun x h i hi => c.rights.writeLoan _ ((safe.write x h).owned e.valid i hi)

def PeerFrame (l : Layout) (s t : Cpu) :=
  ∀ a, ¬Owned l a → t.mem.read a = s.mem.read a

theorem Run.peer_frame (run : Run e history t) : PeerFrame l s t := by
  intro a away
  obtain ⟨outside,stack⟩ := not_owned e.valid away
  exact run.returned.frame a outside stack

def RaceFree (e : Entry l s mode) (history : History l) : Prop :=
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

end Discv5.NodesRecord.X86_64
