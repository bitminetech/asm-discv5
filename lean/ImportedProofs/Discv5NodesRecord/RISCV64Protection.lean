import ImportedProofs.Discv5NodesRecord.Loan
import ImportedProofs.Discv5NodesRecord.RISCV64Safe

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stack Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.NodeAdd.RISCV64 (endpointPlacement)

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s : Machine} {linked : LinkedImage} {u t : Machine} {r : ENRDecode.CheckedRecord} {q : Request}

open Discv5.OnAddNode (Covers)

structure Interface (_e : Entry l p base s linked) : Prop where
  sizes : Headers l (reader p s)
  rights : AccessRights l p.readable p.writable
  ordinary : ∀ a, Borrowed l a → p.ordinary (p.physical a) ∧
    (∃ byte, s.mem[(p.physical a).toNat]? = some byte)
  noAlias : ∀ a b, Owned l a → Borrowed l b → p.physical a = p.physical b → a = b
  text : ∀ a, (callerCode base).Contains a → p.executable a ∧
    ∀ b, Owned l b → p.physical a ≠ p.physical b

variable {e : Entry l p base s linked} {history : History l}

structure Protected (_c : Interface e) (history : History l) : Prop where
  inside : Safe l base (history.wrapper s base e.request)
  code : ∀ ev ∈ history.wrapper s base e.request, ∀ g ∈ ev.granules, Covers p.executable g
  reads : ∀ x ∈ (history.wrapper s base e.request).filterMap Access.read, Covers p.readable x
  writes : ∀ x ∈ (history.wrapper s base e.request).filterMap Access.write, Covers p.writable x

theorem Run.protection (run : Run e history t) (c : Interface e) : Protected c history := by
  have safe := run.safe
  refine ⟨safe,?_,?_,?_⟩
  · exact fun ev h g hit i hi => (c.text _ (safe.fetch ev h g hit i hi)).1
  · exact fun x h i hi => c.rights.readLoan _ ((safe.read x h).borrowed e.valid i hi)
  · exact fun x h i hi => c.rights.writeLoan _ ((safe.write x h).owned e.valid i hi)

def PeerFrame (l : Layout) (p : Placement) (s t : Machine) :=
  ∀ a : Address, (∀ b, a = p.physical b → ¬Owned l b) → t.mem[a.toNat]? = s.mem[a.toNat]?

theorem Run.peer_frame (run : Run e history t) : PeerFrame l p s t := by
  intro a away
  apply run.returned.frame a
  · exact fun b eq => (not_owned e.valid (away b eq)).1
  · intro b hit eq
    have outer := (Layout.stack_partition e.valid).1
    have region : stack s = l.saved := by
      rw [stack,e.header.sp,Layout.saved,e.header.target]; rfl
    exact away b eq (.inr (outer.2 _ (region ▸ hit)))

def RaceFree (e : Entry l p base s linked) (history : History l) : Prop :=
  ∀ peerRead peerWrite, Compatible l peerRead peerWrite →
    (∀ x ∈ (history.wrapper s base e.request).filterMap Access.read, Covers (fun a => ¬peerWrite a) x) ∧
    (∀ x ∈ (history.wrapper s base e.request).filterMap Access.write,
      Covers (fun a => ¬peerRead a ∧ ¬peerWrite a) x)

theorem Run.race_free (run : Run e history t) : RaceFree e history := by
  intro _ _ peer
  have safe := run.safe
  constructor
  · exact fun x h i hi other => peer.writes _ other ((safe.read x h).borrowed e.valid i hi)
  · intro x h i hi
    have own := (safe.write x h).owned e.valid i hi
    exact ⟨fun other => peer.reads _ other own,fun other => peer.writes _ other (.inl own)⟩

end Discv5.NodesRecord.RISCV64
