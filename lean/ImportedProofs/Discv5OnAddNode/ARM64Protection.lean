import ImportedProofs.Discv5OnAddNode.ARM64FetchWindow
import ImportedProofs.Discv5OnAddNode.Interface

namespace Discv5.OnAddNode.ARM64
open Discv5.Baseline
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {l : Layout} {s : State} {images : Binding}

/-- Additional public interface facts for a typed event and step scratch.
    The event payload may be malformed and the remaining contents arbitrary. -/
structure Interface (e : Entry l s images) : Prop where
  sizes : Headers l (reader s)
  immutable : ∀ p, (deployment l s images).immutable p → ¬l.stack.Contains p

variable {e : Entry l s images}

theorem access_rights (e : Entry l s images) : AccessRights l (fun a => s.mem.canRead a 1 = true) (fun a => s.mem.canWrite a 1 = true) := by
  have r {q : Region} (g : s.mem.canRead q.base q.size = true) (addr) (hit : q.Contains addr) :
      s.mem.canRead addr 1 = true := by
    obtain ⟨off,fit,rfl⟩ := byte_index hit
    exact ENREndpoint.ARM64.canRead_slice _ _ _ _ _ fit g
  have w {q : Region} (g : s.mem.canWrite q.base q.size = true) (addr) (hit : q.Contains addr) :
      s.mem.canWrite addr 1 = true := by
    obtain ⟨off,fit,rfl⟩ := byte_index hit
    exact subgrant g fit
  exact ⟨r e.node.readStack,r e.copy.read,
    fun addr hit => False.elim (empty_link (l := l) (by rw [e.header.target]; rfl) addr hit),
    w e.node.writeStack,w e.copy.write⟩

structure Protected (e : Entry l s images) (history : History) : Prop where
  fetch : ∀ ev ∈ history.wrapper l s, SpanIn (callerCode s) (ev.pc,4) ∧ s.mem.canExec ev.pc 4 = true
  read : ∀ x ∈ (history.wrapper l s).filterMap Access.read, CanRead l x ∧ Covers (fun a => s.mem.canRead a 1 = true) x
  write : ∀ x ∈ (history.wrapper l s).filterMap Access.write, CanWrite l x ∧ Covers (fun a => s.mem.canWrite a 1 = true) x

theorem protected_access (_c : Interface e) (history : History) : Protected e history := by
  have rights := access_rights (e := e)
  obtain ⟨readsSafe,writesSafe⟩ := wrapper_data e history
  refine ⟨?_,fun x h => ⟨readsSafe x h,(readsSafe x h).grant rights⟩,
    fun x h => ⟨writesSafe x h,(writesSafe x h).grant rights⟩⟩
  exact wrapper_fetch e history

def RaceFree (l : Layout) (s : State) (history : History) : Prop :=
  ∀ peerRead peerWrite, Compatible l peerRead peerWrite →
    (∀ x ∈ (history.wrapper l s).filterMap Access.read, Covers (fun a => ¬peerWrite a) x) ∧
    (∀ x ∈ (history.wrapper l s).filterMap Access.write,
      Covers (fun a => ¬peerWrite a ∧ ¬peerRead a) x)

theorem race_free (e : Entry l s images) (history : History) : RaceFree l s history := by
  intro _ _ stable
  obtain ⟨readsSafe,writesSafe⟩ := wrapper_data e history
  exact ⟨fun x h => stable.read_safe (readsSafe x h),fun x h => stable.write_safe (writesSafe x h)⟩

end Discv5.OnAddNode.ARM64
