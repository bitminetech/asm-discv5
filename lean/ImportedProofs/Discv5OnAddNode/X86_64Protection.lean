import ImportedProofs.Discv5OnAddNode.X86_64FetchWindow
import ImportedProofs.Discv5OnAddNode.Interface

namespace Discv5.OnAddNode.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {l : Layout} {s : Cpu} {mode : LinkLayout}

/-- Additional public interface facts for a typed event and step scratch.
    The event payload may be malformed and the remaining contents arbitrary. -/
structure Interface (e : Entry l s mode) : Prop where
  sizes : Headers l (reader s)
  linkWork : l.returnSlot.Disjoint l.workspace
  linkState : l.returnSlot.Disjoint l.stateRegion
  linkEvent : l.returnSlot.Disjoint l.event

variable {e : Entry l s mode}

theorem access_rights : AccessRights l (fun a => e.grants.read a ∧ canonical a = true) (fun a => e.grants.write a ∧ canonical a = true) := by
  refine ⟨e.node.readStack,e.event,?_,e.node.writeStack,e.workspace⟩
  intro addr hit
  apply e.link
  rw [Layout.returnSlot,e.header.target,← e.header.sp] at hit
  exact hit

structure Protected (e : Entry l s mode) (history : History) : Prop where
  fetch : ∀ ev ∈ history.wrapper l s, SpanIn (callerCode s) (ev.pc,ev.length) ∧
    ∀ k < ev.length, e.grants.exec (ev.pc + BitVec.ofNat 64 k) ∧ canonical (ev.pc + BitVec.ofNat 64 k) = true
  read : ∀ x ∈ (history.wrapper l s).filterMap Access.read, CanRead l x ∧ Covers (fun a => e.grants.read a ∧ canonical a = true) x
  write : ∀ x ∈ (history.wrapper l s).filterMap Access.write, CanWrite l x ∧ Covers (fun a => e.grants.write a ∧ canonical a = true) x

theorem protected_access (_c : Interface e) (history : History) : Protected e history := by
  have rights := access_rights (e := e)
  obtain ⟨readsSafe,writesSafe⟩ := wrapper_data e history
  refine ⟨?_,fun x h => ⟨readsSafe x h,(readsSafe x h).grant rights⟩,
    fun x h => ⟨writesSafe x h,(writesSafe x h).grant rights⟩⟩
  exact wrapper_fetch e history

def RaceFree (l : Layout) (s : Cpu) (history : History) : Prop :=
  ∀ peerRead peerWrite, Compatible l peerRead peerWrite →
    (∀ x ∈ (history.wrapper l s).filterMap Access.read, Covers (fun a => ¬peerWrite a) x) ∧
    (∀ x ∈ (history.wrapper l s).filterMap Access.write,
      Covers (fun a => ¬peerWrite a ∧ ¬peerRead a) x)

theorem race_free (e : Entry l s mode) (history : History) : RaceFree l s history := by
  intro _ _ stable
  obtain ⟨readsSafe,writesSafe⟩ := wrapper_data e history
  exact ⟨fun x h => stable.read_safe (readsSafe x h),fun x h => stable.write_safe (writesSafe x h)⟩

end Discv5.OnAddNode.X86_64
