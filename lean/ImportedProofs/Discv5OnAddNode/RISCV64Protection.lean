import ImportedProofs.Discv5OnAddNode.RISCV64FetchWindow
import ImportedProofs.Discv5OnAddNode.Interface

namespace Discv5.OnAddNode.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {l : Layout} {p : Placement} {base : Address} {s : Machine} {linked : LinkedImage}

/-- Additional public interface facts for a typed event and step scratch.
    The event payload may be malformed and the remaining contents arbitrary. -/
structure Interface (e : Entry l p base s linked) : Prop where
  sizes : Headers l (reader p s)
  loan : ∀ a, Borrowed l a → p.readable a ∧ p.ordinary (p.physical a) ∧
    (∃ byte, s.mem[(p.physical a).toNat]? = some byte)
  writable : ∀ a, PrivateWrite l a → p.writable a
  noAlias : ∀ a b, PrivateWrite l a → Borrowed l b → p.physical a = p.physical b → a = b
  text : ∀ a, (callerCode base).Contains a → p.executable a ∧
    ∀ b, PrivateWrite l b → p.physical a ≠ p.physical b

variable {e : Entry l p base s linked}

theorem access_rights (c : Interface e) : AccessRights l p.readable p.writable := by
  exact ⟨fun a h => (c.loan a (.inr (.inl h))).1,
    fun a h => (c.loan a (.inr (.inr (.inr (.inl h))))).1,
    fun a h => (c.loan a (.inr (.inr (.inr (.inr h))))).1,
    fun a h => c.writable a (.inr (.inl h)),fun a h => c.writable a (.inl h)⟩

structure Protected (e : Entry l p base s linked) (history : History) : Prop where
  fetch : ∀ ev ∈ history.wrapper l s base, ∀ g ∈ ev.granules, SpanIn (callerCode base) g ∧
    Covers p.executable g
  read : ∀ x ∈ (history.wrapper l s base).filterMap Access.read, CanRead l x ∧ Covers p.readable x
  write : ∀ x ∈ (history.wrapper l s base).filterMap Access.write, CanWrite l x ∧ Covers p.writable x

theorem protected_access (c : Interface e) (history : History) : Protected e history := by
  have rights := access_rights c
  obtain ⟨readsSafe,writesSafe⟩ := wrapper_data e history
  refine ⟨?_,fun x h => ⟨readsSafe x h,(readsSafe x h).grant rights⟩,
    fun x h => ⟨writesSafe x h,(writesSafe x h).grant rights⟩⟩
  intro ev hit g member
  have span := wrapper_fetch e history ev hit g member
  exact ⟨span,fun j hj => (c.text _ (span j hj)).1⟩

def RaceFree (l : Layout) (s : Machine) (base : Address) (history : History) : Prop :=
  ∀ peerRead peerWrite, Compatible l peerRead peerWrite →
    (∀ x ∈ (history.wrapper l s base).filterMap Access.read, Covers (fun a => ¬peerWrite a) x) ∧
    (∀ x ∈ (history.wrapper l s base).filterMap Access.write,
      Covers (fun a => ¬peerWrite a ∧ ¬peerRead a) x)

theorem race_free (e : Entry l p base s linked) (history : History) : RaceFree l s base history := by
  intro _ _ stable
  obtain ⟨readsSafe,writesSafe⟩ := wrapper_data e history
  exact ⟨fun x h => stable.read_safe (readsSafe x h),fun x h => stable.write_safe (writesSafe x h)⟩

end Discv5.OnAddNode.RISCV64
