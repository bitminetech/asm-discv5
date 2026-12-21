import ImportedProofs.Secp256k1Sign.RecordChangeChildrenRISCV64
import ImportedProofs.Secp256k1Sign.InitNativeEffectsRISCV64
import ImportedProofs.Secp256k1Sign.InitCoverageRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (PeerPlatform VirtualState PeerWrite PeerLocalPath)
open Discv5.RecordChange.RISCV64 (Projected projection)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 57000
set_option maxHeartbeats 4900000
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel}
    {s t u v : CPU} {a b : Config} {m n : RegisterMachine} {d : Fn} {e : Edge}
variable {q : Boot g label a} {xs : History} {ys : Callees}

open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64 (nativeObservation)
open Discv5.Imported.Secp256k1PublicKey.RISCV64 (Owned)
open Crypto.Baseline (BorrowScope CallAccess)

def ChildSafe (g : TablePlan p) (e : Edge) (s : CPU) (m n : RegisterMachine) :
    CalleeTrace → Prop
  | .zero tr => ∀ a ∈ tr, Zero.RISCV64.Granted p.zero (f.target p.link e) m a
  | .copy tr => RecordChange.RISCV64.CopySafe p.copy (f.target p.link e) m n tr
  | .derive tr => ∃ r : KeyAccess p.link f s, r.key.machine = m ∧ Owned (r.policy r.key.cpu) tr
  | .expand tr => ∃ scope : BorrowScope,
      ∀ group ∈ tr, ∀ a ∈ group, ∀ b ∈ nativeObservation a, CallAccess scope (memoryEvent b)
  | .digest _ => RAMFrame p.copy.ordinary m n
  | .seed _ => RAMFrame p.ordinary m n
  | .entry tr => ∀ a ∈ tr, EntrySet.RISCV64.Granted g.place m (f.target p.link e) a
  | .network tr => ∀ a ∈ tr, SetEndpoint.RISCV64.EventGranted g.place m (f.target p.link e) a
  | .sign tr => RecordBuild.RISCV64.Covered p.layout tr

theorem Child.safe {ev} (run : Child g label a s e m ev t n) (same : CommonRAM g label) :
    ChildSafe g e s m n ev := by
  cases run with
  | zero _ _ entry h _ =>
    exact (_root_.RISCV64.discv5_zero.equal.memorySafety _ _ _ _ _ _ entry h.1).1
  | copy _ _ entry h _ =>
    exact ⟨entry,h.1,_root_.RISCV64.discv5_copy.equal.memorySafety _ _ _ _ _ entry h.1⟩
  | derive r _ _ k => exact ⟨r,rfl,k.owned⟩
  | expand _ native => exact ⟨_,native.loan⟩
  | digest _ h => exact h.2.2.2.1
  | seed _ h => exact same.seed ▸ h.frame
  | entry _ _ entry run _ =>
    exact (_root_.RISCV64.discv5_entry_set.equal.memorySafety _ _ _ _ _ entry run).1
  | endpoint _ entry run _ =>
    exact (_root_.RISCV64.discv5_set_endpoint.equal.memorySafety _ _ _ _ _ entry run).1
  | @sign d x v tr last site r h =>
    obtain ⟨_,_,_,_,seen,eq⟩ := h.1
    subst tr
    exact seen.nested_safe ((site.mount r.grant r.cpu r.input).entry r.env) r.grant.loans

def ChildrenSafe (g : TablePlan p) (label : SeedLabel) (a : Config) (ys : Callees) :=
  ∀ ev ∈ ys, ∃ s e m t n, Child g label a s e m ev t n ∧
    ChildSafe g e s m n ev ∧ Preserved p.ordinary m n

theorem Trail.safe (run : Trail q xs ys s m) (same : CommonRAM g label) :
    ChildrenSafe g label a ys := by
  induction run with
  | start => exact fun _ h => False.elim (by simp at h)
  | localStep _ _ _ _ _ _ _ ih => exact ih
  | call _ _ _ _ child _ _ ih =>
    intro ev member
    rcases List.mem_append.mp member with old | last
    · exact ih ev old
    · obtain rfl := List.mem_singleton.mp last
      exact ⟨_,_,_,_,_,child,child.safe same,child.preserved same⟩

end Discv5.Init.RISCV64
