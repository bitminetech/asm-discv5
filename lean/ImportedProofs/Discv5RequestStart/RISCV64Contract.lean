import ImportedProofs.Discv5Reply.Permissions
import ImportedProofs.Discv5RequestStart.RISCV64Child
noncomputable section

namespace Discv5.RequestStart.RISCV64
open RequestDispatch
open Reply (upper)
open RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 32}

variable {c : Driver p base l i a code initial}

open Reply (Compatible privateByte)
open SendMessage (Covers Every)

theorem ResultState.text (h : ResultState l i a code p initial t)
    (o : Start p base l i a code initial) :
    ∀ q, code q → (ramView p t).read8 q = (ramView p initial).read8 q := by
  rcases h.effect with ⟨_,save⟩|⟨_,allocation⟩
  · exact save_text o.space save
  · exact allocation.text

structure Protected (c : Driver p base l i a code initial) (es : List Event) (v : Machine) : Prop where
  audited : Chain (Audit c) (script l (ramView p initial)) initial es v
  localOps : Every (Authorized l (callerCode base).Contains) (locals es)
  mapped : ∀ op ∈ locals es, SendMessage.RISCV64.Fetches op p.executable ∧
      Covers p.readable op.read ∧ Covers p.writable op.write
  calls : Chain (ChildSafety c) (script l (ramView p initial)) initial es v
  depth : l.depth + (upper l).bytes = 4288
  extent : l.stack.bytes + (upper l).bytes = 4288

theorem protection (g : Boundary c) {es} (run : Execution c es t) :
    Protected c es t := by
  have chain := (g.env.complete.2 _ _ run).1
  refine ⟨chain,local_safe g.env run,local_mapped g run,
    chain.map (fun _ _ _ _ h => children h),?_,?_⟩
  · rw [Layout.depth_exact,Reply.upper,g.env.origin.arch]
    rfl
  · rw [Layout.stack,Layout.depth_exact,Reply.upper,Layout.linkBytes,g.env.origin.arch]
    rfl

structure RaceFree (c : Driver p base l i a code initial) (es : List Event) (v : Machine) : Prop where
  text : ∀ q, code q → (ramView p v).read8 q = (ramView p initial).read8 q
  protectedOps : Protected c es v
  isolated : ∀ read write, Compatible l code read write →
    (∀ q, code q → ¬ write q) ∧
    (∀ q, privateByte l q → ¬ read q ∧ ¬ write q) ∧
    ∀ j, SendMessage.Compatible (selectSlot l j) (Reply.loan l code) read write
  localOps : ∀ read write, Compatible l code read write →
    ∀ op ∈ locals es, SendMessage.RISCV64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write

theorem race_free (g : Boundary c) {es} (run : Execution c es t) :
    RaceFree c es t := by
  refine ⟨(g.env.complete.2 _ _ run).2.text g.env.origin,protection g run,
    fun _ _ peer => ⟨peer.shared,peer.separate,?_⟩,fun _ _ => local_private g run⟩
  exact fun _ => ⟨peer.child.shared,peer.child.exclusive⟩


end Discv5.RequestStart.RISCV64
