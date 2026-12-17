import ImportedProofs.Discv5OnNodes.RISCV64Child

noncomputable section
namespace Discv5.OnNodes.RISCV64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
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

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

open OnAddNode.RISCV64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.RISCV64.LinkedImage} {x : Item}

variable {c : Driver p base l i d code initial}

open OnPong (Compatible privateByte)
open Reply (upper)
open SendMessage (Every Covers)

structure Protected (c : Driver p base l i d code initial) (es : List Event) (v : Machine) : Prop where
  audited : Chain (Audit c) (route i) initial es v
  localOps : Every (Authorized l (callerCode base).Contains) (locals es)
  mapped : ∀ op ∈ locals es, SendMessage.RISCV64.Fetches op p.executable ∧
      Covers p.readable op.read ∧ Covers p.writable op.write
  calls : Chain (ChildSafety c) (route i) initial es v
  depth : l.depth + (upper l).bytes + (LookupAdvance.outer l).bytes + (LookupStart.own l).bytes + (own l).bytes = 4624
  extent : l.stack.bytes + (upper l).bytes + (LookupAdvance.outer l).bytes + (LookupStart.own l).bytes + (own l).bytes = 4624

theorem protection (g : Boundary c) {es} (run : Execution c es t) :
    Protected c es t := by
  have chain := (g.env.complete.2 _ _ run).1
  refine ⟨chain,local_safe g.env run,local_mapped g run,
    chain.map (fun _ _ _ _ h => children h),?_,?_⟩
  · rw [Layout.depth_exact,Reply.upper,LookupAdvance.outer,LookupStart.own,own,g.env.origin.arch]
    rfl
  · rw [Layout.stack,Layout.depth_exact,Reply.upper,LookupAdvance.outer,LookupStart.own,own,Layout.linkBytes,g.env.origin.arch]
    rfl

structure RaceFree (c : Driver p base l i d code initial) (es : List Event) (v : Machine) : Prop where
  text : ∀ q, code q → (ramView p v).read8 q = (ramView p initial).read8 q
  protectedOps : Protected c es v
  isolated : ∀ read write, Compatible l code read write →
    (∀ q, code q → ¬ write q) ∧
    (∀ q, privateByte l q → ¬ read q ∧ ¬ write q) ∧
    LookupStart.Compatible l (borrow l code) read write ∧
    ((∀ q, Private l q → ¬ read q ∧ ¬ write q) →
      ∀ j x, NodesRecord.Compatible (visitLayout l i j x) read write)
  localOps : ∀ read write, Compatible l code read write →
    ∀ op ∈ locals es, SendMessage.RISCV64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write

theorem race_free (g : Boundary c) {es} (run : Execution c es t) :
    RaceFree c es t := by
  refine ⟨(g.env.ranges run).2,protection g run,
    ?_,fun _ _ => local_private g run⟩
  intro read write peer
  refine ⟨peer.shared,peer.separate,peer.retire,?_⟩
  intro area j x
  have o := g.env.origin
  exact ⟨fun q h owned => (area q (visit_private o.envelope o.retire owned)).1 h,
    fun q h loan => (area q (borrowed_private o.envelope o.retire loan)).2 h⟩


end Discv5.OnNodes.RISCV64
