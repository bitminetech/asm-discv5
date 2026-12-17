import ImportedProofs.Discv5OnNodes.X86_64Child

noncomputable section
namespace Discv5.OnNodes.X86_64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

open Bucket.X86_64 (read_write_word)

open OnAddNode.X86_64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.X86_64.LinkLayout} {x : Item}

variable {c : Driver l i d code initial}

open OnPong (Compatible privateByte)
open Reply (upper)
open SendMessage (Every Covers)

structure Protected (auth : MsgFinish.X86_64.Authority) (c : Driver l i d code initial) (es : List Event) (v : Cpu) : Prop where
  audited : Chain (Audit auth c) (route i) initial es v
  localOps : Every (Authorized l (callerCode initial).Contains) (locals es)
  mapped : ∀ op ∈ locals es, SendMessage.X86_64.Fetches op auth.executable ∧
      Covers auth.readable op.read ∧ Covers auth.writable op.write
  calls : Chain (ChildSafety auth c) (route i) initial es v
  depth : l.depth + (upper l).bytes + (LookupAdvance.outer l).bytes + (LookupStart.own l).bytes + (own l).bytes = 4336
  extent : l.stack.bytes + (upper l).bytes + (LookupAdvance.outer l).bytes + (LookupStart.own l).bytes + (own l).bytes = 4344

theorem protection (g : Boundary auth c) {es} (run : Execution c es t) :
    Protected auth c es t := by
  have chain := (g.env.complete.2 _ _ run).1
  refine ⟨chain,local_safe g.env run,local_mapped g run,
    chain.map (fun _ _ _ _ h => children h),?_,?_⟩
  · rw [Layout.depth_exact,Reply.upper,LookupAdvance.outer,LookupStart.own,own,g.env.origin.arch]
    rfl
  · rw [Layout.stack,Layout.depth_exact,Reply.upper,LookupAdvance.outer,LookupStart.own,own,Layout.linkBytes,g.env.origin.arch]
    rfl

structure RaceFree (auth : MsgFinish.X86_64.Authority) (c : Driver l i d code initial) (es : List Event) (v : Cpu) : Prop where
  text : ∀ q, code q → (byteView v.mem).read8 q = (byteView initial.mem).read8 q
  protectedOps : Protected auth c es v
  isolated : ∀ read write, Compatible l code read write →
    (∀ q, code q → ¬ write q) ∧
    (∀ q, privateByte l q → ¬ read q ∧ ¬ write q) ∧
    LookupStart.Compatible l (borrow l code) read write ∧
    ((∀ q, Private l q → ¬ read q ∧ ¬ write q) →
      ∀ j x, NodesRecord.Compatible (visitLayout l i j x) read write)
  localOps : ∀ read write, Compatible l code read write →
    ∀ op ∈ locals es, SendMessage.X86_64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write

theorem race_free (g : Boundary auth c) {es} (run : Execution c es t) :
    RaceFree auth c es t := by
  refine ⟨(g.env.ranges run).2,protection g run,
    ?_,fun _ _ => local_private g run⟩
  intro read write peer
  refine ⟨peer.shared,peer.separate,peer.retire,?_⟩
  intro area j x
  have o := g.env.origin
  exact ⟨fun q h owned => (area q (visit_private o.envelope o.retire owned)).1 h,
    fun q h loan => (area q (borrowed_private o.envelope o.retire loan)).2 h⟩


end Discv5.OnNodes.X86_64
