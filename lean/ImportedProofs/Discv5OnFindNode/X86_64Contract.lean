import ImportedProofs.Discv5OnFindNode.X86_64Child
namespace Discv5.OnFindNode.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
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

open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}
variable {auth : MsgFinish.X86_64.Authority}

variable {c : Driver l i d code initial}

open Reply (upper)
open SendMessage (Every Covers)

structure Protected (auth : MsgFinish.X86_64.Authority) (c : Driver l i d code initial) (es : List Event) (v : Cpu) : Prop where
  audited : Chain (Audit auth c) (route i) initial es v
  localOps : Every (Authorized l (callerCode initial).Contains) (locals es)
  mapped : ∀ op ∈ locals es, SendMessage.X86_64.Fetches op auth.executable ∧
      Covers auth.readable op.read ∧ Covers auth.writable op.write
  calls : Chain (ChildSafety auth c) (route i) initial es v
  depth : l.depth + (upper l).bytes + (NodesSend.outer l).bytes + (NodesPack.outer l).bytes + (own l).bytes = 4336
  extent : l.stack.bytes + (upper l).bytes + (NodesSend.outer l).bytes + (NodesPack.outer l).bytes + (own l).bytes = 4344

theorem protection (g : Boundary auth c) {es} (run : Execution c es t) :
    Protected auth c es t := by
  have chain := (g.env.complete.2 _ _ run).1
  refine ⟨chain,local_safe g.env run,local_mapped g run,
    chain.map (fun _ _ _ _ h => children h),?_,?_⟩
  · rw [Layout.depth_exact,NodesPack.outer,NodesSend.outer,Reply.upper,own,g.env.origin.arch]
    rfl
  · rw [Layout.stack,Layout.depth_exact,NodesPack.outer,NodesSend.outer,Reply.upper,own,Layout.linkBytes,g.env.origin.arch]
    rfl

structure RaceFree (auth : MsgFinish.X86_64.Authority) (c : Driver l i d code initial) (es : List Event) (v : Cpu) : Prop where
  text : ∀ q, code q → (byteView v.mem).read8 q = (byteView initial.mem).read8 q
  protectedOps : Protected auth c es v
  isolated : ∀ read write, Compatible l code read write →
    (∀ q, code q → ¬ write q) ∧
    (∀ q, privateByte l q → ¬ read q ∧ ¬ write q) ∧
    NodesPack.Compatible l (borrow l code) read write
  localOps : ∀ read write, Compatible l code read write →
    ∀ op ∈ locals es, SendMessage.X86_64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write

theorem race_free (g : Boundary auth c) {es} (run : Execution c es t) :
    RaceFree auth c es t := by
  refine ⟨(g.env.ranges run).2,protection g run,
    fun _ _ peer => ⟨peer.shared,peer.separate,peer.child⟩,fun _ _ => local_private g run⟩


end Discv5.OnFindNode.X86_64
