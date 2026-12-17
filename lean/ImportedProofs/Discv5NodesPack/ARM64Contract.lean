import ImportedProofs.Discv5NodesPack.ARM64Child

namespace Discv5.NodesPack.ARM64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}


open PacketEncode.ARM64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}
variable {c : Driver l code R I}

open SendMessage (Every Covers)

structure Protected (c : Driver l code R I) (initial : State) (flag : Word) (es : List Event) (v : State) : Prop where
  audited : Chain (Audit c initial) (script flag R) initial es v
  localOps : Every (Authorized l (callerCode initial).Contains) (locals es)
  mapped : ∀ op ∈ locals es, SendMessage.ARM64.Fetches op (fun q => initial.mem.canExec q 1 = true) ∧
      Covers (fun q => initial.mem.canRead q 1 = true) op.read ∧ Covers (fun q => initial.mem.canWrite q 1 = true) op.write
  calls : Chain (ChildSafety c) (script flag R) initial es v
  depth : l.depth + (Reply.upper l).bytes + (NodesSend.outer l).bytes + (outer l).bytes = 4368

theorem protection (g : Boundary c initial flag) {es} (run : Execution c initial flag es t) :
    Protected c initial flag es t := by
  have chain := (g.env.complete.2 _ _ run).1
  refine ⟨chain,local_safe g.env run,local_mapped g run,
    chain.map (fun _ _ _ _ h => children g.env.origin h),?_⟩
  rw [Layout.depth_exact,outer,NodesSend.outer,Reply.upper,g.env.origin.arch]
  rfl

structure RaceFree (c : Driver l code R I) (initial : State) (flag : Word) (es : List Event) (v : State) : Prop where
  text : ∀ q, code q → v.mem.read8 q = initial.mem.read8 q
  protectedOps : Protected c initial flag es v
  isolated : ∀ read write, Compatible l code read write →
    (∀ q, code q → ¬ write q) ∧
    (∀ q, privateByte l q → ¬ read q ∧ ¬ write q) ∧
    NodesSend.Compatible l (loan l code) read write
  localOps : ∀ read write, Compatible l code read write →
    ∀ op ∈ locals es, SendMessage.ARM64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write

theorem race_free (g : Boundary c initial flag) {es} (run : Execution c initial flag es t) :
    RaceFree c initial flag es t :=
  ⟨(g.env.complete.2 _ _ run).2.text,protection g run,
    fun _ _ peer => ⟨peer.shared,peer.separate,peer.child⟩,fun _ _ => local_private g run⟩

end Discv5.NodesPack.ARM64
