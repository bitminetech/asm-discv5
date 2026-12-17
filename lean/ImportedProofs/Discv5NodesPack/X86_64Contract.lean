import ImportedProofs.Discv5NodesPack.X86_64Child

namespace Discv5.NodesPack.X86_64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}


open PacketEncode.X86_64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}
variable {auth : MsgFinish.X86_64.Authority}
variable {c : Driver l code R I}

open SendMessage (Every Covers)

structure Protected (auth : MsgFinish.X86_64.Authority) (c : Driver l code R I) (initial : Cpu) (flag : Word) (es : List Event) (v : Cpu) : Prop where
  audited : Chain (Audit auth c initial) (script flag R) initial es v
  localOps : Every (Authorized l (callerCode initial).Contains) (locals es)
  mapped : ∀ op ∈ locals es, SendMessage.X86_64.Fetches op auth.executable ∧
      Covers auth.readable op.read ∧ Covers auth.writable op.write
  calls : Chain (ChildSafety auth c) (script flag R) initial es v
  depth : l.depth + (Reply.upper l).bytes + (NodesSend.outer l).bytes + (outer l).bytes = 4256

theorem protection (g : Boundary auth c initial flag) {es} (run : Execution c initial flag es t) :
    Protected auth c initial flag es t := by
  have chain := (g.env.complete.2 _ _ run).1
  refine ⟨chain,local_safe g.env run,local_mapped g run,
    chain.map (fun _ _ _ _ h => children g.env.origin h),?_⟩
  rw [Layout.depth_exact,outer,NodesSend.outer,Reply.upper,g.env.origin.arch]
  rfl

structure RaceFree (auth : MsgFinish.X86_64.Authority) (c : Driver l code R I) (initial : Cpu) (flag : Word) (es : List Event) (v : Cpu) : Prop where
  text : ∀ q, code q → (byteView v.mem).read8 q = (byteView initial.mem).read8 q
  protectedOps : Protected auth c initial flag es v
  isolated : ∀ read write, Compatible l code read write →
    (∀ q, code q → ¬ write q) ∧
    (∀ q, privateByte l q → ¬ read q ∧ ¬ write q) ∧
    NodesSend.Compatible l (loan l code) read write
  localOps : ∀ read write, Compatible l code read write →
    ∀ op ∈ locals es, SendMessage.X86_64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write

theorem race_free (g : Boundary auth c initial flag) {es} (run : Execution c initial flag es t) :
    RaceFree auth c initial flag es t :=
  ⟨(g.env.complete.2 _ _ run).2.text,protection g run,
    fun _ _ peer => ⟨peer.shared,peer.separate,peer.child⟩,fun _ _ => local_private g run⟩

end Discv5.NodesPack.X86_64
