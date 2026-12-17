import ImportedProofs.Discv5NodesPack.RISCV64Child

noncomputable section

namespace Discv5.NodesPack.RISCV64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}


open PacketEncode.RISCV64 (fixedRegs)

variable {n k : Nat} {j : SiteIndex} {R : Request} {I : Input}
variable {c : Driver p l code R I}

open SendMessage (Every Covers)

structure Protected (base : Address) (c : Driver p l code R I) (initial : Machine) (flag : Word) (es : List Event) (v : Machine) : Prop where
  audited : Chain (Audit base c initial) (script flag R) initial es v
  localOps : Every (Authorized l (callerCode base).Contains) (locals es)
  mapped : ∀ op ∈ locals es, SendMessage.RISCV64.Fetches op p.executable ∧
      Covers p.readable op.read ∧ Covers p.writable op.write
  calls : Chain (ChildSafety base c) (script flag R) initial es v
  depth : l.depth + (Reply.upper l).bytes + (NodesSend.outer l).bytes + (outer l).bytes = 4512

theorem protection (g : Boundary base c initial flag) {es} (run : Execution base c initial flag es t) :
    Protected base c initial flag es t := by
  have chain := (g.env.complete.2 _ _ run).1
  refine ⟨chain,local_safe g.env run,local_mapped g run,
    chain.map (fun _ _ _ _ h => children g.env.origin h),?_⟩
  rw [Layout.depth_exact,outer,NodesSend.outer,Reply.upper,g.env.origin.arch]
  rfl

structure RaceFree (base : Address) (c : Driver p l code R I) (initial : Machine) (flag : Word) (es : List Event) (v : Machine) : Prop where
  text : ∀ q, code q → (ramView p v).read8 q = (ramView p initial).read8 q
  protectedOps : Protected base c initial flag es v
  isolated : ∀ read write, Compatible l code read write →
    (∀ q, code q → ¬ write q) ∧
    (∀ q, privateByte l q → ¬ read q ∧ ¬ write q) ∧
    NodesSend.Compatible l (loan l code) read write
  localOps : ∀ read write, Compatible l code read write →
    ∀ op ∈ locals es, SendMessage.RISCV64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write

theorem race_free (g : Boundary base c initial flag) {es} (run : Execution base c initial flag es t) :
    RaceFree base c initial flag es t :=
  ⟨(g.env.complete.2 _ _ run).2.text,protection g run,
    fun _ _ peer => ⟨peer.shared,peer.separate,peer.child⟩,fun _ _ => local_private g run⟩

end Discv5.NodesPack.RISCV64
