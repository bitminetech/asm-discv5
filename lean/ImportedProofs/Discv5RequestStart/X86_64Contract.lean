import ImportedProofs.Discv5Reply.Permissions
import ImportedProofs.Discv5RequestStart.X86_64Child
namespace Discv5.RequestStart.X86_64
open RequestDispatch
open Reply (upper)
open RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

open Reply (Compatible privateByte)
open SendMessage (Covers Every)

theorem ResultState.text (h : ResultState l i a code initial t)
    (o : Start l i a code initial) :
    ∀ q, code q → (byteView t.mem).read8 q = (byteView initial.mem).read8 q := by
  rcases h.effect with ⟨_,save⟩|⟨_,allocation⟩
  · exact save_text o.space save
  · exact allocation.text

structure Protected (auth : MsgFinish.X86_64.Authority) (c : Driver l i a code initial) (es : List Event) (v : Cpu) : Prop where
  audited : Chain (Audit auth c) (script l (byteView initial.mem)) initial es v
  localOps : Every (Authorized l (callerCode initial).Contains) (locals es)
  mapped : ∀ op ∈ locals es, SendMessage.X86_64.Fetches op auth.executable ∧
      Covers auth.readable op.read ∧ Covers auth.writable op.write
  calls : Chain (ChildSafety auth c) (script l (byteView initial.mem)) initial es v
  depth : l.depth + (upper l).bytes = 4112
  extent : l.stack.bytes + (upper l).bytes = 4120

theorem protection (g : Boundary auth c) {es} (run : Execution c es t) :
    Protected auth c es t := by
  have chain := (g.env.complete.2 _ _ run).1
  refine ⟨chain,local_safe g.env run,local_mapped g run,
    chain.map (fun _ _ _ _ h => children h),?_,?_⟩
  · rw [Layout.depth_exact,Reply.upper,g.env.origin.arch]
    rfl
  · rw [Layout.stack,Layout.depth_exact,Reply.upper,Layout.linkBytes,g.env.origin.arch]
    rfl

structure RaceFree (auth : MsgFinish.X86_64.Authority) (c : Driver l i a code initial) (es : List Event) (v : Cpu) : Prop where
  text : ∀ q, code q → (byteView v.mem).read8 q = (byteView initial.mem).read8 q
  protectedOps : Protected auth c es v
  isolated : ∀ read write, Compatible l code read write →
    (∀ q, code q → ¬ write q) ∧
    (∀ q, privateByte l q → ¬ read q ∧ ¬ write q) ∧
    ∀ j, SendMessage.Compatible (selectSlot l j) (Reply.loan l code) read write
  localOps : ∀ read write, Compatible l code read write →
    ∀ op ∈ locals es, SendMessage.X86_64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write

theorem race_free (g : Boundary auth c) {es} (run : Execution c es t) :
    RaceFree auth c es t := by
  refine ⟨(g.env.complete.2 _ _ run).2.text g.env.origin,protection g run,
    fun _ _ peer => ⟨peer.shared,peer.separate,?_⟩,fun _ _ => local_private g run⟩
  exact fun _ => ⟨peer.child.shared,peer.child.exclusive⟩


end Discv5.RequestStart.X86_64
