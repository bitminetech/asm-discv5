import ImportedProofs.Secp256k1Sign.RecordContentEntryX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Discv5.Baseline (Address Region)
open Crypto.X86_64 (byteView read64_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000

structure PublicationAssets (a : Authority) (l : LinkLayout) (base state work : Val) (m : Mem) : Prop where
  helper : CopyAsset a l base work .publish ⟨state,2096⟩ m
  writable : ∀ q, (⟨state,2096⟩ : Region).Contains q → a.writable q
  target : canonical (base + 327) = true

variable {state work base addr : Val} {l : LinkLayout} {edge : Edge} {a : Authority}
    {i s t u v : Cpu} {m n : Mem} {x : Input} {sk : Vector UInt8 32} {kind : Envelope}
    {bs : List UInt8} {size : Nat} {dst : Region}

variable {prior : Arm64.Memory} {sig : ByteArray}
    {xs : List RLPHeader.X86_64.Access} {ys : List RLPBytes.X86_64.Access} {events : List Copy.X86_64.Observation}
attribute [local irreducible] signature wire

theorem PublicationAssets.updated (h : PublicationAssets a l base state work m)
    (steps : RecordBuild.Stable work 1992 56 (byteView m) (byteView n)) :
    PublicationAssets a l base state work n := ⟨h.helper.updated steps,h.writable,h.target⟩

theorem PublicationAssets.loan (h : PublicationAssets a l base state work s.mem)
    (slot : StackAccess a state work) (buffer : BufferAccess a work) (room : SignSpace state work 1992)
    (run : Produced (headerAuth a) (bytesAuth a) (copyAuth a) l base state work x sk prior sig s t u v xs ys events) :
    CopyLoan (copyAuth a) ⟨work,2112⟩ ⟨state,2096⟩ (publishEntry l base (execute recordGuard v)) := by
  have before := h.updated (widen_local run.local_write room (by intro;decide))
  have cursor : v.regs.rax = v.regs.r12 + BitVec.ofNat 64 (wire x sig).length := by rw [run.dest,run.cursor]
  have fit := run.candidate.extent
  obtain ⟨_,mem,live,top,st,df,_⟩ :=
    record_guard run.copy.transfer.live run.pc (by omega) h.target cursor
  have dir : v.flags.df = false :=
    (congrArg (fun q : Cpu => q.flags.df) run.copy.transfer.frame).trans run.copy.transfer.admitted.dfClear
  obtain ⟨_,alive,sp,forward,store,_⟩ := publish_args live
  have asset : CopyAsset a l base work .publish ⟨state,2096⟩
      (execute publishArgs (execute recordGuard v)).mem := by
    rw [store,st,run.ptr,mem]
    apply before.helper.transport
    intro q hit
    rw [Mem.writeSize,Discv5.Bucket.X86_64.writeN_outside]
    intro j hj eq
    apply before.helper.separate q hit
    rw [eq]
    have inside := offset_in (i := 184+j) room.stateValid (by change j < 8 at hj;omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at inside
    exact inside
  exact copy_admission slot room asset alive (forward.trans (df.trans dir))
    (sp.trans (top.trans run.stack)) slot.data buffer.read h.writable

end Discv5.RecordBuild.X86_64
