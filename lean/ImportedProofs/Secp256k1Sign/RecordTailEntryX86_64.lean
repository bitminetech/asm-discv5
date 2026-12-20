import ImportedProofs.Secp256k1Sign.RecordPublishEntryX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Discv5.Baseline (Address Region)
open Crypto.X86_64 (byteView read64_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000

structure AfterAssets (a : Authority) (l : LinkLayout) (base state work : Val) (m : Mem) : Prop where
  header : HeaderAsset a l base work .record m
  octets : OctetAsset a l base work m
  body : BodyAsset a l base work .record m
  publication : PublicationAssets a l base state work m
  buffer : BufferAccess a work
  slot : StackAccess a state work

variable {state work base addr : Val} {l : LinkLayout} {edge : Edge} {a : Authority}
    {i s t u v : Cpu} {m n : Mem} {x : Input} {sk : Vector UInt8 32} {kind : Envelope}
    {bs : List UInt8} {size : Nat} {dst : Region}

variable {prior : Arm64.Memory} {sig : ByteArray}
    {xs : List RLPHeader.X86_64.Access} {ys : List RLPBytes.X86_64.Access} {events : List Copy.X86_64.Observation}
attribute [local irreducible] signature wire

theorem AfterAssets.updated (h : AfterAssets a l base state work m)
    (step : RecordBuild.Stable work 1992 56 (byteView m) (byteView n)) : AfterAssets a l base state work n :=
  ⟨h.header.updated step,h.octets.updated step,h.body.updated step,h.publication.updated step,
    h.buffer,h.slot⟩

theorem AfterAssets.octet_entry (h : AfterAssets a l base state work s.mem)
    (room : SignSpace state work 1992) (small : (payload x).length ≤ 233)
    (first : ListRun (headerAuth a) l base state work .record x s t xs) :
    SignatureWindow (bytesAuth a) state work (signatureCall l base t) := by
  have step := h.updated (widen_local (first.local_write small) room (by intro;decide))
  obtain ⟨_,live,mem,sp,_,_,_,dir,_⟩ := signature_args first.done.restored.2.2.1
  exact h.buffer.signature_window h.slot room (mem.symm ▸ step.octets) live (dir.trans first.direction)
    (sp.trans first.stack)

theorem AfterAssets.body_entry (h : AfterAssets a l base state work s.mem)
    (room : SignSpace state work 1992)
    (first : ListRun (headerAuth a) l base state work .record x s t xs)
    (second : Sealed (bytesAuth a) l base state work x sk prior sig t u ys) :
    CopyLoan (copyAuth a) (scratchInput work) (scratchOutput work) (bodyCall l base .record u) := by
  obtain ⟨_,_,mem,sp,_⟩ := signature_args first.done.restored.2.2.1
  have push : LocalWrite work true (byteView t.mem) (byteView (signatureCall l base t).mem) := by
    change LocalWrite _ _ _ (byteView ((execute signatureArgs t).mem.writeSize .q
      ((execute signatureArgs t).regs.rsp - 8#64) _))
    rw [mem,sp,first.stack]
    exact return_write _ _ _
  have step := h.updated (widen_local
    ((first.local_write second.fits).trans (push.trans second.called.local_write)) room (by intro;decide))
  have dir : u.flags.df = false := (congrArg (fun q : Cpu => q.flags.df)
    second.called.done.restored.2.2.2.symm).trans second.called.entry.directionClear
  exact h.buffer.body_entry h.slot room step.body second.called.done.restored.2.2.1 dir second.stack

theorem Resumption.tail {initial signer : Cpu}
    (h : Resumption base (statePtr initial) x sk prior initial signer s)
    (room : SignSpace (statePtr initial) (workPtr initial) 1992)
    (off : ∀ q, savedAt initial q → ¬Copy.ARM64.Within (statePtr initial + 184) 308 q)
    (df : s.flags.df = false) (assets : AfterAssets a l base (statePtr initial) (workPtr initial) s.mem) :
    ∃ out observed, RecordTail (headerAuth a) (bytesAuth a) (copyAuth a) l base (statePtr initial)
        (workPtr initial) x sk prior s out observed ∧
      ExitPoint base (statePtr initial) (workPtr initial) x sk prior out ∧
      Saved initial out ∧ RecordWrite (statePtr initial) (workPtr initial) true (byteView s.mem) (byteView out.mem) :=
  h.complete room.toSpace (caller_slot room)
    (assets.buffer.list_entry assets.slot room assets.header h.live df h.top)
    (fun _ _ first => assets.octet_entry room h.result.fits first)
    (fun _ _ _ _ _ first second => assets.body_entry room first second)
    off assets.publication.target
    (fun _ _ _ _ _ _ _ run _ => assets.publication.loan assets.slot assets.buffer room run)

end Discv5.RecordBuild.X86_64
