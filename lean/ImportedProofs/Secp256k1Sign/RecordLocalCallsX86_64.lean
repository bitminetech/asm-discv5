import ImportedProofs.Secp256k1Sign.RecordResidentX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Discv5.Baseline (Address Region)
open Crypto.X86_64 (byteView read64_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000

abbrev HeaderAsset (a : Authority) (l : LinkLayout) (base work : Val) (kind : Envelope) :=
  ResidentCall a l base work kind.edge RLPHeader.X86_64.byteImage 70 ⟨work,2112⟩

abbrev OctetAsset (a : Authority) (l : LinkLayout) (base work : Val) :=
  ResidentCall a l base work .signature RLPBytes.X86_64.byteImage 109 ⟨work,2112⟩

abbrev CopyAsset (a : Authority) (l : LinkLayout) (base work : Val) (edge : Edge) :=
  ResidentCall a l base work edge Copy.Image.x86_64 9

abbrev BodyAsset (a : Authority) (l : LinkLayout) (base work : Val) (kind : Envelope) :=
  CopyAsset a l base work kind.bodyEdge (scratchOutput work)

structure BufferAccess (a : Authority) (work : Val) : Prop where
  read : ∀ q, (⟨work,2112⟩ : Region).Contains q → a.readable q
  write : ∀ q, (⟨work,2112⟩ : Region).Contains q → a.writable q

variable {state work base addr : Val} {l : LinkLayout} {edge : Edge} {a : Authority}
    {i s t u v : Cpu} {m n : Mem} {x : Input} {sk : Vector UInt8 32} {kind : Envelope}
    {bs : List UInt8} {size : Nat} {dst : Region}

theorem SignGrant.buffer_access (g : SignGrant a state work addr i) : BufferAccess a work :=
  ⟨fun q hit => (g.bufferRead.grant q hit).2,fun q hit => (g.bufferWrite.grant q hit).2⟩

theorem BufferAccess.header (buffer : BufferAccess a work) (slot : StackAccess a state work)
    (room : SignSpace state work 1992)
    (asset : HeaderAsset a l base work kind s.mem)
    (live : s.ms = none) (df : s.flags.df = false) (sp : s.regs.rsp = work) :
    HeaderWindow (headerAuth a) state work (enter kind.edge l base s) := by
  let child := enter kind.edge l base s
  have stack : child.regs.rsp = work - 8#64 := congrArg (fun p : Val => p - 8#64) sp
  have slotEq : RLPHeader.X86_64.returnSlot child = stackCell work :=
    congrArg (fun p => (⟨p,8⟩ : Region)) stack
  have ret : RLPHeader.X86_64.continuation child = backPC base kind.edge := read64_write64 _ _ _
  change HeaderWindow _ _ _ child
  refine ⟨room.toSpace,live,(asset.entered room sp).loaded,asset.valid,slotEq.symm ▸ slot.valid,
    asset.separate,slotEq.symm ▸ slot.buffer,?_,df,?_,asset.canonicalCode,ret.symm ▸ asset.back,
    asset.fetch,buffer.write,?_,?_,ret.symm ▸ asset.resume⟩
  · rw [stack];exact slot.aligned
  · rw [stack,BitVec.sub_add_cancel];exact slot.address
  · rw [slotEq];exact slot.read
  · rw [ret];exact asset.outside

theorem BufferAccess.signature_window (buffer : BufferAccess a work) (slot : StackAccess a state work)
    (room : SignSpace state work 1992)
    (asset : OctetAsset a l base work s.mem)
    (live : s.ms = none) (df : s.flags.df = false) (sp : s.regs.rsp = work) :
    SignatureWindow (bytesAuth a) state work (enter .signature l base s) := by
  let child := enter .signature l base s
  have stack : child.regs.rsp = work - 8#64 := congrArg (fun p : Val => p - 8#64) sp
  have slotEq : RLPBytes.X86_64.returnSlot child = stackCell work :=
    congrArg (fun p => (⟨p,8⟩ : Region)) stack
  have ret : RLPBytes.X86_64.continuation child = backPC base .signature := read64_write64 _ _ _
  change SignatureWindow _ _ _ child
  refine ⟨room.toSpace,live,(asset.entered room sp).loaded,asset.valid,slotEq.symm ▸ slot.valid,
    asset.separate,slotEq.symm ▸ slot.buffer,?_,df,?_,asset.canonicalCode,ret.symm ▸ asset.back,
    asset.fetch,buffer.write,buffer.read,?_,?_,ret.symm ▸ asset.resume⟩
  · rw [stack];exact slot.aligned
  · rw [stack,BitVec.sub_add_cancel];exact slot.address
  · rw [slotEq];exact slot.read
  · rw [ret];exact asset.outside

theorem copy_admission {src : Region} (slot : StackAccess a state work)
    (room : SignSpace state work 1992) (asset : CopyAsset a l base work edge dst s.mem)
    (live : s.ms = none) (df : s.flags.df = false) (sp : s.regs.rsp = work)
    (apart : (stackCell work).Disjoint dst)
    (reads : ∀ q, src.Contains q → a.readable q) (writes : ∀ q, dst.Contains q → a.writable q) :
    CopyLoan (copyAuth a) src dst (enter edge l base s) := by
  let child := enter edge l base s
  have stack : child.regs.rsp = work - 8#64 := congrArg (fun p : Val => p - 8#64) sp
  have slotEq : Copy.X86_64.stack child = stackCell work :=
    congrArg (fun p => (⟨p,8⟩ : Region)) stack
  have ret : Copy.X86_64.continuation child = backPC base edge := read64_write64 _ _ _
  change CopyLoan _ _ _ child
  refine ⟨(asset.entered room sp).loaded,live,df,asset.valid,slotEq.symm ▸ slot.valid,
    asset.separate,slotEq.symm ▸ apart,?_,ret.symm ▸ asset.back,?_,ret.symm ▸ asset.resume,asset.fetch,
    reads,?_,writes⟩
  · rw [stack];exact slot.aligned
  · rw [ret];exact asset.outside
  · rw [slotEq];exact slot.read

end Discv5.RecordBuild.X86_64
