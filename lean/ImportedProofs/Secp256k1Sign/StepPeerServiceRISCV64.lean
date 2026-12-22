import ImportedProofs.Secp256k1Sign.StepPeerResumeRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open LeanRV64D
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.RecordChange.RISCV64 (projection)
open OnAddNode.RISCV64

variable {buf : OnDatagram.Buffers} {size n : Nat} {m : RegisterMachine}

variable {wire : ByteArray}

def PeerAccess (P : Word → Prop) (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers) (s : CPU) (m : RegisterMachine)
    (wire : ByteArray) (size n : Nat) : Prop :=
  ∃ b : OnAddNode.Layout, b.wire = wire ∧ b.state = buf.state ∧
    ∃ (scratch : buf.scratch = b.workspace.base) (ptr : buf.event = b.event.base),
      ∃ (view : TranslatedMemory) (place : Bucket.RISCV64.Placement) (images : ENRDecode.RISCV64.LinkedImage),
      ∃ (mapped : VirtualState view m (invoke l base (.addNode wire) s))
        (lengthBytes : ∀ k < 8, let q := b.event.base+16+BitVec.ofNat 64 k
          view.observed q ∧ place.physical q = view.backing q)
        (payload : ∀ k < b.wire.size, let q := b.payload.base+BitVec.ofNat 64 k
          view.observed q ∧ place.physical q = view.backing q),
      (∀ q, unread P s n q → view.observed q → ∀ a, view.backing q = place.physical a → ¬OnAddNode.Borrowed b a) ∧
      ∃ h : StepHost b place (invoke l base (.addNode wire) s).pc m images,
        ∀ e : Entered l base buf (.addNode b.wire) size (invoke l base (.addNode wire) s),
          Interface (h.entry mapped lengthBytes payload e scratch ptr)

def PeerRun (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers) (s : CPU) (m : RegisterMachine)
    (wire : ByteArray) (t : CPU) : Prop :=
  ∃ b : OnAddNode.Layout, b.wire = wire ∧ b.state = buf.state ∧
    buf.scratch = b.workspace.base ∧ buf.event = b.event.base ∧
    ∃ (view : TranslatedMemory) (place : Bucket.RISCV64.Placement) (images : ENRDecode.RISCV64.LinkedImage),
    VirtualState view m (invoke l base (.addNode wire) s) ∧
    ∃ e : OnAddNode.RISCV64.Entry b place (invoke l base (.addNode wire) s).pc m images, Interface e ∧
      ∃ events out, Complete e events out ∧ t = projection view out (invoke l base (.addNode wire) s)

theorem PeerAccess.run (g : PeerAccess P l base buf s m wire size n)
    (entered : Entered l base buf (.addNode wire) size (invoke l base (.addNode wire) s)) :
    ∃ t, PeerRun l base buf s m wire t ∧ HandlerFrame P base (.addNode wire) s t n := by
  obtain ⟨b,rfl,root,scratch,ptr,view,place,images,mapped,lengthBytes,payload,apart,h,safe⟩ := g
  let e := h.entry mapped lengthBytes payload entered scratch ptr
  obtain ⟨events,out,done⟩ := OnAddNode.RISCV64.complete e
  exact ⟨_,⟨b,rfl,root,scratch,ptr,view,place,images,mapped,e,safe entered,events,out,done,rfl⟩,
    done.resume entered mapped apart⟩

end Discv5.Step.RISCV64
