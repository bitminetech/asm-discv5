import ImportedProofs.Secp256k1Sign.StepPeerResumeX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open OnAddNode.X86_64

variable {buf : OnDatagram.Buffers} {size n : Nat} {A : Crypto.Baseline.Authority}

variable {wire : ByteArray}

def PeerAccess (P : Word → Prop) (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers) (s : Cpu)
    (wire : ByteArray) (size n : Nat) : Prop :=
  ∃ b : OnAddNode.Layout, b.wire = wire ∧ b.state = buf.state ∧
    ∃ (scratch : buf.scratch = b.workspace.base) (ptr : buf.event = b.event.base),
      ∃ (images : ENRDecode.X86_64.LinkLayout),
      (∀ q, unread P s n q → ¬OnAddNode.Borrowed b q) ∧
      ∃ h : StepHost b (invoke l base (.addNode wire) s) images,
        ∀ e : Entered l base buf (.addNode b.wire) size (invoke l base (.addNode wire) s),
          Interface (h.entry e scratch ptr)

def PeerRun (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers) (s : Cpu)
    (wire : ByteArray) (t : Cpu) : Prop :=
  ∃ b : OnAddNode.Layout, b.wire = wire ∧ b.state = buf.state ∧
    buf.scratch = b.workspace.base ∧ buf.event = b.event.base ∧
    ∃ (images : ENRDecode.X86_64.LinkLayout),
    ∃ e : OnAddNode.X86_64.Entry b (invoke l base (.addNode wire) s) images, Interface e ∧
      ∃ events out, Complete e events out ∧ t = out

theorem PeerAccess.run (g : PeerAccess P l base buf s wire size n)
    (off : ∀ q, unread P s n q → ∀ k < 8, q ≠ s.regs.rsp-8 + BitVec.ofNat 64 k)
    (entered : Entered l base buf (.addNode wire) size (invoke l base (.addNode wire) s)) :
    ∃ t, PeerRun l base buf s wire t ∧ HandlerFrame P base (.addNode wire) s t n := by
  obtain ⟨b,rfl,root,scratch,ptr,images,apart,h,safe⟩ := g
  let e := h.entry entered scratch ptr
  obtain ⟨events,out,done⟩ := OnAddNode.X86_64.complete e
  exact ⟨_,⟨b,rfl,root,scratch,ptr,images,e,safe entered,events,out,done,rfl⟩,
    done.resume entered off apart⟩

end Discv5.Step.X86_64
