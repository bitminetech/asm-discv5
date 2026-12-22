import ImportedProofs.Secp256k1Sign.StepPeerResumeARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open OnAddNode.ARM64

variable {buf : OnDatagram.Buffers} {size n : Nat}

variable {wire : ByteArray}

def PeerAccess (P : Word → Prop) (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers) (s : State)
    (wire : ByteArray) (size n : Nat) : Prop :=
  ∃ b : OnAddNode.Layout, b.wire = wire ∧ b.state = buf.state ∧
    ∃ (scratch : buf.scratch = b.workspace.base) (ptr : buf.event = b.event.base),
      ∃ (images : Binding),
      (∀ q, unread P s n q → ¬OnAddNode.Borrowed b q) ∧
      ∃ h : StepHost b (invoke l base (.addNode wire) s) images,
        ∀ e : Entered l base buf (.addNode b.wire) size (invoke l base (.addNode wire) s),
          Interface (h.entry e scratch ptr)

def PeerRun (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers) (s : State)
    (wire : ByteArray) (t : State) : Prop :=
  ∃ b : OnAddNode.Layout, b.wire = wire ∧ b.state = buf.state ∧
    buf.scratch = b.workspace.base ∧ buf.event = b.event.base ∧
    ∃ (images : Binding),
    ∃ e : OnAddNode.ARM64.Entry b (invoke l base (.addNode wire) s) images, Interface e ∧
      ∃ events out, Complete e events out ∧ t = out

theorem PeerAccess.run (g : PeerAccess P l base buf s wire size n)
    (entered : Entered l base buf (.addNode wire) size (invoke l base (.addNode wire) s)) :
    ∃ t, PeerRun l base buf s wire t ∧ HandlerFrame P base (.addNode wire) s t n := by
  obtain ⟨b,rfl,root,scratch,ptr,images,apart,h,safe⟩ := g
  let e := h.entry entered scratch ptr
  obtain ⟨events,out,done⟩ := OnAddNode.ARM64.complete e
  exact ⟨_,⟨b,rfl,root,scratch,ptr,images,e,safe entered,events,out,done,rfl⟩,
    done.resume entered apart⟩

end Discv5.Step.ARM64
