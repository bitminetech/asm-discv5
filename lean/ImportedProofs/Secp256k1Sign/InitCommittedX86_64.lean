import ImportedProofs.Secp256k1Sign.InitDecisionX86_64
import ImportedProofs.Secp256k1Sign.InitCommit
import Proofs.HMACSHA256.X86FrameMemory

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (Same StateBytes window)

set_option maxRecDepth 32000
set_option maxHeartbeats 2500000
attribute [local irreducible] reference

variable {l : LinkLayout} {f : Frame} {s t : Cpu} {c : Config} {before : StateBytes}

structure Clearing (f : Frame) (t : Cpu) (c : Config) : Prop where
  sitePC : At f t (site .clear)
  dst : t.regs.get .rdi = f.output + 2096
  len : t.regs.get .rsi = 243296
  data : Built c 0 (window t.mem.read f.output)

def OffLink (f : Frame) (p : Address) (n : Nat) :=
  ∀ i < n, 8 ≤ (p + BitVec.ofNat 64 i - (f.sp - 8#64)).toNat

theorem At.push_keeps {e : Edge} {p : Address} {n : Nat} (h : At f s (site e))
    (off : OffLink f p n) (j : Nat) (hj : j < n) :
    window (invoke l f e s).mem.read p j = window s.mem.read p j := by
  apply Crypto.HMACSHA256.X86_64.store64_outside
  rw [h.stack]
  exact off j hj

theorem Committing.copy {g tr} (h : Committing f s c)
    (off : OffLink f f.stage 2096)
    (entry : Copy.X86_64.Entry g (invoke l f .publish s))
    (done : Copied 2096 (invoke l f .publish s) t tr) :
    Clearing f (execute clearArgs t) c := by
  obtain ⟨pos,last⟩ := done.after h.sitePC entry
  rw [h.dst,h.len] at last
  obtain ⟨atClear,mem,front,len⟩ := At.clear_call pos last
  refine ⟨atClear,front,len,?_⟩
  rw [mem]
  have moved := done.2.2
  change Transfer 2096 id (invoke l f .publish s).mem.read t.mem.read (s.regs.get .rdi) (s.regs.get .rsi) at moved
  rw [h.dst,h.src] at moved
  exact Transfer.commit h.data (h.sitePC.push_keeps off) moved (fun _ _ => rfl)

theorem Clearing.zero {g tr} (h : Clearing f s c)
    (off : OffLink f f.output 2096)
    (entry : Zero.X86_64.Entry g (invoke l f .clear s))
    (done : Zeroed 243296 (invoke l f .clear s) t tr) :
    Settled f (execute ok t) c before 0 := by
  have pos := done.after h.sitePC entry
  obtain ⟨close,mem⟩ := successful pos
  refine ⟨close,?_⟩
  rw [mem]
  have clear := done.2.2
  change Cleared 243296 id (invoke l f .clear s).mem.read t.mem.read (s.regs.get .rdi) at clear
  rw [h.dst] at clear
  exact Cleared.complete h.data (h.sitePC.push_keeps off) clear (apart_tail _) (fun _ _ => rfl)

end Discv5.Init.X86_64
