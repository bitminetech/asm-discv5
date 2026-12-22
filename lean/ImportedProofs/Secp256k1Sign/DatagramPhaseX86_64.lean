import ImportedProofs.Secp256k1Sign.DatagramEventsX86_64
import Proofs.Discv5BucketX86_64Memory
import ImportedProofs.Secp256k1Sign.DatagramFrontTraceX86_64

namespace Discv5.OnDatagram.X86_64

open X86
open Discv5.Copy.X86_64 (Grants Completed Entry Observation)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory store64_outside)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxHeartbeats 6200000
set_option maxRecDepth 54000
attribute [local irreducible] execute Mem.readSize normalized

variable {l : LinkLayout} {b : Buffers} {i : Input} {s t u : Cpu}
  {xs ys : List Observation} {f g : Grants}


open Crypto.Baseline (Authority)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.Poly1305.X86_64 (DataGrants)
open Discv5.Bucket.X86_64 (writeN_outside)

variable {base stack : Word} {part : Block} {e : Edge} {A : Authority}

def TextApart (l : LinkLayout) (base dst : Word) (n : Nat) :=
  ∀ j < (bytes l).length, ∀ k < n, base + BitVec.ofNat 64 j ≠ dst + BitVec.ofNat 64 k

theorem MoveEntry.loaded {c : CopySite} (a : MoveEntry c f s) (run : Completed s t xs)
    (code : Installed l A.executable base s) (off : TextApart l base c.dst c.bytes) :
    Installed l A.executable base t := by
  have data := (a.result run).1
  exact ⟨code.fit,fun j hj => (data.frame _ (off j hj)).trans (code.loaded j hj),code.executable⟩

def LocalRun (A : Authority) (l : LinkLayout) (part : Block) (s : Cpu) :=
  Replay A s (block l part) (parentTrace (block l part) s) (execute (block l part) s)

theorem AtSite.run (a : AtSite base stack part s) (localBlock : part.edge = none)
    (code : Installed l A.executable base s) (sep : ∀ p, A.executable p → ¬A.writable p)
    (data : DataGrants A (block l part) s) (done : (execute (block l part) s).ms = none) :
    LocalRun A l part s ∧ Installed l A.executable base (execute (block l part) s) := by
  obtain ⟨⟨events,run⟩,text⟩ := block_run part localBlock code sep a.pc data done
  rw [block_replay localBlock run] at run
  exact ⟨run,text⟩

def Push (A : Authority) (stack : Word) :=
  ∀ k < 8, let q := stack - 8 + BitVec.ofNat 64 k
    canonical q = true ∧ A.writable q

structure CallRun (A : Authority) (l : LinkLayout) (base : Word) (e : Edge) (s : Cpu) : Prop where
  fetch : Fetched A.executable s (branch l e)
  live : s.ms = none
  push : Push A s.regs.rsp
  stepCall : step (branch l e) s = enter l e base s

theorem AtSite.call (a : AtSite base stack (.call e) s) (code : Installed l A.executable base s)
    (sep : ∀ p, A.executable p → ¬A.writable p) (push : Push A stack)
    (hit : canonical (target l base e) = true) :
    CallRun A l base e s ∧ Installed l A.executable base (execute (block l (.call e)) s) := by
  obtain ⟨fetch,call⟩ := call_run (A := A) e code a.live a.pc hit
  have write : Push A s.regs.rsp := a.top.symm ▸ push
  refine ⟨⟨fetch,a.live,write,call⟩,code.fit,?_,code.executable⟩
  intro j hj
  unfold execute
  change (step (branch l e) s).mem.read _ = _
  rw [call]
  refine Eq.trans (writeN_outside s.mem (s.regs.rsp-8) (base + BitVec.ofNat 64 j)
    (base + BitVec.ofNat 64 (site e+5)) 8 ?_) (code.loaded j hj)
  intro k hk overlap
  exact sep _ (code.executable j hj).2 (overlap.symm ▸ (write k hk).2)

end Discv5.OnDatagram.X86_64
