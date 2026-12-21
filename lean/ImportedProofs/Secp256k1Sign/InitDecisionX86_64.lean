import ImportedProofs.Secp256k1Sign.InitForkX86_64
import ImportedProofs.Secp256k1Sign.InitSitesX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (Same StateBytes window)

set_option maxRecDepth 30000
set_option maxHeartbeats 2400000
attribute [local irreducible] reference

variable {f : Frame} {s t : Cpu} {c : Config} {before : StateBytes}

def Untouched (f : Frame) (s : Cpu) (before : StateBytes) :=
  ∀ i < stateSize, window s.mem.read f.output i = before i

structure Settled (f : Frame) (t : Cpu) (c : Config) (before : StateBytes) (rc : Address) : Prop where
  ready : Closing f t rc
  effect : Effect c rc before (window t.mem.read f.output)

theorem rejected (h : After f .publicKey s) (result : KeyCall.Outcome c f s)
    (bad : c.scalar = none) (untouched : Untouched f s before)
    (target : canonical (f.base + 67) = true) (leaveOk : canonical (f.base + 353) = true) :
    Settled f (execute rejection (execute keyTest s)) c before 2 := by
  obtain ⟨close,mem⟩ := key_invalid h result bad target leaveOk
  refine ⟨close,invalid_key bad ?_⟩
  rw [mem]
  exact untouched

theorem rolled_back (h : After f .build s)
    (built : Built c (s.regs.rax) (stateAt (byteView s.mem) f.stage))
    (bad : s.regs.rax ≠ 0) (untouched : Untouched f s before) (target : canonical (f.base + 353) = true) :
    Settled f (execute status s) c before (s.regs.rax) := by
  obtain ⟨mem,_,close⟩ := build_check h target
  refine ⟨close bad,Effect.rollback built.status bad ?_⟩
  rw [mem]
  exact untouched

structure Committing (f : Frame) (t : Cpu) (c : Config) : Prop where
  sitePC : At f t (site .publish)
  dst : t.regs.get .rdi = f.output
  src : t.regs.get .rsi = f.stage
  len : t.regs.get .rdx = 2096
  data : Built c 0 (window t.mem.read f.stage)

theorem committing (h : After f .build s)
    (built : Built c (s.regs.rax) (stateAt (byteView s.mem) f.stage))
    (good : s.regs.rax = 0) (target : canonical (f.base + 353) = true) :
    Committing f (execute publishArgs (execute status s)) c := by
  obtain ⟨mem,ok,_⟩ := build_check h target
  obtain ⟨pos,keep,dst,src,len⟩ := (ok good).publish_call
  refine ⟨pos,dst,src,len,?_⟩
  rw [keep,mem]
  rw [good] at built
  exact built

end Discv5.Init.X86_64
