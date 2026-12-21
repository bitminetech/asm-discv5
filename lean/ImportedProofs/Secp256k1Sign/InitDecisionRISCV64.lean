import ImportedProofs.Secp256k1Sign.InitForkRISCV64
import ImportedProofs.Secp256k1Sign.InitSitesRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (Same StateBytes window)

set_option maxRecDepth 30000
set_option maxHeartbeats 2400000
attribute [local irreducible] reference

variable {f : Frame} {s t : CPU} {c : Config} {before : StateBytes}

def Untouched (f : Frame) (s : CPU) (before : StateBytes) :=
  ∀ i < stateSize, window s.mem.read8 f.output i = before i

structure Settled (f : Frame) (t : CPU) (c : Config) (before : StateBytes) (rc : Address) : Prop where
  ready : Closing f t rc
  effect : Effect c rc before (window t.mem.read8 f.output)

theorem rejected (h : After f .publicKey s) (result : KeyCall.Outcome c f s)
    (bad : c.scalar = none) (untouched : Untouched f s before) :
    Settled f (evalArgs keyTest s) c before 2 := by
  obtain ⟨close,mem⟩ := key_invalid h result bad
  refine ⟨close,invalid_key bad ?_⟩
  rw [mem]
  exact untouched

theorem rolled_back (h : After f .build s)
    (built : Built c (s.reg 10) (stateAt s.mem f.stage))
    (bad : s.reg 10 ≠ 0) (untouched : Untouched f s before) :
    Settled f (status.step s) c before (s.reg 10) := by
  obtain ⟨mem,_,close⟩ := build_check h
  refine ⟨close bad,Effect.rollback built.status bad ?_⟩
  rw [mem]
  exact untouched

structure Committing (f : Frame) (t : CPU) (c : Config) : Prop where
  sitePC : At f t (site .publish)
  dst : t.reg 10 = f.output
  src : t.reg 11 = f.stage
  len : t.reg 12 = 2096
  data : Built c 0 (window t.mem.read8 f.stage)

theorem committing (h : After f .build s)
    (built : Built c (s.reg 10) (stateAt s.mem f.stage))
    (good : s.reg 10 = 0) :
    Committing f (evalArgs publishArgs (status.step s)) c := by
  obtain ⟨mem,ok,_⟩ := build_check h
  obtain ⟨pos,keep,dst,src,len⟩ := (ok good).publish_call
  refine ⟨pos,dst,src,len,?_⟩
  rw [keep,mem]
  rw [good] at built
  exact built

end Discv5.Init.RISCV64
