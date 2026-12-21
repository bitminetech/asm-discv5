import ImportedProofs.Secp256k1Sign.InitForkARM64
import ImportedProofs.Secp256k1Sign.InitSitesARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (Same StateBytes window)

set_option maxRecDepth 30000
set_option maxHeartbeats 2400000
attribute [local irreducible] reference

variable {f : Frame} {s t : State} {c : Config} {before : StateBytes}

def Untouched (f : Frame) (s : State) (before : StateBytes) :=
  ∀ i < stateSize, window s.mem.read8 f.output i = before i

structure Settled (f : Frame) (t : State) (c : Config) (before : StateBytes) (rc : Address) : Prop where
  ready : Closing f t rc
  effect : Effect c rc before (window t.mem.read8 f.output)

theorem rejected (h : After f .publicKey s) (result : KeyCall.Outcome c f s)
    (bad : c.scalar = none) (untouched : Untouched f s before) :
    Settled f (runDecoded keyTest s) c before 2 := by
  obtain ⟨close,mem⟩ := key_invalid h result bad
  refine ⟨close,invalid_key bad ?_⟩
  rw [mem]
  exact untouched

theorem rolled_back (h : After f .build s)
    (built : Built c (s.readReg64 .x0) (stateAt s.mem f.stage))
    (bad : s.readReg64 .x0 ≠ 0) (untouched : Untouched f s before) :
    Settled f (runDecoded status s) c before (s.readReg64 .x0) := by
  obtain ⟨mem,_,close⟩ := build_check h
  refine ⟨close bad,Effect.rollback built.status bad ?_⟩
  rw [mem]
  exact untouched

structure Committing (f : Frame) (t : State) (c : Config) : Prop where
  sitePC : At f t (site .publish)
  dst : t.readReg64 .x0 = f.output
  src : t.readReg64 .x1 = f.stage
  len : t.readReg64 .x2 = 2096
  data : Built c 0 (window t.mem.read8 f.stage)

theorem committing (h : After f .build s)
    (built : Built c (s.readReg64 .x0) (stateAt s.mem f.stage))
    (good : s.readReg64 .x0 = 0) :
    Committing f (runDecoded publishArgs (runDecoded status s)) c := by
  obtain ⟨mem,ok,_⟩ := build_check h
  obtain ⟨pos,keep,dst,src,len⟩ := (ok good).publish_call
  refine ⟨pos,dst,src,len,?_⟩
  rw [keep,mem]
  rw [good] at built
  exact built

end Discv5.Init.ARM64
