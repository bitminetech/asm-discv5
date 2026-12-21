import ImportedProofs.Secp256k1Sign.InitHashSiteARM64
import ImportedProofs.Secp256k1Sign.InitHashPairARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (Same)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.Hash.ARM64

set_option maxRecDepth 35000
set_option maxHeartbeats 2800000

variable {s t : State} {f : Frame} {l : LinkLayout} {c : Config} {d e : Fn} {b : Config}

theorem HashSite.args (h : HashSite f s c d) :
    let a := (invoke l f .hash s)
    a.readReg64 .x0 = f.sp ∧
    a.readReg64 .x1 = 64 ∧
    a.readReg64 .x2 = f.stage + 72 ∧
    a.readReg64 .x3 = 1 := by
  exact ⟨h.src,h.len,h.dst,h.mode⟩

theorem HashSite.together (h : HashSite f s c d) (k : HashSite f t b e) :
    Discv5.Hash.ARM64.PublicEq (invoke l f .hash s) (invoke l f .hash t) := by
  exact ⟨h.src.trans k.src.symm,h.len.trans k.len.symm,h.dst.trans k.dst.symm,
    h.sitePC.stack.trans k.sitePC.stack.symm,h.mode.trans k.mode.symm,
    (h.sitePC.link (l := l)).trans (k.sitePC.link (l := l)).symm⟩

theorem HashSite.buffer (h : HashSite f s c d) :
    Expanded (invoke l f .hash s).mem ((invoke l f .hash s).readReg64 .x0) d := by
  rw [(h.args (l := l)).1]
  exact h.input

theorem HashSite.regions (h : HashSite f s c d) (space : Space f)
    {i : Nat} (hi : i < 2096) (off : i < 72 ∨ 72 + 32 ≤ i) :
    let a := f.stage + BitVec.ofNat 64 i
    ¬ (stackOwned (invoke l f .hash s)).Contains a ∧
    ¬ (digestRegion (invoke l f .hash s)).Contains a := by
  have out := space.away (k := 72) (size := 32) (by decide) hi off
  have dst := (h.args (l := l)).2.2.1
  constructor
  · rw [stackOwned,show (invoke l f .hash s).sp = f.sp from h.sitePC.stack]
    exact space.outside (k := 848) (size := 848) (by decide) (by decide) hi
  · rw [digestRegion,digestAddress,dst]
    exact out

end Discv5.Init.ARM64
