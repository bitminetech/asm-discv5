import ImportedProofs.Secp256k1Sign.InitHashSiteRISCV64
import ImportedProofs.Secp256k1Sign.InitHashPairRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (Same)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.Hash.RISCV64

set_option maxRecDepth 35000
set_option maxHeartbeats 2800000

variable {s t : CPU} {f : Frame} {l : LinkLayout} {c : Config} {d e : Fn} {b : Config}

theorem HashSite.args (h : HashSite f s c d) :
    let a := (invoke l f .hash s)
    a.reg 10 = f.sp + 112 ∧
    a.reg 11 = 64 ∧
    a.reg 12 = f.stage + 72 ∧
    a.reg 13 = 1 := by
  simp (config := {decide := true}) [invoke,entryState,CPU.put,CPU.reg]
  exact ⟨h.src,h.len,h.dst,h.mode⟩

theorem HashSite.together (h : HashSite f s c d) (k : HashSite f t b e) :
    Discv5.Hash.RISCV64.SameHashPublic (invoke l f .hash s) (invoke l f .hash t) := by
  obtain ⟨src,len,dst,mode⟩ := h.args (l := l)
  obtain ⟨src',len',dst',mode'⟩ := k.args (l := l)
  exact ⟨src.trans src'.symm,len.trans len'.symm,dst.trans dst'.symm,by rw [mode,mode'],
    (h.sitePC.invoke_fixed (l := l)).stack.trans (k.sitePC.invoke_fixed (l := l)).stack.symm,
    (h.sitePC.link (l := l)).trans (k.sitePC.link (l := l)).symm⟩

theorem invoke_memory (edge : Edge) : (invoke l f edge s).mem = s.mem := by
  simp (config := {decide := true}) only [invoke,entryState,CPU.put]

theorem HashSite.buffer (h : HashSite f s c d) :
    Expanded (invoke l f .hash s).mem ((invoke l f .hash s).reg 10) d := by
  rw [(h.args (l := l)).1,invoke_memory]
  exact h.input

theorem HashSite.regions (h : HashSite f s c d) (space : Space f)
    {i : Nat} (hi : i < 2096) (off : i < 72 ∨ 72 + 32 ≤ i) :
    let a := f.stage + BitVec.ofNat 64 i
    Discv5.RecordBuild.RISCV64.outsideHash (invoke l f .hash s) a := by
  have out := space.away (k := 72) (size := 32) (by decide) hi off
  have dst := (h.args (l := l)).2.2.1
  constructor
  · have sp := (h.sitePC.invoke_fixed (l := l)).stack
    rw [Discv5.RecordBuild.RISCV64.scratch,wrapperStack,wrapperFrame,sp]
    refine not_or.mpr ⟨space.outside (k := 448) (size := 448) (by decide) (by decide) hi,?_⟩
    rw [show f.sp - 448#64 + 0xfffffffffffffe50#64 = f.sp - 880#64 by bv_omega]
    exact space.outside (k := 880) (size := 432) (by decide) (by decide) hi
  · rw [dst]
    exact out

end Discv5.Init.RISCV64
