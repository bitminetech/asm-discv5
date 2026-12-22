import ImportedProofs.Secp256k1Sign.InitSecretRISCV64
import ImportedProofs.Secp256k1Sign.InitExpandAfterRISCV64
import ImportedProofs.Secp256k1Sign.InitSpace

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (Same)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Crypto.Secp256k1.Decompress.RISCV64 (stackBuffer outputBuffer)

set_option maxRecDepth 38000
set_option maxHeartbeats 2800000

variable {s t : CPU} {f : Frame} {l : LinkLayout} {c : Config} {d e : Fn} {b : Config}

abbrev Space (f : Frame) := Workspace f.sp 176 1392

theorem ExpandSite.key (h : ExpandSite f s c d) :
    Encoded (invoke l f .decompress s).mem ((invoke l f .decompress s).reg 10) d := by
  have arg : (invoke l f .decompress s).reg 10 = f.stage + 32 := by
    rw [← h.src]
    simp (config := {decide := true}) [invoke,entryState,CPU.put,CPU.reg]
  rw [arg]
  simp (config := {decide := true}) only [invoke,entryState,CPU.put]
  exact h.encoded

theorem ExpandSite.together (h : ExpandSite f s c d) (k : ExpandSite f t b e) :
    Expand.Together (invoke l f .decompress s) (invoke l f .decompress t) := by
  refine ⟨rfl,(h.sitePC.invoke_fixed (l := l)).stack.trans (k.sitePC.invoke_fixed (l := l)).stack.symm,
    ?_,?_,(h.sitePC.link (l := l)).trans (k.sitePC.link (l := l)).symm⟩
  all_goals simp (config := {decide := true}) [invoke,entryState,CPU.put,CPU.reg]
  · exact h.src.trans k.src.symm
  · exact h.dst.trans k.dst.symm

structure HashSite (f : Frame) (s : CPU) (c : Config) (d : Fn) : Prop where
  sitePC : At f s (site .hash)
  src : s.reg 10 = f.sp + 112
  len : s.reg 11 = 64
  dst : s.reg 12 = f.stage + 72
  mode : s.reg 13 = 1
  input : Expanded s.mem (f.sp + 112) d
  bytes : Same (stateAt s.mem f.stage) (keys c d)

theorem ExpandSite.regions (h : ExpandSite f s c d) (space : Space f) {i : Nat} (hi : i < 2096) :
    let a := f.stage + BitVec.ofNat 64 i
    ¬ (stackBuffer (invoke l f .decompress s)).Contains a ∧ ¬ (outputBuffer (invoke l f .decompress s)).Contains a := by
  constructor
  · unfold stackBuffer Crypto.HMACSHA256.stackRegion
    rw [(h.sitePC.invoke_fixed (l := l)).stack]
    exact space.outside (k := 816) (size := 816) (by decide) (by decide) hi
  · unfold outputBuffer
    have dst : (invoke l f .decompress s).reg 11 = f.sp + 112 := by
      rw [← h.dst]
      simp (config := {decide := true}) [invoke,entryState,CPU.put,CPU.reg]
    rw [dst]
    exact space.below (k := 112) (size := 64) (by decide) hi

theorem ExpandSite.expanded {tr} (h : ExpandSite f s c d) (space : Space f)
    (r : Expand.Return (invoke l f .decompress s) t d tr) :
    HashSite f (evalArgs hashArgs t) c d := by
  obtain ⟨pos,input⟩ := r.toPost.resume h.sitePC h.dst
  obtain ⟨sitePC,mem,src,len,dst,mode⟩ := At.hash_call pos
  refine ⟨sitePC,src,len,dst,mode,?_,?_⟩
  · rw [mem]
    exact input
  · rw [mem]
    intro i hi
    obtain ⟨st,away⟩ := h.regions (l := l) space hi
    have kept := Crypto.ARM64.Imported.read8_of_cell _ (r.frame _ st away)
    simp (config := {decide := true}) only [invoke,entryState,CPU.put] at kept
    exact kept.trans (h.bytes i hi)

end Discv5.Init.RISCV64
