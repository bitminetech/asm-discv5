import ImportedProofs.Secp256k1Sign.InitSecretARM64
import ImportedProofs.Secp256k1Sign.InitExpandAfterARM64
import ImportedProofs.Secp256k1Sign.InitSpace

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (Same)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Crypto.Secp256k1.Decompress.ARM64 (stackBuffer)

set_option maxRecDepth 38000
set_option maxHeartbeats 2800000

variable {s t : State} {f : Frame} {l : LinkLayout} {c : Config} {d e : Fn} {b : Config}

abbrev Space (f : Frame) := Workspace f.sp 64 1312

theorem ExpandSite.key (h : ExpandSite f s c d) :
    Encoded (invoke l f .decompress s).mem ((invoke l f .decompress s).readReg64 .x0) d := by
  rw [show (invoke l f .decompress s).readReg64 .x0 = f.stage + 32 from h.src]
  exact h.encoded

theorem ExpandSite.together (h : ExpandSite f s c d) (k : ExpandSite f t b e) :
    Expand.Together (invoke l f .decompress s) (invoke l f .decompress t) := by
  exact ⟨rfl,h.sitePC.stack.trans k.sitePC.stack.symm,h.src.trans k.src.symm,
    h.dst.trans k.dst.symm,
    (h.sitePC.link (l := l)).trans (k.sitePC.link (l := l)).symm⟩

structure HashSite (f : Frame) (s : State) (c : Config) (d : Fn) : Prop where
  sitePC : At f s (site .hash)
  src : s.readReg64 .x0 = f.sp
  len : s.readReg64 .x1 = 64
  dst : s.readReg64 .x2 = f.stage + 72
  mode : s.readReg64 .x3 = 1
  input : Expanded s.mem (f.sp) d
  bytes : Same (stateAt s.mem f.stage) (keys c d)

theorem ExpandSite.regions (h : ExpandSite f s c d) (space : Space f) {i : Nat} (hi : i < 2096) :
    let a := f.stage + BitVec.ofNat 64 i
    ¬ (stackBuffer (invoke l f .decompress s)).Contains a ∧ ¬ (Crypto.Secp256k1.Decompress.ARM64.outputBuffer (invoke l f .decompress s)).Contains a := by
  constructor
  · unfold stackBuffer Crypto.HMACSHA256.stackRegion
    rw [show (invoke l f .decompress s).sp = f.sp from h.sitePC.stack]
    exact space.outside (k := 736) (size := 736) (by decide) (by decide) hi
  · unfold Crypto.Secp256k1.Decompress.ARM64.outputBuffer
    rw [show (invoke l f .decompress s).readReg64 .x1 = f.sp from h.dst]
    have off := space.below (k := 0) (size := 64) (by decide) hi
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at off
    exact off

theorem ExpandSite.expanded {p tr} (h : ExpandSite f s c d) (space : Space f)
    (r : Expand.Return (invoke l f .decompress s) t d p tr) :
    HashSite f (runDecoded hashArgs t) c d := by
  obtain ⟨pos,input⟩ := r.resume h.sitePC h.dst
  obtain ⟨sitePC,mem,src,len,dst,mode⟩ := At.hash_call pos
  refine ⟨sitePC,src,len,dst,mode,?_,?_⟩
  · rw [mem]
    exact input
  · rw [mem]
    intro i hi
    obtain ⟨st,away⟩ := h.regions (l := l) space hi
    have kept := Crypto.ARM64.Imported.read8_of_cell _ (r.post.outside _ st away)
    exact kept.trans (h.bytes i hi)

end Discv5.Init.ARM64
