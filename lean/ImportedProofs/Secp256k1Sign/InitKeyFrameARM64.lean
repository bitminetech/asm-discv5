import ImportedProofs.Secp256k1Sign.InitFirstARM64
import ImportedProofs.Secp256k1Sign.InitKeySpace

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Crypto.Secp256k1.PublicKey.ARM64 (borrowScope)

set_option maxRecDepth 37000
set_option maxHeartbeats 2800000

variable {s t : State} {f : Frame} {l : LinkLayout} {c : Config} {d : Fn} {p : Address}

structure Keyed (f : Frame) (s : State) (c : Config) : Prop where
  pos : After f .publicKey s
  result : KeyCall.Outcome c f s
  blank : ∀ i < 2096, 65 ≤ i → stateAt s.mem f.stage i = 0

theorem KeySite.returned {tr} (h : KeySite f s)
    (low : 1312 ≤ f.sp.toNat) (high : f.sp.toNat + 64 + 2096 ≤ 2^64)
    (r : KeyCall.Return p (invoke l f .publicKey s) t c tr) : Keyed f t c := by
  obtain ⟨pos,result⟩ := r.resume h.sitePC h.dst
  refine ⟨pos,result,?_⟩
  intro i hi lo
  obtain ⟨stack,dest⟩ := key_space (delta := 64) (depth := 1312) low high lo hi
  let q := f.stage + BitVec.ofNat 64 i
  have space : ¬(borrowScope p (invoke l f .publicKey s)).exclusive q := by
    change ¬ ((Crypto.HMACSHA256.stackRegion s.sp 1312).Contains q ∨
      (⟨s.readReg64 .x1,33⟩ : Crypto.Baseline.Region).Contains q)
    rw [h.sitePC.stack,h.dst]
    exact not_or.mpr ⟨stack,dest⟩
  exact (read8_of_cell q (r.frame q space)).trans (h.zero i hi)

structure SecretSite (f : Frame) (s : State) (d : Fn) : Prop where
  sitePC : At f s (site .secret)
  dst : s.readReg64 .x0 = f.stage
  src : s.readReg64 .x1 = f.config
  len : s.readReg64 .x2 = 32
  encoded : Encoded s.mem (f.stage + 32) d
  blank : ∀ i < 2096, 65 ≤ i → stateAt s.mem f.stage i = 0

theorem Keyed.valid (h : Keyed f s c) (ok : c.scalar = some d) :
    SecretSite f (runDecoded copyArgs (runDecoded keyTest s)) d := by
  obtain ⟨pos,mem,enc⟩ := key_valid h.pos h.result ok
  obtain ⟨sitePC,keep,dst,src,len⟩ := pos.copy_call
  refine ⟨sitePC,dst,src,len,?_,?_⟩
  · rw [keep]
    exact enc
  · rw [keep,mem]
    exact h.blank

end Discv5.Init.ARM64
