import ImportedProofs.Secp256k1Sign.InitKeyFrameARM64
import ImportedProofs.Secp256k1Sign.InitPrivate

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (Same window)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 35000
set_option maxHeartbeats 2800000

variable {s t : State} {f : Frame} {l : LinkLayout} {c : Config} {d e : Fn}

theorem SecretSite.pair (h : SecretSite f s d) (k : SecretSite f t e)
    (left : Copy.ARM64.Entry (invoke l f .secret s))
    (right : Copy.ARM64.Entry (invoke l f .secret t)) :
    ∃ u v tr, Copied 32 (invoke l f .secret s) u tr ∧
      Copied 32 (invoke l f .secret t) v tr := by
  apply copy_pair left right (h.sitePC.public_copy k.sitePC (h.dst.trans k.dst.symm)
    (h.src.trans k.src.symm) (h.len.trans k.len.symm))
  · exact congrArg BitVec.toNat h.len
  · exact congrArg BitVec.toNat k.len

structure ExpandSite (f : Frame) (s : State) (c : Config) (d : Fn) : Prop where
  sitePC : At f s (site .decompress)
  src : s.readReg64 .x0 = f.stage + 32
  dst : s.readReg64 .x1 = f.sp
  encoded : Encoded s.mem (f.stage + 32) d
  bytes : Same (stateAt s.mem f.stage) (keys c d)

theorem SecretSite.copy {tr} (h : SecretSite f s d)
    (conf : Slice s.mem f.config 152 c.byte)
    (entry : Copy.ARM64.Entry (invoke l f .secret s))
    (done : Copied 32 (invoke l f .secret s) t tr) :
    ExpandSite f (runDecoded decompressArgs t) c d := by
  obtain ⟨pos,last⟩ := done.after h.sitePC entry
  rw [h.dst,h.len] at last
  obtain ⟨call,mem,src,dst⟩ := At.decompress_call pos last
  have moved := done.2.2
  change Transfer 32 id (invoke l f .secret s).mem.read8 t.mem.read8 (s.readReg64 .x0) (s.readReg64 .x1) at moved
  rw [h.dst,h.src] at moved
  obtain ⟨data,enc⟩ := moved.pack (n := t.mem) h.encoded h.blank conf
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (separate_key _)
  refine ⟨call,src,dst,?_,?_⟩
  · rw [mem]; exact enc
  · rw [mem]; exact data

end Discv5.Init.ARM64
