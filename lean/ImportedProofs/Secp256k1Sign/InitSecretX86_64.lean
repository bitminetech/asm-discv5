import ImportedProofs.Secp256k1Sign.InitKeyFrameX86_64
import ImportedProofs.Secp256k1Sign.InitPrivate

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (Same window)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 35000
set_option maxHeartbeats 2800000

variable {s t : Cpu} {f : Frame} {l : LinkLayout} {c : Config} {d e : Fn}

theorem SecretSite.pair {g j} (h : SecretSite f s d) (k : SecretSite f t e)
    (left : Copy.X86_64.Entry g (invoke l f .secret s))
    (right : Copy.X86_64.Entry j (invoke l f .secret t)) :
    ∃ u v tr, Copied 32 (invoke l f .secret s) u tr ∧
      Copied 32 (invoke l f .secret t) v tr := by
  apply copy_pair left right (h.sitePC.public_copy k.sitePC (h.dst.trans k.dst.symm)
    (h.src.trans k.src.symm) (h.len.trans k.len.symm))
  · exact congrArg BitVec.toNat h.len
  · exact congrArg BitVec.toNat k.len

structure ExpandSite (f : Frame) (s : Cpu) (c : Config) (d : Fn) : Prop where
  sitePC : At f s (site .decompress)
  src : s.regs.get .rdi = f.stage + 32
  dst : s.regs.get .rsi = f.sp
  encoded : Encoded (byteView s.mem) (f.stage + 32) d
  bytes : Same (stateAt (byteView s.mem) f.stage) (keys c d)

theorem SecretSite.copy {g tr} (h : SecretSite f s d)
    (conf : Slice (byteView s.mem) f.config 152 c.byte)
    (cfg : OffLink f f.config 32) (off : OffLink f f.stage 2096)
    (entry : Copy.X86_64.Entry g (invoke l f .secret s))
    (done : Copied 32 (invoke l f .secret s) t tr) :
    ExpandSite f (execute decompressArgs t) c d := by
  obtain ⟨pos,last⟩ := done.after h.sitePC entry
  rw [h.dst,h.len] at last
  obtain ⟨call,mem,src,dst⟩ := At.decompress_call pos last
  have moved := done.2.2
  change Transfer 32 id (invoke l f .secret s).mem.read t.mem.read (s.regs.get .rdi) (s.regs.get .rsi) at moved
  rw [h.dst,h.src] at moved
  obtain ⟨data,enc⟩ := moved.pack (n := (byteView t.mem)) h.encoded h.blank conf
    (h.sitePC.push_keeps cfg) (h.sitePC.push_keeps off) (fun _ _ => rfl) (separate_key _)
  refine ⟨call,src,dst,?_,?_⟩
  · rw [mem]; exact enc
  · rw [mem]; exact data

end Discv5.Init.X86_64
