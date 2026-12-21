import ImportedProofs.Secp256k1Sign.InitPublishPairX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 35000
set_option maxHeartbeats 2200000

variable {s t : Cpu} {f : Frame} {l : LinkLayout} {c : Config}

structure Staging (f : Frame) (s : Cpu) : Prop where
  sitePC : At f s (site .stage)
  dst : s.regs.get .rdi = f.stage
  len : s.regs.get .rsi = 2096

theorem first (s : Cpu) (live : s.ms = none) (df : s.flags.df = false) :
    Staging (frame s) (execute prepare s) := by
  obtain ⟨h,dst,len⟩ := opening_at s live df
  exact ⟨h,dst,len⟩

theorem Staging.pair {g j} (h : Staging f s) (k : Staging f t)
    (left : Zero.X86_64.Entry g (invoke l f .stage s))
    (right : Zero.X86_64.Entry j (invoke l f .stage t)) :
    ∃ u v tr, Zeroed 2096 (invoke l f .stage s) u tr ∧
      Zeroed 2096 (invoke l f .stage t) v tr := by
  apply zero_pair left right (h.sitePC.public_zero k.sitePC (h.dst.trans k.dst.symm)
    (h.len.trans k.len.symm))
  · exact congrArg BitVec.toNat h.len
  · exact congrArg BitVec.toNat k.len

structure KeySite (f : Frame) (s : Cpu) : Prop where
  sitePC : At f s (site .publicKey)
  src : s.regs.get .rdi = f.config
  dst : s.regs.get .rsi = f.stage + 32
  zero : ∀ i < 2096, stateAt (byteView s.mem) f.stage i = 0

theorem Staging.cleared {g tr} (h : Staging f s)
    (entry : Zero.X86_64.Entry g (invoke l f .stage s))
    (done : Zeroed 2096 (invoke l f .stage s) t tr) :
    KeySite f (execute keyArgs t) := by
  have pos := done.after h.sitePC entry
  obtain ⟨here,mem,src,dst⟩ := At.key_call pos
  refine ⟨here,src,dst,?_⟩
  rw [mem]
  have clear := done.2.2
  change Cleared 2096 id (invoke l f .stage s).mem.read t.mem.read (s.regs.get .rdi) at clear
  rw [h.dst] at clear
  exact clear.zero

private theorem key_bytes {m n : Mem} {p : Address}
    (data : Slice (byteView m) p 152 c.byte)
    (kept : ∀ i < 32, RecordBuild.Change.window n.read p i = RecordBuild.Change.window m.read p i) :
    octets (byteView n) p 32 = c.key.toList := by
  apply Slice.octets
  intro i hi
  exact (kept i hi).trans (data.config_key i hi)

theorem KeySite.bytes (h : KeySite f s) (data : Slice (byteView s.mem) f.config 152 c.byte)
    (off : OffLink f f.config 32) :
    octets (byteView (invoke l f .publicKey s).mem) ((invoke l f .publicKey s).regs.get .rdi) 32 = c.key.toList := by
  change octets (byteView (invoke l f .publicKey s).mem) (s.regs.get .rdi) 32 = _
  rw [h.src]
  exact key_bytes data (h.sitePC.push_keeps (l := l) off)

theorem KeySite.together (h : KeySite f s) (k : KeySite f t) :
    Discv5.Imported.Secp256k1PublicKey.X86_64.PublicEntry (invoke l f .publicKey s) (invoke l f .publicKey t) := by
  exact ⟨rfl,congrArg (· - 8#64) (h.sitePC.stack.trans k.sitePC.stack.symm),
    h.src.trans k.src.symm,h.dst.trans k.dst.symm,
    (pushed l .publicKey f s).trans (pushed l .publicKey f t).symm⟩

end Discv5.Init.X86_64
