import ImportedProofs.Secp256k1Sign.InitHashArgsX86_64
import ImportedProofs.Secp256k1Sign.InitInstallX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (Same)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.Hash.X86_64

set_option maxRecDepth 38000
set_option maxHeartbeats 3100000
attribute [local irreducible] nodeId

variable {s t : Cpu} {f : Frame} {l : LinkLayout} {c : Config} {d : Fn}

structure Hashed (f : Frame) (s : Cpu) (c : Config) (d : Fn) : Prop where
  pos : After f .hash s
  data : Same (stateAt (byteView s.mem) f.stage) (keyed c d)

theorem HashSite.hashed {base sha keccak sw kw auth tr}
    (h : HashSite f s c d) (space : Space f) (ok : c.scalar = some d)
    (entry : Discv5.Hash.X86_64.Entry base sha keccak sw kw (invoke l f .hash s) 64 auth)
    (done : HashCall.Return base sha keccak sw kw (invoke l f .hash s) t tr) : Hashed f t c d := by
  obtain ⟨_,len,dst,mode⟩ := h.args (l := l)
  have frame := (_root_.X86_64.discv5_hash.equal.memorySafety _ _ _ _ _ _ _ _ _ _ entry done.1).1
  have pos := done.resume h.sitePC entry
  have digest := (digest_run entry done.1 mode ok h.buffer).2
  rw [dst] at digest
  have stable : Stable (byteView s.mem) (byteView t.mem) f.stage 72 32 := by
    intro i hi away
    obtain ⟨st,out⟩ := h.regions (l := l) space hi away
    change (byteView t.mem).read8 _ = (byteView s.mem).read8 _
    rw [Crypto.X86_64.byteView_read,Crypto.X86_64.byteView_read]
    exact (frame _ st out).trans (h.sitePC.push_keeps (l := l) space.stage i hi)
  exact ⟨pos,hashed_bytes h.bytes (fun _ _ => rfl) digest stable⟩

structure SeedSite (f : Frame) (s : Cpu) (c : Config) (d : Fn) : Prop where
  sitePC : At f s (site .reseed)
  dst : s.regs.get .rdi = f.stage
  src : s.regs.get .rsi = f.config + 40
  data : Same (stateAt (byteView s.mem) f.stage) (limitFields (keyed c d) c)
  input : SeedInput (byteView s.mem) (f.stage + 112) (f.config + 40) c

theorem Hashed.install (h : Hashed f s c d)
    (input : LimitInput (byteView s.mem) f.config f.stage c) :
    SeedSite f (execute limits s) c d := by
  obtain ⟨pos,dst,src,_,data,bytes⟩ := At.reseed_call h.pos input h.data
  exact ⟨pos,dst,src,data,bytes⟩

end Discv5.Init.X86_64
