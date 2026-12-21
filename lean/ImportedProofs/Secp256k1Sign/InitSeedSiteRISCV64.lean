import ImportedProofs.Secp256k1Sign.InitHashArgsRISCV64
import ImportedProofs.Secp256k1Sign.InitInstallRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (Same)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.Hash.RISCV64

set_option maxRecDepth 38000
set_option maxHeartbeats 3100000
attribute [local irreducible] nodeId

variable {s t : CPU} {f : Frame} {l : LinkLayout} {c : Config} {d : Fn}

structure Hashed (f : Frame) (s : CPU) (c : Config) (d : Fn) : Prop where
  pos : After f .hash s
  data : Same (stateAt s.mem f.stage) (keyed c d)

theorem HashSite.hashed {layout p linked plan m v tr}
    (h : HashSite f s c d) (space : Space f) (ok : c.scalar = some d)
    (done : HashCall.Return layout p linked (invoke l f .hash s) plan m v t tr) : Hashed f t c d := by
  obtain ⟨_,len,dst,mode⟩ := h.args (l := l)
  have post := done.2.2.2.2.1
  have frame := done.2.2.2.2.2.2
  have pos := HashCall.resume h.sitePC post
  have digest := (digest_run post mode (congrArg BitVec.toNat len) ok h.buffer).2
  rw [dst] at digest
  have stable : Stable s.mem t.mem f.stage 72 32 := by
    intro i hi away
    have kept := Crypto.ARM64.Imported.read8_of_cell _ (frame _ (h.regions (l := l) space hi away))
    rw [invoke_memory] at kept
    exact kept
  exact ⟨pos,hashed_bytes h.bytes (fun _ _ => rfl) digest stable⟩

structure SeedSite (f : Frame) (s : CPU) (c : Config) (d : Fn) : Prop where
  sitePC : At f s (site .reseed)
  dst : s.reg 10 = f.stage
  src : s.reg 11 = f.config + 40
  data : Same (stateAt s.mem f.stage) (limitFields (keyed c d) c)
  input : SeedInput s.mem (f.stage + 112) (f.config + 40) c

theorem Hashed.install (h : Hashed f s c d)
    (input : LimitInput s.mem f.config f.stage c) :
    SeedSite f (runOps s (limitOps (cap4 c) (cap6 c))) c d := by
  obtain ⟨pos,dst,src,_,data,bytes⟩ := At.reseed_call h.pos input h.data
  exact ⟨pos,dst,src,data,bytes⟩

end Discv5.Init.RISCV64
