import ImportedProofs.Secp256k1Sign.InitHashArgsARM64
import ImportedProofs.Secp256k1Sign.InitInstallARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (Same)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.Hash.ARM64

set_option maxRecDepth 38000
set_option maxHeartbeats 3100000
attribute [local irreducible] nodeId

variable {s t : State} {f : Frame} {l : LinkLayout} {c : Config} {d : Fn}

structure Hashed (f : Frame) (s : State) (c : Config) (d : Fn) : Prop where
  pos : After f .hash s
  data : Same (stateAt s.mem f.stage) (keyed c d)

theorem HashSite.hashed {base copy sha keccak calls tr}
    (h : HashSite f s c d) (space : Space f) (ok : c.scalar = some d)
    (entry : Discv5.Hash.ARM64.Entry base copy sha keccak calls (invoke l f .hash s))
    (done : HashCall.Return base copy sha keccak calls (invoke l f .hash s) t tr) : Hashed f t c d := by
  obtain ⟨_,len,dst,mode⟩ := h.args (l := l)
  have frame := (_root_.ARM64.discv5_hash.equal.memorySafety _ _ _ _ _ _ _ _ entry done.1).2
  have pos := done.resume h.sitePC entry
  have digest := (digest_run entry done.1 mode (congrArg BitVec.toNat len) ok h.buffer).2
  rw [digestAddress,dst] at digest
  have stable : Stable s.mem t.mem f.stage 72 32 := by
    intro i hi away
    obtain ⟨st,out⟩ := h.regions (l := l) space hi away
    exact read8_of_cell _ (frame _ st out)
  exact ⟨pos,hashed_bytes h.bytes (fun _ _ => rfl) digest stable⟩

structure SeedSite (f : Frame) (s : State) (c : Config) (d : Fn) : Prop where
  sitePC : At f s (site .reseed)
  dst : s.readReg64 .x0 = f.stage
  src : s.readReg64 .x1 = f.config + 40
  data : Same (stateAt s.mem f.stage) (limitFields (keyed c d) c)
  input : SeedInput s.mem (f.stage + 112) (f.config + 40) c

theorem Hashed.install (h : Hashed f s c d)
    (input : LimitInput s.mem f.config f.stage c)
    (access : Access s.mem f.config f.stage) :
    SeedSite f (runDecoded limits s) c d := by
  obtain ⟨pos,dst,src,_,data,bytes⟩ := At.reseed_call h.pos input h.data access
  exact ⟨pos,dst,src,data,bytes⟩

end Discv5.Init.ARM64
