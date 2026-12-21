import ImportedProofs.Secp256k1Sign.InitSeedSiteARM64
import ImportedProofs.Secp256k1Sign.InitSeedAfterARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (Same)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.Reseed.ARM64

set_option maxRecDepth 35000
set_option maxHeartbeats 2600000

variable {s t : State} {f : Frame} {l : LinkLayout} {c : Config} {d e : Fn} {b : Config}

theorem SeedSite.args (h : SeedSite f s c d) :
    let a := (invoke l f .reseed s)
    a.readReg64 .x0 = f.stage ∧ a.readReg64 .x1 = f.config + 40 := by
  exact ⟨h.dst,h.src⟩

theorem SeedSite.together (h : SeedSite f s c d) (k : SeedSite f t b e) :
    PublicEntry (invoke l f .reseed s) (invoke l f .reseed t) := by
  obtain ⟨dst,src⟩ := h.args (l := l)
  obtain ⟨dst',src'⟩ := k.args (l := l)
  exact ⟨dst.trans dst'.symm,src.trans src'.symm,
    h.sitePC.stack.trans k.sitePC.stack.symm,
    (h.sitePC.link (l := l)).trans (k.sitePC.link (l := l)).symm⟩

theorem SeedSite.payload (h : SeedSite f s c d) :
    SeedInput (invoke l f .reseed s).mem (keyAddress (invoke l f .reseed s)) ((invoke l f .reseed s).readReg64 .x1) c := by
  obtain ⟨dst,src⟩ := h.args (l := l)
  rw [keyAddress,dst,src]
  exact h.input

theorem SeedSite.stable {base target branch tr}
    (h : SeedSite f s c d) (space : Space f)
    (r : Reseeding.Return base target branch (invoke l f .reseed s) t c tr) :
    Stable s.mem t.mem f.stage 112 32 := by
  intro i hi away
  let q := f.stage + BitVec.ofNat 64 i
  have keyOff : ¬(keyRegion (invoke l f .reseed s)).Contains q := by
    rw [keyRegion,keyAddress,(h.args (l := l)).1]
    exact space.away (k := 112) (size := 32) (by decide) hi away
  have stackOff : ¬(Discv5.Reseed.ARM64.stackRegion (invoke l f .reseed s)).Contains q := by
    rw [Discv5.Reseed.ARM64.stackRegion,show (invoke l f .reseed s).sp = f.sp from h.sitePC.stack]
    exact space.outside (k := 608) (size := 608) (by decide) (by decide) hi
  exact read8_of_cell _ (r.frame q stackOff keyOff)

end Discv5.Init.ARM64
