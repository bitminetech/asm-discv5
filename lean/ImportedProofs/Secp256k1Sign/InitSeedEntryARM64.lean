import ImportedProofs.Secp256k1Sign.InitHashEntryARM64

namespace Discv5.Reseed.ARM64
open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Discv5.ARM64.SHA256 (modelAuthority)

structure InitEntry (base target : Word) (branch : BitVec 32) (s : State) : Prop where
  stateValid : (stateRegion s).Valid
  entropyValid : (entropyRegion s).Valid
  ownCodeValid : (reseedImage base).Valid
  childCodeValid : (callerImage target).Valid
  stateEntropy : (stateRegion s).Disjoint (entropyRegion s)
  stackState : (stackRegion s).Disjoint (stateRegion s)
  stackEntropy : (stackRegion s).Disjoint (entropyRegion s)
  stackCode : (stackRegion s).Disjoint (reseedImage base)
  stackChild : (stackRegion s).Disjoint (callerImage target)
  stateCode : (stateRegion s).Disjoint (reseedImage base)
  stateChild : (stateRegion s).Disjoint (callerImage target)
  codeChild : (reseedImage base).Disjoint (callerImage target)
  keyRead : ∀ addr, (keyRegion s).Contains addr → s.mem.canRead addr 1 = true
  keyWrite : ∀ addr, (keyRegion s).Contains addr → s.mem.canWrite addr 1 = true
  entropyRead : ∀ addr, (entropyRegion s).Contains addr → s.mem.canRead addr 1 = true
  stackRead : ∀ addr, (stackRegion s).Contains addr → s.mem.canRead addr 1 = true
  stackWrite : ∀ addr, (stackRegion s).Contains addr → s.mem.canWrite addr 1 = true
  code : (wrapper base branch).CodeLoaded s.mem
  child : (program target).CodeLoaded s.mem
  relocated : CallRelocation base target branch

end Discv5.Reseed.ARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.Reseed.ARM64

set_option maxRecDepth 40000
set_option maxHeartbeats 2900000

variable {s : State} {f : Frame} {l : LinkLayout} {c : Config} {d : Fn}

theorem SeedSite.loan {target branchWord} (h : SeedSite f s c d)
    (space : Space f) (aligned : f.sp.toNat % 16 = 0)
    (a : InitEntry (f.target l .reseed) target branchWord (invoke l f .reseed s)) :
    Entry (f.target l .reseed) target branchWord (invoke l f .reseed s) := by
  have stack : (invoke l f .reseed s).sp = f.sp := h.sitePC.stack
  have state : f.stage.toNat % 8 = 0 := by
    rw [Frame.stage,BitVec.toNat_add,show (64 : Address).toNat = 64 from rfl]
    omega
  refine {a with
    pc := rfl
    running := h.sitePC.live
    spAligned := by rw [stack];exact aligned
    stackReserve := by rw [stack];exact Nat.le_trans (by decide : 608 ≤ 1312) space.low
    stateAligned := by rw [(h.args (l := l)).1];exact state}

end Discv5.Init.ARM64
