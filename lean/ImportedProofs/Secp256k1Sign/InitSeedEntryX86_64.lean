import ImportedProofs.Secp256k1Sign.InitHashEntryX86_64

namespace Discv5.Reseed.X86_64
open X86 Crypto.X86_64 Crypto.Baseline
open X86 Crypto.X86_64 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

structure InitEntry (base destination : Val) (branch : UInt32) (s : Cpu) (authority : Authority) : Prop where
  linked : CallRelocation base destination branch
  wrapperLoaded : WrapperLoaded base branch s.mem
  childLoaded : Crypto.X86_64.ImageLoaded destination s.mem
  originalReturnValid : (originalReturn s).Valid
  keyValid : (keyRegion s).Valid
  entropyValid : (entropyRegion s).Valid
  imageValid : (imageRegion destination).Valid
  wrapperValid : (wrapperRegion base).Valid
  stackWrapper : (privateStack s).Disjoint (wrapperRegion base)
  stackChild : (privateStack s).Disjoint (imageRegion destination)
  stackKey : (privateStack s).Disjoint (keyRegion s)
  stackEntropy : (privateStack s).Disjoint (entropyRegion s)
  keyWrapper : (keyRegion s).Disjoint (wrapperRegion base)
  keyChild : (keyRegion s).Disjoint (imageRegion destination)
  keyReturn : (keyRegion s).Disjoint (originalReturn s)
  canonical : ∀ p, (scope base destination s).protected p → X86.canonical p = true
  returnCanonical : X86.canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  readable : ∀ p, (scope base destination s).protected p → authority.readable p
  writable : ∀ p, (scope base destination s).exclusive p → authority.writable p
  executable : ∀ p, (wrapperRegion base).Contains p ∨ (imageRegion destination).Contains p →
    authority.executable p

end Discv5.Reseed.X86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Baseline (Address)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.Reseed.X86_64

set_option maxRecDepth 40000
set_option maxHeartbeats 2900000

variable {s : Cpu} {f : Frame} {l : LinkLayout} {c : Config} {d : Fn}

theorem SeedSite.loan {target branchWord auth} (h : SeedSite f s c d)
    (space : Space f) (aligned : (f.sp - 8#64).toNat % 16 = 8)
    (a : InitEntry (f.target l .reseed) target branchWord (invoke l f .reseed s) auth) :
    Entry (f.target l .reseed) target branchWord (invoke l f .reseed s) auth := by
  have stack : (invoke l f .reseed s).regs.get .rsp = f.sp - 8#64 := congrArg (· - 8#64) h.sitePC.stack
  have low : 928 ≤ f.sp.toNat := space.low
  refine {a with
    pc := rfl
    live := h.sitePC.live
    stackAligned := by rw [stack];exact aligned
    stackBelow := ?_}
  rw [stack,BitVec.toNat_sub_of_le]
  · change 664 ≤ f.sp.toNat - 8
    omega
  · rw [BitVec.le_def]
    exact Nat.le_trans (by decide : (8#64).toNat ≤ 928) low

end Discv5.Init.X86_64
