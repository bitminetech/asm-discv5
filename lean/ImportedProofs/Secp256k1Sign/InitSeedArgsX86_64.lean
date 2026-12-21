import ImportedProofs.Secp256k1Sign.InitSeedSiteX86_64
import ImportedProofs.Secp256k1Sign.InitSeedAfterX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (Same)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.Reseed.X86_64

set_option maxRecDepth 35000
set_option maxHeartbeats 2600000

variable {s t : Cpu} {f : Frame} {l : LinkLayout} {c : Config} {d e : Fn} {b : Config}

theorem SeedSite.args (h : SeedSite f s c d) :
    let a := (invoke l f .reseed s)
    a.regs.get .rdi = f.stage ∧ a.regs.get .rsi = f.config + 40 := by
  exact ⟨h.dst,h.src⟩

theorem SeedSite.together (h : SeedSite f s c d) (k : SeedSite f t b e) :
    PublicInputs (invoke l f .reseed s) (invoke l f .reseed t) := by
  obtain ⟨dst,src⟩ := h.args (l := l)
  obtain ⟨dst',src'⟩ := k.args (l := l)
  exact ⟨dst.trans dst'.symm,src.trans src'.symm,
    congrArg (· - 8#64) (h.sitePC.stack.trans k.sitePC.stack.symm),
    (pushed l .reseed f s).trans (pushed l .reseed f t).symm⟩

theorem SeedSite.payload (h : SeedSite f s c d) (space : Space f)
    (config : OffLink f f.config 152) :
    SeedInput (byteView (invoke l f .reseed s).mem) (stateKey (invoke l f .reseed s)) ((invoke l f .reseed s).regs.get .rsi) c := by
  obtain ⟨dst,src⟩ := h.args (l := l)
  rw [stateKey,dst,src]
  constructor
  · intro i hi
    refine Eq.trans ?_ (h.input.key i hi)
    rw [Crypto.X86_64.byteView_read,Crypto.X86_64.byteView_read]
    have kept := h.sitePC.push_keeps (l := l) space.stage (112 + i) (by omega)
    simp only [RecordBuild.Change.window,BitVec.ofNat_add,← BitVec.add_assoc] at kept
    exact kept
  · intro i hi
    refine Eq.trans ?_ (h.input.entropy i hi)
    rw [Crypto.X86_64.byteView_read,Crypto.X86_64.byteView_read]
    have kept := h.sitePC.push_keeps (l := l) config (40 + i) (by omega)
    simp only [RecordBuild.Change.window,BitVec.ofNat_add,← BitVec.add_assoc] at kept
    exact kept

theorem SeedSite.stable {base target branch auth tr}
    (h : SeedSite f s c d) (space : Space f)
    (r : Reseeding.Return base target branch (invoke l f .reseed s) t auth c tr) :
    Stable (byteView s.mem) (byteView t.mem) f.stage 112 32 := by
  intro i hi away
  let q := f.stage + BitVec.ofNat 64 i
  have keyOff : ¬(keyRegion (invoke l f .reseed s)).Contains q := by
    rw [keyRegion,stateKey,(h.args (l := l)).1]
    exact space.away (k := 112) (size := 32) (by decide) hi away
  have stackOff : ¬(privateStack (invoke l f .reseed s)).Contains q := by
    have sp : (invoke l f .reseed s).regs.get .rsp = f.sp - 8#64 :=
      congrArg (· - 8#64) h.sitePC.stack
    rw [privateStack,sp,BitVec.sub_sub]
    exact space.outside (k := 672) (size := 664) (by decide) (by decide) hi
  change (byteView t.mem).read8 q = (byteView s.mem).read8 q
  rw [Crypto.X86_64.byteView_read,Crypto.X86_64.byteView_read]
  exact (r.result.result.frame q keyOff stackOff).trans
    (h.sitePC.push_keeps (l := l) space.stage i hi)

end Discv5.Init.X86_64
