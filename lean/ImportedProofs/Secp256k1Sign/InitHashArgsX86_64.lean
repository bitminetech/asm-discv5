import ImportedProofs.Secp256k1Sign.InitHashSiteX86_64
import ImportedProofs.Secp256k1Sign.InitHashPairX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (Same)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.Hash.X86_64

set_option maxRecDepth 35000
set_option maxHeartbeats 2800000

variable {s t : Cpu} {f : Frame} {l : LinkLayout} {c : Config} {d e : Fn} {b : Config}

theorem HashSite.args (h : HashSite f s c d) :
    let a := (invoke l f .hash s)
    a.regs.get .rdi = f.sp ∧
    a.regs.get .rsi = 64 ∧
    a.regs.get .rdx = f.stage + 72 ∧
    a.regs.get .rcx = 1 := by
  exact ⟨h.src,h.len,h.dst,h.mode⟩

theorem HashSite.together (h : HashSite f s c d) (k : HashSite f t b e) :
    Discv5.Hash.X86_64.SamePublic (invoke l f .hash s) (invoke l f .hash t) := by
  exact ⟨h.src.trans k.src.symm,h.dst.trans k.dst.symm,
    congrArg (· - 8#64) (h.sitePC.stack.trans k.sitePC.stack.symm),
    (pushed l .hash f s).trans (pushed l .hash f t).symm,h.mode.trans k.mode.symm⟩

theorem HashSite.buffer (h : HashSite f s c d) :
    Expanded (byteView (invoke l f .hash s).mem) ((invoke l f .hash s).regs.get .rdi) d := by
  rw [(h.args (l := l)).1]
  have off : OffLink f f.sp 64 := by
    intro i hi
    have b : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
    bv_omega
  apply h.input.keep
  intro i hi
  rw [Crypto.X86_64.byteView_read,Crypto.X86_64.byteView_read]
  exact h.sitePC.push_keeps (l := l) off i hi

theorem HashSite.regions (h : HashSite f s c d) (space : Space f)
    {i : Nat} (hi : i < 2096) (off : i < 72 ∨ 72 + 32 ≤ i) :
    let a := f.stage + BitVec.ofNat 64 i
    ¬ (writableStack (invoke l f .hash s)).Contains a ∧
    ¬ (digestOutput (invoke l f .hash s)).Contains a := by
  have out := space.away (k := 72) (size := 32) (by decide) hi off
  have dst := (h.args (l := l)).2.2.1
  constructor
  · have sp : (invoke l f .hash s).regs.get .rsp = f.sp - 8#64 :=
      congrArg (· - 8#64) h.sitePC.stack
    rw [writableStack,sp,BitVec.sub_sub]
    exact space.outside (k := 912) (size := 904) (by decide) (by decide) hi
  · rw [digestOutput,dst]
    exact out

end Discv5.Init.X86_64
