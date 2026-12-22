import ImportedProofs.Secp256k1Sign.InitSecretX86_64
import ImportedProofs.Secp256k1Sign.InitExpandAfterX86_64
import ImportedProofs.Secp256k1Sign.InitSpace

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (Same)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Crypto.Secp256k1.Decompress.X86_64 (stackBuffer)

set_option maxRecDepth 38000
set_option maxHeartbeats 2800000

variable {s t : Cpu} {f : Frame} {l : LinkLayout} {c : Config} {d e : Fn} {b : Config}

abbrev Space (f : Frame) := Workspace f.sp 64 928

theorem Space.stage (space : Space f) : OffLink f f.stage 2096 := space.off_link (by decide)

theorem ExpandSite.key (h : ExpandSite f s c d) (space : Space f) :
    Encoded (byteView (invoke l f .decompress s).mem) ((invoke l f .decompress s).regs.get .rdi) d := by
  rw [show (invoke l f .decompress s).regs.get .rdi = f.stage + 32 from h.src]
  apply h.encoded.keep
  intro i hi
  rw [show (32 : Address) = BitVec.ofNat 64 32 from rfl,← read_offset,← read_offset]
  exact h.sitePC.push_keeps (l := l) space.stage _ (by omega)

theorem ExpandSite.together (h : ExpandSite f s c d) (k : ExpandSite f t b e) :
    Expand.Together (invoke l f .decompress s) (invoke l f .decompress t) := by
  exact ⟨rfl,congrArg (· - 8#64) (h.sitePC.stack.trans k.sitePC.stack.symm),h.src.trans k.src.symm,
    h.dst.trans k.dst.symm,
    (pushed l .decompress f s).trans (pushed l .decompress f t).symm⟩

structure HashSite (f : Frame) (s : Cpu) (c : Config) (d : Fn) : Prop where
  sitePC : At f s (site .hash)
  src : s.regs.get .rdi = f.sp
  len : s.regs.get .rsi = 64
  dst : s.regs.get .rdx = f.stage + 72
  mode : s.regs.get .rcx = 1
  input : Expanded (byteView s.mem) (f.sp) d
  bytes : Same (stateAt (byteView s.mem) f.stage) (keys c d)

theorem ExpandSite.regions (h : ExpandSite f s c d) (space : Space f) {i : Nat} (hi : i < 2096) :
    let a := f.stage + BitVec.ofNat 64 i
    ¬ (stackBuffer (invoke l f .decompress s)).Contains a ∧ ¬ (Crypto.Secp256k1.Decompress.X86_64.outputBuffer (invoke l f .decompress s)).Contains a := by
  constructor
  · unfold stackBuffer
    have sp : (invoke l f .decompress s).regs.get .rsp = f.sp - 8#64 :=
      congrArg (· - 8#64) h.sitePC.stack
    rw [sp,Crypto.HMACSHA256.stackRegion,BitVec.sub_sub]
    exact space.outside (k := 696) (size := 688) (by decide) (by decide) hi
  · unfold Crypto.Secp256k1.Decompress.X86_64.outputBuffer
    rw [show (invoke l f .decompress s).regs.get .rsi = f.sp from h.dst]
    have off := space.below (k := 0) (size := 64) (by decide) hi
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at off
    exact off

theorem ExpandSite.expanded {p tr} (h : ExpandSite f s c d) (space : Space f)
    (r : Expand.Return (invoke l f .decompress s) t d p tr) :
    HashSite f (execute hashArgs t) c d := by
  obtain ⟨pos,input⟩ := r.resume h.sitePC h.dst
  obtain ⟨sitePC,mem,src,len,dst,mode⟩ := At.hash_call pos
  refine ⟨sitePC,src,len,dst,mode,?_,?_⟩
  · rw [mem]
    exact input
  · rw [mem]
    have post := r.post
    intro i hi
    obtain ⟨st,away⟩ := h.regions (l := l) space hi
    have preserved := post.frame (f.stage + BitVec.ofNat 64 i) st away
    simp only [Crypto.X86_64.byteView_read] at preserved
    apply Eq.trans _ ((h.sitePC.push_keeps (l := l) space.stage i hi).trans (h.bytes i hi))
    exact preserved

end Discv5.Init.X86_64
