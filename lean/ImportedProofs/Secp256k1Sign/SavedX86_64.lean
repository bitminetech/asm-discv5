import ImportedProofs.Secp256k1Sign.TailX86_64

namespace Discv5.IDSign.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope KeepsBorrowed Region)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority savedBase savedOffset pushedMemory)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants DataPermitted)
open Crypto.X86_64 (Environment Event savedReg byteView byteView_read)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned leave leave_effect)
open Discv5.IDVerify.X86_64 (digestSetup digest_setup_effect)
open Discv5.Hash.X86_64 (writableStack digestOutput)
open Crypto.Secp256k1.Sign.X86_64 (borrowScope privateStack)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Discv5.Imported.Secp256k1Sign.Supplier (status)
set_option maxHeartbeats 5400000
set_option maxRecDepth 30000

variable {layout : LinkLayout} {s child prior before : Cpu} {outer : BorrowScope}
    {env : Environment outer} {a b : Authority}
    {sha keccak : Val} {shaWord keccakWord : UInt32} {tick td tc te tf : Nat}
    {domain challenge ephemeral : Cpu}

variable {c : Nested false .linux (signAddress s.rip layout)} {out : Cpu}
    {next : Nat} {trace events : List Event}

structure AtCall {outer : BorrowScope} (env : Environment outer) (layout : LinkLayout)
    (s prior before : Cpu) (a b : Authority) (sha keccak : Val) (shaWord keccakWord : UInt32)
    (tf next : Nat) (trace : List Event) (c : Nested false .linux (signAddress s.rip layout)) : Prop where
  digest : TimedDigest env s.rip layout a sha keccak shaWord keccakWord tf next before prior trace
  issue : LinkedSchedule (family s.rip layout) a env next prior (issueTrace layout prior) c.cpu
  kept : KeepsBorrowed outer (invoke layout prior).mem.read c.cpu.mem.read
  authority : c.authority = b
  issued : Issued layout s.rip prior (inputs s) c.cpu
  loan : Loan c outer
  site : Site layout s c.cpu

structure TailLoader (outer : BorrowScope) (layout : LinkLayout) (s : Cpu) (a : Authority) : Prop where
  saved : ∀ i < 56, let p := savedBase s + BitVec.ofNat 64 i
    outer.protected p ∧ ¬ (output s).Contains p
  slots : ∀ j, j + 8 ≤ 56 → DataPermitted a ⟨false,savedBase s + BitVec.ofNat 64 j,8⟩
  target : canonical (returnPC s) = true
  apart : ∀ i < Crypto.Keccak256.byteLength (chunks layout),
    let p := s.rip + BitVec.ofNat 64 i
    ¬(stack s).Contains p ∧ ¬(output s).Contains p

namespace Prefix

variable (h : Prefix env layout a sha keccak shaWord keccakWord tick td tc te tf
    s domain challenge ephemeral before prior)
include h

theorem enter (loader : SignLoader outer layout s a b) :
    ∃ next trace c, AtCall env layout s prior before a b sha keccak shaWord keccakWord tf next trace c := by
  obtain ⟨n,tr,c,time,issue,agree,auth,issued,loan⟩ := h.launch loader
  obtain ⟨_,sp,key,dst⟩ := h.ready loader.entry loader.held
  have pos : Issued layout s.rip prior (inputs s) c.cpu := issued
  exact ⟨n,tr,c,time,issue,agree,auth,pos,loan,pos.site loader.entry sp key dst⟩

variable (call : AtCall env layout s prior before a b sha keccak shaWord keccakWord tf next trace c)
include call

theorem issue_read (loader : SignLoader outer layout s a b) (p : Val) (seen : outer.protected p)
    (apart : ∀ j < 8, p ≠ s.regs.get .rsp - 248#64 - 8#64 + BitVec.ofNat 64 j) :
    c.cpu.mem.read p = prior.mem.read p := by
  rw [call.kept p seen,(dispatch layout s.rip prior h.hash.pc h.hash.live loader.target).memory,
    (h.ready loader.entry loader.held).2.1,Mem.writeSize,Discv5.Bucket.X86_64.writeN_outside]
  exact apart

theorem saved (loader : SignLoader outer layout s a b) (tail : TailLoader outer layout s a) :
    ∀ i < 56, c.cpu.mem.read (savedBase s + BitVec.ofNat 64 i) =
      (pushedMemory s 6).read (savedBase s + BitVec.ofNat 64 i) := by
  intro i hi
  let p := savedBase s + BitVec.ofNat 64 i
  have visible : outer.protected p := (tail.saved i hi).1
  have link : ∀ j < 8, p ≠ s.regs.get .rsp - 248#64 - 8#64 + BitVec.ofNat 64 j := by
    intro j hj;unfold p savedBase;bv_omega
  have payload : ∀ j < 155, p ≠ s.regs.get .rsp - 248#64 + BitVec.ofNat 64 j := by
    intro j hj;unfold p savedBase;bv_omega
  obtain ⟨_,_,_,_,_,_,_,_,_,stack,_,_⟩ := h.copies.arguments h.live
  have prep := digest_setup_effect before h.fourth.result.live
  have sp := (prep.retained .rsp (by decide) (by decide) (by decide) (by decide)).trans stack
  have frames := copy_window_frames h.live h.first h.second h.third h.fourth
  have old := (frames.retained p visible payload link).2.2.2
  rw [(entry_effect s h.live).memory] at old
  apply (h.issue_read call loader p visible link).trans
  apply (h.hash.frame p visible ?_ ?_).trans
  · change ((execute digestSetup before).mem.writeSize .q _ _).read p = _
    rw [prep.memory,sp,Mem.writeSize,Discv5.Bucket.X86_64.writeN_outside]
    · exact old
    · exact link
  · have low := loader.entry.stackSize
    simp only [writableStack,h.digest_call.stack,Region.Contains,p,savedBase]
    bv_omega
  · have low := loader.entry.stackSize
    simp only [digestOutput,h.digest_call.output,Region.Contains,p,savedBase]
    bv_omega

end Prefix
end Discv5.IDSign.X86_64
