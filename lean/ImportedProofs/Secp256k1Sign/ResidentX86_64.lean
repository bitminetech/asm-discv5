import ImportedProofs.Secp256k1Sign.NestedX86_64

namespace Discv5.IDSign.X86_64
open X86
open Crypto.X86_64 (Environment byteView)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.Baseline (Region Authority BorrowScope KeepsBorrowed)
open Discv5.Hash.X86_64 (writableStack digestOutput)
open Discv5.IDVerify.X86_64 (digestSetup)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Imported.Secp256k1Sign.Supplier (AtSigner)

set_option maxHeartbeats 4000000
set_option maxRecDepth 28000

variable {layout : LinkLayout} {s child prior : Cpu} {scope : BorrowScope}
    {env : Environment scope} {a : Authority}

theorem Buffers.outside {p : Val} (h : Buffers s)
    (args : DigestCallState s.rip s child) (off : ¬(stack s).Contains p) :
    48 ≤ (p - savedBase s).toNat ∧
    (∀ j < 155, p ≠ s.regs.get .rsp - 248#64 + BitVec.ofNat 64 j) ∧
    (∀ j < 8, p ≠ s.regs.get .rsp - 248#64 - 8#64 + BitVec.ofNat 64 j) ∧
    ¬(writableStack child).Contains p ∧ ¬(digestOutput child).Contains p := by
  have low := h.stackSize
  simp only [stack,stackRegion,Region.Contains] at off
  simp only [savedBase,writableStack,digestOutput,args.stack,args.output,Region.Contains]
  refine ⟨?_,fun j hj => ?_,fun j hj => ?_,?_,?_⟩ <;> bv_omega

theorem Held.protection {base : Val} (held : Held scope s base) (h : Buffers s)
    (sp : prior.regs.get .rsp = s.regs.get .rsp - 248#64)
    (key : prior.regs.get .rbx = s.regs.get .rdi) : SignProtection scope prior := by
  have low := h.stackSize
  have spill (j : Nat) (hj : j < 8) :
      (stack s).Contains (prior.regs.get .rsp - 8#64 + BitVec.ofNat 64 j) := by
    rw [sp]
    simp only [stack,stackRegion,Region.Contains]
    bv_omega
  constructor
  · intro i hi
    rw [key]
    exact held.key _ (caller_region_contains_offset _ h.keyValid i hi)
  · intro i hi
    apply Or.inr
    apply held.privateStack
    rw [sp]
    simp only [stack,stackRegion,Region.Contains]
    bv_omega
  · exact fun j hj => .inr (held.privateStack _ (spill j hj))
  · intro i hi j hj hit
    rw [key] at hit
    exact h.keySeparate _ ⟨spill j hj,hit ▸ caller_region_contains_offset _ h.keyValid i hi⟩

structure Prefix {scope : BorrowScope} (env : Environment scope) (layout : LinkLayout)
    (a : Authority) (sha keccak : Val) (shaWord keccakWord : UInt32) (tick td tc te tf : Nat)
    (s domain challenge ephemeral before prior : Cpu) : Prop where
  live : s.ms = none
  first : CopyStage env s.rip layout a .domain tick td s domain
  second : CopyStage env s.rip layout a .challenge td tc domain challenge
  third : CopyStage env s.rip layout a .ephemeral tc te challenge ephemeral
  fourth : CopyStage env s.rip layout a .destination te tf ephemeral before
  copies : CopySequence s.rip s domain challenge ephemeral before
  hash : HashStage env s.rip layout a sha keccak shaWord keccakWord tf s before prior

namespace Prefix
variable {sha keccak shaWord keccakWord tick td tc te tf domain challenge ephemeral before}
  (h : Prefix env layout a sha keccak shaWord keccakWord tick td tc te tf s domain challenge ephemeral before prior)
include h

theorem digest_call :
    DigestCallState s.rip s (Edge.digest.enter layout s.rip (execute digestSetup before)) :=
  digest_boundary_after_copies (CopyPrefix.destination (CopyPrefix.ephemeral
    (CopyPrefix.challenge h.first) h.second) h.third) h.fourth h.live

theorem ready (entry : Buffers s) (held : Held scope s (signAddress s.rip layout)) :
    AtSigner (byteView prior.mem) (prior.regs.get .rbx) (prior.regs.get .rsp + 160#64) (inputs s) ∧
    prior.regs.get .rsp = s.regs.get .rsp - 248#64 ∧ prior.regs.get .rbx = s.regs.get .rdi ∧
    prior.regs.get .r15 = s.regs.get .r8 := by
  apply h.hash.prepared h.copies (copy_window_frames h.live h.first h.second h.third h.fourth) h.live
  intro i hi
  have hit := caller_region_contains_offset _ entry.keyValid i hi
  exact ⟨held.key _ hit,entry.outside h.digest_call (fun near => entry.keySeparate _ ⟨near,hit⟩)⟩

theorem outside (entry : Buffers s) (p : Val) (seen : scope.protected p)
    (off : ¬(stack s).Contains p) : prior.mem.read p = s.mem.read p := by
  obtain ⟨saved,payload,link,hash,digest⟩ := entry.outside h.digest_call off
  exact (h.hash.frame p seen hash digest).trans (hash_bytes_after_copies h.live h.first
    h.second h.third h.fourth p seen saved payload link)

theorem resident {b : Authority} (entry : Buffers s) (held : Held scope s (signAddress s.rip layout))
    (assets : SignImages s (signAddress s.rip layout) b)
    (target : canonical (signAddress s.rip layout) = true)
    (agree : KeepsBorrowed scope (invoke layout prior).mem.read child.mem.read) :
    ImageMemory (signAddress s.rip layout) s child := by
  intro p inside
  have off : ¬ (stack s).Contains p := fun near => assets.separate p near inside
  have visible := held.images p inside
  have sp := (h.ready entry held).2.1
  have link := (entry.outside h.digest_call off).2.2.1
  have value : child.mem.read p = s.mem.read p := by
    rw [agree p visible, (dispatch layout s.rip prior h.hash.pc h.hash.live target).memory, sp,
      Mem.writeSize, Discv5.Bucket.X86_64.writeN_outside]
    · exact h.outside entry p visible off
    · exact link
  simp only [byteView,Arm64.Memory.ofFn,value]

end Prefix
end Discv5.IDSign.X86_64
