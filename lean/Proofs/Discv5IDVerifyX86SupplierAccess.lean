import Proofs.Discv5IDVerifyX86SupplierReplay
import Proofs.Discv5IDVerifyX86CallerABI

namespace Discv5.IDVerify.Supplier.X86_64
open Crypto.Secp256k1.Verify.X86_64
open Crypto.Baseline (BorrowScope Authority CallAccess KeepsBorrowed)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open X86 Crypto.X86_64
set_option maxHeartbeats 3600000
set_option maxRecDepth 28000
attribute [local irreducible] expected Crypto.Secp256k1.Verify.reference

open Crypto.Secp256k1.Verify (ClearRange Space Within work)
open Crypto.Baseline (Region)
open Crypto.P256.PointLoad.X86_64 (Readable Writable)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)

abbrev stack := privateStack
abbrev link := returnSlot
abbrev input := keyBuffer
abbrev hash := messageBuffer
abbrev signature := signatureBuffer
abbrev output := resultBuffer
def linked (s : Cpu) := image s.rip
def scope (s : Cpu) : BorrowScope where
  shared p := (input s).Contains p ∨ (hash s).Contains p ∨ (signature s).Contains p ∨
    (linked s).Contains p ∨ (link s).Contains p
  exclusive p := (stack s).Contains p ∨ (output s).Contains p

structure Access (s : Cpu) (a : Authority) : Prop where
  live : s.ms = none
  code : ∀ r, loaded ((fullFamily s.rip).bytes r) ((fullFamily s.rip).address r) s
  executable : ∀ p, (linked s).Contains p → a.executable p
  separate : ∀ p, a.executable p → ¬a.writable p
  text : Readable a (linked s)
  key : Readable a (input s)
  digest : Readable a (hash s)
  sig : Readable a (signature s)
  resultSlot : Writable a (output s)
  stackRead : Readable a (stack s)
  stackWrite : Writable a (stack s)
  linkRead : Readable a (link s)
  room : 1808 ≤ (s.regs.get .rsp).toNat
  aligned : (s.regs.get .rsp).toNat % 16 = 8
  keyAligned : (s.regs.get .rdi).toNat % 8 = 0
  outAligned : (s.regs.get .rcx).toNat % 8 = 0
  stackInput : (stack s).Disjoint (input s)
  stackHash : (stack s).Disjoint (hash s)
  stackSignature : (stack s).Disjoint (signature s)
  stackOutput : (stack s).Disjoint (output s)
  stackCode : (stack s).Disjoint (linked s)
  outputInput : (output s).Disjoint (input s)
  outputHash : (output s).Disjoint (hash s)
  outputSignature : (output s).Disjoint (signature s)
  outputCode : (output s).Disjoint (linked s)
  outputLink : (output s).Disjoint (link s)
  canonicalLink : canonical (returnPC s) = true
  outsideLink : ¬ (linked s).Contains (returnPC s)

namespace Access
variable {s : Cpu} {a : Authority} (h : Access s a)
include h

theorem code_inside (r : Routine) (i : Nat)
    (bound : i < byteLength ((fullFamily s.rip).bytes r)) :
    (linked s).Contains ((fullFamily s.rip).address r + BitVec.ofNat 64 i) := by
  have fits := full_inside h.text.valid r
  exact fits.within _ (caller_region_contains_offset _ fits.valid i bound)

theorem code_within (r : Routine) (i : Nat)
    (bound : i < byteLength ((fullFamily s.rip).bytes r)) :
    (scope s).protected ((fullFamily s.rip).address r + BitVec.ofNat 64 i) :=
  .inl (.inr (.inr (.inr (.inl (h.code_inside r i bound)))))

theorem code_authority (r : Routine) :
    Crypto.Poly1305.X86_64.CodeAuthority ((fullFamily s.rip).bytes r) ((fullFamily s.rip).address r) a :=
  ⟨fun i fit => ⟨(h.text.grant _ (h.code_inside r i fit)).1,h.executable _ (h.code_inside r i fit)⟩,
    h.separate⟩

theorem target (i : Nat) (fit : i < 6552) : canonical (s.rip + BitVec.ofNat 64 i) = true :=
  (h.text.grant _ (caller_region_contains_offset _ h.text.valid i fit)).1

theorem space : Space (localSP s) 920 := by
  have room := h.room
  have alignment := h.aligned
  unfold localSP
  constructor <;> bv_omega

theorem window : Within (work (localSP s) 920) (stack s) := by
  intro p hit
  have room := h.room
  simp only [work,localSP,stack,privateStack,Crypto.HMACSHA256.stackRegion,Region.Contains] at *
  bv_omega

theorem clear {p : Val} {n : Nat} (valid : (Region.mk p n).Valid)
    (apart : (stack s).Disjoint ⟨p,n⟩) : ClearRange (localSP s) 920 p n :=
  fun i fit hit => apart _ ⟨h.window _ hit,caller_region_contains_offset _ valid i fit⟩

omit h in
theorem frame_window : frame s = regionSlice (stack s) 920 888 := by
  simp only [frame,stack,privateStack,Crypto.HMACSHA256.stackRegion,regionSlice]
  congr 1
  bv_omega

theorem frame_inside : Within (frame s) (stack s) := by
  rw [frame_window]
  exact regionSlice_inside _ _ _ h.stackRead.valid (by change 920 + 888 ≤ 1808; decide)

theorem frame_valid : (frame s).Valid := by
  rw [frame_window]
  exact regionSlice_valid _ _ _ h.stackRead.valid (by change 920 + 888 ≤ 1808; decide)

theorem initial : Initial s.rip a s := by
  refine ⟨rfl,h.live,⟨h.frame_valid,fun p hit => h.stackRead.grant p (h.frame_inside _ hit)⟩,
    ⟨h.frame_valid,fun p hit => h.stackWrite.grant p (h.frame_inside _ hit)⟩,
    h.linkRead,?_,h.canonicalLink⟩
  rintro p ⟨inside,after⟩
  have room := h.room
  simp only [frame,Crypto.HMACSHA256.stackRegion,returnSlot,Region.Contains] at inside after
  bv_omega

theorem launch : Launch s.rip a s := by
  refine ⟨h.initial,⟨h.code (.main ()),h.code_authority (.main ())⟩,h.target 1136 (by decide),?_⟩
  rintro p ⟨i,hi,rfl⟩
  change i < 8 at hi
  apply h.stackWrite.grant
  change (stack s).Contains (s.regs.get .rsp - 888#64 - 8#64 + BitVec.ofNat 64 i)
  have room := h.room
  simp only [stack,privateStack,Crypto.HMACSHA256.stackRegion,Region.Contains]
  bv_omega

end Access
end Discv5.IDVerify.Supplier.X86_64
