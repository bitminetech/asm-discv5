import Proofs.Discv5IDVerifyX86SupplierAccess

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

open Crypto.Secp256k1.LiftX.X86_64 (stackBuffer outputBuffer returnBuffer modulusTable sevenTable exponentTable)
open Crypto.Secp256k1.Verify (slotAt)
open Crypto.HMACSHA256 (regionSlices_disjoint)
attribute [local irreducible] liftStart framed

namespace Access
variable {s : Cpu} {a : Authority} (h : Access s a)
include h

theorem liftStack : stackBuffer (liftStart s) = regionSlice (stack s) 448 464 := by
  rw [stackBuffer,h.launch.sp]
  simp only [localSP,stack,privateStack,Crypto.HMACSHA256.stackRegion,regionSlice]
  congr 1
  bv_omega

theorem liftOutput : outputBuffer (liftStart s) = regionSlice (stack s) 920 96 := by
  rw [h.launch.output]
  simp only [localSP,slotAt,stack,privateStack,Crypto.HMACSHA256.stackRegion,regionSlice]
  congr 1
  bv_omega

theorem liftLink : returnBuffer (liftStart s) = regionSlice (stack s) 912 8 := by
  rw [returnBuffer,h.launch.sp]
  simp only [localSP,stack,privateStack,Crypto.HMACSHA256.stackRegion,regionSlice]
  congr 1
  bv_omega

theorem stack_slice (i n : Nat) (fit : i + n ≤ 1808) :
    let r := regionSlice (stack s) i n
    Crypto.Secp256k1.ModPow.X86_64.Readable r a ∧
    Crypto.Secp256k1.ModPow.X86_64.Writable r a ∧ Within r (stack s) := by
  have v := regionSlice_valid _ i n h.stackRead.valid fit
  have w := regionSlice_inside _ i n h.stackRead.valid fit
  exact ⟨⟨v,fun p hit => h.stackRead.grant _ (w p hit)⟩,
    ⟨v,fun p hit => h.stackWrite.grant _ (w p hit)⟩,w⟩

theorem image_slice (i n : Nat) (fit : i + n ≤ 6552) :
    let r := regionSlice (linked s) i n
    Crypto.Secp256k1.ModPow.X86_64.Readable r a ∧ Within r (linked s) := by
  have v := regionSlice_valid _ i n h.text.valid fit
  have w := regionSlice_inside _ i n h.text.valid fit
  exact ⟨⟨v,fun p hit => h.text.grant _ (w p hit)⟩,w⟩

omit h in
theorem liftPrime :
    modulusTable (liftBase s.rip) = regionSlice (linked s) 6088 104 := by
  simp only [modulusTable,regionSlice,linked,image,liftBase,BitVec.add_assoc]
  rfl

omit h in
theorem liftSeven :
    sevenTable (liftBase s.rip) = regionSlice (linked s) 6392 32 := by
  simp only [sevenTable,regionSlice,linked,image,liftBase,BitVec.add_assoc]
  rfl

omit h in
theorem liftExponent :
    exponentTable (liftBase s.rip) = regionSlice (linked s) 6456 32 := by
  simp only [exponentTable,regionSlice,linked,image,liftBase,BitVec.add_assoc]
  rfl

theorem lifted_memory (p : Val) (inside : (linked s).Contains p) :
    (liftStart s).mem.read p = s.mem.read p :=
  h.launch.replay.keeps_unwritable p (h.separate _ (h.executable _ inside))

theorem framed_memory (p : Val) (outside : ¬(stack s).Contains p) :
    (framed s).mem.read p = s.mem.read p :=
  framed_outside h.initial p (fun hit => outside (h.frame_inside _ hit))

theorem lifted_code (r : Crypto.Secp256k1.LiftX.X86_64.Image) :
    loaded r.bytes (r.address (liftBase s.rip)) (liftStart s) := by
  intro i fit
  exact (congrArg UInt8.ofBitVec (h.lifted_memory _ (h.code_inside (.lift r) i fit))).trans
    (h.code (.lift r) i fit)

theorem lift_rights (r : Crypto.Secp256k1.LiftX.X86_64.Image) :
    Crypto.X86_64.Linked.CodeAuthority r.bytes (r.address (liftBase s.rip)) a :=
  ⟨(h.code_authority (.lift r)).code,h.separate⟩

end Access
end Discv5.IDVerify.Supplier.X86_64
