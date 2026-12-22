import Proofs.Discv5IDVerifyX86SupplierLift
import Proofs.Discv5IDVerifyX86SupplierGrants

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

attribute [local irreducible] framed liftStart

def SameText (base : Val) (m n : Mem) : Prop :=
  ∀ p, (image base).Contains p → n.read p = m.read p

/-- Read-only verifier instructions and literals, with the scalar arithmetic
    workspace placed at the verifier's fixed frame offset. Only image bytes
    are fixed. The stack, input buffers and unrelated memory can vary. -/
structure Mounted (base sp : Val) (a : Authority) (m : Mem) : Prop where
  code : ∀ r, loaded ((fullFamily base).bytes r) ((fullFamily base).address r)
    { (default : Cpu) with mem := m }
  lift : ∀ n, SameText base m n → LiftTable (liftBase base) n
  constants : ∀ n, SameText base m n → Constants base n
  scalar : ∀ t : Cpu, SameText base m t.mem →
    ScalarContext base a sp (base + 6192#64) t

theorem Mounted.transfer {base sp : Val} {a : Authority} {m n : Mem}
    (h : Mounted base sp a m) (valid : (image base).Valid)
    (same : SameText base m n) : Mounted base sp a n := by
  have trans {o} (other : SameText base n o) : SameText base m o :=
    fun p hit => (other p hit).trans (same p hit)
  refine ⟨?_,fun o eq => h.lift o (trans eq),fun o eq => h.constants o (trans eq),
    fun t eq => h.scalar t (trans eq)⟩
  intro r i fit
  have b := full_inside valid r
  exact (congrArg UInt8.ofBitVec (same _ (b.within _
    (caller_region_contains_offset _ b.valid i fit)))).trans (h.code r i fit)

structure Entry (s : Cpu) (a : Authority) : Prop extends Access s a where
  invocation : Invocation s.rip a s

namespace Access
variable {s : Cpu} {a : Authority} (h : Access s a)
include h

theorem saved_clear : ClearRange (localSP s) 920 (spills s).base 56 := by
  intro i bound
  rw [spills_base]
  have room := h.room
  have endBound : (s.regs.get .rsp).toNat + 8 ≤ 2^64 := h.linkRead.valid
  simp only [work,localSP,Region.Contains]
  bv_omega

theorem saved_outside (i : Nat) (bound : i < 56) :
    8 ≤ ((spills s).base + BitVec.ofNat 64 i - s.regs.get .rcx).toNat := by
  apply caller_outside_delta _ h.resultSlot.valid
  rw [spills_base]
  intro hit
  have room := h.room
  have endBound : (s.regs.get .rsp).toNat + 8 ≤ 2^64 := h.linkRead.valid
  by_cases low : i < 48
  · apply h.stackOutput _ ⟨?_,hit⟩
    simp only [stack,privateStack,Crypto.HMACSHA256.stackRegion,Region.Contains]
    bv_omega
  · apply h.outputLink _ ⟨hit,?_⟩
    simp only [link,returnSlot,Region.Contains]
    bv_omega

theorem decode (table : LiftTable (liftBase s.rip) (liftStart s).mem) :
    DecodeStart s.rip a s :=
  ⟨h.launch,h.space,h.key.valid,fun p hit => h.stackInput p ⟨h.frame_inside _ hit.1,hit.2⟩,
    fun p hit => h.stackInput p ⟨h.window _ hit.1,hit.2⟩,h.lift_entry table⟩

theorem enter (data : Mounted s.rip (localSP s) a s.mem) : Entry s a := by
  have same : SameText s.rip s.mem (framed s).mem :=
    fun p hit => h.framed_memory p (fun w => h.stackCode _ ⟨w,hit⟩)
  refine ⟨h,⟨h.decode (data.lift _ h.lifted_memory),⟨h.room,h.linkRead.valid⟩,
    h.digest,h.sig,h.resultSlot,h.outAligned,
    fun p hit => h.outputInput p hit.symm,fun p hit => h.outputHash p hit.symm,
    fun p hit => h.outputSignature p hit.symm,
    fun p hit => h.stackHash p ⟨h.frame_inside p hit.1,hit.2⟩,
    fun p hit => h.stackSignature p ⟨h.frame_inside p hit.1,hit.2⟩,
    fun p hit => h.stackOutput p ⟨h.frame_inside p hit.1,hit.2⟩,
    fun p hit => h.stackOutput p ⟨h.window p hit.1,hit.2⟩,
    data.scalar _ same,h.grants (data.constants _ same),h.saved_clear,
    h.saved_outside,?_,h.target 1115 (by decide)⟩⟩
  rintro p ⟨i,hi,rfl⟩
  exact h.resultSlot.grant _ (caller_region_contains_offset _ h.resultSlot.valid i hi)

end Access
end Discv5.IDVerify.Supplier.X86_64
