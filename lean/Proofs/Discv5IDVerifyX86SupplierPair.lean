import Proofs.Discv5IDVerifyX86SupplierResult
import Proofs.Discv5IDVerifySupplierPublic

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

attribute [local irreducible] value reference

def Data (s : Cpu) (i : Input) : Prop :=
  Reads (byteView s.mem) (s.regs.get .rdi) (s.regs.get .rsi) (s.regs.get .rdx) i

theorem Data.value_eq {s : Cpu} {i : Input} (d : Data s i) :
    value s = reference i := by
  rw [value,expected]
  exact Reads.result_eq d

structure SamePublic (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  data : PublicCall s t

theorem SamePublic.serial {s t : Cpu} {a b : Authority} (same : SamePublic s t)
    (h : Entry s a) (k : Entry t b) :
    ∃ events u v, Replay s.rip a s events u ∧ Replay t.rip b t events v ∧
      u.rip = returnPC s ∧ v.rip = returnPC t := by
  have second := k.invocation
  rw [← same.pc] at second
  obtain ⟨u,v,trace,left,right⟩ := h.invocation.paired second same.data
  rw [same.pc] at right
  obtain ⟨_,one,_⟩ := left.result
  obtain ⟨_,two,_⟩ := right.result
  exact ⟨trace,u,v,replay left,replay right,one.pc,two.pc⟩

end Discv5.IDVerify.Supplier.X86_64
