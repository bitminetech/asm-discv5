import ImportedProofs.Discv5PacketEncode.RISCV64CipherImages
import ImportedProofs.Discv5PacketEncode.LinuxSeal.Contract

namespace Discv5.PacketSeal.RISCV64

open Discv5.PacketEncode
open Discv5.PacketEncode.RISCV64
open EthLibPacket.Networking.Discv5
open Crypto.AES128GCMAE.RISCV64 hiding Invocation Environment SamePublic Result

set_option maxRecDepth 35000
set_option maxHeartbeats 3600000

variable {l : Layout} {i : Input} {a : Authdata} {base : BitVec 64} {f : Discv5.PacketEncode.Frame}
open Crypto.Baseline (BorrowScope Address Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 35000
set_option maxHeartbeats 3800000

open Crypto.RISCV64 (CPU Addr)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.AES128CTR.RISCV64 (CtrCodeLoaded CtrLiteralsLoaded CtrRoutine)

variable {s : CPU} {m : Arm64.Memory} {loan : BorrowScope}

private theorem exec_view {start : Addr} {n : Nat} (code : m.canExec start n = true)
    (held : ∀ j < n, loan.protected (start + BitVec.ofNat 64 j)) :
    (viewMemory loan m).canExec start n = true := by
  classical
  rw [Arm64.Memory.canExec,allPerm_true_iff] at code ⊢
  intro i hi
  simpa [viewMemory_perm,viewPermission,held i hi] using code i hi

private theorem immutable_view (loan : BorrowScope) {p : Addr}
    (fixed : ((m.perm p).w && !(m.perm p).x) = false) :
    (((viewMemory loan m).perm p).w && !((viewMemory loan m).perm p).x) = false := by
  classical
  rw [viewMemory_perm]
  by_cases h : loan.protected p
  · by_cases write : loan.exclusive p <;> simp [viewPermission,h,write,fixed]
  · simp [viewPermission,h]

private theorem code_view (loan : BorrowScope) (code : CtrCodeLoaded base m) :
    CtrCodeLoaded base (viewMemory loan m) :=
  ⟨code.bytes,fun r j fit => immutable_view loan (code.readOnly r j fit)⟩

private theorem literals_view (loan : BorrowScope) (data : CtrLiteralsLoaded base m) :
    CtrLiteralsLoaded base (viewMemory loan m) :=
  ⟨data.bytes,fun i => immutable_view loan (data.immutable i)⟩

private theorem placement {chunks : List (Array UInt8)} {start : Addr}
    (valid : Region.Valid ⟨start,byteLength chunks + 2⟩)
    (code : UserCode chunks start m)
    (held : ∀ p, Region.Contains ⟨start,byteLength chunks + 2⟩ p → loan.protected p) :
    UserCode chunks start (viewMemory loan m) :=
  ⟨exec_view code.executable
    (fun j h => held _ (caller_region_contains_offset _ valid j h))⟩

theorem seal_images (l : Layout)
    (code : Code base s) (cipher : CtrCodeLoaded (aesBase base) s.mem)
    (hash : AES128GHASH.RV64.loaded (hashBase base) s) (data : CtrLiteralsLoaded (aesBase base) s.mem)
    (wrapperPlaced : UserCode instructions base s.mem)
    (cipherPlaced : ∀ r : CtrRoutine, UserCode r.bytes (r.address (aesBase base)) s.mem)
    (hashPlaced : UserCode AES128GHASH.RV64.imageBytes (hashBase base) s.mem)
    (wrapperValid : (wrapperRegion base).Valid)
    (cipherValid : ∀ r : CtrRoutine, (cipherRegion base r).Valid)
    (hashValid : (hashRegion base).Valid) :
    let m := viewMemory (callScope base s l.message.bytes 536 1304) s.mem
    Code base (s.write m) ∧ CtrCodeLoaded (aesBase base) m ∧
    AES128GHASH.RV64.loaded (hashBase base) (s.write m) ∧ CtrLiteralsLoaded (aesBase base) m ∧
    UserCode instructions base m ∧
    (∀ r : CtrRoutine, UserCode r.bytes (r.address (aesBase base)) m) ∧
    UserCode AES128GHASH.RV64.imageBytes (hashBase base) m := by
  have hit (p) (h : sealImage base p) : (callScope base s l.message.bytes 536 1304).protected p :=
    .inl (.inr (.inr (.inr (.inr h))))
  exact ⟨code,code_view _ cipher,hash,literals_view _ data,
    placement wrapperValid wrapperPlaced (fun p h => hit p (.inl h)),
    fun r => placement (cipherValid r) (cipherPlaced r) (fun p h => hit p (.inr (.inr (.inr ⟨r,h⟩)))),
    placement hashValid hashPlaced (fun p h => hit p (.inr (.inl h)))⟩

end Discv5.PacketSeal.RISCV64
