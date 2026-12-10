import Proofs.Discv5SetEndpointRISCV64Retirement

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view patchWord)
open Discv5.StoreBE.RISCV64 (patchRAM patchRAM_commute)
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem load_word_patch {p : Placement} {initial s t : Machine} {base peer : Address}
    {byte : BitVec 8} {src dst : regidx} {imm : BitVec 12} {origin : Address}
    (entry : Entry p initial base) (stable : Stable p initial s)
    (outside : PeerOutside p initial base peer)
    (based : decodeGPR s src = some origin)
    (grant : ∀ i < 8, Readable initial base (origin + imm.signExtend 64 + BitVec.ofNat 64 i))
    (align : (origin + imm.signExtend 64).toNat % 8 = 0)
    (effect : (execute_LOAD imm src dst false 8).run s = .ok (.Retire_Success ()) t) :
    (execute_LOAD imm src dst false 8).run (patchRAM s peer byte) =
      .ok (.Retire_Success ()) (patchRAM t peer byte) := by
  have original := load_word_result imm src dst _ (mapped_word_load entry stable src origin imm based grant align)
  have future := load_word_result imm src dst _ (mapped_word_load entry (patch_stable (byte := byte) stable outside.1) src origin imm
    (by simpa only [decodeGPR_patch] using based) grant align)
  rw [mapped_word_patch outside grant,assignGPR_patch] at future
  rw [(EStateM.Result.ok.inj (effect.symm.trans original)).2]
  exact future

theorem load_byte_patch {p : Placement} {initial s t : Machine} {base peer : Address}
    {byte : BitVec 8} {src dst : regidx} {imm : BitVec 12} {origin : Address}
    (entry : Entry p initial base) (stable : Stable p initial s)
    (outside : PeerOutside p initial base peer)
    (based : decodeGPR s src = some origin)
    (grant : Readable initial base (origin + imm.signExtend 64))
    (effect : (execute_LOAD imm src dst true 1).run s = .ok (.Retire_Success ()) t) :
    (execute_LOAD imm src dst true 1).run (patchRAM s peer byte) =
      .ok (.Retire_Success ()) (patchRAM t peer byte) := by
  have original := load_byte_result imm src dst _ (mapped_byte_load entry stable src origin imm based grant)
  have future := load_byte_result imm src dst _ (mapped_byte_load entry (patch_stable (byte := byte) stable outside.1) src origin imm
    (by simpa only [decodeGPR_patch] using based) grant)
  rw [patch_protected_byte outside (.inr (.inl grant)),assignGPR_patch] at future
  rw [(EStateM.Result.ok.inj (effect.symm.trans original)).2]
  exact future

theorem store_word_patch {p : Placement} {initial s t : Machine} {base peer : Address}
    {byte : BitVec 8} {src dst : regidx} {imm : BitVec 12} {origin value : Address}
    (entry : Entry p initial base) (stable : Stable p initial s)
    (outside : PeerOutside p initial base peer)
    (based : decodeGPR s dst = some origin) (loaded : decodeGPR s src = some value)
    (grant : ∀ i < 8, Writable initial (origin + imm.signExtend 64 + BitVec.ofNat 64 i))
    (align : (origin + imm.signExtend 64).toNat % 8 = 0)
    (effect : (execute_STORE imm src dst 8).run s = .ok (.Retire_Success ()) t) :
    (execute_STORE imm src dst 8).run (patchRAM s peer byte) =
      .ok (.Retire_Success ()) (patchRAM t peer byte) := by
  let addr := origin + imm.signExtend 64
  have original := store_word_result src dst imm (entry.platform.writeWord s stable addr grant align) align based loaded rfl
  have future := store_word_result src dst imm
    (entry.platform.writeWord _ (patch_stable (byte := byte) stable outside.1) addr grant align) align
    (by simpa only [decodeGPR_patch] using based) (by simpa only [decodeGPR_patch] using loaded) rfl
  have away : ∀ i < 8, peer ≠ p.physical addr + BitVec.ofNat 64 i := by
    intro i fit eq
    rw [← entry.platform.contiguous addr grant align i fit] at eq
    exact outside.2 _ (.inr (.inr (grant i fit))) eq.symm
  rw [patchWord_commutes s (p.physical addr) peer value byte away] at future
  rw [(EStateM.Result.ok.inj (effect.symm.trans original)).2]
  exact future

theorem store_byte_patch {p : Placement} {initial s t : Machine} {base peer : Address}
    {byte : BitVec 8} {src dst : regidx} {imm : BitVec 12} {origin value : Address}
    (entry : Entry p initial base) (stable : Stable p initial s)
    (outside : PeerOutside p initial base peer)
    (based : decodeGPR s dst = some origin) (loaded : decodeGPR s src = some value)
    (grant : Writable initial (origin + imm.signExtend 64))
    (effect : (execute_STORE imm src dst 1).run s = .ok (.Retire_Success ()) t) :
    (execute_STORE imm src dst 1).run (patchRAM s peer byte) =
      .ok (.Retire_Success ()) (patchRAM t peer byte) := by
  let addr := origin + imm.signExtend 64
  have original := mapped_store_byte src dst imm (entry.platform.writeByte s stable addr grant) based loaded rfl
  have future := mapped_store_byte src dst imm
    (entry.platform.writeByte _ (patch_stable (byte := byte) stable outside.1) addr grant)
    (by simpa only [decodeGPR_patch] using based) (by simpa only [decodeGPR_patch] using loaded) rfl
  have away : peer ≠ p.physical addr := fun eq => outside.2 addr (.inr (.inr grant)) eq.symm
  rw [patchRAM_commute _ _ _ _ _ away] at future
  rw [(EStateM.Result.ok.inj (effect.symm.trans original)).2]
  exact future

end Discv5.SetEndpoint.RISCV64
