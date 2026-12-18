import Proofs.Discv5DeriveKeysARM64Resources

namespace Discv5.DeriveKeys.ARM64

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell program codeLoaded_iff)
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.ARM64
open Crypto.HKDFSHA256.ARM64 (extract extractCallee extractFrame ExtractCall extractProgram extractStack)
open Arm64 (State)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : State} {layout : LinkLayout} {base : Address} {secret : ByteArray}

def safeText (s : State) (p : Arm64.Program) : Prop :=
  (stack s).Disjoint ⟨p.base, p.code.length⟩

theorem transferText {p : Arm64.Program}
    (away : safeText s p) (loaded : p.CodeLoaded s.mem)
    (kept : ∀ q, ¬ (stack s).Contains q → v.mem.cells q = s.mem.cells q) :
    p.CodeLoaded v.mem := by
  obtain ⟨aligned, fit, bytes⟩ := codeLoaded_iff.mp loaded
  refine codeLoaded_iff.mpr ⟨aligned, fit, ?_⟩
  intro j hj
  have hit := caller_region_contains_offset ⟨p.base, p.code.length⟩ fit j hj
  have eq := kept (p.base + BitVec.ofNat 64 j) fun h => away _ ⟨h, hit⟩
  obtain ⟨byte, perm, notLazy⟩ := bytes j hj
  refine ⟨(read8_of_cell _ eq).trans byte, ?_, ?_⟩
  · unfold Arm64.Memory.perm; rw [eq]; exact perm
  · unfold Arm64.Memory.isLazyFree; rw [eq]; exact notLazy

structure HashImage (base : Address) (s : State) : Prop extends HashLayout base s where
  code : EntryCode base s
  entryAway : safeText s (programAt entry (routineAddress base entry))
  keyAway : safeText s (programAt key (routineAddress base key))
  finishAway : safeText s (programAt finish (routineAddress base finish))
  extract : (extractProgram base).CodeLoaded s.mem
  extractAway : safeText s (extractProgram base)

theorem HashImage.codeAt (i : HashImage base s)
    (kept : ∀ q, ¬ (stack s).Contains q → v.mem.cells q = s.mem.cells q) :
    EntryCode base v := by
  refine ⟨transferText i.entryAway i.code.entry kept, transferText i.keyAway i.code.key kept,
    transferText i.finishAway i.code.finish kept, transferText ?_ i.code.sha kept⟩
  exact i.stackSha

end Discv5.DeriveKeys.ARM64
