import ImportedProofs.Discv5ENRDecode.ARM64Fetch
import Proofs.Baseline
import Proofs.ARM64.ImportedFetchMemory

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

namespace Discv5.ENRDecode.ARM64
open Arm64 Image
open Crypto.ARM64.Imported (codeLoaded_iff allPerm_true_iff)

theorem decoderExtent (base : BitVec 64) (target : Callee → BitVec 64) :
    (program base target).code.length = 0x4b0 := by
  have length (ws : List (BitVec 32)) : (ws.flatMap Program.wordToBytesLE).length = 4 * ws.length := by
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      have len : (Program.wordToBytesLE w).length = 4 := rfl
      omega
  simp only [program, Program.ofWords, length, linkedWords_extent, keyTableOffset]

theorem returnExec {base : BitVec 64} {target : Callee → BitVec 64} {m : Memory}
    (loaded : (program base target).CodeLoaded m) (i : Nat) (bound : i + 4 ≤ 0x4b0) :
    m.canExec (base + BitVec.ofNat 64 i) 4 = true := by
  apply (allPerm_true_iff _ _ _ _).mpr
  intro j hj
  have perm := ((codeLoaded_iff.mp loaded).2.2 (i + j) (by rw [decoderExtent]; omega)).2.1
  change m.perm (base + BitVec.ofNat 64 (i + j)) = some Perm.rx at perm
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, perm]
  rfl

structure LoadLayout (base : BitVec 64) (target : Callee → BitVec 64) : Prop where
  valid : (target .loadBE).toNat + 32 ≤ 2 ^ 64
  separate : ∀ i < 0x4b0, ¬ (⟨target .loadBE, 32⟩ : Discv5.Baseline.Region).Contains
    (base + BitVec.ofNat 64 i)

end Discv5.ENRDecode.ARM64
