import ImportedProofs.Discv5ENRDecode.ARM64DigestEntry

namespace Discv5.ENRDecode.ARM64
open Arm64 Image

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

theorem runPointHash {base copy sha keccak : BitVec 64}
    {target : Callee → BitVec 64} {calls : Discv5.Hash.ARM64.CallWords} {s : State}
    {imm : BitVec 26} (pc : s.pc = base + 0x3ec) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (disp : target .hash - (base + 0x3fc) = imm.signExtend 64 <<< 2)
    (resources : HashCallGrants (target .hash) copy sha keccak calls
      (pointHashEntry base target s)) (fpcr : BitVec 32) :
    ∃ out, Steps (program base target) s out ∧ out.pc = base + 0x400 ∧
      PublishedHash (target .hash) calls (pointHashEntry base target s) out := by
  obtain ⟨out, ran, result⟩ := hashRunsInCaller (base := base) resources fpcr
  have next : (pointHashEntry base target s).readReg64 .lr = base + 0x400 := by
    simp [pointHashEntry, Reg.lr]
  exact ⟨out, appendSteps (pointHashEntry_steps pc live loaded disp) ran,
    result.serial.returnAddress.trans next, result⟩

theorem runContentHash {base copy sha keccak : BitVec 64}
    {target : Callee → BitVec 64} {calls : Discv5.Hash.ARM64.CallWords} {s : State}
    {imm : BitVec 26} (pc : s.pc = base + 0x450) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (disp : target .hash - (base + 0x464) = imm.signExtend 64 <<< 2)
    (resources : HashCallGrants (target .hash) copy sha keccak calls
      (contentHashEntry base target s)) (fpcr : BitVec 32) :
    ∃ out, Steps (program base target) s out ∧ out.pc = base + 0x468 ∧
      PublishedHash (target .hash) calls (contentHashEntry base target s) out := by
  obtain ⟨out, ran, result⟩ := hashRunsInCaller (base := base) resources fpcr
  have next : (contentHashEntry base target s).readReg64 .lr = base + 0x468 := by
    simp [contentHashEntry, Reg.lr]
  exact ⟨out, appendSteps (contentHashEntry_steps pc live loaded disp) ran,
    result.serial.returnAddress.trans next, result⟩

open Discv5.Hash.ARM64 (digestAddress input rawInput selector)
open Crypto.ARM64.Imported (memoryBytes32)

theorem pointDigest {base : BitVec 64} {target : Callee → BitVec 64}
    {calls : Discv5.Hash.ARM64.CallWords} {s out : State}
    (result : Discv5.Hash.ARM64.SerialResult (target .hash) calls (pointHashEntry base target s) out) :
    memoryBytes32 out.mem (s.readReg64 .x21) =
      (EthLib.Cryptography.Hash.Keccak.keccak256
        (rawInput s.mem (s.readReg64 .x20 + 376) 64)).map UInt8.toBitVec := by
  have selected : selector (pointHashEntry base target s) = 1 := by
    simp (config := {decide := true}) [selector, pointHashEntry, Reg.x3, Reg.lr]
  have hashed : input (pointHashEntry base target s) = rawInput s.mem (s.readReg64 .x20 + 376) 64 := by
    simp (config := {decide := true}) [input, pointHashEntry, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.lr]
  have written : digestAddress (pointHashEntry base target s) = s.readReg64 .x21 := by
    simp (config := {decide := true}) [digestAddress, pointHashEntry, Reg.x2, Reg.x3, Reg.lr]
  rw [← written, result.digest, selected, hashed, Discv5.Hash.reference_keccak _ _ (by decide)]
  rfl

theorem contentDigest {base : BitVec 64} {target : Callee → BitVec 64}
    {calls : Discv5.Hash.ARM64.CallWords} {s out : State}
    (result : Discv5.Hash.ARM64.SerialResult (target .hash) calls (contentHashEntry base target s) out) :
    let start := s.readReg64 .x20 + 72
    memoryBytes32 out.mem (s.readReg64 .x20 + 440) =
      (EthLib.Cryptography.Hash.Keccak.keccak256
        (rawInput s.mem start (s.readReg64 .x0 - start).toNat)).map UInt8.toBitVec := by
  have selected : selector (contentHashEntry base target s) = 1 := by
    simp (config := {decide := true}) [selector, contentHashEntry, Reg.x3, Reg.lr]
  have hashed : input (contentHashEntry base target s) =
      rawInput s.mem (s.readReg64 .x20 + 72) (s.readReg64 .x0 - (s.readReg64 .x20 + 72)).toNat := by
    simp (config := {decide := true}) [input, contentHashEntry, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.lr]
  have written : digestAddress (contentHashEntry base target s) = s.readReg64 .x20 + 440 := by
    simp (config := {decide := true}) [digestAddress, contentHashEntry, Reg.x2, Reg.x3, Reg.lr]
  dsimp only
  rw [← written, result.digest, selected, hashed, Discv5.Hash.reference_keccak _ _ (by decide)]
  rfl

end Discv5.ENRDecode.ARM64
