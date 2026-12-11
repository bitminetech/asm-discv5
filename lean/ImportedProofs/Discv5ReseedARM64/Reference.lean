import Proofs.ARM64.NativeEqual

namespace Discv5.Reseed
open Crypto.ARM64.Imported
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

abbrev Bytes32 := Vector UInt8 32

def keyOffset : Nat := 112

def byteList (key entropy : Bytes32) : Crypto.Reference.ByteList :=
  { size := 88, offset := 24, bytes := ⟨(key ++ entropy).toArray⟩ }

def reference (key entropy : Bytes32) : Bytes32 :=
  (Crypto.Reference.sha256 (byteList key entropy)).2

theorem byteList_count (key entropy : Bytes32) :
    (byteList key entropy).bytes.size = 64 := by
  simp [byteList, ByteArray.size]

theorem byteList_layout (key entropy : Bytes32) :
    (byteList key entropy).WellFormed := by
  unfold Crypto.Reference.ByteList.WellFormed
  rw [byteList_count]
  change 24 ≤ 24 ∧ 24 % 8 = 0 ∧ 24 ≤ 88 ∧ 64 ≤ 88 - 24
  decide

theorem reference_spec (key entropy : Bytes32) :
    EthLib.Base.packBytes (reference key entropy) =
      EthLib.Cryptography.Hash.Sha256.Spec.hash ⟨(key ++ entropy).toArray⟩ := by
  have bound : (byteList key entropy).bytes.size < 2 ^ 61 := by
    rw [byteList_count]
    decide
  exact (Crypto.ARM64.sha256.equal.referenceAndSafety.1 (byteList key entropy) bound).1

namespace ARM64

abbrev Word := BitVec 64

def keyAddress (s : Arm64.State) : Word :=
  s.readReg64 .x0 + BitVec.ofNat 64 keyOffset

def fromMemory (m : Arm64.Memory) (base : Word) : Bytes32 :=
  Vector.ofFn fun i => UInt8.ofBitVec (m.read8 (base + BitVec.ofNat 64 i.val))

def initialKey (s : Arm64.State) : Bytes32 := fromMemory s.mem (keyAddress s)
def initialEntropy (s : Arm64.State) : Bytes32 := fromMemory s.mem (s.readReg64 .x1)
def message (s : Arm64.State) : Crypto.Reference.ByteList := byteList (initialKey s) (initialEntropy s)

theorem imported_serial (base : Word) (initial child : Arm64.State)
    (authority : Crypto.Baseline.Authority) (fpcr : BitVec 32)
    (prepared : PermissionViewInputs base child (message initial) 88 authority)
    (output : child.readReg64 .x1 = keyAddress initial) :
    ∃ after observations, SerialCallResult base child (message initial) 88 authority fpcr after observations ∧
      memoryBytes32 after.mem (keyAddress initial) =
        (reference (initialKey initial) (initialEntropy initial)).map UInt8.toBitVec := by
  obtain ⟨after, observations, result⟩ :=
    Crypto.ARM64.sha256.equal.referenceAndSafety.2 base child (message initial) 88 authority fpcr prepared
  refine ⟨after, observations, result, ?_⟩
  rw [← output]
  exact result.safe.digest

end ARM64
end Discv5.Reseed
