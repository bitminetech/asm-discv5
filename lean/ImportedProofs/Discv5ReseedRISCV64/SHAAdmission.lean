import ImportedProofs.Discv5ReseedRISCV64.MessageMemory
import ImportedProofs.Discv5ReseedRISCV64.Peer

namespace Discv5.Reseed.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (memoryBytes32)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000

/-- Memory ownership, ABI alignment and loaded SHA image in the existing
caller contract. The ByteList header and its source bytes are proved from
Reseed's executed setup and Copy result separately. -/
structure SHAAdmission (base : Addr) (s : CPU) : Prop where
  messageAligned : (s.reg 10).toNat % 8 = 0
  digestAligned : (s.reg 11).toNat % 8 = 0
  stackAligned : (s.reg 2).toNat % 16 = 0
  stackAvailable : 480 ≤ (s.reg 2).toNat
  returnAligned : (s.reg 1).toNat % 2 = 0
  inputValid : (callerInput s 88).Valid
  outputValid : (callerOutput s).Valid
  stackValid : (callerStack s).Valid
  imageValid : (callerImage base).Valid
  outputInput : (callerOutput s).Disjoint (callerInput s 88)
  outputStack : (callerOutput s).Disjoint (callerStack s)
  outputImage : (callerOutput s).Disjoint (callerImage base)
  stackInput : (callerStack s).Disjoint (callerInput s 88)
  stackImage : (callerStack s).Disjoint (callerImage base)
  inputRead : ∀ p, (callerInput s 88).Contains p → s.mem.canRead p 1 = true
  stackRead : ∀ p, (callerStack s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (callerStack s).Contains p → s.mem.canWrite p 1 = true
  outputWrite : ∀ p, (callerOutput s).Contains p → s.mem.canWrite p 1 = true
  pc : s.pc = base
  loaded : ImageLoaded base s.mem
  imageAligned : base.toNat % 8 = 0
  imageRead : s.mem.canRead base Crypto.RISCV64.image.size = true
  textExecute : s.mem.canExec base codeEnd = true
  imageReadOnly : ImageReadOnly base s.mem
  fetchTail : s.mem.canExec (base + BitVec.ofNat 64 codeEnd) 2 = true

theorem message_payload {initial : CPU} {mem : Memory} (valid : MessageMemory initial mem)
    (i : Nat) (within : i < 64) :
    mem.read8 (frame initial + 112#64 + BitVec.ofNat 64 (24 + i)) =
      ((reseedMessage initial).bytes.get! i).toBitVec := by
  rw [BitVec.add_assoc, show 112#64 = BitVec.ofNat 64 112 from rfl, ← BitVec.ofNat_add]
  rw [show 112 + (24 + i) = 136 + i by omega]
  by_cases first : i < 32
  · exact (valid.keyBytes ⟨i,first⟩).trans (message_key initial ⟨i,first⟩).symm
  · let item : Fin 32 := ⟨i - 32,by omega⟩
    have index : i = 32 + item.val := by dsimp [item]; omega
    have off : 136 + i = 168 + item.val := by omega
    rw [off]
    have answer := (valid.entropyBytes item).trans (message_entropy initial item).symm
    rw [← index] at answer
    exact answer

theorem SHAAdmission.caller {base : Addr} {s initial : CPU}
    (geometry : SHAAdmission base s) (layout : MessageMemory initial s.mem)
    (input : s.reg 10 = frame initial + 112#64) :
    CallerEntry base s (reseedMessage initial) 88 := by
  refine { geometry with
    layout := reseed_wellFormed initial
    size64 := by show 88 < 2^64; decide
    accessible := by show 88 ≤ 88; decide
    length := by rw [reseed_length]; decide
    sizeValue := ?_
    offsetValue := ?_
    countValue := ?_
    bytes := ?_ }
  · rw [input]
    exact layout.size
  · rw [input, BitVec.add_assoc]
    exact layout.offset
  · rw [input, BitVec.add_assoc]
    rw [reseed_length]
    exact layout.count
  · intro i
    rw [input]
    exact message_payload layout i.val (Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq (reseed_length initial)))

theorem nativeReseedDigest {layout : TranslatedMemory} {base : Addr} {s initial : CPU}
    {m : RegisterMachine}
    (geometry : SHAAdmission base s) (message : MessageMemory initial s.mem)
    (platform : VirtualSHAPlatform layout m s) (view : VirtualState layout m s)
    (input : s.reg 10 = frame initial + 112#64) (output : s.reg 11 = key initial) :
    ∃ after out, (runToReturn (callSteps 64)).run m = .ok true after ∧
      VirtualState layout after out ∧ CallResult s out (reseedMessage initial) ∧ FrameResult s out ∧
      memoryBytes32 out.mem (key initial) = (reseedReference initial).map UInt8.toBitVec ∧
      SystemRegistersAgree m after ∧ RAMFrame layout.owned m after ∧ SamePermission s out := by
  obtain ⟨after,out,ran,projection,result,writes,stable,frame,permissions⟩ := userSHA
    (geometry.caller message input) geometry.fetchTail platform view
  rw [reseed_length] at ran
  have digest := result.digest
  rw [output] at digest
  exact ⟨after,out,ran,projection,result,writes,digest,stable,frame,permissions⟩

end Discv5.Reseed.RISCV64
