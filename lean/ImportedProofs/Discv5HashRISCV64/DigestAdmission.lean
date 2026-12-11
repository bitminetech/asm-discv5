import ImportedProofs.Discv5HashRISCV64.AfterCopy
import ImportedProofs.Discv5HashRISCV64.DigestDispatch
import ImportedProofs.Discv5ReseedRISCV64.ObservedSHA

namespace Discv5.Hash.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (memoryBytes32)

set_option maxHeartbeats 2200000
set_option maxRecDepth 1000000

structure SHAAccess (base : Addr) (s : CPU) : Prop where
  messageAligned : (s.reg 10).toNat % 8 = 0
  digestAligned : (s.reg 11).toNat % 8 = 0
  stackAligned : (s.reg 2).toNat % 16 = 0
  stackAvailable : 480 ≤ (s.reg 2).toNat
  returnAligned : (s.reg 1).toNat % 2 = 0
  inputValid : (callerInput s 328).Valid
  outputValid : (callerOutput s).Valid
  stackValid : (callerStack s).Valid
  imageValid : (callerImage base).Valid
  outputInput : (callerOutput s).Disjoint (callerInput s 328)
  outputStack : (callerOutput s).Disjoint (callerStack s)
  outputImage : (callerOutput s).Disjoint (callerImage base)
  stackInput : (callerStack s).Disjoint (callerInput s 328)
  stackImage : (callerStack s).Disjoint (callerImage base)
  inputRead : ∀ p, (callerInput s 328).Contains p → s.mem.canRead p 1 = true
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

private theorem raw_message_bytes {start s : CPU}
    (encoding : EncodedByteList s.mem (s.reg 10) (hashMessage start)) :
    ∀ i : Fin (hashMessage start).bytes.size,
      s.mem.read8 (s.reg 10 + BitVec.ofNat 64 ((hashMessage start).offset + i.val)) =
        ((hashMessage start).bytes.get! i.val).toBitVec := by
  intro i
  have layout := encoding.bytes i
  have equal : (hashMessage start).bytes[i.val]! = (hashMessage start).bytes.get! i.val := by
    unfold ByteArray.get!
    rw [getElem!_pos (hashMessage start).bytes i.val i.isLt]
    change _ = (hashMessage start).bytes.data[i.val]!
    rw [getElem!_pos (hashMessage start).bytes.data i.val i.isLt]
    rfl
  exact layout.trans (congrArg UInt8.toBitVec equal)

theorem SHAAccess.caller {base : Addr} {start s : CPU}
    (access : SHAAccess base s) (count : (start.reg 11).toNat ≤ 304)
    (encoding : EncodedByteList s.mem (s.reg 10) (hashMessage start)) :
    CallerEntry base s (hashMessage start) 328 := by
  refine { access with
    layout := message_valid start count
    size64 := by change 328 < 2^64; decide
    accessible := by change 328 ≤ 328; decide
    length := by rw [message_size]; omega
    sizeValue := encoding.size
    offsetValue := encoding.offset
    countValue := encoding.count
    bytes := raw_message_bytes encoding }

structure KeccakAccess (base : Addr) (initial s : CPU) (authority : Authority) : Prop where
  memory : (Crypto.Keccak256.RISCV64.callMemory base s 328).Valid (hashMessage initial) authority
  executable : ∀ i < Crypto.Keccak256.RISCV64.codeBytes, authority.executable (base + BitVec.ofNat 64 i)
  codeAligned : base.toNat % 8 = 0
  code : Crypto.Keccak256.RISCV64.loaded base s
  constants : ∀ i : Fin EthLib.Cryptography.Hash.Keccak.ROUNDS,
    s.mem.read64 (Crypto.Keccak256.wordAddress (base + 0x560#64) i.val) =
      EthLib.Cryptography.Hash.Keccak.RC[i].toBitVec
  stackAligned : (Crypto.Keccak256.RISCV64.frameBase s).toNat % 16 = 0
  stackCapacity : 432 ≤ (s.reg 2#5).toNat
  pc : s.pc = base
  linkAligned : (s.reg 1#5).toNat % 2 = 0

def KeccakAccess.caller {base : Addr} {start s : CPU} {authority : Authority}
    (access : KeccakAccess base start s authority)
    (encoding : EncodedByteList s.mem (s.reg 10) (hashMessage start)) : KeccakVirtualCall base :=
  ⟨s, hashMessage start, 328, authority,
    ⟨access.memory, access.executable, access.codeAligned, access.code, access.constants,
      access.stackAligned, access.stackCapacity, encoding, access.pc, access.linkAligned⟩⟩

end Discv5.Hash.RISCV64
