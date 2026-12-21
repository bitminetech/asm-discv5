import Proofs.AES128GCMAE.RISCVContract
import ImportedProofs.Discv5PacketEncode.LinuxSeal.Serial
import Proofs.AES128GCMAE.RISCVEntry
import Proofs.AES128CTR.RISCV64Literals
import Proofs.HMACSHA256.EncodedByteList
import Reference.AES128GCMAE

/- Adapted from asm-crypto 0e78dcddb1b557574bd8c871eae3ee90ba2c0b91,
   Proofs/AES128GCMAE/RISCVContract.lean, for the PacketEncode Linux user-mode proof. -/
namespace Discv5.PacketSeal.RISCV64

open Crypto.AES128GCMAE.RISCV64 hiding Invocation Environment SamePublic Result

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg MemorySchedule)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees SystemRegistersAgree)
open Crypto.HMACSHA256 (EncodedByteList stackRegion regionSlice)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions frameSlot)
open Crypto.Keccak256 (byteLength)
open Crypto.AES128CTR.RISCV64 (CtrRoutine CtrCodeLoaded CtrLiteralsLoaded literalAddress)
open Crypto.Reference (AES128Key GcmIv ByteList gcmRequired gcmAE)

set_option maxRecDepth 10000

/-- The native proof below uses Linux virtual code spans. The user-mode
    replay establishes register and RAM correspondence at every step. -/
structure Invocation (base : Addr) where
  cpu : CPU
  inputExtent : Nat
  aadExtent : Nat
  outputExtent : Nat
  key : AES128Key
  iv : GcmIv
  plaintext : ByteList
  associated : ByteList
  pc : cpu.pc = wrapperPC base 0
  aligned : base.toNat % 2 = 0
  link : (cpu.reg 1#5).toNat % 2 = 0
  wrapperCode : Code base cpu
  cipherCode : CtrCodeLoaded (aesBase base) cpu.mem
  hashCode : AES128GHASH.RV64.loaded (hashBase base) cpu
  constants : CtrLiteralsLoaded (aesBase base) cpu.mem
  wrapperPlacement : UserCode instructions base cpu.mem
  cipherPlacement : ∀ r : CtrRoutine, UserCode r.bytes (r.address (aesBase base)) cpu.mem
  hashPlacement : UserCode AES128GHASH.RV64.imageBytes (hashBase base) cpu.mem
  wrapperValid : (wrapperRegion base).Valid
  cipherValid : ∀ r : CtrRoutine, (cipherRegion base r).Valid
  hashValid : (hashRegion base).Valid
  inputLayout : plaintext.WellFormed
  aadLayout : associated.WellFormed
  inputSize : plaintext.size ≤ inputExtent
  aadSize : associated.size ≤ aadExtent
  inputEncoding : EncodedByteList cpu.mem (inputBuffer cpu inputExtent).base plaintext
  aadEncoding : EncodedByteList cpu.mem (aadBuffer cpu aadExtent).base associated
  keyEncoding : ∀ i : Fin 16, cpu.mem.read8 ((keyBuffer cpu).base + BitVec.ofNat 64 i.val) = key[i].toBitVec
  ivEncoding : ∀ i : Fin 12, cpu.mem.read8 ((ivBuffer cpu).base + BitVec.ofNat 64 i.val) = iv[i].toBitVec
  keyAccess : Readable cpu.mem (keyBuffer cpu)
  ivAccess : Readable cpu.mem (ivBuffer cpu)
  inputAccess : Readable cpu.mem (inputBuffer cpu inputExtent)
  aadAccess : Readable cpu.mem (aadBuffer cpu aadExtent)
  outputAccess : Writable cpu.mem (outputBuffer cpu outputExtent)
  stackAccess : Writable cpu.mem (callStack cpu)
  constantAccess : Readable cpu.mem (constantRegion (aesBase base))
  constantAligned : (constantRegion (aesBase base)).base.toNat % 8 = 2
  keyAligned : (cpu.reg 10#5).toNat % 8 = 0
  ivAligned : (cpu.reg 11#5).toNat % 8 = 0
  inputAligned : (cpu.reg 12#5).toNat % 8 = 0
  aadAligned : (cpu.reg 13#5).toNat % 8 = 0
  outputAligned : (cpu.reg 14#5).toNat % 8 = 0
  headers : 8 ≤ outputExtent
  capacity : (wrapperOutputCapacity cpu).toNat ≤ outputExtent
  stackAvailable : 1600 ≤ (cpu.reg 2#5).toNat
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  stackOutput : (callStack cpu).Disjoint (outputBuffer cpu outputExtent)
  separate : ∀ p, (callScope base cpu inputExtent aadExtent outputExtent).exclusive p →
    ¬(callScope base cpu inputExtent aadExtent outputExtent).shared p
  permissions : ScopedPermissions (callScope base cpu inputExtent aadExtent outputExtent) cpu.mem

def Invocation.scope {base : Addr} (call : Invocation base) :=
  callScope base call.cpu call.inputExtent call.aadExtent call.outputExtent

def Invocation.reference {base : Addr} (call : Invocation base) :=
  gcmAE call.key call.iv call.plaintext call.associated (wrapperOutputCapacity call.cpu).toNat

def Invocation.written {base : Addr} (call : Invocation base) : Region :=
  regionSlice (outputBuffer call.cpu call.outputExtent) 8
    (if (wrapperOutputCapacity call.cpu).toNat < gcmRequired call.plaintext then 0 else 32 + call.plaintext.bytes.size)

structure SamePublic {base : Addr} (a b : Invocation base) : Prop where
  registers : ∀ r ∈ ([1#5, 2#5, 10#5, 11#5, 12#5, 13#5, 14#5] : List Reg), a.cpu.reg r = b.cpu.reg r
  capacity : wrapperOutputCapacity a.cpu = wrapperOutputCapacity b.cpu
  inputCount : a.plaintext.bytes.size = b.plaintext.bytes.size
  inputOffset : a.plaintext.offset = b.plaintext.offset
  aadCount : a.associated.bytes.size = b.associated.bytes.size
  aadOffset : a.associated.offset = b.associated.offset

structure Result {base : Addr} (call : Invocation base) (out : CPU) : Prop where
  returned : out.pc = call.cpu.reg 1#5
  stack : out.reg 2#5 = call.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = call.cpu.reg (frameSlot i.val).register
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = call.cpu.reg r
  status : out.reg 10#5 = BitVec.ofNat 64 call.reference.1
  output : ∀ value : ByteList, call.reference.2 = some value →
    value.WellFormed ∧ value.size ≤ call.outputExtent ∧ EncodedByteList out.mem (outputBuffer call.cpu call.outputExtent).base value
  frame : ∀ p, call.scope.protected p → ¬(callStack call.cpu).Contains p → ¬call.written.Contains p →
    out.mem.cells p = call.cpu.mem.cells p

end Discv5.PacketSeal.RISCV64
