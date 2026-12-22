import Proofs.AES128GCMAD.RISCVContract

namespace Discv5.MessageDecrypt.RISCV64.Open

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg MemorySchedule)
open Crypto.HMACSHA256 (EncodedByteList stackRegion regionSlice)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions frameSlot)
open Crypto.Keccak256 (byteLength)
open Crypto.AES128CTR.RISCV64 (CtrRoutine CtrCodeLoaded CtrLiteralsLoaded literalAddress)
open Crypto.Reference (AES128Key GcmIv ByteList gcmAD)
open Crypto.AES128GCMAE.RISCV64 (wrapperPC wrapperOutputCapacity)

set_option maxRecDepth 10000
open Crypto.AES128GCMAD.RISCV64

structure Invocation (base : Addr) where
  cpu : CPU
  inputExtent : Nat
  aadExtent : Nat
  outputExtent : Nat
  key : AES128Key
  iv : GcmIv
  sealed : ByteList
  associated : ByteList
  pc : cpu.pc = wrapperPC base 0
  aligned : base.toNat % 2 = 0
  link : (cpu.reg 1#5).toNat % 2 = 0
  wrapperCode : Code base cpu
  cipherCode : CtrCodeLoaded (aesBase base) cpu.mem
  hashCode : AES128GHASH.RV64.loaded (hashBase base) cpu
  constants : CtrLiteralsLoaded (aesBase base) cpu.mem
  wrapperExec : cpu.mem.canExec base (byteLength instructions + 2) = true
  cipherExec : ∀ r : CtrRoutine, cpu.mem.canExec (r.address (aesBase base)) (byteLength r.bytes + 2) = true
  hashExec : cpu.mem.canExec (hashBase base) (byteLength AES128GHASH.RV64.imageBytes + 2) = true
  wrapperValid : (wrapperRegion base).Valid
  cipherValid : ∀ r : CtrRoutine, (cipherRegion base r).Valid
  hashValid : (hashRegion base).Valid
  inputLayout : sealed.WellFormed
  aadLayout : associated.WellFormed
  inputSize : sealed.size ≤ inputExtent
  aadSize : associated.size ≤ aadExtent
  inputEncoding : EncodedByteList cpu.mem (inputBuffer cpu inputExtent).base sealed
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
  gcmAD call.key call.iv call.sealed call.associated (wrapperOutputCapacity call.cpu).toNat

def Invocation.written {base : Addr} (call : Invocation base) : Region :=
  regionSlice (outputBuffer call.cpu call.outputExtent) 8
    (if call.reference.1 = 0 then 16 + (call.sealed.bytes.size - 16) else 0)

end Discv5.MessageDecrypt.RISCV64.Open
