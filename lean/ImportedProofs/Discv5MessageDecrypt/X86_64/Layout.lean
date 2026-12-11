import ImportedProofs.Discv5MessageDecrypt.X86_64.Open
import ImportedProofs.Discv5MessageDecrypt.X86_64.WrapperReplay
import ImportedProofs.Discv5MessageDecrypt.X86_64.GuardDomain

namespace Discv5.MessageDecrypt.X86_64

open X86 Crypto.Baseline Crypto.Reference
open Crypto.X86_64 (byteView)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.HMACSHA256 (EncodedByteList regionSlice stackRegion regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.AES128GCMAE.X86_64 (ReadRegion WriteRegion wrapperOutputCapacity)
open Crypto.AES128CTR.X86_64 (CtrLiteralsLoaded CtrLiteralsAuthority canonicalSpan
  literalsOffset literals literalRegion)
open Crypto.Keccak256 (byteLength)


def headerBuffer (s : Cpu) : Region := ⟨s.regs.rdi, 1064⟩
def keyBuffer (s : Cpu) : Region := ⟨s.regs.rsi, 16⟩
def packetBuffer (s : Cpu) (packet : ByteList) : Region := ⟨s.regs.rdx, packet.size⟩
def messageBuffer (s : Cpu) (capacity : Nat) : Region := ⟨s.regs.rcx, capacity⟩
def wrapperStack (s : Cpu) : Region := stackRegion s.regs.rsp 2912
def callerReturn (s : Cpu) : Region := ⟨s.regs.rsp, 8⟩
def childReturn (s : Cpu) : Region := regionSlice (wrapperStack s) 1536 8
def sealedBuffer (s : Cpu) : Region := regionSlice (wrapperStack s) 1544 1304

def wrapperCode (base : Val) : Region := ⟨base, extent⟩
def copyCode (base : Val) : Region := ⟨base, 9⟩

def parentScope (base copy gcm : Val) (s : Cpu) (packet : ByteList) (capacity : Nat) : BorrowScope where
  shared p := (headerBuffer s).Contains p ∨ (keyBuffer s).Contains p ∨
    (packetBuffer s packet).Contains p ∨ (callerReturn s).Contains p ∨
    (wrapperCode base).Contains p ∨ (copyCode copy).Contains p ∨
    (literalRegion (Crypto.AES128GCMAD.X86_64.aesBase gcm)).Contains p ∨
    ∃ image, (Crypto.AES128GCMAD.X86_64.imageRegion gcm image).Contains p
  exclusive p := (wrapperStack s).Contains p ∨ (messageBuffer s capacity).Contains p

structure Entry (base copy gcm : Val) (copyWord gcmWord : UInt32) (authority : Authority) (s : Cpu)
    (packet : ByteList) (header : Header) (key : AES128Key) (capacity : Nat) : Prop where
  pc : s.rip = base
  live : s.ms = none
  direction : s.flags.df = false
  relocation : CallRelocation base copy gcm copyWord gcmWord
  nativeLoaded : imageLoaded base s.mem copyWord gcmWord
  copyLoaded : Discv5.Copy.X86_64.ImageLoaded copy s.mem
  gcmLoaded : Crypto.AES128GCMAD.X86_64.ImagesLoaded gcm s
  aesLiterals : CtrLiteralsLoaded (Crypto.AES128GCMAD.X86_64.aesBase gcm) s.mem
  aesSpan : canonicalSpan (Crypto.AES128GCMAD.X86_64.aesBase gcm) (literalsOffset + literals.size)
  aesLiteralRights : CtrLiteralsAuthority (Crypto.AES128GCMAD.X86_64.aesBase gcm) authority
  codeRights : CodeAuthority (chunks copyWord gcmWord) base authority
  copyRights : CodeAuthority copyChunks copy authority
  gcmRights : Crypto.AES128GCMAD.X86_64.ImagesAllowed gcm authority
  codeValid : (wrapperCode base).Valid
  copyValid : (copyCode copy).Valid
  copyWrapper : (copyCode copy).Disjoint (wrapperCode base)
  gcmValid : ∀ image, (Crypto.AES128GCMAD.X86_64.imageRegion gcm image).Valid
  matching : MatchingDecode packet.bytes header
  packetLayout : packet.WellFormed
  packetEncoding : EncodedByteList (byteView s.mem) s.regs.rdx packet
  aadEncoding : EncodedByteList (byteView s.mem) (s.regs.rdi + 528) (associatedList header)
  keyEncoding : ∀ i : Fin 16, s.mem.read (s.regs.rsi + BitVec.ofNat 64 i.val) = key[i].toBitVec
  nonceEncoding : ∀ i : Fin 12, s.mem.read (s.regs.rdi + 16 + BitVec.ofNat 64 i.val) = header.nonce[i].toBitVec
  headerAccess : ReadRegion authority (headerBuffer s)
  keyAccess : ReadRegion authority (keyBuffer s)
  packetAccess : ReadRegion authority (packetBuffer s packet)
  messageAccess : WriteRegion authority (messageBuffer s capacity)
  stackAccess : WriteRegion authority (wrapperStack s)
  returnAccess : ReadRegion authority (callerReturn s)
  capacityField : (s.mem.readSize .q s.regs.rcx).toNat = capacity
  readableSizeField : 8 ≤ capacity
  aligned : ∀ r ∈ ([GPR.rdi, .rsi, .rdx, .rcx] : List GPR), (s.regs.get r).toNat % 8 = 0
  stackAvailable : 2912 ≤ s.regs.rsp.toNat
  stackAligned : s.regs.rsp.toNat % 16 = 8
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  stackMessage : (wrapperStack s).Disjoint (messageBuffer s capacity)
  exclusive : ∀ p, (parentScope base copy gcm s packet capacity).exclusive p →
    ¬ (parentScope base copy gcm s packet capacity).shared p
  scopeRights : ScopedAuthority (parentScope base copy gcm s packet capacity) authority

theorem read_slice {a : Authority} {r : Region} (access : ReadRegion a r)
    (offset bytes : Nat) (fits : offset + bytes ≤ r.bytes) :
    ReadRegion a (regionSlice r offset bytes) :=
  ⟨regionSlice_valid r offset bytes access.valid fits,
    fun _ h => access.read _ (regionSlice_inside r offset bytes access.valid fits _ h)⟩

theorem write_slice {a : Authority} {r : Region} (access : WriteRegion a r)
    (offset bytes : Nat) (fits : offset + bytes ≤ r.bytes) :
    WriteRegion a (regionSlice r offset bytes) :=
  ⟨read_slice access.toReadRegion offset bytes fits,
    fun _ h => access.write _ (regionSlice_inside r offset bytes access.valid fits _ h)⟩

end Discv5.MessageDecrypt.X86_64
