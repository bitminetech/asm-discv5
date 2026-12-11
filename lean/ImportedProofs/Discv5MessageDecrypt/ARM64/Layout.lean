import ImportedProofs.Discv5MessageDecrypt.ARM64.OpenCall
import ImportedProofs.Discv5MessageDecrypt.ARM64.Setup

namespace Discv5.MessageDecrypt.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.Reference
open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside stackRegion_valid EncodedByteList)
open Crypto.AES128GCMAE.ARM64 (Readable Writable)

set_option maxRecDepth 12000

def headerBuffer (s : State) : Region := ⟨s.readReg64 .x0, 1064⟩
def keyBuffer (s : State) : Region := ⟨s.readReg64 .x1, 16⟩
def packetBuffer (s : State) (extent : Nat) : Region := ⟨s.readReg64 .x2, extent⟩
def messageBuffer (s : State) (extent : Nat) : Region := ⟨s.readReg64 .x3, extent⟩
def wrapperStack (s : State) : Region := stackRegion s.sp 2944
def saveBuffer (s : State) : Region := stackRegion s.sp 96
def sealedBuffer (s : State) : Region := ⟨privateStack s, 1304⟩
def childStack (s : State) : Region := stackRegion (privateStack s) 1536

theorem child_stack_first (s : State) : childStack s = regionSlice (wrapperStack s) 0 1536 := by
  unfold childStack wrapperStack privateStack stackRegion regionSlice
  congr 1
  bv_omega

theorem sealed_buffer_middle (s : State) : sealedBuffer s = regionSlice (wrapperStack s) 1536 1304 := by
  unfold sealedBuffer wrapperStack privateStack stackRegion regionSlice
  congr 1
  bv_omega

theorem save_buffer_last (s : State) : saveBuffer s = regionSlice (wrapperStack s) 2848 96 := by
  unfold saveBuffer wrapperStack stackRegion regionSlice
  congr 1
  bv_omega

theorem Readable.slice {m : Memory} {r : Region} (access : Readable m r)
    (offset bytes : Nat) (fits : offset + bytes ≤ r.bytes) :
    Readable m (regionSlice r offset bytes) :=
  ⟨regionSlice_valid r offset bytes access.valid fits,
    fun _ h => access.bytes _ (regionSlice_inside r offset bytes access.valid fits _ h)⟩

theorem Writable.slice {m : Memory} {r : Region} (access : Writable m r)
    (offset bytes : Nat) (fits : offset + bytes ≤ r.bytes) :
    Writable m (regionSlice r offset bytes) :=
  ⟨Readable.slice access.toReadable offset bytes fits,
    fun _ h => access.writes _ (regionSlice_inside r offset bytes access.valid fits _ h)⟩

def parentCode (base copy gcm : BitVec 64) (p : BitVec 64) : Prop :=
  (⟨base, 200⟩ : Region).Contains p ∨ (⟨copy, 48⟩ : Region).Contains p ∨
    Crypto.AES128GCMAD.ARM64.executable gcm p

def parentScope (base copy gcm : BitVec 64) (s : State) (packetExtent messageExtent : Nat) : BorrowScope where
  shared p := (headerBuffer s).Contains p ∨ (keyBuffer s).Contains p ∨
    (packetBuffer s packetExtent).Contains p ∨ parentCode base copy gcm p
  exclusive p := (wrapperStack s).Contains p ∨ (messageBuffer s messageExtent).Contains p

/-- Physical grants for the public ABI. Input borrows can overlap. The
embedded sizes describe their actual granted buffers and never grant access. -/
structure Entry (base copy gcm : BitVec 64) (calls : CallWords) (s : State) (packet : ByteList)
    (header : Header) (key : AES128Key) (capacity : Nat) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  relocations : CallRelocation base copy gcm calls
  wrapperImage : (program base calls).CodeLoaded s.mem
  copyProgram : (Discv5.Copy.ARM64.program copy).CodeLoaded s.mem
  copyValid : (⟨copy, 48⟩ : Region).Valid
  copyWrapper : (⟨copy, 48⟩ : Region).Disjoint ⟨base, 200⟩
  copyImage : Discv5.Copy.ARM64.ImageLoaded copy s.mem
  openImages : Crypto.AES128GCMAD.ARM64.CodeLoaded gcm s.mem
  matched : MatchingDecode packet.bytes header
  packetLayout : packet.WellFormed
  packetEncoding : EncodedByteList s.mem (packetBuffer s packet.size).base packet
  aadEncoding : EncodedByteList s.mem ((headerBuffer s).base + 528#64) (associatedList header)
  keyEncoding : ∀ i : Fin 16, s.mem.read8 ((keyBuffer s).base + BitVec.ofNat 64 i.val) = key[i].toBitVec
  nonceEncoding : ∀ i : Fin 12, s.mem.read8 ((headerBuffer s).base + 16#64 + BitVec.ofNat 64 i.val) = header.nonce[i].toBitVec
  headerAccess : Readable s.mem (headerBuffer s)
  keyAccess : Readable s.mem (keyBuffer s)
  packetAccess : Readable s.mem (packetBuffer s packet.size)
  messageAccess : Writable s.mem (messageBuffer s capacity)
  stackAccess : Writable s.mem (wrapperStack s)
  capacityField : (s.mem.read64 (messageBuffer s capacity).base).toNat = capacity
  readableSizeField : 8 ≤ capacity
  aligned : ∀ r ∈ ([Reg.x0, .x1, .x2, .x3] : List Reg), (s.readReg64 r).toNat % 8 = 0
  stackAvailable : 2944 ≤ s.sp.toNat
  stackAligned : s.sp.toNat % 16 = 0
  linkAligned : (s.readReg64 .lr).toNat % 4 = 0
  stackMessage : (wrapperStack s).Disjoint (messageBuffer s capacity)
  exclusive : ∀ p, (parentScope base copy gcm s packet.size capacity).exclusive p →
    ¬ (parentScope base copy gcm s packet.size capacity).shared p

end Discv5.MessageDecrypt.ARM64
