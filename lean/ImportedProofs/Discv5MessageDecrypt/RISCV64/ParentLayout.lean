import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentLinear
import ImportedProofs.Discv5MessageDecrypt.RISCV64.OpenEqual
import ImportedProofs.Discv5MessageDecrypt.Reference
import ImportedProofs.Discv5RandomRISCV64.AfterCopy

namespace Discv5.MessageDecrypt.RISCV64

open LeanRV64D
open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.Baseline (Region BorrowScope)
open Crypto.Reference (AES128Key ByteList)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_valid regionSlice_inside EncodedByteList)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.AES128GCMAD.RISCV64 (Readable Writable constantRegion aesBase hashBase cipherRegion hashRegion)
open Crypto.AES128CTR.RISCV64 (CtrRoutine CtrCodeLoaded CtrLiteralsLoaded)
open Crypto.Keccak256 (byteLength)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerPlatform VirtualState NativeEffects)
open Crypto.RISCV64.SailPort (RegisterMachine SystemRegistersAgree)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Copy.RISCV64 (Placement codeRegion)
open Discv5.Random.RISCV64 (CopyRegionGrant)

def headerBuffer (s : CPU) : Region := ⟨s.reg 10, 1064⟩
def keyBuffer (s : CPU) : Region := ⟨s.reg 11, 16⟩
def packetBuffer (s : CPU) (p : ByteList) : Region := ⟨s.reg 12, p.size⟩
def messageBuffer (s : CPU) (capacity : Nat) : Region := ⟨s.reg 13, capacity⟩
def privateStack (s : CPU) : Addr := s.reg 2 - 1424#64
def wrapperStack (s : CPU) : Region := stackRegion (s.reg 2) 3024
def saveBuffer (s : CPU) : Region := regionSlice (wrapperStack s) 1600 104
def sealedBuffer (s : CPU) : Region := regionSlice (wrapperStack s) 1712 1304
def wrapperCode (linked : LinkedImage) : Region := ⟨wrappedAddress linked, extent⟩
def gcmBase (linked : LinkedImage) : Addr := destination linked .gcm

def gcmCode (base p : Addr) : Prop :=
  (Crypto.AES128GCMAD.RISCV64.wrapperRegion base).Contains p ∨ (hashRegion base).Contains p ∨
    (constantRegion (aesBase base)).Contains p ∨ ∃ r, (cipherRegion base r).Contains p

def parentScope (linked : LinkedImage) (s : CPU) (packet : ByteList) (capacity : Nat) : BorrowScope where
  shared p := (headerBuffer s).Contains p ∨ (keyBuffer s).Contains p ∨ (packetBuffer s packet).Contains p ∨
    (wrapperCode linked).Contains p ∨ (codeRegion (destination linked .copy)).Contains p ∨ gcmCode (gcmBase linked) p
  exclusive p := (wrapperStack s).Contains p ∨ (messageBuffer s capacity).Contains p

structure ParentEntry (linked : LinkedImage) (s : CPU) (packet : ByteList)
    (header : Header) (key : AES128Key) (capacity : Nat) : Prop where
  pc : s.pc = wrappedAddress linked
  loaded : WrapperLoaded linked (wrappedAddress linked) s.mem
  executable : s.mem.canExec (wrappedAddress linked) extent = true
  gcmLoaded : Crypto.AES128GCMAD.RISCV64.Code (gcmBase linked) s
  hashLoaded : AES128GHASH.RV64.loaded (hashBase (gcmBase linked)) s
  cipherLoaded : CtrCodeLoaded (aesBase (gcmBase linked)) s.mem
  literalsLoaded : CtrLiteralsLoaded (aesBase (gcmBase linked)) s.mem
  gcmExec : s.mem.canExec (gcmBase linked)
    (byteLength Crypto.AES128GCMAD.RISCV64.instructions + 2) = true
  hashExec : s.mem.canExec (hashBase (gcmBase linked))
    (byteLength AES128GHASH.RV64.imageBytes + 2) = true
  cipherExec : ∀ r : CtrRoutine,
    s.mem.canExec (r.address (aesBase (gcmBase linked))) (byteLength r.bytes + 2) = true
  constantAccess : Readable s.mem (constantRegion (aesBase (gcmBase linked)))
  constantAligned : (constantRegion (aesBase (gcmBase linked))).base.toNat % 8 = 2
  matched : MatchingDecode packet.bytes header
  packetLayout : packet.WellFormed
  packetEncoding : EncodedByteList s.mem (packetBuffer s packet).base packet
  aadEncoding : EncodedByteList s.mem ((headerBuffer s).base + 528#64) (associatedList header)
  keyEncoding : ∀ i : Fin 16, s.mem.read8 ((keyBuffer s).base + BitVec.ofNat 64 i.val) = key[i].toBitVec
  nonceEncoding : ∀ i : Fin 12, s.mem.read8 ((headerBuffer s).base + 16#64 + BitVec.ofNat 64 i.val) =
    header.nonce[i].toBitVec
  headerAccess : Readable s.mem (headerBuffer s)
  keyAccess : Readable s.mem (keyBuffer s)
  packetAccess : Readable s.mem (packetBuffer s packet)
  messageAccess : Writable s.mem (messageBuffer s capacity)
  stackAccess : Writable s.mem (wrapperStack s)
  capacityField : (s.mem.read64 (messageBuffer s capacity).base).toNat = capacity
  readableSizeField : 8 ≤ capacity
  aligned : ∀ r ∈ ([10#5, 11#5, 12#5, 13#5] : List Reg), (s.reg r).toNat % 8 = 0
  stackAvailable : 3024 ≤ (s.reg 2).toNat
  stackAligned : (s.reg 2).toNat % 16 = 0
  linkAligned : (s.reg 1).toNat % 2 = 0
  stackMessage : (wrapperStack s).Disjoint (messageBuffer s capacity)
  exclusive : ∀ p, (parentScope linked s packet capacity).exclusive p →
    ¬ (parentScope linked s packet capacity).shared p
  rights : ScopedPermissions (parentScope linked s packet capacity) s.mem

set_option maxRecDepth 100000
theorem wrapper_fits (linked : LinkedImage) : (wrapperCode linked).Valid := by unfold Region.Valid; cases linked <;> decide +kernel

theorem wrapper_aligned (linked : LinkedImage) : (wrappedAddress linked).toNat % 4 = 0 := by
  cases linked <;> decide +kernel

theorem gcm_scope_fits (linked : LinkedImage) :
    (Crypto.AES128GCMAD.RISCV64.wrapperRegion (gcmBase linked)).Valid ∧
    (hashRegion (gcmBase linked)).Valid ∧ (∀ r : CtrRoutine, (cipherRegion (gcmBase linked) r).Valid) := by
  unfold Region.Valid
  cases linked
  all_goals
    refine ⟨by decide +kernel, by decide +kernel, ?_⟩
    intro r
    cases r <;> decide +kernel

theorem stack_geometry (s : CPU) : (saveBuffer s).base = privateStack s ∧
    (sealedBuffer s).base = privateStack s + 112#64 ∧
    stackRegion (privateStack s) 1600 = regionSlice (wrapperStack s) 0 1600 := by
  simp [saveBuffer, sealedBuffer, privateStack, wrapperStack, stackRegion, regionSlice,
    BitVec.sub_eq_add_neg, BitVec.add_assoc]

def copyEntered (linked : LinkedImage) (s : CPU) : CPU := enteredState linked .copy s

structure CopyDeployment (layout : TranslatedMemory) (ordinary : Addr → Prop) (p : Placement)
    (linked : LinkedImage) (s : CPU) (start : RegisterMachine) : Prop where
  physical : ∀ a, ordinary a → p.ordinary a
  child : ∀ ready cpu, VirtualState layout ready (copyEntered linked cpu) →
    SystemRegistersAgree start ready → RAMFrame ordinary start ready →
    cpu.reg 2 = privateStack s → cpu.reg 10 = (sealedBuffer s).base + 24#64 →
    cpu.reg 11 = s.reg 12 + (s.mem.read64 (s.reg 12 + 8#64)) +
      s.mem.read64 (s.reg 10 + 544#64) →
    (cpu.reg 12).toNat ≤ 1280 → 17 ≤ (cpu.reg 12).toNat →
    CopyRegionGrant layout p linked (copyEntered linked cpu) ready

end Discv5.MessageDecrypt.RISCV64
