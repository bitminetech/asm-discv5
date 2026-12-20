import ImportedProofs.Secp256k1Sign.RecordDigestPositionRISCV64
import Proofs.Discv5IDVerifyRISCV64HashCopyLoader

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (Region Authority)
open Crypto.HMACSHA256 (stackRegion stackRegion_aligned regionSlice regionSlice_valid
  regionSlice_inside regionSlices_disjoint)
open Crypto.Keccak256.RISCV64 (callMemory frameBase)
open Discv5.Hash.RISCV64 (LinkedImage wrapperStack wrapperFrame wrappedAddress wrapperText
  destination loanBefore loan_regs hashMessage message_valid keccakFootprintFor OuterRaw KeccakAccess)
open Discv5.IDSign.RISCV64 (hashImage)
open Discv5.IDVerify.RISCV64 (hashLayout hashCallView hashCallMemory_octet)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerPlatform VirtualState)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxHeartbeats 3800000
set_option maxRecDepth 46000

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
    {initial s t : CPU} {entered m : RegisterMachine} {x : Input} {a : Authority}

def keccakStack (work : Addr) := regionSlice (stackRegion work 2224) 1232 432
def keccakInput (work : Addr) := regionSlice (stackRegion work 2224) 1776 328
def digestFrame (work : Addr) := regionSlice (stackRegion work 2224) 1664 448
def keccakCode (l : LinkLayout) : Region := ⟨destination (hashImage l) .keccak,0x620⟩

def keccakMemory (l : LinkLayout) (work : Addr) : Crypto.Keccak256.CallMemory :=
  ⟨keccakInput work,messageRegion work,keccakStack work,keccakCode l⟩

theorem DigestPosition.frame (h : DigestPosition l work x s) :
    wrapperFrame s = work - 560#64 := by
  rw [wrapperFrame,h.top]
  bv_omega

theorem DigestPosition.wrapper (h : DigestPosition l work x s) :
    wrapperStack s = digestFrame work := by
  rw [wrapperStack,h.frame,digestFrame,regionSlice,stackRegion]
  congr 1
  bv_omega

theorem DigestPosition.memory (h : DigestPosition l work x s) :
    callMemory (destination (hashImage l) .keccak) (loanBefore (hashImage l) .keccak s) 328 =
      keccakMemory l work := by
  obtain ⟨stack,src,dst,_⟩ := loan_regs (hashImage l) .keccak s
  have stack' : (loanBefore (hashImage l) .keccak s).reg 2#5 = wrapperFrame s := stack
  have src' : (loanBefore (hashImage l) .keccak s).reg 10#5 = wrapperFrame s + 112#64 := src
  have dst' : (loanBefore (hashImage l) .keccak s).reg 11#5 = s.reg 12 := dst
  have source : wrapperFrame s + 112#64 = (keccakInput work).base := by
    rw [h.frame];simp only [keccakInput,regionSlice,stackRegion];bv_omega
  have bottom : wrapperFrame s + 0xfffffffffffffe50#64 = (keccakStack work).base := by
    rw [h.frame];simp only [keccakStack,regionSlice,stackRegion];bv_omega
  simp only [callMemory,frameBase,src',dst',stack',source,bottom,h.dst]
  rfl

structure KeccakRegions (l : LinkLayout) (work : Addr) (a : Authority) : Prop where
  valid : (keccakCode l).Valid
  clear : ∀ q, (keccakCode l).Contains q → ¬storage work 2224 0 q
  wrapper : ∀ q, (wrapperText (hashImage l)).Contains q → ¬storage work 2224 0 q
  input : ∀ q, (keccakInput work).Contains q → a.readable q
  read : ∀ q, (keccakStack work).Contains q → a.readable q
  code : ∀ q, (keccakCode l).Contains q → a.readable q
  stack : ∀ q, (keccakStack work).Contains q → a.writable q
  digest : ∀ q, (messageRegion work).Contains q → a.writable q

variable (room : SignSpace state work 2224)

include room in
theorem keccak_stack_inside : ∀ q, (keccakStack work).Contains q → (stackRegion work 2224).Contains q :=
  regionSlice_inside _ 1232 432 room.valid (by change 1232 + 432 ≤ 2224;decide)

include room in
theorem message_stored (q : Addr) (hit : (messageRegion work).Contains q) : storage work 2224 0 q :=
  .inr (contains_offset (room.message_inside q hit))

include room in
theorem KeccakRegions.valid_call (assets : KeccakRegions l work a) (pos : DigestPosition l work x s) :
    (keccakMemory l work).Valid (hashMessage s) a := by
  have fit : (s.reg 11).toNat ≤ 304 := by rw [pos.size];exact content_length pos.fits
  have enough := room.available
  have inputAlign : (keccakInput work).base.toNat % 8 = 0 := by
    have eq : (keccakInput work).base = (stackRegion work 448).base := by
      simp only [keccakInput,regionSlice,stackRegion];bv_omega
    rw [eq]
    have aligned := stackRegion_aligned work 448 room.aligned (by decide) (by omega)
    omega
  refine ⟨message_valid s fit,by change 328 < 2^64;decide,by change 328 ≤ 328;decide,
    regionSlice_valid _ 1776 328 room.valid (by change 1776 + 328 ≤ 2224;decide),
    room.message_valid,regionSlice_valid _ 1232 432 room.valid (by change 1232 + 432 ≤ 2224;decide),
    assets.valid,inputAlign,room.aligned_buffers.1,?_,?_,?_,?_,?_,
    assets.input,assets.read,assets.code,assets.stack,assets.digest⟩
  · exact fun q hit => room.lower_message _ ⟨regionSlice_inside _ 1776 328 room.valid
      (by change 1776 + 328 ≤ 2224;decide) _ hit.2,hit.1⟩
  · exact fun q hit => room.lower_message _ ⟨keccak_stack_inside room q hit.2,hit.1⟩
  · exact fun q hit => assets.clear _ hit.2 (message_stored room q hit.1)
  · exact regionSlices_disjoint _ 1232 432 1776 328 room.valid (by decide) (by change 1776 + 328 ≤ 2224;decide)
  · exact fun q hit => assets.clear _ hit.2 (.inl (keccak_stack_inside room q hit.1))

include room in
theorem KeccakRegions.outer (assets : KeccakRegions l work a) (pos : DigestPosition l work x s) :
    OuterRaw (hashImage l) s (keccakFootprintFor (destination (hashImage l) .keccak)
      (loanBefore (hashImage l) .keccak s)) := by
  unfold keccakFootprintFor
  rw [pos.memory]
  constructor
  · exact fun q hit => assets.wrapper _ hit.1 (.inl (keccak_stack_inside room q hit.2))
  · exact fun q hit => assets.wrapper _ hit.1 (message_stored room q hit.2)
  · rw [pos.wrapper]
    exact fun q hit => regionSlices_disjoint _ 1232 432 1664 448 room.valid
      (by decide) (by change 1664 + 448 ≤ 2224;decide) q hit.symm
  · exact fun q hit => room.lower_message q ⟨pos.inside room q (.inl hit.1),hit.2⟩

end Discv5.RecordBuild.RISCV64
