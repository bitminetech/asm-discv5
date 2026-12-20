import Proofs.Discv5IDVerifyRISCV64HashKeccak
import ImportedProofs.Secp256k1Sign.ProtectionRISCV64
import ImportedProofs.Secp256k1Sign.RecordRoundCoverageRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Baseline (Region)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.Copy.RISCV64 (Placement codeRegion)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 42000
set_option maxHeartbeats 3000000

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
    {initial s t : CPU} {entered m u : RegisterMachine} {x : Input} {kind : Envelope}
    {tick : Nat} {plan : Policy layout p}

open Crypto.Baseline (BorrowScope Authority)
open Discv5.Hash.RISCV64 (wrappedAddress wrapperFrame keccak_hash_within)
open Discv5.IDSign.RISCV64 (Nested hashImage)
open Discv5.Reseed.RISCV64 (nativeObservation nativeCopyObservation)
variable {sk : Vector UInt8 32} {scope : BorrowScope} {authority : Authority}
  {schedule : MemorySchedule scope.protected} {c : Nested (linkedAddress l + relative l .sign)}
attribute [local irreducible] reference signature wire

def HashVisible (layout : TranslatedMemory) (l : LinkLayout) :=
  ∀ i < 102, layout.observed (wrappedAddress (hashImage l) + BitVec.ofNat 64 i)

theorem HashRun.covered {events}
    (h : HashRun layout p l state work x s m plan tick u t events)
    (copy : DigestCopy layout p l work x initial entered) (code : HashVisible layout l) :
    Covered layout events := by
  have grant := copy.image
  have sp : (digestCall l s).reg 2 = (digestTemplate initial work x).reg 2 := by
    have top : (digestCall l s).reg 2 = work - 112 := by rw [← h.top,BitVec.add_sub_cancel]
    rw [top]
    simp (config := {decide := true}) [digestTemplate,CPU.reg,CPU.put]
  have src : (digestCall l s).reg 10 = (digestTemplate initial work x).reg 10 := by
    rw [h.source]
    simp (config := {decide := true}) [digestTemplate,CPU.reg,CPU.put]
  have len : ((digestCall l s).reg 11).toNat = ((digestTemplate initial work x).reg 11).toNat := by
    have width : (digestCall l s).reg 11 = BitVec.ofNat 64 (content x).length := by
      rw [← h.size,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rw [width]
    simp (config := {decide := true}) [digestTemplate,CPU.reg,CPU.put]
  apply keccak_hash_within h.run (show (digestCall l s).reg 13 ≠ 0 from by rw [h.selected]; decide)
  · exact code
  · exact grant.codeObserved
  · change ∀ i < ((digestCall l s).reg 11).toNat, layout.observed ((digestCall l s).reg 10 + BitVec.ofNat 64 i)
    rw [src,len]
    exact fun i hi => grant.sourceObserved _ (offset_in grant.sourceFit hi)
  · change ∀ i < ((digestCall l s).reg 11).toNat,
      layout.observed ((digestCall l s).reg 2 - 448 + 136 + BitVec.ofNat 64 i)
    rw [sp,len]
    exact fun i hi => grant.targetObserved _ (offset_in grant.targetFit hi)

def signAccess (events : List (List Access)) :=
  events.flatten.flatMap nativeObservation

theorem SignRetired.covered {events mem}
    (h : SignRetired layout p l state initial entered x sk mem plan tick m u c schedule events t)
    (boundary : SignBoundary layout p l state initial entered schedule)
    (visible : ∀ a, scope.protected a → layout.observed a) :
    Covered layout (signAccess events ++ wrapperObservations t (statusSites l (t.reg 10))) := by
  obtain ⟨_,_,run,_,_,_,_,status⟩ := h.native
  refine Covered.join ?_ status.within
  have grants := run.protected_access boundary.seen h.run.2.2.2.2
  intro a ha
  obtain ⟨raw,member,actual⟩ := List.mem_flatMap.mp ha
  obtain ⟨step,executed,listed⟩ := List.mem_flatten.mp member
  have bytes := Crypto.HMACSHA256.RISCV64.within_scope (grants step executed raw listed a actual)
  exact fun i hi => visible _ (bytes i hi)

end Discv5.RecordBuild.RISCV64
