import Proofs.Discv5ShellSendRISCV64LinuxGrants

namespace Discv5.ShellSend.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc link)

def endpointAddress (initial : Machine) : Address := actionAddress initial + 16#64
def sockaddrAddress (initial : Machine) : Address := (frame initial).base + 64#64

theorem subregion {region : Region} (valid : region.Valid) {offset size : Nat}
    (positive : 0 < size) (fit : offset + size ≤ region.size) :
    let child : Region := ⟨region.base + BitVec.ofNat 64 offset, size⟩
    child.Valid ∧ ∀ a, child.Contains a → region.Contains a := by
  have bounds : region.base.toNat + region.size ≤ 2^64 := valid
  have base : (region.base + BitVec.ofNat 64 offset).toNat = region.base.toNat + offset := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show offset < 2^64 by omega),
      Nat.mod_eq_of_lt (show region.base.toNat + offset < 2^64 by omega)]
  refine ⟨?_, ?_⟩
  · change (region.base + BitVec.ofNat 64 offset).toNat + size ≤ 2^64
    omega
  · intro a inside
    change (region.base + BitVec.ofNat 64 offset).toNat ≤ a.toNat ∧
      a.toNat < (region.base + BitVec.ofNat 64 offset).toNat + size at inside
    change region.base.toNat ≤ a.toNat ∧ a.toNat < region.base.toNat + region.size
    omega

theorem endpointRegion {place : Placement} {table : DescriptorTable} {socket : Socket}
    {endpoint : Discv5.ShellSockaddr.UDPEndpoint} {payload : List UInt8}
    {initial : Machine} (entry : Entry place table socket (.send endpoint payload) initial) :
    let child := Discv5.ShellSockaddr.RISCV64.Linux.input (endpointAddress initial)
    child.Valid ∧ ∀ a, child.Contains a → (actionStorage initial (.send endpoint payload)).Contains a := by
  have member : actionStorage initial (.send endpoint payload) ∈
      scratch initial ++ immutable initial (.send endpoint payload) := by simp [immutable]
  exact subregion (entry.valid _ member) (offset := 16) (size := 32) (by decide)
    (show 48 ≤ 56 + payload.length by omega)

theorem sockaddrRegion {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial : Machine} (entry : Entry place table socket action initial) :
    let child := Discv5.ShellSockaddr.RISCV64.Linux.output (sockaddrAddress initial)
    child.Valid ∧ ∀ a, child.Contains a → (frame initial).Contains a := by
  have member : frame initial ∈ scratch initial ++ immutable initial action := by simp [scratch]
  exact subregion (entry.valid _ member) (offset := 64) (size := 32) (by decide) (by
    change 96 ≤ 192
    decide)

theorem childTextAligned {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial : Machine} (entry : Entry place table socket action initial) :
    (childBase (pc initial)).toNat % 4 = 0 := by
  have lower : 720#64 ≤ pc initial := entry.baseLower
  have aligned := entry.codeAlignment
  unfold childBase
  rw [BitVec.toNat_sub_of_le lower]
  change ((pc initial).toNat - 720) % 4 = 0
  omega

theorem childReturnValid {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial : Machine} (entry : Entry place table socket action initial) :
    (code (pc initial)).Contains (childReturn (pc initial)) ∧
    ¬(childCode initial).Contains (childReturn (pc initial)) := by
  have callerValid := entry.valid (code (pc initial)) (by simp [immutable])
  have lower : 720#64 ≤ pc initial := entry.baseLower
  have size : (pc initial).toNat + 132 ≤ 2^64 := callerValid
  have lowerNat := entry.baseLower
  have address : (childReturn (pc initial)).toNat = (pc initial).toNat + 62 := by
    unfold childReturn
    rw [BitVec.toNat_add]
    change ((pc initial).toNat + 62) % 2^64 = (pc initial).toNat + 62
    exact Nat.mod_eq_of_lt (by omega)
  have childAddress : (childBase (pc initial)).toNat = (pc initial).toNat - 720 := by
    unfold childBase
    rw [BitVec.toNat_sub_of_le lower]
    rfl
  refine ⟨offset_in_region callerValid (i := 62) (show 62 < 132 by decide), ?_⟩
  intro inside
  change (childBase (pc initial)).toNat ≤ (childReturn (pc initial)).toNat ∧
    (childReturn (pc initial)).toNat < (childBase (pc initial)).toNat + 144 at inside
  omega

theorem endpointAligned {place : Placement} {table : DescriptorTable} {socket : Socket}
    {endpoint : Discv5.ShellSockaddr.UDPEndpoint} {payload : List UInt8}
    {initial : Machine} (entry : Entry place table socket (.send endpoint payload) initial) :
    (endpointAddress initial).toNat % 8 = 0 := by
  let region := actionStorage initial (.send endpoint payload)
  have valid := entry.valid region (by simp [region, immutable])
  have aligned := entry.loanAlignment region (by simp [region])
  exact wordAligned valid (offset := 16) (show 24 ≤ 56 + payload.length by omega) aligned (by decide)

theorem sockaddrAligned {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial : Machine} (entry : Entry place table socket action initial) :
    (sockaddrAddress initial).toNat % 8 = 0 := by
  have valid := entry.valid (frame initial) (by simp [scratch])
  exact wordAligned valid (offset := 64) (show 72 ≤ 192 by decide) (frameAligned entry) (by decide)

theorem childStackAligned {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial : Machine} (entry : Entry place table socket action initial) :
    (frame initial).base.toNat % 16 = 0 := by
  change (Discv5.ShellNow.LinuxRISCV64.sp initial - 192#64).toNat % 16 = 0
  have lower : 192#64 ≤ Discv5.ShellNow.LinuxRISCV64.sp initial := entry.stackLower
  have aligned := entry.stackAlignment
  rw [BitVec.toNat_sub_of_le lower]
  change ((Discv5.ShellNow.LinuxRISCV64.sp initial).toNat - 192) % 16 = 0
  omega

end Discv5.ShellSend.RISCV64.Linux
