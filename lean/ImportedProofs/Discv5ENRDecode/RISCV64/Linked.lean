import ImportedProofs.Discv5ENRDecode.RISCV64.Sites

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D
open Discv5.LogDistance.RISCV64 (Site Encoding encodingAt)

def linkedAddress : LinkedImage → BitVec 64
  | .runner => 0x45700
  | .node => 0x414c0

def zeroAddress : LinkedImage → BitVec 64
  | .runner => 0x453a0
  | .node => 0x41160

def parserAddress : LinkedImage → BitVec 64
  | .runner => 0x4eed0
  | .node => 0x4b130

def loadBEAddress : LinkedImage → BitVec 64
  | .runner => 0x45420
  | .node => 0x411e0

def copyAddress : LinkedImage → BitVec 64
  | .runner => 0x45380
  | .node => 0x41140

def decompressAddress : LinkedImage → BitVec 64
  | .runner => 0x4c330
  | .node => 0x48590

def hashAddress : LinkedImage → BitVec 64
  | .runner => 0x45570
  | .node => 0x41330

def headerAddress : LinkedImage → BitVec 64
  | .runner => 0x45460
  | .node => 0x41220

def verifyAddress : LinkedImage → BitVec 64
  | .runner => 0x4d540
  | .node => 0x497a0

def literalAddress (linked : LinkedImage) : BitVec 64 := linkedAddress linked + BitVec.ofNat 64 keyOffset

def siteAt (linked : LinkedImage) (offset : Nat) : Option Site :=
  (sites linked).find? (fun site => site.offset == offset)

def externalCallSites : List Nat :=
  [56, 98, 218, 520, 598, 642, 730, 806, 854, 872, 894, 934, 944, 966, 986]

def callDestination (linked : LinkedImage) (offset : Nat) : BitVec 64 :=
  if offset == 56 then zeroAddress linked else
  if offset == 98 then parserAddress linked else
  if offset == 218 || offset == 598 || offset == 730 then loadBEAddress linked else
  if offset == 520 || offset == 642 || offset == 806 || offset == 894 || offset == 944 then copyAddress linked else
  if offset == 854 then decompressAddress linked else
  if offset == 872 || offset == 966 then hashAddress linked else
  if offset == 934 then headerAddress linked else
  if offset == 986 then verifyAddress linked else
  0

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem siteAt_offset {linked : LinkedImage} {offset : Nat} {site : Site}
    (found : siteAt linked offset = some site) : site.offset = offset := by
  have matched := List.find?_some (p := fun candidate : Site => candidate.offset == offset) found
  exact beq_iff_eq.mp matched

theorem siteAt_member {linked : LinkedImage} {offset : Nat} {site : Site}
    (found : siteAt linked offset = some site) : site ∈ sites linked :=
  List.mem_of_find?_eq_some found

theorem site_encoding {linked : LinkedImage} {site : Site} (inside : site ∈ sites linked) :
    encodingAt (image linked) site.offset = some site.encoding := by
  obtain ⟨i, available, atIndex⟩ := List.getElem_of_mem inside
  have aligned : ((sites linked).map (·.offset)).map (encodingAt (image linked)) =
      ((sites linked).map (·.encoding)).map some := by
    have offsets : (sites linked).map (·.offset) = starts :=
      congrArg Prod.fst (sites_match_image linked)
    have codes : (sites linked).map (·.encoding) = encodings linked :=
      congrArg Prod.snd (sites_match_image linked)
    rw [offsets, codes]
    exact instruction_encodings linked
  have index := congrArg (fun sequence : List (Option Encoding) => sequence[i]?) aligned
  simp only [List.getElem?_map, List.getElem?_eq_getElem available, atIndex, Option.map_some] at index
  exact Option.some.inj index

def CallAt (linked : LinkedImage) (offset : Nat) : Prop :=
  ∃ site : Site, siteAt linked offset = some site ∧ site.encoding.width = 4 ∧
    ∃ immediate : BitVec 21, site.instr = .JAL (immediate, .Regidx 1) ∧
      linkedAddress linked + BitVec.ofNat 64 offset + immediate.signExtend 64 =
        callDestination linked offset

private def checkedCall (linked : LinkedImage) (offset : Nat) : Bool :=
  match siteAt linked offset with
  | some ⟨_, encoding, .JAL (immediate, .Regidx dst), _⟩ =>
    dst == 1 && encoding.width == 4 &&
      (linkedAddress linked + BitVec.ofNat 64 offset + immediate.signExtend 64 ==
        callDestination linked offset)
  | _ => false

private theorem checkedCall_sound {linked : LinkedImage} {offset : Nat}
    (checked : checkedCall linked offset = true) : CallAt linked offset := by
  unfold checkedCall at checked
  split at checked
  next _ encoding immediate dst _ eq =>
    simp only [Bool.and_eq_true, beq_iff_eq] at checked
    exact ⟨_, eq, checked.1.2, immediate, by rw [checked.1.1], checked.2⟩
  next _ => simp at checked

theorem direct_calls (linked : LinkedImage) {offset : Nat} (inside : offset ∈ externalCallSites) :
    CallAt linked offset := by
  have checked : externalCallSites.all (checkedCall linked) = true := by
    cases linked <;> decide +kernel
  exact checkedCall_sound (List.all_eq_true.mp checked _ inside)

end Discv5.ENRDecode.RISCV64
