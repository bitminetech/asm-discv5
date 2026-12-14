import ImportedProofs.Discv5ChallengeNew.RISCV64.RandomStack

namespace Discv5.ChallengeNew.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (sameExec run_eager)
open Discv5.Random.RISCV64 (shaAddress SHARegionGrant entered entry_registers wholeFrame
  entered_frame permission_canRead permission_canWrite)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.AES128GCMAD.RISCV64 (Readable)
open Discv5.MessageDecrypt.RISCV64 (childView child_byte child_readable child_executable child_code_readonly)

structure RandomSHAImage (linked : LinkedImage) (s : CPU) : Prop where
  loaded : ImageLoaded (shaAddress linked) s.mem
  executable : s.mem.canExec (shaAddress linked) codeEnd = true
  trailing : s.mem.canExec (shaAddress linked + BitVec.ofNat 64 codeEnd) 2 = true
  readOnly : ImageReadOnly (shaAddress linked) s.mem

theorem random_sha_fits (linked : LinkedImage) : (callerImage (shaAddress linked)).Valid := by
  change (shaAddress linked).toNat + Crypto.RISCV64.image.size ≤ 2^64
  cases linked <;> decide +kernel

theorem random_sha_code_loan {linked : LinkedImage} {initial : CPU} {a : Addr}
    (inside : (callerImage (shaAddress linked)).Contains a) : InLoans (readLoans linked initial) a :=
  ⟨⟨shaAddress linked, Crypto.RISCV64.image.size⟩, by simp [readLoans, codeLoans], inside⟩

theorem random_sha_granted {layout ordinary p linked initial machine current}
    (entry : Entry layout ordinary p linked initial machine)
    (resources : StageResources linked initial current)
    (sp : current.reg 2 = frame initial) (code : RandomSHAImage linked initial) :
    SHARegionGrant linked (entered linked (childView (randomScope linked initial current) current)) := by
  let child := childView (randomScope linked initial current) current
  let opened := entered linked child
  let text := callerImage (shaAddress linked)
  have sameStack : (entered linked current).reg 2 = opened.reg 2 :=
    (entry_registers linked current).1.trans (entry_registers linked child).1.symm
  have ⟨_, bottom, top, aligned⟩ := random_stack_positions entry.stackDepth entry.stackAligned
    (show child.reg 2 = frame initial from sp)
  have openedSP : opened.reg 2 = Discv5.Reseed.RISCV64.frame child := (entry_registers linked child).1
  rw [← openedSP] at bottom top aligned
  have stack : wholeFrame (entered linked current) = wholeFrame opened := by unfold wholeFrame; rw [sameStack]
  have loan := random_stack_permissions entry resources sp
  have perms : Discv5.Reseed.RISCV64.SamePermission child opened := run_keeps_permissions _ _
  have eager : Discv5.Reseed.RISCV64.KeepsEager child.mem opened.mem := run_eager _ _
  have textFits := random_sha_fits linked
  have outside (a : Addr) (here : text.Contains a) : ¬(wholeFrame opened).Contains a := by
    intro inside
    have full := random_stack_loan (linked := linked) entry.stackDepth sp a (stack.symm ▸ inside)
    exact entry.separated a ⟨wholeStack initial, by simp [writeLoans], full⟩ (random_sha_code_loan here)
  have textAt (j : Nat) (within : j < Crypto.RISCV64.image.size) :
      text.Contains (shaAddress linked + BitVec.ofNat 64 j) :=
    caller_region_contains_offset text textFits j within
  have readable : Readable current.mem text := by
    refine ⟨textFits, ?_⟩
    intro a here
    exact permission_canRead resources.permits resources.eager a 1
      (entry.canRead a (by
        obtain ⟨r, member, atRegion⟩ := random_sha_code_loan (initial := initial) here
        exact ⟨r, List.mem_append_left _ member, atRegion⟩))
  have childText : Readable child.mem text :=
    child_readable readable (fun _ here => Or.inl (random_sha_code_loan here))
  have extent : codeEnd + 2 ≤ Crypto.RISCV64.image.size := by decide +kernel
  refine ⟨bottom, top, aligned, fun a h => outside a h.2 h.1, ?_, ?_, textFits, ?_, ?_, ?_, ?_, ?_⟩
  · intro a inside
    exact permission_canRead perms eager _ _
      (loan.toReadable.bytes a (stack.symm ▸ inside))
  · intro a inside
    exact (permission_canWrite perms _ _).trans (loan.writes a (stack.symm ▸ inside))
  · intro j within
    have keep := entered_frame (linked := linked) (s := child) bottom top _
      (outside _ (textAt j within))
    exact keep.trans ((child_byte _ _ _).trans ((resources.readOnly _ (random_sha_code_loan (textAt j within))).trans
      (code.loaded j within)))
  · apply permission_canRead perms eager
    exact read_span _ _ _ (fun i within => childText.bytes _ (textAt i within))
  · apply (sameExec perms _ _).trans
    exact child_executable ((sameExec resources.permits _ _).trans code.executable)
      (fun i within => Or.inl (random_sha_code_loan (textAt i (by omega))))
  · intro j within
    change (((opened.mem.perm _).w) && !(opened.mem.perm _).x) = false
    rw [← perms]
    apply child_code_readonly _ (Or.inl (random_sha_code_loan (textAt j within)))
    rw [← resources.permits]
    exact code.readOnly j within
  · apply (sameExec perms _ _).trans
    apply child_executable ((sameExec resources.permits _ _).trans code.trailing)
    intro i within
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Or.inl (random_sha_code_loan (textAt _ (by omega)))

end Discv5.ChallengeNew.RISCV64
