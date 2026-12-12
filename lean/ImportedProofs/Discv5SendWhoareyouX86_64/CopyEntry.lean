import ImportedProofs.Discv5SendWhoareyouX86_64.Entry

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline Crypto.X86_64
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.ARM64.Imported (address_reconstruct caller_region_contains_offset)
open Crypto.Poly1305.X86_64 (Readable Writable)

def Program.copyGrants (a : Authority) : Discv5.Copy.X86_64.Grants :=
  ⟨a.executable, Readable a, Writable a⟩

theorem call_write_footprint {original current : Cpu} (stack : StackLoan original)
    (sp : current.regs.rsp = original.regs.rsp - 56#64) (target x : Val)
    (outside : ¬(regionSlice (privateStack original) 1424 8).Contains x) :
    (called current target).mem.read x = current.mem.read x := by
  apply call_stack_frame
  by_contra! offset
  have regionValid := regionSlice_valid (privateStack original) 1424 8
    (private_stack_valid stack) (by change 1432 ≤ 1488; decide)
  have point := caller_region_contains_offset (regionSlice (privateStack original) 1424 8)
    regionValid _ offset
  have base : (regionSlice (privateStack original) 1424 8).base = current.regs.get .rsp - 8#64 := by
    change original.regs.rsp - 1488#64 + BitVec.ofNat 64 1424 = current.regs.rsp - 8#64
    simp [sp, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [base, address_reconstruct] at point
  exact outside point

theorem Entry.called_images {p : Program} {a : Authority} {actual : Nat} {s current : Cpu}
    {challenge : Challenge} (entry : Entry p a actual s challenge) (images : Images p current)
    (sp : current.regs.rsp = s.regs.rsp - 56#64) (target : Val) : Images p (called current target) := by
  apply entry.images_of_frame images
  intro x shared
  apply call_write_footprint entry.stack sp
  intro hit
  exact entry.noAlias x shared (.inl (regionSlice_inside _ _ _ (private_stack_valid entry.stack)
    (by change 1432 ≤ 1488; decide) x hit))

theorem Entry.copy_ready {p : Program} {a : Authority} {actual : Nat} {s before : Cpu}
    {challenge : Challenge} {branch : Callee} (entry : Entry p a actual s challenge)
    (kind : CopyBranch branch)
    (call : CallEntry branch p.base p.copy p.ctr p.send p.words before)
    (layout : CopyLayout s (called before p.copy) branch)
    (images : Images p (called before p.copy)) (forward : before.flags.df = false) :
    Discv5.Copy.X86_64.Entry (Program.copyGrants a) (called before p.copy) := by
  have target : branch.destination p.copy p.ctr p.send = p.copy := by
    rcases kind with rfl | rfl | rfl <;> rfl
  have back : Discv5.Copy.X86_64.continuation (called before p.copy) = branch.resume p.base := by
    have h := call.continuation
    rw [target] at h
    exact h
  have atResume := entry.callsite_bytes branch
  have codeApart : (Discv5.Copy.X86_64.code (called before p.copy)).Disjoint
      (discv5Region (scratchRegion s)) := by
    intro q inCode inScratch
    exact entry.noAlias q (.inr (.inl inCode)) (.inr (.inl inScratch))
  apply copy_entry kind (Program.copyGrants a) entry.stack entry.scratch entry.challenge.valid
    entry.slotScratch entry.stackScratch codeApart layout.src layout.dst layout.stack
    images.copy call.live forward entry.copyCode
  · rw [back]
    exact entry.code _ (.inl atResume)
  · rw [back]
    rcases kind with rfl | rfl | rfl
    · exact entry.childReturnOutside .copyHeader
    · exact entry.childReturnOutside .copyIV
    · exact entry.childReturnOutside .copyMasked
  · rw [back]
    exact entry.callerExecutable _ atResume
  · exact entry.copyExecutable
  · exact fun q hit => entry.readable q (.inl (.inr (.inr (.inr (.inr (.inr (.inl hit)))))))
  · exact fun q hit => entry.readable q (.inr (.inr (.inl hit)))
  · exact fun q hit => entry.readable q (.inr (.inl hit))
  · exact fun q hit => entry.writable q (.inr (.inl hit))

end Discv5.SendWhoareyou.X86_64
