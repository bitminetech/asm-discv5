import Proofs.Discv5ShellReceiveMacOSImports
import Proofs.Discv5ShellReceiveMacOSArm64PeerFrame

namespace Discv5.ShellReceive.MacOS.ARM64
open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports

def stubPath (delta entryOffset : Address) : List Instr :=
  [.adr true (.gpr 16) delta,
   .ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) entryOffset),
   .br (.gpr 16)]

theorem stub_encoding {i : Image (BitVec 32)} (member : i ∈ armImages) :
    ∃ delta off, i.trampolineCode.map decode = (stubPath delta off).map some ∧
      page i.trampoline + delta + off = i.lazyPointer := by
  have checked := List.all_eq_true.mp arm_trampolines _ member
  unfold armStubCheck at checked
  split at checked
  · rename_i rd delta rt rn off target sequence
    have ⟨one, two, three, four, ptr⟩ := of_decide_eq_true checked
    subst rd
    subst rt
    subst rn
    subst target
    exact ⟨delta, off, sequence, ptr⟩
  · cases checked

theorem slide_page (link slide : Address) (aligned : slide &&& 0xfff#64 = 0#64) :
    page (link + slide) = page link + slide := by
  have truncatePage (a : Address) : (page a).toNat = (a.toNat / 4096) * 4096 := by
    unfold page
    rw [BitVec.toNat_and]
    change a.toNat &&& 18446744073709547520 = _
    have low : (a.toNat &&& 18446744073709547520) % 4096 = 0 := by
      change (a.toNat &&& 18446744073709547520) % 2^12 = 0
      rw [Nat.and_mod_two_pow]
      change (a.toNat % 4096) &&& 0 = 0
      simp
    have high : (a.toNat &&& 18446744073709547520) / 4096 = a.toNat / 4096 := by
      change (a.toNat &&& 18446744073709547520) / 2^12 = a.toNat / 4096
      rw [Nat.and_div_two_pow]
      change (a.toNat / 4096) &&& (2^52 - 1) = a.toNat / 4096
      exact Nat.and_two_pow_sub_one_of_lt_two_pow (by have bound := a.isLt; omega)
    have ident := Nat.mod_add_div (a.toNat &&& 18446744073709547520) 4096
    omega
  have alignedNat : slide.toNat % 4096 = 0 := by
    have value := congrArg BitVec.toNat aligned
    rw [BitVec.toNat_and] at value
    change slide.toNat &&& (2^12 - 1) = 0 at value
    rwa [Nat.and_two_pow_sub_one_eq_mod] at value
  apply BitVec.eq_of_toNat_eq
  rw [truncatePage, BitVec.toNat_add, BitVec.toNat_add, truncatePage]
  have p := Nat.mod_add_div link.toNat 4096
  have q := Nat.mod_add_div slide.toNat 4096
  have fit := Nat.mod_lt link.toNat (by decide : 0 < 4096)
  change ((link.toNat + slide.toNat) % 18446744073709551616) / 4096 * 4096 =
    (link.toNat / 4096 * 4096 + slide.toNat) % 18446744073709551616
  omega

theorem stub_execution (p : Program) (s : State) (delta offset destination : Address)
    (readable : s.mem.canRead (page s.pc + delta + offset) 8 = true)
    (pointer : s.mem.read64 (page s.pc + delta + offset) = destination) :
    (stubPath delta offset).foldl (fun state ins => p.evalInst ins state) s =
      (s.writeReg64 (.gpr 16) destination).setPC destination := by
  dsimp only [stubPath, List.foldl_cons, List.foldl_nil]
  let prep := (s.writeReg64 (.gpr 16) (page s.pc + delta)).advancePC
  have first : p.evalInst (.adr true (.gpr 16) delta) s = prep := rfl
  rw [first]
  have ready : prep.mem.canRead (prep.readReg64 (.gpr 16) + offset) 8 = true := readable
  have reg : prep.mem.read64 (prep.readReg64 (.gpr 16) + offset) = destination := pointer
  have second : p.evalInst (.ldr .W64 .X64 false (.gpr 16)
      (.Offset (.gpr 16) offset)) prep =
      (prep.writeReg64 (.gpr 16) destination).advancePC := by
    change (if !(prep.mem.canRead (prep.readReg64 (.gpr 16) + offset) 8) then _ else _) = _
    rw [ready]
    simp only [Bool.not_true, Bool.false_eq_true, if_false, Memory.readSized, State.writeReg]
    rw [reg]
  rw [second]
  change ((prep.writeReg64 (.gpr 16) destination).advancePC).setPC destination = _
  simp [prep, State.writeReg64, State.advancePC, State.setPC, RegFile.write]
  funext i
  by_cases hi : i = 16#5 <;> simp [hi]

theorem stub_resolves_at_slide (p : Program) (s : State) (i : Image (BitVec 32))
    (inImage : i ∈ armImages) (slide destination : Address)
    (pc : s.pc = i.trampoline + slide) (aligned : slide &&& 0xfff#64 = 0#64)
    (readable : s.mem.canRead (i.lazyPointer + slide) 8 = true)
    (pointer : s.mem.read64 (i.lazyPointer + slide) = destination) :
    ∃ path : List Instr, i.trampolineCode.map decode = path.map some ∧
      path.foldl (fun state ins => p.evalInst ins state) s =
        (s.writeReg64 (.gpr 16) destination).setPC destination := by
  obtain ⟨delta, off, decoded, packed⟩ := stub_encoding inImage
  refine ⟨stubPath delta off, decoded, ?_⟩
  have slot : page s.pc + delta + off = i.lazyPointer + slide := by
    rw [pc, slide_page _ _ aligned, ← packed]
    ac_rfl
  exact stub_execution p s delta off destination (slot ▸ readable) (slot ▸ pointer)

end Discv5.ShellReceive.MacOS.ARM64
