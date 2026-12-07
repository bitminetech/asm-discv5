import Proofs.Discv5ShellEndpointX86_64Contract

namespace Discv5.ShellEndpoint.X86_64

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr.X86_64 (readN_from)

/-- The portable endpoint contains the UDP port and address. Both normalize
from the first 24 native octets. The IPv6 scope ID and subsequent bytes can
vary independently of this projection. -/
theorem fields_agree {profile : Profile} {s u : Cpu} (address : input s = input u)
    (readable : ∀ i < 24, s.mem.read (input s + BitVec.ofNat 64 i) =
      u.mem.read (input u + BitVec.ofNat 64 i)) :
    fields profile s = fields profile u := by
  have word (off : Nat) (size : Size) (fit : off + size.bytes ≤ 24) :
      s.mem.readSize size (input s + BitVec.ofNat 64 off) =
        u.mem.readSize size (input u + BitVec.ofNat 64 off) := by
    unfold Mem.readSize
    rw [← address]
    apply readN_from
    intro i bound
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have a := readable (off+i) (by omega)
    rwa [← address] at a
  have w0 : s.mem.readSize .w (input s) = u.mem.readSize .w (input u) := by
    have h := word 0 .w (by decide)
    simpa only [BitVec.add_zero] using h
  have familySame : family profile s = family profile u := by
    unfold family
    split
    · exact word 1 .b (by decide)
    · exact w0
  have tagSame : familyTag profile s = familyTag profile u := by
    unfold familyTag
    rw [familySame]
  simp only [fields, tagSame, readable 2 (by decide), readable 3 (by decide),
    word 4 .d (by decide), word 8 .q (by decide), word 16 .q (by decide)]

theorem scope_independent {profile : Profile} {g : Grants} {s u a b : Cpu} {left right : List Access}
    (first : Entry profile g s) (second : Entry profile g u) (address : input s = input u)
    (readable : ∀ i < 24, s.mem.read (input s + BitVec.ofNat 64 i) =
      u.mem.read (input u + BitVec.ofNat 64 i))
    (one : Completed profile s.rip (continuation s) s left a)
    (two : Completed profile u.rip (continuation u) u right b) :
    a.regs.rax = b.regs.rax ∧ readEndpoint a.mem (output s) = readEndpoint b.mem (output u) := by
  have x := reference_match (complete first one)
  have y := reference_match (complete second two)
  unfold Result at x y
  rw [fields_agree (profile := profile) address readable] at x
  exact ⟨x.1.trans y.1.symm, x.2.trans y.2.symm⟩

end Discv5.ShellEndpoint.X86_64
