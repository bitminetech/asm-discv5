import ImportedProofs.Discv5HashX86_64.Setup

namespace Discv5.Hash.X86_64

open X86

def selector (s : Cpu) : Val := s.regs.get .rbp
def callOffset (s : Cpu) : Nat := if selector s = 0#64 then 69 else 76
def resumeOffset (s : Cpu) : Nat := callOffset s + 5
def digestTarget (s : Cpu) (sha keccak : Val) : Val := if selector s = 0#64 then sha else keccak

def childState (base : Val) (s : Cpu) (sha keccak : Val) : Cpu :=
  {s with regs := s.regs.set .rsp (s.regs.get .rsp - 8)
          mem := s.mem.writeSize .q (s.regs.get .rsp - 8) (base + BitVec.ofNat 64 (resumeOffset s))
          rip := digestTarget s sha keccak}

theorem fetched_digest_entry (base sha keccak : Val) (shaWord keccakWord : UInt32) (s : Cpu)
    (live : s.ms = none) (atCall : s.rip = base + BitVec.ofNat 64 (callOffset s))
    (canonicalTarget : canonical (digestTarget s sha keccak) = true)
    (relocation : CallRelocation base sha keccak shaWord keccakWord)
    (loaded : imageLoaded base s.mem shaWord keccakWord) :
    ∃ i, fetch base s = some i ∧ X86.step i s = childState base s sha keccak := by
  have site : callOffset s ∈ offsets ∧ callOffset s < extent := by
    by_cases choice : selector s = 0#64
    · simp [callOffset, choice, extent, offsets]
    · simp [callOffset, choice, extent, offsets]
  have edge : decode (image shaWord keccakWord) (callOffset s) =
      some ⟨.call (.rel (digestTarget s sha keccak - (base + BitVec.ofNat 64 (resumeOffset s)))), 5⟩ := by
    by_cases choice : selector s = 0#64
    · simpa only [callOffset, resumeOffset, digestTarget, if_pos choice] using relocation.shaCall
    · simpa only [callOffset, resumeOffset, digestTarget, if_neg choice] using relocation.keccakCall
  refine ⟨_, (fetched_at site.1 site.2 atCall loaded).trans edge, ?_⟩
  have resume : s.rip + 5#64 = base + BitVec.ofNat 64 (resumeOffset s) := by
    rw [atCall, BitVec.add_assoc]
    exact congrArg (base + ·) (BitVec.ofNat_add _ _).symm
  have target : base + BitVec.ofNat 64 (resumeOffset s) +
      (digestTarget s sha keccak - (base + BitVec.ofNat 64 (resumeOffset s))) = digestTarget s sha keccak := by
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  simp [X86.step, Cpu.stopped, live, Cpu.push, Cpu.writeMem, Cpu.setReg, Cpu.setRip,
    Size.bytes, Value.writeView, childState]
  simp only [resume, target, canonicalTarget, if_true]

end Discv5.Hash.X86_64
