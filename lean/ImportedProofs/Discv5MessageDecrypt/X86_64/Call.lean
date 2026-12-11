import ImportedProofs.Discv5MessageDecrypt.X86_64.Code
import X86.Theorems

namespace Discv5.MessageDecrypt.X86_64

open X86

def enterChild (s : Cpu) (destination : Val) : Cpu :=
  {s with
    mem := s.mem.writeSize .q (s.regs.get .rsp - 8) (s.rip + 5#64)
    regs := s.regs.set .rsp (s.regs.get .rsp - 8)
    rip := destination}

private theorem child_fetch_step {base destination : Val} {copyWord gcmWord : UInt32} {s : Cpu} {offset : Nat}
    (site : offset ∈ offsets) (bound : offset + 5 ≤ extent)
    (atCall : s.rip = base + BitVec.ofNat 64 offset) (live : s.ms = none)
    (target : canonical destination = true) (loaded : imageLoaded base s.mem copyWord gcmWord)
    (relocation : decode (image copyWord gcmWord) offset =
      some ⟨.call (.rel (destination - (base + BitVec.ofNat 64 offset + 5#64))), 5⟩) :
    ∃ inst, fetch base copyWord gcmWord s = some inst ∧ step inst s = enterChild s destination := by
  refine ⟨_, fetched_at site bound atCall loaded relocation, ?_⟩
  have resolved : s.rip + 5#64 + (destination - (base + BitVec.ofNat 64 offset + 5#64)) = destination := by
    rw [atCall, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [step_call_rel (len := 5) _ live (by simpa only [resolved] using target)]
  rw [enterChild, resolved]

theorem fetch_copy_step {base copy gcm : Val} {copyWord gcmWord : UInt32} {s : Cpu}
    (relocation : CallRelocation base copy gcm copyWord gcmWord)
    (atCall : s.rip = base + 102#64) (live : s.ms = none)
    (target : canonical copy = true) (loaded : imageLoaded base s.mem copyWord gcmWord) :
    ∃ inst, fetch base copyWord gcmWord s = some inst ∧ step inst s = enterChild s copy := by
  apply child_fetch_step (offset := 102) (by decide) (by decide) atCall live target loaded
  simpa only [BitVec.add_assoc] using relocation.copyTarget

theorem fetch_open_step {base copy gcm : Val} {copyWord gcmWord : UInt32} {s : Cpu}
    (relocation : CallRelocation base copy gcm copyWord gcmWord)
    (atCall : s.rip = base + 127#64) (live : s.ms = none)
    (target : canonical gcm = true) (loaded : imageLoaded base s.mem copyWord gcmWord) :
    ∃ inst, fetch base copyWord gcmWord s = some inst ∧ step inst s = enterChild s gcm := by
  apply child_fetch_step (offset := 127) (by decide) (by decide) atCall live target loaded
  simpa only [BitVec.add_assoc] using relocation.gcmTarget

end Discv5.MessageDecrypt.X86_64
