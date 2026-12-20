import ImportedProofs.Discv5HashX86_64.Dispatch
import Proofs.Keccak256.X86Equal

namespace Discv5.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.Keccak256.X86_64
open Crypto.X86_64 (Event Environment ReportedAccess)

def keccakEntry (wrapper keccak : Val) (s : Cpu) : Cpu :=
  {s with regs := s.regs.set .rsp (s.regs.get .rsp - 8)
          mem := s.mem.writeSize .q (s.regs.get .rsp - 8) (wrapper + 81)
          rip := keccak}

theorem keccak_child_state (wrapper sha keccak : Val) (s : Cpu)
    (select : selector s ≠ 0#64) : childState wrapper s sha keccak = keccakEntry wrapper keccak s := by
  simp [childState, keccakEntry, digestTarget, resumeOffset, callOffset, select]

theorem linked_keccak (wrapper sha keccak : Val) (shaWord keccakWord : UInt32) (s : Cpu)
    (live : s.ms = none) (atCall : s.rip = wrapper + 76)
    (select : selector s ≠ 0#64) (target : canonical keccak = true)
    (relocation : CallRelocation wrapper sha keccak shaWord keccakWord)
    (loaded : imageLoaded wrapper s.mem shaWord keccakWord)
    (message : Crypto.Reference.ByteList) (extent : Nat) (authority : Authority)
    (entry : MemoryEntry keccak (keccakEntry wrapper keccak s) message extent authority)
    (env : Environment (callMemory keccak (keccakEntry wrapper keccak s) extent).scope) :
    let call : Invocation keccak := ⟨keccakEntry wrapper keccak s, message, extent, authority, entry⟩
    ∃ (i : Instr) (out : Cpu) (events : List Event),
      fetch wrapper s = some i ∧ step i s = call.cpu ∧
      ScheduledExecution keccak call.authority env 0 call.cpu events out ∧
      events.length ≤ call.bound ∧ Result call out ∧
      ∀ e ∈ events, CallAccess call.memory.scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  let call : Invocation keccak := ⟨keccakEntry wrapper keccak s, message, extent, authority, entry⟩
  have atSelected : s.rip = wrapper + BitVec.ofNat 64 (callOffset s) := by
    simpa only [callOffset, if_neg select] using atCall
  have targetSelected : canonical (digestTarget s sha keccak) = true := by
    simpa only [digestTarget, if_neg select] using target
  obtain ⟨i, fetched, transition⟩ :=
    fetched_digest_entry wrapper sha keccak shaWord keccakWord s live atSelected targetSelected relocation loaded
  rw [keccak_child_state wrapper sha keccak s select] at transition
  have checked : Crypto.HMACSHA256.BorrowedNative.Complete specification := keccak256.equal.referenceAndSafety
  obtain ⟨out, events, run, bound, result, access⟩ := checked call env
  exact ⟨i, out, events, fetched, transition, run.1, bound, result, fun e hit => access e hit _ (by simp [specification])⟩

end Discv5.Hash.X86_64
