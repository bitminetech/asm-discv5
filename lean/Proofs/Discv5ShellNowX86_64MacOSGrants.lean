import Proofs.Discv5ShellNowX86_64MacOSPublic
import Proofs.Discv5ShellNowX86_64MacOSPreserved

namespace Discv5.ShellNow.X86_64.MacOS
open X86 Discv5.Baseline
open Discv5.ENREndpoint.X86_64 (region_offset)
set_option maxRecDepth 4000
set_option maxHeartbeats 3000000

theorem main_bytes {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s)
    (off n j : Nat) (fits : off + n ≤ image.length) (inside : j < n) :
    (text s.rip).Contains (s.rip + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact region_offset _ e.codeValid _ (by change off + j < image.length; omega)

theorem quiet_main {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s)
    (off n : Nat) (fits : off + n ≤ image.length) :
    Granted g api s ⟨s.rip + BitVec.ofNat 64 off, n, none, none, false⟩ := by
  refine ⟨by simp, ?_, by simp, by simp⟩
  intro _ j within
  have byte := main_bytes e off n j fits within
  exact ⟨byte, e.codeGrant _ byte⟩

theorem call_granted {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) :
    Granted g api s ⟨s.rip + 9, 6, some (s.rip + 0x8c38, 8), some (s.regs.rsp - 16, 8), false⟩ := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro _ j within
    have byte := main_bytes e 9 6 j (by decide) within
    exact ⟨byte, e.codeGrant _ byte⟩
  · intro a n access j within
    simp only [Option.some.injEq, Prod.mk.injEq] at access
    obtain ⟨rfl, rfl⟩ := access
    have byte : (importSlot s.rip).Contains (s.rip + 0x8c38 + BitVec.ofNat 64 j) :=
      region_offset _ e.slotValid j within
    have read : readableRegion s.rip s.regs.rsp _ := Or.inr (Or.inr byte)
    exact ⟨read, e.readGrant _ read⟩
  · intro a n access j within
    simp only [Option.some.injEq, Prod.mk.injEq] at access
    obtain ⟨rfl, rfl⟩ := access
    have byte : (frame s.regs.rsp).Contains (s.regs.rsp - 16 + BitVec.ofNat 64 j) :=
      region_offset _ e.frameValid j (by change j < 16; omega)
    exact ⟨byte, e.writeGrant _ byte⟩

theorem return_granted {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) :
    Granted g api s ⟨s.rip + 29, 1, some (s.regs.rsp, 8), none, false⟩ := by
  refine ⟨by simp, ?_, ?_, by simp⟩
  · intro _ j within
    have byte := main_bytes e 29 1 j (by decide) within
    exact ⟨byte, e.codeGrant _ byte⟩
  · intro a n access j within
    simp only [Option.some.injEq, Prod.mk.injEq] at access
    obtain ⟨rfl, rfl⟩ := access
    have byte : (returnSlot s.regs.rsp).Contains (s.regs.rsp + BitVec.ofNat 64 j) :=
      region_offset _ e.returnValid j within
    have read : readableRegion s.rip s.regs.rsp _ := Or.inr (Or.inl byte)
    exact ⟨read, e.readGrant _ read⟩

theorem trace_granted {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion)
    (event : Observation) (member : event ∈ runTrace api c s) : Granted g api s event := by
  rw [trace_shape e c] at member
  simp only [publicTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h <;> subst event
  · simpa using quiet_main e 0 4 (by decide)
  · exact quiet_main e 4 5 (by decide)
  · exact call_granted e
  · simp [Granted]
  · exact quiet_main e 15 2 (by decide)
  · exact quiet_main e 17 5 (by decide)
  · exact quiet_main e 22 3 (by decide)
  · exact quiet_main e 25 4 (by decide)
  · exact return_granted e

end Discv5.ShellNow.X86_64.MacOS
