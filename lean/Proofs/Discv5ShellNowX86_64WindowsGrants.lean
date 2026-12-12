import Proofs.Discv5ShellNowX86_64WindowsPublic
import Proofs.Discv5ShellNowX86_64WindowsDeterminism
import Proofs.Discv5ShellNowX86_64WindowsPreserved

namespace Discv5.ShellNow.X86_64.Windows
open X86 Discv5.Baseline
open Discv5.ENREndpoint.X86_64 (region_offset)
set_option maxRecDepth 4000
set_option maxHeartbeats 3000000

theorem home_valid {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) : (home s.regs.rsp).Valid := by
  have low := e.stackLower
  change (s.regs.rsp - 40).toNat + 32 ≤ 2^64
  rw [BitVec.toNat_sub_of_le (by change 40 ≤ s.regs.rsp.toNat; omega)]
  change s.regs.rsp.toNat - 40 + 32 ≤ 2^64
  have upper := s.regs.rsp.isLt
  omega

theorem home_in_frame {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) {a : Val}
    (inside : (home s.regs.rsp).Contains a) : (frame s.regs.rsp).Contains a := by
  have low := e.stackLower
  change (s.regs.rsp - 40).toNat ≤ a.toNat ∧ a.toNat < (s.regs.rsp - 40).toNat + 32 at inside
  change (s.regs.rsp - 48).toNat ≤ a.toNat ∧ a.toNat < (s.regs.rsp - 48).toNat + 48
  rw [BitVec.toNat_sub_of_le (by change 48 ≤ s.regs.rsp.toNat; exact e.stackLower)]
  rw [BitVec.toNat_sub_of_le (by change 40 ≤ s.regs.rsp.toNat; omega)] at inside
  change s.regs.rsp.toNat - 40 ≤ a.toNat ∧ a.toNat < s.regs.rsp.toNat - 40 + 32 at inside
  change s.regs.rsp.toNat - 48 ≤ a.toNat ∧ a.toNat < s.regs.rsp.toNat - 48 + 48
  omega

theorem main_bytes {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s)
    (off n j : Nat) (fits : off + n ≤ image.length) (inside : j < n) :
    (text s.rip).Contains (s.rip + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact region_offset _ e.codeValid _ (by change off + j < image.length; omega)

theorem home_bytes {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (j : Fin 32) :
    (home s.regs.rsp).Contains (s.regs.rsp - 40 + BitVec.ofNat 64 j.val) :=
  region_offset _ (home_valid e) _ j.isLt


theorem quiet_main {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s)
    (off n : Nat) (fits : off + n ≤ image.length) :
    Granted g api s ⟨s.rip + BitVec.ofNat 64 off, n, none, none, false, []⟩ := by
  refine ⟨by simp, ?_, by simp, by simp, by simp⟩
  intro _ j within
  have byte := main_bytes e off n j fits within
  exact ⟨Or.inl byte, e.codeGrant _ (Or.inl byte)⟩

theorem call_granted {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) :
    Granted g api s ⟨s.rip + 9, 5, none, some (s.regs.rsp - 48, 8), false, []⟩ := by
  refine ⟨by simp, ?_, by simp, ?_, by simp⟩
  · intro _ j within
    have byte := main_bytes e 9 5 j (by decide) within
    exact ⟨Or.inl byte, e.codeGrant _ (Or.inl byte)⟩
  · intro a n access j within
    simp only [Option.some.injEq, Prod.mk.injEq] at access
    obtain ⟨rfl, rfl⟩ := access
    have byte : (frame s.regs.rsp).Contains (s.regs.rsp - 48 + BitVec.ofNat 64 j) :=
      region_offset _ e.frameValid j (by change j < 48; omega)
    exact ⟨byte, e.writeGrant _ byte⟩

theorem import_granted {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) :
    Granted g api s ⟨s.rip + 0xf40, 6, some (s.rip + 0x2408, 8), none, false, []⟩ := by
  refine ⟨by simp, ?_, ?_, by simp, by simp⟩
  · intro _ j within
    have byte : (importCode s.rip).Contains (s.rip + 0xf40 + BitVec.ofNat 64 j) :=
      region_offset _ e.importValid j (by change j < 6; exact within)
    exact ⟨Or.inr byte, e.codeGrant _ (Or.inr byte)⟩
  · intro a n access j within
    simp only [Option.some.injEq, Prod.mk.injEq] at access
    obtain ⟨rfl, rfl⟩ := access
    have byte : (importSlot s.rip).Contains (s.rip + 0x2408 + BitVec.ofNat 64 j) :=
      region_offset _ e.slotValid j within
    have read : readableRegion s.rip s.regs.rsp _ := Or.inr (Or.inr byte)
    exact ⟨read, e.readGrant _ read⟩

theorem api_granted {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    Granted g api s ⟨api, 0, none, some (s.regs.rsp - 8, 8), true,
      c.homeWrites.map (fun (i, _) => s.regs.rsp - 40 + BitVec.ofNat 64 i.val)⟩ := by
  refine ⟨by simp, by simp, by simp, ?_, ?_⟩
  · intro a n access j within
    simp only [Option.some.injEq, Prod.mk.injEq] at access
    obtain ⟨rfl, rfl⟩ := access
    have byte := outputByte e j within
    exact ⟨byte, e.writeGrant _ byte⟩
  · intro a member
    simp only [List.mem_map] at member
    obtain ⟨⟨i,b⟩, _, rfl⟩ := member
    have byte := home_bytes e i
    exact ⟨byte, e.writeGrant _ (home_in_frame e byte)⟩

theorem return_granted {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) :
    Granted g api s ⟨s.rip + 33, 1, some (s.regs.rsp, 8), none, false, []⟩ := by
  refine ⟨by simp, ?_, ?_, by simp, by simp⟩
  · intro _ j within
    have byte := main_bytes e 33 1 j (by decide) within
    exact ⟨Or.inl byte, e.codeGrant _ (Or.inl byte)⟩
  · intro a n access j within
    simp only [Option.some.injEq, Prod.mk.injEq] at access
    obtain ⟨rfl, rfl⟩ := access
    have byte : (returnSlot s.regs.rsp).Contains (s.regs.rsp + BitVec.ofNat 64 j) :=
      region_offset _ e.returnValid j within
    have read : readableRegion s.rip s.regs.rsp _ := Or.inr (Or.inl byte)
    exact ⟨read, e.readGrant _ read⟩


theorem read_output_granted {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) :
    Granted g api s ⟨s.rip + 14, 5, some (s.regs.rsp - 8, 8), none, false, []⟩ := by
  refine ⟨by simp, ?_, ?_, by simp, by simp⟩
  · intro _ j within
    have byte := main_bytes e 14 5 j (by decide) within
    exact ⟨Or.inl byte, e.codeGrant _ (Or.inl byte)⟩
  · intro a n access j within
    simp only [Option.some.injEq, Prod.mk.injEq] at access
    obtain ⟨rfl, rfl⟩ := access
    have read : readableRegion s.rip s.regs.rsp _ := Or.inl (outputByte e j within)
    exact ⟨read, e.readGrant _ read⟩

theorem trace_granted {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion)
    (event : Observation) (member : event ∈ runTrace api c s) : Granted g api s event := by
  rw [trace_shape e c] at member
  simp only [publicTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h <;> subst event
  · simpa using quiet_main e 0 4 (by decide)
  · exact quiet_main e 4 5 (by decide)
  · exact call_granted e
  · exact import_granted e
  · exact api_granted e c
  · exact read_output_granted e
  · exact quiet_main e 19 2 (by decide)
  · exact quiet_main e 21 5 (by decide)
  · exact quiet_main e 26 3 (by decide)
  · exact quiet_main e 29 4 (by decide)
  · exact return_granted e

end Discv5.ShellNow.X86_64.Windows
