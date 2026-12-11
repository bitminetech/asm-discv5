import ImportedProofs.Discv5HashX86_64.RepeatAudit
import ImportedProofs.Discv5HashX86_64.DispatchAudit

namespace Discv5.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta address_delta)

set_option maxRecDepth 32768
set_option maxHeartbeats 2500000

def prepareEvents (base frame src : Val) (n : Nat) : List Event :=
  ((prologueEvents base frame ++ repeatEvents (base + 56#64) (frame + 24#64) src n) ++
    [(base + 56#64, Discv5.Copy.X86_64.copyBytes, [])]) ++ dispatchEvents base

theorem audited_prefix {base sha keccak : Val} {shaWord keccakWord : UInt32}
    {s prepared : Cpu} {n : Nat} {authority : Authority}
    (entry : Entry base sha keccak shaWord keccakWord s n authority)
    (ready : Prepared base shaWord keccakWord s prepared n) :
    LocalPath base s (prepareEvents base (localBase s) (s.regs.get .rdi) n) prepared ∧
      (∀ event ∈ prepareEvents base (localBase s) (s.regs.get .rdi) n,
        AllowedEvent (scope s n base sha keccak) event) := by
  have codeOutside (i : Nat) (within : i < extent) :
      392 ≤ (base + BitVec.ofNat 64 i - localBase s).toNat :=
    external_local entry.regions (.inr (.inr (.inl
      (caller_region_contains_offset _ entry.regions.codeValid i within))))
  obtain ⟨setupPath, setupAllowed⟩ :=
    audited_setup shaWord keccakWord entry.regions entry.forward entry.live entry.ip entry.wrapper codeOutside
  obtain ⟨_, code⟩ := fetched_setup base s shaWord keccakWord entry.live entry.ip entry.wrapper codeOutside
  obtain ⟨running, pc, df, _, dst, src, rcx, _, _⟩ := setup_regs s entry.live
  rw [entry.ip] at pc
  have forward := df.trans entry.forward
  have dest : (setup s).regs.rdi = localBase s + 24#64 := by
    change (setup s).regs.get .rdi = localBase s + 24#64
    simp [dst, localBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have source : (setup s).regs.rsi = s.regs.get .rdi := src
  have length : (setup s).regs.rcx = BitVec.ofNat 64 n := rcx.trans entry.count
  have protect (p : Val) (external : 392 ≤ (p - localBase s).toNat) (i : Nat) (inside : i < n) :
      p ≠ (setup s).regs.rdi + BitVec.ofNat 64 i := by
    intro equal
    rw [equal, dest, BitVec.add_assoc, ← BitVec.ofNat_add, address_delta,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := entry.countBound; omega)] at external
    have := entry.countBound
    omega
  have codeSafe (i : Nat) (hi : i < n) (j : Nat) (hj : j < extent) :
      base + BitVec.ofNat 64 j ≠ (setup s).regs.rdi + BitVec.ofNat 64 i :=
    protect _ (codeOutside j hj) i hi
  have inputSafe (i : Nat) (hi : i < n) (j : Nat) (hj : j < n) :
      (setup s).regs.rsi + BitVec.ofNat 64 j ≠ (setup s).regs.rdi + BitVec.ofNat 64 i := by
    rw [source]
    exact protect _ (input_outside entry.regions j hj) i hi
  have grantSrc (j : Nat) (within : j < n) :
      (scope s n base sha keccak).protected ((setup s).regs.rsi + BitVec.ofNat 64 j) := by
    rw [source]
    exact data_grant entry.regions within
  have grantDst (j : Nat) (within : j < n) :
      (scope s n base sha keccak).exclusive ((setup s).regs.rdi + BitVec.ofNat 64 j) := by
    rw [dest]
    exact stack_grant (off := 24) (width := 304) entry.regions (by decide)
      (lt_of_lt_of_le within entry.countBound)
  obtain ⟨repeated, repeatAllowed⟩ := audited_repeat base (setup s) n shaWord keccakWord
    (by have := entry.countBound; omega) code running forward pc length codeSafe inputSafe
    (fun j within => site_grant (off := 56) entry.regions (by decide) within) grantSrc grantDst
  let repetitions := repeatEvents (base + 56#64) (localBase s + 24#64) (s.regs.get .rdi) n
  have repeatPath : LocalPath base (setup s) repetitions (copiedCpu s n) := by
    simpa only [repetitions, copiedCpu, copiedMemory, source, dest] using repeated
  have repeatGrants : ∀ event ∈ repetitions, AllowedEvent (scope s n base sha keccak) event := by
    simpa only [repetitions, source, dest] using repeatAllowed
  have copiedCode := copied_keeps_code base s n entry.countBound shaWord keccakWord code codeOutside
  obtain ⟨exited, exitAllowed⟩ := audited_copy_exit entry.regions shaWord keccakWord
    (before := copiedCpu s n) running forward pc rfl copiedCode
  obtain ⟨dispatched, dispatchAllowed⟩ := audited_dispatch entry.regions
    {copiedCpu s n with rip := base + 58#64} prepared running forward rfl ready.dispatch
  have exitGrants : ∀ e ∈ [(base + 56#64, Discv5.Copy.X86_64.copyBytes, [])],
      AllowedEvent (scope s n base sha keccak) e := by
    intro e member
    obtain rfl := List.mem_singleton.mp member
    exact exitAllowed
  exact ⟨((setupPath.append repeatPath).append exited).append dispatched,
    append_owned (append_owned (append_owned setupAllowed repeatGrants) exitGrants) dispatchAllowed⟩

end Discv5.Hash.X86_64
