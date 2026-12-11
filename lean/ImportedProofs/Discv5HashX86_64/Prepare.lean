import ImportedProofs.Discv5HashX86_64.Prologue

namespace Discv5.Hash.X86_64

open X86
open Discv5.Copy.X86_64 (Observation readBytes writeBytes readBytes_length writeBytes_frame)

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

private theorem payload_offset (localAddr : Val) (i : Nat) :
    localAddr + 24#64 + BitVec.ofNat 64 i = localAddr + BitVec.ofNat 64 (24+i) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

private theorem external_to_payload {localAddr p : Val} (external : 392 ≤ (p - localAddr).toNat)
    (i : Nat) (inside : i < 304) : p ≠ localAddr + 24#64 + BitVec.ofNat 64 i := by
  intro equality
  rw [equality, payload_offset, Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)] at external
  omega

def copiedCpu (s : Cpu) (n : Nat) : Cpu :=
  let staged := setup s
  {staged with
    regs := {staged.regs with
        rdi := staged.regs.rdi + BitVec.ofNat 64 n
        rsi := staged.regs.rsi + BitVec.ofNat 64 n
        rcx := 0}
    mem := copiedMemory s n}

theorem copied_keeps_code (base : Val) (s : Cpu) (n : Nat) (bound : n ≤ 304)
    (sha keccak : UInt32) (loaded : imageLoaded base (setup s).mem sha keccak)
    (codeOutside : ∀ i < extent, 392 ≤ (base + BitVec.ofNat 64 i - localBase s).toNat) :
    imageLoaded base (copiedMemory s n) sha keccak := by
  unfold imageLoaded readImage at loaded ⊢
  rw [← loaded]
  apply congrArg List.toArray
  apply List.map_congr_left
  intro i member
  apply congrArg UInt8.ofBitVec
  unfold copiedMemory
  apply writeBytes_frame
  intro j hj
  rw [readBytes_length] at hj
  exact external_to_payload (codeOutside i (List.mem_range.mp member)) j (by omega)

theorem prepare_and_copy (base : Val) (s : Cpu) (n : Nat) (bound : n ≤ 304)
    (sha keccak : UInt32)
    (live : s.ms = none) (start : s.rip = base) (forward : s.flags.df = false)
    (count : s.regs.get .rsi = BitVec.ofNat 64 n)
    (loaded : imageLoaded base s.mem sha keccak)
    (codeOutside : ∀ i < extent, 392 ≤ (base + BitVec.ofNat 64 i - localBase s).toNat)
    (sourceOutside : ∀ i < n, 392 ≤ (s.regs.get .rdi + BitVec.ofNat 64 i - localBase s).toNat) :
    let out := {copiedCpu s n with rip := base + 58#64}
    DispatchTrace base s setupInstructions (setup s) ∧
    Observed base (setup s) (repeatTrace (base + 56#64) (localBase s + 24#64) (s.regs.get .rdi) n ++
      [⟨base + 56#64, 2, none, none⟩]) out ∧
    imageLoaded base out.mem sha keccak ∧ out.ms = none ∧ out.flags.df = false ∧
    out.regs.get .rsp = localBase s ∧ out.regs.get .rbx = s.regs.get .rdx ∧
    selector out = s.regs.get .rcx := by
  obtain ⟨setupTrace, code⟩ := fetched_setup base s sha keccak live start loaded codeOutside
  have outputCode := copied_keeps_code base s n bound sha keccak code codeOutside
  obtain ⟨ready, rip, dir, stack, dst, src, rcx, digest, flag⟩ := setup_regs s live
  rw [start] at rip
  have stagedDst : (setup s).regs.rdi = localBase s + 24#64 := by
    change (setup s).regs.get .rdi = localBase s + 24#64
    simp [dst, localBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have stagedSrc : (setup s).regs.rsi = s.regs.get .rdi := src
  have stagedCount : (setup s).regs.rcx = BitVec.ofNat 64 n := rcx.trans count
  have keepCode (i : Nat) (hi : i < n) (j : Nat) (hj : j < extent) :
      base + BitVec.ofNat 64 j ≠ (setup s).regs.rdi + BitVec.ofNat 64 i := by
    rw [stagedDst]
    exact external_to_payload (codeOutside j hj) i (by omega)
  have keepInput (i : Nat) (hi : i < n) (j : Nat) (hj : j < n) :
      (setup s).regs.rsi + BitVec.ofNat 64 j ≠ (setup s).regs.rdi + BitVec.ofNat 64 i := by
    rw [stagedSrc, stagedDst]
    exact external_to_payload (sourceOutside j hj) i (by omega)
  have iterations := fetched_repeat base (setup s) n sha keccak (by omega) code ready (dir.trans forward)
    rip stagedCount keepCode keepInput
  simp only [stagedSrc, stagedDst] at iterations
  have actualIterations : Observed base (setup s)
      (repeatTrace (base + 56#64) (localBase s + 24#64) (s.regs.get .rdi) n) (copiedCpu s n) := by
    simpa only [copiedCpu, copiedMemory, stagedSrc, stagedDst] using iterations
  have exit := fetched_repeat_exit base (copiedCpu s n) sha keccak outputCode ready rip rfl
  refine ⟨setupTrace, actualIterations.append exit, outputCode, ready, dir.trans forward, stack, digest, ?_⟩
  exact flag

end Discv5.Hash.X86_64
