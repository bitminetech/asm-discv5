import Proofs.Discv5ShellCloseX86_64LinuxReplay

namespace Discv5.ShellClose.X86_64.Linux

open X86 Discv5.Baseline

theorem offsets_unique : ∀ i j : Slot, offset i = offset j → i = j := by decide +kernel

theorem slot_pc_unique {base : Val} {i j : Slot} (h : pcAt base i = pcAt base j) : i = j := by
  apply offsets_unique
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp h)
  have a := byte_within i
  have b := byte_within j
  change offset i + width i ≤ 29 at a
  change offset j + width j ≤ 29 at b
  simpa [Nat.mod_eq_of_lt (show offset i < 2^64 by omega),
    Nat.mod_eq_of_lt (show offset j < 2^64 by omega)] using same

theorem Replay.isPrefix {c : CloseCompletion} {base stop : Val}
    {s final mid : Cpu} {full pre : List Observation}
    (run : Replay c base stop s full final) (returned : final.rip = stop)
    (initial : Replay c base stop s pre mid) :
    ∃ tail, full = pre ++ tail ∧ Replay c base stop mid tail final := by
  induction run generalizing mid pre with
  | done s =>
    cases initial with
    | done => exact ⟨[], rfl, .done _⟩
    | ordinary i insn live inside => exact (inside returned).elim
    | close live inside => exact (inside returned).elim
  | ordinary i insn live inside pc guard bytes decoded retired _ ih =>
    cases initial with
    | done => exact ⟨_, rfl, .ordinary i insn live inside pc guard bytes decoded retired (by assumption)⟩
    | ordinary j other liveJ insideJ pcJ guardJ bytesJ decodedJ retiredJ tailJ =>
      have aligned : i = j := slot_pc_unique (pc.symm.trans pcJ)
      subst j
      have same : insn = other := by
        have eq := decoded.symm.trans decodedJ
        cases eq
        rfl
      subst other
      rw [retired] at retiredJ
      cases retiredJ
      obtain ⟨rest, eq, remaining⟩ := ih returned tailJ
      exact ⟨rest, congrArg (_ :: ·) eq, remaining⟩
    | close liveJ insideJ pcJ =>
      exact (guard (slot_pc_unique (pc.symm.trans pcJ))).elim
  | close live inside pc bytes decoded number _ ih =>
    cases initial with
    | done => exact ⟨_, rfl, .close live inside pc bytes decoded number (by assumption)⟩
    | ordinary j other liveJ insideJ pcJ guardJ =>
      exact (guardJ (slot_pc_unique (pcJ.symm.trans pc))).elim
    | close liveJ insideJ pcJ bytesJ decodedJ numberJ tailJ =>
      obtain ⟨rest, eq, remaining⟩ := ih returned tailJ
      exact ⟨rest, congrArg (_ :: ·) eq, remaining⟩

theorem Replay.unique {c : CloseCompletion} {base stop : Val}
    {s t u : Cpu} {left right : List Observation}
    (a : Replay c base stop s left t) (b : Replay c base stop s right u)
    (atT : t.rip = stop) (atU : u.rip = stop) : t = u ∧ left = right := by
  obtain ⟨tail, eq, remainder⟩ := a.isPrefix atT b
  cases remainder with
  | done => exact ⟨rfl, by simpa using eq⟩
  | ordinary i insn live inside => exact (inside atU).elim
  | close live inside => exact (inside atU).elim

end Discv5.ShellClose.X86_64.Linux
