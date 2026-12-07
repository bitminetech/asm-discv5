import Proofs.Discv5LocalRecordX86_64Prepare

namespace Discv5.LocalRecord.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (immediate_sub offset_in)

set_option Elab.async false
set_option maxRecDepth 6500

def sizeWord (s : Cpu) : Address := s.mem.readSize .q (bufferRoot s)
def lengthWord (s : Cpu) : Address := s.mem.readSize .q (lengthField s)
def available (s : Cpu) : Address := sizeWord s - 24#64

def checkedHeader (s : Cpu) : Cpu :=
  let u := readBuffer s
  arithmeticAt u .rcx (available s) (sitePC s.rip 13) (Flags.sub .q (sizeWord s) 24#64 u.flags)

def checkLengthEntry (s : Cpu) : Cpu := {checkedHeader s with rip := sitePC s.rip 14}

def checkedLength (s : Cpu) : Cpu :=
  let u := checkLengthEntry s
  {u with flags := Flags.sub .q (available s) (lengthWord s) u.flags, rip := sitePC s.rip 15}

def successStart (s : Cpu) : Cpu := {checkedLength s with rip := sitePC s.rip 16}

def shortReturn (s : Cpu) : Cpu :=
  if bufferSize s < headerSize then {checkedHeader s with rip := sitePC s.rip 23}
  else {checkedLength s with rip := sitePC s.rip 23}

def headerTrace (s : Cpu) : List Access := prepareTrace s ++ [plain s 12, plain s 13]

def compareTrace (s : Cpu) : List Access :=
  if bufferSize s < headerSize then [] else [plain s 14, plain s 15]

def capacityTrace (s : Cpu) : List Access := headerTrace s ++ compareTrace s

private theorem branch {u : Cpu} (live : u.ms = none) (offset dst fall : Address)
    (jump : u.rip + 2#64 + offset = dst) (walk : u.rip + 2#64 = fall)
    (allowed : canonical dst = true) (test : Prop) [Decidable test]
    (flags : Cc.b.eval u.flags = decide test) :
    step ⟨.jcc .b offset, 2⟩ u = {u with rip := if test then dst else fall} := by
  refine (step_jcc (s := u) (len := 2) .b offset live (fun _ => jump.symm ▸ allowed)).trans ?_
  change {u with rip := if Cc.b.eval u.flags then u.rip + 2#64 + offset else u.rip + 2#64} = _
  rw [jump, walk, flags]
  by_cases room : test <;> simp [room]

private theorem exit_canonical {g : Grants} {s : Cpu} (entry : Entry g s) :
    canonical (sitePC s.rip 23) = true := by
  have code := offset_in (entry.codeValid (callerCode s) (by simp [textRegions])) (by decide : 80 < 95)
  exact (entry.codeGrant (callerCode s) (by simp [textRegions]) _ code).2

theorem header_test {g : Grants} {s : Cpu} (entry : Entry g s) :
    let i : Site := if bufferSize s < headerSize then 23 else 14
    Replay s.rip (continuation s) s (headerTrace s) {checkedHeader s with rip := sitePC s.rip i} := by
  have frame := private_frame entry 6 (by decide)
  have sub : step instructions[12]! (readBuffer s) = checkedHeader s := by
    change step ⟨.bin .sub .q (.reg .rcx) (.imm 24), 4⟩ (readBuffer s) = _
    rw [immediate_sub (readBuffer s) .rcx 24 4 entry.running]
    change arithmeticAt (readBuffer s) .rcx (available s) (sitePC s.rip 12 + 4#64)
      (Flags.sub .q (sizeWord s) 24#64 (readBuffer s).flags) = _
    rw [adjacent _ 12 13 4 rfl]
    rfl
  have first := run_site (u := readBuffer s) entry frame 12 entry.running rfl (plain s 12) sub rfl
  have target : (checkedHeader s).rip + 2#64 + 38#64 = sitePC s.rip 23 := by
    change s.rip + 40#64 + 2#64 + 38#64 = s.rip + 80#64
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have fall : (checkedHeader s).rip + 2#64 = sitePC s.rip 14 := adjacent _ 13 14 2 rfl
  have cond : Cc.b.eval (checkedHeader s).flags = decide (bufferSize s < headerSize) := by
    change decide (Value.uval .q (sizeWord s) < Value.uval .q 24#64) = _
    simp only [Value.uval, Value.trunc_q]
    rfl
  have decision : step instructions[13]! (checkedHeader s) =
      {checkedHeader s with rip := sitePC s.rip (if bufferSize s < headerSize then 23 else 14)} := by
    have native := branch (u := checkedHeader s) entry.running 38 _ _ target fall
      (exit_canonical entry) (bufferSize s < headerSize) cond
    rw [show instructions[13]! = ⟨.jcc .b 38, 2⟩ from rfl, native]
    by_cases short : bufferSize s < headerSize <;> simp [short]
  have next := run_site (u := checkedHeader s) entry frame 13 entry.running rfl (plain s 13) decision rfl
  exact (prepare entry).append (first.append next)

theorem available_nat {s : Cpu} (room : headerSize ≤ bufferSize s) :
    (available s).toNat = bufferSize s - headerSize :=
  BitVec.toNat_sub_of_le room

theorem length_test {g : Grants} {s : Cpu} (entry : Entry g s) (room : headerSize ≤ bufferSize s) :
    let i : Site := if Fits s then 16 else 23
    Replay s.rip (continuation s) (checkLengthEntry s) [plain s 14, plain s 15]
      {checkedLength s with rip := sitePC s.rip i} := by
  have frame := private_frame entry 6 (by decide)
  have compared : step instructions[14]! (checkLengthEntry s) = checkedLength s := by
    change step ⟨.bin .cmp .q (.reg .rcx) (.reg .r12), 3⟩ (checkLengthEntry s) = _
    rw [step_cmp_reg_reg (s := checkLengthEntry s) (len := 3) .q .rcx .r12 entry.running]
    have pc : (checkLengthEntry s).rip + 3#64 = sitePC s.rip 15 := adjacent _ 14 15 3 rfl
    rw [pc]
    simp only [Cpu.getReg, Value.trunc_q]
    rfl
  have first := run_site (u := checkLengthEntry s) entry frame 14 entry.running rfl (plain s 14) compared rfl
  have target : (checkedLength s).rip + 2#64 + 33#64 = sitePC s.rip 23 := by
    change s.rip + 45#64 + 2#64 + 33#64 = s.rip + 80#64
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have fall : (checkedLength s).rip + 2#64 = sitePC s.rip 16 := adjacent _ 15 16 2 rfl
  have cond : Cc.b.eval (checkedLength s).flags = decide (¬Fits s) := by
    change decide (Value.uval .q (available s) < Value.uval .q (lengthWord s)) = _
    simp only [Value.uval, Value.trunc_q, available_nat room, lengthWord]
    change decide (bufferSize s - headerSize < originSize s) = _
    congr 1
    apply propext
    change bufferSize s - headerSize < originSize s ↔ ¬ headerSize + originSize s ≤ bufferSize s
    omega
  have decision : step instructions[15]! (checkedLength s) =
      {checkedLength s with rip := sitePC s.rip (if Fits s then 16 else 23)} := by
    have native := branch (u := checkedLength s) entry.running 33 _ _ target fall
      (exit_canonical entry) (¬Fits s) cond
    rw [show instructions[15]! = ⟨.jcc .b 33, 2⟩ from rfl, native]
    by_cases space : Fits s
    · rw [if_neg (fun h => h space), if_pos space]
    · rw [if_pos space, if_neg space]
  have next := run_site (u := checkedLength s) entry frame 15 entry.running rfl (plain s 15) decision rfl
  exact first.append next

theorem fits_replay {g : Grants} {s : Cpu} (entry : Entry g s) (fits : Fits s) :
    Replay s.rip (continuation s) s (capacityTrace s) (successStart s) := by
  have space : headerSize + originSize s ≤ bufferSize s := fits
  have room : headerSize ≤ bufferSize s := by omega
  have h := header_test entry
  have c := length_test entry room
  simp only [if_neg (Nat.not_lt.mpr room)] at h
  simp only [if_pos fits] at c
  unfold capacityTrace compareTrace
  rw [if_neg (Nat.not_lt.mpr room)]
  exact h.append c

theorem short_replay {g : Grants} {s : Cpu} (entry : Entry g s) (fits : ¬Fits s) :
    Replay s.rip (continuation s) s (capacityTrace s) (shortReturn s) := by
  have h := header_test entry
  unfold capacityTrace shortReturn compareTrace
  by_cases short : bufferSize s < headerSize
  · simp only [if_pos short, List.append_nil] at h ⊢
    exact h
  · have c := length_test entry (Nat.le_of_not_gt short)
    simp only [if_neg short] at h ⊢
    simp only [if_neg fits] at c
    exact h.append c

end Discv5.LocalRecord.X86_64
