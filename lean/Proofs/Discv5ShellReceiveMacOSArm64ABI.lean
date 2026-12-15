import Proofs.Discv5ShellReceiveMacOSArm64Segment
import Proofs.Discv5ShellReceiveMacOSArm64Blocks
import Proofs.Discv5BucketARM64Execute
import Proofs.Discv5ActionARM64Scalar

namespace Discv5.ShellReceive.MacOS.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (loadPair load_offset savePair save_offset)

def returnBlock : List Instr :=
  [.moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48),
   .ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32),
   .ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16),
   .ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 272), .ret .lr]

theorem return_decoded : ((Linked.words.drop 217).take 6).map decode =
    returnBlock.map some := by decide +kernel

def returnStatus (s : State) : State := (s.writeReg64 .x0 0).advancePC
def restored23 (s : State) : State := (loadPair (returnStatus s) (s.sp + 48) (.gpr 23) (.gpr 24)).advancePC
def restored21 (s : State) : State := (loadPair (restored23 s) (s.sp + 32) (.gpr 21) (.gpr 22)).advancePC
def restored19 (s : State) : State := (loadPair (restored21 s) (s.sp + 16) (.gpr 19) (.gpr 20)).advancePC
def restoredLink (s : State) : State :=
  (loadPair ((restored19 s).writeReg64 .sp (s.sp + 272)) s.sp (.gpr 29) .lr).advancePC
def returnState (s : State) : State := (restoredLink s).setPC ((restoredLink s).readReg64 .lr)

private theorem load_last (base : Address) (s : State)
    (aligned : s.spAligned = true) (left : s.mem.canRead s.sp 8 = true)
    (right : s.mem.canRead (s.sp + 8) 8 = true) :
    (linkedProgram base).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 272)) s =
      (loadPair (s.writeReg64 .sp (s.sp + 272)) s.sp (.gpr 29) .lr).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canRead s.sp 8 && s.mem.canRead (s.sp + 8) 8) then _ else _) = _
  rw [left, right]
  rfl

set_option maxRecDepth 5000 in
theorem return_execution (base : Address) (s : State) (aligned : s.spAligned = true)
    (saved : ∀ slot : Fin 8, s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * slot.val)) 8 = true) :
    returnBlock.foldl (fun t i => (linkedProgram base).evalInst i t) s = returnState s := by
  have a : (linkedProgram base).evalInst (.moveWide .W64 .MOVZ .x0 0 0) s = returnStatus s := rfl
  have b : (linkedProgram base).evalInst (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48))
      (returnStatus s) = restored23 s :=
    load_offset base _ 48 _ _ aligned (saved 6) (by
      change s.mem.canRead (s.sp + 48 + 8) 8 = true
      rw [BitVec.add_assoc]
      exact saved 7)
  have c : (linkedProgram base).evalInst (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32))
      (restored23 s) = restored21 s :=
    load_offset base _ 32 _ _ aligned (saved 4) (by
      change s.mem.canRead (s.sp + 32 + 8) 8 = true
      rw [BitVec.add_assoc]
      exact saved 5)
  have d : (linkedProgram base).evalInst (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16))
      (restored21 s) = restored19 s :=
    load_offset base _ 16 _ _ aligned (saved 2) (by
      change s.mem.canRead (s.sp + 16 + 8) 8 = true
      rw [BitVec.add_assoc]
      exact saved 3)
  have e : (linkedProgram base).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 272))
      (restored19 s) = restoredLink s :=
    load_last base _ aligned (BitVec.add_zero s.sp ▸ saved 0) (saved 1)
  simp only [returnBlock, List.foldl_cons, List.foldl_nil, a, b, c, d, e]
  rfl

set_option maxHeartbeats 2000000 in
theorem return_registers (s : State) :
    let t := returnState s
    t.mem = s.mem ∧ t.sp = s.sp + 272 ∧ t.readReg64 .x0 = 0 ∧
      t.readReg64 (.gpr 19) = s.mem.read64 (s.sp + 16) ∧
      t.readReg64 (.gpr 20) = s.mem.read64 (s.sp + 24) ∧
      t.readReg64 (.gpr 21) = s.mem.read64 (s.sp + 32) ∧
      t.readReg64 (.gpr 22) = s.mem.read64 (s.sp + 40) ∧
      t.readReg64 (.gpr 23) = s.mem.read64 (s.sp + 48) ∧
      t.readReg64 (.gpr 24) = s.mem.read64 (s.sp + 56) ∧
      t.readReg64 (.gpr 29) = s.mem.read64 s.sp ∧
      t.readReg64 .lr = s.mem.read64 (s.sp + 8) ∧
      t.pc = s.mem.read64 (s.sp + 8) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, ?_, rfl, ?_, rfl, rfl, rfl⟩
  · change s.mem.read64 (s.sp + 16 + 8) = _
    rw [BitVec.add_assoc]
    rfl
  · change s.mem.read64 (s.sp + 32 + 8) = _
    rw [BitVec.add_assoc]
    rfl
  · change s.mem.read64 (s.sp + 48 + 8) = _
    rw [BitVec.add_assoc]
    rfl

def entryBlock : List Instr :=
  [.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-272)),
   .addSubImm .W64 .ADD (.gpr 29) .sp 0 false,
   .stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16),
   .stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32),
   .stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48),
   .logicalShift .W64 .ORR (.gpr 19) .xzr .x0 .LSL 0,
   .logicalShift .W64 .ORR (.gpr 20) .xzr .x1 .LSL 0,
   .logicalShift .W64 .ORR (.gpr 21) .xzr .x2 .LSL 0]

theorem entry_decoded : (Linked.words.take 8).map decode = entryBlock.map some := by
  decide +kernel

def enterStack (s : State) : State :=
  ((savePair s (s.sp - 272#64) (.gpr 29) .lr).writeReg64 .sp (s.sp - 272#64)).advancePC
def enterFrame (s : State) : State :=
  ((enterStack s).writeReg64 (.gpr 29) (s.sp - 272#64)).advancePC
def save19 (s : State) : State :=
  (savePair (enterFrame s) ((enterFrame s).sp + 16) (.gpr 19) (.gpr 20)).advancePC
def save21 (s : State) : State :=
  (savePair (save19 s) ((save19 s).sp + 32) (.gpr 21) (.gpr 22)).advancePC
def save23 (s : State) : State :=
  (savePair (save21 s) ((save21 s).sp + 48) (.gpr 23) (.gpr 24)).advancePC
def entryState (s : State) : State :=
  let a := ((save23 s).writeReg64 (.gpr 19) (s.readReg64 .x0)).advancePC
  let b := (a.writeReg64 (.gpr 20) (s.readReg64 .x1)).advancePC
  (b.writeReg64 (.gpr 21) (s.readReg64 .x2)).advancePC

private theorem save_first (base : Address) (s : State) (aligned : s.spAligned = true)
    (left : s.mem.canWrite (s.sp - 272#64) 8 = true)
    (right : s.mem.canWrite (s.sp - 272#64 + 8) 8 = true) :
    (linkedProgram base).evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-272))) s =
      enterStack s := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canWrite (s.sp + (-272#64)) 8 &&
      s.mem.canWrite (s.sp + (-272#64) + 8) 8) then _ else _) = _
  rw [← BitVec.sub_eq_add_neg, left, right]
  change ((savePair s (s.sp + (-272#64)) (.gpr 29) .lr).writeReg64 .sp (s.sp + (-272#64))).advancePC = enterStack s
  rw [← BitVec.sub_eq_add_neg]
  rfl

def saveState (s : State) (n : Nat) : State :=
  let u := ((save23 s).writeReg64 (.gpr 19) (s.readReg64 .x0)).advancePC
  match n with
  | 0 => s
  | 1 => enterStack s
  | 2 => enterFrame s
  | 3 => save19 s
  | 4 => save21 s
  | 5 => save23 s
  | 6 => u
  | 7 => (u.writeReg64 (.gpr 20) (s.readReg64 .x1)).advancePC
  | _ => entryState s

def saveInstruction (i : Fin 8) := entryBlock[i.val]'i.isLt

theorem saveCases (i : Fin 8) : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
    i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by have := i.isLt; omega

def SaveSteps (base : Address) (s : State) : Prop :=
  ∀ i : Fin 8, (linkedProgram base).evalInst (saveInstruction i) (saveState s i.val) =
    saveState s (i.val + 1)

set_option maxHeartbeats 2400000 in
theorem entry_execution (base : Address) (s : State)
    (entryAligned : s.spAligned = true) (frameAligned : (enterStack s).spAligned = true)
    (firstLeft : s.mem.canWrite (s.sp - 272#64) 8 = true)
    (firstRight : s.mem.canWrite (s.sp - 272#64 + 8) 8 = true)
    (f19l : (enterFrame s).mem.canWrite ((enterFrame s).sp + 16) 8 = true)
    (f19r : (enterFrame s).mem.canWrite ((enterFrame s).sp + 16 + 8) 8 = true)
    (f21l : (save19 s).mem.canWrite ((save19 s).sp + 32) 8 = true)
    (f21r : (save19 s).mem.canWrite ((save19 s).sp + 32 + 8) 8 = true)
    (f23l : (save21 s).mem.canWrite ((save21 s).sp + 48) 8 = true)
    (f23r : (save21 s).mem.canWrite ((save21 s).sp + 48 + 8) 8 = true) :
    SaveSteps base s := by
  have a := save_first base s entryAligned firstLeft firstRight
  have b : (linkedProgram base).evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false)
      (enterStack s) = enterFrame s := by
    rw [show (linkedProgram base).evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false)
      (enterStack s) = ((enterStack s).writeReg64 (.gpr 29) ((enterStack s).sp + 0#64)).advancePC from
        Discv5.Bucket.ARM64.add_imm base _ _ _ 0]
    rw [BitVec.add_zero]
    rfl
  have c : (linkedProgram base).evalInst (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16))
      (enterFrame s) = save19 s := save_offset base _ 16 _ _ frameAligned f19l f19r
  have d : (linkedProgram base).evalInst (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32))
      (save19 s) = save21 s := save_offset base _ 32 _ _ frameAligned f21l f21r
  have e : (linkedProgram base).evalInst (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48))
      (save21 s) = save23 s := save_offset base _ 48 _ _ frameAligned f23l f23r
  have move (t : State) (dst src : Reg) :
      (linkedProgram base).evalInst (.logicalShift .W64 .ORR dst .xzr src .LSL 0) t =
        (t.writeReg64 dst (t.readReg64 src)).advancePC :=
    Discv5.Action.ARM64.move_gpr base t dst src
  rintro ⟨n,h⟩
  rcases saveCases ⟨n,h⟩ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact move (save23 s) (.gpr 19) .x0
  · exact move (saveState s 6) (.gpr 20) .x1
  · exact move (saveState s 7) (.gpr 21) .x2

private theorem entry_alignment (s : State) (entryAligned : s.spAligned = true) :
    (enterStack s).spAligned = true := by
  have incoming := congrArg BitVec.toNat (beq_iff_eq.mp entryAligned)
  change (s.sp &&& 15#64).toNat = 0 at incoming
  rw [BitVec.toNat_and] at incoming
  change s.sp.toNat &&& (2^4 - 1) = 0 at incoming
  rw [Nat.and_two_pow_sub_one_eq_mod] at incoming
  apply Discv5.Bucket.ARM64.sp_aligned
  change (s.sp - 272#64).toNat % 16 = 0
  rw [BitVec.toNat_sub]
  change ((2^64 - 272 + s.sp.toNat) % 2^64) % 16 = 0
  rw [Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64)]
  omega

theorem entry_execution_from_grant (base : Address) (s : State)
    (aligned : s.spAligned = true) (frame : s.mem.canWrite (s.sp - 272#64) 272 = true) :
    SaveSteps base s := by
  have slice (offset : Nat) (fits : offset + 8 ≤ 272) :
      s.mem.canWrite (s.sp - 272#64 + BitVec.ofNat 64 offset) 8 = true :=
    Discv5.Action.ARM64.slice_write _ _ _ _ _ frame fits
  have entryWrite (address : Address) :
      (enterFrame s).mem.canWrite address 8 = s.mem.canWrite address 8 :=
    savePair_writable s (s.sp - 272#64) (.gpr 29) .lr address 8
  have save19Write (address : Address) :
      (save19 s).mem.canWrite address 8 = s.mem.canWrite address 8 :=
    (savePair_writable (enterFrame s) ((enterFrame s).sp + 16) (.gpr 19) (.gpr 20)
      address 8).trans (entryWrite address)
  have save21Write (address : Address) :
      (save21 s).mem.canWrite address 8 = s.mem.canWrite address 8 :=
    (savePair_writable (save19 s) ((save19 s).sp + 32) (.gpr 21) (.gpr 22)
      address 8).trans (save19Write address)
  apply entry_execution base s aligned (entry_alignment s aligned)
  · simpa only [BitVec.add_zero] using slice 0 (by decide)
  · exact slice 8 (by decide)
  · rw [entryWrite]
    exact slice 16 (by decide)
  · rw [entryWrite, BitVec.add_assoc]
    exact slice 24 (by decide)
  · rw [save19Write]
    exact slice 32 (by decide)
  · rw [save19Write, BitVec.add_assoc]
    exact slice 40 (by decide)
  · rw [save21Write]
    exact slice 48 (by decide)
  · rw [save21Write, BitVec.add_assoc]
    exact slice 56 (by decide)

open Discv5.ShellNow.ARM64.System (Loaded sitePC)

def returnSlot (i : Fin 6) : Slot := ⟨217 + i.val, by
  rw [Linked.length]
  have := i.isLt
  omega⟩

private theorem return_slot_decode (i : Fin 6) :
    decode Linked.words[(returnSlot i).val] = some (returnBlock[i.val]'(by exact i.isLt)) := by
  obtain ⟨n, hn⟩ := i
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel +revert

open Discv5.ShellSockaddr.ARM64 (observe Observation)

def returnAccess (s : State) : List Observation :=
  [observe returnBlock[0] s,
   observe returnBlock[1] (returnStatus s),
   observe returnBlock[2] (restored23 s),
   observe returnBlock[3] (restored21 s),
   observe returnBlock[4] (restored19 s),
   observe returnBlock[5] (restoredLink s)]

set_option maxRecDepth 5000 in
theorem return_segment_exact {base stop : Address} {s : State}
    (image : Loaded Linked.words base s.mem)
    (running : s.status = .Running) (pc : s.pc = sitePC base 217)
    (away : ∀ i : Fin 6, sitePC base (returnSlot i).val ≠ stop)
    (aligned : s.spAligned = true)
    (saved : ∀ slot : Fin 8, s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * slot.val)) 8 = true) :
    Segment base stop s (returnAccess s) (returnState s) := by
  have a : (linkedProgram base).evalInst returnBlock[0] s = returnStatus s := rfl
  have b : (linkedProgram base).evalInst returnBlock[1] (returnStatus s) = restored23 s :=
    load_offset base _ 48 _ _ aligned (saved 6) (by
      change s.mem.canRead (s.sp + 48 + 8) 8 = true
      rw [BitVec.add_assoc]
      exact saved 7)
  have c : (linkedProgram base).evalInst returnBlock[2] (restored23 s) = restored21 s :=
    load_offset base _ 32 _ _ aligned (saved 4) (by
      change s.mem.canRead (s.sp + 32 + 8) 8 = true
      rw [BitVec.add_assoc]
      exact saved 5)
  have d : (linkedProgram base).evalInst returnBlock[3] (restored21 s) = restored19 s :=
    load_offset base _ 16 _ _ aligned (saved 2) (by
      change s.mem.canRead (s.sp + 16 + 8) 8 = true
      rw [BitVec.add_assoc]
      exact saved 3)
  have e : (linkedProgram base).evalInst returnBlock[4] (restored19 s) = restoredLink s :=
    load_last base _ aligned (BitVec.add_zero s.sp ▸ saved 0) (saved 1)
  have f : (linkedProgram base).evalInst returnBlock[5] (restoredLink s) = returnState s := rfl
  have linkPC (i : Fin 6) : s.pc + BitVec.ofNat 64 (4 * i.val) = sitePC base (returnSlot i).val := by
    rw [pc]
    simp only [sitePC, returnSlot, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_comm 4 (i.val)]
    congr 2
    omega
  have pc₁ : (returnStatus s).pc = sitePC base (returnSlot 1).val := linkPC 1
  have pc₂ : (restored23 s).pc = sitePC base (returnSlot 2).val := by
    change s.pc + 4#64 + 4#64 = _
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact linkPC 2
  have pc₃ : (restored21 s).pc = sitePC base (returnSlot 3).val := by
    change s.pc + 4#64 + 4#64 + 4#64 = _
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact linkPC 3
  have pc₄ : (restored19 s).pc = sitePC base (returnSlot 4).val := by
    change s.pc + 4#64 + 4#64 + 4#64 + 4#64 = _
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact linkPC 4
  have pc₅ : (restoredLink s).pc = sitePC base (returnSlot 5).val := by
    change s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = _
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact linkPC 5
  have step₀ := linked_step (s := s) image running (pc ▸ away 0) (returnSlot 0) pc (return_slot_decode 0)
  have step₁ := linked_step (s := returnStatus s) image running (pc₁ ▸ away 1) (returnSlot 1) pc₁
    (return_slot_decode 1)
  have step₂ := linked_step (s := restored23 s) image running (pc₂ ▸ away 2) (returnSlot 2) pc₂
    (return_slot_decode 2)
  have step₃ := linked_step (s := restored21 s) image running (pc₃ ▸ away 3) (returnSlot 3) pc₃
    (return_slot_decode 3)
  have step₄ := linked_step (s := restored19 s) image running (pc₄ ▸ away 4) (returnSlot 4) pc₄
    (return_slot_decode 4)
  have step₅ := linked_step (s := restoredLink s) image running (pc₅ ▸ away 5) (returnSlot 5) pc₅
    (return_slot_decode 5)
  have done₀ := Eq.mp (congrArg (Segment base stop s _) a) step₀
  have done₁ := Eq.mp (congrArg (Segment base stop (returnStatus s) _) b) step₁
  have done₂ := Eq.mp (congrArg (Segment base stop (restored23 s) _) c) step₂
  have done₃ := Eq.mp (congrArg (Segment base stop (restored21 s) _) d) step₃
  have done₄ := Eq.mp (congrArg (Segment base stop (restored19 s) _) e) step₄
  have done₅ := Eq.mp (congrArg (Segment base stop (restoredLink s) _) f) step₅
  exact done₀.append (done₁.append (done₂.append (done₃.append (done₄.append done₅))))

theorem return_segment {base stop : Address} {s : State}
    (image : Loaded Linked.words base s.mem)
    (running : s.status = .Running) (pc : s.pc = sitePC base 217)
    (away : ∀ i : Fin 6, sitePC base (returnSlot i).val ≠ stop)
    (aligned : s.spAligned = true)
    (saved : ∀ slot : Fin 8, s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * slot.val)) 8 = true) :
    ∃ trace, trace.length = 6 ∧ Segment base stop s trace (returnState s) :=
  ⟨returnAccess s,rfl,return_segment_exact image running pc away aligned saved⟩

end Discv5.ShellReceive.MacOS.ARM64
