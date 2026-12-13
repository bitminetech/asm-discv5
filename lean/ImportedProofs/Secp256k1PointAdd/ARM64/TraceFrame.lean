import ImportedProofs.Secp256k1PointAdd.ARM64.Trace

namespace Discv5.Imported.Secp256k1PointAdd.ARM64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents saveCode restoreCode)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine fragment_replay)

def pushPair : Arm64.Instr := .stp .W64 .x29 .lr (.PreIndex .sp (-96#64))

def popPair : Arm64.Instr := .ldp .W64 false .x29 .lr (.PostIndex .sp 96#64)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem push_stack (s : Arm64.State) (live : (execute pushPair s).status = .Running) :
    (execute pushPair s).sp = s.sp - 96#64 := by
  rw [BitVec.sub_eq_add_neg]
  unfold pushPair execute
  simp only [Arm64.execInstWithSvc, Arm64.execStp, Arm64.evalAddrMode, Arm64.State.readReg64]
  simp only [pushPair, execute, Arm64.execInstWithSvc, Arm64.execStp, Arm64.evalAddrMode,
    Arm64.State.readReg64] at live
  split_ifs at live ⊢ <;> first | contradiction | rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem pop_stack (s : Arm64.State) (live : (execute popPair s).status = .Running) :
    (execute popPair s).sp = s.sp + 96#64 := by
  unfold popPair execute
  simp only [Arm64.execInstWithSvc, Arm64.execLdp, Arm64.evalAddrMode, Arm64.State.readReg64]
  simp only [popPair, execute, Arm64.execInstWithSvc, Arm64.execLdp, Arm64.evalAddrMode,
    Arm64.State.readReg64] at live
  split_ifs at live ⊢ <;> first | contradiction | rfl

theorem paired_push {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (liveS : (execute pushPair s).status = .Running) (liveT : (execute pushPair t).status = .Running) :
    instructionObservation pushPair s = instructionObservation pushPair t := by
  change (⟨s.pc, (execute pushPair s).pc, s.sp, (execute pushPair s).sp, dataAccesses pushPair s⟩ :
    InstructionObservation) = ⟨t.pc, (execute pushPair t).pc, t.sp, (execute pushPair t).sp, dataAccesses pushPair t⟩
  have sNext : (execute pushPair s).pc = s.pc + 4#64 :=
    Crypto.Poly1305.ARM64.linear_pc pushPair rfl s liveS
  have tNext : (execute pushPair t).pc = t.pc + 4#64 :=
    Crypto.Poly1305.ARM64.linear_pc pushPair rfl t liveT
  have accesses : dataAccesses pushPair s = dataAccesses pushPair t := by
    apply dataAccesses_eq_of_registers
    intro r member
    change r ∈ [Arm64.Reg.sp] at member
    rw [List.mem_singleton.mp member]
    exact sp
  rw [sNext, tNext, push_stack s liveS, push_stack t liveT, pc, sp, accesses]

theorem paired_pop {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (liveS : (execute popPair s).status = .Running) (liveT : (execute popPair t).status = .Running) :
    instructionObservation popPair s = instructionObservation popPair t := by
  change (⟨s.pc, (execute popPair s).pc, s.sp, (execute popPair s).sp, dataAccesses popPair s⟩ :
    InstructionObservation) = ⟨t.pc, (execute popPair t).pc, t.sp, (execute popPair t).sp, dataAccesses popPair t⟩
  have sNext : (execute popPair s).pc = s.pc + 4#64 :=
    Crypto.Poly1305.ARM64.linear_pc popPair rfl s liveS
  have tNext : (execute popPair t).pc = t.pc + 4#64 :=
    Crypto.Poly1305.ARM64.linear_pc popPair rfl t liveT
  have accesses : dataAccesses popPair s = dataAccesses popPair t := by
    apply dataAccesses_eq_of_registers
    intro r member
    change r ∈ [Arm64.Reg.sp] at member
    rw [List.mem_singleton.mp member]
    exact sp
  rw [sNext, tNext, pop_stack s liveS, pop_stack t liveT, pc, sp, accesses]

def stackAdjust : Arm64.Instr → Bool
  | .addSubImm .W64 _ .sp .sp .. => true
  | _ => false

set_option linter.unusedSimpArgs false in
theorem paired_adjust (op : Arm64.Instr) (shape : stackAdjust op = true)
    {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    instructionObservation op s = instructionObservation op t := by
  cases op <;> simp only [stackAdjust, Bool.false_eq_true] at shape
  rename_i width operation dst src imm shift
  cases width <;> cases dst <;> cases src <;> simp only [stackAdjust, Bool.false_eq_true] at shape
  exact sp_immediate_observation_eq operation imm shift s t pc sp

def specialFrame (op : Arm64.Instr) : Bool :=
  decide (op = pushPair ∨ op = popPair) || stackAdjust op

theorem special_public {op : Arm64.Instr} {known next : List (BitVec 5)} {s t : Arm64.State}
    (special : specialFrame op = true)
    (kept : next.all (known.contains ·) = true)
    (frame : Crypto.AES128CTR.ARM64.preservesRegisters (fun n => next.contains (BitVec.ofNat 5 n)) op = true)
    (same : PublicRegisters known s t)
    (liveS : (execute op s).status = .Running) (liveT : (execute op t).status = .Running) :
    instructionObservation op s = instructionObservation op t ∧
      PublicRegisters next (execute op s) (execute op t) := by
  have observation : instructionObservation op s = instructionObservation op t := by
    simp only [specialFrame, Bool.or_eq_true, decide_eq_true_eq] at special
    rcases special with (rfl | rfl) | adjust
    · exact paired_push same.pc same.stack liveS liveT
    · exact paired_pop same.pc same.stack liveS liveT
    · exact paired_adjust op adjust same.pc same.stack
  refine ⟨observation, ⟨congrArg InstructionObservation.nextPC observation,
    congrArg InstructionObservation.nextSP observation, ?_⟩⟩
  intro r member
  let left := Crypto.AES128CTR.ARM64.instruction_register_frame _ s op frame
  let right := Crypto.AES128CTR.ARM64.instruction_register_frame _ t op frame
  have needed : next.contains (BitVec.ofNat 5 r.toNat) = true := by
    rw [BitVec.ofNat_toNat]
    exact List.contains_iff_mem.mpr member
  have old := List.contains_iff_mem.mp (List.all_eq_true.mp kept r member)
  exact (left.regs r needed).trans ((same.values r old).trans (right.regs r needed).symm)

theorem ret_observation {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (continued : (execute (.ret .lr) s).pc = (execute (.ret .lr) t).pc) :
    instructionObservation (.ret .lr) s = instructionObservation (.ret .lr) t := by
  have sStack : (execute (.ret .lr) s).sp = s.sp := by
    simp [execute, Arm64.execInstWithSvc, Arm64.State.setPC]
  have tStack : (execute (.ret .lr) t).sp = t.sp := by
    simp [execute, Arm64.execInstWithSvc, Arm64.State.setPC]
  change (⟨s.pc, (execute (.ret .lr) s).pc, s.sp, (execute (.ret .lr) s).sp, []⟩ :
    InstructionObservation) = ⟨t.pc, (execute (.ret .lr) t).pc, t.sp, (execute (.ret .lr) t).sp, []⟩
  rw [sStack, tStack, pc, sp, continued]

inductive PublicFrame : List (BitVec 5) → List Arm64.Instr → List (BitVec 5) → Prop where
  | nil (known : List (BitVec 5)) : PublicFrame known [] known
  | terminal (known : List (BitVec 5)) : PublicFrame known [.ret .lr] []
  | normal {known next final : List (BitVec 5)} {op : Arm64.Instr} {tail : List Arm64.Instr}
      (linear : branchless op = true)
      (checked : Crypto.AES128CTR.ARM64.checkPublicTransfer known next op false = true)
      (rest : PublicFrame next tail final) : PublicFrame known (op :: tail) final
  | special {known next final : List (BitVec 5)} {op : Arm64.Instr} {tail : List Arm64.Instr}
      (shape : specialFrame op = true)
      (kept : next.all (known.contains ·) = true)
      (frame : Crypto.AES128CTR.ARM64.preservesRegisters (fun n => next.contains (BitVec.ofNat 5 n)) op = true)
      (rest : PublicFrame next tail final) : PublicFrame known (op :: tail) final

theorem PublicFrame.paired {image : Arm64.Program} {known final : List (BitVec 5)}
    {ops : List Arm64.Instr} (certificate : PublicFrame known ops final)
    {s t outS outT : Arm64.State} {left right : List InstructionObservation}
    (runS : Replay image s ops left outS) (runT : Replay image t ops right outT)
    (same : PublicRegisters known s t) (continuation : outS.pc = outT.pc) :
    left = right ∧ PublicRegisters final outS outT := by
  induction certificate generalizing s t outS outT left right with
  | nil => cases runS; cases runT; exact ⟨rfl, same⟩
  | terminal =>
    cases runS with
    | step _ _ _ tailS =>
      cases runT with
      | step _ _ _ tailT =>
        cases tailS
        cases tailT
        have eq := ret_observation same.pc same.stack continuation
        exact ⟨congrArg (fun e => [e]) eq,
          ⟨continuation, congrArg InstructionObservation.nextSP eq, by simp⟩⟩
  | @normal known next final op rest linear checked _ ih =>
    cases runS with
    | step _ _ _ tailS =>
      cases runT with
      | step _ _ _ tailT =>
        obtain ⟨head, ready, _⟩ := Crypto.AES128CTR.ARM64.public_transfer (tail := []) same
          (fun h => by rw [no_flags op linear] at h; contradiction)
          checked tailS.running tailT.running
        obtain ⟨tail, final⟩ := ih tailS tailT ready continuation
        exact ⟨congrArg₂ List.cons head tail, final⟩
  | special shape kept frame _ ih =>
    cases runS with
    | step _ _ _ tailS =>
      cases runT with
      | step _ _ _ tailT =>
        obtain ⟨head, ready⟩ := special_public shape kept frame same tailS.running tailT.running
        obtain ⟨tail, final⟩ := ih tailS tailT ready continuation
        exact ⟨congrArg₂ List.cons head tail, final⟩

def entryKnown : List (BitVec 5) := [0, 1, 2, 30]

def capturedKnown : List (BitVec 5) := [1, 2, 19, 27, 28, 30]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem entry_public : PublicFrame entryKnown entry capturedKnown := by
  rw [entry_parts]
  refine .special (next := entryKnown) rfl rfl rfl ?_
  iterate 6 refine .normal (next := entryKnown) rfl rfl ?_
  refine .special (next := entryKnown) rfl rfl rfl ?_
  refine .normal (next := [1, 2, 19, 30]) rfl rfl ?_
  refine .normal (next := [1, 2, 19, 28, 30]) rfl rfl ?_
  refine .normal (next := capturedKnown) rfl rfl ?_
  iterate 6
    refine .normal (next := 13 :: capturedKnown) rfl rfl ?_
    iterate 4 refine .normal (next := 14 :: 13 :: capturedKnown) rfl rfl ?_
    refine .normal (next := capturedKnown) rfl rfl ?_
  exact .nil _

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem publications_public : PublicFrame [19] publications [19] := by
  unfold publications
  iterate 3
    refine .normal (next := [13, 19]) rfl rfl ?_
    iterate 4 refine .normal (next := [14, 13, 19]) rfl rfl ?_
    refine .normal (next := [19]) rfl rfl ?_
  exact .nil _

set_option maxRecDepth 10000 in
theorem unwind_public : PublicFrame [] unwind [] := by
  unfold unwind restoreCode
  refine .special (next := []) rfl rfl rfl ?_
  iterate 5 refine .normal (next := []) rfl rfl ?_
  exact .special (next := []) rfl rfl rfl (.terminal [])

theorem paired_wrapper {base : Word} {off : Nat} {ops : List Arm64.Instr}
    {known final : List (BitVec 5)} {s t : Arm64.State}
    (form : checkStraightLine program off ops = true)
    (certificate : PublicFrame known ops final)
    (same : PublicRegisters known s t)
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (loadedS : (program base).CodeLoaded s.mem) (loadedT : (program base).CodeLoaded t.mem)
    (liveS : (runDecoded ops s).status = .Running) (liveT : (runDecoded ops t).status = .Running)
    (endPc : (runDecoded ops s).pc = (runDecoded ops t).pc) :
    decodedEvents ops s = decodedEvents ops t ∧ PublicRegisters final (runDecoded ops s) (runDecoded ops t) := by
  obtain ⟨left, runS⟩ := fragment_replay form pc loadedS liveS
  obtain ⟨right, runT⟩ := fragment_replay form (same.pc.symm.trans pc) loadedT liveT
  rw [← runS.decoded_events, ← runT.decoded_events]
  exact certificate.paired runS runT same endPc

end Discv5.Imported.Secp256k1PointAdd.ARM64
