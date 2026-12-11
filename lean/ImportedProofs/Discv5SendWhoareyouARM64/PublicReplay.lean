import ImportedProofs.Discv5SendWhoareyouARM64.WholeSchedule

namespace Discv5.SendWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (saveCode enteredState enter_code save_code_events restore_code_events)

set_option maxRecDepth 8192

private def publicAfter (known : List (BitVec 5)) (op : Instr) : List (BitVec 5) :=
  ((List.range 31).map (BitVec.ofNat 5)).filter fun r =>
    ((resultSources op r).map (List.all · (publicRegister known))).getD false

private def checkedPublic : List (BitVec 5) → List Instr → Bool
  | _, [] => true
  | known, head :: tail =>
      checkPublicTransfer known (publicAfter known head) head (needsFlags tail) &&
        checkedPublic (publicAfter known head) tail

private theorem learned_public {image : Program} {s t u v : State} {known : List (BitVec 5)}
    {ops : List Instr} {first second : List InstructionObservation}
    (runS : Replay image s ops first u) (runT : Replay image t ops second v)
    (same : PublicRegisters known s t) (flags : needsFlags ops = true → s.pstate = t.pstate)
    (verified : checkedPublic known ops = true) :
    first = second ∧ u.pc = v.pc ∧ u.sp = v.sp := by
  induction runS generalizing t v known second with
  | nil => cases runT; exact ⟨rfl, same.pc, same.stack⟩
  | step _ _ _ rest ih =>
    cases runT with
    | step _ _ _ next =>
      simp only [checkedPublic, Bool.and_eq_true] at verified
      obtain ⟨events, after, nextFlags⟩ :=
        public_transfer same flags verified.1 rest.running next.running
      obtain ⟨trace, pc, sp⟩ := ih next after nextFlags verified.2
      exact ⟨congrArg₂ List.cons events trace, pc, sp⟩

def Fragment.publicRegisters : Fragment → List (BitVec 5)
  | .prepareHeader => [0, 1]
  | .prepareIV => [28]
  | _ => []

theorem fragment_public {image : Program} {s t u v : State} {fragment : Fragment}
    {first second : List InstructionObservation}
    (left : Replay image s fragment.operations first u) (right : Replay image t fragment.operations second v)
    (known : PublicRegisters fragment.publicRegisters s t)
    (body : fragment ≠ .prepareHeader) (finish : fragment ≠ .restore) :
    first = second ∧ u.pc = v.pc ∧ u.sp = v.sp := by
  have h : checkedPublic fragment.publicRegisters fragment.operations = true := by cases fragment <;> first | contradiction | decide +kernel
  have flags : needsFlags fragment.operations = false := by cases fragment <;> decide +kernel
  exact learned_public left right known (by simp [flags]) h

private theorem split_replay {image : Program} {s t : State} {a b : List Instr}
    {events : List InstructionObservation} (run : Replay image s (a ++ b) events t) :
    ∃ left right, Replay image s a left (runDecoded a s) ∧ Replay image (runDecoded a s) b right t ∧
      events = left ++ right := by
  induction a generalizing s events with
  | nil => exact ⟨[], events, .nil s run.running, run, rfl⟩
  | cons head rest ih =>
    cases run with
    | step running code fetched tail =>
      obtain ⟨left, right, first, second, eventEq⟩ := ih tail
      exact ⟨_, right, .step running code fetched first, second, congrArg (_ :: ·) eventEq⟩

private theorem sp_aligned {s : State} (loan : StackLoan s) : s.spAligned = true := by
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_toNat_eq
  change s.sp.toNat &&& 15 = 0
  rw [show 15 = 2^4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  exact loan.aligned

theorem prologue_public {image : Program} {s t : State}
    {a b : List InstructionObservation}
    (left : Replay image s Fragment.prepareHeader.operations a (headerPrepared s))
    (right : Replay image t Fragment.prepareHeader.operations b (headerPrepared t))
    (loan : StackLoan s) (loan' : StackLoan t) (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (scratch : s.readReg64 .x0 = t.readReg64 .x0) (slot : s.readReg64 .x1 = t.readReg64 .x1) :
    a = b ∧ (headerPrepared s).pc = (headerPrepared t).pc ∧ (headerPrepared s).sp = (headerPrepared t).sp := by
  let code := Fragment.prepareHeader.operations.drop 7
  have decode : Fragment.prepareHeader.operations = saveCode 96#64 ++ code := by decide +kernel
  rw [decode] at left right
  obtain ⟨a₁, a₂, pro, body, pa⟩ := split_replay left
  obtain ⟨b₁, b₂, pro', body', pb⟩ := split_replay right
  have as := sp_aligned loan
  have ts := sp_aligned loan'
  have stepS := enter_code s 96#64 as (frame_aligned s loan) (save_grants s loan)
  have stepT := enter_code t 96#64 ts (frame_aligned t loan') (save_grants t loan')
  rw [stepS] at body
  rw [stepT] at body'
  have keys : PublicRegisters [0,1] (enteredState s 96#64) (enteredState t 96#64) := by
    refine ⟨by simp [enteredState, pc], by simp [enteredState, sp], ?_⟩
    intro r hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl
    · simpa [enteredState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x0] using scratch
    · simpa [enteredState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x1] using slot
  obtain ⟨bodyEq, resultPC, resultSP⟩ := learned_public body body' keys
    (by intro h; cases h) (by decide +kernel)
  have savedEq : a₁ = b₁ := by
    rw [replay_observations pro, replay_observations pro',
      save_code_events s 96#64 as (frame_aligned s loan) (save_grants s loan),
      save_code_events t 96#64 ts (frame_aligned t loan') (save_grants t loan'), pc, sp]
  exact ⟨by rw [pa,pb,savedEq,bodyEq], resultPC, resultSP⟩

theorem bl_public {image : Program} {s t u v : State} {d : Address}
    {first second : List InstructionObservation}
    (left : Replay image s [.bl d] first u) (right : Replay image t [.bl d] second v)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) : first = second := by
  rw [replay_observations left, replay_observations right]
  exact congrArg (fun e => [e]) (call_observation_public d pc sp)

theorem ret_public {image : Program} {s t u v : State}
    {first second : List InstructionObservation}
    (left : Replay image s [.ret .lr] first u) (right : Replay image t [.ret .lr] second v)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (returnedPC : u.pc = v.pc)
    (returnedSP : u.sp = v.sp) : first = second := by
  cases left with
  | step _ _ _ l =>
    cases right with
    | step _ _ _ r =>
      cases l
      cases r
      exact congrArg (fun e => [e]) (by
        change (⟨s.pc, (execute (.ret .lr) s).pc, s.sp, (execute (.ret .lr) s).sp, []⟩ :
          InstructionObservation) = ⟨t.pc, (execute (.ret .lr) t).pc, t.sp, (execute (.ret .lr) t).sp, []⟩
        rw [pc, sp, returnedPC, returnedSP])

theorem epilogue_public {image : Program} {s t u v : State}
    {a b c d : List InstructionObservation}
    (restoreS : Replay image s Fragment.restore.operations a (Discv5.Reseed.ARM64.restoreState s 96#64))
    (restoreT : Replay image t Fragment.restore.operations b (Discv5.Reseed.ARM64.restoreState t 96#64))
    (returnS : Replay image (Discv5.Reseed.ARM64.restoreState s 96#64) [.ret .lr] c u)
    (returnT : Replay image (Discv5.Reseed.ARM64.restoreState t 96#64) [.ret .lr] d v)
    {initial initial' : State} (readyS : RestoreReady initial s) (readyT : RestoreReady initial' t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (returnPC : u.pc = v.pc) :
    a = b ∧ c = d := by
  have linkS : u.pc = s.mem.read64 (s.sp + 8#64) := by
    cases returnS with
    | step _ _ _ rest =>
      cases rest
      rfl
  have linkT : v.pc = t.mem.read64 (t.sp + 8#64) := by
    cases returnT with
    | step _ _ _ rest =>
      cases rest
      rfl
  have allTrace : a ++ c = b ++ d := by
    rw [replay_observations (restoreS.append returnS), replay_observations (restoreT.append returnT)]
    have code : Fragment.restore.operations ++ [Instr.ret Reg.lr] =
        Crypto.HMACSHA256.ARM64.restoreCode 96#64 := by decide +kernel
    rw [code, restore_code_events s 96#64 readyS.aligned readyS.read,
      restore_code_events t 96#64 readyT.aligned readyT.read, ← linkS, ← linkT, pc, sp, returnPC]
  have n : a.length = b.length := restoreS.event_count.trans restoreT.event_count.symm
  exact (List.append_inj allTrace n)

end Discv5.SendWhoareyou.ARM64
