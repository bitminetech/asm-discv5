import ImportedProofs.Secp256k1PointAdd.ARM64.Boundary
import Proofs.P256ModMul.ARMTrace
import Proofs.AES128CTR.ARM64PublicFragment

namespace Discv5.Imported.Secp256k1PointAdd.ARM64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.AES128CTR.ARM64
  (PublicRegisters publicRegister checkPublicTransfer public_transfer needsFlags)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine fragment_replay)

def branchless : Arm64.Instr → Bool
  | .bCond .. | .cbz .. => false
  | _ => true

def publicWalk : List (BitVec 5) → List Arm64.Instr → List (List (BitVec 5)) → Bool
  | _, [], [] => true
  | known, op :: rest, next :: tail =>
      branchless op && checkPublicTransfer known next op false && publicWalk next rest tail
  | _, _, _ => false

def finalKnown (known : List (BitVec 5)) (ledger : List (List (BitVec 5))) : List (BitVec 5) :=
  ledger.getLastD known

theorem no_flags (op : Arm64.Instr) (h : branchless op = true) : needsFlags [op] = false := by
  cases op <;> simp_all [branchless, needsFlags]

theorem paired_walk {image : Arm64.Program} {known : List (BitVec 5)}
    {ops : List Arm64.Instr} {ledger : List (List (BitVec 5))}
    {s t outS outT : Arm64.State} {left right : List InstructionObservation}
    (runS : Replay image s ops left outS) (runT : Replay image t ops right outT)
    (same : PublicRegisters known s t) (checked : publicWalk known ops ledger = true) :
    left = right ∧ PublicRegisters (finalKnown known ledger) outS outT := by
  induction runS generalizing t outT right known ledger with
  | nil => cases runT; cases ledger <;> first | exact ⟨rfl, same⟩ | contradiction
  | @step _ _ op _ _ _ _ _ tailS ih =>
    cases runT with
    | step _ _ _ tailT =>
      cases ledger with
      | nil => contradiction
      | cons next tail =>
        simp only [publicWalk, Bool.and_eq_true] at checked
        obtain ⟨heads, agreement, _⟩ := public_transfer (tail := []) same
          (fun h => by rw [no_flags op checked.1.1] at h; contradiction)
          checked.1.2 tailS.running tailT.running
        obtain ⟨tails, after⟩ := ih tailT agreement checked.2
        have final : finalKnown known (next :: tail) = finalKnown next tail := by
          cases tail <;> rfl
        exact ⟨congrArg₂ List.cons heads tails, final ▸ after⟩

theorem paired_fragment {base : Word} {off : Nat} {ops : List Arm64.Instr}
    {known : List (BitVec 5)} {ledger : List (List (BitVec 5))}
    {s t : Arm64.State}
    (form : checkStraightLine program off ops = true)
    (checked : publicWalk known ops ledger = true)
    (same : PublicRegisters known s t)
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (loadedS : (program base).CodeLoaded s.mem) (loadedT : (program base).CodeLoaded t.mem)
    (liveS : (runDecoded ops s).status = .Running) (liveT : (runDecoded ops t).status = .Running) :
    decodedEvents ops s = decodedEvents ops t ∧
      PublicRegisters (finalKnown known ledger) (runDecoded ops s) (runDecoded ops t) := by
  obtain ⟨left, runS⟩ := fragment_replay form pc loadedS liveS
  obtain ⟨right, runT⟩ := fragment_replay form (same.pc.symm.trans pc) loadedT liveT
  rw [← runS.decoded_events, ← runT.decoded_events]
  exact paired_walk runS runT same checked

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def stageKnown : List (BitVec 5) := [19, 27, 28]

def childKnown : List (BitVec 5) := [0, 1, 2, 3, 19, 27, 28]

def argumentLedger : List (List (BitVec 5)) :=
  [[0, 19, 27, 28], [0, 1, 19, 27, 28], [0, 1, 2, 19, 27, 28], childKnown]

theorem argument_public (stage : Stage) :
    publicWalk stageKnown (arguments stage) argumentLedger = true := by
  rcases stage with ⟨_, _, l, r⟩
  cases l <;> cases r <;> rfl

def copyLedger (known : List (BitVec 5)) : List (List (BitVec 5)) :=
  (13 :: known) :: List.replicate 4 (14 :: 13 :: known) ++ [known]

theorem publication_public (input output : Slot) :
    publicWalk [19] (publishCode input output) (copyLedger [19]) = true := rfl

theorem child_public (op : Operation) {base : Word} {s t : Arm64.State}
    (pc : s.pc = base + BitVec.ofNat 64 (childOffset op))
    (same : PublicRegisters [0, 1, 2, 3, 30] s t)
    (codeS : (childProgram base op).CodeLoaded s.mem) (codeT : (childProgram base op).CodeLoaded t.mem)
    (liveS : (runDecoded (childCode op) s).status = .Running)
    (liveT : (runDecoded (childCode op) t).status = .Running) :
    decodedEvents (childCode op) s = decodedEvents (childCode op) t := by
  have locS : s.pc = base + BitVec.ofNat 64 (childOffset op) + 0#64 := by simpa only [BitVec.add_zero]
  have locT := same.pc.symm.trans locS
  obtain ⟨_, left⟩ := fragment_replay (child_decode op) locS codeS liveS
  obtain ⟨_, right⟩ := fragment_replay (child_decode op) locT codeT liveT
  rw [← left.decoded_events, ← right.decoded_events]
  cases op
  · exact Crypto.P256.ModAdd.ARM64.paired_events left right same Crypto.P256.ModAdd.ARM64.verified_code.2.2
  · exact Crypto.P256.ModAdd.ARM64.paired_events left right same Crypto.P256.ModSub.ARM64.verified_code.2.2
  · exact Crypto.P256.ModMul.ARM64.public_trace left right same

theorem paired_stage {base : Word} {s t : Arm64.State} {stage : Stage} {offset : Nat}
    (site : Site stage offset) (pc : s.pc = base + BitVec.ofNat 64 (offset - 16))
    (same : PublicRegisters stageKnown s t)
    (loadedS : ImagesLoaded base s.mem) (loadedT : ImagesLoaded base t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (effectS : ChildEffect stage.operation (called stage offset s) (stageRun stage offset s))
    (effectT : ChildEffect stage.operation (called stage offset t) (stageRun stage offset t)) :
    stageEvents stage offset s = stageEvents stage offset t := by
  let a := runDecoded (arguments stage) s
  let b := runDecoded (arguments stage) t
  have startS := arguments_effect stage s
  have startT := arguments_effect stage t
  have aLive : a.status = .Running := startS.live.trans liveS
  have bLive : b.status = .Running := startT.live.trans liveT
  obtain ⟨args, shared⟩ :=
    paired_fragment site.prep (argument_public stage) same pc (loadedS .wrapper)
      (loadedT .wrapper) aLive bLive
  have agreement : PublicRegisters childKnown a b := shared
  have aPc : a.pc = base + BitVec.ofNat 64 offset := by
    rw [startS.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.sub_add_cancel site.enough]
  have branch := Crypto.AES128CTR.ARM64.call_observation_public
    (BitVec.ofNat 64 (childOffset stage.operation - offset)) agreement.pc agreement.stack
  let u := called stage offset s
  let v := called stage offset t
  have uPc : u.pc = base + BitVec.ofNat 64 (childOffset stage.operation) := by
    unfold u called call
    rw [Crypto.Poly1305.ARM64.call_state]
    change a.pc + BitVec.ofNat 64 (childOffset stage.operation - offset) = _
    rw [aPc, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le site.beforeChild]
  have vPc : v.pc = u.pc := by
    unfold u v called call
    rw [Crypto.Poly1305.ARM64.call_state, Crypto.Poly1305.ARM64.call_state]
    change b.pc + _ = a.pc + _
    rw [agreement.pc]
  have calledPublic : PublicRegisters [0, 1, 2, 3, 30] u v := by
    refine ⟨vPc.symm, agreement.stack, ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact agreement.values 0 (by decide)
    · exact agreement.values 1 (by decide)
    · exact agreement.values 2 (by decide)
    · exact agreement.values 3 (by decide)
    · change a.pc + 4#64 = b.pc + 4#64
      rw [agreement.pc]
  have codeS : (childProgram base stage.operation).CodeLoaded u.mem := startS.memory.symm ▸ loadedS (.child _)
  have codeT : (childProgram base stage.operation).CodeLoaded v.mem := startT.memory.symm ▸ loadedT (.child _)
  have child := child_public stage.operation uPc calledPublic codeS codeT
    (effectS.live.trans aLive) (effectT.live.trans bLive)
  exact congrArg₂ List.append (congrArg₂ List.append args (congrArg (fun event => [event]) branch)) child

theorem paired_body {base : Word} {invA invB : Invocation base}
    (sameStack : invA.cpu.sp = invB.cpu.sp)
    (sameDestination : (destination invA.cpu).base = (destination invB.cpu).base)
    {plan : List (Stage × Nat)} {s t outS outT : Arm64.State} {left right : List InstructionObservation}
    (runS : BodyWalk invA plan s left outS) (runT : BodyWalk invB plan t right outT) :
    left = right := by
  induction runS generalizing t outT right with
  | nil => cases runT; rfl
  | @cons stage offset rest s _ _ site beforeS effectS tailS ih =>
    cases runT with
    | cons _ beforeT effectT tailT =>
      have same : PublicRegisters stageKnown s t := by
        refine ⟨beforeS.pcAt.trans beforeT.pcAt.symm, ?_, ?_⟩
        · rw [beforeS.stackAt, beforeT.stackAt]
          exact congrArg (fun sp : Word => sp - 544#64) sameStack
        · intro r member
          change r ∈ ([19, 27, 28] : List (BitVec 5)) at member
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl
          · exact beforeS.destinationAt.trans (sameDestination.trans beforeT.destinationAt.symm)
          · exact beforeS.b3At.trans beforeT.b3At.symm
          · exact beforeS.modulusAt.trans beforeT.modulusAt.symm
      exact congrArg₂ List.append
        (paired_stage site beforeS.pcAt same beforeS.loaded beforeT.loaded beforeS.live beforeT.live effectS effectT)
        (ih tailT)

end Discv5.Imported.Secp256k1PointAdd.ARM64
