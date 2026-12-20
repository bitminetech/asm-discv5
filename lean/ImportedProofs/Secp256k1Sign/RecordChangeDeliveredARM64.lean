import ImportedProofs.Secp256k1Sign.RecordChangeFinalPathARM64
import ImportedProofs.Secp256k1Sign.RecordChangeLastFrameARM64


namespace Discv5.RecordChange.ARM64

open Arm64
open Discv5.Baseline (Address)
open Discv5.EmitRecord.ARM64
open Discv5.RecordBuild (Input stateAt)
open Discv5.RecordBuild.Change
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {actual : Nat} {s u : State}

variable {initial second : State} {x : Input} {req : Request}
    {sk other : Vector UInt8 32} {key alt : Fn} {buffer : Address} {used : Nat}
    {a : Publication actual s} {b : Publication actual u}

open Crypto.ARM64.Imported


variable {live : Address → Prop} {r v : State}


structure Delivered (initial r t : State) (live : Address → Prop)
    (x : Input) (req : Request) (sk : Vector UInt8 32) (key : Fn)
    (buffer : Address) (used : Nat) : Prop where
  back : t.pc = initial.pc + 152
  stack : t.sp = initial.sp - 96
  exit : SafeExit initial (skipRestore t) x req sk
  kept : Retained live r.mem.read8 (returnedState (skipRestore t)).mem.read8
  post : ∃ bs, wire x req.writes sk = some bs ∧
    Appended (returnedState (skipRestore t)).mem.read8 buffer used bs ∧
    Outcome x req sk key (window initial.mem.read8 (rootPtr initial))
      (window (returnedState (skipRestore t)).mem.read8 (rootPtr initial)) used (some (action used bs))

theorem Closing.after_emit {snapshot t tr}
    (h : Closing initial (skipRestore t)) (done : a.Done t tr)
    (loan : StackLoan initial live) (save : Saved initial r snapshot)
    (kept : Retained live r.mem.read8 (skipRestore t).mem.read8)
    (read : CanLeave initial s)
    (off : ∀ q, live q → ¬LocalWrite s q ∧ ¬(actionBytes s).Contains q ∧ ¬(usedWord s).Contains q) :
    SafeExit initial (skipRestore t) x req sk := by
  have stack := save.frame loan.save loan.span loan.apart kept
  obtain ⟨_,_,bytes,encoded,_⟩ := Resume.commit a.ordered a.valid a.val a.resumed rfl
  have untouched := (emit_completed a.entry done.1 bytes encoded a.room).2
  have access : BlockAccess (skipRestore t) .exit := by
    constructor
    · simpa [State.spAligned,h.stack] using loan.aligned
    · intro i
      rw [h.stack]
      refine (canRead_cells_eq _ _ _ _ ?_).trans (read i)
      intro k hk
      have span : live (initial.sp - 96 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 k) := by
        rw [BitVec.add_assoc,← BitVec.ofNat_add]
        exact loan.span _ (by have := i.isLt;omega)
      obtain ⟨loc,act,count⟩ := off _ span
      exact untouched _ loc act count
  obtain ⟨last,abi,mem⟩ := h.finish (x := x) (req := req) (sk := sk) stack access
  exact ⟨last,abi,mem⟩

theorem Issued.deliver {t tr snapshot}
    (h : Issued actual initial s x req sk key buffer used a) (done : a.Done t tr)
    (off : ∀ q, live q → ¬LocalWrite s q ∧ ¬(actionBytes s).Contains q ∧ ¬(usedWord s).Contains q)
    (prior : Retained live r.mem.read8 s.mem.read8)
    (loan : StackLoan initial live)
    (save : Saved initial r snapshot)
    (read : CanLeave initial s) :
    Delivered initial r t live x req sk key buffer used := by
  obtain ⟨back,stack,_,mem⟩ := h.closing done
  obtain ⟨last,kept⟩ := h.retains done off prior
  have endState := last.after_emit (x := x) (req := req) (sk := sk) done loan save kept read off
  refine ⟨back,stack,endState,?_,?_⟩
  · rw [endState.memory];exact kept
  · rw [endState.memory,mem]
    exact h.finish done

end Discv5.RecordChange.ARM64
