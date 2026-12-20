import ImportedProofs.Secp256k1Sign.RecordChangeTraceARM64

namespace Discv5.RecordChange.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameEnterEvents frameReturnEvents
  save_code_events restore_code_events saveCode enteredState enter_code)
open Crypto.X25519.Mul.ARM64 (mov)
open Discv5.Baseline (Address)
open Discv5.RecordBuild.ARM64 (observation read_word)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)

set_option maxRecDepth 34000
set_option maxHeartbeats 3600000

def linear (pc sp : Address) : List (List DataAccess) → List InstructionObservation
  | [] => []
  | data :: rest => observation pc (pc+4) sp sp data :: linear (pc+4) sp rest

theorem linear_length (pc sp : Address) (data : List (List DataAccess)) :
    (linear pc sp data).length = data.length := by
  induction data generalizing pc with
  | nil => rfl
  | cons d ds ih => rw [linear,List.length_cons,ih,List.length_cons]

theorem linear_member {pc sp : Address} {data : List (List DataAccess)} {e : InstructionObservation}
    (member : e ∈ linear pc sp data) :
    (∃ i < data.length, e.pc = pc + BitVec.ofNat 64 (4 * i)) ∧
      e.sp = sp ∧ e.nextSP = sp ∧ e.nextPC = e.pc+4 ∧ e.accesses ∈ data := by
  induction data generalizing pc with
  | nil => simp [linear] at member
  | cons d ds ih =>
    rw [linear,List.mem_cons] at member
    rcases member with rfl | tail
    · exact ⟨⟨0,by simp,by simp [observation]⟩,rfl,rfl,rfl,List.mem_cons_self⟩
    · obtain ⟨⟨i,hi,atPC⟩,stack,next,pcEq,access⟩ := ih tail
      refine ⟨⟨i+1,by simp [hi],?_⟩,stack,next,pcEq,List.mem_cons_of_mem _ access⟩
      rw [atPC,BitVec.add_assoc,show 4 * (i+1) = 4+4 * i by omega,BitVec.ofNat_add];rfl

def prologue (pc sp scratch : Address) :=
  frameEnterEvents pc sp 96 ++ linear (pc + 28) (sp - 96)
    [[],[],[⟨false,scratch+8,8⟩],[],[],[],[],[]]

theorem prepare_events (s : State) (g : SaveGrant s) :
    decodedEvents prepare s = prologue s.pc s.sp (s.readReg64 .x0) := by
  rw [prepare,decodedEvents_append,save_code_events s 96 g.frame.aligned g.frame.frameAligned g.frame.saved,
    enter_code s 96 g.frame.aligned g.frame.frameAligned g.frame.saved,prologue]
  apply congrArg (frameEnterEvents s.pc s.sp 96 ++ ·)
  have load (q : State) (h : q.mem.canRead (q.readReg64 .x28 + 8) 8 = true) :
      runDecoded [.ldr .W64 .X64 false .x20 (.Offset .x28 8)] q =
      (q.writeReg64 .x20 (q.mem.read64 (q.readReg64 .x28 + 8))).advancePC :=
    read_word q 20 28 8 (by decide) h
  rw [event_cons,move_effect,event_cons,move_effect,event_cons,load _ (by exact g.header)]
  rfl

theorem endpoint_events (s : State) :
    decodedEvents endpointArgs s = linear s.pc s.sp [[],[]] := rfl

theorem restore_events (s : State) :
    decodedEvents restoreArgs s = linear s.pc s.sp [[],[],[]] := rfl

theorem status_events (s : State) (base : Address) (built : Bool)
    (pc : s.pc = base + if built then 140 else 116) :
    decodedEvents [checkStatus built] s =
      [observation s.pc (base + if s.readReg64 .x0 = 0#64 then (if built then 144 else 120)
        else (if built then 156 else 168)) s.sp s.sp] := by
  rw [event_cons,status_effect s built base pc]
  rfl

theorem skip_events (s : State) (off : Address) :
    decodedEvents [.b off] s = [observation s.pc (s.pc + off) s.sp s.sp] := rfl

theorem move_events (s : State) (r : BitVec 5) :
    decodedEvents [mov .x0 (.gpr r)] s = linear s.pc s.sp [[]] := rfl

theorem leave_events (s : State) (aligned : s.spAligned = true)
    (canRead : ∀ i : Fin 12, s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents leave s = frameReturnEvents s.pc s.sp 96 (s.mem.read64 (s.sp + 8)) :=
  restore_code_events s 96 aligned canRead

end Discv5.RecordChange.ARM64
