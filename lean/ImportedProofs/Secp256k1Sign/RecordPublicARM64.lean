import ImportedProofs.Secp256k1Sign.RecordRoundARM64

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RLPBytes.ARM64 (Access src)

open Crypto.HMACSHA256.ARM64 (decodedEvents)

set_option maxRecDepth 26000
set_option maxHeartbeats 2200000

def observation (pc nextPC sp nextSP : Address) (data : List DataAccess := []) : InstructionObservation :=
  ⟨pc,nextPC,sp,nextSP,data⟩

variable {base state work : Address} {l : LinkLayout} {x : Input} {i : Nat} {e : EntrySet.Entry}
  {sk sk' : Vector UInt8 32} {part : Part} {s u t s' u' t' : State}
  {events events' : List Access}

theorem FieldRun.setup (run : FieldRun l base state work x sk i e part s u t events) :
    let pc := base + startOff part
    setupEvents l part s =
      [observation pc (pc + 4) work work,
       observation (pc + 4) (pc + 4 + 4) work work
         [⟨false,part.sizeAddress (location state i),1⟩],
       observation (pc + 4 + 4) (target l base part.edge) work work] := by
  have stack := run.argsOK.stack.symm.trans run.stack
  have slot : s.readReg64 .x22 = location state i := by
    have eq := run.argsOK.source.symm.trans run.pos.source
    unfold Part.dataAddress at eq
    bv_omega
  have jump : (runDecoded (args part ++ [branch l part.edge]) s).pc = target l base part.edge :=
    congrArg State.pc run.code |>.trans run.argsOK.targetPC
  have mid : (runDecoded (args part) s).pc = s.pc + 4 + 4 := by
    have link := run.argsOK.link
    rw [← run.code,Crypto.Poly1305.ARM64.run_append] at link
    change (runDecoded (args part) s).pc + 4 = _ at link
    bv_omega
  have sp : (runDecoded (args part) s).sp = s.sp := by
    have h := run.argsOK.stack
    rw [← run.code,Crypto.Poly1305.ARM64.run_append] at h
    exact h
  have obs : setupEvents l part s =
      [observation s.pc (s.pc + 4) s.sp s.sp,
       observation (s.pc + 4) (runDecoded (args part) s).pc s.sp (runDecoded (args part) s).sp
         [⟨false,part.sizeAddress (s.readReg64 .x22),1⟩],
       observation (runDecoded (args part) s).pc (runDecoded (args part ++ [branch l part.edge]) s).pc
         (runDecoded (args part) s).sp (runDecoded (args part) s).sp] := by
    cases part <;> rfl
  rw [obs,mid,sp,jump,stack,slot,run.pc]

theorem advance_observations (s : State) :
    forwardEvents s =
      [observation s.pc (s.pc + 4) s.sp s.sp,
       observation (s.pc + 4) (s.pc + 4 + 4) s.sp s.sp,
       observation (s.pc + 4 + 4) (forward s).pc s.sp (forward s).sp] := by
  rfl

theorem FieldRun.advance (run : FieldRun l base state work x sk i e .value s u t events) :
    forwardEvents t =
      [observation (base + 0x54) (base + 0x54 + 4) work work,
       observation (base + 0x54 + 4) (base + 0x54 + 4 + 4) work work,
       observation (base + 0x54 + 4 + 4) (atLoop base (x.entries.length - (i+1))) work work] := by
  have pc : t.pc = base + 0x54 := by rw [run.next.atPC,resume,BitVec.add_assoc];rfl
  have small : x.entries.length ≤ 16 := run.next.table.valid.1
  have left := run.next.left
  rw [run.pos.iteration.remaining] at left
  have effect := forward_effect _ (by omega) pc left
  rw [advance_observations,effect.1,effect.2.2.1,pc,run.next.stack]

theorem Round.public {a b : RoundEvents}
    (one : Round l base state work x sk i e s a t)
    (two : Round l base state work x sk' i e s' b t') : a = b := by
  cases one with
  | pair key value =>
    cases two with
    | pair k v =>
      rw [key.setup,k.setup,key.public k,value.setup,v.setup,value.public v,value.advance,v.advance]

theorem Rounds.public {a b : List RoundEvents}
    (one : Rounds l base state work x sk s i a t)
    (two : Rounds l base state work x sk' s' i b t') : a = b := by
  induction one generalizing b t' with
  | zero => cases two; rfl
  | succ prev it run ih =>
    cases two with
    | succ right it' step =>
      have eq := Option.some.inj (it.present.symm.trans it'.present)
      cases eq
      rw [ih right,run.public step]

end Discv5.RecordBuild.ARM64
