import ImportedProofs.Secp256k1Sign.RecordRunFrameARM64

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.Hash.ARM64 (CallWords CallTrace)
open Discv5.Copy.ARM64 (Observation)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions decodedEvents)
open Discv5.IDSign.ARM64 (Nested Scheduled)
set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] reference signature wire


open Crypto.HMACSHA256.ARM64 (saveCode enter_code enteredState decodedEvents_append)
open Discv5.Hash.ARM64 (observed_save saveTrace)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov)

open Crypto.Keccak256.ARM64 (trace)
open Discv5.IDVerify.ARM64 (move_effect run_cons address_effect)
open private Discv5.RecordBuild.ARM64.allocate_effect from ImportedProofs.Secp256k1Sign.RecordEntryARM64

def incoming (l : LinkLayout) (s : State) := decodedEvents (prepare ++ [branch l .sequence]) s

def loadArgs : List Instr := [mov .x19 .x0, address .x0 .sp 0,
   .ldr .W64 .X64 false .x1 (.Offset .x19 104)]

def reserve : Instr := .addSubImm .W64 .SUB .sp .sp 2112 false

theorem load_events (s : State) :
    decodedEvents loadArgs s =
    [observation s.pc (s.pc + 4) s.sp s.sp,
     observation (s.pc + 4) (s.pc + 4 + 4) s.sp s.sp,
     observation (s.pc + 4 + 4) (runDecoded loadArgs s).pc s.sp (runDecoded loadArgs s).sp
       [⟨false,s.readReg64 .x0 + 104,8⟩]] := by
  have ptr : (runDecoded [mov .x19 .x0, address .x0 .sp 0] s).readReg64 .x19 = s.readReg64 .x0 := by
    rw [run_cons,move_effect,address_effect]
    rfl
  rw [← ptr]
  rfl

theorem jump_event (l : LinkLayout) (e : Edge) (s : State) :
    decodedEvents [branch l e] s =
      [observation s.pc (runDecoded [branch l e] s).pc s.sp s.sp] := by rfl

private theorem observations (ops : List Instr) (s : State) : decodedEvents ops s = trace ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih => simp only [decodedEvents, trace, ih]

def prepared (s : State) := runDecoded [reserve] (enteredState s 96)

theorem prepared_effect (s : State) :
    (prepared s).pc = s.pc + 28 + 4 ∧ (prepared s).sp = workPtr s ∧
    (prepared s).readReg64 .x0 = statePtr s := by
  unfold prepared reserve
  rw [Discv5.RecordBuild.ARM64.allocate_effect]
  refine ⟨rfl,?_,rfl⟩
  change s.sp - 96 - 2112 = workPtr s
  unfold workPtr;bv_omega

theorem incoming_view {l : LinkLayout} {s : State} {x sk}
    (before : BeforeAssets l s) (start : Started l x sk s) :
    let a := s.pc + 28
    let q := s.sp - 96
    let w := workPtr s
    incoming l s = saveTrace s.pc s.sp 96 ++
      [observation a (a + 4) q w,
       observation (a + 4) (a + 4 + 4) w w,
       observation (a + 4 + 4) (a + 4 + 4 + 4) w w,
       observation (a + 4 + 4 + 4) (s.pc + 0x2c) w w [⟨false,statePtr s + 104,8⟩],
       observation (s.pc + 0x2c) (target l s.pc .sequence) w w] := by
  have save := before.save
  have view := observed_save s 96 save.aligned save.frameAligned save.saved
  have step := enter_code s 96 save.aligned save.frameAligned save.saved
  have call : (runDecoded [branch l .sequence] (runDecoded prepare s)).pc = target l s.pc .sequence := by
    rw [← Crypto.Poly1305.ARM64.run_append,start.edge,start.reached.pc]
  have code : prepare = saveCode 96 ++ ([reserve] ++ loadArgs) := rfl
  have last : runDecoded loadArgs (prepared s) = runDecoded prepare s := by
    rw [code,Crypto.Poly1305.ARM64.run_append,step,Crypto.Poly1305.ARM64.run_append];rfl
  have first : decodedEvents [reserve] (enteredState s 96) =
      [observation (s.pc+28) (prepared s).pc (s.sp-96) (prepared s).sp] := by rfl
  obtain ⟨ip,top,ptr⟩ := prepared_effect s
  have sp : (runDecoded prepare s).sp = workPtr s := start.loaded.stack
  rw [incoming,decodedEvents_append,jump_event,call,start.loaded.pc,sp]
  dsimp only
  conv =>
    lhs;arg 1
    rw [code,decodedEvents_append,observations (saveCode 96),view,step,decodedEvents_append,first]
  rw [show runDecoded [reserve] (enteredState s 96) = prepared s from rfl,load_events,last,
    start.loaded.pc,sp,ip,top,ptr,List.append_assoc]
  rfl

end Discv5.RecordBuild.ARM64
