import ImportedProofs.Secp256k1Sign.RecordSiteCoverageX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Discv5.Baseline (Address Region)
open Crypto.X86_64 (byteView read64_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment Event)
open Discv5.IDSign.X86_64 (Nested Preserved Scheduled)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)
open Discv5.Copy.X86_64 (Observation)
open Discv5.Hash.X86_64 (allEvents)
open Discv5.IDSign.X86_64 (TextBounds)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
attribute [local irreducible] reference signature wire


open Crypto.Baseline (AccessEvent CallAccess)
variable {scope : BorrowScope} {s t u : Cpu} {l : LinkLayout} {base state work : Address}
    {x : Input} {sk : Vector UInt8 32}

open Crypto.HMACSHA256.X86_64 (saveSlots returnSlots popInstruction release_step pop_step)
open Crypto.Kzg.FrMul.X86_64 (pushInstruction call_push_step)
open Crypto.Poly1305.X86_64 (callerEnter move)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Discv5.IDSign.X86_64 (parent_events)


open Crypto.HMACSHA256.X86_64 (saveRegister restoreSlot releaseFrame)

def pushTrace : List (GPR × Nat) → Val → Val → List Event
  | [], pc, _ => [(pc,⟨.bin .sub .q (.reg .rsp) (.imm 2120),7⟩,[])]
  | item :: rest, pc, sp =>
    (pc,pushInstruction item,[⟨true,sp - 8#64,8⟩]) ::
      pushTrace rest (pc + BitVec.ofNat 64 item.2) (sp - 8#64)

def popTrace : List (GPR × Nat) → Val → Val → List Event
  | [], pc, sp => [(pc,⟨.ret,1⟩,[⟨false,sp,8⟩])]
  | item :: rest, pc, sp =>
    (pc,popInstruction item,[⟨false,sp,8⟩]) ::
      popTrace rest (pc + BitVec.ofNat 64 item.2) (sp + 8#64)

theorem pushed_view (slots : List (GPR × Nat)) (s : Cpu) (live : s.ms = none) :
    publicEvents (slots.map pushInstruction ++ [⟨.bin .sub .q (.reg .rsp) (.imm 2120),7⟩]) s =
      pushTrace slots s.rip (s.regs.get .rsp) := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih =>
    simp only [List.map_cons,List.cons_append,publicEvents,call_push_step s slot live]
    rw [ih _ (show (saveRegister s slot).ms = none from live)]
    rfl

theorem popped_view (slots : List (GPR × Nat)) (s : Cpu) (live : s.ms = none)
    (nonStack : ∀ item ∈ slots, item.1 ≠ .rsp) :
    publicEvents (slots.map popInstruction ++ [⟨.ret,1⟩]) s =
      popTrace slots s.rip (s.regs.get .rsp) := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih =>
    have ptr : (restoreSlot s slot).regs.get .rsp = s.regs.get .rsp + 8#64 := by
      simp only [restoreSlot,Regs.get_set_ne _ _ _ _ (nonStack slot (by simp)),Regs.get_set_same]
    simp only [List.map_cons,List.cons_append,publicEvents,pop_step s slot live]
    rw [ih _ (show (restoreSlot s slot).ms = none from live)
      (fun a hit => nonStack a (List.mem_cons_of_mem _ hit)),ptr]
    rfl

theorem stack_view (s : Cpu) (live : s.ms = none) :
    publicEvents (callerEnter 2120 7) s = pushTrace saveSlots s.rip s.regs.rsp :=
  pushed_view saveSlots s live

theorem leave_view (t : Cpu) (live : t.ms = none) :
    parentTrace leave t =
      (t.rip,⟨.bin .add .q (.reg .rsp) (.imm 2120),7⟩,[]) ::
        popTrace returnSlots (t.rip + 7) (t.regs.rsp + 2120) := by
  have form : leave.all (fun i => (wrapperShape i.op).isSome) = true := by decide +kernel
  rw [parent_events form]
  change publicEvents (⟨.bin .add .q (.reg .rsp) (.imm 2120),7⟩ ::
    (returnSlots.map popInstruction ++ [⟨.ret,1⟩])) t = _
  rw [publicEvents,release_step _ _ _ live,popped_view _ _ (by exact live) (by decide +kernel)]
  rfl

theorem incoming_covered {a} (before : BeforeAssets a l s) :
    BlockCovered s.rip (statePtr s) (workPtr s) (incoming l s) := by
  rw [incoming_view before,stack_view _ before.running]
  apply BlockCovered.append
  · have sp : s.regs.rsp - 8 = workPtr s + 2160 := by unfold workPtr;bv_omega
    simp only [pushTrace,saveSlots,show s.regs.rsp - 8#64 = workPtr s + 2160#64 from sp]
    simp (config := {decide := true}) [BlockCovered,DataCovered,covered_add,covered_self,extent,
      pushInstruction,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · simp (config := {decide := true}) [BlockCovered,DataCovered,covered_add,covered_self,extent,
      branch,move,BitVec.add_assoc]

theorem ReturnPath.covered (h : ReturnPath s x sk t) :
    BlockCovered s.rip (statePtr s) (workPtr s) (parentTrace leave t) := by
  rw [leave_view _ h.point.live,h.point.pc,h.point.stack]
  simp (config := {decide := true}) [BlockCovered,DataCovered,covered_add,covered_self,extent,BitVec.add_assoc,
    popTrace,returnSlots,popInstruction]

end Discv5.RecordBuild.X86_64
