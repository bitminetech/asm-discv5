import ImportedProofs.Secp256k1Sign.InitReportX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeScopeX86_64

namespace Discv5.Init.X86_64

open X86
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.X86_64 (Covered covered_add covered_self parent_append popTrace popped_view)
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.Poly1305.X86_64 (enteredCaller entered_caller_state caller_enter_execution)
set_option maxRecDepth 46000
set_option maxHeartbeats 6800000

open Crypto.HMACSHA256.X86_64 (saveSlots returnSlots popInstruction release_step pop_step)
open Crypto.Kzg.FrMul.X86_64 (pushInstruction call_push_step)
open Crypto.Poly1305.X86_64 (callerEnter move)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Discv5.IDSign.X86_64 (parent_events)


open Crypto.HMACSHA256.X86_64 (saveRegister restoreSlot releaseFrame)

open Crypto.Baseline (BorrowScope AccessEvent)
variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel}
    {s t : Cpu} {a : Config} {l : LinkLayout} {scope : BorrowScope}

def pushTrace : List (GPR × Nat) → Val → Val → List Event
  | [], pc, _ => [(pc,⟨.bin .sub .q (.reg .rsp) (.imm 2168),7⟩,[])]
  | item :: rest, pc, sp =>
    (pc,pushInstruction item,[⟨true,sp - 8#64,8⟩]) ::
      pushTrace rest (pc + BitVec.ofNat 64 item.2) (sp - 8#64)

theorem pushed_view (slots : List (GPR × Nat)) (s : Cpu) (live : s.ms = none) :
    publicEvents (slots.map pushInstruction ++ [⟨.bin .sub .q (.reg .rsp) (.imm 2168),7⟩]) s =
      pushTrace slots s.rip (s.regs.get .rsp) := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih =>
    simp only [List.map_cons,List.cons_append,publicEvents,call_push_step s slot live]
    rw [ih _ (show (saveRegister s slot).ms = none from live)]
    rfl

theorem stack_view (s : Cpu) (live : s.ms = none) :
    publicEvents (callerEnter 2168 7) s = pushTrace saveSlots s.rip s.regs.rsp :=
  pushed_view saveSlots s live

theorem leave_view (t : Cpu) (live : t.ms = none) :
    parentTrace leave t =
      (t.rip,⟨.bin .add .q (.reg .rsp) (.imm 2168),7⟩,[]) ::
        popTrace returnSlots (t.rip + 7) (t.regs.rsp + 2168) := by
  have form : leave.all (fun i => (wrapperShape i.op).isSome) = true := by decide +kernel
  rw [parent_events form]
  change publicEvents (⟨.bin .add .q (.reg .rsp) (.imm 2168),7⟩ ::
    (returnSlots.map popInstruction ++ [⟨.ret,1⟩])) t = _
  rw [publicEvents,release_step _ _ _ live,popped_view _ _ (by exact live) (by decide +kernel)]
  rfl

def inRange (f : Frame) (d : DataAccess) :=
  Covered f.sp 2216 d.address d.bytes ∨ Covered (f.sp - 8) 8 d.address d.bytes ∨
  d.write = false ∧ (Covered (f.sp + 2216) 8 d.address d.bytes ∨ Covered f.config 152 d.address d.bytes)

def contained (f : Frame) (tr : List Event) :=
  ∀ e ∈ tr, Covered f.base extent e.1 e.2.1.len ∧ ∀ d ∈ e.2.2, inRange f d

theorem entry_range (h : Launch p s a) : contained f (parentTrace prepare s) := by
  have shape : (callerEnter 2168 7).all (fun i => (wrapperShape i.op).isSome) = true := by decide +kernel
  have sp : s.regs.rsp - 8#64 = f.sp + 2208#64 := by
    rw [← h.matchFrame,frame];change s.regs.rsp - 8 = s.regs.rsp - 2216 + 2208
    bv_omega
  have ip : s.rip = f.base := by rw [← h.matchFrame];rfl
  have post := entered_caller_state s 2168 7
  rw [prepare_shape,parent_append,parent_events shape,stack_view _ h.live,
    caller_enter_execution _ _ _ h.live,arguments_events _ (post.1.trans h.live),post.2.1,ip]
  simp only [pushTrace,saveSlots,sp]
  simp (config := {decide := true}) [contained,inRange,covered_add,covered_self,move,linear,arguments,
    pushInstruction,BitVec.sub_eq_add_neg,BitVec.add_assoc,extent]

theorem exit_range (h : Closing f t (code a)) : contained f (parentTrace leave t) := by
  have sp : t.regs.rsp = f.sp := h.stack
  rw [leave_view _ h.live,h.pc,sp]
  simp (config := {decide := true}) [popTrace,returnSlots,contained,inRange,covered_add,covered_self,
    popInstruction,BitVec.add_assoc,extent]

end Discv5.Init.X86_64
