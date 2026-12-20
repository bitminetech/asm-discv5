import ImportedProofs.Secp256k1Sign.RecordChangeCostX86_64

namespace Discv5.RecordChange.X86_64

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

def pushTrace : List (GPR × Nat) → Val → Val → List Event
  | [], pc, _ => [(pc,⟨.bin .sub .q (.reg .rsp) (.imm 8),4⟩,[])]
  | item :: rest, pc, sp =>
    (pc,pushInstruction item,[⟨true,sp - 8#64,8⟩]) ::
      pushTrace rest (pc + BitVec.ofNat 64 item.2) (sp - 8#64)

theorem pushed_view (slots : List (GPR × Nat)) (s : Cpu) (live : s.ms = none) :
    publicEvents (slots.map pushInstruction ++ [⟨.bin .sub .q (.reg .rsp) (.imm 8),4⟩]) s =
      pushTrace slots s.rip (s.regs.get .rsp) := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih =>
    simp only [List.map_cons,List.cons_append,publicEvents,call_push_step s slot live]
    rw [ih _ (show (saveRegister s slot).ms = none from live)]
    rfl

theorem stack_view (s : Cpu) (live : s.ms = none) :
    publicEvents (callerEnter 8 4) s = pushTrace saveSlots s.rip s.regs.rsp :=
  pushed_view saveSlots s live

theorem leave_view (t : Cpu) (live : t.ms = none) :
    parentTrace leave t =
      (t.rip,⟨.bin .add .q (.reg .rsp) (.imm 8),4⟩,[]) ::
        popTrace returnSlots (t.rip + 4) (t.regs.rsp + 8) := by
  have form : leave.all (fun i => (wrapperShape i.op).isSome) = true := by decide +kernel
  rw [parent_events form]
  change publicEvents (⟨.bin .add .q (.reg .rsp) (.imm 8),4⟩ ::
    (returnSlots.map popInstruction ++ [⟨.ret,1⟩])) t = _
  rw [publicEvents,release_step _ _ _ live,popped_view _ _ (by exact live) (by decide +kernel)]
  rfl

def inRange (a : Addresses) (d : DataAccess) :=
  Covered (a.sp - 64) 64 d.address d.bytes ∨
  Covered (a.state + 104) 8 d.address d.bytes ∨
  d.write = false ∧ (Covered a.sp 8 d.address d.bytes ∨
    Covered a.scratch 16 d.address d.bytes ∨ Covered a.event 48 d.address d.bytes)

def contained (a : Addresses) (tr : List Event) :=
  ∀ e ∈ tr, Covered a.pc bytes.length e.1 e.2.1.len ∧ ∀ d ∈ e.2.2, inRange a d

variable {a : Addresses} {s : Cpu}

theorem Positioned.opening (h : Positioned a s .enter) :
    contained a (observedBlock s .enter) := by
  have shape : (callerEnter 8 4).all (fun i => (wrapperShape i.op).isSome) = true := by decide +kernel
  have args : (enteredCaller s 8 4).regs.rdi = a.scratch := by
    change (enteredCaller s 8 4).regs.get .rdi = _
    rw [(entered_caller_state s 8 4).2.2.1,Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ GPR.rdi)]
    exact h.inputs
  have sp : s.regs.rsp - 8#64 = a.sp - 64 + 56#64 := by
    rw [show s.regs.rsp = a.sp from h.stack];bv_omega
  have ip : s.rip = a.pc := by simpa [offset] using h.pc
  have frame := entered_caller_state s 8 4
  rw [observedBlock,block,prepare,parent_append,parent_events shape,stack_view _ h.access,
    caller_enter_execution _ _ _ h.access,arg_events _ (frame.1.trans h.access),args,frame.2.1,ip]
  simp only [pushTrace,saveSlots,sp]
  simp only [contained,inRange]
  generalize a.sp - 64 = p
  simp (config := {decide := true}) [covered_add,covered_self,move,
    pushInstruction,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem Positioned.closing (h : Positioned a s .exit) :
    contained a (observedBlock s .exit) := by
  have sp : s.regs.rsp + 8 = a.sp - 64 + 16#64 := by
    rw [show s.regs.rsp = a.sp - 56 from h.stack];bv_omega
  rw [observedBlock,block,leave_view _ h.access,h.pc,sp]
  simp only [popTrace,returnSlots,contained,inRange]
  generalize he : a.sp - 64 = p
  have ret : p + 64#64 = a.sp := by bv_omega
  simp (config := {decide := true}) [ret,covered_add,covered_self,offset,popInstruction,
    BitVec.add_assoc]

end Discv5.RecordChange.X86_64
