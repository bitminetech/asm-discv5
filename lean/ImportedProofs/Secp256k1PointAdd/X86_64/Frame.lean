import ImportedProofs.Secp256k1PointAdd.X86_64.Child

namespace Discv5.Imported.Secp256k1PointAdd.X86_64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller callerStack entered_caller_state
  caller_enter_execution execute_append move move_effect)
open Crypto.HMACSHA256.X86_64 (pushedMemory returnCode return_run restoredState
  restored_stack_and_link)
open Crypto.X25519.Invert.X86_64 (copyPrefix copy_prefix CopyResult)

def setup : List Instr :=
  [move .rbx .rdi, ⟨.lea .q .r15 {ripRel := true, disp := 0xeed}, 7⟩,
   ⟨.lea .q .r14 {ripRel := true, disp := 0xff6}, 7⟩]

inductive Input where
  | first | second

def Input.register : Input → GPR
  | .first => .rsi
  | .second => .rdx

def Input.offset : Input → Nat
  | .first => 0
  | .second => 96

def captureLoads (i : Nat) : Nat := if i = 0 then 3 else 4

def captureStores : Input → Nat → Nat
  | .first => fun i => if i = 0 then 4 else 5
  | .second => fun i => if i < 4 then 5 else 8

def captureSide (input : Input) : List Instr :=
  copyPrefix input.register .rsp 0 input.offset captureLoads (captureStores input) 12

def capture : List Instr := captureSide .first ++ captureSide .second

def publish : List Instr :=
  copyPrefix .rsp .rbx 352 0 (fun _ => 8) (fun i => if i = 0 then 3 else 4) 12

def unwind : List Instr := returnCode 456 7

theorem entry_shape : entry = (callerEnter 456 7 ++ setup) ++ capture := by decide +kernel

theorem leave_shape : leave = publish ++ unwind := by decide +kernel

structure Opened (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 34#64
  stack : t.regs.get .rsp = s.regs.get .rsp - 504#64
  source : ∀ input : Input, t.regs.get input.register = s.regs.get input.register
  destination : t.regs.get .rbx = s.regs.get .rdi
  modulus : t.regs.get .r15 = s.rip + BitVec.ofNat 64 modulusOffset
  b3 : t.regs.get .r14 = s.rip + BitVec.ofNat 64 b3Offset
  memory : t.mem = pushedMemory s 6
  live : t.ms = none

private theorem setup_effect (s : Cpu) (live : s.ms = none) :
    let t := execute setup s
    t.rip = s.rip + 17#64 ∧ t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rsi = s.regs.get .rsi ∧ t.regs.get .rdx = s.regs.get .rdx ∧
    t.regs.get .rbx = s.regs.get .rdi ∧
    t.regs.get .r15 = s.rip + 0xef7#64 ∧ t.regs.get .r14 = s.rip + 0x1007#64 ∧
    t.mem = s.mem ∧ t.ms = none := by
  simp only [setup, execute, List.foldl_cons, List.foldl_nil, move_effect, live]
  rw [step_lea .q .r15 _ (by rfl) rfl, step_lea .q .r14 _ (by rfl) rfl]
  simp (config := {decide := true}) [Value.writeView_q, Ea.offset, Regs.get_set_ne,
    Regs.get_set_same, BitVec.add_assoc]

theorem opened (s : Cpu) (live : s.ms = none) : Opened s (execute (callerEnter 456 7 ++ setup) s) := by
  rw [execute_append, caller_enter_execution _ _ _ live]
  let framed := enteredCaller s 456 7
  obtain ⟨frameLive, framePc, frameRegs, frameMem⟩ := entered_caller_state s 456 7
  obtain ⟨pc, stack, input, input₂, output, table, constant, memory, status⟩ :=
    setup_effect framed (frameLive.trans live)
  have sp : framed.regs.get .rsp = s.regs.get .rsp - 504#64 := by
    change (enteredCaller s 456 7).regs.get .rsp = _
    rw [frameRegs, Regs.get_set_same, callerStack, BitVec.sub_sub]
    rfl
  have src : framed.regs.get .rsi = s.regs.get .rsi := by
    change (enteredCaller s 456 7).regs.get .rsi = _
    rw [frameRegs, Regs.get_set_ne _ _ _ _ (by decide)]
  have src₂ : framed.regs.get .rdx = s.regs.get .rdx := by
    change (enteredCaller s 456 7).regs.get .rdx = _
    rw [frameRegs, Regs.get_set_ne _ _ _ _ (by decide)]
  have dst : framed.regs.get .rdi = s.regs.get .rdi := by
    change (enteredCaller s 456 7).regs.get .rdi = _
    rw [frameRegs, Regs.get_set_ne _ _ _ _ (by decide)]
  refine ⟨?_, stack.trans sp, (fun side => by cases side; exact input.trans src; exact input₂.trans src₂), output.trans dst, ?_, ?_, memory.trans frameMem, status⟩
  · rw [pc, framePc, BitVec.add_assoc]
    rfl
  · rw [table, framePc, BitVec.add_assoc]
    rfl
  · rw [constant, framePc, BitVec.add_assoc]
    rfl

theorem publish_effect (s : Cpu) (live : s.ms = none)
    (separate : ∀ i < 12, ∀ j : Fin 8,
      96 ≤ (s.regs.get .rsp + BitVec.ofNat 64 (352 + 8 * i) + BitVec.ofNat 64 j.val - s.regs.get .rbx).toNat) :
    CopyResult s (execute publish s) .rsp .rbx 352 0 12 := by
  exact copy_prefix s .rsp .rbx 352 0 _ _ 12 live (by decide) (by decide) (by simpa using separate)

theorem unwind_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + 504#64)) = true) :
    execute unwind s = restoredState s 456 7 := return_run s 456 7 live (by simpa [BitVec.add_assoc] using target)

end Discv5.Imported.Secp256k1PointAdd.X86_64
