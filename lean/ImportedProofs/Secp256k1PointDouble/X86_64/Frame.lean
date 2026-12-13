import ImportedProofs.Secp256k1PointDouble.X86_64.Child

namespace Discv5.Imported.Secp256k1PointDouble.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller callerStack entered_caller_state
  caller_enter_execution execute_append move move_effect)
open Crypto.HMACSHA256.X86_64 (pushedMemory returnCode return_run restoredState
  restored_stack_and_link)
open Crypto.X25519.Invert.X86_64 (copyPrefix copy_prefix CopyResult)

def setup : List Instr :=
  [move .rbx .rdi, ⟨.lea .q .r15 {ripRel := true, disp := 0x94d}, 7⟩,
   ⟨.lea .q .r14 {ripRel := true, disp := 0xa56}, 7⟩]

def capture : List Instr :=
  copyPrefix .rsi .rsp 0 0 (fun i => if i = 0 then 3 else 4) (fun i => if i = 0 then 4 else 5) 12

def publish : List Instr :=
  copyPrefix .rsp .rbx 192 0 (fun _ => 8) (fun i => if i = 0 then 3 else 4) 12

def unwind : List Instr := returnCode 296 7

theorem entry_shape : entry = (callerEnter 296 7 ++ setup) ++ capture := by decide +kernel

theorem leave_shape : leave = publish ++ unwind := by decide +kernel

structure Opened (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 34#64
  stack : t.regs.get .rsp = s.regs.get .rsp - 344#64
  source : t.regs.get .rsi = s.regs.get .rsi
  destination : t.regs.get .rbx = s.regs.get .rdi
  modulus : t.regs.get .r15 = s.rip + BitVec.ofNat 64 modulusOffset
  b3 : t.regs.get .r14 = s.rip + BitVec.ofNat 64 b3Offset
  memory : t.mem = pushedMemory s 6
  live : t.ms = none

private theorem setup_effect (s : Cpu) (live : s.ms = none) :
    let t := execute setup s
    t.rip = s.rip + 17#64 ∧ t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rsi = s.regs.get .rsi ∧ t.regs.get .rbx = s.regs.get .rdi ∧
    t.regs.get .r15 = s.rip + 0x957#64 ∧ t.regs.get .r14 = s.rip + 0xa67#64 ∧
    t.mem = s.mem ∧ t.ms = none := by
  simp only [setup, execute, List.foldl_cons, List.foldl_nil, move_effect, live]
  rw [step_lea .q .r15 _ (by rfl) rfl, step_lea .q .r14 _ (by rfl) rfl]
  simp (config := {decide := true}) [Value.writeView_q, Ea.offset, Regs.get_set_ne,
    Regs.get_set_same, BitVec.add_assoc]

theorem opened (s : Cpu) (live : s.ms = none) : Opened s (execute (callerEnter 296 7 ++ setup) s) := by
  rw [execute_append, caller_enter_execution _ _ _ live]
  let framed := enteredCaller s 296 7
  obtain ⟨frameLive, framePc, frameRegs, frameMem⟩ := entered_caller_state s 296 7
  obtain ⟨pc, stack, input, output, table, constant, memory, status⟩ :=
    setup_effect framed (frameLive.trans live)
  have sp : framed.regs.get .rsp = s.regs.get .rsp - 344#64 := by
    change (enteredCaller s 296 7).regs.get .rsp = _
    rw [frameRegs, Regs.get_set_same, callerStack, BitVec.sub_sub]
    rfl
  have src : framed.regs.get .rsi = s.regs.get .rsi := by
    change (enteredCaller s 296 7).regs.get .rsi = _
    rw [frameRegs, Regs.get_set_ne _ _ _ _ (by decide)]
  have dst : framed.regs.get .rdi = s.regs.get .rdi := by
    change (enteredCaller s 296 7).regs.get .rdi = _
    rw [frameRegs, Regs.get_set_ne _ _ _ _ (by decide)]
  refine ⟨?_, stack.trans sp, input.trans src, output.trans dst, ?_, ?_, memory.trans frameMem, status⟩
  · rw [pc, framePc, BitVec.add_assoc]
    rfl
  · rw [table, framePc, BitVec.add_assoc]
    rfl
  · rw [constant, framePc, BitVec.add_assoc]
    rfl

theorem capture_effect (s : Cpu) (live : s.ms = none)
    (separate : ∀ i < 12, ∀ j : Fin 8,
      96 ≤ (s.regs.get .rsi + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j.val - s.regs.get .rsp).toNat) :
    CopyResult s (execute capture s) .rsi .rsp 0 0 12 := by
  exact copy_prefix s .rsi .rsp 0 0 _ _ 12 live (by decide) (by decide) (by simpa using separate)

theorem publish_effect (s : Cpu) (live : s.ms = none)
    (separate : ∀ i < 12, ∀ j : Fin 8,
      96 ≤ (s.regs.get .rsp + BitVec.ofNat 64 (192 + 8 * i) + BitVec.ofNat 64 j.val - s.regs.get .rbx).toNat) :
    CopyResult s (execute publish s) .rsp .rbx 192 0 12 := by
  exact copy_prefix s .rsp .rbx 192 0 _ _ 12 live (by decide) (by decide) (by simpa using separate)

theorem unwind_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + 344#64)) = true) :
    execute unwind s = restoredState s 296 7 := return_run s 296 7 live (by simpa [BitVec.add_assoc] using target)

end Discv5.Imported.Secp256k1PointDouble.X86_64
