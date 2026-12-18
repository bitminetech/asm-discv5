import ImportedProofs.Secp256k1ECDH.X86_64.Dispatch

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller callerStack entered_caller_state
  caller_enter_execution execute_append move move_effect)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

open Secp256k1PointAffine.X86_64 (leaq)

def arguments : List Instr := [move .rbx .rdi, move .rbp .rsi, move .r12 .rdx, leaq .rdi .rsp 0, move .rsi .rbx]
def entry : List Instr := callerEnter 296 7 ++ arguments
structure Entered (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 0x21#64
  stack : t.regs.get .rsp = s.regs.get .rsp - 344#64
  scalar : t.regs.get .rbp = s.regs.get .rsi
  savedOutput : t.regs.get .r12 = s.regs.get .rdx
  input : t.regs.get .rsi = s.regs.get .rdi
  work : t.regs.get .rdi = s.regs.get .rsp - 344#64
  memory : t.mem = pushedMemory s 6
  live : t.ms = none

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
set_option linter.unusedSimpArgs false in
theorem entry_effect (s : Cpu) (live : s.ms = none) : Entered s (execute entry s) := by
  rw [entry, execute_append, caller_enter_execution _ _ _ live]
  let framed := enteredCaller s 296 7
  have entered := entered_caller_state s 296 7
  have address : framed.rip = s.rip + 17#64 := entered.2.1
  have stack : framed.regs.get .rsp = s.regs.get .rsp - 344#64 := by
    change (enteredCaller s 296 7).regs.get .rsp = _
    rw [entered.2.2.1, Regs.get_set_same, callerStack, BitVec.sub_sub]
    rfl
  have input : framed.regs.get .rdi = s.regs.get .rdi := by
    change (enteredCaller s 296 7).regs.get .rdi = _
    rw [entered.2.2.1, Regs.get_set_ne _ _ _ _ (by decide)]
  have output : framed.regs.get .rsi = s.regs.get .rsi := by
    change (enteredCaller s 296 7).regs.get .rsi = _
    rw [entered.2.2.1, Regs.get_set_ne _ _ _ _ (by decide)]
  have dest : framed.regs.get .rdx = s.regs.get .rdx := by
    change (enteredCaller s 296 7).regs.get .rdx = _
    rw [entered.2.2.1, Regs.get_set_ne _ _ _ _ (by decide)]
  have memory : framed.mem = pushedMemory s 6 := entered.2.2.2
  have running : framed.ms = none := entered.1.trans live
  change Entered s (execute arguments framed)
  simp only [arguments, execute, List.foldl_cons, List.foldl_nil, move_effect, running]
  rw [leaq, step_lea _ _ _ (by rfl) rfl]
  simp only [move_effect]
  constructor <;>
    simp (config := {decide := true}) [running, address, stack, input, output, dest, memory, Ea.offset, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView_q, Value.trunc_q,
      Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem entry_checked : checkFragment 0 entry = true := by decide +kernel

end Discv5.Imported.Secp256k1ECDH.X86_64

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)


def liftState (s : Cpu) : Cpu := X86.step liftBranch (execute entry s)

def liftCallEvents (s : Cpu) : List Crypto.X86_64.Event :=
  publicEvents entry s ++ [((execute entry s).rip, liftBranch,
    [⟨true, (execute entry s).regs.get .rsp - 8#64, 8⟩])]

structure LiftArguments (s : Cpu) : Prop where
  target : (liftState s).rip = s.rip + 0xed0#64
  stack : (liftState s).regs.get .rsp = s.regs.get .rsp - 352#64
  input : (liftState s).regs.get .rsi = s.regs.get .rdi
  work : (liftState s).regs.get .rdi = s.regs.get .rsp - 344#64
  scalar : (liftState s).regs.get .rbp = s.regs.get .rsi
  savedOutput : (liftState s).regs.get .r12 = s.regs.get .rdx
  memory : (liftState s).mem = (Crypto.HMACSHA256.X86_64.pushedMemory s 6).writeSize .q
    (s.regs.get .rsp - 352#64) (s.rip + 0x26#64)
  live : (liftState s).ms = none

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem lift_arguments (s : Cpu) (live : s.ms = none)
    (canonicalTarget : canonical (s.rip + 0xed0#64) = true) : LiftArguments s := by
  have opened := entry_effect s live
  let t := execute entry s
  have childPC : t.rip + 5#64 + 0xeaa#64 = s.rip + 0xed0#64 := by
    rw [show t.rip = _ from opened.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have returnPC : t.rip + 5#64 = s.rip + 0x26#64 := by
    rw [show t.rip = _ from opened.pc, BitVec.add_assoc]
    rfl
  have childSP : t.regs.get .rsp - 8#64 = s.regs.get .rsp - 352#64 := by
    rw [show t.regs.get .rsp = _ from opened.stack, BitVec.sub_sub]
    rfl
  constructor
  all_goals simp only [liftState, liftBranch, step_call_rel _ opened.live (childPC.symm ▸ canonicalTarget)]
  · exact childPC
  · rw [Regs.get_set_same]
    exact childSP
  · rw [Regs.get_set_ne _ _ _ _ (by decide), opened.input]
  · rw [Regs.get_set_ne _ _ _ _ (by decide), opened.work]
  · rw [Regs.get_set_ne _ _ _ _ (by decide), opened.scalar]
  · rw [Regs.get_set_ne _ _ _ _ (by decide), opened.savedOutput]
  · change t.mem.writeSize .q (t.regs.get .rsp - 8#64) (t.rip + 5#64) = _
    rw [show t.mem = _ from opened.memory, childSP, returnPC]
  · exact opened.live

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem lift_prefix {s : Cpu} {a : Authority} (live : s.ms = none)
    (loadedText : loaded instructions s.rip s) (code : CodeAuthority instructions s.rip a)
    (grants : DataGrants a entry s)
    (slot : ∀ p, DataByte ⟨true, s.regs.get .rsp - 352#64, 8⟩ p →
      canonical p = true ∧ a.writable p) :
    LinkedReplay (familyAt s.rip) a s (liftCallEvents s) (liftState s) := by
  have opened := entry_effect s live
  let t := execute entry s
  have initial : s.rip = s.rip + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  have enter := (wrapper_fragment_traced entry_checked initial loadedText code grants opened.live).1
  have retained := enter.keeps_code code loadedText
  have childSP : t.regs.get .rsp - 8#64 = s.regs.get .rsp - 352#64 := by
    rw [show t.regs.get .rsp = _ from opened.stack, BitVec.sub_sub]
    rfl
  refine enter.append (call_replay (off := liftCall) opened.pc retained code opened.live
    (by decide) (by decide) call_decoding.1 ?_)
  intro p hp
  apply slot p
  rw [← childSP]
  exact hp

end Discv5.Imported.Secp256k1ECDH.X86_64
