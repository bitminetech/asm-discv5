import ImportedProofs.Secp256k1Verify.X86_64.Replay

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller callerStack entered_caller_state
  caller_enter_execution execute_append move move_effect)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

def arguments : List Instr :=
  [move .r12 .rdi, move .r13 .rsi, move .r14 .rdx, move .rbx .rcx,
    ⟨.lea .q .r15 {ripRel := true, disp := 0x180c#64}, 7⟩,
    ⟨.lea .q .rdi {base := some .rsp}, 4⟩, move .rsi .r12]
def entry : List Instr := callerEnter 840 7 ++ arguments
def liftBranch : Instr := ⟨.call (.rel 0x440#64), 5⟩

theorem lift_branch_checked : decodeAt 0x2b = some liftBranch := by decide +kernel

structure Entered (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 0x2b#64
  stack : t.regs.get .rsp = s.regs.get .rsp - 888#64
  savedOutput : t.regs.get .rbx = s.regs.get .rcx
  hashPointer : t.regs.get .r13 = s.regs.get .rsi
  signaturePointer : t.regs.get .r14 = s.regs.get .rdx
  orderPointer : t.regs.get .r15 = s.rip + 0x1830#64
  input : t.regs.get .rsi = s.regs.get .rdi
  work : t.regs.get .rdi = s.regs.get .rsp - 888#64
  memory : t.mem = pushedMemory s 6
  live : t.ms = none

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
set_option linter.unusedSimpArgs false in
theorem entry_effect (s : Cpu) (live : s.ms = none) : Entered s (execute entry s) := by
  rw [entry, execute_append, caller_enter_execution _ _ _ live]
  let framed := enteredCaller s 840 7
  have entered := entered_caller_state s 840 7
  have address : framed.rip = s.rip + 17#64 := entered.2.1
  have stack : framed.regs.get .rsp = s.regs.get .rsp - 888#64 := by
    change (enteredCaller s 840 7).regs.get .rsp = _
    rw [entered.2.2.1, Regs.get_set_same, callerStack, BitVec.sub_sub]
    rfl
  have input : framed.regs.get .rdi = s.regs.get .rdi := by
    change (enteredCaller s 840 7).regs.get .rdi = _
    rw [entered.2.2.1, Regs.get_set_ne _ _ _ _ (by decide)]
  have output : framed.regs.get .rsi = s.regs.get .rsi := by
    change (enteredCaller s 840 7).regs.get .rsi = _
    rw [entered.2.2.1, Regs.get_set_ne _ _ _ _ (by decide)]
  have signature : framed.regs.get .rdx = s.regs.get .rdx := by
    change (enteredCaller s 840 7).regs.get .rdx = _
    rw [entered.2.2.1, Regs.get_set_ne _ _ _ _ (by decide)]
  have destination : framed.regs.get .rcx = s.regs.get .rcx := by
    change (enteredCaller s 840 7).regs.get .rcx = _
    rw [entered.2.2.1, Regs.get_set_ne _ _ _ _ (by decide)]
  have memory : framed.mem = pushedMemory s 6 := entered.2.2.2
  have running : framed.ms = none := entered.1.trans live
  change Entered s (execute arguments framed)
  simp only [arguments, execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ .r12 .rdi running]
  rw [move_effect _ .r13 .rsi (by exact running)]
  rw [move_effect _ .r14 .rdx (by exact running)]
  rw [move_effect _ .rbx .rcx (by exact running)]
  rw [step_lea .q .r15 _ (by exact running) rfl]
  rw [step_lea .q .rdi _ (by exact running) rfl]
  rw [move_effect _ .rsi .r12 (by exact running)]
  constructor <;>
    simp (config := {decide := true}) [running, address, stack, input, output, signature, destination,
      memory, Ea.offset, Value.writeView_q, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem entry_checked : checkPath 0 entry = true := by decide +kernel

end Discv5.Imported.Secp256k1Verify.X86_64

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.X86_64.Linked (LinkedReplay)

def liftState (s : Cpu) : Cpu := X86.step liftBranch (execute entry s)

def liftCallEvents (s : Cpu) : List Crypto.X86_64.Event :=
  parentTrace entry s ++ [((execute entry s).rip, liftBranch,
    [⟨true, (execute entry s).regs.get .rsp - 8#64, 8⟩])]

structure LiftArguments (s : Cpu) : Prop where
  target : (liftState s).rip = s.rip + 0x470#64
  stack : (liftState s).regs.get .rsp = s.regs.get .rsp - 896#64
  input : (liftState s).regs.get .rsi = s.regs.get .rdi
  work : (liftState s).regs.get .rdi = s.regs.get .rsp - 888#64
  savedOutput : (liftState s).regs.get .rbx = s.regs.get .rcx
  hashPointer : (liftState s).regs.get .r13 = s.regs.get .rsi
  signaturePointer : (liftState s).regs.get .r14 = s.regs.get .rdx
  orderPointer : (liftState s).regs.get .r15 = s.rip + 0x1830#64
  memory : (liftState s).mem = (Crypto.HMACSHA256.X86_64.pushedMemory s 6).writeSize .q
    (s.regs.get .rsp - 896#64) (s.rip + 0x30#64)
  live : (liftState s).ms = none

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem lift_arguments (s : Cpu) (live : s.ms = none)
    (canonicalTarget : canonical (s.rip + 0x470#64) = true) : LiftArguments s := by
  have opened := entry_effect s live
  let t := execute entry s
  have childPC : t.rip + 5#64 + 0x440#64 = s.rip + 0x470#64 := by
    rw [show t.rip = _ from opened.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have returnPC : t.rip + 5#64 = s.rip + 0x30#64 := by
    rw [show t.rip = _ from opened.pc, BitVec.add_assoc]
    rfl
  have childSP : t.regs.get .rsp - 8#64 = s.regs.get .rsp - 896#64 := by
    rw [show t.regs.get .rsp = _ from opened.stack, BitVec.sub_sub]
    rfl
  constructor
  all_goals simp only [liftState, liftBranch, step_call_rel _ opened.live (childPC.symm ▸ canonicalTarget)]
  · exact childPC
  · rw [Regs.get_set_same]
    exact childSP
  · rw [Regs.get_set_ne _ _ _ _ (by decide), opened.input]
  · rw [Regs.get_set_ne _ _ _ _ (by decide), opened.work]
  · rw [Regs.get_set_ne _ _ _ _ (by decide), opened.savedOutput]
  · rw [Regs.get_set_ne _ _ _ _ (by decide), opened.hashPointer]
  · rw [Regs.get_set_ne _ _ _ _ (by decide), opened.signaturePointer]
  · rw [Regs.get_set_ne _ _ _ _ (by decide), opened.orderPointer]
  · change t.mem.writeSize .q (t.regs.get .rsp - 8#64) (t.rip + 5#64) = _
    rw [show t.mem = _ from opened.memory, childSP, returnPC]
  · exact opened.live

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem lift_prefix {s : Cpu} {a : Authority} (live : s.ms = none)
    (loadedText : loaded instructions s.rip s) (code : CodeAuthority instructions s.rip a)
    (grants : DataGrants a entry s)
    (slot : ∀ p, DataByte ⟨true, s.regs.get .rsp - 896#64, 8⟩ p →
      canonical p = true ∧ a.writable p) :
    LinkedReplay (family s.rip) a s (liftCallEvents s) (liftState s) := by
  have opened := entry_effect s live
  let t := execute entry s
  have initial : s.rip = s.rip + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  have enter := path_replay entry_checked initial loadedText code grants opened.live
  have checked : Crypto.X86_64.FieldReplay.decodeAt decodeChunk instructions 0x2b =
      some liftBranch := lift_branch_checked
  have retained := enter.keeps_code ⟨code.code, code.separate⟩ loadedText
  have fetched := fetch_loaded retained opened.pc (by decide : 0x2b < 2 ^ 64) checked
  have childSP : t.regs.get .rsp - 8#64 = s.regs.get .rsp - 896#64 := by
    rw [show t.regs.get .rsp = _ from opened.stack, BitVec.sub_sub]
    rfl
  have permitted : PermittedAccesses a t liftBranch [⟨true, t.regs.get .rsp - 8#64, 8⟩] := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨j, inside, rfl⟩
      change j < 5 at inside
      rw [show t.rip = _ from opened.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact code.code _ (by change 0x2b + j < 0x46d; omega)
    · intro access selected p hp
      rcases List.mem_singleton.mp selected with rfl
      apply slot p
      simpa only [childSP] using hp
  exact enter.append (wrapper_step opened.live fetched (.call 0x440#64) rfl permitted)

end Discv5.Imported.Secp256k1Verify.X86_64
