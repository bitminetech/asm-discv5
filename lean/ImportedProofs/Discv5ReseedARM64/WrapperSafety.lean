import ImportedProofs.Discv5ReseedARM64.WrapperResult
import ImportedProofs.Discv5ARM64SHA256Schedule

namespace Discv5.Reseed.ARM64
open Arm64 Crypto.Baseline Crypto.ARM64.Imported Discv5.ARM64.SHA256

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

structure PublicEntry (s t : State) : Prop where
  state : s.readReg64 .x0 = t.readReg64 .x0
  entropy : s.readReg64 .x1 = t.readReg64 .x1
  stack : s.sp = t.sp
  returnPC : s.readReg64 .x30 = t.readReg64 .x30

theorem child_public_context {base target : Word} {branch : BitVec 32} {s t : State}
    (left : Entry base target branch s) (right : Entry base target branch t)
    (samePublic : PublicEntry s t) :
    SameDisclosureContext (childState s target) (childState t target) (message s) (message t) := by
  obtain ⟨lsp, lx0, lx1, lr, _, _⟩ := child_registers left
  obtain ⟨rsp, rx0, rx1, rr, _, _⟩ := child_registers right
  have stack : privateSP s = privateSP t := by unfold privateSP; rw [samePublic.stack]
  have output : keyAddress s = keyAddress t := by unfold keyAddress; rw [samePublic.state]
  have lcount : (message s).bytes.size = 64 := byteList_count (initialKey s) (initialEntropy s)
  have rcount : (message t).bytes.size = 64 := byteList_count (initialKey t) (initialEntropy t)
  refine
    { input := lx0.trans (stack.trans rx0.symm)
      output := lx1.trans (output.trans rx1.symm)
      stack := lsp.trans (stack.trans rsp.symm)
      link := lr.trans rr.symm
      offset := by change (24 : Nat) = 24; rfl
      count := lcount.trans rcount.symm }

theorem reseed_child_public {base target : Word} {branch : BitVec 32} {s t leftOut rightOut : State}
    {leftFP rightFP : BitVec 32} {leftTrace rightTrace : List InstructionObservation}
    (left : Entry base target branch s) (right : Entry base target branch t)
    (samePublic : PublicEntry s t)
    (leftResult : SerialReseed base target branch s leftOut leftFP leftTrace)
    (rightResult : SerialReseed base target branch t rightOut rightFP rightTrace) :
    leftTrace = rightTrace := by
  obtain ⟨l, _, lcall⟩ := leftResult.importedTrace
  obtain ⟨r, _, rcall⟩ := rightResult.importedTrace
  exact sha_linked_public target _ _ l r (message s) (message t) 88 88 leftFP rightFP leftTrace rightTrace
    (child_permissions left) (child_permissions right) lcall rcall (child_public_context left right samePublic)

theorem reseed_child_phased {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s)
    (environment : DynamicEnvironment target (childState s target) 88) :
    let t := childState s target
    let msg := message s
    ∃ call : ConcurrentCallCore target t msg 88 (modelAuthority t.mem) environment,
      ScheduledCallGuarantees target t msg 88 (modelAuthority t.mem) environment call ∧
      ConcurrentReadonlyBorrows target t msg 88 (modelAuthority t.mem) environment call ∧
      runScheduledToReturn (program target) environment.advance (shaFuel msg) 0 (logicalState target t msg) =
        some (call.schedule.actualOut, call.observations) :=
  sha_concurrent_contract target (childState s target) (message s) 88 (child_permissions entry) environment

theorem reseed_child_scheduled {base target : Word} {branch : BitVec 32} {s out : State}
    {fpcr : BitVec 32} {trace : List InstructionObservation}
    (entry : Entry base target branch s)
    (serial : SerialReseed base target branch s out fpcr trace)
    (environment : BorrowEnvironment (shaBorrowScope target (childState s target) 88) (fun _ => True))
    (tick : Nat) :
    let t := childState s target
    let msg := message s
    let code := wholeCallCode (BitVec.ofNat 64 msg.bytes.size)
    ∃ after, ScheduledWords environment target tick code t after trace ∧
      runScheduledToReturn (program target) environment.advance (shaFuel msg) tick t = some (after, trace) ∧
      RaceFreeScheduledPath environment tick code t trace ∧ ModeledCPUABI t after ∧
      memoryBytes32 after.mem (keyAddress s) = (reference (initialKey s) (initialEntropy s)).map UInt8.toBitVec := by
  obtain ⟨original, _, linked⟩ := serial.importedTrace
  obtain ⟨after, steps, done, race, _, _, abi, digest⟩ :=
    sha_linked_scheduled target (childState s target) original (message s) 88 fpcr trace
      (child_permissions entry) (child_loaded entry) linked environment tick
  refine ⟨after, steps, done, race, abi, ?_⟩
  rw [← (child_registers entry).2.2.1]
  exact digest

end Discv5.Reseed.ARM64
