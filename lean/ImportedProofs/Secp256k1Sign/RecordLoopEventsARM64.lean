import ImportedProofs.Secp256k1Sign.RecordStartEventsARM64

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


open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead)
open Discv5.IDVerify.ARM64 (run_cons address_effect)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.Poly1305.ARM64 (run_append)

def loopEvents (s : State) := decodedEvents (table ++ [.cbz .W64 false .x21 40]) s

theorem table_events (s : State) (read : s.mem.canRead (s.readReg64 .x19 + 496) 8 = true) :
    loopEvents s =
    [observation s.pc (s.pc + 4) s.sp s.sp [⟨false,s.readReg64 .x19 + 496,8⟩],
     observation (s.pc + 4) (s.pc + 8) s.sp s.sp,
     observation (s.pc + 8) (beginLoop s).pc s.sp s.sp] := by
  let op := Instr.ldr .W64 .X64 false .x21 (.Offset .x19 496)
  have steps : loopEvents s =
      [observation s.pc (runDecoded [op] s).pc s.sp (runDecoded [op] s).sp
        [⟨false,s.readReg64 .x19 + 496,8⟩],
       observation (runDecoded [op] s).pc (runDecoded table s).pc
        (runDecoded [op] s).sp (runDecoded table s).sp,
       observation (runDecoded table s).pc (beginLoop s).pc (runDecoded table s).sp
        (beginLoop s).sp] := by rfl
  have restored : (beginLoop s).sp = (runDecoded table s).sp := by
    rw [beginLoop,run_append]
    generalize runDecoded table s = t
    simp only [runDecoded,execInstWithSvc]
    split_ifs <;> rfl
  obtain ⟨pc,sp,_⟩ := table_effect s read
  have load : (runDecoded [op] s).pc = s.pc + 4 ∧ (runDecoded [op] s).sp = s.sp := by
    unfold op Reg.x21 Reg.x19
    rw [read_word _ _ _ _ (by decide) read]
    exact ⟨rfl,rfl⟩
  rw [steps,restored,pc,sp,load.1,load.2]

theorem loop_start {l base state work x sk s i history t}
    (h : Rounds l base state work x sk s i history t) (last : t.pc = base + 0x60) :
    s.pc = atLoop base i := by
  suffices ∀ endPC, t.pc = endPC → s.pc = (if i = 0 then endPC else base + 0x3c) by
    rw [this _ last,atLoop];split <;> rfl
  clear last
  induction h with
  | zero => intro _ eq;exact eq
  | succ prev _ one ih =>
    cases one with
    | pair first _ =>
      intro _ _
      rw [ih _ first.pc]
      simp only [Nat.succ_ne_zero,if_false]
      split <;> rfl

theorem loop_view {l x sk s t trace history u}
    (a : BeforeAssets l s) (room : Space (statePtr s) (workPtr s))
    (start : Started l x sk s)
    (run : EncodedSequence x (sequenceCall l s) t trace)
    (path : Rounds l s.pc (statePtr s) (workPtr s) x sk (beginLoop t) x.entries.length history u)
    (last : u.pc = s.pc + 0x60) :
    let pc := s.pc + 0x30
    let w := workPtr s
    loopEvents t = [observation pc (pc+4) w w [⟨false,statePtr s+496,8⟩],
      observation (pc+4) (pc+8) w w,observation (pc+8) (atLoop s.pc x.entries.length) w w] := by
  have reg : t.readReg64 .x19 = statePtr s :=
    (run.restored.2.2.2.registers 19#5 (by decide)).trans start.ptr
  have read : t.mem.canRead (t.readReg64 .x19 + 496) 8 = true := by
    rw [reg,run.memory,start.reached.memory]
    apply (Update.bytes _ _ _).readable
    apply writeWords_canRead _ _ _ 12
    apply caller_read_of_bytes
    intro j hj
    apply a.stateRead
    rw [show (496 : Address) = BitVec.ofNat 64 496 from rfl,BitVec.add_assoc,← BitVec.ofNat_add]
    exact offset_in room.stateValid (by omega)
  rw [table_events t read,reg,run.restored.1,start.reached.back,
    run.restored.2.1,start.reached.stack,loop_start path last];rfl

end Discv5.RecordBuild.ARM64
