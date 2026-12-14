import ImportedProofs.Discv5ENRDecode.ARM64ScheduledPublication
import Proofs.P256ModPow.ARMSystemFrame

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.AES128CTR.ARM64 (RegisterFrame preservesRegisters instruction_register_frame)
open Crypto.P256.ModPow.ARM64 (SystemFrame keepPlatformRegister)
open Crypto.Poly1305.ARM64 (localInstruction)

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

private def extraBranch : Instr → Bool
  | .bl .. | .tbz .. | .nop => true
  | _ => false

private def special (op : Instr) : Bool :=
  extraBranch op || decide (op = .dataProc2 .W64 .LSRV .x10 .x10 .x21) ||
    decide (op = .dataProc2 .W64 .LSRV .x10 .x10 .x22) ||
    decide (op = .dataProc2 .W64 .LSRV .x7 .x4 .x6) ||
    decide (op = .dataProc2 .W64 .LSRV .x7 .x6 .x7) ||
    decide (op = .dataProc2 .W64 .LSRV .x2 .x6 .x7) ||
    decide (op = .dataProc2 .W64 .LSRV .x6 .x1 .x5)

def scalarOpcode (op : Instr) : Bool :=
  (localInstruction op && preservesRegisters keepPlatformRegister op) || special op

/-- Check each decodable executable word in the restricted image, including
    all linked callees. The check does not depend on the program inputs. -/
def PlatformImage (prog : Program) (m : Memory) : Prop :=
  ∀ pc op, prog.fetchMem m pc = some op → scalarOpcode op = true

private theorem keepFields {s t : State} (x : t.readReg64 .x18 = s.readReg64 .x18)
    (v : t.vregs = s.vregs) (f : t.fpsr = s.fpsr) (tls : t.tpidrEl0 = s.tpidrEl0) :
    SystemFrame s t := by
  refine ⟨?_, v, f, tls⟩
  intro r h
  have eq : r = 18#5 := BitVec.eq_of_toNat_eq (beq_iff_eq.mp h)
  subst r
  exact x

private theorem nopPure : PureOperation .nop := by
  constructor <;> intro s <;> cases s <;> rfl

private theorem bitFrame (w : RegWidth) (nz : Bool) (r : Reg) (i : Nat) (d : BitVec 64)
    (s : State) : SystemFrame s (Crypto.ChaCha20.ARM64.execute (.tbz w nz r i d) s) := by
  rw [test_bit_step]
  split <;> apply keepFields <;> rfl

private theorem callSafe (d : BitVec 64) :
    Operation (.bl d) ∧ ∀ s, SystemFrame s (Crypto.ChaCha20.ARM64.execute (.bl d) s) := by
  refine ⟨.call d, ?_⟩
  intro s
  apply keepFields <;> rfl

private theorem nopSafe :
    Operation .nop ∧ ∀ s, SystemFrame s (Crypto.ChaCha20.ARM64.execute .nop s) := by
  refine ⟨.pure nopPure, ?_⟩
  intro s
  apply keepFields <;> rfl

private theorem branchSafe {op : Instr} (h : extraBranch op = true) :
    Operation op ∧ ∀ s, SystemFrame s (Crypto.ChaCha20.ARM64.execute op s) := by
  cases op <;> first | exact Bool.noConfusion h | skip
  case bl d => exact callSafe d
  case tbz w nz r i d => exact ⟨.pure (.testBit w nz r i d), bitFrame w nz r i d⟩
  case nop => exact nopSafe

private theorem extras {op : Instr} (h : special op = true) :
    Operation op ∧ ∀ s, SystemFrame s (replayExec op s) := by
  simp only [special, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (((((branch | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
  · exact branchSafe branch
  all_goals exact ⟨.pure (.variableShiftRight64 _ _ _), fun s => by apply keepFields <;> rfl⟩

theorem scalarOpcode_sound {op : Instr} (h : scalarOpcode op = true) :
    Operation op ∧ ∀ s, SystemFrame s (replayExec op s) := by
  rcases Bool.or_eq_true_iff.mp h with ordinary | extra
  · obtain ⟨localOp, kept⟩ := Bool.and_eq_true_iff.mp ordinary
    exact ⟨.localStep localOp, fun s => instruction_register_frame _ _ _ kept⟩
  · exact extras extra

theorem PlatformImage.scalar {prog m} (image : PlatformImage prog m) : ScalarImage prog m := by
  intro pc op fetch
  have check := image pc op fetch
  refine ⟨(scalarOpcode_sound check).1, ?_⟩
  rintro h imm rfl
  exact Bool.noConfusion check

theorem PlatformImage.stable {prog op} {s : State} (image : PlatformImage prog s.mem)
    (ok : Operation op) (live : (replayExec op s).status = .Running) :
    PlatformImage prog (replayExec op s).mem := by
  intro pc next fetched
  apply image pc next
  apply scalarFetch fetched
  intro p executable
  rw [scalarPerm ok] at executable
  refine ⟨executable, ?_⟩
  have cell := scalarOutside ok s live p (by
    intro write
    have h := scalarWrite ok live write
    simp [executable] at h)
  unfold Memory.read8
  rw [cell]

theorem ScalarTrace.platform {prog s trace out} (run : ScalarTrace prog s trace out)
    (loaded : PlatformImage prog s.mem) : SystemFrame s out := by
  induction run with
  | done => exact RegisterFrame.refl _ _
  | next ok _ fetch tail ih =>
    exact ((scalarOpcode_sound (loaded _ _ fetch)).2 _).trans (ih (loaded.stable ok tail.live))

end Discv5.ENRDecode.ARM64
