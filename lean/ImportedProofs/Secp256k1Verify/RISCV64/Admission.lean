import ImportedProofs.Secp256k1Verify.RISCV64.Replay
import ImportedProofs.Secp256k1LiftX.RISCV64.FrameGrants
import ImportedProofs.Secp256k1PointAffine.RISCV64.Active
import ImportedProofs.Secp256k1LiftX.RISCV64.EntryResources

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (frameSlots frameSlot)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op DataGrants observations)
open Crypto.P256.ModPow.RISCV64 (Readable Writable run)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (Readable.slice Writable.slice)

def stack (s : CPU) : Region := stackRegion (s.reg 2) 1936
def linked (s : CPU) : Region := ⟨s.pc, 0x1988⟩
def source (s : CPU) : Region := ⟨s.reg 10, 33⟩
def hash (s : CPU) : Region := ⟨s.reg 11, 32⟩
def signature (s : CPU) : Region := ⟨s.reg 12, 64⟩
def destination (s : CPU) : Region := ⟨s.reg 13, 8⟩

structure Entry (s : CPU) : Prop where
  loaded : Loaded (images s.pc) s.mem
  executable : ∀ r, CodeGrants ((images s.pc).bytes r) ((images s.pc).address r) s
  room : 1936 ≤ (s.reg 2).toNat
  aligned : (s.reg 2).toNat % 16 = 0
  stackRead : Readable s.mem (stack s)
  stackWrite : Writable s.mem (stack s)
  inputValid : (source s).Valid
  inputRead : ∀ p, (source s).Contains p → s.mem.canRead p 1 = true
  hashValid : (hash s).Valid
  hashRead : ∀ p, (hash s).Contains p → s.mem.canRead p 1 = true
  signatureValid : (signature s).Valid
  signatureRead : ∀ p, (signature s).Contains p → s.mem.canRead p 1 = true
  imageRead : Readable s.mem (linked s)
  stackImage : (stack s).Disjoint (linked s)
  outputImage : (destination s).Disjoint (linked s)
  outLink : ¬ (linked s).Contains (s.reg 1)
  linkEven : (s.reg 1).toNat % 2 = 0
  outputWrite : Writable s.mem (destination s)
  stackInput : (stack s).Disjoint (source s)
  stackHash : (stack s).Disjoint (hash s)
  stackSignature : (stack s).Disjoint (signature s)
  stackOutput : (stack s).Disjoint (destination s)
  outputInput : (destination s).Disjoint (source s)
  outputHash : (destination s).Disjoint (hash s)
  outputSignature : (destination s).Disjoint (signature s)

theorem Entry.enter_data {s : CPU} (h : Entry s) : DataGrants enterFrame s := by
  apply Discv5.Imported.Secp256k1Verify.RISCV64.enter_data
  intro slot present
  have indices : frameSlots.all (fun f => decide (f.index < 13)) = true := by decide +kernel
  have index := of_decide_eq_true (List.all_eq_true.mp indices slot present)
  have address : (stack s).base + BitVec.ofNat 64 (1824 + 8 * slot.index) =
      savedBase s + BitVec.ofNat 64 (8 * slot.index) := by
    unfold stack stackRegion savedBase
    simp only [BitVec.ofNat_add]
    bv_omega
  rw [← address]
  exact h.stackWrite.window _ (by omega) (by change 1824 + 8 * slot.index + 8 ≤ 1936; omega)

def entered (s : CPU) := run enterFrame s
def liftState (s : CPU) := run (moveArguments ++ [liftCall]) (entered s)
def liftEvents (s : CPU) :=
  observations enterFrame s ++ observations (moveArguments ++ [liftCall]) (entered s)

theorem Entry.enter_run {s : CPU} (h : Entry s) :
    Replay (images s.pc) s (observations enterFrame s) (entered s) :=
  wrapper_replay (wrapper_paths s.pc).1 (BitVec.add_zero _).symm h.loaded (h.executable .verify)
    h.enter_data

private theorem lift_data (s : CPU) : DataGrants (moveArguments ++ [liftCall]) s := by
  repeat' constructor

theorem Entry.lift_run {s : CPU} (h : Entry s) :
    Replay (images s.pc) s (liftEvents s) (liftState s) := by
  have path := h.enter_run
  exact path.append (wrapper_replay (wrapper_paths s.pc).2.1 (enter_effect s).pc
    (path.keeps_code h.loaded) (path.keeps_exec (h.executable .verify)) (lift_data _))

structure LiftEntry (s : CPU) : Prop where
  pc : (liftState s).pc = s.pc + 0x750#64
  lr : (liftState s).reg 1 = s.pc + 0x50#64
  stack : (liftState s).reg 2 = s.reg 2 - 944#64
  output : (liftState s).reg 10 = s.reg 2 - 944#64
  input : (liftState s).reg 11 = s.reg 10
  savedHash : (liftState s).reg 18 = s.reg 11
  savedSignature : (liftState s).reg 19 = s.reg 12
  savedOutput : (liftState s).reg 20 = s.reg 13
  orderAddress : (liftState s).reg 25 = s.pc + 0x1820#64
  memory : (liftState s).mem = (entered s).mem

theorem lift_entry (s : CPU) : LiftEntry s := by
  have prologue : Entered s (entered s) := enter_effect s
  have args : LiftArguments (entered s) (liftState s) := lift_effect (entered s)
  refine ⟨?_, ?_, args.stack.trans prologue.stack, args.output.trans prologue.stack,
    args.input.trans (prologue.registers _ (by decide)),
    args.savedHash.trans (prologue.registers _ (by decide)),
    args.savedSignature.trans (prologue.registers _ (by decide)),
    args.savedOutput.trans (prologue.registers _ (by decide)), ?_, args.memory⟩
  · rw [args.pc, prologue.pc, BitVec.add_assoc]
    rfl
  · rw [args.lr, prologue.pc, BitVec.add_assoc]
    rfl
  · rw [args.orderAddress, prologue.pc, BitVec.add_assoc]
    rfl

end Discv5.Imported.Secp256k1Verify.RISCV64
