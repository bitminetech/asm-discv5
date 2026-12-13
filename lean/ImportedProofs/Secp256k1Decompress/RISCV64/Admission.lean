import ImportedProofs.Secp256k1Decompress.RISCV64.Replay
import ImportedProofs.Secp256k1LiftX.RISCV64.FrameGrants
import ImportedProofs.Secp256k1PointAffine.RISCV64.Active
import ImportedProofs.Secp256k1LiftX.RISCV64.EntryResources

namespace Discv5.Imported.Secp256k1Decompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (frameSlots frameSlot)
open Crypto.Poly1305.RISCV64 (CodeGrants callerEnter caller_enter_data data_grants_of_events)
open Crypto.X25519.Invert.RISCV64 (Op DataGrants observations)
open Crypto.P256.ModPow.RISCV64 (Readable Writable run)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (Readable.slice Writable.slice)

def stack (s : CPU) : Region := stackRegion (s.reg 2) 784
def linked (s : CPU) : Region := ⟨s.pc, 0x2b58⟩
def source (s : CPU) : Region := ⟨s.reg 10, 33⟩
def destination (s : CPU) : Region := ⟨s.reg 11, 64⟩

structure Entry (s : CPU) : Prop where
  loaded : Loaded (images s.pc) s.mem
  executable : ∀ r, CodeGrants ((images s.pc).bytes r) ((images s.pc).address r) s
  room : 784 ≤ (s.reg 2).toNat
  aligned : (s.reg 2).toNat % 16 = 0
  stackRead : Readable s.mem (stack s)
  stackWrite : Writable s.mem (stack s)
  inputValid : (source s).Valid
  inputRead : ∀ p, (source s).Contains p → s.mem.canRead p 1 = true
  imageRead : Readable s.mem (linked s)
  stackImage : (stack s).Disjoint (linked s)
  outputImage : (destination s).Disjoint (linked s)
  outLink : ¬ (linked s).Contains (s.reg 1)
  linkEven : (s.reg 1).toNat % 2 = 0
  outputWrite : Writable s.mem (destination s)
  stackInput : (stack s).Disjoint (source s)
  stackOutput : (stack s).Disjoint (destination s)
  outputInput : (destination s).Disjoint (source s)

private def extend (op : Crypto.Poly1305.RISCV64.Op) : Op := .core (.core op)

private theorem poly_grants (code : List Crypto.Poly1305.RISCV64.Op) (s : CPU)
    (rights : Crypto.Poly1305.RISCV64.DataGrants code s) : DataGrants (code.map extend) s := by
  induction code generalizing s with
  | nil => exact trivial
  | cons op tail ih => exact ⟨rights.1, ih (op.step s) rights.2⟩

theorem Entry.enter_data {s : CPU} (h : Entry s) : DataGrants enterFrame s := by
  have code : enterFrame = (callerEnter 160).map extend := by decide +kernel
  rw [code]
  apply poly_grants
  apply data_grants_of_events
  rw [caller_enter_data]
  intro access member
  obtain ⟨slot, present, rfl⟩ := List.mem_map.mp member
  have indices : frameSlots.all (fun f => decide (f.index < 13)) = true := by decide +kernel
  have index := of_decide_eq_true (List.all_eq_true.mp indices slot present)
  have address : (stack s).base + BitVec.ofNat 64 (672 + 8 * slot.index) =
      s.reg 2 - 272#64 + BitVec.ofNat 64 (160 + 8 * slot.index) := by
    unfold stack stackRegion
    simp only [BitVec.ofNat_add]
    bv_omega
  change (Access.write (s.reg 2 - 272#64 + BitVec.ofNat 64 (160 + 8 * slot.index)) .double).permitted s.mem = true
  rw [← address]
  exact h.stackWrite.window _ (by omega) (by change 672 + 8 * slot.index + 8 ≤ 784; omega)

def entered (s : CPU) := run enterFrame s
def liftState (s : CPU) := run (moveArguments ++ [liftCall]) (entered s)
def liftEvents (s : CPU) :=
  observations enterFrame s ++ observations (moveArguments ++ [liftCall]) (entered s)

theorem Entry.enter_run {s : CPU} (h : Entry s) :
    Replay (images s.pc) s (observations enterFrame s) (entered s) :=
  wrapper_replay (wrapper_paths s.pc).1 (BitVec.add_zero _).symm h.loaded (h.executable .decompress)
    h.enter_data

private theorem lift_data (s : CPU) : DataGrants (moveArguments ++ [liftCall]) s := by
  repeat' constructor

theorem Entry.lift_run {s : CPU} (h : Entry s) :
    Replay (images s.pc) s (liftEvents s) (liftState s) := by
  have path := h.enter_run
  exact path.append (wrapper_replay (wrapper_paths s.pc).2.1 (enter_effect s).pc
    (path.keeps_code h.loaded) (path.keeps_exec (h.executable .decompress)) (lift_data _))

structure LiftEntry (s : CPU) : Prop where
  pc : (liftState s).pc = s.pc + 0x1960#64
  lr : (liftState s).reg 1 = s.pc + 0x28#64
  stack : (liftState s).reg 2 = s.reg 2 - 272#64
  output : (liftState s).reg 10 = s.reg 2 - 272#64
  input : (liftState s).reg 11 = s.reg 10
  savedOutput : (liftState s).reg 18 = s.reg 11
  memory : (liftState s).mem = (entered s).mem

theorem lift_entry (s : CPU) : LiftEntry s := by
  have prologue : Entered s (entered s) := enter_effect s
  have args : LiftArguments (entered s) (liftState s) := lift_effect (entered s)
  refine ⟨?_, ?_, args.stack.trans prologue.stack, args.output.trans prologue.stack,
    args.input.trans (prologue.registers _ (by decide)), args.savedOutput.trans
      (prologue.registers _ (by decide)), args.memory⟩
  · rw [args.pc, prologue.pc, BitVec.add_assoc]
    rfl
  · rw [args.lr, prologue.pc, BitVec.add_assoc]
    rfl

end Discv5.Imported.Secp256k1Decompress.RISCV64
