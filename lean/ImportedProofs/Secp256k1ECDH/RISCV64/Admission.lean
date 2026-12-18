import ImportedProofs.Secp256k1ECDH.RISCV64.Entry
import ImportedProofs.Secp256k1LiftX.RISCV64.FrameGrants
import ImportedProofs.Secp256k1PointAffine.RISCV64.Active
import ImportedProofs.Secp256k1LiftX.RISCV64.EntryResources

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (frameSlots frameSlot)
open Crypto.Poly1305.RISCV64 (CodeGrants callerEnter caller_enter_data data_grants_of_events)
open Crypto.X25519.Invert.RISCV64 (Op DataGrants observations)
open Crypto.P256.ModPow.RISCV64 (Readable Writable run)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (Readable.slice Writable.slice)

def stack (s : CPU) : Region := stackRegion (s.reg 2) 1392
def linked (s : CPU) : Region := ⟨s.pc, 0x28e8⟩
def source (s : CPU) : Region := ⟨s.reg 10, 33⟩
def secret (s : CPU) : Region := ⟨s.reg 11, 32⟩
def destination (s : CPU) : Region := ⟨s.reg 12, 33⟩

structure Entry (s : CPU) : Prop where
  loaded : Loaded (images s.pc) s.mem
  executable : ∀ r, CodeGrants ((images s.pc).bytes r) ((images s.pc).address r) s
  room : 1392 ≤ (s.reg 2).toNat
  aligned : (s.reg 2).toNat % 16 = 0
  stackRead : Readable s.mem (stack s)
  stackWrite : Writable s.mem (stack s)
  secretValid : (secret s).Valid
  secretRead : ∀ p, (secret s).Contains p → s.mem.canRead p 1 = true
  stackSecret : (stack s).Disjoint (secret s)
  outputSecret : (destination s).Disjoint (secret s)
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
  have code : enterFrame = (callerEnter 288).map extend := by decide +kernel
  rw [code]
  apply poly_grants
  apply data_grants_of_events
  rw [caller_enter_data]
  intro access member
  obtain ⟨slot, present, rfl⟩ := List.mem_map.mp member
  have indices : frameSlots.all (fun f => decide (f.index < 13)) = true := by decide +kernel
  have index := of_decide_eq_true (List.all_eq_true.mp indices slot present)
  have address : (stack s).base + BitVec.ofNat 64 (1280 + 8 * slot.index) =
      s.reg 2 - 400#64 + BitVec.ofNat 64 (288 + 8 * slot.index) := by
    unfold stack stackRegion
    simp only [BitVec.ofNat_add]
    bv_omega
  change (Access.write (s.reg 2 - 400#64 + BitVec.ofNat 64 (288 + 8 * slot.index)) .double).permitted s.mem = true
  rw [← address]
  exact h.stackWrite.window _ (by omega) (by change 1280 + 8 * slot.index + 8 ≤ 1392; omega)

open Crypto.X25519.Invert.RISCV64 (scalar)
open Crypto.RISCV64.Linked (checkFragment fragment_replay)

def callSequence : List Op :=
  [scalar (.add 9 0 11) 2, scalar (.add 18 0 12) 2,
   scalar (.add 11 0 10) 2, scalar (.addi 10 2 32) 2,
   .core (Crypto.AES128CTR.RISCV64.aesCall 0x16cc)]

theorem wrapper_replay {base : Addr} {s : CPU} {off : Nat} {ops : List Op}
    (checked : checkFragment (images base) .wrapper off ops = true)
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (loaded : Loaded (images base) s.mem) (code : CodeGrants (instructions.take 20) base s)
    (grants : DataGrants ops s) :
    Replay (images base) s (observations ops s) (run ops s) :=
  fragment_replay checked pc loaded code grants

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem wrapper_paths (base : Addr) :
    checkFragment (images base) .wrapper 0 enterFrame = true ∧
    checkFragment (images base) .wrapper 28 callSequence = true ∧
    checkFragment (images base) .wrapper 0x28 [scalar (.branch .ne 10 0 0x2c4#64) 4] = true := by
  change checkFragment (images 0) .wrapper 0 enterFrame = true ∧
    checkFragment (images 0) .wrapper 28 callSequence = true ∧
    checkFragment (images 0) .wrapper 0x28 [scalar (.branch .ne 10 0 0x2c4#64) 4] = true
  decide +kernel

def entered (s : CPU) := run enterFrame s
def liftState (s : CPU) := run (callSequence) (entered s)
def liftEvents (s : CPU) :=
  observations enterFrame s ++ observations (callSequence) (entered s)

theorem Entry.enter_run {s : CPU} (h : Entry s) :
    Replay (images s.pc) s (observations enterFrame s) (entered s) :=
  wrapper_replay (wrapper_paths s.pc).1 (BitVec.add_zero _).symm h.loaded (h.executable .wrapper)
    h.enter_data

private theorem lift_data (s : CPU) : DataGrants (callSequence) s := by
  repeat' constructor

theorem Entry.lift_run {s : CPU} (h : Entry s) :
    Replay (images s.pc) s (liftEvents s) (liftState s) := by
  have path := h.enter_run
  exact path.append (wrapper_replay (wrapper_paths s.pc).2.1 (enter_effect s).pc
    (path.keeps_code h.loaded) (path.keeps_exec (h.executable .wrapper)) (lift_data _))

structure LiftEntry (s : CPU) : Prop where
  pc : (liftState s).pc = s.pc + 0x16f0#64
  lr : (liftState s).reg 1 = s.pc + 0x28#64
  stack : (liftState s).reg 2 = s.reg 2 - 400#64
  output : (liftState s).reg 10 = s.reg 2 - 368#64
  input : (liftState s).reg 11 = s.reg 10
  scalarKey : (liftState s).reg 9 = s.reg 11
  savedOutput : (liftState s).reg 18 = s.reg 12
  memory : (liftState s).mem = (entered s).mem

private theorem keep_pc (u : CPU) (p : Addr) (r : Crypto.RISCV64.Reg) :
    ({u with pc := p} : CPU).reg r = u.reg r := rfl

private theorem jump_saves (u : CPU) (r : Crypto.RISCV64.Reg) (ne : r ≠ 1#5) :
    (liftJump.step u).reg r = u.reg r := by
  change ((Crypto.AES128CTR.RISCV64.aesCall 0x16cc).step u).reg r = u.reg r
  rw [Crypto.AES128CTR.RISCV64.aes_call_effect]
  rw [keep_pc, Crypto.RISCV64.reg_put, if_neg ne]
  split
  · rename_i h; rw [h, Crypto.RISCV64.reg_zero]
  · rfl

set_option maxHeartbeats 2000000 in
theorem lift_entry (s : CPU) : LiftEntry s := by
  have prologue : Entered s (entered s) := enter_effect s
  let u := executeWrapper moveArguments (entered s)
  obtain ⟨pc, dest, peer, key, saved, stackEq, mem⟩ := lift_arguments (entered s)
  have site : u.pc = s.pc + BitVec.ofNat 64 liftCall := by
    rw [show u.pc = _ from pc, prologue.pc, BitVec.add_assoc]; rfl
  have jump := lift_branch s.pc u site
  have same := jump_saves u
  refine ⟨jump.pc, jump.link, jump.stack.trans (stackEq.trans prologue.stack), ?_,
    jump.input.trans (peer.trans (prologue.registers _ (by decide))),
    (same 9 (by decide)).trans (key.trans (prologue.registers _ (by decide))),
    (same 18 (by decide)).trans (saved.trans (prologue.registers _ (by decide))),
    jump.memory.trans mem⟩
  rw [show (liftState s).reg 10 = _ from jump.result.trans dest, prologue.stack]
  bv_omega

end Discv5.Imported.Secp256k1ECDH.RISCV64
